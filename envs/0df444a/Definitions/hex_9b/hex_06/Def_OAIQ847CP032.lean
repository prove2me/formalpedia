-- Prove2me | Definitions.hex_9b.hex_06.Def_OAIQ847CP032
-- name    : OAIQ847CP032
-- status  : Definition
-- author  : @dbenbenn
-- created : 2026-12-17T22:32:29.487633+00:00
-- url     : https://prove2.me/theorems/9b062e05-aa91-57e5-a621-b8de02397dad
-- title:
--   Definitions bundle OAIQ847CP032 of the split of OpenAI, Curve-period approximation and subspace results (openai/math family 382, Lean-only)
-- statement:
--   A definitions bundle of the split of OpenAI's proof of `OAI.NumberTheory.Transcendence.CurvePeriods.irrationality_exponent`, `OAI.NumberTheory.Transcendence.CurvePeriods.polynomial_approximation`, `OAI.NumberTheory.Transcendence.CurvePeriods.simultaneous_approximation`, `OAI.NumberTheory.Transcendence.CurvePeriods.projective_subspace`, `OAI.NumberTheory.Transcendence.CurvePeriods.integer_subspace`, `OAI.NumberTheory.Transcendence.CurvePeriods.PiApproximation.polynomial_approximation` and `OAI.NumberTheory.Transcendence.CurvePeriods.PiApproximation.simultaneous_approximation`, carved from OpenAI's openai/math development (OpenAI, *Curve-period approximation and subspace results (openai/math family 382, Lean-only)*, OpenAI Math Release, December 12, 2026, result family 382, [github.com/openai/math](https://github.com/openai/math) at commit 0a7d702, Apache License 2.0) and ported to Lean 4.33.1 and Mathlib 0df444a. The declarations and their proofs are OpenAI's.
--
--   **Contents.** It holds 778 declarations of OpenAI's Lean: 731 definitions and 47 theorems. The definitions and types are `OAI.NumberTheory.Transcendence.CurvePeriods.Bridge.Script.ec20782_7070_1_13`, `OAI.NumberTheory.Transcendence.CurvePeriods.Bridge.Script.ec20782_7070_1_46`, `OAI.NumberTheory.Transcendence.Exponential.ME.ec60404_2604_1_1000`, `OAI.NumberTheory.Transcendence.Exponential.ME.ec60404_2604_1_1002`, `OAI.NumberTheory.Transcendence.Exponential.ME.ec60404_2604_1_1004`, `OAI.NumberTheory.Transcendence.Exponential.ME.ec60404_2604_1_1006`, `OAI.NumberTheory.Transcendence.Exponential.ME.ec60404_2604_1_1007`, `OAI.NumberTheory.Transcendence.Exponential.ME.ec60404_2604_1_1008`, `OAI.NumberTheory.Transcendence.Exponential.ME.ec60404_2604_1_1010`, `OAI.NumberTheory.Transcendence.Exponential.ME.ec60404_2604_1_1013`, `OAI.NumberTheory.Transcendence.Exponential.ME.ec60404_2604_1_1014`, `OAI.NumberTheory.Transcendence.Exponential.ME.ec60404_2604_1_1015`, `OAI.NumberTheory.Transcendence.Exponential.ME.ec60404_2604_1_1016`, `OAI.NumberTheory.Transcendence.Exponential.ME.ec60404_2604_1_1017`, `OAI.NumberTheory.Transcendence.Exponential.ME.ec60404_2604_1_1018`, `OAI.NumberTheory.Transcendence.Exponential.ME.ec60404_2604_1_1023`, `OAI.NumberTheory.Transcendence.Exponential.ME.ec60404_2604_1_1026`, `OAI.NumberTheory.Transcendence.Exponential.ME.ec60404_2604_1_1027`, `OAI.NumberTheory.Transcendence.Exponential.ME.ec60404_2604_1_1029`, `OAI.NumberTheory.Transcendence.Exponential.ME.ec60404_2604_1_1030`, `OAI.NumberTheory.Transcendence.Exponential.ME.ec60404_2604_1_1033`, `OAI.NumberTheory.Transcendence.Exponential.ME.ec60404_2604_1_1034`, `OAI.NumberTheory.Transcendence.Exponential.ME.ec60404_2604_1_1035`, `OAI.NumberTheory.Transcendence.Exponential.ME.ec60404_2604_1_1039`, `OAI.NumberTheory.Transcendence.Exponential.ME.ec60404_2604_1_1040`, `OAI.NumberTheory.Transcendence.Exponential.ME.ec60404_2604_1_1042`, `OAI.NumberTheory.Transcendence.Exponential.ME.ec60404_2604_1_1043`, `OAI.NumberTheory.Transcendence.Exponential.ME.ec60404_2604_1_1045`, `OAI.NumberTheory.Transcendence.Exponential.ME.ec60404_2604_1_1046`, `OAI.NumberTheory.Transcendence.Exponential.ME.ec60404_2604_1_1048`, `OAI.NumberTheory.Transcendence.Exponential.ME.ec60404_2604_1_1049`, `OAI.NumberTheory.Transcendence.Exponential.ME.ec60404_2604_1_1050`, `OAI.NumberTheory.Transcendence.Exponential.ME.ec60404_2604_1_1051`, `OAI.NumberTheory.Transcendence.Exponential.ME.ec60404_2604_1_1052`, `OAI.NumberTheory.Transcendence.Exponential.ME.ec60404_2604_1_1053`, `OAI.NumberTheory.Transcendence.Exponential.ME.ec60404_2604_1_1054`, `OAI.NumberTheory.Transcendence.Exponential.ME.ec60404_2604_1_1055`, `OAI.NumberTheory.Transcendence.Exponential.ME.ec60404_2604_1_1056`, `OAI.NumberTheory.Transcendence.Exponential.ME.ec60404_2604_1_1057`, `OAI.NumberTheory.Transcendence.Exponential.ME.ec60404_2604_1_1058` and 691 more.
--
--   **Sources.** They come from these modules of lean/OAI/NumberTheory, in whole or in part: [`Transcendence_CurvePeriods_Bridge_Recovery`](https://github.com/openai/math/blob/0a7d702ba75db81ba09de7600adeefcd637588c1/lean/OAI/NumberTheory/Transcendence/CurvePeriods/Bridge/Recovery.lean), [`Transcendence_Exponential_ME_Estimates`](https://github.com/openai/math/blob/0a7d702ba75db81ba09de7600adeefcd637588c1/lean/OAI/NumberTheory/Transcendence/Exponential/ME/Estimates.lean).
--
--   **Imports.** It imports the bundles `OAIQ847CP027` and `OAIQ847CP028` of this split.
--
--   **Imported by** (directly, in this split): the bundles `OAIQ847CP035` and `OAIQ847CP036`.
-- source:
--   OpenAI, Curve-period approximation and subspace results (openai/math family 382, Lean-only), OpenAI Math Release, December 12, 2026, https://github.com/openai/math (result family 382; paper: https://github.com/openai/math/blob/0a7d702ba75db81ba09de7600adeefcd637588c1/lean/docs/382.md; Apache License 2.0); definitions carved from lean/OAI/NumberTheory at commit 0a7d702

import Lean
import Mathlib.Algebra.Algebra.Hom.Rat
import Mathlib.Algebra.BigOperators.Expect
import Mathlib.Algebra.BigOperators.Finprod
import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Algebra.FiniteSupport.Basic
import Mathlib.Algebra.Module.Submodule.Union
import Mathlib.Algebra.MvPolynomial.Basic
import Mathlib.Algebra.MvPolynomial.CommRing
import Mathlib.Algebra.MvPolynomial.Degrees
import Mathlib.Algebra.MvPolynomial.Eval
import Mathlib.Algebra.MvPolynomial.Funext
import Mathlib.Algebra.MvPolynomial.Monad
import Mathlib.Algebra.Order.BigOperators.Expect
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Algebra.Order.BigOperators.Ring.Finset
import Mathlib.Algebra.Order.Monoid.Prod
import Mathlib.Algebra.Polynomial.SumIteratedDerivative
import Mathlib.Algebra.Polynomial.Taylor
import Mathlib.Algebra.Ring.Defs
import Mathlib.Analysis.Analytic.Constructions
import Mathlib.Analysis.Analytic.OfScalars
import Mathlib.Analysis.Analytic.Order
import Mathlib.Analysis.Analytic.Polynomial
import Mathlib.Analysis.CStarAlgebra.ContinuousFunctionalCalculus.Order
import Mathlib.Analysis.CStarAlgebra.ContinuousFunctionalCalculus.Range
import Mathlib.Analysis.CStarAlgebra.GelfandNaimarkSegal
import Mathlib.Analysis.CStarAlgebra.Hom
import Mathlib.Analysis.Complex.AbsMax
import Mathlib.Analysis.Complex.Circle
import Mathlib.Analysis.Complex.Exponential
import Mathlib.Analysis.Complex.ExponentialBounds
import Mathlib.Analysis.Complex.Liouville
import Mathlib.Analysis.Complex.Polynomial.Basic
import Mathlib.Analysis.Complex.TaylorSeries
import Mathlib.Analysis.Distribution.SchwartzSpace.Basic
import Mathlib.Analysis.InnerProductSpace.PiL2
import Mathlib.Analysis.InnerProductSpace.Positive
import Mathlib.Analysis.InnerProductSpace.StarOrder
import Mathlib.Analysis.Matrix.Normed
import Mathlib.Analysis.Matrix.Order
import Mathlib.Analysis.Normed.Algebra.Spectrum
import Mathlib.Analysis.Normed.Field.Instances
import Mathlib.Analysis.Normed.Field.WithAbs
import Mathlib.Analysis.Normed.Module.Completion
import Mathlib.Analysis.Normed.Unbundled.RingSeminorm
import Mathlib.Analysis.Real.Pi.Bounds
import Mathlib.Analysis.SpecialFunctions.Complex.LogBounds
import Mathlib.Analysis.SpecialFunctions.ExpDeriv
import Mathlib.Analysis.SpecialFunctions.Log.Base
import Mathlib.Analysis.SpecialFunctions.Log.Basic
import Mathlib.Analysis.SpecialFunctions.Pow.Real
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Basic
import Mathlib.Analysis.SpecificLimits.Normed
import Mathlib.Analysis.VonNeumannAlgebra.Basic
import Mathlib.Combinatorics.SimpleGraph.Paths
import Mathlib.Combinatorics.Young.YoungDiagram
import Mathlib.Data.Finsupp.Multiset
import Mathlib.Data.Finsupp.Option
import Mathlib.Data.Finsupp.Weight
import Mathlib.Data.Fintype.BigOperators
import Mathlib.Data.Fintype.Pi
import Mathlib.Data.Fintype.Prod
import Mathlib.Data.List.Nodup
import Mathlib.Data.Matrix.Block
import Mathlib.Data.Matrix.ColumnRowPartitioned
import Mathlib.Data.Matrix.Composition
import Mathlib.Data.Matrix.Mul
import Mathlib.Data.Nat.Cast.Field
import Mathlib.Data.Nat.Choose.Basic
import Mathlib.Data.Nat.Choose.Bounds
import Mathlib.Data.Nat.Factorial.Basic
import Mathlib.Data.Nat.Squarefree
import Mathlib.Data.Real.Basic
import Mathlib.Data.Sym.Card
import Mathlib.FieldTheory.AlgebraicClosure
import Mathlib.FieldTheory.Galois.Infinite
import Mathlib.FieldTheory.Galois.Profinite
import Mathlib.Geometry.Manifold.IsManifold.Basic
import Mathlib.GroupTheory.FreeGroup.Basic
import Mathlib.LinearAlgebra.Basis.VectorSpace
import Mathlib.LinearAlgebra.Lagrange
import Mathlib.LinearAlgebra.Matrix.GeneralLinearGroup.Defs
import Mathlib.LinearAlgebra.Matrix.Kronecker
import Mathlib.LinearAlgebra.Matrix.Rank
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
import Mathlib.NumberTheory.ArithmeticFunction.Misc
import Mathlib.NumberTheory.ClassNumber.AdmissibleAbs
import Mathlib.NumberTheory.ClassNumber.Finite
import Mathlib.NumberTheory.Height.NumberField
import Mathlib.NumberTheory.NumberField.Basic
import Mathlib.NumberTheory.NumberField.Completion.FinitePlace
import Mathlib.NumberTheory.NumberField.InfinitePlace.Embeddings
import Mathlib.NumberTheory.NumberField.InfinitePlace.Ramification
import Mathlib.NumberTheory.NumberField.ProductFormula
import Mathlib.NumberTheory.Padics.Complex
import Mathlib.NumberTheory.Padics.ProperSpace
import Mathlib.NumberTheory.Transcendental.Lindemann.AnalyticalPart
import Mathlib.Order.Filter.AtTopBot.Basic
import Mathlib.Order.Filter.Basic
import Mathlib.Order.Filter.Curry
import Mathlib.Probability.Distributions.Gaussian.Multivariate
import Mathlib.Probability.HasLaw
import Mathlib.Probability.Kernel.CompProdEqIff
import Mathlib.Probability.Kernel.Composition.AbsolutelyContinuous
import Mathlib.Probability.Kernel.Composition.MeasureComp
import Mathlib.Probability.Kernel.CondDistrib
import Mathlib.Probability.Kernel.Defs
import Mathlib.Probability.Kernel.RadonNikodym
import Mathlib.Probability.Kernel.WithDensity
import Mathlib.RingTheory.Ideal.Int
import Mathlib.RingTheory.Polynomial.Basic
import Mathlib.RingTheory.PowerSeries.Basic
import Mathlib.RingTheory.PowerSeries.Derivative
import Mathlib.RingTheory.PowerSeries.Inverse
import Mathlib.RingTheory.PowerSeries.Order
import Mathlib.RingTheory.PowerSeries.Substitution
import Mathlib.RingTheory.RamificationInertia.Inertia
import Mathlib.RingTheory.RamificationInertia.Ramification
import Mathlib.RingTheory.Valuation.Integral
import Mathlib.Tactic.DeriveFintype
import Mathlib.Topology.Algebra.Group.Units
import Mathlib.Topology.Algebra.LinearMapCompletion
import Mathlib.Topology.UniformSpace.Matrix
import Definitions.hex_47.hex_19.Def_OAIQ847CP027
import Definitions.hex_fc.hex_80.Def_OAIQ847CP028

section
-- module Solutions.OAIQ847CP.Transcendence_CurvePeriods_Bridge_Recovery
attribute [-instance] _root_.AlgebraicGeometry.Scheme.IdealSheafData.instIsReducedSubschemeVanishingIdeal_solutions _root_.OAI.NumberTheory.Transcendence.numberField_bot _root_.OAI.NumberTheory.Transcendence.numberField_map _root_.OAI.NumberTheory.Transcendence.numberField_sup _root_.OAI.NumberTheory.Transcendence.zhatFact _root_.OAI.NumberTheory.Transcendence.Arith.Dioph.instIsAlgebraicAlgClosureRat
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

/-!
# Paying for low-side recovery

Two protocols as tensor restrictions:

* When using a regular low gate, between the gauge frames the whole
  central part of the computation is obtained using the next scalar
  register. We need passive wires in addition; in particular, to let
  the input see its position, a coarse label for the active track
  takes a detour (W–A–B).
* When using a rank loss term, we send even the carrier for this track
  on that detour. Now the gate itself can be executed at the input,
  up to factoring, so this time our A–B wire is thin.

Both price estimates and asymptotics will be handled separately.
Here we check shapes and the tensor algebra.
-/

section
noncomputable section
namespace OAI.NumberTheory.Transcendence.CurvePeriods.Bridge

set_option maxSynthPendingDepth 4
open Pace Seed MvPolynomial Tiles
open scoped Matrix Kronecker

variable {L : ℕ} {t : Tiles} {p : Pace L} {Y n : Type} [Fintype Y] [DecidableEq Y]
variable [Fintype n] {e : n ↪ Lane L} {s : ℕ} {hi : Matrix n n ℂ}

open Shape

/-! ## Paying for a sum with broadcast from B -/

/-! ## Resources -/

/-! ## Expand one term of the script -/

namespace Script
variable (S : Script t p Y s (Poly L)) (j : Rep L)

section
variable (load : t.Pos → Matrix (K₀ p Y) (K₀ p Y) (Poly L))
  (mid : Call t p Y s → Matrix (Aft t p Y) (Fore t p Y) (Poly L))
  (out : Matrix (Rear t p Y) (Aft t p Y) (Poly L))

variable [NeZero (M p)]

theorem ec20782_6214_1_784 :
    ∀ (t : OAI.NumberTheory.Transcendence.CurvePeriods.Bridge.Tiles) (x22121211 : OAI.NumberTheory.Transcendence.CurvePeriods.Bridge.Tiles.P t), @Eq (OAI.NumberTheory.Transcendence.CurvePeriods.Bridge.Tiles.P t) x22121211 x22121211 :=
  fun (t : OAI.NumberTheory.Transcendence.CurvePeriods.Bridge.Tiles) (x22121211 : OAI.NumberTheory.Transcendence.CurvePeriods.Bridge.Tiles.P t) ↦ ec20782_6214_1_0 t x22121211

theorem ec20782_6214_1_804 :
    ∀ (L : Nat) (t : OAI.NumberTheory.Transcendence.CurvePeriods.Bridge.Tiles) (p : OAI.NumberTheory.Transcendence.CurvePeriods.Pace L) (B : Type) (a b : Prod (@OAI.NumberTheory.Transcendence.CurvePeriods.Bridge.Tiles.Head L t p) B), @Eq (Prod (@OAI.NumberTheory.Transcendence.CurvePeriods.Bridge.Tiles.Head L t p) B) a b → @Eq B (@Prod.snd (@OAI.NumberTheory.Transcendence.CurvePeriods.Bridge.Tiles.Head L t p) B a) (@Prod.snd (@OAI.NumberTheory.Transcendence.CurvePeriods.Bridge.Tiles.Head L t p) B b) :=
  fun (L : Nat) (t : OAI.NumberTheory.Transcendence.CurvePeriods.Bridge.Tiles) (p : OAI.NumberTheory.Transcendence.CurvePeriods.Pace L) ↦ ec20782_6214_1_59 L t p

theorem ec20782_6214_1_807 :
    ∀ (L : Nat) (t : OAI.NumberTheory.Transcendence.CurvePeriods.Bridge.Tiles) (p : OAI.NumberTheory.Transcendence.CurvePeriods.Pace L) (a b : Prod (OAI.NumberTheory.Transcendence.CurvePeriods.Bridge.Tiles.P t) (@OAI.NumberTheory.Transcendence.CurvePeriods.Bridge.Buffer L p)), @Eq (Prod (OAI.NumberTheory.Transcendence.CurvePeriods.Bridge.Tiles.P t) (@OAI.NumberTheory.Transcendence.CurvePeriods.Bridge.Buffer L p)) a b → @Eq (OAI.NumberTheory.Transcendence.CurvePeriods.Bridge.Tiles.P t) (@Prod.fst (OAI.NumberTheory.Transcendence.CurvePeriods.Bridge.Tiles.P t) (@OAI.NumberTheory.Transcendence.CurvePeriods.Bridge.Buffer L p) a) (@Prod.fst (OAI.NumberTheory.Transcendence.CurvePeriods.Bridge.Tiles.P t) (@OAI.NumberTheory.Transcendence.CurvePeriods.Bridge.Buffer L p) b) :=
  fun (L : Nat) (t : OAI.NumberTheory.Transcendence.CurvePeriods.Bridge.Tiles) (p : OAI.NumberTheory.Transcendence.CurvePeriods.Pace L) ↦ ec20782_6214_1_71 L t p

theorem ec20782_6214_1_811 :
    ∀ (L : Nat) (p : OAI.NumberTheory.Transcendence.CurvePeriods.Pace L) (x22121212 : @OAI.NumberTheory.Transcendence.CurvePeriods.Bridge.Buffer L p), @Eq (@OAI.NumberTheory.Transcendence.CurvePeriods.Bridge.Buffer L p) x22121212 x22121212 :=
  fun (L : Nat) (p : OAI.NumberTheory.Transcendence.CurvePeriods.Pace L) (x22121212 : @OAI.NumberTheory.Transcendence.CurvePeriods.Bridge.Buffer L p) ↦ ec20782_6214_1_799 L p x22121212

theorem ec20782_6214_1_816 :
    ∀ (L : Nat) (t : OAI.NumberTheory.Transcendence.CurvePeriods.Bridge.Tiles) (p : OAI.NumberTheory.Transcendence.CurvePeriods.Pace L) (a b : Prod (OAI.NumberTheory.Transcendence.CurvePeriods.Bridge.Tiles.P t) (@OAI.NumberTheory.Transcendence.CurvePeriods.Bridge.Buffer L p)), @Eq (Prod (OAI.NumberTheory.Transcendence.CurvePeriods.Bridge.Tiles.P t) (@OAI.NumberTheory.Transcendence.CurvePeriods.Bridge.Buffer L p)) a b → @Eq (@OAI.NumberTheory.Transcendence.CurvePeriods.Bridge.Buffer L p) (@Prod.snd (OAI.NumberTheory.Transcendence.CurvePeriods.Bridge.Tiles.P t) (@OAI.NumberTheory.Transcendence.CurvePeriods.Bridge.Buffer L p) a) (@Prod.snd (OAI.NumberTheory.Transcendence.CurvePeriods.Bridge.Tiles.P t) (@OAI.NumberTheory.Transcendence.CurvePeriods.Bridge.Buffer L p) b) :=
  fun (L : Nat) (t : OAI.NumberTheory.Transcendence.CurvePeriods.Bridge.Tiles) (p : OAI.NumberTheory.Transcendence.CurvePeriods.Pace L) ↦ ec20782_6214_1_77 L t p

theorem ec20782_6214_1_820 :
    ∀ (L : Nat) (t : OAI.NumberTheory.Transcendence.CurvePeriods.Bridge.Tiles) (p : OAI.NumberTheory.Transcendence.CurvePeriods.Pace L) (B : Type) (a b : Prod (@OAI.NumberTheory.Transcendence.CurvePeriods.Bridge.Tiles.Head L t p) B), @Eq (Prod (@OAI.NumberTheory.Transcendence.CurvePeriods.Bridge.Tiles.Head L t p) B) a b → @Eq (@OAI.NumberTheory.Transcendence.CurvePeriods.Bridge.Tiles.Head L t p) (@Prod.fst (@OAI.NumberTheory.Transcendence.CurvePeriods.Bridge.Tiles.Head L t p) B a) (@Prod.fst (@OAI.NumberTheory.Transcendence.CurvePeriods.Bridge.Tiles.Head L t p) B b) :=
  fun (L : Nat) (t : OAI.NumberTheory.Transcendence.CurvePeriods.Bridge.Tiles) (p : OAI.NumberTheory.Transcendence.CurvePeriods.Pace L) ↦ ec20782_6214_1_44 L t p

theorem ec20782_6214_1_828 :
    ∀ (L : Nat) (p : OAI.NumberTheory.Transcendence.CurvePeriods.Pace L) (Y : Type) (ec_h0 : Fintype Y) (B : Type) (a b : Prod (@OAI.NumberTheory.Transcendence.CurvePeriods.Bridge.Env L p Y ec_h0) B), @Eq (Prod (@OAI.NumberTheory.Transcendence.CurvePeriods.Bridge.Env L p Y ec_h0) B) a b → @Eq (@OAI.NumberTheory.Transcendence.CurvePeriods.Bridge.Env L p Y ec_h0) (@Prod.fst (@OAI.NumberTheory.Transcendence.CurvePeriods.Bridge.Env L p Y ec_h0) B a) (@Prod.fst (@OAI.NumberTheory.Transcendence.CurvePeriods.Bridge.Env L p Y ec_h0) B b) :=
  fun (L : Nat) (p : OAI.NumberTheory.Transcendence.CurvePeriods.Pace L) (Y : Type) (ec_h0 : Fintype Y) ↦ ec20782_6214_1_62 L p Y ec_h0

theorem ec20782_6214_1_831 :
    ∀ (L : Nat) (p : OAI.NumberTheory.Transcendence.CurvePeriods.Pace L) (Y : Type) (ec_h0 : Fintype Y) (B : Type) (a b : Prod (@OAI.NumberTheory.Transcendence.CurvePeriods.Bridge.Env L p Y ec_h0) B), @Eq (Prod (@OAI.NumberTheory.Transcendence.CurvePeriods.Bridge.Env L p Y ec_h0) B) a b → @Eq B (@Prod.snd (@OAI.NumberTheory.Transcendence.CurvePeriods.Bridge.Env L p Y ec_h0) B a) (@Prod.snd (@OAI.NumberTheory.Transcendence.CurvePeriods.Bridge.Env L p Y ec_h0) B b) :=
  fun (L : Nat) (p : OAI.NumberTheory.Transcendence.CurvePeriods.Pace L) (Y : Type) (ec_h0 : Fintype Y) ↦ ec20782_6214_1_65 L p Y ec_h0

theorem ec20782_6214_1_847 :
    ∀ (L : Nat) (p : OAI.NumberTheory.Transcendence.CurvePeriods.Pace L) (Y : Type) (ec_h0 : Fintype Y) (x221211 : @OAI.NumberTheory.Transcendence.CurvePeriods.Bridge.Env L p Y ec_h0), @Eq (@OAI.NumberTheory.Transcendence.CurvePeriods.Bridge.Env L p Y ec_h0) x221211 x221211 :=
  fun (L : Nat) (p : OAI.NumberTheory.Transcendence.CurvePeriods.Pace L) (Y : Type) (ec_h0 : Fintype Y) (x221211 : @OAI.NumberTheory.Transcendence.CurvePeriods.Bridge.Env L p Y ec_h0) ↦ ec20782_6214_1_834 L p Y ec_h0 x221211

theorem ec20782_6214_1_891 :
    ∀ (L : Nat) (t : OAI.NumberTheory.Transcendence.CurvePeriods.Bridge.Tiles) (p : OAI.NumberTheory.Transcendence.CurvePeriods.Pace L) (Y : Type) (ec_h0 : Fintype Y) (s : Nat) (ec_h3 : @NeZero Nat (@MulZeroClass.toZero Nat Nat.instMulZeroClass) (@OAI.NumberTheory.Transcendence.CurvePeriods.Bridge.M L p)) (a : OAI.NumberTheory.Transcendence.CurvePeriods.Shape.A (@OAI.NumberTheory.Transcendence.CurvePeriods.Bridge.Format L t p Y ec_h0 s ec_h3)), @Eq (OAI.NumberTheory.Transcendence.CurvePeriods.Bridge.Tiles.P t) (ec20782_6214_1_167 L t p Y ec_h0 s ec_h3 a) (ec20782_6214_1_167 L t p Y ec_h0 s ec_h3 a) :=
  fun (L : Nat) (t : OAI.NumberTheory.Transcendence.CurvePeriods.Bridge.Tiles) (p : OAI.NumberTheory.Transcendence.CurvePeriods.Pace L) (Y : Type) (ec_h0 : Fintype Y) (s : Nat) (ec_h3 : @NeZero Nat (@MulZeroClass.toZero Nat Nat.instMulZeroClass) (@OAI.NumberTheory.Transcendence.CurvePeriods.Bridge.M L p)) (a : OAI.NumberTheory.Transcendence.CurvePeriods.Shape.A (@OAI.NumberTheory.Transcendence.CurvePeriods.Bridge.Format L t p Y ec_h0 s ec_h3)) ↦ ec20782_6214_1_173 L t p Y ec_h0 s ec_h3 a

theorem ec20782_6214_1_897 :
    ∀ (L : Nat) (t : OAI.NumberTheory.Transcendence.CurvePeriods.Bridge.Tiles) (p : OAI.NumberTheory.Transcendence.CurvePeriods.Pace L) (x22121211 : OAI.NumberTheory.Transcendence.CurvePeriods.Bridge.Tiles.P t) (x22121212 : @OAI.NumberTheory.Transcendence.CurvePeriods.Bridge.Buffer L p) {y : Prod (OAI.NumberTheory.Transcendence.CurvePeriods.Bridge.Tiles.P t) (@OAI.NumberTheory.Transcendence.CurvePeriods.Bridge.Buffer L p)}, @Eq (OAI.NumberTheory.Transcendence.CurvePeriods.Bridge.Tiles.P t) (@Prod.fst (OAI.NumberTheory.Transcendence.CurvePeriods.Bridge.Tiles.P t) (@OAI.NumberTheory.Transcendence.CurvePeriods.Bridge.Buffer L p) (ec20782_6214_1_849 L t p x22121211 x22121212)) (@Prod.fst (OAI.NumberTheory.Transcendence.CurvePeriods.Bridge.Tiles.P t) (@OAI.NumberTheory.Transcendence.CurvePeriods.Bridge.Buffer L p) y) → @Eq (@OAI.NumberTheory.Transcendence.CurvePeriods.Bridge.Buffer L p) (@Prod.snd (OAI.NumberTheory.Transcendence.CurvePeriods.Bridge.Tiles.P t) (@OAI.NumberTheory.Transcendence.CurvePeriods.Bridge.Buffer L p) (ec20782_6214_1_849 L t p x22121211 x22121212)) (@Prod.snd (OAI.NumberTheory.Transcendence.CurvePeriods.Bridge.Tiles.P t) (@OAI.NumberTheory.Transcendence.CurvePeriods.Bridge.Buffer L p) y) → @Eq (Prod (OAI.NumberTheory.Transcendence.CurvePeriods.Bridge.Tiles.P t) (@OAI.NumberTheory.Transcendence.CurvePeriods.Bridge.Buffer L p)) (ec20782_6214_1_849 L t p x22121211 x22121212) y :=
  fun (L : Nat) (t : OAI.NumberTheory.Transcendence.CurvePeriods.Bridge.Tiles) (p : OAI.NumberTheory.Transcendence.CurvePeriods.Pace L) (x22121211 : OAI.NumberTheory.Transcendence.CurvePeriods.Bridge.Tiles.P t) (x22121212 : @OAI.NumberTheory.Transcendence.CurvePeriods.Bridge.Buffer L p) ↦ @ec20782_6214_1_809 L t p (ec20782_6214_1_849 L t p x22121211 x22121212)

theorem ec20782_6214_1_899 :
    ∀ (L : Nat) (t : OAI.NumberTheory.Transcendence.CurvePeriods.Bridge.Tiles) (p : OAI.NumberTheory.Transcendence.CurvePeriods.Pace L) (x2122211 : OAI.NumberTheory.Transcendence.CurvePeriods.Bridge.Tiles.P t) (x2122212 : @OAI.NumberTheory.Transcendence.CurvePeriods.Bridge.Buffer L p) {y : Prod (OAI.NumberTheory.Transcendence.CurvePeriods.Bridge.Tiles.P t) (@OAI.NumberTheory.Transcendence.CurvePeriods.Bridge.Buffer L p)}, @Eq (OAI.NumberTheory.Transcendence.CurvePeriods.Bridge.Tiles.P t) (@Prod.fst (OAI.NumberTheory.Transcendence.CurvePeriods.Bridge.Tiles.P t) (@OAI.NumberTheory.Transcendence.CurvePeriods.Bridge.Buffer L p) (ec20782_6214_1_865 L t p x2122211 x2122212)) (@Prod.fst (OAI.NumberTheory.Transcendence.CurvePeriods.Bridge.Tiles.P t) (@OAI.NumberTheory.Transcendence.CurvePeriods.Bridge.Buffer L p) y) → @Eq (@OAI.NumberTheory.Transcendence.CurvePeriods.Bridge.Buffer L p) (@Prod.snd (OAI.NumberTheory.Transcendence.CurvePeriods.Bridge.Tiles.P t) (@OAI.NumberTheory.Transcendence.CurvePeriods.Bridge.Buffer L p) (ec20782_6214_1_865 L t p x2122211 x2122212)) (@Prod.snd (OAI.NumberTheory.Transcendence.CurvePeriods.Bridge.Tiles.P t) (@OAI.NumberTheory.Transcendence.CurvePeriods.Bridge.Buffer L p) y) → @Eq (Prod (OAI.NumberTheory.Transcendence.CurvePeriods.Bridge.Tiles.P t) (@OAI.NumberTheory.Transcendence.CurvePeriods.Bridge.Buffer L p)) (ec20782_6214_1_865 L t p x2122211 x2122212) y :=
  fun (L : Nat) (t : OAI.NumberTheory.Transcendence.CurvePeriods.Bridge.Tiles) (p : OAI.NumberTheory.Transcendence.CurvePeriods.Pace L) (x2122211 : OAI.NumberTheory.Transcendence.CurvePeriods.Bridge.Tiles.P t) (x2122212 : @OAI.NumberTheory.Transcendence.CurvePeriods.Bridge.Buffer L p) ↦ @ec20782_6214_1_809 L t p (ec20782_6214_1_865 L t p x2122211 x2122212)

theorem ec20782_6214_1_902 :
    ∀ (L : Nat) (p : OAI.NumberTheory.Transcendence.CurvePeriods.Pace L) (Y : Type) (s : Nat) (x211 : OAI.NumberTheory.Transcendence.CurvePeriods.Shape.A (ec20782_6214_1_129 L p s)) (x : @OAI.NumberTheory.Transcendence.CurvePeriods.Bridge.K₀ L p Y) {b : Prop}, ec20782_6214_1_785 L p x211 (ec20782_6214_1_836 L p Y x) → b → And (ec20782_6214_1_785 L p x211 (ec20782_6214_1_836 L p Y x)) b :=
  fun (L : Nat) (p : OAI.NumberTheory.Transcendence.CurvePeriods.Pace L) (Y : Type) (s : Nat) (x211 : OAI.NumberTheory.Transcendence.CurvePeriods.Shape.A (ec20782_6214_1_129 L p s)) (x : @OAI.NumberTheory.Transcendence.CurvePeriods.Bridge.K₀ L p Y) ↦ @And.intro (ec20782_6214_1_785 L p x211 (ec20782_6214_1_836 L p Y x))

theorem ec20782_6214_1_903 :
    ∀ (L : Nat) (t : OAI.NumberTheory.Transcendence.CurvePeriods.Bridge.Tiles) (p : OAI.NumberTheory.Transcendence.CurvePeriods.Pace L) (x2122211 : OAI.NumberTheory.Transcendence.CurvePeriods.Bridge.Tiles.P t) (x2122212 : @OAI.NumberTheory.Transcendence.CurvePeriods.Bridge.Buffer L p) (b : Prod (OAI.NumberTheory.Transcendence.CurvePeriods.Bridge.Tiles.P t) (@OAI.NumberTheory.Transcendence.CurvePeriods.Bridge.Buffer L p)), @Eq (Prod (OAI.NumberTheory.Transcendence.CurvePeriods.Bridge.Tiles.P t) (@OAI.NumberTheory.Transcendence.CurvePeriods.Bridge.Buffer L p)) (ec20782_6214_1_865 L t p x2122211 x2122212) b → @Eq (@OAI.NumberTheory.Transcendence.CurvePeriods.Bridge.Buffer L p) (@Prod.snd (OAI.NumberTheory.Transcendence.CurvePeriods.Bridge.Tiles.P t) (@OAI.NumberTheory.Transcendence.CurvePeriods.Bridge.Buffer L p) (ec20782_6214_1_865 L t p x2122211 x2122212)) (@Prod.snd (OAI.NumberTheory.Transcendence.CurvePeriods.Bridge.Tiles.P t) (@OAI.NumberTheory.Transcendence.CurvePeriods.Bridge.Buffer L p) b) :=
  fun (L : Nat) (t : OAI.NumberTheory.Transcendence.CurvePeriods.Bridge.Tiles) (p : OAI.NumberTheory.Transcendence.CurvePeriods.Pace L) (x2122211 : OAI.NumberTheory.Transcendence.CurvePeriods.Bridge.Tiles.P t) (x2122212 : @OAI.NumberTheory.Transcendence.CurvePeriods.Bridge.Buffer L p) ↦ ec20782_6214_1_816 L t p (ec20782_6214_1_865 L t p x2122211 x2122212)

theorem ec20782_6214_1_904 :
    ∀ (L : Nat) (t : OAI.NumberTheory.Transcendence.CurvePeriods.Bridge.Tiles) (p : OAI.NumberTheory.Transcendence.CurvePeriods.Pace L) (x2122211 : OAI.NumberTheory.Transcendence.CurvePeriods.Bridge.Tiles.P t) (x2122212 : @OAI.NumberTheory.Transcendence.CurvePeriods.Bridge.Buffer L p) (b : Prod (OAI.NumberTheory.Transcendence.CurvePeriods.Bridge.Tiles.P t) (@OAI.NumberTheory.Transcendence.CurvePeriods.Bridge.Buffer L p)), @Eq (Prod (OAI.NumberTheory.Transcendence.CurvePeriods.Bridge.Tiles.P t) (@OAI.NumberTheory.Transcendence.CurvePeriods.Bridge.Buffer L p)) (ec20782_6214_1_865 L t p x2122211 x2122212) b → @Eq (OAI.NumberTheory.Transcendence.CurvePeriods.Bridge.Tiles.P t) (@Prod.fst (OAI.NumberTheory.Transcendence.CurvePeriods.Bridge.Tiles.P t) (@OAI.NumberTheory.Transcendence.CurvePeriods.Bridge.Buffer L p) (ec20782_6214_1_865 L t p x2122211 x2122212)) (@Prod.fst (OAI.NumberTheory.Transcendence.CurvePeriods.Bridge.Tiles.P t) (@OAI.NumberTheory.Transcendence.CurvePeriods.Bridge.Buffer L p) b) :=
  fun (L : Nat) (t : OAI.NumberTheory.Transcendence.CurvePeriods.Bridge.Tiles) (p : OAI.NumberTheory.Transcendence.CurvePeriods.Pace L) (x2122211 : OAI.NumberTheory.Transcendence.CurvePeriods.Bridge.Tiles.P t) (x2122212 : @OAI.NumberTheory.Transcendence.CurvePeriods.Bridge.Buffer L p) ↦ ec20782_6214_1_807 L t p (ec20782_6214_1_865 L t p x2122211 x2122212)

theorem ec20782_6214_1_921 :
    ∀ (L : Nat) (t : OAI.NumberTheory.Transcendence.CurvePeriods.Bridge.Tiles) (p : OAI.NumberTheory.Transcendence.CurvePeriods.Pace L) (x22121211 : OAI.NumberTheory.Transcendence.CurvePeriods.Bridge.Tiles.P t) (x22121212 : @OAI.NumberTheory.Transcendence.CurvePeriods.Bridge.Buffer L p) (x2212122 : OAI.NumberTheory.Transcendence.CurvePeriods.Bridge.Tiles.D t) {y : Prod (@OAI.NumberTheory.Transcendence.CurvePeriods.Bridge.Tiles.Head L t p) (OAI.NumberTheory.Transcendence.CurvePeriods.Bridge.Tiles.D t)}, @Eq (@OAI.NumberTheory.Transcendence.CurvePeriods.Bridge.Tiles.Head L t p) (@Prod.fst (@OAI.NumberTheory.Transcendence.CurvePeriods.Bridge.Tiles.Head L t p) (OAI.NumberTheory.Transcendence.CurvePeriods.Bridge.Tiles.D t) (ec20782_6214_1_909 L t p x22121211 x22121212 x2212122)) (@Prod.fst (@OAI.NumberTheory.Transcendence.CurvePeriods.Bridge.Tiles.Head L t p) (OAI.NumberTheory.Transcendence.CurvePeriods.Bridge.Tiles.D t) y) → @Eq (OAI.NumberTheory.Transcendence.CurvePeriods.Bridge.Tiles.D t) (@Prod.snd (@OAI.NumberTheory.Transcendence.CurvePeriods.Bridge.Tiles.Head L t p) (OAI.NumberTheory.Transcendence.CurvePeriods.Bridge.Tiles.D t) (ec20782_6214_1_909 L t p x22121211 x22121212 x2212122)) (@Prod.snd (@OAI.NumberTheory.Transcendence.CurvePeriods.Bridge.Tiles.Head L t p) (OAI.NumberTheory.Transcendence.CurvePeriods.Bridge.Tiles.D t) y) → @Eq (Prod (@OAI.NumberTheory.Transcendence.CurvePeriods.Bridge.Tiles.Head L t p) (OAI.NumberTheory.Transcendence.CurvePeriods.Bridge.Tiles.D t)) (ec20782_6214_1_909 L t p x22121211 x22121212 x2212122) y :=
  fun (L : Nat) (t : OAI.NumberTheory.Transcendence.CurvePeriods.Bridge.Tiles) (p : OAI.NumberTheory.Transcendence.CurvePeriods.Pace L) (x22121211 : OAI.NumberTheory.Transcendence.CurvePeriods.Bridge.Tiles.P t) (x22121212 : @OAI.NumberTheory.Transcendence.CurvePeriods.Bridge.Buffer L p) (x2212122 : OAI.NumberTheory.Transcendence.CurvePeriods.Bridge.Tiles.D t) ↦ @ec20782_6214_1_805 L t p (ec20782_6214_1_909 L t p x22121211 x22121212 x2212122)

theorem ec20782_6214_1_922 :
    ∀ (L : Nat) (t : OAI.NumberTheory.Transcendence.CurvePeriods.Bridge.Tiles) (p : OAI.NumberTheory.Transcendence.CurvePeriods.Pace L) (x2122211 : OAI.NumberTheory.Transcendence.CurvePeriods.Bridge.Tiles.P t) (x2122212 : @OAI.NumberTheory.Transcendence.CurvePeriods.Bridge.Buffer L p) (x212222 : OAI.NumberTheory.Transcendence.CurvePeriods.Bridge.Tiles.D t) {y : Prod (@OAI.NumberTheory.Transcendence.CurvePeriods.Bridge.Tiles.Head L t p) (OAI.NumberTheory.Transcendence.CurvePeriods.Bridge.Tiles.D t)}, @Eq (@OAI.NumberTheory.Transcendence.CurvePeriods.Bridge.Tiles.Head L t p) (@Prod.fst (@OAI.NumberTheory.Transcendence.CurvePeriods.Bridge.Tiles.Head L t p) (OAI.NumberTheory.Transcendence.CurvePeriods.Bridge.Tiles.D t) (ec20782_6214_1_908 L t p x2122211 x2122212 x212222)) (@Prod.fst (@OAI.NumberTheory.Transcendence.CurvePeriods.Bridge.Tiles.Head L t p) (OAI.NumberTheory.Transcendence.CurvePeriods.Bridge.Tiles.D t) y) → @Eq (OAI.NumberTheory.Transcendence.CurvePeriods.Bridge.Tiles.D t) (@Prod.snd (@OAI.NumberTheory.Transcendence.CurvePeriods.Bridge.Tiles.Head L t p) (OAI.NumberTheory.Transcendence.CurvePeriods.Bridge.Tiles.D t) (ec20782_6214_1_908 L t p x2122211 x2122212 x212222)) (@Prod.snd (@OAI.NumberTheory.Transcendence.CurvePeriods.Bridge.Tiles.Head L t p) (OAI.NumberTheory.Transcendence.CurvePeriods.Bridge.Tiles.D t) y) → @Eq (Prod (@OAI.NumberTheory.Transcendence.CurvePeriods.Bridge.Tiles.Head L t p) (OAI.NumberTheory.Transcendence.CurvePeriods.Bridge.Tiles.D t)) (ec20782_6214_1_908 L t p x2122211 x2122212 x212222) y :=
  fun (L : Nat) (t : OAI.NumberTheory.Transcendence.CurvePeriods.Bridge.Tiles) (p : OAI.NumberTheory.Transcendence.CurvePeriods.Pace L) (x2122211 : OAI.NumberTheory.Transcendence.CurvePeriods.Bridge.Tiles.P t) (x2122212 : @OAI.NumberTheory.Transcendence.CurvePeriods.Bridge.Buffer L p) (x212222 : OAI.NumberTheory.Transcendence.CurvePeriods.Bridge.Tiles.D t) ↦ @ec20782_6214_1_805 L t p (ec20782_6214_1_908 L t p x2122211 x2122212 x212222)

theorem ec20782_6214_1_923 :
    ∀ (L : Nat) (t : OAI.NumberTheory.Transcendence.CurvePeriods.Bridge.Tiles) (p : OAI.NumberTheory.Transcendence.CurvePeriods.Pace L) (x221222211 : OAI.NumberTheory.Transcendence.CurvePeriods.Bridge.Tiles.P t) (x221222212 : @OAI.NumberTheory.Transcendence.CurvePeriods.Bridge.Buffer L p) (x2222211 : OAI.NumberTheory.Transcendence.CurvePeriods.Bridge.Tiles.P t) (x2222212 : @OAI.NumberTheory.Transcendence.CurvePeriods.Bridge.Buffer L p), @Eq (OAI.NumberTheory.Transcendence.CurvePeriods.Bridge.Tiles.P t) (@Prod.fst (OAI.NumberTheory.Transcendence.CurvePeriods.Bridge.Tiles.P t) (@OAI.NumberTheory.Transcendence.CurvePeriods.Bridge.Buffer L p) (ec20782_6214_1_852 L t p x221222211 x221222212)) (@Prod.fst (OAI.NumberTheory.Transcendence.CurvePeriods.Bridge.Tiles.P t) (@OAI.NumberTheory.Transcendence.CurvePeriods.Bridge.Buffer L p) (ec20782_6214_1_862 L t p x2222211 x2222212)) → @Eq (@OAI.NumberTheory.Transcendence.CurvePeriods.Bridge.Buffer L p) (@Prod.snd (OAI.NumberTheory.Transcendence.CurvePeriods.Bridge.Tiles.P t) (@OAI.NumberTheory.Transcendence.CurvePeriods.Bridge.Buffer L p) (ec20782_6214_1_852 L t p x221222211 x221222212)) (@Prod.snd (OAI.NumberTheory.Transcendence.CurvePeriods.Bridge.Tiles.P t) (@OAI.NumberTheory.Transcendence.CurvePeriods.Bridge.Buffer L p) (ec20782_6214_1_862 L t p x2222211 x2222212)) → @Eq (Prod (OAI.NumberTheory.Transcendence.CurvePeriods.Bridge.Tiles.P t) (@OAI.NumberTheory.Transcendence.CurvePeriods.Bridge.Buffer L p)) (ec20782_6214_1_852 L t p x221222211 x221222212) (ec20782_6214_1_862 L t p x2222211 x2222212) :=
  fun (L : Nat) (t : OAI.NumberTheory.Transcendence.CurvePeriods.Bridge.Tiles) (p : OAI.NumberTheory.Transcendence.CurvePeriods.Pace L) (x221222211 : OAI.NumberTheory.Transcendence.CurvePeriods.Bridge.Tiles.P t) (x221222212 : @OAI.NumberTheory.Transcendence.CurvePeriods.Bridge.Buffer L p) (x2222211 : OAI.NumberTheory.Transcendence.CurvePeriods.Bridge.Tiles.P t) (x2222212 : @OAI.NumberTheory.Transcendence.CurvePeriods.Bridge.Buffer L p) ↦ @ec20782_6214_1_809 L t p (ec20782_6214_1_852 L t p x221222211 x221222212) (ec20782_6214_1_862 L t p x2222211 x2222212)

theorem ec20782_6214_1_924 :
    ∀ (L : Nat) (t : OAI.NumberTheory.Transcendence.CurvePeriods.Bridge.Tiles) (p : OAI.NumberTheory.Transcendence.CurvePeriods.Pace L) (x2122211 : OAI.NumberTheory.Transcendence.CurvePeriods.Bridge.Tiles.P t) (x2122212 : @OAI.NumberTheory.Transcendence.CurvePeriods.Bridge.Buffer L p) (x22121211 : OAI.NumberTheory.Transcendence.CurvePeriods.Bridge.Tiles.P t) (x22121212 : @OAI.NumberTheory.Transcendence.CurvePeriods.Bridge.Buffer L p), @Eq (OAI.NumberTheory.Transcendence.CurvePeriods.Bridge.Tiles.P t) (@Prod.fst (OAI.NumberTheory.Transcendence.CurvePeriods.Bridge.Tiles.P t) (@OAI.NumberTheory.Transcendence.CurvePeriods.Bridge.Buffer L p) (ec20782_6214_1_865 L t p x2122211 x2122212)) (@Prod.fst (OAI.NumberTheory.Transcendence.CurvePeriods.Bridge.Tiles.P t) (@OAI.NumberTheory.Transcendence.CurvePeriods.Bridge.Buffer L p) (ec20782_6214_1_849 L t p x22121211 x22121212)) → @Eq (@OAI.NumberTheory.Transcendence.CurvePeriods.Bridge.Buffer L p) (@Prod.snd (OAI.NumberTheory.Transcendence.CurvePeriods.Bridge.Tiles.P t) (@OAI.NumberTheory.Transcendence.CurvePeriods.Bridge.Buffer L p) (ec20782_6214_1_865 L t p x2122211 x2122212)) (@Prod.snd (OAI.NumberTheory.Transcendence.CurvePeriods.Bridge.Tiles.P t) (@OAI.NumberTheory.Transcendence.CurvePeriods.Bridge.Buffer L p) (ec20782_6214_1_849 L t p x22121211 x22121212)) → @Eq (Prod (OAI.NumberTheory.Transcendence.CurvePeriods.Bridge.Tiles.P t) (@OAI.NumberTheory.Transcendence.CurvePeriods.Bridge.Buffer L p)) (ec20782_6214_1_865 L t p x2122211 x2122212) (ec20782_6214_1_849 L t p x22121211 x22121212) :=
  fun (L : Nat) (t : OAI.NumberTheory.Transcendence.CurvePeriods.Bridge.Tiles) (p : OAI.NumberTheory.Transcendence.CurvePeriods.Pace L) (x2122211 : OAI.NumberTheory.Transcendence.CurvePeriods.Bridge.Tiles.P t) (x2122212 : @OAI.NumberTheory.Transcendence.CurvePeriods.Bridge.Buffer L p) (x22121211 : OAI.NumberTheory.Transcendence.CurvePeriods.Bridge.Tiles.P t) (x22121212 : @OAI.NumberTheory.Transcendence.CurvePeriods.Bridge.Buffer L p) ↦ @ec20782_6214_1_899 L t p x2122211 x2122212 (ec20782_6214_1_849 L t p x22121211 x22121212)

theorem ec20782_6214_1_925 :
    ∀ (L : Nat) (t : OAI.NumberTheory.Transcendence.CurvePeriods.Bridge.Tiles) (p : OAI.NumberTheory.Transcendence.CurvePeriods.Pace L) (x2122211 : OAI.NumberTheory.Transcendence.CurvePeriods.Bridge.Tiles.P t) (x2122212 : @OAI.NumberTheory.Transcendence.CurvePeriods.Bridge.Buffer L p) (x212222 : OAI.NumberTheory.Transcendence.CurvePeriods.Bridge.Tiles.D t) (b : Prod (@OAI.NumberTheory.Transcendence.CurvePeriods.Bridge.Tiles.Head L t p) (OAI.NumberTheory.Transcendence.CurvePeriods.Bridge.Tiles.D t)), @Eq (Prod (@OAI.NumberTheory.Transcendence.CurvePeriods.Bridge.Tiles.Head L t p) (OAI.NumberTheory.Transcendence.CurvePeriods.Bridge.Tiles.D t)) (ec20782_6214_1_908 L t p x2122211 x2122212 x212222) b → @Eq (@OAI.NumberTheory.Transcendence.CurvePeriods.Bridge.Tiles.Head L t p) (@Prod.fst (@OAI.NumberTheory.Transcendence.CurvePeriods.Bridge.Tiles.Head L t p) (OAI.NumberTheory.Transcendence.CurvePeriods.Bridge.Tiles.D t) (ec20782_6214_1_908 L t p x2122211 x2122212 x212222)) (@Prod.fst (@OAI.NumberTheory.Transcendence.CurvePeriods.Bridge.Tiles.Head L t p) (OAI.NumberTheory.Transcendence.CurvePeriods.Bridge.Tiles.D t) b) :=
  fun (L : Nat) (t : OAI.NumberTheory.Transcendence.CurvePeriods.Bridge.Tiles) (p : OAI.NumberTheory.Transcendence.CurvePeriods.Pace L) (x2122211 : OAI.NumberTheory.Transcendence.CurvePeriods.Bridge.Tiles.P t) (x2122212 : @OAI.NumberTheory.Transcendence.CurvePeriods.Bridge.Buffer L p) (x212222 : OAI.NumberTheory.Transcendence.CurvePeriods.Bridge.Tiles.D t) ↦ ec20782_6214_1_820 L t p (OAI.NumberTheory.Transcendence.CurvePeriods.Bridge.Tiles.D t) (ec20782_6214_1_908 L t p x2122211 x2122212 x212222)

theorem ec20782_6214_1_926 :
    ∀ (L : Nat) (t : OAI.NumberTheory.Transcendence.CurvePeriods.Bridge.Tiles) (p : OAI.NumberTheory.Transcendence.CurvePeriods.Pace L) (x2122211 : OAI.NumberTheory.Transcendence.CurvePeriods.Bridge.Tiles.P t) (x2122212 : @OAI.NumberTheory.Transcendence.CurvePeriods.Bridge.Buffer L p) (x212222 : OAI.NumberTheory.Transcendence.CurvePeriods.Bridge.Tiles.D t) (b : Prod (@OAI.NumberTheory.Transcendence.CurvePeriods.Bridge.Tiles.Head L t p) (OAI.NumberTheory.Transcendence.CurvePeriods.Bridge.Tiles.D t)), @Eq (Prod (@OAI.NumberTheory.Transcendence.CurvePeriods.Bridge.Tiles.Head L t p) (OAI.NumberTheory.Transcendence.CurvePeriods.Bridge.Tiles.D t)) (ec20782_6214_1_908 L t p x2122211 x2122212 x212222) b → @Eq (OAI.NumberTheory.Transcendence.CurvePeriods.Bridge.Tiles.D t) (@Prod.snd (@OAI.NumberTheory.Transcendence.CurvePeriods.Bridge.Tiles.Head L t p) (OAI.NumberTheory.Transcendence.CurvePeriods.Bridge.Tiles.D t) (ec20782_6214_1_908 L t p x2122211 x2122212 x212222)) (@Prod.snd (@OAI.NumberTheory.Transcendence.CurvePeriods.Bridge.Tiles.Head L t p) (OAI.NumberTheory.Transcendence.CurvePeriods.Bridge.Tiles.D t) b) :=
  fun (L : Nat) (t : OAI.NumberTheory.Transcendence.CurvePeriods.Bridge.Tiles) (p : OAI.NumberTheory.Transcendence.CurvePeriods.Pace L) (x2122211 : OAI.NumberTheory.Transcendence.CurvePeriods.Bridge.Tiles.P t) (x2122212 : @OAI.NumberTheory.Transcendence.CurvePeriods.Bridge.Buffer L p) (x212222 : OAI.NumberTheory.Transcendence.CurvePeriods.Bridge.Tiles.D t) ↦ ec20782_6214_1_804 L t p (OAI.NumberTheory.Transcendence.CurvePeriods.Bridge.Tiles.D t) (ec20782_6214_1_908 L t p x2122211 x2122212 x212222)

theorem ec20782_6214_1_931 :
    ∀ (L : Nat) (t : OAI.NumberTheory.Transcendence.CurvePeriods.Bridge.Tiles) (p : OAI.NumberTheory.Transcendence.CurvePeriods.Pace L) (Y : Type) (ec_h0 : Fintype Y) (s : Nat) (ec_h3 : @NeZero Nat (@MulZeroClass.toZero Nat Nat.instMulZeroClass) (@OAI.NumberTheory.Transcendence.CurvePeriods.Bridge.M L p)) (a : OAI.NumberTheory.Transcendence.CurvePeriods.Shape.A (@OAI.NumberTheory.Transcendence.CurvePeriods.Bridge.Format L t p Y ec_h0 s ec_h3)) (x2122211 : OAI.NumberTheory.Transcendence.CurvePeriods.Bridge.Tiles.P t) (x2122212 : @OAI.NumberTheory.Transcendence.CurvePeriods.Bridge.Buffer L p), @Eq (OAI.NumberTheory.Transcendence.CurvePeriods.Bridge.Tiles.P t) (@Prod.fst (OAI.NumberTheory.Transcendence.CurvePeriods.Bridge.Tiles.P t) (@OAI.NumberTheory.Transcendence.CurvePeriods.Bridge.Buffer L p) (ec20782_6214_1_865 L t p x2122211 x2122212)) (@Prod.fst (OAI.NumberTheory.Transcendence.CurvePeriods.Bridge.Tiles.P t) (@OAI.NumberTheory.Transcendence.CurvePeriods.Bridge.Buffer L p) (ec20782_6214_1_892 L t p Y ec_h0 s ec_h3 a)) → @Eq (@OAI.NumberTheory.Transcendence.CurvePeriods.Bridge.Buffer L p) (@Prod.snd (OAI.NumberTheory.Transcendence.CurvePeriods.Bridge.Tiles.P t) (@OAI.NumberTheory.Transcendence.CurvePeriods.Bridge.Buffer L p) (ec20782_6214_1_865 L t p x2122211 x2122212)) (@Prod.snd (OAI.NumberTheory.Transcendence.CurvePeriods.Bridge.Tiles.P t) (@OAI.NumberTheory.Transcendence.CurvePeriods.Bridge.Buffer L p) (ec20782_6214_1_892 L t p Y ec_h0 s ec_h3 a)) → @Eq (Prod (OAI.NumberTheory.Transcendence.CurvePeriods.Bridge.Tiles.P t) (@OAI.NumberTheory.Transcendence.CurvePeriods.Bridge.Buffer L p)) (ec20782_6214_1_865 L t p x2122211 x2122212) (ec20782_6214_1_892 L t p Y ec_h0 s ec_h3 a) :=
  fun (L : Nat) (t : OAI.NumberTheory.Transcendence.CurvePeriods.Bridge.Tiles) (p : OAI.NumberTheory.Transcendence.CurvePeriods.Pace L) (Y : Type) (ec_h0 : Fintype Y) (s : Nat) (ec_h3 : @NeZero Nat (@MulZeroClass.toZero Nat Nat.instMulZeroClass) (@OAI.NumberTheory.Transcendence.CurvePeriods.Bridge.M L p)) (a : OAI.NumberTheory.Transcendence.CurvePeriods.Shape.A (@OAI.NumberTheory.Transcendence.CurvePeriods.Bridge.Format L t p Y ec_h0 s ec_h3)) (x2122211 : OAI.NumberTheory.Transcendence.CurvePeriods.Bridge.Tiles.P t) (x2122212 : @OAI.NumberTheory.Transcendence.CurvePeriods.Bridge.Buffer L p) ↦ @ec20782_6214_1_899 L t p x2122211 x2122212 (ec20782_6214_1_892 L t p Y ec_h0 s ec_h3 a)

theorem ec20782_6214_1_939 :
    ∀ (L : Nat) (t : OAI.NumberTheory.Transcendence.CurvePeriods.Bridge.Tiles) (p : OAI.NumberTheory.Transcendence.CurvePeriods.Pace L) (x22121211 : OAI.NumberTheory.Transcendence.CurvePeriods.Bridge.Tiles.P t) (x22121212 : @OAI.NumberTheory.Transcendence.CurvePeriods.Bridge.Buffer L p), @Eq (Prod (OAI.NumberTheory.Transcendence.CurvePeriods.Bridge.Tiles.P t) (@OAI.NumberTheory.Transcendence.CurvePeriods.Bridge.Buffer L p)) (ec20782_6214_1_849 L t p x22121211 x22121212) (ec20782_6214_1_849 L t p x22121211 x22121212) :=
  fun (L : Nat) (t : OAI.NumberTheory.Transcendence.CurvePeriods.Bridge.Tiles) (p : OAI.NumberTheory.Transcendence.CurvePeriods.Pace L) (x22121211 : OAI.NumberTheory.Transcendence.CurvePeriods.Bridge.Tiles.P t) (x22121212 : @OAI.NumberTheory.Transcendence.CurvePeriods.Bridge.Buffer L p) ↦ @ec20782_6214_1_897 L t p x22121211 x22121212 (ec20782_6214_1_849 L t p x22121211 x22121212) (ec20782_6214_1_784 t x22121211) (ec20782_6214_1_811 L p x22121212)

theorem ec20782_6214_1_942 :
    ∀ (L : Nat) (t : OAI.NumberTheory.Transcendence.CurvePeriods.Bridge.Tiles) (p : OAI.NumberTheory.Transcendence.CurvePeriods.Pace L) (Y : Type) (ec_h0 : Fintype Y) (x221211 : @OAI.NumberTheory.Transcendence.CurvePeriods.Bridge.Env L p Y ec_h0) (x22121211 : OAI.NumberTheory.Transcendence.CurvePeriods.Bridge.Tiles.P t) (x22121212 : @OAI.NumberTheory.Transcendence.CurvePeriods.Bridge.Buffer L p) (x2212122 : OAI.NumberTheory.Transcendence.CurvePeriods.Bridge.Tiles.D t) {y : Prod (@OAI.NumberTheory.Transcendence.CurvePeriods.Bridge.Env L p Y ec_h0) (Prod (@OAI.NumberTheory.Transcendence.CurvePeriods.Bridge.Tiles.Head L t p) (OAI.NumberTheory.Transcendence.CurvePeriods.Bridge.Tiles.D t))}, @Eq (@OAI.NumberTheory.Transcendence.CurvePeriods.Bridge.Env L p Y ec_h0) (@Prod.fst (@OAI.NumberTheory.Transcendence.CurvePeriods.Bridge.Env L p Y ec_h0) (Prod (@OAI.NumberTheory.Transcendence.CurvePeriods.Bridge.Tiles.Head L t p) (OAI.NumberTheory.Transcendence.CurvePeriods.Bridge.Tiles.D t)) (ec20782_6214_1_929 L t p Y ec_h0 x221211 x22121211 x22121212 x2212122)) (@Prod.fst (@OAI.NumberTheory.Transcendence.CurvePeriods.Bridge.Env L p Y ec_h0) (Prod (@OAI.NumberTheory.Transcendence.CurvePeriods.Bridge.Tiles.Head L t p) (OAI.NumberTheory.Transcendence.CurvePeriods.Bridge.Tiles.D t)) y) → @Eq (Prod (@OAI.NumberTheory.Transcendence.CurvePeriods.Bridge.Tiles.Head L t p) (OAI.NumberTheory.Transcendence.CurvePeriods.Bridge.Tiles.D t)) (@Prod.snd (@OAI.NumberTheory.Transcendence.CurvePeriods.Bridge.Env L p Y ec_h0) (Prod (@OAI.NumberTheory.Transcendence.CurvePeriods.Bridge.Tiles.Head L t p) (OAI.NumberTheory.Transcendence.CurvePeriods.Bridge.Tiles.D t)) (ec20782_6214_1_929 L t p Y ec_h0 x221211 x22121211 x22121212 x2212122)) (@Prod.snd (@OAI.NumberTheory.Transcendence.CurvePeriods.Bridge.Env L p Y ec_h0) (Prod (@OAI.NumberTheory.Transcendence.CurvePeriods.Bridge.Tiles.Head L t p) (OAI.NumberTheory.Transcendence.CurvePeriods.Bridge.Tiles.D t)) y) → @Eq (Prod (@OAI.NumberTheory.Transcendence.CurvePeriods.Bridge.Env L p Y ec_h0) (Prod (@OAI.NumberTheory.Transcendence.CurvePeriods.Bridge.Tiles.Head L t p) (OAI.NumberTheory.Transcendence.CurvePeriods.Bridge.Tiles.D t))) (ec20782_6214_1_929 L t p Y ec_h0 x221211 x22121211 x22121212 x2212122) y :=
  fun (L : Nat) (t : OAI.NumberTheory.Transcendence.CurvePeriods.Bridge.Tiles) (p : OAI.NumberTheory.Transcendence.CurvePeriods.Pace L) (Y : Type) (ec_h0 : Fintype Y) (x221211 : @OAI.NumberTheory.Transcendence.CurvePeriods.Bridge.Env L p Y ec_h0) (x22121211 : OAI.NumberTheory.Transcendence.CurvePeriods.Bridge.Tiles.P t) (x22121212 : @OAI.NumberTheory.Transcendence.CurvePeriods.Bridge.Buffer L p) (x2212122 : OAI.NumberTheory.Transcendence.CurvePeriods.Bridge.Tiles.D t) ↦ @ec20782_6214_1_864 L t p Y ec_h0 (ec20782_6214_1_929 L t p Y ec_h0 x221211 x22121211 x22121212 x2212122)

theorem ec20782_6214_1_943 :
    ∀ (L : Nat) (t : OAI.NumberTheory.Transcendence.CurvePeriods.Bridge.Tiles) (p : OAI.NumberTheory.Transcendence.CurvePeriods.Pace L) (Y : Type) (ec_h0 : Fintype Y) (x21221 : @OAI.NumberTheory.Transcendence.CurvePeriods.Bridge.Env L p Y ec_h0) (x2122211 : OAI.NumberTheory.Transcendence.CurvePeriods.Bridge.Tiles.P t) (x2122212 : @OAI.NumberTheory.Transcendence.CurvePeriods.Bridge.Buffer L p) (x212222 : OAI.NumberTheory.Transcendence.CurvePeriods.Bridge.Tiles.D t) {y : Prod (@OAI.NumberTheory.Transcendence.CurvePeriods.Bridge.Env L p Y ec_h0) (Prod (@OAI.NumberTheory.Transcendence.CurvePeriods.Bridge.Tiles.Head L t p) (OAI.NumberTheory.Transcendence.CurvePeriods.Bridge.Tiles.D t))}, @Eq (@OAI.NumberTheory.Transcendence.CurvePeriods.Bridge.Env L p Y ec_h0) (@Prod.fst (@OAI.NumberTheory.Transcendence.CurvePeriods.Bridge.Env L p Y ec_h0) (Prod (@OAI.NumberTheory.Transcendence.CurvePeriods.Bridge.Tiles.Head L t p) (OAI.NumberTheory.Transcendence.CurvePeriods.Bridge.Tiles.D t)) (ec20782_6214_1_930 L t p Y ec_h0 x21221 x2122211 x2122212 x212222)) (@Prod.fst (@OAI.NumberTheory.Transcendence.CurvePeriods.Bridge.Env L p Y ec_h0) (Prod (@OAI.NumberTheory.Transcendence.CurvePeriods.Bridge.Tiles.Head L t p) (OAI.NumberTheory.Transcendence.CurvePeriods.Bridge.Tiles.D t)) y) → @Eq (Prod (@OAI.NumberTheory.Transcendence.CurvePeriods.Bridge.Tiles.Head L t p) (OAI.NumberTheory.Transcendence.CurvePeriods.Bridge.Tiles.D t)) (@Prod.snd (@OAI.NumberTheory.Transcendence.CurvePeriods.Bridge.Env L p Y ec_h0) (Prod (@OAI.NumberTheory.Transcendence.CurvePeriods.Bridge.Tiles.Head L t p) (OAI.NumberTheory.Transcendence.CurvePeriods.Bridge.Tiles.D t)) (ec20782_6214_1_930 L t p Y ec_h0 x21221 x2122211 x2122212 x212222)) (@Prod.snd (@OAI.NumberTheory.Transcendence.CurvePeriods.Bridge.Env L p Y ec_h0) (Prod (@OAI.NumberTheory.Transcendence.CurvePeriods.Bridge.Tiles.Head L t p) (OAI.NumberTheory.Transcendence.CurvePeriods.Bridge.Tiles.D t)) y) → @Eq (Prod (@OAI.NumberTheory.Transcendence.CurvePeriods.Bridge.Env L p Y ec_h0) (Prod (@OAI.NumberTheory.Transcendence.CurvePeriods.Bridge.Tiles.Head L t p) (OAI.NumberTheory.Transcendence.CurvePeriods.Bridge.Tiles.D t))) (ec20782_6214_1_930 L t p Y ec_h0 x21221 x2122211 x2122212 x212222) y :=
  fun (L : Nat) (t : OAI.NumberTheory.Transcendence.CurvePeriods.Bridge.Tiles) (p : OAI.NumberTheory.Transcendence.CurvePeriods.Pace L) (Y : Type) (ec_h0 : Fintype Y) (x21221 : @OAI.NumberTheory.Transcendence.CurvePeriods.Bridge.Env L p Y ec_h0) (x2122211 : OAI.NumberTheory.Transcendence.CurvePeriods.Bridge.Tiles.P t) (x2122212 : @OAI.NumberTheory.Transcendence.CurvePeriods.Bridge.Buffer L p) (x212222 : OAI.NumberTheory.Transcendence.CurvePeriods.Bridge.Tiles.D t) ↦ @ec20782_6214_1_864 L t p Y ec_h0 (ec20782_6214_1_930 L t p Y ec_h0 x21221 x2122211 x2122212 x212222)

theorem ec20782_6214_1_945 :
    ∀ (L : Nat) (t : OAI.NumberTheory.Transcendence.CurvePeriods.Bridge.Tiles) (p : OAI.NumberTheory.Transcendence.CurvePeriods.Pace L) (Y : Type) (ec_h0 : Fintype Y) (s : Nat) (ec_h3 : @NeZero Nat (@MulZeroClass.toZero Nat Nat.instMulZeroClass) (@OAI.NumberTheory.Transcendence.CurvePeriods.Bridge.M L p)) (a : OAI.NumberTheory.Transcendence.CurvePeriods.Shape.A (@OAI.NumberTheory.Transcendence.CurvePeriods.Bridge.Format L t p Y ec_h0 s ec_h3)) (x2121 : OAI.NumberTheory.Transcendence.CurvePeriods.Bridge.Tiles.D t) (x2122211 : OAI.NumberTheory.Transcendence.CurvePeriods.Bridge.Tiles.P t) (x2122212 : @OAI.NumberTheory.Transcendence.CurvePeriods.Bridge.Buffer L p) (x212222 : OAI.NumberTheory.Transcendence.CurvePeriods.Bridge.Tiles.D t), @Eq (@OAI.NumberTheory.Transcendence.CurvePeriods.Bridge.Tiles.Head L t p) (@Prod.fst (@OAI.NumberTheory.Transcendence.CurvePeriods.Bridge.Tiles.Head L t p) (OAI.NumberTheory.Transcendence.CurvePeriods.Bridge.Tiles.D t) (ec20782_6214_1_908 L t p x2122211 x2122212 x212222)) (@Prod.fst (@OAI.NumberTheory.Transcendence.CurvePeriods.Bridge.Tiles.Head L t p) (OAI.NumberTheory.Transcendence.CurvePeriods.Bridge.Tiles.D t) (ec20782_6214_1_901 L t p Y ec_h0 s ec_h3 a x2121)) → @Eq (OAI.NumberTheory.Transcendence.CurvePeriods.Bridge.Tiles.D t) (@Prod.snd (@OAI.NumberTheory.Transcendence.CurvePeriods.Bridge.Tiles.Head L t p) (OAI.NumberTheory.Transcendence.CurvePeriods.Bridge.Tiles.D t) (ec20782_6214_1_908 L t p x2122211 x2122212 x212222)) (@Prod.snd (@OAI.NumberTheory.Transcendence.CurvePeriods.Bridge.Tiles.Head L t p) (OAI.NumberTheory.Transcendence.CurvePeriods.Bridge.Tiles.D t) (ec20782_6214_1_901 L t p Y ec_h0 s ec_h3 a x2121)) → @Eq (Prod (@OAI.NumberTheory.Transcendence.CurvePeriods.Bridge.Tiles.Head L t p) (OAI.NumberTheory.Transcendence.CurvePeriods.Bridge.Tiles.D t)) (ec20782_6214_1_908 L t p x2122211 x2122212 x212222) (ec20782_6214_1_901 L t p Y ec_h0 s ec_h3 a x2121) :=
  fun (L : Nat) (t : OAI.NumberTheory.Transcendence.CurvePeriods.Bridge.Tiles) (p : OAI.NumberTheory.Transcendence.CurvePeriods.Pace L) (Y : Type) (ec_h0 : Fintype Y) (s : Nat) (ec_h3 : @NeZero Nat (@MulZeroClass.toZero Nat Nat.instMulZeroClass) (@OAI.NumberTheory.Transcendence.CurvePeriods.Bridge.M L p)) (a : OAI.NumberTheory.Transcendence.CurvePeriods.Shape.A (@OAI.NumberTheory.Transcendence.CurvePeriods.Bridge.Format L t p Y ec_h0 s ec_h3)) (x2121 : OAI.NumberTheory.Transcendence.CurvePeriods.Bridge.Tiles.D t) (x2122211 : OAI.NumberTheory.Transcendence.CurvePeriods.Bridge.Tiles.P t) (x2122212 : @OAI.NumberTheory.Transcendence.CurvePeriods.Bridge.Buffer L p) (x212222 : OAI.NumberTheory.Transcendence.CurvePeriods.Bridge.Tiles.D t) ↦ @ec20782_6214_1_922 L t p x2122211 x2122212 x212222 (ec20782_6214_1_901 L t p Y ec_h0 s ec_h3 a x2121)

theorem ec20782_6214_1_947 :
    ∀ (L : Nat) (t : OAI.NumberTheory.Transcendence.CurvePeriods.Bridge.Tiles) (p : OAI.NumberTheory.Transcendence.CurvePeriods.Pace L) (x2122211 : OAI.NumberTheory.Transcendence.CurvePeriods.Bridge.Tiles.P t) (x2122212 : @OAI.NumberTheory.Transcendence.CurvePeriods.Bridge.Buffer L p) (x212222 : OAI.NumberTheory.Transcendence.CurvePeriods.Bridge.Tiles.D t) (x22121211 : OAI.NumberTheory.Transcendence.CurvePeriods.Bridge.Tiles.P t) (x22121212 : @OAI.NumberTheory.Transcendence.CurvePeriods.Bridge.Buffer L p) (x2212122 : OAI.NumberTheory.Transcendence.CurvePeriods.Bridge.Tiles.D t), @Eq (@OAI.NumberTheory.Transcendence.CurvePeriods.Bridge.Tiles.Head L t p) (@Prod.fst (@OAI.NumberTheory.Transcendence.CurvePeriods.Bridge.Tiles.Head L t p) (OAI.NumberTheory.Transcendence.CurvePeriods.Bridge.Tiles.D t) (ec20782_6214_1_908 L t p x2122211 x2122212 x212222)) (@Prod.fst (@OAI.NumberTheory.Transcendence.CurvePeriods.Bridge.Tiles.Head L t p) (OAI.NumberTheory.Transcendence.CurvePeriods.Bridge.Tiles.D t) (ec20782_6214_1_909 L t p x22121211 x22121212 x2212122)) → @Eq (OAI.NumberTheory.Transcendence.CurvePeriods.Bridge.Tiles.D t) (@Prod.snd (@OAI.NumberTheory.Transcendence.CurvePeriods.Bridge.Tiles.Head L t p) (OAI.NumberTheory.Transcendence.CurvePeriods.Bridge.Tiles.D t) (ec20782_6214_1_908 L t p x2122211 x2122212 x212222)) (@Prod.snd (@OAI.NumberTheory.Transcendence.CurvePeriods.Bridge.Tiles.Head L t p) (OAI.NumberTheory.Transcendence.CurvePeriods.Bridge.Tiles.D t) (ec20782_6214_1_909 L t p x22121211 x22121212 x2212122)) → @Eq (Prod (@OAI.NumberTheory.Transcendence.CurvePeriods.Bridge.Tiles.Head L t p) (OAI.NumberTheory.Transcendence.CurvePeriods.Bridge.Tiles.D t)) (ec20782_6214_1_908 L t p x2122211 x2122212 x212222) (ec20782_6214_1_909 L t p x22121211 x22121212 x2212122) :=
  fun (L : Nat) (t : OAI.NumberTheory.Transcendence.CurvePeriods.Bridge.Tiles) (p : OAI.NumberTheory.Transcendence.CurvePeriods.Pace L) (x2122211 : OAI.NumberTheory.Transcendence.CurvePeriods.Bridge.Tiles.P t) (x2122212 : @OAI.NumberTheory.Transcendence.CurvePeriods.Bridge.Buffer L p) (x212222 : OAI.NumberTheory.Transcendence.CurvePeriods.Bridge.Tiles.D t) (x22121211 : OAI.NumberTheory.Transcendence.CurvePeriods.Bridge.Tiles.P t) (x22121212 : @OAI.NumberTheory.Transcendence.CurvePeriods.Bridge.Buffer L p) (x2212122 : OAI.NumberTheory.Transcendence.CurvePeriods.Bridge.Tiles.D t) ↦ @ec20782_6214_1_922 L t p x2122211 x2122212 x212222 (ec20782_6214_1_909 L t p x22121211 x22121212 x2212122)

theorem ec20782_6214_1_949 :
    ∀ (L : Nat) (t : OAI.NumberTheory.Transcendence.CurvePeriods.Bridge.Tiles) (p : OAI.NumberTheory.Transcendence.CurvePeriods.Pace L) (x221222211 : OAI.NumberTheory.Transcendence.CurvePeriods.Bridge.Tiles.P t) (x221222212 : @OAI.NumberTheory.Transcendence.CurvePeriods.Bridge.Buffer L p) (x22122222 : OAI.NumberTheory.Transcendence.CurvePeriods.Bridge.Tiles.Tracks t L) (x2222211 : OAI.NumberTheory.Transcendence.CurvePeriods.Bridge.Tiles.P t) (x2222212 : @OAI.NumberTheory.Transcendence.CurvePeriods.Bridge.Buffer L p) (x222222 : OAI.NumberTheory.Transcendence.CurvePeriods.Bridge.Tiles.Tracks t L), @Eq (@OAI.NumberTheory.Transcendence.CurvePeriods.Bridge.Tiles.Head L t p) (@Prod.fst (@OAI.NumberTheory.Transcendence.CurvePeriods.Bridge.Tiles.Head L t p) (OAI.NumberTheory.Transcendence.CurvePeriods.Bridge.Tiles.Tracks t L) (ec20782_6214_1_912 L t p x221222211 x221222212 x22122222)) (@Prod.fst (@OAI.NumberTheory.Transcendence.CurvePeriods.Bridge.Tiles.Head L t p) (OAI.NumberTheory.Transcendence.CurvePeriods.Bridge.Tiles.Tracks t L) (ec20782_6214_1_906 L t p x2222211 x2222212 x222222)) → @Eq (OAI.NumberTheory.Transcendence.CurvePeriods.Bridge.Tiles.Tracks t L) (@Prod.snd (@OAI.NumberTheory.Transcendence.CurvePeriods.Bridge.Tiles.Head L t p) (OAI.NumberTheory.Transcendence.CurvePeriods.Bridge.Tiles.Tracks t L) (ec20782_6214_1_912 L t p x221222211 x221222212 x22122222)) (@Prod.snd (@OAI.NumberTheory.Transcendence.CurvePeriods.Bridge.Tiles.Head L t p) (OAI.NumberTheory.Transcendence.CurvePeriods.Bridge.Tiles.Tracks t L) (ec20782_6214_1_906 L t p x2222211 x2222212 x222222)) → @Eq (Prod (@OAI.NumberTheory.Transcendence.CurvePeriods.Bridge.Tiles.Head L t p) (OAI.NumberTheory.Transcendence.CurvePeriods.Bridge.Tiles.Tracks t L)) (ec20782_6214_1_912 L t p x221222211 x221222212 x22122222) (ec20782_6214_1_906 L t p x2222211 x2222212 x222222) :=
  fun (L : Nat) (t : OAI.NumberTheory.Transcendence.CurvePeriods.Bridge.Tiles) (p : OAI.NumberTheory.Transcendence.CurvePeriods.Pace L) (x221222211 : OAI.NumberTheory.Transcendence.CurvePeriods.Bridge.Tiles.P t) (x221222212 : @OAI.NumberTheory.Transcendence.CurvePeriods.Bridge.Buffer L p) (x22122222 : OAI.NumberTheory.Transcendence.CurvePeriods.Bridge.Tiles.Tracks t L) (x2222211 : OAI.NumberTheory.Transcendence.CurvePeriods.Bridge.Tiles.P t) (x2222212 : @OAI.NumberTheory.Transcendence.CurvePeriods.Bridge.Buffer L p) (x222222 : OAI.NumberTheory.Transcendence.CurvePeriods.Bridge.Tiles.Tracks t L) ↦ @ec20782_6214_1_812 L t p (ec20782_6214_1_912 L t p x221222211 x221222212 x22122222) (ec20782_6214_1_906 L t p x2222211 x2222212 x222222)

theorem ec20782_6214_1_954 :
    ∀ (L : Nat) (t : OAI.NumberTheory.Transcendence.CurvePeriods.Bridge.Tiles) (p : OAI.NumberTheory.Transcendence.CurvePeriods.Pace L) (Y : Type) (ec_h0 : Fintype Y) (x21221 : @OAI.NumberTheory.Transcendence.CurvePeriods.Bridge.Env L p Y ec_h0) (x2122211 : OAI.NumberTheory.Transcendence.CurvePeriods.Bridge.Tiles.P t) (x2122212 : @OAI.NumberTheory.Transcendence.CurvePeriods.Bridge.Buffer L p) (x212222 : OAI.NumberTheory.Transcendence.CurvePeriods.Bridge.Tiles.D t) (b : Prod (@OAI.NumberTheory.Transcendence.CurvePeriods.Bridge.Env L p Y ec_h0) (Prod (@OAI.NumberTheory.Transcendence.CurvePeriods.Bridge.Tiles.Head L t p) (OAI.NumberTheory.Transcendence.CurvePeriods.Bridge.Tiles.D t))), @Eq (Prod (@OAI.NumberTheory.Transcendence.CurvePeriods.Bridge.Env L p Y ec_h0) (Prod (@OAI.NumberTheory.Transcendence.CurvePeriods.Bridge.Tiles.Head L t p) (OAI.NumberTheory.Transcendence.CurvePeriods.Bridge.Tiles.D t))) (ec20782_6214_1_930 L t p Y ec_h0 x21221 x2122211 x2122212 x212222) b → @Eq (Prod (@OAI.NumberTheory.Transcendence.CurvePeriods.Bridge.Tiles.Head L t p) (OAI.NumberTheory.Transcendence.CurvePeriods.Bridge.Tiles.D t)) (@Prod.snd (@OAI.NumberTheory.Transcendence.CurvePeriods.Bridge.Env L p Y ec_h0) (Prod (@OAI.NumberTheory.Transcendence.CurvePeriods.Bridge.Tiles.Head L t p) (OAI.NumberTheory.Transcendence.CurvePeriods.Bridge.Tiles.D t)) (ec20782_6214_1_930 L t p Y ec_h0 x21221 x2122211 x2122212 x212222)) (@Prod.snd (@OAI.NumberTheory.Transcendence.CurvePeriods.Bridge.Env L p Y ec_h0) (Prod (@OAI.NumberTheory.Transcendence.CurvePeriods.Bridge.Tiles.Head L t p) (OAI.NumberTheory.Transcendence.CurvePeriods.Bridge.Tiles.D t)) b) :=
  fun (L : Nat) (t : OAI.NumberTheory.Transcendence.CurvePeriods.Bridge.Tiles) (p : OAI.NumberTheory.Transcendence.CurvePeriods.Pace L) (Y : Type) (ec_h0 : Fintype Y) (x21221 : @OAI.NumberTheory.Transcendence.CurvePeriods.Bridge.Env L p Y ec_h0) (x2122211 : OAI.NumberTheory.Transcendence.CurvePeriods.Bridge.Tiles.P t) (x2122212 : @OAI.NumberTheory.Transcendence.CurvePeriods.Bridge.Buffer L p) (x212222 : OAI.NumberTheory.Transcendence.CurvePeriods.Bridge.Tiles.D t) ↦ ec20782_6214_1_831 L p Y ec_h0 (Prod (@OAI.NumberTheory.Transcendence.CurvePeriods.Bridge.Tiles.Head L t p) (OAI.NumberTheory.Transcendence.CurvePeriods.Bridge.Tiles.D t)) (ec20782_6214_1_930 L t p Y ec_h0 x21221 x2122211 x2122212 x212222)

theorem ec20782_6214_1_955 :
    ∀ (L : Nat) (t : OAI.NumberTheory.Transcendence.CurvePeriods.Bridge.Tiles) (p : OAI.NumberTheory.Transcendence.CurvePeriods.Pace L) (Y : Type) (ec_h0 : Fintype Y) (x21221 : @OAI.NumberTheory.Transcendence.CurvePeriods.Bridge.Env L p Y ec_h0) (x2122211 : OAI.NumberTheory.Transcendence.CurvePeriods.Bridge.Tiles.P t) (x2122212 : @OAI.NumberTheory.Transcendence.CurvePeriods.Bridge.Buffer L p) (x212222 : OAI.NumberTheory.Transcendence.CurvePeriods.Bridge.Tiles.D t) (b : Prod (@OAI.NumberTheory.Transcendence.CurvePeriods.Bridge.Env L p Y ec_h0) (Prod (@OAI.NumberTheory.Transcendence.CurvePeriods.Bridge.Tiles.Head L t p) (OAI.NumberTheory.Transcendence.CurvePeriods.Bridge.Tiles.D t))), @Eq (Prod (@OAI.NumberTheory.Transcendence.CurvePeriods.Bridge.Env L p Y ec_h0) (Prod (@OAI.NumberTheory.Transcendence.CurvePeriods.Bridge.Tiles.Head L t p) (OAI.NumberTheory.Transcendence.CurvePeriods.Bridge.Tiles.D t))) (ec20782_6214_1_930 L t p Y ec_h0 x21221 x2122211 x2122212 x212222) b → @Eq (@OAI.NumberTheory.Transcendence.CurvePeriods.Bridge.Env L p Y ec_h0) (@Prod.fst (@OAI.NumberTheory.Transcendence.CurvePeriods.Bridge.Env L p Y ec_h0) (Prod (@OAI.NumberTheory.Transcendence.CurvePeriods.Bridge.Tiles.Head L t p) (OAI.NumberTheory.Transcendence.CurvePeriods.Bridge.Tiles.D t)) (ec20782_6214_1_930 L t p Y ec_h0 x21221 x2122211 x2122212 x212222)) (@Prod.fst (@OAI.NumberTheory.Transcendence.CurvePeriods.Bridge.Env L p Y ec_h0) (Prod (@OAI.NumberTheory.Transcendence.CurvePeriods.Bridge.Tiles.Head L t p) (OAI.NumberTheory.Transcendence.CurvePeriods.Bridge.Tiles.D t)) b) :=
  fun (L : Nat) (t : OAI.NumberTheory.Transcendence.CurvePeriods.Bridge.Tiles) (p : OAI.NumberTheory.Transcendence.CurvePeriods.Pace L) (Y : Type) (ec_h0 : Fintype Y) (x21221 : @OAI.NumberTheory.Transcendence.CurvePeriods.Bridge.Env L p Y ec_h0) (x2122211 : OAI.NumberTheory.Transcendence.CurvePeriods.Bridge.Tiles.P t) (x2122212 : @OAI.NumberTheory.Transcendence.CurvePeriods.Bridge.Buffer L p) (x212222 : OAI.NumberTheory.Transcendence.CurvePeriods.Bridge.Tiles.D t) ↦ ec20782_6214_1_828 L p Y ec_h0 (Prod (@OAI.NumberTheory.Transcendence.CurvePeriods.Bridge.Tiles.Head L t p) (OAI.NumberTheory.Transcendence.CurvePeriods.Bridge.Tiles.D t)) (ec20782_6214_1_930 L t p Y ec_h0 x21221 x2122211 x2122212 x212222)

theorem ec20782_6214_1_957 :
    ∀ (L : Nat) (t : OAI.NumberTheory.Transcendence.CurvePeriods.Bridge.Tiles) (p : OAI.NumberTheory.Transcendence.CurvePeriods.Pace L) (Y : Type) (ec_h0 : Fintype Y) (x2212221 : @OAI.NumberTheory.Transcendence.CurvePeriods.Bridge.Env L p Y ec_h0) (x221222211 : OAI.NumberTheory.Transcendence.CurvePeriods.Bridge.Tiles.P t) (x221222212 : @OAI.NumberTheory.Transcendence.CurvePeriods.Bridge.Buffer L p) (x22122222 : OAI.NumberTheory.Transcendence.CurvePeriods.Bridge.Tiles.Tracks t L) (x22221 : @OAI.NumberTheory.Transcendence.CurvePeriods.Bridge.Env L p Y ec_h0) (x2222211 : OAI.NumberTheory.Transcendence.CurvePeriods.Bridge.Tiles.P t) (x2222212 : @OAI.NumberTheory.Transcendence.CurvePeriods.Bridge.Buffer L p) (x222222 : OAI.NumberTheory.Transcendence.CurvePeriods.Bridge.Tiles.Tracks t L), @Eq (@OAI.NumberTheory.Transcendence.CurvePeriods.Bridge.Env L p Y ec_h0) (@Prod.fst (@OAI.NumberTheory.Transcendence.CurvePeriods.Bridge.Env L p Y ec_h0) (@OAI.NumberTheory.Transcendence.CurvePeriods.Bridge.Tiles.Deck L t p) (ec20782_6214_1_927 L t p Y ec_h0 x2212221 x221222211 x221222212 x22122222)) (@Prod.fst (@OAI.NumberTheory.Transcendence.CurvePeriods.Bridge.Env L p Y ec_h0) (@OAI.NumberTheory.Transcendence.CurvePeriods.Bridge.Tiles.Deck L t p) (ec20782_6214_1_928 L t p Y ec_h0 x22221 x2222211 x2222212 x222222)) → @Eq (@OAI.NumberTheory.Transcendence.CurvePeriods.Bridge.Tiles.Deck L t p) (@Prod.snd (@OAI.NumberTheory.Transcendence.CurvePeriods.Bridge.Env L p Y ec_h0) (@OAI.NumberTheory.Transcendence.CurvePeriods.Bridge.Tiles.Deck L t p) (ec20782_6214_1_927 L t p Y ec_h0 x2212221 x221222211 x221222212 x22122222)) (@Prod.snd (@OAI.NumberTheory.Transcendence.CurvePeriods.Bridge.Env L p Y ec_h0) (@OAI.NumberTheory.Transcendence.CurvePeriods.Bridge.Tiles.Deck L t p) (ec20782_6214_1_928 L t p Y ec_h0 x22221 x2222211 x2222212 x222222)) → @Eq (Prod (@OAI.NumberTheory.Transcendence.CurvePeriods.Bridge.Env L p Y ec_h0) (@OAI.NumberTheory.Transcendence.CurvePeriods.Bridge.Tiles.Deck L t p)) (ec20782_6214_1_927 L t p Y ec_h0 x2212221 x221222211 x221222212 x22122222) (ec20782_6214_1_928 L t p Y ec_h0 x22221 x2222211 x2222212 x222222) :=
  fun (L : Nat) (t : OAI.NumberTheory.Transcendence.CurvePeriods.Bridge.Tiles) (p : OAI.NumberTheory.Transcendence.CurvePeriods.Pace L) (Y : Type) (ec_h0 : Fintype Y) (x2212221 : @OAI.NumberTheory.Transcendence.CurvePeriods.Bridge.Env L p Y ec_h0) (x221222211 : OAI.NumberTheory.Transcendence.CurvePeriods.Bridge.Tiles.P t) (x221222212 : @OAI.NumberTheory.Transcendence.CurvePeriods.Bridge.Buffer L p) (x22122222 : OAI.NumberTheory.Transcendence.CurvePeriods.Bridge.Tiles.Tracks t L) (x22221 : @OAI.NumberTheory.Transcendence.CurvePeriods.Bridge.Env L p Y ec_h0) (x2222211 : OAI.NumberTheory.Transcendence.CurvePeriods.Bridge.Tiles.P t) (x2222212 : @OAI.NumberTheory.Transcendence.CurvePeriods.Bridge.Buffer L p) (x222222 : OAI.NumberTheory.Transcendence.CurvePeriods.Bridge.Tiles.Tracks t L) ↦ @ec20782_6214_1_858 L t p Y ec_h0 (ec20782_6214_1_927 L t p Y ec_h0 x2212221 x221222211 x221222212 x22122222) (ec20782_6214_1_928 L t p Y ec_h0 x22221 x2222211 x2222212 x222222)

theorem ec20782_6214_1_958 :
    ∀ (L : Nat) (t : OAI.NumberTheory.Transcendence.CurvePeriods.Bridge.Tiles) (p : OAI.NumberTheory.Transcendence.CurvePeriods.Pace L) (Y : Type) (ec_h0 : Fintype Y) (x221211 : @OAI.NumberTheory.Transcendence.CurvePeriods.Bridge.Env L p Y ec_h0) (x22121211 : OAI.NumberTheory.Transcendence.CurvePeriods.Bridge.Tiles.P t) (x22121212 : @OAI.NumberTheory.Transcendence.CurvePeriods.Bridge.Buffer L p) (x2212122 : OAI.NumberTheory.Transcendence.CurvePeriods.Bridge.Tiles.D t) {b : Prop}, ec20782_6214_1_940 L t p Y ec_h0 x221211 x22121211 x22121212 x2212122 (ec20782_6214_1_929 L t p Y ec_h0 x221211 x22121211 x22121212 x2212122) → b → And (ec20782_6214_1_940 L t p Y ec_h0 x221211 x22121211 x22121212 x2212122 (ec20782_6214_1_929 L t p Y ec_h0 x221211 x22121211 x22121212 x2212122)) b :=
  fun (L : Nat) (t : OAI.NumberTheory.Transcendence.CurvePeriods.Bridge.Tiles) (p : OAI.NumberTheory.Transcendence.CurvePeriods.Pace L) (Y : Type) (ec_h0 : Fintype Y) (x221211 : @OAI.NumberTheory.Transcendence.CurvePeriods.Bridge.Env L p Y ec_h0) (x22121211 : OAI.NumberTheory.Transcendence.CurvePeriods.Bridge.Tiles.P t) (x22121212 : @OAI.NumberTheory.Transcendence.CurvePeriods.Bridge.Buffer L p) (x2212122 : OAI.NumberTheory.Transcendence.CurvePeriods.Bridge.Tiles.D t) ↦ @And.intro (ec20782_6214_1_940 L t p Y ec_h0 x221211 x22121211 x22121212 x2212122 (ec20782_6214_1_929 L t p Y ec_h0 x221211 x22121211 x22121212 x2212122))

theorem ec20782_6214_1_965 :
    ∀ (L : Nat) (t : OAI.NumberTheory.Transcendence.CurvePeriods.Bridge.Tiles) (p : OAI.NumberTheory.Transcendence.CurvePeriods.Pace L) (Y : Type) (ec_h0 : Fintype Y) (s : Nat) (ec_h3 : @NeZero Nat (@MulZeroClass.toZero Nat Nat.instMulZeroClass) (@OAI.NumberTheory.Transcendence.CurvePeriods.Bridge.M L p)) (a : OAI.NumberTheory.Transcendence.CurvePeriods.Shape.A (@OAI.NumberTheory.Transcendence.CurvePeriods.Bridge.Format L t p Y ec_h0 s ec_h3)) (x121 : OAI.NumberTheory.Transcendence.CurvePeriods.Bridge.Tiles.D t) (x1221 : OAI.NumberTheory.Transcendence.CurvePeriods.Bridge.Tiles.P t) (x1222 : OAI.NumberTheory.Transcendence.CurvePeriods.Bridge.Tiles.Rest t L) (x211 : OAI.NumberTheory.Transcendence.CurvePeriods.Shape.A (ec20782_6214_1_129 L p s)) (x2121 : OAI.NumberTheory.Transcendence.CurvePeriods.Bridge.Tiles.D t) (x21221 : @OAI.NumberTheory.Transcendence.CurvePeriods.Bridge.Env L p Y ec_h0) (x2122211 : OAI.NumberTheory.Transcendence.CurvePeriods.Bridge.Tiles.P t) (x2122212 : @OAI.NumberTheory.Transcendence.CurvePeriods.Bridge.Buffer L p) (x212222 : OAI.NumberTheory.Transcendence.CurvePeriods.Bridge.Tiles.D t) (x2211 : OAI.NumberTheory.Transcendence.CurvePeriods.Shape.B (ec20782_6214_1_129 L p s)) (x221211 : @OAI.NumberTheory.Transcendence.CurvePeriods.Bridge.Env L p Y ec_h0) (x22121211 : OAI.NumberTheory.Transcendence.CurvePeriods.Bridge.Tiles.P t) (x22121212 : @OAI.NumberTheory.Transcendence.CurvePeriods.Bridge.Buffer L p) (x2212122 : OAI.NumberTheory.Transcendence.CurvePeriods.Bridge.Tiles.D t) (x2212211 : OAI.NumberTheory.Transcendence.CurvePeriods.Bridge.Tiles.P t) (x2212212 : OAI.NumberTheory.Transcendence.CurvePeriods.Bridge.Tiles.Rest t L) (x2212221 : @OAI.NumberTheory.Transcendence.CurvePeriods.Bridge.Env L p Y ec_h0) (x221222211 : OAI.NumberTheory.Transcendence.CurvePeriods.Bridge.Tiles.P t) (x221222212 : @OAI.NumberTheory.Transcendence.CurvePeriods.Bridge.Buffer L p) (x22122222 : OAI.NumberTheory.Transcendence.CurvePeriods.Bridge.Tiles.Tracks t L) (x2221 : OAI.NumberTheory.Transcendence.CurvePeriods.Shape.C (ec20782_6214_1_129 L p s)) (x22221 : @OAI.NumberTheory.Transcendence.CurvePeriods.Bridge.Env L p Y ec_h0) (x2222211 : OAI.NumberTheory.Transcendence.CurvePeriods.Bridge.Tiles.P t) (x2222212 : @OAI.NumberTheory.Transcendence.CurvePeriods.Bridge.Buffer L p) (x222222 : OAI.NumberTheory.Transcendence.CurvePeriods.Bridge.Tiles.Tracks t L) (x : @OAI.NumberTheory.Transcendence.CurvePeriods.Bridge.K₀ L p Y), And (ec20782_6214_1_110 L p (ec20782_6214_1_150 L t p Y ec_h0 (ec20782_6214_1_197 L t p Y ec_h0 s (ec20782_6214_1_201 L t p Y ec_h0 s (ec20782_6214_1_220 L t p Y ec_h0 s (ec20782_6214_1_215 L t p Y ec_h0 s (ec20782_6214_1_76 L t x121 (ec20782_6214_1_80 L t x1221 x1222))) (ec20782_6214_1_218 L t p Y ec_h0 s (ec20782_6214_1_212 L t p Y ec_h0 s x211 (ec20782_6214_1_102 L t p Y ec_h0 x2121 (ec20782_6214_1_125 L t p Y ec_h0 x21221 (ec20782_6214_1_91 L t p (ec20782_6214_1_69 L t p x2122211 x2122212) x212222)))) (ec20782_6214_1_217 L t p Y ec_h0 s (ec20782_6214_1_213 L t p Y ec_h0 s x2211 (ec20782_6214_1_135 L t p Y ec_h0 (ec20782_6214_1_125 L t p Y ec_h0 x221211 (ec20782_6214_1_91 L t p (ec20782_6214_1_69 L t p x22121211 x22121212) x2212122)) (ec20782_6214_1_108 L t p Y ec_h0 (ec20782_6214_1_80 L t x2212211 x2212212) (ec20782_6214_1_106 L t p Y ec_h0 x2212221 (ec20782_6214_1_95 L t p (ec20782_6214_1_69 L t p x221222211 x221222212) x22122222))))) (ec20782_6214_1_214 L t p Y ec_h0 s x2221 (ec20782_6214_1_106 L t p Y ec_h0 x22221 (ec20782_6214_1_95 L t p (ec20782_6214_1_69 L t p x2222211 x2222212) x222222))))))))) (ec20782_6214_1_39 L p Y x)) (ec20782_6214_1_87 L t p Y ec_h0 (ec20782_6214_1_100 L t p Y ec_h0 (ec20782_6214_1_147 L t p Y ec_h0 (ec20782_6214_1_197 L t p Y ec_h0 s (ec20782_6214_1_201 L t p Y ec_h0 s (ec20782_6214_1_220 L t p Y ec_h0 s (ec20782_6214_1_215 L t p Y ec_h0 s (ec20782_6214_1_76 L t x121 (ec20782_6214_1_80 L t x1221 x1222))) (ec20782_6214_1_218 L t p Y ec_h0 s (ec20782_6214_1_212 L t p Y ec_h0 s x211 (ec20782_6214_1_102 L t p Y ec_h0 x2121 (ec20782_6214_1_125 L t p Y ec_h0 x21221 (ec20782_6214_1_91 L t p (ec20782_6214_1_69 L t p x2122211 x2122212) x212222)))) (ec20782_6214_1_217 L t p Y ec_h0 s (ec20782_6214_1_213 L t p Y ec_h0 s x2211 (ec20782_6214_1_135 L t p Y ec_h0 (ec20782_6214_1_125 L t p Y ec_h0 x221211 (ec20782_6214_1_91 L t p (ec20782_6214_1_69 L t p x22121211 x22121212) x2212122)) (ec20782_6214_1_108 L t p Y ec_h0 (ec20782_6214_1_80 L t x2212211 x2212212) (ec20782_6214_1_106 L t p Y ec_h0 x2212221 (ec20782_6214_1_95 L t p (ec20782_6214_1_69 L t p x221222211 x221222212) x22122222))))) (ec20782_6214_1_214 L t p Y ec_h0 s x2221 (ec20782_6214_1_106 L t p Y ec_h0 x22221 (ec20782_6214_1_95 L t p (ec20782_6214_1_69 L t p x2222211 x2222212) x222222)))))))))) (ec20782_6214_1_125 L t p Y ec_h0 (ec20782_6214_1_52 L p Y ec_h0 x) (ec20782_6214_1_169 L t p Y ec_h0 s ec_h3 a (ec20782_6214_1_97 L t p Y ec_h0 (ec20782_6214_1_147 L t p Y ec_h0 (ec20782_6214_1_197 L t p Y ec_h0 s (ec20782_6214_1_201 L t p Y ec_h0 s (ec20782_6214_1_220 L t p Y ec_h0 s (ec20782_6214_1_215 L t p Y ec_h0 s (ec20782_6214_1_76 L t x121 (ec20782_6214_1_80 L t x1221 x1222))) (ec20782_6214_1_218 L t p Y ec_h0 s (ec20782_6214_1_212 L t p Y ec_h0 s x211 (ec20782_6214_1_102 L t p Y ec_h0 x2121 (ec20782_6214_1_125 L t p Y ec_h0 x21221 (ec20782_6214_1_91 L t p (ec20782_6214_1_69 L t p x2122211 x2122212) x212222)))) (ec20782_6214_1_217 L t p Y ec_h0 s (ec20782_6214_1_213 L t p Y ec_h0 s x2211 (ec20782_6214_1_135 L t p Y ec_h0 (ec20782_6214_1_125 L t p Y ec_h0 x221211 (ec20782_6214_1_91 L t p (ec20782_6214_1_69 L t p x22121211 x22121212) x2212122)) (ec20782_6214_1_108 L t p Y ec_h0 (ec20782_6214_1_80 L t x2212211 x2212212) (ec20782_6214_1_106 L t p Y ec_h0 x2212221 (ec20782_6214_1_95 L t p (ec20782_6214_1_69 L t p x221222211 x221222212) x22122222))))) (ec20782_6214_1_214 L t p Y ec_h0 s x2221 (ec20782_6214_1_106 L t p Y ec_h0 x22221 (ec20782_6214_1_95 L t p (ec20782_6214_1_69 L t p x2222211 x2222212) x222222))))))))))))) → ec20782_6214_1_941 L t p Y ec_h0 x21221 x2122211 x2122212 x212222 (ec20782_6214_1_934 L t p Y ec_h0 s ec_h3 a x2121 x) :=
  fun (L : Nat) (t : OAI.NumberTheory.Transcendence.CurvePeriods.Bridge.Tiles) (p : OAI.NumberTheory.Transcendence.CurvePeriods.Pace L) (Y : Type) (ec_h0 : Fintype Y) (s : Nat) (ec_h3 : @NeZero Nat (@MulZeroClass.toZero Nat Nat.instMulZeroClass) (@OAI.NumberTheory.Transcendence.CurvePeriods.Bridge.M L p)) (a : OAI.NumberTheory.Transcendence.CurvePeriods.Shape.A (@OAI.NumberTheory.Transcendence.CurvePeriods.Bridge.Format L t p Y ec_h0 s ec_h3)) (x121 : OAI.NumberTheory.Transcendence.CurvePeriods.Bridge.Tiles.D t) (x1221 : OAI.NumberTheory.Transcendence.CurvePeriods.Bridge.Tiles.P t) (x1222 : OAI.NumberTheory.Transcendence.CurvePeriods.Bridge.Tiles.Rest t L) (x211 : OAI.NumberTheory.Transcendence.CurvePeriods.Shape.A (ec20782_6214_1_129 L p s)) (x2121 : OAI.NumberTheory.Transcendence.CurvePeriods.Bridge.Tiles.D t) (x21221 : @OAI.NumberTheory.Transcendence.CurvePeriods.Bridge.Env L p Y ec_h0) (x2122211 : OAI.NumberTheory.Transcendence.CurvePeriods.Bridge.Tiles.P t) (x2122212 : @OAI.NumberTheory.Transcendence.CurvePeriods.Bridge.Buffer L p) (x212222 : OAI.NumberTheory.Transcendence.CurvePeriods.Bridge.Tiles.D t) (x2211 : OAI.NumberTheory.Transcendence.CurvePeriods.Shape.B (ec20782_6214_1_129 L p s)) (x221211 : @OAI.NumberTheory.Transcendence.CurvePeriods.Bridge.Env L p Y ec_h0) (x22121211 : OAI.NumberTheory.Transcendence.CurvePeriods.Bridge.Tiles.P t) (x22121212 : @OAI.NumberTheory.Transcendence.CurvePeriods.Bridge.Buffer L p) (x2212122 : OAI.NumberTheory.Transcendence.CurvePeriods.Bridge.Tiles.D t) (x2212211 : OAI.NumberTheory.Transcendence.CurvePeriods.Bridge.Tiles.P t) (x2212212 : OAI.NumberTheory.Transcendence.CurvePeriods.Bridge.Tiles.Rest t L) (x2212221 : @OAI.NumberTheory.Transcendence.CurvePeriods.Bridge.Env L p Y ec_h0) (x221222211 : OAI.NumberTheory.Transcendence.CurvePeriods.Bridge.Tiles.P t) (x221222212 : @OAI.NumberTheory.Transcendence.CurvePeriods.Bridge.Buffer L p) (x22122222 : OAI.NumberTheory.Transcendence.CurvePeriods.Bridge.Tiles.Tracks t L) (x2221 : OAI.NumberTheory.Transcendence.CurvePeriods.Shape.C (ec20782_6214_1_129 L p s)) (x22221 : @OAI.NumberTheory.Transcendence.CurvePeriods.Bridge.Env L p Y ec_h0) (x2222211 : OAI.NumberTheory.Transcendence.CurvePeriods.Bridge.Tiles.P t) (x2222212 : @OAI.NumberTheory.Transcendence.CurvePeriods.Bridge.Buffer L p) (x222222 : OAI.NumberTheory.Transcendence.CurvePeriods.Bridge.Tiles.Tracks t L) (x : @OAI.NumberTheory.Transcendence.CurvePeriods.Bridge.K₀ L p Y) (h : And (ec20782_6214_1_110 L p (ec20782_6214_1_150 L t p Y ec_h0 (ec20782_6214_1_197 L t p Y ec_h0 s (ec20782_6214_1_201 L t p Y ec_h0 s (ec20782_6214_1_220 L t p Y ec_h0 s (ec20782_6214_1_215 L t p Y ec_h0 s (ec20782_6214_1_76 L t x121 (ec20782_6214_1_80 L t x1221 x1222))) (ec20782_6214_1_218 L t p Y ec_h0 s (ec20782_6214_1_212 L t p Y ec_h0 s x211 (ec20782_6214_1_102 L t p Y ec_h0 x2121 (ec20782_6214_1_125 L t p Y ec_h0 x21221 (ec20782_6214_1_91 L t p (ec20782_6214_1_69 L t p x2122211 x2122212) x212222)))) (ec20782_6214_1_217 L t p Y ec_h0 s (ec20782_6214_1_213 L t p Y ec_h0 s x2211 (ec20782_6214_1_135 L t p Y ec_h0 (ec20782_6214_1_125 L t p Y ec_h0 x221211 (ec20782_6214_1_91 L t p (ec20782_6214_1_69 L t p x22121211 x22121212) x2212122)) (ec20782_6214_1_108 L t p Y ec_h0 (ec20782_6214_1_80 L t x2212211 x2212212) (ec20782_6214_1_106 L t p Y ec_h0 x2212221 (ec20782_6214_1_95 L t p (ec20782_6214_1_69 L t p x221222211 x221222212) x22122222))))) (ec20782_6214_1_214 L t p Y ec_h0 s x2221 (ec20782_6214_1_106 L t p Y ec_h0 x22221 (ec20782_6214_1_95 L t p (ec20782_6214_1_69 L t p x2222211 x2222212) x222222))))))))) (ec20782_6214_1_39 L p Y x)) (ec20782_6214_1_87 L t p Y ec_h0 (ec20782_6214_1_100 L t p Y ec_h0 (ec20782_6214_1_147 L t p Y ec_h0 (ec20782_6214_1_197 L t p Y ec_h0 s (ec20782_6214_1_201 L t p Y ec_h0 s (ec20782_6214_1_220 L t p Y ec_h0 s (ec20782_6214_1_215 L t p Y ec_h0 s (ec20782_6214_1_76 L t x121 (ec20782_6214_1_80 L t x1221 x1222))) (ec20782_6214_1_218 L t p Y ec_h0 s (ec20782_6214_1_212 L t p Y ec_h0 s x211 (ec20782_6214_1_102 L t p Y ec_h0 x2121 (ec20782_6214_1_125 L t p Y ec_h0 x21221 (ec20782_6214_1_91 L t p (ec20782_6214_1_69 L t p x2122211 x2122212) x212222)))) (ec20782_6214_1_217 L t p Y ec_h0 s (ec20782_6214_1_213 L t p Y ec_h0 s x2211 (ec20782_6214_1_135 L t p Y ec_h0 (ec20782_6214_1_125 L t p Y ec_h0 x221211 (ec20782_6214_1_91 L t p (ec20782_6214_1_69 L t p x22121211 x22121212) x2212122)) (ec20782_6214_1_108 L t p Y ec_h0 (ec20782_6214_1_80 L t x2212211 x2212212) (ec20782_6214_1_106 L t p Y ec_h0 x2212221 (ec20782_6214_1_95 L t p (ec20782_6214_1_69 L t p x221222211 x221222212) x22122222))))) (ec20782_6214_1_214 L t p Y ec_h0 s x2221 (ec20782_6214_1_106 L t p Y ec_h0 x22221 (ec20782_6214_1_95 L t p (ec20782_6214_1_69 L t p x2222211 x2222212) x222222)))))))))) (ec20782_6214_1_125 L t p Y ec_h0 (ec20782_6214_1_52 L p Y ec_h0 x) (ec20782_6214_1_169 L t p Y ec_h0 s ec_h3 a (ec20782_6214_1_97 L t p Y ec_h0 (ec20782_6214_1_147 L t p Y ec_h0 (ec20782_6214_1_197 L t p Y ec_h0 s (ec20782_6214_1_201 L t p Y ec_h0 s (ec20782_6214_1_220 L t p Y ec_h0 s (ec20782_6214_1_215 L t p Y ec_h0 s (ec20782_6214_1_76 L t x121 (ec20782_6214_1_80 L t x1221 x1222))) (ec20782_6214_1_218 L t p Y ec_h0 s (ec20782_6214_1_212 L t p Y ec_h0 s x211 (ec20782_6214_1_102 L t p Y ec_h0 x2121 (ec20782_6214_1_125 L t p Y ec_h0 x21221 (ec20782_6214_1_91 L t p (ec20782_6214_1_69 L t p x2122211 x2122212) x212222)))) (ec20782_6214_1_217 L t p Y ec_h0 s (ec20782_6214_1_213 L t p Y ec_h0 s x2211 (ec20782_6214_1_135 L t p Y ec_h0 (ec20782_6214_1_125 L t p Y ec_h0 x221211 (ec20782_6214_1_91 L t p (ec20782_6214_1_69 L t p x22121211 x22121212) x2212122)) (ec20782_6214_1_108 L t p Y ec_h0 (ec20782_6214_1_80 L t x2212211 x2212212) (ec20782_6214_1_106 L t p Y ec_h0 x2212221 (ec20782_6214_1_95 L t p (ec20782_6214_1_69 L t p x221222211 x221222212) x22122222))))) (ec20782_6214_1_214 L t p Y ec_h0 s x2221 (ec20782_6214_1_106 L t p Y ec_h0 x22221 (ec20782_6214_1_95 L t p (ec20782_6214_1_69 L t p x2222211 x2222212) x222222)))))))))))))) ↦ @And.right (ec20782_6214_1_785 L p x211 (ec20782_6214_1_836 L p Y x)) (ec20782_6214_1_941 L t p Y ec_h0 x21221 x2122211 x2122212 x212222 (ec20782_6214_1_934 L t p Y ec_h0 s ec_h3 a x2121 x)) h

theorem ec20782_6214_1_972 :
    ∀ (L : Nat) (t : OAI.NumberTheory.Transcendence.CurvePeriods.Bridge.Tiles) (p : OAI.NumberTheory.Transcendence.CurvePeriods.Pace L) (Y : Type) (ec_h0 : Fintype Y) (s : Nat) (x121 : OAI.NumberTheory.Transcendence.CurvePeriods.Bridge.Tiles.D t) (x1221 : OAI.NumberTheory.Transcendence.CurvePeriods.Bridge.Tiles.P t) (x1222 : OAI.NumberTheory.Transcendence.CurvePeriods.Bridge.Tiles.Rest t L) (x211 : OAI.NumberTheory.Transcendence.CurvePeriods.Shape.A (ec20782_6214_1_129 L p s)) (x2121 : OAI.NumberTheory.Transcendence.CurvePeriods.Bridge.Tiles.D t) (x21221 : @OAI.NumberTheory.Transcendence.CurvePeriods.Bridge.Env L p Y ec_h0) (x2122211 : OAI.NumberTheory.Transcendence.CurvePeriods.Bridge.Tiles.P t) (x2122212 : @OAI.NumberTheory.Transcendence.CurvePeriods.Bridge.Buffer L p) (x212222 : OAI.NumberTheory.Transcendence.CurvePeriods.Bridge.Tiles.D t) (x2211 : OAI.NumberTheory.Transcendence.CurvePeriods.Shape.B (ec20782_6214_1_129 L p s)) (x221211 : @OAI.NumberTheory.Transcendence.CurvePeriods.Bridge.Env L p Y ec_h0) (x22121211 : OAI.NumberTheory.Transcendence.CurvePeriods.Bridge.Tiles.P t) (x22121212 : @OAI.NumberTheory.Transcendence.CurvePeriods.Bridge.Buffer L p) (x2212122 : OAI.NumberTheory.Transcendence.CurvePeriods.Bridge.Tiles.D t) (x2212211 : OAI.NumberTheory.Transcendence.CurvePeriods.Bridge.Tiles.P t) (x2212212 : OAI.NumberTheory.Transcendence.CurvePeriods.Bridge.Tiles.Rest t L) (x2212221 : @OAI.NumberTheory.Transcendence.CurvePeriods.Bridge.Env L p Y ec_h0) (x221222211 : OAI.NumberTheory.Transcendence.CurvePeriods.Bridge.Tiles.P t) (x221222212 : @OAI.NumberTheory.Transcendence.CurvePeriods.Bridge.Buffer L p) (x22122222 : OAI.NumberTheory.Transcendence.CurvePeriods.Bridge.Tiles.Tracks t L) (x2221 : OAI.NumberTheory.Transcendence.CurvePeriods.Shape.C (ec20782_6214_1_129 L p s)) (x22221 : @OAI.NumberTheory.Transcendence.CurvePeriods.Bridge.Env L p Y ec_h0) (x2222211 : OAI.NumberTheory.Transcendence.CurvePeriods.Bridge.Tiles.P t) (x2222212 : @OAI.NumberTheory.Transcendence.CurvePeriods.Bridge.Buffer L p) (x222222 : OAI.NumberTheory.Transcendence.CurvePeriods.Bridge.Tiles.Tracks t L), And (ec20782_6214_1_17 t (ec20782_6214_1_63 L t (ec20782_6214_1_94 L t (ec20782_6214_1_203 L t p Y ec_h0 s (ec20782_6214_1_220 L t p Y ec_h0 s (ec20782_6214_1_215 L t p Y ec_h0 s (ec20782_6214_1_76 L t x121 (ec20782_6214_1_80 L t x1221 x1222))) (ec20782_6214_1_218 L t p Y ec_h0 s (ec20782_6214_1_212 L t p Y ec_h0 s x211 (ec20782_6214_1_102 L t p Y ec_h0 x2121 (ec20782_6214_1_125 L t p Y ec_h0 x21221 (ec20782_6214_1_91 L t p (ec20782_6214_1_69 L t p x2122211 x2122212) x212222)))) (ec20782_6214_1_217 L t p Y ec_h0 s (ec20782_6214_1_213 L t p Y ec_h0 s x2211 (ec20782_6214_1_135 L t p Y ec_h0 (ec20782_6214_1_125 L t p Y ec_h0 x221211 (ec20782_6214_1_91 L t p (ec20782_6214_1_69 L t p x22121211 x22121212) x2212122)) (ec20782_6214_1_108 L t p Y ec_h0 (ec20782_6214_1_80 L t x2212211 x2212212) (ec20782_6214_1_106 L t p Y ec_h0 x2212221 (ec20782_6214_1_95 L t p (ec20782_6214_1_69 L t p x221222211 x221222212) x22122222))))) (ec20782_6214_1_214 L t p Y ec_h0 s x2221 (ec20782_6214_1_106 L t p Y ec_h0 x22221 (ec20782_6214_1_95 L t p (ec20782_6214_1_69 L t p x2222211 x2222212) x222222))))))))) (ec20782_6214_1_97 L t p Y ec_h0 (ec20782_6214_1_147 L t p Y ec_h0 (ec20782_6214_1_197 L t p Y ec_h0 s (ec20782_6214_1_201 L t p Y ec_h0 s (ec20782_6214_1_220 L t p Y ec_h0 s (ec20782_6214_1_215 L t p Y ec_h0 s (ec20782_6214_1_76 L t x121 (ec20782_6214_1_80 L t x1221 x1222))) (ec20782_6214_1_218 L t p Y ec_h0 s (ec20782_6214_1_212 L t p Y ec_h0 s x211 (ec20782_6214_1_102 L t p Y ec_h0 x2121 (ec20782_6214_1_125 L t p Y ec_h0 x21221 (ec20782_6214_1_91 L t p (ec20782_6214_1_69 L t p x2122211 x2122212) x212222)))) (ec20782_6214_1_217 L t p Y ec_h0 s (ec20782_6214_1_213 L t p Y ec_h0 s x2211 (ec20782_6214_1_135 L t p Y ec_h0 (ec20782_6214_1_125 L t p Y ec_h0 x221211 (ec20782_6214_1_91 L t p (ec20782_6214_1_69 L t p x22121211 x22121212) x2212122)) (ec20782_6214_1_108 L t p Y ec_h0 (ec20782_6214_1_80 L t x2212211 x2212212) (ec20782_6214_1_106 L t p Y ec_h0 x2212221 (ec20782_6214_1_95 L t p (ec20782_6214_1_69 L t p x221222211 x221222212) x22122222))))) (ec20782_6214_1_214 L t p Y ec_h0 s x2221 (ec20782_6214_1_106 L t p Y ec_h0 x22221 (ec20782_6214_1_95 L t p (ec20782_6214_1_69 L t p x2222211 x2222212) x222222))))))))))) (And (ec20782_6214_1_36 L t (ec20782_6214_1_75 L t (ec20782_6214_1_94 L t (ec20782_6214_1_203 L t p Y ec_h0 s (ec20782_6214_1_220 L t p Y ec_h0 s (ec20782_6214_1_215 L t p Y ec_h0 s (ec20782_6214_1_76 L t x121 (ec20782_6214_1_80 L t x1221 x1222))) (ec20782_6214_1_218 L t p Y ec_h0 s (ec20782_6214_1_212 L t p Y ec_h0 s x211 (ec20782_6214_1_102 L t p Y ec_h0 x2121 (ec20782_6214_1_125 L t p Y ec_h0 x21221 (ec20782_6214_1_91 L t p (ec20782_6214_1_69 L t p x2122211 x2122212) x212222)))) (ec20782_6214_1_217 L t p Y ec_h0 s (ec20782_6214_1_213 L t p Y ec_h0 s x2211 (ec20782_6214_1_135 L t p Y ec_h0 (ec20782_6214_1_125 L t p Y ec_h0 x221211 (ec20782_6214_1_91 L t p (ec20782_6214_1_69 L t p x22121211 x22121212) x2212122)) (ec20782_6214_1_108 L t p Y ec_h0 (ec20782_6214_1_80 L t x2212211 x2212212) (ec20782_6214_1_106 L t p Y ec_h0 x2212221 (ec20782_6214_1_95 L t p (ec20782_6214_1_69 L t p x221222211 x221222212) x22122222))))) (ec20782_6214_1_214 L t p Y ec_h0 s x2221 (ec20782_6214_1_106 L t p Y ec_h0 x22221 (ec20782_6214_1_95 L t p (ec20782_6214_1_69 L t p x2222211 x2222212) x222222))))))))) (ec20782_6214_1_109 L t p Y ec_h0 (ec20782_6214_1_131 L t p Y ec_h0 (ec20782_6214_1_164 L t p Y ec_h0 s (ec20782_6214_1_187 L t p Y ec_h0 s (ec20782_6214_1_196 L t p Y ec_h0 s (ec20782_6214_1_201 L t p Y ec_h0 s (ec20782_6214_1_220 L t p Y ec_h0 s (ec20782_6214_1_215 L t p Y ec_h0 s (ec20782_6214_1_76 L t x121 (ec20782_6214_1_80 L t x1221 x1222))) (ec20782_6214_1_218 L t p Y ec_h0 s (ec20782_6214_1_212 L t p Y ec_h0 s x211 (ec20782_6214_1_102 L t p Y ec_h0 x2121 (ec20782_6214_1_125 L t p Y ec_h0 x21221 (ec20782_6214_1_91 L t p (ec20782_6214_1_69 L t p x2122211 x2122212) x212222)))) (ec20782_6214_1_217 L t p Y ec_h0 s (ec20782_6214_1_213 L t p Y ec_h0 s x2211 (ec20782_6214_1_135 L t p Y ec_h0 (ec20782_6214_1_125 L t p Y ec_h0 x221211 (ec20782_6214_1_91 L t p (ec20782_6214_1_69 L t p x22121211 x22121212) x2212122)) (ec20782_6214_1_108 L t p Y ec_h0 (ec20782_6214_1_80 L t x2212211 x2212212) (ec20782_6214_1_106 L t p Y ec_h0 x2212221 (ec20782_6214_1_95 L t p (ec20782_6214_1_69 L t p x221222211 x221222212) x22122222))))) (ec20782_6214_1_214 L t p Y ec_h0 s x2221 (ec20782_6214_1_106 L t p Y ec_h0 x22221 (ec20782_6214_1_95 L t p (ec20782_6214_1_69 L t p x2222211 x2222212) x222222))))))))))))) (And (ec20782_6214_1_87 L t p Y ec_h0 (ec20782_6214_1_100 L t p Y ec_h0 (ec20782_6214_1_147 L t p Y ec_h0 (ec20782_6214_1_197 L t p Y ec_h0 s (ec20782_6214_1_201 L t p Y ec_h0 s (ec20782_6214_1_220 L t p Y ec_h0 s (ec20782_6214_1_215 L t p Y ec_h0 s (ec20782_6214_1_76 L t x121 (ec20782_6214_1_80 L t x1221 x1222))) (ec20782_6214_1_218 L t p Y ec_h0 s (ec20782_6214_1_212 L t p Y ec_h0 s x211 (ec20782_6214_1_102 L t p Y ec_h0 x2121 (ec20782_6214_1_125 L t p Y ec_h0 x21221 (ec20782_6214_1_91 L t p (ec20782_6214_1_69 L t p x2122211 x2122212) x212222)))) (ec20782_6214_1_217 L t p Y ec_h0 s (ec20782_6214_1_213 L t p Y ec_h0 s x2211 (ec20782_6214_1_135 L t p Y ec_h0 (ec20782_6214_1_125 L t p Y ec_h0 x221211 (ec20782_6214_1_91 L t p (ec20782_6214_1_69 L t p x22121211 x22121212) x2212122)) (ec20782_6214_1_108 L t p Y ec_h0 (ec20782_6214_1_80 L t x2212211 x2212212) (ec20782_6214_1_106 L t p Y ec_h0 x2212221 (ec20782_6214_1_95 L t p (ec20782_6214_1_69 L t p x221222211 x221222212) x22122222))))) (ec20782_6214_1_214 L t p Y ec_h0 s x2221 (ec20782_6214_1_106 L t p Y ec_h0 x22221 (ec20782_6214_1_95 L t p (ec20782_6214_1_69 L t p x2222211 x2222212) x222222)))))))))) (ec20782_6214_1_133 L t p Y ec_h0 (ec20782_6214_1_164 L t p Y ec_h0 s (ec20782_6214_1_187 L t p Y ec_h0 s (ec20782_6214_1_196 L t p Y ec_h0 s (ec20782_6214_1_201 L t p Y ec_h0 s (ec20782_6214_1_220 L t p Y ec_h0 s (ec20782_6214_1_215 L t p Y ec_h0 s (ec20782_6214_1_76 L t x121 (ec20782_6214_1_80 L t x1221 x1222))) (ec20782_6214_1_218 L t p Y ec_h0 s (ec20782_6214_1_212 L t p Y ec_h0 s x211 (ec20782_6214_1_102 L t p Y ec_h0 x2121 (ec20782_6214_1_125 L t p Y ec_h0 x21221 (ec20782_6214_1_91 L t p (ec20782_6214_1_69 L t p x2122211 x2122212) x212222)))) (ec20782_6214_1_217 L t p Y ec_h0 s (ec20782_6214_1_213 L t p Y ec_h0 s x2211 (ec20782_6214_1_135 L t p Y ec_h0 (ec20782_6214_1_125 L t p Y ec_h0 x221211 (ec20782_6214_1_91 L t p (ec20782_6214_1_69 L t p x22121211 x22121212) x2212122)) (ec20782_6214_1_108 L t p Y ec_h0 (ec20782_6214_1_80 L t x2212211 x2212212) (ec20782_6214_1_106 L t p Y ec_h0 x2212221 (ec20782_6214_1_95 L t p (ec20782_6214_1_69 L t p x221222211 x221222212) x22122222))))) (ec20782_6214_1_214 L t p Y ec_h0 s x2221 (ec20782_6214_1_106 L t p Y ec_h0 x22221 (ec20782_6214_1_95 L t p (ec20782_6214_1_69 L t p x2222211 x2222212) x222222)))))))))))) (ec20782_6214_1_92 L t p Y ec_h0 (ec20782_6214_1_117 L t p Y ec_h0 (ec20782_6214_1_131 L t p Y ec_h0 (ec20782_6214_1_164 L t p Y ec_h0 s (ec20782_6214_1_187 L t p Y ec_h0 s (ec20782_6214_1_196 L t p Y ec_h0 s (ec20782_6214_1_201 L t p Y ec_h0 s (ec20782_6214_1_220 L t p Y ec_h0 s (ec20782_6214_1_215 L t p Y ec_h0 s (ec20782_6214_1_76 L t x121 (ec20782_6214_1_80 L t x1221 x1222))) (ec20782_6214_1_218 L t p Y ec_h0 s (ec20782_6214_1_212 L t p Y ec_h0 s x211 (ec20782_6214_1_102 L t p Y ec_h0 x2121 (ec20782_6214_1_125 L t p Y ec_h0 x21221 (ec20782_6214_1_91 L t p (ec20782_6214_1_69 L t p x2122211 x2122212) x212222)))) (ec20782_6214_1_217 L t p Y ec_h0 s (ec20782_6214_1_213 L t p Y ec_h0 s x2211 (ec20782_6214_1_135 L t p Y ec_h0 (ec20782_6214_1_125 L t p Y ec_h0 x221211 (ec20782_6214_1_91 L t p (ec20782_6214_1_69 L t p x22121211 x22121212) x2212122)) (ec20782_6214_1_108 L t p Y ec_h0 (ec20782_6214_1_80 L t x2212211 x2212212) (ec20782_6214_1_106 L t p Y ec_h0 x2212221 (ec20782_6214_1_95 L t p (ec20782_6214_1_69 L t p x221222211 x221222212) x22122222))))) (ec20782_6214_1_214 L t p Y ec_h0 s x2221 (ec20782_6214_1_106 L t p Y ec_h0 x22221 (ec20782_6214_1_95 L t p (ec20782_6214_1_69 L t p x2222211 x2222212) x222222)))))))))))) (ec20782_6214_1_128 L t p Y ec_h0 (ec20782_6214_1_188 L t p Y ec_h0 s (ec20782_6214_1_196 L t p Y ec_h0 s (ec20782_6214_1_201 L t p Y ec_h0 s (ec20782_6214_1_220 L t p Y ec_h0 s (ec20782_6214_1_215 L t p Y ec_h0 s (ec20782_6214_1_76 L t x121 (ec20782_6214_1_80 L t x1221 x1222))) (ec20782_6214_1_218 L t p Y ec_h0 s (ec20782_6214_1_212 L t p Y ec_h0 s x211 (ec20782_6214_1_102 L t p Y ec_h0 x2121 (ec20782_6214_1_125 L t p Y ec_h0 x21221 (ec20782_6214_1_91 L t p (ec20782_6214_1_69 L t p x2122211 x2122212) x212222)))) (ec20782_6214_1_217 L t p Y ec_h0 s (ec20782_6214_1_213 L t p Y ec_h0 s x2211 (ec20782_6214_1_135 L t p Y ec_h0 (ec20782_6214_1_125 L t p Y ec_h0 x221211 (ec20782_6214_1_91 L t p (ec20782_6214_1_69 L t p x22121211 x22121212) x2212122)) (ec20782_6214_1_108 L t p Y ec_h0 (ec20782_6214_1_80 L t x2212211 x2212212) (ec20782_6214_1_106 L t p Y ec_h0 x2212221 (ec20782_6214_1_95 L t p (ec20782_6214_1_69 L t p x221222211 x221222212) x22122222))))) (ec20782_6214_1_214 L t p Y ec_h0 s x2221 (ec20782_6214_1_106 L t p Y ec_h0 x22221 (ec20782_6214_1_95 L t p (ec20782_6214_1_69 L t p x2222211 x2222212) x222222))))))))))))) → And (ec20782_6214_1_790 L t (ec20782_6214_1_825 L t x1221 x1222) (ec20782_6214_1_832 L t x2212211 x2212212)) (And (ec20782_6214_1_941 L t p Y ec_h0 x21221 x2122211 x2122212 x212222 (ec20782_6214_1_929 L t p Y ec_h0 x221211 x22121211 x22121212 x2212122)) (ec20782_6214_1_844 L t p Y ec_h0 (ec20782_6214_1_927 L t p Y ec_h0 x2212221 x221222211 x221222212 x22122222) (ec20782_6214_1_928 L t p Y ec_h0 x22221 x2222211 x2222212 x222222))) :=
  fun (L : Nat) (t : OAI.NumberTheory.Transcendence.CurvePeriods.Bridge.Tiles) (p : OAI.NumberTheory.Transcendence.CurvePeriods.Pace L) (Y : Type) (ec_h0 : Fintype Y) (s : Nat) (x121 : OAI.NumberTheory.Transcendence.CurvePeriods.Bridge.Tiles.D t) (x1221 : OAI.NumberTheory.Transcendence.CurvePeriods.Bridge.Tiles.P t) (x1222 : OAI.NumberTheory.Transcendence.CurvePeriods.Bridge.Tiles.Rest t L) (x211 : OAI.NumberTheory.Transcendence.CurvePeriods.Shape.A (ec20782_6214_1_129 L p s)) (x2121 : OAI.NumberTheory.Transcendence.CurvePeriods.Bridge.Tiles.D t) (x21221 : @OAI.NumberTheory.Transcendence.CurvePeriods.Bridge.Env L p Y ec_h0) (x2122211 : OAI.NumberTheory.Transcendence.CurvePeriods.Bridge.Tiles.P t) (x2122212 : @OAI.NumberTheory.Transcendence.CurvePeriods.Bridge.Buffer L p) (x212222 : OAI.NumberTheory.Transcendence.CurvePeriods.Bridge.Tiles.D t) (x2211 : OAI.NumberTheory.Transcendence.CurvePeriods.Shape.B (ec20782_6214_1_129 L p s)) (x221211 : @OAI.NumberTheory.Transcendence.CurvePeriods.Bridge.Env L p Y ec_h0) (x22121211 : OAI.NumberTheory.Transcendence.CurvePeriods.Bridge.Tiles.P t) (x22121212 : @OAI.NumberTheory.Transcendence.CurvePeriods.Bridge.Buffer L p) (x2212122 : OAI.NumberTheory.Transcendence.CurvePeriods.Bridge.Tiles.D t) (x2212211 : OAI.NumberTheory.Transcendence.CurvePeriods.Bridge.Tiles.P t) (x2212212 : OAI.NumberTheory.Transcendence.CurvePeriods.Bridge.Tiles.Rest t L) (x2212221 : @OAI.NumberTheory.Transcendence.CurvePeriods.Bridge.Env L p Y ec_h0) (x221222211 : OAI.NumberTheory.Transcendence.CurvePeriods.Bridge.Tiles.P t) (x221222212 : @OAI.NumberTheory.Transcendence.CurvePeriods.Bridge.Buffer L p) (x22122222 : OAI.NumberTheory.Transcendence.CurvePeriods.Bridge.Tiles.Tracks t L) (x2221 : OAI.NumberTheory.Transcendence.CurvePeriods.Shape.C (ec20782_6214_1_129 L p s)) (x22221 : @OAI.NumberTheory.Transcendence.CurvePeriods.Bridge.Env L p Y ec_h0) (x2222211 : OAI.NumberTheory.Transcendence.CurvePeriods.Bridge.Tiles.P t) (x2222212 : @OAI.NumberTheory.Transcendence.CurvePeriods.Bridge.Buffer L p) (x222222 : OAI.NumberTheory.Transcendence.CurvePeriods.Bridge.Tiles.Tracks t L) (h : And (ec20782_6214_1_17 t (ec20782_6214_1_63 L t (ec20782_6214_1_94 L t (ec20782_6214_1_203 L t p Y ec_h0 s (ec20782_6214_1_220 L t p Y ec_h0 s (ec20782_6214_1_215 L t p Y ec_h0 s (ec20782_6214_1_76 L t x121 (ec20782_6214_1_80 L t x1221 x1222))) (ec20782_6214_1_218 L t p Y ec_h0 s (ec20782_6214_1_212 L t p Y ec_h0 s x211 (ec20782_6214_1_102 L t p Y ec_h0 x2121 (ec20782_6214_1_125 L t p Y ec_h0 x21221 (ec20782_6214_1_91 L t p (ec20782_6214_1_69 L t p x2122211 x2122212) x212222)))) (ec20782_6214_1_217 L t p Y ec_h0 s (ec20782_6214_1_213 L t p Y ec_h0 s x2211 (ec20782_6214_1_135 L t p Y ec_h0 (ec20782_6214_1_125 L t p Y ec_h0 x221211 (ec20782_6214_1_91 L t p (ec20782_6214_1_69 L t p x22121211 x22121212) x2212122)) (ec20782_6214_1_108 L t p Y ec_h0 (ec20782_6214_1_80 L t x2212211 x2212212) (ec20782_6214_1_106 L t p Y ec_h0 x2212221 (ec20782_6214_1_95 L t p (ec20782_6214_1_69 L t p x221222211 x221222212) x22122222))))) (ec20782_6214_1_214 L t p Y ec_h0 s x2221 (ec20782_6214_1_106 L t p Y ec_h0 x22221 (ec20782_6214_1_95 L t p (ec20782_6214_1_69 L t p x2222211 x2222212) x222222))))))))) (ec20782_6214_1_97 L t p Y ec_h0 (ec20782_6214_1_147 L t p Y ec_h0 (ec20782_6214_1_197 L t p Y ec_h0 s (ec20782_6214_1_201 L t p Y ec_h0 s (ec20782_6214_1_220 L t p Y ec_h0 s (ec20782_6214_1_215 L t p Y ec_h0 s (ec20782_6214_1_76 L t x121 (ec20782_6214_1_80 L t x1221 x1222))) (ec20782_6214_1_218 L t p Y ec_h0 s (ec20782_6214_1_212 L t p Y ec_h0 s x211 (ec20782_6214_1_102 L t p Y ec_h0 x2121 (ec20782_6214_1_125 L t p Y ec_h0 x21221 (ec20782_6214_1_91 L t p (ec20782_6214_1_69 L t p x2122211 x2122212) x212222)))) (ec20782_6214_1_217 L t p Y ec_h0 s (ec20782_6214_1_213 L t p Y ec_h0 s x2211 (ec20782_6214_1_135 L t p Y ec_h0 (ec20782_6214_1_125 L t p Y ec_h0 x221211 (ec20782_6214_1_91 L t p (ec20782_6214_1_69 L t p x22121211 x22121212) x2212122)) (ec20782_6214_1_108 L t p Y ec_h0 (ec20782_6214_1_80 L t x2212211 x2212212) (ec20782_6214_1_106 L t p Y ec_h0 x2212221 (ec20782_6214_1_95 L t p (ec20782_6214_1_69 L t p x221222211 x221222212) x22122222))))) (ec20782_6214_1_214 L t p Y ec_h0 s x2221 (ec20782_6214_1_106 L t p Y ec_h0 x22221 (ec20782_6214_1_95 L t p (ec20782_6214_1_69 L t p x2222211 x2222212) x222222))))))))))) (And (ec20782_6214_1_36 L t (ec20782_6214_1_75 L t (ec20782_6214_1_94 L t (ec20782_6214_1_203 L t p Y ec_h0 s (ec20782_6214_1_220 L t p Y ec_h0 s (ec20782_6214_1_215 L t p Y ec_h0 s (ec20782_6214_1_76 L t x121 (ec20782_6214_1_80 L t x1221 x1222))) (ec20782_6214_1_218 L t p Y ec_h0 s (ec20782_6214_1_212 L t p Y ec_h0 s x211 (ec20782_6214_1_102 L t p Y ec_h0 x2121 (ec20782_6214_1_125 L t p Y ec_h0 x21221 (ec20782_6214_1_91 L t p (ec20782_6214_1_69 L t p x2122211 x2122212) x212222)))) (ec20782_6214_1_217 L t p Y ec_h0 s (ec20782_6214_1_213 L t p Y ec_h0 s x2211 (ec20782_6214_1_135 L t p Y ec_h0 (ec20782_6214_1_125 L t p Y ec_h0 x221211 (ec20782_6214_1_91 L t p (ec20782_6214_1_69 L t p x22121211 x22121212) x2212122)) (ec20782_6214_1_108 L t p Y ec_h0 (ec20782_6214_1_80 L t x2212211 x2212212) (ec20782_6214_1_106 L t p Y ec_h0 x2212221 (ec20782_6214_1_95 L t p (ec20782_6214_1_69 L t p x221222211 x221222212) x22122222))))) (ec20782_6214_1_214 L t p Y ec_h0 s x2221 (ec20782_6214_1_106 L t p Y ec_h0 x22221 (ec20782_6214_1_95 L t p (ec20782_6214_1_69 L t p x2222211 x2222212) x222222))))))))) (ec20782_6214_1_109 L t p Y ec_h0 (ec20782_6214_1_131 L t p Y ec_h0 (ec20782_6214_1_164 L t p Y ec_h0 s (ec20782_6214_1_187 L t p Y ec_h0 s (ec20782_6214_1_196 L t p Y ec_h0 s (ec20782_6214_1_201 L t p Y ec_h0 s (ec20782_6214_1_220 L t p Y ec_h0 s (ec20782_6214_1_215 L t p Y ec_h0 s (ec20782_6214_1_76 L t x121 (ec20782_6214_1_80 L t x1221 x1222))) (ec20782_6214_1_218 L t p Y ec_h0 s (ec20782_6214_1_212 L t p Y ec_h0 s x211 (ec20782_6214_1_102 L t p Y ec_h0 x2121 (ec20782_6214_1_125 L t p Y ec_h0 x21221 (ec20782_6214_1_91 L t p (ec20782_6214_1_69 L t p x2122211 x2122212) x212222)))) (ec20782_6214_1_217 L t p Y ec_h0 s (ec20782_6214_1_213 L t p Y ec_h0 s x2211 (ec20782_6214_1_135 L t p Y ec_h0 (ec20782_6214_1_125 L t p Y ec_h0 x221211 (ec20782_6214_1_91 L t p (ec20782_6214_1_69 L t p x22121211 x22121212) x2212122)) (ec20782_6214_1_108 L t p Y ec_h0 (ec20782_6214_1_80 L t x2212211 x2212212) (ec20782_6214_1_106 L t p Y ec_h0 x2212221 (ec20782_6214_1_95 L t p (ec20782_6214_1_69 L t p x221222211 x221222212) x22122222))))) (ec20782_6214_1_214 L t p Y ec_h0 s x2221 (ec20782_6214_1_106 L t p Y ec_h0 x22221 (ec20782_6214_1_95 L t p (ec20782_6214_1_69 L t p x2222211 x2222212) x222222))))))))))))) (And (ec20782_6214_1_87 L t p Y ec_h0 (ec20782_6214_1_100 L t p Y ec_h0 (ec20782_6214_1_147 L t p Y ec_h0 (ec20782_6214_1_197 L t p Y ec_h0 s (ec20782_6214_1_201 L t p Y ec_h0 s (ec20782_6214_1_220 L t p Y ec_h0 s (ec20782_6214_1_215 L t p Y ec_h0 s (ec20782_6214_1_76 L t x121 (ec20782_6214_1_80 L t x1221 x1222))) (ec20782_6214_1_218 L t p Y ec_h0 s (ec20782_6214_1_212 L t p Y ec_h0 s x211 (ec20782_6214_1_102 L t p Y ec_h0 x2121 (ec20782_6214_1_125 L t p Y ec_h0 x21221 (ec20782_6214_1_91 L t p (ec20782_6214_1_69 L t p x2122211 x2122212) x212222)))) (ec20782_6214_1_217 L t p Y ec_h0 s (ec20782_6214_1_213 L t p Y ec_h0 s x2211 (ec20782_6214_1_135 L t p Y ec_h0 (ec20782_6214_1_125 L t p Y ec_h0 x221211 (ec20782_6214_1_91 L t p (ec20782_6214_1_69 L t p x22121211 x22121212) x2212122)) (ec20782_6214_1_108 L t p Y ec_h0 (ec20782_6214_1_80 L t x2212211 x2212212) (ec20782_6214_1_106 L t p Y ec_h0 x2212221 (ec20782_6214_1_95 L t p (ec20782_6214_1_69 L t p x221222211 x221222212) x22122222))))) (ec20782_6214_1_214 L t p Y ec_h0 s x2221 (ec20782_6214_1_106 L t p Y ec_h0 x22221 (ec20782_6214_1_95 L t p (ec20782_6214_1_69 L t p x2222211 x2222212) x222222)))))))))) (ec20782_6214_1_133 L t p Y ec_h0 (ec20782_6214_1_164 L t p Y ec_h0 s (ec20782_6214_1_187 L t p Y ec_h0 s (ec20782_6214_1_196 L t p Y ec_h0 s (ec20782_6214_1_201 L t p Y ec_h0 s (ec20782_6214_1_220 L t p Y ec_h0 s (ec20782_6214_1_215 L t p Y ec_h0 s (ec20782_6214_1_76 L t x121 (ec20782_6214_1_80 L t x1221 x1222))) (ec20782_6214_1_218 L t p Y ec_h0 s (ec20782_6214_1_212 L t p Y ec_h0 s x211 (ec20782_6214_1_102 L t p Y ec_h0 x2121 (ec20782_6214_1_125 L t p Y ec_h0 x21221 (ec20782_6214_1_91 L t p (ec20782_6214_1_69 L t p x2122211 x2122212) x212222)))) (ec20782_6214_1_217 L t p Y ec_h0 s (ec20782_6214_1_213 L t p Y ec_h0 s x2211 (ec20782_6214_1_135 L t p Y ec_h0 (ec20782_6214_1_125 L t p Y ec_h0 x221211 (ec20782_6214_1_91 L t p (ec20782_6214_1_69 L t p x22121211 x22121212) x2212122)) (ec20782_6214_1_108 L t p Y ec_h0 (ec20782_6214_1_80 L t x2212211 x2212212) (ec20782_6214_1_106 L t p Y ec_h0 x2212221 (ec20782_6214_1_95 L t p (ec20782_6214_1_69 L t p x221222211 x221222212) x22122222))))) (ec20782_6214_1_214 L t p Y ec_h0 s x2221 (ec20782_6214_1_106 L t p Y ec_h0 x22221 (ec20782_6214_1_95 L t p (ec20782_6214_1_69 L t p x2222211 x2222212) x222222)))))))))))) (ec20782_6214_1_92 L t p Y ec_h0 (ec20782_6214_1_117 L t p Y ec_h0 (ec20782_6214_1_131 L t p Y ec_h0 (ec20782_6214_1_164 L t p Y ec_h0 s (ec20782_6214_1_187 L t p Y ec_h0 s (ec20782_6214_1_196 L t p Y ec_h0 s (ec20782_6214_1_201 L t p Y ec_h0 s (ec20782_6214_1_220 L t p Y ec_h0 s (ec20782_6214_1_215 L t p Y ec_h0 s (ec20782_6214_1_76 L t x121 (ec20782_6214_1_80 L t x1221 x1222))) (ec20782_6214_1_218 L t p Y ec_h0 s (ec20782_6214_1_212 L t p Y ec_h0 s x211 (ec20782_6214_1_102 L t p Y ec_h0 x2121 (ec20782_6214_1_125 L t p Y ec_h0 x21221 (ec20782_6214_1_91 L t p (ec20782_6214_1_69 L t p x2122211 x2122212) x212222)))) (ec20782_6214_1_217 L t p Y ec_h0 s (ec20782_6214_1_213 L t p Y ec_h0 s x2211 (ec20782_6214_1_135 L t p Y ec_h0 (ec20782_6214_1_125 L t p Y ec_h0 x221211 (ec20782_6214_1_91 L t p (ec20782_6214_1_69 L t p x22121211 x22121212) x2212122)) (ec20782_6214_1_108 L t p Y ec_h0 (ec20782_6214_1_80 L t x2212211 x2212212) (ec20782_6214_1_106 L t p Y ec_h0 x2212221 (ec20782_6214_1_95 L t p (ec20782_6214_1_69 L t p x221222211 x221222212) x22122222))))) (ec20782_6214_1_214 L t p Y ec_h0 s x2221 (ec20782_6214_1_106 L t p Y ec_h0 x22221 (ec20782_6214_1_95 L t p (ec20782_6214_1_69 L t p x2222211 x2222212) x222222)))))))))))) (ec20782_6214_1_128 L t p Y ec_h0 (ec20782_6214_1_188 L t p Y ec_h0 s (ec20782_6214_1_196 L t p Y ec_h0 s (ec20782_6214_1_201 L t p Y ec_h0 s (ec20782_6214_1_220 L t p Y ec_h0 s (ec20782_6214_1_215 L t p Y ec_h0 s (ec20782_6214_1_76 L t x121 (ec20782_6214_1_80 L t x1221 x1222))) (ec20782_6214_1_218 L t p Y ec_h0 s (ec20782_6214_1_212 L t p Y ec_h0 s x211 (ec20782_6214_1_102 L t p Y ec_h0 x2121 (ec20782_6214_1_125 L t p Y ec_h0 x21221 (ec20782_6214_1_91 L t p (ec20782_6214_1_69 L t p x2122211 x2122212) x212222)))) (ec20782_6214_1_217 L t p Y ec_h0 s (ec20782_6214_1_213 L t p Y ec_h0 s x2211 (ec20782_6214_1_135 L t p Y ec_h0 (ec20782_6214_1_125 L t p Y ec_h0 x221211 (ec20782_6214_1_91 L t p (ec20782_6214_1_69 L t p x22121211 x22121212) x2212122)) (ec20782_6214_1_108 L t p Y ec_h0 (ec20782_6214_1_80 L t x2212211 x2212212) (ec20782_6214_1_106 L t p Y ec_h0 x2212221 (ec20782_6214_1_95 L t p (ec20782_6214_1_69 L t p x221222211 x221222212) x22122222))))) (ec20782_6214_1_214 L t p Y ec_h0 s x2221 (ec20782_6214_1_106 L t p Y ec_h0 x22221 (ec20782_6214_1_95 L t p (ec20782_6214_1_69 L t p x2222211 x2222212) x222222)))))))))))))) ↦ @And.right (ec20782_6214_1_17 t x121 x2121) (And (ec20782_6214_1_790 L t (ec20782_6214_1_825 L t x1221 x1222) (ec20782_6214_1_832 L t x2212211 x2212212)) (And (ec20782_6214_1_941 L t p Y ec_h0 x21221 x2122211 x2122212 x212222 (ec20782_6214_1_929 L t p Y ec_h0 x221211 x22121211 x22121212 x2212122)) (ec20782_6214_1_844 L t p Y ec_h0 (ec20782_6214_1_927 L t p Y ec_h0 x2212221 x221222211 x221222212 x22122222) (ec20782_6214_1_928 L t p Y ec_h0 x22221 x2222211 x2222212 x222222)))) h

theorem ec20782_6214_1_973 :
    ∀ (L : Nat) (t : OAI.NumberTheory.Transcendence.CurvePeriods.Bridge.Tiles) (p : OAI.NumberTheory.Transcendence.CurvePeriods.Pace L) (Y : Type) (ec_h0 : Fintype Y) (s : Nat) (ec_h3 : @NeZero Nat (@MulZeroClass.toZero Nat Nat.instMulZeroClass) (@OAI.NumberTheory.Transcendence.CurvePeriods.Bridge.M L p)) (a : OAI.NumberTheory.Transcendence.CurvePeriods.Shape.A (@OAI.NumberTheory.Transcendence.CurvePeriods.Bridge.Format L t p Y ec_h0 s ec_h3)) (x121 : OAI.NumberTheory.Transcendence.CurvePeriods.Bridge.Tiles.D t) (x1221 : OAI.NumberTheory.Transcendence.CurvePeriods.Bridge.Tiles.P t) (x1222 : OAI.NumberTheory.Transcendence.CurvePeriods.Bridge.Tiles.Rest t L) (x211 : OAI.NumberTheory.Transcendence.CurvePeriods.Shape.A (ec20782_6214_1_129 L p s)) (x2121 : OAI.NumberTheory.Transcendence.CurvePeriods.Bridge.Tiles.D t) (x21221 : @OAI.NumberTheory.Transcendence.CurvePeriods.Bridge.Env L p Y ec_h0) (x2122211 : OAI.NumberTheory.Transcendence.CurvePeriods.Bridge.Tiles.P t) (x2122212 : @OAI.NumberTheory.Transcendence.CurvePeriods.Bridge.Buffer L p) (x212222 : OAI.NumberTheory.Transcendence.CurvePeriods.Bridge.Tiles.D t) (x2211 : OAI.NumberTheory.Transcendence.CurvePeriods.Shape.B (ec20782_6214_1_129 L p s)) (x221211 : @OAI.NumberTheory.Transcendence.CurvePeriods.Bridge.Env L p Y ec_h0) (x22121211 : OAI.NumberTheory.Transcendence.CurvePeriods.Bridge.Tiles.P t) (x22121212 : @OAI.NumberTheory.Transcendence.CurvePeriods.Bridge.Buffer L p) (x2212122 : OAI.NumberTheory.Transcendence.CurvePeriods.Bridge.Tiles.D t) (x2212211 : OAI.NumberTheory.Transcendence.CurvePeriods.Bridge.Tiles.P t) (x2212212 : OAI.NumberTheory.Transcendence.CurvePeriods.Bridge.Tiles.Rest t L) (x2212221 : @OAI.NumberTheory.Transcendence.CurvePeriods.Bridge.Env L p Y ec_h0) (x221222211 : OAI.NumberTheory.Transcendence.CurvePeriods.Bridge.Tiles.P t) (x221222212 : @OAI.NumberTheory.Transcendence.CurvePeriods.Bridge.Buffer L p) (x22122222 : OAI.NumberTheory.Transcendence.CurvePeriods.Bridge.Tiles.Tracks t L) (x2221 : OAI.NumberTheory.Transcendence.CurvePeriods.Shape.C (ec20782_6214_1_129 L p s)) (x22221 : @OAI.NumberTheory.Transcendence.CurvePeriods.Bridge.Env L p Y ec_h0) (x2222211 : OAI.NumberTheory.Transcendence.CurvePeriods.Bridge.Tiles.P t) (x2222212 : @OAI.NumberTheory.Transcendence.CurvePeriods.Bridge.Buffer L p) (x222222 : OAI.NumberTheory.Transcendence.CurvePeriods.Bridge.Tiles.Tracks t L) (x : @OAI.NumberTheory.Transcendence.CurvePeriods.Bridge.K₀ L p Y), And (ec20782_6214_1_110 L p (ec20782_6214_1_150 L t p Y ec_h0 (ec20782_6214_1_197 L t p Y ec_h0 s (ec20782_6214_1_201 L t p Y ec_h0 s (ec20782_6214_1_220 L t p Y ec_h0 s (ec20782_6214_1_215 L t p Y ec_h0 s (ec20782_6214_1_76 L t x121 (ec20782_6214_1_80 L t x1221 x1222))) (ec20782_6214_1_218 L t p Y ec_h0 s (ec20782_6214_1_212 L t p Y ec_h0 s x211 (ec20782_6214_1_102 L t p Y ec_h0 x2121 (ec20782_6214_1_125 L t p Y ec_h0 x21221 (ec20782_6214_1_91 L t p (ec20782_6214_1_69 L t p x2122211 x2122212) x212222)))) (ec20782_6214_1_217 L t p Y ec_h0 s (ec20782_6214_1_213 L t p Y ec_h0 s x2211 (ec20782_6214_1_135 L t p Y ec_h0 (ec20782_6214_1_125 L t p Y ec_h0 x221211 (ec20782_6214_1_91 L t p (ec20782_6214_1_69 L t p x22121211 x22121212) x2212122)) (ec20782_6214_1_108 L t p Y ec_h0 (ec20782_6214_1_80 L t x2212211 x2212212) (ec20782_6214_1_106 L t p Y ec_h0 x2212221 (ec20782_6214_1_95 L t p (ec20782_6214_1_69 L t p x221222211 x221222212) x22122222))))) (ec20782_6214_1_214 L t p Y ec_h0 s x2221 (ec20782_6214_1_106 L t p Y ec_h0 x22221 (ec20782_6214_1_95 L t p (ec20782_6214_1_69 L t p x2222211 x2222212) x222222))))))))) (ec20782_6214_1_39 L p Y x)) (ec20782_6214_1_87 L t p Y ec_h0 (ec20782_6214_1_100 L t p Y ec_h0 (ec20782_6214_1_147 L t p Y ec_h0 (ec20782_6214_1_197 L t p Y ec_h0 s (ec20782_6214_1_201 L t p Y ec_h0 s (ec20782_6214_1_220 L t p Y ec_h0 s (ec20782_6214_1_215 L t p Y ec_h0 s (ec20782_6214_1_76 L t x121 (ec20782_6214_1_80 L t x1221 x1222))) (ec20782_6214_1_218 L t p Y ec_h0 s (ec20782_6214_1_212 L t p Y ec_h0 s x211 (ec20782_6214_1_102 L t p Y ec_h0 x2121 (ec20782_6214_1_125 L t p Y ec_h0 x21221 (ec20782_6214_1_91 L t p (ec20782_6214_1_69 L t p x2122211 x2122212) x212222)))) (ec20782_6214_1_217 L t p Y ec_h0 s (ec20782_6214_1_213 L t p Y ec_h0 s x2211 (ec20782_6214_1_135 L t p Y ec_h0 (ec20782_6214_1_125 L t p Y ec_h0 x221211 (ec20782_6214_1_91 L t p (ec20782_6214_1_69 L t p x22121211 x22121212) x2212122)) (ec20782_6214_1_108 L t p Y ec_h0 (ec20782_6214_1_80 L t x2212211 x2212212) (ec20782_6214_1_106 L t p Y ec_h0 x2212221 (ec20782_6214_1_95 L t p (ec20782_6214_1_69 L t p x221222211 x221222212) x22122222))))) (ec20782_6214_1_214 L t p Y ec_h0 s x2221 (ec20782_6214_1_106 L t p Y ec_h0 x22221 (ec20782_6214_1_95 L t p (ec20782_6214_1_69 L t p x2222211 x2222212) x222222)))))))))) (ec20782_6214_1_125 L t p Y ec_h0 (ec20782_6214_1_52 L p Y ec_h0 x) (ec20782_6214_1_169 L t p Y ec_h0 s ec_h3 a (ec20782_6214_1_97 L t p Y ec_h0 (ec20782_6214_1_147 L t p Y ec_h0 (ec20782_6214_1_197 L t p Y ec_h0 s (ec20782_6214_1_201 L t p Y ec_h0 s (ec20782_6214_1_220 L t p Y ec_h0 s (ec20782_6214_1_215 L t p Y ec_h0 s (ec20782_6214_1_76 L t x121 (ec20782_6214_1_80 L t x1221 x1222))) (ec20782_6214_1_218 L t p Y ec_h0 s (ec20782_6214_1_212 L t p Y ec_h0 s x211 (ec20782_6214_1_102 L t p Y ec_h0 x2121 (ec20782_6214_1_125 L t p Y ec_h0 x21221 (ec20782_6214_1_91 L t p (ec20782_6214_1_69 L t p x2122211 x2122212) x212222)))) (ec20782_6214_1_217 L t p Y ec_h0 s (ec20782_6214_1_213 L t p Y ec_h0 s x2211 (ec20782_6214_1_135 L t p Y ec_h0 (ec20782_6214_1_125 L t p Y ec_h0 x221211 (ec20782_6214_1_91 L t p (ec20782_6214_1_69 L t p x22121211 x22121212) x2212122)) (ec20782_6214_1_108 L t p Y ec_h0 (ec20782_6214_1_80 L t x2212211 x2212212) (ec20782_6214_1_106 L t p Y ec_h0 x2212221 (ec20782_6214_1_95 L t p (ec20782_6214_1_69 L t p x221222211 x221222212) x22122222))))) (ec20782_6214_1_214 L t p Y ec_h0 s x2221 (ec20782_6214_1_106 L t p Y ec_h0 x22221 (ec20782_6214_1_95 L t p (ec20782_6214_1_69 L t p x2222211 x2222212) x222222))))))))))))) → @Eq (Prod (@OAI.NumberTheory.Transcendence.CurvePeriods.Bridge.Tiles.Head L t p) (OAI.NumberTheory.Transcendence.CurvePeriods.Bridge.Tiles.D t)) (@Prod.snd (@OAI.NumberTheory.Transcendence.CurvePeriods.Bridge.Env L p Y ec_h0) (Prod (@OAI.NumberTheory.Transcendence.CurvePeriods.Bridge.Tiles.Head L t p) (OAI.NumberTheory.Transcendence.CurvePeriods.Bridge.Tiles.D t)) (ec20782_6214_1_930 L t p Y ec_h0 x21221 x2122211 x2122212 x212222)) (@Prod.snd (@OAI.NumberTheory.Transcendence.CurvePeriods.Bridge.Env L p Y ec_h0) (Prod (@OAI.NumberTheory.Transcendence.CurvePeriods.Bridge.Tiles.Head L t p) (OAI.NumberTheory.Transcendence.CurvePeriods.Bridge.Tiles.D t)) (ec20782_6214_1_934 L t p Y ec_h0 s ec_h3 a x2121 x)) :=
  fun (L : Nat) (t : OAI.NumberTheory.Transcendence.CurvePeriods.Bridge.Tiles) (p : OAI.NumberTheory.Transcendence.CurvePeriods.Pace L) (Y : Type) (ec_h0 : Fintype Y) (s : Nat) (ec_h3 : @NeZero Nat (@MulZeroClass.toZero Nat Nat.instMulZeroClass) (@OAI.NumberTheory.Transcendence.CurvePeriods.Bridge.M L p)) (a : OAI.NumberTheory.Transcendence.CurvePeriods.Shape.A (@OAI.NumberTheory.Transcendence.CurvePeriods.Bridge.Format L t p Y ec_h0 s ec_h3)) (x121 : OAI.NumberTheory.Transcendence.CurvePeriods.Bridge.Tiles.D t) (x1221 : OAI.NumberTheory.Transcendence.CurvePeriods.Bridge.Tiles.P t) (x1222 : OAI.NumberTheory.Transcendence.CurvePeriods.Bridge.Tiles.Rest t L) (x211 : OAI.NumberTheory.Transcendence.CurvePeriods.Shape.A (ec20782_6214_1_129 L p s)) (x2121 : OAI.NumberTheory.Transcendence.CurvePeriods.Bridge.Tiles.D t) (x21221 : @OAI.NumberTheory.Transcendence.CurvePeriods.Bridge.Env L p Y ec_h0) (x2122211 : OAI.NumberTheory.Transcendence.CurvePeriods.Bridge.Tiles.P t) (x2122212 : @OAI.NumberTheory.Transcendence.CurvePeriods.Bridge.Buffer L p) (x212222 : OAI.NumberTheory.Transcendence.CurvePeriods.Bridge.Tiles.D t) (x2211 : OAI.NumberTheory.Transcendence.CurvePeriods.Shape.B (ec20782_6214_1_129 L p s)) (x221211 : @OAI.NumberTheory.Transcendence.CurvePeriods.Bridge.Env L p Y ec_h0) (x22121211 : OAI.NumberTheory.Transcendence.CurvePeriods.Bridge.Tiles.P t) (x22121212 : @OAI.NumberTheory.Transcendence.CurvePeriods.Bridge.Buffer L p) (x2212122 : OAI.NumberTheory.Transcendence.CurvePeriods.Bridge.Tiles.D t) (x2212211 : OAI.NumberTheory.Transcendence.CurvePeriods.Bridge.Tiles.P t) (x2212212 : OAI.NumberTheory.Transcendence.CurvePeriods.Bridge.Tiles.Rest t L) (x2212221 : @OAI.NumberTheory.Transcendence.CurvePeriods.Bridge.Env L p Y ec_h0) (x221222211 : OAI.NumberTheory.Transcendence.CurvePeriods.Bridge.Tiles.P t) (x221222212 : @OAI.NumberTheory.Transcendence.CurvePeriods.Bridge.Buffer L p) (x22122222 : OAI.NumberTheory.Transcendence.CurvePeriods.Bridge.Tiles.Tracks t L) (x2221 : OAI.NumberTheory.Transcendence.CurvePeriods.Shape.C (ec20782_6214_1_129 L p s)) (x22221 : @OAI.NumberTheory.Transcendence.CurvePeriods.Bridge.Env L p Y ec_h0) (x2222211 : OAI.NumberTheory.Transcendence.CurvePeriods.Bridge.Tiles.P t) (x2222212 : @OAI.NumberTheory.Transcendence.CurvePeriods.Bridge.Buffer L p) (x222222 : OAI.NumberTheory.Transcendence.CurvePeriods.Bridge.Tiles.Tracks t L) (x : @OAI.NumberTheory.Transcendence.CurvePeriods.Bridge.K₀ L p Y) (h : And (ec20782_6214_1_110 L p (ec20782_6214_1_150 L t p Y ec_h0 (ec20782_6214_1_197 L t p Y ec_h0 s (ec20782_6214_1_201 L t p Y ec_h0 s (ec20782_6214_1_220 L t p Y ec_h0 s (ec20782_6214_1_215 L t p Y ec_h0 s (ec20782_6214_1_76 L t x121 (ec20782_6214_1_80 L t x1221 x1222))) (ec20782_6214_1_218 L t p Y ec_h0 s (ec20782_6214_1_212 L t p Y ec_h0 s x211 (ec20782_6214_1_102 L t p Y ec_h0 x2121 (ec20782_6214_1_125 L t p Y ec_h0 x21221 (ec20782_6214_1_91 L t p (ec20782_6214_1_69 L t p x2122211 x2122212) x212222)))) (ec20782_6214_1_217 L t p Y ec_h0 s (ec20782_6214_1_213 L t p Y ec_h0 s x2211 (ec20782_6214_1_135 L t p Y ec_h0 (ec20782_6214_1_125 L t p Y ec_h0 x221211 (ec20782_6214_1_91 L t p (ec20782_6214_1_69 L t p x22121211 x22121212) x2212122)) (ec20782_6214_1_108 L t p Y ec_h0 (ec20782_6214_1_80 L t x2212211 x2212212) (ec20782_6214_1_106 L t p Y ec_h0 x2212221 (ec20782_6214_1_95 L t p (ec20782_6214_1_69 L t p x221222211 x221222212) x22122222))))) (ec20782_6214_1_214 L t p Y ec_h0 s x2221 (ec20782_6214_1_106 L t p Y ec_h0 x22221 (ec20782_6214_1_95 L t p (ec20782_6214_1_69 L t p x2222211 x2222212) x222222))))))))) (ec20782_6214_1_39 L p Y x)) (ec20782_6214_1_87 L t p Y ec_h0 (ec20782_6214_1_100 L t p Y ec_h0 (ec20782_6214_1_147 L t p Y ec_h0 (ec20782_6214_1_197 L t p Y ec_h0 s (ec20782_6214_1_201 L t p Y ec_h0 s (ec20782_6214_1_220 L t p Y ec_h0 s (ec20782_6214_1_215 L t p Y ec_h0 s (ec20782_6214_1_76 L t x121 (ec20782_6214_1_80 L t x1221 x1222))) (ec20782_6214_1_218 L t p Y ec_h0 s (ec20782_6214_1_212 L t p Y ec_h0 s x211 (ec20782_6214_1_102 L t p Y ec_h0 x2121 (ec20782_6214_1_125 L t p Y ec_h0 x21221 (ec20782_6214_1_91 L t p (ec20782_6214_1_69 L t p x2122211 x2122212) x212222)))) (ec20782_6214_1_217 L t p Y ec_h0 s (ec20782_6214_1_213 L t p Y ec_h0 s x2211 (ec20782_6214_1_135 L t p Y ec_h0 (ec20782_6214_1_125 L t p Y ec_h0 x221211 (ec20782_6214_1_91 L t p (ec20782_6214_1_69 L t p x22121211 x22121212) x2212122)) (ec20782_6214_1_108 L t p Y ec_h0 (ec20782_6214_1_80 L t x2212211 x2212212) (ec20782_6214_1_106 L t p Y ec_h0 x2212221 (ec20782_6214_1_95 L t p (ec20782_6214_1_69 L t p x221222211 x221222212) x22122222))))) (ec20782_6214_1_214 L t p Y ec_h0 s x2221 (ec20782_6214_1_106 L t p Y ec_h0 x22221 (ec20782_6214_1_95 L t p (ec20782_6214_1_69 L t p x2222211 x2222212) x222222)))))))))) (ec20782_6214_1_125 L t p Y ec_h0 (ec20782_6214_1_52 L p Y ec_h0 x) (ec20782_6214_1_169 L t p Y ec_h0 s ec_h3 a (ec20782_6214_1_97 L t p Y ec_h0 (ec20782_6214_1_147 L t p Y ec_h0 (ec20782_6214_1_197 L t p Y ec_h0 s (ec20782_6214_1_201 L t p Y ec_h0 s (ec20782_6214_1_220 L t p Y ec_h0 s (ec20782_6214_1_215 L t p Y ec_h0 s (ec20782_6214_1_76 L t x121 (ec20782_6214_1_80 L t x1221 x1222))) (ec20782_6214_1_218 L t p Y ec_h0 s (ec20782_6214_1_212 L t p Y ec_h0 s x211 (ec20782_6214_1_102 L t p Y ec_h0 x2121 (ec20782_6214_1_125 L t p Y ec_h0 x21221 (ec20782_6214_1_91 L t p (ec20782_6214_1_69 L t p x2122211 x2122212) x212222)))) (ec20782_6214_1_217 L t p Y ec_h0 s (ec20782_6214_1_213 L t p Y ec_h0 s x2211 (ec20782_6214_1_135 L t p Y ec_h0 (ec20782_6214_1_125 L t p Y ec_h0 x221211 (ec20782_6214_1_91 L t p (ec20782_6214_1_69 L t p x22121211 x22121212) x2212122)) (ec20782_6214_1_108 L t p Y ec_h0 (ec20782_6214_1_80 L t x2212211 x2212212) (ec20782_6214_1_106 L t p Y ec_h0 x2212221 (ec20782_6214_1_95 L t p (ec20782_6214_1_69 L t p x221222211 x221222212) x22122222))))) (ec20782_6214_1_214 L t p Y ec_h0 s x2221 (ec20782_6214_1_106 L t p Y ec_h0 x22221 (ec20782_6214_1_95 L t p (ec20782_6214_1_69 L t p x2222211 x2222212) x222222)))))))))))))) ↦ ec20782_6214_1_954 L t p Y ec_h0 x21221 x2122211 x2122212 x212222 (ec20782_6214_1_934 L t p Y ec_h0 s ec_h3 a x2121 x) (ec20782_6214_1_965 L t p Y ec_h0 s ec_h3 a x121 x1221 x1222 x211 x2121 x21221 x2122211 x2122212 x212222 x2211 x221211 x22121211 x22121212 x2212122 x2212211 x2212212 x2212221 x221222211 x221222212 x22122222 x2221 x22221 x2222211 x2222212 x222222 x h)

theorem ec20782_6214_1_975 :
    ∀ (L : Nat) (t : OAI.NumberTheory.Transcendence.CurvePeriods.Bridge.Tiles) (p : OAI.NumberTheory.Transcendence.CurvePeriods.Pace L) (Y : Type) (ec_h0 : Fintype Y) (s : Nat) (ec_h3 : @NeZero Nat (@MulZeroClass.toZero Nat Nat.instMulZeroClass) (@OAI.NumberTheory.Transcendence.CurvePeriods.Bridge.M L p)) (a : OAI.NumberTheory.Transcendence.CurvePeriods.Shape.A (@OAI.NumberTheory.Transcendence.CurvePeriods.Bridge.Format L t p Y ec_h0 s ec_h3)) (x121 : OAI.NumberTheory.Transcendence.CurvePeriods.Bridge.Tiles.D t) (x1221 : OAI.NumberTheory.Transcendence.CurvePeriods.Bridge.Tiles.P t) (x1222 : OAI.NumberTheory.Transcendence.CurvePeriods.Bridge.Tiles.Rest t L) (x211 : OAI.NumberTheory.Transcendence.CurvePeriods.Shape.A (ec20782_6214_1_129 L p s)) (x2121 : OAI.NumberTheory.Transcendence.CurvePeriods.Bridge.Tiles.D t) (x21221 : @OAI.NumberTheory.Transcendence.CurvePeriods.Bridge.Env L p Y ec_h0) (x2122211 : OAI.NumberTheory.Transcendence.CurvePeriods.Bridge.Tiles.P t) (x2122212 : @OAI.NumberTheory.Transcendence.CurvePeriods.Bridge.Buffer L p) (x212222 : OAI.NumberTheory.Transcendence.CurvePeriods.Bridge.Tiles.D t) (x2211 : OAI.NumberTheory.Transcendence.CurvePeriods.Shape.B (ec20782_6214_1_129 L p s)) (x221211 : @OAI.NumberTheory.Transcendence.CurvePeriods.Bridge.Env L p Y ec_h0) (x22121211 : OAI.NumberTheory.Transcendence.CurvePeriods.Bridge.Tiles.P t) (x22121212 : @OAI.NumberTheory.Transcendence.CurvePeriods.Bridge.Buffer L p) (x2212122 : OAI.NumberTheory.Transcendence.CurvePeriods.Bridge.Tiles.D t) (x2212211 : OAI.NumberTheory.Transcendence.CurvePeriods.Bridge.Tiles.P t) (x2212212 : OAI.NumberTheory.Transcendence.CurvePeriods.Bridge.Tiles.Rest t L) (x2212221 : @OAI.NumberTheory.Transcendence.CurvePeriods.Bridge.Env L p Y ec_h0) (x221222211 : OAI.NumberTheory.Transcendence.CurvePeriods.Bridge.Tiles.P t) (x221222212 : @OAI.NumberTheory.Transcendence.CurvePeriods.Bridge.Buffer L p) (x22122222 : OAI.NumberTheory.Transcendence.CurvePeriods.Bridge.Tiles.Tracks t L) (x2221 : OAI.NumberTheory.Transcendence.CurvePeriods.Shape.C (ec20782_6214_1_129 L p s)) (x22221 : @OAI.NumberTheory.Transcendence.CurvePeriods.Bridge.Env L p Y ec_h0) (x2222211 : OAI.NumberTheory.Transcendence.CurvePeriods.Bridge.Tiles.P t) (x2222212 : @OAI.NumberTheory.Transcendence.CurvePeriods.Bridge.Buffer L p) (x222222 : OAI.NumberTheory.Transcendence.CurvePeriods.Bridge.Tiles.Tracks t L) (x : @OAI.NumberTheory.Transcendence.CurvePeriods.Bridge.K₀ L p Y), And (ec20782_6214_1_110 L p (ec20782_6214_1_150 L t p Y ec_h0 (ec20782_6214_1_197 L t p Y ec_h0 s (ec20782_6214_1_201 L t p Y ec_h0 s (ec20782_6214_1_220 L t p Y ec_h0 s (ec20782_6214_1_215 L t p Y ec_h0 s (ec20782_6214_1_76 L t x121 (ec20782_6214_1_80 L t x1221 x1222))) (ec20782_6214_1_218 L t p Y ec_h0 s (ec20782_6214_1_212 L t p Y ec_h0 s x211 (ec20782_6214_1_102 L t p Y ec_h0 x2121 (ec20782_6214_1_125 L t p Y ec_h0 x21221 (ec20782_6214_1_91 L t p (ec20782_6214_1_69 L t p x2122211 x2122212) x212222)))) (ec20782_6214_1_217 L t p Y ec_h0 s (ec20782_6214_1_213 L t p Y ec_h0 s x2211 (ec20782_6214_1_135 L t p Y ec_h0 (ec20782_6214_1_125 L t p Y ec_h0 x221211 (ec20782_6214_1_91 L t p (ec20782_6214_1_69 L t p x22121211 x22121212) x2212122)) (ec20782_6214_1_108 L t p Y ec_h0 (ec20782_6214_1_80 L t x2212211 x2212212) (ec20782_6214_1_106 L t p Y ec_h0 x2212221 (ec20782_6214_1_95 L t p (ec20782_6214_1_69 L t p x221222211 x221222212) x22122222))))) (ec20782_6214_1_214 L t p Y ec_h0 s x2221 (ec20782_6214_1_106 L t p Y ec_h0 x22221 (ec20782_6214_1_95 L t p (ec20782_6214_1_69 L t p x2222211 x2222212) x222222))))))))) (ec20782_6214_1_39 L p Y x)) (ec20782_6214_1_87 L t p Y ec_h0 (ec20782_6214_1_100 L t p Y ec_h0 (ec20782_6214_1_147 L t p Y ec_h0 (ec20782_6214_1_197 L t p Y ec_h0 s (ec20782_6214_1_201 L t p Y ec_h0 s (ec20782_6214_1_220 L t p Y ec_h0 s (ec20782_6214_1_215 L t p Y ec_h0 s (ec20782_6214_1_76 L t x121 (ec20782_6214_1_80 L t x1221 x1222))) (ec20782_6214_1_218 L t p Y ec_h0 s (ec20782_6214_1_212 L t p Y ec_h0 s x211 (ec20782_6214_1_102 L t p Y ec_h0 x2121 (ec20782_6214_1_125 L t p Y ec_h0 x21221 (ec20782_6214_1_91 L t p (ec20782_6214_1_69 L t p x2122211 x2122212) x212222)))) (ec20782_6214_1_217 L t p Y ec_h0 s (ec20782_6214_1_213 L t p Y ec_h0 s x2211 (ec20782_6214_1_135 L t p Y ec_h0 (ec20782_6214_1_125 L t p Y ec_h0 x221211 (ec20782_6214_1_91 L t p (ec20782_6214_1_69 L t p x22121211 x22121212) x2212122)) (ec20782_6214_1_108 L t p Y ec_h0 (ec20782_6214_1_80 L t x2212211 x2212212) (ec20782_6214_1_106 L t p Y ec_h0 x2212221 (ec20782_6214_1_95 L t p (ec20782_6214_1_69 L t p x221222211 x221222212) x22122222))))) (ec20782_6214_1_214 L t p Y ec_h0 s x2221 (ec20782_6214_1_106 L t p Y ec_h0 x22221 (ec20782_6214_1_95 L t p (ec20782_6214_1_69 L t p x2222211 x2222212) x222222)))))))))) (ec20782_6214_1_125 L t p Y ec_h0 (ec20782_6214_1_52 L p Y ec_h0 x) (ec20782_6214_1_169 L t p Y ec_h0 s ec_h3 a (ec20782_6214_1_97 L t p Y ec_h0 (ec20782_6214_1_147 L t p Y ec_h0 (ec20782_6214_1_197 L t p Y ec_h0 s (ec20782_6214_1_201 L t p Y ec_h0 s (ec20782_6214_1_220 L t p Y ec_h0 s (ec20782_6214_1_215 L t p Y ec_h0 s (ec20782_6214_1_76 L t x121 (ec20782_6214_1_80 L t x1221 x1222))) (ec20782_6214_1_218 L t p Y ec_h0 s (ec20782_6214_1_212 L t p Y ec_h0 s x211 (ec20782_6214_1_102 L t p Y ec_h0 x2121 (ec20782_6214_1_125 L t p Y ec_h0 x21221 (ec20782_6214_1_91 L t p (ec20782_6214_1_69 L t p x2122211 x2122212) x212222)))) (ec20782_6214_1_217 L t p Y ec_h0 s (ec20782_6214_1_213 L t p Y ec_h0 s x2211 (ec20782_6214_1_135 L t p Y ec_h0 (ec20782_6214_1_125 L t p Y ec_h0 x221211 (ec20782_6214_1_91 L t p (ec20782_6214_1_69 L t p x22121211 x22121212) x2212122)) (ec20782_6214_1_108 L t p Y ec_h0 (ec20782_6214_1_80 L t x2212211 x2212212) (ec20782_6214_1_106 L t p Y ec_h0 x2212221 (ec20782_6214_1_95 L t p (ec20782_6214_1_69 L t p x221222211 x221222212) x22122222))))) (ec20782_6214_1_214 L t p Y ec_h0 s x2221 (ec20782_6214_1_106 L t p Y ec_h0 x22221 (ec20782_6214_1_95 L t p (ec20782_6214_1_69 L t p x2222211 x2222212) x222222))))))))))))) → @Eq (@OAI.NumberTheory.Transcendence.CurvePeriods.Bridge.Tiles.Head L t p) (@Prod.fst (@OAI.NumberTheory.Transcendence.CurvePeriods.Bridge.Tiles.Head L t p) (OAI.NumberTheory.Transcendence.CurvePeriods.Bridge.Tiles.D t) (ec20782_6214_1_908 L t p x2122211 x2122212 x212222)) (@Prod.fst (@OAI.NumberTheory.Transcendence.CurvePeriods.Bridge.Tiles.Head L t p) (OAI.NumberTheory.Transcendence.CurvePeriods.Bridge.Tiles.D t) (ec20782_6214_1_901 L t p Y ec_h0 s ec_h3 a x2121)) :=
  fun (L : Nat) (t : OAI.NumberTheory.Transcendence.CurvePeriods.Bridge.Tiles) (p : OAI.NumberTheory.Transcendence.CurvePeriods.Pace L) (Y : Type) (ec_h0 : Fintype Y) (s : Nat) (ec_h3 : @NeZero Nat (@MulZeroClass.toZero Nat Nat.instMulZeroClass) (@OAI.NumberTheory.Transcendence.CurvePeriods.Bridge.M L p)) (a : OAI.NumberTheory.Transcendence.CurvePeriods.Shape.A (@OAI.NumberTheory.Transcendence.CurvePeriods.Bridge.Format L t p Y ec_h0 s ec_h3)) (x121 : OAI.NumberTheory.Transcendence.CurvePeriods.Bridge.Tiles.D t) (x1221 : OAI.NumberTheory.Transcendence.CurvePeriods.Bridge.Tiles.P t) (x1222 : OAI.NumberTheory.Transcendence.CurvePeriods.Bridge.Tiles.Rest t L) (x211 : OAI.NumberTheory.Transcendence.CurvePeriods.Shape.A (ec20782_6214_1_129 L p s)) (x2121 : OAI.NumberTheory.Transcendence.CurvePeriods.Bridge.Tiles.D t) (x21221 : @OAI.NumberTheory.Transcendence.CurvePeriods.Bridge.Env L p Y ec_h0) (x2122211 : OAI.NumberTheory.Transcendence.CurvePeriods.Bridge.Tiles.P t) (x2122212 : @OAI.NumberTheory.Transcendence.CurvePeriods.Bridge.Buffer L p) (x212222 : OAI.NumberTheory.Transcendence.CurvePeriods.Bridge.Tiles.D t) (x2211 : OAI.NumberTheory.Transcendence.CurvePeriods.Shape.B (ec20782_6214_1_129 L p s)) (x221211 : @OAI.NumberTheory.Transcendence.CurvePeriods.Bridge.Env L p Y ec_h0) (x22121211 : OAI.NumberTheory.Transcendence.CurvePeriods.Bridge.Tiles.P t) (x22121212 : @OAI.NumberTheory.Transcendence.CurvePeriods.Bridge.Buffer L p) (x2212122 : OAI.NumberTheory.Transcendence.CurvePeriods.Bridge.Tiles.D t) (x2212211 : OAI.NumberTheory.Transcendence.CurvePeriods.Bridge.Tiles.P t) (x2212212 : OAI.NumberTheory.Transcendence.CurvePeriods.Bridge.Tiles.Rest t L) (x2212221 : @OAI.NumberTheory.Transcendence.CurvePeriods.Bridge.Env L p Y ec_h0) (x221222211 : OAI.NumberTheory.Transcendence.CurvePeriods.Bridge.Tiles.P t) (x221222212 : @OAI.NumberTheory.Transcendence.CurvePeriods.Bridge.Buffer L p) (x22122222 : OAI.NumberTheory.Transcendence.CurvePeriods.Bridge.Tiles.Tracks t L) (x2221 : OAI.NumberTheory.Transcendence.CurvePeriods.Shape.C (ec20782_6214_1_129 L p s)) (x22221 : @OAI.NumberTheory.Transcendence.CurvePeriods.Bridge.Env L p Y ec_h0) (x2222211 : OAI.NumberTheory.Transcendence.CurvePeriods.Bridge.Tiles.P t) (x2222212 : @OAI.NumberTheory.Transcendence.CurvePeriods.Bridge.Buffer L p) (x222222 : OAI.NumberTheory.Transcendence.CurvePeriods.Bridge.Tiles.Tracks t L) (x : @OAI.NumberTheory.Transcendence.CurvePeriods.Bridge.K₀ L p Y) (h : And (ec20782_6214_1_110 L p (ec20782_6214_1_150 L t p Y ec_h0 (ec20782_6214_1_197 L t p Y ec_h0 s (ec20782_6214_1_201 L t p Y ec_h0 s (ec20782_6214_1_220 L t p Y ec_h0 s (ec20782_6214_1_215 L t p Y ec_h0 s (ec20782_6214_1_76 L t x121 (ec20782_6214_1_80 L t x1221 x1222))) (ec20782_6214_1_218 L t p Y ec_h0 s (ec20782_6214_1_212 L t p Y ec_h0 s x211 (ec20782_6214_1_102 L t p Y ec_h0 x2121 (ec20782_6214_1_125 L t p Y ec_h0 x21221 (ec20782_6214_1_91 L t p (ec20782_6214_1_69 L t p x2122211 x2122212) x212222)))) (ec20782_6214_1_217 L t p Y ec_h0 s (ec20782_6214_1_213 L t p Y ec_h0 s x2211 (ec20782_6214_1_135 L t p Y ec_h0 (ec20782_6214_1_125 L t p Y ec_h0 x221211 (ec20782_6214_1_91 L t p (ec20782_6214_1_69 L t p x22121211 x22121212) x2212122)) (ec20782_6214_1_108 L t p Y ec_h0 (ec20782_6214_1_80 L t x2212211 x2212212) (ec20782_6214_1_106 L t p Y ec_h0 x2212221 (ec20782_6214_1_95 L t p (ec20782_6214_1_69 L t p x221222211 x221222212) x22122222))))) (ec20782_6214_1_214 L t p Y ec_h0 s x2221 (ec20782_6214_1_106 L t p Y ec_h0 x22221 (ec20782_6214_1_95 L t p (ec20782_6214_1_69 L t p x2222211 x2222212) x222222))))))))) (ec20782_6214_1_39 L p Y x)) (ec20782_6214_1_87 L t p Y ec_h0 (ec20782_6214_1_100 L t p Y ec_h0 (ec20782_6214_1_147 L t p Y ec_h0 (ec20782_6214_1_197 L t p Y ec_h0 s (ec20782_6214_1_201 L t p Y ec_h0 s (ec20782_6214_1_220 L t p Y ec_h0 s (ec20782_6214_1_215 L t p Y ec_h0 s (ec20782_6214_1_76 L t x121 (ec20782_6214_1_80 L t x1221 x1222))) (ec20782_6214_1_218 L t p Y ec_h0 s (ec20782_6214_1_212 L t p Y ec_h0 s x211 (ec20782_6214_1_102 L t p Y ec_h0 x2121 (ec20782_6214_1_125 L t p Y ec_h0 x21221 (ec20782_6214_1_91 L t p (ec20782_6214_1_69 L t p x2122211 x2122212) x212222)))) (ec20782_6214_1_217 L t p Y ec_h0 s (ec20782_6214_1_213 L t p Y ec_h0 s x2211 (ec20782_6214_1_135 L t p Y ec_h0 (ec20782_6214_1_125 L t p Y ec_h0 x221211 (ec20782_6214_1_91 L t p (ec20782_6214_1_69 L t p x22121211 x22121212) x2212122)) (ec20782_6214_1_108 L t p Y ec_h0 (ec20782_6214_1_80 L t x2212211 x2212212) (ec20782_6214_1_106 L t p Y ec_h0 x2212221 (ec20782_6214_1_95 L t p (ec20782_6214_1_69 L t p x221222211 x221222212) x22122222))))) (ec20782_6214_1_214 L t p Y ec_h0 s x2221 (ec20782_6214_1_106 L t p Y ec_h0 x22221 (ec20782_6214_1_95 L t p (ec20782_6214_1_69 L t p x2222211 x2222212) x222222)))))))))) (ec20782_6214_1_125 L t p Y ec_h0 (ec20782_6214_1_52 L p Y ec_h0 x) (ec20782_6214_1_169 L t p Y ec_h0 s ec_h3 a (ec20782_6214_1_97 L t p Y ec_h0 (ec20782_6214_1_147 L t p Y ec_h0 (ec20782_6214_1_197 L t p Y ec_h0 s (ec20782_6214_1_201 L t p Y ec_h0 s (ec20782_6214_1_220 L t p Y ec_h0 s (ec20782_6214_1_215 L t p Y ec_h0 s (ec20782_6214_1_76 L t x121 (ec20782_6214_1_80 L t x1221 x1222))) (ec20782_6214_1_218 L t p Y ec_h0 s (ec20782_6214_1_212 L t p Y ec_h0 s x211 (ec20782_6214_1_102 L t p Y ec_h0 x2121 (ec20782_6214_1_125 L t p Y ec_h0 x21221 (ec20782_6214_1_91 L t p (ec20782_6214_1_69 L t p x2122211 x2122212) x212222)))) (ec20782_6214_1_217 L t p Y ec_h0 s (ec20782_6214_1_213 L t p Y ec_h0 s x2211 (ec20782_6214_1_135 L t p Y ec_h0 (ec20782_6214_1_125 L t p Y ec_h0 x221211 (ec20782_6214_1_91 L t p (ec20782_6214_1_69 L t p x22121211 x22121212) x2212122)) (ec20782_6214_1_108 L t p Y ec_h0 (ec20782_6214_1_80 L t x2212211 x2212212) (ec20782_6214_1_106 L t p Y ec_h0 x2212221 (ec20782_6214_1_95 L t p (ec20782_6214_1_69 L t p x221222211 x221222212) x22122222))))) (ec20782_6214_1_214 L t p Y ec_h0 s x2221 (ec20782_6214_1_106 L t p Y ec_h0 x22221 (ec20782_6214_1_95 L t p (ec20782_6214_1_69 L t p x2222211 x2222212) x222222)))))))))))))) ↦ ec20782_6214_1_925 L t p x2122211 x2122212 x212222 (ec20782_6214_1_901 L t p Y ec_h0 s ec_h3 a x2121) (ec20782_6214_1_973 L t p Y ec_h0 s ec_h3 a x121 x1221 x1222 x211 x2121 x21221 x2122211 x2122212 x212222 x2211 x221211 x22121211 x22121212 x2212122 x2212211 x2212212 x2212221 x221222211 x221222212 x22122222 x2221 x22221 x2222211 x2222212 x222222 x h)

theorem ec20782_6214_1_983 :
    ∀ (L : Nat) (t : OAI.NumberTheory.Transcendence.CurvePeriods.Bridge.Tiles) (p : OAI.NumberTheory.Transcendence.CurvePeriods.Pace L) (Y : Type) (ec_h0 : Fintype Y) (s : Nat) (x121 : OAI.NumberTheory.Transcendence.CurvePeriods.Bridge.Tiles.D t) (x1221 : OAI.NumberTheory.Transcendence.CurvePeriods.Bridge.Tiles.P t) (x1222 : OAI.NumberTheory.Transcendence.CurvePeriods.Bridge.Tiles.Rest t L) (x211 : OAI.NumberTheory.Transcendence.CurvePeriods.Shape.A (ec20782_6214_1_129 L p s)) (x2121 : OAI.NumberTheory.Transcendence.CurvePeriods.Bridge.Tiles.D t) (x21221 : @OAI.NumberTheory.Transcendence.CurvePeriods.Bridge.Env L p Y ec_h0) (x2122211 : OAI.NumberTheory.Transcendence.CurvePeriods.Bridge.Tiles.P t) (x2122212 : @OAI.NumberTheory.Transcendence.CurvePeriods.Bridge.Buffer L p) (x212222 : OAI.NumberTheory.Transcendence.CurvePeriods.Bridge.Tiles.D t) (x2211 : OAI.NumberTheory.Transcendence.CurvePeriods.Shape.B (ec20782_6214_1_129 L p s)) (x221211 : @OAI.NumberTheory.Transcendence.CurvePeriods.Bridge.Env L p Y ec_h0) (x22121211 : OAI.NumberTheory.Transcendence.CurvePeriods.Bridge.Tiles.P t) (x22121212 : @OAI.NumberTheory.Transcendence.CurvePeriods.Bridge.Buffer L p) (x2212122 : OAI.NumberTheory.Transcendence.CurvePeriods.Bridge.Tiles.D t) (x2212211 : OAI.NumberTheory.Transcendence.CurvePeriods.Bridge.Tiles.P t) (x2212212 : OAI.NumberTheory.Transcendence.CurvePeriods.Bridge.Tiles.Rest t L) (x2212221 : @OAI.NumberTheory.Transcendence.CurvePeriods.Bridge.Env L p Y ec_h0) (x221222211 : OAI.NumberTheory.Transcendence.CurvePeriods.Bridge.Tiles.P t) (x221222212 : @OAI.NumberTheory.Transcendence.CurvePeriods.Bridge.Buffer L p) (x22122222 : OAI.NumberTheory.Transcendence.CurvePeriods.Bridge.Tiles.Tracks t L) (x2221 : OAI.NumberTheory.Transcendence.CurvePeriods.Shape.C (ec20782_6214_1_129 L p s)) (x22221 : @OAI.NumberTheory.Transcendence.CurvePeriods.Bridge.Env L p Y ec_h0) (x2222211 : OAI.NumberTheory.Transcendence.CurvePeriods.Bridge.Tiles.P t) (x2222212 : @OAI.NumberTheory.Transcendence.CurvePeriods.Bridge.Buffer L p) (x222222 : OAI.NumberTheory.Transcendence.CurvePeriods.Bridge.Tiles.Tracks t L), And (ec20782_6214_1_17 t (ec20782_6214_1_63 L t (ec20782_6214_1_94 L t (ec20782_6214_1_203 L t p Y ec_h0 s (ec20782_6214_1_220 L t p Y ec_h0 s (ec20782_6214_1_215 L t p Y ec_h0 s (ec20782_6214_1_76 L t x121 (ec20782_6214_1_80 L t x1221 x1222))) (ec20782_6214_1_218 L t p Y ec_h0 s (ec20782_6214_1_212 L t p Y ec_h0 s x211 (ec20782_6214_1_102 L t p Y ec_h0 x2121 (ec20782_6214_1_125 L t p Y ec_h0 x21221 (ec20782_6214_1_91 L t p (ec20782_6214_1_69 L t p x2122211 x2122212) x212222)))) (ec20782_6214_1_217 L t p Y ec_h0 s (ec20782_6214_1_213 L t p Y ec_h0 s x2211 (ec20782_6214_1_135 L t p Y ec_h0 (ec20782_6214_1_125 L t p Y ec_h0 x221211 (ec20782_6214_1_91 L t p (ec20782_6214_1_69 L t p x22121211 x22121212) x2212122)) (ec20782_6214_1_108 L t p Y ec_h0 (ec20782_6214_1_80 L t x2212211 x2212212) (ec20782_6214_1_106 L t p Y ec_h0 x2212221 (ec20782_6214_1_95 L t p (ec20782_6214_1_69 L t p x221222211 x221222212) x22122222))))) (ec20782_6214_1_214 L t p Y ec_h0 s x2221 (ec20782_6214_1_106 L t p Y ec_h0 x22221 (ec20782_6214_1_95 L t p (ec20782_6214_1_69 L t p x2222211 x2222212) x222222))))))))) (ec20782_6214_1_97 L t p Y ec_h0 (ec20782_6214_1_147 L t p Y ec_h0 (ec20782_6214_1_197 L t p Y ec_h0 s (ec20782_6214_1_201 L t p Y ec_h0 s (ec20782_6214_1_220 L t p Y ec_h0 s (ec20782_6214_1_215 L t p Y ec_h0 s (ec20782_6214_1_76 L t x121 (ec20782_6214_1_80 L t x1221 x1222))) (ec20782_6214_1_218 L t p Y ec_h0 s (ec20782_6214_1_212 L t p Y ec_h0 s x211 (ec20782_6214_1_102 L t p Y ec_h0 x2121 (ec20782_6214_1_125 L t p Y ec_h0 x21221 (ec20782_6214_1_91 L t p (ec20782_6214_1_69 L t p x2122211 x2122212) x212222)))) (ec20782_6214_1_217 L t p Y ec_h0 s (ec20782_6214_1_213 L t p Y ec_h0 s x2211 (ec20782_6214_1_135 L t p Y ec_h0 (ec20782_6214_1_125 L t p Y ec_h0 x221211 (ec20782_6214_1_91 L t p (ec20782_6214_1_69 L t p x22121211 x22121212) x2212122)) (ec20782_6214_1_108 L t p Y ec_h0 (ec20782_6214_1_80 L t x2212211 x2212212) (ec20782_6214_1_106 L t p Y ec_h0 x2212221 (ec20782_6214_1_95 L t p (ec20782_6214_1_69 L t p x221222211 x221222212) x22122222))))) (ec20782_6214_1_214 L t p Y ec_h0 s x2221 (ec20782_6214_1_106 L t p Y ec_h0 x22221 (ec20782_6214_1_95 L t p (ec20782_6214_1_69 L t p x2222211 x2222212) x222222))))))))))) (And (ec20782_6214_1_36 L t (ec20782_6214_1_75 L t (ec20782_6214_1_94 L t (ec20782_6214_1_203 L t p Y ec_h0 s (ec20782_6214_1_220 L t p Y ec_h0 s (ec20782_6214_1_215 L t p Y ec_h0 s (ec20782_6214_1_76 L t x121 (ec20782_6214_1_80 L t x1221 x1222))) (ec20782_6214_1_218 L t p Y ec_h0 s (ec20782_6214_1_212 L t p Y ec_h0 s x211 (ec20782_6214_1_102 L t p Y ec_h0 x2121 (ec20782_6214_1_125 L t p Y ec_h0 x21221 (ec20782_6214_1_91 L t p (ec20782_6214_1_69 L t p x2122211 x2122212) x212222)))) (ec20782_6214_1_217 L t p Y ec_h0 s (ec20782_6214_1_213 L t p Y ec_h0 s x2211 (ec20782_6214_1_135 L t p Y ec_h0 (ec20782_6214_1_125 L t p Y ec_h0 x221211 (ec20782_6214_1_91 L t p (ec20782_6214_1_69 L t p x22121211 x22121212) x2212122)) (ec20782_6214_1_108 L t p Y ec_h0 (ec20782_6214_1_80 L t x2212211 x2212212) (ec20782_6214_1_106 L t p Y ec_h0 x2212221 (ec20782_6214_1_95 L t p (ec20782_6214_1_69 L t p x221222211 x221222212) x22122222))))) (ec20782_6214_1_214 L t p Y ec_h0 s x2221 (ec20782_6214_1_106 L t p Y ec_h0 x22221 (ec20782_6214_1_95 L t p (ec20782_6214_1_69 L t p x2222211 x2222212) x222222))))))))) (ec20782_6214_1_109 L t p Y ec_h0 (ec20782_6214_1_131 L t p Y ec_h0 (ec20782_6214_1_164 L t p Y ec_h0 s (ec20782_6214_1_187 L t p Y ec_h0 s (ec20782_6214_1_196 L t p Y ec_h0 s (ec20782_6214_1_201 L t p Y ec_h0 s (ec20782_6214_1_220 L t p Y ec_h0 s (ec20782_6214_1_215 L t p Y ec_h0 s (ec20782_6214_1_76 L t x121 (ec20782_6214_1_80 L t x1221 x1222))) (ec20782_6214_1_218 L t p Y ec_h0 s (ec20782_6214_1_212 L t p Y ec_h0 s x211 (ec20782_6214_1_102 L t p Y ec_h0 x2121 (ec20782_6214_1_125 L t p Y ec_h0 x21221 (ec20782_6214_1_91 L t p (ec20782_6214_1_69 L t p x2122211 x2122212) x212222)))) (ec20782_6214_1_217 L t p Y ec_h0 s (ec20782_6214_1_213 L t p Y ec_h0 s x2211 (ec20782_6214_1_135 L t p Y ec_h0 (ec20782_6214_1_125 L t p Y ec_h0 x221211 (ec20782_6214_1_91 L t p (ec20782_6214_1_69 L t p x22121211 x22121212) x2212122)) (ec20782_6214_1_108 L t p Y ec_h0 (ec20782_6214_1_80 L t x2212211 x2212212) (ec20782_6214_1_106 L t p Y ec_h0 x2212221 (ec20782_6214_1_95 L t p (ec20782_6214_1_69 L t p x221222211 x221222212) x22122222))))) (ec20782_6214_1_214 L t p Y ec_h0 s x2221 (ec20782_6214_1_106 L t p Y ec_h0 x22221 (ec20782_6214_1_95 L t p (ec20782_6214_1_69 L t p x2222211 x2222212) x222222))))))))))))) (And (ec20782_6214_1_87 L t p Y ec_h0 (ec20782_6214_1_100 L t p Y ec_h0 (ec20782_6214_1_147 L t p Y ec_h0 (ec20782_6214_1_197 L t p Y ec_h0 s (ec20782_6214_1_201 L t p Y ec_h0 s (ec20782_6214_1_220 L t p Y ec_h0 s (ec20782_6214_1_215 L t p Y ec_h0 s (ec20782_6214_1_76 L t x121 (ec20782_6214_1_80 L t x1221 x1222))) (ec20782_6214_1_218 L t p Y ec_h0 s (ec20782_6214_1_212 L t p Y ec_h0 s x211 (ec20782_6214_1_102 L t p Y ec_h0 x2121 (ec20782_6214_1_125 L t p Y ec_h0 x21221 (ec20782_6214_1_91 L t p (ec20782_6214_1_69 L t p x2122211 x2122212) x212222)))) (ec20782_6214_1_217 L t p Y ec_h0 s (ec20782_6214_1_213 L t p Y ec_h0 s x2211 (ec20782_6214_1_135 L t p Y ec_h0 (ec20782_6214_1_125 L t p Y ec_h0 x221211 (ec20782_6214_1_91 L t p (ec20782_6214_1_69 L t p x22121211 x22121212) x2212122)) (ec20782_6214_1_108 L t p Y ec_h0 (ec20782_6214_1_80 L t x2212211 x2212212) (ec20782_6214_1_106 L t p Y ec_h0 x2212221 (ec20782_6214_1_95 L t p (ec20782_6214_1_69 L t p x221222211 x221222212) x22122222))))) (ec20782_6214_1_214 L t p Y ec_h0 s x2221 (ec20782_6214_1_106 L t p Y ec_h0 x22221 (ec20782_6214_1_95 L t p (ec20782_6214_1_69 L t p x2222211 x2222212) x222222)))))))))) (ec20782_6214_1_133 L t p Y ec_h0 (ec20782_6214_1_164 L t p Y ec_h0 s (ec20782_6214_1_187 L t p Y ec_h0 s (ec20782_6214_1_196 L t p Y ec_h0 s (ec20782_6214_1_201 L t p Y ec_h0 s (ec20782_6214_1_220 L t p Y ec_h0 s (ec20782_6214_1_215 L t p Y ec_h0 s (ec20782_6214_1_76 L t x121 (ec20782_6214_1_80 L t x1221 x1222))) (ec20782_6214_1_218 L t p Y ec_h0 s (ec20782_6214_1_212 L t p Y ec_h0 s x211 (ec20782_6214_1_102 L t p Y ec_h0 x2121 (ec20782_6214_1_125 L t p Y ec_h0 x21221 (ec20782_6214_1_91 L t p (ec20782_6214_1_69 L t p x2122211 x2122212) x212222)))) (ec20782_6214_1_217 L t p Y ec_h0 s (ec20782_6214_1_213 L t p Y ec_h0 s x2211 (ec20782_6214_1_135 L t p Y ec_h0 (ec20782_6214_1_125 L t p Y ec_h0 x221211 (ec20782_6214_1_91 L t p (ec20782_6214_1_69 L t p x22121211 x22121212) x2212122)) (ec20782_6214_1_108 L t p Y ec_h0 (ec20782_6214_1_80 L t x2212211 x2212212) (ec20782_6214_1_106 L t p Y ec_h0 x2212221 (ec20782_6214_1_95 L t p (ec20782_6214_1_69 L t p x221222211 x221222212) x22122222))))) (ec20782_6214_1_214 L t p Y ec_h0 s x2221 (ec20782_6214_1_106 L t p Y ec_h0 x22221 (ec20782_6214_1_95 L t p (ec20782_6214_1_69 L t p x2222211 x2222212) x222222)))))))))))) (ec20782_6214_1_92 L t p Y ec_h0 (ec20782_6214_1_117 L t p Y ec_h0 (ec20782_6214_1_131 L t p Y ec_h0 (ec20782_6214_1_164 L t p Y ec_h0 s (ec20782_6214_1_187 L t p Y ec_h0 s (ec20782_6214_1_196 L t p Y ec_h0 s (ec20782_6214_1_201 L t p Y ec_h0 s (ec20782_6214_1_220 L t p Y ec_h0 s (ec20782_6214_1_215 L t p Y ec_h0 s (ec20782_6214_1_76 L t x121 (ec20782_6214_1_80 L t x1221 x1222))) (ec20782_6214_1_218 L t p Y ec_h0 s (ec20782_6214_1_212 L t p Y ec_h0 s x211 (ec20782_6214_1_102 L t p Y ec_h0 x2121 (ec20782_6214_1_125 L t p Y ec_h0 x21221 (ec20782_6214_1_91 L t p (ec20782_6214_1_69 L t p x2122211 x2122212) x212222)))) (ec20782_6214_1_217 L t p Y ec_h0 s (ec20782_6214_1_213 L t p Y ec_h0 s x2211 (ec20782_6214_1_135 L t p Y ec_h0 (ec20782_6214_1_125 L t p Y ec_h0 x221211 (ec20782_6214_1_91 L t p (ec20782_6214_1_69 L t p x22121211 x22121212) x2212122)) (ec20782_6214_1_108 L t p Y ec_h0 (ec20782_6214_1_80 L t x2212211 x2212212) (ec20782_6214_1_106 L t p Y ec_h0 x2212221 (ec20782_6214_1_95 L t p (ec20782_6214_1_69 L t p x221222211 x221222212) x22122222))))) (ec20782_6214_1_214 L t p Y ec_h0 s x2221 (ec20782_6214_1_106 L t p Y ec_h0 x22221 (ec20782_6214_1_95 L t p (ec20782_6214_1_69 L t p x2222211 x2222212) x222222)))))))))))) (ec20782_6214_1_128 L t p Y ec_h0 (ec20782_6214_1_188 L t p Y ec_h0 s (ec20782_6214_1_196 L t p Y ec_h0 s (ec20782_6214_1_201 L t p Y ec_h0 s (ec20782_6214_1_220 L t p Y ec_h0 s (ec20782_6214_1_215 L t p Y ec_h0 s (ec20782_6214_1_76 L t x121 (ec20782_6214_1_80 L t x1221 x1222))) (ec20782_6214_1_218 L t p Y ec_h0 s (ec20782_6214_1_212 L t p Y ec_h0 s x211 (ec20782_6214_1_102 L t p Y ec_h0 x2121 (ec20782_6214_1_125 L t p Y ec_h0 x21221 (ec20782_6214_1_91 L t p (ec20782_6214_1_69 L t p x2122211 x2122212) x212222)))) (ec20782_6214_1_217 L t p Y ec_h0 s (ec20782_6214_1_213 L t p Y ec_h0 s x2211 (ec20782_6214_1_135 L t p Y ec_h0 (ec20782_6214_1_125 L t p Y ec_h0 x221211 (ec20782_6214_1_91 L t p (ec20782_6214_1_69 L t p x22121211 x22121212) x2212122)) (ec20782_6214_1_108 L t p Y ec_h0 (ec20782_6214_1_80 L t x2212211 x2212212) (ec20782_6214_1_106 L t p Y ec_h0 x2212221 (ec20782_6214_1_95 L t p (ec20782_6214_1_69 L t p x221222211 x221222212) x22122222))))) (ec20782_6214_1_214 L t p Y ec_h0 s x2221 (ec20782_6214_1_106 L t p Y ec_h0 x22221 (ec20782_6214_1_95 L t p (ec20782_6214_1_69 L t p x2222211 x2222212) x222222))))))))))))) → And (ec20782_6214_1_941 L t p Y ec_h0 x21221 x2122211 x2122212 x212222 (ec20782_6214_1_929 L t p Y ec_h0 x221211 x22121211 x22121212 x2212122)) (ec20782_6214_1_844 L t p Y ec_h0 (ec20782_6214_1_927 L t p Y ec_h0 x2212221 x221222211 x221222212 x22122222) (ec20782_6214_1_928 L t p Y ec_h0 x22221 x2222211 x2222212 x222222)) :=
  fun (L : Nat) (t : OAI.NumberTheory.Transcendence.CurvePeriods.Bridge.Tiles) (p : OAI.NumberTheory.Transcendence.CurvePeriods.Pace L) (Y : Type) (ec_h0 : Fintype Y) (s : Nat) (x121 : OAI.NumberTheory.Transcendence.CurvePeriods.Bridge.Tiles.D t) (x1221 : OAI.NumberTheory.Transcendence.CurvePeriods.Bridge.Tiles.P t) (x1222 : OAI.NumberTheory.Transcendence.CurvePeriods.Bridge.Tiles.Rest t L) (x211 : OAI.NumberTheory.Transcendence.CurvePeriods.Shape.A (ec20782_6214_1_129 L p s)) (x2121 : OAI.NumberTheory.Transcendence.CurvePeriods.Bridge.Tiles.D t) (x21221 : @OAI.NumberTheory.Transcendence.CurvePeriods.Bridge.Env L p Y ec_h0) (x2122211 : OAI.NumberTheory.Transcendence.CurvePeriods.Bridge.Tiles.P t) (x2122212 : @OAI.NumberTheory.Transcendence.CurvePeriods.Bridge.Buffer L p) (x212222 : OAI.NumberTheory.Transcendence.CurvePeriods.Bridge.Tiles.D t) (x2211 : OAI.NumberTheory.Transcendence.CurvePeriods.Shape.B (ec20782_6214_1_129 L p s)) (x221211 : @OAI.NumberTheory.Transcendence.CurvePeriods.Bridge.Env L p Y ec_h0) (x22121211 : OAI.NumberTheory.Transcendence.CurvePeriods.Bridge.Tiles.P t) (x22121212 : @OAI.NumberTheory.Transcendence.CurvePeriods.Bridge.Buffer L p) (x2212122 : OAI.NumberTheory.Transcendence.CurvePeriods.Bridge.Tiles.D t) (x2212211 : OAI.NumberTheory.Transcendence.CurvePeriods.Bridge.Tiles.P t) (x2212212 : OAI.NumberTheory.Transcendence.CurvePeriods.Bridge.Tiles.Rest t L) (x2212221 : @OAI.NumberTheory.Transcendence.CurvePeriods.Bridge.Env L p Y ec_h0) (x221222211 : OAI.NumberTheory.Transcendence.CurvePeriods.Bridge.Tiles.P t) (x221222212 : @OAI.NumberTheory.Transcendence.CurvePeriods.Bridge.Buffer L p) (x22122222 : OAI.NumberTheory.Transcendence.CurvePeriods.Bridge.Tiles.Tracks t L) (x2221 : OAI.NumberTheory.Transcendence.CurvePeriods.Shape.C (ec20782_6214_1_129 L p s)) (x22221 : @OAI.NumberTheory.Transcendence.CurvePeriods.Bridge.Env L p Y ec_h0) (x2222211 : OAI.NumberTheory.Transcendence.CurvePeriods.Bridge.Tiles.P t) (x2222212 : @OAI.NumberTheory.Transcendence.CurvePeriods.Bridge.Buffer L p) (x222222 : OAI.NumberTheory.Transcendence.CurvePeriods.Bridge.Tiles.Tracks t L) (h : And (ec20782_6214_1_17 t (ec20782_6214_1_63 L t (ec20782_6214_1_94 L t (ec20782_6214_1_203 L t p Y ec_h0 s (ec20782_6214_1_220 L t p Y ec_h0 s (ec20782_6214_1_215 L t p Y ec_h0 s (ec20782_6214_1_76 L t x121 (ec20782_6214_1_80 L t x1221 x1222))) (ec20782_6214_1_218 L t p Y ec_h0 s (ec20782_6214_1_212 L t p Y ec_h0 s x211 (ec20782_6214_1_102 L t p Y ec_h0 x2121 (ec20782_6214_1_125 L t p Y ec_h0 x21221 (ec20782_6214_1_91 L t p (ec20782_6214_1_69 L t p x2122211 x2122212) x212222)))) (ec20782_6214_1_217 L t p Y ec_h0 s (ec20782_6214_1_213 L t p Y ec_h0 s x2211 (ec20782_6214_1_135 L t p Y ec_h0 (ec20782_6214_1_125 L t p Y ec_h0 x221211 (ec20782_6214_1_91 L t p (ec20782_6214_1_69 L t p x22121211 x22121212) x2212122)) (ec20782_6214_1_108 L t p Y ec_h0 (ec20782_6214_1_80 L t x2212211 x2212212) (ec20782_6214_1_106 L t p Y ec_h0 x2212221 (ec20782_6214_1_95 L t p (ec20782_6214_1_69 L t p x221222211 x221222212) x22122222))))) (ec20782_6214_1_214 L t p Y ec_h0 s x2221 (ec20782_6214_1_106 L t p Y ec_h0 x22221 (ec20782_6214_1_95 L t p (ec20782_6214_1_69 L t p x2222211 x2222212) x222222))))))))) (ec20782_6214_1_97 L t p Y ec_h0 (ec20782_6214_1_147 L t p Y ec_h0 (ec20782_6214_1_197 L t p Y ec_h0 s (ec20782_6214_1_201 L t p Y ec_h0 s (ec20782_6214_1_220 L t p Y ec_h0 s (ec20782_6214_1_215 L t p Y ec_h0 s (ec20782_6214_1_76 L t x121 (ec20782_6214_1_80 L t x1221 x1222))) (ec20782_6214_1_218 L t p Y ec_h0 s (ec20782_6214_1_212 L t p Y ec_h0 s x211 (ec20782_6214_1_102 L t p Y ec_h0 x2121 (ec20782_6214_1_125 L t p Y ec_h0 x21221 (ec20782_6214_1_91 L t p (ec20782_6214_1_69 L t p x2122211 x2122212) x212222)))) (ec20782_6214_1_217 L t p Y ec_h0 s (ec20782_6214_1_213 L t p Y ec_h0 s x2211 (ec20782_6214_1_135 L t p Y ec_h0 (ec20782_6214_1_125 L t p Y ec_h0 x221211 (ec20782_6214_1_91 L t p (ec20782_6214_1_69 L t p x22121211 x22121212) x2212122)) (ec20782_6214_1_108 L t p Y ec_h0 (ec20782_6214_1_80 L t x2212211 x2212212) (ec20782_6214_1_106 L t p Y ec_h0 x2212221 (ec20782_6214_1_95 L t p (ec20782_6214_1_69 L t p x221222211 x221222212) x22122222))))) (ec20782_6214_1_214 L t p Y ec_h0 s x2221 (ec20782_6214_1_106 L t p Y ec_h0 x22221 (ec20782_6214_1_95 L t p (ec20782_6214_1_69 L t p x2222211 x2222212) x222222))))))))))) (And (ec20782_6214_1_36 L t (ec20782_6214_1_75 L t (ec20782_6214_1_94 L t (ec20782_6214_1_203 L t p Y ec_h0 s (ec20782_6214_1_220 L t p Y ec_h0 s (ec20782_6214_1_215 L t p Y ec_h0 s (ec20782_6214_1_76 L t x121 (ec20782_6214_1_80 L t x1221 x1222))) (ec20782_6214_1_218 L t p Y ec_h0 s (ec20782_6214_1_212 L t p Y ec_h0 s x211 (ec20782_6214_1_102 L t p Y ec_h0 x2121 (ec20782_6214_1_125 L t p Y ec_h0 x21221 (ec20782_6214_1_91 L t p (ec20782_6214_1_69 L t p x2122211 x2122212) x212222)))) (ec20782_6214_1_217 L t p Y ec_h0 s (ec20782_6214_1_213 L t p Y ec_h0 s x2211 (ec20782_6214_1_135 L t p Y ec_h0 (ec20782_6214_1_125 L t p Y ec_h0 x221211 (ec20782_6214_1_91 L t p (ec20782_6214_1_69 L t p x22121211 x22121212) x2212122)) (ec20782_6214_1_108 L t p Y ec_h0 (ec20782_6214_1_80 L t x2212211 x2212212) (ec20782_6214_1_106 L t p Y ec_h0 x2212221 (ec20782_6214_1_95 L t p (ec20782_6214_1_69 L t p x221222211 x221222212) x22122222))))) (ec20782_6214_1_214 L t p Y ec_h0 s x2221 (ec20782_6214_1_106 L t p Y ec_h0 x22221 (ec20782_6214_1_95 L t p (ec20782_6214_1_69 L t p x2222211 x2222212) x222222))))))))) (ec20782_6214_1_109 L t p Y ec_h0 (ec20782_6214_1_131 L t p Y ec_h0 (ec20782_6214_1_164 L t p Y ec_h0 s (ec20782_6214_1_187 L t p Y ec_h0 s (ec20782_6214_1_196 L t p Y ec_h0 s (ec20782_6214_1_201 L t p Y ec_h0 s (ec20782_6214_1_220 L t p Y ec_h0 s (ec20782_6214_1_215 L t p Y ec_h0 s (ec20782_6214_1_76 L t x121 (ec20782_6214_1_80 L t x1221 x1222))) (ec20782_6214_1_218 L t p Y ec_h0 s (ec20782_6214_1_212 L t p Y ec_h0 s x211 (ec20782_6214_1_102 L t p Y ec_h0 x2121 (ec20782_6214_1_125 L t p Y ec_h0 x21221 (ec20782_6214_1_91 L t p (ec20782_6214_1_69 L t p x2122211 x2122212) x212222)))) (ec20782_6214_1_217 L t p Y ec_h0 s (ec20782_6214_1_213 L t p Y ec_h0 s x2211 (ec20782_6214_1_135 L t p Y ec_h0 (ec20782_6214_1_125 L t p Y ec_h0 x221211 (ec20782_6214_1_91 L t p (ec20782_6214_1_69 L t p x22121211 x22121212) x2212122)) (ec20782_6214_1_108 L t p Y ec_h0 (ec20782_6214_1_80 L t x2212211 x2212212) (ec20782_6214_1_106 L t p Y ec_h0 x2212221 (ec20782_6214_1_95 L t p (ec20782_6214_1_69 L t p x221222211 x221222212) x22122222))))) (ec20782_6214_1_214 L t p Y ec_h0 s x2221 (ec20782_6214_1_106 L t p Y ec_h0 x22221 (ec20782_6214_1_95 L t p (ec20782_6214_1_69 L t p x2222211 x2222212) x222222))))))))))))) (And (ec20782_6214_1_87 L t p Y ec_h0 (ec20782_6214_1_100 L t p Y ec_h0 (ec20782_6214_1_147 L t p Y ec_h0 (ec20782_6214_1_197 L t p Y ec_h0 s (ec20782_6214_1_201 L t p Y ec_h0 s (ec20782_6214_1_220 L t p Y ec_h0 s (ec20782_6214_1_215 L t p Y ec_h0 s (ec20782_6214_1_76 L t x121 (ec20782_6214_1_80 L t x1221 x1222))) (ec20782_6214_1_218 L t p Y ec_h0 s (ec20782_6214_1_212 L t p Y ec_h0 s x211 (ec20782_6214_1_102 L t p Y ec_h0 x2121 (ec20782_6214_1_125 L t p Y ec_h0 x21221 (ec20782_6214_1_91 L t p (ec20782_6214_1_69 L t p x2122211 x2122212) x212222)))) (ec20782_6214_1_217 L t p Y ec_h0 s (ec20782_6214_1_213 L t p Y ec_h0 s x2211 (ec20782_6214_1_135 L t p Y ec_h0 (ec20782_6214_1_125 L t p Y ec_h0 x221211 (ec20782_6214_1_91 L t p (ec20782_6214_1_69 L t p x22121211 x22121212) x2212122)) (ec20782_6214_1_108 L t p Y ec_h0 (ec20782_6214_1_80 L t x2212211 x2212212) (ec20782_6214_1_106 L t p Y ec_h0 x2212221 (ec20782_6214_1_95 L t p (ec20782_6214_1_69 L t p x221222211 x221222212) x22122222))))) (ec20782_6214_1_214 L t p Y ec_h0 s x2221 (ec20782_6214_1_106 L t p Y ec_h0 x22221 (ec20782_6214_1_95 L t p (ec20782_6214_1_69 L t p x2222211 x2222212) x222222)))))))))) (ec20782_6214_1_133 L t p Y ec_h0 (ec20782_6214_1_164 L t p Y ec_h0 s (ec20782_6214_1_187 L t p Y ec_h0 s (ec20782_6214_1_196 L t p Y ec_h0 s (ec20782_6214_1_201 L t p Y ec_h0 s (ec20782_6214_1_220 L t p Y ec_h0 s (ec20782_6214_1_215 L t p Y ec_h0 s (ec20782_6214_1_76 L t x121 (ec20782_6214_1_80 L t x1221 x1222))) (ec20782_6214_1_218 L t p Y ec_h0 s (ec20782_6214_1_212 L t p Y ec_h0 s x211 (ec20782_6214_1_102 L t p Y ec_h0 x2121 (ec20782_6214_1_125 L t p Y ec_h0 x21221 (ec20782_6214_1_91 L t p (ec20782_6214_1_69 L t p x2122211 x2122212) x212222)))) (ec20782_6214_1_217 L t p Y ec_h0 s (ec20782_6214_1_213 L t p Y ec_h0 s x2211 (ec20782_6214_1_135 L t p Y ec_h0 (ec20782_6214_1_125 L t p Y ec_h0 x221211 (ec20782_6214_1_91 L t p (ec20782_6214_1_69 L t p x22121211 x22121212) x2212122)) (ec20782_6214_1_108 L t p Y ec_h0 (ec20782_6214_1_80 L t x2212211 x2212212) (ec20782_6214_1_106 L t p Y ec_h0 x2212221 (ec20782_6214_1_95 L t p (ec20782_6214_1_69 L t p x221222211 x221222212) x22122222))))) (ec20782_6214_1_214 L t p Y ec_h0 s x2221 (ec20782_6214_1_106 L t p Y ec_h0 x22221 (ec20782_6214_1_95 L t p (ec20782_6214_1_69 L t p x2222211 x2222212) x222222)))))))))))) (ec20782_6214_1_92 L t p Y ec_h0 (ec20782_6214_1_117 L t p Y ec_h0 (ec20782_6214_1_131 L t p Y ec_h0 (ec20782_6214_1_164 L t p Y ec_h0 s (ec20782_6214_1_187 L t p Y ec_h0 s (ec20782_6214_1_196 L t p Y ec_h0 s (ec20782_6214_1_201 L t p Y ec_h0 s (ec20782_6214_1_220 L t p Y ec_h0 s (ec20782_6214_1_215 L t p Y ec_h0 s (ec20782_6214_1_76 L t x121 (ec20782_6214_1_80 L t x1221 x1222))) (ec20782_6214_1_218 L t p Y ec_h0 s (ec20782_6214_1_212 L t p Y ec_h0 s x211 (ec20782_6214_1_102 L t p Y ec_h0 x2121 (ec20782_6214_1_125 L t p Y ec_h0 x21221 (ec20782_6214_1_91 L t p (ec20782_6214_1_69 L t p x2122211 x2122212) x212222)))) (ec20782_6214_1_217 L t p Y ec_h0 s (ec20782_6214_1_213 L t p Y ec_h0 s x2211 (ec20782_6214_1_135 L t p Y ec_h0 (ec20782_6214_1_125 L t p Y ec_h0 x221211 (ec20782_6214_1_91 L t p (ec20782_6214_1_69 L t p x22121211 x22121212) x2212122)) (ec20782_6214_1_108 L t p Y ec_h0 (ec20782_6214_1_80 L t x2212211 x2212212) (ec20782_6214_1_106 L t p Y ec_h0 x2212221 (ec20782_6214_1_95 L t p (ec20782_6214_1_69 L t p x221222211 x221222212) x22122222))))) (ec20782_6214_1_214 L t p Y ec_h0 s x2221 (ec20782_6214_1_106 L t p Y ec_h0 x22221 (ec20782_6214_1_95 L t p (ec20782_6214_1_69 L t p x2222211 x2222212) x222222)))))))))))) (ec20782_6214_1_128 L t p Y ec_h0 (ec20782_6214_1_188 L t p Y ec_h0 s (ec20782_6214_1_196 L t p Y ec_h0 s (ec20782_6214_1_201 L t p Y ec_h0 s (ec20782_6214_1_220 L t p Y ec_h0 s (ec20782_6214_1_215 L t p Y ec_h0 s (ec20782_6214_1_76 L t x121 (ec20782_6214_1_80 L t x1221 x1222))) (ec20782_6214_1_218 L t p Y ec_h0 s (ec20782_6214_1_212 L t p Y ec_h0 s x211 (ec20782_6214_1_102 L t p Y ec_h0 x2121 (ec20782_6214_1_125 L t p Y ec_h0 x21221 (ec20782_6214_1_91 L t p (ec20782_6214_1_69 L t p x2122211 x2122212) x212222)))) (ec20782_6214_1_217 L t p Y ec_h0 s (ec20782_6214_1_213 L t p Y ec_h0 s x2211 (ec20782_6214_1_135 L t p Y ec_h0 (ec20782_6214_1_125 L t p Y ec_h0 x221211 (ec20782_6214_1_91 L t p (ec20782_6214_1_69 L t p x22121211 x22121212) x2212122)) (ec20782_6214_1_108 L t p Y ec_h0 (ec20782_6214_1_80 L t x2212211 x2212212) (ec20782_6214_1_106 L t p Y ec_h0 x2212221 (ec20782_6214_1_95 L t p (ec20782_6214_1_69 L t p x221222211 x221222212) x22122222))))) (ec20782_6214_1_214 L t p Y ec_h0 s x2221 (ec20782_6214_1_106 L t p Y ec_h0 x22221 (ec20782_6214_1_95 L t p (ec20782_6214_1_69 L t p x2222211 x2222212) x222222)))))))))))))) ↦ @And.right (ec20782_6214_1_790 L t (ec20782_6214_1_825 L t x1221 x1222) (ec20782_6214_1_832 L t x2212211 x2212212)) (And (ec20782_6214_1_941 L t p Y ec_h0 x21221 x2122211 x2122212 x212222 (ec20782_6214_1_929 L t p Y ec_h0 x221211 x22121211 x22121212 x2212122)) (ec20782_6214_1_844 L t p Y ec_h0 (ec20782_6214_1_927 L t p Y ec_h0 x2212221 x221222211 x221222212 x22122222) (ec20782_6214_1_928 L t p Y ec_h0 x22221 x2222211 x2222212 x222222))) (ec20782_6214_1_972 L t p Y ec_h0 s x121 x1221 x1222 x211 x2121 x21221 x2122211 x2122212 x212222 x2211 x221211 x22121211 x22121212 x2212122 x2212211 x2212212 x2212221 x221222211 x221222212 x22122222 x2221 x22221 x2222211 x2222212 x222222 h)

theorem ec20782_6214_1_984 :
    ∀ (L : Nat) (t : OAI.NumberTheory.Transcendence.CurvePeriods.Bridge.Tiles) (p : OAI.NumberTheory.Transcendence.CurvePeriods.Pace L) (Y : Type) (ec_h0 : Fintype Y) (s : Nat) (x121 : OAI.NumberTheory.Transcendence.CurvePeriods.Bridge.Tiles.D t) (x1221 : OAI.NumberTheory.Transcendence.CurvePeriods.Bridge.Tiles.P t) (x1222 : OAI.NumberTheory.Transcendence.CurvePeriods.Bridge.Tiles.Rest t L) (x211 : OAI.NumberTheory.Transcendence.CurvePeriods.Shape.A (ec20782_6214_1_129 L p s)) (x2121 : OAI.NumberTheory.Transcendence.CurvePeriods.Bridge.Tiles.D t) (x21221 : @OAI.NumberTheory.Transcendence.CurvePeriods.Bridge.Env L p Y ec_h0) (x2122211 : OAI.NumberTheory.Transcendence.CurvePeriods.Bridge.Tiles.P t) (x2122212 : @OAI.NumberTheory.Transcendence.CurvePeriods.Bridge.Buffer L p) (x212222 : OAI.NumberTheory.Transcendence.CurvePeriods.Bridge.Tiles.D t) (x2211 : OAI.NumberTheory.Transcendence.CurvePeriods.Shape.B (ec20782_6214_1_129 L p s)) (x221211 : @OAI.NumberTheory.Transcendence.CurvePeriods.Bridge.Env L p Y ec_h0) (x22121211 : OAI.NumberTheory.Transcendence.CurvePeriods.Bridge.Tiles.P t) (x22121212 : @OAI.NumberTheory.Transcendence.CurvePeriods.Bridge.Buffer L p) (x2212122 : OAI.NumberTheory.Transcendence.CurvePeriods.Bridge.Tiles.D t) (x2212211 : OAI.NumberTheory.Transcendence.CurvePeriods.Bridge.Tiles.P t) (x2212212 : OAI.NumberTheory.Transcendence.CurvePeriods.Bridge.Tiles.Rest t L) (x2212221 : @OAI.NumberTheory.Transcendence.CurvePeriods.Bridge.Env L p Y ec_h0) (x221222211 : OAI.NumberTheory.Transcendence.CurvePeriods.Bridge.Tiles.P t) (x221222212 : @OAI.NumberTheory.Transcendence.CurvePeriods.Bridge.Buffer L p) (x22122222 : OAI.NumberTheory.Transcendence.CurvePeriods.Bridge.Tiles.Tracks t L) (x2221 : OAI.NumberTheory.Transcendence.CurvePeriods.Shape.C (ec20782_6214_1_129 L p s)) (x22221 : @OAI.NumberTheory.Transcendence.CurvePeriods.Bridge.Env L p Y ec_h0) (x2222211 : OAI.NumberTheory.Transcendence.CurvePeriods.Bridge.Tiles.P t) (x2222212 : @OAI.NumberTheory.Transcendence.CurvePeriods.Bridge.Buffer L p) (x222222 : OAI.NumberTheory.Transcendence.CurvePeriods.Bridge.Tiles.Tracks t L), And (ec20782_6214_1_17 t (ec20782_6214_1_63 L t (ec20782_6214_1_94 L t (ec20782_6214_1_203 L t p Y ec_h0 s (ec20782_6214_1_220 L t p Y ec_h0 s (ec20782_6214_1_215 L t p Y ec_h0 s (ec20782_6214_1_76 L t x121 (ec20782_6214_1_80 L t x1221 x1222))) (ec20782_6214_1_218 L t p Y ec_h0 s (ec20782_6214_1_212 L t p Y ec_h0 s x211 (ec20782_6214_1_102 L t p Y ec_h0 x2121 (ec20782_6214_1_125 L t p Y ec_h0 x21221 (ec20782_6214_1_91 L t p (ec20782_6214_1_69 L t p x2122211 x2122212) x212222)))) (ec20782_6214_1_217 L t p Y ec_h0 s (ec20782_6214_1_213 L t p Y ec_h0 s x2211 (ec20782_6214_1_135 L t p Y ec_h0 (ec20782_6214_1_125 L t p Y ec_h0 x221211 (ec20782_6214_1_91 L t p (ec20782_6214_1_69 L t p x22121211 x22121212) x2212122)) (ec20782_6214_1_108 L t p Y ec_h0 (ec20782_6214_1_80 L t x2212211 x2212212) (ec20782_6214_1_106 L t p Y ec_h0 x2212221 (ec20782_6214_1_95 L t p (ec20782_6214_1_69 L t p x221222211 x221222212) x22122222))))) (ec20782_6214_1_214 L t p Y ec_h0 s x2221 (ec20782_6214_1_106 L t p Y ec_h0 x22221 (ec20782_6214_1_95 L t p (ec20782_6214_1_69 L t p x2222211 x2222212) x222222))))))))) (ec20782_6214_1_97 L t p Y ec_h0 (ec20782_6214_1_147 L t p Y ec_h0 (ec20782_6214_1_197 L t p Y ec_h0 s (ec20782_6214_1_201 L t p Y ec_h0 s (ec20782_6214_1_220 L t p Y ec_h0 s (ec20782_6214_1_215 L t p Y ec_h0 s (ec20782_6214_1_76 L t x121 (ec20782_6214_1_80 L t x1221 x1222))) (ec20782_6214_1_218 L t p Y ec_h0 s (ec20782_6214_1_212 L t p Y ec_h0 s x211 (ec20782_6214_1_102 L t p Y ec_h0 x2121 (ec20782_6214_1_125 L t p Y ec_h0 x21221 (ec20782_6214_1_91 L t p (ec20782_6214_1_69 L t p x2122211 x2122212) x212222)))) (ec20782_6214_1_217 L t p Y ec_h0 s (ec20782_6214_1_213 L t p Y ec_h0 s x2211 (ec20782_6214_1_135 L t p Y ec_h0 (ec20782_6214_1_125 L t p Y ec_h0 x221211 (ec20782_6214_1_91 L t p (ec20782_6214_1_69 L t p x22121211 x22121212) x2212122)) (ec20782_6214_1_108 L t p Y ec_h0 (ec20782_6214_1_80 L t x2212211 x2212212) (ec20782_6214_1_106 L t p Y ec_h0 x2212221 (ec20782_6214_1_95 L t p (ec20782_6214_1_69 L t p x221222211 x221222212) x22122222))))) (ec20782_6214_1_214 L t p Y ec_h0 s x2221 (ec20782_6214_1_106 L t p Y ec_h0 x22221 (ec20782_6214_1_95 L t p (ec20782_6214_1_69 L t p x2222211 x2222212) x222222))))))))))) (And (ec20782_6214_1_36 L t (ec20782_6214_1_75 L t (ec20782_6214_1_94 L t (ec20782_6214_1_203 L t p Y ec_h0 s (ec20782_6214_1_220 L t p Y ec_h0 s (ec20782_6214_1_215 L t p Y ec_h0 s (ec20782_6214_1_76 L t x121 (ec20782_6214_1_80 L t x1221 x1222))) (ec20782_6214_1_218 L t p Y ec_h0 s (ec20782_6214_1_212 L t p Y ec_h0 s x211 (ec20782_6214_1_102 L t p Y ec_h0 x2121 (ec20782_6214_1_125 L t p Y ec_h0 x21221 (ec20782_6214_1_91 L t p (ec20782_6214_1_69 L t p x2122211 x2122212) x212222)))) (ec20782_6214_1_217 L t p Y ec_h0 s (ec20782_6214_1_213 L t p Y ec_h0 s x2211 (ec20782_6214_1_135 L t p Y ec_h0 (ec20782_6214_1_125 L t p Y ec_h0 x221211 (ec20782_6214_1_91 L t p (ec20782_6214_1_69 L t p x22121211 x22121212) x2212122)) (ec20782_6214_1_108 L t p Y ec_h0 (ec20782_6214_1_80 L t x2212211 x2212212) (ec20782_6214_1_106 L t p Y ec_h0 x2212221 (ec20782_6214_1_95 L t p (ec20782_6214_1_69 L t p x221222211 x221222212) x22122222))))) (ec20782_6214_1_214 L t p Y ec_h0 s x2221 (ec20782_6214_1_106 L t p Y ec_h0 x22221 (ec20782_6214_1_95 L t p (ec20782_6214_1_69 L t p x2222211 x2222212) x222222))))))))) (ec20782_6214_1_109 L t p Y ec_h0 (ec20782_6214_1_131 L t p Y ec_h0 (ec20782_6214_1_164 L t p Y ec_h0 s (ec20782_6214_1_187 L t p Y ec_h0 s (ec20782_6214_1_196 L t p Y ec_h0 s (ec20782_6214_1_201 L t p Y ec_h0 s (ec20782_6214_1_220 L t p Y ec_h0 s (ec20782_6214_1_215 L t p Y ec_h0 s (ec20782_6214_1_76 L t x121 (ec20782_6214_1_80 L t x1221 x1222))) (ec20782_6214_1_218 L t p Y ec_h0 s (ec20782_6214_1_212 L t p Y ec_h0 s x211 (ec20782_6214_1_102 L t p Y ec_h0 x2121 (ec20782_6214_1_125 L t p Y ec_h0 x21221 (ec20782_6214_1_91 L t p (ec20782_6214_1_69 L t p x2122211 x2122212) x212222)))) (ec20782_6214_1_217 L t p Y ec_h0 s (ec20782_6214_1_213 L t p Y ec_h0 s x2211 (ec20782_6214_1_135 L t p Y ec_h0 (ec20782_6214_1_125 L t p Y ec_h0 x221211 (ec20782_6214_1_91 L t p (ec20782_6214_1_69 L t p x22121211 x22121212) x2212122)) (ec20782_6214_1_108 L t p Y ec_h0 (ec20782_6214_1_80 L t x2212211 x2212212) (ec20782_6214_1_106 L t p Y ec_h0 x2212221 (ec20782_6214_1_95 L t p (ec20782_6214_1_69 L t p x221222211 x221222212) x22122222))))) (ec20782_6214_1_214 L t p Y ec_h0 s x2221 (ec20782_6214_1_106 L t p Y ec_h0 x22221 (ec20782_6214_1_95 L t p (ec20782_6214_1_69 L t p x2222211 x2222212) x222222))))))))))))) (And (ec20782_6214_1_87 L t p Y ec_h0 (ec20782_6214_1_100 L t p Y ec_h0 (ec20782_6214_1_147 L t p Y ec_h0 (ec20782_6214_1_197 L t p Y ec_h0 s (ec20782_6214_1_201 L t p Y ec_h0 s (ec20782_6214_1_220 L t p Y ec_h0 s (ec20782_6214_1_215 L t p Y ec_h0 s (ec20782_6214_1_76 L t x121 (ec20782_6214_1_80 L t x1221 x1222))) (ec20782_6214_1_218 L t p Y ec_h0 s (ec20782_6214_1_212 L t p Y ec_h0 s x211 (ec20782_6214_1_102 L t p Y ec_h0 x2121 (ec20782_6214_1_125 L t p Y ec_h0 x21221 (ec20782_6214_1_91 L t p (ec20782_6214_1_69 L t p x2122211 x2122212) x212222)))) (ec20782_6214_1_217 L t p Y ec_h0 s (ec20782_6214_1_213 L t p Y ec_h0 s x2211 (ec20782_6214_1_135 L t p Y ec_h0 (ec20782_6214_1_125 L t p Y ec_h0 x221211 (ec20782_6214_1_91 L t p (ec20782_6214_1_69 L t p x22121211 x22121212) x2212122)) (ec20782_6214_1_108 L t p Y ec_h0 (ec20782_6214_1_80 L t x2212211 x2212212) (ec20782_6214_1_106 L t p Y ec_h0 x2212221 (ec20782_6214_1_95 L t p (ec20782_6214_1_69 L t p x221222211 x221222212) x22122222))))) (ec20782_6214_1_214 L t p Y ec_h0 s x2221 (ec20782_6214_1_106 L t p Y ec_h0 x22221 (ec20782_6214_1_95 L t p (ec20782_6214_1_69 L t p x2222211 x2222212) x222222)))))))))) (ec20782_6214_1_133 L t p Y ec_h0 (ec20782_6214_1_164 L t p Y ec_h0 s (ec20782_6214_1_187 L t p Y ec_h0 s (ec20782_6214_1_196 L t p Y ec_h0 s (ec20782_6214_1_201 L t p Y ec_h0 s (ec20782_6214_1_220 L t p Y ec_h0 s (ec20782_6214_1_215 L t p Y ec_h0 s (ec20782_6214_1_76 L t x121 (ec20782_6214_1_80 L t x1221 x1222))) (ec20782_6214_1_218 L t p Y ec_h0 s (ec20782_6214_1_212 L t p Y ec_h0 s x211 (ec20782_6214_1_102 L t p Y ec_h0 x2121 (ec20782_6214_1_125 L t p Y ec_h0 x21221 (ec20782_6214_1_91 L t p (ec20782_6214_1_69 L t p x2122211 x2122212) x212222)))) (ec20782_6214_1_217 L t p Y ec_h0 s (ec20782_6214_1_213 L t p Y ec_h0 s x2211 (ec20782_6214_1_135 L t p Y ec_h0 (ec20782_6214_1_125 L t p Y ec_h0 x221211 (ec20782_6214_1_91 L t p (ec20782_6214_1_69 L t p x22121211 x22121212) x2212122)) (ec20782_6214_1_108 L t p Y ec_h0 (ec20782_6214_1_80 L t x2212211 x2212212) (ec20782_6214_1_106 L t p Y ec_h0 x2212221 (ec20782_6214_1_95 L t p (ec20782_6214_1_69 L t p x221222211 x221222212) x22122222))))) (ec20782_6214_1_214 L t p Y ec_h0 s x2221 (ec20782_6214_1_106 L t p Y ec_h0 x22221 (ec20782_6214_1_95 L t p (ec20782_6214_1_69 L t p x2222211 x2222212) x222222)))))))))))) (ec20782_6214_1_92 L t p Y ec_h0 (ec20782_6214_1_117 L t p Y ec_h0 (ec20782_6214_1_131 L t p Y ec_h0 (ec20782_6214_1_164 L t p Y ec_h0 s (ec20782_6214_1_187 L t p Y ec_h0 s (ec20782_6214_1_196 L t p Y ec_h0 s (ec20782_6214_1_201 L t p Y ec_h0 s (ec20782_6214_1_220 L t p Y ec_h0 s (ec20782_6214_1_215 L t p Y ec_h0 s (ec20782_6214_1_76 L t x121 (ec20782_6214_1_80 L t x1221 x1222))) (ec20782_6214_1_218 L t p Y ec_h0 s (ec20782_6214_1_212 L t p Y ec_h0 s x211 (ec20782_6214_1_102 L t p Y ec_h0 x2121 (ec20782_6214_1_125 L t p Y ec_h0 x21221 (ec20782_6214_1_91 L t p (ec20782_6214_1_69 L t p x2122211 x2122212) x212222)))) (ec20782_6214_1_217 L t p Y ec_h0 s (ec20782_6214_1_213 L t p Y ec_h0 s x2211 (ec20782_6214_1_135 L t p Y ec_h0 (ec20782_6214_1_125 L t p Y ec_h0 x221211 (ec20782_6214_1_91 L t p (ec20782_6214_1_69 L t p x22121211 x22121212) x2212122)) (ec20782_6214_1_108 L t p Y ec_h0 (ec20782_6214_1_80 L t x2212211 x2212212) (ec20782_6214_1_106 L t p Y ec_h0 x2212221 (ec20782_6214_1_95 L t p (ec20782_6214_1_69 L t p x221222211 x221222212) x22122222))))) (ec20782_6214_1_214 L t p Y ec_h0 s x2221 (ec20782_6214_1_106 L t p Y ec_h0 x22221 (ec20782_6214_1_95 L t p (ec20782_6214_1_69 L t p x2222211 x2222212) x222222)))))))))))) (ec20782_6214_1_128 L t p Y ec_h0 (ec20782_6214_1_188 L t p Y ec_h0 s (ec20782_6214_1_196 L t p Y ec_h0 s (ec20782_6214_1_201 L t p Y ec_h0 s (ec20782_6214_1_220 L t p Y ec_h0 s (ec20782_6214_1_215 L t p Y ec_h0 s (ec20782_6214_1_76 L t x121 (ec20782_6214_1_80 L t x1221 x1222))) (ec20782_6214_1_218 L t p Y ec_h0 s (ec20782_6214_1_212 L t p Y ec_h0 s x211 (ec20782_6214_1_102 L t p Y ec_h0 x2121 (ec20782_6214_1_125 L t p Y ec_h0 x21221 (ec20782_6214_1_91 L t p (ec20782_6214_1_69 L t p x2122211 x2122212) x212222)))) (ec20782_6214_1_217 L t p Y ec_h0 s (ec20782_6214_1_213 L t p Y ec_h0 s x2211 (ec20782_6214_1_135 L t p Y ec_h0 (ec20782_6214_1_125 L t p Y ec_h0 x221211 (ec20782_6214_1_91 L t p (ec20782_6214_1_69 L t p x22121211 x22121212) x2212122)) (ec20782_6214_1_108 L t p Y ec_h0 (ec20782_6214_1_80 L t x2212211 x2212212) (ec20782_6214_1_106 L t p Y ec_h0 x2212221 (ec20782_6214_1_95 L t p (ec20782_6214_1_69 L t p x221222211 x221222212) x22122222))))) (ec20782_6214_1_214 L t p Y ec_h0 s x2221 (ec20782_6214_1_106 L t p Y ec_h0 x22221 (ec20782_6214_1_95 L t p (ec20782_6214_1_69 L t p x2222211 x2222212) x222222))))))))))))) → ec20782_6214_1_790 L t (ec20782_6214_1_825 L t x1221 x1222) (ec20782_6214_1_832 L t x2212211 x2212212) :=
  fun (L : Nat) (t : OAI.NumberTheory.Transcendence.CurvePeriods.Bridge.Tiles) (p : OAI.NumberTheory.Transcendence.CurvePeriods.Pace L) (Y : Type) (ec_h0 : Fintype Y) (s : Nat) (x121 : OAI.NumberTheory.Transcendence.CurvePeriods.Bridge.Tiles.D t) (x1221 : OAI.NumberTheory.Transcendence.CurvePeriods.Bridge.Tiles.P t) (x1222 : OAI.NumberTheory.Transcendence.CurvePeriods.Bridge.Tiles.Rest t L) (x211 : OAI.NumberTheory.Transcendence.CurvePeriods.Shape.A (ec20782_6214_1_129 L p s)) (x2121 : OAI.NumberTheory.Transcendence.CurvePeriods.Bridge.Tiles.D t) (x21221 : @OAI.NumberTheory.Transcendence.CurvePeriods.Bridge.Env L p Y ec_h0) (x2122211 : OAI.NumberTheory.Transcendence.CurvePeriods.Bridge.Tiles.P t) (x2122212 : @OAI.NumberTheory.Transcendence.CurvePeriods.Bridge.Buffer L p) (x212222 : OAI.NumberTheory.Transcendence.CurvePeriods.Bridge.Tiles.D t) (x2211 : OAI.NumberTheory.Transcendence.CurvePeriods.Shape.B (ec20782_6214_1_129 L p s)) (x221211 : @OAI.NumberTheory.Transcendence.CurvePeriods.Bridge.Env L p Y ec_h0) (x22121211 : OAI.NumberTheory.Transcendence.CurvePeriods.Bridge.Tiles.P t) (x22121212 : @OAI.NumberTheory.Transcendence.CurvePeriods.Bridge.Buffer L p) (x2212122 : OAI.NumberTheory.Transcendence.CurvePeriods.Bridge.Tiles.D t) (x2212211 : OAI.NumberTheory.Transcendence.CurvePeriods.Bridge.Tiles.P t) (x2212212 : OAI.NumberTheory.Transcendence.CurvePeriods.Bridge.Tiles.Rest t L) (x2212221 : @OAI.NumberTheory.Transcendence.CurvePeriods.Bridge.Env L p Y ec_h0) (x221222211 : OAI.NumberTheory.Transcendence.CurvePeriods.Bridge.Tiles.P t) (x221222212 : @OAI.NumberTheory.Transcendence.CurvePeriods.Bridge.Buffer L p) (x22122222 : OAI.NumberTheory.Transcendence.CurvePeriods.Bridge.Tiles.Tracks t L) (x2221 : OAI.NumberTheory.Transcendence.CurvePeriods.Shape.C (ec20782_6214_1_129 L p s)) (x22221 : @OAI.NumberTheory.Transcendence.CurvePeriods.Bridge.Env L p Y ec_h0) (x2222211 : OAI.NumberTheory.Transcendence.CurvePeriods.Bridge.Tiles.P t) (x2222212 : @OAI.NumberTheory.Transcendence.CurvePeriods.Bridge.Buffer L p) (x222222 : OAI.NumberTheory.Transcendence.CurvePeriods.Bridge.Tiles.Tracks t L) (h : And (ec20782_6214_1_17 t (ec20782_6214_1_63 L t (ec20782_6214_1_94 L t (ec20782_6214_1_203 L t p Y ec_h0 s (ec20782_6214_1_220 L t p Y ec_h0 s (ec20782_6214_1_215 L t p Y ec_h0 s (ec20782_6214_1_76 L t x121 (ec20782_6214_1_80 L t x1221 x1222))) (ec20782_6214_1_218 L t p Y ec_h0 s (ec20782_6214_1_212 L t p Y ec_h0 s x211 (ec20782_6214_1_102 L t p Y ec_h0 x2121 (ec20782_6214_1_125 L t p Y ec_h0 x21221 (ec20782_6214_1_91 L t p (ec20782_6214_1_69 L t p x2122211 x2122212) x212222)))) (ec20782_6214_1_217 L t p Y ec_h0 s (ec20782_6214_1_213 L t p Y ec_h0 s x2211 (ec20782_6214_1_135 L t p Y ec_h0 (ec20782_6214_1_125 L t p Y ec_h0 x221211 (ec20782_6214_1_91 L t p (ec20782_6214_1_69 L t p x22121211 x22121212) x2212122)) (ec20782_6214_1_108 L t p Y ec_h0 (ec20782_6214_1_80 L t x2212211 x2212212) (ec20782_6214_1_106 L t p Y ec_h0 x2212221 (ec20782_6214_1_95 L t p (ec20782_6214_1_69 L t p x221222211 x221222212) x22122222))))) (ec20782_6214_1_214 L t p Y ec_h0 s x2221 (ec20782_6214_1_106 L t p Y ec_h0 x22221 (ec20782_6214_1_95 L t p (ec20782_6214_1_69 L t p x2222211 x2222212) x222222))))))))) (ec20782_6214_1_97 L t p Y ec_h0 (ec20782_6214_1_147 L t p Y ec_h0 (ec20782_6214_1_197 L t p Y ec_h0 s (ec20782_6214_1_201 L t p Y ec_h0 s (ec20782_6214_1_220 L t p Y ec_h0 s (ec20782_6214_1_215 L t p Y ec_h0 s (ec20782_6214_1_76 L t x121 (ec20782_6214_1_80 L t x1221 x1222))) (ec20782_6214_1_218 L t p Y ec_h0 s (ec20782_6214_1_212 L t p Y ec_h0 s x211 (ec20782_6214_1_102 L t p Y ec_h0 x2121 (ec20782_6214_1_125 L t p Y ec_h0 x21221 (ec20782_6214_1_91 L t p (ec20782_6214_1_69 L t p x2122211 x2122212) x212222)))) (ec20782_6214_1_217 L t p Y ec_h0 s (ec20782_6214_1_213 L t p Y ec_h0 s x2211 (ec20782_6214_1_135 L t p Y ec_h0 (ec20782_6214_1_125 L t p Y ec_h0 x221211 (ec20782_6214_1_91 L t p (ec20782_6214_1_69 L t p x22121211 x22121212) x2212122)) (ec20782_6214_1_108 L t p Y ec_h0 (ec20782_6214_1_80 L t x2212211 x2212212) (ec20782_6214_1_106 L t p Y ec_h0 x2212221 (ec20782_6214_1_95 L t p (ec20782_6214_1_69 L t p x221222211 x221222212) x22122222))))) (ec20782_6214_1_214 L t p Y ec_h0 s x2221 (ec20782_6214_1_106 L t p Y ec_h0 x22221 (ec20782_6214_1_95 L t p (ec20782_6214_1_69 L t p x2222211 x2222212) x222222))))))))))) (And (ec20782_6214_1_36 L t (ec20782_6214_1_75 L t (ec20782_6214_1_94 L t (ec20782_6214_1_203 L t p Y ec_h0 s (ec20782_6214_1_220 L t p Y ec_h0 s (ec20782_6214_1_215 L t p Y ec_h0 s (ec20782_6214_1_76 L t x121 (ec20782_6214_1_80 L t x1221 x1222))) (ec20782_6214_1_218 L t p Y ec_h0 s (ec20782_6214_1_212 L t p Y ec_h0 s x211 (ec20782_6214_1_102 L t p Y ec_h0 x2121 (ec20782_6214_1_125 L t p Y ec_h0 x21221 (ec20782_6214_1_91 L t p (ec20782_6214_1_69 L t p x2122211 x2122212) x212222)))) (ec20782_6214_1_217 L t p Y ec_h0 s (ec20782_6214_1_213 L t p Y ec_h0 s x2211 (ec20782_6214_1_135 L t p Y ec_h0 (ec20782_6214_1_125 L t p Y ec_h0 x221211 (ec20782_6214_1_91 L t p (ec20782_6214_1_69 L t p x22121211 x22121212) x2212122)) (ec20782_6214_1_108 L t p Y ec_h0 (ec20782_6214_1_80 L t x2212211 x2212212) (ec20782_6214_1_106 L t p Y ec_h0 x2212221 (ec20782_6214_1_95 L t p (ec20782_6214_1_69 L t p x221222211 x221222212) x22122222))))) (ec20782_6214_1_214 L t p Y ec_h0 s x2221 (ec20782_6214_1_106 L t p Y ec_h0 x22221 (ec20782_6214_1_95 L t p (ec20782_6214_1_69 L t p x2222211 x2222212) x222222))))))))) (ec20782_6214_1_109 L t p Y ec_h0 (ec20782_6214_1_131 L t p Y ec_h0 (ec20782_6214_1_164 L t p Y ec_h0 s (ec20782_6214_1_187 L t p Y ec_h0 s (ec20782_6214_1_196 L t p Y ec_h0 s (ec20782_6214_1_201 L t p Y ec_h0 s (ec20782_6214_1_220 L t p Y ec_h0 s (ec20782_6214_1_215 L t p Y ec_h0 s (ec20782_6214_1_76 L t x121 (ec20782_6214_1_80 L t x1221 x1222))) (ec20782_6214_1_218 L t p Y ec_h0 s (ec20782_6214_1_212 L t p Y ec_h0 s x211 (ec20782_6214_1_102 L t p Y ec_h0 x2121 (ec20782_6214_1_125 L t p Y ec_h0 x21221 (ec20782_6214_1_91 L t p (ec20782_6214_1_69 L t p x2122211 x2122212) x212222)))) (ec20782_6214_1_217 L t p Y ec_h0 s (ec20782_6214_1_213 L t p Y ec_h0 s x2211 (ec20782_6214_1_135 L t p Y ec_h0 (ec20782_6214_1_125 L t p Y ec_h0 x221211 (ec20782_6214_1_91 L t p (ec20782_6214_1_69 L t p x22121211 x22121212) x2212122)) (ec20782_6214_1_108 L t p Y ec_h0 (ec20782_6214_1_80 L t x2212211 x2212212) (ec20782_6214_1_106 L t p Y ec_h0 x2212221 (ec20782_6214_1_95 L t p (ec20782_6214_1_69 L t p x221222211 x221222212) x22122222))))) (ec20782_6214_1_214 L t p Y ec_h0 s x2221 (ec20782_6214_1_106 L t p Y ec_h0 x22221 (ec20782_6214_1_95 L t p (ec20782_6214_1_69 L t p x2222211 x2222212) x222222))))))))))))) (And (ec20782_6214_1_87 L t p Y ec_h0 (ec20782_6214_1_100 L t p Y ec_h0 (ec20782_6214_1_147 L t p Y ec_h0 (ec20782_6214_1_197 L t p Y ec_h0 s (ec20782_6214_1_201 L t p Y ec_h0 s (ec20782_6214_1_220 L t p Y ec_h0 s (ec20782_6214_1_215 L t p Y ec_h0 s (ec20782_6214_1_76 L t x121 (ec20782_6214_1_80 L t x1221 x1222))) (ec20782_6214_1_218 L t p Y ec_h0 s (ec20782_6214_1_212 L t p Y ec_h0 s x211 (ec20782_6214_1_102 L t p Y ec_h0 x2121 (ec20782_6214_1_125 L t p Y ec_h0 x21221 (ec20782_6214_1_91 L t p (ec20782_6214_1_69 L t p x2122211 x2122212) x212222)))) (ec20782_6214_1_217 L t p Y ec_h0 s (ec20782_6214_1_213 L t p Y ec_h0 s x2211 (ec20782_6214_1_135 L t p Y ec_h0 (ec20782_6214_1_125 L t p Y ec_h0 x221211 (ec20782_6214_1_91 L t p (ec20782_6214_1_69 L t p x22121211 x22121212) x2212122)) (ec20782_6214_1_108 L t p Y ec_h0 (ec20782_6214_1_80 L t x2212211 x2212212) (ec20782_6214_1_106 L t p Y ec_h0 x2212221 (ec20782_6214_1_95 L t p (ec20782_6214_1_69 L t p x221222211 x221222212) x22122222))))) (ec20782_6214_1_214 L t p Y ec_h0 s x2221 (ec20782_6214_1_106 L t p Y ec_h0 x22221 (ec20782_6214_1_95 L t p (ec20782_6214_1_69 L t p x2222211 x2222212) x222222)))))))))) (ec20782_6214_1_133 L t p Y ec_h0 (ec20782_6214_1_164 L t p Y ec_h0 s (ec20782_6214_1_187 L t p Y ec_h0 s (ec20782_6214_1_196 L t p Y ec_h0 s (ec20782_6214_1_201 L t p Y ec_h0 s (ec20782_6214_1_220 L t p Y ec_h0 s (ec20782_6214_1_215 L t p Y ec_h0 s (ec20782_6214_1_76 L t x121 (ec20782_6214_1_80 L t x1221 x1222))) (ec20782_6214_1_218 L t p Y ec_h0 s (ec20782_6214_1_212 L t p Y ec_h0 s x211 (ec20782_6214_1_102 L t p Y ec_h0 x2121 (ec20782_6214_1_125 L t p Y ec_h0 x21221 (ec20782_6214_1_91 L t p (ec20782_6214_1_69 L t p x2122211 x2122212) x212222)))) (ec20782_6214_1_217 L t p Y ec_h0 s (ec20782_6214_1_213 L t p Y ec_h0 s x2211 (ec20782_6214_1_135 L t p Y ec_h0 (ec20782_6214_1_125 L t p Y ec_h0 x221211 (ec20782_6214_1_91 L t p (ec20782_6214_1_69 L t p x22121211 x22121212) x2212122)) (ec20782_6214_1_108 L t p Y ec_h0 (ec20782_6214_1_80 L t x2212211 x2212212) (ec20782_6214_1_106 L t p Y ec_h0 x2212221 (ec20782_6214_1_95 L t p (ec20782_6214_1_69 L t p x221222211 x221222212) x22122222))))) (ec20782_6214_1_214 L t p Y ec_h0 s x2221 (ec20782_6214_1_106 L t p Y ec_h0 x22221 (ec20782_6214_1_95 L t p (ec20782_6214_1_69 L t p x2222211 x2222212) x222222)))))))))))) (ec20782_6214_1_92 L t p Y ec_h0 (ec20782_6214_1_117 L t p Y ec_h0 (ec20782_6214_1_131 L t p Y ec_h0 (ec20782_6214_1_164 L t p Y ec_h0 s (ec20782_6214_1_187 L t p Y ec_h0 s (ec20782_6214_1_196 L t p Y ec_h0 s (ec20782_6214_1_201 L t p Y ec_h0 s (ec20782_6214_1_220 L t p Y ec_h0 s (ec20782_6214_1_215 L t p Y ec_h0 s (ec20782_6214_1_76 L t x121 (ec20782_6214_1_80 L t x1221 x1222))) (ec20782_6214_1_218 L t p Y ec_h0 s (ec20782_6214_1_212 L t p Y ec_h0 s x211 (ec20782_6214_1_102 L t p Y ec_h0 x2121 (ec20782_6214_1_125 L t p Y ec_h0 x21221 (ec20782_6214_1_91 L t p (ec20782_6214_1_69 L t p x2122211 x2122212) x212222)))) (ec20782_6214_1_217 L t p Y ec_h0 s (ec20782_6214_1_213 L t p Y ec_h0 s x2211 (ec20782_6214_1_135 L t p Y ec_h0 (ec20782_6214_1_125 L t p Y ec_h0 x221211 (ec20782_6214_1_91 L t p (ec20782_6214_1_69 L t p x22121211 x22121212) x2212122)) (ec20782_6214_1_108 L t p Y ec_h0 (ec20782_6214_1_80 L t x2212211 x2212212) (ec20782_6214_1_106 L t p Y ec_h0 x2212221 (ec20782_6214_1_95 L t p (ec20782_6214_1_69 L t p x221222211 x221222212) x22122222))))) (ec20782_6214_1_214 L t p Y ec_h0 s x2221 (ec20782_6214_1_106 L t p Y ec_h0 x22221 (ec20782_6214_1_95 L t p (ec20782_6214_1_69 L t p x2222211 x2222212) x222222)))))))))))) (ec20782_6214_1_128 L t p Y ec_h0 (ec20782_6214_1_188 L t p Y ec_h0 s (ec20782_6214_1_196 L t p Y ec_h0 s (ec20782_6214_1_201 L t p Y ec_h0 s (ec20782_6214_1_220 L t p Y ec_h0 s (ec20782_6214_1_215 L t p Y ec_h0 s (ec20782_6214_1_76 L t x121 (ec20782_6214_1_80 L t x1221 x1222))) (ec20782_6214_1_218 L t p Y ec_h0 s (ec20782_6214_1_212 L t p Y ec_h0 s x211 (ec20782_6214_1_102 L t p Y ec_h0 x2121 (ec20782_6214_1_125 L t p Y ec_h0 x21221 (ec20782_6214_1_91 L t p (ec20782_6214_1_69 L t p x2122211 x2122212) x212222)))) (ec20782_6214_1_217 L t p Y ec_h0 s (ec20782_6214_1_213 L t p Y ec_h0 s x2211 (ec20782_6214_1_135 L t p Y ec_h0 (ec20782_6214_1_125 L t p Y ec_h0 x221211 (ec20782_6214_1_91 L t p (ec20782_6214_1_69 L t p x22121211 x22121212) x2212122)) (ec20782_6214_1_108 L t p Y ec_h0 (ec20782_6214_1_80 L t x2212211 x2212212) (ec20782_6214_1_106 L t p Y ec_h0 x2212221 (ec20782_6214_1_95 L t p (ec20782_6214_1_69 L t p x221222211 x221222212) x22122222))))) (ec20782_6214_1_214 L t p Y ec_h0 s x2221 (ec20782_6214_1_106 L t p Y ec_h0 x22221 (ec20782_6214_1_95 L t p (ec20782_6214_1_69 L t p x2222211 x2222212) x222222)))))))))))))) ↦ @And.left (ec20782_6214_1_790 L t (ec20782_6214_1_825 L t x1221 x1222) (ec20782_6214_1_832 L t x2212211 x2212212)) (And (ec20782_6214_1_941 L t p Y ec_h0 x21221 x2122211 x2122212 x212222 (ec20782_6214_1_929 L t p Y ec_h0 x221211 x22121211 x22121212 x2212122)) (ec20782_6214_1_844 L t p Y ec_h0 (ec20782_6214_1_927 L t p Y ec_h0 x2212221 x221222211 x221222212 x22122222) (ec20782_6214_1_928 L t p Y ec_h0 x22221 x2222211 x2222212 x222222))) (ec20782_6214_1_972 L t p Y ec_h0 s x121 x1221 x1222 x211 x2121 x21221 x2122211 x2122212 x212222 x2211 x221211 x22121211 x22121212 x2212122 x2212211 x2212212 x2212221 x221222211 x221222212 x22122222 x2221 x22221 x2222211 x2222212 x222222 h)

theorem ec20782_6214_1_995 :
    ∀ (L : Nat) (t : OAI.NumberTheory.Transcendence.CurvePeriods.Bridge.Tiles) (p : OAI.NumberTheory.Transcendence.CurvePeriods.Pace L) (Y : Type) (ec_h0 : Fintype Y) (s : Nat) (x121 : OAI.NumberTheory.Transcendence.CurvePeriods.Bridge.Tiles.D t) (x1221 : OAI.NumberTheory.Transcendence.CurvePeriods.Bridge.Tiles.P t) (x1222 : OAI.NumberTheory.Transcendence.CurvePeriods.Bridge.Tiles.Rest t L) (x211 : OAI.NumberTheory.Transcendence.CurvePeriods.Shape.A (ec20782_6214_1_129 L p s)) (x2121 : OAI.NumberTheory.Transcendence.CurvePeriods.Bridge.Tiles.D t) (x21221 : @OAI.NumberTheory.Transcendence.CurvePeriods.Bridge.Env L p Y ec_h0) (x2122211 : OAI.NumberTheory.Transcendence.CurvePeriods.Bridge.Tiles.P t) (x2122212 : @OAI.NumberTheory.Transcendence.CurvePeriods.Bridge.Buffer L p) (x212222 : OAI.NumberTheory.Transcendence.CurvePeriods.Bridge.Tiles.D t) (x2211 : OAI.NumberTheory.Transcendence.CurvePeriods.Shape.B (ec20782_6214_1_129 L p s)) (x221211 : @OAI.NumberTheory.Transcendence.CurvePeriods.Bridge.Env L p Y ec_h0) (x22121211 : OAI.NumberTheory.Transcendence.CurvePeriods.Bridge.Tiles.P t) (x22121212 : @OAI.NumberTheory.Transcendence.CurvePeriods.Bridge.Buffer L p) (x2212122 : OAI.NumberTheory.Transcendence.CurvePeriods.Bridge.Tiles.D t) (x2212211 : OAI.NumberTheory.Transcendence.CurvePeriods.Bridge.Tiles.P t) (x2212212 : OAI.NumberTheory.Transcendence.CurvePeriods.Bridge.Tiles.Rest t L) (x2212221 : @OAI.NumberTheory.Transcendence.CurvePeriods.Bridge.Env L p Y ec_h0) (x221222211 : OAI.NumberTheory.Transcendence.CurvePeriods.Bridge.Tiles.P t) (x221222212 : @OAI.NumberTheory.Transcendence.CurvePeriods.Bridge.Buffer L p) (x22122222 : OAI.NumberTheory.Transcendence.CurvePeriods.Bridge.Tiles.Tracks t L) (x2221 : OAI.NumberTheory.Transcendence.CurvePeriods.Shape.C (ec20782_6214_1_129 L p s)) (x22221 : @OAI.NumberTheory.Transcendence.CurvePeriods.Bridge.Env L p Y ec_h0) (x2222211 : OAI.NumberTheory.Transcendence.CurvePeriods.Bridge.Tiles.P t) (x2222212 : @OAI.NumberTheory.Transcendence.CurvePeriods.Bridge.Buffer L p) (x222222 : OAI.NumberTheory.Transcendence.CurvePeriods.Bridge.Tiles.Tracks t L), And (ec20782_6214_1_17 t (ec20782_6214_1_63 L t (ec20782_6214_1_94 L t (ec20782_6214_1_203 L t p Y ec_h0 s (ec20782_6214_1_220 L t p Y ec_h0 s (ec20782_6214_1_215 L t p Y ec_h0 s (ec20782_6214_1_76 L t x121 (ec20782_6214_1_80 L t x1221 x1222))) (ec20782_6214_1_218 L t p Y ec_h0 s (ec20782_6214_1_212 L t p Y ec_h0 s x211 (ec20782_6214_1_102 L t p Y ec_h0 x2121 (ec20782_6214_1_125 L t p Y ec_h0 x21221 (ec20782_6214_1_91 L t p (ec20782_6214_1_69 L t p x2122211 x2122212) x212222)))) (ec20782_6214_1_217 L t p Y ec_h0 s (ec20782_6214_1_213 L t p Y ec_h0 s x2211 (ec20782_6214_1_135 L t p Y ec_h0 (ec20782_6214_1_125 L t p Y ec_h0 x221211 (ec20782_6214_1_91 L t p (ec20782_6214_1_69 L t p x22121211 x22121212) x2212122)) (ec20782_6214_1_108 L t p Y ec_h0 (ec20782_6214_1_80 L t x2212211 x2212212) (ec20782_6214_1_106 L t p Y ec_h0 x2212221 (ec20782_6214_1_95 L t p (ec20782_6214_1_69 L t p x221222211 x221222212) x22122222))))) (ec20782_6214_1_214 L t p Y ec_h0 s x2221 (ec20782_6214_1_106 L t p Y ec_h0 x22221 (ec20782_6214_1_95 L t p (ec20782_6214_1_69 L t p x2222211 x2222212) x222222))))))))) (ec20782_6214_1_97 L t p Y ec_h0 (ec20782_6214_1_147 L t p Y ec_h0 (ec20782_6214_1_197 L t p Y ec_h0 s (ec20782_6214_1_201 L t p Y ec_h0 s (ec20782_6214_1_220 L t p Y ec_h0 s (ec20782_6214_1_215 L t p Y ec_h0 s (ec20782_6214_1_76 L t x121 (ec20782_6214_1_80 L t x1221 x1222))) (ec20782_6214_1_218 L t p Y ec_h0 s (ec20782_6214_1_212 L t p Y ec_h0 s x211 (ec20782_6214_1_102 L t p Y ec_h0 x2121 (ec20782_6214_1_125 L t p Y ec_h0 x21221 (ec20782_6214_1_91 L t p (ec20782_6214_1_69 L t p x2122211 x2122212) x212222)))) (ec20782_6214_1_217 L t p Y ec_h0 s (ec20782_6214_1_213 L t p Y ec_h0 s x2211 (ec20782_6214_1_135 L t p Y ec_h0 (ec20782_6214_1_125 L t p Y ec_h0 x221211 (ec20782_6214_1_91 L t p (ec20782_6214_1_69 L t p x22121211 x22121212) x2212122)) (ec20782_6214_1_108 L t p Y ec_h0 (ec20782_6214_1_80 L t x2212211 x2212212) (ec20782_6214_1_106 L t p Y ec_h0 x2212221 (ec20782_6214_1_95 L t p (ec20782_6214_1_69 L t p x221222211 x221222212) x22122222))))) (ec20782_6214_1_214 L t p Y ec_h0 s x2221 (ec20782_6214_1_106 L t p Y ec_h0 x22221 (ec20782_6214_1_95 L t p (ec20782_6214_1_69 L t p x2222211 x2222212) x222222))))))))))) (And (ec20782_6214_1_36 L t (ec20782_6214_1_75 L t (ec20782_6214_1_94 L t (ec20782_6214_1_203 L t p Y ec_h0 s (ec20782_6214_1_220 L t p Y ec_h0 s (ec20782_6214_1_215 L t p Y ec_h0 s (ec20782_6214_1_76 L t x121 (ec20782_6214_1_80 L t x1221 x1222))) (ec20782_6214_1_218 L t p Y ec_h0 s (ec20782_6214_1_212 L t p Y ec_h0 s x211 (ec20782_6214_1_102 L t p Y ec_h0 x2121 (ec20782_6214_1_125 L t p Y ec_h0 x21221 (ec20782_6214_1_91 L t p (ec20782_6214_1_69 L t p x2122211 x2122212) x212222)))) (ec20782_6214_1_217 L t p Y ec_h0 s (ec20782_6214_1_213 L t p Y ec_h0 s x2211 (ec20782_6214_1_135 L t p Y ec_h0 (ec20782_6214_1_125 L t p Y ec_h0 x221211 (ec20782_6214_1_91 L t p (ec20782_6214_1_69 L t p x22121211 x22121212) x2212122)) (ec20782_6214_1_108 L t p Y ec_h0 (ec20782_6214_1_80 L t x2212211 x2212212) (ec20782_6214_1_106 L t p Y ec_h0 x2212221 (ec20782_6214_1_95 L t p (ec20782_6214_1_69 L t p x221222211 x221222212) x22122222))))) (ec20782_6214_1_214 L t p Y ec_h0 s x2221 (ec20782_6214_1_106 L t p Y ec_h0 x22221 (ec20782_6214_1_95 L t p (ec20782_6214_1_69 L t p x2222211 x2222212) x222222))))))))) (ec20782_6214_1_109 L t p Y ec_h0 (ec20782_6214_1_131 L t p Y ec_h0 (ec20782_6214_1_164 L t p Y ec_h0 s (ec20782_6214_1_187 L t p Y ec_h0 s (ec20782_6214_1_196 L t p Y ec_h0 s (ec20782_6214_1_201 L t p Y ec_h0 s (ec20782_6214_1_220 L t p Y ec_h0 s (ec20782_6214_1_215 L t p Y ec_h0 s (ec20782_6214_1_76 L t x121 (ec20782_6214_1_80 L t x1221 x1222))) (ec20782_6214_1_218 L t p Y ec_h0 s (ec20782_6214_1_212 L t p Y ec_h0 s x211 (ec20782_6214_1_102 L t p Y ec_h0 x2121 (ec20782_6214_1_125 L t p Y ec_h0 x21221 (ec20782_6214_1_91 L t p (ec20782_6214_1_69 L t p x2122211 x2122212) x212222)))) (ec20782_6214_1_217 L t p Y ec_h0 s (ec20782_6214_1_213 L t p Y ec_h0 s x2211 (ec20782_6214_1_135 L t p Y ec_h0 (ec20782_6214_1_125 L t p Y ec_h0 x221211 (ec20782_6214_1_91 L t p (ec20782_6214_1_69 L t p x22121211 x22121212) x2212122)) (ec20782_6214_1_108 L t p Y ec_h0 (ec20782_6214_1_80 L t x2212211 x2212212) (ec20782_6214_1_106 L t p Y ec_h0 x2212221 (ec20782_6214_1_95 L t p (ec20782_6214_1_69 L t p x221222211 x221222212) x22122222))))) (ec20782_6214_1_214 L t p Y ec_h0 s x2221 (ec20782_6214_1_106 L t p Y ec_h0 x22221 (ec20782_6214_1_95 L t p (ec20782_6214_1_69 L t p x2222211 x2222212) x222222))))))))))))) (And (ec20782_6214_1_87 L t p Y ec_h0 (ec20782_6214_1_100 L t p Y ec_h0 (ec20782_6214_1_147 L t p Y ec_h0 (ec20782_6214_1_197 L t p Y ec_h0 s (ec20782_6214_1_201 L t p Y ec_h0 s (ec20782_6214_1_220 L t p Y ec_h0 s (ec20782_6214_1_215 L t p Y ec_h0 s (ec20782_6214_1_76 L t x121 (ec20782_6214_1_80 L t x1221 x1222))) (ec20782_6214_1_218 L t p Y ec_h0 s (ec20782_6214_1_212 L t p Y ec_h0 s x211 (ec20782_6214_1_102 L t p Y ec_h0 x2121 (ec20782_6214_1_125 L t p Y ec_h0 x21221 (ec20782_6214_1_91 L t p (ec20782_6214_1_69 L t p x2122211 x2122212) x212222)))) (ec20782_6214_1_217 L t p Y ec_h0 s (ec20782_6214_1_213 L t p Y ec_h0 s x2211 (ec20782_6214_1_135 L t p Y ec_h0 (ec20782_6214_1_125 L t p Y ec_h0 x221211 (ec20782_6214_1_91 L t p (ec20782_6214_1_69 L t p x22121211 x22121212) x2212122)) (ec20782_6214_1_108 L t p Y ec_h0 (ec20782_6214_1_80 L t x2212211 x2212212) (ec20782_6214_1_106 L t p Y ec_h0 x2212221 (ec20782_6214_1_95 L t p (ec20782_6214_1_69 L t p x221222211 x221222212) x22122222))))) (ec20782_6214_1_214 L t p Y ec_h0 s x2221 (ec20782_6214_1_106 L t p Y ec_h0 x22221 (ec20782_6214_1_95 L t p (ec20782_6214_1_69 L t p x2222211 x2222212) x222222)))))))))) (ec20782_6214_1_133 L t p Y ec_h0 (ec20782_6214_1_164 L t p Y ec_h0 s (ec20782_6214_1_187 L t p Y ec_h0 s (ec20782_6214_1_196 L t p Y ec_h0 s (ec20782_6214_1_201 L t p Y ec_h0 s (ec20782_6214_1_220 L t p Y ec_h0 s (ec20782_6214_1_215 L t p Y ec_h0 s (ec20782_6214_1_76 L t x121 (ec20782_6214_1_80 L t x1221 x1222))) (ec20782_6214_1_218 L t p Y ec_h0 s (ec20782_6214_1_212 L t p Y ec_h0 s x211 (ec20782_6214_1_102 L t p Y ec_h0 x2121 (ec20782_6214_1_125 L t p Y ec_h0 x21221 (ec20782_6214_1_91 L t p (ec20782_6214_1_69 L t p x2122211 x2122212) x212222)))) (ec20782_6214_1_217 L t p Y ec_h0 s (ec20782_6214_1_213 L t p Y ec_h0 s x2211 (ec20782_6214_1_135 L t p Y ec_h0 (ec20782_6214_1_125 L t p Y ec_h0 x221211 (ec20782_6214_1_91 L t p (ec20782_6214_1_69 L t p x22121211 x22121212) x2212122)) (ec20782_6214_1_108 L t p Y ec_h0 (ec20782_6214_1_80 L t x2212211 x2212212) (ec20782_6214_1_106 L t p Y ec_h0 x2212221 (ec20782_6214_1_95 L t p (ec20782_6214_1_69 L t p x221222211 x221222212) x22122222))))) (ec20782_6214_1_214 L t p Y ec_h0 s x2221 (ec20782_6214_1_106 L t p Y ec_h0 x22221 (ec20782_6214_1_95 L t p (ec20782_6214_1_69 L t p x2222211 x2222212) x222222)))))))))))) (ec20782_6214_1_92 L t p Y ec_h0 (ec20782_6214_1_117 L t p Y ec_h0 (ec20782_6214_1_131 L t p Y ec_h0 (ec20782_6214_1_164 L t p Y ec_h0 s (ec20782_6214_1_187 L t p Y ec_h0 s (ec20782_6214_1_196 L t p Y ec_h0 s (ec20782_6214_1_201 L t p Y ec_h0 s (ec20782_6214_1_220 L t p Y ec_h0 s (ec20782_6214_1_215 L t p Y ec_h0 s (ec20782_6214_1_76 L t x121 (ec20782_6214_1_80 L t x1221 x1222))) (ec20782_6214_1_218 L t p Y ec_h0 s (ec20782_6214_1_212 L t p Y ec_h0 s x211 (ec20782_6214_1_102 L t p Y ec_h0 x2121 (ec20782_6214_1_125 L t p Y ec_h0 x21221 (ec20782_6214_1_91 L t p (ec20782_6214_1_69 L t p x2122211 x2122212) x212222)))) (ec20782_6214_1_217 L t p Y ec_h0 s (ec20782_6214_1_213 L t p Y ec_h0 s x2211 (ec20782_6214_1_135 L t p Y ec_h0 (ec20782_6214_1_125 L t p Y ec_h0 x221211 (ec20782_6214_1_91 L t p (ec20782_6214_1_69 L t p x22121211 x22121212) x2212122)) (ec20782_6214_1_108 L t p Y ec_h0 (ec20782_6214_1_80 L t x2212211 x2212212) (ec20782_6214_1_106 L t p Y ec_h0 x2212221 (ec20782_6214_1_95 L t p (ec20782_6214_1_69 L t p x221222211 x221222212) x22122222))))) (ec20782_6214_1_214 L t p Y ec_h0 s x2221 (ec20782_6214_1_106 L t p Y ec_h0 x22221 (ec20782_6214_1_95 L t p (ec20782_6214_1_69 L t p x2222211 x2222212) x222222)))))))))))) (ec20782_6214_1_128 L t p Y ec_h0 (ec20782_6214_1_188 L t p Y ec_h0 s (ec20782_6214_1_196 L t p Y ec_h0 s (ec20782_6214_1_201 L t p Y ec_h0 s (ec20782_6214_1_220 L t p Y ec_h0 s (ec20782_6214_1_215 L t p Y ec_h0 s (ec20782_6214_1_76 L t x121 (ec20782_6214_1_80 L t x1221 x1222))) (ec20782_6214_1_218 L t p Y ec_h0 s (ec20782_6214_1_212 L t p Y ec_h0 s x211 (ec20782_6214_1_102 L t p Y ec_h0 x2121 (ec20782_6214_1_125 L t p Y ec_h0 x21221 (ec20782_6214_1_91 L t p (ec20782_6214_1_69 L t p x2122211 x2122212) x212222)))) (ec20782_6214_1_217 L t p Y ec_h0 s (ec20782_6214_1_213 L t p Y ec_h0 s x2211 (ec20782_6214_1_135 L t p Y ec_h0 (ec20782_6214_1_125 L t p Y ec_h0 x221211 (ec20782_6214_1_91 L t p (ec20782_6214_1_69 L t p x22121211 x22121212) x2212122)) (ec20782_6214_1_108 L t p Y ec_h0 (ec20782_6214_1_80 L t x2212211 x2212212) (ec20782_6214_1_106 L t p Y ec_h0 x2212221 (ec20782_6214_1_95 L t p (ec20782_6214_1_69 L t p x221222211 x221222212) x22122222))))) (ec20782_6214_1_214 L t p Y ec_h0 s x2221 (ec20782_6214_1_106 L t p Y ec_h0 x22221 (ec20782_6214_1_95 L t p (ec20782_6214_1_69 L t p x2222211 x2222212) x222222))))))))))))) → ec20782_6214_1_844 L t p Y ec_h0 (ec20782_6214_1_927 L t p Y ec_h0 x2212221 x221222211 x221222212 x22122222) (ec20782_6214_1_928 L t p Y ec_h0 x22221 x2222211 x2222212 x222222) :=
  fun (L : Nat) (t : OAI.NumberTheory.Transcendence.CurvePeriods.Bridge.Tiles) (p : OAI.NumberTheory.Transcendence.CurvePeriods.Pace L) (Y : Type) (ec_h0 : Fintype Y) (s : Nat) (x121 : OAI.NumberTheory.Transcendence.CurvePeriods.Bridge.Tiles.D t) (x1221 : OAI.NumberTheory.Transcendence.CurvePeriods.Bridge.Tiles.P t) (x1222 : OAI.NumberTheory.Transcendence.CurvePeriods.Bridge.Tiles.Rest t L) (x211 : OAI.NumberTheory.Transcendence.CurvePeriods.Shape.A (ec20782_6214_1_129 L p s)) (x2121 : OAI.NumberTheory.Transcendence.CurvePeriods.Bridge.Tiles.D t) (x21221 : @OAI.NumberTheory.Transcendence.CurvePeriods.Bridge.Env L p Y ec_h0) (x2122211 : OAI.NumberTheory.Transcendence.CurvePeriods.Bridge.Tiles.P t) (x2122212 : @OAI.NumberTheory.Transcendence.CurvePeriods.Bridge.Buffer L p) (x212222 : OAI.NumberTheory.Transcendence.CurvePeriods.Bridge.Tiles.D t) (x2211 : OAI.NumberTheory.Transcendence.CurvePeriods.Shape.B (ec20782_6214_1_129 L p s)) (x221211 : @OAI.NumberTheory.Transcendence.CurvePeriods.Bridge.Env L p Y ec_h0) (x22121211 : OAI.NumberTheory.Transcendence.CurvePeriods.Bridge.Tiles.P t) (x22121212 : @OAI.NumberTheory.Transcendence.CurvePeriods.Bridge.Buffer L p) (x2212122 : OAI.NumberTheory.Transcendence.CurvePeriods.Bridge.Tiles.D t) (x2212211 : OAI.NumberTheory.Transcendence.CurvePeriods.Bridge.Tiles.P t) (x2212212 : OAI.NumberTheory.Transcendence.CurvePeriods.Bridge.Tiles.Rest t L) (x2212221 : @OAI.NumberTheory.Transcendence.CurvePeriods.Bridge.Env L p Y ec_h0) (x221222211 : OAI.NumberTheory.Transcendence.CurvePeriods.Bridge.Tiles.P t) (x221222212 : @OAI.NumberTheory.Transcendence.CurvePeriods.Bridge.Buffer L p) (x22122222 : OAI.NumberTheory.Transcendence.CurvePeriods.Bridge.Tiles.Tracks t L) (x2221 : OAI.NumberTheory.Transcendence.CurvePeriods.Shape.C (ec20782_6214_1_129 L p s)) (x22221 : @OAI.NumberTheory.Transcendence.CurvePeriods.Bridge.Env L p Y ec_h0) (x2222211 : OAI.NumberTheory.Transcendence.CurvePeriods.Bridge.Tiles.P t) (x2222212 : @OAI.NumberTheory.Transcendence.CurvePeriods.Bridge.Buffer L p) (x222222 : OAI.NumberTheory.Transcendence.CurvePeriods.Bridge.Tiles.Tracks t L) (h : And (ec20782_6214_1_17 t (ec20782_6214_1_63 L t (ec20782_6214_1_94 L t (ec20782_6214_1_203 L t p Y ec_h0 s (ec20782_6214_1_220 L t p Y ec_h0 s (ec20782_6214_1_215 L t p Y ec_h0 s (ec20782_6214_1_76 L t x121 (ec20782_6214_1_80 L t x1221 x1222))) (ec20782_6214_1_218 L t p Y ec_h0 s (ec20782_6214_1_212 L t p Y ec_h0 s x211 (ec20782_6214_1_102 L t p Y ec_h0 x2121 (ec20782_6214_1_125 L t p Y ec_h0 x21221 (ec20782_6214_1_91 L t p (ec20782_6214_1_69 L t p x2122211 x2122212) x212222)))) (ec20782_6214_1_217 L t p Y ec_h0 s (ec20782_6214_1_213 L t p Y ec_h0 s x2211 (ec20782_6214_1_135 L t p Y ec_h0 (ec20782_6214_1_125 L t p Y ec_h0 x221211 (ec20782_6214_1_91 L t p (ec20782_6214_1_69 L t p x22121211 x22121212) x2212122)) (ec20782_6214_1_108 L t p Y ec_h0 (ec20782_6214_1_80 L t x2212211 x2212212) (ec20782_6214_1_106 L t p Y ec_h0 x2212221 (ec20782_6214_1_95 L t p (ec20782_6214_1_69 L t p x221222211 x221222212) x22122222))))) (ec20782_6214_1_214 L t p Y ec_h0 s x2221 (ec20782_6214_1_106 L t p Y ec_h0 x22221 (ec20782_6214_1_95 L t p (ec20782_6214_1_69 L t p x2222211 x2222212) x222222))))))))) (ec20782_6214_1_97 L t p Y ec_h0 (ec20782_6214_1_147 L t p Y ec_h0 (ec20782_6214_1_197 L t p Y ec_h0 s (ec20782_6214_1_201 L t p Y ec_h0 s (ec20782_6214_1_220 L t p Y ec_h0 s (ec20782_6214_1_215 L t p Y ec_h0 s (ec20782_6214_1_76 L t x121 (ec20782_6214_1_80 L t x1221 x1222))) (ec20782_6214_1_218 L t p Y ec_h0 s (ec20782_6214_1_212 L t p Y ec_h0 s x211 (ec20782_6214_1_102 L t p Y ec_h0 x2121 (ec20782_6214_1_125 L t p Y ec_h0 x21221 (ec20782_6214_1_91 L t p (ec20782_6214_1_69 L t p x2122211 x2122212) x212222)))) (ec20782_6214_1_217 L t p Y ec_h0 s (ec20782_6214_1_213 L t p Y ec_h0 s x2211 (ec20782_6214_1_135 L t p Y ec_h0 (ec20782_6214_1_125 L t p Y ec_h0 x221211 (ec20782_6214_1_91 L t p (ec20782_6214_1_69 L t p x22121211 x22121212) x2212122)) (ec20782_6214_1_108 L t p Y ec_h0 (ec20782_6214_1_80 L t x2212211 x2212212) (ec20782_6214_1_106 L t p Y ec_h0 x2212221 (ec20782_6214_1_95 L t p (ec20782_6214_1_69 L t p x221222211 x221222212) x22122222))))) (ec20782_6214_1_214 L t p Y ec_h0 s x2221 (ec20782_6214_1_106 L t p Y ec_h0 x22221 (ec20782_6214_1_95 L t p (ec20782_6214_1_69 L t p x2222211 x2222212) x222222))))))))))) (And (ec20782_6214_1_36 L t (ec20782_6214_1_75 L t (ec20782_6214_1_94 L t (ec20782_6214_1_203 L t p Y ec_h0 s (ec20782_6214_1_220 L t p Y ec_h0 s (ec20782_6214_1_215 L t p Y ec_h0 s (ec20782_6214_1_76 L t x121 (ec20782_6214_1_80 L t x1221 x1222))) (ec20782_6214_1_218 L t p Y ec_h0 s (ec20782_6214_1_212 L t p Y ec_h0 s x211 (ec20782_6214_1_102 L t p Y ec_h0 x2121 (ec20782_6214_1_125 L t p Y ec_h0 x21221 (ec20782_6214_1_91 L t p (ec20782_6214_1_69 L t p x2122211 x2122212) x212222)))) (ec20782_6214_1_217 L t p Y ec_h0 s (ec20782_6214_1_213 L t p Y ec_h0 s x2211 (ec20782_6214_1_135 L t p Y ec_h0 (ec20782_6214_1_125 L t p Y ec_h0 x221211 (ec20782_6214_1_91 L t p (ec20782_6214_1_69 L t p x22121211 x22121212) x2212122)) (ec20782_6214_1_108 L t p Y ec_h0 (ec20782_6214_1_80 L t x2212211 x2212212) (ec20782_6214_1_106 L t p Y ec_h0 x2212221 (ec20782_6214_1_95 L t p (ec20782_6214_1_69 L t p x221222211 x221222212) x22122222))))) (ec20782_6214_1_214 L t p Y ec_h0 s x2221 (ec20782_6214_1_106 L t p Y ec_h0 x22221 (ec20782_6214_1_95 L t p (ec20782_6214_1_69 L t p x2222211 x2222212) x222222))))))))) (ec20782_6214_1_109 L t p Y ec_h0 (ec20782_6214_1_131 L t p Y ec_h0 (ec20782_6214_1_164 L t p Y ec_h0 s (ec20782_6214_1_187 L t p Y ec_h0 s (ec20782_6214_1_196 L t p Y ec_h0 s (ec20782_6214_1_201 L t p Y ec_h0 s (ec20782_6214_1_220 L t p Y ec_h0 s (ec20782_6214_1_215 L t p Y ec_h0 s (ec20782_6214_1_76 L t x121 (ec20782_6214_1_80 L t x1221 x1222))) (ec20782_6214_1_218 L t p Y ec_h0 s (ec20782_6214_1_212 L t p Y ec_h0 s x211 (ec20782_6214_1_102 L t p Y ec_h0 x2121 (ec20782_6214_1_125 L t p Y ec_h0 x21221 (ec20782_6214_1_91 L t p (ec20782_6214_1_69 L t p x2122211 x2122212) x212222)))) (ec20782_6214_1_217 L t p Y ec_h0 s (ec20782_6214_1_213 L t p Y ec_h0 s x2211 (ec20782_6214_1_135 L t p Y ec_h0 (ec20782_6214_1_125 L t p Y ec_h0 x221211 (ec20782_6214_1_91 L t p (ec20782_6214_1_69 L t p x22121211 x22121212) x2212122)) (ec20782_6214_1_108 L t p Y ec_h0 (ec20782_6214_1_80 L t x2212211 x2212212) (ec20782_6214_1_106 L t p Y ec_h0 x2212221 (ec20782_6214_1_95 L t p (ec20782_6214_1_69 L t p x221222211 x221222212) x22122222))))) (ec20782_6214_1_214 L t p Y ec_h0 s x2221 (ec20782_6214_1_106 L t p Y ec_h0 x22221 (ec20782_6214_1_95 L t p (ec20782_6214_1_69 L t p x2222211 x2222212) x222222))))))))))))) (And (ec20782_6214_1_87 L t p Y ec_h0 (ec20782_6214_1_100 L t p Y ec_h0 (ec20782_6214_1_147 L t p Y ec_h0 (ec20782_6214_1_197 L t p Y ec_h0 s (ec20782_6214_1_201 L t p Y ec_h0 s (ec20782_6214_1_220 L t p Y ec_h0 s (ec20782_6214_1_215 L t p Y ec_h0 s (ec20782_6214_1_76 L t x121 (ec20782_6214_1_80 L t x1221 x1222))) (ec20782_6214_1_218 L t p Y ec_h0 s (ec20782_6214_1_212 L t p Y ec_h0 s x211 (ec20782_6214_1_102 L t p Y ec_h0 x2121 (ec20782_6214_1_125 L t p Y ec_h0 x21221 (ec20782_6214_1_91 L t p (ec20782_6214_1_69 L t p x2122211 x2122212) x212222)))) (ec20782_6214_1_217 L t p Y ec_h0 s (ec20782_6214_1_213 L t p Y ec_h0 s x2211 (ec20782_6214_1_135 L t p Y ec_h0 (ec20782_6214_1_125 L t p Y ec_h0 x221211 (ec20782_6214_1_91 L t p (ec20782_6214_1_69 L t p x22121211 x22121212) x2212122)) (ec20782_6214_1_108 L t p Y ec_h0 (ec20782_6214_1_80 L t x2212211 x2212212) (ec20782_6214_1_106 L t p Y ec_h0 x2212221 (ec20782_6214_1_95 L t p (ec20782_6214_1_69 L t p x221222211 x221222212) x22122222))))) (ec20782_6214_1_214 L t p Y ec_h0 s x2221 (ec20782_6214_1_106 L t p Y ec_h0 x22221 (ec20782_6214_1_95 L t p (ec20782_6214_1_69 L t p x2222211 x2222212) x222222)))))))))) (ec20782_6214_1_133 L t p Y ec_h0 (ec20782_6214_1_164 L t p Y ec_h0 s (ec20782_6214_1_187 L t p Y ec_h0 s (ec20782_6214_1_196 L t p Y ec_h0 s (ec20782_6214_1_201 L t p Y ec_h0 s (ec20782_6214_1_220 L t p Y ec_h0 s (ec20782_6214_1_215 L t p Y ec_h0 s (ec20782_6214_1_76 L t x121 (ec20782_6214_1_80 L t x1221 x1222))) (ec20782_6214_1_218 L t p Y ec_h0 s (ec20782_6214_1_212 L t p Y ec_h0 s x211 (ec20782_6214_1_102 L t p Y ec_h0 x2121 (ec20782_6214_1_125 L t p Y ec_h0 x21221 (ec20782_6214_1_91 L t p (ec20782_6214_1_69 L t p x2122211 x2122212) x212222)))) (ec20782_6214_1_217 L t p Y ec_h0 s (ec20782_6214_1_213 L t p Y ec_h0 s x2211 (ec20782_6214_1_135 L t p Y ec_h0 (ec20782_6214_1_125 L t p Y ec_h0 x221211 (ec20782_6214_1_91 L t p (ec20782_6214_1_69 L t p x22121211 x22121212) x2212122)) (ec20782_6214_1_108 L t p Y ec_h0 (ec20782_6214_1_80 L t x2212211 x2212212) (ec20782_6214_1_106 L t p Y ec_h0 x2212221 (ec20782_6214_1_95 L t p (ec20782_6214_1_69 L t p x221222211 x221222212) x22122222))))) (ec20782_6214_1_214 L t p Y ec_h0 s x2221 (ec20782_6214_1_106 L t p Y ec_h0 x22221 (ec20782_6214_1_95 L t p (ec20782_6214_1_69 L t p x2222211 x2222212) x222222)))))))))))) (ec20782_6214_1_92 L t p Y ec_h0 (ec20782_6214_1_117 L t p Y ec_h0 (ec20782_6214_1_131 L t p Y ec_h0 (ec20782_6214_1_164 L t p Y ec_h0 s (ec20782_6214_1_187 L t p Y ec_h0 s (ec20782_6214_1_196 L t p Y ec_h0 s (ec20782_6214_1_201 L t p Y ec_h0 s (ec20782_6214_1_220 L t p Y ec_h0 s (ec20782_6214_1_215 L t p Y ec_h0 s (ec20782_6214_1_76 L t x121 (ec20782_6214_1_80 L t x1221 x1222))) (ec20782_6214_1_218 L t p Y ec_h0 s (ec20782_6214_1_212 L t p Y ec_h0 s x211 (ec20782_6214_1_102 L t p Y ec_h0 x2121 (ec20782_6214_1_125 L t p Y ec_h0 x21221 (ec20782_6214_1_91 L t p (ec20782_6214_1_69 L t p x2122211 x2122212) x212222)))) (ec20782_6214_1_217 L t p Y ec_h0 s (ec20782_6214_1_213 L t p Y ec_h0 s x2211 (ec20782_6214_1_135 L t p Y ec_h0 (ec20782_6214_1_125 L t p Y ec_h0 x221211 (ec20782_6214_1_91 L t p (ec20782_6214_1_69 L t p x22121211 x22121212) x2212122)) (ec20782_6214_1_108 L t p Y ec_h0 (ec20782_6214_1_80 L t x2212211 x2212212) (ec20782_6214_1_106 L t p Y ec_h0 x2212221 (ec20782_6214_1_95 L t p (ec20782_6214_1_69 L t p x221222211 x221222212) x22122222))))) (ec20782_6214_1_214 L t p Y ec_h0 s x2221 (ec20782_6214_1_106 L t p Y ec_h0 x22221 (ec20782_6214_1_95 L t p (ec20782_6214_1_69 L t p x2222211 x2222212) x222222)))))))))))) (ec20782_6214_1_128 L t p Y ec_h0 (ec20782_6214_1_188 L t p Y ec_h0 s (ec20782_6214_1_196 L t p Y ec_h0 s (ec20782_6214_1_201 L t p Y ec_h0 s (ec20782_6214_1_220 L t p Y ec_h0 s (ec20782_6214_1_215 L t p Y ec_h0 s (ec20782_6214_1_76 L t x121 (ec20782_6214_1_80 L t x1221 x1222))) (ec20782_6214_1_218 L t p Y ec_h0 s (ec20782_6214_1_212 L t p Y ec_h0 s x211 (ec20782_6214_1_102 L t p Y ec_h0 x2121 (ec20782_6214_1_125 L t p Y ec_h0 x21221 (ec20782_6214_1_91 L t p (ec20782_6214_1_69 L t p x2122211 x2122212) x212222)))) (ec20782_6214_1_217 L t p Y ec_h0 s (ec20782_6214_1_213 L t p Y ec_h0 s x2211 (ec20782_6214_1_135 L t p Y ec_h0 (ec20782_6214_1_125 L t p Y ec_h0 x221211 (ec20782_6214_1_91 L t p (ec20782_6214_1_69 L t p x22121211 x22121212) x2212122)) (ec20782_6214_1_108 L t p Y ec_h0 (ec20782_6214_1_80 L t x2212211 x2212212) (ec20782_6214_1_106 L t p Y ec_h0 x2212221 (ec20782_6214_1_95 L t p (ec20782_6214_1_69 L t p x221222211 x221222212) x22122222))))) (ec20782_6214_1_214 L t p Y ec_h0 s x2221 (ec20782_6214_1_106 L t p Y ec_h0 x22221 (ec20782_6214_1_95 L t p (ec20782_6214_1_69 L t p x2222211 x2222212) x222222)))))))))))))) ↦ @And.right (ec20782_6214_1_941 L t p Y ec_h0 x21221 x2122211 x2122212 x212222 (ec20782_6214_1_929 L t p Y ec_h0 x221211 x22121211 x22121212 x2212122)) (ec20782_6214_1_844 L t p Y ec_h0 (ec20782_6214_1_927 L t p Y ec_h0 x2212221 x221222211 x221222212 x22122222) (ec20782_6214_1_928 L t p Y ec_h0 x22221 x2222211 x2222212 x222222)) (ec20782_6214_1_983 L t p Y ec_h0 s x121 x1221 x1222 x211 x2121 x21221 x2122211 x2122212 x212222 x2211 x221211 x22121211 x22121212 x2212122 x2212211 x2212212 x2212221 x221222211 x221222212 x22122222 x2221 x22221 x2222211 x2222212 x222222 h)

theorem ec20782_6214_1_996 :
    ∀ (L : Nat) (t : OAI.NumberTheory.Transcendence.CurvePeriods.Bridge.Tiles) (p : OAI.NumberTheory.Transcendence.CurvePeriods.Pace L) (Y : Type) (ec_h0 : Fintype Y) (s : Nat) (x121 : OAI.NumberTheory.Transcendence.CurvePeriods.Bridge.Tiles.D t) (x1221 : OAI.NumberTheory.Transcendence.CurvePeriods.Bridge.Tiles.P t) (x1222 : OAI.NumberTheory.Transcendence.CurvePeriods.Bridge.Tiles.Rest t L) (x211 : OAI.NumberTheory.Transcendence.CurvePeriods.Shape.A (ec20782_6214_1_129 L p s)) (x2121 : OAI.NumberTheory.Transcendence.CurvePeriods.Bridge.Tiles.D t) (x21221 : @OAI.NumberTheory.Transcendence.CurvePeriods.Bridge.Env L p Y ec_h0) (x2122211 : OAI.NumberTheory.Transcendence.CurvePeriods.Bridge.Tiles.P t) (x2122212 : @OAI.NumberTheory.Transcendence.CurvePeriods.Bridge.Buffer L p) (x212222 : OAI.NumberTheory.Transcendence.CurvePeriods.Bridge.Tiles.D t) (x2211 : OAI.NumberTheory.Transcendence.CurvePeriods.Shape.B (ec20782_6214_1_129 L p s)) (x221211 : @OAI.NumberTheory.Transcendence.CurvePeriods.Bridge.Env L p Y ec_h0) (x22121211 : OAI.NumberTheory.Transcendence.CurvePeriods.Bridge.Tiles.P t) (x22121212 : @OAI.NumberTheory.Transcendence.CurvePeriods.Bridge.Buffer L p) (x2212122 : OAI.NumberTheory.Transcendence.CurvePeriods.Bridge.Tiles.D t) (x2212211 : OAI.NumberTheory.Transcendence.CurvePeriods.Bridge.Tiles.P t) (x2212212 : OAI.NumberTheory.Transcendence.CurvePeriods.Bridge.Tiles.Rest t L) (x2212221 : @OAI.NumberTheory.Transcendence.CurvePeriods.Bridge.Env L p Y ec_h0) (x221222211 : OAI.NumberTheory.Transcendence.CurvePeriods.Bridge.Tiles.P t) (x221222212 : @OAI.NumberTheory.Transcendence.CurvePeriods.Bridge.Buffer L p) (x22122222 : OAI.NumberTheory.Transcendence.CurvePeriods.Bridge.Tiles.Tracks t L) (x2221 : OAI.NumberTheory.Transcendence.CurvePeriods.Shape.C (ec20782_6214_1_129 L p s)) (x22221 : @OAI.NumberTheory.Transcendence.CurvePeriods.Bridge.Env L p Y ec_h0) (x2222211 : OAI.NumberTheory.Transcendence.CurvePeriods.Bridge.Tiles.P t) (x2222212 : @OAI.NumberTheory.Transcendence.CurvePeriods.Bridge.Buffer L p) (x222222 : OAI.NumberTheory.Transcendence.CurvePeriods.Bridge.Tiles.Tracks t L), And (ec20782_6214_1_17 t (ec20782_6214_1_63 L t (ec20782_6214_1_94 L t (ec20782_6214_1_203 L t p Y ec_h0 s (ec20782_6214_1_220 L t p Y ec_h0 s (ec20782_6214_1_215 L t p Y ec_h0 s (ec20782_6214_1_76 L t x121 (ec20782_6214_1_80 L t x1221 x1222))) (ec20782_6214_1_218 L t p Y ec_h0 s (ec20782_6214_1_212 L t p Y ec_h0 s x211 (ec20782_6214_1_102 L t p Y ec_h0 x2121 (ec20782_6214_1_125 L t p Y ec_h0 x21221 (ec20782_6214_1_91 L t p (ec20782_6214_1_69 L t p x2122211 x2122212) x212222)))) (ec20782_6214_1_217 L t p Y ec_h0 s (ec20782_6214_1_213 L t p Y ec_h0 s x2211 (ec20782_6214_1_135 L t p Y ec_h0 (ec20782_6214_1_125 L t p Y ec_h0 x221211 (ec20782_6214_1_91 L t p (ec20782_6214_1_69 L t p x22121211 x22121212) x2212122)) (ec20782_6214_1_108 L t p Y ec_h0 (ec20782_6214_1_80 L t x2212211 x2212212) (ec20782_6214_1_106 L t p Y ec_h0 x2212221 (ec20782_6214_1_95 L t p (ec20782_6214_1_69 L t p x221222211 x221222212) x22122222))))) (ec20782_6214_1_214 L t p Y ec_h0 s x2221 (ec20782_6214_1_106 L t p Y ec_h0 x22221 (ec20782_6214_1_95 L t p (ec20782_6214_1_69 L t p x2222211 x2222212) x222222))))))))) (ec20782_6214_1_97 L t p Y ec_h0 (ec20782_6214_1_147 L t p Y ec_h0 (ec20782_6214_1_197 L t p Y ec_h0 s (ec20782_6214_1_201 L t p Y ec_h0 s (ec20782_6214_1_220 L t p Y ec_h0 s (ec20782_6214_1_215 L t p Y ec_h0 s (ec20782_6214_1_76 L t x121 (ec20782_6214_1_80 L t x1221 x1222))) (ec20782_6214_1_218 L t p Y ec_h0 s (ec20782_6214_1_212 L t p Y ec_h0 s x211 (ec20782_6214_1_102 L t p Y ec_h0 x2121 (ec20782_6214_1_125 L t p Y ec_h0 x21221 (ec20782_6214_1_91 L t p (ec20782_6214_1_69 L t p x2122211 x2122212) x212222)))) (ec20782_6214_1_217 L t p Y ec_h0 s (ec20782_6214_1_213 L t p Y ec_h0 s x2211 (ec20782_6214_1_135 L t p Y ec_h0 (ec20782_6214_1_125 L t p Y ec_h0 x221211 (ec20782_6214_1_91 L t p (ec20782_6214_1_69 L t p x22121211 x22121212) x2212122)) (ec20782_6214_1_108 L t p Y ec_h0 (ec20782_6214_1_80 L t x2212211 x2212212) (ec20782_6214_1_106 L t p Y ec_h0 x2212221 (ec20782_6214_1_95 L t p (ec20782_6214_1_69 L t p x221222211 x221222212) x22122222))))) (ec20782_6214_1_214 L t p Y ec_h0 s x2221 (ec20782_6214_1_106 L t p Y ec_h0 x22221 (ec20782_6214_1_95 L t p (ec20782_6214_1_69 L t p x2222211 x2222212) x222222))))))))))) (And (ec20782_6214_1_36 L t (ec20782_6214_1_75 L t (ec20782_6214_1_94 L t (ec20782_6214_1_203 L t p Y ec_h0 s (ec20782_6214_1_220 L t p Y ec_h0 s (ec20782_6214_1_215 L t p Y ec_h0 s (ec20782_6214_1_76 L t x121 (ec20782_6214_1_80 L t x1221 x1222))) (ec20782_6214_1_218 L t p Y ec_h0 s (ec20782_6214_1_212 L t p Y ec_h0 s x211 (ec20782_6214_1_102 L t p Y ec_h0 x2121 (ec20782_6214_1_125 L t p Y ec_h0 x21221 (ec20782_6214_1_91 L t p (ec20782_6214_1_69 L t p x2122211 x2122212) x212222)))) (ec20782_6214_1_217 L t p Y ec_h0 s (ec20782_6214_1_213 L t p Y ec_h0 s x2211 (ec20782_6214_1_135 L t p Y ec_h0 (ec20782_6214_1_125 L t p Y ec_h0 x221211 (ec20782_6214_1_91 L t p (ec20782_6214_1_69 L t p x22121211 x22121212) x2212122)) (ec20782_6214_1_108 L t p Y ec_h0 (ec20782_6214_1_80 L t x2212211 x2212212) (ec20782_6214_1_106 L t p Y ec_h0 x2212221 (ec20782_6214_1_95 L t p (ec20782_6214_1_69 L t p x221222211 x221222212) x22122222))))) (ec20782_6214_1_214 L t p Y ec_h0 s x2221 (ec20782_6214_1_106 L t p Y ec_h0 x22221 (ec20782_6214_1_95 L t p (ec20782_6214_1_69 L t p x2222211 x2222212) x222222))))))))) (ec20782_6214_1_109 L t p Y ec_h0 (ec20782_6214_1_131 L t p Y ec_h0 (ec20782_6214_1_164 L t p Y ec_h0 s (ec20782_6214_1_187 L t p Y ec_h0 s (ec20782_6214_1_196 L t p Y ec_h0 s (ec20782_6214_1_201 L t p Y ec_h0 s (ec20782_6214_1_220 L t p Y ec_h0 s (ec20782_6214_1_215 L t p Y ec_h0 s (ec20782_6214_1_76 L t x121 (ec20782_6214_1_80 L t x1221 x1222))) (ec20782_6214_1_218 L t p Y ec_h0 s (ec20782_6214_1_212 L t p Y ec_h0 s x211 (ec20782_6214_1_102 L t p Y ec_h0 x2121 (ec20782_6214_1_125 L t p Y ec_h0 x21221 (ec20782_6214_1_91 L t p (ec20782_6214_1_69 L t p x2122211 x2122212) x212222)))) (ec20782_6214_1_217 L t p Y ec_h0 s (ec20782_6214_1_213 L t p Y ec_h0 s x2211 (ec20782_6214_1_135 L t p Y ec_h0 (ec20782_6214_1_125 L t p Y ec_h0 x221211 (ec20782_6214_1_91 L t p (ec20782_6214_1_69 L t p x22121211 x22121212) x2212122)) (ec20782_6214_1_108 L t p Y ec_h0 (ec20782_6214_1_80 L t x2212211 x2212212) (ec20782_6214_1_106 L t p Y ec_h0 x2212221 (ec20782_6214_1_95 L t p (ec20782_6214_1_69 L t p x221222211 x221222212) x22122222))))) (ec20782_6214_1_214 L t p Y ec_h0 s x2221 (ec20782_6214_1_106 L t p Y ec_h0 x22221 (ec20782_6214_1_95 L t p (ec20782_6214_1_69 L t p x2222211 x2222212) x222222))))))))))))) (And (ec20782_6214_1_87 L t p Y ec_h0 (ec20782_6214_1_100 L t p Y ec_h0 (ec20782_6214_1_147 L t p Y ec_h0 (ec20782_6214_1_197 L t p Y ec_h0 s (ec20782_6214_1_201 L t p Y ec_h0 s (ec20782_6214_1_220 L t p Y ec_h0 s (ec20782_6214_1_215 L t p Y ec_h0 s (ec20782_6214_1_76 L t x121 (ec20782_6214_1_80 L t x1221 x1222))) (ec20782_6214_1_218 L t p Y ec_h0 s (ec20782_6214_1_212 L t p Y ec_h0 s x211 (ec20782_6214_1_102 L t p Y ec_h0 x2121 (ec20782_6214_1_125 L t p Y ec_h0 x21221 (ec20782_6214_1_91 L t p (ec20782_6214_1_69 L t p x2122211 x2122212) x212222)))) (ec20782_6214_1_217 L t p Y ec_h0 s (ec20782_6214_1_213 L t p Y ec_h0 s x2211 (ec20782_6214_1_135 L t p Y ec_h0 (ec20782_6214_1_125 L t p Y ec_h0 x221211 (ec20782_6214_1_91 L t p (ec20782_6214_1_69 L t p x22121211 x22121212) x2212122)) (ec20782_6214_1_108 L t p Y ec_h0 (ec20782_6214_1_80 L t x2212211 x2212212) (ec20782_6214_1_106 L t p Y ec_h0 x2212221 (ec20782_6214_1_95 L t p (ec20782_6214_1_69 L t p x221222211 x221222212) x22122222))))) (ec20782_6214_1_214 L t p Y ec_h0 s x2221 (ec20782_6214_1_106 L t p Y ec_h0 x22221 (ec20782_6214_1_95 L t p (ec20782_6214_1_69 L t p x2222211 x2222212) x222222)))))))))) (ec20782_6214_1_133 L t p Y ec_h0 (ec20782_6214_1_164 L t p Y ec_h0 s (ec20782_6214_1_187 L t p Y ec_h0 s (ec20782_6214_1_196 L t p Y ec_h0 s (ec20782_6214_1_201 L t p Y ec_h0 s (ec20782_6214_1_220 L t p Y ec_h0 s (ec20782_6214_1_215 L t p Y ec_h0 s (ec20782_6214_1_76 L t x121 (ec20782_6214_1_80 L t x1221 x1222))) (ec20782_6214_1_218 L t p Y ec_h0 s (ec20782_6214_1_212 L t p Y ec_h0 s x211 (ec20782_6214_1_102 L t p Y ec_h0 x2121 (ec20782_6214_1_125 L t p Y ec_h0 x21221 (ec20782_6214_1_91 L t p (ec20782_6214_1_69 L t p x2122211 x2122212) x212222)))) (ec20782_6214_1_217 L t p Y ec_h0 s (ec20782_6214_1_213 L t p Y ec_h0 s x2211 (ec20782_6214_1_135 L t p Y ec_h0 (ec20782_6214_1_125 L t p Y ec_h0 x221211 (ec20782_6214_1_91 L t p (ec20782_6214_1_69 L t p x22121211 x22121212) x2212122)) (ec20782_6214_1_108 L t p Y ec_h0 (ec20782_6214_1_80 L t x2212211 x2212212) (ec20782_6214_1_106 L t p Y ec_h0 x2212221 (ec20782_6214_1_95 L t p (ec20782_6214_1_69 L t p x221222211 x221222212) x22122222))))) (ec20782_6214_1_214 L t p Y ec_h0 s x2221 (ec20782_6214_1_106 L t p Y ec_h0 x22221 (ec20782_6214_1_95 L t p (ec20782_6214_1_69 L t p x2222211 x2222212) x222222)))))))))))) (ec20782_6214_1_92 L t p Y ec_h0 (ec20782_6214_1_117 L t p Y ec_h0 (ec20782_6214_1_131 L t p Y ec_h0 (ec20782_6214_1_164 L t p Y ec_h0 s (ec20782_6214_1_187 L t p Y ec_h0 s (ec20782_6214_1_196 L t p Y ec_h0 s (ec20782_6214_1_201 L t p Y ec_h0 s (ec20782_6214_1_220 L t p Y ec_h0 s (ec20782_6214_1_215 L t p Y ec_h0 s (ec20782_6214_1_76 L t x121 (ec20782_6214_1_80 L t x1221 x1222))) (ec20782_6214_1_218 L t p Y ec_h0 s (ec20782_6214_1_212 L t p Y ec_h0 s x211 (ec20782_6214_1_102 L t p Y ec_h0 x2121 (ec20782_6214_1_125 L t p Y ec_h0 x21221 (ec20782_6214_1_91 L t p (ec20782_6214_1_69 L t p x2122211 x2122212) x212222)))) (ec20782_6214_1_217 L t p Y ec_h0 s (ec20782_6214_1_213 L t p Y ec_h0 s x2211 (ec20782_6214_1_135 L t p Y ec_h0 (ec20782_6214_1_125 L t p Y ec_h0 x221211 (ec20782_6214_1_91 L t p (ec20782_6214_1_69 L t p x22121211 x22121212) x2212122)) (ec20782_6214_1_108 L t p Y ec_h0 (ec20782_6214_1_80 L t x2212211 x2212212) (ec20782_6214_1_106 L t p Y ec_h0 x2212221 (ec20782_6214_1_95 L t p (ec20782_6214_1_69 L t p x221222211 x221222212) x22122222))))) (ec20782_6214_1_214 L t p Y ec_h0 s x2221 (ec20782_6214_1_106 L t p Y ec_h0 x22221 (ec20782_6214_1_95 L t p (ec20782_6214_1_69 L t p x2222211 x2222212) x222222)))))))))))) (ec20782_6214_1_128 L t p Y ec_h0 (ec20782_6214_1_188 L t p Y ec_h0 s (ec20782_6214_1_196 L t p Y ec_h0 s (ec20782_6214_1_201 L t p Y ec_h0 s (ec20782_6214_1_220 L t p Y ec_h0 s (ec20782_6214_1_215 L t p Y ec_h0 s (ec20782_6214_1_76 L t x121 (ec20782_6214_1_80 L t x1221 x1222))) (ec20782_6214_1_218 L t p Y ec_h0 s (ec20782_6214_1_212 L t p Y ec_h0 s x211 (ec20782_6214_1_102 L t p Y ec_h0 x2121 (ec20782_6214_1_125 L t p Y ec_h0 x21221 (ec20782_6214_1_91 L t p (ec20782_6214_1_69 L t p x2122211 x2122212) x212222)))) (ec20782_6214_1_217 L t p Y ec_h0 s (ec20782_6214_1_213 L t p Y ec_h0 s x2211 (ec20782_6214_1_135 L t p Y ec_h0 (ec20782_6214_1_125 L t p Y ec_h0 x221211 (ec20782_6214_1_91 L t p (ec20782_6214_1_69 L t p x22121211 x22121212) x2212122)) (ec20782_6214_1_108 L t p Y ec_h0 (ec20782_6214_1_80 L t x2212211 x2212212) (ec20782_6214_1_106 L t p Y ec_h0 x2212221 (ec20782_6214_1_95 L t p (ec20782_6214_1_69 L t p x221222211 x221222212) x22122222))))) (ec20782_6214_1_214 L t p Y ec_h0 s x2221 (ec20782_6214_1_106 L t p Y ec_h0 x22221 (ec20782_6214_1_95 L t p (ec20782_6214_1_69 L t p x2222211 x2222212) x222222))))))))))))) → ec20782_6214_1_941 L t p Y ec_h0 x21221 x2122211 x2122212 x212222 (ec20782_6214_1_929 L t p Y ec_h0 x221211 x22121211 x22121212 x2212122) :=
  fun (L : Nat) (t : OAI.NumberTheory.Transcendence.CurvePeriods.Bridge.Tiles) (p : OAI.NumberTheory.Transcendence.CurvePeriods.Pace L) (Y : Type) (ec_h0 : Fintype Y) (s : Nat) (x121 : OAI.NumberTheory.Transcendence.CurvePeriods.Bridge.Tiles.D t) (x1221 : OAI.NumberTheory.Transcendence.CurvePeriods.Bridge.Tiles.P t) (x1222 : OAI.NumberTheory.Transcendence.CurvePeriods.Bridge.Tiles.Rest t L) (x211 : OAI.NumberTheory.Transcendence.CurvePeriods.Shape.A (ec20782_6214_1_129 L p s)) (x2121 : OAI.NumberTheory.Transcendence.CurvePeriods.Bridge.Tiles.D t) (x21221 : @OAI.NumberTheory.Transcendence.CurvePeriods.Bridge.Env L p Y ec_h0) (x2122211 : OAI.NumberTheory.Transcendence.CurvePeriods.Bridge.Tiles.P t) (x2122212 : @OAI.NumberTheory.Transcendence.CurvePeriods.Bridge.Buffer L p) (x212222 : OAI.NumberTheory.Transcendence.CurvePeriods.Bridge.Tiles.D t) (x2211 : OAI.NumberTheory.Transcendence.CurvePeriods.Shape.B (ec20782_6214_1_129 L p s)) (x221211 : @OAI.NumberTheory.Transcendence.CurvePeriods.Bridge.Env L p Y ec_h0) (x22121211 : OAI.NumberTheory.Transcendence.CurvePeriods.Bridge.Tiles.P t) (x22121212 : @OAI.NumberTheory.Transcendence.CurvePeriods.Bridge.Buffer L p) (x2212122 : OAI.NumberTheory.Transcendence.CurvePeriods.Bridge.Tiles.D t) (x2212211 : OAI.NumberTheory.Transcendence.CurvePeriods.Bridge.Tiles.P t) (x2212212 : OAI.NumberTheory.Transcendence.CurvePeriods.Bridge.Tiles.Rest t L) (x2212221 : @OAI.NumberTheory.Transcendence.CurvePeriods.Bridge.Env L p Y ec_h0) (x221222211 : OAI.NumberTheory.Transcendence.CurvePeriods.Bridge.Tiles.P t) (x221222212 : @OAI.NumberTheory.Transcendence.CurvePeriods.Bridge.Buffer L p) (x22122222 : OAI.NumberTheory.Transcendence.CurvePeriods.Bridge.Tiles.Tracks t L) (x2221 : OAI.NumberTheory.Transcendence.CurvePeriods.Shape.C (ec20782_6214_1_129 L p s)) (x22221 : @OAI.NumberTheory.Transcendence.CurvePeriods.Bridge.Env L p Y ec_h0) (x2222211 : OAI.NumberTheory.Transcendence.CurvePeriods.Bridge.Tiles.P t) (x2222212 : @OAI.NumberTheory.Transcendence.CurvePeriods.Bridge.Buffer L p) (x222222 : OAI.NumberTheory.Transcendence.CurvePeriods.Bridge.Tiles.Tracks t L) (h : And (ec20782_6214_1_17 t (ec20782_6214_1_63 L t (ec20782_6214_1_94 L t (ec20782_6214_1_203 L t p Y ec_h0 s (ec20782_6214_1_220 L t p Y ec_h0 s (ec20782_6214_1_215 L t p Y ec_h0 s (ec20782_6214_1_76 L t x121 (ec20782_6214_1_80 L t x1221 x1222))) (ec20782_6214_1_218 L t p Y ec_h0 s (ec20782_6214_1_212 L t p Y ec_h0 s x211 (ec20782_6214_1_102 L t p Y ec_h0 x2121 (ec20782_6214_1_125 L t p Y ec_h0 x21221 (ec20782_6214_1_91 L t p (ec20782_6214_1_69 L t p x2122211 x2122212) x212222)))) (ec20782_6214_1_217 L t p Y ec_h0 s (ec20782_6214_1_213 L t p Y ec_h0 s x2211 (ec20782_6214_1_135 L t p Y ec_h0 (ec20782_6214_1_125 L t p Y ec_h0 x221211 (ec20782_6214_1_91 L t p (ec20782_6214_1_69 L t p x22121211 x22121212) x2212122)) (ec20782_6214_1_108 L t p Y ec_h0 (ec20782_6214_1_80 L t x2212211 x2212212) (ec20782_6214_1_106 L t p Y ec_h0 x2212221 (ec20782_6214_1_95 L t p (ec20782_6214_1_69 L t p x221222211 x221222212) x22122222))))) (ec20782_6214_1_214 L t p Y ec_h0 s x2221 (ec20782_6214_1_106 L t p Y ec_h0 x22221 (ec20782_6214_1_95 L t p (ec20782_6214_1_69 L t p x2222211 x2222212) x222222))))))))) (ec20782_6214_1_97 L t p Y ec_h0 (ec20782_6214_1_147 L t p Y ec_h0 (ec20782_6214_1_197 L t p Y ec_h0 s (ec20782_6214_1_201 L t p Y ec_h0 s (ec20782_6214_1_220 L t p Y ec_h0 s (ec20782_6214_1_215 L t p Y ec_h0 s (ec20782_6214_1_76 L t x121 (ec20782_6214_1_80 L t x1221 x1222))) (ec20782_6214_1_218 L t p Y ec_h0 s (ec20782_6214_1_212 L t p Y ec_h0 s x211 (ec20782_6214_1_102 L t p Y ec_h0 x2121 (ec20782_6214_1_125 L t p Y ec_h0 x21221 (ec20782_6214_1_91 L t p (ec20782_6214_1_69 L t p x2122211 x2122212) x212222)))) (ec20782_6214_1_217 L t p Y ec_h0 s (ec20782_6214_1_213 L t p Y ec_h0 s x2211 (ec20782_6214_1_135 L t p Y ec_h0 (ec20782_6214_1_125 L t p Y ec_h0 x221211 (ec20782_6214_1_91 L t p (ec20782_6214_1_69 L t p x22121211 x22121212) x2212122)) (ec20782_6214_1_108 L t p Y ec_h0 (ec20782_6214_1_80 L t x2212211 x2212212) (ec20782_6214_1_106 L t p Y ec_h0 x2212221 (ec20782_6214_1_95 L t p (ec20782_6214_1_69 L t p x221222211 x221222212) x22122222))))) (ec20782_6214_1_214 L t p Y ec_h0 s x2221 (ec20782_6214_1_106 L t p Y ec_h0 x22221 (ec20782_6214_1_95 L t p (ec20782_6214_1_69 L t p x2222211 x2222212) x222222))))))))))) (And (ec20782_6214_1_36 L t (ec20782_6214_1_75 L t (ec20782_6214_1_94 L t (ec20782_6214_1_203 L t p Y ec_h0 s (ec20782_6214_1_220 L t p Y ec_h0 s (ec20782_6214_1_215 L t p Y ec_h0 s (ec20782_6214_1_76 L t x121 (ec20782_6214_1_80 L t x1221 x1222))) (ec20782_6214_1_218 L t p Y ec_h0 s (ec20782_6214_1_212 L t p Y ec_h0 s x211 (ec20782_6214_1_102 L t p Y ec_h0 x2121 (ec20782_6214_1_125 L t p Y ec_h0 x21221 (ec20782_6214_1_91 L t p (ec20782_6214_1_69 L t p x2122211 x2122212) x212222)))) (ec20782_6214_1_217 L t p Y ec_h0 s (ec20782_6214_1_213 L t p Y ec_h0 s x2211 (ec20782_6214_1_135 L t p Y ec_h0 (ec20782_6214_1_125 L t p Y ec_h0 x221211 (ec20782_6214_1_91 L t p (ec20782_6214_1_69 L t p x22121211 x22121212) x2212122)) (ec20782_6214_1_108 L t p Y ec_h0 (ec20782_6214_1_80 L t x2212211 x2212212) (ec20782_6214_1_106 L t p Y ec_h0 x2212221 (ec20782_6214_1_95 L t p (ec20782_6214_1_69 L t p x221222211 x221222212) x22122222))))) (ec20782_6214_1_214 L t p Y ec_h0 s x2221 (ec20782_6214_1_106 L t p Y ec_h0 x22221 (ec20782_6214_1_95 L t p (ec20782_6214_1_69 L t p x2222211 x2222212) x222222))))))))) (ec20782_6214_1_109 L t p Y ec_h0 (ec20782_6214_1_131 L t p Y ec_h0 (ec20782_6214_1_164 L t p Y ec_h0 s (ec20782_6214_1_187 L t p Y ec_h0 s (ec20782_6214_1_196 L t p Y ec_h0 s (ec20782_6214_1_201 L t p Y ec_h0 s (ec20782_6214_1_220 L t p Y ec_h0 s (ec20782_6214_1_215 L t p Y ec_h0 s (ec20782_6214_1_76 L t x121 (ec20782_6214_1_80 L t x1221 x1222))) (ec20782_6214_1_218 L t p Y ec_h0 s (ec20782_6214_1_212 L t p Y ec_h0 s x211 (ec20782_6214_1_102 L t p Y ec_h0 x2121 (ec20782_6214_1_125 L t p Y ec_h0 x21221 (ec20782_6214_1_91 L t p (ec20782_6214_1_69 L t p x2122211 x2122212) x212222)))) (ec20782_6214_1_217 L t p Y ec_h0 s (ec20782_6214_1_213 L t p Y ec_h0 s x2211 (ec20782_6214_1_135 L t p Y ec_h0 (ec20782_6214_1_125 L t p Y ec_h0 x221211 (ec20782_6214_1_91 L t p (ec20782_6214_1_69 L t p x22121211 x22121212) x2212122)) (ec20782_6214_1_108 L t p Y ec_h0 (ec20782_6214_1_80 L t x2212211 x2212212) (ec20782_6214_1_106 L t p Y ec_h0 x2212221 (ec20782_6214_1_95 L t p (ec20782_6214_1_69 L t p x221222211 x221222212) x22122222))))) (ec20782_6214_1_214 L t p Y ec_h0 s x2221 (ec20782_6214_1_106 L t p Y ec_h0 x22221 (ec20782_6214_1_95 L t p (ec20782_6214_1_69 L t p x2222211 x2222212) x222222))))))))))))) (And (ec20782_6214_1_87 L t p Y ec_h0 (ec20782_6214_1_100 L t p Y ec_h0 (ec20782_6214_1_147 L t p Y ec_h0 (ec20782_6214_1_197 L t p Y ec_h0 s (ec20782_6214_1_201 L t p Y ec_h0 s (ec20782_6214_1_220 L t p Y ec_h0 s (ec20782_6214_1_215 L t p Y ec_h0 s (ec20782_6214_1_76 L t x121 (ec20782_6214_1_80 L t x1221 x1222))) (ec20782_6214_1_218 L t p Y ec_h0 s (ec20782_6214_1_212 L t p Y ec_h0 s x211 (ec20782_6214_1_102 L t p Y ec_h0 x2121 (ec20782_6214_1_125 L t p Y ec_h0 x21221 (ec20782_6214_1_91 L t p (ec20782_6214_1_69 L t p x2122211 x2122212) x212222)))) (ec20782_6214_1_217 L t p Y ec_h0 s (ec20782_6214_1_213 L t p Y ec_h0 s x2211 (ec20782_6214_1_135 L t p Y ec_h0 (ec20782_6214_1_125 L t p Y ec_h0 x221211 (ec20782_6214_1_91 L t p (ec20782_6214_1_69 L t p x22121211 x22121212) x2212122)) (ec20782_6214_1_108 L t p Y ec_h0 (ec20782_6214_1_80 L t x2212211 x2212212) (ec20782_6214_1_106 L t p Y ec_h0 x2212221 (ec20782_6214_1_95 L t p (ec20782_6214_1_69 L t p x221222211 x221222212) x22122222))))) (ec20782_6214_1_214 L t p Y ec_h0 s x2221 (ec20782_6214_1_106 L t p Y ec_h0 x22221 (ec20782_6214_1_95 L t p (ec20782_6214_1_69 L t p x2222211 x2222212) x222222)))))))))) (ec20782_6214_1_133 L t p Y ec_h0 (ec20782_6214_1_164 L t p Y ec_h0 s (ec20782_6214_1_187 L t p Y ec_h0 s (ec20782_6214_1_196 L t p Y ec_h0 s (ec20782_6214_1_201 L t p Y ec_h0 s (ec20782_6214_1_220 L t p Y ec_h0 s (ec20782_6214_1_215 L t p Y ec_h0 s (ec20782_6214_1_76 L t x121 (ec20782_6214_1_80 L t x1221 x1222))) (ec20782_6214_1_218 L t p Y ec_h0 s (ec20782_6214_1_212 L t p Y ec_h0 s x211 (ec20782_6214_1_102 L t p Y ec_h0 x2121 (ec20782_6214_1_125 L t p Y ec_h0 x21221 (ec20782_6214_1_91 L t p (ec20782_6214_1_69 L t p x2122211 x2122212) x212222)))) (ec20782_6214_1_217 L t p Y ec_h0 s (ec20782_6214_1_213 L t p Y ec_h0 s x2211 (ec20782_6214_1_135 L t p Y ec_h0 (ec20782_6214_1_125 L t p Y ec_h0 x221211 (ec20782_6214_1_91 L t p (ec20782_6214_1_69 L t p x22121211 x22121212) x2212122)) (ec20782_6214_1_108 L t p Y ec_h0 (ec20782_6214_1_80 L t x2212211 x2212212) (ec20782_6214_1_106 L t p Y ec_h0 x2212221 (ec20782_6214_1_95 L t p (ec20782_6214_1_69 L t p x221222211 x221222212) x22122222))))) (ec20782_6214_1_214 L t p Y ec_h0 s x2221 (ec20782_6214_1_106 L t p Y ec_h0 x22221 (ec20782_6214_1_95 L t p (ec20782_6214_1_69 L t p x2222211 x2222212) x222222)))))))))))) (ec20782_6214_1_92 L t p Y ec_h0 (ec20782_6214_1_117 L t p Y ec_h0 (ec20782_6214_1_131 L t p Y ec_h0 (ec20782_6214_1_164 L t p Y ec_h0 s (ec20782_6214_1_187 L t p Y ec_h0 s (ec20782_6214_1_196 L t p Y ec_h0 s (ec20782_6214_1_201 L t p Y ec_h0 s (ec20782_6214_1_220 L t p Y ec_h0 s (ec20782_6214_1_215 L t p Y ec_h0 s (ec20782_6214_1_76 L t x121 (ec20782_6214_1_80 L t x1221 x1222))) (ec20782_6214_1_218 L t p Y ec_h0 s (ec20782_6214_1_212 L t p Y ec_h0 s x211 (ec20782_6214_1_102 L t p Y ec_h0 x2121 (ec20782_6214_1_125 L t p Y ec_h0 x21221 (ec20782_6214_1_91 L t p (ec20782_6214_1_69 L t p x2122211 x2122212) x212222)))) (ec20782_6214_1_217 L t p Y ec_h0 s (ec20782_6214_1_213 L t p Y ec_h0 s x2211 (ec20782_6214_1_135 L t p Y ec_h0 (ec20782_6214_1_125 L t p Y ec_h0 x221211 (ec20782_6214_1_91 L t p (ec20782_6214_1_69 L t p x22121211 x22121212) x2212122)) (ec20782_6214_1_108 L t p Y ec_h0 (ec20782_6214_1_80 L t x2212211 x2212212) (ec20782_6214_1_106 L t p Y ec_h0 x2212221 (ec20782_6214_1_95 L t p (ec20782_6214_1_69 L t p x221222211 x221222212) x22122222))))) (ec20782_6214_1_214 L t p Y ec_h0 s x2221 (ec20782_6214_1_106 L t p Y ec_h0 x22221 (ec20782_6214_1_95 L t p (ec20782_6214_1_69 L t p x2222211 x2222212) x222222)))))))))))) (ec20782_6214_1_128 L t p Y ec_h0 (ec20782_6214_1_188 L t p Y ec_h0 s (ec20782_6214_1_196 L t p Y ec_h0 s (ec20782_6214_1_201 L t p Y ec_h0 s (ec20782_6214_1_220 L t p Y ec_h0 s (ec20782_6214_1_215 L t p Y ec_h0 s (ec20782_6214_1_76 L t x121 (ec20782_6214_1_80 L t x1221 x1222))) (ec20782_6214_1_218 L t p Y ec_h0 s (ec20782_6214_1_212 L t p Y ec_h0 s x211 (ec20782_6214_1_102 L t p Y ec_h0 x2121 (ec20782_6214_1_125 L t p Y ec_h0 x21221 (ec20782_6214_1_91 L t p (ec20782_6214_1_69 L t p x2122211 x2122212) x212222)))) (ec20782_6214_1_217 L t p Y ec_h0 s (ec20782_6214_1_213 L t p Y ec_h0 s x2211 (ec20782_6214_1_135 L t p Y ec_h0 (ec20782_6214_1_125 L t p Y ec_h0 x221211 (ec20782_6214_1_91 L t p (ec20782_6214_1_69 L t p x22121211 x22121212) x2212122)) (ec20782_6214_1_108 L t p Y ec_h0 (ec20782_6214_1_80 L t x2212211 x2212212) (ec20782_6214_1_106 L t p Y ec_h0 x2212221 (ec20782_6214_1_95 L t p (ec20782_6214_1_69 L t p x221222211 x221222212) x22122222))))) (ec20782_6214_1_214 L t p Y ec_h0 s x2221 (ec20782_6214_1_106 L t p Y ec_h0 x22221 (ec20782_6214_1_95 L t p (ec20782_6214_1_69 L t p x2222211 x2222212) x222222)))))))))))))) ↦ @And.left (ec20782_6214_1_941 L t p Y ec_h0 x21221 x2122211 x2122212 x212222 (ec20782_6214_1_929 L t p Y ec_h0 x221211 x22121211 x22121212 x2212122)) (ec20782_6214_1_844 L t p Y ec_h0 (ec20782_6214_1_927 L t p Y ec_h0 x2212221 x221222211 x221222212 x22122222) (ec20782_6214_1_928 L t p Y ec_h0 x22221 x2222211 x2222212 x222222)) (ec20782_6214_1_983 L t p Y ec_h0 s x121 x1221 x1222 x211 x2121 x21221 x2122211 x2122212 x212222 x2211 x221211 x22121211 x22121212 x2212122 x2212211 x2212212 x2212221 x221222211 x221222212 x22122222 x2221 x22221 x2222211 x2222212 x222222 h)

theorem ec20782_6214_1_997 :
    ∀ (L : Nat) (t : OAI.NumberTheory.Transcendence.CurvePeriods.Bridge.Tiles) (p : OAI.NumberTheory.Transcendence.CurvePeriods.Pace L) (Y : Type) (ec_h0 : Fintype Y) (s : Nat) (x121 : OAI.NumberTheory.Transcendence.CurvePeriods.Bridge.Tiles.D t) (x1221 : OAI.NumberTheory.Transcendence.CurvePeriods.Bridge.Tiles.P t) (x1222 : OAI.NumberTheory.Transcendence.CurvePeriods.Bridge.Tiles.Rest t L) (x211 : OAI.NumberTheory.Transcendence.CurvePeriods.Shape.A (ec20782_6214_1_129 L p s)) (x2121 : OAI.NumberTheory.Transcendence.CurvePeriods.Bridge.Tiles.D t) (x21221 : @OAI.NumberTheory.Transcendence.CurvePeriods.Bridge.Env L p Y ec_h0) (x2122211 : OAI.NumberTheory.Transcendence.CurvePeriods.Bridge.Tiles.P t) (x2122212 : @OAI.NumberTheory.Transcendence.CurvePeriods.Bridge.Buffer L p) (x212222 : OAI.NumberTheory.Transcendence.CurvePeriods.Bridge.Tiles.D t) (x2211 : OAI.NumberTheory.Transcendence.CurvePeriods.Shape.B (ec20782_6214_1_129 L p s)) (x221211 : @OAI.NumberTheory.Transcendence.CurvePeriods.Bridge.Env L p Y ec_h0) (x22121211 : OAI.NumberTheory.Transcendence.CurvePeriods.Bridge.Tiles.P t) (x22121212 : @OAI.NumberTheory.Transcendence.CurvePeriods.Bridge.Buffer L p) (x2212122 : OAI.NumberTheory.Transcendence.CurvePeriods.Bridge.Tiles.D t) (x2212211 : OAI.NumberTheory.Transcendence.CurvePeriods.Bridge.Tiles.P t) (x2212212 : OAI.NumberTheory.Transcendence.CurvePeriods.Bridge.Tiles.Rest t L) (x2212221 : @OAI.NumberTheory.Transcendence.CurvePeriods.Bridge.Env L p Y ec_h0) (x221222211 : OAI.NumberTheory.Transcendence.CurvePeriods.Bridge.Tiles.P t) (x221222212 : @OAI.NumberTheory.Transcendence.CurvePeriods.Bridge.Buffer L p) (x22122222 : OAI.NumberTheory.Transcendence.CurvePeriods.Bridge.Tiles.Tracks t L) (x2221 : OAI.NumberTheory.Transcendence.CurvePeriods.Shape.C (ec20782_6214_1_129 L p s)) (x22221 : @OAI.NumberTheory.Transcendence.CurvePeriods.Bridge.Env L p Y ec_h0) (x2222211 : OAI.NumberTheory.Transcendence.CurvePeriods.Bridge.Tiles.P t) (x2222212 : @OAI.NumberTheory.Transcendence.CurvePeriods.Bridge.Buffer L p) (x222222 : OAI.NumberTheory.Transcendence.CurvePeriods.Bridge.Tiles.Tracks t L), And (ec20782_6214_1_17 t (ec20782_6214_1_63 L t (ec20782_6214_1_94 L t (ec20782_6214_1_203 L t p Y ec_h0 s (ec20782_6214_1_220 L t p Y ec_h0 s (ec20782_6214_1_215 L t p Y ec_h0 s (ec20782_6214_1_76 L t x121 (ec20782_6214_1_80 L t x1221 x1222))) (ec20782_6214_1_218 L t p Y ec_h0 s (ec20782_6214_1_212 L t p Y ec_h0 s x211 (ec20782_6214_1_102 L t p Y ec_h0 x2121 (ec20782_6214_1_125 L t p Y ec_h0 x21221 (ec20782_6214_1_91 L t p (ec20782_6214_1_69 L t p x2122211 x2122212) x212222)))) (ec20782_6214_1_217 L t p Y ec_h0 s (ec20782_6214_1_213 L t p Y ec_h0 s x2211 (ec20782_6214_1_135 L t p Y ec_h0 (ec20782_6214_1_125 L t p Y ec_h0 x221211 (ec20782_6214_1_91 L t p (ec20782_6214_1_69 L t p x22121211 x22121212) x2212122)) (ec20782_6214_1_108 L t p Y ec_h0 (ec20782_6214_1_80 L t x2212211 x2212212) (ec20782_6214_1_106 L t p Y ec_h0 x2212221 (ec20782_6214_1_95 L t p (ec20782_6214_1_69 L t p x221222211 x221222212) x22122222))))) (ec20782_6214_1_214 L t p Y ec_h0 s x2221 (ec20782_6214_1_106 L t p Y ec_h0 x22221 (ec20782_6214_1_95 L t p (ec20782_6214_1_69 L t p x2222211 x2222212) x222222))))))))) (ec20782_6214_1_97 L t p Y ec_h0 (ec20782_6214_1_147 L t p Y ec_h0 (ec20782_6214_1_197 L t p Y ec_h0 s (ec20782_6214_1_201 L t p Y ec_h0 s (ec20782_6214_1_220 L t p Y ec_h0 s (ec20782_6214_1_215 L t p Y ec_h0 s (ec20782_6214_1_76 L t x121 (ec20782_6214_1_80 L t x1221 x1222))) (ec20782_6214_1_218 L t p Y ec_h0 s (ec20782_6214_1_212 L t p Y ec_h0 s x211 (ec20782_6214_1_102 L t p Y ec_h0 x2121 (ec20782_6214_1_125 L t p Y ec_h0 x21221 (ec20782_6214_1_91 L t p (ec20782_6214_1_69 L t p x2122211 x2122212) x212222)))) (ec20782_6214_1_217 L t p Y ec_h0 s (ec20782_6214_1_213 L t p Y ec_h0 s x2211 (ec20782_6214_1_135 L t p Y ec_h0 (ec20782_6214_1_125 L t p Y ec_h0 x221211 (ec20782_6214_1_91 L t p (ec20782_6214_1_69 L t p x22121211 x22121212) x2212122)) (ec20782_6214_1_108 L t p Y ec_h0 (ec20782_6214_1_80 L t x2212211 x2212212) (ec20782_6214_1_106 L t p Y ec_h0 x2212221 (ec20782_6214_1_95 L t p (ec20782_6214_1_69 L t p x221222211 x221222212) x22122222))))) (ec20782_6214_1_214 L t p Y ec_h0 s x2221 (ec20782_6214_1_106 L t p Y ec_h0 x22221 (ec20782_6214_1_95 L t p (ec20782_6214_1_69 L t p x2222211 x2222212) x222222))))))))))) (And (ec20782_6214_1_36 L t (ec20782_6214_1_75 L t (ec20782_6214_1_94 L t (ec20782_6214_1_203 L t p Y ec_h0 s (ec20782_6214_1_220 L t p Y ec_h0 s (ec20782_6214_1_215 L t p Y ec_h0 s (ec20782_6214_1_76 L t x121 (ec20782_6214_1_80 L t x1221 x1222))) (ec20782_6214_1_218 L t p Y ec_h0 s (ec20782_6214_1_212 L t p Y ec_h0 s x211 (ec20782_6214_1_102 L t p Y ec_h0 x2121 (ec20782_6214_1_125 L t p Y ec_h0 x21221 (ec20782_6214_1_91 L t p (ec20782_6214_1_69 L t p x2122211 x2122212) x212222)))) (ec20782_6214_1_217 L t p Y ec_h0 s (ec20782_6214_1_213 L t p Y ec_h0 s x2211 (ec20782_6214_1_135 L t p Y ec_h0 (ec20782_6214_1_125 L t p Y ec_h0 x221211 (ec20782_6214_1_91 L t p (ec20782_6214_1_69 L t p x22121211 x22121212) x2212122)) (ec20782_6214_1_108 L t p Y ec_h0 (ec20782_6214_1_80 L t x2212211 x2212212) (ec20782_6214_1_106 L t p Y ec_h0 x2212221 (ec20782_6214_1_95 L t p (ec20782_6214_1_69 L t p x221222211 x221222212) x22122222))))) (ec20782_6214_1_214 L t p Y ec_h0 s x2221 (ec20782_6214_1_106 L t p Y ec_h0 x22221 (ec20782_6214_1_95 L t p (ec20782_6214_1_69 L t p x2222211 x2222212) x222222))))))))) (ec20782_6214_1_109 L t p Y ec_h0 (ec20782_6214_1_131 L t p Y ec_h0 (ec20782_6214_1_164 L t p Y ec_h0 s (ec20782_6214_1_187 L t p Y ec_h0 s (ec20782_6214_1_196 L t p Y ec_h0 s (ec20782_6214_1_201 L t p Y ec_h0 s (ec20782_6214_1_220 L t p Y ec_h0 s (ec20782_6214_1_215 L t p Y ec_h0 s (ec20782_6214_1_76 L t x121 (ec20782_6214_1_80 L t x1221 x1222))) (ec20782_6214_1_218 L t p Y ec_h0 s (ec20782_6214_1_212 L t p Y ec_h0 s x211 (ec20782_6214_1_102 L t p Y ec_h0 x2121 (ec20782_6214_1_125 L t p Y ec_h0 x21221 (ec20782_6214_1_91 L t p (ec20782_6214_1_69 L t p x2122211 x2122212) x212222)))) (ec20782_6214_1_217 L t p Y ec_h0 s (ec20782_6214_1_213 L t p Y ec_h0 s x2211 (ec20782_6214_1_135 L t p Y ec_h0 (ec20782_6214_1_125 L t p Y ec_h0 x221211 (ec20782_6214_1_91 L t p (ec20782_6214_1_69 L t p x22121211 x22121212) x2212122)) (ec20782_6214_1_108 L t p Y ec_h0 (ec20782_6214_1_80 L t x2212211 x2212212) (ec20782_6214_1_106 L t p Y ec_h0 x2212221 (ec20782_6214_1_95 L t p (ec20782_6214_1_69 L t p x221222211 x221222212) x22122222))))) (ec20782_6214_1_214 L t p Y ec_h0 s x2221 (ec20782_6214_1_106 L t p Y ec_h0 x22221 (ec20782_6214_1_95 L t p (ec20782_6214_1_69 L t p x2222211 x2222212) x222222))))))))))))) (And (ec20782_6214_1_87 L t p Y ec_h0 (ec20782_6214_1_100 L t p Y ec_h0 (ec20782_6214_1_147 L t p Y ec_h0 (ec20782_6214_1_197 L t p Y ec_h0 s (ec20782_6214_1_201 L t p Y ec_h0 s (ec20782_6214_1_220 L t p Y ec_h0 s (ec20782_6214_1_215 L t p Y ec_h0 s (ec20782_6214_1_76 L t x121 (ec20782_6214_1_80 L t x1221 x1222))) (ec20782_6214_1_218 L t p Y ec_h0 s (ec20782_6214_1_212 L t p Y ec_h0 s x211 (ec20782_6214_1_102 L t p Y ec_h0 x2121 (ec20782_6214_1_125 L t p Y ec_h0 x21221 (ec20782_6214_1_91 L t p (ec20782_6214_1_69 L t p x2122211 x2122212) x212222)))) (ec20782_6214_1_217 L t p Y ec_h0 s (ec20782_6214_1_213 L t p Y ec_h0 s x2211 (ec20782_6214_1_135 L t p Y ec_h0 (ec20782_6214_1_125 L t p Y ec_h0 x221211 (ec20782_6214_1_91 L t p (ec20782_6214_1_69 L t p x22121211 x22121212) x2212122)) (ec20782_6214_1_108 L t p Y ec_h0 (ec20782_6214_1_80 L t x2212211 x2212212) (ec20782_6214_1_106 L t p Y ec_h0 x2212221 (ec20782_6214_1_95 L t p (ec20782_6214_1_69 L t p x221222211 x221222212) x22122222))))) (ec20782_6214_1_214 L t p Y ec_h0 s x2221 (ec20782_6214_1_106 L t p Y ec_h0 x22221 (ec20782_6214_1_95 L t p (ec20782_6214_1_69 L t p x2222211 x2222212) x222222)))))))))) (ec20782_6214_1_133 L t p Y ec_h0 (ec20782_6214_1_164 L t p Y ec_h0 s (ec20782_6214_1_187 L t p Y ec_h0 s (ec20782_6214_1_196 L t p Y ec_h0 s (ec20782_6214_1_201 L t p Y ec_h0 s (ec20782_6214_1_220 L t p Y ec_h0 s (ec20782_6214_1_215 L t p Y ec_h0 s (ec20782_6214_1_76 L t x121 (ec20782_6214_1_80 L t x1221 x1222))) (ec20782_6214_1_218 L t p Y ec_h0 s (ec20782_6214_1_212 L t p Y ec_h0 s x211 (ec20782_6214_1_102 L t p Y ec_h0 x2121 (ec20782_6214_1_125 L t p Y ec_h0 x21221 (ec20782_6214_1_91 L t p (ec20782_6214_1_69 L t p x2122211 x2122212) x212222)))) (ec20782_6214_1_217 L t p Y ec_h0 s (ec20782_6214_1_213 L t p Y ec_h0 s x2211 (ec20782_6214_1_135 L t p Y ec_h0 (ec20782_6214_1_125 L t p Y ec_h0 x221211 (ec20782_6214_1_91 L t p (ec20782_6214_1_69 L t p x22121211 x22121212) x2212122)) (ec20782_6214_1_108 L t p Y ec_h0 (ec20782_6214_1_80 L t x2212211 x2212212) (ec20782_6214_1_106 L t p Y ec_h0 x2212221 (ec20782_6214_1_95 L t p (ec20782_6214_1_69 L t p x221222211 x221222212) x22122222))))) (ec20782_6214_1_214 L t p Y ec_h0 s x2221 (ec20782_6214_1_106 L t p Y ec_h0 x22221 (ec20782_6214_1_95 L t p (ec20782_6214_1_69 L t p x2222211 x2222212) x222222)))))))))))) (ec20782_6214_1_92 L t p Y ec_h0 (ec20782_6214_1_117 L t p Y ec_h0 (ec20782_6214_1_131 L t p Y ec_h0 (ec20782_6214_1_164 L t p Y ec_h0 s (ec20782_6214_1_187 L t p Y ec_h0 s (ec20782_6214_1_196 L t p Y ec_h0 s (ec20782_6214_1_201 L t p Y ec_h0 s (ec20782_6214_1_220 L t p Y ec_h0 s (ec20782_6214_1_215 L t p Y ec_h0 s (ec20782_6214_1_76 L t x121 (ec20782_6214_1_80 L t x1221 x1222))) (ec20782_6214_1_218 L t p Y ec_h0 s (ec20782_6214_1_212 L t p Y ec_h0 s x211 (ec20782_6214_1_102 L t p Y ec_h0 x2121 (ec20782_6214_1_125 L t p Y ec_h0 x21221 (ec20782_6214_1_91 L t p (ec20782_6214_1_69 L t p x2122211 x2122212) x212222)))) (ec20782_6214_1_217 L t p Y ec_h0 s (ec20782_6214_1_213 L t p Y ec_h0 s x2211 (ec20782_6214_1_135 L t p Y ec_h0 (ec20782_6214_1_125 L t p Y ec_h0 x221211 (ec20782_6214_1_91 L t p (ec20782_6214_1_69 L t p x22121211 x22121212) x2212122)) (ec20782_6214_1_108 L t p Y ec_h0 (ec20782_6214_1_80 L t x2212211 x2212212) (ec20782_6214_1_106 L t p Y ec_h0 x2212221 (ec20782_6214_1_95 L t p (ec20782_6214_1_69 L t p x221222211 x221222212) x22122222))))) (ec20782_6214_1_214 L t p Y ec_h0 s x2221 (ec20782_6214_1_106 L t p Y ec_h0 x22221 (ec20782_6214_1_95 L t p (ec20782_6214_1_69 L t p x2222211 x2222212) x222222)))))))))))) (ec20782_6214_1_128 L t p Y ec_h0 (ec20782_6214_1_188 L t p Y ec_h0 s (ec20782_6214_1_196 L t p Y ec_h0 s (ec20782_6214_1_201 L t p Y ec_h0 s (ec20782_6214_1_220 L t p Y ec_h0 s (ec20782_6214_1_215 L t p Y ec_h0 s (ec20782_6214_1_76 L t x121 (ec20782_6214_1_80 L t x1221 x1222))) (ec20782_6214_1_218 L t p Y ec_h0 s (ec20782_6214_1_212 L t p Y ec_h0 s x211 (ec20782_6214_1_102 L t p Y ec_h0 x2121 (ec20782_6214_1_125 L t p Y ec_h0 x21221 (ec20782_6214_1_91 L t p (ec20782_6214_1_69 L t p x2122211 x2122212) x212222)))) (ec20782_6214_1_217 L t p Y ec_h0 s (ec20782_6214_1_213 L t p Y ec_h0 s x2211 (ec20782_6214_1_135 L t p Y ec_h0 (ec20782_6214_1_125 L t p Y ec_h0 x221211 (ec20782_6214_1_91 L t p (ec20782_6214_1_69 L t p x22121211 x22121212) x2212122)) (ec20782_6214_1_108 L t p Y ec_h0 (ec20782_6214_1_80 L t x2212211 x2212212) (ec20782_6214_1_106 L t p Y ec_h0 x2212221 (ec20782_6214_1_95 L t p (ec20782_6214_1_69 L t p x221222211 x221222212) x22122222))))) (ec20782_6214_1_214 L t p Y ec_h0 s x2221 (ec20782_6214_1_106 L t p Y ec_h0 x22221 (ec20782_6214_1_95 L t p (ec20782_6214_1_69 L t p x2222211 x2222212) x222222))))))))))))) → @Eq (@OAI.NumberTheory.Transcendence.CurvePeriods.Bridge.Tiles.Deck L t p) (@Prod.snd (@OAI.NumberTheory.Transcendence.CurvePeriods.Bridge.Env L p Y ec_h0) (@OAI.NumberTheory.Transcendence.CurvePeriods.Bridge.Tiles.Deck L t p) (ec20782_6214_1_927 L t p Y ec_h0 x2212221 x221222211 x221222212 x22122222)) (@Prod.snd (@OAI.NumberTheory.Transcendence.CurvePeriods.Bridge.Env L p Y ec_h0) (@OAI.NumberTheory.Transcendence.CurvePeriods.Bridge.Tiles.Deck L t p) (ec20782_6214_1_928 L t p Y ec_h0 x22221 x2222211 x2222212 x222222)) :=
  fun (L : Nat) (t : OAI.NumberTheory.Transcendence.CurvePeriods.Bridge.Tiles) (p : OAI.NumberTheory.Transcendence.CurvePeriods.Pace L) (Y : Type) (ec_h0 : Fintype Y) (s : Nat) (x121 : OAI.NumberTheory.Transcendence.CurvePeriods.Bridge.Tiles.D t) (x1221 : OAI.NumberTheory.Transcendence.CurvePeriods.Bridge.Tiles.P t) (x1222 : OAI.NumberTheory.Transcendence.CurvePeriods.Bridge.Tiles.Rest t L) (x211 : OAI.NumberTheory.Transcendence.CurvePeriods.Shape.A (ec20782_6214_1_129 L p s)) (x2121 : OAI.NumberTheory.Transcendence.CurvePeriods.Bridge.Tiles.D t) (x21221 : @OAI.NumberTheory.Transcendence.CurvePeriods.Bridge.Env L p Y ec_h0) (x2122211 : OAI.NumberTheory.Transcendence.CurvePeriods.Bridge.Tiles.P t) (x2122212 : @OAI.NumberTheory.Transcendence.CurvePeriods.Bridge.Buffer L p) (x212222 : OAI.NumberTheory.Transcendence.CurvePeriods.Bridge.Tiles.D t) (x2211 : OAI.NumberTheory.Transcendence.CurvePeriods.Shape.B (ec20782_6214_1_129 L p s)) (x221211 : @OAI.NumberTheory.Transcendence.CurvePeriods.Bridge.Env L p Y ec_h0) (x22121211 : OAI.NumberTheory.Transcendence.CurvePeriods.Bridge.Tiles.P t) (x22121212 : @OAI.NumberTheory.Transcendence.CurvePeriods.Bridge.Buffer L p) (x2212122 : OAI.NumberTheory.Transcendence.CurvePeriods.Bridge.Tiles.D t) (x2212211 : OAI.NumberTheory.Transcendence.CurvePeriods.Bridge.Tiles.P t) (x2212212 : OAI.NumberTheory.Transcendence.CurvePeriods.Bridge.Tiles.Rest t L) (x2212221 : @OAI.NumberTheory.Transcendence.CurvePeriods.Bridge.Env L p Y ec_h0) (x221222211 : OAI.NumberTheory.Transcendence.CurvePeriods.Bridge.Tiles.P t) (x221222212 : @OAI.NumberTheory.Transcendence.CurvePeriods.Bridge.Buffer L p) (x22122222 : OAI.NumberTheory.Transcendence.CurvePeriods.Bridge.Tiles.Tracks t L) (x2221 : OAI.NumberTheory.Transcendence.CurvePeriods.Shape.C (ec20782_6214_1_129 L p s)) (x22221 : @OAI.NumberTheory.Transcendence.CurvePeriods.Bridge.Env L p Y ec_h0) (x2222211 : OAI.NumberTheory.Transcendence.CurvePeriods.Bridge.Tiles.P t) (x2222212 : @OAI.NumberTheory.Transcendence.CurvePeriods.Bridge.Buffer L p) (x222222 : OAI.NumberTheory.Transcendence.CurvePeriods.Bridge.Tiles.Tracks t L) (h : And (ec20782_6214_1_17 t (ec20782_6214_1_63 L t (ec20782_6214_1_94 L t (ec20782_6214_1_203 L t p Y ec_h0 s (ec20782_6214_1_220 L t p Y ec_h0 s (ec20782_6214_1_215 L t p Y ec_h0 s (ec20782_6214_1_76 L t x121 (ec20782_6214_1_80 L t x1221 x1222))) (ec20782_6214_1_218 L t p Y ec_h0 s (ec20782_6214_1_212 L t p Y ec_h0 s x211 (ec20782_6214_1_102 L t p Y ec_h0 x2121 (ec20782_6214_1_125 L t p Y ec_h0 x21221 (ec20782_6214_1_91 L t p (ec20782_6214_1_69 L t p x2122211 x2122212) x212222)))) (ec20782_6214_1_217 L t p Y ec_h0 s (ec20782_6214_1_213 L t p Y ec_h0 s x2211 (ec20782_6214_1_135 L t p Y ec_h0 (ec20782_6214_1_125 L t p Y ec_h0 x221211 (ec20782_6214_1_91 L t p (ec20782_6214_1_69 L t p x22121211 x22121212) x2212122)) (ec20782_6214_1_108 L t p Y ec_h0 (ec20782_6214_1_80 L t x2212211 x2212212) (ec20782_6214_1_106 L t p Y ec_h0 x2212221 (ec20782_6214_1_95 L t p (ec20782_6214_1_69 L t p x221222211 x221222212) x22122222))))) (ec20782_6214_1_214 L t p Y ec_h0 s x2221 (ec20782_6214_1_106 L t p Y ec_h0 x22221 (ec20782_6214_1_95 L t p (ec20782_6214_1_69 L t p x2222211 x2222212) x222222))))))))) (ec20782_6214_1_97 L t p Y ec_h0 (ec20782_6214_1_147 L t p Y ec_h0 (ec20782_6214_1_197 L t p Y ec_h0 s (ec20782_6214_1_201 L t p Y ec_h0 s (ec20782_6214_1_220 L t p Y ec_h0 s (ec20782_6214_1_215 L t p Y ec_h0 s (ec20782_6214_1_76 L t x121 (ec20782_6214_1_80 L t x1221 x1222))) (ec20782_6214_1_218 L t p Y ec_h0 s (ec20782_6214_1_212 L t p Y ec_h0 s x211 (ec20782_6214_1_102 L t p Y ec_h0 x2121 (ec20782_6214_1_125 L t p Y ec_h0 x21221 (ec20782_6214_1_91 L t p (ec20782_6214_1_69 L t p x2122211 x2122212) x212222)))) (ec20782_6214_1_217 L t p Y ec_h0 s (ec20782_6214_1_213 L t p Y ec_h0 s x2211 (ec20782_6214_1_135 L t p Y ec_h0 (ec20782_6214_1_125 L t p Y ec_h0 x221211 (ec20782_6214_1_91 L t p (ec20782_6214_1_69 L t p x22121211 x22121212) x2212122)) (ec20782_6214_1_108 L t p Y ec_h0 (ec20782_6214_1_80 L t x2212211 x2212212) (ec20782_6214_1_106 L t p Y ec_h0 x2212221 (ec20782_6214_1_95 L t p (ec20782_6214_1_69 L t p x221222211 x221222212) x22122222))))) (ec20782_6214_1_214 L t p Y ec_h0 s x2221 (ec20782_6214_1_106 L t p Y ec_h0 x22221 (ec20782_6214_1_95 L t p (ec20782_6214_1_69 L t p x2222211 x2222212) x222222))))))))))) (And (ec20782_6214_1_36 L t (ec20782_6214_1_75 L t (ec20782_6214_1_94 L t (ec20782_6214_1_203 L t p Y ec_h0 s (ec20782_6214_1_220 L t p Y ec_h0 s (ec20782_6214_1_215 L t p Y ec_h0 s (ec20782_6214_1_76 L t x121 (ec20782_6214_1_80 L t x1221 x1222))) (ec20782_6214_1_218 L t p Y ec_h0 s (ec20782_6214_1_212 L t p Y ec_h0 s x211 (ec20782_6214_1_102 L t p Y ec_h0 x2121 (ec20782_6214_1_125 L t p Y ec_h0 x21221 (ec20782_6214_1_91 L t p (ec20782_6214_1_69 L t p x2122211 x2122212) x212222)))) (ec20782_6214_1_217 L t p Y ec_h0 s (ec20782_6214_1_213 L t p Y ec_h0 s x2211 (ec20782_6214_1_135 L t p Y ec_h0 (ec20782_6214_1_125 L t p Y ec_h0 x221211 (ec20782_6214_1_91 L t p (ec20782_6214_1_69 L t p x22121211 x22121212) x2212122)) (ec20782_6214_1_108 L t p Y ec_h0 (ec20782_6214_1_80 L t x2212211 x2212212) (ec20782_6214_1_106 L t p Y ec_h0 x2212221 (ec20782_6214_1_95 L t p (ec20782_6214_1_69 L t p x221222211 x221222212) x22122222))))) (ec20782_6214_1_214 L t p Y ec_h0 s x2221 (ec20782_6214_1_106 L t p Y ec_h0 x22221 (ec20782_6214_1_95 L t p (ec20782_6214_1_69 L t p x2222211 x2222212) x222222))))))))) (ec20782_6214_1_109 L t p Y ec_h0 (ec20782_6214_1_131 L t p Y ec_h0 (ec20782_6214_1_164 L t p Y ec_h0 s (ec20782_6214_1_187 L t p Y ec_h0 s (ec20782_6214_1_196 L t p Y ec_h0 s (ec20782_6214_1_201 L t p Y ec_h0 s (ec20782_6214_1_220 L t p Y ec_h0 s (ec20782_6214_1_215 L t p Y ec_h0 s (ec20782_6214_1_76 L t x121 (ec20782_6214_1_80 L t x1221 x1222))) (ec20782_6214_1_218 L t p Y ec_h0 s (ec20782_6214_1_212 L t p Y ec_h0 s x211 (ec20782_6214_1_102 L t p Y ec_h0 x2121 (ec20782_6214_1_125 L t p Y ec_h0 x21221 (ec20782_6214_1_91 L t p (ec20782_6214_1_69 L t p x2122211 x2122212) x212222)))) (ec20782_6214_1_217 L t p Y ec_h0 s (ec20782_6214_1_213 L t p Y ec_h0 s x2211 (ec20782_6214_1_135 L t p Y ec_h0 (ec20782_6214_1_125 L t p Y ec_h0 x221211 (ec20782_6214_1_91 L t p (ec20782_6214_1_69 L t p x22121211 x22121212) x2212122)) (ec20782_6214_1_108 L t p Y ec_h0 (ec20782_6214_1_80 L t x2212211 x2212212) (ec20782_6214_1_106 L t p Y ec_h0 x2212221 (ec20782_6214_1_95 L t p (ec20782_6214_1_69 L t p x221222211 x221222212) x22122222))))) (ec20782_6214_1_214 L t p Y ec_h0 s x2221 (ec20782_6214_1_106 L t p Y ec_h0 x22221 (ec20782_6214_1_95 L t p (ec20782_6214_1_69 L t p x2222211 x2222212) x222222))))))))))))) (And (ec20782_6214_1_87 L t p Y ec_h0 (ec20782_6214_1_100 L t p Y ec_h0 (ec20782_6214_1_147 L t p Y ec_h0 (ec20782_6214_1_197 L t p Y ec_h0 s (ec20782_6214_1_201 L t p Y ec_h0 s (ec20782_6214_1_220 L t p Y ec_h0 s (ec20782_6214_1_215 L t p Y ec_h0 s (ec20782_6214_1_76 L t x121 (ec20782_6214_1_80 L t x1221 x1222))) (ec20782_6214_1_218 L t p Y ec_h0 s (ec20782_6214_1_212 L t p Y ec_h0 s x211 (ec20782_6214_1_102 L t p Y ec_h0 x2121 (ec20782_6214_1_125 L t p Y ec_h0 x21221 (ec20782_6214_1_91 L t p (ec20782_6214_1_69 L t p x2122211 x2122212) x212222)))) (ec20782_6214_1_217 L t p Y ec_h0 s (ec20782_6214_1_213 L t p Y ec_h0 s x2211 (ec20782_6214_1_135 L t p Y ec_h0 (ec20782_6214_1_125 L t p Y ec_h0 x221211 (ec20782_6214_1_91 L t p (ec20782_6214_1_69 L t p x22121211 x22121212) x2212122)) (ec20782_6214_1_108 L t p Y ec_h0 (ec20782_6214_1_80 L t x2212211 x2212212) (ec20782_6214_1_106 L t p Y ec_h0 x2212221 (ec20782_6214_1_95 L t p (ec20782_6214_1_69 L t p x221222211 x221222212) x22122222))))) (ec20782_6214_1_214 L t p Y ec_h0 s x2221 (ec20782_6214_1_106 L t p Y ec_h0 x22221 (ec20782_6214_1_95 L t p (ec20782_6214_1_69 L t p x2222211 x2222212) x222222)))))))))) (ec20782_6214_1_133 L t p Y ec_h0 (ec20782_6214_1_164 L t p Y ec_h0 s (ec20782_6214_1_187 L t p Y ec_h0 s (ec20782_6214_1_196 L t p Y ec_h0 s (ec20782_6214_1_201 L t p Y ec_h0 s (ec20782_6214_1_220 L t p Y ec_h0 s (ec20782_6214_1_215 L t p Y ec_h0 s (ec20782_6214_1_76 L t x121 (ec20782_6214_1_80 L t x1221 x1222))) (ec20782_6214_1_218 L t p Y ec_h0 s (ec20782_6214_1_212 L t p Y ec_h0 s x211 (ec20782_6214_1_102 L t p Y ec_h0 x2121 (ec20782_6214_1_125 L t p Y ec_h0 x21221 (ec20782_6214_1_91 L t p (ec20782_6214_1_69 L t p x2122211 x2122212) x212222)))) (ec20782_6214_1_217 L t p Y ec_h0 s (ec20782_6214_1_213 L t p Y ec_h0 s x2211 (ec20782_6214_1_135 L t p Y ec_h0 (ec20782_6214_1_125 L t p Y ec_h0 x221211 (ec20782_6214_1_91 L t p (ec20782_6214_1_69 L t p x22121211 x22121212) x2212122)) (ec20782_6214_1_108 L t p Y ec_h0 (ec20782_6214_1_80 L t x2212211 x2212212) (ec20782_6214_1_106 L t p Y ec_h0 x2212221 (ec20782_6214_1_95 L t p (ec20782_6214_1_69 L t p x221222211 x221222212) x22122222))))) (ec20782_6214_1_214 L t p Y ec_h0 s x2221 (ec20782_6214_1_106 L t p Y ec_h0 x22221 (ec20782_6214_1_95 L t p (ec20782_6214_1_69 L t p x2222211 x2222212) x222222)))))))))))) (ec20782_6214_1_92 L t p Y ec_h0 (ec20782_6214_1_117 L t p Y ec_h0 (ec20782_6214_1_131 L t p Y ec_h0 (ec20782_6214_1_164 L t p Y ec_h0 s (ec20782_6214_1_187 L t p Y ec_h0 s (ec20782_6214_1_196 L t p Y ec_h0 s (ec20782_6214_1_201 L t p Y ec_h0 s (ec20782_6214_1_220 L t p Y ec_h0 s (ec20782_6214_1_215 L t p Y ec_h0 s (ec20782_6214_1_76 L t x121 (ec20782_6214_1_80 L t x1221 x1222))) (ec20782_6214_1_218 L t p Y ec_h0 s (ec20782_6214_1_212 L t p Y ec_h0 s x211 (ec20782_6214_1_102 L t p Y ec_h0 x2121 (ec20782_6214_1_125 L t p Y ec_h0 x21221 (ec20782_6214_1_91 L t p (ec20782_6214_1_69 L t p x2122211 x2122212) x212222)))) (ec20782_6214_1_217 L t p Y ec_h0 s (ec20782_6214_1_213 L t p Y ec_h0 s x2211 (ec20782_6214_1_135 L t p Y ec_h0 (ec20782_6214_1_125 L t p Y ec_h0 x221211 (ec20782_6214_1_91 L t p (ec20782_6214_1_69 L t p x22121211 x22121212) x2212122)) (ec20782_6214_1_108 L t p Y ec_h0 (ec20782_6214_1_80 L t x2212211 x2212212) (ec20782_6214_1_106 L t p Y ec_h0 x2212221 (ec20782_6214_1_95 L t p (ec20782_6214_1_69 L t p x221222211 x221222212) x22122222))))) (ec20782_6214_1_214 L t p Y ec_h0 s x2221 (ec20782_6214_1_106 L t p Y ec_h0 x22221 (ec20782_6214_1_95 L t p (ec20782_6214_1_69 L t p x2222211 x2222212) x222222)))))))))))) (ec20782_6214_1_128 L t p Y ec_h0 (ec20782_6214_1_188 L t p Y ec_h0 s (ec20782_6214_1_196 L t p Y ec_h0 s (ec20782_6214_1_201 L t p Y ec_h0 s (ec20782_6214_1_220 L t p Y ec_h0 s (ec20782_6214_1_215 L t p Y ec_h0 s (ec20782_6214_1_76 L t x121 (ec20782_6214_1_80 L t x1221 x1222))) (ec20782_6214_1_218 L t p Y ec_h0 s (ec20782_6214_1_212 L t p Y ec_h0 s x211 (ec20782_6214_1_102 L t p Y ec_h0 x2121 (ec20782_6214_1_125 L t p Y ec_h0 x21221 (ec20782_6214_1_91 L t p (ec20782_6214_1_69 L t p x2122211 x2122212) x212222)))) (ec20782_6214_1_217 L t p Y ec_h0 s (ec20782_6214_1_213 L t p Y ec_h0 s x2211 (ec20782_6214_1_135 L t p Y ec_h0 (ec20782_6214_1_125 L t p Y ec_h0 x221211 (ec20782_6214_1_91 L t p (ec20782_6214_1_69 L t p x22121211 x22121212) x2212122)) (ec20782_6214_1_108 L t p Y ec_h0 (ec20782_6214_1_80 L t x2212211 x2212212) (ec20782_6214_1_106 L t p Y ec_h0 x2212221 (ec20782_6214_1_95 L t p (ec20782_6214_1_69 L t p x221222211 x221222212) x22122222))))) (ec20782_6214_1_214 L t p Y ec_h0 s x2221 (ec20782_6214_1_106 L t p Y ec_h0 x22221 (ec20782_6214_1_95 L t p (ec20782_6214_1_69 L t p x2222211 x2222212) x222222)))))))))))))) ↦ ec20782_6214_1_831 L p Y ec_h0 (@OAI.NumberTheory.Transcendence.CurvePeriods.Bridge.Tiles.Deck L t p) (ec20782_6214_1_927 L t p Y ec_h0 x2212221 x221222211 x221222212 x22122222) (ec20782_6214_1_928 L t p Y ec_h0 x22221 x2222211 x2222212 x222222) (ec20782_6214_1_995 L t p Y ec_h0 s x121 x1221 x1222 x211 x2121 x21221 x2122211 x2122212 x212222 x2211 x221211 x22121211 x22121212 x2212122 x2212211 x2212212 x2212221 x221222211 x221222212 x22122222 x2221 x22221 x2222211 x2222212 x222222 h)

theorem ec20782_6214_1_998 :
    ∀ (L : Nat) (t : OAI.NumberTheory.Transcendence.CurvePeriods.Bridge.Tiles) (p : OAI.NumberTheory.Transcendence.CurvePeriods.Pace L) (Y : Type) (ec_h0 : Fintype Y) (s : Nat) (x121 : OAI.NumberTheory.Transcendence.CurvePeriods.Bridge.Tiles.D t) (x1221 : OAI.NumberTheory.Transcendence.CurvePeriods.Bridge.Tiles.P t) (x1222 : OAI.NumberTheory.Transcendence.CurvePeriods.Bridge.Tiles.Rest t L) (x211 : OAI.NumberTheory.Transcendence.CurvePeriods.Shape.A (ec20782_6214_1_129 L p s)) (x2121 : OAI.NumberTheory.Transcendence.CurvePeriods.Bridge.Tiles.D t) (x21221 : @OAI.NumberTheory.Transcendence.CurvePeriods.Bridge.Env L p Y ec_h0) (x2122211 : OAI.NumberTheory.Transcendence.CurvePeriods.Bridge.Tiles.P t) (x2122212 : @OAI.NumberTheory.Transcendence.CurvePeriods.Bridge.Buffer L p) (x212222 : OAI.NumberTheory.Transcendence.CurvePeriods.Bridge.Tiles.D t) (x2211 : OAI.NumberTheory.Transcendence.CurvePeriods.Shape.B (ec20782_6214_1_129 L p s)) (x221211 : @OAI.NumberTheory.Transcendence.CurvePeriods.Bridge.Env L p Y ec_h0) (x22121211 : OAI.NumberTheory.Transcendence.CurvePeriods.Bridge.Tiles.P t) (x22121212 : @OAI.NumberTheory.Transcendence.CurvePeriods.Bridge.Buffer L p) (x2212122 : OAI.NumberTheory.Transcendence.CurvePeriods.Bridge.Tiles.D t) (x2212211 : OAI.NumberTheory.Transcendence.CurvePeriods.Bridge.Tiles.P t) (x2212212 : OAI.NumberTheory.Transcendence.CurvePeriods.Bridge.Tiles.Rest t L) (x2212221 : @OAI.NumberTheory.Transcendence.CurvePeriods.Bridge.Env L p Y ec_h0) (x221222211 : OAI.NumberTheory.Transcendence.CurvePeriods.Bridge.Tiles.P t) (x221222212 : @OAI.NumberTheory.Transcendence.CurvePeriods.Bridge.Buffer L p) (x22122222 : OAI.NumberTheory.Transcendence.CurvePeriods.Bridge.Tiles.Tracks t L) (x2221 : OAI.NumberTheory.Transcendence.CurvePeriods.Shape.C (ec20782_6214_1_129 L p s)) (x22221 : @OAI.NumberTheory.Transcendence.CurvePeriods.Bridge.Env L p Y ec_h0) (x2222211 : OAI.NumberTheory.Transcendence.CurvePeriods.Bridge.Tiles.P t) (x2222212 : @OAI.NumberTheory.Transcendence.CurvePeriods.Bridge.Buffer L p) (x222222 : OAI.NumberTheory.Transcendence.CurvePeriods.Bridge.Tiles.Tracks t L), And (ec20782_6214_1_17 t (ec20782_6214_1_63 L t (ec20782_6214_1_94 L t (ec20782_6214_1_203 L t p Y ec_h0 s (ec20782_6214_1_220 L t p Y ec_h0 s (ec20782_6214_1_215 L t p Y ec_h0 s (ec20782_6214_1_76 L t x121 (ec20782_6214_1_80 L t x1221 x1222))) (ec20782_6214_1_218 L t p Y ec_h0 s (ec20782_6214_1_212 L t p Y ec_h0 s x211 (ec20782_6214_1_102 L t p Y ec_h0 x2121 (ec20782_6214_1_125 L t p Y ec_h0 x21221 (ec20782_6214_1_91 L t p (ec20782_6214_1_69 L t p x2122211 x2122212) x212222)))) (ec20782_6214_1_217 L t p Y ec_h0 s (ec20782_6214_1_213 L t p Y ec_h0 s x2211 (ec20782_6214_1_135 L t p Y ec_h0 (ec20782_6214_1_125 L t p Y ec_h0 x221211 (ec20782_6214_1_91 L t p (ec20782_6214_1_69 L t p x22121211 x22121212) x2212122)) (ec20782_6214_1_108 L t p Y ec_h0 (ec20782_6214_1_80 L t x2212211 x2212212) (ec20782_6214_1_106 L t p Y ec_h0 x2212221 (ec20782_6214_1_95 L t p (ec20782_6214_1_69 L t p x221222211 x221222212) x22122222))))) (ec20782_6214_1_214 L t p Y ec_h0 s x2221 (ec20782_6214_1_106 L t p Y ec_h0 x22221 (ec20782_6214_1_95 L t p (ec20782_6214_1_69 L t p x2222211 x2222212) x222222))))))))) (ec20782_6214_1_97 L t p Y ec_h0 (ec20782_6214_1_147 L t p Y ec_h0 (ec20782_6214_1_197 L t p Y ec_h0 s (ec20782_6214_1_201 L t p Y ec_h0 s (ec20782_6214_1_220 L t p Y ec_h0 s (ec20782_6214_1_215 L t p Y ec_h0 s (ec20782_6214_1_76 L t x121 (ec20782_6214_1_80 L t x1221 x1222))) (ec20782_6214_1_218 L t p Y ec_h0 s (ec20782_6214_1_212 L t p Y ec_h0 s x211 (ec20782_6214_1_102 L t p Y ec_h0 x2121 (ec20782_6214_1_125 L t p Y ec_h0 x21221 (ec20782_6214_1_91 L t p (ec20782_6214_1_69 L t p x2122211 x2122212) x212222)))) (ec20782_6214_1_217 L t p Y ec_h0 s (ec20782_6214_1_213 L t p Y ec_h0 s x2211 (ec20782_6214_1_135 L t p Y ec_h0 (ec20782_6214_1_125 L t p Y ec_h0 x221211 (ec20782_6214_1_91 L t p (ec20782_6214_1_69 L t p x22121211 x22121212) x2212122)) (ec20782_6214_1_108 L t p Y ec_h0 (ec20782_6214_1_80 L t x2212211 x2212212) (ec20782_6214_1_106 L t p Y ec_h0 x2212221 (ec20782_6214_1_95 L t p (ec20782_6214_1_69 L t p x221222211 x221222212) x22122222))))) (ec20782_6214_1_214 L t p Y ec_h0 s x2221 (ec20782_6214_1_106 L t p Y ec_h0 x22221 (ec20782_6214_1_95 L t p (ec20782_6214_1_69 L t p x2222211 x2222212) x222222))))))))))) (And (ec20782_6214_1_36 L t (ec20782_6214_1_75 L t (ec20782_6214_1_94 L t (ec20782_6214_1_203 L t p Y ec_h0 s (ec20782_6214_1_220 L t p Y ec_h0 s (ec20782_6214_1_215 L t p Y ec_h0 s (ec20782_6214_1_76 L t x121 (ec20782_6214_1_80 L t x1221 x1222))) (ec20782_6214_1_218 L t p Y ec_h0 s (ec20782_6214_1_212 L t p Y ec_h0 s x211 (ec20782_6214_1_102 L t p Y ec_h0 x2121 (ec20782_6214_1_125 L t p Y ec_h0 x21221 (ec20782_6214_1_91 L t p (ec20782_6214_1_69 L t p x2122211 x2122212) x212222)))) (ec20782_6214_1_217 L t p Y ec_h0 s (ec20782_6214_1_213 L t p Y ec_h0 s x2211 (ec20782_6214_1_135 L t p Y ec_h0 (ec20782_6214_1_125 L t p Y ec_h0 x221211 (ec20782_6214_1_91 L t p (ec20782_6214_1_69 L t p x22121211 x22121212) x2212122)) (ec20782_6214_1_108 L t p Y ec_h0 (ec20782_6214_1_80 L t x2212211 x2212212) (ec20782_6214_1_106 L t p Y ec_h0 x2212221 (ec20782_6214_1_95 L t p (ec20782_6214_1_69 L t p x221222211 x221222212) x22122222))))) (ec20782_6214_1_214 L t p Y ec_h0 s x2221 (ec20782_6214_1_106 L t p Y ec_h0 x22221 (ec20782_6214_1_95 L t p (ec20782_6214_1_69 L t p x2222211 x2222212) x222222))))))))) (ec20782_6214_1_109 L t p Y ec_h0 (ec20782_6214_1_131 L t p Y ec_h0 (ec20782_6214_1_164 L t p Y ec_h0 s (ec20782_6214_1_187 L t p Y ec_h0 s (ec20782_6214_1_196 L t p Y ec_h0 s (ec20782_6214_1_201 L t p Y ec_h0 s (ec20782_6214_1_220 L t p Y ec_h0 s (ec20782_6214_1_215 L t p Y ec_h0 s (ec20782_6214_1_76 L t x121 (ec20782_6214_1_80 L t x1221 x1222))) (ec20782_6214_1_218 L t p Y ec_h0 s (ec20782_6214_1_212 L t p Y ec_h0 s x211 (ec20782_6214_1_102 L t p Y ec_h0 x2121 (ec20782_6214_1_125 L t p Y ec_h0 x21221 (ec20782_6214_1_91 L t p (ec20782_6214_1_69 L t p x2122211 x2122212) x212222)))) (ec20782_6214_1_217 L t p Y ec_h0 s (ec20782_6214_1_213 L t p Y ec_h0 s x2211 (ec20782_6214_1_135 L t p Y ec_h0 (ec20782_6214_1_125 L t p Y ec_h0 x221211 (ec20782_6214_1_91 L t p (ec20782_6214_1_69 L t p x22121211 x22121212) x2212122)) (ec20782_6214_1_108 L t p Y ec_h0 (ec20782_6214_1_80 L t x2212211 x2212212) (ec20782_6214_1_106 L t p Y ec_h0 x2212221 (ec20782_6214_1_95 L t p (ec20782_6214_1_69 L t p x221222211 x221222212) x22122222))))) (ec20782_6214_1_214 L t p Y ec_h0 s x2221 (ec20782_6214_1_106 L t p Y ec_h0 x22221 (ec20782_6214_1_95 L t p (ec20782_6214_1_69 L t p x2222211 x2222212) x222222))))))))))))) (And (ec20782_6214_1_87 L t p Y ec_h0 (ec20782_6214_1_100 L t p Y ec_h0 (ec20782_6214_1_147 L t p Y ec_h0 (ec20782_6214_1_197 L t p Y ec_h0 s (ec20782_6214_1_201 L t p Y ec_h0 s (ec20782_6214_1_220 L t p Y ec_h0 s (ec20782_6214_1_215 L t p Y ec_h0 s (ec20782_6214_1_76 L t x121 (ec20782_6214_1_80 L t x1221 x1222))) (ec20782_6214_1_218 L t p Y ec_h0 s (ec20782_6214_1_212 L t p Y ec_h0 s x211 (ec20782_6214_1_102 L t p Y ec_h0 x2121 (ec20782_6214_1_125 L t p Y ec_h0 x21221 (ec20782_6214_1_91 L t p (ec20782_6214_1_69 L t p x2122211 x2122212) x212222)))) (ec20782_6214_1_217 L t p Y ec_h0 s (ec20782_6214_1_213 L t p Y ec_h0 s x2211 (ec20782_6214_1_135 L t p Y ec_h0 (ec20782_6214_1_125 L t p Y ec_h0 x221211 (ec20782_6214_1_91 L t p (ec20782_6214_1_69 L t p x22121211 x22121212) x2212122)) (ec20782_6214_1_108 L t p Y ec_h0 (ec20782_6214_1_80 L t x2212211 x2212212) (ec20782_6214_1_106 L t p Y ec_h0 x2212221 (ec20782_6214_1_95 L t p (ec20782_6214_1_69 L t p x221222211 x221222212) x22122222))))) (ec20782_6214_1_214 L t p Y ec_h0 s x2221 (ec20782_6214_1_106 L t p Y ec_h0 x22221 (ec20782_6214_1_95 L t p (ec20782_6214_1_69 L t p x2222211 x2222212) x222222)))))))))) (ec20782_6214_1_133 L t p Y ec_h0 (ec20782_6214_1_164 L t p Y ec_h0 s (ec20782_6214_1_187 L t p Y ec_h0 s (ec20782_6214_1_196 L t p Y ec_h0 s (ec20782_6214_1_201 L t p Y ec_h0 s (ec20782_6214_1_220 L t p Y ec_h0 s (ec20782_6214_1_215 L t p Y ec_h0 s (ec20782_6214_1_76 L t x121 (ec20782_6214_1_80 L t x1221 x1222))) (ec20782_6214_1_218 L t p Y ec_h0 s (ec20782_6214_1_212 L t p Y ec_h0 s x211 (ec20782_6214_1_102 L t p Y ec_h0 x2121 (ec20782_6214_1_125 L t p Y ec_h0 x21221 (ec20782_6214_1_91 L t p (ec20782_6214_1_69 L t p x2122211 x2122212) x212222)))) (ec20782_6214_1_217 L t p Y ec_h0 s (ec20782_6214_1_213 L t p Y ec_h0 s x2211 (ec20782_6214_1_135 L t p Y ec_h0 (ec20782_6214_1_125 L t p Y ec_h0 x221211 (ec20782_6214_1_91 L t p (ec20782_6214_1_69 L t p x22121211 x22121212) x2212122)) (ec20782_6214_1_108 L t p Y ec_h0 (ec20782_6214_1_80 L t x2212211 x2212212) (ec20782_6214_1_106 L t p Y ec_h0 x2212221 (ec20782_6214_1_95 L t p (ec20782_6214_1_69 L t p x221222211 x221222212) x22122222))))) (ec20782_6214_1_214 L t p Y ec_h0 s x2221 (ec20782_6214_1_106 L t p Y ec_h0 x22221 (ec20782_6214_1_95 L t p (ec20782_6214_1_69 L t p x2222211 x2222212) x222222)))))))))))) (ec20782_6214_1_92 L t p Y ec_h0 (ec20782_6214_1_117 L t p Y ec_h0 (ec20782_6214_1_131 L t p Y ec_h0 (ec20782_6214_1_164 L t p Y ec_h0 s (ec20782_6214_1_187 L t p Y ec_h0 s (ec20782_6214_1_196 L t p Y ec_h0 s (ec20782_6214_1_201 L t p Y ec_h0 s (ec20782_6214_1_220 L t p Y ec_h0 s (ec20782_6214_1_215 L t p Y ec_h0 s (ec20782_6214_1_76 L t x121 (ec20782_6214_1_80 L t x1221 x1222))) (ec20782_6214_1_218 L t p Y ec_h0 s (ec20782_6214_1_212 L t p Y ec_h0 s x211 (ec20782_6214_1_102 L t p Y ec_h0 x2121 (ec20782_6214_1_125 L t p Y ec_h0 x21221 (ec20782_6214_1_91 L t p (ec20782_6214_1_69 L t p x2122211 x2122212) x212222)))) (ec20782_6214_1_217 L t p Y ec_h0 s (ec20782_6214_1_213 L t p Y ec_h0 s x2211 (ec20782_6214_1_135 L t p Y ec_h0 (ec20782_6214_1_125 L t p Y ec_h0 x221211 (ec20782_6214_1_91 L t p (ec20782_6214_1_69 L t p x22121211 x22121212) x2212122)) (ec20782_6214_1_108 L t p Y ec_h0 (ec20782_6214_1_80 L t x2212211 x2212212) (ec20782_6214_1_106 L t p Y ec_h0 x2212221 (ec20782_6214_1_95 L t p (ec20782_6214_1_69 L t p x221222211 x221222212) x22122222))))) (ec20782_6214_1_214 L t p Y ec_h0 s x2221 (ec20782_6214_1_106 L t p Y ec_h0 x22221 (ec20782_6214_1_95 L t p (ec20782_6214_1_69 L t p x2222211 x2222212) x222222)))))))))))) (ec20782_6214_1_128 L t p Y ec_h0 (ec20782_6214_1_188 L t p Y ec_h0 s (ec20782_6214_1_196 L t p Y ec_h0 s (ec20782_6214_1_201 L t p Y ec_h0 s (ec20782_6214_1_220 L t p Y ec_h0 s (ec20782_6214_1_215 L t p Y ec_h0 s (ec20782_6214_1_76 L t x121 (ec20782_6214_1_80 L t x1221 x1222))) (ec20782_6214_1_218 L t p Y ec_h0 s (ec20782_6214_1_212 L t p Y ec_h0 s x211 (ec20782_6214_1_102 L t p Y ec_h0 x2121 (ec20782_6214_1_125 L t p Y ec_h0 x21221 (ec20782_6214_1_91 L t p (ec20782_6214_1_69 L t p x2122211 x2122212) x212222)))) (ec20782_6214_1_217 L t p Y ec_h0 s (ec20782_6214_1_213 L t p Y ec_h0 s x2211 (ec20782_6214_1_135 L t p Y ec_h0 (ec20782_6214_1_125 L t p Y ec_h0 x221211 (ec20782_6214_1_91 L t p (ec20782_6214_1_69 L t p x22121211 x22121212) x2212122)) (ec20782_6214_1_108 L t p Y ec_h0 (ec20782_6214_1_80 L t x2212211 x2212212) (ec20782_6214_1_106 L t p Y ec_h0 x2212221 (ec20782_6214_1_95 L t p (ec20782_6214_1_69 L t p x221222211 x221222212) x22122222))))) (ec20782_6214_1_214 L t p Y ec_h0 s x2221 (ec20782_6214_1_106 L t p Y ec_h0 x22221 (ec20782_6214_1_95 L t p (ec20782_6214_1_69 L t p x2222211 x2222212) x222222))))))))))))) → @Eq (Prod (@OAI.NumberTheory.Transcendence.CurvePeriods.Bridge.Tiles.Head L t p) (OAI.NumberTheory.Transcendence.CurvePeriods.Bridge.Tiles.D t)) (@Prod.snd (@OAI.NumberTheory.Transcendence.CurvePeriods.Bridge.Env L p Y ec_h0) (Prod (@OAI.NumberTheory.Transcendence.CurvePeriods.Bridge.Tiles.Head L t p) (OAI.NumberTheory.Transcendence.CurvePeriods.Bridge.Tiles.D t)) (ec20782_6214_1_930 L t p Y ec_h0 x21221 x2122211 x2122212 x212222)) (@Prod.snd (@OAI.NumberTheory.Transcendence.CurvePeriods.Bridge.Env L p Y ec_h0) (Prod (@OAI.NumberTheory.Transcendence.CurvePeriods.Bridge.Tiles.Head L t p) (OAI.NumberTheory.Transcendence.CurvePeriods.Bridge.Tiles.D t)) (ec20782_6214_1_929 L t p Y ec_h0 x221211 x22121211 x22121212 x2212122)) :=
  fun (L : Nat) (t : OAI.NumberTheory.Transcendence.CurvePeriods.Bridge.Tiles) (p : OAI.NumberTheory.Transcendence.CurvePeriods.Pace L) (Y : Type) (ec_h0 : Fintype Y) (s : Nat) (x121 : OAI.NumberTheory.Transcendence.CurvePeriods.Bridge.Tiles.D t) (x1221 : OAI.NumberTheory.Transcendence.CurvePeriods.Bridge.Tiles.P t) (x1222 : OAI.NumberTheory.Transcendence.CurvePeriods.Bridge.Tiles.Rest t L) (x211 : OAI.NumberTheory.Transcendence.CurvePeriods.Shape.A (ec20782_6214_1_129 L p s)) (x2121 : OAI.NumberTheory.Transcendence.CurvePeriods.Bridge.Tiles.D t) (x21221 : @OAI.NumberTheory.Transcendence.CurvePeriods.Bridge.Env L p Y ec_h0) (x2122211 : OAI.NumberTheory.Transcendence.CurvePeriods.Bridge.Tiles.P t) (x2122212 : @OAI.NumberTheory.Transcendence.CurvePeriods.Bridge.Buffer L p) (x212222 : OAI.NumberTheory.Transcendence.CurvePeriods.Bridge.Tiles.D t) (x2211 : OAI.NumberTheory.Transcendence.CurvePeriods.Shape.B (ec20782_6214_1_129 L p s)) (x221211 : @OAI.NumberTheory.Transcendence.CurvePeriods.Bridge.Env L p Y ec_h0) (x22121211 : OAI.NumberTheory.Transcendence.CurvePeriods.Bridge.Tiles.P t) (x22121212 : @OAI.NumberTheory.Transcendence.CurvePeriods.Bridge.Buffer L p) (x2212122 : OAI.NumberTheory.Transcendence.CurvePeriods.Bridge.Tiles.D t) (x2212211 : OAI.NumberTheory.Transcendence.CurvePeriods.Bridge.Tiles.P t) (x2212212 : OAI.NumberTheory.Transcendence.CurvePeriods.Bridge.Tiles.Rest t L) (x2212221 : @OAI.NumberTheory.Transcendence.CurvePeriods.Bridge.Env L p Y ec_h0) (x221222211 : OAI.NumberTheory.Transcendence.CurvePeriods.Bridge.Tiles.P t) (x221222212 : @OAI.NumberTheory.Transcendence.CurvePeriods.Bridge.Buffer L p) (x22122222 : OAI.NumberTheory.Transcendence.CurvePeriods.Bridge.Tiles.Tracks t L) (x2221 : OAI.NumberTheory.Transcendence.CurvePeriods.Shape.C (ec20782_6214_1_129 L p s)) (x22221 : @OAI.NumberTheory.Transcendence.CurvePeriods.Bridge.Env L p Y ec_h0) (x2222211 : OAI.NumberTheory.Transcendence.CurvePeriods.Bridge.Tiles.P t) (x2222212 : @OAI.NumberTheory.Transcendence.CurvePeriods.Bridge.Buffer L p) (x222222 : OAI.NumberTheory.Transcendence.CurvePeriods.Bridge.Tiles.Tracks t L) (h : And (ec20782_6214_1_17 t (ec20782_6214_1_63 L t (ec20782_6214_1_94 L t (ec20782_6214_1_203 L t p Y ec_h0 s (ec20782_6214_1_220 L t p Y ec_h0 s (ec20782_6214_1_215 L t p Y ec_h0 s (ec20782_6214_1_76 L t x121 (ec20782_6214_1_80 L t x1221 x1222))) (ec20782_6214_1_218 L t p Y ec_h0 s (ec20782_6214_1_212 L t p Y ec_h0 s x211 (ec20782_6214_1_102 L t p Y ec_h0 x2121 (ec20782_6214_1_125 L t p Y ec_h0 x21221 (ec20782_6214_1_91 L t p (ec20782_6214_1_69 L t p x2122211 x2122212) x212222)))) (ec20782_6214_1_217 L t p Y ec_h0 s (ec20782_6214_1_213 L t p Y ec_h0 s x2211 (ec20782_6214_1_135 L t p Y ec_h0 (ec20782_6214_1_125 L t p Y ec_h0 x221211 (ec20782_6214_1_91 L t p (ec20782_6214_1_69 L t p x22121211 x22121212) x2212122)) (ec20782_6214_1_108 L t p Y ec_h0 (ec20782_6214_1_80 L t x2212211 x2212212) (ec20782_6214_1_106 L t p Y ec_h0 x2212221 (ec20782_6214_1_95 L t p (ec20782_6214_1_69 L t p x221222211 x221222212) x22122222))))) (ec20782_6214_1_214 L t p Y ec_h0 s x2221 (ec20782_6214_1_106 L t p Y ec_h0 x22221 (ec20782_6214_1_95 L t p (ec20782_6214_1_69 L t p x2222211 x2222212) x222222))))))))) (ec20782_6214_1_97 L t p Y ec_h0 (ec20782_6214_1_147 L t p Y ec_h0 (ec20782_6214_1_197 L t p Y ec_h0 s (ec20782_6214_1_201 L t p Y ec_h0 s (ec20782_6214_1_220 L t p Y ec_h0 s (ec20782_6214_1_215 L t p Y ec_h0 s (ec20782_6214_1_76 L t x121 (ec20782_6214_1_80 L t x1221 x1222))) (ec20782_6214_1_218 L t p Y ec_h0 s (ec20782_6214_1_212 L t p Y ec_h0 s x211 (ec20782_6214_1_102 L t p Y ec_h0 x2121 (ec20782_6214_1_125 L t p Y ec_h0 x21221 (ec20782_6214_1_91 L t p (ec20782_6214_1_69 L t p x2122211 x2122212) x212222)))) (ec20782_6214_1_217 L t p Y ec_h0 s (ec20782_6214_1_213 L t p Y ec_h0 s x2211 (ec20782_6214_1_135 L t p Y ec_h0 (ec20782_6214_1_125 L t p Y ec_h0 x221211 (ec20782_6214_1_91 L t p (ec20782_6214_1_69 L t p x22121211 x22121212) x2212122)) (ec20782_6214_1_108 L t p Y ec_h0 (ec20782_6214_1_80 L t x2212211 x2212212) (ec20782_6214_1_106 L t p Y ec_h0 x2212221 (ec20782_6214_1_95 L t p (ec20782_6214_1_69 L t p x221222211 x221222212) x22122222))))) (ec20782_6214_1_214 L t p Y ec_h0 s x2221 (ec20782_6214_1_106 L t p Y ec_h0 x22221 (ec20782_6214_1_95 L t p (ec20782_6214_1_69 L t p x2222211 x2222212) x222222))))))))))) (And (ec20782_6214_1_36 L t (ec20782_6214_1_75 L t (ec20782_6214_1_94 L t (ec20782_6214_1_203 L t p Y ec_h0 s (ec20782_6214_1_220 L t p Y ec_h0 s (ec20782_6214_1_215 L t p Y ec_h0 s (ec20782_6214_1_76 L t x121 (ec20782_6214_1_80 L t x1221 x1222))) (ec20782_6214_1_218 L t p Y ec_h0 s (ec20782_6214_1_212 L t p Y ec_h0 s x211 (ec20782_6214_1_102 L t p Y ec_h0 x2121 (ec20782_6214_1_125 L t p Y ec_h0 x21221 (ec20782_6214_1_91 L t p (ec20782_6214_1_69 L t p x2122211 x2122212) x212222)))) (ec20782_6214_1_217 L t p Y ec_h0 s (ec20782_6214_1_213 L t p Y ec_h0 s x2211 (ec20782_6214_1_135 L t p Y ec_h0 (ec20782_6214_1_125 L t p Y ec_h0 x221211 (ec20782_6214_1_91 L t p (ec20782_6214_1_69 L t p x22121211 x22121212) x2212122)) (ec20782_6214_1_108 L t p Y ec_h0 (ec20782_6214_1_80 L t x2212211 x2212212) (ec20782_6214_1_106 L t p Y ec_h0 x2212221 (ec20782_6214_1_95 L t p (ec20782_6214_1_69 L t p x221222211 x221222212) x22122222))))) (ec20782_6214_1_214 L t p Y ec_h0 s x2221 (ec20782_6214_1_106 L t p Y ec_h0 x22221 (ec20782_6214_1_95 L t p (ec20782_6214_1_69 L t p x2222211 x2222212) x222222))))))))) (ec20782_6214_1_109 L t p Y ec_h0 (ec20782_6214_1_131 L t p Y ec_h0 (ec20782_6214_1_164 L t p Y ec_h0 s (ec20782_6214_1_187 L t p Y ec_h0 s (ec20782_6214_1_196 L t p Y ec_h0 s (ec20782_6214_1_201 L t p Y ec_h0 s (ec20782_6214_1_220 L t p Y ec_h0 s (ec20782_6214_1_215 L t p Y ec_h0 s (ec20782_6214_1_76 L t x121 (ec20782_6214_1_80 L t x1221 x1222))) (ec20782_6214_1_218 L t p Y ec_h0 s (ec20782_6214_1_212 L t p Y ec_h0 s x211 (ec20782_6214_1_102 L t p Y ec_h0 x2121 (ec20782_6214_1_125 L t p Y ec_h0 x21221 (ec20782_6214_1_91 L t p (ec20782_6214_1_69 L t p x2122211 x2122212) x212222)))) (ec20782_6214_1_217 L t p Y ec_h0 s (ec20782_6214_1_213 L t p Y ec_h0 s x2211 (ec20782_6214_1_135 L t p Y ec_h0 (ec20782_6214_1_125 L t p Y ec_h0 x221211 (ec20782_6214_1_91 L t p (ec20782_6214_1_69 L t p x22121211 x22121212) x2212122)) (ec20782_6214_1_108 L t p Y ec_h0 (ec20782_6214_1_80 L t x2212211 x2212212) (ec20782_6214_1_106 L t p Y ec_h0 x2212221 (ec20782_6214_1_95 L t p (ec20782_6214_1_69 L t p x221222211 x221222212) x22122222))))) (ec20782_6214_1_214 L t p Y ec_h0 s x2221 (ec20782_6214_1_106 L t p Y ec_h0 x22221 (ec20782_6214_1_95 L t p (ec20782_6214_1_69 L t p x2222211 x2222212) x222222))))))))))))) (And (ec20782_6214_1_87 L t p Y ec_h0 (ec20782_6214_1_100 L t p Y ec_h0 (ec20782_6214_1_147 L t p Y ec_h0 (ec20782_6214_1_197 L t p Y ec_h0 s (ec20782_6214_1_201 L t p Y ec_h0 s (ec20782_6214_1_220 L t p Y ec_h0 s (ec20782_6214_1_215 L t p Y ec_h0 s (ec20782_6214_1_76 L t x121 (ec20782_6214_1_80 L t x1221 x1222))) (ec20782_6214_1_218 L t p Y ec_h0 s (ec20782_6214_1_212 L t p Y ec_h0 s x211 (ec20782_6214_1_102 L t p Y ec_h0 x2121 (ec20782_6214_1_125 L t p Y ec_h0 x21221 (ec20782_6214_1_91 L t p (ec20782_6214_1_69 L t p x2122211 x2122212) x212222)))) (ec20782_6214_1_217 L t p Y ec_h0 s (ec20782_6214_1_213 L t p Y ec_h0 s x2211 (ec20782_6214_1_135 L t p Y ec_h0 (ec20782_6214_1_125 L t p Y ec_h0 x221211 (ec20782_6214_1_91 L t p (ec20782_6214_1_69 L t p x22121211 x22121212) x2212122)) (ec20782_6214_1_108 L t p Y ec_h0 (ec20782_6214_1_80 L t x2212211 x2212212) (ec20782_6214_1_106 L t p Y ec_h0 x2212221 (ec20782_6214_1_95 L t p (ec20782_6214_1_69 L t p x221222211 x221222212) x22122222))))) (ec20782_6214_1_214 L t p Y ec_h0 s x2221 (ec20782_6214_1_106 L t p Y ec_h0 x22221 (ec20782_6214_1_95 L t p (ec20782_6214_1_69 L t p x2222211 x2222212) x222222)))))))))) (ec20782_6214_1_133 L t p Y ec_h0 (ec20782_6214_1_164 L t p Y ec_h0 s (ec20782_6214_1_187 L t p Y ec_h0 s (ec20782_6214_1_196 L t p Y ec_h0 s (ec20782_6214_1_201 L t p Y ec_h0 s (ec20782_6214_1_220 L t p Y ec_h0 s (ec20782_6214_1_215 L t p Y ec_h0 s (ec20782_6214_1_76 L t x121 (ec20782_6214_1_80 L t x1221 x1222))) (ec20782_6214_1_218 L t p Y ec_h0 s (ec20782_6214_1_212 L t p Y ec_h0 s x211 (ec20782_6214_1_102 L t p Y ec_h0 x2121 (ec20782_6214_1_125 L t p Y ec_h0 x21221 (ec20782_6214_1_91 L t p (ec20782_6214_1_69 L t p x2122211 x2122212) x212222)))) (ec20782_6214_1_217 L t p Y ec_h0 s (ec20782_6214_1_213 L t p Y ec_h0 s x2211 (ec20782_6214_1_135 L t p Y ec_h0 (ec20782_6214_1_125 L t p Y ec_h0 x221211 (ec20782_6214_1_91 L t p (ec20782_6214_1_69 L t p x22121211 x22121212) x2212122)) (ec20782_6214_1_108 L t p Y ec_h0 (ec20782_6214_1_80 L t x2212211 x2212212) (ec20782_6214_1_106 L t p Y ec_h0 x2212221 (ec20782_6214_1_95 L t p (ec20782_6214_1_69 L t p x221222211 x221222212) x22122222))))) (ec20782_6214_1_214 L t p Y ec_h0 s x2221 (ec20782_6214_1_106 L t p Y ec_h0 x22221 (ec20782_6214_1_95 L t p (ec20782_6214_1_69 L t p x2222211 x2222212) x222222)))))))))))) (ec20782_6214_1_92 L t p Y ec_h0 (ec20782_6214_1_117 L t p Y ec_h0 (ec20782_6214_1_131 L t p Y ec_h0 (ec20782_6214_1_164 L t p Y ec_h0 s (ec20782_6214_1_187 L t p Y ec_h0 s (ec20782_6214_1_196 L t p Y ec_h0 s (ec20782_6214_1_201 L t p Y ec_h0 s (ec20782_6214_1_220 L t p Y ec_h0 s (ec20782_6214_1_215 L t p Y ec_h0 s (ec20782_6214_1_76 L t x121 (ec20782_6214_1_80 L t x1221 x1222))) (ec20782_6214_1_218 L t p Y ec_h0 s (ec20782_6214_1_212 L t p Y ec_h0 s x211 (ec20782_6214_1_102 L t p Y ec_h0 x2121 (ec20782_6214_1_125 L t p Y ec_h0 x21221 (ec20782_6214_1_91 L t p (ec20782_6214_1_69 L t p x2122211 x2122212) x212222)))) (ec20782_6214_1_217 L t p Y ec_h0 s (ec20782_6214_1_213 L t p Y ec_h0 s x2211 (ec20782_6214_1_135 L t p Y ec_h0 (ec20782_6214_1_125 L t p Y ec_h0 x221211 (ec20782_6214_1_91 L t p (ec20782_6214_1_69 L t p x22121211 x22121212) x2212122)) (ec20782_6214_1_108 L t p Y ec_h0 (ec20782_6214_1_80 L t x2212211 x2212212) (ec20782_6214_1_106 L t p Y ec_h0 x2212221 (ec20782_6214_1_95 L t p (ec20782_6214_1_69 L t p x221222211 x221222212) x22122222))))) (ec20782_6214_1_214 L t p Y ec_h0 s x2221 (ec20782_6214_1_106 L t p Y ec_h0 x22221 (ec20782_6214_1_95 L t p (ec20782_6214_1_69 L t p x2222211 x2222212) x222222)))))))))))) (ec20782_6214_1_128 L t p Y ec_h0 (ec20782_6214_1_188 L t p Y ec_h0 s (ec20782_6214_1_196 L t p Y ec_h0 s (ec20782_6214_1_201 L t p Y ec_h0 s (ec20782_6214_1_220 L t p Y ec_h0 s (ec20782_6214_1_215 L t p Y ec_h0 s (ec20782_6214_1_76 L t x121 (ec20782_6214_1_80 L t x1221 x1222))) (ec20782_6214_1_218 L t p Y ec_h0 s (ec20782_6214_1_212 L t p Y ec_h0 s x211 (ec20782_6214_1_102 L t p Y ec_h0 x2121 (ec20782_6214_1_125 L t p Y ec_h0 x21221 (ec20782_6214_1_91 L t p (ec20782_6214_1_69 L t p x2122211 x2122212) x212222)))) (ec20782_6214_1_217 L t p Y ec_h0 s (ec20782_6214_1_213 L t p Y ec_h0 s x2211 (ec20782_6214_1_135 L t p Y ec_h0 (ec20782_6214_1_125 L t p Y ec_h0 x221211 (ec20782_6214_1_91 L t p (ec20782_6214_1_69 L t p x22121211 x22121212) x2212122)) (ec20782_6214_1_108 L t p Y ec_h0 (ec20782_6214_1_80 L t x2212211 x2212212) (ec20782_6214_1_106 L t p Y ec_h0 x2212221 (ec20782_6214_1_95 L t p (ec20782_6214_1_69 L t p x221222211 x221222212) x22122222))))) (ec20782_6214_1_214 L t p Y ec_h0 s x2221 (ec20782_6214_1_106 L t p Y ec_h0 x22221 (ec20782_6214_1_95 L t p (ec20782_6214_1_69 L t p x2222211 x2222212) x222222)))))))))))))) ↦ ec20782_6214_1_954 L t p Y ec_h0 x21221 x2122211 x2122212 x212222 (ec20782_6214_1_929 L t p Y ec_h0 x221211 x22121211 x22121212 x2212122) (ec20782_6214_1_996 L t p Y ec_h0 s x121 x1221 x1222 x211 x2121 x21221 x2122211 x2122212 x212222 x2211 x221211 x22121211 x22121212 x2212122 x2212211 x2212212 x2212221 x221222211 x221222212 x22122222 x2221 x22221 x2222211 x2222212 x222222 h)

theorem ec20782_6214_1_999 :
    ∀ (L : Nat) (t : OAI.NumberTheory.Transcendence.CurvePeriods.Bridge.Tiles) (p : OAI.NumberTheory.Transcendence.CurvePeriods.Pace L) (Y : Type) (ec_h0 : Fintype Y) (s : Nat) (x121 : OAI.NumberTheory.Transcendence.CurvePeriods.Bridge.Tiles.D t) (x1221 : OAI.NumberTheory.Transcendence.CurvePeriods.Bridge.Tiles.P t) (x1222 : OAI.NumberTheory.Transcendence.CurvePeriods.Bridge.Tiles.Rest t L) (x211 : OAI.NumberTheory.Transcendence.CurvePeriods.Shape.A (ec20782_6214_1_129 L p s)) (x2121 : OAI.NumberTheory.Transcendence.CurvePeriods.Bridge.Tiles.D t) (x21221 : @OAI.NumberTheory.Transcendence.CurvePeriods.Bridge.Env L p Y ec_h0) (x2122211 : OAI.NumberTheory.Transcendence.CurvePeriods.Bridge.Tiles.P t) (x2122212 : @OAI.NumberTheory.Transcendence.CurvePeriods.Bridge.Buffer L p) (x212222 : OAI.NumberTheory.Transcendence.CurvePeriods.Bridge.Tiles.D t) (x2211 : OAI.NumberTheory.Transcendence.CurvePeriods.Shape.B (ec20782_6214_1_129 L p s)) (x221211 : @OAI.NumberTheory.Transcendence.CurvePeriods.Bridge.Env L p Y ec_h0) (x22121211 : OAI.NumberTheory.Transcendence.CurvePeriods.Bridge.Tiles.P t) (x22121212 : @OAI.NumberTheory.Transcendence.CurvePeriods.Bridge.Buffer L p) (x2212122 : OAI.NumberTheory.Transcendence.CurvePeriods.Bridge.Tiles.D t) (x2212211 : OAI.NumberTheory.Transcendence.CurvePeriods.Bridge.Tiles.P t) (x2212212 : OAI.NumberTheory.Transcendence.CurvePeriods.Bridge.Tiles.Rest t L) (x2212221 : @OAI.NumberTheory.Transcendence.CurvePeriods.Bridge.Env L p Y ec_h0) (x221222211 : OAI.NumberTheory.Transcendence.CurvePeriods.Bridge.Tiles.P t) (x221222212 : @OAI.NumberTheory.Transcendence.CurvePeriods.Bridge.Buffer L p) (x22122222 : OAI.NumberTheory.Transcendence.CurvePeriods.Bridge.Tiles.Tracks t L) (x2221 : OAI.NumberTheory.Transcendence.CurvePeriods.Shape.C (ec20782_6214_1_129 L p s)) (x22221 : @OAI.NumberTheory.Transcendence.CurvePeriods.Bridge.Env L p Y ec_h0) (x2222211 : OAI.NumberTheory.Transcendence.CurvePeriods.Bridge.Tiles.P t) (x2222212 : @OAI.NumberTheory.Transcendence.CurvePeriods.Bridge.Buffer L p) (x222222 : OAI.NumberTheory.Transcendence.CurvePeriods.Bridge.Tiles.Tracks t L), And (ec20782_6214_1_17 t (ec20782_6214_1_63 L t (ec20782_6214_1_94 L t (ec20782_6214_1_203 L t p Y ec_h0 s (ec20782_6214_1_220 L t p Y ec_h0 s (ec20782_6214_1_215 L t p Y ec_h0 s (ec20782_6214_1_76 L t x121 (ec20782_6214_1_80 L t x1221 x1222))) (ec20782_6214_1_218 L t p Y ec_h0 s (ec20782_6214_1_212 L t p Y ec_h0 s x211 (ec20782_6214_1_102 L t p Y ec_h0 x2121 (ec20782_6214_1_125 L t p Y ec_h0 x21221 (ec20782_6214_1_91 L t p (ec20782_6214_1_69 L t p x2122211 x2122212) x212222)))) (ec20782_6214_1_217 L t p Y ec_h0 s (ec20782_6214_1_213 L t p Y ec_h0 s x2211 (ec20782_6214_1_135 L t p Y ec_h0 (ec20782_6214_1_125 L t p Y ec_h0 x221211 (ec20782_6214_1_91 L t p (ec20782_6214_1_69 L t p x22121211 x22121212) x2212122)) (ec20782_6214_1_108 L t p Y ec_h0 (ec20782_6214_1_80 L t x2212211 x2212212) (ec20782_6214_1_106 L t p Y ec_h0 x2212221 (ec20782_6214_1_95 L t p (ec20782_6214_1_69 L t p x221222211 x221222212) x22122222))))) (ec20782_6214_1_214 L t p Y ec_h0 s x2221 (ec20782_6214_1_106 L t p Y ec_h0 x22221 (ec20782_6214_1_95 L t p (ec20782_6214_1_69 L t p x2222211 x2222212) x222222))))))))) (ec20782_6214_1_97 L t p Y ec_h0 (ec20782_6214_1_147 L t p Y ec_h0 (ec20782_6214_1_197 L t p Y ec_h0 s (ec20782_6214_1_201 L t p Y ec_h0 s (ec20782_6214_1_220 L t p Y ec_h0 s (ec20782_6214_1_215 L t p Y ec_h0 s (ec20782_6214_1_76 L t x121 (ec20782_6214_1_80 L t x1221 x1222))) (ec20782_6214_1_218 L t p Y ec_h0 s (ec20782_6214_1_212 L t p Y ec_h0 s x211 (ec20782_6214_1_102 L t p Y ec_h0 x2121 (ec20782_6214_1_125 L t p Y ec_h0 x21221 (ec20782_6214_1_91 L t p (ec20782_6214_1_69 L t p x2122211 x2122212) x212222)))) (ec20782_6214_1_217 L t p Y ec_h0 s (ec20782_6214_1_213 L t p Y ec_h0 s x2211 (ec20782_6214_1_135 L t p Y ec_h0 (ec20782_6214_1_125 L t p Y ec_h0 x221211 (ec20782_6214_1_91 L t p (ec20782_6214_1_69 L t p x22121211 x22121212) x2212122)) (ec20782_6214_1_108 L t p Y ec_h0 (ec20782_6214_1_80 L t x2212211 x2212212) (ec20782_6214_1_106 L t p Y ec_h0 x2212221 (ec20782_6214_1_95 L t p (ec20782_6214_1_69 L t p x221222211 x221222212) x22122222))))) (ec20782_6214_1_214 L t p Y ec_h0 s x2221 (ec20782_6214_1_106 L t p Y ec_h0 x22221 (ec20782_6214_1_95 L t p (ec20782_6214_1_69 L t p x2222211 x2222212) x222222))))))))))) (And (ec20782_6214_1_36 L t (ec20782_6214_1_75 L t (ec20782_6214_1_94 L t (ec20782_6214_1_203 L t p Y ec_h0 s (ec20782_6214_1_220 L t p Y ec_h0 s (ec20782_6214_1_215 L t p Y ec_h0 s (ec20782_6214_1_76 L t x121 (ec20782_6214_1_80 L t x1221 x1222))) (ec20782_6214_1_218 L t p Y ec_h0 s (ec20782_6214_1_212 L t p Y ec_h0 s x211 (ec20782_6214_1_102 L t p Y ec_h0 x2121 (ec20782_6214_1_125 L t p Y ec_h0 x21221 (ec20782_6214_1_91 L t p (ec20782_6214_1_69 L t p x2122211 x2122212) x212222)))) (ec20782_6214_1_217 L t p Y ec_h0 s (ec20782_6214_1_213 L t p Y ec_h0 s x2211 (ec20782_6214_1_135 L t p Y ec_h0 (ec20782_6214_1_125 L t p Y ec_h0 x221211 (ec20782_6214_1_91 L t p (ec20782_6214_1_69 L t p x22121211 x22121212) x2212122)) (ec20782_6214_1_108 L t p Y ec_h0 (ec20782_6214_1_80 L t x2212211 x2212212) (ec20782_6214_1_106 L t p Y ec_h0 x2212221 (ec20782_6214_1_95 L t p (ec20782_6214_1_69 L t p x221222211 x221222212) x22122222))))) (ec20782_6214_1_214 L t p Y ec_h0 s x2221 (ec20782_6214_1_106 L t p Y ec_h0 x22221 (ec20782_6214_1_95 L t p (ec20782_6214_1_69 L t p x2222211 x2222212) x222222))))))))) (ec20782_6214_1_109 L t p Y ec_h0 (ec20782_6214_1_131 L t p Y ec_h0 (ec20782_6214_1_164 L t p Y ec_h0 s (ec20782_6214_1_187 L t p Y ec_h0 s (ec20782_6214_1_196 L t p Y ec_h0 s (ec20782_6214_1_201 L t p Y ec_h0 s (ec20782_6214_1_220 L t p Y ec_h0 s (ec20782_6214_1_215 L t p Y ec_h0 s (ec20782_6214_1_76 L t x121 (ec20782_6214_1_80 L t x1221 x1222))) (ec20782_6214_1_218 L t p Y ec_h0 s (ec20782_6214_1_212 L t p Y ec_h0 s x211 (ec20782_6214_1_102 L t p Y ec_h0 x2121 (ec20782_6214_1_125 L t p Y ec_h0 x21221 (ec20782_6214_1_91 L t p (ec20782_6214_1_69 L t p x2122211 x2122212) x212222)))) (ec20782_6214_1_217 L t p Y ec_h0 s (ec20782_6214_1_213 L t p Y ec_h0 s x2211 (ec20782_6214_1_135 L t p Y ec_h0 (ec20782_6214_1_125 L t p Y ec_h0 x221211 (ec20782_6214_1_91 L t p (ec20782_6214_1_69 L t p x22121211 x22121212) x2212122)) (ec20782_6214_1_108 L t p Y ec_h0 (ec20782_6214_1_80 L t x2212211 x2212212) (ec20782_6214_1_106 L t p Y ec_h0 x2212221 (ec20782_6214_1_95 L t p (ec20782_6214_1_69 L t p x221222211 x221222212) x22122222))))) (ec20782_6214_1_214 L t p Y ec_h0 s x2221 (ec20782_6214_1_106 L t p Y ec_h0 x22221 (ec20782_6214_1_95 L t p (ec20782_6214_1_69 L t p x2222211 x2222212) x222222))))))))))))) (And (ec20782_6214_1_87 L t p Y ec_h0 (ec20782_6214_1_100 L t p Y ec_h0 (ec20782_6214_1_147 L t p Y ec_h0 (ec20782_6214_1_197 L t p Y ec_h0 s (ec20782_6214_1_201 L t p Y ec_h0 s (ec20782_6214_1_220 L t p Y ec_h0 s (ec20782_6214_1_215 L t p Y ec_h0 s (ec20782_6214_1_76 L t x121 (ec20782_6214_1_80 L t x1221 x1222))) (ec20782_6214_1_218 L t p Y ec_h0 s (ec20782_6214_1_212 L t p Y ec_h0 s x211 (ec20782_6214_1_102 L t p Y ec_h0 x2121 (ec20782_6214_1_125 L t p Y ec_h0 x21221 (ec20782_6214_1_91 L t p (ec20782_6214_1_69 L t p x2122211 x2122212) x212222)))) (ec20782_6214_1_217 L t p Y ec_h0 s (ec20782_6214_1_213 L t p Y ec_h0 s x2211 (ec20782_6214_1_135 L t p Y ec_h0 (ec20782_6214_1_125 L t p Y ec_h0 x221211 (ec20782_6214_1_91 L t p (ec20782_6214_1_69 L t p x22121211 x22121212) x2212122)) (ec20782_6214_1_108 L t p Y ec_h0 (ec20782_6214_1_80 L t x2212211 x2212212) (ec20782_6214_1_106 L t p Y ec_h0 x2212221 (ec20782_6214_1_95 L t p (ec20782_6214_1_69 L t p x221222211 x221222212) x22122222))))) (ec20782_6214_1_214 L t p Y ec_h0 s x2221 (ec20782_6214_1_106 L t p Y ec_h0 x22221 (ec20782_6214_1_95 L t p (ec20782_6214_1_69 L t p x2222211 x2222212) x222222)))))))))) (ec20782_6214_1_133 L t p Y ec_h0 (ec20782_6214_1_164 L t p Y ec_h0 s (ec20782_6214_1_187 L t p Y ec_h0 s (ec20782_6214_1_196 L t p Y ec_h0 s (ec20782_6214_1_201 L t p Y ec_h0 s (ec20782_6214_1_220 L t p Y ec_h0 s (ec20782_6214_1_215 L t p Y ec_h0 s (ec20782_6214_1_76 L t x121 (ec20782_6214_1_80 L t x1221 x1222))) (ec20782_6214_1_218 L t p Y ec_h0 s (ec20782_6214_1_212 L t p Y ec_h0 s x211 (ec20782_6214_1_102 L t p Y ec_h0 x2121 (ec20782_6214_1_125 L t p Y ec_h0 x21221 (ec20782_6214_1_91 L t p (ec20782_6214_1_69 L t p x2122211 x2122212) x212222)))) (ec20782_6214_1_217 L t p Y ec_h0 s (ec20782_6214_1_213 L t p Y ec_h0 s x2211 (ec20782_6214_1_135 L t p Y ec_h0 (ec20782_6214_1_125 L t p Y ec_h0 x221211 (ec20782_6214_1_91 L t p (ec20782_6214_1_69 L t p x22121211 x22121212) x2212122)) (ec20782_6214_1_108 L t p Y ec_h0 (ec20782_6214_1_80 L t x2212211 x2212212) (ec20782_6214_1_106 L t p Y ec_h0 x2212221 (ec20782_6214_1_95 L t p (ec20782_6214_1_69 L t p x221222211 x221222212) x22122222))))) (ec20782_6214_1_214 L t p Y ec_h0 s x2221 (ec20782_6214_1_106 L t p Y ec_h0 x22221 (ec20782_6214_1_95 L t p (ec20782_6214_1_69 L t p x2222211 x2222212) x222222)))))))))))) (ec20782_6214_1_92 L t p Y ec_h0 (ec20782_6214_1_117 L t p Y ec_h0 (ec20782_6214_1_131 L t p Y ec_h0 (ec20782_6214_1_164 L t p Y ec_h0 s (ec20782_6214_1_187 L t p Y ec_h0 s (ec20782_6214_1_196 L t p Y ec_h0 s (ec20782_6214_1_201 L t p Y ec_h0 s (ec20782_6214_1_220 L t p Y ec_h0 s (ec20782_6214_1_215 L t p Y ec_h0 s (ec20782_6214_1_76 L t x121 (ec20782_6214_1_80 L t x1221 x1222))) (ec20782_6214_1_218 L t p Y ec_h0 s (ec20782_6214_1_212 L t p Y ec_h0 s x211 (ec20782_6214_1_102 L t p Y ec_h0 x2121 (ec20782_6214_1_125 L t p Y ec_h0 x21221 (ec20782_6214_1_91 L t p (ec20782_6214_1_69 L t p x2122211 x2122212) x212222)))) (ec20782_6214_1_217 L t p Y ec_h0 s (ec20782_6214_1_213 L t p Y ec_h0 s x2211 (ec20782_6214_1_135 L t p Y ec_h0 (ec20782_6214_1_125 L t p Y ec_h0 x221211 (ec20782_6214_1_91 L t p (ec20782_6214_1_69 L t p x22121211 x22121212) x2212122)) (ec20782_6214_1_108 L t p Y ec_h0 (ec20782_6214_1_80 L t x2212211 x2212212) (ec20782_6214_1_106 L t p Y ec_h0 x2212221 (ec20782_6214_1_95 L t p (ec20782_6214_1_69 L t p x221222211 x221222212) x22122222))))) (ec20782_6214_1_214 L t p Y ec_h0 s x2221 (ec20782_6214_1_106 L t p Y ec_h0 x22221 (ec20782_6214_1_95 L t p (ec20782_6214_1_69 L t p x2222211 x2222212) x222222)))))))))))) (ec20782_6214_1_128 L t p Y ec_h0 (ec20782_6214_1_188 L t p Y ec_h0 s (ec20782_6214_1_196 L t p Y ec_h0 s (ec20782_6214_1_201 L t p Y ec_h0 s (ec20782_6214_1_220 L t p Y ec_h0 s (ec20782_6214_1_215 L t p Y ec_h0 s (ec20782_6214_1_76 L t x121 (ec20782_6214_1_80 L t x1221 x1222))) (ec20782_6214_1_218 L t p Y ec_h0 s (ec20782_6214_1_212 L t p Y ec_h0 s x211 (ec20782_6214_1_102 L t p Y ec_h0 x2121 (ec20782_6214_1_125 L t p Y ec_h0 x21221 (ec20782_6214_1_91 L t p (ec20782_6214_1_69 L t p x2122211 x2122212) x212222)))) (ec20782_6214_1_217 L t p Y ec_h0 s (ec20782_6214_1_213 L t p Y ec_h0 s x2211 (ec20782_6214_1_135 L t p Y ec_h0 (ec20782_6214_1_125 L t p Y ec_h0 x221211 (ec20782_6214_1_91 L t p (ec20782_6214_1_69 L t p x22121211 x22121212) x2212122)) (ec20782_6214_1_108 L t p Y ec_h0 (ec20782_6214_1_80 L t x2212211 x2212212) (ec20782_6214_1_106 L t p Y ec_h0 x2212221 (ec20782_6214_1_95 L t p (ec20782_6214_1_69 L t p x221222211 x221222212) x22122222))))) (ec20782_6214_1_214 L t p Y ec_h0 s x2221 (ec20782_6214_1_106 L t p Y ec_h0 x22221 (ec20782_6214_1_95 L t p (ec20782_6214_1_69 L t p x2222211 x2222212) x222222))))))))))))) → @Eq (@OAI.NumberTheory.Transcendence.CurvePeriods.Bridge.Tiles.Head L t p) (@Prod.fst (@OAI.NumberTheory.Transcendence.CurvePeriods.Bridge.Tiles.Head L t p) (OAI.NumberTheory.Transcendence.CurvePeriods.Bridge.Tiles.Tracks t L) (ec20782_6214_1_912 L t p x221222211 x221222212 x22122222)) (@Prod.fst (@OAI.NumberTheory.Transcendence.CurvePeriods.Bridge.Tiles.Head L t p) (OAI.NumberTheory.Transcendence.CurvePeriods.Bridge.Tiles.Tracks t L) (ec20782_6214_1_906 L t p x2222211 x2222212 x222222)) :=
  fun (L : Nat) (t : OAI.NumberTheory.Transcendence.CurvePeriods.Bridge.Tiles) (p : OAI.NumberTheory.Transcendence.CurvePeriods.Pace L) (Y : Type) (ec_h0 : Fintype Y) (s : Nat) (x121 : OAI.NumberTheory.Transcendence.CurvePeriods.Bridge.Tiles.D t) (x1221 : OAI.NumberTheory.Transcendence.CurvePeriods.Bridge.Tiles.P t) (x1222 : OAI.NumberTheory.Transcendence.CurvePeriods.Bridge.Tiles.Rest t L) (x211 : OAI.NumberTheory.Transcendence.CurvePeriods.Shape.A (ec20782_6214_1_129 L p s)) (x2121 : OAI.NumberTheory.Transcendence.CurvePeriods.Bridge.Tiles.D t) (x21221 : @OAI.NumberTheory.Transcendence.CurvePeriods.Bridge.Env L p Y ec_h0) (x2122211 : OAI.NumberTheory.Transcendence.CurvePeriods.Bridge.Tiles.P t) (x2122212 : @OAI.NumberTheory.Transcendence.CurvePeriods.Bridge.Buffer L p) (x212222 : OAI.NumberTheory.Transcendence.CurvePeriods.Bridge.Tiles.D t) (x2211 : OAI.NumberTheory.Transcendence.CurvePeriods.Shape.B (ec20782_6214_1_129 L p s)) (x221211 : @OAI.NumberTheory.Transcendence.CurvePeriods.Bridge.Env L p Y ec_h0) (x22121211 : OAI.NumberTheory.Transcendence.CurvePeriods.Bridge.Tiles.P t) (x22121212 : @OAI.NumberTheory.Transcendence.CurvePeriods.Bridge.Buffer L p) (x2212122 : OAI.NumberTheory.Transcendence.CurvePeriods.Bridge.Tiles.D t) (x2212211 : OAI.NumberTheory.Transcendence.CurvePeriods.Bridge.Tiles.P t) (x2212212 : OAI.NumberTheory.Transcendence.CurvePeriods.Bridge.Tiles.Rest t L) (x2212221 : @OAI.NumberTheory.Transcendence.CurvePeriods.Bridge.Env L p Y ec_h0) (x221222211 : OAI.NumberTheory.Transcendence.CurvePeriods.Bridge.Tiles.P t) (x221222212 : @OAI.NumberTheory.Transcendence.CurvePeriods.Bridge.Buffer L p) (x22122222 : OAI.NumberTheory.Transcendence.CurvePeriods.Bridge.Tiles.Tracks t L) (x2221 : OAI.NumberTheory.Transcendence.CurvePeriods.Shape.C (ec20782_6214_1_129 L p s)) (x22221 : @OAI.NumberTheory.Transcendence.CurvePeriods.Bridge.Env L p Y ec_h0) (x2222211 : OAI.NumberTheory.Transcendence.CurvePeriods.Bridge.Tiles.P t) (x2222212 : @OAI.NumberTheory.Transcendence.CurvePeriods.Bridge.Buffer L p) (x222222 : OAI.NumberTheory.Transcendence.CurvePeriods.Bridge.Tiles.Tracks t L) (h : And (ec20782_6214_1_17 t (ec20782_6214_1_63 L t (ec20782_6214_1_94 L t (ec20782_6214_1_203 L t p Y ec_h0 s (ec20782_6214_1_220 L t p Y ec_h0 s (ec20782_6214_1_215 L t p Y ec_h0 s (ec20782_6214_1_76 L t x121 (ec20782_6214_1_80 L t x1221 x1222))) (ec20782_6214_1_218 L t p Y ec_h0 s (ec20782_6214_1_212 L t p Y ec_h0 s x211 (ec20782_6214_1_102 L t p Y ec_h0 x2121 (ec20782_6214_1_125 L t p Y ec_h0 x21221 (ec20782_6214_1_91 L t p (ec20782_6214_1_69 L t p x2122211 x2122212) x212222)))) (ec20782_6214_1_217 L t p Y ec_h0 s (ec20782_6214_1_213 L t p Y ec_h0 s x2211 (ec20782_6214_1_135 L t p Y ec_h0 (ec20782_6214_1_125 L t p Y ec_h0 x221211 (ec20782_6214_1_91 L t p (ec20782_6214_1_69 L t p x22121211 x22121212) x2212122)) (ec20782_6214_1_108 L t p Y ec_h0 (ec20782_6214_1_80 L t x2212211 x2212212) (ec20782_6214_1_106 L t p Y ec_h0 x2212221 (ec20782_6214_1_95 L t p (ec20782_6214_1_69 L t p x221222211 x221222212) x22122222))))) (ec20782_6214_1_214 L t p Y ec_h0 s x2221 (ec20782_6214_1_106 L t p Y ec_h0 x22221 (ec20782_6214_1_95 L t p (ec20782_6214_1_69 L t p x2222211 x2222212) x222222))))))))) (ec20782_6214_1_97 L t p Y ec_h0 (ec20782_6214_1_147 L t p Y ec_h0 (ec20782_6214_1_197 L t p Y ec_h0 s (ec20782_6214_1_201 L t p Y ec_h0 s (ec20782_6214_1_220 L t p Y ec_h0 s (ec20782_6214_1_215 L t p Y ec_h0 s (ec20782_6214_1_76 L t x121 (ec20782_6214_1_80 L t x1221 x1222))) (ec20782_6214_1_218 L t p Y ec_h0 s (ec20782_6214_1_212 L t p Y ec_h0 s x211 (ec20782_6214_1_102 L t p Y ec_h0 x2121 (ec20782_6214_1_125 L t p Y ec_h0 x21221 (ec20782_6214_1_91 L t p (ec20782_6214_1_69 L t p x2122211 x2122212) x212222)))) (ec20782_6214_1_217 L t p Y ec_h0 s (ec20782_6214_1_213 L t p Y ec_h0 s x2211 (ec20782_6214_1_135 L t p Y ec_h0 (ec20782_6214_1_125 L t p Y ec_h0 x221211 (ec20782_6214_1_91 L t p (ec20782_6214_1_69 L t p x22121211 x22121212) x2212122)) (ec20782_6214_1_108 L t p Y ec_h0 (ec20782_6214_1_80 L t x2212211 x2212212) (ec20782_6214_1_106 L t p Y ec_h0 x2212221 (ec20782_6214_1_95 L t p (ec20782_6214_1_69 L t p x221222211 x221222212) x22122222))))) (ec20782_6214_1_214 L t p Y ec_h0 s x2221 (ec20782_6214_1_106 L t p Y ec_h0 x22221 (ec20782_6214_1_95 L t p (ec20782_6214_1_69 L t p x2222211 x2222212) x222222))))))))))) (And (ec20782_6214_1_36 L t (ec20782_6214_1_75 L t (ec20782_6214_1_94 L t (ec20782_6214_1_203 L t p Y ec_h0 s (ec20782_6214_1_220 L t p Y ec_h0 s (ec20782_6214_1_215 L t p Y ec_h0 s (ec20782_6214_1_76 L t x121 (ec20782_6214_1_80 L t x1221 x1222))) (ec20782_6214_1_218 L t p Y ec_h0 s (ec20782_6214_1_212 L t p Y ec_h0 s x211 (ec20782_6214_1_102 L t p Y ec_h0 x2121 (ec20782_6214_1_125 L t p Y ec_h0 x21221 (ec20782_6214_1_91 L t p (ec20782_6214_1_69 L t p x2122211 x2122212) x212222)))) (ec20782_6214_1_217 L t p Y ec_h0 s (ec20782_6214_1_213 L t p Y ec_h0 s x2211 (ec20782_6214_1_135 L t p Y ec_h0 (ec20782_6214_1_125 L t p Y ec_h0 x221211 (ec20782_6214_1_91 L t p (ec20782_6214_1_69 L t p x22121211 x22121212) x2212122)) (ec20782_6214_1_108 L t p Y ec_h0 (ec20782_6214_1_80 L t x2212211 x2212212) (ec20782_6214_1_106 L t p Y ec_h0 x2212221 (ec20782_6214_1_95 L t p (ec20782_6214_1_69 L t p x221222211 x221222212) x22122222))))) (ec20782_6214_1_214 L t p Y ec_h0 s x2221 (ec20782_6214_1_106 L t p Y ec_h0 x22221 (ec20782_6214_1_95 L t p (ec20782_6214_1_69 L t p x2222211 x2222212) x222222))))))))) (ec20782_6214_1_109 L t p Y ec_h0 (ec20782_6214_1_131 L t p Y ec_h0 (ec20782_6214_1_164 L t p Y ec_h0 s (ec20782_6214_1_187 L t p Y ec_h0 s (ec20782_6214_1_196 L t p Y ec_h0 s (ec20782_6214_1_201 L t p Y ec_h0 s (ec20782_6214_1_220 L t p Y ec_h0 s (ec20782_6214_1_215 L t p Y ec_h0 s (ec20782_6214_1_76 L t x121 (ec20782_6214_1_80 L t x1221 x1222))) (ec20782_6214_1_218 L t p Y ec_h0 s (ec20782_6214_1_212 L t p Y ec_h0 s x211 (ec20782_6214_1_102 L t p Y ec_h0 x2121 (ec20782_6214_1_125 L t p Y ec_h0 x21221 (ec20782_6214_1_91 L t p (ec20782_6214_1_69 L t p x2122211 x2122212) x212222)))) (ec20782_6214_1_217 L t p Y ec_h0 s (ec20782_6214_1_213 L t p Y ec_h0 s x2211 (ec20782_6214_1_135 L t p Y ec_h0 (ec20782_6214_1_125 L t p Y ec_h0 x221211 (ec20782_6214_1_91 L t p (ec20782_6214_1_69 L t p x22121211 x22121212) x2212122)) (ec20782_6214_1_108 L t p Y ec_h0 (ec20782_6214_1_80 L t x2212211 x2212212) (ec20782_6214_1_106 L t p Y ec_h0 x2212221 (ec20782_6214_1_95 L t p (ec20782_6214_1_69 L t p x221222211 x221222212) x22122222))))) (ec20782_6214_1_214 L t p Y ec_h0 s x2221 (ec20782_6214_1_106 L t p Y ec_h0 x22221 (ec20782_6214_1_95 L t p (ec20782_6214_1_69 L t p x2222211 x2222212) x222222))))))))))))) (And (ec20782_6214_1_87 L t p Y ec_h0 (ec20782_6214_1_100 L t p Y ec_h0 (ec20782_6214_1_147 L t p Y ec_h0 (ec20782_6214_1_197 L t p Y ec_h0 s (ec20782_6214_1_201 L t p Y ec_h0 s (ec20782_6214_1_220 L t p Y ec_h0 s (ec20782_6214_1_215 L t p Y ec_h0 s (ec20782_6214_1_76 L t x121 (ec20782_6214_1_80 L t x1221 x1222))) (ec20782_6214_1_218 L t p Y ec_h0 s (ec20782_6214_1_212 L t p Y ec_h0 s x211 (ec20782_6214_1_102 L t p Y ec_h0 x2121 (ec20782_6214_1_125 L t p Y ec_h0 x21221 (ec20782_6214_1_91 L t p (ec20782_6214_1_69 L t p x2122211 x2122212) x212222)))) (ec20782_6214_1_217 L t p Y ec_h0 s (ec20782_6214_1_213 L t p Y ec_h0 s x2211 (ec20782_6214_1_135 L t p Y ec_h0 (ec20782_6214_1_125 L t p Y ec_h0 x221211 (ec20782_6214_1_91 L t p (ec20782_6214_1_69 L t p x22121211 x22121212) x2212122)) (ec20782_6214_1_108 L t p Y ec_h0 (ec20782_6214_1_80 L t x2212211 x2212212) (ec20782_6214_1_106 L t p Y ec_h0 x2212221 (ec20782_6214_1_95 L t p (ec20782_6214_1_69 L t p x221222211 x221222212) x22122222))))) (ec20782_6214_1_214 L t p Y ec_h0 s x2221 (ec20782_6214_1_106 L t p Y ec_h0 x22221 (ec20782_6214_1_95 L t p (ec20782_6214_1_69 L t p x2222211 x2222212) x222222)))))))))) (ec20782_6214_1_133 L t p Y ec_h0 (ec20782_6214_1_164 L t p Y ec_h0 s (ec20782_6214_1_187 L t p Y ec_h0 s (ec20782_6214_1_196 L t p Y ec_h0 s (ec20782_6214_1_201 L t p Y ec_h0 s (ec20782_6214_1_220 L t p Y ec_h0 s (ec20782_6214_1_215 L t p Y ec_h0 s (ec20782_6214_1_76 L t x121 (ec20782_6214_1_80 L t x1221 x1222))) (ec20782_6214_1_218 L t p Y ec_h0 s (ec20782_6214_1_212 L t p Y ec_h0 s x211 (ec20782_6214_1_102 L t p Y ec_h0 x2121 (ec20782_6214_1_125 L t p Y ec_h0 x21221 (ec20782_6214_1_91 L t p (ec20782_6214_1_69 L t p x2122211 x2122212) x212222)))) (ec20782_6214_1_217 L t p Y ec_h0 s (ec20782_6214_1_213 L t p Y ec_h0 s x2211 (ec20782_6214_1_135 L t p Y ec_h0 (ec20782_6214_1_125 L t p Y ec_h0 x221211 (ec20782_6214_1_91 L t p (ec20782_6214_1_69 L t p x22121211 x22121212) x2212122)) (ec20782_6214_1_108 L t p Y ec_h0 (ec20782_6214_1_80 L t x2212211 x2212212) (ec20782_6214_1_106 L t p Y ec_h0 x2212221 (ec20782_6214_1_95 L t p (ec20782_6214_1_69 L t p x221222211 x221222212) x22122222))))) (ec20782_6214_1_214 L t p Y ec_h0 s x2221 (ec20782_6214_1_106 L t p Y ec_h0 x22221 (ec20782_6214_1_95 L t p (ec20782_6214_1_69 L t p x2222211 x2222212) x222222)))))))))))) (ec20782_6214_1_92 L t p Y ec_h0 (ec20782_6214_1_117 L t p Y ec_h0 (ec20782_6214_1_131 L t p Y ec_h0 (ec20782_6214_1_164 L t p Y ec_h0 s (ec20782_6214_1_187 L t p Y ec_h0 s (ec20782_6214_1_196 L t p Y ec_h0 s (ec20782_6214_1_201 L t p Y ec_h0 s (ec20782_6214_1_220 L t p Y ec_h0 s (ec20782_6214_1_215 L t p Y ec_h0 s (ec20782_6214_1_76 L t x121 (ec20782_6214_1_80 L t x1221 x1222))) (ec20782_6214_1_218 L t p Y ec_h0 s (ec20782_6214_1_212 L t p Y ec_h0 s x211 (ec20782_6214_1_102 L t p Y ec_h0 x2121 (ec20782_6214_1_125 L t p Y ec_h0 x21221 (ec20782_6214_1_91 L t p (ec20782_6214_1_69 L t p x2122211 x2122212) x212222)))) (ec20782_6214_1_217 L t p Y ec_h0 s (ec20782_6214_1_213 L t p Y ec_h0 s x2211 (ec20782_6214_1_135 L t p Y ec_h0 (ec20782_6214_1_125 L t p Y ec_h0 x221211 (ec20782_6214_1_91 L t p (ec20782_6214_1_69 L t p x22121211 x22121212) x2212122)) (ec20782_6214_1_108 L t p Y ec_h0 (ec20782_6214_1_80 L t x2212211 x2212212) (ec20782_6214_1_106 L t p Y ec_h0 x2212221 (ec20782_6214_1_95 L t p (ec20782_6214_1_69 L t p x221222211 x221222212) x22122222))))) (ec20782_6214_1_214 L t p Y ec_h0 s x2221 (ec20782_6214_1_106 L t p Y ec_h0 x22221 (ec20782_6214_1_95 L t p (ec20782_6214_1_69 L t p x2222211 x2222212) x222222)))))))))))) (ec20782_6214_1_128 L t p Y ec_h0 (ec20782_6214_1_188 L t p Y ec_h0 s (ec20782_6214_1_196 L t p Y ec_h0 s (ec20782_6214_1_201 L t p Y ec_h0 s (ec20782_6214_1_220 L t p Y ec_h0 s (ec20782_6214_1_215 L t p Y ec_h0 s (ec20782_6214_1_76 L t x121 (ec20782_6214_1_80 L t x1221 x1222))) (ec20782_6214_1_218 L t p Y ec_h0 s (ec20782_6214_1_212 L t p Y ec_h0 s x211 (ec20782_6214_1_102 L t p Y ec_h0 x2121 (ec20782_6214_1_125 L t p Y ec_h0 x21221 (ec20782_6214_1_91 L t p (ec20782_6214_1_69 L t p x2122211 x2122212) x212222)))) (ec20782_6214_1_217 L t p Y ec_h0 s (ec20782_6214_1_213 L t p Y ec_h0 s x2211 (ec20782_6214_1_135 L t p Y ec_h0 (ec20782_6214_1_125 L t p Y ec_h0 x221211 (ec20782_6214_1_91 L t p (ec20782_6214_1_69 L t p x22121211 x22121212) x2212122)) (ec20782_6214_1_108 L t p Y ec_h0 (ec20782_6214_1_80 L t x2212211 x2212212) (ec20782_6214_1_106 L t p Y ec_h0 x2212221 (ec20782_6214_1_95 L t p (ec20782_6214_1_69 L t p x221222211 x221222212) x22122222))))) (ec20782_6214_1_214 L t p Y ec_h0 s x2221 (ec20782_6214_1_106 L t p Y ec_h0 x22221 (ec20782_6214_1_95 L t p (ec20782_6214_1_69 L t p x2222211 x2222212) x222222)))))))))))))) ↦ ec20782_6214_1_820 L t p (OAI.NumberTheory.Transcendence.CurvePeriods.Bridge.Tiles.Tracks t L) (ec20782_6214_1_912 L t p x221222211 x221222212 x22122222) (ec20782_6214_1_906 L t p x2222211 x2222212 x222222) (ec20782_6214_1_997 L t p Y ec_h0 s x121 x1221 x1222 x211 x2121 x21221 x2122211 x2122212 x212222 x2211 x221211 x22121211 x22121212 x2212122 x2212211 x2212212 x2212221 x221222211 x221222212 x22122222 x2221 x22221 x2222211 x2222212 x222222 h)

theorem ec20782_6214_1_1000 :
    ∀ (L : Nat) (t : OAI.NumberTheory.Transcendence.CurvePeriods.Bridge.Tiles) (p : OAI.NumberTheory.Transcendence.CurvePeriods.Pace L) (Y : Type) (ec_h0 : Fintype Y) (s : Nat) (x121 : OAI.NumberTheory.Transcendence.CurvePeriods.Bridge.Tiles.D t) (x1221 : OAI.NumberTheory.Transcendence.CurvePeriods.Bridge.Tiles.P t) (x1222 : OAI.NumberTheory.Transcendence.CurvePeriods.Bridge.Tiles.Rest t L) (x211 : OAI.NumberTheory.Transcendence.CurvePeriods.Shape.A (ec20782_6214_1_129 L p s)) (x2121 : OAI.NumberTheory.Transcendence.CurvePeriods.Bridge.Tiles.D t) (x21221 : @OAI.NumberTheory.Transcendence.CurvePeriods.Bridge.Env L p Y ec_h0) (x2122211 : OAI.NumberTheory.Transcendence.CurvePeriods.Bridge.Tiles.P t) (x2122212 : @OAI.NumberTheory.Transcendence.CurvePeriods.Bridge.Buffer L p) (x212222 : OAI.NumberTheory.Transcendence.CurvePeriods.Bridge.Tiles.D t) (x2211 : OAI.NumberTheory.Transcendence.CurvePeriods.Shape.B (ec20782_6214_1_129 L p s)) (x221211 : @OAI.NumberTheory.Transcendence.CurvePeriods.Bridge.Env L p Y ec_h0) (x22121211 : OAI.NumberTheory.Transcendence.CurvePeriods.Bridge.Tiles.P t) (x22121212 : @OAI.NumberTheory.Transcendence.CurvePeriods.Bridge.Buffer L p) (x2212122 : OAI.NumberTheory.Transcendence.CurvePeriods.Bridge.Tiles.D t) (x2212211 : OAI.NumberTheory.Transcendence.CurvePeriods.Bridge.Tiles.P t) (x2212212 : OAI.NumberTheory.Transcendence.CurvePeriods.Bridge.Tiles.Rest t L) (x2212221 : @OAI.NumberTheory.Transcendence.CurvePeriods.Bridge.Env L p Y ec_h0) (x221222211 : OAI.NumberTheory.Transcendence.CurvePeriods.Bridge.Tiles.P t) (x221222212 : @OAI.NumberTheory.Transcendence.CurvePeriods.Bridge.Buffer L p) (x22122222 : OAI.NumberTheory.Transcendence.CurvePeriods.Bridge.Tiles.Tracks t L) (x2221 : OAI.NumberTheory.Transcendence.CurvePeriods.Shape.C (ec20782_6214_1_129 L p s)) (x22221 : @OAI.NumberTheory.Transcendence.CurvePeriods.Bridge.Env L p Y ec_h0) (x2222211 : OAI.NumberTheory.Transcendence.CurvePeriods.Bridge.Tiles.P t) (x2222212 : @OAI.NumberTheory.Transcendence.CurvePeriods.Bridge.Buffer L p) (x222222 : OAI.NumberTheory.Transcendence.CurvePeriods.Bridge.Tiles.Tracks t L), And (ec20782_6214_1_17 t (ec20782_6214_1_63 L t (ec20782_6214_1_94 L t (ec20782_6214_1_203 L t p Y ec_h0 s (ec20782_6214_1_220 L t p Y ec_h0 s (ec20782_6214_1_215 L t p Y ec_h0 s (ec20782_6214_1_76 L t x121 (ec20782_6214_1_80 L t x1221 x1222))) (ec20782_6214_1_218 L t p Y ec_h0 s (ec20782_6214_1_212 L t p Y ec_h0 s x211 (ec20782_6214_1_102 L t p Y ec_h0 x2121 (ec20782_6214_1_125 L t p Y ec_h0 x21221 (ec20782_6214_1_91 L t p (ec20782_6214_1_69 L t p x2122211 x2122212) x212222)))) (ec20782_6214_1_217 L t p Y ec_h0 s (ec20782_6214_1_213 L t p Y ec_h0 s x2211 (ec20782_6214_1_135 L t p Y ec_h0 (ec20782_6214_1_125 L t p Y ec_h0 x221211 (ec20782_6214_1_91 L t p (ec20782_6214_1_69 L t p x22121211 x22121212) x2212122)) (ec20782_6214_1_108 L t p Y ec_h0 (ec20782_6214_1_80 L t x2212211 x2212212) (ec20782_6214_1_106 L t p Y ec_h0 x2212221 (ec20782_6214_1_95 L t p (ec20782_6214_1_69 L t p x221222211 x221222212) x22122222))))) (ec20782_6214_1_214 L t p Y ec_h0 s x2221 (ec20782_6214_1_106 L t p Y ec_h0 x22221 (ec20782_6214_1_95 L t p (ec20782_6214_1_69 L t p x2222211 x2222212) x222222))))))))) (ec20782_6214_1_97 L t p Y ec_h0 (ec20782_6214_1_147 L t p Y ec_h0 (ec20782_6214_1_197 L t p Y ec_h0 s (ec20782_6214_1_201 L t p Y ec_h0 s (ec20782_6214_1_220 L t p Y ec_h0 s (ec20782_6214_1_215 L t p Y ec_h0 s (ec20782_6214_1_76 L t x121 (ec20782_6214_1_80 L t x1221 x1222))) (ec20782_6214_1_218 L t p Y ec_h0 s (ec20782_6214_1_212 L t p Y ec_h0 s x211 (ec20782_6214_1_102 L t p Y ec_h0 x2121 (ec20782_6214_1_125 L t p Y ec_h0 x21221 (ec20782_6214_1_91 L t p (ec20782_6214_1_69 L t p x2122211 x2122212) x212222)))) (ec20782_6214_1_217 L t p Y ec_h0 s (ec20782_6214_1_213 L t p Y ec_h0 s x2211 (ec20782_6214_1_135 L t p Y ec_h0 (ec20782_6214_1_125 L t p Y ec_h0 x221211 (ec20782_6214_1_91 L t p (ec20782_6214_1_69 L t p x22121211 x22121212) x2212122)) (ec20782_6214_1_108 L t p Y ec_h0 (ec20782_6214_1_80 L t x2212211 x2212212) (ec20782_6214_1_106 L t p Y ec_h0 x2212221 (ec20782_6214_1_95 L t p (ec20782_6214_1_69 L t p x221222211 x221222212) x22122222))))) (ec20782_6214_1_214 L t p Y ec_h0 s x2221 (ec20782_6214_1_106 L t p Y ec_h0 x22221 (ec20782_6214_1_95 L t p (ec20782_6214_1_69 L t p x2222211 x2222212) x222222))))))))))) (And (ec20782_6214_1_36 L t (ec20782_6214_1_75 L t (ec20782_6214_1_94 L t (ec20782_6214_1_203 L t p Y ec_h0 s (ec20782_6214_1_220 L t p Y ec_h0 s (ec20782_6214_1_215 L t p Y ec_h0 s (ec20782_6214_1_76 L t x121 (ec20782_6214_1_80 L t x1221 x1222))) (ec20782_6214_1_218 L t p Y ec_h0 s (ec20782_6214_1_212 L t p Y ec_h0 s x211 (ec20782_6214_1_102 L t p Y ec_h0 x2121 (ec20782_6214_1_125 L t p Y ec_h0 x21221 (ec20782_6214_1_91 L t p (ec20782_6214_1_69 L t p x2122211 x2122212) x212222)))) (ec20782_6214_1_217 L t p Y ec_h0 s (ec20782_6214_1_213 L t p Y ec_h0 s x2211 (ec20782_6214_1_135 L t p Y ec_h0 (ec20782_6214_1_125 L t p Y ec_h0 x221211 (ec20782_6214_1_91 L t p (ec20782_6214_1_69 L t p x22121211 x22121212) x2212122)) (ec20782_6214_1_108 L t p Y ec_h0 (ec20782_6214_1_80 L t x2212211 x2212212) (ec20782_6214_1_106 L t p Y ec_h0 x2212221 (ec20782_6214_1_95 L t p (ec20782_6214_1_69 L t p x221222211 x221222212) x22122222))))) (ec20782_6214_1_214 L t p Y ec_h0 s x2221 (ec20782_6214_1_106 L t p Y ec_h0 x22221 (ec20782_6214_1_95 L t p (ec20782_6214_1_69 L t p x2222211 x2222212) x222222))))))))) (ec20782_6214_1_109 L t p Y ec_h0 (ec20782_6214_1_131 L t p Y ec_h0 (ec20782_6214_1_164 L t p Y ec_h0 s (ec20782_6214_1_187 L t p Y ec_h0 s (ec20782_6214_1_196 L t p Y ec_h0 s (ec20782_6214_1_201 L t p Y ec_h0 s (ec20782_6214_1_220 L t p Y ec_h0 s (ec20782_6214_1_215 L t p Y ec_h0 s (ec20782_6214_1_76 L t x121 (ec20782_6214_1_80 L t x1221 x1222))) (ec20782_6214_1_218 L t p Y ec_h0 s (ec20782_6214_1_212 L t p Y ec_h0 s x211 (ec20782_6214_1_102 L t p Y ec_h0 x2121 (ec20782_6214_1_125 L t p Y ec_h0 x21221 (ec20782_6214_1_91 L t p (ec20782_6214_1_69 L t p x2122211 x2122212) x212222)))) (ec20782_6214_1_217 L t p Y ec_h0 s (ec20782_6214_1_213 L t p Y ec_h0 s x2211 (ec20782_6214_1_135 L t p Y ec_h0 (ec20782_6214_1_125 L t p Y ec_h0 x221211 (ec20782_6214_1_91 L t p (ec20782_6214_1_69 L t p x22121211 x22121212) x2212122)) (ec20782_6214_1_108 L t p Y ec_h0 (ec20782_6214_1_80 L t x2212211 x2212212) (ec20782_6214_1_106 L t p Y ec_h0 x2212221 (ec20782_6214_1_95 L t p (ec20782_6214_1_69 L t p x221222211 x221222212) x22122222))))) (ec20782_6214_1_214 L t p Y ec_h0 s x2221 (ec20782_6214_1_106 L t p Y ec_h0 x22221 (ec20782_6214_1_95 L t p (ec20782_6214_1_69 L t p x2222211 x2222212) x222222))))))))))))) (And (ec20782_6214_1_87 L t p Y ec_h0 (ec20782_6214_1_100 L t p Y ec_h0 (ec20782_6214_1_147 L t p Y ec_h0 (ec20782_6214_1_197 L t p Y ec_h0 s (ec20782_6214_1_201 L t p Y ec_h0 s (ec20782_6214_1_220 L t p Y ec_h0 s (ec20782_6214_1_215 L t p Y ec_h0 s (ec20782_6214_1_76 L t x121 (ec20782_6214_1_80 L t x1221 x1222))) (ec20782_6214_1_218 L t p Y ec_h0 s (ec20782_6214_1_212 L t p Y ec_h0 s x211 (ec20782_6214_1_102 L t p Y ec_h0 x2121 (ec20782_6214_1_125 L t p Y ec_h0 x21221 (ec20782_6214_1_91 L t p (ec20782_6214_1_69 L t p x2122211 x2122212) x212222)))) (ec20782_6214_1_217 L t p Y ec_h0 s (ec20782_6214_1_213 L t p Y ec_h0 s x2211 (ec20782_6214_1_135 L t p Y ec_h0 (ec20782_6214_1_125 L t p Y ec_h0 x221211 (ec20782_6214_1_91 L t p (ec20782_6214_1_69 L t p x22121211 x22121212) x2212122)) (ec20782_6214_1_108 L t p Y ec_h0 (ec20782_6214_1_80 L t x2212211 x2212212) (ec20782_6214_1_106 L t p Y ec_h0 x2212221 (ec20782_6214_1_95 L t p (ec20782_6214_1_69 L t p x221222211 x221222212) x22122222))))) (ec20782_6214_1_214 L t p Y ec_h0 s x2221 (ec20782_6214_1_106 L t p Y ec_h0 x22221 (ec20782_6214_1_95 L t p (ec20782_6214_1_69 L t p x2222211 x2222212) x222222)))))))))) (ec20782_6214_1_133 L t p Y ec_h0 (ec20782_6214_1_164 L t p Y ec_h0 s (ec20782_6214_1_187 L t p Y ec_h0 s (ec20782_6214_1_196 L t p Y ec_h0 s (ec20782_6214_1_201 L t p Y ec_h0 s (ec20782_6214_1_220 L t p Y ec_h0 s (ec20782_6214_1_215 L t p Y ec_h0 s (ec20782_6214_1_76 L t x121 (ec20782_6214_1_80 L t x1221 x1222))) (ec20782_6214_1_218 L t p Y ec_h0 s (ec20782_6214_1_212 L t p Y ec_h0 s x211 (ec20782_6214_1_102 L t p Y ec_h0 x2121 (ec20782_6214_1_125 L t p Y ec_h0 x21221 (ec20782_6214_1_91 L t p (ec20782_6214_1_69 L t p x2122211 x2122212) x212222)))) (ec20782_6214_1_217 L t p Y ec_h0 s (ec20782_6214_1_213 L t p Y ec_h0 s x2211 (ec20782_6214_1_135 L t p Y ec_h0 (ec20782_6214_1_125 L t p Y ec_h0 x221211 (ec20782_6214_1_91 L t p (ec20782_6214_1_69 L t p x22121211 x22121212) x2212122)) (ec20782_6214_1_108 L t p Y ec_h0 (ec20782_6214_1_80 L t x2212211 x2212212) (ec20782_6214_1_106 L t p Y ec_h0 x2212221 (ec20782_6214_1_95 L t p (ec20782_6214_1_69 L t p x221222211 x221222212) x22122222))))) (ec20782_6214_1_214 L t p Y ec_h0 s x2221 (ec20782_6214_1_106 L t p Y ec_h0 x22221 (ec20782_6214_1_95 L t p (ec20782_6214_1_69 L t p x2222211 x2222212) x222222)))))))))))) (ec20782_6214_1_92 L t p Y ec_h0 (ec20782_6214_1_117 L t p Y ec_h0 (ec20782_6214_1_131 L t p Y ec_h0 (ec20782_6214_1_164 L t p Y ec_h0 s (ec20782_6214_1_187 L t p Y ec_h0 s (ec20782_6214_1_196 L t p Y ec_h0 s (ec20782_6214_1_201 L t p Y ec_h0 s (ec20782_6214_1_220 L t p Y ec_h0 s (ec20782_6214_1_215 L t p Y ec_h0 s (ec20782_6214_1_76 L t x121 (ec20782_6214_1_80 L t x1221 x1222))) (ec20782_6214_1_218 L t p Y ec_h0 s (ec20782_6214_1_212 L t p Y ec_h0 s x211 (ec20782_6214_1_102 L t p Y ec_h0 x2121 (ec20782_6214_1_125 L t p Y ec_h0 x21221 (ec20782_6214_1_91 L t p (ec20782_6214_1_69 L t p x2122211 x2122212) x212222)))) (ec20782_6214_1_217 L t p Y ec_h0 s (ec20782_6214_1_213 L t p Y ec_h0 s x2211 (ec20782_6214_1_135 L t p Y ec_h0 (ec20782_6214_1_125 L t p Y ec_h0 x221211 (ec20782_6214_1_91 L t p (ec20782_6214_1_69 L t p x22121211 x22121212) x2212122)) (ec20782_6214_1_108 L t p Y ec_h0 (ec20782_6214_1_80 L t x2212211 x2212212) (ec20782_6214_1_106 L t p Y ec_h0 x2212221 (ec20782_6214_1_95 L t p (ec20782_6214_1_69 L t p x221222211 x221222212) x22122222))))) (ec20782_6214_1_214 L t p Y ec_h0 s x2221 (ec20782_6214_1_106 L t p Y ec_h0 x22221 (ec20782_6214_1_95 L t p (ec20782_6214_1_69 L t p x2222211 x2222212) x222222)))))))))))) (ec20782_6214_1_128 L t p Y ec_h0 (ec20782_6214_1_188 L t p Y ec_h0 s (ec20782_6214_1_196 L t p Y ec_h0 s (ec20782_6214_1_201 L t p Y ec_h0 s (ec20782_6214_1_220 L t p Y ec_h0 s (ec20782_6214_1_215 L t p Y ec_h0 s (ec20782_6214_1_76 L t x121 (ec20782_6214_1_80 L t x1221 x1222))) (ec20782_6214_1_218 L t p Y ec_h0 s (ec20782_6214_1_212 L t p Y ec_h0 s x211 (ec20782_6214_1_102 L t p Y ec_h0 x2121 (ec20782_6214_1_125 L t p Y ec_h0 x21221 (ec20782_6214_1_91 L t p (ec20782_6214_1_69 L t p x2122211 x2122212) x212222)))) (ec20782_6214_1_217 L t p Y ec_h0 s (ec20782_6214_1_213 L t p Y ec_h0 s x2211 (ec20782_6214_1_135 L t p Y ec_h0 (ec20782_6214_1_125 L t p Y ec_h0 x221211 (ec20782_6214_1_91 L t p (ec20782_6214_1_69 L t p x22121211 x22121212) x2212122)) (ec20782_6214_1_108 L t p Y ec_h0 (ec20782_6214_1_80 L t x2212211 x2212212) (ec20782_6214_1_106 L t p Y ec_h0 x2212221 (ec20782_6214_1_95 L t p (ec20782_6214_1_69 L t p x221222211 x221222212) x22122222))))) (ec20782_6214_1_214 L t p Y ec_h0 s x2221 (ec20782_6214_1_106 L t p Y ec_h0 x22221 (ec20782_6214_1_95 L t p (ec20782_6214_1_69 L t p x2222211 x2222212) x222222))))))))))))) → @Eq (@OAI.NumberTheory.Transcendence.CurvePeriods.Bridge.Tiles.Head L t p) (@Prod.fst (@OAI.NumberTheory.Transcendence.CurvePeriods.Bridge.Tiles.Head L t p) (OAI.NumberTheory.Transcendence.CurvePeriods.Bridge.Tiles.D t) (ec20782_6214_1_908 L t p x2122211 x2122212 x212222)) (@Prod.fst (@OAI.NumberTheory.Transcendence.CurvePeriods.Bridge.Tiles.Head L t p) (OAI.NumberTheory.Transcendence.CurvePeriods.Bridge.Tiles.D t) (ec20782_6214_1_909 L t p x22121211 x22121212 x2212122)) :=
  fun (L : Nat) (t : OAI.NumberTheory.Transcendence.CurvePeriods.Bridge.Tiles) (p : OAI.NumberTheory.Transcendence.CurvePeriods.Pace L) (Y : Type) (ec_h0 : Fintype Y) (s : Nat) (x121 : OAI.NumberTheory.Transcendence.CurvePeriods.Bridge.Tiles.D t) (x1221 : OAI.NumberTheory.Transcendence.CurvePeriods.Bridge.Tiles.P t) (x1222 : OAI.NumberTheory.Transcendence.CurvePeriods.Bridge.Tiles.Rest t L) (x211 : OAI.NumberTheory.Transcendence.CurvePeriods.Shape.A (ec20782_6214_1_129 L p s)) (x2121 : OAI.NumberTheory.Transcendence.CurvePeriods.Bridge.Tiles.D t) (x21221 : @OAI.NumberTheory.Transcendence.CurvePeriods.Bridge.Env L p Y ec_h0) (x2122211 : OAI.NumberTheory.Transcendence.CurvePeriods.Bridge.Tiles.P t) (x2122212 : @OAI.NumberTheory.Transcendence.CurvePeriods.Bridge.Buffer L p) (x212222 : OAI.NumberTheory.Transcendence.CurvePeriods.Bridge.Tiles.D t) (x2211 : OAI.NumberTheory.Transcendence.CurvePeriods.Shape.B (ec20782_6214_1_129 L p s)) (x221211 : @OAI.NumberTheory.Transcendence.CurvePeriods.Bridge.Env L p Y ec_h0) (x22121211 : OAI.NumberTheory.Transcendence.CurvePeriods.Bridge.Tiles.P t) (x22121212 : @OAI.NumberTheory.Transcendence.CurvePeriods.Bridge.Buffer L p) (x2212122 : OAI.NumberTheory.Transcendence.CurvePeriods.Bridge.Tiles.D t) (x2212211 : OAI.NumberTheory.Transcendence.CurvePeriods.Bridge.Tiles.P t) (x2212212 : OAI.NumberTheory.Transcendence.CurvePeriods.Bridge.Tiles.Rest t L) (x2212221 : @OAI.NumberTheory.Transcendence.CurvePeriods.Bridge.Env L p Y ec_h0) (x221222211 : OAI.NumberTheory.Transcendence.CurvePeriods.Bridge.Tiles.P t) (x221222212 : @OAI.NumberTheory.Transcendence.CurvePeriods.Bridge.Buffer L p) (x22122222 : OAI.NumberTheory.Transcendence.CurvePeriods.Bridge.Tiles.Tracks t L) (x2221 : OAI.NumberTheory.Transcendence.CurvePeriods.Shape.C (ec20782_6214_1_129 L p s)) (x22221 : @OAI.NumberTheory.Transcendence.CurvePeriods.Bridge.Env L p Y ec_h0) (x2222211 : OAI.NumberTheory.Transcendence.CurvePeriods.Bridge.Tiles.P t) (x2222212 : @OAI.NumberTheory.Transcendence.CurvePeriods.Bridge.Buffer L p) (x222222 : OAI.NumberTheory.Transcendence.CurvePeriods.Bridge.Tiles.Tracks t L) (h : And (ec20782_6214_1_17 t (ec20782_6214_1_63 L t (ec20782_6214_1_94 L t (ec20782_6214_1_203 L t p Y ec_h0 s (ec20782_6214_1_220 L t p Y ec_h0 s (ec20782_6214_1_215 L t p Y ec_h0 s (ec20782_6214_1_76 L t x121 (ec20782_6214_1_80 L t x1221 x1222))) (ec20782_6214_1_218 L t p Y ec_h0 s (ec20782_6214_1_212 L t p Y ec_h0 s x211 (ec20782_6214_1_102 L t p Y ec_h0 x2121 (ec20782_6214_1_125 L t p Y ec_h0 x21221 (ec20782_6214_1_91 L t p (ec20782_6214_1_69 L t p x2122211 x2122212) x212222)))) (ec20782_6214_1_217 L t p Y ec_h0 s (ec20782_6214_1_213 L t p Y ec_h0 s x2211 (ec20782_6214_1_135 L t p Y ec_h0 (ec20782_6214_1_125 L t p Y ec_h0 x221211 (ec20782_6214_1_91 L t p (ec20782_6214_1_69 L t p x22121211 x22121212) x2212122)) (ec20782_6214_1_108 L t p Y ec_h0 (ec20782_6214_1_80 L t x2212211 x2212212) (ec20782_6214_1_106 L t p Y ec_h0 x2212221 (ec20782_6214_1_95 L t p (ec20782_6214_1_69 L t p x221222211 x221222212) x22122222))))) (ec20782_6214_1_214 L t p Y ec_h0 s x2221 (ec20782_6214_1_106 L t p Y ec_h0 x22221 (ec20782_6214_1_95 L t p (ec20782_6214_1_69 L t p x2222211 x2222212) x222222))))))))) (ec20782_6214_1_97 L t p Y ec_h0 (ec20782_6214_1_147 L t p Y ec_h0 (ec20782_6214_1_197 L t p Y ec_h0 s (ec20782_6214_1_201 L t p Y ec_h0 s (ec20782_6214_1_220 L t p Y ec_h0 s (ec20782_6214_1_215 L t p Y ec_h0 s (ec20782_6214_1_76 L t x121 (ec20782_6214_1_80 L t x1221 x1222))) (ec20782_6214_1_218 L t p Y ec_h0 s (ec20782_6214_1_212 L t p Y ec_h0 s x211 (ec20782_6214_1_102 L t p Y ec_h0 x2121 (ec20782_6214_1_125 L t p Y ec_h0 x21221 (ec20782_6214_1_91 L t p (ec20782_6214_1_69 L t p x2122211 x2122212) x212222)))) (ec20782_6214_1_217 L t p Y ec_h0 s (ec20782_6214_1_213 L t p Y ec_h0 s x2211 (ec20782_6214_1_135 L t p Y ec_h0 (ec20782_6214_1_125 L t p Y ec_h0 x221211 (ec20782_6214_1_91 L t p (ec20782_6214_1_69 L t p x22121211 x22121212) x2212122)) (ec20782_6214_1_108 L t p Y ec_h0 (ec20782_6214_1_80 L t x2212211 x2212212) (ec20782_6214_1_106 L t p Y ec_h0 x2212221 (ec20782_6214_1_95 L t p (ec20782_6214_1_69 L t p x221222211 x221222212) x22122222))))) (ec20782_6214_1_214 L t p Y ec_h0 s x2221 (ec20782_6214_1_106 L t p Y ec_h0 x22221 (ec20782_6214_1_95 L t p (ec20782_6214_1_69 L t p x2222211 x2222212) x222222))))))))))) (And (ec20782_6214_1_36 L t (ec20782_6214_1_75 L t (ec20782_6214_1_94 L t (ec20782_6214_1_203 L t p Y ec_h0 s (ec20782_6214_1_220 L t p Y ec_h0 s (ec20782_6214_1_215 L t p Y ec_h0 s (ec20782_6214_1_76 L t x121 (ec20782_6214_1_80 L t x1221 x1222))) (ec20782_6214_1_218 L t p Y ec_h0 s (ec20782_6214_1_212 L t p Y ec_h0 s x211 (ec20782_6214_1_102 L t p Y ec_h0 x2121 (ec20782_6214_1_125 L t p Y ec_h0 x21221 (ec20782_6214_1_91 L t p (ec20782_6214_1_69 L t p x2122211 x2122212) x212222)))) (ec20782_6214_1_217 L t p Y ec_h0 s (ec20782_6214_1_213 L t p Y ec_h0 s x2211 (ec20782_6214_1_135 L t p Y ec_h0 (ec20782_6214_1_125 L t p Y ec_h0 x221211 (ec20782_6214_1_91 L t p (ec20782_6214_1_69 L t p x22121211 x22121212) x2212122)) (ec20782_6214_1_108 L t p Y ec_h0 (ec20782_6214_1_80 L t x2212211 x2212212) (ec20782_6214_1_106 L t p Y ec_h0 x2212221 (ec20782_6214_1_95 L t p (ec20782_6214_1_69 L t p x221222211 x221222212) x22122222))))) (ec20782_6214_1_214 L t p Y ec_h0 s x2221 (ec20782_6214_1_106 L t p Y ec_h0 x22221 (ec20782_6214_1_95 L t p (ec20782_6214_1_69 L t p x2222211 x2222212) x222222))))))))) (ec20782_6214_1_109 L t p Y ec_h0 (ec20782_6214_1_131 L t p Y ec_h0 (ec20782_6214_1_164 L t p Y ec_h0 s (ec20782_6214_1_187 L t p Y ec_h0 s (ec20782_6214_1_196 L t p Y ec_h0 s (ec20782_6214_1_201 L t p Y ec_h0 s (ec20782_6214_1_220 L t p Y ec_h0 s (ec20782_6214_1_215 L t p Y ec_h0 s (ec20782_6214_1_76 L t x121 (ec20782_6214_1_80 L t x1221 x1222))) (ec20782_6214_1_218 L t p Y ec_h0 s (ec20782_6214_1_212 L t p Y ec_h0 s x211 (ec20782_6214_1_102 L t p Y ec_h0 x2121 (ec20782_6214_1_125 L t p Y ec_h0 x21221 (ec20782_6214_1_91 L t p (ec20782_6214_1_69 L t p x2122211 x2122212) x212222)))) (ec20782_6214_1_217 L t p Y ec_h0 s (ec20782_6214_1_213 L t p Y ec_h0 s x2211 (ec20782_6214_1_135 L t p Y ec_h0 (ec20782_6214_1_125 L t p Y ec_h0 x221211 (ec20782_6214_1_91 L t p (ec20782_6214_1_69 L t p x22121211 x22121212) x2212122)) (ec20782_6214_1_108 L t p Y ec_h0 (ec20782_6214_1_80 L t x2212211 x2212212) (ec20782_6214_1_106 L t p Y ec_h0 x2212221 (ec20782_6214_1_95 L t p (ec20782_6214_1_69 L t p x221222211 x221222212) x22122222))))) (ec20782_6214_1_214 L t p Y ec_h0 s x2221 (ec20782_6214_1_106 L t p Y ec_h0 x22221 (ec20782_6214_1_95 L t p (ec20782_6214_1_69 L t p x2222211 x2222212) x222222))))))))))))) (And (ec20782_6214_1_87 L t p Y ec_h0 (ec20782_6214_1_100 L t p Y ec_h0 (ec20782_6214_1_147 L t p Y ec_h0 (ec20782_6214_1_197 L t p Y ec_h0 s (ec20782_6214_1_201 L t p Y ec_h0 s (ec20782_6214_1_220 L t p Y ec_h0 s (ec20782_6214_1_215 L t p Y ec_h0 s (ec20782_6214_1_76 L t x121 (ec20782_6214_1_80 L t x1221 x1222))) (ec20782_6214_1_218 L t p Y ec_h0 s (ec20782_6214_1_212 L t p Y ec_h0 s x211 (ec20782_6214_1_102 L t p Y ec_h0 x2121 (ec20782_6214_1_125 L t p Y ec_h0 x21221 (ec20782_6214_1_91 L t p (ec20782_6214_1_69 L t p x2122211 x2122212) x212222)))) (ec20782_6214_1_217 L t p Y ec_h0 s (ec20782_6214_1_213 L t p Y ec_h0 s x2211 (ec20782_6214_1_135 L t p Y ec_h0 (ec20782_6214_1_125 L t p Y ec_h0 x221211 (ec20782_6214_1_91 L t p (ec20782_6214_1_69 L t p x22121211 x22121212) x2212122)) (ec20782_6214_1_108 L t p Y ec_h0 (ec20782_6214_1_80 L t x2212211 x2212212) (ec20782_6214_1_106 L t p Y ec_h0 x2212221 (ec20782_6214_1_95 L t p (ec20782_6214_1_69 L t p x221222211 x221222212) x22122222))))) (ec20782_6214_1_214 L t p Y ec_h0 s x2221 (ec20782_6214_1_106 L t p Y ec_h0 x22221 (ec20782_6214_1_95 L t p (ec20782_6214_1_69 L t p x2222211 x2222212) x222222)))))))))) (ec20782_6214_1_133 L t p Y ec_h0 (ec20782_6214_1_164 L t p Y ec_h0 s (ec20782_6214_1_187 L t p Y ec_h0 s (ec20782_6214_1_196 L t p Y ec_h0 s (ec20782_6214_1_201 L t p Y ec_h0 s (ec20782_6214_1_220 L t p Y ec_h0 s (ec20782_6214_1_215 L t p Y ec_h0 s (ec20782_6214_1_76 L t x121 (ec20782_6214_1_80 L t x1221 x1222))) (ec20782_6214_1_218 L t p Y ec_h0 s (ec20782_6214_1_212 L t p Y ec_h0 s x211 (ec20782_6214_1_102 L t p Y ec_h0 x2121 (ec20782_6214_1_125 L t p Y ec_h0 x21221 (ec20782_6214_1_91 L t p (ec20782_6214_1_69 L t p x2122211 x2122212) x212222)))) (ec20782_6214_1_217 L t p Y ec_h0 s (ec20782_6214_1_213 L t p Y ec_h0 s x2211 (ec20782_6214_1_135 L t p Y ec_h0 (ec20782_6214_1_125 L t p Y ec_h0 x221211 (ec20782_6214_1_91 L t p (ec20782_6214_1_69 L t p x22121211 x22121212) x2212122)) (ec20782_6214_1_108 L t p Y ec_h0 (ec20782_6214_1_80 L t x2212211 x2212212) (ec20782_6214_1_106 L t p Y ec_h0 x2212221 (ec20782_6214_1_95 L t p (ec20782_6214_1_69 L t p x221222211 x221222212) x22122222))))) (ec20782_6214_1_214 L t p Y ec_h0 s x2221 (ec20782_6214_1_106 L t p Y ec_h0 x22221 (ec20782_6214_1_95 L t p (ec20782_6214_1_69 L t p x2222211 x2222212) x222222)))))))))))) (ec20782_6214_1_92 L t p Y ec_h0 (ec20782_6214_1_117 L t p Y ec_h0 (ec20782_6214_1_131 L t p Y ec_h0 (ec20782_6214_1_164 L t p Y ec_h0 s (ec20782_6214_1_187 L t p Y ec_h0 s (ec20782_6214_1_196 L t p Y ec_h0 s (ec20782_6214_1_201 L t p Y ec_h0 s (ec20782_6214_1_220 L t p Y ec_h0 s (ec20782_6214_1_215 L t p Y ec_h0 s (ec20782_6214_1_76 L t x121 (ec20782_6214_1_80 L t x1221 x1222))) (ec20782_6214_1_218 L t p Y ec_h0 s (ec20782_6214_1_212 L t p Y ec_h0 s x211 (ec20782_6214_1_102 L t p Y ec_h0 x2121 (ec20782_6214_1_125 L t p Y ec_h0 x21221 (ec20782_6214_1_91 L t p (ec20782_6214_1_69 L t p x2122211 x2122212) x212222)))) (ec20782_6214_1_217 L t p Y ec_h0 s (ec20782_6214_1_213 L t p Y ec_h0 s x2211 (ec20782_6214_1_135 L t p Y ec_h0 (ec20782_6214_1_125 L t p Y ec_h0 x221211 (ec20782_6214_1_91 L t p (ec20782_6214_1_69 L t p x22121211 x22121212) x2212122)) (ec20782_6214_1_108 L t p Y ec_h0 (ec20782_6214_1_80 L t x2212211 x2212212) (ec20782_6214_1_106 L t p Y ec_h0 x2212221 (ec20782_6214_1_95 L t p (ec20782_6214_1_69 L t p x221222211 x221222212) x22122222))))) (ec20782_6214_1_214 L t p Y ec_h0 s x2221 (ec20782_6214_1_106 L t p Y ec_h0 x22221 (ec20782_6214_1_95 L t p (ec20782_6214_1_69 L t p x2222211 x2222212) x222222)))))))))))) (ec20782_6214_1_128 L t p Y ec_h0 (ec20782_6214_1_188 L t p Y ec_h0 s (ec20782_6214_1_196 L t p Y ec_h0 s (ec20782_6214_1_201 L t p Y ec_h0 s (ec20782_6214_1_220 L t p Y ec_h0 s (ec20782_6214_1_215 L t p Y ec_h0 s (ec20782_6214_1_76 L t x121 (ec20782_6214_1_80 L t x1221 x1222))) (ec20782_6214_1_218 L t p Y ec_h0 s (ec20782_6214_1_212 L t p Y ec_h0 s x211 (ec20782_6214_1_102 L t p Y ec_h0 x2121 (ec20782_6214_1_125 L t p Y ec_h0 x21221 (ec20782_6214_1_91 L t p (ec20782_6214_1_69 L t p x2122211 x2122212) x212222)))) (ec20782_6214_1_217 L t p Y ec_h0 s (ec20782_6214_1_213 L t p Y ec_h0 s x2211 (ec20782_6214_1_135 L t p Y ec_h0 (ec20782_6214_1_125 L t p Y ec_h0 x221211 (ec20782_6214_1_91 L t p (ec20782_6214_1_69 L t p x22121211 x22121212) x2212122)) (ec20782_6214_1_108 L t p Y ec_h0 (ec20782_6214_1_80 L t x2212211 x2212212) (ec20782_6214_1_106 L t p Y ec_h0 x2212221 (ec20782_6214_1_95 L t p (ec20782_6214_1_69 L t p x221222211 x221222212) x22122222))))) (ec20782_6214_1_214 L t p Y ec_h0 s x2221 (ec20782_6214_1_106 L t p Y ec_h0 x22221 (ec20782_6214_1_95 L t p (ec20782_6214_1_69 L t p x2222211 x2222212) x222222)))))))))))))) ↦ ec20782_6214_1_925 L t p x2122211 x2122212 x212222 (ec20782_6214_1_909 L t p x22121211 x22121212 x2212122) (ec20782_6214_1_998 L t p Y ec_h0 s x121 x1221 x1222 x211 x2121 x21221 x2122211 x2122212 x212222 x2211 x221211 x22121211 x22121212 x2212122 x2212211 x2212212 x2212221 x221222211 x221222212 x22122222 x2221 x22221 x2222211 x2222212 x222222 h)

theorem ec20782_6214_1_1037 :
    ∀ (L : Nat) (t : OAI.NumberTheory.Transcendence.CurvePeriods.Bridge.Tiles) {x y : Prod (OAI.NumberTheory.Transcendence.CurvePeriods.Bridge.Tiles.P t) (OAI.NumberTheory.Transcendence.CurvePeriods.Bridge.Tiles.Rest t L)}, @Eq (OAI.NumberTheory.Transcendence.CurvePeriods.Bridge.Tiles.P t) (@Prod.fst (OAI.NumberTheory.Transcendence.CurvePeriods.Bridge.Tiles.P t) (OAI.NumberTheory.Transcendence.CurvePeriods.Bridge.Tiles.Rest t L) x) (@Prod.fst (OAI.NumberTheory.Transcendence.CurvePeriods.Bridge.Tiles.P t) (OAI.NumberTheory.Transcendence.CurvePeriods.Bridge.Tiles.Rest t L) y) → @Eq (OAI.NumberTheory.Transcendence.CurvePeriods.Bridge.Tiles.Rest t L) (@Prod.snd (OAI.NumberTheory.Transcendence.CurvePeriods.Bridge.Tiles.P t) (OAI.NumberTheory.Transcendence.CurvePeriods.Bridge.Tiles.Rest t L) x) (@Prod.snd (OAI.NumberTheory.Transcendence.CurvePeriods.Bridge.Tiles.P t) (OAI.NumberTheory.Transcendence.CurvePeriods.Bridge.Tiles.Rest t L) y) → @Eq (Prod (OAI.NumberTheory.Transcendence.CurvePeriods.Bridge.Tiles.P t) (OAI.NumberTheory.Transcendence.CurvePeriods.Bridge.Tiles.Rest t L)) x y :=
  fun (L : Nat) (t : OAI.NumberTheory.Transcendence.CurvePeriods.Bridge.Tiles) ↦ @ec20782_6214_1_793 L t

theorem ec20782_6214_1_1056 :
    ∀ (L : Nat) (t : OAI.NumberTheory.Transcendence.CurvePeriods.Bridge.Tiles) (p : OAI.NumberTheory.Transcendence.CurvePeriods.Pace L) {x y : Prod (OAI.NumberTheory.Transcendence.CurvePeriods.Bridge.Tiles.P t) (@OAI.NumberTheory.Transcendence.CurvePeriods.Bridge.Buffer L p)}, @Eq (OAI.NumberTheory.Transcendence.CurvePeriods.Bridge.Tiles.P t) (@Prod.fst (OAI.NumberTheory.Transcendence.CurvePeriods.Bridge.Tiles.P t) (@OAI.NumberTheory.Transcendence.CurvePeriods.Bridge.Buffer L p) x) (@Prod.fst (OAI.NumberTheory.Transcendence.CurvePeriods.Bridge.Tiles.P t) (@OAI.NumberTheory.Transcendence.CurvePeriods.Bridge.Buffer L p) y) → @Eq (@OAI.NumberTheory.Transcendence.CurvePeriods.Bridge.Buffer L p) (@Prod.snd (OAI.NumberTheory.Transcendence.CurvePeriods.Bridge.Tiles.P t) (@OAI.NumberTheory.Transcendence.CurvePeriods.Bridge.Buffer L p) x) (@Prod.snd (OAI.NumberTheory.Transcendence.CurvePeriods.Bridge.Tiles.P t) (@OAI.NumberTheory.Transcendence.CurvePeriods.Bridge.Buffer L p) y) → @Eq (Prod (OAI.NumberTheory.Transcendence.CurvePeriods.Bridge.Tiles.P t) (@OAI.NumberTheory.Transcendence.CurvePeriods.Bridge.Buffer L p)) x y :=
  fun (L : Nat) (t : OAI.NumberTheory.Transcendence.CurvePeriods.Bridge.Tiles) (p : OAI.NumberTheory.Transcendence.CurvePeriods.Pace L) ↦ @ec20782_6214_1_809 L t p

theorem ec20782_6214_1_1057 :
    ∀ (L : Nat) (t : OAI.NumberTheory.Transcendence.CurvePeriods.Bridge.Tiles) (p : OAI.NumberTheory.Transcendence.CurvePeriods.Pace L) {x y : Prod (@OAI.NumberTheory.Transcendence.CurvePeriods.Bridge.Tiles.Head L t p) (OAI.NumberTheory.Transcendence.CurvePeriods.Bridge.Tiles.Tracks t L)}, @Eq (@OAI.NumberTheory.Transcendence.CurvePeriods.Bridge.Tiles.Head L t p) (@Prod.fst (@OAI.NumberTheory.Transcendence.CurvePeriods.Bridge.Tiles.Head L t p) (OAI.NumberTheory.Transcendence.CurvePeriods.Bridge.Tiles.Tracks t L) x) (@Prod.fst (@OAI.NumberTheory.Transcendence.CurvePeriods.Bridge.Tiles.Head L t p) (OAI.NumberTheory.Transcendence.CurvePeriods.Bridge.Tiles.Tracks t L) y) → @Eq (OAI.NumberTheory.Transcendence.CurvePeriods.Bridge.Tiles.Tracks t L) (@Prod.snd (@OAI.NumberTheory.Transcendence.CurvePeriods.Bridge.Tiles.Head L t p) (OAI.NumberTheory.Transcendence.CurvePeriods.Bridge.Tiles.Tracks t L) x) (@Prod.snd (@OAI.NumberTheory.Transcendence.CurvePeriods.Bridge.Tiles.Head L t p) (OAI.NumberTheory.Transcendence.CurvePeriods.Bridge.Tiles.Tracks t L) y) → @Eq (Prod (@OAI.NumberTheory.Transcendence.CurvePeriods.Bridge.Tiles.Head L t p) (OAI.NumberTheory.Transcendence.CurvePeriods.Bridge.Tiles.Tracks t L)) x y :=
  fun (L : Nat) (t : OAI.NumberTheory.Transcendence.CurvePeriods.Bridge.Tiles) (p : OAI.NumberTheory.Transcendence.CurvePeriods.Pace L) ↦ @ec20782_6214_1_812 L t p

variable {D : Type} [Fintype D]

@[reducible] noncomputable def ec20782_7070_1_13 :
    (L : Nat) → [Mul (OAI.NumberTheory.Transcendence.CurvePeriods.Bridge.Poly L)] → HMul (OAI.NumberTheory.Transcendence.CurvePeriods.Bridge.Poly L) (OAI.NumberTheory.Transcendence.CurvePeriods.Bridge.Poly L) (OAI.NumberTheory.Transcendence.CurvePeriods.Bridge.Poly L) :=
  fun (L : Nat) ↦ @instHMul (OAI.NumberTheory.Transcendence.CurvePeriods.Bridge.Poly L)

@[reducible] noncomputable def ec20782_7070_1_46 :
    (L : Nat) → [self : HMul (OAI.NumberTheory.Transcendence.CurvePeriods.Bridge.Poly L) (OAI.NumberTheory.Transcendence.CurvePeriods.Bridge.Poly L) (OAI.NumberTheory.Transcendence.CurvePeriods.Bridge.Poly L)] → OAI.NumberTheory.Transcendence.CurvePeriods.Bridge.Poly L → OAI.NumberTheory.Transcendence.CurvePeriods.Bridge.Poly L → OAI.NumberTheory.Transcendence.CurvePeriods.Bridge.Poly L :=
  fun (L : Nat) ↦ @HMul.hMul (OAI.NumberTheory.Transcendence.CurvePeriods.Bridge.Poly L) (OAI.NumberTheory.Transcendence.CurvePeriods.Bridge.Poly L) (OAI.NumberTheory.Transcendence.CurvePeriods.Bridge.Poly L)

end

open scoped Matrix.Norms.Operator OAI.NumberTheory.Transcendence.MvPolynomialNorm

end Script
end OAI.NumberTheory.Transcendence.CurvePeriods.Bridge
end
end
end

section
-- module Solutions.OAIQ847CP.Transcendence_Exponential_ME_Estimates
attribute [-instance] _root_.AlgebraicGeometry.Scheme.IdealSheafData.instIsReducedSubschemeVanishingIdeal_solutions _root_.OAI.NumberTheory.Transcendence.zhatFact _root_.OAI.NumberTheory.Transcendence.Arith.Dioph.instIsAlgebraicAlgClosureRat
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

namespace OAI.NumberTheory.Transcendence.Exponential.ME

open Filter Param

@[reducible] noncomputable def ec60404_825_1_11745 :
    Real → Nat → Nat → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env :=
  fun (A : Real) (z m : Nat) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 801272036522109799547076226836976873929627528015307371100902400) ec60404_825_1_3712 (ec60404_825_1_11735 A z m)

@[reducible] noncomputable def ec60404_825_1_11803 :
    Real → Nat → Nat → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env :=
  fun (A : Real) (z m : Nat) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 51982248746170950078333553426903752286445290412080134881520) ec60404_825_1_3717 (ec60404_825_1_11801 A z m)

@[reducible] noncomputable def ec60404_825_1_11854 :
    Nat → Nat → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env :=
  fun (z m : Nat) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 29046920275541477807421306217154341438895551410976) ec60404_825_1_3763 (ec60404_825_1_11846 z m)

@[reducible] noncomputable def ec60404_825_1_11909 :
    Real → Nat → Nat → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env :=
  fun (A : Real) (z m : Nat) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 389866865596282125587501650701778142148339678090600972290400) ec60404_825_1_3903 (ec60404_825_1_11891 A z m)

@[reducible] noncomputable def ec60404_825_1_11942 :
    Real → Nat → Nat → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env :=
  fun (A : Real) (z m : Nat) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 77973373119256425117500330140355628429667935618120210186720) ec60404_825_1_3926 (ec60404_825_1_11938 A z m)

@[reducible] noncomputable def ec60404_825_1_11943 :
    Real → Nat → Nat → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env :=
  fun (A : Real) (z m : Nat) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 25991124373085475039166776713451876143222645206040070062380) ec60404_825_1_3960 (ec60404_825_1_11939 A z m)

@[reducible] noncomputable def ec60404_825_1_12058 :
    Nat → Nat → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env :=
  fun (z m : Nat) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 49808) ec60404_825_1_4161 (ec60404_825_1_12051 z m)

@[reducible] noncomputable def ec60404_825_1_12125 :
    Real → Nat → Nat → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env :=
  fun (A : Real) (z m : Nat) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 5718039430217118386340327138280228384137127468629472103532800) ec60404_825_1_4820 (ec60404_825_1_12119 A z m)

@[reducible] noncomputable def ec60404_825_1_12162 :
    Real → Nat → Nat → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env :=
  fun (A : Real) (z m : Nat) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 519782828153278889401740860595118685386439456865617497310800) ec60404_825_1_4928 (ec60404_825_1_12157 A z m)

@[reducible] noncomputable def ec60404_825_1_12216 :
    Real → Nat → Nat → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env :=
  fun (A : Real) (z m : Nat) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 5718039430217118386340372799752098989274548461189192482713600) ec60404_825_1_4975 (ec60404_825_1_12212 A z m)

@[reducible] noncomputable def ec60404_825_1_12221 :
    Real → Nat → Nat → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env :=
  fun (A : Real) (z m : Nat) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 1455501378520449377738075882033013360440899799555429881584800) ec60404_825_1_5050 (ec60404_825_1_12211 A z m)

@[reducible] noncomputable def ec60404_825_1_16972 :
    Nat → Nat → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env :=
  fun (z m : Nat) ↦ ec60404_825_1_10609 z m

@[reducible] noncomputable def ec60404_825_1_17047 :
    Nat → Nat → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env :=
  fun (z m : Nat) ↦ ec60404_825_1_10971 z m

@[reducible] noncomputable def ec60404_825_1_17062 :
    Nat → Nat → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env :=
  fun (z m : Nat) ↦ ec60404_825_1_10911 z m

@[reducible] noncomputable def ec60404_825_1_17071 :
    Nat → Nat → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env :=
  fun (z m : Nat) ↦ ec60404_825_1_11177 z m

@[reducible] noncomputable def ec60404_825_1_17094 :
    Nat → Nat → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env :=
  fun (z m : Nat) ↦ ec60404_825_1_10762 z m

@[reducible] noncomputable def ec60404_825_1_17103 :
    Nat → Nat → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env :=
  fun (z m : Nat) ↦ ec60404_825_1_10704 z m

@[reducible] noncomputable def ec60404_825_1_17213 :
    Nat → Nat → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env :=
  fun (z m : Nat) ↦ ec60404_825_1_10761 z m

@[reducible] noncomputable def ec60404_825_1_17221 :
    Nat → Nat → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env :=
  fun (z m : Nat) ↦ ec60404_825_1_11033 z m

@[reducible] noncomputable def ec60404_825_1_17279 :
    Nat → Nat → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env :=
  fun (z m : Nat) ↦ ec60404_825_1_11302 z m

@[reducible] noncomputable def ec60404_825_1_17285 :
    Nat → Nat → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env :=
  fun (z m : Nat) ↦ ec60404_825_1_11008 z m

@[reducible] noncomputable def ec60404_825_1_17295 :
    Nat → Nat → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env :=
  fun (z m : Nat) ↦ ec60404_825_1_10372 z m

@[reducible] noncomputable def ec60404_825_1_17324 :
    Nat → Nat → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env :=
  fun (z m : Nat) ↦ ec60404_825_1_11465 z m

@[reducible] noncomputable def ec60404_825_1_17595 :
    Nat → Nat → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env :=
  fun (z m : Nat) ↦ ec60404_825_1_10836 z m

@[reducible] noncomputable def ec60404_825_1_17616 :
    Nat → Nat → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env :=
  fun (z m : Nat) ↦ ec60404_825_1_10463 z m

@[reducible] noncomputable def ec60404_825_1_17666 :
    Nat → Nat → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env :=
  fun (z m : Nat) ↦ ec60404_825_1_11000 z m

@[reducible] noncomputable def ec60404_825_1_17676 :
    Nat → Nat → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env :=
  fun (z m : Nat) ↦ ec60404_825_1_10777 z m

@[reducible] noncomputable def ec60404_825_1_17702 :
    Nat → Nat → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env :=
  fun (z m : Nat) ↦ ec60404_825_1_10752 z m

@[reducible] noncomputable def ec60404_825_1_17710 :
    Nat → Nat → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env :=
  fun (z m : Nat) ↦ ec60404_825_1_10690 z m

@[reducible] noncomputable def ec60404_825_1_17826 :
    Nat → Nat → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env :=
  fun (z m : Nat) ↦ ec60404_825_1_11000 z m

@[reducible] noncomputable def ec60404_825_1_17834 :
    Nat → Nat → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env :=
  fun (z m : Nat) ↦ ec60404_825_1_10777 z m

@[reducible] noncomputable def ec60404_825_1_17859 :
    Nat → Nat → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env :=
  fun (z m : Nat) ↦ ec60404_825_1_10752 z m

@[reducible] noncomputable def ec60404_825_1_17866 :
    Nat → Nat → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env :=
  fun (z m : Nat) ↦ ec60404_825_1_10690 z m

@[reducible] noncomputable def ec60404_825_1_17963 :
    Nat → Nat → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env :=
  fun (z m : Nat) ↦ ec60404_825_1_11000 z m

@[reducible] noncomputable def ec60404_825_1_17968 :
    Nat → Nat → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env :=
  fun (z m : Nat) ↦ ec60404_825_1_10777 z m

@[reducible] noncomputable def ec60404_825_1_17996 :
    Nat → Nat → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env :=
  fun (z m : Nat) ↦ ec60404_825_1_10752 z m

@[reducible] noncomputable def ec60404_825_1_18003 :
    Nat → Nat → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env :=
  fun (z m : Nat) ↦ ec60404_825_1_10690 z m

@[reducible] noncomputable def ec60404_2604_1_190 :
    OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 4) ec60404_2604_1_1 → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 4) ec60404_2604_1_1

@[reducible] noncomputable def ec60404_2604_1_254 :
    OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 4194308) ec60404_2604_1_132 → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 4194308) ec60404_2604_1_132

@[reducible] noncomputable def ec60404_2604_1_265 :
    Real → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 25629227375830138481541122028) ec60404_2604_1_152 → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 25629227375830138481541122028) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 25629227375830138481541122028) ec60404_2604_1_152) :=
  @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 25629227375830138481541122028) ec60404_2604_1_152

@[reducible] noncomputable def ec60404_2604_1_267 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 212770944252174734759821512) ec60404_2604_1_174

@[reducible] noncomputable def ec60404_2604_1_269 :
    Real → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 12) ec60404_2604_1_154 → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 12) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 12) ec60404_2604_1_154) :=
  @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 12) ec60404_2604_1_154

@[reducible] noncomputable def ec60404_2604_1_270 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 25904350386243531658232708) ec60404_2604_1_185

@[reducible] noncomputable def ec60404_2604_1_271 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 1287651728) ec60404_2604_1_125

@[reducible] noncomputable def ec60404_2604_1_275 :
    Real → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 1287651728) ec60404_2604_1_125 → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 1287651728) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 1287651728) ec60404_2604_1_125) :=
  @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 1287651728) ec60404_2604_1_125

@[reducible] noncomputable def ec60404_2604_1_276 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 244) ec60404_2604_1_180

@[reducible] noncomputable def ec60404_2604_1_277 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 4835703278458516699086852) ec60404_2604_1_117

@[reducible] noncomputable def ec60404_2604_1_278 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 49408627293097558316) ec60404_2604_1_163

@[reducible] noncomputable def ec60404_2604_1_281 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 25629227375830138481541121628) ec60404_2604_1_142

@[reducible] noncomputable def ec60404_2604_1_282 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 241785163922925834954355400) ec60404_2604_1_133

@[reducible] noncomputable def ec60404_2604_1_286 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 25904350386243531658232208) ec60404_2604_1_182

@[reducible] noncomputable def ec60404_2604_1_287 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 1076) ec60404_2604_1_169

@[reducible] noncomputable def ec60404_2604_1_288 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 25629227375830138481541122028) ec60404_2604_1_152

@[reducible] noncomputable def ec60404_2604_1_290 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 1039644974923419001563497542275801200086385295552855775641600) ec60404_2604_1_156

@[reducible] noncomputable def ec60404_2604_1_293 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 3359274090604807914148373305755700) ec60404_2604_1_126

@[reducible] noncomputable def ec60404_2604_1_294 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 64) ec60404_2604_1_170

@[reducible] noncomputable def ec60404_2604_1_295 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 2170618320) ec60404_2604_1_162

@[reducible] noncomputable def ec60404_2604_1_296 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 3238043798280441457279176) ec60404_2604_1_138

@[reducible] noncomputable def ec60404_2604_1_298 :
    Real → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 1076) ec60404_2604_1_169 → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 1076) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 1076) ec60404_2604_1_169) :=
  @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 1076) ec60404_2604_1_169

@[reducible] noncomputable def ec60404_2604_1_304 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 20792899498468380031199501761739423460459985024729703514112) ec60404_2604_1_181

@[reducible] noncomputable def ec60404_2604_1_306 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 1039644974923418770719105112179635446033755314672648165785600) ec60404_2604_1_157

@[reducible] noncomputable def ec60404_2604_1_307 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 4258450795097256944104649072993650618507651562227854962445516900) ec60404_2604_1_183

@[reducible] noncomputable def ec60404_2604_1_308 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 4309552204638424027433904861876360159592765092961168936072485478000) ec60404_2604_1_149

@[reducible] noncomputable def ec60404_2604_1_309 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 12) ec60404_2604_1_154

@[reducible] noncomputable def ec60404_2604_1_310 :
    Real → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 217055432) ec60404_2604_1_124 → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 217055432) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 217055432) ec60404_2604_1_124) :=
  @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 217055432) ec60404_2604_1_124

@[reducible] noncomputable def ec60404_2604_1_312 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 991482710765284539763129073471345016576356070621185200) ec60404_2604_1_150

@[reducible] noncomputable def ec60404_2604_1_313 :
    OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 12) ec60404_2604_1_154 → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 12) ec60404_2604_1_154

@[reducible] noncomputable def ec60404_2604_1_319 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 67372048) ec60404_2604_1_186

@[reducible] noncomputable def ec60404_2604_1_320 :
    Real → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 25629227375830138481541121628) ec60404_2604_1_142 → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 25629227375830138481541121628) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 25629227375830138481541121628) ec60404_2604_1_142) :=
  @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 25629227375830138481541121628) ec60404_2604_1_142

@[reducible] noncomputable def ec60404_2604_1_323 :
    Nat → Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.pos ec60404_2604_1_296

@[reducible] noncomputable def ec60404_2604_1_337 :
    Nat → Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.neg ec60404_2604_1_281

@[reducible] noncomputable def ec60404_2604_1_339 :
    Nat → Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.neg ec60404_2604_1_296

@[reducible] noncomputable def ec60404_2604_1_345 :
    Nat → Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.pos ec60404_2604_1_270

@[reducible] noncomputable def ec60404_2604_1_346 :
    Nat → Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.pos ec60404_2604_1_287

@[reducible] noncomputable def ec60404_2604_1_347 :
    Nat → Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.neg ec60404_2604_1_271

@[reducible] noncomputable def ec60404_2604_1_350 :
    Nat → Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.pos ec60404_2604_1_277

@[reducible] noncomputable def ec60404_2604_1_366 :
    Nat → Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.neg ec60404_2604_1_287

@[reducible] noncomputable def ec60404_2604_1_367 :
    Nat → Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.neg ec60404_2604_1_276

@[reducible] noncomputable def ec60404_2604_1_368 :
    Nat → Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.neg ec60404_2604_1_277

@[reducible] noncomputable def ec60404_2604_1_369 :
    Nat → Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.pos ec60404_2604_1_271

@[reducible] noncomputable def ec60404_2604_1_376 :
    Nat → Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.neg ec60404_2604_1_270

@[reducible] noncomputable def ec60404_2604_1_379 :
    Nat → Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.pos ec60404_2604_1_276

@[reducible] noncomputable def ec60404_2604_1_381 :
    Nat → Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.pos ec60404_2604_1_281

@[reducible] noncomputable def ec60404_2604_1_382 :
    Nat → Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.neg ec60404_2604_1_309

@[reducible] noncomputable def ec60404_2604_1_384 :
    Nat → Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.pos ec60404_2604_1_309

@[reducible] noncomputable def ec60404_2604_1_385 :
    Real → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 25629227375830138481541122028) ec60404_2604_1_288 → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 25629227375830138481541122028) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 25629227375830138481541122028) ec60404_2604_1_288) :=
  @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 25629227375830138481541122028) ec60404_2604_1_288

@[reducible] noncomputable def ec60404_2604_1_386 :
    Nat :=
  ec60404_2604_1_337 (nat_lit 1)

@[reducible] noncomputable def ec60404_2604_1_390 :
    Nat :=
  ec60404_2604_1_382 (nat_lit 1)

@[reducible] noncomputable def ec60404_2604_1_392 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 67372048) ec60404_2604_1_319

@[reducible] noncomputable def ec60404_2604_1_397 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 2170618320) ec60404_2604_1_295

@[reducible] noncomputable def ec60404_2604_1_398 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 15863723372244552636210064185071429668540689730233968100) ec60404_2604_1_250

@[reducible] noncomputable def ec60404_2604_1_409 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 4258450795097256944104649072993650618507651562227854962445516900) ec60404_2604_1_307

@[reducible] noncomputable def ec60404_2604_1_411 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 10396762048685810903036733600) ec60404_2604_1_238

@[reducible] noncomputable def ec60404_2604_1_413 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 4309552204638424027433904861876360159592765092961168936072485478000) ec60404_2604_1_308

@[reducible] noncomputable def ec60404_2604_1_416 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 241785163922925834954355400) ec60404_2604_1_282

@[reducible] noncomputable def ec60404_2604_1_421 :
    OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 1076) ec60404_2604_1_287 → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 1076) ec60404_2604_1_287

@[reducible] noncomputable def ec60404_2604_1_422 :
    Nat :=
  ec60404_2604_1_379 (nat_lit 1)

@[reducible] noncomputable def ec60404_2604_1_423 :
    Nat :=
  ec60404_2604_1_339 (nat_lit 1)

@[reducible] noncomputable def ec60404_2604_1_424 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 212770944252174734759821512) ec60404_2604_1_267

@[reducible] noncomputable def ec60404_2604_1_425 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 991482710765284539763129073471345016576356070621185200) ec60404_2604_1_312

@[reducible] noncomputable def ec60404_2604_1_428 :
    Nat :=
  ec60404_2604_1_376 (nat_lit 1)

@[reducible] noncomputable def ec60404_2604_1_429 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 1039644974923419001563497542275801200086385295552855775641600) ec60404_2604_1_290

@[reducible] noncomputable def ec60404_2604_1_434 :
    OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 12) ec60404_2604_1_309 → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 12) ec60404_2604_1_309

@[reducible] noncomputable def ec60404_2604_1_436 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 25904350386243531658232208) ec60404_2604_1_286

@[reducible] noncomputable def ec60404_2604_1_440 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 25629227375830138481541122028) ec60404_2604_1_288

@[reducible] noncomputable def ec60404_2604_1_447 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 120892581961462917477176600) ec60404_2604_1_237

@[reducible] noncomputable def ec60404_2604_1_448 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 64) ec60404_2604_1_294

@[reducible] noncomputable def ec60404_2604_1_457 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 1039644974923418770719105112179635446033755314672648165785600) ec60404_2604_1_306

@[reducible] noncomputable def ec60404_2604_1_462 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 49408627293097558316) ec60404_2604_1_278

@[reducible] noncomputable def ec60404_2604_1_466 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 20792899498468380031199501761739423460459985024729703514112) ec60404_2604_1_304

@[reducible] noncomputable def ec60404_2604_1_470 :
    Real → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 2170618320) ec60404_2604_1_295 → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 2170618320) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 2170618320) ec60404_2604_1_295) :=
  @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 2170618320) ec60404_2604_1_295

@[reducible] noncomputable def ec60404_2604_1_475 :
    OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 1287651728) ec60404_2604_1_271 → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 1287651728) ec60404_2604_1_271

@[reducible] noncomputable def ec60404_2604_1_480 :
    OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 217055432) ec60404_2604_1_258 → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 217055432) ec60404_2604_1_258

@[reducible] noncomputable def ec60404_2604_1_484 :
    Nat :=
  ec60404_2604_1_347 (nat_lit 1)

@[reducible] noncomputable def ec60404_2604_1_487 :
    OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 16) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 16) (nat_lit 1)) :=
  ec60404_2604_1_93 ec60404_2604_1_113 (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.nil (nat_lit 16))

@[reducible] noncomputable def ec60404_2604_1_488 :
    OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 25629227375830138481541121628) ec60404_2604_1_281 → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 25629227375830138481541121628) ec60404_2604_1_281

@[reducible] noncomputable def ec60404_2604_1_491 :
    Nat :=
  ec60404_2604_1_384 (nat_lit 1)

@[reducible] noncomputable def ec60404_2604_1_500 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 3359274090604807914148373305755700) ec60404_2604_1_293

@[reducible] noncomputable def ec60404_2604_1_502 :
    Nat :=
  ec60404_2604_1_366 (nat_lit 1)

@[reducible] noncomputable def ec60404_2604_1_505 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 170335432691452969216682038287435391536998760466866185969493624800) ec60404_2604_1_249

@[reducible] noncomputable def ec60404_2604_1_508 :
    Nat :=
  ec60404_2604_1_368 (nat_lit 1)

@[reducible] noncomputable def ec60404_2604_1_512 :
    Nat :=
  ec60404_2604_1_350 (nat_lit 1)

@[reducible] noncomputable def ec60404_2604_1_519 :
    Nat → Nat :=
  Nat.add ec60404_2604_1_390

@[reducible] noncomputable def ec60404_2604_1_520 :
    Nat → Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.pos ec60404_2604_1_397

@[reducible] noncomputable def ec60404_2604_1_523 :
    Nat → Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.neg ec60404_2604_1_397

@[reducible] noncomputable def ec60404_2604_1_524 :
    Nat → Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.neg ec60404_2604_1_440

@[reducible] noncomputable def ec60404_2604_1_525 :
    Nat → Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.pos ec60404_2604_1_462

@[reducible] noncomputable def ec60404_2604_1_526 :
    Nat → Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.neg ec60404_2604_1_462

@[reducible] noncomputable def ec60404_2604_1_527 :
    Nat → Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.pos ec60404_2604_1_440

@[reducible] noncomputable def ec60404_2604_1_529 :
    Nat → Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.neg ec60404_2604_1_436

@[reducible] noncomputable def ec60404_2604_1_530 :
    Nat → Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.pos ec60404_2604_1_436

@[reducible] noncomputable def ec60404_2604_1_531 :
    OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 10396762048685810903036733600) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 10396762048685810903036733600) (nat_lit 1)) :=
  @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 10396762048685810903036733600) (nat_lit 1) ec60404_2604_1_208 (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.nil (nat_lit 10396762048685810903036733600))

@[reducible] noncomputable def ec60404_2604_1_532 :
    Nat :=
  ec60404_2604_1_345 ec60404_2604_1_84

@[reducible] noncomputable def ec60404_2604_1_534 :
    OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 80) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 80) (nat_lit 1)) :=
  @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 80) (nat_lit 1) ec60404_2604_1_208 (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.nil (nat_lit 80))

@[reducible] noncomputable def ec60404_2604_1_535 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 3359274090604807914148373305755700) ec60404_2604_1_500

@[reducible] noncomputable def ec60404_2604_1_537 :
    OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 244) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 244) (nat_lit 1)) :=
  @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 244) (nat_lit 1) ec60404_2604_1_208 (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.nil (nat_lit 244))

@[reducible] noncomputable def ec60404_2604_1_540 :
    OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 1228) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 1228) (nat_lit 1)) :=
  @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 1228) (nat_lit 1) ec60404_2604_1_208 (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.nil (nat_lit 1228))

@[reducible] noncomputable def ec60404_2604_1_541 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 1039644974923418770719105112179635446033755314672648165785600) ec60404_2604_1_457

@[reducible] noncomputable def ec60404_2604_1_542 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 212770944252174734759821512) ec60404_2604_1_424

@[reducible] noncomputable def ec60404_2604_1_545 :
    OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 25904350386243531658232208) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 25904350386243531658232208) (nat_lit 1)) :=
  @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 25904350386243531658232208) (nat_lit 1) ec60404_2604_1_208 (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.nil (nat_lit 25904350386243531658232208))

@[reducible] noncomputable def ec60404_2604_1_547 :
    OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 20792899498468380031199501761739423460459985024729703514112) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 20792899498468380031199501761739423460459985024729703514112) (nat_lit 1)) :=
  @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 20792899498468380031199501761739423460459985024729703514112) (nat_lit 1) ec60404_2604_1_208 (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.nil (nat_lit 20792899498468380031199501761739423460459985024729703514112))

@[reducible] noncomputable def ec60404_2604_1_548 :
    OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 1039644974923418770719105112179635446033755314672648165785600) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 1039644974923418770719105112179635446033755314672648165785600) (nat_lit 1)) :=
  @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 1039644974923418770719105112179635446033755314672648165785600) (nat_lit 1) ec60404_2604_1_208 (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.nil (nat_lit 1039644974923418770719105112179635446033755314672648165785600))

@[reducible] noncomputable def ec60404_2604_1_549 :
    OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 25904350386243531658232008) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 25904350386243531658232008) (nat_lit 1)) :=
  ec60404_2604_1_40 ec60404_2604_1_208 (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.nil (nat_lit 25904350386243531658232008))

@[reducible] noncomputable def ec60404_2604_1_550 :
    OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 49408627293097558316) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 49408627293097558316) (nat_lit 1)) :=
  @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 49408627293097558316) (nat_lit 1) ec60404_2604_1_208 (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.nil (nat_lit 49408627293097558316))

@[reducible] noncomputable def ec60404_2604_1_551 :
    Nat :=
  ec60404_2604_1_523 (nat_lit 1)

@[reducible] noncomputable def ec60404_2604_1_552 :
    OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 15863723372244552636210064185071429668540689730233968100) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 15863723372244552636210064185071429668540689730233968100) (nat_lit 1)) :=
  @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 15863723372244552636210064185071429668540689730233968100) (nat_lit 1) ec60404_2604_1_208 (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.nil (nat_lit 15863723372244552636210064185071429668540689730233968100))

@[reducible] noncomputable def ec60404_2604_1_554 :
    OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 4835703278458516699086852) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 4835703278458516699086852) (nat_lit 1)) :=
  @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 4835703278458516699086852) (nat_lit 1) ec60404_2604_1_208 (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.nil (nat_lit 4835703278458516699086852))

@[reducible] noncomputable def ec60404_2604_1_558 :
    Nat :=
  ec60404_2604_1_323 ec60404_2604_1_78

@[reducible] noncomputable def ec60404_2604_1_562 :
    OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 2170618320) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 2170618320) (nat_lit 1)) :=
  @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 2170618320) (nat_lit 1) ec60404_2604_1_208 (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.nil (nat_lit 2170618320))

@[reducible] noncomputable def ec60404_2604_1_563 :
    OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 14224938238052) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 14224938238052) (nat_lit 1)) :=
  @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 14224938238052) (nat_lit 1) ec60404_2604_1_208 (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.nil (nat_lit 14224938238052))

@[reducible] noncomputable def ec60404_2604_1_565 :
    Nat :=
  Nat.mul (nat_lit 7) ec60404_2604_1_422

@[reducible] noncomputable def ec60404_2604_1_566 :
    Nat :=
  ec60404_2604_1_347 ec60404_2604_1_7

@[reducible] noncomputable def ec60404_2604_1_567 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 15863723372244552636210064185071429668540689730233968100) ec60404_2604_1_398

@[reducible] noncomputable def ec60404_2604_1_568 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 64) ec60404_2604_1_448

@[reducible] noncomputable def ec60404_2604_1_570 :
    Nat :=
  ec60404_2604_1_382 ec60404_2604_1_69

@[reducible] noncomputable def ec60404_2604_1_572 :
    Nat :=
  ec60404_2604_1_384 ec60404_2604_1_69

@[reducible] noncomputable def ec60404_2604_1_576 :
    Nat :=
  ec60404_2604_1_350 ec60404_2604_1_88

@[reducible] noncomputable def ec60404_2604_1_579 :
    OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 108) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 108) (nat_lit 1)) :=
  @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 108) (nat_lit 1) ec60404_2604_1_208 (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.nil (nat_lit 108))

@[reducible] noncomputable def ec60404_2604_1_582 :
    OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 676) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 676) (nat_lit 1)) :=
  @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 676) (nat_lit 1) ec60404_2604_1_208 (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.nil (nat_lit 676))

@[reducible] noncomputable def ec60404_2604_1_583 :
    OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 25629227375830138481541121228) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 25629227375830138481541121228) (nat_lit 1)) :=
  @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 25629227375830138481541121228) (nat_lit 1) ec60404_2604_1_208 (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.nil (nat_lit 25629227375830138481541121228))

@[reducible] noncomputable def ec60404_2604_1_586 :
    OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 25629227375830138481541121628) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 25629227375830138481541121628) (nat_lit 1)) :=
  @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 25629227375830138481541121628) (nat_lit 1) ec60404_2604_1_208 (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.nil (nat_lit 25629227375830138481541121628))

@[reducible] noncomputable def ec60404_2604_1_588 :
    OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 680) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 680) (nat_lit 1)) :=
  @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 680) (nat_lit 1) ec60404_2604_1_208 (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.nil (nat_lit 680))

@[reducible] noncomputable def ec60404_2604_1_589 :
    Nat :=
  Nat.mul (nat_lit 1048576) ec60404_2604_1_512

@[reducible] noncomputable def ec60404_2604_1_592 :
    OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 1039644974923419001563497542275801200086385295552855775641600) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 1039644974923419001563497542275801200086385295552855775641600) (nat_lit 1)) :=
  @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 1039644974923419001563497542275801200086385295552855775641600) (nat_lit 1) ec60404_2604_1_208 (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.nil (nat_lit 1039644974923419001563497542275801200086385295552855775641600))

@[reducible] noncomputable def ec60404_2604_1_593 :
    OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 217055432) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 217055432) (nat_lit 1)) :=
  @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 217055432) (nat_lit 1) ec60404_2604_1_208 (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.nil (nat_lit 217055432))

@[reducible] noncomputable def ec60404_2604_1_594 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 991482710765284539763129073471345016576356070621185200) ec60404_2604_1_425

@[reducible] noncomputable def ec60404_2604_1_595 :
    OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 16) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 16) (nat_lit 1)) :=
  ec60404_2604_1_93 ec60404_2604_1_208 (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.nil (nat_lit 16))

@[reducible] noncomputable def ec60404_2604_1_598 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 170335432691452969216682038287435391536998760466866185969493624800) ec60404_2604_1_505

@[reducible] noncomputable def ec60404_2604_1_600 :
    OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 25629227375830138481541122028) ec60404_2604_1_440 → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 25629227375830138481541122028) ec60404_2604_1_440

@[reducible] noncomputable def ec60404_2604_1_601 :
    OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 25904350386243531658232708) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 25904350386243531658232708) (nat_lit 1)) :=
  @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 25904350386243531658232708) (nat_lit 1) ec60404_2604_1_208 (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.nil (nat_lit 25904350386243531658232708))

@[reducible] noncomputable def ec60404_2604_1_602 :
    Nat :=
  Nat.mul (nat_lit 69) ec60404_2604_1_502

@[reducible] noncomputable def ec60404_2604_1_605 :
    OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 12) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 12) (nat_lit 1)) :=
  ec60404_2604_1_83 ec60404_2604_1_208 (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.nil (nat_lit 12))

@[reducible] noncomputable def ec60404_2604_1_606 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 4309552204638424027433904861876360159592765092961168936072485478000) ec60404_2604_1_413

@[reducible] noncomputable def ec60404_2604_1_607 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 10396762048685810903036733600) ec60404_2604_1_411

@[reducible] noncomputable def ec60404_2604_1_608 :
    Nat :=
  ec60404_2604_1_381 ec60404_2604_1_82

@[reducible] noncomputable def ec60404_2604_1_609 :
    Nat :=
  ec60404_2604_1_337 ec60404_2604_1_82

@[reducible] noncomputable def ec60404_2604_1_612 :
    OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 1076) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 1076) (nat_lit 1)) :=
  @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 1076) (nat_lit 1) ec60404_2604_1_208 (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.nil (nat_lit 1076))

@[reducible] noncomputable def ec60404_2604_1_615 :
    OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 256292273758301384815411416) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 256292273758301384815411416) (nat_lit 1)) :=
  @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 256292273758301384815411416) (nat_lit 1) ec60404_2604_1_208 (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.nil (nat_lit 256292273758301384815411416))

@[reducible] noncomputable def ec60404_2604_1_616 :
    OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 4) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 4) (nat_lit 1)) :=
  ec60404_2604_1_63 ec60404_2604_1_208 (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.nil (nat_lit 4))

@[reducible] noncomputable def ec60404_2604_1_617 :
    Nat :=
  ec60404_2604_1_524 (nat_lit 1)

@[reducible] noncomputable def ec60404_2604_1_618 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 120892581961462917477176600) ec60404_2604_1_447

@[reducible] noncomputable def ec60404_2604_1_619 :
    Nat :=
  ec60404_2604_1_367 ec60404_2604_1_23

@[reducible] noncomputable def ec60404_2604_1_623 :
    Nat :=
  Nat.mul (nat_lit 207) ec60404_2604_1_484

@[reducible] noncomputable def ec60404_2604_1_625 :
    Nat :=
  ec60404_2604_1_366 ec60404_2604_1_79

@[reducible] noncomputable def ec60404_2604_1_627 :
    Nat :=
  Nat.mul (nat_lit 18446744073709551616) ec60404_2604_1_508

@[reducible] noncomputable def ec60404_2604_1_629 :
    OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 4194308) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 4194308) (nat_lit 1)) :=
  ec60404_2604_1_10 ec60404_2604_1_208 (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.nil (nat_lit 4194308))

@[reducible] noncomputable def ec60404_2604_1_630 :
    OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 3238043798280441568690276) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 3238043798280441568690276) (nat_lit 1)) :=
  @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 3238043798280441568690276) (nat_lit 1) ec60404_2604_1_208 (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.nil (nat_lit 3238043798280441568690276))

@[reducible] noncomputable def ec60404_2604_1_631 :
    Nat :=
  Nat.mul (nat_lit 809510949570110364319744) ec60404_2604_1_428

@[reducible] noncomputable def ec60404_2604_1_636 :
    OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 49408627293097563416) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 49408627293097563416) (nat_lit 1)) :=
  @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 49408627293097563416) (nat_lit 1) ec60404_2604_1_208 (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.nil (nat_lit 49408627293097563416))

@[reducible] noncomputable def ec60404_2604_1_637 :
    OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 1287651728) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 1287651728) (nat_lit 1)) :=
  @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 1287651728) (nat_lit 1) ec60404_2604_1_208 (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.nil (nat_lit 1287651728))

@[reducible] noncomputable def ec60404_2604_1_638 :
    OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 120892581961462917477176600) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 120892581961462917477176600) (nat_lit 1)) :=
  @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 120892581961462917477176600) (nat_lit 1) ec60404_2604_1_208 (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.nil (nat_lit 120892581961462917477176600))

@[reducible] noncomputable def ec60404_2604_1_639 :
    Nat :=
  ec60404_2604_1_369 ec60404_2604_1_7

@[reducible] noncomputable def ec60404_2604_1_640 :
    OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 932238250924572772) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 932238250924572772) (nat_lit 1)) :=
  @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 932238250924572772) (nat_lit 1) ec60404_2604_1_208 (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.nil (nat_lit 932238250924572772))

@[reducible] noncomputable def ec60404_2604_1_643 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 67372048) ec60404_2604_1_392

@[reducible] noncomputable def ec60404_2604_1_645 :
    OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 3359274090604807914148373305755700) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 3359274090604807914148373305755700) (nat_lit 1)) :=
  @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 3359274090604807914148373305755700) (nat_lit 1) ec60404_2604_1_208 (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.nil (nat_lit 3359274090604807914148373305755700))

@[reducible] noncomputable def ec60404_2604_1_648 :
    OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 2170618320) ec60404_2604_1_397 → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 2170618320) ec60404_2604_1_397

@[reducible] noncomputable def ec60404_2604_1_649 :
    OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 25629227375830138481541122028) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 25629227375830138481541122028) (nat_lit 1)) :=
  @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 25629227375830138481541122028) (nat_lit 1) ec60404_2604_1_208 (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.nil (nat_lit 25629227375830138481541122028))

@[reducible] noncomputable def ec60404_2604_1_651 :
    OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 170335432691452969216682038287435391536998760466866185969493624800) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 170335432691452969216682038287435391536998760466866185969493624800) (nat_lit 1)) :=
  @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 170335432691452969216682038287435391536998760466866185969493624800) (nat_lit 1) ec60404_2604_1_208 (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.nil (nat_lit 170335432691452969216682038287435391536998760466866185969493624800))

@[reducible] noncomputable def ec60404_2604_1_653 :
    Nat :=
  Nat.mul (nat_lit 809510949570110364319744) ec60404_2604_1_423

@[reducible] noncomputable def ec60404_2604_1_654 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 20792899498468380031199501761739423460459985024729703514112) ec60404_2604_1_466

@[reducible] noncomputable def ec60404_2604_1_660 :
    Nat :=
  ec60404_2604_1_346 ec60404_2604_1_79

@[reducible] noncomputable def ec60404_2604_1_662 :
    OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 241785163922925834954355400) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 241785163922925834954355400) (nat_lit 1)) :=
  @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 241785163922925834954355400) (nat_lit 1) ec60404_2604_1_208 (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.nil (nat_lit 241785163922925834954355400))

@[reducible] noncomputable def ec60404_2604_1_665 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 241785163922925834954355400) ec60404_2604_1_416

@[reducible] noncomputable def ec60404_2604_1_666 :
    OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 2428) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 2428) (nat_lit 1)) :=
  @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 2428) (nat_lit 1) ec60404_2604_1_208 (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.nil (nat_lit 2428))

@[reducible] noncomputable def ec60404_2604_1_667 :
    Nat :=
  ec60404_2604_1_526 (nat_lit 1)

@[reducible] noncomputable def ec60404_2604_1_672 :
    OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 31040) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 31040) (nat_lit 1)) :=
  @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 31040) (nat_lit 1) ec60404_2604_1_208 (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.nil (nat_lit 31040))

@[reducible] noncomputable def ec60404_2604_1_673 :
    OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 1352) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 1352) (nat_lit 1)) :=
  @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 1352) (nat_lit 1) ec60404_2604_1_208 (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.nil (nat_lit 1352))

@[reducible] noncomputable def ec60404_2604_1_676 :
    OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 4309552204638424027433904861876360159592765092961168936072485478000) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 4309552204638424027433904861876360159592765092961168936072485478000) (nat_lit 1)) :=
  @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 4309552204638424027433904861876360159592765092961168936072485478000) (nat_lit 1) ec60404_2604_1_208 (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.nil (nat_lit 4309552204638424027433904861876360159592765092961168936072485478000))

@[reducible] noncomputable def ec60404_2604_1_677 :
    Nat :=
  ec60404_2604_1_520 (nat_lit 1)

@[reducible] noncomputable def ec60404_2604_1_678 :
    OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 212770944252174734759821512) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 212770944252174734759821512) (nat_lit 1)) :=
  @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 212770944252174734759821512) (nat_lit 1) ec60404_2604_1_208 (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.nil (nat_lit 212770944252174734759821512))

@[reducible] noncomputable def ec60404_2604_1_681 :
    OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 991482710765284539763129073471345016576356070621185200) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 991482710765284539763129073471345016576356070621185200) (nat_lit 1)) :=
  @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 991482710765284539763129073471345016576356070621185200) (nat_lit 1) ec60404_2604_1_208 (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.nil (nat_lit 991482710765284539763129073471345016576356070621185200))

@[reducible] noncomputable def ec60404_2604_1_684 :
    OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 4258450795097256944104649072993650618507651562227854962445516900) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 4258450795097256944104649072993650618507651562227854962445516900) (nat_lit 1)) :=
  @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 4258450795097256944104649072993650618507651562227854962445516900) (nat_lit 1) ec60404_2604_1_208 (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.nil (nat_lit 4258450795097256944104649072993650618507651562227854962445516900))

@[reducible] noncomputable def ec60404_2604_1_685 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 4258450795097256944104649072993650618507651562227854962445516900) ec60404_2604_1_409

@[reducible] noncomputable def ec60404_2604_1_687 :
    OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 3238043798280441457279176) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 3238043798280441457279176) (nat_lit 1)) :=
  @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 3238043798280441457279176) (nat_lit 1) ec60404_2604_1_208 (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.nil (nat_lit 3238043798280441457279176))

@[reducible] noncomputable def ec60404_2604_1_689 :
    Nat :=
  ec60404_2604_1_529 (nat_lit 1)

@[reducible] noncomputable def ec60404_2604_1_691 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 1039644974923419001563497542275801200086385295552855775641600) ec60404_2604_1_429

@[reducible] noncomputable def ec60404_2604_1_692 :
    Nat :=
  Nat.mul (nat_lit 6407306843957534620385280207) ec60404_2604_1_386

@[reducible] noncomputable def ec60404_2604_1_694 :
    Nat → Nat :=
  Nat.add ec60404_2604_1_570

@[reducible] noncomputable def ec60404_2604_1_699 :
    Nat → Nat :=
  Nat.add ec60404_2604_1_602

@[reducible] noncomputable def ec60404_2604_1_706 :
    Nat → Nat :=
  Nat.add ec60404_2604_1_692

@[reducible] noncomputable def ec60404_2604_1_709 :
    Nat → Nat :=
  Nat.add ec60404_2604_1_623

@[reducible] noncomputable def ec60404_2604_1_715 :
    Nat :=
  ec60404_2604_1_368 ec60404_2604_1_117

@[reducible] noncomputable def ec60404_2604_1_716 :
    Nat :=
  Nat.mul (nat_lit 7) ec60404_2604_1_677

@[reducible] noncomputable def ec60404_2604_1_718 :
    OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 264) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 264) (nat_lit 1)) :=
  @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 264) (nat_lit 1) ec60404_2604_1_329 (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.nil (nat_lit 264))

@[reducible] noncomputable def ec60404_2604_1_719 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 64) ec60404_2604_1_568

@[reducible] noncomputable def ec60404_2604_1_720 :
    Nat :=
  ec60404_2604_1_361 ec60404_2604_1_124

@[reducible] noncomputable def ec60404_2604_1_724 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 3359274090604807914148373305755700) ec60404_2604_1_535

@[reducible] noncomputable def ec60404_2604_1_725 :
    Nat :=
  Nat.mul (nat_lit 6476087596560882914557952) ec60404_2604_1_689

@[reducible] noncomputable def ec60404_2604_1_726 :
    Nat :=
  Nat.mul (nat_lit 100) ec60404_2604_1_608

@[reducible] noncomputable def ec60404_2604_1_727 :
    Nat :=
  Nat.mul (nat_lit 6407306843957534620385280207) ec60404_2604_1_617

@[reducible] noncomputable def ec60404_2604_1_730 :
    Nat :=
  ec60404_2604_1_382 ec60404_2604_1_154

@[reducible] noncomputable def ec60404_2604_1_731 :
    Nat :=
  ec60404_2604_1_345 ec60404_2604_1_185

@[reducible] noncomputable def ec60404_2604_1_732 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 1039644974923418770719105112179635446033755314672648165785600) ec60404_2604_1_541

@[reducible] noncomputable def ec60404_2604_1_733 :
    Nat :=
  ec60404_2604_1_347 ec60404_2604_1_125

@[reducible] noncomputable def ec60404_2604_1_736 :
    Nat :=
  ec60404_2604_1_339 ec60404_2604_1_138

@[reducible] noncomputable def ec60404_2604_1_737 :
    Nat :=
  Nat.add (nat_lit 0) ec60404_2604_1_572

@[reducible] noncomputable def ec60404_2604_1_740 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 10396762048685810903036733600) ec60404_2604_1_607

@[reducible] noncomputable def ec60404_2604_1_742 :
    Nat :=
  ec60404_2604_1_379 ec60404_2604_1_180

@[reducible] noncomputable def ec60404_2604_1_743 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 67372048) ec60404_2604_1_643

@[reducible] noncomputable def ec60404_2604_1_748 :
    Nat :=
  ec60404_2604_1_376 ec60404_2604_1_185

@[reducible] noncomputable def ec60404_2604_1_749 :
    Nat :=
  ec60404_2604_1_369 ec60404_2604_1_125

@[reducible] noncomputable def ec60404_2604_1_752 :
    Nat :=
  Nat.mul (nat_lit 54263808) ec60404_2604_1_551

@[reducible] noncomputable def ec60404_2604_1_754 :
    Nat :=
  ec60404_2604_1_530 ec60404_2604_1_30

@[reducible] noncomputable def ec60404_2604_1_755 :
    Nat :=
  Nat.mul (nat_lit 1) ec60404_2604_1_570

@[reducible] noncomputable def ec60404_2604_1_758 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 212770944252174734759821512) ec60404_2604_1_542

@[reducible] noncomputable def ec60404_2604_1_759 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 1039644974923419001563497542275801200086385295552855775641600) ec60404_2604_1_691

@[reducible] noncomputable def ec60404_2604_1_761 :
    Nat :=
  ec60404_2604_1_520 ec60404_2604_1_6

@[reducible] noncomputable def ec60404_2604_1_762 :
    Nat :=
  ec60404_2604_1_384 ec60404_2604_1_154

@[reducible] noncomputable def ec60404_2604_1_763 :
    Nat :=
  ec60404_2604_1_350 ec60404_2604_1_117

@[reducible] noncomputable def ec60404_2604_1_765 :
    Nat :=
  ec60404_2604_1_527 ec60404_2604_1_56

@[reducible] noncomputable def ec60404_2604_1_766 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 170335432691452969216682038287435391536998760466866185969493624800) ec60404_2604_1_598

@[reducible] noncomputable def ec60404_2604_1_767 :
    Nat :=
  ec60404_2604_1_381 ec60404_2604_1_142

@[reducible] noncomputable def ec60404_2604_1_769 :
    Nat :=
  ec60404_2604_1_529 ec60404_2604_1_30

@[reducible] noncomputable def ec60404_2604_1_770 :
    Nat :=
  ec60404_2604_1_337 ec60404_2604_1_142

@[reducible] noncomputable def ec60404_2604_1_772 :
    Nat :=
  Nat.mul (nat_lit 1048576) ec60404_2604_1_566

@[reducible] noncomputable def ec60404_2604_1_773 :
    Nat :=
  ec60404_2604_1_366 ec60404_2604_1_169

@[reducible] noncomputable def ec60404_2604_1_774 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 15863723372244552636210064185071429668540689730233968100) ec60404_2604_1_567

@[reducible] noncomputable def ec60404_2604_1_776 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 4309552204638424027433904861876360159592765092961168936072485478000) ec60404_2604_1_606

@[reducible] noncomputable def ec60404_2604_1_778 :
    OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 12) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 12) (nat_lit 1)) :=
  ec60404_2604_1_83 ec60404_2604_1_329 (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.nil (nat_lit 12))

@[reducible] noncomputable def ec60404_2604_1_779 :
    Nat :=
  ec60404_2604_1_526 ec60404_2604_1_77

@[reducible] noncomputable def ec60404_2604_1_780 :
    Nat :=
  ec60404_2604_1_346 ec60404_2604_1_169

@[reducible] noncomputable def ec60404_2604_1_781 :
    Nat :=
  ec60404_2604_1_323 ec60404_2604_1_138

@[reducible] noncomputable def ec60404_2604_1_782 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 120892581961462917477176600) ec60404_2604_1_618

@[reducible] noncomputable def ec60404_2604_1_783 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 991482710765284539763129073471345016576356070621185200) ec60404_2604_1_594

@[reducible] noncomputable def ec60404_2604_1_786 :
    Nat :=
  ec60404_2604_1_524 ec60404_2604_1_56

@[reducible] noncomputable def ec60404_2604_1_787 :
    Nat :=
  Nat.mul (nat_lit 100) ec60404_2604_1_639

@[reducible] noncomputable def ec60404_2604_1_790 :
    Nat :=
  Nat.mul (nat_lit 12352156823274389504) ec60404_2604_1_667

@[reducible] noncomputable def ec60404_2604_1_791 :
    Real → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 3359274090604807914148373305755700) ec60404_2604_1_535 → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 3359274090604807914148373305755700) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 3359274090604807914148373305755700) ec60404_2604_1_535) :=
  @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 3359274090604807914148373305755700) ec60404_2604_1_535

@[reducible] noncomputable def ec60404_2604_1_793 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 4258450795097256944104649072993650618507651562227854962445516900) ec60404_2604_1_685

@[reducible] noncomputable def ec60404_2604_1_794 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 20792899498468380031199501761739423460459985024729703514112) ec60404_2604_1_654

@[reducible] noncomputable def ec60404_2604_1_795 :
    Nat :=
  Nat.mul (nat_lit 207) ec60404_2604_1_617

@[reducible] noncomputable def ec60404_2604_1_797 :
    Nat :=
  Nat.mul (nat_lit 100) ec60404_2604_1_660

@[reducible] noncomputable def ec60404_2604_1_798 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 241785163922925834954355400) ec60404_2604_1_665

@[reducible] noncomputable def ec60404_2604_1_800 :
    Nat :=
  Nat.mul (nat_lit 64073068439575346203852800) ec60404_2604_1_617

@[reducible] noncomputable def ec60404_2604_1_801 :
    Nat :=
  ec60404_2604_1_367 ec60404_2604_1_180

@[reducible] noncomputable def ec60404_2604_1_803 :
    Nat → Nat :=
  Nat.add ec60404_2604_1_737

@[reducible] noncomputable def ec60404_2604_1_805 :
    Nat → Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.pos ec60404_2604_1_782

@[reducible] noncomputable def ec60404_2604_1_809 :
    Nat → Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.neg ec60404_2604_1_782

@[reducible] noncomputable def ec60404_2604_1_810 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 1039644974923419001563497542275801200086385295552855775641600) ec60404_2604_1_759

@[reducible] noncomputable def ec60404_2604_1_811 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 1039644974923418770719105112179635446033755314672648165785600) ec60404_2604_1_732

@[reducible] noncomputable def ec60404_2604_1_812 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 3359274090604807914148373305755700) ec60404_2604_1_724

@[reducible] noncomputable def ec60404_2604_1_814 :
    Nat :=
  ec60404_2604_1_523 ec60404_2604_1_162

@[reducible] noncomputable def ec60404_2604_1_815 :
    Nat :=
  ec60404_2604_1_520 ec60404_2604_1_162

@[reducible] noncomputable def ec60404_2604_1_818 :
    Nat :=
  Nat.mul (nat_lit 100) ec60404_2604_1_780

@[reducible] noncomputable def ec60404_2604_1_819 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 10396762048685810903036733600) ec60404_2604_1_740

@[reducible] noncomputable def ec60404_2604_1_820 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 67372048) ec60404_2604_1_743

@[reducible] noncomputable def ec60404_2604_1_821 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 20792899498468380031199501761739423460459985024729703514112) ec60404_2604_1_794

@[reducible] noncomputable def ec60404_2604_1_822 :
    Nat :=
  Nat.add (nat_lit 0) ec60404_2604_1_762

@[reducible] noncomputable def ec60404_2604_1_824 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 212770944252174734759821512) ec60404_2604_1_758

@[reducible] noncomputable def ec60404_2604_1_826 :
    Nat :=
  Nat.mul (nat_lit 100) ec60404_2604_1_749

@[reducible] noncomputable def ec60404_2604_1_827 :
    Nat :=
  Nat.mul (nat_lit 65536) ec60404_2604_1_715

@[reducible] noncomputable def ec60404_2604_1_829 :
    Nat :=
  ec60404_2604_1_809 (nat_lit 1)

@[reducible] noncomputable def ec60404_2604_1_830 :
    Nat :=
  ec60404_2604_1_524 ec60404_2604_1_152

@[reducible] noncomputable def ec60404_2604_1_832 :
    Nat :=
  ec60404_2604_1_805 (nat_lit 1)

@[reducible] noncomputable def ec60404_2604_1_833 :
    Nat :=
  Nat.mul (nat_lit 3) ec60404_2604_1_742

@[reducible] noncomputable def ec60404_2604_1_834 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 4258450795097256944104649072993650618507651562227854962445516900) ec60404_2604_1_793

@[reducible] noncomputable def ec60404_2604_1_835 :
    Nat :=
  Nat.mul (nat_lit 8) ec60404_2604_1_748

@[reducible] noncomputable def ec60404_2604_1_836 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 170335432691452969216682038287435391536998760466866185969493624800) ec60404_2604_1_766

@[reducible] noncomputable def ec60404_2604_1_840 :
    Nat :=
  ec60404_2604_1_530 ec60404_2604_1_182

@[reducible] noncomputable def ec60404_2604_1_841 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 4309552204638424027433904861876360159592765092961168936072485478000) ec60404_2604_1_776

@[reducible] noncomputable def ec60404_2604_1_843 :
    Nat :=
  Nat.mul (nat_lit 1048576) ec60404_2604_1_733

@[reducible] noncomputable def ec60404_2604_1_846 :
    Nat :=
  Nat.mul (nat_lit 25) ec60404_2604_1_754

@[reducible] noncomputable def ec60404_2604_1_847 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 64) ec60404_2604_1_719

@[reducible] noncomputable def ec60404_2604_1_848 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 15863723372244552636210064185071429668540689730233968100) ec60404_2604_1_774

@[reducible] noncomputable def ec60404_2604_1_851 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 241785163922925834954355400) ec60404_2604_1_798

@[reducible] noncomputable def ec60404_2604_1_853 :
    Nat :=
  Nat.mul (nat_lit 100) ec60404_2604_1_767

@[reducible] noncomputable def ec60404_2604_1_854 :
    Real → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 3359274090604807914148373305755700) ec60404_2604_1_724 → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 3359274090604807914148373305755700) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 3359274090604807914148373305755700) ec60404_2604_1_724) :=
  @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 3359274090604807914148373305755700) ec60404_2604_1_724

@[reducible] noncomputable def ec60404_2604_1_855 :
    Nat :=
  Nat.mul (nat_lit 10) ec60404_2604_1_801

@[reducible] noncomputable def ec60404_2604_1_858 :
    Nat :=
  Nat.mul (nat_lit 25) ec60404_2604_1_781

@[reducible] noncomputable def ec60404_2604_1_862 :
    Nat :=
  ec60404_2604_1_529 ec60404_2604_1_182

@[reducible] noncomputable def ec60404_2604_1_863 :
    Nat :=
  Nat.mul (nat_lit 25) ec60404_2604_1_731

@[reducible] noncomputable def ec60404_2604_1_864 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 991482710765284539763129073471345016576356070621185200) ec60404_2604_1_783

@[reducible] noncomputable def ec60404_2604_1_866 :
    Nat → Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.pos ec60404_2604_1_820

@[reducible] noncomputable def ec60404_2604_1_868 :
    Nat → Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.neg ec60404_2604_1_820

@[reducible] noncomputable def ec60404_2604_1_869 :
    OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env :=
  ec60404_2604_1_190 ec60404_2604_1_616

@[reducible] noncomputable def ec60404_2604_1_872 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 212770944252174734759821512) ec60404_2604_1_824

@[reducible] noncomputable def ec60404_2604_1_873 :
    Nat :=
  ec60404_2604_1_520 ec60404_2604_1_295

@[reducible] noncomputable def ec60404_2604_1_874 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 10396762048685810903036733600) ec60404_2604_1_819

@[reducible] noncomputable def ec60404_2604_1_875 :
    Nat :=
  ec60404_2604_1_526 ec60404_2604_1_278

@[reducible] noncomputable def ec60404_2604_1_876 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 64) ec60404_2604_1_847

@[reducible] noncomputable def ec60404_2604_1_880 :
    Nat :=
  Nat.mul (nat_lit 10) ec60404_2604_1_814

@[reducible] noncomputable def ec60404_2604_1_883 :
    Nat :=
  ec60404_2604_1_525 ec60404_2604_1_278

@[reducible] noncomputable def ec60404_2604_1_886 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 170335432691452969216682038287435391536998760466866185969493624800) ec60404_2604_1_836

@[reducible] noncomputable def ec60404_2604_1_887 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 4258450795097256944104649072993650618507651562227854962445516900) ec60404_2604_1_834

@[reducible] noncomputable def ec60404_2604_1_888 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 1039644974923418770719105112179635446033755314672648165785600) ec60404_2604_1_811

@[reducible] noncomputable def ec60404_2604_1_889 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 3359274090604807914148373305755700) ec60404_2604_1_812

@[reducible] noncomputable def ec60404_2604_1_890 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 4309552204638424027433904861876360159592765092961168936072485478000) ec60404_2604_1_841

@[reducible] noncomputable def ec60404_2604_1_891 :
    Nat :=
  Nat.mul (nat_lit 64) ec60404_2604_1_815

@[reducible] noncomputable def ec60404_2604_1_892 :
    Nat :=
  ec60404_2604_1_524 ec60404_2604_1_288

@[reducible] noncomputable def ec60404_2604_1_893 :
    Nat :=
  ec60404_2604_1_527 ec60404_2604_1_288

@[reducible] noncomputable def ec60404_2604_1_895 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 15863723372244552636210064185071429668540689730233968100) ec60404_2604_1_848

@[reducible] noncomputable def ec60404_2604_1_896 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 241785163922925834954355400) ec60404_2604_1_851

@[reducible] noncomputable def ec60404_2604_1_897 :
    Nat :=
  ec60404_2604_1_805 ec60404_2604_1_44

@[reducible] noncomputable def ec60404_2604_1_900 :
    Nat :=
  Nat.mul (nat_lit 1048576) ec60404_2604_1_832

@[reducible] noncomputable def ec60404_2604_1_902 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 20792899498468380031199501761739423460459985024729703514112) ec60404_2604_1_821

@[reducible] noncomputable def ec60404_2604_1_904 :
    Nat :=
  Nat.mul (nat_lit 18446744073709551616) ec60404_2604_1_829

@[reducible] noncomputable def ec60404_2604_1_906 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 1039644974923419001563497542275801200086385295552855775641600) ec60404_2604_1_810

@[reducible] noncomputable def ec60404_2604_1_908 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 991482710765284539763129073471345016576356070621185200) ec60404_2604_1_864

@[reducible] noncomputable def ec60404_2604_1_910 :
    Nat :=
  Nat.mul (nat_lit 70) ec60404_2604_1_832

@[reducible] noncomputable def ec60404_2604_1_920 :
    OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 16) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 16) ec60404_2604_1_76) :=
  ec60404_2604_1_146 ec60404_2604_1_109 ec60404_2604_1_487

@[reducible] noncomputable def ec60404_2604_1_925 :
    Nat :=
  Nat.mul (nat_lit 25) ec60404_2604_1_873

@[reducible] noncomputable def ec60404_2604_1_926 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 991482710765284539763129073471345016576356070621185200) ec60404_2604_1_908

@[reducible] noncomputable def ec60404_2604_1_930 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 1039644974923419001563497542275801200086385295552855775641600) ec60404_2604_1_906

@[reducible] noncomputable def ec60404_2604_1_931 :
    Real → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 49408627293097558316) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 49408627293097558316) ec60404_2604_1_77) :=
  fun (a0 : Real) ↦ @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 49408627293097558316) ec60404_2604_1_77 (ec60404_2604_1_8 a0) ec60404_2604_1_550

@[reducible] noncomputable def ec60404_2604_1_932 :
    Nat :=
  Nat.mul (nat_lit 25) ec60404_2604_1_883

@[reducible] noncomputable def ec60404_2604_1_933 :
    Nat :=
  ec60404_2604_1_809 ec60404_2604_1_122

@[reducible] noncomputable def ec60404_2604_1_934 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 3359274090604807914148373305755700) ec60404_2604_1_889

@[reducible] noncomputable def ec60404_2604_1_935 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 20792899498468380031199501761739423460459985024729703514112) ec60404_2604_1_902

@[reducible] noncomputable def ec60404_2604_1_936 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 241785163922925834954355400) ec60404_2604_1_896

@[reducible] noncomputable def ec60404_2604_1_938 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 212770944252174734759821512) ec60404_2604_1_872

@[reducible] noncomputable def ec60404_2604_1_939 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 4309552204638424027433904861876360159592765092961168936072485478000) ec60404_2604_1_890

@[reducible] noncomputable def ec60404_2604_1_940 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 64) ec60404_2604_1_876

@[reducible] noncomputable def ec60404_2604_1_941 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 4258450795097256944104649072993650618507651562227854962445516900) ec60404_2604_1_887

@[reducible] noncomputable def ec60404_2604_1_945 :
    Nat :=
  Nat.mul (nat_lit 100) ec60404_2604_1_893

@[reducible] noncomputable def ec60404_2604_1_946 :
    Nat :=
  ec60404_2604_1_868 ec60404_2604_1_72

@[reducible] noncomputable def ec60404_2604_1_948 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 10396762048685810903036733600) ec60404_2604_1_874

@[reducible] noncomputable def ec60404_2604_1_949 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 1039644974923418770719105112179635446033755314672648165785600) ec60404_2604_1_888

@[reducible] noncomputable def ec60404_2604_1_951 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 170335432691452969216682038287435391536998760466866185969493624800) ec60404_2604_1_886

@[reducible] noncomputable def ec60404_2604_1_953 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 15863723372244552636210064185071429668540689730233968100) ec60404_2604_1_895

@[reducible] noncomputable def ec60404_2604_1_955 :
    OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 4194308) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 4194308) (nat_lit 1)) :=
  ec60404_2604_1_10 ec60404_2604_1_857 (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.nil (nat_lit 4194308))

@[reducible] noncomputable def ec60404_2604_1_956 :
    OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 1228) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 1228) ec60404_2604_1_80) :=
  @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 1228) ec60404_2604_1_80 ec60404_2604_1_113 ec60404_2604_1_540

@[reducible] noncomputable def ec60404_2604_1_957 :
    OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 1076) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 1076) ec60404_2604_1_79) :=
  ec60404_2604_1_134 ec60404_2604_1_109 ec60404_2604_1_612

@[reducible] noncomputable def ec60404_2604_1_958 :
    Nat → Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.pos ec60404_2604_1_938

@[reducible] noncomputable def ec60404_2604_1_959 :
    OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 244) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 244) ec60404_2604_1_23) :=
  @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 244) ec60404_2604_1_23 ec60404_2604_1_113 ec60404_2604_1_537

@[reducible] noncomputable def ec60404_2604_1_960 :
    Nat → Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.neg ec60404_2604_1_938

@[reducible] noncomputable def ec60404_2604_1_962 :
    OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 2428) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 2428) ec60404_2604_1_98) :=
  @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 2428) ec60404_2604_1_98 ec60404_2604_1_113 ec60404_2604_1_666

@[reducible] noncomputable def ec60404_2604_1_963 :
    OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 1287651728) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 1287651728) ec60404_2604_1_7) :=
  ec60404_2604_1_167 ec60404_2604_1_113 ec60404_2604_1_637

@[reducible] noncomputable def ec60404_2604_1_967 :
    Nat :=
  ec60404_2604_1_519 ec60404_2604_1_570

@[reducible] noncomputable def ec60404_2604_1_969 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 1039644974923419001563497542275801200086385295552855775641600) ec60404_2604_1_930

@[reducible] noncomputable def ec60404_2604_1_971 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 991482710765284539763129073471345016576356070621185200) ec60404_2604_1_926

@[reducible] noncomputable def ec60404_2604_1_973 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 1039644974923418770719105112179635446033755314672648165785600) ec60404_2604_1_949

@[reducible] noncomputable def ec60404_2604_1_975 :
    Nat :=
  ec60404_2604_1_960 (nat_lit 1)

@[reducible] noncomputable def ec60404_2604_1_977 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 170335432691452969216682038287435391536998760466866185969493624800) ec60404_2604_1_951

@[reducible] noncomputable def ec60404_2604_1_979 :
    Nat :=
  ec60404_2604_1_694 ec60404_2604_1_390

@[reducible] noncomputable def ec60404_2604_1_980 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 20792899498468380031199501761739423460459985024729703514112) ec60404_2604_1_935

@[reducible] noncomputable def ec60404_2604_1_981 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 241785163922925834954355400) ec60404_2604_1_936

@[reducible] noncomputable def ec60404_2604_1_982 :
    Nat :=
  Nat.mul (nat_lit 100) ec60404_2604_1_933

@[reducible] noncomputable def ec60404_2604_1_983 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 3359274090604807914148373305755700) ec60404_2604_1_934

@[reducible] noncomputable def ec60404_2604_1_984 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 4258450795097256944104649072993650618507651562227854962445516900) ec60404_2604_1_941

@[reducible] noncomputable def ec60404_2604_1_986 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 64) ec60404_2604_1_940

@[reducible] noncomputable def ec60404_2604_1_987 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 4309552204638424027433904861876360159592765092961168936072485478000) ec60404_2604_1_939

@[reducible] noncomputable def ec60404_2604_1_990 :
    Nat :=
  ec60404_2604_1_958 (nat_lit 1)

@[reducible] noncomputable def ec60404_2604_1_992 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 10396762048685810903036733600) ec60404_2604_1_948

@[reducible] noncomputable def ec60404_2604_1_993 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 15863723372244552636210064185071429668540689730233968100) ec60404_2604_1_953

@[reducible] noncomputable def ec60404_2604_1_999 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 991482710765284539763129073471345016576356070621185200) ec60404_2604_1_971

@[reducible] noncomputable def ec60404_2604_1_1000 :
    Nat :=
  Nat.add ec60404_2604_1_730 ec60404_2604_1_390

@[reducible] noncomputable def ec60404_2604_1_1002 :
    Nat :=
  ec60404_2604_1_866 ec60404_2604_1_319

@[reducible] noncomputable def ec60404_2604_1_1004 :
    Nat :=
  ec60404_2604_1_960 ec60404_2604_1_62

@[reducible] noncomputable def ec60404_2604_1_1006 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 1039644974923418770719105112179635446033755314672648165785600) ec60404_2604_1_973

@[reducible] noncomputable def ec60404_2604_1_1007 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 4258450795097256944104649072993650618507651562227854962445516900) ec60404_2604_1_984

@[reducible] noncomputable def ec60404_2604_1_1008 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 10396762048685810903036733600) ec60404_2604_1_992

@[reducible] noncomputable def ec60404_2604_1_1010 :
    Nat :=
  Nat.add ec60404_2604_1_576 ec60404_2604_1_589

@[reducible] noncomputable def ec60404_2604_1_1013 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 4309552204638424027433904861876360159592765092961168936072485478000) ec60404_2604_1_987

@[reducible] noncomputable def ec60404_2604_1_1014 :
    Nat :=
  Nat.add (nat_lit 0) ec60404_2604_1_990

@[reducible] noncomputable def ec60404_2604_1_1015 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 1039644974923419001563497542275801200086385295552855775641600) ec60404_2604_1_969

@[reducible] noncomputable def ec60404_2604_1_1016 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 64) ec60404_2604_1_986

@[reducible] noncomputable def ec60404_2604_1_1017 :
    Nat :=
  ec60404_2604_1_958 ec60404_2604_1_62

@[reducible] noncomputable def ec60404_2604_1_1018 :
    Nat :=
  ec60404_2604_1_519 ec60404_2604_1_755

@[reducible] noncomputable def ec60404_2604_1_1023 :
    Nat :=
  Nat.mul (nat_lit 18446744073709551616) ec60404_2604_1_975

@[reducible] noncomputable def ec60404_2604_1_1026 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 241785163922925834954355400) ec60404_2604_1_981

@[reducible] noncomputable def ec60404_2604_1_1027 :
    Nat :=
  ec60404_2604_1_805 ec60404_2604_1_447

@[reducible] noncomputable def ec60404_2604_1_1029 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 3359274090604807914148373305755700) ec60404_2604_1_983

@[reducible] noncomputable def ec60404_2604_1_1030 :
    Nat :=
  ec60404_2604_1_809 ec60404_2604_1_447

@[reducible] noncomputable def ec60404_2604_1_1033 :
    Nat :=
  ec60404_2604_1_868 ec60404_2604_1_319

@[reducible] noncomputable def ec60404_2604_1_1034 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 170335432691452969216682038287435391536998760466866185969493624800) ec60404_2604_1_977

@[reducible] noncomputable def ec60404_2604_1_1035 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 15863723372244552636210064185071429668540689730233968100) ec60404_2604_1_993

@[reducible] noncomputable def ec60404_2604_1_1039 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 20792899498468380031199501761739423460459985024729703514112) ec60404_2604_1_980

@[reducible] noncomputable def ec60404_2604_1_1040 :
    Nat → Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.pos ec60404_2604_1_1008

@[reducible] noncomputable def ec60404_2604_1_1042 :
    Nat → Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.neg ec60404_2604_1_1008

@[reducible] noncomputable def ec60404_2604_1_1043 :
    OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 241785163922925834954355400) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 241785163922925834954355400) ec60404_2604_1_43) :=
  @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 241785163922925834954355400) ec60404_2604_1_43 ec60404_2604_1_329 ec60404_2604_1_662

@[reducible] noncomputable def ec60404_2604_1_1045 :
    OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 2170618320) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 2170618320) ec60404_2604_1_6) :=
  @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 2170618320) ec60404_2604_1_6 ec60404_2604_1_329 ec60404_2604_1_562

@[reducible] noncomputable def ec60404_2604_1_1046 :
    OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 4194308) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 4194308) ec60404_2604_1_91) :=
  ec60404_2604_1_184 ec60404_2604_1_342 ec60404_2604_1_629

@[reducible] noncomputable def ec60404_2604_1_1048 :
    OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 170335432691452969216682038287435391536998760466866185969493624800) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 170335432691452969216682038287435391536998760466866185969493624800) ec60404_2604_1_11) :=
  @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 170335432691452969216682038287435391536998760466866185969493624800) ec60404_2604_1_11 ec60404_2604_1_329 ec60404_2604_1_651

@[reducible] noncomputable def ec60404_2604_1_1049 :
    OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 4258450795097256944104649072993650618507651562227854962445516900) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 4258450795097256944104649072993650618507651562227854962445516900) ec60404_2604_1_51) :=
  @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 4258450795097256944104649072993650618507651562227854962445516900) ec60404_2604_1_51 ec60404_2604_1_329 ec60404_2604_1_684

@[reducible] noncomputable def ec60404_2604_1_1050 :
    OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 10396762048685810903036733600) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 10396762048685810903036733600) ec60404_2604_1_75) :=
  @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 10396762048685810903036733600) ec60404_2604_1_75 ec60404_2604_1_329 ec60404_2604_1_531

@[reducible] noncomputable def ec60404_2604_1_1051 :
    OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 4309552204638424027433904861876360159592765092961168936072485478000) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 4309552204638424027433904861876360159592765092961168936072485478000) ec60404_2604_1_90) :=
  @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 4309552204638424027433904861876360159592765092961168936072485478000) ec60404_2604_1_90 ec60404_2604_1_329 ec60404_2604_1_676

@[reducible] noncomputable def ec60404_2604_1_1052 :
    OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 1039644974923418770719105112179635446033755314672648165785600) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 1039644974923418770719105112179635446033755314672648165785600) ec60404_2604_1_107) :=
  @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 1039644974923418770719105112179635446033755314672648165785600) ec60404_2604_1_107 ec60404_2604_1_329 ec60404_2604_1_548

@[reducible] noncomputable def ec60404_2604_1_1053 :
    OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 3359274090604807914148373305755700) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 3359274090604807914148373305755700) ec60404_2604_1_105) :=
  @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 3359274090604807914148373305755700) ec60404_2604_1_105 ec60404_2604_1_329 ec60404_2604_1_645

@[reducible] noncomputable def ec60404_2604_1_1054 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 991482710765284539763129073471345016576356070621185200) ec60404_2604_1_999

@[reducible] noncomputable def ec60404_2604_1_1055 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 64) ec60404_2604_1_1016

@[reducible] noncomputable def ec60404_2604_1_1056 :
    Nat :=
  Nat.add ec60404_2604_1_627 ec60404_2604_1_763

@[reducible] noncomputable def ec60404_2604_1_1057 :
    Nat :=
  Nat.mul (nat_lit 44) ec60404_2604_1_1030

@[reducible] noncomputable def ec60404_2604_1_1058 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 3359274090604807914148373305755700) ec60404_2604_1_1029

@[reducible] noncomputable def ec60404_2604_1_1059 :
    Nat :=
  Nat.add ec60404_2604_1_773 ec60404_2604_1_660

@[reducible] noncomputable def ec60404_2604_1_1060 :
    Nat :=
  ec60404_2604_1_809 ec60404_2604_1_618

@[reducible] noncomputable def ec60404_2604_1_1062 :
    Nat :=
  ec60404_2604_1_709 ec60404_2604_1_787

@[reducible] noncomputable def ec60404_2604_1_1063 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 4309552204638424027433904861876360159592765092961168936072485478000) ec60404_2604_1_1013

@[reducible] noncomputable def ec60404_2604_1_1065 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 15863723372244552636210064185071429668540689730233968100) ec60404_2604_1_1035

@[reducible] noncomputable def ec60404_2604_1_1066 :
    Nat :=
  ec60404_2604_1_866 ec60404_2604_1_392

@[reducible] noncomputable def ec60404_2604_1_1067 :
    Nat :=
  Nat.add ec60404_2604_1_659 ec60404_2604_1_720

@[reducible] noncomputable def ec60404_2604_1_1068 :
    Nat :=
  Nat.add ec60404_2604_1_736 ec60404_2604_1_558

@[reducible] noncomputable def ec60404_2604_1_1069 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 1039644974923419001563497542275801200086385295552855775641600) ec60404_2604_1_1015

@[reducible] noncomputable def ec60404_2604_1_1070 :
    Nat :=
  ec60404_2604_1_1042 (nat_lit 1)

@[reducible] noncomputable def ec60404_2604_1_1072 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 20792899498468380031199501761739423460459985024729703514112) ec60404_2604_1_1039

@[reducible] noncomputable def ec60404_2604_1_1074 :
    Nat :=
  ec60404_2604_1_958 ec60404_2604_1_174

@[reducible] noncomputable def ec60404_2604_1_1075 :
    Nat :=
  ec60404_2604_1_706 ec60404_2604_1_726

@[reducible] noncomputable def ec60404_2604_1_1076 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 1039644974923418770719105112179635446033755314672648165785600) ec60404_2604_1_1006

@[reducible] noncomputable def ec60404_2604_1_1077 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 241785163922925834954355400) ec60404_2604_1_1026

@[reducible] noncomputable def ec60404_2604_1_1079 :
    Nat :=
  Nat.mul (nat_lit 43) ec60404_2604_1_1027

@[reducible] noncomputable def ec60404_2604_1_1080 :
    Nat :=
  ec60404_2604_1_694 ec60404_2604_1_730

@[reducible] noncomputable def ec60404_2604_1_1081 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 4258450795097256944104649072993650618507651562227854962445516900) ec60404_2604_1_1007

@[reducible] noncomputable def ec60404_2604_1_1083 :
    Nat :=
  ec60404_2604_1_805 ec60404_2604_1_618

@[reducible] noncomputable def ec60404_2604_1_1084 :
    Nat :=
  Nat.add ec60404_2604_1_625 ec60404_2604_1_780

@[reducible] noncomputable def ec60404_2604_1_1085 :
    Nat :=
  ec60404_2604_1_868 ec60404_2604_1_392

@[reducible] noncomputable def ec60404_2604_1_1087 :
    OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 16) ec60404_2604_1_115 ec60404_2604_1_920

@[reducible] noncomputable def ec60404_2604_1_1089 :
    Nat :=
  Nat.add ec60404_2604_1_770 ec60404_2604_1_608

@[reducible] noncomputable def ec60404_2604_1_1091 :
    Nat :=
  ec60404_2604_1_699 ec60404_2604_1_797

@[reducible] noncomputable def ec60404_2604_1_1092 :
    Nat :=
  ec60404_2604_1_1040 (nat_lit 1)

@[reducible] noncomputable def ec60404_2604_1_1093 :
    Nat :=
  Nat.add ec60404_2604_1_609 ec60404_2604_1_767

@[reducible] noncomputable def ec60404_2604_1_1094 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 170335432691452969216682038287435391536998760466866185969493624800) ec60404_2604_1_1034

@[reducible] noncomputable def ec60404_2604_1_1099 :
    Nat :=
  Nat.mul (Nat.succ (nat_lit 53192736063043683640934399)) ec60404_2604_1_1014

@[reducible] noncomputable def ec60404_2604_1_1101 :
    Nat :=
  ec60404_2604_1_958 ec60404_2604_1_267

@[reducible] noncomputable def ec60404_2604_1_1102 :
    Nat :=
  ec60404_2604_1_960 ec60404_2604_1_267

@[reducible] noncomputable def ec60404_2604_1_1103 :
    Nat :=
  Nat.add ec60404_2604_1_800 ec60404_2604_1_765

@[reducible] noncomputable def ec60404_2604_1_1104 :
    Nat :=
  Nat.mul (nat_lit 65536) ec60404_2604_1_1060

@[reducible] noncomputable def ec60404_2604_1_1105 :
    Nat :=
  Nat.mul (nat_lit 1048576) ec60404_2604_1_1092

@[reducible] noncomputable def ec60404_2604_1_1106 :
    Nat :=
  ec60404_2604_1_1042 ec60404_2604_1_75

@[reducible] noncomputable def ec60404_2604_1_1108 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 4309552204638424027433904861876360159592765092961168936072485478000) ec60404_2604_1_1063

@[reducible] noncomputable def ec60404_2604_1_1109 :
    Nat :=
  Nat.add (nat_lit 0) ec60404_2604_1_1092

@[reducible] noncomputable def ec60404_2604_1_1111 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 1039644974923419001563497542275801200086385295552855775641600) ec60404_2604_1_1069

@[reducible] noncomputable def ec60404_2604_1_1113 :
    Nat :=
  Nat.add ec60404_2604_1_653 ec60404_2604_1_858

@[reducible] noncomputable def ec60404_2604_1_1114 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 15863723372244552636210064185071429668540689730233968100) ec60404_2604_1_1065

@[reducible] noncomputable def ec60404_2604_1_1115 :
    Nat :=
  Nat.add ec60404_2604_1_855 ec60404_2604_1_565

@[reducible] noncomputable def ec60404_2604_1_1116 :
    Nat :=
  Nat.add ec60404_2604_1_631 ec60404_2604_1_863

@[reducible] noncomputable def ec60404_2604_1_1117 :
    Nat :=
  ec60404_2604_1_1040 ec60404_2604_1_75

@[reducible] noncomputable def ec60404_2604_1_1118 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 170335432691452969216682038287435391536998760466866185969493624800) ec60404_2604_1_1094

@[reducible] noncomputable def ec60404_2604_1_1119 :
    OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 1228) ec60404_2604_1_176 ec60404_2604_1_956

@[reducible] noncomputable def ec60404_2604_1_1120 :
    Nat :=
  Nat.add ec60404_2604_1_689 ec60404_2604_1_840

@[reducible] noncomputable def ec60404_2604_1_1121 :
    Nat :=
  Nat.mul (nat_lit 70) ec60404_2604_1_1092

@[reducible] noncomputable def ec60404_2604_1_1123 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 1039644974923418770719105112179635446033755314672648165785600) ec60404_2604_1_1076

@[reducible] noncomputable def ec60404_2604_1_1124 :
    Nat :=
  ec60404_2604_1_706 ec60404_2604_1_853

@[reducible] noncomputable def ec60404_2604_1_1125 :
    Nat :=
  Nat.add ec60404_2604_1_835 ec60404_2604_1_532

@[reducible] noncomputable def ec60404_2604_1_1126 :
    Nat :=
  ec60404_2604_1_699 ec60404_2604_1_818

@[reducible] noncomputable def ec60404_2604_1_1127 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 991482710765284539763129073471345016576356070621185200) ec60404_2604_1_1054

@[reducible] noncomputable def ec60404_2604_1_1128 :
    Nat :=
  ec60404_2604_1_868 ec60404_2604_1_643

@[reducible] noncomputable def ec60404_2604_1_1129 :
    Nat :=
  Nat.add ec60404_2604_1_619 ec60404_2604_1_833

@[reducible] noncomputable def ec60404_2604_1_1130 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 20792899498468380031199501761739423460459985024729703514112) ec60404_2604_1_1072

@[reducible] noncomputable def ec60404_2604_1_1131 :
    Nat :=
  ec60404_2604_1_709 ec60404_2604_1_826

@[reducible] noncomputable def ec60404_2604_1_1133 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 241785163922925834954355400) ec60404_2604_1_1077

@[reducible] noncomputable def ec60404_2604_1_1135 :
    Nat :=
  Nat.add ec60404_2604_1_843 ec60404_2604_1_639

@[reducible] noncomputable def ec60404_2604_1_1136 :
    Nat :=
  ec60404_2604_1_866 ec60404_2604_1_643

@[reducible] noncomputable def ec60404_2604_1_1139 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 64) ec60404_2604_1_1055

@[reducible] noncomputable def ec60404_2604_1_1140 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 4258450795097256944104649072993650618507651562227854962445516900) ec60404_2604_1_1081

@[reducible] noncomputable def ec60404_2604_1_1141 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 3359274090604807914148373305755700) ec60404_2604_1_1058

@[reducible] noncomputable def ec60404_2604_1_1144 :
    Nat :=
  Nat.add ec60404_2604_1_772 ec60404_2604_1_749

@[reducible] noncomputable def ec60404_2604_1_1145 :
    Nat :=
  Nat.mul (nat_lit 18446744073709551616) ec60404_2604_1_1070

@[reducible] noncomputable def ec60404_2604_1_1146 :
    Nat :=
  ec60404_2604_1_0 ec60404_2604_1_1067

@[reducible] noncomputable def ec60404_2604_1_1151 :
    Nat :=
  ec60404_2604_1_55 ec60404_2604_1_1056

@[reducible] noncomputable def ec60404_2604_1_1153 :
    Nat :=
  ec60404_2604_1_85 ec60404_2604_1_1062

@[reducible] noncomputable def ec60404_2604_1_1154 :
    Nat :=
  ec60404_2604_1_4 ec60404_2604_1_1093

@[reducible] noncomputable def ec60404_2604_1_1155 :
    Nat :=
  ec60404_2604_1_4 ec60404_2604_1_1059

@[reducible] noncomputable def ec60404_2604_1_1156 :
    Nat :=
  ec60404_2604_1_4 ec60404_2604_1_1089

@[reducible] noncomputable def ec60404_2604_1_1157 :
    Nat :=
  ec60404_2604_1_4 ec60404_2604_1_1084

@[reducible] noncomputable def ec60404_2604_1_1158 :
    Nat :=
  ec60404_2604_1_0 ec60404_2604_1_1068

@[reducible] noncomputable def ec60404_2604_1_1161 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 991482710765284539763129073471345016576356070621185200) ec60404_2604_1_1127

@[reducible] noncomputable def ec60404_2604_1_1162 :
    Nat :=
  Nat.add ec60404_2604_1_725 ec60404_2604_1_846

@[reducible] noncomputable def ec60404_2604_1_1163 :
    Nat :=
  Nat.mul (nat_lit 256) ec60404_2604_1_1128

@[reducible] noncomputable def ec60404_2604_1_1164 :
    Nat :=
  Nat.add ec60404_2604_1_1106 (nat_lit 0)

@[reducible] noncomputable def ec60404_2604_1_1166 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 241785163922925834954355400) ec60404_2604_1_1133

@[reducible] noncomputable def ec60404_2604_1_1167 :
    Nat :=
  ec60404_2604_1_868 ec60404_2604_1_743

@[reducible] noncomputable def ec60404_2604_1_1168 :
    Nat :=
  ec60404_2604_1_803 ec60404_2604_1_822

@[reducible] noncomputable def ec60404_2604_1_1169 :
    Nat :=
  ec60404_2604_1_1040 ec60404_2604_1_119

@[reducible] noncomputable def ec60404_2604_1_1170 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 170335432691452969216682038287435391536998760466866185969493624800) ec60404_2604_1_1118

@[reducible] noncomputable def ec60404_2604_1_1171 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 64) ec60404_2604_1_1139

@[reducible] noncomputable def ec60404_2604_1_1172 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 1039644974923419001563497542275801200086385295552855775641600) ec60404_2604_1_1111

@[reducible] noncomputable def ec60404_2604_1_1173 :
    Nat :=
  ec60404_2604_1_958 ec60404_2604_1_424

@[reducible] noncomputable def ec60404_2604_1_1174 :
    Nat :=
  ec60404_2604_1_960 ec60404_2604_1_424

@[reducible] noncomputable def ec60404_2604_1_1176 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 4309552204638424027433904861876360159592765092961168936072485478000) ec60404_2604_1_1108

@[reducible] noncomputable def ec60404_2604_1_1177 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 15863723372244552636210064185071429668540689730233968100) ec60404_2604_1_1114

@[reducible] noncomputable def ec60404_2604_1_1178 :
    Nat :=
  Nat.mul (nat_lit 44) ec60404_2604_1_1102

@[reducible] noncomputable def ec60404_2604_1_1179 :
    Nat :=
  ec60404_2604_1_1042 ec60404_2604_1_119

@[reducible] noncomputable def ec60404_2604_1_1180 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 20792899498468380031199501761739423460459985024729703514112) ec60404_2604_1_1130

@[reducible] noncomputable def ec60404_2604_1_1181 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 4258450795097256944104649072993650618507651562227854962445516900) ec60404_2604_1_1140

@[reducible] noncomputable def ec60404_2604_1_1182 :
    Nat :=
  ec60404_2604_1_866 ec60404_2604_1_743

@[reducible] noncomputable def ec60404_2604_1_1183 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 3359274090604807914148373305755700) ec60404_2604_1_1141

@[reducible] noncomputable def ec60404_2604_1_1184 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 1039644974923418770719105112179635446033755314672648165785600) ec60404_2604_1_1123

@[reducible] noncomputable def ec60404_2604_1_1185 :
    Nat :=
  Nat.add ec60404_2604_1_769 ec60404_2604_1_862

@[reducible] noncomputable def ec60404_2604_1_1187 :
    Nat :=
  ec60404_2604_1_4 ec60404_2604_1_1135

@[reducible] noncomputable def ec60404_2604_1_1188 :
    Nat → Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.neg ec60404_2604_1_1171

@[reducible] noncomputable def ec60404_2604_1_1189 :
    Nat :=
  ec60404_2604_1_4 ec60404_2604_1_1144

@[reducible] noncomputable def ec60404_2604_1_1191 :
    Nat → Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.pos ec60404_2604_1_1171

@[reducible] noncomputable def ec60404_2604_1_1192 :
    Nat :=
  ec60404_2604_1_26 ec60404_2604_1_1115

@[reducible] noncomputable def ec60404_2604_1_1194 :
    Nat :=
  ec60404_2604_1_65 ec60404_2604_1_1116

@[reducible] noncomputable def ec60404_2604_1_1196 :
    Nat :=
  ec60404_2604_1_92 ec60404_2604_1_1129

@[reducible] noncomputable def ec60404_2604_1_1197 :
    Nat :=
  ec60404_2604_1_85 ec60404_2604_1_1131

@[reducible] noncomputable def ec60404_2604_1_1198 :
    Nat :=
  Nat.mul (Nat.succ (nat_lit 2599190512171452723363839929)) ec60404_2604_1_1109

@[reducible] noncomputable def ec60404_2604_1_1199 :
    Nat :=
  ec60404_2604_1_4 ec60404_2604_1_1103

@[reducible] noncomputable def ec60404_2604_1_1202 :
    Nat :=
  ec60404_2604_1_0 ec60404_2604_1_1120

@[reducible] noncomputable def ec60404_2604_1_1203 :
    Nat :=
  ec60404_2604_1_0 ec60404_2604_1_1125

@[reducible] noncomputable def ec60404_2604_1_1204 :
    OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 217055432) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 217055432) ec60404_2604_1_58) :=
  ec60404_2604_1_155 ec60404_2604_1_857 ec60404_2604_1_593

@[reducible] noncomputable def ec60404_2604_1_1205 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 170335432691452969216682038287435391536998760466866185969493624800) ec60404_2604_1_1170

@[reducible] noncomputable def ec60404_2604_1_1207 :
    OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 244) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 244) ec60404_2604_1_180) :=
  @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 244) ec60404_2604_1_180 ec60404_2604_1_109 ec60404_2604_1_959

@[reducible] noncomputable def ec60404_2604_1_1208 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 4258450795097256944104649072993650618507651562227854962445516900) ec60404_2604_1_1181

@[reducible] noncomputable def ec60404_2604_1_1209 :
    OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 4194308) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 4194308) ec60404_2604_1_91) :=
  ec60404_2604_1_184 ec60404_2604_1_857 ec60404_2604_1_629

@[reducible] noncomputable def ec60404_2604_1_1210 :
    OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 2428) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 2428) ec60404_2604_1_189) :=
  @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 2428) ec60404_2604_1_189 ec60404_2604_1_109 ec60404_2604_1_962

@[reducible] noncomputable def ec60404_2604_1_1211 :
    Nat :=
  ec60404_2604_1_1188 (nat_lit 1)

@[reducible] noncomputable def ec60404_2604_1_1212 :
    Nat :=
  Nat.add ec60404_2604_1_761 ec60404_2604_1_891

@[reducible] noncomputable def ec60404_2604_1_1213 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 3359274090604807914148373305755700) ec60404_2604_1_1183

@[reducible] noncomputable def ec60404_2604_1_1214 :
    Nat :=
  Nat.mul (nat_lit 1) ec60404_2604_1_1169

@[reducible] noncomputable def ec60404_2604_1_1215 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 991482710765284539763129073471345016576356070621185200) ec60404_2604_1_1161

@[reducible] noncomputable def ec60404_2604_1_1216 :
    Nat :=
  ec60404_2604_1_958 ec60404_2604_1_542

@[reducible] noncomputable def ec60404_2604_1_1217 :
    Nat :=
  ec60404_2604_1_1040 ec60404_2604_1_238

@[reducible] noncomputable def ec60404_2604_1_1218 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 15863723372244552636210064185071429668540689730233968100) ec60404_2604_1_1177

@[reducible] noncomputable def ec60404_2604_1_1219 :
    Nat :=
  ec60404_2604_1_1042 ec60404_2604_1_238

@[reducible] noncomputable def ec60404_2604_1_1220 :
    OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 1287651728) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 1287651728) ec60404_2604_1_7) :=
  ec60404_2604_1_167 ec60404_2604_1_857 ec60404_2604_1_637

@[reducible] noncomputable def ec60404_2604_1_1221 :
    Nat :=
  ec60404_2604_1_1191 (nat_lit 1)

@[reducible] noncomputable def ec60404_2604_1_1222 :
    Nat :=
  Nat.mul (nat_lit 256) ec60404_2604_1_1167

@[reducible] noncomputable def ec60404_2604_1_1223 :
    Nat :=
  ec60404_2604_1_960 ec60404_2604_1_542

@[reducible] noncomputable def ec60404_2604_1_1225 :
    Nat :=
  Nat.add ec60404_2604_1_786 ec60404_2604_1_892

@[reducible] noncomputable def ec60404_2604_1_1226 :
    Nat :=
  Nat.mul (nat_lit 100) ec60404_2604_1_1179

@[reducible] noncomputable def ec60404_2604_1_1228 :
    OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env :=
  ec60404_2604_1_254 ec60404_2604_1_1046

@[reducible] noncomputable def ec60404_2604_1_1229 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 1039644974923419001563497542275801200086385295552855775641600) ec60404_2604_1_1172

@[reducible] noncomputable def ec60404_2604_1_1230 :
    Nat :=
  Nat.add ec60404_2604_1_779 ec60404_2604_1_875

@[reducible] noncomputable def ec60404_2604_1_1232 :
    Nat :=
  Nat.add ec60404_2604_1_880 ec60404_2604_1_716

@[reducible] noncomputable def ec60404_2604_1_1233 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 1039644974923418770719105112179635446033755314672648165785600) ec60404_2604_1_1184

@[reducible] noncomputable def ec60404_2604_1_1234 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 241785163922925834954355400) ec60404_2604_1_1166

@[reducible] noncomputable def ec60404_2604_1_1235 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 20792899498468380031199501761739423460459985024729703514112) ec60404_2604_1_1180

@[reducible] noncomputable def ec60404_2604_1_1236 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 4309552204638424027433904861876360159592765092961168936072485478000) ec60404_2604_1_1176

@[reducible] noncomputable def ec60404_2604_1_1241 :
    Nat :=
  ec60404_2604_1_106 ec60404_2604_1_1164

@[reducible] noncomputable def ec60404_2604_1_1242 :
    Nat :=
  ec60404_2604_1_960 ec60404_2604_1_758

@[reducible] noncomputable def ec60404_2604_1_1243 :
    OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 3359274090604807914148373305755700) ec60404_2604_1_1058 → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 3359274090604807914148373305755700) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 3359274090604807914148373305755700) ec60404_2604_1_1058) :=
  @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 3359274090604807914148373305755700) ec60404_2604_1_1058 ec60404_2604_1_212

@[reducible] noncomputable def ec60404_2604_1_1244 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 991482710765284539763129073471345016576356070621185200) ec60404_2604_1_1215

@[reducible] noncomputable def ec60404_2604_1_1245 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 1039644974923418770719105112179635446033755314672648165785600) ec60404_2604_1_1233

@[reducible] noncomputable def ec60404_2604_1_1246 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 3359274090604807914148373305755700) ec60404_2604_1_1213

@[reducible] noncomputable def ec60404_2604_1_1247 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 4258450795097256944104649072993650618507651562227854962445516900) ec60404_2604_1_1208

@[reducible] noncomputable def ec60404_2604_1_1248 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 170335432691452969216682038287435391536998760466866185969493624800) ec60404_2604_1_1205

@[reducible] noncomputable def ec60404_2604_1_1249 :
    Nat :=
  Nat.add ec60404_2604_1_727 ec60404_2604_1_945

@[reducible] noncomputable def ec60404_2604_1_1250 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 1039644974923419001563497542275801200086385295552855775641600) ec60404_2604_1_1229

@[reducible] noncomputable def ec60404_2604_1_1251 :
    Nat :=
  Nat.mul (nat_lit 65536) ec60404_2604_1_1223

@[reducible] noncomputable def ec60404_2604_1_1252 :
    Nat :=
  Nat.add ec60404_2604_1_795 ec60404_2604_1_945

@[reducible] noncomputable def ec60404_2604_1_1253 :
    Nat :=
  ec60404_2604_1_1188 ec60404_2604_1_100

@[reducible] noncomputable def ec60404_2604_1_1254 :
    Nat :=
  Nat.add ec60404_2604_1_790 ec60404_2604_1_932

@[reducible] noncomputable def ec60404_2604_1_1255 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 4309552204638424027433904861876360159592765092961168936072485478000) ec60404_2604_1_1236

@[reducible] noncomputable def ec60404_2604_1_1256 :
    Nat :=
  ec60404_2604_1_1191 ec60404_2604_1_100

@[reducible] noncomputable def ec60404_2604_1_1257 :
    Nat :=
  Nat.add ec60404_2604_1_752 ec60404_2604_1_925

@[reducible] noncomputable def ec60404_2604_1_1258 :
    Nat :=
  Nat.add ec60404_2604_1_830 ec60404_2604_1_892

@[reducible] noncomputable def ec60404_2604_1_1259 :
    Nat :=
  ec60404_2604_1_1040 ec60404_2604_1_411

@[reducible] noncomputable def ec60404_2604_1_1260 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 20792899498468380031199501761739423460459985024729703514112) ec60404_2604_1_1235

@[reducible] noncomputable def ec60404_2604_1_1261 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 15863723372244552636210064185071429668540689730233968100) ec60404_2604_1_1218

@[reducible] noncomputable def ec60404_2604_1_1262 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 241785163922925834954355400) ec60404_2604_1_1234

@[reducible] noncomputable def ec60404_2604_1_1263 :
    Nat :=
  ec60404_2604_1_1042 ec60404_2604_1_411

@[reducible] noncomputable def ec60404_2604_1_1264 :
    Nat → Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.pos ec60404_2604_1_1246

@[reducible] noncomputable def ec60404_2604_1_1266 :
    Nat :=
  Nat.mul (Nat.succ (nat_lit 1599)) ec60404_2604_1_1232

@[reducible] noncomputable def ec60404_2604_1_1267 :
    Nat → Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.neg ec60404_2604_1_1246

@[reducible] noncomputable def ec60404_2604_1_1268 :
    Nat :=
  ec60404_2604_1_1040 ec60404_2604_1_607

@[reducible] noncomputable def ec60404_2604_1_1269 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 241785163922925834954355400) ec60404_2604_1_1262

@[reducible] noncomputable def ec60404_2604_1_1270 :
    Nat :=
  ec60404_2604_1_1042 ec60404_2604_1_607

@[reducible] noncomputable def ec60404_2604_1_1272 :
    OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 3359274090604807914148373305755700) ec60404_2604_1_1246 → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 3359274090604807914148373305755700) ec60404_2604_1_1246

@[reducible] noncomputable def ec60404_2604_1_1273 :
    Nat :=
  Nat.add ec60404_2604_1_1080 ec60404_2604_1_491

@[reducible] noncomputable def ec60404_2604_1_1274 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 4309552204638424027433904861876360159592765092961168936072485478000) ec60404_2604_1_1255

@[reducible] noncomputable def ec60404_2604_1_1276 :
    Nat :=
  ec60404_2604_1_1267 (nat_lit 1)

@[reducible] noncomputable def ec60404_2604_1_1277 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 15863723372244552636210064185071429668540689730233968100) ec60404_2604_1_1261

@[reducible] noncomputable def ec60404_2604_1_1278 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 170335432691452969216682038287435391536998760466866185969493624800) ec60404_2604_1_1248

@[reducible] noncomputable def ec60404_2604_1_1279 :
    Nat :=
  ec60404_2604_1_1188 ec60404_2604_1_170

@[reducible] noncomputable def ec60404_2604_1_1280 :
    Nat :=
  Nat.add ec60404_2604_1_967 ec60404_2604_1_762

@[reducible] noncomputable def ec60404_2604_1_1282 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 20792899498468380031199501761739423460459985024729703514112) ec60404_2604_1_1260

@[reducible] noncomputable def ec60404_2604_1_1283 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 991482710765284539763129073471345016576356070621185200) ec60404_2604_1_1244

@[reducible] noncomputable def ec60404_2604_1_1285 :
    Nat :=
  ec60404_2604_1_960 ec60404_2604_1_824

@[reducible] noncomputable def ec60404_2604_1_1286 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 1039644974923418770719105112179635446033755314672648165785600) ec60404_2604_1_1245

@[reducible] noncomputable def ec60404_2604_1_1288 :
    Nat :=
  Nat.add ec60404_2604_1_1000 ec60404_2604_1_572

@[reducible] noncomputable def ec60404_2604_1_1289 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 4258450795097256944104649072993650618507651562227854962445516900) ec60404_2604_1_1247

@[reducible] noncomputable def ec60404_2604_1_1292 :
    Nat :=
  ec60404_2604_1_1191 ec60404_2604_1_170

@[reducible] noncomputable def ec60404_2604_1_1293 :
    Nat :=
  ec60404_2604_1_958 ec60404_2604_1_824

@[reducible] noncomputable def ec60404_2604_1_1295 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 1039644974923419001563497542275801200086385295552855775641600) ec60404_2604_1_1250

@[reducible] noncomputable def ec60404_2604_1_1296 :
    Nat :=
  ec60404_2604_1_1264 (nat_lit 1)

@[reducible] noncomputable def ec60404_2604_1_1297 :
    Nat :=
  Nat.add ec60404_2604_1_979 ec60404_2604_1_762

@[reducible] noncomputable def ec60404_2604_1_1298 :
    OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 12) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 12) ec60404_2604_1_69) :=
  ec60404_2604_1_143 ec60404_2604_1_943 ec60404_2604_1_605

@[reducible] noncomputable def ec60404_2604_1_1300 :
    Nat :=
  ec60404_2604_1_92 ec60404_2604_1_1257

@[reducible] noncomputable def ec60404_2604_1_1301 :
    Nat :=
  Nat.add (nat_lit 0) ec60404_2604_1_1296

@[reducible] noncomputable def ec60404_2604_1_1302 :
    OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 31040) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 31040) ec60404_2604_1_53) :=
  @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 31040) ec60404_2604_1_53 ec60404_2604_1_989 ec60404_2604_1_672

@[reducible] noncomputable def ec60404_2604_1_1303 :
    Nat :=
  Nat.mul (nat_lit 1048576) ec60404_2604_1_1296

@[reducible] noncomputable def ec60404_2604_1_1304 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 170335432691452969216682038287435391536998760466866185969493624800) ec60404_2604_1_1278

@[reducible] noncomputable def ec60404_2604_1_1305 :
    Nat :=
  Nat.mul (nat_lit 70) ec60404_2604_1_1296

@[reducible] noncomputable def ec60404_2604_1_1306 :
    Nat :=
  ec60404_2604_1_1040 ec60404_2604_1_740

@[reducible] noncomputable def ec60404_2604_1_1307 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 1039644974923418770719105112179635446033755314672648165785600) ec60404_2604_1_1286

@[reducible] noncomputable def ec60404_2604_1_1308 :
    Nat :=
  ec60404_2604_1_1267 ec60404_2604_1_105

@[reducible] noncomputable def ec60404_2604_1_1309 :
    Nat :=
  Nat.mul (nat_lit 18446744073709551616) ec60404_2604_1_1276

@[reducible] noncomputable def ec60404_2604_1_1310 :
    OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 680) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 680) ec60404_2604_1_61) :=
  @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 680) ec60404_2604_1_61 ec60404_2604_1_989 ec60404_2604_1_588

@[reducible] noncomputable def ec60404_2604_1_1311 :
    OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 1076) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 1076) ec60404_2604_1_79) :=
  ec60404_2604_1_134 ec60404_2604_1_989 ec60404_2604_1_612

@[reducible] noncomputable def ec60404_2604_1_1312 :
    Nat :=
  ec60404_2604_1_960 ec60404_2604_1_872

@[reducible] noncomputable def ec60404_2604_1_1313 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 4309552204638424027433904861876360159592765092961168936072485478000) ec60404_2604_1_1274

@[reducible] noncomputable def ec60404_2604_1_1314 :
    OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 1352) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 1352) ec60404_2604_1_17) :=
  @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 1352) ec60404_2604_1_17 ec60404_2604_1_989 ec60404_2604_1_673

@[reducible] noncomputable def ec60404_2604_1_1315 :
    OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 108) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 108) ec60404_2604_1_103) :=
  @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 108) ec60404_2604_1_103 ec60404_2604_1_989 ec60404_2604_1_579

@[reducible] noncomputable def ec60404_2604_1_1316 :
    Nat :=
  ec60404_2604_1_1188 ec60404_2604_1_294

@[reducible] noncomputable def ec60404_2604_1_1317 :
    OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 676) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 676) ec60404_2604_1_99) :=
  @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 676) ec60404_2604_1_99 ec60404_2604_1_989 ec60404_2604_1_582

@[reducible] noncomputable def ec60404_2604_1_1318 :
    Nat :=
  ec60404_2604_1_958 ec60404_2604_1_872

@[reducible] noncomputable def ec60404_2604_1_1319 :
    OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 80) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 80) ec60404_2604_1_108) :=
  @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 80) ec60404_2604_1_108 ec60404_2604_1_989 ec60404_2604_1_534

@[reducible] noncomputable def ec60404_2604_1_1320 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 15863723372244552636210064185071429668540689730233968100) ec60404_2604_1_1277

@[reducible] noncomputable def ec60404_2604_1_1321 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 1039644974923419001563497542275801200086385295552855775641600) ec60404_2604_1_1295

@[reducible] noncomputable def ec60404_2604_1_1323 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 4258450795097256944104649072993650618507651562227854962445516900) ec60404_2604_1_1289

@[reducible] noncomputable def ec60404_2604_1_1324 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 241785163922925834954355400) ec60404_2604_1_1269

@[reducible] noncomputable def ec60404_2604_1_1325 :
    Nat :=
  Nat.add ec60404_2604_1_1018 ec60404_2604_1_762

@[reducible] noncomputable def ec60404_2604_1_1326 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 20792899498468380031199501761739423460459985024729703514112) ec60404_2604_1_1282

@[reducible] noncomputable def ec60404_2604_1_1327 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 991482710765284539763129073471345016576356070621185200) ec60404_2604_1_1283

@[reducible] noncomputable def ec60404_2604_1_1328 :
    Nat :=
  ec60404_2604_1_1042 ec60404_2604_1_740

@[reducible] noncomputable def ec60404_2604_1_1329 :
    Nat :=
  ec60404_2604_1_1264 ec60404_2604_1_105

@[reducible] noncomputable def ec60404_2604_1_1330 :
    Nat → Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.neg ec60404_2604_1_1326

@[reducible] noncomputable def ec60404_2604_1_1332 :
    Nat → Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.pos ec60404_2604_1_1326

@[reducible] noncomputable def ec60404_2604_1_1333 :
    OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env :=
  ec60404_2604_1_254 ec60404_2604_1_1209

@[reducible] noncomputable def ec60404_2604_1_1336 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 4309552204638424027433904861876360159592765092961168936072485478000) ec60404_2604_1_1313

@[reducible] noncomputable def ec60404_2604_1_1337 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 241785163922925834954355400) ec60404_2604_1_1324

@[reducible] noncomputable def ec60404_2604_1_1338 :
    Nat :=
  Nat.add ec60404_2604_1_827 ec60404_2604_1_1010

@[reducible] noncomputable def ec60404_2604_1_1339 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 991482710765284539763129073471345016576356070621185200) ec60404_2604_1_1327

@[reducible] noncomputable def ec60404_2604_1_1340 :
    Nat :=
  ec60404_2604_1_1040 ec60404_2604_1_819

@[reducible] noncomputable def ec60404_2604_1_1341 :
    Nat :=
  ec60404_2604_1_1267 ec60404_2604_1_126

@[reducible] noncomputable def ec60404_2604_1_1342 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 1039644974923418770719105112179635446033755314672648165785600) ec60404_2604_1_1307

@[reducible] noncomputable def ec60404_2604_1_1343 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 15863723372244552636210064185071429668540689730233968100) ec60404_2604_1_1320

@[reducible] noncomputable def ec60404_2604_1_1344 :
    Nat :=
  Nat.mul (nat_lit 43) ec60404_2604_1_1328

@[reducible] noncomputable def ec60404_2604_1_1345 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 1039644974923419001563497542275801200086385295552855775641600) ec60404_2604_1_1321

@[reducible] noncomputable def ec60404_2604_1_1346 :
    Nat :=
  ec60404_2604_1_1332 (nat_lit 1)

@[reducible] noncomputable def ec60404_2604_1_1347 :
    Nat :=
  ec60404_2604_1_1330 (nat_lit 1)

@[reducible] noncomputable def ec60404_2604_1_1350 :
    Nat :=
  ec60404_2604_1_1188 ec60404_2604_1_448

@[reducible] noncomputable def ec60404_2604_1_1351 :
    Nat :=
  ec60404_2604_1_1191 ec60404_2604_1_448

@[reducible] noncomputable def ec60404_2604_1_1352 :
    Nat :=
  ec60404_2604_1_1042 ec60404_2604_1_819

@[reducible] noncomputable def ec60404_2604_1_1353 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 4258450795097256944104649072993650618507651562227854962445516900) ec60404_2604_1_1323

@[reducible] noncomputable def ec60404_2604_1_1354 :
    Nat :=
  Nat.add ec60404_2604_1_982 ec60404_2604_1_910

@[reducible] noncomputable def ec60404_2604_1_1355 :
    Nat :=
  ec60404_2604_1_1264 ec60404_2604_1_126

@[reducible] noncomputable def ec60404_2604_1_1356 :
    Nat :=
  Nat.add (nat_lit 0) ec60404_2604_1_1329

@[reducible] noncomputable def ec60404_2604_1_1357 :
    OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 12) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 12) ec60404_2604_1_69) :=
  ec60404_2604_1_143 ec60404_2604_1_989 ec60404_2604_1_778

@[reducible] noncomputable def ec60404_2604_1_1358 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 170335432691452969216682038287435391536998760466866185969493624800) ec60404_2604_1_1304

@[reducible] noncomputable def ec60404_2604_1_1360 :
    Nat → Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.pos ec60404_2604_1_1337

@[reducible] noncomputable def ec60404_2604_1_1362 :
    Nat → Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.neg ec60404_2604_1_1337

@[reducible] noncomputable def ec60404_2604_1_1366 :
    Nat :=
  Nat.mul (Nat.succ (nat_lit 839818522651201977763139201269619)) ec60404_2604_1_1301

@[reducible] noncomputable def ec60404_2604_1_1367 :
    OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 244) ec60404_2604_1_276 ec60404_2604_1_1207

@[reducible] noncomputable def ec60404_2604_1_1370 :
    OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 2428) ec60404_2604_1_241 ec60404_2604_1_1210

@[reducible] noncomputable def ec60404_2604_1_1373 :
    Nat :=
  ec60404_2604_1_1332 ec60404_2604_1_96

@[reducible] noncomputable def ec60404_2604_1_1374 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 170335432691452969216682038287435391536998760466866185969493624800) ec60404_2604_1_1358

@[reducible] noncomputable def ec60404_2604_1_1376 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 1039644974923419001563497542275801200086385295552855775641600) ec60404_2604_1_1345

@[reducible] noncomputable def ec60404_2604_1_1377 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 1039644974923418770719105112179635446033755314672648165785600) ec60404_2604_1_1342

@[reducible] noncomputable def ec60404_2604_1_1378 :
    Nat :=
  ec60404_2604_1_1264 ec60404_2604_1_293

@[reducible] noncomputable def ec60404_2604_1_1379 :
    Nat :=
  Nat.mul (nat_lit 8) ec60404_2604_1_1341

@[reducible] noncomputable def ec60404_2604_1_1380 :
    Nat :=
  ec60404_2604_1_1362 (nat_lit 1)

@[reducible] noncomputable def ec60404_2604_1_1382 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 991482710765284539763129073471345016576356070621185200) ec60404_2604_1_1339

@[reducible] noncomputable def ec60404_2604_1_1383 :
    Nat :=
  ec60404_2604_1_1360 (nat_lit 1)

@[reducible] noncomputable def ec60404_2604_1_1384 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 4258450795097256944104649072993650618507651562227854962445516900) ec60404_2604_1_1353

@[reducible] noncomputable def ec60404_2604_1_1385 :
    Nat :=
  Nat.mul (nat_lit 18446744073709551616) ec60404_2604_1_1347

@[reducible] noncomputable def ec60404_2604_1_1386 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 4309552204638424027433904861876360159592765092961168936072485478000) ec60404_2604_1_1336

@[reducible] noncomputable def ec60404_2604_1_1387 :
    Nat :=
  ec60404_2604_1_1267 ec60404_2604_1_293

@[reducible] noncomputable def ec60404_2604_1_1389 :
    Nat :=
  ec60404_2604_1_1330 ec60404_2604_1_96

@[reducible] noncomputable def ec60404_2604_1_1390 :
    Nat :=
  Nat.add ec60404_2604_1_1027 ec60404_2604_1_900

@[reducible] noncomputable def ec60404_2604_1_1392 :
    Nat :=
  Nat.mul (nat_lit 1048576) ec60404_2604_1_1346

@[reducible] noncomputable def ec60404_2604_1_1393 :
    Nat :=
  ec60404_2604_1_1191 ec60404_2604_1_568

@[reducible] noncomputable def ec60404_2604_1_1394 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 15863723372244552636210064185071429668540689730233968100) ec60404_2604_1_1343

@[reducible] noncomputable def ec60404_2604_1_1395 :
    Nat :=
  ec60404_2604_1_1042 ec60404_2604_1_874

@[reducible] noncomputable def ec60404_2604_1_1396 :
    Nat :=
  Nat.add (nat_lit 0) ec60404_2604_1_1346

@[reducible] noncomputable def ec60404_2604_1_1397 :
    Nat :=
  ec60404_2604_1_1188 ec60404_2604_1_568

@[reducible] noncomputable def ec60404_2604_1_1399 :
    Nat :=
  ec60404_2604_1_1040 ec60404_2604_1_874

@[reducible] noncomputable def ec60404_2604_1_1402 :
    OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 1287651728) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 1287651728) ec60404_2604_1_125) :=
  ec60404_2604_1_275 ec60404_2604_1_857 ec60404_2604_1_963

@[reducible] noncomputable def ec60404_2604_1_1404 :
    OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 1287651728) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 1287651728) ec60404_2604_1_125) :=
  ec60404_2604_1_275 ec60404_2604_1_113 ec60404_2604_1_1220

@[reducible] noncomputable def ec60404_2604_1_1405 :
    Nat :=
  ec60404_2604_1_32 ec60404_2604_1_1356

@[reducible] noncomputable def ec60404_2604_1_1410 :
    Nat → Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.neg ec60404_2604_1_1376

@[reducible] noncomputable def ec60404_2604_1_1412 :
    Nat :=
  ec60404_2604_1_102 ec60404_2604_1_1354

@[reducible] noncomputable def ec60404_2604_1_1414 :
    Nat → Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.pos ec60404_2604_1_1376

@[reducible] noncomputable def ec60404_2604_1_1417 :
    OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env :=
  ec60404_2604_1_313 ec60404_2604_1_1298

@[reducible] noncomputable def ec60404_2604_1_1418 :
    Nat :=
  ec60404_2604_1_1267 ec60404_2604_1_500

@[reducible] noncomputable def ec60404_2604_1_1419 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 4309552204638424027433904861876360159592765092961168936072485478000) ec60404_2604_1_1386

@[reducible] noncomputable def ec60404_2604_1_1420 :
    Nat :=
  ec60404_2604_1_1414 (nat_lit 1)

@[reducible] noncomputable def ec60404_2604_1_1421 :
    Nat :=
  ec60404_2604_1_1330 ec60404_2604_1_181

@[reducible] noncomputable def ec60404_2604_1_1422 :
    Nat :=
  Nat.mul (nat_lit 100) ec60404_2604_1_1387

@[reducible] noncomputable def ec60404_2604_1_1423 :
    Nat :=
  Nat.add ec60404_2604_1_904 ec60404_2604_1_1083

@[reducible] noncomputable def ec60404_2604_1_1426 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 15863723372244552636210064185071429668540689730233968100) ec60404_2604_1_1394

@[reducible] noncomputable def ec60404_2604_1_1427 :
    Nat :=
  Nat.add (nat_lit 0) ec60404_2604_1_1383

@[reducible] noncomputable def ec60404_2604_1_1428 :
    Nat :=
  Nat.add ec60404_2604_1_946 ec60404_2604_1_1002

@[reducible] noncomputable def ec60404_2604_1_1429 :
    Nat :=
  Nat.mul (nat_lit 8) ec60404_2604_1_1378

@[reducible] noncomputable def ec60404_2604_1_1431 :
    Nat :=
  Nat.mul (nat_lit 2) ec60404_2604_1_1378

@[reducible] noncomputable def ec60404_2604_1_1432 :
    Nat :=
  Nat.mul (nat_lit 65536) ec60404_2604_1_1395

@[reducible] noncomputable def ec60404_2604_1_1433 :
    Nat :=
  ec60404_2604_1_1040 ec60404_2604_1_948

@[reducible] noncomputable def ec60404_2604_1_1434 :
    Nat :=
  Nat.mul (nat_lit 70) ec60404_2604_1_1383

@[reducible] noncomputable def ec60404_2604_1_1435 :
    Nat :=
  ec60404_2604_1_1410 (nat_lit 1)

@[reducible] noncomputable def ec60404_2604_1_1436 :
    Nat :=
  Nat.mul (nat_lit 8) ec60404_2604_1_1389

@[reducible] noncomputable def ec60404_2604_1_1439 :
    Nat :=
  ec60404_2604_1_1188 ec60404_2604_1_719

@[reducible] noncomputable def ec60404_2604_1_1440 :
    Nat :=
  ec60404_2604_1_1042 ec60404_2604_1_948

@[reducible] noncomputable def ec60404_2604_1_1441 :
    Nat :=
  ec60404_2604_1_1332 ec60404_2604_1_181

@[reducible] noncomputable def ec60404_2604_1_1442 :
    Nat :=
  Nat.mul (nat_lit 18446744073709551616) ec60404_2604_1_1380

@[reducible] noncomputable def ec60404_2604_1_1443 :
    Nat :=
  Nat.mul (nat_lit 1) ec60404_2604_1_1387

@[reducible] noncomputable def ec60404_2604_1_1444 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 170335432691452969216682038287435391536998760466866185969493624800) ec60404_2604_1_1374

@[reducible] noncomputable def ec60404_2604_1_1445 :
    Nat :=
  ec60404_2604_1_1191 ec60404_2604_1_719

@[reducible] noncomputable def ec60404_2604_1_1446 :
    Nat :=
  ec60404_2604_1_1362 ec60404_2604_1_43

@[reducible] noncomputable def ec60404_2604_1_1447 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 991482710765284539763129073471345016576356070621185200) ec60404_2604_1_1382

@[reducible] noncomputable def ec60404_2604_1_1448 :
    Nat :=
  Nat.add ec60404_2604_1_1057 ec60404_2604_1_897

@[reducible] noncomputable def ec60404_2604_1_1449 :
    Nat :=
  ec60404_2604_1_1264 ec60404_2604_1_500

@[reducible] noncomputable def ec60404_2604_1_1450 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 1039644974923418770719105112179635446033755314672648165785600) ec60404_2604_1_1377

@[reducible] noncomputable def ec60404_2604_1_1451 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 4258450795097256944104649072993650618507651562227854962445516900) ec60404_2604_1_1384

@[reducible] noncomputable def ec60404_2604_1_1452 :
    Nat :=
  Nat.mul (nat_lit 1048576) ec60404_2604_1_1383

@[reducible] noncomputable def ec60404_2604_1_1455 :
    Nat :=
  ec60404_2604_1_1360 ec60404_2604_1_43

@[reducible] noncomputable def ec60404_2604_1_1459 :
    Nat → Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.pos ec60404_2604_1_1426

@[reducible] noncomputable def ec60404_2604_1_1460 :
    Nat :=
  Nat.mul (Nat.succ (nat_lit 5198224874617095003009332064548389926483100617140713029631)) ec60404_2604_1_1396

@[reducible] noncomputable def ec60404_2604_1_1464 :
    OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 1352) ec60404_2604_1_148 ec60404_2604_1_1314

@[reducible] noncomputable def ec60404_2604_1_1465 :
    OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 680) ec60404_2604_1_193 ec60404_2604_1_1310

end OAI.NumberTheory.Transcendence.Exponential.ME
end


