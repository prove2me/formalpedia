-- Prove2me | Definitions.hex_6a.hex_c4.Def_OAIQ847CP036
-- name    : OAIQ847CP036
-- status  : Definition
-- author  : @dbenbenn
-- created : 2026-12-17T22:33:44.080805+00:00
-- url     : https://prove2.me/theorems/6ac44af3-16d5-5949-9c38-fc468a50a65f
-- title:
--   Definitions bundle OAIQ847CP036 of the split of OpenAI, Curve-period approximation and subspace results (openai/math family 382, Lean-only)
-- statement:
--   A definitions bundle of the split of OpenAI's proof of `OAI.NumberTheory.Transcendence.CurvePeriods.irrationality_exponent`, `OAI.NumberTheory.Transcendence.CurvePeriods.polynomial_approximation`, `OAI.NumberTheory.Transcendence.CurvePeriods.simultaneous_approximation`, `OAI.NumberTheory.Transcendence.CurvePeriods.projective_subspace`, `OAI.NumberTheory.Transcendence.CurvePeriods.integer_subspace`, `OAI.NumberTheory.Transcendence.CurvePeriods.PiApproximation.polynomial_approximation` and `OAI.NumberTheory.Transcendence.CurvePeriods.PiApproximation.simultaneous_approximation`, carved from OpenAI's openai/math development (OpenAI, *Curve-period approximation and subspace results (openai/math family 382, Lean-only)*, OpenAI Math Release, December 12, 2026, result family 382, [github.com/openai/math](https://github.com/openai/math) at commit 0a7d702, Apache License 2.0) and ported to Lean 4.33.1 and Mathlib 0df444a. The declarations and their proofs are OpenAI's.
--
--   **Contents.** It holds 2213 declarations of OpenAI's Lean: 2188 definitions and 25 theorems. The definitions and types are `OAI.NumberTheory.Transcendence.Exponential.ME.ec60404_2604_1_1468`, `OAI.NumberTheory.Transcendence.Exponential.ME.ec60404_2604_1_1472`, `OAI.NumberTheory.Transcendence.Exponential.ME.ec60404_2604_1_1473`, `OAI.NumberTheory.Transcendence.Exponential.ME.ec60404_2604_1_1477`, `OAI.NumberTheory.Transcendence.Exponential.ME.ec60404_2604_1_1478`, `OAI.NumberTheory.Transcendence.Exponential.ME.ec60404_2604_1_1479`, `OAI.NumberTheory.Transcendence.Exponential.ME.ec60404_2604_1_1480`, `OAI.NumberTheory.Transcendence.Exponential.ME.ec60404_2604_1_1481`, `OAI.NumberTheory.Transcendence.Exponential.ME.ec60404_2604_1_1482`, `OAI.NumberTheory.Transcendence.Exponential.ME.ec60404_2604_1_1485`, `OAI.NumberTheory.Transcendence.Exponential.ME.ec60404_2604_1_1486`, `OAI.NumberTheory.Transcendence.Exponential.ME.ec60404_2604_1_1487`, `OAI.NumberTheory.Transcendence.Exponential.ME.ec60404_2604_1_1488`, `OAI.NumberTheory.Transcendence.Exponential.ME.ec60404_2604_1_1489`, `OAI.NumberTheory.Transcendence.Exponential.ME.ec60404_2604_1_1490`, `OAI.NumberTheory.Transcendence.Exponential.ME.ec60404_2604_1_1491`, `OAI.NumberTheory.Transcendence.Exponential.ME.ec60404_2604_1_1492`, `OAI.NumberTheory.Transcendence.Exponential.ME.ec60404_2604_1_1493`, `OAI.NumberTheory.Transcendence.Exponential.ME.ec60404_2604_1_1494`, `OAI.NumberTheory.Transcendence.Exponential.ME.ec60404_2604_1_1495`, `OAI.NumberTheory.Transcendence.Exponential.ME.ec60404_2604_1_1497`, `OAI.NumberTheory.Transcendence.Exponential.ME.ec60404_2604_1_1500`, `OAI.NumberTheory.Transcendence.Exponential.ME.ec60404_2604_1_1501`, `OAI.NumberTheory.Transcendence.Exponential.ME.ec60404_2604_1_1502`, `OAI.NumberTheory.Transcendence.Exponential.ME.ec60404_2604_1_1503`, `OAI.NumberTheory.Transcendence.Exponential.ME.ec60404_2604_1_1505`, `OAI.NumberTheory.Transcendence.Exponential.ME.ec60404_2604_1_1506`, `OAI.NumberTheory.Transcendence.Exponential.ME.ec60404_2604_1_1507`, `OAI.NumberTheory.Transcendence.Exponential.ME.ec60404_2604_1_1508`, `OAI.NumberTheory.Transcendence.Exponential.ME.ec60404_2604_1_1509`, `OAI.NumberTheory.Transcendence.Exponential.ME.ec60404_2604_1_1510`, `OAI.NumberTheory.Transcendence.Exponential.ME.ec60404_2604_1_1511`, `OAI.NumberTheory.Transcendence.Exponential.ME.ec60404_2604_1_1512`, `OAI.NumberTheory.Transcendence.Exponential.ME.ec60404_2604_1_1513`, `OAI.NumberTheory.Transcendence.Exponential.ME.ec60404_2604_1_1514`, `OAI.NumberTheory.Transcendence.Exponential.ME.ec60404_2604_1_1515`, `OAI.NumberTheory.Transcendence.Exponential.ME.ec60404_2604_1_1516`, `OAI.NumberTheory.Transcendence.Exponential.ME.ec60404_2604_1_1517`, `OAI.NumberTheory.Transcendence.Exponential.ME.ec60404_2604_1_1518`, `OAI.NumberTheory.Transcendence.Exponential.ME.ec60404_2604_1_1519` and 2148 more.
--
--   **Sources.** They come from these modules of lean/OAI/NumberTheory, in whole or in part: [`Transcendence_CurvePeriods_Bridge_Recovery`](https://github.com/openai/math/blob/0a7d702ba75db81ba09de7600adeefcd637588c1/lean/OAI/NumberTheory/Transcendence/CurvePeriods/Bridge/Recovery.lean), [`Transcendence_Exponential_ME_Estimates`](https://github.com/openai/math/blob/0a7d702ba75db81ba09de7600adeefcd637588c1/lean/OAI/NumberTheory/Transcendence/Exponential/ME/Estimates.lean), [`Transcendence_MixedTate_LoopD_Scales`](https://github.com/openai/math/blob/0a7d702ba75db81ba09de7600adeefcd637588c1/lean/OAI/NumberTheory/Transcendence/MixedTate/LoopD/Scales.lean).
--
--   **Imports.** It imports the bundles `OAIQ847CP031` and `OAIQ847CP032` of this split.
--
--   **Imported by** (directly, in this split): the bundles `OAIQ847CP039` and `OAIQ847CP040`.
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
import Mathlib.Analysis.Normed.Group.Ultra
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
import Mathlib.Combinatorics.Nullstellensatz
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
import Mathlib.LinearAlgebra.Basis.Defs
import Mathlib.LinearAlgebra.Basis.VectorSpace
import Mathlib.LinearAlgebra.Dual.Lemmas
import Mathlib.LinearAlgebra.Lagrange
import Mathlib.LinearAlgebra.Matrix.AbsoluteValue
import Mathlib.LinearAlgebra.Matrix.Action
import Mathlib.LinearAlgebra.Matrix.Dual
import Mathlib.LinearAlgebra.Matrix.GeneralLinearGroup.Defs
import Mathlib.LinearAlgebra.Matrix.Kronecker
import Mathlib.LinearAlgebra.Matrix.Rank
import Mathlib.LinearAlgebra.Matrix.Reindex
import Mathlib.LinearAlgebra.TensorProduct.Basic
import Mathlib.LinearAlgebra.TensorProduct.Matrix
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
import Mathlib.MeasureTheory.Measure.Haar.Basic
import Mathlib.MeasureTheory.Measure.LevyConvergence
import Mathlib.MeasureTheory.Measure.ProbabilityMeasure
import Mathlib.MeasureTheory.Measure.Real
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
import Mathlib.SetTheory.Cardinal.Finite
import Mathlib.Tactic.DeriveFintype
import Mathlib.Tactic.IrreducibleDef
import Mathlib.Topology.Algebra.Group.Matrix
import Mathlib.Topology.Algebra.Group.Units
import Mathlib.Topology.Algebra.LinearMapCompletion
import Mathlib.Topology.Instances.AddCircle.Defs
import Mathlib.Topology.Instances.Matrix
import Mathlib.Topology.Instances.ZMod
import Mathlib.Topology.UniformSpace.Matrix
import Definitions.hex_51.hex_10.Def_OAIQ847CP031
import Definitions.hex_9b.hex_06.Def_OAIQ847CP032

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

theorem ec20782_6214_1_1077 :
    ∀ (L : Nat) (p : OAI.NumberTheory.Transcendence.CurvePeriods.Pace L) (Y : Type) (ec_h0 : Fintype Y) (x221211 : @OAI.NumberTheory.Transcendence.CurvePeriods.Bridge.Env L p Y ec_h0), @Eq (@OAI.NumberTheory.Transcendence.CurvePeriods.Bridge.Env L p Y ec_h0) x221211 x221211 :=
  fun (L : Nat) (p : OAI.NumberTheory.Transcendence.CurvePeriods.Pace L) (Y : Type) (ec_h0 : Fintype Y) (x221211 : @OAI.NumberTheory.Transcendence.CurvePeriods.Bridge.Env L p Y ec_h0) ↦ ec20782_6214_1_847 L p Y ec_h0 x221211

theorem ec20782_6214_1_1087 :
    ∀ (L : Nat) (t : OAI.NumberTheory.Transcendence.CurvePeriods.Bridge.Tiles) (p : OAI.NumberTheory.Transcendence.CurvePeriods.Pace L) (Y : Type) (ec_h0 : Fintype Y) {x y : Prod (@OAI.NumberTheory.Transcendence.CurvePeriods.Bridge.Env L p Y ec_h0) (@OAI.NumberTheory.Transcendence.CurvePeriods.Bridge.Tiles.Deck L t p)}, @Eq (@OAI.NumberTheory.Transcendence.CurvePeriods.Bridge.Env L p Y ec_h0) (@Prod.fst (@OAI.NumberTheory.Transcendence.CurvePeriods.Bridge.Env L p Y ec_h0) (@OAI.NumberTheory.Transcendence.CurvePeriods.Bridge.Tiles.Deck L t p) x) (@Prod.fst (@OAI.NumberTheory.Transcendence.CurvePeriods.Bridge.Env L p Y ec_h0) (@OAI.NumberTheory.Transcendence.CurvePeriods.Bridge.Tiles.Deck L t p) y) → @Eq (@OAI.NumberTheory.Transcendence.CurvePeriods.Bridge.Tiles.Deck L t p) (@Prod.snd (@OAI.NumberTheory.Transcendence.CurvePeriods.Bridge.Env L p Y ec_h0) (@OAI.NumberTheory.Transcendence.CurvePeriods.Bridge.Tiles.Deck L t p) x) (@Prod.snd (@OAI.NumberTheory.Transcendence.CurvePeriods.Bridge.Env L p Y ec_h0) (@OAI.NumberTheory.Transcendence.CurvePeriods.Bridge.Tiles.Deck L t p) y) → @Eq (Prod (@OAI.NumberTheory.Transcendence.CurvePeriods.Bridge.Env L p Y ec_h0) (@OAI.NumberTheory.Transcendence.CurvePeriods.Bridge.Tiles.Deck L t p)) x y :=
  fun (L : Nat) (t : OAI.NumberTheory.Transcendence.CurvePeriods.Bridge.Tiles) (p : OAI.NumberTheory.Transcendence.CurvePeriods.Pace L) (Y : Type) (ec_h0 : Fintype Y) ↦ @ec20782_6214_1_858 L t p Y ec_h0

theorem ec20782_6214_1_1113 :
    ∀ (L : Nat) (p : OAI.NumberTheory.Transcendence.CurvePeriods.Pace L) (Y : Type) (s : Nat) (x211 : OAI.NumberTheory.Transcendence.CurvePeriods.Shape.A (ec20782_6214_1_129 L p s)) (x : @OAI.NumberTheory.Transcendence.CurvePeriods.Bridge.K₀ L p Y) {b : Prop}, ec20782_6214_1_785 L p x211 (ec20782_6214_1_836 L p Y x) → b → And (ec20782_6214_1_785 L p x211 (ec20782_6214_1_836 L p Y x)) b :=
  fun (L : Nat) (p : OAI.NumberTheory.Transcendence.CurvePeriods.Pace L) (Y : Type) (s : Nat) (x211 : OAI.NumberTheory.Transcendence.CurvePeriods.Shape.A (ec20782_6214_1_129 L p s)) (x : @OAI.NumberTheory.Transcendence.CurvePeriods.Bridge.K₀ L p Y) ↦ @ec20782_6214_1_902 L p Y s x211 x

theorem ec20782_6214_1_1145 :
    ∀ (L : Nat) (t : OAI.NumberTheory.Transcendence.CurvePeriods.Bridge.Tiles) (p : OAI.NumberTheory.Transcendence.CurvePeriods.Pace L) (Y : Type) (ec_h0 : Fintype Y) (x21221 : @OAI.NumberTheory.Transcendence.CurvePeriods.Bridge.Env L p Y ec_h0) (x2122211 : OAI.NumberTheory.Transcendence.CurvePeriods.Bridge.Tiles.P t) (x2122212 : @OAI.NumberTheory.Transcendence.CurvePeriods.Bridge.Buffer L p) (x212222 : OAI.NumberTheory.Transcendence.CurvePeriods.Bridge.Tiles.D t) {y : Prod (@OAI.NumberTheory.Transcendence.CurvePeriods.Bridge.Env L p Y ec_h0) (Prod (@OAI.NumberTheory.Transcendence.CurvePeriods.Bridge.Tiles.Head L t p) (OAI.NumberTheory.Transcendence.CurvePeriods.Bridge.Tiles.D t))}, @Eq (@OAI.NumberTheory.Transcendence.CurvePeriods.Bridge.Env L p Y ec_h0) (@Prod.fst (@OAI.NumberTheory.Transcendence.CurvePeriods.Bridge.Env L p Y ec_h0) (Prod (@OAI.NumberTheory.Transcendence.CurvePeriods.Bridge.Tiles.Head L t p) (OAI.NumberTheory.Transcendence.CurvePeriods.Bridge.Tiles.D t)) (ec20782_6214_1_930 L t p Y ec_h0 x21221 x2122211 x2122212 x212222)) (@Prod.fst (@OAI.NumberTheory.Transcendence.CurvePeriods.Bridge.Env L p Y ec_h0) (Prod (@OAI.NumberTheory.Transcendence.CurvePeriods.Bridge.Tiles.Head L t p) (OAI.NumberTheory.Transcendence.CurvePeriods.Bridge.Tiles.D t)) y) → @Eq (Prod (@OAI.NumberTheory.Transcendence.CurvePeriods.Bridge.Tiles.Head L t p) (OAI.NumberTheory.Transcendence.CurvePeriods.Bridge.Tiles.D t)) (@Prod.snd (@OAI.NumberTheory.Transcendence.CurvePeriods.Bridge.Env L p Y ec_h0) (Prod (@OAI.NumberTheory.Transcendence.CurvePeriods.Bridge.Tiles.Head L t p) (OAI.NumberTheory.Transcendence.CurvePeriods.Bridge.Tiles.D t)) (ec20782_6214_1_930 L t p Y ec_h0 x21221 x2122211 x2122212 x212222)) (@Prod.snd (@OAI.NumberTheory.Transcendence.CurvePeriods.Bridge.Env L p Y ec_h0) (Prod (@OAI.NumberTheory.Transcendence.CurvePeriods.Bridge.Tiles.Head L t p) (OAI.NumberTheory.Transcendence.CurvePeriods.Bridge.Tiles.D t)) y) → @Eq (Prod (@OAI.NumberTheory.Transcendence.CurvePeriods.Bridge.Env L p Y ec_h0) (Prod (@OAI.NumberTheory.Transcendence.CurvePeriods.Bridge.Tiles.Head L t p) (OAI.NumberTheory.Transcendence.CurvePeriods.Bridge.Tiles.D t))) (ec20782_6214_1_930 L t p Y ec_h0 x21221 x2122211 x2122212 x212222) y :=
  fun (L : Nat) (t : OAI.NumberTheory.Transcendence.CurvePeriods.Bridge.Tiles) (p : OAI.NumberTheory.Transcendence.CurvePeriods.Pace L) (Y : Type) (ec_h0 : Fintype Y) (x21221 : @OAI.NumberTheory.Transcendence.CurvePeriods.Bridge.Env L p Y ec_h0) (x2122211 : OAI.NumberTheory.Transcendence.CurvePeriods.Bridge.Tiles.P t) (x2122212 : @OAI.NumberTheory.Transcendence.CurvePeriods.Bridge.Buffer L p) (x212222 : OAI.NumberTheory.Transcendence.CurvePeriods.Bridge.Tiles.D t) ↦ @ec20782_6214_1_943 L t p Y ec_h0 x21221 x2122211 x2122212 x212222

theorem ec20782_6214_1_1149 :
    ∀ (L : Nat) (t : OAI.NumberTheory.Transcendence.CurvePeriods.Bridge.Tiles) (p : OAI.NumberTheory.Transcendence.CurvePeriods.Pace L) (Y : Type) (ec_h0 : Fintype Y) (x221211 : @OAI.NumberTheory.Transcendence.CurvePeriods.Bridge.Env L p Y ec_h0) (x22121211 : OAI.NumberTheory.Transcendence.CurvePeriods.Bridge.Tiles.P t) (x22121212 : @OAI.NumberTheory.Transcendence.CurvePeriods.Bridge.Buffer L p) (x2212122 : OAI.NumberTheory.Transcendence.CurvePeriods.Bridge.Tiles.D t) {b : Prop}, ec20782_6214_1_940 L t p Y ec_h0 x221211 x22121211 x22121212 x2212122 (ec20782_6214_1_929 L t p Y ec_h0 x221211 x22121211 x22121212 x2212122) → b → And (ec20782_6214_1_940 L t p Y ec_h0 x221211 x22121211 x22121212 x2212122 (ec20782_6214_1_929 L t p Y ec_h0 x221211 x22121211 x22121212 x2212122)) b :=
  fun (L : Nat) (t : OAI.NumberTheory.Transcendence.CurvePeriods.Bridge.Tiles) (p : OAI.NumberTheory.Transcendence.CurvePeriods.Pace L) (Y : Type) (ec_h0 : Fintype Y) (x221211 : @OAI.NumberTheory.Transcendence.CurvePeriods.Bridge.Env L p Y ec_h0) (x22121211 : OAI.NumberTheory.Transcendence.CurvePeriods.Bridge.Tiles.P t) (x22121212 : @OAI.NumberTheory.Transcendence.CurvePeriods.Bridge.Buffer L p) (x2212122 : OAI.NumberTheory.Transcendence.CurvePeriods.Bridge.Tiles.D t) ↦ @ec20782_6214_1_958 L t p Y ec_h0 x221211 x22121211 x22121212 x2212122

theorem ec20782_6214_1_1159 :
    ∀ (L : Nat) (t : OAI.NumberTheory.Transcendence.CurvePeriods.Bridge.Tiles) (p : OAI.NumberTheory.Transcendence.CurvePeriods.Pace L) (x221222211 : OAI.NumberTheory.Transcendence.CurvePeriods.Bridge.Tiles.P t) (x221222212 : @OAI.NumberTheory.Transcendence.CurvePeriods.Bridge.Buffer L p) (x22122222 : OAI.NumberTheory.Transcendence.CurvePeriods.Bridge.Tiles.Tracks t L) (x2222211 : OAI.NumberTheory.Transcendence.CurvePeriods.Bridge.Tiles.P t) (x2222212 : @OAI.NumberTheory.Transcendence.CurvePeriods.Bridge.Buffer L p) (x222222 : OAI.NumberTheory.Transcendence.CurvePeriods.Bridge.Tiles.Tracks t L), ec20782_6214_1_28 t x221222211 x2222211 → ec20782_6214_1_792 L p x221222212 x2222212 → ec20782_6214_1_798 L t x22122222 x222222 → @Eq (Prod (@OAI.NumberTheory.Transcendence.CurvePeriods.Bridge.Tiles.Head L t p) (OAI.NumberTheory.Transcendence.CurvePeriods.Bridge.Tiles.Tracks t L)) (ec20782_6214_1_912 L t p x221222211 x221222212 x22122222) (ec20782_6214_1_906 L t p x2222211 x2222212 x222222) :=
  fun (L : Nat) (t : OAI.NumberTheory.Transcendence.CurvePeriods.Bridge.Tiles) (p : OAI.NumberTheory.Transcendence.CurvePeriods.Pace L) (x221222211 : OAI.NumberTheory.Transcendence.CurvePeriods.Bridge.Tiles.P t) (x221222212 : @OAI.NumberTheory.Transcendence.CurvePeriods.Bridge.Buffer L p) (x22122222 : OAI.NumberTheory.Transcendence.CurvePeriods.Bridge.Tiles.Tracks t L) (x2222211 : OAI.NumberTheory.Transcendence.CurvePeriods.Bridge.Tiles.P t) (x2222212 : @OAI.NumberTheory.Transcendence.CurvePeriods.Bridge.Buffer L p) (x222222 : OAI.NumberTheory.Transcendence.CurvePeriods.Bridge.Tiles.Tracks t L) (h : ec20782_6214_1_28 t x221222211 x2222211) (h_1 : ec20782_6214_1_792 L p x221222212 x2222212) (h_2 : ec20782_6214_1_798 L t x22122222 x222222) ↦ ec20782_6214_1_949 L t p x221222211 x221222212 x22122222 x2222211 x2222212 x222222 (ec20782_6214_1_923 L t p x221222211 x221222212 x2222211 x2222212 h h_1) h_2

theorem ec20782_6214_1_1160 :
    ∀ (L : Nat) (t : OAI.NumberTheory.Transcendence.CurvePeriods.Bridge.Tiles) (p : OAI.NumberTheory.Transcendence.CurvePeriods.Pace L) (x2122211 : OAI.NumberTheory.Transcendence.CurvePeriods.Bridge.Tiles.P t) (x2122212 : @OAI.NumberTheory.Transcendence.CurvePeriods.Bridge.Buffer L p) (x212222 : OAI.NumberTheory.Transcendence.CurvePeriods.Bridge.Tiles.D t) (x22121211 : OAI.NumberTheory.Transcendence.CurvePeriods.Bridge.Tiles.P t) (x22121212 : @OAI.NumberTheory.Transcendence.CurvePeriods.Bridge.Buffer L p) (x2212122 : OAI.NumberTheory.Transcendence.CurvePeriods.Bridge.Tiles.D t), ec20782_6214_1_789 t x2122211 x22121211 → ec20782_6214_1_814 L p x2122212 x22121212 → ec20782_6214_1_802 t x212222 x2212122 → @Eq (Prod (@OAI.NumberTheory.Transcendence.CurvePeriods.Bridge.Tiles.Head L t p) (OAI.NumberTheory.Transcendence.CurvePeriods.Bridge.Tiles.D t)) (ec20782_6214_1_908 L t p x2122211 x2122212 x212222) (ec20782_6214_1_909 L t p x22121211 x22121212 x2212122) :=
  fun (L : Nat) (t : OAI.NumberTheory.Transcendence.CurvePeriods.Bridge.Tiles) (p : OAI.NumberTheory.Transcendence.CurvePeriods.Pace L) (x2122211 : OAI.NumberTheory.Transcendence.CurvePeriods.Bridge.Tiles.P t) (x2122212 : @OAI.NumberTheory.Transcendence.CurvePeriods.Bridge.Buffer L p) (x212222 : OAI.NumberTheory.Transcendence.CurvePeriods.Bridge.Tiles.D t) (x22121211 : OAI.NumberTheory.Transcendence.CurvePeriods.Bridge.Tiles.P t) (x22121212 : @OAI.NumberTheory.Transcendence.CurvePeriods.Bridge.Buffer L p) (x2212122 : OAI.NumberTheory.Transcendence.CurvePeriods.Bridge.Tiles.D t) (h : ec20782_6214_1_789 t x2122211 x22121211) (h_1 : ec20782_6214_1_814 L p x2122212 x22121212) (h_2 : ec20782_6214_1_802 t x212222 x2212122) ↦ ec20782_6214_1_947 L t p x2122211 x2122212 x212222 x22121211 x22121212 x2212122 (ec20782_6214_1_924 L t p x2122211 x2122212 x22121211 x22121212 h h_1) h_2

theorem ec20782_6214_1_1162 :
    ∀ (L : Nat) (t : OAI.NumberTheory.Transcendence.CurvePeriods.Bridge.Tiles) (p : OAI.NumberTheory.Transcendence.CurvePeriods.Pace L) (Y : Type) (ec_h0 : Fintype Y) (s : Nat) (ec_h3 : @NeZero Nat (@MulZeroClass.toZero Nat Nat.instMulZeroClass) (@OAI.NumberTheory.Transcendence.CurvePeriods.Bridge.M L p)) (a : OAI.NumberTheory.Transcendence.CurvePeriods.Shape.A (@OAI.NumberTheory.Transcendence.CurvePeriods.Bridge.Format L t p Y ec_h0 s ec_h3)) (x2121 : OAI.NumberTheory.Transcendence.CurvePeriods.Bridge.Tiles.D t) (x2122211 : OAI.NumberTheory.Transcendence.CurvePeriods.Bridge.Tiles.P t) (x2122212 : @OAI.NumberTheory.Transcendence.CurvePeriods.Bridge.Buffer L p) (x212222 : OAI.NumberTheory.Transcendence.CurvePeriods.Bridge.Tiles.D t), ec20782_6214_1_789 t x2122211 (ec20782_6214_1_884 L t p Y ec_h0 s ec_h3 a) → ec20782_6214_1_814 L p x2122212 (ec20782_6214_1_895 L t p Y ec_h0 s ec_h3 a) → ec20782_6214_1_802 t x212222 x2121 → @Eq (Prod (@OAI.NumberTheory.Transcendence.CurvePeriods.Bridge.Tiles.Head L t p) (OAI.NumberTheory.Transcendence.CurvePeriods.Bridge.Tiles.D t)) (ec20782_6214_1_908 L t p x2122211 x2122212 x212222) (ec20782_6214_1_901 L t p Y ec_h0 s ec_h3 a x2121) :=
  fun (L : Nat) (t : OAI.NumberTheory.Transcendence.CurvePeriods.Bridge.Tiles) (p : OAI.NumberTheory.Transcendence.CurvePeriods.Pace L) (Y : Type) (ec_h0 : Fintype Y) (s : Nat) (ec_h3 : @NeZero Nat (@MulZeroClass.toZero Nat Nat.instMulZeroClass) (@OAI.NumberTheory.Transcendence.CurvePeriods.Bridge.M L p)) (a : OAI.NumberTheory.Transcendence.CurvePeriods.Shape.A (@OAI.NumberTheory.Transcendence.CurvePeriods.Bridge.Format L t p Y ec_h0 s ec_h3)) (x2121 : OAI.NumberTheory.Transcendence.CurvePeriods.Bridge.Tiles.D t) (x2122211 : OAI.NumberTheory.Transcendence.CurvePeriods.Bridge.Tiles.P t) (x2122212 : @OAI.NumberTheory.Transcendence.CurvePeriods.Bridge.Buffer L p) (x212222 : OAI.NumberTheory.Transcendence.CurvePeriods.Bridge.Tiles.D t) (h : ec20782_6214_1_789 t x2122211 (ec20782_6214_1_884 L t p Y ec_h0 s ec_h3 a)) (h_1 : ec20782_6214_1_814 L p x2122212 (ec20782_6214_1_895 L t p Y ec_h0 s ec_h3 a)) (h_2 : ec20782_6214_1_802 t x212222 x2121) ↦ ec20782_6214_1_945 L t p Y ec_h0 s ec_h3 a x2121 x2122211 x2122212 x212222 (ec20782_6214_1_931 L t p Y ec_h0 s ec_h3 a x2122211 x2122212 h h_1) h_2

theorem ec20782_6214_1_1164 :
    ∀ (L : Nat) (t : OAI.NumberTheory.Transcendence.CurvePeriods.Bridge.Tiles) (p : OAI.NumberTheory.Transcendence.CurvePeriods.Pace L) (Y : Type) (ec_h0 : Fintype Y) (x2212221 : @OAI.NumberTheory.Transcendence.CurvePeriods.Bridge.Env L p Y ec_h0) (x221222211 : OAI.NumberTheory.Transcendence.CurvePeriods.Bridge.Tiles.P t) (x221222212 : @OAI.NumberTheory.Transcendence.CurvePeriods.Bridge.Buffer L p) (x22122222 : OAI.NumberTheory.Transcendence.CurvePeriods.Bridge.Tiles.Tracks t L) (x22221 : @OAI.NumberTheory.Transcendence.CurvePeriods.Bridge.Env L p Y ec_h0) (x2222211 : OAI.NumberTheory.Transcendence.CurvePeriods.Bridge.Tiles.P t) (x2222212 : @OAI.NumberTheory.Transcendence.CurvePeriods.Bridge.Buffer L p) (x222222 : OAI.NumberTheory.Transcendence.CurvePeriods.Bridge.Tiles.Tracks t L), ec20782_6214_1_829 L p Y ec_h0 x2212221 x22221 → ec20782_6214_1_28 t x221222211 x2222211 → ec20782_6214_1_792 L p x221222212 x2222212 → ec20782_6214_1_798 L t x22122222 x222222 → @Eq (Prod (@OAI.NumberTheory.Transcendence.CurvePeriods.Bridge.Env L p Y ec_h0) (@OAI.NumberTheory.Transcendence.CurvePeriods.Bridge.Tiles.Deck L t p)) (ec20782_6214_1_927 L t p Y ec_h0 x2212221 x221222211 x221222212 x22122222) (ec20782_6214_1_928 L t p Y ec_h0 x22221 x2222211 x2222212 x222222) :=
  fun (L : Nat) (t : OAI.NumberTheory.Transcendence.CurvePeriods.Bridge.Tiles) (p : OAI.NumberTheory.Transcendence.CurvePeriods.Pace L) (Y : Type) (ec_h0 : Fintype Y) (x2212221 : @OAI.NumberTheory.Transcendence.CurvePeriods.Bridge.Env L p Y ec_h0) (x221222211 : OAI.NumberTheory.Transcendence.CurvePeriods.Bridge.Tiles.P t) (x221222212 : @OAI.NumberTheory.Transcendence.CurvePeriods.Bridge.Buffer L p) (x22122222 : OAI.NumberTheory.Transcendence.CurvePeriods.Bridge.Tiles.Tracks t L) (x22221 : @OAI.NumberTheory.Transcendence.CurvePeriods.Bridge.Env L p Y ec_h0) (x2222211 : OAI.NumberTheory.Transcendence.CurvePeriods.Bridge.Tiles.P t) (x2222212 : @OAI.NumberTheory.Transcendence.CurvePeriods.Bridge.Buffer L p) (x222222 : OAI.NumberTheory.Transcendence.CurvePeriods.Bridge.Tiles.Tracks t L) (h : ec20782_6214_1_829 L p Y ec_h0 x2212221 x22221) (h_1 : ec20782_6214_1_28 t x221222211 x2222211) (h_2 : ec20782_6214_1_792 L p x221222212 x2222212) (h_3 : ec20782_6214_1_798 L t x22122222 x222222) ↦ ec20782_6214_1_957 L t p Y ec_h0 x2212221 x221222211 x221222212 x22122222 x22221 x2222211 x2222212 x222222 h (ec20782_6214_1_1159 L t p x221222211 x221222212 x22122222 x2222211 x2222212 x222222 h_1 h_2 h_3)

theorem ec20782_6214_1_1165 :
    ∀ (L : Nat) (t : OAI.NumberTheory.Transcendence.CurvePeriods.Bridge.Tiles) (p : OAI.NumberTheory.Transcendence.CurvePeriods.Pace L) (Y : Type) (ec_h0 : Fintype Y) (s : Nat) (ec_h3 : @NeZero Nat (@MulZeroClass.toZero Nat Nat.instMulZeroClass) (@OAI.NumberTheory.Transcendence.CurvePeriods.Bridge.M L p)) (a : OAI.NumberTheory.Transcendence.CurvePeriods.Shape.A (@OAI.NumberTheory.Transcendence.CurvePeriods.Bridge.Format L t p Y ec_h0 s ec_h3)) (x211 : OAI.NumberTheory.Transcendence.CurvePeriods.Shape.A (ec20782_6214_1_129 L p s)) (x2121 : OAI.NumberTheory.Transcendence.CurvePeriods.Bridge.Tiles.D t) (x21221 : @OAI.NumberTheory.Transcendence.CurvePeriods.Bridge.Env L p Y ec_h0) (x2122211 : OAI.NumberTheory.Transcendence.CurvePeriods.Bridge.Tiles.P t) (x2122212 : @OAI.NumberTheory.Transcendence.CurvePeriods.Bridge.Buffer L p) (x212222 : OAI.NumberTheory.Transcendence.CurvePeriods.Bridge.Tiles.D t) (x : @OAI.NumberTheory.Transcendence.CurvePeriods.Bridge.K₀ L p Y), ec20782_6214_1_785 L p x211 (ec20782_6214_1_836 L p Y x) → ec20782_6214_1_851 L p Y ec_h0 x21221 (ec20782_6214_1_840 L p Y ec_h0 x) → ec20782_6214_1_789 t x2122211 (ec20782_6214_1_884 L t p Y ec_h0 s ec_h3 a) → ec20782_6214_1_814 L p x2122212 (ec20782_6214_1_895 L t p Y ec_h0 s ec_h3 a) → ec20782_6214_1_802 t x212222 x2121 → And (ec20782_6214_1_785 L p x211 (ec20782_6214_1_836 L p Y x)) (ec20782_6214_1_1139 L t p Y ec_h0 x21221 x2122211 x2122212 x212222 (ec20782_6214_1_1151 L t p Y ec_h0 s ec_h3 a x2121 x)) :=
  fun (L : Nat) (t : OAI.NumberTheory.Transcendence.CurvePeriods.Bridge.Tiles) (p : OAI.NumberTheory.Transcendence.CurvePeriods.Pace L) (Y : Type) (ec_h0 : Fintype Y) (s : Nat) (ec_h3 : @NeZero Nat (@MulZeroClass.toZero Nat Nat.instMulZeroClass) (@OAI.NumberTheory.Transcendence.CurvePeriods.Bridge.M L p)) (a : OAI.NumberTheory.Transcendence.CurvePeriods.Shape.A (@OAI.NumberTheory.Transcendence.CurvePeriods.Bridge.Format L t p Y ec_h0 s ec_h3)) (x211 : OAI.NumberTheory.Transcendence.CurvePeriods.Shape.A (ec20782_6214_1_129 L p s)) (x2121 : OAI.NumberTheory.Transcendence.CurvePeriods.Bridge.Tiles.D t) (x21221 : @OAI.NumberTheory.Transcendence.CurvePeriods.Bridge.Env L p Y ec_h0) (x2122211 : OAI.NumberTheory.Transcendence.CurvePeriods.Bridge.Tiles.P t) (x2122212 : @OAI.NumberTheory.Transcendence.CurvePeriods.Bridge.Buffer L p) (x212222 : OAI.NumberTheory.Transcendence.CurvePeriods.Bridge.Tiles.D t) (x : @OAI.NumberTheory.Transcendence.CurvePeriods.Bridge.K₀ L p Y) (h : ec20782_6214_1_785 L p x211 (ec20782_6214_1_836 L p Y x)) (h_1 : ec20782_6214_1_851 L p Y ec_h0 x21221 (ec20782_6214_1_840 L p Y ec_h0 x)) (h_2 : ec20782_6214_1_789 t x2122211 (ec20782_6214_1_884 L t p Y ec_h0 s ec_h3 a)) (h_3 : ec20782_6214_1_814 L p x2122212 (ec20782_6214_1_895 L t p Y ec_h0 s ec_h3 a)) (h_4 : ec20782_6214_1_802 t x212222 x2121) ↦ @ec20782_6214_1_1113 L p Y s x211 x (ec20782_6214_1_1139 L t p Y ec_h0 x21221 x2122211 x2122212 x212222 (ec20782_6214_1_1151 L t p Y ec_h0 s ec_h3 a x2121 x)) h (@ec20782_6214_1_1145 L t p Y ec_h0 x21221 x2122211 x2122212 x212222 (ec20782_6214_1_1151 L t p Y ec_h0 s ec_h3 a x2121 x) h_1 (ec20782_6214_1_1162 L t p Y ec_h0 s ec_h3 a x2121 x2122211 x2122212 x212222 h_2 h_3 h_4))

theorem ec20782_6214_1_1166 :
    ∀ (L : Nat) (t : OAI.NumberTheory.Transcendence.CurvePeriods.Bridge.Tiles) (p : OAI.NumberTheory.Transcendence.CurvePeriods.Pace L) (Y : Type) (ec_h0 : Fintype Y) (x21221 : @OAI.NumberTheory.Transcendence.CurvePeriods.Bridge.Env L p Y ec_h0) (x2122211 : OAI.NumberTheory.Transcendence.CurvePeriods.Bridge.Tiles.P t) (x2122212 : @OAI.NumberTheory.Transcendence.CurvePeriods.Bridge.Buffer L p) (x212222 : OAI.NumberTheory.Transcendence.CurvePeriods.Bridge.Tiles.D t) (x221211 : @OAI.NumberTheory.Transcendence.CurvePeriods.Bridge.Env L p Y ec_h0) (x22121211 : OAI.NumberTheory.Transcendence.CurvePeriods.Bridge.Tiles.P t) (x22121212 : @OAI.NumberTheory.Transcendence.CurvePeriods.Bridge.Buffer L p) (x2212122 : OAI.NumberTheory.Transcendence.CurvePeriods.Bridge.Tiles.D t) (x2212221 : @OAI.NumberTheory.Transcendence.CurvePeriods.Bridge.Env L p Y ec_h0) (x221222211 : OAI.NumberTheory.Transcendence.CurvePeriods.Bridge.Tiles.P t) (x221222212 : @OAI.NumberTheory.Transcendence.CurvePeriods.Bridge.Buffer L p) (x22122222 : OAI.NumberTheory.Transcendence.CurvePeriods.Bridge.Tiles.Tracks t L) (x22221 : @OAI.NumberTheory.Transcendence.CurvePeriods.Bridge.Env L p Y ec_h0) (x2222211 : OAI.NumberTheory.Transcendence.CurvePeriods.Bridge.Tiles.P t) (x2222212 : @OAI.NumberTheory.Transcendence.CurvePeriods.Bridge.Buffer L p) (x222222 : OAI.NumberTheory.Transcendence.CurvePeriods.Bridge.Tiles.Tracks t L), ec20782_6214_1_851 L p Y ec_h0 x21221 x221211 → ec20782_6214_1_789 t x2122211 x22121211 → ec20782_6214_1_814 L p x2122212 x22121212 → ec20782_6214_1_802 t x212222 x2212122 → ec20782_6214_1_829 L p Y ec_h0 x2212221 x22221 → ec20782_6214_1_28 t x221222211 x2222211 → ec20782_6214_1_792 L p x221222212 x2222212 → ec20782_6214_1_798 L t x22122222 x222222 → And (ec20782_6214_1_1139 L t p Y ec_h0 x21221 x2122211 x2122212 x212222 (ec20782_6214_1_1148 L t p Y ec_h0 x221211 x22121211 x22121212 x2212122)) (ec20782_6214_1_1096 L t p Y ec_h0 (ec20782_6214_1_927 L t p Y ec_h0 x2212221 x221222211 x221222212 x22122222) (ec20782_6214_1_1147 L t p Y ec_h0 x22221 x2222211 x2222212 x222222)) :=
  fun (L : Nat) (t : OAI.NumberTheory.Transcendence.CurvePeriods.Bridge.Tiles) (p : OAI.NumberTheory.Transcendence.CurvePeriods.Pace L) (Y : Type) (ec_h0 : Fintype Y) (x21221 : @OAI.NumberTheory.Transcendence.CurvePeriods.Bridge.Env L p Y ec_h0) (x2122211 : OAI.NumberTheory.Transcendence.CurvePeriods.Bridge.Tiles.P t) (x2122212 : @OAI.NumberTheory.Transcendence.CurvePeriods.Bridge.Buffer L p) (x212222 : OAI.NumberTheory.Transcendence.CurvePeriods.Bridge.Tiles.D t) (x221211 : @OAI.NumberTheory.Transcendence.CurvePeriods.Bridge.Env L p Y ec_h0) (x22121211 : OAI.NumberTheory.Transcendence.CurvePeriods.Bridge.Tiles.P t) (x22121212 : @OAI.NumberTheory.Transcendence.CurvePeriods.Bridge.Buffer L p) (x2212122 : OAI.NumberTheory.Transcendence.CurvePeriods.Bridge.Tiles.D t) (x2212221 : @OAI.NumberTheory.Transcendence.CurvePeriods.Bridge.Env L p Y ec_h0) (x221222211 : OAI.NumberTheory.Transcendence.CurvePeriods.Bridge.Tiles.P t) (x221222212 : @OAI.NumberTheory.Transcendence.CurvePeriods.Bridge.Buffer L p) (x22122222 : OAI.NumberTheory.Transcendence.CurvePeriods.Bridge.Tiles.Tracks t L) (x22221 : @OAI.NumberTheory.Transcendence.CurvePeriods.Bridge.Env L p Y ec_h0) (x2222211 : OAI.NumberTheory.Transcendence.CurvePeriods.Bridge.Tiles.P t) (x2222212 : @OAI.NumberTheory.Transcendence.CurvePeriods.Bridge.Buffer L p) (x222222 : OAI.NumberTheory.Transcendence.CurvePeriods.Bridge.Tiles.Tracks t L) (h : ec20782_6214_1_851 L p Y ec_h0 x21221 x221211) (h_1 : ec20782_6214_1_789 t x2122211 x22121211) (h_2 : ec20782_6214_1_814 L p x2122212 x22121212) (h_3 : ec20782_6214_1_802 t x212222 x2212122) (h_4 : ec20782_6214_1_829 L p Y ec_h0 x2212221 x22221) (h_5 : ec20782_6214_1_28 t x221222211 x2222211) (h_6 : ec20782_6214_1_792 L p x221222212 x2222212) (h_7 : ec20782_6214_1_798 L t x22122222 x222222) ↦ @And.intro (ec20782_6214_1_1139 L t p Y ec_h0 x21221 x2122211 x2122212 x212222 (ec20782_6214_1_1148 L t p Y ec_h0 x221211 x22121211 x22121212 x2212122)) (ec20782_6214_1_1096 L t p Y ec_h0 (ec20782_6214_1_927 L t p Y ec_h0 x2212221 x221222211 x221222212 x22122222) (ec20782_6214_1_1147 L t p Y ec_h0 x22221 x2222211 x2222212 x222222)) (@ec20782_6214_1_1145 L t p Y ec_h0 x21221 x2122211 x2122212 x212222 (ec20782_6214_1_1148 L t p Y ec_h0 x221211 x22121211 x22121212 x2212122) h (ec20782_6214_1_1160 L t p x2122211 x2122212 x212222 x22121211 x22121212 x2212122 h_1 h_2 h_3)) (ec20782_6214_1_1164 L t p Y ec_h0 x2212221 x221222211 x221222212 x22122222 x22221 x2222211 x2222212 x222222 h_4 h_5 h_6 h_7)

theorem ec20782_6214_1_1236 :
    ∀ (L : Nat) (t : OAI.NumberTheory.Transcendence.CurvePeriods.Bridge.Tiles) (p : OAI.NumberTheory.Transcendence.CurvePeriods.Pace L) {x y : Prod (@OAI.NumberTheory.Transcendence.CurvePeriods.Bridge.Tiles.Head L t p) (OAI.NumberTheory.Transcendence.CurvePeriods.Bridge.Tiles.Tracks t L)}, @Eq (@OAI.NumberTheory.Transcendence.CurvePeriods.Bridge.Tiles.Head L t p) (@Prod.fst (@OAI.NumberTheory.Transcendence.CurvePeriods.Bridge.Tiles.Head L t p) (OAI.NumberTheory.Transcendence.CurvePeriods.Bridge.Tiles.Tracks t L) x) (@Prod.fst (@OAI.NumberTheory.Transcendence.CurvePeriods.Bridge.Tiles.Head L t p) (OAI.NumberTheory.Transcendence.CurvePeriods.Bridge.Tiles.Tracks t L) y) → @Eq (OAI.NumberTheory.Transcendence.CurvePeriods.Bridge.Tiles.Tracks t L) (@Prod.snd (@OAI.NumberTheory.Transcendence.CurvePeriods.Bridge.Tiles.Head L t p) (OAI.NumberTheory.Transcendence.CurvePeriods.Bridge.Tiles.Tracks t L) x) (@Prod.snd (@OAI.NumberTheory.Transcendence.CurvePeriods.Bridge.Tiles.Head L t p) (OAI.NumberTheory.Transcendence.CurvePeriods.Bridge.Tiles.Tracks t L) y) → @Eq (Prod (@OAI.NumberTheory.Transcendence.CurvePeriods.Bridge.Tiles.Head L t p) (OAI.NumberTheory.Transcendence.CurvePeriods.Bridge.Tiles.Tracks t L)) x y :=
  fun (L : Nat) (t : OAI.NumberTheory.Transcendence.CurvePeriods.Bridge.Tiles) (p : OAI.NumberTheory.Transcendence.CurvePeriods.Pace L) ↦ @ec20782_6214_1_1057 L t p

theorem ec20782_6214_1_1266 :
    ∀ (L : Nat) (t : OAI.NumberTheory.Transcendence.CurvePeriods.Bridge.Tiles) (p : OAI.NumberTheory.Transcendence.CurvePeriods.Pace L) (Y : Type) (ec_h0 : Fintype Y) {x y : Prod (@OAI.NumberTheory.Transcendence.CurvePeriods.Bridge.Env L p Y ec_h0) (@OAI.NumberTheory.Transcendence.CurvePeriods.Bridge.Tiles.Deck L t p)}, @Eq (@OAI.NumberTheory.Transcendence.CurvePeriods.Bridge.Env L p Y ec_h0) (@Prod.fst (@OAI.NumberTheory.Transcendence.CurvePeriods.Bridge.Env L p Y ec_h0) (@OAI.NumberTheory.Transcendence.CurvePeriods.Bridge.Tiles.Deck L t p) x) (@Prod.fst (@OAI.NumberTheory.Transcendence.CurvePeriods.Bridge.Env L p Y ec_h0) (@OAI.NumberTheory.Transcendence.CurvePeriods.Bridge.Tiles.Deck L t p) y) → @Eq (@OAI.NumberTheory.Transcendence.CurvePeriods.Bridge.Tiles.Deck L t p) (@Prod.snd (@OAI.NumberTheory.Transcendence.CurvePeriods.Bridge.Env L p Y ec_h0) (@OAI.NumberTheory.Transcendence.CurvePeriods.Bridge.Tiles.Deck L t p) x) (@Prod.snd (@OAI.NumberTheory.Transcendence.CurvePeriods.Bridge.Env L p Y ec_h0) (@OAI.NumberTheory.Transcendence.CurvePeriods.Bridge.Tiles.Deck L t p) y) → @Eq (Prod (@OAI.NumberTheory.Transcendence.CurvePeriods.Bridge.Env L p Y ec_h0) (@OAI.NumberTheory.Transcendence.CurvePeriods.Bridge.Tiles.Deck L t p)) x y :=
  fun (L : Nat) (t : OAI.NumberTheory.Transcendence.CurvePeriods.Bridge.Tiles) (p : OAI.NumberTheory.Transcendence.CurvePeriods.Pace L) (Y : Type) (ec_h0 : Fintype Y) ↦ @ec20782_6214_1_1087 L t p Y ec_h0

theorem ec20782_6214_1_1273 :
    ∀ (L : Nat) (p : OAI.NumberTheory.Transcendence.CurvePeriods.Pace L) (Y : Type) (ec_h0 : Fintype Y) (x221211 : @OAI.NumberTheory.Transcendence.CurvePeriods.Bridge.Env L p Y ec_h0), @Eq (@OAI.NumberTheory.Transcendence.CurvePeriods.Bridge.Env L p Y ec_h0) x221211 x221211 :=
  fun (L : Nat) (p : OAI.NumberTheory.Transcendence.CurvePeriods.Pace L) (Y : Type) (ec_h0 : Fintype Y) (x221211 : @OAI.NumberTheory.Transcendence.CurvePeriods.Bridge.Env L p Y ec_h0) ↦ ec20782_6214_1_1077 L p Y ec_h0 x221211

theorem ec20782_6214_1_1291 :
    ∀ (L : Nat) (p : OAI.NumberTheory.Transcendence.CurvePeriods.Pace L) (Y : Type) (s : Nat) (x211 : OAI.NumberTheory.Transcendence.CurvePeriods.Shape.A (ec20782_6214_1_129 L p s)) (x : @OAI.NumberTheory.Transcendence.CurvePeriods.Bridge.K₀ L p Y) {b : Prop}, ec20782_6214_1_785 L p x211 (ec20782_6214_1_836 L p Y x) → b → And (ec20782_6214_1_785 L p x211 (ec20782_6214_1_836 L p Y x)) b :=
  fun (L : Nat) (p : OAI.NumberTheory.Transcendence.CurvePeriods.Pace L) (Y : Type) (s : Nat) (x211 : OAI.NumberTheory.Transcendence.CurvePeriods.Shape.A (ec20782_6214_1_129 L p s)) (x : @OAI.NumberTheory.Transcendence.CurvePeriods.Bridge.K₀ L p Y) ↦ @ec20782_6214_1_1113 L p Y s x211 x

theorem ec20782_6214_1_1320 :
    ∀ (L : Nat) (t : OAI.NumberTheory.Transcendence.CurvePeriods.Bridge.Tiles) (p : OAI.NumberTheory.Transcendence.CurvePeriods.Pace L) (Y : Type) (ec_h0 : Fintype Y) (x221211 : @OAI.NumberTheory.Transcendence.CurvePeriods.Bridge.Env L p Y ec_h0) (x22121211 : OAI.NumberTheory.Transcendence.CurvePeriods.Bridge.Tiles.P t) (x22121212 : @OAI.NumberTheory.Transcendence.CurvePeriods.Bridge.Buffer L p) (x2212122 : OAI.NumberTheory.Transcendence.CurvePeriods.Bridge.Tiles.D t) {b : Prop}, ec20782_6214_1_940 L t p Y ec_h0 x221211 x22121211 x22121212 x2212122 (ec20782_6214_1_929 L t p Y ec_h0 x221211 x22121211 x22121212 x2212122) → b → And (ec20782_6214_1_940 L t p Y ec_h0 x221211 x22121211 x22121212 x2212122 (ec20782_6214_1_929 L t p Y ec_h0 x221211 x22121211 x22121212 x2212122)) b :=
  fun (L : Nat) (t : OAI.NumberTheory.Transcendence.CurvePeriods.Bridge.Tiles) (p : OAI.NumberTheory.Transcendence.CurvePeriods.Pace L) (Y : Type) (ec_h0 : Fintype Y) (x221211 : @OAI.NumberTheory.Transcendence.CurvePeriods.Bridge.Env L p Y ec_h0) (x22121211 : OAI.NumberTheory.Transcendence.CurvePeriods.Bridge.Tiles.P t) (x22121212 : @OAI.NumberTheory.Transcendence.CurvePeriods.Bridge.Buffer L p) (x2212122 : OAI.NumberTheory.Transcendence.CurvePeriods.Bridge.Tiles.D t) ↦ @ec20782_6214_1_1149 L t p Y ec_h0 x221211 x22121211 x22121212 x2212122

theorem ec20782_6214_1_1328 :
    ∀ (L : Nat) (t : OAI.NumberTheory.Transcendence.CurvePeriods.Bridge.Tiles) (p : OAI.NumberTheory.Transcendence.CurvePeriods.Pace L) (Y : Type) (ec_h0 : Fintype Y) (x2212221 : @OAI.NumberTheory.Transcendence.CurvePeriods.Bridge.Env L p Y ec_h0) (x221222211 : OAI.NumberTheory.Transcendence.CurvePeriods.Bridge.Tiles.P t) (x221222212 : @OAI.NumberTheory.Transcendence.CurvePeriods.Bridge.Buffer L p) (x22122222 : OAI.NumberTheory.Transcendence.CurvePeriods.Bridge.Tiles.Tracks t L) (x22221 : @OAI.NumberTheory.Transcendence.CurvePeriods.Bridge.Env L p Y ec_h0) (x2222211 : OAI.NumberTheory.Transcendence.CurvePeriods.Bridge.Tiles.P t) (x2222212 : @OAI.NumberTheory.Transcendence.CurvePeriods.Bridge.Buffer L p) (x222222 : OAI.NumberTheory.Transcendence.CurvePeriods.Bridge.Tiles.Tracks t L), ec20782_6214_1_829 L p Y ec_h0 x2212221 x22221 → ec20782_6214_1_28 t x221222211 x2222211 → ec20782_6214_1_792 L p x221222212 x2222212 → ec20782_6214_1_798 L t x22122222 x222222 → @Eq (Prod (@OAI.NumberTheory.Transcendence.CurvePeriods.Bridge.Env L p Y ec_h0) (@OAI.NumberTheory.Transcendence.CurvePeriods.Bridge.Tiles.Deck L t p)) (ec20782_6214_1_927 L t p Y ec_h0 x2212221 x221222211 x221222212 x22122222) (ec20782_6214_1_928 L t p Y ec_h0 x22221 x2222211 x2222212 x222222) :=
  fun (L : Nat) (t : OAI.NumberTheory.Transcendence.CurvePeriods.Bridge.Tiles) (p : OAI.NumberTheory.Transcendence.CurvePeriods.Pace L) (Y : Type) (ec_h0 : Fintype Y) (x2212221 : @OAI.NumberTheory.Transcendence.CurvePeriods.Bridge.Env L p Y ec_h0) (x221222211 : OAI.NumberTheory.Transcendence.CurvePeriods.Bridge.Tiles.P t) (x221222212 : @OAI.NumberTheory.Transcendence.CurvePeriods.Bridge.Buffer L p) (x22122222 : OAI.NumberTheory.Transcendence.CurvePeriods.Bridge.Tiles.Tracks t L) (x22221 : @OAI.NumberTheory.Transcendence.CurvePeriods.Bridge.Env L p Y ec_h0) (x2222211 : OAI.NumberTheory.Transcendence.CurvePeriods.Bridge.Tiles.P t) (x2222212 : @OAI.NumberTheory.Transcendence.CurvePeriods.Bridge.Buffer L p) (x222222 : OAI.NumberTheory.Transcendence.CurvePeriods.Bridge.Tiles.Tracks t L) (h : ec20782_6214_1_829 L p Y ec_h0 x2212221 x22221) (h_1 : ec20782_6214_1_28 t x221222211 x2222211) (h_2 : ec20782_6214_1_792 L p x221222212 x2222212) (h_3 : ec20782_6214_1_798 L t x22122222 x222222) ↦ ec20782_6214_1_1164 L t p Y ec_h0 x2212221 x221222211 x221222212 x22122222 x22221 x2222211 x2222212 x222222 h h_1 h_2 h_3

theorem ec20782_6214_1_1351 :
    ∀ (L : Nat) (t : OAI.NumberTheory.Transcendence.CurvePeriods.Bridge.Tiles) (p : OAI.NumberTheory.Transcendence.CurvePeriods.Pace L) {x y : Prod (@OAI.NumberTheory.Transcendence.CurvePeriods.Bridge.Tiles.Head L t p) (OAI.NumberTheory.Transcendence.CurvePeriods.Bridge.Tiles.Tracks t L)}, @Eq (@OAI.NumberTheory.Transcendence.CurvePeriods.Bridge.Tiles.Head L t p) (@Prod.fst (@OAI.NumberTheory.Transcendence.CurvePeriods.Bridge.Tiles.Head L t p) (OAI.NumberTheory.Transcendence.CurvePeriods.Bridge.Tiles.Tracks t L) x) (@Prod.fst (@OAI.NumberTheory.Transcendence.CurvePeriods.Bridge.Tiles.Head L t p) (OAI.NumberTheory.Transcendence.CurvePeriods.Bridge.Tiles.Tracks t L) y) → @Eq (OAI.NumberTheory.Transcendence.CurvePeriods.Bridge.Tiles.Tracks t L) (@Prod.snd (@OAI.NumberTheory.Transcendence.CurvePeriods.Bridge.Tiles.Head L t p) (OAI.NumberTheory.Transcendence.CurvePeriods.Bridge.Tiles.Tracks t L) x) (@Prod.snd (@OAI.NumberTheory.Transcendence.CurvePeriods.Bridge.Tiles.Head L t p) (OAI.NumberTheory.Transcendence.CurvePeriods.Bridge.Tiles.Tracks t L) y) → @Eq (Prod (@OAI.NumberTheory.Transcendence.CurvePeriods.Bridge.Tiles.Head L t p) (OAI.NumberTheory.Transcendence.CurvePeriods.Bridge.Tiles.Tracks t L)) x y :=
  fun (L : Nat) (t : OAI.NumberTheory.Transcendence.CurvePeriods.Bridge.Tiles) (p : OAI.NumberTheory.Transcendence.CurvePeriods.Pace L) ↦ @ec20782_6214_1_1236 L t p

theorem ec20782_6214_1_1368 :
    ∀ (L : Nat) (t : OAI.NumberTheory.Transcendence.CurvePeriods.Bridge.Tiles) (p : OAI.NumberTheory.Transcendence.CurvePeriods.Pace L) (Y : Type) (ec_h0 : Fintype Y) {x y : Prod (@OAI.NumberTheory.Transcendence.CurvePeriods.Bridge.Env L p Y ec_h0) (@OAI.NumberTheory.Transcendence.CurvePeriods.Bridge.Tiles.Deck L t p)}, @Eq (@OAI.NumberTheory.Transcendence.CurvePeriods.Bridge.Env L p Y ec_h0) (@Prod.fst (@OAI.NumberTheory.Transcendence.CurvePeriods.Bridge.Env L p Y ec_h0) (@OAI.NumberTheory.Transcendence.CurvePeriods.Bridge.Tiles.Deck L t p) x) (@Prod.fst (@OAI.NumberTheory.Transcendence.CurvePeriods.Bridge.Env L p Y ec_h0) (@OAI.NumberTheory.Transcendence.CurvePeriods.Bridge.Tiles.Deck L t p) y) → @Eq (@OAI.NumberTheory.Transcendence.CurvePeriods.Bridge.Tiles.Deck L t p) (@Prod.snd (@OAI.NumberTheory.Transcendence.CurvePeriods.Bridge.Env L p Y ec_h0) (@OAI.NumberTheory.Transcendence.CurvePeriods.Bridge.Tiles.Deck L t p) x) (@Prod.snd (@OAI.NumberTheory.Transcendence.CurvePeriods.Bridge.Env L p Y ec_h0) (@OAI.NumberTheory.Transcendence.CurvePeriods.Bridge.Tiles.Deck L t p) y) → @Eq (Prod (@OAI.NumberTheory.Transcendence.CurvePeriods.Bridge.Env L p Y ec_h0) (@OAI.NumberTheory.Transcendence.CurvePeriods.Bridge.Tiles.Deck L t p)) x y :=
  fun (L : Nat) (t : OAI.NumberTheory.Transcendence.CurvePeriods.Bridge.Tiles) (p : OAI.NumberTheory.Transcendence.CurvePeriods.Pace L) (Y : Type) (ec_h0 : Fintype Y) ↦ @ec20782_6214_1_1266 L t p Y ec_h0

theorem ec20782_6214_1_1373 :
    ∀ (L : Nat) (p : OAI.NumberTheory.Transcendence.CurvePeriods.Pace L) (Y : Type) (ec_h0 : Fintype Y) (x221211 : @OAI.NumberTheory.Transcendence.CurvePeriods.Bridge.Env L p Y ec_h0), @Eq (@OAI.NumberTheory.Transcendence.CurvePeriods.Bridge.Env L p Y ec_h0) x221211 x221211 :=
  fun (L : Nat) (p : OAI.NumberTheory.Transcendence.CurvePeriods.Pace L) (Y : Type) (ec_h0 : Fintype Y) (x221211 : @OAI.NumberTheory.Transcendence.CurvePeriods.Bridge.Env L p Y ec_h0) ↦ ec20782_6214_1_1273 L p Y ec_h0 x221211

theorem ec20782_6214_1_1394 :
    ∀ (L : Nat) (p : OAI.NumberTheory.Transcendence.CurvePeriods.Pace L) (Y : Type) (s : Nat) (x211 : OAI.NumberTheory.Transcendence.CurvePeriods.Shape.A (ec20782_6214_1_129 L p s)) (x : @OAI.NumberTheory.Transcendence.CurvePeriods.Bridge.K₀ L p Y) {b : Prop}, ec20782_6214_1_785 L p x211 (ec20782_6214_1_836 L p Y x) → b → And (ec20782_6214_1_785 L p x211 (ec20782_6214_1_836 L p Y x)) b :=
  fun (L : Nat) (p : OAI.NumberTheory.Transcendence.CurvePeriods.Pace L) (Y : Type) (s : Nat) (x211 : OAI.NumberTheory.Transcendence.CurvePeriods.Shape.A (ec20782_6214_1_129 L p s)) (x : @OAI.NumberTheory.Transcendence.CurvePeriods.Bridge.K₀ L p Y) ↦ @ec20782_6214_1_1291 L p Y s x211 x

theorem ec20782_6214_1_1420 :
    ∀ (L : Nat) (t : OAI.NumberTheory.Transcendence.CurvePeriods.Bridge.Tiles) (p : OAI.NumberTheory.Transcendence.CurvePeriods.Pace L) (Y : Type) (ec_h0 : Fintype Y) (x221211 : @OAI.NumberTheory.Transcendence.CurvePeriods.Bridge.Env L p Y ec_h0) (x22121211 : OAI.NumberTheory.Transcendence.CurvePeriods.Bridge.Tiles.P t) (x22121212 : @OAI.NumberTheory.Transcendence.CurvePeriods.Bridge.Buffer L p) (x2212122 : OAI.NumberTheory.Transcendence.CurvePeriods.Bridge.Tiles.D t) {b : Prop}, ec20782_6214_1_940 L t p Y ec_h0 x221211 x22121211 x22121212 x2212122 (ec20782_6214_1_929 L t p Y ec_h0 x221211 x22121211 x22121212 x2212122) → b → And (ec20782_6214_1_940 L t p Y ec_h0 x221211 x22121211 x22121212 x2212122 (ec20782_6214_1_929 L t p Y ec_h0 x221211 x22121211 x22121212 x2212122)) b :=
  fun (L : Nat) (t : OAI.NumberTheory.Transcendence.CurvePeriods.Bridge.Tiles) (p : OAI.NumberTheory.Transcendence.CurvePeriods.Pace L) (Y : Type) (ec_h0 : Fintype Y) (x221211 : @OAI.NumberTheory.Transcendence.CurvePeriods.Bridge.Env L p Y ec_h0) (x22121211 : OAI.NumberTheory.Transcendence.CurvePeriods.Bridge.Tiles.P t) (x22121212 : @OAI.NumberTheory.Transcendence.CurvePeriods.Bridge.Buffer L p) (x2212122 : OAI.NumberTheory.Transcendence.CurvePeriods.Bridge.Tiles.D t) ↦ @ec20782_6214_1_1320 L t p Y ec_h0 x221211 x22121211 x22121212 x2212122

theorem ec20782_6214_1_1434 :
    ∀ (L : Nat) (t : OAI.NumberTheory.Transcendence.CurvePeriods.Bridge.Tiles) (p : OAI.NumberTheory.Transcendence.CurvePeriods.Pace L) (Y : Type) (ec_h0 : Fintype Y) (x2212221 : @OAI.NumberTheory.Transcendence.CurvePeriods.Bridge.Env L p Y ec_h0) (x221222211 : OAI.NumberTheory.Transcendence.CurvePeriods.Bridge.Tiles.P t) (x221222212 : @OAI.NumberTheory.Transcendence.CurvePeriods.Bridge.Buffer L p) (x22122222 : OAI.NumberTheory.Transcendence.CurvePeriods.Bridge.Tiles.Tracks t L) (x22221 : @OAI.NumberTheory.Transcendence.CurvePeriods.Bridge.Env L p Y ec_h0) (x2222211 : OAI.NumberTheory.Transcendence.CurvePeriods.Bridge.Tiles.P t) (x2222212 : @OAI.NumberTheory.Transcendence.CurvePeriods.Bridge.Buffer L p) (x222222 : OAI.NumberTheory.Transcendence.CurvePeriods.Bridge.Tiles.Tracks t L), ec20782_6214_1_829 L p Y ec_h0 x2212221 x22221 → ec20782_6214_1_28 t x221222211 x2222211 → ec20782_6214_1_792 L p x221222212 x2222212 → ec20782_6214_1_798 L t x22122222 x222222 → @Eq (Prod (@OAI.NumberTheory.Transcendence.CurvePeriods.Bridge.Env L p Y ec_h0) (@OAI.NumberTheory.Transcendence.CurvePeriods.Bridge.Tiles.Deck L t p)) (ec20782_6214_1_927 L t p Y ec_h0 x2212221 x221222211 x221222212 x22122222) (ec20782_6214_1_928 L t p Y ec_h0 x22221 x2222211 x2222212 x222222) :=
  fun (L : Nat) (t : OAI.NumberTheory.Transcendence.CurvePeriods.Bridge.Tiles) (p : OAI.NumberTheory.Transcendence.CurvePeriods.Pace L) (Y : Type) (ec_h0 : Fintype Y) (x2212221 : @OAI.NumberTheory.Transcendence.CurvePeriods.Bridge.Env L p Y ec_h0) (x221222211 : OAI.NumberTheory.Transcendence.CurvePeriods.Bridge.Tiles.P t) (x221222212 : @OAI.NumberTheory.Transcendence.CurvePeriods.Bridge.Buffer L p) (x22122222 : OAI.NumberTheory.Transcendence.CurvePeriods.Bridge.Tiles.Tracks t L) (x22221 : @OAI.NumberTheory.Transcendence.CurvePeriods.Bridge.Env L p Y ec_h0) (x2222211 : OAI.NumberTheory.Transcendence.CurvePeriods.Bridge.Tiles.P t) (x2222212 : @OAI.NumberTheory.Transcendence.CurvePeriods.Bridge.Buffer L p) (x222222 : OAI.NumberTheory.Transcendence.CurvePeriods.Bridge.Tiles.Tracks t L) (h : ec20782_6214_1_829 L p Y ec_h0 x2212221 x22221) (h_1 : ec20782_6214_1_28 t x221222211 x2222211) (h_2 : ec20782_6214_1_792 L p x221222212 x2222212) (h_3 : ec20782_6214_1_798 L t x22122222 x222222) ↦ ec20782_6214_1_1328 L t p Y ec_h0 x2212221 x221222211 x221222212 x22122222 x22221 x2222211 x2222212 x222222 h h_1 h_2 h_3

theorem ec20782_6214_1_1456 :
    ∀ (L : Nat) (t : OAI.NumberTheory.Transcendence.CurvePeriods.Bridge.Tiles) (p : OAI.NumberTheory.Transcendence.CurvePeriods.Pace L) {x y : Prod (@OAI.NumberTheory.Transcendence.CurvePeriods.Bridge.Tiles.Head L t p) (OAI.NumberTheory.Transcendence.CurvePeriods.Bridge.Tiles.Tracks t L)}, @Eq (@OAI.NumberTheory.Transcendence.CurvePeriods.Bridge.Tiles.Head L t p) (@Prod.fst (@OAI.NumberTheory.Transcendence.CurvePeriods.Bridge.Tiles.Head L t p) (OAI.NumberTheory.Transcendence.CurvePeriods.Bridge.Tiles.Tracks t L) x) (@Prod.fst (@OAI.NumberTheory.Transcendence.CurvePeriods.Bridge.Tiles.Head L t p) (OAI.NumberTheory.Transcendence.CurvePeriods.Bridge.Tiles.Tracks t L) y) → @Eq (OAI.NumberTheory.Transcendence.CurvePeriods.Bridge.Tiles.Tracks t L) (@Prod.snd (@OAI.NumberTheory.Transcendence.CurvePeriods.Bridge.Tiles.Head L t p) (OAI.NumberTheory.Transcendence.CurvePeriods.Bridge.Tiles.Tracks t L) x) (@Prod.snd (@OAI.NumberTheory.Transcendence.CurvePeriods.Bridge.Tiles.Head L t p) (OAI.NumberTheory.Transcendence.CurvePeriods.Bridge.Tiles.Tracks t L) y) → @Eq (Prod (@OAI.NumberTheory.Transcendence.CurvePeriods.Bridge.Tiles.Head L t p) (OAI.NumberTheory.Transcendence.CurvePeriods.Bridge.Tiles.Tracks t L)) x y :=
  fun (L : Nat) (t : OAI.NumberTheory.Transcendence.CurvePeriods.Bridge.Tiles) (p : OAI.NumberTheory.Transcendence.CurvePeriods.Pace L) ↦ @ec20782_6214_1_1351 L t p

theorem ec20782_6214_1_1480 :
    ∀ (L : Nat) (t : OAI.NumberTheory.Transcendence.CurvePeriods.Bridge.Tiles) (p : OAI.NumberTheory.Transcendence.CurvePeriods.Pace L) (Y : Type) (ec_h0 : Fintype Y) {x y : Prod (@OAI.NumberTheory.Transcendence.CurvePeriods.Bridge.Env L p Y ec_h0) (@OAI.NumberTheory.Transcendence.CurvePeriods.Bridge.Tiles.Deck L t p)}, @Eq (@OAI.NumberTheory.Transcendence.CurvePeriods.Bridge.Env L p Y ec_h0) (@Prod.fst (@OAI.NumberTheory.Transcendence.CurvePeriods.Bridge.Env L p Y ec_h0) (@OAI.NumberTheory.Transcendence.CurvePeriods.Bridge.Tiles.Deck L t p) x) (@Prod.fst (@OAI.NumberTheory.Transcendence.CurvePeriods.Bridge.Env L p Y ec_h0) (@OAI.NumberTheory.Transcendence.CurvePeriods.Bridge.Tiles.Deck L t p) y) → @Eq (@OAI.NumberTheory.Transcendence.CurvePeriods.Bridge.Tiles.Deck L t p) (@Prod.snd (@OAI.NumberTheory.Transcendence.CurvePeriods.Bridge.Env L p Y ec_h0) (@OAI.NumberTheory.Transcendence.CurvePeriods.Bridge.Tiles.Deck L t p) x) (@Prod.snd (@OAI.NumberTheory.Transcendence.CurvePeriods.Bridge.Env L p Y ec_h0) (@OAI.NumberTheory.Transcendence.CurvePeriods.Bridge.Tiles.Deck L t p) y) → @Eq (Prod (@OAI.NumberTheory.Transcendence.CurvePeriods.Bridge.Env L p Y ec_h0) (@OAI.NumberTheory.Transcendence.CurvePeriods.Bridge.Tiles.Deck L t p)) x y :=
  fun (L : Nat) (t : OAI.NumberTheory.Transcendence.CurvePeriods.Bridge.Tiles) (p : OAI.NumberTheory.Transcendence.CurvePeriods.Pace L) (Y : Type) (ec_h0 : Fintype Y) ↦ @ec20782_6214_1_1368 L t p Y ec_h0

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

@[reducible] noncomputable def ec60404_2604_1_438 :
    Nat :=
  ec60404_2604_1_345 (nat_lit 1)

@[reducible] noncomputable def ec60404_2604_1_452 :
    Nat :=
  ec60404_2604_1_323 (nat_lit 1)

@[reducible] noncomputable def ec60404_2604_1_459 :
    Nat :=
  ec60404_2604_1_367 (nat_lit 1)

@[reducible] noncomputable def ec60404_2604_1_479 :
    Nat :=
  ec60404_2604_1_346 (nat_lit 1)

@[reducible] noncomputable def ec60404_2604_1_496 :
    Nat :=
  ec60404_2604_1_369 (nat_lit 1)

@[reducible] noncomputable def ec60404_2604_1_518 :
    Nat :=
  ec60404_2604_1_381 (nat_lit 1)

@[reducible] noncomputable def ec60404_2604_1_556 :
    Nat :=
  ec60404_2604_1_530 (nat_lit 1)

@[reducible] noncomputable def ec60404_2604_1_574 :
    Nat :=
  ec60404_2604_1_379 ec60404_2604_1_23

@[reducible] noncomputable def ec60404_2604_1_580 :
    Nat :=
  ec60404_2604_1_376 ec60404_2604_1_84

@[reducible] noncomputable def ec60404_2604_1_587 :
    Nat :=
  ec60404_2604_1_525 (nat_lit 1)

@[reducible] noncomputable def ec60404_2604_1_596 :
    Nat :=
  Nat.mul (nat_lit 54263808) ec60404_2604_1_496

@[reducible] noncomputable def ec60404_2604_1_628 :
    Nat :=
  ec60404_2604_1_339 ec60404_2604_1_78

@[reducible] noncomputable def ec60404_2604_1_633 :
    Nat :=
  Nat.mul (nat_lit 69) ec60404_2604_1_479

@[reducible] noncomputable def ec60404_2604_1_641 :
    Nat :=
  ec60404_2604_1_527 (nat_lit 1)

@[reducible] noncomputable def ec60404_2604_1_658 :
    Nat :=
  ec60404_2604_1_519 (nat_lit 0)

@[reducible] noncomputable def ec60404_2604_1_663 :
    Nat :=
  Nat.mul (nat_lit 6407306843957534620385280207) ec60404_2604_1_518

@[reducible] noncomputable def ec60404_2604_1_675 :
    Nat :=
  Nat.add ec60404_2604_1_491 (nat_lit 0)

@[reducible] noncomputable def ec60404_2604_1_683 :
    Nat :=
  Nat.add (nat_lit 0) ec60404_2604_1_491

@[reducible] noncomputable def ec60404_2604_1_701 :
    Nat → Nat :=
  Nat.add ec60404_2604_1_683

@[reducible] noncomputable def ec60404_2604_1_728 :
    Nat :=
  ec60404_2604_1_523 ec60404_2604_1_6

@[reducible] noncomputable def ec60404_2604_1_744 :
    Nat :=
  ec60404_2604_1_365 ec60404_2604_1_124

@[reducible] noncomputable def ec60404_2604_1_756 :
    Nat :=
  ec60404_2604_1_525 ec60404_2604_1_77

@[reducible] noncomputable def ec60404_2604_1_760 :
    Nat :=
  Nat.add (nat_lit 0) ec60404_2604_1_677

@[reducible] noncomputable def ec60404_2604_1_771 :
    Nat :=
  Nat.mul (nat_lit 6407306843957534620385280207) ec60404_2604_1_641

@[reducible] noncomputable def ec60404_2604_1_817 :
    Nat :=
  ec60404_2604_1_526 ec60404_2604_1_163

@[reducible] noncomputable def ec60404_2604_1_838 :
    Nat :=
  Nat.add (nat_lit 0) ec60404_2604_1_756

@[reducible] noncomputable def ec60404_2604_1_839 :
    Nat :=
  Nat.mul (nat_lit 25) ec60404_2604_1_733

@[reducible] noncomputable def ec60404_2604_1_842 :
    Nat :=
  ec60404_2604_1_527 ec60404_2604_1_152

@[reducible] noncomputable def ec60404_2604_1_845 :
    Nat :=
  Nat.add ec60404_2604_1_728 (nat_lit 0)

@[reducible] noncomputable def ec60404_2604_1_850 :
    Nat :=
  ec60404_2604_1_525 ec60404_2604_1_163

@[reducible] noncomputable def ec60404_2604_1_861 :
    Nat :=
  Nat.mul (nat_lit 25) ec60404_2604_1_744

@[reducible] noncomputable def ec60404_2604_1_870 :
    Nat :=
  Nat.mul (Nat.succ (nat_lit 542626879)) ec60404_2604_1_760

@[reducible] noncomputable def ec60404_2604_1_877 :
    Nat :=
  Nat.add (nat_lit 0) ec60404_2604_1_832

@[reducible] noncomputable def ec60404_2604_1_879 :
    Nat :=
  ec60404_2604_1_866 (nat_lit 1)

@[reducible] noncomputable def ec60404_2604_1_881 :
    Nat :=
  ec60404_2604_1_868 (nat_lit 1)

@[reducible] noncomputable def ec60404_2604_1_882 :
    Nat :=
  Nat.add (nat_lit 0) ec60404_2604_1_842

@[reducible] noncomputable def ec60404_2604_1_899 :
    Nat :=
  ec60404_2604_1_530 ec60404_2604_1_286

@[reducible] noncomputable def ec60404_2604_1_905 :
    Nat :=
  ec60404_2604_1_529 ec60404_2604_1_286

@[reducible] noncomputable def ec60404_2604_1_907 :
    Nat :=
  ec60404_2604_1_523 ec60404_2604_1_295

@[reducible] noncomputable def ec60404_2604_1_923 :
    Nat :=
  Nat.mul (Nat.succ (nat_lit 249)) ec60404_2604_1_845

@[reducible] noncomputable def ec60404_2604_1_924 :
    Nat :=
  ec60404_2604_1_0 ec60404_2604_1_838

@[reducible] noncomputable def ec60404_2604_1_928 :
    Nat :=
  Nat.mul (nat_lit 256) ec60404_2604_1_881

@[reducible] noncomputable def ec60404_2604_1_950 :
    Nat :=
  ec60404_2604_1_805 ec60404_2604_1_122

@[reducible] noncomputable def ec60404_2604_1_952 :
    Nat :=
  Nat.add (nat_lit 0) ec60404_2604_1_879

@[reducible] noncomputable def ec60404_2604_1_954 :
    Nat :=
  ec60404_2604_1_4 ec60404_2604_1_882

@[reducible] noncomputable def ec60404_2604_1_961 :
    Nat :=
  Nat.mul (Nat.succ (nat_lit 30223145490365729341439859)) ec60404_2604_1_877

@[reducible] noncomputable def ec60404_2604_1_965 :
    Nat :=
  ec60404_2604_1_809 ec60404_2604_1_237

@[reducible] noncomputable def ec60404_2604_1_966 :
    Nat :=
  Nat.mul (nat_lit 8) ec60404_2604_1_950

@[reducible] noncomputable def ec60404_2604_1_968 :
    Nat :=
  ec60404_2604_1_805 ec60404_2604_1_237

@[reducible] noncomputable def ec60404_2604_1_978 :
    Nat :=
  ec60404_2604_1_866 ec60404_2604_1_186

@[reducible] noncomputable def ec60404_2604_1_985 :
    Nat :=
  ec60404_2604_1_868 ec60404_2604_1_186

@[reducible] noncomputable def ec60404_2604_1_997 :
    Nat :=
  Nat.mul (Nat.succ (nat_lit 16776703)) ec60404_2604_1_952

@[reducible] noncomputable def ec60404_2604_1_998 :
    Nat :=
  Nat.mul (nat_lit 1048576) ec60404_2604_1_990

@[reducible] noncomputable def ec60404_2604_1_1468 :
    OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 676) ec60404_2604_1_168 ec60404_2604_1_1317

@[reducible] noncomputable def ec60404_2604_1_1472 :
    Nat → Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.neg ec60404_2604_1_1426

@[reducible] noncomputable def ec60404_2604_1_1473 :
    OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 80) ec60404_2604_1_188 ec60404_2604_1_1319

@[reducible] noncomputable def ec60404_2604_1_1477 :
    Nat :=
  ec60404_2604_1_1188 ec60404_2604_1_847

@[reducible] noncomputable def ec60404_2604_1_1478 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 991482710765284539763129073471345016576356070621185200) ec60404_2604_1_1447

@[reducible] noncomputable def ec60404_2604_1_1479 :
    Nat :=
  Nat.mul (nat_lit 18446744073709551616) ec60404_2604_1_1435

@[reducible] noncomputable def ec60404_2604_1_1480 :
    Nat :=
  ec60404_2604_1_1267 ec60404_2604_1_535

@[reducible] noncomputable def ec60404_2604_1_1481 :
    Nat :=
  ec60404_2604_1_1410 ec60404_2604_1_28

@[reducible] noncomputable def ec60404_2604_1_1482 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 4258450795097256944104649072993650618507651562227854962445516900) ec60404_2604_1_1451

@[reducible] noncomputable def ec60404_2604_1_1485 :
    Nat :=
  Nat.add (nat_lit 0) ec60404_2604_1_1420

@[reducible] noncomputable def ec60404_2604_1_1486 :
    Nat :=
  Nat.mul (nat_lit 70) ec60404_2604_1_1420

@[reducible] noncomputable def ec60404_2604_1_1487 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 1039644974923418770719105112179635446033755314672648165785600) ec60404_2604_1_1450

@[reducible] noncomputable def ec60404_2604_1_1488 :
    Nat :=
  ec60404_2604_1_1264 ec60404_2604_1_535

@[reducible] noncomputable def ec60404_2604_1_1489 :
    Nat :=
  Nat.add (nat_lit 0) ec60404_2604_1_1455

@[reducible] noncomputable def ec60404_2604_1_1490 :
    Nat :=
  Nat.mul (nat_lit 1048576) ec60404_2604_1_1420

@[reducible] noncomputable def ec60404_2604_1_1491 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 170335432691452969216682038287435391536998760466866185969493624800) ec60404_2604_1_1444

@[reducible] noncomputable def ec60404_2604_1_1492 :
    Nat :=
  ec60404_2604_1_1360 ec60404_2604_1_133

@[reducible] noncomputable def ec60404_2604_1_1493 :
    Nat :=
  ec60404_2604_1_1042 ec60404_2604_1_992

@[reducible] noncomputable def ec60404_2604_1_1494 :
    Nat :=
  ec60404_2604_1_1040 ec60404_2604_1_992

@[reducible] noncomputable def ec60404_2604_1_1495 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 4309552204638424027433904861876360159592765092961168936072485478000) ec60404_2604_1_1419

@[reducible] noncomputable def ec60404_2604_1_1497 :
    Nat :=
  ec60404_2604_1_1459 (nat_lit 1)

@[reducible] noncomputable def ec60404_2604_1_1500 :
    Nat :=
  ec60404_2604_1_1330 ec60404_2604_1_304

@[reducible] noncomputable def ec60404_2604_1_1501 :
    Nat :=
  ec60404_2604_1_1332 ec60404_2604_1_304

@[reducible] noncomputable def ec60404_2604_1_1502 :
    Nat :=
  ec60404_2604_1_1362 ec60404_2604_1_133

@[reducible] noncomputable def ec60404_2604_1_1503 :
    Nat :=
  ec60404_2604_1_1414 ec60404_2604_1_28

@[reducible] noncomputable def ec60404_2604_1_1505 :
    Nat :=
  ec60404_2604_1_1472 (nat_lit 1)

@[reducible] noncomputable def ec60404_2604_1_1506 :
    Nat :=
  ec60404_2604_1_1191 ec60404_2604_1_847

@[reducible] noncomputable def ec60404_2604_1_1507 :
    OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 4194308) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 4194308) (nat_lit 1)) :=
  ec60404_2604_1_10 ec60404_2604_1_1398 (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.nil (nat_lit 4194308))

@[reducible] noncomputable def ec60404_2604_1_1508 :
    Nat :=
  Nat.mul (Nat.succ (nat_lit 60446290980731458682879789)) ec60404_2604_1_1427

@[reducible] noncomputable def ec60404_2604_1_1509 :
    Nat :=
  ec60404_2604_1_0 ec60404_2604_1_1448

@[reducible] noncomputable def ec60404_2604_1_1510 :
    Nat :=
  ec60404_2604_1_31 ec60404_2604_1_1423

@[reducible] noncomputable def ec60404_2604_1_1511 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 170335432691452969216682038287435391536998760466866185969493624800) ec60404_2604_1_1491

@[reducible] noncomputable def ec60404_2604_1_1512 :
    Nat :=
  Nat.add ec60404_2604_1_1258 ec60404_2604_1_765

@[reducible] noncomputable def ec60404_2604_1_1513 :
    Nat :=
  ec60404_2604_1_701 ec60404_2604_1_1288

@[reducible] noncomputable def ec60404_2604_1_1514 :
    Nat :=
  Nat.mul (nat_lit 18446744073709551616) ec60404_2604_1_1505

@[reducible] noncomputable def ec60404_2604_1_1515 :
    Nat :=
  Nat.add ec60404_2604_1_658 ec60404_2604_1_1273

@[reducible] noncomputable def ec60404_2604_1_1516 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 991482710765284539763129073471345016576356070621185200) ec60404_2604_1_1478

@[reducible] noncomputable def ec60404_2604_1_1517 :
    Nat :=
  Nat.add ec60404_2604_1_965 ec60404_2604_1_1079

@[reducible] noncomputable def ec60404_2604_1_1518 :
    Nat :=
  Nat.add ec60404_2604_1_1230 ec60404_2604_1_850

@[reducible] noncomputable def ec60404_2604_1_1519 :
    Nat :=
  Nat.mul (nat_lit 3) ec60404_2604_1_1506

@[reducible] noncomputable def ec60404_2604_1_1520 :
    Nat :=
  ec60404_2604_1_1360 ec60404_2604_1_282

@[reducible] noncomputable def ec60404_2604_1_1521 :
    Nat :=
  ec60404_2604_1_1332 ec60404_2604_1_466

@[reducible] noncomputable def ec60404_2604_1_1522 :
    Nat :=
  ec60404_2604_1_1410 ec60404_2604_1_156

@[reducible] noncomputable def ec60404_2604_1_1524 :
    Nat :=
  Nat.add (nat_lit 0) ec60404_2604_1_1497

@[reducible] noncomputable def ec60404_2604_1_1525 :
    Nat :=
  ec60404_2604_1_1191 ec60404_2604_1_876

@[reducible] noncomputable def ec60404_2604_1_1526 :
    Nat :=
  Nat.add ec60404_2604_1_1225 ec60404_2604_1_842

@[reducible] noncomputable def ec60404_2604_1_1527 :
    Nat :=
  ec60404_2604_1_1267 ec60404_2604_1_724

@[reducible] noncomputable def ec60404_2604_1_1529 :
    Nat :=
  ec60404_2604_1_1330 ec60404_2604_1_466

@[reducible] noncomputable def ec60404_2604_1_1530 :
    Nat :=
  ec60404_2604_1_701 ec60404_2604_1_1297

@[reducible] noncomputable def ec60404_2604_1_1531 :
    Nat :=
  ec60404_2604_1_1414 ec60404_2604_1_156

@[reducible] noncomputable def ec60404_2604_1_1532 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 4309552204638424027433904861876360159592765092961168936072485478000) ec60404_2604_1_1495

@[reducible] noncomputable def ec60404_2604_1_1533 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 4258450795097256944104649072993650618507651562227854962445516900) ec60404_2604_1_1482

@[reducible] noncomputable def ec60404_2604_1_1534 :
    Nat :=
  ec60404_2604_1_1188 ec60404_2604_1_876

@[reducible] noncomputable def ec60404_2604_1_1535 :
    Nat :=
  Nat.mul (nat_lit 1048576) ec60404_2604_1_1497

@[reducible] noncomputable def ec60404_2604_1_1536 :
    Nat :=
  Nat.mul (nat_lit 70) ec60404_2604_1_1497

@[reducible] noncomputable def ec60404_2604_1_1537 :
    Nat :=
  ec60404_2604_1_1472 ec60404_2604_1_47

@[reducible] noncomputable def ec60404_2604_1_1538 :
    Nat :=
  Nat.mul (nat_lit 2) ec60404_2604_1_1477

@[reducible] noncomputable def ec60404_2604_1_1539 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 1039644974923418770719105112179635446033755314672648165785600) ec60404_2604_1_1487

@[reducible] noncomputable def ec60404_2604_1_1540 :
    Nat :=
  Nat.add ec60404_2604_1_1185 ec60404_2604_1_899

@[reducible] noncomputable def ec60404_2604_1_1541 :
    Nat :=
  ec60404_2604_1_1362 ec60404_2604_1_282

@[reducible] noncomputable def ec60404_2604_1_1542 :
    Nat :=
  Nat.add ec60404_2604_1_928 ec60404_2604_1_1136

@[reducible] noncomputable def ec60404_2604_1_1543 :
    Nat :=
  ec60404_2604_1_1264 ec60404_2604_1_724

@[reducible] noncomputable def ec60404_2604_1_1544 :
    Nat :=
  ec60404_2604_1_1459 ec60404_2604_1_47

@[reducible] noncomputable def ec60404_2604_1_1545 :
    Nat :=
  Nat.mul (nat_lit 8) ec60404_2604_1_1481

@[reducible] noncomputable def ec60404_2604_1_1546 :
    Nat :=
  Nat.add ec60404_2604_1_1182 ec60404_2604_1_879

@[reducible] noncomputable def ec60404_2604_1_1547 :
    Nat :=
  Nat.mul (Nat.succ (nat_lit 259911243730854750151347216774627003089189992316564453457919)) ec60404_2604_1_1485

@[reducible] noncomputable def ec60404_2604_1_1548 :
    OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 1076) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 1076) ec60404_2604_1_169) :=
  ec60404_2604_1_298 ec60404_2604_1_109 ec60404_2604_1_1311

@[reducible] noncomputable def ec60404_2604_1_1549 :
    OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 1076) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 1076) ec60404_2604_1_169) :=
  ec60404_2604_1_298 ec60404_2604_1_989 ec60404_2604_1_957

@[reducible] noncomputable def ec60404_2604_1_1550 :
    OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 31040) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 31040) ec60404_2604_1_173) :=
  @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 31040) ec60404_2604_1_173 ec60404_2604_1_113 ec60404_2604_1_1302

@[reducible] noncomputable def ec60404_2604_1_1551 :
    OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 108) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 108) ec60404_2604_1_187) :=
  @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 108) ec60404_2604_1_187 ec60404_2604_1_109 ec60404_2604_1_1315

@[reducible] noncomputable def ec60404_2604_1_1552 :
    Nat :=
  ec60404_2604_1_106 ec60404_2604_1_1489

@[reducible] noncomputable def ec60404_2604_1_1553 :
    Nat :=
  ec60404_2604_1_1472 ec60404_2604_1_128

@[reducible] noncomputable def ec60404_2604_1_1554 :
    Nat :=
  Nat.mul (nat_lit 100) ec60404_2604_1_1522

@[reducible] noncomputable def ec60404_2604_1_1555 :
    Nat :=
  ec60404_2604_1_1362 ec60404_2604_1_416

@[reducible] noncomputable def ec60404_2604_1_1556 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 4309552204638424027433904861876360159592765092961168936072485478000) ec60404_2604_1_1532

@[reducible] noncomputable def ec60404_2604_1_1557 :
    Nat :=
  Nat.add ec60404_2604_1_1004 ec60404_2604_1_1074

@[reducible] noncomputable def ec60404_2604_1_1558 :
    Nat :=
  ec60404_2604_1_1188 ec60404_2604_1_940

@[reducible] noncomputable def ec60404_2604_1_1559 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 991482710765284539763129073471345016576356070621185200) ec60404_2604_1_1516

@[reducible] noncomputable def ec60404_2604_1_1560 :
    Nat :=
  ec60404_2604_1_1360 ec60404_2604_1_416

@[reducible] noncomputable def ec60404_2604_1_1561 :
    Nat :=
  ec60404_2604_1_1410 ec60404_2604_1_290

@[reducible] noncomputable def ec60404_2604_1_1562 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 1039644974923418770719105112179635446033755314672648165785600) ec60404_2604_1_1539

@[reducible] noncomputable def ec60404_2604_1_1563 :
    Nat :=
  ec60404_2604_1_1264 ec60404_2604_1_812

@[reducible] noncomputable def ec60404_2604_1_1564 :
    Nat :=
  ec60404_2604_1_1267 ec60404_2604_1_812

@[reducible] noncomputable def ec60404_2604_1_1565 :
    Nat :=
  Nat.mul (nat_lit 8) ec60404_2604_1_1537

@[reducible] noncomputable def ec60404_2604_1_1566 :
    Nat :=
  ec60404_2604_1_1330 ec60404_2604_1_654

@[reducible] noncomputable def ec60404_2604_1_1567 :
    Nat :=
  ec60404_2604_1_1459 ec60404_2604_1_128

@[reducible] noncomputable def ec60404_2604_1_1568 :
    Nat :=
  Nat.mul (nat_lit 65536) ec60404_2604_1_1529

@[reducible] noncomputable def ec60404_2604_1_1569 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 4258450795097256944104649072993650618507651562227854962445516900) ec60404_2604_1_1533

@[reducible] noncomputable def ec60404_2604_1_1570 :
    Nat :=
  ec60404_2604_1_803 ec60404_2604_1_1280

@[reducible] noncomputable def ec60404_2604_1_1571 :
    Nat :=
  Nat.mul (nat_lit 1) ec60404_2604_1_1531

@[reducible] noncomputable def ec60404_2604_1_1572 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 170335432691452969216682038287435391536998760466866185969493624800) ec60404_2604_1_1511

@[reducible] noncomputable def ec60404_2604_1_1573 :
    Nat :=
  ec60404_2604_1_1191 ec60404_2604_1_940

@[reducible] noncomputable def ec60404_2604_1_1574 :
    Nat :=
  ec60404_2604_1_1414 ec60404_2604_1_290

@[reducible] noncomputable def ec60404_2604_1_1576 :
    Nat :=
  ec60404_2604_1_1332 ec60404_2604_1_654

@[reducible] noncomputable def ec60404_2604_1_1577 :
    Nat :=
  ec60404_2604_1_0 ec60404_2604_1_1540

@[reducible] noncomputable def ec60404_2604_1_1578 :
    Nat :=
  ec60404_2604_1_4 ec60404_2604_1_1526

@[reducible] noncomputable def ec60404_2604_1_1579 :
    Nat :=
  Nat.mul (Nat.succ (nat_lit 3965930843061138155397621502897445781802903483842559719)) ec60404_2604_1_1524

@[reducible] noncomputable def ec60404_2604_1_1580 :
    Nat :=
  ec60404_2604_1_4 ec60404_2604_1_1512

@[reducible] noncomputable def ec60404_2604_1_1581 :
    Nat :=
  Nat.mul (Nat.succ (nat_lit 65534)) ec60404_2604_1_1542

@[reducible] noncomputable def ec60404_2604_1_1582 :
    Nat :=
  ec60404_2604_1_0 ec60404_2604_1_1517

@[reducible] noncomputable def ec60404_2604_1_1583 :
    Nat :=
  ec60404_2604_1_0 ec60404_2604_1_1518

@[reducible] noncomputable def ec60404_2604_1_1584 :
    Nat :=
  ec60404_2604_1_1264 ec60404_2604_1_889

@[reducible] noncomputable def ec60404_2604_1_1585 :
    OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env :=
  ec60404_2604_1_475 ec60404_2604_1_1404

@[reducible] noncomputable def ec60404_2604_1_1586 :
    Nat :=
  Nat.mul (nat_lit 53) ec60404_2604_1_1564

@[reducible] noncomputable def ec60404_2604_1_1587 :
    Nat :=
  ec60404_2604_1_803 ec60404_2604_1_1325

@[reducible] noncomputable def ec60404_2604_1_1589 :
    Nat :=
  ec60404_2604_1_1267 ec60404_2604_1_889

@[reducible] noncomputable def ec60404_2604_1_1590 :
    Nat :=
  ec60404_2604_1_1414 ec60404_2604_1_429

@[reducible] noncomputable def ec60404_2604_1_1591 :
    Nat :=
  ec60404_2604_1_1360 ec60404_2604_1_665

@[reducible] noncomputable def ec60404_2604_1_1594 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 4258450795097256944104649072993650618507651562227854962445516900) ec60404_2604_1_1569

@[reducible] noncomputable def ec60404_2604_1_1596 :
    Nat :=
  Nat.mul (nat_lit 100) ec60404_2604_1_1555

@[reducible] noncomputable def ec60404_2604_1_1597 :
    Nat :=
  ec60404_2604_1_1410 ec60404_2604_1_429

@[reducible] noncomputable def ec60404_2604_1_1599 :
    Nat :=
  Nat.mul (nat_lit 5) ec60404_2604_1_1560

@[reducible] noncomputable def ec60404_2604_1_1600 :
    Nat :=
  Nat.mul (nat_lit 1) ec60404_2604_1_1560

@[reducible] noncomputable def ec60404_2604_1_1601 :
    Nat :=
  ec60404_2604_1_1188 ec60404_2604_1_986

@[reducible] noncomputable def ec60404_2604_1_1603 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 1039644974923418770719105112179635446033755314672648165785600) ec60404_2604_1_1562

@[reducible] noncomputable def ec60404_2604_1_1605 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 170335432691452969216682038287435391536998760466866185969493624800) ec60404_2604_1_1572

@[reducible] noncomputable def ec60404_2604_1_1606 :
    Nat :=
  ec60404_2604_1_1330 ec60404_2604_1_794

@[reducible] noncomputable def ec60404_2604_1_1607 :
    Nat :=
  ec60404_2604_1_1472 ec60404_2604_1_250

@[reducible] noncomputable def ec60404_2604_1_1608 :
    Nat :=
  Nat.add ec60404_2604_1_1163 ec60404_2604_1_978

@[reducible] noncomputable def ec60404_2604_1_1609 :
    Nat :=
  Nat.mul (nat_lit 1048576) ec60404_2604_1_1566

@[reducible] noncomputable def ec60404_2604_1_1610 :
    OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env :=
  ec60404_2604_1_475 ec60404_2604_1_1402

@[reducible] noncomputable def ec60404_2604_1_1612 :
    Nat :=
  ec60404_2604_1_1459 ec60404_2604_1_250

@[reducible] noncomputable def ec60404_2604_1_1613 :
    Nat :=
  Nat.add ec60404_2604_1_1101 ec60404_2604_1_998

@[reducible] noncomputable def ec60404_2604_1_1614 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 991482710765284539763129073471345016576356070621185200) ec60404_2604_1_1559

@[reducible] noncomputable def ec60404_2604_1_1615 :
    Nat :=
  ec60404_2604_1_1191 ec60404_2604_1_986

@[reducible] noncomputable def ec60404_2604_1_1616 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 4309552204638424027433904861876360159592765092961168936072485478000) ec60404_2604_1_1556

@[reducible] noncomputable def ec60404_2604_1_1617 :
    Nat :=
  ec60404_2604_1_1332 ec60404_2604_1_794

@[reducible] noncomputable def ec60404_2604_1_1618 :
    Nat :=
  ec60404_2604_1_1362 ec60404_2604_1_665

@[reducible] noncomputable def ec60404_2604_1_1620 :
    Nat → Nat :=
  Nat.add ec60404_2604_1_1590

@[reducible] noncomputable def ec60404_2604_1_1624 :
    OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 2170618320) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 2170618320) ec60404_2604_1_162) :=
  @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 2170618320) ec60404_2604_1_162 ec60404_2604_1_989 ec60404_2604_1_1045

@[reducible] noncomputable def ec60404_2604_1_1626 :
    OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 10396762048685810903036733600) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 10396762048685810903036733600) ec60404_2604_1_119) :=
  @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 10396762048685810903036733600) ec60404_2604_1_119 ec60404_2604_1_989 ec60404_2604_1_1050

@[reducible] noncomputable def ec60404_2604_1_1628 :
    OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 1039644974923418770719105112179635446033755314672648165785600) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 1039644974923418770719105112179635446033755314672648165785600) ec60404_2604_1_157) :=
  @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 1039644974923418770719105112179635446033755314672648165785600) ec60404_2604_1_157 ec60404_2604_1_989 ec60404_2604_1_1052

@[reducible] noncomputable def ec60404_2604_1_1629 :
    Nat :=
  ec60404_2604_1_1267 ec60404_2604_1_934

@[reducible] noncomputable def ec60404_2604_1_1630 :
    Nat :=
  Nat.mul (nat_lit 100) ec60404_2604_1_1607

@[reducible] noncomputable def ec60404_2604_1_1631 :
    Nat :=
  Nat.add ec60404_2604_1_1300 ec60404_2604_1_870

@[reducible] noncomputable def ec60404_2604_1_1632 :
    Nat :=
  ec60404_2604_1_1414 ec60404_2604_1_691

@[reducible] noncomputable def ec60404_2604_1_1633 :
    Nat :=
  ec60404_2604_1_1472 ec60404_2604_1_398

@[reducible] noncomputable def ec60404_2604_1_1634 :
    Nat :=
  ec60404_2604_1_1360 ec60404_2604_1_798

@[reducible] noncomputable def ec60404_2604_1_1635 :
    Nat :=
  ec60404_2604_1_1330 ec60404_2604_1_821

@[reducible] noncomputable def ec60404_2604_1_1636 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 1039644974923418770719105112179635446033755314672648165785600) ec60404_2604_1_1603

@[reducible] noncomputable def ec60404_2604_1_1637 :
    Nat :=
  Nat.add ec60404_2604_1_923 ec60404_2604_1_1266

@[reducible] noncomputable def ec60404_2604_1_1638 :
    Nat :=
  ec60404_2604_1_1191 ec60404_2604_1_1016

@[reducible] noncomputable def ec60404_2604_1_1639 :
    Nat :=
  Nat.add ec60404_2604_1_1066 ec60404_2604_1_1136

@[reducible] noncomputable def ec60404_2604_1_1640 :
    Nat :=
  ec60404_2604_1_1264 ec60404_2604_1_934

@[reducible] noncomputable def ec60404_2604_1_1641 :
    Nat :=
  ec60404_2604_1_1332 ec60404_2604_1_821

@[reducible] noncomputable def ec60404_2604_1_1642 :
    Nat :=
  ec60404_2604_1_1188 ec60404_2604_1_1016

@[reducible] noncomputable def ec60404_2604_1_1643 :
    Nat :=
  Nat.mul (nat_lit 1) ec60404_2604_1_1612

@[reducible] noncomputable def ec60404_2604_1_1644 :
    Nat :=
  Nat.mul (nat_lit 65536) ec60404_2604_1_1589

@[reducible] noncomputable def ec60404_2604_1_1645 :
    Nat :=
  ec60404_2604_1_1362 ec60404_2604_1_798

@[reducible] noncomputable def ec60404_2604_1_1646 :
    Nat :=
  Nat.mul (nat_lit 53) ec60404_2604_1_1606

@[reducible] noncomputable def ec60404_2604_1_1647 :
    Nat :=
  ec60404_2604_1_1410 ec60404_2604_1_691

@[reducible] noncomputable def ec60404_2604_1_1648 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 4309552204638424027433904861876360159592765092961168936072485478000) ec60404_2604_1_1616

@[reducible] noncomputable def ec60404_2604_1_1649 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 4258450795097256944104649072993650618507651562227854962445516900) ec60404_2604_1_1594

@[reducible] noncomputable def ec60404_2604_1_1650 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 170335432691452969216682038287435391536998760466866185969493624800) ec60404_2604_1_1605

@[reducible] noncomputable def ec60404_2604_1_1651 :
    Nat :=
  Nat.mul (nat_lit 43) ec60404_2604_1_1606

@[reducible] noncomputable def ec60404_2604_1_1652 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 991482710765284539763129073471345016576356070621185200) ec60404_2604_1_1614

@[reducible] noncomputable def ec60404_2604_1_1653 :
    Nat :=
  ec60404_2604_1_95 ec60404_2604_1_1608

@[reducible] noncomputable def ec60404_2604_1_1654 :
    Nat → Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.neg ec60404_2604_1_1652

@[reducible] noncomputable def ec60404_2604_1_1655 :
    Nat → Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.pos ec60404_2604_1_1652

@[reducible] noncomputable def ec60404_2604_1_1656 :
    Nat :=
  Nat.add ec60404_2604_1_1096 ec60404_2604_1_1146

@[reducible] noncomputable def ec60404_2604_1_1657 :
    Nat :=
  Nat.add ec60404_2604_1_1023 ec60404_2604_1_1216

@[reducible] noncomputable def ec60404_2604_1_1658 :
    Nat :=
  Nat.mul (nat_lit 65536) ec60404_2604_1_1635

@[reducible] noncomputable def ec60404_2604_1_1659 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 170335432691452969216682038287435391536998760466866185969493624800) ec60404_2604_1_1650

@[reducible] noncomputable def ec60404_2604_1_1660 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 4258450795097256944104649072993650618507651562227854962445516900) ec60404_2604_1_1649

@[reducible] noncomputable def ec60404_2604_1_1661 :
    Nat :=
  ec60404_2604_1_1332 ec60404_2604_1_902

@[reducible] noncomputable def ec60404_2604_1_1662 :
    Nat :=
  Nat.mul (nat_lit 65536) ec60404_2604_1_1647

@[reducible] noncomputable def ec60404_2604_1_1663 :
    Nat :=
  ec60404_2604_1_1267 ec60404_2604_1_983

@[reducible] noncomputable def ec60404_2604_1_1664 :
    Nat :=
  ec60404_2604_1_1191 ec60404_2604_1_1055

@[reducible] noncomputable def ec60404_2604_1_1666 :
    Nat :=
  Nat.mul (nat_lit 65536) ec60404_2604_1_1629

@[reducible] noncomputable def ec60404_2604_1_1667 :
    Nat :=
  ec60404_2604_1_1472 ec60404_2604_1_567

@[reducible] noncomputable def ec60404_2604_1_1668 :
    Nat :=
  ec60404_2604_1_1188 ec60404_2604_1_1055

@[reducible] noncomputable def ec60404_2604_1_1669 :
    Nat :=
  ec60404_2604_1_1654 (nat_lit 1)

@[reducible] noncomputable def ec60404_2604_1_1670 :
    Nat :=
  ec60404_2604_1_1414 ec60404_2604_1_759

@[reducible] noncomputable def ec60404_2604_1_1671 :
    Nat :=
  ec60404_2604_1_1360 ec60404_2604_1_851

@[reducible] noncomputable def ec60404_2604_1_1672 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 4309552204638424027433904861876360159592765092961168936072485478000) ec60404_2604_1_1648

@[reducible] noncomputable def ec60404_2604_1_1673 :
    Nat :=
  ec60404_2604_1_1655 (nat_lit 1)

@[reducible] noncomputable def ec60404_2604_1_1674 :
    Nat :=
  ec60404_2604_1_1410 ec60404_2604_1_759

@[reducible] noncomputable def ec60404_2604_1_1675 :
    Nat :=
  ec60404_2604_1_1330 ec60404_2604_1_902

@[reducible] noncomputable def ec60404_2604_1_1676 :
    Nat :=
  ec60404_2604_1_1362 ec60404_2604_1_851

@[reducible] noncomputable def ec60404_2604_1_1677 :
    Nat :=
  ec60404_2604_1_1264 ec60404_2604_1_983

@[reducible] noncomputable def ec60404_2604_1_1678 :
    Nat :=
  ec60404_2604_1_1459 ec60404_2604_1_567

@[reducible] noncomputable def ec60404_2604_1_1679 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 1039644974923418770719105112179635446033755314672648165785600) ec60404_2604_1_1636

@[reducible] noncomputable def ec60404_2604_1_1681 :
    Nat → Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.pos ec60404_2604_1_1679

@[reducible] noncomputable def ec60404_2604_1_1682 :
    Nat → Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.neg ec60404_2604_1_1679

@[reducible] noncomputable def ec60404_2604_1_1683 :
    Nat :=
  ec60404_2604_1_1267 ec60404_2604_1_1029

@[reducible] noncomputable def ec60404_2604_1_1684 :
    Nat :=
  ec60404_2604_1_1264 ec60404_2604_1_1029

@[reducible] noncomputable def ec60404_2604_1_1685 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 170335432691452969216682038287435391536998760466866185969493624800) ec60404_2604_1_1659

@[reducible] noncomputable def ec60404_2604_1_1686 :
    Nat :=
  ec60404_2604_1_1410 ec60404_2604_1_810

@[reducible] noncomputable def ec60404_2604_1_1687 :
    Nat :=
  Nat.mul (nat_lit 1048576) ec60404_2604_1_1673

@[reducible] noncomputable def ec60404_2604_1_1688 :
    OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 108) ec60404_2604_1_253 ec60404_2604_1_1551

@[reducible] noncomputable def ec60404_2604_1_1690 :
    OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 4194308) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 4194308) ec60404_2604_1_91) :=
  ec60404_2604_1_184 ec60404_2604_1_1398 ec60404_2604_1_629

@[reducible] noncomputable def ec60404_2604_1_1691 :
    OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env :=
  ec60404_2604_1_421 ec60404_2604_1_1549

@[reducible] noncomputable def ec60404_2604_1_1692 :
    Nat :=
  ec60404_2604_1_1362 ec60404_2604_1_896

@[reducible] noncomputable def ec60404_2604_1_1696 :
    Nat :=
  Nat.add ec60404_2604_1_1222 ec60404_2604_1_1066

@[reducible] noncomputable def ec60404_2604_1_1697 :
    Nat :=
  Nat.mul (nat_lit 70) ec60404_2604_1_1673

@[reducible] noncomputable def ec60404_2604_1_1698 :
    Nat :=
  ec60404_2604_1_1414 ec60404_2604_1_810

@[reducible] noncomputable def ec60404_2604_1_1700 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 4309552204638424027433904861876360159592765092961168936072485478000) ec60404_2604_1_1672

@[reducible] noncomputable def ec60404_2604_1_1704 :
    Nat :=
  ec60404_2604_1_1360 ec60404_2604_1_896

@[reducible] noncomputable def ec60404_2604_1_1705 :
    Nat :=
  ec60404_2604_1_1332 ec60404_2604_1_935

@[reducible] noncomputable def ec60404_2604_1_1707 :
    Nat :=
  ec60404_2604_1_1330 ec60404_2604_1_935

@[reducible] noncomputable def ec60404_2604_1_1709 :
    Nat :=
  ec60404_2604_1_1682 (nat_lit 1)

@[reducible] noncomputable def ec60404_2604_1_1711 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 4258450795097256944104649072993650618507651562227854962445516900) ec60404_2604_1_1660

@[reducible] noncomputable def ec60404_2604_1_1712 :
    OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 217055432) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 217055432) ec60404_2604_1_58) :=
  ec60404_2604_1_155 ec60404_2604_1_1398 ec60404_2604_1_593

@[reducible] noncomputable def ec60404_2604_1_1713 :
    Nat :=
  ec60404_2604_1_1472 ec60404_2604_1_774

@[reducible] noncomputable def ec60404_2604_1_1714 :
    Nat :=
  ec60404_2604_1_1654 ec60404_2604_1_22

@[reducible] noncomputable def ec60404_2604_1_1715 :
    OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 31040) ec60404_2604_1_245 ec60404_2604_1_1550

@[reducible] noncomputable def ec60404_2604_1_1716 :
    Nat :=
  Nat.add (nat_lit 0) ec60404_2604_1_1673

@[reducible] noncomputable def ec60404_2604_1_1718 :
    Nat :=
  Nat.mul (nat_lit 18446744073709551616) ec60404_2604_1_1669

@[reducible] noncomputable def ec60404_2604_1_1719 :
    OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env :=
  ec60404_2604_1_421 ec60404_2604_1_1548

@[reducible] noncomputable def ec60404_2604_1_1720 :
    Nat :=
  ec60404_2604_1_1188 ec60404_2604_1_1139

@[reducible] noncomputable def ec60404_2604_1_1721 :
    Nat :=
  Nat.mul (nat_lit 65536) ec60404_2604_1_1674

@[reducible] noncomputable def ec60404_2604_1_1722 :
    Nat :=
  ec60404_2604_1_1459 ec60404_2604_1_774

@[reducible] noncomputable def ec60404_2604_1_1725 :
    Nat :=
  Nat.mul (nat_lit 65536) ec60404_2604_1_1667

@[reducible] noncomputable def ec60404_2604_1_1727 :
    Nat :=
  ec60404_2604_1_1191 ec60404_2604_1_1139

@[reducible] noncomputable def ec60404_2604_1_1729 :
    Nat :=
  ec60404_2604_1_1655 ec60404_2604_1_22

@[reducible] noncomputable def ec60404_2604_1_1730 :
    Nat :=
  ec60404_2604_1_1681 (nat_lit 1)

@[reducible] noncomputable def ec60404_2604_1_1733 :
    Nat :=
  Nat.mul (Nat.succ (nat_lit 2883583)) ec60404_2604_1_1657

@[reducible] noncomputable def ec60404_2604_1_1745 :
    Nat :=
  ec60404_2604_1_1459 ec60404_2604_1_848

@[reducible] noncomputable def ec60404_2604_1_1746 :
    Nat :=
  ec60404_2604_1_1264 ec60404_2604_1_1058

@[reducible] noncomputable def ec60404_2604_1_1747 :
    Nat :=
  ec60404_2604_1_1414 ec60404_2604_1_906

@[reducible] noncomputable def ec60404_2604_1_1748 :
    Nat :=
  ec60404_2604_1_1682 ec60404_2604_1_107

@[reducible] noncomputable def ec60404_2604_1_1749 :
    Nat :=
  ec60404_2604_1_1654 ec60404_2604_1_150

@[reducible] noncomputable def ec60404_2604_1_1750 :
    Nat :=
  ec60404_2604_1_1681 ec60404_2604_1_107

@[reducible] noncomputable def ec60404_2604_1_1751 :
    Nat :=
  Nat.mul (nat_lit 1048576) ec60404_2604_1_1686

@[reducible] noncomputable def ec60404_2604_1_1752 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 4309552204638424027433904861876360159592765092961168936072485478000) ec60404_2604_1_1700

@[reducible] noncomputable def ec60404_2604_1_1753 :
    Nat :=
  Nat.add ec60404_2604_1_1153 ec60404_2604_1_1189

@[reducible] noncomputable def ec60404_2604_1_1754 :
    Nat :=
  Nat.add (nat_lit 0) ec60404_2604_1_1730

@[reducible] noncomputable def ec60404_2604_1_1755 :
    Nat :=
  ec60404_2604_1_1360 ec60404_2604_1_936

@[reducible] noncomputable def ec60404_2604_1_1756 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 4258450795097256944104649072993650618507651562227854962445516900) ec60404_2604_1_1711

@[reducible] noncomputable def ec60404_2604_1_1757 :
    Nat :=
  Nat.mul (nat_lit 18446744073709551616) ec60404_2604_1_1709

@[reducible] noncomputable def ec60404_2604_1_1758 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 170335432691452969216682038287435391536998760466866185969493624800) ec60404_2604_1_1685

@[reducible] noncomputable def ec60404_2604_1_1759 :
    Nat :=
  ec60404_2604_1_1655 ec60404_2604_1_150

@[reducible] noncomputable def ec60404_2604_1_1760 :
    Nat :=
  ec60404_2604_1_1332 ec60404_2604_1_980

@[reducible] noncomputable def ec60404_2604_1_1761 :
    Nat :=
  Nat.mul (nat_lit 1048576) ec60404_2604_1_1730

@[reducible] noncomputable def ec60404_2604_1_1762 :
    Nat :=
  Nat.mul (nat_lit 70) ec60404_2604_1_1730

@[reducible] noncomputable def ec60404_2604_1_1763 :
    Nat :=
  ec60404_2604_1_1362 ec60404_2604_1_936

@[reducible] noncomputable def ec60404_2604_1_1764 :
    Nat :=
  ec60404_2604_1_1472 ec60404_2604_1_848

@[reducible] noncomputable def ec60404_2604_1_1765 :
    Nat :=
  Nat.add ec60404_2604_1_1226 ec60404_2604_1_1121

@[reducible] noncomputable def ec60404_2604_1_1766 :
    Nat :=
  ec60404_2604_1_1267 ec60404_2604_1_1058

@[reducible] noncomputable def ec60404_2604_1_1767 :
    Nat :=
  ec60404_2604_1_1410 ec60404_2604_1_906

@[reducible] noncomputable def ec60404_2604_1_1768 :
    Nat :=
  ec60404_2604_1_1330 ec60404_2604_1_980

@[reducible] noncomputable def ec60404_2604_1_1769 :
    Nat → Nat :=
  Nat.add ec60404_2604_1_1749

@[reducible] noncomputable def ec60404_2604_1_1770 :
    Nat :=
  Nat.mul (Nat.succ (nat_lit 247870677691321134712351343932861248906347575377919929)) ec60404_2604_1_1716

@[reducible] noncomputable def ec60404_2604_1_1771 :
    Nat → Nat :=
  Nat.add ec60404_2604_1_1748

@[reducible] noncomputable def ec60404_2604_1_1772 :
    Nat :=
  Nat.mul (nat_lit 43) ec60404_2604_1_1755

@[reducible] noncomputable def ec60404_2604_1_1773 :
    Nat :=
  Nat.add ec60404_2604_1_1312 ec60404_2604_1_1017

@[reducible] noncomputable def ec60404_2604_1_1774 :
    Nat :=
  Nat.mul (nat_lit 43) ec60404_2604_1_1767

@[reducible] noncomputable def ec60404_2604_1_1775 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 4309552204638424027433904861876360159592765092961168936072485478000) ec60404_2604_1_1752

@[reducible] noncomputable def ec60404_2604_1_1776 :
    Nat :=
  ec60404_2604_1_1360 ec60404_2604_1_981

@[reducible] noncomputable def ec60404_2604_1_1777 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 4258450795097256944104649072993650618507651562227854962445516900) ec60404_2604_1_1756

@[reducible] noncomputable def ec60404_2604_1_1778 :
    Nat :=
  ec60404_2604_1_1655 ec60404_2604_1_312

@[reducible] noncomputable def ec60404_2604_1_1779 :
    Nat :=
  ec60404_2604_1_1267 ec60404_2604_1_1141

@[reducible] noncomputable def ec60404_2604_1_1780 :
    Nat :=
  ec60404_2604_1_1654 ec60404_2604_1_312

@[reducible] noncomputable def ec60404_2604_1_1781 :
    Nat :=
  Nat.mul (nat_lit 53) ec60404_2604_1_1767

@[reducible] noncomputable def ec60404_2604_1_1782 :
    Nat :=
  ec60404_2604_1_1362 ec60404_2604_1_981

@[reducible] noncomputable def ec60404_2604_1_1783 :
    Nat :=
  ec60404_2604_1_1330 ec60404_2604_1_1039

@[reducible] noncomputable def ec60404_2604_1_1784 :
    Nat :=
  ec60404_2604_1_1332 ec60404_2604_1_1039

@[reducible] noncomputable def ec60404_2604_1_1785 :
    Nat :=
  ec60404_2604_1_1681 ec60404_2604_1_157

@[reducible] noncomputable def ec60404_2604_1_1786 :
    Nat :=
  ec60404_2604_1_1264 ec60404_2604_1_1141

@[reducible] noncomputable def ec60404_2604_1_1787 :
    Nat :=
  Nat.add (nat_lit 0) ec60404_2604_1_1750

@[reducible] noncomputable def ec60404_2604_1_1788 :
    Nat :=
  ec60404_2604_1_1472 ec60404_2604_1_895

@[reducible] noncomputable def ec60404_2604_1_1789 :
    Nat :=
  ec60404_2604_1_1682 ec60404_2604_1_157

@[reducible] noncomputable def ec60404_2604_1_1790 :
    Nat :=
  ec60404_2604_1_1459 ec60404_2604_1_895

@[reducible] noncomputable def ec60404_2604_1_1791 :
    Nat :=
  ec60404_2604_1_803 ec60404_2604_1_1530

@[reducible] noncomputable def ec60404_2604_1_1792 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 170335432691452969216682038287435391536998760466866185969493624800) ec60404_2604_1_1758

@[reducible] noncomputable def ec60404_2604_1_1793 :
    Nat :=
  ec60404_2604_1_1410 ec60404_2604_1_930

@[reducible] noncomputable def ec60404_2604_1_1794 :
    Nat :=
  ec60404_2604_1_1414 ec60404_2604_1_930

@[reducible] noncomputable def ec60404_2604_1_1795 :
    Nat :=
  Nat.add (nat_lit 0) ec60404_2604_1_1759

@[reducible] noncomputable def ec60404_2604_1_1796 :
    Nat :=
  Nat.mul (nat_lit 44) ec60404_2604_1_1763

@[reducible] noncomputable def ec60404_2604_1_1797 :
    Nat :=
  Nat.mul (Nat.succ (nat_lit 259911243730854692440249093024580563601988024734405760122879)) ec60404_2604_1_1754

@[reducible] noncomputable def ec60404_2604_1_1798 :
    Real → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 1039644974923418770719105112179635446033755314672648165785600) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 1039644974923418770719105112179635446033755314672648165785600) ec60404_2604_1_306) :=
  fun (a0 : Real) ↦ @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 1039644974923418770719105112179635446033755314672648165785600) ec60404_2604_1_306 a0 ec60404_2604_1_1628

@[reducible] noncomputable def ec60404_2604_1_1799 :
    Nat :=
  ec60404_2604_1_1681 ec60404_2604_1_306

@[reducible] noncomputable def ec60404_2604_1_1800 :
    Nat :=
  Nat.mul (nat_lit 65536) ec60404_2604_1_1782

@[reducible] noncomputable def ec60404_2604_1_1801 :
    Nat :=
  ec60404_2604_1_1330 ec60404_2604_1_1072

@[reducible] noncomputable def ec60404_2604_1_1802 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 4309552204638424027433904861876360159592765092961168936072485478000) ec60404_2604_1_1775

@[reducible] noncomputable def ec60404_2604_1_1803 :
    Nat :=
  ec60404_2604_1_1410 ec60404_2604_1_969

@[reducible] noncomputable def ec60404_2604_1_1804 :
    Nat :=
  Nat.mul (nat_lit 53) ec60404_2604_1_1788

@[reducible] noncomputable def ec60404_2604_1_1805 :
    Nat :=
  ec60404_2604_1_1362 ec60404_2604_1_1026

@[reducible] noncomputable def ec60404_2604_1_1806 :
    Nat :=
  ec60404_2604_1_1360 ec60404_2604_1_1026

@[reducible] noncomputable def ec60404_2604_1_1807 :
    Nat :=
  Nat.add ec60404_2604_1_1242 ec60404_2604_1_1173

@[reducible] noncomputable def ec60404_2604_1_1808 :
    Nat :=
  ec60404_2604_1_1267 ec60404_2604_1_1183

@[reducible] noncomputable def ec60404_2604_1_1809 :
    Nat :=
  ec60404_2604_1_1654 ec60404_2604_1_425

@[reducible] noncomputable def ec60404_2604_1_1810 :
    Nat :=
  Nat.mul (nat_lit 100) ec60404_2604_1_1780

@[reducible] noncomputable def ec60404_2604_1_1811 :
    Nat :=
  Nat.mul (nat_lit 3) ec60404_2604_1_1778

@[reducible] noncomputable def ec60404_2604_1_1812 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 4258450795097256944104649072993650618507651562227854962445516900) ec60404_2604_1_1777

@[reducible] noncomputable def ec60404_2604_1_1813 :
    Nat :=
  Nat.add ec60404_2604_1_822 ec60404_2604_1_1513

@[reducible] noncomputable def ec60404_2604_1_1814 :
    Nat :=
  ec60404_2604_1_1332 ec60404_2604_1_1072

@[reducible] noncomputable def ec60404_2604_1_1815 :
    Nat :=
  Nat.mul (nat_lit 1) ec60404_2604_1_1785

@[reducible] noncomputable def ec60404_2604_1_1816 :
    Nat :=
  ec60404_2604_1_1414 ec60404_2604_1_969

@[reducible] noncomputable def ec60404_2604_1_1817 :
    Nat :=
  Nat.mul (nat_lit 100) ec60404_2604_1_1789

@[reducible] noncomputable def ec60404_2604_1_1818 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 170335432691452969216682038287435391536998760466866185969493624800) ec60404_2604_1_1792

@[reducible] noncomputable def ec60404_2604_1_1819 :
    Nat :=
  ec60404_2604_1_1682 ec60404_2604_1_306

@[reducible] noncomputable def ec60404_2604_1_1820 :
    Nat :=
  Nat.mul (nat_lit 65536) ec60404_2604_1_1793

@[reducible] noncomputable def ec60404_2604_1_1821 :
    Nat :=
  ec60404_2604_1_1264 ec60404_2604_1_1183

@[reducible] noncomputable def ec60404_2604_1_1822 :
    Nat :=
  ec60404_2604_1_1472 ec60404_2604_1_953

@[reducible] noncomputable def ec60404_2604_1_1823 :
    Nat :=
  Nat.mul (nat_lit 1) ec60404_2604_1_1778

@[reducible] noncomputable def ec60404_2604_1_1824 :
    Nat :=
  ec60404_2604_1_1655 ec60404_2604_1_425

@[reducible] noncomputable def ec60404_2604_1_1825 :
    Nat :=
  Nat.mul (nat_lit 3) ec60404_2604_1_1785

@[reducible] noncomputable def ec60404_2604_1_1826 :
    Nat :=
  ec60404_2604_1_1459 ec60404_2604_1_953

@[reducible] noncomputable def ec60404_2604_1_1827 :
    Nat :=
  Nat.mul (nat_lit 65536) ec60404_2604_1_1783

@[reducible] noncomputable def ec60404_2604_1_1830 :
    Nat :=
  Nat.mul (Nat.succ (nat_lit 4056481920730333184069524809318399)) ec60404_2604_1_1787

@[reducible] noncomputable def ec60404_2604_1_1831 :
    Nat :=
  Nat.mul (Nat.succ (nat_lit 3868562622766813359059763224)) ec60404_2604_1_1795

@[reducible] noncomputable def ec60404_2604_1_1833 :
    OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env :=
  ec60404_2604_1_254 ec60404_2604_1_1690

@[reducible] noncomputable def ec60404_2604_1_1834 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 4258450795097256944104649072993650618507651562227854962445516900) ec60404_2604_1_1812

@[reducible] noncomputable def ec60404_2604_1_1835 :
    Nat :=
  Nat.add ec60404_2604_1_1259 ec60404_2604_1_1214

@[reducible] noncomputable def ec60404_2604_1_1836 :
    Nat :=
  Nat.add ec60404_2604_1_1174 ec60404_2604_1_1285

@[reducible] noncomputable def ec60404_2604_1_1837 :
    Nat :=
  ec60404_2604_1_1362 ec60404_2604_1_1077

@[reducible] noncomputable def ec60404_2604_1_1838 :
    Nat :=
  ec60404_2604_1_1459 ec60404_2604_1_993

@[reducible] noncomputable def ec60404_2604_1_1839 :
    Nat :=
  ec60404_2604_1_1267 ec60404_2604_1_1213

@[reducible] noncomputable def ec60404_2604_1_1840 :
    Nat :=
  ec60404_2604_1_1264 ec60404_2604_1_1213

@[reducible] noncomputable def ec60404_2604_1_1841 :
    Nat :=
  Nat.add ec60404_2604_1_1178 ec60404_2604_1_1293

@[reducible] noncomputable def ec60404_2604_1_1842 :
    Nat :=
  ec60404_2604_1_1681 ec60404_2604_1_457

@[reducible] noncomputable def ec60404_2604_1_1843 :
    Nat :=
  ec60404_2604_1_1472 ec60404_2604_1_993

@[reducible] noncomputable def ec60404_2604_1_1844 :
    Nat :=
  Nat.mul (nat_lit 65536) ec60404_2604_1_1801

@[reducible] noncomputable def ec60404_2604_1_1845 :
    Nat :=
  Nat.add ec60404_2604_1_1306 ec60404_2604_1_1105

@[reducible] noncomputable def ec60404_2604_1_1846 :
    Nat :=
  ec60404_2604_1_1414 ec60404_2604_1_1015

@[reducible] noncomputable def ec60404_2604_1_1847 :
    Nat :=
  Nat.add ec60404_2604_1_1221 ec60404_2604_1_1256

@[reducible] noncomputable def ec60404_2604_1_1848 :
    Nat :=
  ec60404_2604_1_1655 ec60404_2604_1_594

@[reducible] noncomputable def ec60404_2604_1_1849 :
    Nat :=
  ec60404_2604_1_1332 ec60404_2604_1_1130

@[reducible] noncomputable def ec60404_2604_1_1850 :
    Nat :=
  ec60404_2604_1_1360 ec60404_2604_1_1077

@[reducible] noncomputable def ec60404_2604_1_1851 :
    Nat :=
  ec60404_2604_1_1330 ec60404_2604_1_1130

@[reducible] noncomputable def ec60404_2604_1_1852 :
    Nat :=
  ec60404_2604_1_1410 ec60404_2604_1_1015

@[reducible] noncomputable def ec60404_2604_1_1853 :
    Nat :=
  Nat.mul (nat_lit 1048576) ec60404_2604_1_1822

@[reducible] noncomputable def ec60404_2604_1_1854 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 170335432691452969216682038287435391536998760466866185969493624800) ec60404_2604_1_1818

@[reducible] noncomputable def ec60404_2604_1_1855 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 4309552204638424027433904861876360159592765092961168936072485478000) ec60404_2604_1_1802

@[reducible] noncomputable def ec60404_2604_1_1857 :
    Nat :=
  ec60404_2604_1_1655 ec60404_2604_1_783

@[reducible] noncomputable def ec60404_2604_1_1858 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 4258450795097256944104649072993650618507651562227854962445516900) ec60404_2604_1_1834

@[reducible] noncomputable def ec60404_2604_1_1859 :
    Nat :=
  Nat.add ec60404_2604_1_1352 ec60404_2604_1_1117

@[reducible] noncomputable def ec60404_2604_1_1860 :
    Nat :=
  ec60404_2604_1_1414 ec60404_2604_1_1069

@[reducible] noncomputable def ec60404_2604_1_1861 :
    Nat :=
  ec60404_2604_1_1360 ec60404_2604_1_1133

@[reducible] noncomputable def ec60404_2604_1_1862 :
    Nat :=
  Nat.add ec60404_2604_1_1268 ec60404_2604_1_1214

@[reducible] noncomputable def ec60404_2604_1_1863 :
    Nat :=
  ec60404_2604_1_1410 ec60404_2604_1_1069

@[reducible] noncomputable def ec60404_2604_1_1864 :
    Nat :=
  ec60404_2604_1_1332 ec60404_2604_1_1180

@[reducible] noncomputable def ec60404_2604_1_1865 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 170335432691452969216682038287435391536998760466866185969493624800) ec60404_2604_1_1854

@[reducible] noncomputable def ec60404_2604_1_1866 :
    Nat :=
  ec60404_2604_1_1472 ec60404_2604_1_1035

@[reducible] noncomputable def ec60404_2604_1_1867 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 4309552204638424027433904861876360159592765092961168936072485478000) ec60404_2604_1_1855

@[reducible] noncomputable def ec60404_2604_1_1868 :
    Nat :=
  ec60404_2604_1_1681 ec60404_2604_1_541

@[reducible] noncomputable def ec60404_2604_1_1869 :
    Nat :=
  ec60404_2604_1_1362 ec60404_2604_1_1133

@[reducible] noncomputable def ec60404_2604_1_1870 :
    Nat :=
  ec60404_2604_1_1459 ec60404_2604_1_1035

@[reducible] noncomputable def ec60404_2604_1_1871 :
    Nat :=
  ec60404_2604_1_1330 ec60404_2604_1_1180

@[reducible] noncomputable def ec60404_2604_1_1872 :
    Nat :=
  ec60404_2604_1_1654 ec60404_2604_1_783

@[reducible] noncomputable def ec60404_2604_1_1873 :
    Nat :=
  ec60404_2604_1_1682 ec60404_2604_1_541

@[reducible] noncomputable def ec60404_2604_1_1874 :
    Nat :=
  Nat.mul (nat_lit 65536) ec60404_2604_1_1843

@[reducible] noncomputable def ec60404_2604_1_1876 :
    OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 1287651728) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 1287651728) ec60404_2604_1_125) :=
  ec60404_2604_1_275 ec60404_2604_1_1398 ec60404_2604_1_963

@[reducible] noncomputable def ec60404_2604_1_1877 :
    Nat :=
  ec60404_2604_1_1655 ec60404_2604_1_864

@[reducible] noncomputable def ec60404_2604_1_1878 :
    Nat :=
  ec60404_2604_1_1362 ec60404_2604_1_1166

@[reducible] noncomputable def ec60404_2604_1_1879 :
    Nat :=
  ec60404_2604_1_1414 ec60404_2604_1_1111

@[reducible] noncomputable def ec60404_2604_1_1880 :
    Nat :=
  ec60404_2604_1_1330 ec60404_2604_1_1235

@[reducible] noncomputable def ec60404_2604_1_1881 :
    Nat :=
  ec60404_2604_1_1459 ec60404_2604_1_1065

@[reducible] noncomputable def ec60404_2604_1_1882 :
    Nat :=
  Nat.add ec60404_2604_1_1145 ec60404_2604_1_1399

@[reducible] noncomputable def ec60404_2604_1_1883 :
    Nat :=
  ec60404_2604_1_1360 ec60404_2604_1_1166

@[reducible] noncomputable def ec60404_2604_1_1884 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 4309552204638424027433904861876360159592765092961168936072485478000) ec60404_2604_1_1867

@[reducible] noncomputable def ec60404_2604_1_1885 :
    Nat :=
  Nat.add ec60404_2604_1_1104 ec60404_2604_1_1390

@[reducible] noncomputable def ec60404_2604_1_1886 :
    Nat :=
  ec60404_2604_1_1332 ec60404_2604_1_1235

@[reducible] noncomputable def ec60404_2604_1_1887 :
    Nat :=
  ec60404_2604_1_1472 ec60404_2604_1_1065

@[reducible] noncomputable def ec60404_2604_1_1888 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 4258450795097256944104649072993650618507651562227854962445516900) ec60404_2604_1_1858

@[reducible] noncomputable def ec60404_2604_1_1889 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 170335432691452969216682038287435391536998760466866185969493624800) ec60404_2604_1_1865

@[reducible] noncomputable def ec60404_2604_1_1890 :
    Nat :=
  ec60404_2604_1_1682 ec60404_2604_1_732

@[reducible] noncomputable def ec60404_2604_1_1891 :
    Nat :=
  Nat.add ec60404_2604_1_985 ec60404_2604_1_1546

@[reducible] noncomputable def ec60404_2604_1_1892 :
    Nat :=
  ec60404_2604_1_1654 ec60404_2604_1_864

@[reducible] noncomputable def ec60404_2604_1_1893 :
    Nat :=
  ec60404_2604_1_1681 ec60404_2604_1_732

@[reducible] noncomputable def ec60404_2604_1_1894 :
    Nat :=
  ec60404_2604_1_1410 ec60404_2604_1_1111

@[reducible] noncomputable def ec60404_2604_1_1895 :
    Nat :=
  ec60404_2604_1_106 ec60404_2604_1_1859

@[reducible] noncomputable def ec60404_2604_1_1897 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 170335432691452969216682038287435391536998760466866185969493624800) ec60404_2604_1_1889

@[reducible] noncomputable def ec60404_2604_1_1898 :
    Nat :=
  Nat.mul (nat_lit 65536) ec60404_2604_1_1894

@[reducible] noncomputable def ec60404_2604_1_1899 :
    Nat :=
  ec60404_2604_1_1654 ec60404_2604_1_908

@[reducible] noncomputable def ec60404_2604_1_1900 :
    Nat :=
  ec60404_2604_1_1332 ec60404_2604_1_1260

@[reducible] noncomputable def ec60404_2604_1_1901 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 4309552204638424027433904861876360159592765092961168936072485478000) ec60404_2604_1_1884

@[reducible] noncomputable def ec60404_2604_1_1902 :
    Nat :=
  ec60404_2604_1_1360 ec60404_2604_1_1234

@[reducible] noncomputable def ec60404_2604_1_1903 :
    Nat :=
  Nat.mul (nat_lit 53) ec60404_2604_1_1892

@[reducible] noncomputable def ec60404_2604_1_1904 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 4258450795097256944104649072993650618507651562227854962445516900) ec60404_2604_1_1888

@[reducible] noncomputable def ec60404_2604_1_1905 :
    Nat :=
  ec60404_2604_1_1682 ec60404_2604_1_811

@[reducible] noncomputable def ec60404_2604_1_1906 :
    Nat :=
  ec60404_2604_1_1330 ec60404_2604_1_1260

@[reducible] noncomputable def ec60404_2604_1_1907 :
    Nat :=
  ec60404_2604_1_1655 ec60404_2604_1_908

@[reducible] noncomputable def ec60404_2604_1_1908 :
    Nat :=
  Nat.mul (nat_lit 53) ec60404_2604_1_1890

@[reducible] noncomputable def ec60404_2604_1_1909 :
    Nat :=
  Nat.mul (nat_lit 65536) ec60404_2604_1_1880

@[reducible] noncomputable def ec60404_2604_1_1910 :
    Nat :=
  ec60404_2604_1_1410 ec60404_2604_1_1172

@[reducible] noncomputable def ec60404_2604_1_1911 :
    Nat :=
  ec60404_2604_1_1681 ec60404_2604_1_811

@[reducible] noncomputable def ec60404_2604_1_1912 :
    Nat :=
  ec60404_2604_1_1472 ec60404_2604_1_1114

@[reducible] noncomputable def ec60404_2604_1_1913 :
    Nat :=
  ec60404_2604_1_1414 ec60404_2604_1_1172

@[reducible] noncomputable def ec60404_2604_1_1914 :
    Nat :=
  ec60404_2604_1_1362 ec60404_2604_1_1234

@[reducible] noncomputable def ec60404_2604_1_1915 :
    Nat :=
  ec60404_2604_1_1459 ec60404_2604_1_1114

@[reducible] noncomputable def ec60404_2604_1_1916 :
    Nat → Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.neg ec60404_2604_1_1901

@[reducible] noncomputable def ec60404_2604_1_1917 :
    Nat :=
  ec60404_2604_1_95 ec60404_2604_1_1891

@[reducible] noncomputable def ec60404_2604_1_1919 :
    Nat :=
  Nat.mul (Nat.succ (nat_lit 140902399)) ec60404_2604_1_1882

@[reducible] noncomputable def ec60404_2604_1_1920 :
    Nat → Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.pos ec60404_2604_1_1901

@[reducible] noncomputable def ec60404_2604_1_1921 :
    Nat :=
  ec60404_2604_1_0 ec60404_2604_1_1885

@[reducible] noncomputable def ec60404_2604_1_1922 :
    Nat :=
  ec60404_2604_1_1414 ec60404_2604_1_1229

@[reducible] noncomputable def ec60404_2604_1_1923 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 170335432691452969216682038287435391536998760466866185969493624800) ec60404_2604_1_1897

@[reducible] noncomputable def ec60404_2604_1_1924 :
    Nat :=
  ec60404_2604_1_1916 (nat_lit 1)

@[reducible] noncomputable def ec60404_2604_1_1925 :
    Nat :=
  Nat.mul (nat_lit 65536) ec60404_2604_1_1910

@[reducible] noncomputable def ec60404_2604_1_1926 :
    Nat :=
  ec60404_2604_1_1332 ec60404_2604_1_1282

@[reducible] noncomputable def ec60404_2604_1_1927 :
    Nat :=
  ec60404_2604_1_1410 ec60404_2604_1_1229

@[reducible] noncomputable def ec60404_2604_1_1928 :
    Nat :=
  ec60404_2604_1_1330 ec60404_2604_1_1282

@[reducible] noncomputable def ec60404_2604_1_1929 :
    Nat :=
  ec60404_2604_1_1920 (nat_lit 1)

@[reducible] noncomputable def ec60404_2604_1_1930 :
    Nat :=
  Nat.mul (nat_lit 1048576) ec60404_2604_1_1906

@[reducible] noncomputable def ec60404_2604_1_1931 :
    Nat :=
  Nat.mul (nat_lit 65536) ec60404_2604_1_1899

@[reducible] noncomputable def ec60404_2604_1_1932 :
    Nat :=
  ec60404_2604_1_1472 ec60404_2604_1_1177

@[reducible] noncomputable def ec60404_2604_1_1933 :
    Nat :=
  ec60404_2604_1_1459 ec60404_2604_1_1177

@[reducible] noncomputable def ec60404_2604_1_1934 :
    Nat :=
  ec60404_2604_1_1655 ec60404_2604_1_926

@[reducible] noncomputable def ec60404_2604_1_1935 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 4258450795097256944104649072993650618507651562227854962445516900) ec60404_2604_1_1904

@[reducible] noncomputable def ec60404_2604_1_1936 :
    Nat :=
  ec60404_2604_1_1681 ec60404_2604_1_888

@[reducible] noncomputable def ec60404_2604_1_1937 :
    Nat :=
  Nat.add ec60404_2604_1_1316 ec60404_2604_1_1292

@[reducible] noncomputable def ec60404_2604_1_1938 :
    Nat :=
  ec60404_2604_1_1362 ec60404_2604_1_1262

@[reducible] noncomputable def ec60404_2604_1_1939 :
    Nat :=
  ec60404_2604_1_1682 ec60404_2604_1_888

@[reducible] noncomputable def ec60404_2604_1_1940 :
    Nat :=
  Nat.mul (nat_lit 65536) ec60404_2604_1_1912

@[reducible] noncomputable def ec60404_2604_1_1941 :
    Nat :=
  ec60404_2604_1_1360 ec60404_2604_1_1262

@[reducible] noncomputable def ec60404_2604_1_1942 :
    Nat :=
  Nat.add ec60404_2604_1_1211 ec60404_2604_1_1393

@[reducible] noncomputable def ec60404_2604_1_1943 :
    Nat :=
  Nat.mul (nat_lit 65536) ec60404_2604_1_1905

@[reducible] noncomputable def ec60404_2604_1_1944 :
    Nat :=
  ec60404_2604_1_1654 ec60404_2604_1_926

@[reducible] noncomputable def ec60404_2604_1_1945 :
    Nat → Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.pos ec60404_2604_1_1935

@[reducible] noncomputable def ec60404_2604_1_1946 :
    Nat → Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.neg ec60404_2604_1_1935

@[reducible] noncomputable def ec60404_2604_1_1947 :
    Nat :=
  ec60404_2604_1_1916 ec60404_2604_1_90

@[reducible] noncomputable def ec60404_2604_1_1948 :
    Nat :=
  Nat.mul (nat_lit 18446744073709551616) ec60404_2604_1_1924

@[reducible] noncomputable def ec60404_2604_1_1949 :
    Nat :=
  ec60404_2604_1_1410 ec60404_2604_1_1250

@[reducible] noncomputable def ec60404_2604_1_1950 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 170335432691452969216682038287435391536998760466866185969493624800) ec60404_2604_1_1923

@[reducible] noncomputable def ec60404_2604_1_1951 :
    Nat :=
  ec60404_2604_1_1945 (nat_lit 1)

@[reducible] noncomputable def ec60404_2604_1_1952 :
    Nat :=
  ec60404_2604_1_1920 ec60404_2604_1_90

@[reducible] noncomputable def ec60404_2604_1_1953 :
    Nat :=
  ec60404_2604_1_1472 ec60404_2604_1_1218

@[reducible] noncomputable def ec60404_2604_1_1954 :
    Nat :=
  ec60404_2604_1_1459 ec60404_2604_1_1218

@[reducible] noncomputable def ec60404_2604_1_1955 :
    Nat :=
  ec60404_2604_1_1946 (nat_lit 1)

@[reducible] noncomputable def ec60404_2604_1_1956 :
    Nat :=
  Nat.mul (nat_lit 1048576) ec60404_2604_1_1929

@[reducible] noncomputable def ec60404_2604_1_1957 :
    Nat :=
  ec60404_2604_1_1360 ec60404_2604_1_1269

@[reducible] noncomputable def ec60404_2604_1_1958 :
    Nat :=
  Nat.mul (nat_lit 70) ec60404_2604_1_1929

@[reducible] noncomputable def ec60404_2604_1_1959 :
    Nat :=
  ec60404_2604_1_1682 ec60404_2604_1_949

@[reducible] noncomputable def ec60404_2604_1_1960 :
    Nat :=
  Nat.mul (nat_lit 65536) ec60404_2604_1_1932

@[reducible] noncomputable def ec60404_2604_1_1962 :
    Nat :=
  ec60404_2604_1_1362 ec60404_2604_1_1269

@[reducible] noncomputable def ec60404_2604_1_1963 :
    Nat :=
  ec60404_2604_1_1655 ec60404_2604_1_971

@[reducible] noncomputable def ec60404_2604_1_1964 :
    Nat :=
  Nat.add (nat_lit 0) ec60404_2604_1_1929

@[reducible] noncomputable def ec60404_2604_1_1965 :
    Nat :=
  ec60404_2604_1_1681 ec60404_2604_1_949

@[reducible] noncomputable def ec60404_2604_1_1966 :
    Nat :=
  ec60404_2604_1_1654 ec60404_2604_1_971

@[reducible] noncomputable def ec60404_2604_1_1967 :
    Nat :=
  Nat.add ec60404_2604_1_1099 ec60404_2604_1_1557

@[reducible] noncomputable def ec60404_2604_1_1969 :
    Nat :=
  Nat.add ec60404_2604_1_1033 ec60404_2604_1_1639

@[reducible] noncomputable def ec60404_2604_1_1970 :
    Nat :=
  Nat.add ec60404_2604_1_1355 ec60404_2604_1_1303

@[reducible] noncomputable def ec60404_2604_1_1971 :
    Nat :=
  ec60404_2604_1_1682 ec60404_2604_1_973

@[reducible] noncomputable def ec60404_2604_1_1972 :
    Nat :=
  ec60404_2604_1_1655 ec60404_2604_1_999

@[reducible] noncomputable def ec60404_2604_1_1973 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 170335432691452969216682038287435391536998760466866185969493624800) ec60404_2604_1_1950

@[reducible] noncomputable def ec60404_2604_1_1974 :
    Nat :=
  ec60404_2604_1_1681 ec60404_2604_1_973

@[reducible] noncomputable def ec60404_2604_1_1975 :
    Nat :=
  Nat.add (nat_lit 0) ec60404_2604_1_1952

@[reducible] noncomputable def ec60404_2604_1_1976 :
    Nat :=
  Nat.mul (nat_lit 1048576) ec60404_2604_1_1951

@[reducible] noncomputable def ec60404_2604_1_1977 :
    Nat :=
  Nat.mul (nat_lit 70) ec60404_2604_1_1951

@[reducible] noncomputable def ec60404_2604_1_1978 :
    Nat :=
  ec60404_2604_1_1414 ec60404_2604_1_1295

@[reducible] noncomputable def ec60404_2604_1_1979 :
    Nat :=
  ec60404_2604_1_1945 ec60404_2604_1_51

@[reducible] noncomputable def ec60404_2604_1_1980 :
    Nat :=
  Nat.add ec60404_2604_1_1253 ec60404_2604_1_1445

@[reducible] noncomputable def ec60404_2604_1_1981 :
    Nat :=
  Nat.mul (nat_lit 18446744073709551616) ec60404_2604_1_1955

@[reducible] noncomputable def ec60404_2604_1_1983 :
    Nat :=
  ec60404_2604_1_1360 ec60404_2604_1_1324

@[reducible] noncomputable def ec60404_2604_1_1984 :
    Nat :=
  ec60404_2604_1_1946 ec60404_2604_1_51

@[reducible] noncomputable def ec60404_2604_1_1986 :
    OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env :=
  ec60404_2604_1_475 ec60404_2604_1_1876

@[reducible] noncomputable def ec60404_2604_1_1987 :
    Nat :=
  ec60404_2604_1_1362 ec60404_2604_1_1324

@[reducible] noncomputable def ec60404_2604_1_1988 :
    Nat :=
  ec60404_2604_1_1410 ec60404_2604_1_1295

@[reducible] noncomputable def ec60404_2604_1_1989 :
    Nat :=
  ec60404_2604_1_1472 ec60404_2604_1_1261

@[reducible] noncomputable def ec60404_2604_1_1991 :
    Nat :=
  Nat.add (nat_lit 0) ec60404_2604_1_1951

@[reducible] noncomputable def ec60404_2604_1_1992 :
    Nat :=
  ec60404_2604_1_1459 ec60404_2604_1_1261

@[reducible] noncomputable def ec60404_2604_1_1993 :
    Nat :=
  ec60404_2604_1_1654 ec60404_2604_1_999

@[reducible] noncomputable def ec60404_2604_1_1994 :
    Nat :=
  ec60404_2604_1_1920 ec60404_2604_1_149

@[reducible] noncomputable def ec60404_2604_1_1995 :
    Nat :=
  ec60404_2604_1_1916 ec60404_2604_1_149

@[reducible] noncomputable def ec60404_2604_1_1998 :
    Nat :=
  Nat.mul (Nat.succ (nat_lit 1077388051159606005865584413117851882148205699881387403453991485369)) ec60404_2604_1_1964

@[reducible] noncomputable def ec60404_2604_1_2000 :
    Nat :=
  ec60404_2604_1_1472 ec60404_2604_1_1277

@[reducible] noncomputable def ec60404_2604_1_2001 :
    Nat :=
  ec60404_2604_1_1946 ec60404_2604_1_183

@[reducible] noncomputable def ec60404_2604_1_2002 :
    Nat :=
  ec60404_2604_1_1681 ec60404_2604_1_1006

@[reducible] noncomputable def ec60404_2604_1_2003 :
    Nat :=
  ec60404_2604_1_1945 ec60404_2604_1_183

@[reducible] noncomputable def ec60404_2604_1_2004 :
    Nat :=
  ec60404_2604_1_1410 ec60404_2604_1_1321

@[reducible] noncomputable def ec60404_2604_1_2005 :
    Nat :=
  ec60404_2604_1_1655 ec60404_2604_1_1054

@[reducible] noncomputable def ec60404_2604_1_2006 :
    Nat :=
  ec60404_2604_1_1414 ec60404_2604_1_1321

@[reducible] noncomputable def ec60404_2604_1_2007 :
    Nat :=
  ec60404_2604_1_1682 ec60404_2604_1_1006

@[reducible] noncomputable def ec60404_2604_1_2008 :
    Nat :=
  Nat.mul (nat_lit 8) ec60404_2604_1_1995

@[reducible] noncomputable def ec60404_2604_1_2009 :
    Nat :=
  ec60404_2604_1_1654 ec60404_2604_1_1054

@[reducible] noncomputable def ec60404_2604_1_2010 :
    Nat :=
  ec60404_2604_1_1920 ec60404_2604_1_308

@[reducible] noncomputable def ec60404_2604_1_2011 :
    Nat :=
  Nat.add (nat_lit 0) ec60404_2604_1_1979

@[reducible] noncomputable def ec60404_2604_1_2012 :
    Nat :=
  ec60404_2604_1_1916 ec60404_2604_1_308

@[reducible] noncomputable def ec60404_2604_1_2013 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 170335432691452969216682038287435391536998760466866185969493624800) ec60404_2604_1_1973

@[reducible] noncomputable def ec60404_2604_1_2014 :
    Nat :=
  ec60404_2604_1_1459 ec60404_2604_1_1277

@[reducible] noncomputable def ec60404_2604_1_2015 :
    Nat :=
  ec60404_2604_1_64 ec60404_2604_1_1975

@[reducible] noncomputable def ec60404_2604_1_2016 :
    Nat :=
  Nat.mul (Nat.succ (nat_lit 1064612698774314235045043886478414475032065486053661919236587379)) ec60404_2604_1_1991

@[reducible] noncomputable def ec60404_2604_1_2017 :
    Nat :=
  ec60404_2604_1_1414 ec60404_2604_1_1345

@[reducible] noncomputable def ec60404_2604_1_2018 :
    Nat :=
  ec60404_2604_1_1459 ec60404_2604_1_1320

@[reducible] noncomputable def ec60404_2604_1_2019 :
    Nat :=
  Nat.mul (nat_lit 1) ec60404_2604_1_2012

@[reducible] noncomputable def ec60404_2604_1_2020 :
    Nat :=
  ec60404_2604_1_1681 ec60404_2604_1_1076

@[reducible] noncomputable def ec60404_2604_1_2021 :
    Nat :=
  Nat.add ec60404_2604_1_1202 ec60404_2604_1_1577

@[reducible] noncomputable def ec60404_2604_1_2022 :
    Nat :=
  ec60404_2604_1_1654 ec60404_2604_1_1127

@[reducible] noncomputable def ec60404_2604_1_2023 :
    Nat :=
  Nat.mul (nat_lit 2) ec60404_2604_1_2010

@[reducible] noncomputable def ec60404_2604_1_2024 :
    Nat :=
  ec60404_2604_1_1472 ec60404_2604_1_1320

@[reducible] noncomputable def ec60404_2604_1_2025 :
    Nat :=
  Nat.mul (nat_lit 8) ec60404_2604_1_2001

@[reducible] noncomputable def ec60404_2604_1_2026 :
    Nat :=
  Nat.mul (nat_lit 100) ec60404_2604_1_2012

@[reducible] noncomputable def ec60404_2604_1_2027 :
    Nat :=
  ec60404_2604_1_1682 ec60404_2604_1_1076

@[reducible] noncomputable def ec60404_2604_1_2028 :
    Nat :=
  ec60404_2604_1_1920 ec60404_2604_1_413

@[reducible] noncomputable def ec60404_2604_1_2029 :
    Nat :=
  ec60404_2604_1_1916 ec60404_2604_1_413

@[reducible] noncomputable def ec60404_2604_1_2030 :
    Nat :=
  ec60404_2604_1_1655 ec60404_2604_1_1127

@[reducible] noncomputable def ec60404_2604_1_2031 :
    Nat :=
  Nat.mul (nat_lit 1) ec60404_2604_1_2010

@[reducible] noncomputable def ec60404_2604_1_2032 :
    Nat :=
  Nat.add ec60404_2604_1_1422 ec60404_2604_1_1305

@[reducible] noncomputable def ec60404_2604_1_2033 :
    Nat :=
  Nat.add ec60404_2604_1_1397 ec60404_2604_1_1351

@[reducible] noncomputable def ec60404_2604_1_2034 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 170335432691452969216682038287435391536998760466866185969493624800) ec60404_2604_1_2013

@[reducible] noncomputable def ec60404_2604_1_2035 :
    Nat :=
  ec60404_2604_1_1410 ec60404_2604_1_1345

@[reducible] noncomputable def ec60404_2604_1_2036 :
    Nat :=
  ec60404_2604_1_1945 ec60404_2604_1_307

@[reducible] noncomputable def ec60404_2604_1_2037 :
    Nat :=
  Nat.mul (nat_lit 1048576) ec60404_2604_1_2004

@[reducible] noncomputable def ec60404_2604_1_2038 :
    Nat :=
  Nat.add ec60404_2604_1_1308 ec60404_2604_1_1443

@[reducible] noncomputable def ec60404_2604_1_2039 :
    Nat :=
  ec60404_2604_1_1946 ec60404_2604_1_307

@[reducible] noncomputable def ec60404_2604_1_2040 :
    Nat :=
  ec60404_2604_1_81 ec60404_2604_1_2011

@[reducible] noncomputable def ec60404_2604_1_2041 :
    Nat :=
  Nat.mul (nat_lit 100) ec60404_2604_1_2039

@[reducible] noncomputable def ec60404_2604_1_2042 :
    Nat :=
  ec60404_2604_1_1946 ec60404_2604_1_409

@[reducible] noncomputable def ec60404_2604_1_2043 :
    Nat :=
  Nat.mul (nat_lit 1) ec60404_2604_1_2039

@[reducible] noncomputable def ec60404_2604_1_2044 :
    Nat :=
  ec60404_2604_1_1681 ec60404_2604_1_1123

@[reducible] noncomputable def ec60404_2604_1_2045 :
    Nat :=
  Nat.mul (nat_lit 8) ec60404_2604_1_2036

@[reducible] noncomputable def ec60404_2604_1_2046 :
    Nat :=
  Nat.mul (nat_lit 2) ec60404_2604_1_2036

@[reducible] noncomputable def ec60404_2604_1_2047 :
    Nat :=
  ec60404_2604_1_1916 ec60404_2604_1_606

@[reducible] noncomputable def ec60404_2604_1_2048 :
    Nat :=
  ec60404_2604_1_1920 ec60404_2604_1_606

@[reducible] noncomputable def ec60404_2604_1_2049 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 170335432691452969216682038287435391536998760466866185969493624800) ec60404_2604_1_2034

@[reducible] noncomputable def ec60404_2604_1_2050 :
    Nat :=
  ec60404_2604_1_1945 ec60404_2604_1_409

@[reducible] noncomputable def ec60404_2604_1_2051 :
    Nat :=
  ec60404_2604_1_1655 ec60404_2604_1_1161

@[reducible] noncomputable def ec60404_2604_1_2052 :
    Nat :=
  ec60404_2604_1_1459 ec60404_2604_1_1343

@[reducible] noncomputable def ec60404_2604_1_2053 :
    Nat :=
  ec60404_2604_1_1654 ec60404_2604_1_1161

@[reducible] noncomputable def ec60404_2604_1_2054 :
    Nat :=
  Nat.add ec60404_2604_1_1433 ec60404_2604_1_1340

@[reducible] noncomputable def ec60404_2604_1_2055 :
    Nat :=
  ec60404_2604_1_1682 ec60404_2604_1_1123

@[reducible] noncomputable def ec60404_2604_1_2056 :
    Nat :=
  Nat.mul (nat_lit 65536) ec60404_2604_1_2024

@[reducible] noncomputable def ec60404_2604_1_2057 :
    Nat :=
  ec60404_2604_1_1472 ec60404_2604_1_1343

@[reducible] noncomputable def ec60404_2604_1_2058 :
    Nat :=
  Nat.add ec60404_2604_1_1254 ec60404_2604_1_1583

@[reducible] noncomputable def ec60404_2604_1_2059 :
    Nat :=
  Nat.add ec60404_2604_1_1252 ec60404_2604_1_1578

@[reducible] noncomputable def ec60404_2604_1_2061 :
    Nat :=
  Nat.mul (Nat.succ (nat_lit 131073)) ec60404_2604_1_2032

@[reducible] noncomputable def ec60404_2604_1_2062 :
    Nat :=
  Nat.add ec60404_2604_1_1249 ec60404_2604_1_1580

@[reducible] noncomputable def ec60404_2604_1_2063 :
    Nat :=
  ec60404_2604_1_1946 ec60404_2604_1_685

@[reducible] noncomputable def ec60404_2604_1_2064 :
    Nat :=
  ec60404_2604_1_1459 ec60404_2604_1_1394

@[reducible] noncomputable def ec60404_2604_1_2065 :
    Nat :=
  Nat.mul (nat_lit 65536) ec60404_2604_1_2055

@[reducible] noncomputable def ec60404_2604_1_2066 :
    Nat :=
  ec60404_2604_1_1916 ec60404_2604_1_776

@[reducible] noncomputable def ec60404_2604_1_2067 :
    Nat :=
  ec60404_2604_1_1654 ec60404_2604_1_1215

@[reducible] noncomputable def ec60404_2604_1_2068 :
    Nat :=
  ec60404_2604_1_1472 ec60404_2604_1_1394

@[reducible] noncomputable def ec60404_2604_1_2069 :
    Nat :=
  ec60404_2604_1_1920 ec60404_2604_1_776

@[reducible] noncomputable def ec60404_2604_1_2070 :
    Nat :=
  ec60404_2604_1_1682 ec60404_2604_1_1184

@[reducible] noncomputable def ec60404_2604_1_2071 :
    Nat :=
  Nat.add ec60404_2604_1_1251 ec60404_2604_1_1613

@[reducible] noncomputable def ec60404_2604_1_2072 :
    Nat :=
  ec60404_2604_1_1681 ec60404_2604_1_1184

@[reducible] noncomputable def ec60404_2604_1_2073 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 170335432691452969216682038287435391536998760466866185969493624800) ec60404_2604_1_2049

@[reducible] noncomputable def ec60404_2604_1_2074 :
    Nat :=
  Nat.add ec60404_2604_1_1441 ec60404_2604_1_1392

@[reducible] noncomputable def ec60404_2604_1_2075 :
    Nat :=
  Nat.mul (nat_lit 65536) ec60404_2604_1_2053

@[reducible] noncomputable def ec60404_2604_1_2076 :
    Nat :=
  Nat.mul (nat_lit 1048576) ec60404_2604_1_2052

@[reducible] noncomputable def ec60404_2604_1_2077 :
    Nat :=
  ec60404_2604_1_1945 ec60404_2604_1_685

@[reducible] noncomputable def ec60404_2604_1_2078 :
    Nat :=
  Nat.mul (nat_lit 53) ec60404_2604_1_2047

@[reducible] noncomputable def ec60404_2604_1_2079 :
    Nat :=
  ec60404_2604_1_1655 ec60404_2604_1_1215

@[reducible] noncomputable def ec60404_2604_1_2080 :
    Nat :=
  Nat.add ec60404_2604_1_1344 ec60404_2604_1_1494

@[reducible] noncomputable def ec60404_2604_1_2081 :
    Nat :=
  Nat.add ec60404_2604_1_1421 ec60404_2604_1_1373

@[reducible] noncomputable def ec60404_2604_1_2082 :
    Nat :=
  Nat.mul (nat_lit 43) ec60404_2604_1_2047

@[reducible] noncomputable def ec60404_2604_1_2083 :
    Nat :=
  ec60404_2604_1_1946 ec60404_2604_1_793

@[reducible] noncomputable def ec60404_2604_1_2084 :
    Nat :=
  ec60404_2604_1_1654 ec60404_2604_1_1244

@[reducible] noncomputable def ec60404_2604_1_2085 :
    Nat :=
  ec60404_2604_1_1920 ec60404_2604_1_841

@[reducible] noncomputable def ec60404_2604_1_2086 :
    Nat :=
  ec60404_2604_1_1682 ec60404_2604_1_1233

@[reducible] noncomputable def ec60404_2604_1_2087 :
    Nat :=
  ec60404_2604_1_1945 ec60404_2604_1_793

@[reducible] noncomputable def ec60404_2604_1_2088 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 170335432691452969216682038287435391536998760466866185969493624800) ec60404_2604_1_2073

@[reducible] noncomputable def ec60404_2604_1_2089 :
    Nat :=
  Nat.add ec60404_2604_1_1563 ec60404_2604_1_1303

@[reducible] noncomputable def ec60404_2604_1_2090 :
    Nat :=
  Nat.add ec60404_2604_1_1449 ec60404_2604_1_1431

@[reducible] noncomputable def ec60404_2604_1_2091 :
    Nat :=
  ec60404_2604_1_1681 ec60404_2604_1_1233

@[reducible] noncomputable def ec60404_2604_1_2092 :
    Nat :=
  Nat.mul (nat_lit 65536) ec60404_2604_1_2066

@[reducible] noncomputable def ec60404_2604_1_2093 :
    Nat :=
  ec60404_2604_1_1655 ec60404_2604_1_1244

@[reducible] noncomputable def ec60404_2604_1_2094 :
    Nat :=
  ec60404_2604_1_1916 ec60404_2604_1_841

@[reducible] noncomputable def ec60404_2604_1_2095 :
    Nat :=
  ec60404_2604_1_9 ec60404_2604_1_2071

@[reducible] noncomputable def ec60404_2604_1_2096 :
    Nat :=
  ec60404_2604_1_3 ec60404_2604_1_2081

@[reducible] noncomputable def ec60404_2604_1_2097 :
    Nat :=
  ec60404_2604_1_106 ec60404_2604_1_2080

@[reducible] noncomputable def ec60404_2604_1_2098 :
    Nat :=
  ec60404_2604_1_1946 ec60404_2604_1_834

@[reducible] noncomputable def ec60404_2604_1_2099 :
    Nat :=
  Nat.mul (nat_lit 43) ec60404_2604_1_2083

@[reducible] noncomputable def ec60404_2604_1_2100 :
    Nat :=
  ec60404_2604_1_1681 ec60404_2604_1_1245

@[reducible] noncomputable def ec60404_2604_1_2101 :
    Nat :=
  Nat.add ec60404_2604_1_1440 ec60404_2604_1_1493

@[reducible] noncomputable def ec60404_2604_1_2102 :
    Nat :=
  ec60404_2604_1_1682 ec60404_2604_1_1245

@[reducible] noncomputable def ec60404_2604_1_2103 :
    Nat :=
  Nat.mul (nat_lit 65536) ec60404_2604_1_2086

@[reducible] noncomputable def ec60404_2604_1_2104 :
    Nat :=
  Nat.mul (nat_lit 65536) ec60404_2604_1_2094

@[reducible] noncomputable def ec60404_2604_1_2105 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 170335432691452969216682038287435391536998760466866185969493624800) ec60404_2604_1_2088

@[reducible] noncomputable def ec60404_2604_1_2106 :
    Nat :=
  ec60404_2604_1_1945 ec60404_2604_1_834

@[reducible] noncomputable def ec60404_2604_1_2107 :
    Nat :=
  ec60404_2604_1_1655 ec60404_2604_1_1283

@[reducible] noncomputable def ec60404_2604_1_2108 :
    Nat :=
  ec60404_2604_1_1920 ec60404_2604_1_890

@[reducible] noncomputable def ec60404_2604_1_2109 :
    Nat :=
  ec60404_2604_1_1916 ec60404_2604_1_890

@[reducible] noncomputable def ec60404_2604_1_2110 :
    Nat :=
  ec60404_2604_1_1654 ec60404_2604_1_1283

@[reducible] noncomputable def ec60404_2604_1_2111 :
    Nat :=
  Nat.add ec60404_2604_1_1309 ec60404_2604_1_1584

@[reducible] noncomputable def ec60404_2604_1_2112 :
    Nat :=
  Nat.mul (nat_lit 65536) ec60404_2604_1_2084

@[reducible] noncomputable def ec60404_2604_1_2113 :
    Nat :=
  Nat.mul (nat_lit 53) ec60404_2604_1_2083

@[reducible] noncomputable def ec60404_2604_1_2114 :
    Nat :=
  Nat.add ec60404_2604_1_1765 ec60404_2604_1_1198

@[reducible] noncomputable def ec60404_2604_1_2115 :
    Nat :=
  Nat.add ec60404_2604_1_1543 ec60404_2604_1_1429

@[reducible] noncomputable def ec60404_2604_1_2116 :
    Nat :=
  ec60404_2604_1_1681 ec60404_2604_1_1286

@[reducible] noncomputable def ec60404_2604_1_2117 :
    Nat :=
  ec60404_2604_1_1654 ec60404_2604_1_1327

@[reducible] noncomputable def ec60404_2604_1_2118 :
    Nat :=
  Nat.mul (nat_lit 1048576) ec60404_2604_1_2110

@[reducible] noncomputable def ec60404_2604_1_2119 :
    Nat :=
  ec60404_2604_1_1916 ec60404_2604_1_939

@[reducible] noncomputable def ec60404_2604_1_2120 :
    Nat :=
  Nat.mul (nat_lit 1048576) ec60404_2604_1_2102

@[reducible] noncomputable def ec60404_2604_1_2121 :
    Nat :=
  ec60404_2604_1_1946 ec60404_2604_1_887

@[reducible] noncomputable def ec60404_2604_1_2122 :
    Nat :=
  Nat.add ec60404_2604_1_1668 ec60404_2604_1_1279

@[reducible] noncomputable def ec60404_2604_1_2123 :
    Nat :=
  ec60404_2604_1_1655 ec60404_2604_1_1327

@[reducible] noncomputable def ec60404_2604_1_2124 :
    Nat :=
  ec60404_2604_1_1682 ec60404_2604_1_1286

@[reducible] noncomputable def ec60404_2604_1_2125 :
    Nat :=
  ec60404_2604_1_1920 ec60404_2604_1_939

@[reducible] noncomputable def ec60404_2604_1_2126 :
    Nat :=
  Nat.add ec60404_2604_1_1439 ec60404_2604_1_1519

@[reducible] noncomputable def ec60404_2604_1_2127 :
    Nat :=
  ec60404_2604_1_1945 ec60404_2604_1_887

@[reducible] noncomputable def ec60404_2604_1_2128 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 170335432691452969216682038287435391536998760466866185969493624800) ec60404_2604_1_2105

@[reducible] noncomputable def ec60404_2604_1_2129 :
    Nat :=
  Nat.mul (nat_lit 65536) ec60404_2604_1_2098

@[reducible] noncomputable def ec60404_2604_1_2130 :
    Nat :=
  Nat.mul (Nat.succ (nat_lit 45526653337599)) ec60404_2604_1_2111

@[reducible] noncomputable def ec60404_2604_1_2131 :
    Nat :=
  ec60404_2604_1_1916 ec60404_2604_1_987

@[reducible] noncomputable def ec60404_2604_1_2132 :
    Nat :=
  Nat.add ec60404_2604_1_1412 ec60404_2604_1_1582

@[reducible] noncomputable def ec60404_2604_1_2133 :
    Nat :=
  ec60404_2604_1_1654 ec60404_2604_1_1339

@[reducible] noncomputable def ec60404_2604_1_2134 :
    Nat :=
  ec60404_2604_1_1946 ec60404_2604_1_941

@[reducible] noncomputable def ec60404_2604_1_2135 :
    Nat :=
  ec60404_2604_1_1681 ec60404_2604_1_1307

@[reducible] noncomputable def ec60404_2604_1_2136 :
    Nat :=
  ec60404_2604_1_1920 ec60404_2604_1_987

@[reducible] noncomputable def ec60404_2604_1_2137 :
    Nat :=
  ec60404_2604_1_1682 ec60404_2604_1_1307

@[reducible] noncomputable def ec60404_2604_1_2138 :
    Nat :=
  ec60404_2604_1_1945 ec60404_2604_1_941

@[reducible] noncomputable def ec60404_2604_1_2139 :
    Nat :=
  ec60404_2604_1_1655 ec60404_2604_1_1339

@[reducible] noncomputable def ec60404_2604_1_2140 :
    Nat :=
  Nat.mul (nat_lit 65536) ec60404_2604_1_2121

@[reducible] noncomputable def ec60404_2604_1_2141 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 170335432691452969216682038287435391536998760466866185969493624800) ec60404_2604_1_2128

@[reducible] noncomputable def ec60404_2604_1_2142 :
    Nat :=
  Nat.add ec60404_2604_1_1617 ec60404_2604_1_1392

@[reducible] noncomputable def ec60404_2604_1_2143 :
    Nat :=
  Nat.add ec60404_2604_1_1574 ec60404_2604_1_1490

@[reducible] noncomputable def ec60404_2604_1_2144 :
    Nat :=
  Nat.add ec60404_2604_1_1596 ec60404_2604_1_1434

@[reducible] noncomputable def ec60404_2604_1_2145 :
    Nat :=
  Nat.mul (nat_lit 65536) ec60404_2604_1_2137

@[reducible] noncomputable def ec60404_2604_1_2146 :
    Nat :=
  ec60404_2604_1_1681 ec60404_2604_1_1342

@[reducible] noncomputable def ec60404_2604_1_2147 :
    Nat :=
  Nat.add ec60404_2604_1_997 ec60404_2604_1_1917

@[reducible] noncomputable def ec60404_2604_1_2148 :
    Nat :=
  ec60404_2604_1_1682 ec60404_2604_1_1342

@[reducible] noncomputable def ec60404_2604_1_2149 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 170335432691452969216682038287435391536998760466866185969493624800) ec60404_2604_1_2141

@[reducible] noncomputable def ec60404_2604_1_2150 :
    Nat :=
  Nat.add ec60404_2604_1_1554 ec60404_2604_1_1486

@[reducible] noncomputable def ec60404_2604_1_2151 :
    Nat :=
  ec60404_2604_1_1946 ec60404_2604_1_984

@[reducible] noncomputable def ec60404_2604_1_2152 :
    Nat :=
  ec60404_2604_1_1945 ec60404_2604_1_984

@[reducible] noncomputable def ec60404_2604_1_2153 :
    Nat :=
  ec60404_2604_1_1916 ec60404_2604_1_1013

@[reducible] noncomputable def ec60404_2604_1_2154 :
    Nat :=
  ec60404_2604_1_1655 ec60404_2604_1_1382

@[reducible] noncomputable def ec60404_2604_1_2155 :
    Nat :=
  Nat.mul (nat_lit 65536) ec60404_2604_1_2133

@[reducible] noncomputable def ec60404_2604_1_2156 :
    Nat :=
  Nat.add ec60404_2604_1_1561 ec60404_2604_1_1503

@[reducible] noncomputable def ec60404_2604_1_2157 :
    Nat :=
  Nat.add ec60404_2604_1_1385 ec60404_2604_1_1641

@[reducible] noncomputable def ec60404_2604_1_2158 :
    Nat :=
  ec60404_2604_1_1654 ec60404_2604_1_1382

@[reducible] noncomputable def ec60404_2604_1_2159 :
    Nat :=
  Nat.mul (nat_lit 65536) ec60404_2604_1_2131

@[reducible] noncomputable def ec60404_2604_1_2160 :
    Nat :=
  ec60404_2604_1_1920 ec60404_2604_1_1013

@[reducible] noncomputable def ec60404_2604_1_2161 :
    Nat :=
  Nat.add ec60404_2604_1_1538 ec60404_2604_1_1525

@[reducible] noncomputable def ec60404_2604_1_2162 :
    Nat → Nat :=
  Nat.add ec60404_2604_1_2153

@[reducible] noncomputable def ec60404_2604_1_2163 :
    Nat :=
  ec60404_2604_1_1920 ec60404_2604_1_1063

@[reducible] noncomputable def ec60404_2604_1_2164 :
    Nat :=
  Nat.add ec60404_2604_1_1567 ec60404_2604_1_1535

@[reducible] noncomputable def ec60404_2604_1_2165 :
    Nat :=
  ec60404_2604_1_1681 ec60404_2604_1_1377

@[reducible] noncomputable def ec60404_2604_1_2166 :
    Nat :=
  ec60404_2604_1_1620 ec60404_2604_1_1490

@[reducible] noncomputable def ec60404_2604_1_2167 :
    Nat :=
  ec60404_2604_1_1655 ec60404_2604_1_1447

@[reducible] noncomputable def ec60404_2604_1_2168 :
    Nat :=
  ec60404_2604_1_1945 ec60404_2604_1_1007

@[reducible] noncomputable def ec60404_2604_1_2169 :
    Nat :=
  ec60404_2604_1_1682 ec60404_2604_1_1377

@[reducible] noncomputable def ec60404_2604_1_2170 :
    Nat :=
  Nat.add ec60404_2604_1_1219 ec60404_2604_1_1835

@[reducible] noncomputable def ec60404_2604_1_2171 :
    Nat :=
  ec60404_2604_1_1946 ec60404_2604_1_1007

@[reducible] noncomputable def ec60404_2604_1_2172 :
    Nat :=
  Nat.add ec60404_2604_1_1534 ec60404_2604_1_1573

@[reducible] noncomputable def ec60404_2604_1_2173 :
    Nat :=
  ec60404_2604_1_1654 ec60404_2604_1_1447

@[reducible] noncomputable def ec60404_2604_1_2174 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 170335432691452969216682038287435391536998760466866185969493624800) ec60404_2604_1_2149

@[reducible] noncomputable def ec60404_2604_1_2175 :
    Nat :=
  Nat.add ec60404_2604_1_1553 ec60404_2604_1_1544

@[reducible] noncomputable def ec60404_2604_1_2176 :
    Nat :=
  ec60404_2604_1_1916 ec60404_2604_1_1063

@[reducible] noncomputable def ec60404_2604_1_2177 :
    Nat :=
  Nat.mul (Nat.succ (nat_lit 17179869183)) ec60404_2604_1_2150

@[reducible] noncomputable def ec60404_2604_1_2178 :
    Nat → Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.pos ec60404_2604_1_2174

@[reducible] noncomputable def ec60404_2604_1_2179 :
    Nat → Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.neg ec60404_2604_1_2174

@[reducible] noncomputable def ec60404_2604_1_2180 :
    Nat :=
  Nat.mul (Nat.succ (nat_lit 281796335106402165053794397929416425471)) ec60404_2604_1_2157

@[reducible] noncomputable def ec60404_2604_1_2181 :
    Nat :=
  ec60404_2604_1_39 ec60404_2604_1_2156

@[reducible] noncomputable def ec60404_2604_1_2182 :
    Nat :=
  ec60404_2604_1_26 ec60404_2604_1_2144

@[reducible] noncomputable def ec60404_2604_1_2183 :
    Nat :=
  ec60404_2604_1_1682 ec60404_2604_1_1450

@[reducible] noncomputable def ec60404_2604_1_2184 :
    Nat :=
  ec60404_2604_1_1654 ec60404_2604_1_1478

@[reducible] noncomputable def ec60404_2604_1_2185 :
    Nat :=
  ec60404_2604_1_1681 ec60404_2604_1_1450

@[reducible] noncomputable def ec60404_2604_1_2186 :
    Nat :=
  ec60404_2604_1_1945 ec60404_2604_1_1081

@[reducible] noncomputable def ec60404_2604_1_2187 :
    Nat :=
  Nat.mul (nat_lit 8) ec60404_2604_1_2173

@[reducible] noncomputable def ec60404_2604_1_2188 :
    Nat :=
  ec60404_2604_1_1946 ec60404_2604_1_1081

@[reducible] noncomputable def ec60404_2604_1_2189 :
    Nat :=
  ec60404_2604_1_2179 (nat_lit 1)

@[reducible] noncomputable def ec60404_2604_1_2190 :
    Nat :=
  ec60404_2604_1_1920 ec60404_2604_1_1108

@[reducible] noncomputable def ec60404_2604_1_2191 :
    Nat :=
  ec60404_2604_1_2178 (nat_lit 1)

@[reducible] noncomputable def ec60404_2604_1_2192 :
    Nat :=
  Nat.mul (nat_lit 8) ec60404_2604_1_2169

@[reducible] noncomputable def ec60404_2604_1_2193 :
    Nat :=
  Nat.add ec60404_2604_1_1705 ec60404_2604_1_1392

@[reducible] noncomputable def ec60404_2604_1_2194 :
    Nat :=
  Nat.add ec60404_2604_1_1520 ec60404_2604_1_1599

@[reducible] noncomputable def ec60404_2604_1_2195 :
    Nat :=
  Nat.mul (nat_lit 65536) ec60404_2604_1_2171

@[reducible] noncomputable def ec60404_2604_1_2196 :
    Nat :=
  ec60404_2604_1_1916 ec60404_2604_1_1108

@[reducible] noncomputable def ec60404_2604_1_2197 :
    Nat :=
  Nat.mul (nat_lit 65536) ec60404_2604_1_2176

@[reducible] noncomputable def ec60404_2604_1_2198 :
    Nat :=
  ec60404_2604_1_1655 ec60404_2604_1_1478

@[reducible] noncomputable def ec60404_2604_1_2199 :
    Nat :=
  ec60404_2604_1_106 ec60404_2604_1_2170

@[reducible] noncomputable def ec60404_2604_1_2200 :
    Nat → Nat :=
  Nat.add ec60404_2604_1_2188

@[reducible] noncomputable def ec60404_2604_1_2201 :
    Nat :=
  ec60404_2604_1_12 ec60404_2604_1_2175

@[reducible] noncomputable def ec60404_2604_1_2202 :
    Nat :=
  Nat.add ec60404_2604_1_1477 ec60404_2604_1_1664

@[reducible] noncomputable def ec60404_2604_1_2203 :
    Nat :=
  ec60404_2604_1_1920 ec60404_2604_1_1176

@[reducible] noncomputable def ec60404_2604_1_2204 :
    Nat :=
  Nat.mul (nat_lit 1048576) ec60404_2604_1_2191

@[reducible] noncomputable def ec60404_2604_1_2205 :
    Nat :=
  ec60404_2604_1_1946 ec60404_2604_1_1140

@[reducible] noncomputable def ec60404_2604_1_2206 :
    Nat :=
  Nat.add ec60404_2604_1_1646 ec60404_2604_1_1521

@[reducible] noncomputable def ec60404_2604_1_2207 :
    Nat :=
  Nat.add ec60404_2604_1_1418 ec60404_2604_1_1683

@[reducible] noncomputable def ec60404_2604_1_2208 :
    Nat :=
  Nat.mul (nat_lit 18446744073709551616) ec60404_2604_1_2189

@[reducible] noncomputable def ec60404_2604_1_2209 :
    Nat :=
  Nat.mul (nat_lit 65536) ec60404_2604_1_2196

@[reducible] noncomputable def ec60404_2604_1_2210 :
    Nat :=
  Nat.mul (nat_lit 70) ec60404_2604_1_2191

@[reducible] noncomputable def ec60404_2604_1_2211 :
    Nat :=
  Nat.add ec60404_2604_1_1630 ec60404_2604_1_1536

@[reducible] noncomputable def ec60404_2604_1_2212 :
    Nat :=
  Nat.add (nat_lit 0) ec60404_2604_1_2191

@[reducible] noncomputable def ec60404_2604_1_2213 :
    Nat :=
  ec60404_2604_1_1945 ec60404_2604_1_1140

@[reducible] noncomputable def ec60404_2604_1_2214 :
    Nat :=
  Nat.add ec60404_2604_1_1263 ec60404_2604_1_1862

@[reducible] noncomputable def ec60404_2604_1_2215 :
    Nat :=
  ec60404_2604_1_1916 ec60404_2604_1_1176

@[reducible] noncomputable def ec60404_2604_1_2216 :
    Nat :=
  ec60404_2604_1_1655 ec60404_2604_1_1516

@[reducible] noncomputable def ec60404_2604_1_2217 :
    Nat :=
  ec60404_2604_1_2178 ec60404_2604_1_11

@[reducible] noncomputable def ec60404_2604_1_2218 :
    Nat :=
  ec60404_2604_1_1682 ec60404_2604_1_1487

@[reducible] noncomputable def ec60404_2604_1_2219 :
    Nat :=
  ec60404_2604_1_1654 ec60404_2604_1_1516

@[reducible] noncomputable def ec60404_2604_1_2220 :
    Nat :=
  ec60404_2604_1_2179 ec60404_2604_1_11

@[reducible] noncomputable def ec60404_2604_1_2221 :
    Nat :=
  ec60404_2604_1_1681 ec60404_2604_1_1487

@[reducible] noncomputable def ec60404_2604_1_2222 :
    Nat → Nat :=
  Nat.add ec60404_2604_1_2220

@[reducible] noncomputable def ec60404_2604_1_2223 :
    Nat :=
  ec60404_2604_1_1920 ec60404_2604_1_1236

@[reducible] noncomputable def ec60404_2604_1_2224 :
    Nat :=
  ec60404_2604_1_2179 ec60404_2604_1_171

@[reducible] noncomputable def ec60404_2604_1_2226 :
    Nat :=
  ec60404_2604_1_1655 ec60404_2604_1_1559

@[reducible] noncomputable def ec60404_2604_1_2227 :
    Nat :=
  Nat.mul (nat_lit 65536) ec60404_2604_1_2218

@[reducible] noncomputable def ec60404_2604_1_2228 :
    Nat :=
  ec60404_2604_1_1681 ec60404_2604_1_1539

@[reducible] noncomputable def ec60404_2604_1_2229 :
    Nat :=
  ec60404_2604_1_1654 ec60404_2604_1_1559

@[reducible] noncomputable def ec60404_2604_1_2230 :
    Nat :=
  ec60404_2604_1_2178 ec60404_2604_1_171

@[reducible] noncomputable def ec60404_2604_1_2231 :
    Nat :=
  Nat.add ec60404_2604_1_1784 ec60404_2604_1_1392

@[reducible] noncomputable def ec60404_2604_1_2232 :
    Nat :=
  Nat.add ec60404_2604_1_1755 ec60404_2604_1_1452

@[reducible] noncomputable def ec60404_2604_1_2233 :
    Nat :=
  Nat.add (nat_lit 0) ec60404_2604_1_2217

@[reducible] noncomputable def ec60404_2604_1_2234 :
    Nat :=
  Nat.add ec60404_2604_1_1836 ec60404_2604_1_1318

@[reducible] noncomputable def ec60404_2604_1_2235 :
    Nat :=
  ec60404_2604_1_1682 ec60404_2604_1_1539

@[reducible] noncomputable def ec60404_2604_1_2236 :
    Nat :=
  Nat.mul (nat_lit 65536) ec60404_2604_1_2219

@[reducible] noncomputable def ec60404_2604_1_2237 :
    Nat :=
  ec60404_2604_1_1946 ec60404_2604_1_1181

@[reducible] noncomputable def ec60404_2604_1_2238 :
    Nat :=
  ec60404_2604_1_1916 ec60404_2604_1_1236

@[reducible] noncomputable def ec60404_2604_1_2239 :
    Nat :=
  Nat.mul (nat_lit 3) ec60404_2604_1_2215

@[reducible] noncomputable def ec60404_2604_1_2240 :
    Nat :=
  ec60404_2604_1_1945 ec60404_2604_1_1181

@[reducible] noncomputable def ec60404_2604_1_2241 :
    Nat :=
  Nat.mul (nat_lit 65536) ec60404_2604_1_2205

@[reducible] noncomputable def ec60404_2604_1_2242 :
    Nat :=
  ec60404_2604_1_106 ec60404_2604_1_2214

@[reducible] noncomputable def ec60404_2604_1_2243 :
    Nat :=
  Nat.mul (Nat.succ (nat_lit 3)) ec60404_2604_1_2211

@[reducible] noncomputable def ec60404_2604_1_2244 :
    Nat :=
  Nat.mul (Nat.succ (nat_lit 42583858172863242264926375578128250841308562137311365059261234859)) ec60404_2604_1_2212

@[reducible] noncomputable def ec60404_2604_1_2245 :
    Nat :=
  Nat.mul (Nat.succ (nat_lit 81129638414606681695239249330175)) ec60404_2604_1_2206

@[reducible] noncomputable def ec60404_2604_1_2246 :
    Nat :=
  ec60404_2604_1_1654 ec60404_2604_1_1614

@[reducible] noncomputable def ec60404_2604_1_2247 :
    Nat :=
  Nat.add ec60404_2604_1_1615 ec60404_2604_1_1638

@[reducible] noncomputable def ec60404_2604_1_2248 :
    Nat :=
  ec60404_2604_1_1681 ec60404_2604_1_1562

@[reducible] noncomputable def ec60404_2604_1_2249 :
    Nat :=
  Nat.add ec60404_2604_1_1442 ec60404_2604_1_1776

@[reducible] noncomputable def ec60404_2604_1_2250 :
    Nat :=
  ec60404_2604_1_2178 ec60404_2604_1_249

@[reducible] noncomputable def ec60404_2604_1_2251 :
    Nat :=
  ec60404_2604_1_1945 ec60404_2604_1_1208

@[reducible] noncomputable def ec60404_2604_1_2252 :
    Nat :=
  ec60404_2604_1_1916 ec60404_2604_1_1255

@[reducible] noncomputable def ec60404_2604_1_2253 :
    Nat :=
  Nat.add ec60404_2604_1_1670 ec60404_2604_1_1571

@[reducible] noncomputable def ec60404_2604_1_2255 :
    Nat :=
  ec60404_2604_1_2179 ec60404_2604_1_249

@[reducible] noncomputable def ec60404_2604_1_2256 :
    Nat :=
  Nat.add ec60404_2604_1_1851 ec60404_2604_1_1347

@[reducible] noncomputable def ec60404_2604_1_2257 :
    Nat :=
  ec60404_2604_1_1920 ec60404_2604_1_1255

@[reducible] noncomputable def ec60404_2604_1_2258 :
    Nat :=
  Nat.mul (nat_lit 65536) ec60404_2604_1_2237

@[reducible] noncomputable def ec60404_2604_1_2259 :
    Nat :=
  ec60404_2604_1_1682 ec60404_2604_1_1562

@[reducible] noncomputable def ec60404_2604_1_2260 :
    Nat :=
  ec60404_2604_1_1655 ec60404_2604_1_1614

@[reducible] noncomputable def ec60404_2604_1_2261 :
    Nat :=
  ec60404_2604_1_1946 ec60404_2604_1_1208

@[reducible] noncomputable def ec60404_2604_1_2262 :
    Nat :=
  Nat.add ec60404_2604_1_1747 ec60404_2604_1_1490

@[reducible] noncomputable def ec60404_2604_1_2263 :
    Nat :=
  Nat.mul (Nat.succ (nat_lit 664613997892457936451903534435100262399)) ec60404_2604_1_2233

@[reducible] noncomputable def ec60404_2604_1_2264 :
    Nat :=
  Nat.mul (nat_lit 100) ec60404_2604_1_2255

@[reducible] noncomputable def ec60404_2604_1_2265 :
    Nat :=
  Nat.add ec60404_2604_1_1479 ec60404_2604_1_1794

@[reducible] noncomputable def ec60404_2604_1_2266 :
    Nat :=
  ec60404_2604_1_2179 ec60404_2604_1_505

@[reducible] noncomputable def ec60404_2604_1_2267 :
    Nat :=
  Nat.mul (nat_lit 1) ec60404_2604_1_2250

@[reducible] noncomputable def ec60404_2604_1_2268 :
    Nat :=
  Nat.mul (nat_lit 64) ec60404_2604_1_2255

@[reducible] noncomputable def ec60404_2604_1_2269 :
    Nat :=
  ec60404_2604_1_1682 ec60404_2604_1_1603

@[reducible] noncomputable def ec60404_2604_1_2270 :
    Nat :=
  ec60404_2604_1_1920 ec60404_2604_1_1274

@[reducible] noncomputable def ec60404_2604_1_2271 :
    Nat :=
  Nat.add ec60404_2604_1_1637 ec60404_2604_1_1631

@[reducible] noncomputable def ec60404_2604_1_2272 :
    Nat :=
  ec60404_2604_1_1946 ec60404_2604_1_1247

@[reducible] noncomputable def ec60404_2604_1_2273 :
    Nat :=
  Nat.add ec60404_2604_1_1379 ec60404_2604_1_1840

@[reducible] noncomputable def ec60404_2604_1_2274 :
    Nat :=
  ec60404_2604_1_2178 ec60404_2604_1_505

@[reducible] noncomputable def ec60404_2604_1_2275 :
    Nat :=
  ec60404_2604_1_1945 ec60404_2604_1_1247

@[reducible] noncomputable def ec60404_2604_1_2276 :
    Nat :=
  ec60404_2604_1_1681 ec60404_2604_1_1603

@[reducible] noncomputable def ec60404_2604_1_2277 :
    Nat :=
  ec60404_2604_1_1916 ec60404_2604_1_1274

@[reducible] noncomputable def ec60404_2604_1_2278 :
    Nat :=
  Nat.add ec60404_2604_1_1609 ec60404_2604_1_1661

@[reducible] noncomputable def ec60404_2604_1_2279 :
    Nat :=
  Nat.mul (nat_lit 1048576) ec60404_2604_1_2252

@[reducible] noncomputable def ec60404_2604_1_2281 :
    Nat :=
  Nat.mul (Nat.succ (nat_lit 3276799)) ec60404_2604_1_2249

@[reducible] noncomputable def ec60404_2604_1_2282 :
    Nat :=
  ec60404_2604_1_1920 ec60404_2604_1_1313

@[reducible] noncomputable def ec60404_2604_1_2283 :
    Nat :=
  ec60404_2604_1_1682 ec60404_2604_1_1636

@[reducible] noncomputable def ec60404_2604_1_2284 :
    Nat :=
  Nat.add ec60404_2604_1_1663 ec60404_2604_1_1640

@[reducible] noncomputable def ec60404_2604_1_2286 :
    Nat :=
  Nat.add ec60404_2604_1_1432 ec60404_2604_1_1845

@[reducible] noncomputable def ec60404_2604_1_2287 :
    Nat :=
  ec60404_2604_1_2178 ec60404_2604_1_598

@[reducible] noncomputable def ec60404_2604_1_2288 :
    Nat :=
  Nat.mul (nat_lit 1048576) ec60404_2604_1_2269

@[reducible] noncomputable def ec60404_2604_1_2289 :
    Nat :=
  Nat.add ec60404_2604_1_1601 ec60404_2604_1_1727

@[reducible] noncomputable def ec60404_2604_1_2290 :
    Nat :=
  ec60404_2604_1_1681 ec60404_2604_1_1636

@[reducible] noncomputable def ec60404_2604_1_2291 :
    Nat :=
  ec60404_2604_1_1946 ec60404_2604_1_1289

@[reducible] noncomputable def ec60404_2604_1_2292 :
    Nat :=
  ec60404_2604_1_2179 ec60404_2604_1_598

@[reducible] noncomputable def ec60404_2604_1_2293 :
    Nat :=
  Nat.add ec60404_2604_1_1779 ec60404_2604_1_1527

@[reducible] noncomputable def ec60404_2604_1_2294 :
    Nat :=
  ec60404_2604_1_1916 ec60404_2604_1_1313

@[reducible] noncomputable def ec60404_2604_1_2295 :
    Nat :=
  Nat.add ec60404_2604_1_1586 ec60404_2604_1_1684

@[reducible] noncomputable def ec60404_2604_1_2296 :
    Nat :=
  Nat.mul (nat_lit 3) ec60404_2604_1_2272

@[reducible] noncomputable def ec60404_2604_1_2297 :
    Nat :=
  Nat.add ec60404_2604_1_1790 ec60404_2604_1_1535

@[reducible] noncomputable def ec60404_2604_1_2299 :
    Nat :=
  Nat.add ec60404_2604_1_1864 ec60404_2604_1_1392

@[reducible] noncomputable def ec60404_2604_1_2300 :
    Nat :=
  ec60404_2604_1_1945 ec60404_2604_1_1289

@[reducible] noncomputable def ec60404_2604_1_2301 :
    Nat :=
  Nat.mul (nat_lit 4) ec60404_2604_1_2275

@[reducible] noncomputable def ec60404_2604_1_2302 :
    Nat :=
  Nat.mul (Nat.succ (nat_lit 147573952589676412926)) ec60404_2604_1_2278

@[reducible] noncomputable def ec60404_2604_1_2303 :
    Nat :=
  ec60404_2604_1_0 ec60404_2604_1_2273

@[reducible] noncomputable def ec60404_2604_1_2304 :
    Nat :=
  Nat.mul (Nat.succ (nat_lit 14089816755320108252737458052520948531199)) ec60404_2604_1_2265

@[reducible] noncomputable def ec60404_2604_1_2305 :
    Nat :=
  ec60404_2604_1_1945 ec60404_2604_1_1323

@[reducible] noncomputable def ec60404_2604_1_2306 :
    Nat :=
  ec60404_2604_1_1916 ec60404_2604_1_1336

@[reducible] noncomputable def ec60404_2604_1_2307 :
    Nat :=
  ec60404_2604_1_1920 ec60404_2604_1_1336

@[reducible] noncomputable def ec60404_2604_1_2308 :
    Nat :=
  ec60404_2604_1_2178 ec60404_2604_1_766

@[reducible] noncomputable def ec60404_2604_1_2309 :
    Nat :=
  ec60404_2604_1_2179 ec60404_2604_1_766

@[reducible] noncomputable def ec60404_2604_1_2310 :
    Nat :=
  ec60404_2604_1_1946 ec60404_2604_1_1323

@[reducible] noncomputable def ec60404_2604_1_2311 :
    Nat :=
  Nat.add ec60404_2604_1_1722 ec60404_2604_1_1643

@[reducible] noncomputable def ec60404_2604_1_2312 :
    Nat :=
  Nat.add ec60404_2604_1_1846 ec60404_2604_1_1490

@[reducible] noncomputable def ec60404_2604_1_2313 :
    Nat :=
  ec60404_2604_1_32 ec60404_2604_1_2295

@[reducible] noncomputable def ec60404_2604_1_2314 :
    Nat :=
  Nat.add ec60404_2604_1_1653 ec60404_2604_1_1696

@[reducible] noncomputable def ec60404_2604_1_2315 :
    Nat :=
  ec60404_2604_1_32 ec60404_2604_1_2284

@[reducible] noncomputable def ec60404_2604_1_2316 :
    Nat :=
  Nat.mul (Nat.succ (nat_lit 2149)) ec60404_2604_1_2286

@[reducible] noncomputable def ec60404_2604_1_2317 :
    Nat :=
  Nat.add ec60404_2604_1_1514 ec60404_2604_1_1838

@[reducible] noncomputable def ec60404_2604_1_2318 :
    Nat :=
  ec60404_2604_1_2178 ec60404_2604_1_836

@[reducible] noncomputable def ec60404_2604_1_2319 :
    Nat :=
  ec60404_2604_1_1946 ec60404_2604_1_1353

@[reducible] noncomputable def ec60404_2604_1_2320 :
    Nat :=
  Nat.mul (nat_lit 65536) ec60404_2604_1_2306

@[reducible] noncomputable def ec60404_2604_1_2321 :
    Nat :=
  ec60404_2604_1_1916 ec60404_2604_1_1386

@[reducible] noncomputable def ec60404_2604_1_2322 :
    Nat :=
  ec60404_2604_1_2179 ec60404_2604_1_836

@[reducible] noncomputable def ec60404_2604_1_2323 :
    Nat :=
  ec60404_2604_1_1945 ec60404_2604_1_1353

@[reducible] noncomputable def ec60404_2604_1_2324 :
    Nat :=
  Nat.mul (nat_lit 53) ec60404_2604_1_2309

@[reducible] noncomputable def ec60404_2604_1_2325 :
    Nat :=
  ec60404_2604_1_1920 ec60404_2604_1_1386

@[reducible] noncomputable def ec60404_2604_1_2326 :
    Nat :=
  Nat.add ec60404_2604_1_1651 ec60404_2604_1_1760

@[reducible] noncomputable def ec60404_2604_1_2327 :
    Nat :=
  Nat.mul (nat_lit 44) ec60404_2604_1_2309

@[reducible] noncomputable def ec60404_2604_1_2328 :
    Nat :=
  Nat.mul (nat_lit 1048576) ec60404_2604_1_2310

@[reducible] noncomputable def ec60404_2604_1_2329 :
    Nat :=
  Nat.add ec60404_2604_1_961 ec60404_2604_1_2132

@[reducible] noncomputable def ec60404_2604_1_2330 :
    Nat :=
  ec60404_2604_1_2179 ec60404_2604_1_886

@[reducible] noncomputable def ec60404_2604_1_2331 :
    Nat :=
  Nat.add ec60404_2604_1_1879 ec60404_2604_1_1490

@[reducible] noncomputable def ec60404_2604_1_2332 :
    Nat :=
  ec60404_2604_1_2178 ec60404_2604_1_886

@[reducible] noncomputable def ec60404_2604_1_2333 :
    Nat :=
  ec60404_2604_1_1946 ec60404_2604_1_1384

@[reducible] noncomputable def ec60404_2604_1_2334 :
    Nat :=
  ec60404_2604_1_1945 ec60404_2604_1_1384

@[reducible] noncomputable def ec60404_2604_1_2335 :
    Nat :=
  ec60404_2604_1_1916 ec60404_2604_1_1419

@[reducible] noncomputable def ec60404_2604_1_2336 :
    Nat :=
  ec60404_2604_1_1920 ec60404_2604_1_1419

@[reducible] noncomputable def ec60404_2604_1_2337 :
    Nat :=
  Nat.add ec60404_2604_1_1781 ec60404_2604_1_1632

@[reducible] noncomputable def ec60404_2604_1_2338 :
    Nat :=
  Nat.mul (Nat.succ (nat_lit 214993541798707706493840863630131199)) ec60404_2604_1_2317

@[reducible] noncomputable def ec60404_2604_1_2339 :
    Nat :=
  ec60404_2604_1_25 ec60404_2604_1_2326

@[reducible] noncomputable def ec60404_2604_1_2341 :
    Nat :=
  Nat.add ec60404_2604_1_1927 ec60404_2604_1_1435

@[reducible] noncomputable def ec60404_2604_1_2342 :
    Nat :=
  ec60404_2604_1_1946 ec60404_2604_1_1451

@[reducible] noncomputable def ec60404_2604_1_2343 :
    Nat :=
  ec60404_2604_1_1920 ec60404_2604_1_1495

@[reducible] noncomputable def ec60404_2604_1_2344 :
    Nat :=
  Nat.add ec60404_2604_1_1501 ec60404_2604_1_1900

@[reducible] noncomputable def ec60404_2604_1_2345 :
    Nat :=
  ec60404_2604_1_2179 ec60404_2604_1_951

@[reducible] noncomputable def ec60404_2604_1_2346 :
    Nat :=
  ec60404_2604_1_1916 ec60404_2604_1_1495

@[reducible] noncomputable def ec60404_2604_1_2347 :
    Nat :=
  ec60404_2604_1_2178 ec60404_2604_1_951

@[reducible] noncomputable def ec60404_2604_1_2348 :
    Nat :=
  Nat.add ec60404_2604_1_1436 ec60404_2604_1_1926

@[reducible] noncomputable def ec60404_2604_1_2349 :
    Nat :=
  ec60404_2604_1_1945 ec60404_2604_1_1451

@[reducible] noncomputable def ec60404_2604_1_2350 :
    Nat :=
  Nat.mul (nat_lit 65536) ec60404_2604_1_2330

@[reducible] noncomputable def ec60404_2604_1_2351 :
    Nat :=
  Nat.add ec60404_2604_1_1881 ec60404_2604_1_1535

@[reducible] noncomputable def ec60404_2604_1_2352 :
    Nat :=
  Nat.add ec60404_2604_1_1707 ec60404_2604_1_1768

@[reducible] noncomputable def ec60404_2604_1_2353 :
    Nat :=
  Nat.mul (Nat.succ (nat_lit 4056481920730334084775706361855999)) ec60404_2604_1_2337

@[reducible] noncomputable def ec60404_2604_1_2354 :
    Nat :=
  Nat.add ec60404_2604_1_1804 ec60404_2604_1_1678

@[reducible] noncomputable def ec60404_2604_1_2355 :
    Nat :=
  ec60404_2604_1_2179 ec60404_2604_1_977

@[reducible] noncomputable def ec60404_2604_1_2356 :
    Nat :=
  ec60404_2604_1_2178 ec60404_2604_1_977

@[reducible] noncomputable def ec60404_2604_1_2357 :
    Nat :=
  ec60404_2604_1_1920 ec60404_2604_1_1532

@[reducible] noncomputable def ec60404_2604_1_2358 :
    Nat :=
  Nat.add ec60404_2604_1_1270 ec60404_2604_1_2054

@[reducible] noncomputable def ec60404_2604_1_2359 :
    Nat :=
  Nat.add ec60404_2604_1_1938 ec60404_2604_1_1492

@[reducible] noncomputable def ec60404_2604_1_2360 :
    Nat :=
  ec60404_2604_1_1945 ec60404_2604_1_1482

@[reducible] noncomputable def ec60404_2604_1_2361 :
    Nat :=
  Nat.add ec60404_2604_1_1915 ec60404_2604_1_1535

@[reducible] noncomputable def ec60404_2604_1_2362 :
    Nat :=
  ec60404_2604_1_1916 ec60404_2604_1_1532

@[reducible] noncomputable def ec60404_2604_1_2363 :
    Nat :=
  Nat.mul (nat_lit 256) ec60404_2604_1_2346

@[reducible] noncomputable def ec60404_2604_1_2364 :
    Nat :=
  Nat.add ec60404_2604_1_1675 ec60404_2604_1_1814

@[reducible] noncomputable def ec60404_2604_1_2365 :
    Nat :=
  Nat.add ec60404_2604_1_1669 ec60404_2604_1_1824

@[reducible] noncomputable def ec60404_2604_1_2366 :
    Nat :=
  ec60404_2604_1_1946 ec60404_2604_1_1482

@[reducible] noncomputable def ec60404_2604_1_2367 :
    Nat :=
  Nat.add ec60404_2604_1_1642 ec60404_2604_1_1847

@[reducible] noncomputable def ec60404_2604_1_2368 :
    Nat :=
  Nat.add ec60404_2604_1_1921 ec60404_2604_1_1510

@[reducible] noncomputable def ec60404_2604_1_2369 :
    Nat :=
  ec60404_2604_1_5 ec60404_2604_1_2348

@[reducible] noncomputable def ec60404_2604_1_2370 :
    Nat → Nat :=
  Nat.add ec60404_2604_1_2360

@[reducible] noncomputable def ec60404_2604_1_2371 :
    Nat :=
  ec60404_2604_1_2179 ec60404_2604_1_1034

@[reducible] noncomputable def ec60404_2604_1_2372 :
    Nat :=
  ec60404_2604_1_1920 ec60404_2604_1_1556

@[reducible] noncomputable def ec60404_2604_1_2373 :
    Nat :=
  Nat.add ec60404_2604_1_1709 ec60404_2604_1_1799

@[reducible] noncomputable def ec60404_2604_1_2374 :
    Nat :=
  Nat.add ec60404_2604_1_1502 ec60404_2604_1_1957

@[reducible] noncomputable def ec60404_2604_1_2375 :
    Nat :=
  ec60404_2604_1_2178 ec60404_2604_1_1034

@[reducible] noncomputable def ec60404_2604_1_2376 :
    Nat :=
  Nat.mul (nat_lit 65536) ec60404_2604_1_2366

@[reducible] noncomputable def ec60404_2604_1_2377 :
    Nat :=
  ec60404_2604_1_1916 ec60404_2604_1_1556

@[reducible] noncomputable def ec60404_2604_1_2378 :
    Nat :=
  Nat.add ec60404_2604_1_1810 ec60404_2604_1_1697

@[reducible] noncomputable def ec60404_2604_1_2379 :
    Nat :=
  Nat.add ec60404_2604_1_1764 ec60404_2604_1_1790

@[reducible] noncomputable def ec60404_2604_1_2380 :
    Nat :=
  Nat.add ec60404_2604_1_1883 ec60404_2604_1_1600

@[reducible] noncomputable def ec60404_2604_1_2381 :
    Nat :=
  Nat.add ec60404_2604_1_2101 ec60404_2604_1_1217

@[reducible] noncomputable def ec60404_2604_1_2382 :
    Nat :=
  ec60404_2604_1_1945 ec60404_2604_1_1533

@[reducible] noncomputable def ec60404_2604_1_2383 :
    Nat :=
  ec60404_2604_1_106 ec60404_2604_1_2359

@[reducible] noncomputable def ec60404_2604_1_2384 :
    Nat :=
  ec60404_2604_1_15 ec60404_2604_1_2365

@[reducible] noncomputable def ec60404_2604_1_2385 :
    Nat :=
  ec60404_2604_1_106 ec60404_2604_1_2358

@[reducible] noncomputable def ec60404_2604_1_2386 :
    Nat :=
  Nat.mul (Nat.succ (nat_lit 147573952589676412927)) ec60404_2604_1_2364

@[reducible] noncomputable def ec60404_2604_1_2387 :
    Nat :=
  Nat.mul (Nat.succ (nat_lit 61897001964269013744956211199)) ec60404_2604_1_2354

@[reducible] noncomputable def ec60404_2604_1_2388 :
    Nat :=
  ec60404_2604_1_1946 ec60404_2604_1_1569

@[reducible] noncomputable def ec60404_2604_1_2389 :
    Nat :=
  Nat.add ec60404_2604_1_1817 ec60404_2604_1_1762

@[reducible] noncomputable def ec60404_2604_1_2390 :
    Nat :=
  ec60404_2604_1_2178 ec60404_2604_1_1094

@[reducible] noncomputable def ec60404_2604_1_2391 :
    Nat :=
  ec60404_2604_1_2179 ec60404_2604_1_1094

@[reducible] noncomputable def ec60404_2604_1_2396 :
    Nat :=
  ec60404_2604_1_1920 ec60404_2604_1_1616

@[reducible] noncomputable def ec60404_2604_1_2397 :
    Nat :=
  Nat.add ec60404_2604_1_1692 ec60404_2604_1_1837

@[reducible] noncomputable def ec60404_2604_1_2398 :
    Nat :=
  ec60404_2604_1_1916 ec60404_2604_1_1616

@[reducible] noncomputable def ec60404_2604_1_2399 :
    Nat :=
  Nat.add ec60404_2604_1_1869 ec60404_2604_1_1671

@[reducible] noncomputable def ec60404_2604_1_2400 :
    Nat :=
  ec60404_2604_1_1945 ec60404_2604_1_1569

@[reducible] noncomputable def ec60404_2604_1_2401 :
    Nat :=
  Nat.add ec60404_2604_1_1751 ec60404_2604_1_1816

@[reducible] noncomputable def ec60404_2604_1_2402 :
    Nat :=
  ec60404_2604_1_0 ec60404_2604_1_2379

@[reducible] noncomputable def ec60404_2604_1_2403 :
    Nat :=
  ec60404_2604_1_33 ec60404_2604_1_2373

@[reducible] noncomputable def ec60404_2604_1_2404 :
    Nat :=
  ec60404_2604_1_106 ec60404_2604_1_2381

@[reducible] noncomputable def ec60404_2604_1_2405 :
    Nat :=
  ec60404_2604_1_106 ec60404_2604_1_2374

@[reducible] noncomputable def ec60404_2604_1_2407 :
    Nat :=
  ec60404_2604_1_1916 ec60404_2604_1_1648

@[reducible] noncomputable def ec60404_2604_1_2408 :
    Nat :=
  ec60404_2604_1_1945 ec60404_2604_1_1594

@[reducible] noncomputable def ec60404_2604_1_2409 :
    Nat :=
  ec60404_2604_1_1920 ec60404_2604_1_1648

@[reducible] noncomputable def ec60404_2604_1_2410 :
    Nat :=
  Nat.add ec60404_2604_1_2000 ec60404_2604_1_1505

@[reducible] noncomputable def ec60404_2604_1_2411 :
    Nat :=
  ec60404_2604_1_2179 ec60404_2604_1_1118

@[reducible] noncomputable def ec60404_2604_1_2412 :
    Nat :=
  ec60404_2604_1_2178 ec60404_2604_1_1118

@[reducible] noncomputable def ec60404_2604_1_2413 :
    Nat :=
  Nat.add ec60404_2604_1_1805 ec60404_2604_1_1772

@[reducible] noncomputable def ec60404_2604_1_2414 :
    Nat :=
  Nat.add ec60404_2604_1_1808 ec60404_2604_1_1786

@[reducible] noncomputable def ec60404_2604_1_2415 :
    Nat :=
  ec60404_2604_1_1946 ec60404_2604_1_1594

@[reducible] noncomputable def ec60404_2604_1_2416 :
    Nat :=
  Nat.add ec60404_2604_1_1992 ec60404_2604_1_1535

@[reducible] noncomputable def ec60404_2604_1_2417 :
    Nat :=
  ec60404_2604_1_85 ec60404_2604_1_2389

@[reducible] noncomputable def ec60404_2604_1_2418 :
    Nat :=
  Nat.mul (Nat.succ (nat_lit 7378697629483820646374)) ec60404_2604_1_2401

@[reducible] noncomputable def ec60404_2604_1_2419 :
    Nat :=
  ec60404_2604_1_106 ec60404_2604_1_2399

@[reducible] noncomputable def ec60404_2604_1_2420 :
    Nat :=
  ec60404_2604_1_1920 ec60404_2604_1_1672

@[reducible] noncomputable def ec60404_2604_1_2421 :
    Nat :=
  ec60404_2604_1_2179 ec60404_2604_1_1170

@[reducible] noncomputable def ec60404_2604_1_2422 :
    Nat :=
  ec60404_2604_1_1916 ec60404_2604_1_1672

@[reducible] noncomputable def ec60404_2604_1_2423 :
    Nat :=
  ec60404_2604_1_1946 ec60404_2604_1_1649

@[reducible] noncomputable def ec60404_2604_1_2424 :
    Nat :=
  ec60404_2604_1_1945 ec60404_2604_1_1649

@[reducible] noncomputable def ec60404_2604_1_2425 :
    Nat :=
  Nat.add ec60404_2604_1_1405 ec60404_2604_1_2061

@[reducible] noncomputable def ec60404_2604_1_2426 :
    Nat :=
  Nat.mul (nat_lit 65536) ec60404_2604_1_2411

@[reducible] noncomputable def ec60404_2604_1_2427 :
    Nat :=
  Nat.add ec60404_2604_1_1877 ec60404_2604_1_1687

@[reducible] noncomputable def ec60404_2604_1_2428 :
    Nat :=
  ec60404_2604_1_2178 ec60404_2604_1_1170

@[reducible] noncomputable def ec60404_2604_1_2429 :
    Nat :=
  Nat.add ec60404_2604_1_1797 ec60404_2604_1_1830

@[reducible] noncomputable def ec60404_2604_1_2430 :
    Nat :=
  Nat.add ec60404_2604_1_1796 ec60404_2604_1_1850

@[reducible] noncomputable def ec60404_2604_1_2431 :
    Nat :=
  Nat.add ec60404_2604_1_1969 ec60404_2604_1_1581

@[reducible] noncomputable def ec60404_2604_1_2432 :
    Nat :=
  ec60404_2604_1_0 ec60404_2604_1_2414

@[reducible] noncomputable def ec60404_2604_1_2433 :
    Nat :=
  ec60404_2604_1_106 ec60404_2604_1_2413

@[reducible] noncomputable def ec60404_2604_1_2434 :
    Nat :=
  Nat.add ec60404_2604_1_1807 ec60404_2604_1_1841

@[reducible] noncomputable def ec60404_2604_1_2435 :
    Nat :=
  Nat.add ec60404_2604_1_1930 ec60404_2604_1_1661

@[reducible] noncomputable def ec60404_2604_1_2436 :
    Nat :=
  ec60404_2604_1_2178 ec60404_2604_1_1205

@[reducible] noncomputable def ec60404_2604_1_2437 :
    Nat :=
  ec60404_2604_1_2179 ec60404_2604_1_1205

@[reducible] noncomputable def ec60404_2604_1_2438 :
    Nat :=
  Nat.add ec60404_2604_1_1839 ec60404_2604_1_1821

@[reducible] noncomputable def ec60404_2604_1_2439 :
    Nat :=
  Nat.add ec60404_2604_1_1718 ec60404_2604_1_1907

@[reducible] noncomputable def ec60404_2604_1_2440 :
    Nat :=
  ec60404_2604_1_1916 ec60404_2604_1_1700

@[reducible] noncomputable def ec60404_2604_1_2441 :
    Nat :=
  Nat.add ec60404_2604_1_1987 ec60404_2604_1_1591

@[reducible] noncomputable def ec60404_2604_1_2442 :
    Nat :=
  Nat.add ec60404_2604_1_1545 ec60404_2604_1_2017

@[reducible] noncomputable def ec60404_2604_1_2443 :
    Nat :=
  Nat.add ec60404_2604_1_1893 ec60404_2604_1_1761

@[reducible] noncomputable def ec60404_2604_1_2444 :
    Nat :=
  ec60404_2604_1_1946 ec60404_2604_1_1660

@[reducible] noncomputable def ec60404_2604_1_2445 :
    Nat :=
  Nat.add ec60404_2604_1_1902 ec60404_2604_1_1704

@[reducible] noncomputable def ec60404_2604_1_2446 :
    Nat :=
  Nat.add ec60404_2604_1_1774 ec60404_2604_1_1860

@[reducible] noncomputable def ec60404_2604_1_2447 :
    Nat :=
  ec60404_2604_1_1920 ec60404_2604_1_1700

@[reducible] noncomputable def ec60404_2604_1_2448 :
    Nat :=
  ec60404_2604_1_1945 ec60404_2604_1_1660

@[reducible] noncomputable def ec60404_2604_1_2449 :
    Nat :=
  ec60404_2604_1_106 ec60404_2604_1_2430

@[reducible] noncomputable def ec60404_2604_1_2450 :
    Nat :=
  ec60404_2604_1_1946 ec60404_2604_1_1711

@[reducible] noncomputable def ec60404_2604_1_2451 :
    Nat :=
  Nat.add ec60404_2604_1_1962 ec60404_2604_1_1676

@[reducible] noncomputable def ec60404_2604_1_2452 :
    Nat :=
  ec60404_2604_1_1916 ec60404_2604_1_1752

@[reducible] noncomputable def ec60404_2604_1_2453 :
    Nat :=
  Nat.add ec60404_2604_1_1757 ec60404_2604_1_1911

@[reducible] noncomputable def ec60404_2604_1_2454 :
    Nat :=
  ec60404_2604_1_1920 ec60404_2604_1_1752

@[reducible] noncomputable def ec60404_2604_1_2455 :
    Nat :=
  ec60404_2604_1_1945 ec60404_2604_1_1711

@[reducible] noncomputable def ec60404_2604_1_2456 :
    Nat :=
  ec60404_2604_1_1620 ec60404_2604_1_2006

@[reducible] noncomputable def ec60404_2604_1_2457 :
    Nat :=
  ec60404_2604_1_2179 ec60404_2604_1_1248

@[reducible] noncomputable def ec60404_2604_1_2458 :
    Nat :=
  ec60404_2604_1_2178 ec60404_2604_1_1248

@[reducible] noncomputable def ec60404_2604_1_2459 :
    Nat :=
  Nat.mul (Nat.succ (nat_lit 13437096362419231655865053976985599)) ec60404_2604_1_2439

@[reducible] noncomputable def ec60404_2604_1_2460 :
    Nat :=
  ec60404_2604_1_74 ec60404_2604_1_2442

@[reducible] noncomputable def ec60404_2604_1_2461 :
    Nat :=
  ec60404_2604_1_97 ec60404_2604_1_2446

@[reducible] noncomputable def ec60404_2604_1_2462 :
    Nat :=
  ec60404_2604_1_0 ec60404_2604_1_2438

@[reducible] noncomputable def ec60404_2604_1_2463 :
    Nat :=
  ec60404_2604_1_106 ec60404_2604_1_2441

@[reducible] noncomputable def ec60404_2604_1_2464 :
    Nat :=
  ec60404_2604_1_1945 ec60404_2604_1_1756

@[reducible] noncomputable def ec60404_2604_1_2465 :
    Nat :=
  Nat.add ec60404_2604_1_1852 ec60404_2604_1_1863

@[reducible] noncomputable def ec60404_2604_1_2466 :
    Nat :=
  ec60404_2604_1_1920 ec60404_2604_1_1775

@[reducible] noncomputable def ec60404_2604_1_2467 :
    Nat :=
  Nat.add ec60404_2604_1_1666 ec60404_2604_1_1970

@[reducible] noncomputable def ec60404_2604_1_2468 :
    Nat :=
  Nat.mul (nat_lit 65536) ec60404_2604_1_2457

@[reducible] noncomputable def ec60404_2604_1_2469 :
    Nat :=
  ec60404_2604_1_2179 ec60404_2604_1_1278

@[reducible] noncomputable def ec60404_2604_1_2470 :
    Nat :=
  ec60404_2604_1_1946 ec60404_2604_1_1756

@[reducible] noncomputable def ec60404_2604_1_2471 :
    Nat :=
  ec60404_2604_1_2178 ec60404_2604_1_1278

@[reducible] noncomputable def ec60404_2604_1_2472 :
    Nat :=
  Nat.add ec60404_2604_1_1713 ec60404_2604_1_1954

@[reducible] noncomputable def ec60404_2604_1_2473 :
    Nat :=
  Nat.add ec60404_2604_1_1853 ec60404_2604_1_1870

@[reducible] noncomputable def ec60404_2604_1_2474 :
    Nat :=
  ec60404_2604_1_1916 ec60404_2604_1_1775

@[reducible] noncomputable def ec60404_2604_1_2475 :
    Nat :=
  Nat.mul (Nat.succ (nat_lit 14089816755320105124212559937831698431999)) ec60404_2604_1_2453

@[reducible] noncomputable def ec60404_2604_1_2476 :
    Nat :=
  ec60404_2604_1_1946 ec60404_2604_1_1777

@[reducible] noncomputable def ec60404_2604_1_2477 :
    Nat :=
  Nat.add ec60404_2604_1_1803 ec60404_2604_1_1913

@[reducible] noncomputable def ec60404_2604_1_2478 :
    Nat :=
  Nat.add ec60404_2604_1_1568 ec60404_2604_1_2074

@[reducible] noncomputable def ec60404_2604_1_2479 :
    Nat :=
  ec60404_2604_1_1916 ec60404_2604_1_1802

@[reducible] noncomputable def ec60404_2604_1_2480 :
    Nat :=
  Nat.add ec60404_2604_1_1565 ec60404_2604_1_2064

@[reducible] noncomputable def ec60404_2604_1_2481 :
    Nat :=
  ec60404_2604_1_1920 ec60404_2604_1_1802

@[reducible] noncomputable def ec60404_2604_1_2482 :
    Nat :=
  ec60404_2604_1_2178 ec60404_2604_1_1304

@[reducible] noncomputable def ec60404_2604_1_2483 :
    Nat :=
  ec60404_2604_1_1945 ec60404_2604_1_1777

@[reducible] noncomputable def ec60404_2604_1_2484 :
    Nat :=
  ec60404_2604_1_2179 ec60404_2604_1_1304

@[reducible] noncomputable def ec60404_2604_1_2485 :
    Nat :=
  ec60404_2604_1_38 ec60404_2604_1_2467

@[reducible] noncomputable def ec60404_2604_1_2486 :
    Nat :=
  ec60404_2604_1_57 ec60404_2604_1_2472

@[reducible] noncomputable def ec60404_2604_1_2487 :
    Nat :=
  ec60404_2604_1_24 ec60404_2604_1_2473

@[reducible] noncomputable def ec60404_2604_1_2488 :
    Nat :=
  ec60404_2604_1_1945 ec60404_2604_1_1812

@[reducible] noncomputable def ec60404_2604_1_2489 :
    Nat :=
  ec60404_2604_1_1916 ec60404_2604_1_1855

@[reducible] noncomputable def ec60404_2604_1_2490 :
    Nat :=
  ec60404_2604_1_1920 ec60404_2604_1_1855

@[reducible] noncomputable def ec60404_2604_1_2491 :
    Nat :=
  ec60404_2604_1_2178 ec60404_2604_1_1358

@[reducible] noncomputable def ec60404_2604_1_2492 :
    Nat :=
  Nat.add ec60404_2604_1_2005 ec60404_2604_1_1687

@[reducible] noncomputable def ec60404_2604_1_2493 :
    Nat :=
  ec60404_2604_1_2179 ec60404_2604_1_1358

@[reducible] noncomputable def ec60404_2604_1_2494 :
    Nat :=
  ec60404_2604_1_1946 ec60404_2604_1_1812

@[reducible] noncomputable def ec60404_2604_1_2495 :
    Nat :=
  Nat.mul (nat_lit 65536) ec60404_2604_1_2484

@[reducible] noncomputable def ec60404_2604_1_2496 :
    Nat :=
  ec60404_2604_1_15 ec60404_2604_1_2477

@[reducible] noncomputable def ec60404_2604_1_2497 :
    Nat :=
  ec60404_2604_1_13 ec60404_2604_1_2480

@[reducible] noncomputable def ec60404_2604_1_2498 :
    Nat :=
  ec60404_2604_1_3 ec60404_2604_1_2478

@[reducible] noncomputable def ec60404_2604_1_2499 :
    Nat :=
  ec60404_2604_1_1916 ec60404_2604_1_1867

@[reducible] noncomputable def ec60404_2604_1_2500 :
    Nat :=
  ec60404_2604_1_1945 ec60404_2604_1_1834

@[reducible] noncomputable def ec60404_2604_1_2501 :
    Nat :=
  ec60404_2604_1_2178 ec60404_2604_1_1374

@[reducible] noncomputable def ec60404_2604_1_2502 :
    Nat :=
  ec60404_2604_1_2179 ec60404_2604_1_1374

@[reducible] noncomputable def ec60404_2604_1_2503 :
    Nat :=
  Nat.add ec60404_2604_1_1928 ec60404_2604_1_1849

@[reducible] noncomputable def ec60404_2604_1_2504 :
    Nat :=
  ec60404_2604_1_1920 ec60404_2604_1_1867

@[reducible] noncomputable def ec60404_2604_1_2505 :
    Nat :=
  Nat.add ec60404_2604_1_1428 ec60404_2604_1_2147

@[reducible] noncomputable def ec60404_2604_1_2506 :
    Nat :=
  ec60404_2604_1_1946 ec60404_2604_1_1834

@[reducible] noncomputable def ec60404_2604_1_2507 :
    Nat :=
  Nat.add ec60404_2604_1_2002 ec60404_2604_1_1761

@[reducible] noncomputable def ec60404_2604_1_2508 :
    Nat :=
  Nat.mul (nat_lit 65536) ec60404_2604_1_2489

@[reducible] noncomputable def ec60404_2604_1_2509 :
    Nat :=
  ec60404_2604_1_1945 ec60404_2604_1_1858

@[reducible] noncomputable def ec60404_2604_1_2510 :
    Nat :=
  ec60404_2604_1_1946 ec60404_2604_1_1858

@[reducible] noncomputable def ec60404_2604_1_2511 :
    Nat :=
  ec60404_2604_1_1920 ec60404_2604_1_1884

@[reducible] noncomputable def ec60404_2604_1_2512 :
    Nat :=
  Nat.add ec60404_2604_1_2038 ec60404_2604_1_1746

@[reducible] noncomputable def ec60404_2604_1_2513 :
    Nat :=
  Nat.add ec60404_2604_1_1914 ec60404_2604_1_1878

@[reducible] noncomputable def ec60404_2604_1_2514 :
    Nat :=
  ec60404_2604_1_1916 ec60404_2604_1_1884

@[reducible] noncomputable def ec60404_2604_1_2515 :
    Nat :=
  Nat.add ec60404_2604_1_2051 ec60404_2604_1_1687

@[reducible] noncomputable def ec60404_2604_1_2516 :
    Nat :=
  ec60404_2604_1_2178 ec60404_2604_1_1444

@[reducible] noncomputable def ec60404_2604_1_2517 :
    Nat :=
  Nat.add ec60404_2604_1_1866 ec60404_2604_1_1933

@[reducible] noncomputable def ec60404_2604_1_2518 :
    Nat :=
  Nat.add ec60404_2604_1_1644 ec60404_2604_1_2089

@[reducible] noncomputable def ec60404_2604_1_2519 :
    Nat :=
  Nat.add ec60404_2604_1_1806 ec60404_2604_1_1983

@[reducible] noncomputable def ec60404_2604_1_2520 :
    Nat :=
  ec60404_2604_1_2179 ec60404_2604_1_1444

@[reducible] noncomputable def ec60404_2604_1_2523 :
    Nat :=
  ec60404_2604_1_5 ec60404_2604_1_2503

@[reducible] noncomputable def ec60404_2604_1_2524 :
    Nat :=
  ec60404_2604_1_2179 ec60404_2604_1_1491

@[reducible] noncomputable def ec60404_2604_1_2525 :
    Nat :=
  ec60404_2604_1_1945 ec60404_2604_1_1888

@[reducible] noncomputable def ec60404_2604_1_2526 :
    Nat :=
  Nat.mul (nat_lit 4) ec60404_2604_1_2520

@[reducible] noncomputable def ec60404_2604_1_2527 :
    Nat :=
  Nat.add ec60404_2604_1_2044 ec60404_2604_1_1761

@[reducible] noncomputable def ec60404_2604_1_2528 :
    Nat :=
  Nat.mul (nat_lit 65536) ec60404_2604_1_2510

@[reducible] noncomputable def ec60404_2604_1_2529 :
    Nat :=
  ec60404_2604_1_1946 ec60404_2604_1_1888

@[reducible] noncomputable def ec60404_2604_1_2530 :
    Nat :=
  ec60404_2604_1_2178 ec60404_2604_1_1491

@[reducible] noncomputable def ec60404_2604_1_2531 :
    Nat :=
  ec60404_2604_1_32 ec60404_2604_1_2512

@[reducible] noncomputable def ec60404_2604_1_2532 :
    Nat :=
  Nat.mul (Nat.succ (nat_lit 694681599)) ec60404_2604_1_2518

@[reducible] noncomputable def ec60404_2604_1_2533 :
    Nat :=
  ec60404_2604_1_24 ec60404_2604_1_2517

@[reducible] noncomputable def ec60404_2604_1_2534 :
    Nat :=
  Nat.add ec60404_2604_1_2020 ec60404_2604_1_1815

@[reducible] noncomputable def ec60404_2604_1_2535 :
    Nat :=
  Nat.add ec60404_2604_1_1908 ec60404_2604_1_1936

@[reducible] noncomputable def ec60404_2604_1_2536 :
    Nat :=
  Nat.mul (nat_lit 1048576) ec60404_2604_1_2524

@[reducible] noncomputable def ec60404_2604_1_2537 :
    Nat :=
  Nat.add ec60404_2604_1_2030 ec60404_2604_1_1823

@[reducible] noncomputable def ec60404_2604_1_2538 :
    Nat :=
  ec60404_2604_1_1945 ec60404_2604_1_1904

@[reducible] noncomputable def ec60404_2604_1_2539 :
    Nat :=
  Nat.add ec60404_2604_1_2037 ec60404_2604_1_1816

@[reducible] noncomputable def ec60404_2604_1_2540 :
    Nat :=
  Nat.add ec60404_2604_1_1903 ec60404_2604_1_1934

@[reducible] noncomputable def ec60404_2604_1_2541 :
    Nat :=
  ec60404_2604_1_1946 ec60404_2604_1_1904

@[reducible] noncomputable def ec60404_2604_1_2542 :
    Nat :=
  ec60404_2604_1_2178 ec60404_2604_1_1511

@[reducible] noncomputable def ec60404_2604_1_2543 :
    Nat :=
  ec60404_2604_1_2179 ec60404_2604_1_1511

@[reducible] noncomputable def ec60404_2604_1_2544 :
    Nat :=
  Nat.add ec60404_2604_1_1993 ec60404_2604_1_1857

@[reducible] noncomputable def ec60404_2604_1_2545 :
    Nat :=
  Nat.add ec60404_2604_1_1971 ec60404_2604_1_1868

@[reducible] noncomputable def ec60404_2604_1_2546 :
    Nat :=
  Nat.add ec60404_2604_1_2076 ec60404_2604_1_1745

@[reducible] noncomputable def ec60404_2604_1_2547 :
    Nat :=
  Nat.add ec60404_2604_1_1552 ec60404_2604_1_2182

@[reducible] noncomputable def ec60404_2604_1_2548 :
    Nat :=
  Nat.add ec60404_2604_1_1766 ec60404_2604_1_2090

@[reducible] noncomputable def ec60404_2604_1_2549 :
    Nat :=
  ec60404_2604_1_2179 ec60404_2604_1_1572

@[reducible] noncomputable def ec60404_2604_1_2550 :
    Nat :=
  ec60404_2604_1_2178 ec60404_2604_1_1572

@[reducible] noncomputable def ec60404_2604_1_2551 :
    Nat :=
  Nat.add ec60404_2604_1_2107 ec60404_2604_1_1687

@[reducible] noncomputable def ec60404_2604_1_2552 :
    Nat :=
  ec60404_2604_1_14 ec60404_2604_1_2540

@[reducible] noncomputable def ec60404_2604_1_2553 :
    Nat :=
  ec60404_2604_1_0 ec60404_2604_1_2546

@[reducible] noncomputable def ec60404_2604_1_2554 :
    Nat :=
  ec60404_2604_1_101 ec60404_2604_1_2535

@[reducible] noncomputable def ec60404_2604_1_2555 :
    Nat :=
  ec60404_2604_1_87 ec60404_2604_1_2545

@[reducible] noncomputable def ec60404_2604_1_2556 :
    Nat :=
  ec60404_2604_1_0 ec60404_2604_1_2539

@[reducible] noncomputable def ec60404_2604_1_2557 :
    Nat :=
  ec60404_2604_1_0 ec60404_2604_1_2544

@[reducible] noncomputable def ec60404_2604_1_2558 :
    Nat :=
  Nat.add ec60404_2604_1_2070 ec60404_2604_1_1819

@[reducible] noncomputable def ec60404_2604_1_2559 :
    Nat :=
  Nat.add ec60404_2604_1_2067 ec60404_2604_1_1809

@[reducible] noncomputable def ec60404_2604_1_2560 :
    Nat :=
  Nat.add ec60404_2604_1_1658 ec60404_2604_1_2142

@[reducible] noncomputable def ec60404_2604_1_2561 :
    Nat :=
  ec60404_2604_1_2179 ec60404_2604_1_1605

@[reducible] noncomputable def ec60404_2604_1_2562 :
    Nat :=
  ec60404_2604_1_2178 ec60404_2604_1_1605

@[reducible] noncomputable def ec60404_2604_1_2563 :
    Nat :=
  Nat.add ec60404_2604_1_2100 ec60404_2604_1_1761

@[reducible] noncomputable def ec60404_2604_1_2564 :
    Nat :=
  Nat.add ec60404_2604_1_1773 ec60404_2604_1_2095

@[reducible] noncomputable def ec60404_2604_1_2565 :
    Nat :=
  ec60404_2604_1_32 ec60404_2604_1_2548

@[reducible] noncomputable def ec60404_2604_1_2566 :
    Nat :=
  Nat.add ec60404_2604_1_1662 ec60404_2604_1_2143

@[reducible] noncomputable def ec60404_2604_1_2567 :
    Nat :=
  ec60404_2604_1_2179 ec60404_2604_1_1650

@[reducible] noncomputable def ec60404_2604_1_2568 :
    Nat :=
  ec60404_2604_1_2178 ec60404_2604_1_1650

@[reducible] noncomputable def ec60404_2604_1_2569 :
    Nat :=
  Nat.mul (nat_lit 65536) ec60404_2604_1_2561

@[reducible] noncomputable def ec60404_2604_1_2570 :
    Nat :=
  Nat.mul (Nat.succ (nat_lit 4299870835974154129849157683249151)) ec60404_2604_1_2560

@[reducible] noncomputable def ec60404_2604_1_2571 :
    Nat :=
  Nat.add ec60404_2604_1_1953 ec60404_2604_1_1992

@[reducible] noncomputable def ec60404_2604_1_2572 :
    Nat :=
  ec60404_2604_1_2179 ec60404_2604_1_1659

@[reducible] noncomputable def ec60404_2604_1_2573 :
    Nat :=
  ec60404_2604_1_2178 ec60404_2604_1_1659

@[reducible] noncomputable def ec60404_2604_1_2574 :
    Nat :=
  Nat.add ec60404_2604_1_1645 ec60404_2604_1_2194

@[reducible] noncomputable def ec60404_2604_1_2575 :
    Nat :=
  Nat.add ec60404_2604_1_1994 ec60404_2604_1_1956

@[reducible] noncomputable def ec60404_2604_1_2576 :
    Nat :=
  Nat.add ec60404_2604_1_1887 ec60404_2604_1_2057

@[reducible] noncomputable def ec60404_2604_1_2577 :
    Nat :=
  ec60404_2604_1_39 ec60404_2604_1_2566

@[reducible] noncomputable def ec60404_2604_1_2579 :
    Nat :=
  Nat.add ec60404_2604_1_2256 ec60404_2604_1_1576

@[reducible] noncomputable def ec60404_2604_1_2580 :
    Nat :=
  Nat.add ec60404_2604_1_2167 ec60404_2604_1_1687

@[reducible] noncomputable def ec60404_2604_1_2581 :
    Nat :=
  Nat.add ec60404_2604_1_1937 ec60404_2604_1_2033

@[reducible] noncomputable def ec60404_2604_1_2582 :
    Nat :=
  Nat.add ec60404_2604_1_2035 ec60404_2604_1_1922

@[reducible] noncomputable def ec60404_2604_1_2583 :
    Nat :=
  ec60404_2604_1_2179 ec60404_2604_1_1685

@[reducible] noncomputable def ec60404_2604_1_2584 :
    Nat :=
  Nat.add ec60404_2604_1_2293 ec60404_2604_1_1488

@[reducible] noncomputable def ec60404_2604_1_2585 :
    Nat :=
  Nat.add ec60404_2604_1_1558 ec60404_2604_1_2247

@[reducible] noncomputable def ec60404_2604_1_2586 :
    Nat :=
  Nat.add ec60404_2604_1_1721 ec60404_2604_1_2166

@[reducible] noncomputable def ec60404_2604_1_2587 :
    Nat :=
  Nat.add ec60404_2604_1_1725 ec60404_2604_1_2164

@[reducible] noncomputable def ec60404_2604_1_2588 :
    Nat :=
  ec60404_2604_1_2178 ec60404_2604_1_1685

@[reducible] noncomputable def ec60404_2604_1_2589 :
    Nat :=
  ec60404_2604_1_106 ec60404_2604_1_2574

@[reducible] noncomputable def ec60404_2604_1_2590 :
    Nat :=
  ec60404_2604_1_57 ec60404_2604_1_2571

@[reducible] noncomputable def ec60404_2604_1_2591 :
    Nat :=
  ec60404_2604_1_2179 ec60404_2604_1_1758

@[reducible] noncomputable def ec60404_2604_1_2592 :
    Nat :=
  Nat.add ec60404_2604_1_2207 ec60404_2604_1_1677

@[reducible] noncomputable def ec60404_2604_1_2593 :
    Nat :=
  Nat.add ec60404_2604_1_2003 ec60404_2604_1_1976

@[reducible] noncomputable def ec60404_2604_1_2594 :
    Nat :=
  Nat.add ec60404_2604_1_2026 ec60404_2604_1_1958

@[reducible] noncomputable def ec60404_2604_1_2595 :
    Nat :=
  Nat.add ec60404_2604_1_1947 ec60404_2604_1_2019

@[reducible] noncomputable def ec60404_2604_1_2596 :
    Nat :=
  Nat.add ec60404_2604_1_2165 ec60404_2604_1_1761

@[reducible] noncomputable def ec60404_2604_1_2597 :
    Nat :=
  ec60404_2604_1_2178 ec60404_2604_1_1758

@[reducible] noncomputable def ec60404_2604_1_2598 :
    Nat :=
  ec60404_2604_1_0 ec60404_2604_1_2584

@[reducible] noncomputable def ec60404_2604_1_2599 :
    Nat :=
  ec60404_2604_1_87 ec60404_2604_1_2586

@[reducible] noncomputable def ec60404_2604_1_2600 :
    Nat :=
  ec60404_2604_1_74 ec60404_2604_1_2582

@[reducible] noncomputable def ec60404_2604_1_2601 :
    Nat :=
  ec60404_2604_1_5 ec60404_2604_1_2579

@[reducible] noncomputable def ec60404_2604_1_2602 :
    Nat :=
  ec60404_2604_1_12 ec60404_2604_1_2587

@[reducible] noncomputable def ec60404_2604_1_2603 :
    Nat :=
  ec60404_2604_1_2178 ec60404_2604_1_1792

@[reducible] noncomputable def ec60404_2604_1_2604 :
    Nat :=
  Nat.add ec60404_2604_1_2048 ec60404_2604_1_1956

@[reducible] noncomputable def ec60404_2604_1_2605 :
    Nat :=
  ec60404_2604_1_1769 ec60404_2604_1_2198

@[reducible] noncomputable def ec60404_2604_1_2606 :
    Nat :=
  ec60404_2604_1_2179 ec60404_2604_1_1792

@[reducible] noncomputable def ec60404_2604_1_2607 :
    Nat :=
  Nat.mul (nat_lit 8) ec60404_2604_1_2591

@[reducible] noncomputable def ec60404_2604_1_2608 :
    Nat :=
  ec60404_2604_1_1771 ec60404_2604_1_2185

@[reducible] noncomputable def ec60404_2604_1_2609 :
    Nat :=
  Nat.mul (Nat.succ (nat_lit 168149907191606719858640223539377471488)) ec60404_2604_1_2594

@[reducible] noncomputable def ec60404_2604_1_2612 :
    Nat :=
  ec60404_2604_1_32 ec60404_2604_1_2592

@[reducible] noncomputable def ec60404_2604_1_2615 :
    Nat :=
  Nat.add ec60404_2604_1_2007 ec60404_2604_1_2027

@[reducible] noncomputable def ec60404_2604_1_2616 :
    Nat :=
  Nat.add ec60404_2604_1_2041 ec60404_2604_1_1977

@[reducible] noncomputable def ec60404_2604_1_2617 :
    Nat :=
  Nat.add ec60404_2604_1_1984 ec60404_2604_1_2043

@[reducible] noncomputable def ec60404_2604_1_2618 :
    Nat :=
  Nat.add ec60404_2604_1_2009 ec60404_2604_1_2022

@[reducible] noncomputable def ec60404_2604_1_2619 :
    Nat :=
  ec60404_2604_1_2179 ec60404_2604_1_1818

@[reducible] noncomputable def ec60404_2604_1_2620 :
    Nat :=
  ec60404_2604_1_2178 ec60404_2604_1_1818

@[reducible] noncomputable def ec60404_2604_1_2621 :
    Nat :=
  Nat.add ec60404_2604_1_1714 ec60404_2604_1_2226

@[reducible] noncomputable def ec60404_2604_1_2622 :
    Nat :=
  ec60404_2604_1_101 ec60404_2604_1_2608

@[reducible] noncomputable def ec60404_2604_1_2623 :
    Nat :=
  Nat.add ec60404_2604_1_2234 ec60404_2604_1_1733

@[reducible] noncomputable def ec60404_2604_1_2624 :
    Nat :=
  ec60404_2604_1_14 ec60404_2604_1_2605

@[reducible] noncomputable def ec60404_2604_1_2625 :
    Nat :=
  Nat.add ec60404_2604_1_1827 ec60404_2604_1_2193

@[reducible] noncomputable def ec60404_2604_1_2626 :
    Nat :=
  ec60404_2604_1_2179 ec60404_2604_1_1854

@[reducible] noncomputable def ec60404_2604_1_2627 :
    Nat :=
  ec60404_2604_1_2178 ec60404_2604_1_1854

@[reducible] noncomputable def ec60404_2604_1_2628 :
    Nat :=
  Nat.add ec60404_2604_1_1948 ec60404_2604_1_2085

@[reducible] noncomputable def ec60404_2604_1_2629 :
    Nat :=
  Nat.add ec60404_2604_1_2028 ec60404_2604_1_2031

@[reducible] noncomputable def ec60404_2604_1_2630 :
    Nat :=
  Nat.add ec60404_2604_1_1959 ec60404_2604_1_2091

@[reducible] noncomputable def ec60404_2604_1_2631 :
    Nat :=
  Nat.add ec60404_2604_1_1966 ec60404_2604_1_2093

@[reducible] noncomputable def ec60404_2604_1_2632 :
    Nat :=
  ec60404_2604_1_0 ec60404_2604_1_2621

@[reducible] noncomputable def ec60404_2604_1_2633 :
    Nat :=
  Nat.mul (Nat.succ (nat_lit 166156034774314940571778877014933505)) ec60404_2604_1_2616

@[reducible] noncomputable def ec60404_2604_1_2634 :
    Nat :=
  ec60404_2604_1_2178 ec60404_2604_1_1865

@[reducible] noncomputable def ec60404_2604_1_2635 :
    Nat :=
  Nat.add ec60404_2604_1_2068 ec60404_2604_1_2014

@[reducible] noncomputable def ec60404_2604_1_2636 :
    Nat :=
  Nat.add ec60404_2604_1_1633 ec60404_2604_1_2311

@[reducible] noncomputable def ec60404_2604_1_2637 :
    Nat :=
  Nat.add ec60404_2604_1_1446 ec60404_2604_1_2380

@[reducible] noncomputable def ec60404_2604_1_2638 :
    Nat :=
  ec60404_2604_1_2179 ec60404_2604_1_1865

@[reducible] noncomputable def ec60404_2604_1_2639 :
    Nat :=
  Nat.add ec60404_2604_1_2087 ec60404_2604_1_1976

@[reducible] noncomputable def ec60404_2604_1_2640 :
    Nat :=
  ec60404_2604_1_25 ec60404_2604_1_2625

@[reducible] noncomputable def ec60404_2604_1_2641 :
    Nat :=
  Nat.add ec60404_2604_1_1509 ec60404_2604_1_2368

@[reducible] noncomputable def ec60404_2604_1_2642 :
    Nat :=
  Nat.mul (Nat.succ (nat_lit 58405323283858431361075981778921078672221798399)) ec60404_2604_1_2628

@[reducible] noncomputable def ec60404_2604_1_2643 :
    Nat :=
  ec60404_2604_1_36 ec60404_2604_1_2631

@[reducible] noncomputable def ec60404_2604_1_2644 :
    Nat :=
  ec60404_2604_1_24 ec60404_2604_1_2630

@[reducible] noncomputable def ec60404_2604_1_2647 :
    Nat :=
  ec60404_2604_1_2178 ec60404_2604_1_1889

@[reducible] noncomputable def ec60404_2604_1_2648 :
    Nat :=
  ec60404_2604_1_2179 ec60404_2604_1_1889

@[reducible] noncomputable def ec60404_2604_1_2649 :
    Nat :=
  Nat.add ec60404_2604_1_2120 ec60404_2604_1_1965

@[reducible] noncomputable def ec60404_2604_1_2650 :
    Nat :=
  Nat.add ec60404_2604_1_1800 ec60404_2604_1_2232

@[reducible] noncomputable def ec60404_2604_1_2651 :
    Nat :=
  Nat.add ec60404_2604_1_2118 ec60404_2604_1_1963

@[reducible] noncomputable def ec60404_2604_1_2652 :
    Nat :=
  ec60404_2604_1_57 ec60404_2604_1_2636

@[reducible] noncomputable def ec60404_2604_1_2653 :
    Nat :=
  ec60404_2604_1_106 ec60404_2604_1_2637

@[reducible] noncomputable def ec60404_2604_1_2654 :
    Nat :=
  ec60404_2604_1_13 ec60404_2604_1_2635

@[reducible] noncomputable def ec60404_2604_1_2655 :
    Nat :=
  Nat.add ec60404_2604_1_1366 ec60404_2604_1_2425

@[reducible] noncomputable def ec60404_2604_1_2656 :
    Nat :=
  ec60404_2604_1_2179 ec60404_2604_1_1897

@[reducible] noncomputable def ec60404_2604_1_2657 :
    Nat :=
  Nat.add ec60404_2604_1_1820 ec60404_2604_1_2262

@[reducible] noncomputable def ec60404_2604_1_2658 :
    Nat :=
  Nat.add ec60404_2604_1_1844 ec60404_2604_1_2231

@[reducible] noncomputable def ec60404_2604_1_2659 :
    Nat :=
  ec60404_2604_1_2178 ec60404_2604_1_1897

@[reducible] noncomputable def ec60404_2604_1_2660 :
    Nat :=
  Nat.add ec60404_2604_1_1981 ec60404_2604_1_2127

@[reducible] noncomputable def ec60404_2604_1_2661 :
    Nat :=
  Nat.mul (Nat.succ (nat_lit 112589990684262374)) ec60404_2604_1_2649

@[reducible] noncomputable def ec60404_2604_1_2662 :
    Nat :=
  ec60404_2604_1_106 ec60404_2604_1_2650

@[reducible] noncomputable def ec60404_2604_1_2663 :
    Nat :=
  ec60404_2604_1_36 ec60404_2604_1_2651

@[reducible] noncomputable def ec60404_2604_1_2664 :
    Nat :=
  Nat.add ec60404_2604_1_2160 ec60404_2604_1_1956

@[reducible] noncomputable def ec60404_2604_1_2665 :
    Nat :=
  ec60404_2604_1_2178 ec60404_2604_1_1923

@[reducible] noncomputable def ec60404_2604_1_2666 :
    Nat :=
  ec60404_2604_1_2179 ec60404_2604_1_1923

@[reducible] noncomputable def ec60404_2604_1_2667 :
    Nat :=
  Nat.add ec60404_2604_1_2229 ec60404_2604_1_1872

@[reducible] noncomputable def ec60404_2604_1_2668 :
    Nat :=
  Nat.mul (Nat.succ (nat_lit 2251799813685247)) ec60404_2604_1_2658

@[reducible] noncomputable def ec60404_2604_1_2669 :
    Nat :=
  Nat.mul (Nat.succ (nat_lit 214993541798707706493186310615859199)) ec60404_2604_1_2657

@[reducible] noncomputable def ec60404_2604_1_2670 :
    Nat :=
  Nat.mul (Nat.succ (nat_lit 57712770043338370910154132192518888174387199)) ec60404_2604_1_2660

@[reducible] noncomputable def ec60404_2604_1_2671 :
    Nat :=
  Nat.add ec60404_2604_1_2183 ec60404_2604_1_1939

@[reducible] noncomputable def ec60404_2604_1_2672 :
    Nat :=
  ec60404_2604_1_2178 ec60404_2604_1_1950

@[reducible] noncomputable def ec60404_2604_1_2673 :
    Nat :=
  Nat.mul (nat_lit 8) ec60404_2604_1_2666

@[reducible] noncomputable def ec60404_2604_1_2674 :
    Nat :=
  Nat.add ec60404_2604_1_2259 ec60404_2604_1_1873

@[reducible] noncomputable def ec60404_2604_1_2675 :
    Nat :=
  Nat.add ec60404_2604_1_2163 ec60404_2604_1_1956

@[reducible] noncomputable def ec60404_2604_1_2676 :
    Nat :=
  Nat.add ec60404_2604_1_2184 ec60404_2604_1_1944

@[reducible] noncomputable def ec60404_2604_1_2677 :
    Nat :=
  ec60404_2604_1_2179 ec60404_2604_1_1950

@[reducible] noncomputable def ec60404_2604_1_2678 :
    Nat :=
  Nat.add ec60404_2604_1_2435 ec60404_2604_1_1460

@[reducible] noncomputable def ec60404_2604_1_2679 :
    Nat :=
  ec60404_2604_1_2178 ec60404_2604_1_1973

@[reducible] noncomputable def ec60404_2604_1_2680 :
    Nat :=
  ec60404_2604_1_2179 ec60404_2604_1_1973

@[reducible] noncomputable def ec60404_2604_1_2681 :
    Nat :=
  Nat.add ec60404_2604_1_2402 ec60404_2604_1_1579

@[reducible] noncomputable def ec60404_2604_1_2682 :
    Nat :=
  Nat.add ec60404_2604_1_2341 ec60404_2604_1_1698

@[reducible] noncomputable def ec60404_2604_1_2685 :
    Nat :=
  ec60404_2604_1_2179 ec60404_2604_1_2013

@[reducible] noncomputable def ec60404_2604_1_2686 :
    Nat :=
  ec60404_2604_1_2178 ec60404_2604_1_2013

@[reducible] noncomputable def ec60404_2604_1_2687 :
    Nat :=
  Nat.add ec60404_2604_1_2117 ec60404_2604_1_2079

@[reducible] noncomputable def ec60404_2604_1_2688 :
    Nat :=
  Nat.add ec60404_2604_1_2186 ec60404_2604_1_1976

@[reducible] noncomputable def ec60404_2604_1_2689 :
    Nat :=
  Nat.add ec60404_2604_1_2124 ec60404_2604_1_2072

@[reducible] noncomputable def ec60404_2604_1_2690 :
    Nat :=
  Nat.add ec60404_2604_1_1874 ec60404_2604_1_2297

@[reducible] noncomputable def ec60404_2604_1_2691 :
    Nat :=
  ec60404_2604_1_74 ec60404_2604_1_2682

@[reducible] noncomputable def ec60404_2604_1_2692 :
    Nat :=
  ec60404_2604_1_2178 ec60404_2604_1_2034

@[reducible] noncomputable def ec60404_2604_1_2693 :
    Nat :=
  Nat.add ec60404_2604_1_2213 ec60404_2604_1_1976

@[reducible] noncomputable def ec60404_2604_1_2694 :
    Nat :=
  ec60404_2604_1_2179 ec60404_2604_1_2034

@[reducible] noncomputable def ec60404_2604_1_2695 :
    Nat :=
  Nat.mul (Nat.succ (nat_lit 3280541104106257728482679193574)) ec60404_2604_1_2690

@[reducible] noncomputable def ec60404_2604_1_2696 :
    Nat :=
  ec60404_2604_1_15 ec60404_2604_1_2687

@[reducible] noncomputable def ec60404_2604_1_2697 :
    Nat :=
  ec60404_2604_1_33 ec60404_2604_1_2689

@[reducible] noncomputable def ec60404_2604_1_2698 :
    Nat :=
  Nat.add ec60404_2604_1_2257 ec60404_2604_1_1956

@[reducible] noncomputable def ec60404_2604_1_2699 :
    Nat :=
  ec60404_2604_1_2179 ec60404_2604_1_2049

@[reducible] noncomputable def ec60404_2604_1_2700 :
    Nat :=
  Nat.add ec60404_2604_1_1618 ec60404_2604_1_2445

@[reducible] noncomputable def ec60404_2604_1_2701 :
    Nat :=
  Nat.mul (nat_lit 65536) ec60404_2604_1_2694

@[reducible] noncomputable def ec60404_2604_1_2702 :
    Nat :=
  Nat.add ec60404_2604_1_1909 ec60404_2604_1_2299

@[reducible] noncomputable def ec60404_2604_1_2703 :
    Nat :=
  ec60404_2604_1_2178 ec60404_2604_1_2049

@[reducible] noncomputable def ec60404_2604_1_2704 :
    Nat :=
  Nat.add ec60404_2604_1_1898 ec60404_2604_1_2312

@[reducible] noncomputable def ec60404_2604_1_2706 :
    Nat :=
  ec60404_2604_1_2179 ec60404_2604_1_2073

@[reducible] noncomputable def ec60404_2604_1_2707 :
    Nat :=
  Nat.add ec60404_2604_1_1988 ec60404_2604_1_2253

@[reducible] noncomputable def ec60404_2604_1_2708 :
    Nat :=
  ec60404_2604_1_2178 ec60404_2604_1_2073

@[reducible] noncomputable def ec60404_2604_1_2709 :
    Nat :=
  ec60404_2604_1_106 ec60404_2604_1_2700

@[reducible] noncomputable def ec60404_2604_1_2710 :
    Nat :=
  Nat.mul (Nat.succ (nat_lit 524287)) ec60404_2604_1_2702

@[reducible] noncomputable def ec60404_2604_1_2711 :
    Nat :=
  Nat.mul (nat_lit 65536) ec60404_2604_1_2706

@[reducible] noncomputable def ec60404_2604_1_2712 :
    Nat :=
  Nat.add ec60404_2604_1_2288 ec60404_2604_1_1965

@[reducible] noncomputable def ec60404_2604_1_2713 :
    Nat :=
  Nat.add ec60404_2604_1_1871 ec60404_2604_1_2344

@[reducible] noncomputable def ec60404_2604_1_2714 :
    Nat :=
  ec60404_2604_1_2178 ec60404_2604_1_2088

@[reducible] noncomputable def ec60404_2604_1_2715 :
    Nat :=
  ec60404_2604_1_2179 ec60404_2604_1_2088

@[reducible] noncomputable def ec60404_2604_1_2716 :
    Nat :=
  Nat.add ec60404_2604_1_2451 ec60404_2604_1_1634

@[reducible] noncomputable def ec60404_2604_1_2717 :
    Nat :=
  ec60404_2604_1_97 ec60404_2604_1_2707

@[reducible] noncomputable def ec60404_2604_1_2718 :
    Nat :=
  Nat.add ec60404_2604_1_1831 ec60404_2604_1_2378

@[reducible] noncomputable def ec60404_2604_1_2719 :
    Nat :=
  ec60404_2604_1_97 ec60404_2604_1_2704

@[reducible] noncomputable def ec60404_2604_1_2720 :
    Nat :=
  Nat.add ec60404_2604_1_2126 ec60404_2604_1_2161

@[reducible] noncomputable def ec60404_2604_1_2721 :
    Nat :=
  ec60404_2604_1_2179 ec60404_2604_1_2105

@[reducible] noncomputable def ec60404_2604_1_2722 :
    Nat :=
  ec60404_2604_1_2178 ec60404_2604_1_2105

@[reducible] noncomputable def ec60404_2604_1_2723 :
    Nat :=
  Nat.add ec60404_2604_1_2352 ec60404_2604_1_1886

@[reducible] noncomputable def ec60404_2604_1_2724 :
    Nat :=
  ec60404_2604_1_85 ec60404_2604_1_2713

@[reducible] noncomputable def ec60404_2604_1_2725 :
    Nat :=
  ec60404_2604_1_106 ec60404_2604_1_2716

@[reducible] noncomputable def ec60404_2604_1_2726 :
    Nat :=
  ec60404_2604_1_0 ec60404_2604_1_2712

@[reducible] noncomputable def ec60404_2604_1_2727 :
    Nat :=
  Nat.add ec60404_2604_1_1925 ec60404_2604_1_2331

@[reducible] noncomputable def ec60404_2604_1_2728 :
    Nat :=
  Nat.add ec60404_2604_1_2410 ec60404_2604_1_1826

@[reducible] noncomputable def ec60404_2604_1_2729 :
    Nat :=
  Nat.add ec60404_2604_1_1541 ec60404_2604_1_2519

@[reducible] noncomputable def ec60404_2604_1_2730 :
    Nat :=
  ec60404_2604_1_2178 ec60404_2604_1_2128

@[reducible] noncomputable def ec60404_2604_1_2731 :
    Nat :=
  Nat.add ec60404_2604_1_2158 ec60404_2604_1_2139

@[reducible] noncomputable def ec60404_2604_1_2732 :
    Nat :=
  Nat.add ec60404_2604_1_2305 ec60404_2604_1_1976

@[reducible] noncomputable def ec60404_2604_1_2733 :
    Nat :=
  ec60404_2604_1_2179 ec60404_2604_1_2128

@[reducible] noncomputable def ec60404_2604_1_2734 :
    Nat :=
  Nat.add ec60404_2604_1_2148 ec60404_2604_1_2135

@[reducible] noncomputable def ec60404_2604_1_2735 :
    Nat :=
  Nat.add ec60404_2604_1_2109 ec60404_2604_1_2190

@[reducible] noncomputable def ec60404_2604_1_2736 :
    Nat :=
  ec60404_2604_1_25 ec60404_2604_1_2723

@[reducible] noncomputable def ec60404_2604_1_2737 :
    Nat :=
  Nat.mul (nat_lit 8) ec60404_2604_1_2733

@[reducible] noncomputable def ec60404_2604_1_2738 :
    Nat :=
  ec60404_2604_1_2178 ec60404_2604_1_2141

@[reducible] noncomputable def ec60404_2604_1_2739 :
    Nat :=
  ec60404_2604_1_2179 ec60404_2604_1_2141

@[reducible] noncomputable def ec60404_2604_1_2740 :
    Nat :=
  Nat.add ec60404_2604_1_2063 ec60404_2604_1_2251

@[reducible] noncomputable def ec60404_2604_1_2741 :
    Nat :=
  Nat.add ec60404_2604_1_1940 ec60404_2604_1_2351

@[reducible] noncomputable def ec60404_2604_1_2742 :
    Nat :=
  Nat.add ec60404_2604_1_2192 ec60404_2604_1_2116

@[reducible] noncomputable def ec60404_2604_1_2743 :
    Nat :=
  Nat.add ec60404_2604_1_2187 ec60404_2604_1_2123

@[reducible] noncomputable def ec60404_2604_1_2744 :
    Nat :=
  ec60404_2604_1_24 ec60404_2604_1_2727

@[reducible] noncomputable def ec60404_2604_1_2745 :
    Nat :=
  ec60404_2604_1_15 ec60404_2604_1_2731

@[reducible] noncomputable def ec60404_2604_1_2746 :
    Nat :=
  ec60404_2604_1_54 ec60404_2604_1_2735

@[reducible] noncomputable def ec60404_2604_1_2747 :
    Nat :=
  ec60404_2604_1_33 ec60404_2604_1_2734

@[reducible] noncomputable def ec60404_2604_1_2748 :
    Nat :=
  ec60404_2604_1_106 ec60404_2604_1_2729

@[reducible] noncomputable def ec60404_2604_1_2749 :
    Nat :=
  ec60404_2604_1_13 ec60404_2604_1_2728

@[reducible] noncomputable def ec60404_2604_1_2750 :
    Nat :=
  Nat.add ec60404_2604_1_2096 ec60404_2604_1_2245

@[reducible] noncomputable def ec60404_2604_1_2751 :
    Nat :=
  ec60404_2604_1_2178 ec60404_2604_1_2149

@[reducible] noncomputable def ec60404_2604_1_2752 :
    Nat :=
  ec60404_2604_1_2179 ec60404_2604_1_2149

@[reducible] noncomputable def ec60404_2604_1_2753 :
    Nat :=
  ec60404_2604_1_15 ec60404_2604_1_2743

@[reducible] noncomputable def ec60404_2604_1_2754 :
    Nat :=
  ec60404_2604_1_0 ec60404_2604_1_2740

@[reducible] noncomputable def ec60404_2604_1_2755 :
    Nat :=
  ec60404_2604_1_87 ec60404_2604_1_2741

@[reducible] noncomputable def ec60404_2604_1_2756 :
    Nat :=
  ec60404_2604_1_33 ec60404_2604_1_2742

@[reducible] noncomputable def ec60404_2604_1_2757 :
    Nat :=
  Nat.add ec60404_2604_1_1960 ec60404_2604_1_2361

@[reducible] noncomputable def ec60404_2604_1_2758 :
    Nat :=
  Nat.add ec60404_2604_1_2404 ec60404_2604_1_1895

@[reducible] noncomputable def ec60404_2604_1_2759 :
    Nat :=
  Nat.add ec60404_2604_1_2397 ec60404_2604_1_1941

@[reducible] noncomputable def ec60404_2604_1_2760 :
    Nat :=
  Nat.add ec60404_2604_1_2556 ec60404_2604_1_1547

@[reducible] noncomputable def ec60404_2604_1_2761 :
    Nat :=
  Nat.add ec60404_2604_1_2134 ec60404_2604_1_2240

@[reducible] noncomputable def ec60404_2604_1_2762 :
    Nat :=
  Nat.add ec60404_2604_1_2279 ec60404_2604_1_2108

@[reducible] noncomputable def ec60404_2604_1_2763 :
    Nat :=
  ec60404_2604_1_97 ec60404_2604_1_2757

@[reducible] noncomputable def ec60404_2604_1_2764 :
    Nat :=
  ec60404_2604_1_54 ec60404_2604_1_2762

@[reducible] noncomputable def ec60404_2604_1_2765 :
    Nat :=
  ec60404_2604_1_71 ec60404_2604_1_2761

@[reducible] noncomputable def ec60404_2604_1_2766 :
    Nat :=
  ec60404_2604_1_106 ec60404_2604_1_2759

@[reducible] noncomputable def ec60404_2604_1_2767 :
    Nat :=
  Nat.add ec60404_2604_1_2357 ec60404_2604_1_2023

@[reducible] noncomputable def ec60404_2604_1_2768 :
    Nat :=
  Nat.add ec60404_2604_1_2289 ec60404_2604_1_2122

@[reducible] noncomputable def ec60404_2604_1_2769 :
    Nat :=
  Nat.add ec60404_2604_1_1931 ec60404_2604_1_2427

@[reducible] noncomputable def ec60404_2604_1_2770 :
    Nat :=
  Nat.add ec60404_2604_1_2097 ec60404_2604_1_2316

@[reducible] noncomputable def ec60404_2604_1_2771 :
    Nat :=
  Nat.add ec60404_2604_1_2277 ec60404_2604_1_2136

@[reducible] noncomputable def ec60404_2604_1_2772 :
    Nat :=
  Nat.add ec60404_2604_1_1943 ec60404_2604_1_2443

@[reducible] noncomputable def ec60404_2604_1_2773 :
    Nat :=
  Nat.add ec60404_2604_1_2589 ec60404_2604_1_1508

@[reducible] noncomputable def ec60404_2604_1_2774 :
    Nat :=
  ec60404_2604_1_18 ec60404_2604_1_2771

@[reducible] noncomputable def ec60404_2604_1_2775 :
    Nat :=
  Nat.mul (Nat.succ (nat_lit 205033819006641108030167449599)) ec60404_2604_1_2769

@[reducible] noncomputable def ec60404_2604_1_2776 :
    Nat :=
  ec60404_2604_1_2370 ec60404_2604_1_2077

@[reducible] noncomputable def ec60404_2604_1_2777 :
    Nat :=
  ec60404_2604_1_1769 ec60404_2604_1_2537

@[reducible] noncomputable def ec60404_2604_1_2778 :
    Nat :=
  ec60404_2604_1_1771 ec60404_2604_1_2534

@[reducible] noncomputable def ec60404_2604_1_2779 :
    Nat :=
  Nat.add ec60404_2604_1_2199 ec60404_2604_1_2242

@[reducible] noncomputable def ec60404_2604_1_2780 :
    Nat :=
  Nat.add ec60404_2604_1_1967 ec60404_2604_1_2434

@[reducible] noncomputable def ec60404_2604_1_2781 :
    Nat :=
  Nat.mul (Nat.succ (nat_lit 214993541798707658755684813504511999)) ec60404_2604_1_2772

@[reducible] noncomputable def ec60404_2604_1_2782 :
    Nat :=
  Nat.add ec60404_2604_1_2246 ec60404_2604_1_2216

@[reducible] noncomputable def ec60404_2604_1_2783 :
    Nat :=
  Nat.add ec60404_2604_1_2328 ec60404_2604_1_2138

@[reducible] noncomputable def ec60404_2604_1_2784 :
    Nat :=
  Nat.add ec60404_2604_1_2239 ec60404_2604_1_2223

@[reducible] noncomputable def ec60404_2604_1_2785 :
    Nat :=
  Nat.add ec60404_2604_1_1949 ec60404_2604_1_2456

@[reducible] noncomputable def ec60404_2604_1_2786 :
    Nat :=
  ec60404_2604_1_87 ec60404_2604_1_2778

@[reducible] noncomputable def ec60404_2604_1_2787 :
    Nat :=
  ec60404_2604_1_0 ec60404_2604_1_2777

@[reducible] noncomputable def ec60404_2604_1_2788 :
    Nat :=
  Nat.add ec60404_2604_1_2264 ec60404_2604_1_2210

@[reducible] noncomputable def ec60404_2604_1_2789 :
    Nat :=
  ec60404_2604_1_2222 ec60404_2604_1_2268

@[reducible] noncomputable def ec60404_2604_1_2790 :
    Nat :=
  Nat.add ec60404_2604_1_2056 ec60404_2604_1_2416

@[reducible] noncomputable def ec60404_2604_1_2791 :
    Nat :=
  Nat.add ec60404_2604_1_2513 ec60404_2604_1_1861

@[reducible] noncomputable def ec60404_2604_1_2792 :
    Nat :=
  Nat.add ec60404_2604_1_2189 ec60404_2604_1_2287

@[reducible] noncomputable def ec60404_2604_1_2793 :
    Nat :=
  ec60404_2604_1_87 ec60404_2604_1_2785

@[reducible] noncomputable def ec60404_2604_1_2794 :
    Nat :=
  ec60404_2604_1_4 ec60404_2604_1_2784

@[reducible] noncomputable def ec60404_2604_1_2795 :
    Nat :=
  ec60404_2604_1_71 ec60404_2604_1_2783

@[reducible] noncomputable def ec60404_2604_1_2796 :
    Nat :=
  ec60404_2604_1_14 ec60404_2604_1_2782

@[reducible] noncomputable def ec60404_2604_1_2798 :
    Nat :=
  Nat.add ec60404_2604_1_2082 ec60404_2604_1_2409

@[reducible] noncomputable def ec60404_2604_1_2799 :
    Nat :=
  Nat.add ec60404_2604_1_2465 ec60404_2604_1_1978

@[reducible] noncomputable def ec60404_2604_1_2800 :
    Nat :=
  Nat.add ec60404_2604_1_2319 ec60404_2604_1_2168

@[reducible] noncomputable def ec60404_2604_1_2801 :
    Nat :=
  Nat.add ec60404_2604_1_2283 ec60404_2604_1_2221

@[reducible] noncomputable def ec60404_2604_1_2802 :
    Nat :=
  Nat.add ec60404_2604_1_2481 ec60404_2604_1_1956

@[reducible] noncomputable def ec60404_2604_1_2803 :
    Nat :=
  ec60404_2604_1_106 ec60404_2604_1_2791

@[reducible] noncomputable def ec60404_2604_1_2804 :
    Nat :=
  Nat.mul (Nat.succ (nat_lit 42907729921)) ec60404_2604_1_2788

@[reducible] noncomputable def ec60404_2604_1_2805 :
    Nat :=
  ec60404_2604_1_60 ec60404_2604_1_2792

@[reducible] noncomputable def ec60404_2604_1_2806 :
    Nat :=
  ec60404_2604_1_57 ec60404_2604_1_2790

@[reducible] noncomputable def ec60404_2604_1_2807 :
    Nat :=
  Nat.add ec60404_2604_1_2448 ec60404_2604_1_2046

@[reducible] noncomputable def ec60404_2604_1_2808 :
    Nat :=
  Nat.add ec60404_2604_1_2248 ec60404_2604_1_2276

@[reducible] noncomputable def ec60404_2604_1_2809 :
    Nat :=
  Nat.add ec60404_2604_1_2308 ec60404_2604_1_2204

@[reducible] noncomputable def ec60404_2604_1_2810 :
    Nat :=
  ec60404_2604_1_101 ec60404_2604_1_2801

@[reducible] noncomputable def ec60404_2604_1_2811 :
    Nat :=
  ec60404_2604_1_73 ec60404_2604_1_2800

@[reducible] noncomputable def ec60404_2604_1_2812 :
    Nat :=
  ec60404_2604_1_37 ec60404_2604_1_2798

@[reducible] noncomputable def ec60404_2604_1_2813 :
    Nat :=
  ec60404_2604_1_97 ec60404_2604_1_2799

@[reducible] noncomputable def ec60404_2604_1_2814 :
    Nat :=
  ec60404_2604_1_2162 ec60404_2604_1_2362

@[reducible] noncomputable def ec60404_2604_1_2815 :
    Nat :=
  Nat.add ec60404_2604_1_2261 ec60404_2604_1_2301

@[reducible] noncomputable def ec60404_2604_1_2816 :
    Nat :=
  Nat.add ec60404_2604_1_2321 ec60404_2604_1_2203

@[reducible] noncomputable def ec60404_2604_1_2817 :
    Nat :=
  Nat.add ec60404_2604_1_2500 ec60404_2604_1_1976

@[reducible] noncomputable def ec60404_2604_1_2818 :
    Nat :=
  Nat.add ec60404_2604_1_2208 ec60404_2604_1_2332

@[reducible] noncomputable def ec60404_2604_1_2819 :
    Nat :=
  Nat.add ec60404_2604_1_2511 ec60404_2604_1_1956

@[reducible] noncomputable def ec60404_2604_1_2820 :
    Nat :=
  Nat.add ec60404_2604_1_2181 ec60404_2604_1_2353

@[reducible] noncomputable def ec60404_2604_1_2821 :
    Nat :=
  Nat.add ec60404_2604_1_2078 ec60404_2604_1_2454

@[reducible] noncomputable def ec60404_2604_1_2822 :
    Nat :=
  ec60404_2604_1_29 ec60404_2604_1_2816

@[reducible] noncomputable def ec60404_2604_1_2823 :
    Nat :=
  ec60404_2604_1_0 ec60404_2604_1_2815

@[reducible] noncomputable def ec60404_2604_1_2824 :
    Nat :=
  Nat.add ec60404_2604_1_2296 ec60404_2604_1_2300

@[reducible] noncomputable def ec60404_2604_1_2825 :
    Nat :=
  Nat.add ec60404_2604_1_2347 ec60404_2604_1_2204

@[reducible] noncomputable def ec60404_2604_1_2826 :
    Nat :=
  Nat.add ec60404_2604_1_2008 ec60404_2604_1_2504

@[reducible] noncomputable def ec60404_2604_1_2828 :
    Nat :=
  ec60404_2604_1_18 ec60404_2604_1_2821

@[reducible] noncomputable def ec60404_2604_1_2829 :
    Nat :=
  Nat.mul (Nat.succ (nat_lit 2308475577191646536135533336816940311851827199)) ec60404_2604_1_2818

@[reducible] noncomputable def ec60404_2604_1_2830 :
    Nat :=
  Nat.add ec60404_2604_1_2119 ec60404_2604_1_2447

@[reducible] noncomputable def ec60404_2604_1_2831 :
    Nat :=
  Nat.add ec60404_2604_1_2099 ec60404_2604_1_2455

@[reducible] noncomputable def ec60404_2604_1_2833 :
    Nat :=
  ec60404_2604_1_50 ec60404_2604_1_2826

@[reducible] noncomputable def ec60404_2604_1_2834 :
    Nat :=
  ec60404_2604_1_0 ec60404_2604_1_2824

@[reducible] noncomputable def ec60404_2604_1_2835 :
    Nat :=
  Nat.add ec60404_2604_1_2075 ec60404_2604_1_2492

@[reducible] noncomputable def ec60404_2604_1_2836 :
    Nat :=
  Nat.add ec60404_2604_1_2538 ec60404_2604_1_1976

@[reducible] noncomputable def ec60404_2604_1_2837 :
    Nat :=
  ec60404_2604_1_31 ec60404_2604_1_2831

@[reducible] noncomputable def ec60404_2604_1_2838 :
    Nat :=
  ec60404_2604_1_37 ec60404_2604_1_2830

@[reducible] noncomputable def ec60404_2604_1_2839 :
    Nat :=
  Nat.add ec60404_2604_1_2065 ec60404_2604_1_2507

@[reducible] noncomputable def ec60404_2604_1_2840 :
    Nat :=
  Nat.add ec60404_2604_1_2113 ec60404_2604_1_2483

@[reducible] noncomputable def ec60404_2604_1_2841 :
    Nat :=
  Nat.add ec60404_2604_1_2291 ec60404_2604_1_2334

@[reducible] noncomputable def ec60404_2604_1_2842 :
    Nat :=
  Nat.add ec60404_2604_1_2025 ec60404_2604_1_2525

@[reducible] noncomputable def ec60404_2604_1_2843 :
    Nat :=
  ec60404_2604_1_0 ec60404_2604_1_2835

@[reducible] noncomputable def ec60404_2604_1_2844 :
    Nat :=
  Nat.add ec60404_2604_1_2335 ec60404_2604_1_2307

@[reducible] noncomputable def ec60404_2604_1_2845 :
    Nat :=
  ec60404_2604_1_73 ec60404_2604_1_2840

@[reducible] noncomputable def ec60404_2604_1_2846 :
    Nat :=
  ec60404_2604_1_87 ec60404_2604_1_2839

@[reducible] noncomputable def ec60404_2604_1_2847 :
    Nat :=
  ec60404_2604_1_0 ec60404_2604_1_2841

@[reducible] noncomputable def ec60404_2604_1_2848 :
    Nat :=
  ec60404_2604_1_20 ec60404_2604_1_2842

@[reducible] noncomputable def ec60404_2604_1_2849 :
    Nat :=
  Nat.add ec60404_2604_1_1942 ec60404_2604_1_2581

@[reducible] noncomputable def ec60404_2604_1_2850 :
    Nat :=
  ec60404_2604_1_2200 ec60404_2604_1_2444

@[reducible] noncomputable def ec60404_2604_1_2851 :
    Nat :=
  Nat.add ec60404_2604_1_2485 ec60404_2604_1_2130

@[reducible] noncomputable def ec60404_2604_1_2852 :
    Nat :=
  ec60404_2604_1_2162 ec60404_2604_1_2474

@[reducible] noncomputable def ec60404_2604_1_2853 :
    Nat :=
  Nat.add ec60404_2604_1_2151 ec60404_2604_1_2464

@[reducible] noncomputable def ec60404_2604_1_2854 :
    Nat :=
  ec60404_2604_1_50 ec60404_2604_1_2844

@[reducible] noncomputable def ec60404_2604_1_2855 :
    Nat :=
  Nat.add ec60404_2604_1_2112 ec60404_2604_1_2515

@[reducible] noncomputable def ec60404_2604_1_2856 :
    Nat :=
  Nat.add ec60404_2604_1_2343 ec60404_2604_1_2325

@[reducible] noncomputable def ec60404_2604_1_2857 :
    Nat :=
  Nat.add ec60404_2604_1_2272 ec60404_2604_1_2400

@[reducible] noncomputable def ec60404_2604_1_2858 :
    Nat :=
  Nat.add ec60404_2604_1_2436 ec60404_2604_1_2204

@[reducible] noncomputable def ec60404_2604_1_2859 :
    Nat :=
  Nat.add ec60404_2604_1_2345 ec60404_2604_1_2318

@[reducible] noncomputable def ec60404_2604_1_2860 :
    Nat :=
  ec60404_2604_1_31 ec60404_2604_1_2853

@[reducible] noncomputable def ec60404_2604_1_2861 :
    Nat :=
  Nat.add ec60404_2604_1_2307 ec60404_2604_1_2372

@[reducible] noncomputable def ec60404_2604_1_2862 :
    Nat :=
  Nat.add ec60404_2604_1_2324 ec60404_2604_1_2356

@[reducible] noncomputable def ec60404_2604_1_2863 :
    Nat :=
  Nat.add ec60404_2604_1_2103 ec60404_2604_1_2527

@[reducible] noncomputable def ec60404_2604_1_2864 :
    Nat :=
  Nat.add ec60404_2604_1_2458 ec60404_2604_1_2204

@[reducible] noncomputable def ec60404_2604_1_2865 :
    Nat :=
  Nat.add ec60404_2604_1_1241 ec60404_2604_1_2770

@[reducible] noncomputable def ec60404_2604_1_2866 :
    Nat :=
  ec60404_2604_1_52 ec60404_2604_1_2859

@[reducible] noncomputable def ec60404_2604_1_2867 :
    Nat :=
  ec60404_2604_1_31 ec60404_2604_1_2855

@[reducible] noncomputable def ec60404_2604_1_2868 :
    Nat :=
  ec60404_2604_1_29 ec60404_2604_1_2856

@[reducible] noncomputable def ec60404_2604_1_2869 :
    Nat :=
  ec60404_2604_1_0 ec60404_2604_1_2857

@[reducible] noncomputable def ec60404_2604_1_2870 :
    Nat :=
  Nat.add ec60404_2604_1_2327 ec60404_2604_1_2375

@[reducible] noncomputable def ec60404_2604_1_2871 :
    Nat :=
  Nat.add ec60404_2604_1_2576 ec60404_2604_1_2018

@[reducible] noncomputable def ec60404_2604_1_2872 :
    Nat :=
  Nat.add ec60404_2604_1_2281 ec60404_2604_1_2419

@[reducible] noncomputable def ec60404_2604_1_2874 :
    Nat :=
  Nat.add ec60404_2604_1_2322 ec60404_2604_1_2371

@[reducible] noncomputable def ec60404_2604_1_2875 :
    Nat :=
  Nat.add ec60404_2604_1_2428 ec60404_2604_1_2267

@[reducible] noncomputable def ec60404_2604_1_2876 :
    Nat :=
  ec60404_2604_1_97 ec60404_2604_1_2863

@[reducible] noncomputable def ec60404_2604_1_2877 :
    Nat :=
  ec60404_2604_1_48 ec60404_2604_1_2862

@[reducible] noncomputable def ec60404_2604_1_2878 :
    Nat :=
  ec60404_2604_1_2200 ec60404_2604_1_2494

@[reducible] noncomputable def ec60404_2604_1_2879 :
    Nat :=
  Nat.add ec60404_2604_1_2667 ec60404_2604_1_1848

@[reducible] noncomputable def ec60404_2604_1_2880 :
    Nat :=
  ec60404_2604_1_87 ec60404_2604_1_2871

@[reducible] noncomputable def ec60404_2604_1_2881 :
    Nat :=
  ec60404_2604_1_52 ec60404_2604_1_2870

@[reducible] noncomputable def ec60404_2604_1_2882 :
    Nat :=
  Nat.add ec60404_2604_1_2674 ec60404_2604_1_1842

@[reducible] noncomputable def ec60404_2604_1_2883 :
    Nat :=
  Nat.add ec60404_2604_1_2609 ec60404_2604_1_1998

@[reducible] noncomputable def ec60404_2604_1_2884 :
    Nat :=
  Nat.add ec60404_2604_1_2615 ec60404_2604_1_1974

@[reducible] noncomputable def ec60404_2604_1_2885 :
    Nat :=
  Nat.add ec60404_2604_1_2618 ec60404_2604_1_1972

@[reducible] noncomputable def ec60404_2604_1_2886 :
    Nat :=
  Nat.add ec60404_2604_1_2497 ec60404_2604_1_2201

@[reducible] noncomputable def ec60404_2604_1_2887 :
    Nat :=
  ec60404_2604_1_0 ec60404_2604_1_2879

@[reducible] noncomputable def ec60404_2604_1_2888 :
    Nat :=
  Nat.add ec60404_2604_1_2432 ec60404_2604_1_2313

@[reducible] noncomputable def ec60404_2604_1_2889 :
    Nat :=
  ec60404_2604_1_2370 ec60404_2604_1_2382

@[reducible] noncomputable def ec60404_2604_1_2890 :
    Nat :=
  Nat.add ec60404_2604_1_2431 ec60404_2604_1_2314

@[reducible] noncomputable def ec60404_2604_1_2891 :
    Nat :=
  ec60404_2604_1_0 ec60404_2604_1_2885

@[reducible] noncomputable def ec60404_2604_1_2892 :
    Nat :=
  ec60404_2604_1_87 ec60404_2604_1_2884

@[reducible] noncomputable def ec60404_2604_1_2893 :
    Nat :=
  ec60404_2604_1_87 ec60404_2604_1_2882

@[reducible] noncomputable def ec60404_2604_1_2894 :
    Nat :=
  Nat.add ec60404_2604_1_2469 ec60404_2604_1_2292

@[reducible] noncomputable def ec60404_2604_1_2895 :
    Nat :=
  Nat.add ec60404_2604_1_2155 ec60404_2604_1_2551

@[reducible] noncomputable def ec60404_2604_1_2896 :
    Nat :=
  Nat.add ec60404_2604_1_2462 ec60404_2604_1_2303

@[reducible] noncomputable def ec60404_2604_1_2897 :
    Nat :=
  Nat.add ec60404_2604_1_2415 ec60404_2604_1_2360

@[reducible] noncomputable def ec60404_2604_1_2898 :
    Nat :=
  Nat.add ec60404_2604_1_2377 ec60404_2604_1_2396

@[reducible] noncomputable def ec60404_2604_1_2899 :
    Nat :=
  Nat.add ec60404_2604_1_2530 ec60404_2604_1_2204

@[reducible] noncomputable def ec60404_2604_1_2900 :
    Nat :=
  Nat.add ec60404_2604_1_2145 ec60404_2604_1_2563

@[reducible] noncomputable def ec60404_2604_1_2901 :
    Nat :=
  Nat.add ec60404_2604_1_2558 ec60404_2604_1_2146

@[reducible] noncomputable def ec60404_2604_1_2902 :
    Nat :=
  Nat.add ec60404_2604_1_2559 ec60404_2604_1_2154

@[reducible] noncomputable def ec60404_2604_1_2903 :
    Nat :=
  ec60404_2604_1_24 ec60404_2604_1_2895

@[reducible] noncomputable def ec60404_2604_1_2904 :
    Nat :=
  Nat.add ec60404_2604_1_1770 ec60404_2604_1_2718

@[reducible] noncomputable def ec60404_2604_1_2905 :
    Nat :=
  Nat.add ec60404_2604_1_2040 ec60404_2604_1_2633

@[reducible] noncomputable def ec60404_2604_1_2906 :
    Nat :=
  Nat.add ec60404_2604_1_2363 ec60404_2604_1_2420

@[reducible] noncomputable def ec60404_2604_1_2907 :
    Nat :=
  Nat.mul (Nat.succ (nat_lit 118059162071741104127999)) ec60404_2604_1_2900

@[reducible] noncomputable def ec60404_2604_1_2908 :
    Nat :=
  ec60404_2604_1_33 ec60404_2604_1_2901

@[reducible] noncomputable def ec60404_2604_1_2909 :
    Nat :=
  ec60404_2604_1_4 ec60404_2604_1_2898

@[reducible] noncomputable def ec60404_2604_1_2910 :
    Nat :=
  ec60404_2604_1_20 ec60404_2604_1_2897

@[reducible] noncomputable def ec60404_2604_1_2911 :
    Nat :=
  ec60404_2604_1_15 ec60404_2604_1_2902

@[reducible] noncomputable def ec60404_2604_1_2912 :
    Nat :=
  Nat.add ec60404_2604_1_2302 ec60404_2604_1_2498

@[reducible] noncomputable def ec60404_2604_1_2913 :
    Nat :=
  Nat.add ec60404_2604_1_2104 ec60404_2604_1_2604

@[reducible] noncomputable def ec60404_2604_1_2914 :
    Nat :=
  Nat.add ec60404_2604_1_2159 ec60404_2604_1_2575

@[reducible] noncomputable def ec60404_2604_1_2915 :
    Nat :=
  ec60404_2604_1_4 ec60404_2604_1_2906

@[reducible] noncomputable def ec60404_2604_1_2916 :
    Nat :=
  Nat.add ec60404_2604_1_2362 ec60404_2604_1_2452

@[reducible] noncomputable def ec60404_2604_1_2917 :
    Nat :=
  Nat.add ec60404_2604_1_2388 ec60404_2604_1_2423

@[reducible] noncomputable def ec60404_2604_1_2918 :
    Nat :=
  Nat.add ec60404_2604_1_2398 ec60404_2604_1_2422

@[reducible] noncomputable def ec60404_2604_1_2920 :
    Nat :=
  Nat.mul (Nat.succ (nat_lit 256576396471567870878052097248459999)) ec60404_2604_1_2914

@[reducible] noncomputable def ec60404_2604_1_2923 :
    Nat :=
  Nat.mul (Nat.succ (nat_lit 891194508115515615250793178999650248294399)) ec60404_2604_1_2913

@[reducible] noncomputable def ec60404_2604_1_2924 :
    Nat :=
  Nat.add ec60404_2604_1_2433 ec60404_2604_1_2405

@[reducible] noncomputable def ec60404_2604_1_2925 :
    Nat :=
  ec60404_2604_1_4 ec60404_2604_1_2918

@[reducible] noncomputable def ec60404_2604_1_2926 :
    Nat :=
  ec60404_2604_1_0 ec60404_2604_1_2917

@[reducible] noncomputable def ec60404_2604_1_2927 :
    Nat :=
  Nat.add ec60404_2604_1_2499 ec60404_2604_1_2336

@[reducible] noncomputable def ec60404_2604_1_2928 :
    Nat :=
  Nat.add ec60404_2604_1_2407 ec60404_2604_1_2440

@[reducible] noncomputable def ec60404_2604_1_2929 :
    Nat :=
  Nat.add ec60404_2604_1_2463 ec60404_2604_1_2383

@[reducible] noncomputable def ec60404_2604_1_2930 :
    Nat :=
  Nat.add ec60404_2604_1_2315 ec60404_2604_1_2532

@[reducible] noncomputable def ec60404_2604_1_2931 :
    Nat :=
  Nat.add ec60404_2604_1_2437 ec60404_2604_1_2421

@[reducible] noncomputable def ec60404_2604_1_2932 :
    Nat :=
  Nat.add ec60404_2604_1_2195 ec60404_2604_1_2593

@[reducible] noncomputable def ec60404_2604_1_2933 :
    Nat :=
  ec60404_2604_1_50 ec60404_2604_1_2927

@[reducible] noncomputable def ec60404_2604_1_2934 :
    Nat :=
  Nat.add ec60404_2604_1_2597 ec60404_2604_1_2204

@[reducible] noncomputable def ec60404_2604_1_2935 :
    Nat :=
  Nat.add ec60404_2604_1_2514 ec60404_2604_1_2343

@[reducible] noncomputable def ec60404_2604_1_2936 :
    Nat :=
  Nat.add ec60404_2604_1_2339 ec60404_2604_1_2523

@[reducible] noncomputable def ec60404_2604_1_2937 :
    Nat :=
  Nat.add ec60404_2604_1_2140 ec60404_2604_1_2639

@[reducible] noncomputable def ec60404_2604_1_2938 :
    Nat :=
  Nat.add ec60404_2604_1_2236 ec60404_2604_1_2580

@[reducible] noncomputable def ec60404_2604_1_2939 :
    Nat :=
  Nat.add ec60404_2604_1_2391 ec60404_2604_1_2482

@[reducible] noncomputable def ec60404_2604_1_2940 :
    Nat :=
  Nat.mul (Nat.succ (nat_lit 253533988608268647112699700837999)) ec60404_2604_1_2932

@[reducible] noncomputable def ec60404_2604_1_2941 :
    Nat :=
  Nat.add ec60404_2604_1_2227 ec60404_2604_1_2596

@[reducible] noncomputable def ec60404_2604_1_2942 :
    Nat :=
  Nat.mul (Nat.succ (nat_lit 880626984303869185030428042488386355199)) ec60404_2604_1_2937

@[reducible] noncomputable def ec60404_2604_1_2943 :
    Nat :=
  Nat.mul (Nat.succ (nat_lit 59029581035870565171199)) ec60404_2604_1_2938

@[reducible] noncomputable def ec60404_2604_1_2944 :
    Nat :=
  ec60404_2604_1_42 ec60404_2604_1_2935

@[reducible] noncomputable def ec60404_2604_1_2945 :
    Nat :=
  ec60404_2604_1_16 ec60404_2604_1_2939

@[reducible] noncomputable def ec60404_2604_1_2946 :
    Nat :=
  Nat.mul (Nat.succ (nat_lit 61897001964269000001060863999)) ec60404_2604_1_2941

@[reducible] noncomputable def ec60404_2604_1_2947 :
    Nat :=
  Nat.add ec60404_2604_1_2450 ec60404_2604_1_2470

@[reducible] noncomputable def ec60404_2604_1_2948 :
    Nat :=
  Nat.add ec60404_2604_1_1980 ec60404_2604_1_2720

@[reducible] noncomputable def ec60404_2604_1_2949 :
    Nat :=
  Nat.add ec60404_2604_1_2444 ec60404_2604_1_2476

@[reducible] noncomputable def ec60404_2604_1_2950 :
    Nat :=
  Nat.add ec60404_2604_1_2238 ec60404_2604_1_2629

@[reducible] noncomputable def ec60404_2604_1_2951 :
    Nat :=
  Nat.add ec60404_2604_1_2595 ec60404_2604_1_2282

@[reducible] noncomputable def ec60404_2604_1_2952 :
    Nat :=
  ec60404_2604_1_2222 ec60404_2604_1_2634

@[reducible] noncomputable def ec60404_2604_1_2953 :
    Nat :=
  Nat.add ec60404_2604_1_2619 ec60404_2604_1_2250

@[reducible] noncomputable def ec60404_2604_1_2954 :
    Nat :=
  Nat.add ec60404_2604_1_2536 ec60404_2604_1_2390

@[reducible] noncomputable def ec60404_2604_1_2955 :
    Nat :=
  Nat.add ec60404_2604_1_2479 ec60404_2604_1_2466

@[reducible] noncomputable def ec60404_2604_1_2956 :
    Nat :=
  Nat.add ec60404_2604_1_2529 ec60404_2604_1_2408

@[reducible] noncomputable def ec60404_2604_1_2957 :
    Nat :=
  ec60404_2604_1_48 ec60404_2604_1_2952

@[reducible] noncomputable def ec60404_2604_1_2958 :
    Nat :=
  ec60404_2604_1_38 ec60404_2604_1_2953

@[reducible] noncomputable def ec60404_2604_1_2959 :
    Nat :=
  ec60404_2604_1_64 ec60404_2604_1_2951

@[reducible] noncomputable def ec60404_2604_1_2960 :
    Nat :=
  ec60404_2604_1_4 ec60404_2604_1_2950

@[reducible] noncomputable def ec60404_2604_1_2961 :
    Nat :=
  Nat.add ec60404_2604_1_2387 ec60404_2604_1_2553

@[reducible] noncomputable def ec60404_2604_1_2962 :
    Nat :=
  Nat.add ec60404_2604_1_2197 ec60404_2604_1_2664

@[reducible] noncomputable def ec60404_2604_1_2963 :
    Nat :=
  ec60404_2604_1_16 ec60404_2604_1_2954

@[reducible] noncomputable def ec60404_2604_1_2964 :
    Nat :=
  ec60404_2604_1_37 ec60404_2604_1_2955

@[reducible] noncomputable def ec60404_2604_1_2965 :
    Nat :=
  ec60404_2604_1_20 ec60404_2604_1_2956

@[reducible] noncomputable def ec60404_2604_1_2966 :
    Nat :=
  Nat.add ec60404_2604_1_2665 ec60404_2604_1_2204

@[reducible] noncomputable def ec60404_2604_1_2967 :
    Nat :=
  Nat.add ec60404_2604_1_2541 ec60404_2604_1_2424

@[reducible] noncomputable def ec60404_2604_1_2968 :
    Nat :=
  Nat.add ec60404_2604_1_2015 ec60404_2604_1_2746

@[reducible] noncomputable def ec60404_2604_1_2969 :
    Nat :=
  Nat.mul (Nat.succ (nat_lit 108664330649599)) ec60404_2604_1_2962

@[reducible] noncomputable def ec60404_2604_1_2970 :
    Nat :=
  Nat.add ec60404_2604_1_2209 ec60404_2604_1_2675

@[reducible] noncomputable def ec60404_2604_1_2971 :
    Nat :=
  Nat.add ec60404_2604_1_2585 ec60404_2604_1_2367

@[reducible] noncomputable def ec60404_2604_1_2972 :
    Nat :=
  ec60404_2604_1_0 ec60404_2604_1_2967

@[reducible] noncomputable def ec60404_2604_1_2973 :
    Nat :=
  Nat.add ec60404_2604_1_2677 ec60404_2604_1_2230

@[reducible] noncomputable def ec60404_2604_1_2974 :
    Nat :=
  Nat.add ec60404_2604_1_2506 ec60404_2604_1_2488

@[reducible] noncomputable def ec60404_2604_1_2975 :
    Nat :=
  Nat.mul (Nat.succ (nat_lit 7121425573452185599)) ec60404_2604_1_2970

@[reducible] noncomputable def ec60404_2604_1_2976 :
    Nat :=
  Nat.add ec60404_2604_1_1919 ec60404_2604_1_2779

@[reducible] noncomputable def ec60404_2604_1_2977 :
    Nat :=
  Nat.add ec60404_2604_1_2676 ec60404_2604_1_2260

@[reducible] noncomputable def ec60404_2604_1_2978 :
    Nat :=
  Nat.add ec60404_2604_1_2617 ec60404_2604_1_2349

@[reducible] noncomputable def ec60404_2604_1_2979 :
    Nat :=
  ec60404_2604_1_52 ec60404_2604_1_2973

@[reducible] noncomputable def ec60404_2604_1_2980 :
    Nat :=
  ec60404_2604_1_31 ec60404_2604_1_2974

@[reducible] noncomputable def ec60404_2604_1_2981 :
    Nat :=
  Nat.add ec60404_2604_1_2241 ec60404_2604_1_2688

@[reducible] noncomputable def ec60404_2604_1_2982 :
    Nat :=
  Nat.add ec60404_2604_1_2673 ec60404_2604_1_2274

@[reducible] noncomputable def ec60404_2604_1_2983 :
    Nat :=
  Nat.add ec60404_2604_1_2386 ec60404_2604_1_2601

@[reducible] noncomputable def ec60404_2604_1_2984 :
    Nat :=
  Nat.add ec60404_2604_1_2418 ec60404_2604_1_2577

@[reducible] noncomputable def ec60404_2604_1_2985 :
    Nat :=
  Nat.add ec60404_2604_1_2533 ec60404_2604_1_2486

@[reducible] noncomputable def ec60404_2604_1_2986 :
    Nat :=
  Nat.add ec60404_2604_1_2549 ec60404_2604_1_2471

@[reducible] noncomputable def ec60404_2604_1_2987 :
    Nat :=
  Nat.add ec60404_2604_1_2459 ec60404_2604_1_2557

@[reducible] noncomputable def ec60404_2604_1_2988 :
    Nat :=
  ec60404_2604_1_14 ec60404_2604_1_2977

@[reducible] noncomputable def ec60404_2604_1_2989 :
    Nat :=
  ec60404_2604_1_81 ec60404_2604_1_2978

@[reducible] noncomputable def ec60404_2604_1_2990 :
    Nat :=
  Nat.add ec60404_2604_1_2671 ec60404_2604_1_2290

@[reducible] noncomputable def ec60404_2604_1_2991 :
    Nat :=
  Nat.add ec60404_2604_1_2526 ec60404_2604_1_2501

@[reducible] noncomputable def ec60404_2604_1_2992 :
    Nat :=
  ec60404_2604_1_60 ec60404_2604_1_2986

@[reducible] noncomputable def ec60404_2604_1_2993 :
    Nat :=
  Nat.mul (Nat.succ (nat_lit 107375820799)) ec60404_2604_1_2981

@[reducible] noncomputable def ec60404_2604_1_2994 :
    Nat :=
  Nat.mul (Nat.succ (nat_lit 149)) ec60404_2604_1_2982

@[reducible] noncomputable def ec60404_2604_1_2995 :
    Nat :=
  Nat.add ec60404_2604_1_2638 ec60404_2604_1_2355

@[reducible] noncomputable def ec60404_2604_1_2996 :
    Nat :=
  Nat.add ec60404_2604_1_2258 ec60404_2604_1_2693

@[reducible] noncomputable def ec60404_2604_1_2997 :
    Nat :=
  Nat.add ec60404_2604_1_2338 ec60404_2604_1_2652

@[reducible] noncomputable def ec60404_2604_1_2998 :
    Nat :=
  Nat.add ec60404_2604_1_2502 ec60404_2604_1_2542

@[reducible] noncomputable def ec60404_2604_1_2999 :
    Nat :=
  ec60404_2604_1_101 ec60404_2604_1_2990

@[reducible] noncomputable def ec60404_2604_1_3000 :
    Nat :=
  ec60404_2604_1_38 ec60404_2604_1_2991

@[reducible] noncomputable def ec60404_2604_1_3001 :
    Nat :=
  Nat.add ec60404_2604_1_2180 ec60404_2604_1_2724

@[reducible] noncomputable def ec60404_2604_1_3002 :
    Nat :=
  ec60404_2604_1_38 ec60404_2604_1_2998

@[reducible] noncomputable def ec60404_2604_1_3003 :
    Nat :=
  Nat.mul (Nat.succ (nat_lit 7036981791948799)) ec60404_2604_1_2996

@[reducible] noncomputable def ec60404_2604_1_3004 :
    Nat :=
  Nat.add ec60404_2604_1_2224 ec60404_2604_1_2714

@[reducible] noncomputable def ec60404_2604_1_3005 :
    Nat :=
  Nat.add ec60404_2604_1_2042 ec60404_2604_1_2776

@[reducible] noncomputable def ec60404_2604_1_3006 :
    Nat :=
  Nat.add ec60404_2604_1_2461 ec60404_2604_1_2600

@[reducible] noncomputable def ec60404_2604_1_3007 :
    Nat :=
  Nat.add ec60404_2604_1_2403 ec60404_2604_1_2644

@[reducible] noncomputable def ec60404_2604_1_3008 :
    Nat :=
  ec60404_2604_1_52 ec60404_2604_1_3004

@[reducible] noncomputable def ec60404_2604_1_3009 :
    Nat :=
  ec60404_2604_1_0 ec60404_2604_1_3005

@[reducible] noncomputable def ec60404_2604_1_3010 :
    Nat :=
  Nat.add ec60404_2604_1_2572 ec60404_2604_1_2516

@[reducible] noncomputable def ec60404_2604_1_3011 :
    Nat :=
  Nat.add ec60404_2604_1_2531 ec60404_2604_1_2565

@[reducible] noncomputable def ec60404_2604_1_3012 :
    Nat :=
  Nat.add ec60404_2604_1_2320 ec60404_2604_1_2698

@[reducible] noncomputable def ec60404_2604_1_3013 :
    Nat :=
  Nat.mul (Nat.succ (nat_lit 489380639022002927547554201599)) ec60404_2604_1_3012

@[reducible] noncomputable def ec60404_2604_1_3014 :
    Nat :=
  ec60404_2604_1_68 ec60404_2604_1_3010

@[reducible] noncomputable def ec60404_2604_1_3015 :
    Nat :=
  Nat.add ec60404_2604_1_2737 ec60404_2604_1_2274

@[reducible] noncomputable def ec60404_2604_1_3016 :
    Nat :=
  Nat.add ec60404_2604_1_2626 ec60404_2604_1_2491

@[reducible] noncomputable def ec60404_2604_1_3017 :
    Nat :=
  Nat.add ec60404_2604_1_2266 ec60404_2604_1_2751

@[reducible] noncomputable def ec60404_2604_1_3018 :
    Nat :=
  Nat.add ec60404_2604_1_2562 ec60404_2604_1_2568

@[reducible] noncomputable def ec60404_2604_1_3019 :
    Nat :=
  ec60404_2604_1_0 ec60404_2604_1_3015

@[reducible] noncomputable def ec60404_2604_1_3020 :
    Nat :=
  Nat.add ec60404_2604_1_2202 ec60404_2604_1_2768

@[reducible] noncomputable def ec60404_2604_1_3021 :
    Nat :=
  ec60404_2604_1_38 ec60404_2604_1_3017

@[reducible] noncomputable def ec60404_2604_1_3022 :
    Nat :=
  ec60404_2604_1_68 ec60404_2604_1_3016

@[reducible] noncomputable def ec60404_2604_1_3023 :
    Nat :=
  Nat.add ec60404_2604_1_2583 ec60404_2604_1_2562

@[reducible] noncomputable def ec60404_2604_1_3024 :
    Nat :=
  Nat.add ec60404_2604_1_2092 ec60404_2604_1_2819

@[reducible] noncomputable def ec60404_2604_1_3025 :
    Nat :=
  Nat.add ec60404_2604_1_2607 ec60404_2604_1_2550

@[reducible] noncomputable def ec60404_2604_1_3026 :
    Nat :=
  ec60404_2604_1_60 ec60404_2604_1_3023

@[reducible] noncomputable def ec60404_2604_1_3027 :
    Nat :=
  ec60404_2604_1_42 ec60404_2604_1_3024

@[reducible] noncomputable def ec60404_2604_1_3028 :
    Nat :=
  Nat.add ec60404_2604_1_2847 ec60404_2604_1_2016

@[reducible] noncomputable def ec60404_2604_1_3029 :
    Nat :=
  ec60404_2604_1_60 ec60404_2604_1_3025

@[reducible] noncomputable def ec60404_2604_1_3030 :
    Nat :=
  Nat.add ec60404_2604_1_2376 ec60404_2604_1_2732

@[reducible] noncomputable def ec60404_2604_1_3031 :
    Nat :=
  Nat.add ec60404_2604_1_2294 ec60404_2604_1_2767

@[reducible] noncomputable def ec60404_2604_1_3032 :
    Nat :=
  Nat.add ec60404_2604_1_2564 ec60404_2604_1_2623

@[reducible] noncomputable def ec60404_2604_1_3033 :
    Nat :=
  Nat.mul (Nat.succ (nat_lit 483577706543481153703116799)) ec60404_2604_1_3030

@[reducible] noncomputable def ec60404_2604_1_3034 :
    Nat :=
  ec60404_2604_1_64 ec60404_2604_1_3031

@[reducible] noncomputable def ec60404_2604_1_3035 :
    Nat :=
  Nat.add ec60404_2604_1_2369 ec60404_2604_1_2750

@[reducible] noncomputable def ec60404_2604_1_3036 :
    Nat :=
  Nat.add ec60404_2604_1_2129 ec60404_2604_1_2836

@[reducible] noncomputable def ec60404_2604_1_3038 :
    Nat :=
  Nat.add ec60404_2604_1_2029 ec60404_2604_1_2861

@[reducible] noncomputable def ec60404_2604_1_3040 :
    Nat :=
  Nat.add ec60404_2604_1_2726 ec60404_2604_1_2429

@[reducible] noncomputable def ec60404_2604_1_3041 :
    Nat :=
  Nat.add ec60404_2604_1_2627 ec60404_2604_1_2573

@[reducible] noncomputable def ec60404_2604_1_3042 :
    Nat :=
  Nat.add ec60404_2604_1_2496 ec60404_2604_1_2691

@[reducible] noncomputable def ec60404_2604_1_3043 :
    Nat :=
  Nat.add ec60404_2604_1_2235 ec60404_2604_1_2808

@[reducible] noncomputable def ec60404_2604_1_3044 :
    Nat :=
  Nat.add ec60404_2604_1_2385 ec60404_2604_1_2758

@[reducible] noncomputable def ec60404_2604_1_3046 :
    Nat :=
  ec60404_2604_1_0 ec60404_2604_1_3036

@[reducible] noncomputable def ec60404_2604_1_3047 :
    Nat :=
  ec60404_2604_1_4 ec60404_2604_1_3038

@[reducible] noncomputable def ec60404_2604_1_3048 :
    Nat :=
  Nat.add ec60404_2604_1_2598 ec60404_2604_1_2612

@[reducible] noncomputable def ec60404_2604_1_3049 :
    Nat :=
  Nat.add ec60404_2604_1_2570 ec60404_2604_1_2640

@[reducible] noncomputable def ec60404_2604_1_3050 :
    Nat :=
  Nat.add ec60404_2604_1_2263 ec60404_2604_1_2804

@[reducible] noncomputable def ec60404_2604_1_3051 :
    Nat :=
  ec60404_2604_1_68 ec60404_2604_1_3041

@[reducible] noncomputable def ec60404_2604_1_3052 :
    Nat :=
  ec60404_2604_1_87 ec60404_2604_1_3043

@[reducible] noncomputable def ec60404_2604_1_3053 :
    Nat :=
  Nat.add ec60404_2604_1_2603 ec60404_2604_1_2620

@[reducible] noncomputable def ec60404_2604_1_3054 :
    Nat :=
  Nat.add ec60404_2604_1_2852 ec60404_2604_1_2125

@[reducible] noncomputable def ec60404_2604_1_3055 :
    Nat :=
  ec60404_2604_1_37 ec60404_2604_1_3054

@[reducible] noncomputable def ec60404_2604_1_3056 :
    Nat :=
  Nat.add ec60404_2604_1_2813 ec60404_2604_1_2304

@[reducible] noncomputable def ec60404_2604_1_3057 :
    Nat :=
  Nat.add ec60404_2604_1_2114 ec60404_2604_1_2865

@[reducible] noncomputable def ec60404_2604_1_3058 :
    Nat :=
  Nat.add ec60404_2604_1_2350 ec60404_2604_1_2809

@[reducible] noncomputable def ec60404_2604_1_3059 :
    Nat :=
  Nat.add ec60404_2604_1_2342 ec60404_2604_1_2807

@[reducible] noncomputable def ec60404_2604_1_3060 :
    Nat :=
  Nat.add ec60404_2604_1_2878 ec60404_2604_1_2152

@[reducible] noncomputable def ec60404_2604_1_3061 :
    Nat :=
  Nat.mul (Nat.succ (nat_lit 35224541888300270631950887097426457395199)) ec60404_2604_1_3058

@[reducible] noncomputable def ec60404_2604_1_3062 :
    Nat :=
  ec60404_2604_1_81 ec60404_2604_1_3059

@[reducible] noncomputable def ec60404_2604_1_3063 :
    Nat :=
  ec60404_2604_1_31 ec60404_2604_1_3060

@[reducible] noncomputable def ec60404_2604_1_3064 :
    Nat :=
  Nat.add ec60404_2604_1_2647 ec60404_2604_1_2659

@[reducible] noncomputable def ec60404_2604_1_3065 :
    Nat :=
  ec60404_2604_1_2222 ec60404_2604_1_2875

@[reducible] noncomputable def ec60404_2604_1_3066 :
    Nat :=
  Nat.add ec60404_2604_1_2648 ec60404_2604_1_2665

@[reducible] noncomputable def ec60404_2604_1_3067 :
    Nat :=
  Nat.add ec60404_2604_1_2602 ec60404_2604_1_2695

@[reducible] noncomputable def ec60404_2604_1_3068 :
    Nat :=
  ec60404_2604_1_59 ec60404_2604_1_3065

@[reducible] noncomputable def ec60404_2604_1_3069 :
    Nat :=
  Nat.add ec60404_2604_1_2928 ec60404_2604_1_2069

@[reducible] noncomputable def ec60404_2604_1_3070 :
    Nat :=
  ec60404_2604_1_38 ec60404_2604_1_3066

@[reducible] noncomputable def ec60404_2604_1_3071 :
    Nat :=
  Nat.add ec60404_2604_1_2786 ec60404_2604_1_2475

@[reducible] noncomputable def ec60404_2604_1_3072 :
    Nat :=
  ec60404_2604_1_37 ec60404_2604_1_3069

@[reducible] noncomputable def ec60404_2604_1_3073 :
    Nat :=
  Nat.add ec60404_2604_1_2426 ec60404_2604_1_2825

@[reducible] noncomputable def ec60404_2604_1_3074 :
    Nat :=
  Nat.add ec60404_2604_1_2590 ec60404_2604_1_2749

@[reducible] noncomputable def ec60404_2604_1_3075 :
    Nat :=
  ec60404_2604_1_52 ec60404_2604_1_3073

@[reducible] noncomputable def ec60404_2604_1_3076 :
    Nat :=
  Nat.add ec60404_2604_1_2460 ec60404_2604_1_2820

@[reducible] noncomputable def ec60404_2604_1_3077 :
    Nat :=
  Nat.add ec60404_2604_1_2773 ec60404_2604_1_2547

@[reducible] noncomputable def ec60404_2604_1_3078 :
    Nat :=
  Nat.add ec60404_2604_1_2508 ec60404_2604_1_2802

@[reducible] noncomputable def ec60404_2604_1_3079 :
    Nat :=
  Nat.add ec60404_2604_1_2685 ec60404_2604_1_2679

@[reducible] noncomputable def ec60404_2604_1_3080 :
    Nat :=
  Nat.add ec60404_2604_1_2814 ec60404_2604_1_2490

@[reducible] noncomputable def ec60404_2604_1_3081 :
    Nat :=
  ec60404_2604_1_37 ec60404_2604_1_3078

@[reducible] noncomputable def ec60404_2604_1_3082 :
    Nat :=
  Nat.add ec60404_2604_1_2947 ec60404_2604_1_2106

@[reducible] noncomputable def ec60404_2604_1_3083 :
    Nat :=
  ec60404_2604_1_38 ec60404_2604_1_3079

@[reducible] noncomputable def ec60404_2604_1_3084 :
    Nat :=
  Nat.mul (Nat.succ (nat_lit 108662672588799)) ec60404_2604_1_3080

@[reducible] noncomputable def ec60404_2604_1_3085 :
    Nat :=
  Nat.add ec60404_2604_1_2333 ec60404_2604_1_2889

@[reducible] noncomputable def ec60404_2604_1_3086 :
    Nat :=
  ec60404_2604_1_31 ec60404_2604_1_3082

@[reducible] noncomputable def ec60404_2604_1_3087 :
    Nat :=
  Nat.add ec60404_2604_1_2643 ec60404_2604_1_2745

@[reducible] noncomputable def ec60404_2604_1_3088 :
    Nat :=
  Nat.add ec60404_2604_1_2686 ec60404_2604_1_2703

@[reducible] noncomputable def ec60404_2604_1_3089 :
    Nat :=
  Nat.add ec60404_2604_1_2916 ec60404_2604_1_2270

@[reducible] noncomputable def ec60404_2604_1_3090 :
    Nat :=
  ec60404_2604_1_0 ec60404_2604_1_3085

@[reducible] noncomputable def ec60404_2604_1_3091 :
    Nat :=
  Nat.add ec60404_2604_1_2528 ec60404_2604_1_2817

@[reducible] noncomputable def ec60404_2604_1_3092 :
    Nat :=
  ec60404_2604_1_18 ec60404_2604_1_3089

@[reducible] noncomputable def ec60404_2604_1_3093 :
    Nat :=
  Nat.add ec60404_2604_1_2668 ec60404_2604_1_2736

@[reducible] noncomputable def ec60404_2604_1_3094 :
    Nat :=
  ec60404_2604_1_31 ec60404_2604_1_3091

@[reducible] noncomputable def ec60404_2604_1_3095 :
    Nat :=
  Nat.add ec60404_2604_1_2680 ec60404_2604_1_2730

@[reducible] noncomputable def ec60404_2604_1_3096 :
    Nat :=
  Nat.add ec60404_2604_1_2468 ec60404_2604_1_2858

@[reducible] noncomputable def ec60404_2604_1_3097 :
    Nat :=
  ec60404_2604_1_59 ec60404_2604_1_3096

@[reducible] noncomputable def ec60404_2604_1_3098 :
    Nat :=
  ec60404_2604_1_38 ec60404_2604_1_3095

@[reducible] noncomputable def ec60404_2604_1_3099 :
    Nat :=
  Nat.add ec60404_2604_1_2850 ec60404_2604_1_2509

@[reducible] noncomputable def ec60404_2604_1_3100 :
    Nat :=
  Nat.add ec60404_2604_1_2495 ec60404_2604_1_2864

@[reducible] noncomputable def ec60404_2604_1_3101 :
    Nat :=
  Nat.add ec60404_2604_1_2739 ec60404_2604_1_2692

@[reducible] noncomputable def ec60404_2604_1_3102 :
    Nat :=
  Nat.add ec60404_2604_1_2172 ec60404_2604_1_2971

@[reducible] noncomputable def ec60404_2604_1_3103 :
    Nat :=
  Nat.add ec60404_2604_1_2715 ec60404_2604_1_2721

@[reducible] noncomputable def ec60404_2604_1_3104 :
    Nat :=
  ec60404_2604_1_48 ec60404_2604_1_3101

@[reducible] noncomputable def ec60404_2604_1_3105 :
    Nat :=
  Nat.mul (Nat.succ (nat_lit 281474976710655999)) ec60404_2604_1_3100

@[reducible] noncomputable def ec60404_2604_1_3106 :
    Nat :=
  ec60404_2604_1_36 ec60404_2604_1_3099

@[reducible] noncomputable def ec60404_2604_1_3107 :
    Nat :=
  Nat.add ec60404_2604_1_2699 ec60404_2604_1_2752

@[reducible] noncomputable def ec60404_2604_1_3108 :
    Nat :=
  Nat.add ec60404_2604_1_2697 ec60404_2604_1_2756

@[reducible] noncomputable def ec60404_2604_1_3109 :
    Nat :=
  Nat.add ec60404_2604_1_2709 ec60404_2604_1_2748

@[reducible] noncomputable def ec60404_2604_1_3110 :
    Nat :=
  ec60404_2604_1_38 ec60404_2604_1_3107

@[reducible] noncomputable def ec60404_2604_1_3111 :
    Nat :=
  Nat.add ec60404_2604_1_2949 ec60404_2604_1_2323

@[reducible] noncomputable def ec60404_2604_1_3112 :
    Nat :=
  Nat.add ec60404_2604_1_2719 ec60404_2604_1_2744

@[reducible] noncomputable def ec60404_2604_1_3113 :
    Nat :=
  ec60404_2604_1_73 ec60404_2604_1_3111

@[reducible] noncomputable def ec60404_2604_1_3114 :
    Nat :=
  Nat.add ec60404_2604_1_2662 ec60404_2604_1_2803

@[reducible] noncomputable def ec60404_2604_1_3115 :
    Nat :=
  Nat.add ec60404_2604_1_2931 ec60404_2604_1_2412

@[reducible] noncomputable def ec60404_2604_1_3116 :
    Nat :=
  Nat.add ec60404_2604_1_2810 ec60404_2604_1_2661

@[reducible] noncomputable def ec60404_2604_1_3117 :
    Nat :=
  Nat.add ec60404_2604_1_2243 ec60404_2604_1_2985

@[reducible] noncomputable def ec60404_2604_1_3118 :
    Nat :=
  Nat.add ec60404_2604_1_2449 ec60404_2604_1_2929

@[reducible] noncomputable def ec60404_2604_1_3119 :
    Nat :=
  ec60404_2604_1_59 ec60404_2604_1_3115

@[reducible] noncomputable def ec60404_2604_1_3120 :
    Nat :=
  Nat.add ec60404_2604_1_2766 ec60404_2604_1_2725

@[reducible] noncomputable def ec60404_2604_1_3121 :
    Nat :=
  Nat.add ec60404_2604_1_2793 ec60404_2604_1_2717

@[reducible] noncomputable def ec60404_2604_1_3122 :
    Nat :=
  Nat.add ec60404_2604_1_2569 ec60404_2604_1_2899

@[reducible] noncomputable def ec60404_2604_1_3123 :
    Nat :=
  Nat.add ec60404_2604_1_2789 ec60404_2604_1_2722

@[reducible] noncomputable def ec60404_2604_1_3124 :
    Nat :=
  Nat.add ec60404_2604_1_2552 ec60404_2604_1_2911

@[reducible] noncomputable def ec60404_2604_1_3125 :
    Nat :=
  Nat.add ec60404_2604_1_2554 ec60404_2604_1_2908

@[reducible] noncomputable def ec60404_2604_1_3126 :
    Nat :=
  Nat.add ec60404_2604_1_2894 ec60404_2604_1_2588

@[reducible] noncomputable def ec60404_2604_1_3127 :
    Nat :=
  Nat.mul (Nat.succ (nat_lit 19342813113834066795298815999)) ec60404_2604_1_3122

@[reducible] noncomputable def ec60404_2604_1_3128 :
    Nat :=
  ec60404_2604_1_52 ec60404_2604_1_3123

@[reducible] noncomputable def ec60404_2604_1_3129 :
    Nat :=
  ec60404_2604_1_60 ec60404_2604_1_3126

@[reducible] noncomputable def ec60404_2604_1_3130 :
    Nat :=
  Nat.add ec60404_2604_1_2653 ec60404_2604_1_2872

@[reducible] noncomputable def ec60404_2604_1_3131 :
    Nat :=
  Nat.add ec60404_2604_1_2795 ec60404_2604_1_2754

@[reducible] noncomputable def ec60404_2604_1_3132 :
    Nat :=
  Nat.add ec60404_2604_1_2753 ec60404_2604_1_2796

@[reducible] noncomputable def ec60404_2604_1_3133 :
    Nat :=
  Nat.add ec60404_2604_1_2654 ec60404_2604_1_2886

@[reducible] noncomputable def ec60404_2604_1_3134 :
    Nat :=
  Nat.add ec60404_2604_1_2624 ec60404_2604_1_2903

@[reducible] noncomputable def ec60404_2604_1_3135 :
    Nat :=
  Nat.add ec60404_2604_1_2874 ec60404_2604_1_2672

@[reducible] noncomputable def ec60404_2604_1_3136 :
    Nat :=
  ec60404_2604_1_52 ec60404_2604_1_3135

@[reducible] noncomputable def ec60404_2604_1_3137 :
    Nat :=
  Nat.add ec60404_2604_1_2177 ec60404_2604_1_3042

@[reducible] noncomputable def ec60404_2604_1_3138 :
    Nat :=
  Nat.add ec60404_2604_1_2417 ec60404_2604_1_3007

@[reducible] noncomputable def ec60404_2604_1_3139 :
    Nat :=
  Nat.add ec60404_2604_1_2765 ec60404_2604_1_2823

@[reducible] noncomputable def ec60404_2604_1_3140 :
    Nat :=
  Nat.add ec60404_2604_1_2244 ec60404_2604_1_3050

@[reducible] noncomputable def ec60404_2604_1_3141 :
    Nat :=
  Nat.add ec60404_2604_1_2833 ec60404_2604_1_2774

@[reducible] noncomputable def ec60404_2604_1_3142 :
    Nat :=
  Nat.add ec60404_2604_1_2794 ec60404_2604_1_2822

@[reducible] noncomputable def ec60404_2604_1_3143 :
    Nat :=
  Nat.add ec60404_2604_1_2642 ec60404_2604_1_2959

@[reducible] noncomputable def ec60404_2604_1_3144 :
    Nat :=
  Nat.add ec60404_2604_1_2763 ec60404_2604_1_2880

@[reducible] noncomputable def ec60404_2604_1_3145 :
    Nat :=
  Nat.add ec60404_2604_1_2701 ec60404_2604_1_2934

@[reducible] noncomputable def ec60404_2604_1_3146 :
    Nat :=
  Nat.add ec60404_2604_1_2848 ec60404_2604_1_2811

@[reducible] noncomputable def ec60404_2604_1_3147 :
    Nat :=
  Nat.mul (Nat.succ (nat_lit 10141204801825835211973625643006399)) ec60404_2604_1_3145

@[reducible] noncomputable def ec60404_2604_1_3148 :
    Nat :=
  Nat.add ec60404_2604_1_2543 ec60404_2604_1_3018

@[reducible] noncomputable def ec60404_2604_1_3149 :
    Nat :=
  Nat.add ec60404_2604_1_2887 ec60404_2604_1_2787

@[reducible] noncomputable def ec60404_2604_1_3150 :
    Nat :=
  ec60404_2604_1_38 ec60404_2604_1_3148

@[reducible] noncomputable def ec60404_2604_1_3151 :
    Nat :=
  Nat.add ec60404_2604_1_2764 ec60404_2604_1_2923

@[reducible] noncomputable def ec60404_2604_1_3152 :
    Nat :=
  Nat.add ec60404_2604_1_2907 ec60404_2604_1_2781

@[reducible] noncomputable def ec60404_2604_1_3153 :
    Nat :=
  Nat.add ec60404_2604_1_2678 ec60404_2604_1_2983

@[reducible] noncomputable def ec60404_2604_1_3154 :
    Nat :=
  Nat.add ec60404_2604_1_2711 ec60404_2604_1_2966

@[reducible] noncomputable def ec60404_2604_1_3155 :
    Nat :=
  Nat.add ec60404_2604_1_2843 ec60404_2604_1_2867

@[reducible] noncomputable def ec60404_2604_1_3156 :
    Nat :=
  Nat.mul (Nat.succ (nat_lit 999)) ec60404_2604_1_3154

@[reducible] noncomputable def ec60404_2604_1_3157 :
    Nat :=
  Nat.add ec60404_2604_1_3052 ec60404_2604_1_2555

@[reducible] noncomputable def ec60404_2604_1_3158 :
    Nat :=
  Nat.add ec60404_2604_1_2925 ec60404_2604_1_2812

@[reducible] noncomputable def ec60404_2604_1_3159 :
    Nat :=
  Nat.add ec60404_2604_1_2866 ec60404_2604_1_2877

@[reducible] noncomputable def ec60404_2604_1_3160 :
    Nat :=
  Nat.add ec60404_2604_1_2710 ec60404_2604_1_3001

@[reducible] noncomputable def ec60404_2604_1_3161 :
    Nat :=
  Nat.add ec60404_2604_1_2567 ec60404_2604_1_3053

@[reducible] noncomputable def ec60404_2604_1_3162 :
    Nat :=
  ec60404_2604_1_38 ec60404_2604_1_3161

@[reducible] noncomputable def ec60404_2604_1_3163 :
    Nat :=
  Nat.add ec60404_2604_1_2487 ec60404_2604_1_3067

@[reducible] noncomputable def ec60404_2604_1_3164 :
    Nat :=
  Nat.add ec60404_2604_1_2995 ec60404_2604_1_2738

@[reducible] noncomputable def ec60404_2604_1_3165 :
    Nat :=
  Nat.add ec60404_2604_1_2926 ec60404_2604_1_2837

@[reducible] noncomputable def ec60404_2604_1_3166 :
    Nat :=
  Nat.add ec60404_2604_1_2876 ec60404_2604_1_2892

@[reducible] noncomputable def ec60404_2604_1_3167 :
    Nat :=
  ec60404_2604_1_48 ec60404_2604_1_3164

@[reducible] noncomputable def ec60404_2604_1_3168 :
    Nat :=
  Nat.add ec60404_2604_1_2384 ec60404_2604_1_3087

@[reducible] noncomputable def ec60404_2604_1_3169 :
    Nat :=
  Nat.add ec60404_2604_1_2868 ec60404_2604_1_2909

@[reducible] noncomputable def ec60404_2604_1_3170 :
    Nat :=
  Nat.add ec60404_2604_1_2869 ec60404_2604_1_2910

@[reducible] noncomputable def ec60404_2604_1_3171 :
    Nat :=
  Nat.add ec60404_2604_1_2888 ec60404_2604_1_2896

@[reducible] noncomputable def ec60404_2604_1_3173 :
    Nat :=
  Nat.add ec60404_2604_1_2828 ec60404_2604_1_2964

@[reducible] noncomputable def ec60404_2604_1_3174 :
    Nat :=
  Nat.add ec60404_2604_1_2606 ec60404_2604_1_3064

@[reducible] noncomputable def ec60404_2604_1_3175 :
    Nat :=
  Nat.add ec60404_2604_1_2806 ec60404_2604_1_2997

@[reducible] noncomputable def ec60404_2604_1_3176 :
    Nat :=
  ec60404_2604_1_38 ec60404_2604_1_3174

@[reducible] noncomputable def ec60404_2604_1_3177 :
    Nat :=
  Nat.add ec60404_2604_1_2946 ec60404_2604_1_2893

@[reducible] noncomputable def ec60404_2604_1_3178 :
    Nat :=
  Nat.add ec60404_2604_1_2845 ec60404_2604_1_2980

@[reducible] noncomputable def ec60404_2604_1_3179 :
    Nat :=
  Nat.add ec60404_2604_1_2883 ec60404_2604_1_2968

@[reducible] noncomputable def ec60404_2604_1_3180 :
    Nat :=
  Nat.add ec60404_2604_1_2915 ec60404_2604_1_2960

@[reducible] noncomputable def ec60404_2604_1_3181 :
    Nat :=
  Nat.add ec60404_2604_1_2933 ec60404_2604_1_2944

@[reducible] noncomputable def ec60404_2604_1_3183 :
    Nat :=
  Nat.add ec60404_2604_1_2851 ec60404_2604_1_3011

@[reducible] noncomputable def ec60404_2604_1_3184 :
    Nat :=
  Nat.add ec60404_2604_1_2656 ec60404_2604_1_3088

@[reducible] noncomputable def ec60404_2604_1_3185 :
    Nat :=
  ec60404_2604_1_38 ec60404_2604_1_3184

@[reducible] noncomputable def ec60404_2604_1_3186 :
    Nat :=
  Nat.add ec60404_2604_1_2963 ec60404_2604_1_2957

@[reducible] noncomputable def ec60404_2604_1_3187 :
    Nat :=
  Nat.add ec60404_2604_1_2988 ec60404_2604_1_2943

@[reducible] noncomputable def ec60404_2604_1_3188 :
    Nat :=
  Nat.add ec60404_2604_1_2942 ec60404_2604_1_2993

@[reducible] noncomputable def ec60404_2604_1_3189 :
    Nat :=
  Nat.add ec60404_2604_1_2945 ec60404_2604_1_3000

@[reducible] noncomputable def ec60404_2604_1_3190 :
    Nat :=
  Nat.add ec60404_2604_1_2965 ec60404_2604_1_2972

@[reducible] noncomputable def ec60404_2604_1_3191 :
    Nat :=
  Nat.add ec60404_2604_1_2669 ec60404_2604_1_3112

@[reducible] noncomputable def ec60404_2604_1_3192 :
    Nat :=
  Nat.add ec60404_2604_1_2969 ec60404_2604_1_2975

@[reducible] noncomputable def ec60404_2604_1_3193 :
    Nat :=
  Nat.add ec60404_2604_1_2599 ec60404_2604_1_3121

@[reducible] noncomputable def ec60404_2604_1_3194 :
    Nat :=
  Nat.add ec60404_2604_1_3028 ec60404_2604_1_2905

@[reducible] noncomputable def ec60404_2604_1_3195 :
    Nat :=
  Nat.add ec60404_2604_1_3103 ec60404_2604_1_2708

@[reducible] noncomputable def ec60404_2604_1_3196 :
    Nat :=
  ec60404_2604_1_52 ec60404_2604_1_3195

@[reducible] noncomputable def ec60404_2604_1_3197 :
    Nat :=
  Nat.add ec60404_2604_1_2632 ec60404_2604_1_3124

@[reducible] noncomputable def ec60404_2604_1_3198 :
    Nat :=
  Nat.add ec60404_2604_1_2681 ec60404_2604_1_3117

@[reducible] noncomputable def ec60404_2604_1_3199 :
    Nat :=
  Nat.add ec60404_2604_1_2948 ec60404_2604_1_3020

@[reducible] noncomputable def ec60404_2604_1_3200 :
    Nat :=
  Nat.add ec60404_2604_1_2912 ec60404_2604_1_3049

@[reducible] noncomputable def ec60404_2604_1_3201 :
    Nat :=
  Nat.add ec60404_2604_1_2936 ec60404_2604_1_3035

@[reducible] noncomputable def ec60404_2604_1_3202 :
    Nat :=
  Nat.add ec60404_2604_1_2930 ec60404_2604_1_3048

@[reducible] noncomputable def ec60404_2604_1_3203 :
    Nat :=
  Nat.add ec60404_2604_1_3046 ec60404_2604_1_2940

@[reducible] noncomputable def ec60404_2604_1_3204 :
    Nat :=
  Nat.add ec60404_2604_1_2663 ec60404_2604_1_3134

@[reducible] noncomputable def ec60404_2604_1_3205 :
    Nat :=
  Nat.add ec60404_2604_1_2696 ec60404_2604_1_3132

@[reducible] noncomputable def ec60404_2604_1_3206 :
    Nat :=
  Nat.add ec60404_2604_1_2994 ec60404_2604_1_3019

@[reducible] noncomputable def ec60404_2604_1_3207 :
    Nat :=
  Nat.add ec60404_2604_1_2747 ec60404_2604_1_3125

@[reducible] noncomputable def ec60404_2604_1_3208 :
    Nat :=
  Nat.add ec60404_2604_1_2979 ec60404_2604_1_3029

@[reducible] noncomputable def ec60404_2604_1_3209 :
    Nat :=
  Nat.add ec60404_2604_1_2920 ec60404_2604_1_3072

@[reducible] noncomputable def ec60404_2604_1_3210 :
    Nat :=
  Nat.add ec60404_2604_1_3044 ec60404_2604_1_2976

@[reducible] noncomputable def ec60404_2604_1_3211 :
    Nat :=
  Nat.add ec60404_2604_1_3003 ec60404_2604_1_3033

@[reducible] noncomputable def ec60404_2604_1_3212 :
    Nat :=
  Nat.add ec60404_2604_1_2849 ec60404_2604_1_3102

@[reducible] noncomputable def ec60404_2604_1_3213 :
    Nat :=
  Nat.add ec60404_2604_1_2760 ec60404_2604_1_3137

@[reducible] noncomputable def ec60404_2604_1_3214 :
    Nat :=
  Nat.add ec60404_2604_1_2989 ec60404_2604_1_3062

@[reducible] noncomputable def ec60404_2604_1_3215 :
    Nat :=
  Nat.add ec60404_2604_1_2622 ec60404_2604_1_3152

@[reducible] noncomputable def ec60404_2604_1_3216 :
    Nat :=
  Nat.add ec60404_2604_1_3026 ec60404_2604_1_3051

@[reducible] noncomputable def ec60404_2604_1_3217 :
    Nat :=
  Nat.add ec60404_2604_1_2755 ec60404_2604_1_3144

@[reducible] noncomputable def ec60404_2604_1_3219 :
    Nat :=
  Nat.add ec60404_2604_1_2924 ec60404_2604_1_3118

@[reducible] noncomputable def ec60404_2604_1_3220 :
    Nat :=
  Nat.add ec60404_2604_1_3006 ec60404_2604_1_3076

@[reducible] noncomputable def ec60404_2604_1_3221 :
    Nat :=
  Nat.add ec60404_2604_1_3047 ec60404_2604_1_3055

@[reducible] noncomputable def ec60404_2604_1_3222 :
    Nat :=
  Nat.add ec60404_2604_1_2838 ec60404_2604_1_3141

@[reducible] noncomputable def ec60404_2604_1_3223 :
    Nat :=
  Nat.add ec60404_2604_1_2655 ec60404_2604_1_3171

@[reducible] noncomputable def ec60404_2604_1_3224 :
    Nat :=
  Nat.add ec60404_2604_1_3013 ec60404_2604_1_3084

@[reducible] noncomputable def ec60404_2604_1_3225 :
    Nat :=
  Nat.add ec60404_2604_1_3094 ec60404_2604_1_3009

@[reducible] noncomputable def ec60404_2604_1_3226 :
    Nat :=
  Nat.add ec60404_2604_1_2775 ec60404_2604_1_3155

@[reducible] noncomputable def ec60404_2604_1_3227 :
    Nat :=
  Nat.add ec60404_2604_1_3092 ec60404_2604_1_3027

@[reducible] noncomputable def ec60404_2604_1_3228 :
    Nat :=
  Nat.add ec60404_2604_1_2860 ec60404_2604_1_3146

@[reducible] noncomputable def ec60404_2604_1_3229 :
    Nat :=
  Nat.add ec60404_2604_1_2834 ec60404_2604_1_3170

@[reducible] noncomputable def ec60404_2604_1_3230 :
    Nat :=
  Nat.add ec60404_2604_1_3129 ec60404_2604_1_3022

@[reducible] noncomputable def ec60404_2604_1_3231 :
    Nat :=
  Nat.add ec60404_2604_1_2846 ec60404_2604_1_3166

@[reducible] noncomputable def ec60404_2604_1_3232 :
    Nat :=
  Nat.add ec60404_2604_1_3070 ec60404_2604_1_3098

@[reducible] noncomputable def ec60404_2604_1_3233 :
    Nat :=
  Nat.add ec60404_2604_1_2854 ec60404_2604_1_3169

@[reducible] noncomputable def ec60404_2604_1_3234 :
    Nat :=
  Nat.add ec60404_2604_1_3063 ec60404_2604_1_3113

@[reducible] noncomputable def ec60404_2604_1_3235 :
    Nat :=
  Nat.add ec60404_2604_1_3090 ec60404_2604_1_3086

@[reducible] noncomputable def ec60404_2604_1_3236 :
    Nat :=
  Nat.add ec60404_2604_1_2904 ec60404_2604_1_3168

@[reducible] noncomputable def ec60404_2604_1_3237 :
    Nat :=
  Nat.add ec60404_2604_1_3149 ec60404_2604_1_2987

@[reducible] noncomputable def ec60404_2604_1_3238 :
    Nat :=
  Nat.add ec60404_2604_1_3083 ec60404_2604_1_3110

@[reducible] noncomputable def ec60404_2604_1_3239 :
    Nat :=
  Nat.add ec60404_2604_1_3040 ec60404_2604_1_3138

@[reducible] noncomputable def ec60404_2604_1_3240 :
    Nat :=
  Nat.add ec60404_2604_1_3002 ec60404_2604_1_3150

@[reducible] noncomputable def ec60404_2604_1_3241 :
    Nat :=
  Nat.add ec60404_2604_1_3097 ec60404_2604_1_3105

@[reducible] noncomputable def ec60404_2604_1_3242 :
    Nat :=
  Nat.add ec60404_2604_1_2961 ec60404_2604_1_3163

@[reducible] noncomputable def ec60404_2604_1_3243 :
    Nat :=
  Nat.add ec60404_2604_1_3074 ec60404_2604_1_3133

@[reducible] noncomputable def ec60404_2604_1_3244 :
    Nat :=
  Nat.add ec60404_2604_1_3108 ec60404_2604_1_3116

@[reducible] noncomputable def ec60404_2604_1_3245 :
    Nat :=
  Nat.add ec60404_2604_1_3114 ec60404_2604_1_3109

@[reducible] noncomputable def ec60404_2604_1_3246 :
    Nat :=
  Nat.add ec60404_2604_1_2805 ec60404_2604_1_3189

@[reducible] noncomputable def ec60404_2604_1_3247 :
    Nat :=
  Nat.add ec60404_2604_1_3021 ec60404_2604_1_3159

@[reducible] noncomputable def ec60404_2604_1_3248 :
    Nat :=
  Nat.add ec60404_2604_1_2891 ec60404_2604_1_3187

@[reducible] noncomputable def ec60404_2604_1_3249 :
    Nat :=
  Nat.add ec60404_2604_1_2670 ec60404_2604_1_3214

@[reducible] noncomputable def ec60404_2604_1_3250 :
    Nat :=
  Nat.add ec60404_2604_1_3120 ec60404_2604_1_3130

@[reducible] noncomputable def ec60404_2604_1_3251 :
    Nat :=
  Nat.add ec60404_2604_1_2999 ec60404_2604_1_3177

@[reducible] noncomputable def ec60404_2604_1_3252 :
    Nat :=
  Nat.add ec60404_2604_1_3071 ec60404_2604_1_3157

@[reducible] noncomputable def ec60404_2604_1_3253 :
    Nat :=
  Nat.add ec60404_2604_1_3075 ec60404_2604_1_3167

@[reducible] noncomputable def ec60404_2604_1_3254 :
    Nat :=
  Nat.add ec60404_2604_1_2984 ec60404_2604_1_3191

@[reducible] noncomputable def ec60404_2604_1_3255 :
    Nat :=
  Nat.add ec60404_2604_1_3034 ec60404_2604_1_3180

@[reducible] noncomputable def ec60404_2604_1_3256 :
    Nat :=
  Nat.add ec60404_2604_1_3093 ec60404_2604_1_3160

@[reducible] noncomputable def ec60404_2604_1_3257 :
    Nat :=
  Nat.add ec60404_2604_1_3185 ec60404_2604_1_3068

@[reducible] noncomputable def ec60404_2604_1_3258 :
    Nat :=
  Nat.add ec60404_2604_1_2992 ec60404_2604_1_3208

@[reducible] noncomputable def ec60404_2604_1_3259 :
    Nat :=
  Nat.add ec60404_2604_1_3056 ec60404_2604_1_3193

@[reducible] noncomputable def ec60404_2604_1_3260 :
    Nat :=
  Nat.add ec60404_2604_1_3136 ec60404_2604_1_3162

@[reducible] noncomputable def ec60404_2604_1_3262 :
    Nat :=
  Nat.add ec60404_2604_1_3104 ec60404_2604_1_3186

@[reducible] noncomputable def ec60404_2604_1_3263 :
    Nat :=
  Nat.add ec60404_2604_1_3014 ec60404_2604_1_3216

@[reducible] noncomputable def ec60404_2604_1_3264 :
    Nat :=
  Nat.add ec60404_2604_1_2881 ec60404_2604_1_3230

@[reducible] noncomputable def ec60404_2604_1_3265 :
    Nat :=
  Nat.add ec60404_2604_1_3131 ec60404_2604_1_3188

@[reducible] noncomputable def ec60404_2604_1_3266 :
    Nat :=
  Nat.add ec60404_2604_1_3158 ec60404_2604_1_3173

@[reducible] noncomputable def ec60404_2604_1_3267 :
    Nat :=
  Nat.add ec60404_2604_1_2958 ec60404_2604_1_3232

@[reducible] noncomputable def ec60404_2604_1_3268 :
    Nat :=
  Nat.add ec60404_2604_1_3128 ec60404_2604_1_3206

@[reducible] noncomputable def ec60404_2604_1_3269 :
    Nat :=
  Nat.add ec60404_2604_1_3165 ec60404_2604_1_3178

@[reducible] noncomputable def ec60404_2604_1_3270 :
    Nat :=
  Nat.add ec60404_2604_1_3077 ec60404_2604_1_3219

@[reducible] noncomputable def ec60404_2604_1_3271 :
    Nat :=
  Nat.add ec60404_2604_1_3081 ec60404_2604_1_3221

@[reducible] noncomputable def ec60404_2604_1_3272 :
    Nat :=
  Nat.add ec60404_2604_1_3151 ec60404_2604_1_3192

@[reducible] noncomputable def ec60404_2604_1_3273 :
    Nat :=
  Nat.add ec60404_2604_1_3196 ec60404_2604_1_3156

@[reducible] noncomputable def ec60404_2604_1_3274 :
    Nat :=
  Nat.add ec60404_2604_1_3008 ec60404_2604_1_3238

@[reducible] noncomputable def ec60404_2604_1_3275 :
    Nat :=
  Nat.add ec60404_2604_1_3153 ec60404_2604_1_3201

@[reducible] noncomputable def ec60404_2604_1_3276 :
    Nat :=
  Nat.add ec60404_2604_1_3106 ec60404_2604_1_3225

@[reducible] noncomputable def ec60404_2604_1_3278 :
    Nat :=
  Nat.add ec60404_2604_1_3061 ec60404_2604_1_3241

@[reducible] noncomputable def ec60404_2604_1_3281 :
    Nat :=
  Nat.add ec60404_2604_1_3202 ec60404_2604_1_3183

@[reducible] noncomputable def ec60404_2604_1_3282 :
    Nat :=
  Nat.add ec60404_2604_1_3139 ec60404_2604_1_3229

@[reducible] noncomputable def ec60404_2604_1_3284 :
    Nat :=
  Nat.add ec60404_2604_1_3217 ec60404_2604_1_3175

@[reducible] noncomputable def ec60404_2604_1_3285 :
    Nat :=
  Nat.add ec60404_2604_1_3127 ec60404_2604_1_3240

@[reducible] noncomputable def ec60404_2604_1_3286 :
    Nat :=
  Nat.add ec60404_2604_1_3142 ec60404_2604_1_3233

@[reducible] noncomputable def ec60404_2604_1_3287 :
    Nat :=
  Nat.add ec60404_2604_1_3197 ec60404_2604_1_3205

@[reducible] noncomputable def ec60404_2604_1_3288 :
    Nat :=
  Nat.add ec60404_2604_1_3181 ec60404_2604_1_3222

@[reducible] noncomputable def ec60404_2604_1_3289 :
    Nat :=
  Nat.add ec60404_2604_1_3140 ec60404_2604_1_3246

@[reducible] noncomputable def ec60404_2604_1_3290 :
    Nat :=
  Nat.add ec60404_2604_1_3119 ec60404_2604_1_3253

@[reducible] noncomputable def ec60404_2604_1_3291 :
    Nat :=
  Nat.add ec60404_2604_1_3190 ec60404_2604_1_3228

@[reducible] noncomputable def ec60404_2604_1_3293 :
    Nat :=
  Nat.add ec60404_2604_1_2829 ec60404_2604_1_3273

@[reducible] noncomputable def ec60404_2604_1_3294 :
    Nat :=
  Nat.add ec60404_2604_1_3204 ec60404_2604_1_3226

@[reducible] noncomputable def ec60404_2604_1_3295 :
    Nat :=
  Nat.add ec60404_2604_1_3213 ec60404_2604_1_3220

@[reducible] noncomputable def ec60404_2604_1_3297 :
    Nat :=
  Nat.add ec60404_2604_1_3227 ec60404_2604_1_3209

@[reducible] noncomputable def ec60404_2604_1_3298 :
    Nat :=
  Nat.add ec60404_2604_1_3143 ec60404_2604_1_3255

@[reducible] noncomputable def ec60404_2604_1_3299 :
    Nat :=
  Nat.add ec60404_2604_1_3234 ec60404_2604_1_3203

@[reducible] noncomputable def ec60404_2604_1_3300 :
    Nat :=
  Nat.add ec60404_2604_1_3198 ec60404_2604_1_3243

@[reducible] noncomputable def ec60404_2604_1_3301 :
    Nat :=
  Nat.add ec60404_2604_1_3215 ec60404_2604_1_3231

@[reducible] noncomputable def ec60404_2604_1_3302 :
    Nat :=
  Nat.add ec60404_2604_1_3147 ec60404_2604_1_3260

@[reducible] noncomputable def ec60404_2604_1_3303 :
    Nat :=
  Nat.add ec60404_2604_1_3207 ec60404_2604_1_3244

@[reducible] noncomputable def ec60404_2604_1_3304 :
    Nat :=
  Nat.add ec60404_2604_1_3176 ec60404_2604_1_3257

@[reducible] noncomputable def ec60404_2604_1_3305 :
    Nat :=
  Nat.add ec60404_2604_1_3200 ec60404_2604_1_3256

@[reducible] noncomputable def ec60404_2604_1_3306 :
    Nat :=
  Nat.add ec60404_2604_1_3235 ec60404_2604_1_3249

@[reducible] noncomputable def ec60404_2604_1_3307 :
    Nat :=
  Nat.add ec60404_2604_1_3248 ec60404_2604_1_3237

@[reducible] noncomputable def ec60404_2604_1_3308 :
    Nat :=
  Nat.add ec60404_2604_1_3245 ec60404_2604_1_3250

@[reducible] noncomputable def ec60404_2604_1_3310 :
    Nat :=
  Nat.add ec60404_2604_1_3251 ec60404_2604_1_3252

@[reducible] noncomputable def ec60404_2604_1_3311 :
    Nat :=
  Nat.add ec60404_2604_1_3211 ec60404_2604_1_3276

@[reducible] noncomputable def ec60404_2604_1_3312 :
    Nat :=
  Nat.add ec60404_2604_1_3224 ec60404_2604_1_3271

@[reducible] noncomputable def ec60404_2604_1_3313 :
    Nat :=
  Nat.add ec60404_2604_1_3179 ec60404_2604_1_3286

@[reducible] noncomputable def ec60404_2604_1_3314 :
    Nat :=
  Nat.add ec60404_2604_1_3194 ec60404_2604_1_3282

@[reducible] noncomputable def ec60404_2604_1_3315 :
    Nat :=
  Nat.add ec60404_2604_1_3254 ec60404_2604_1_3259

@[reducible] noncomputable def ec60404_2604_1_3316 :
    Nat :=
  Nat.add ec60404_2604_1_3223 ec60404_2604_1_3281

@[reducible] noncomputable def ec60404_2604_1_3318 :
    Nat :=
  Nat.add ec60404_2604_1_3274 ec60404_2604_1_3247

@[reducible] noncomputable def ec60404_2604_1_3319 :
    Nat :=
  Nat.add ec60404_2604_1_3264 ec60404_2604_1_3258

@[reducible] noncomputable def ec60404_2604_1_3321 :
    Nat :=
  Nat.add ec60404_2604_1_3242 ec60404_2604_1_3284

@[reducible] noncomputable def ec60404_2604_1_3322 :
    Nat :=
  Nat.add ec60404_2604_1_3236 ec60404_2604_1_3287

@[reducible] noncomputable def ec60404_2604_1_3323 :
    Nat :=
  Nat.add ec60404_2604_1_3263 ec60404_2604_1_3267

@[reducible] noncomputable def ec60404_2604_1_3324 :
    Nat :=
  Nat.add ec60404_2604_1_3262 ec60404_2604_1_3285

@[reducible] noncomputable def ec60404_2604_1_3325 :
    Nat :=
  Nat.add ec60404_2604_1_3239 ec60404_2604_1_3303

@[reducible] noncomputable def ec60404_2604_1_3326 :
    Nat :=
  Nat.add ec60404_2604_1_3266 ec60404_2604_1_3288

@[reducible] noncomputable def ec60404_2604_1_3327 :
    Nat :=
  Nat.add ec60404_2604_1_3269 ec60404_2604_1_3291

@[reducible] noncomputable def ec60404_2604_1_3328 :
    Nat :=
  Nat.add ec60404_2604_1_3293 ec60404_2604_1_3268

@[reducible] noncomputable def ec60404_2604_1_3329 :
    Nat :=
  Nat.add ec60404_2604_1_3278 ec60404_2604_1_3290

@[reducible] noncomputable def ec60404_2604_1_3330 :
    Nat :=
  Nat.add ec60404_2604_1_3297 ec60404_2604_1_3298

@[reducible] noncomputable def ec60404_2604_1_3331 :
    Nat :=
  Nat.add ec60404_2604_1_3265 ec60404_2604_1_3311

@[reducible] noncomputable def ec60404_2604_1_3332 :
    Nat :=
  Nat.add ec60404_2604_1_3272 ec60404_2604_1_3312

@[reducible] noncomputable def ec60404_2604_1_3333 :
    Nat :=
  Nat.add ec60404_2604_1_3302 ec60404_2604_1_3304

@[reducible] noncomputable def ec60404_2604_1_3334 :
    Nat :=
  Nat.add ec60404_2604_1_3294 ec60404_2604_1_3307

@[reducible] noncomputable def ec60404_2604_1_3335 :
    Nat :=
  Nat.add ec60404_2604_1_3299 ec60404_2604_1_3306

@[reducible] noncomputable def ec60404_2604_1_3336 :
    Nat :=
  Nat.add ec60404_2604_1_3301 ec60404_2604_1_3310

@[reducible] noncomputable def ec60404_2604_1_3337 :
    Nat :=
  Nat.add ec60404_2604_1_3289 ec60404_2604_1_3323

@[reducible] noncomputable def ec60404_2604_1_3338 :
    Nat :=
  Nat.add ec60404_2604_1_3318 ec60404_2604_1_3319

@[reducible] noncomputable def ec60404_2604_1_3339 :
    Nat :=
  Nat.add ec60404_2604_1_3313 ec60404_2604_1_3326

@[reducible] noncomputable def ec60404_2604_1_3340 :
    Nat :=
  Nat.add ec60404_2604_1_3314 ec60404_2604_1_3327

@[reducible] noncomputable def ec60404_2604_1_3342 :
    Nat :=
  Nat.add ec60404_2604_1_3324 ec60404_2604_1_3329

@[reducible] noncomputable def ec60404_2604_1_3343 :
    Nat :=
  Nat.add ec60404_2604_1_3333 ec60404_2604_1_3328

@[reducible] noncomputable def ec60404_2604_1_3345 :
    Nat :=
  Nat.add ec60404_2604_1_3332 ec60404_2604_1_3330

@[reducible] noncomputable def ec60404_2604_1_3346 :
    Nat :=
  Nat.add ec60404_2604_1_3331 ec60404_2604_1_3335

@[reducible] noncomputable def ec60404_2604_1_3347 :
    Nat :=
  Nat.add ec60404_2604_1_3337 ec60404_2604_1_3338

@[reducible] noncomputable def ec60404_2604_1_3348 :
    Nat :=
  Nat.add ec60404_2604_1_3342 ec60404_2604_1_3343

@[reducible] noncomputable def ec60404_2604_1_3350 :
    Nat :=
  Nat.add ec60404_2604_1_3347 ec60404_2604_1_3348

@[reducible] noncomputable def ec60404_2604_1_3438 :
    Nat → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 12) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 12) ec60404_2604_1_69) :=
  fun (z : Nat) ↦ ec60404_2604_1_143 (ec60404_2604_1_3393 z) ec60404_2604_1_605

@[reducible] noncomputable def ec60404_2604_1_3451 :
    Nat → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 3359274090604807914148373305755700) ec60404_2604_1_812 → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 3359274090604807914148373305755700) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 3359274090604807914148373305755700) ec60404_2604_1_812) :=
  fun (z : Nat) ↦ @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 3359274090604807914148373305755700) ec60404_2604_1_812 (ec60404_2604_1_3370 z)

@[reducible] noncomputable def ec60404_2604_1_3462 :
    Nat → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 49408627293097563416) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 49408627293097563416) ec60404_2604_1_46) :=
  fun (z : Nat) ↦ @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 49408627293097563416) ec60404_2604_1_46 (ec60404_2604_1_3370 z) ec60404_2604_1_636

@[reducible] noncomputable def ec60404_2604_1_3464 :
    Nat → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 20792899498468380031199501761739423460459985024729703514112) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 20792899498468380031199501761739423460459985024729703514112) ec60404_2604_1_96) :=
  fun (z : Nat) ↦ @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 20792899498468380031199501761739423460459985024729703514112) ec60404_2604_1_96 (ec60404_2604_1_3365 z) ec60404_2604_1_547

@[reducible] noncomputable def ec60404_2604_1_3470 :
    Nat → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 256292273758301384815411416) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 256292273758301384815411416) ec60404_2604_1_86) :=
  fun (z : Nat) ↦ @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 256292273758301384815411416) ec60404_2604_1_86 (ec60404_2604_1_3370 z) ec60404_2604_1_615

@[reducible] noncomputable def ec60404_2604_1_3474 :
    Nat → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 15863723372244552636210064185071429668540689730233968100) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 15863723372244552636210064185071429668540689730233968100) ec60404_2604_1_47) :=
  fun (z : Nat) ↦ @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 15863723372244552636210064185071429668540689730233968100) ec60404_2604_1_47 (ec60404_2604_1_3365 z) ec60404_2604_1_552

@[reducible] noncomputable def ec60404_2604_1_3480 :
    Nat → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 4835703278458516699086852) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 4835703278458516699086852) ec60404_2604_1_88) :=
  fun (z : Nat) ↦ @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 4835703278458516699086852) ec60404_2604_1_88 (ec60404_2604_1_3370 z) ec60404_2604_1_554

@[reducible] noncomputable def ec60404_2604_1_3483 :
    Nat → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 932238250924572772) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 932238250924572772) ec60404_2604_1_41) :=
  fun (z : Nat) ↦ @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 932238250924572772) ec60404_2604_1_41 (ec60404_2604_1_3370 z) ec60404_2604_1_640

@[reducible] noncomputable def ec60404_2604_1_3484 :
    Nat → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 1039644974923419001563497542275801200086385295552855775641600) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 1039644974923419001563497542275801200086385295552855775641600) ec60404_2604_1_28) :=
  fun (z : Nat) ↦ @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 1039644974923419001563497542275801200086385295552855775641600) ec60404_2604_1_28 (ec60404_2604_1_3365 z) ec60404_2604_1_592

@[reducible] noncomputable def ec60404_2604_1_3486 :
    Nat → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 25629227375830138481541122028) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 25629227375830138481541122028) ec60404_2604_1_56) :=
  fun (z : Nat) ↦ ec60404_2604_1_161 (ec60404_2604_1_3409 z) ec60404_2604_1_649

@[reducible] noncomputable def ec60404_2604_1_3495 :
    Nat → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 3359274090604807914148373305755700) ec60404_2604_1_1029 → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 3359274090604807914148373305755700) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 3359274090604807914148373305755700) ec60404_2604_1_1029) :=
  fun (z : Nat) ↦ @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 3359274090604807914148373305755700) ec60404_2604_1_1029 (ec60404_2604_1_3411 z)

@[reducible] noncomputable def ec60404_2604_1_3497 :
    Nat → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 4309552204638424027433904861876360159592765092961168936072485478000) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 4309552204638424027433904861876360159592765092961168936072485478000) ec60404_2604_1_149) :=
  fun (z : Nat) ↦ @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 4309552204638424027433904861876360159592765092961168936072485478000) ec60404_2604_1_149 (ec60404_2604_1_3390 z) ec60404_2604_1_1051

@[reducible] noncomputable def ec60404_2604_1_3501 :
    Nat → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 3359274090604807914148373305755700) ec60404_2604_1_889 → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 3359274090604807914148373305755700) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 3359274090604807914148373305755700) ec60404_2604_1_889) :=
  fun (z : Nat) ↦ @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 3359274090604807914148373305755700) ec60404_2604_1_889 (ec60404_2604_1_3416 z)

@[reducible] noncomputable def ec60404_2604_1_3503 :
    Nat → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 3359274090604807914148373305755700) ec60404_2604_1_1213 → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 3359274090604807914148373305755700) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 3359274090604807914148373305755700) ec60404_2604_1_1213) :=
  fun (z : Nat) ↦ @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 3359274090604807914148373305755700) ec60404_2604_1_1213 (ec60404_2604_1_3404 z)

@[reducible] noncomputable def ec60404_2604_1_3507 :
    Nat → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 12) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 12) ec60404_2604_1_69) :=
  fun (z : Nat) ↦ ec60404_2604_1_143 (ec60404_2604_1_3448 z) ec60404_2604_1_605

@[reducible] noncomputable def ec60404_2604_1_3512 :
    Nat → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 217055432) ec60404_2604_1_124 → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 217055432) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 217055432) ec60404_2604_1_124) :=
  fun (z : Nat) ↦ ec60404_2604_1_310 (ec60404_2604_1_3485 z)

@[reducible] noncomputable def ec60404_2604_1_3517 :
    Nat → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 3359274090604807914148373305755700) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 3359274090604807914148373305755700) ec60404_2604_1_126) :=
  fun (z : Nat) ↦ @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 3359274090604807914148373305755700) ec60404_2604_1_126 (ec60404_2604_1_3390 z) ec60404_2604_1_1053

@[reducible] noncomputable def ec60404_2604_1_3520 :
    Nat → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 4258450795097256944104649072993650618507651562227854962445516900) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 4258450795097256944104649072993650618507651562227854962445516900) ec60404_2604_1_183) :=
  fun (z : Nat) ↦ @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 4258450795097256944104649072993650618507651562227854962445516900) ec60404_2604_1_183 (ec60404_2604_1_3390 z) ec60404_2604_1_1049

@[reducible] noncomputable def ec60404_2604_1_3521 :
    Nat → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 180) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 180) (nat_lit 1)) :=
  fun (z : Nat) ↦ @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 180) (nat_lit 1) (ec60404_2604_1_3370 z) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.nil (nat_lit 180))

@[reducible] noncomputable def ec60404_2604_1_3525 :
    Nat → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 4194308) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 4194308) ec60404_2604_1_91) :=
  fun (z : Nat) ↦ ec60404_2604_1_184 (ec60404_2604_1_3488 z) ec60404_2604_1_955

@[reducible] noncomputable def ec60404_2604_1_3526 :
    Nat → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 14224938238052) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 14224938238052) ec60404_2604_1_104) :=
  fun (z : Nat) ↦ @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 14224938238052) ec60404_2604_1_104 (ec60404_2604_1_3416 z) ec60404_2604_1_563

@[reducible] noncomputable def ec60404_2604_1_3528 :
    Nat → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 3359274090604807914148373305755700) ec60404_2604_1_1141 → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 3359274090604807914148373305755700) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 3359274090604807914148373305755700) ec60404_2604_1_1141) :=
  fun (z : Nat) ↦ @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 3359274090604807914148373305755700) ec60404_2604_1_1141 (ec60404_2604_1_3434 z)

@[reducible] noncomputable def ec60404_2604_1_3529 :
    Nat → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 217055432) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 217055432) ec60404_2604_1_124) :=
  fun (z : Nat) ↦ ec60404_2604_1_3512 z ec60404_2604_1_1204

@[reducible] noncomputable def ec60404_2604_1_3532 :
    Nat → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 3359274090604807914148373305755700) ec60404_2604_1_934 → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 3359274090604807914148373305755700) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 3359274090604807914148373305755700) ec60404_2604_1_934) :=
  fun (z : Nat) ↦ @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 3359274090604807914148373305755700) ec60404_2604_1_934 (ec60404_2604_1_3433 z)

@[reducible] noncomputable def ec60404_2604_1_3535 :
    Nat → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 3359274090604807914148373305755700) ec60404_2604_1_1183 → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 3359274090604807914148373305755700) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 3359274090604807914148373305755700) ec60404_2604_1_1183) :=
  fun (z : Nat) ↦ @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 3359274090604807914148373305755700) ec60404_2604_1_1183 (ec60404_2604_1_3450 z)

@[reducible] noncomputable def ec60404_2604_1_3536 :
    Real → Nat → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 3238043798280441457279176) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 3238043798280441457279176) ec60404_2604_1_78) :=
  fun (a0 : Real) (z : Nat) ↦ @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 3238043798280441457279176) ec60404_2604_1_78 (ec60404_2604_1_3420 a0 z) ec60404_2604_1_687

@[reducible] noncomputable def ec60404_2604_1_3537 :
    Nat → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 217055432) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 217055432) ec60404_2604_1_124) :=
  fun (z : Nat) ↦ ec60404_2604_1_3512 z ec60404_2604_1_1712

@[reducible] noncomputable def ec60404_2604_1_3541 :
    Nat → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 3359274090604807914148373305755700) ec60404_2604_1_983 → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 3359274090604807914148373305755700) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 3359274090604807914148373305755700) ec60404_2604_1_983) :=
  fun (z : Nat) ↦ @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 3359274090604807914148373305755700) ec60404_2604_1_983 (ec60404_2604_1_3453 z)

@[reducible] noncomputable def ec60404_2604_1_3545 :
    Nat → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 120892581961462917477176600) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 120892581961462917477176600) ec60404_2604_1_44) :=
  fun (z : Nat) ↦ @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 120892581961462917477176600) ec60404_2604_1_44 (ec60404_2604_1_3421 z) ec60404_2604_1_638

@[reducible] noncomputable def ec60404_2604_1_3547 :
    Nat → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 36) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 36) (nat_lit 1)) :=
  fun (z : Nat) ↦ @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 36) (nat_lit 1) (ec60404_2604_1_3387 z) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.nil (nat_lit 36))

@[reducible] noncomputable def ec60404_2604_1_3549 :
    Nat → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 2170618320) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 2170618320) ec60404_2604_1_295) :=
  fun (z : Nat) ↦ ec60404_2604_1_470 (ec60404_2604_1_3485 z) ec60404_2604_1_1624

@[reducible] noncomputable def ec60404_2604_1_3551 :
    Real → Nat → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 25904350386243531658232008) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 25904350386243531658232008) (nat_lit 1)) :=
  fun (a0 : Real) (z : Nat) ↦ ec60404_2604_1_40 (ec60404_2604_1_3431 a0 z) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.nil (nat_lit 25904350386243531658232008))

@[reducible] noncomputable def ec60404_2604_1_3556 :
    Nat → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env :=
  fun (z : Nat) ↦ ec60404_2604_1_480 (ec60404_2604_1_3537 z)

@[reducible] noncomputable def ec60404_2604_1_3559 :
    Real → Nat → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 25904350386243531658232708) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 25904350386243531658232708) ec60404_2604_1_84) :=
  fun (a0 : Real) (z : Nat) ↦ @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 25904350386243531658232708) ec60404_2604_1_84 (ec60404_2604_1_3444 a0 z) ec60404_2604_1_601

@[reducible] noncomputable def ec60404_2604_1_3565 :
    Real → Nat → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 25904350386243531658232008) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 25904350386243531658232008) ec60404_2604_1_2) :=
  fun (a0 : Real) (z : Nat) ↦ ec60404_2604_1_121 (ec60404_2604_1_3508 a0 z) ec60404_2604_1_549

@[reducible] noncomputable def ec60404_2604_1_3576 :
    Nat → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env :=
  fun (z : Nat) ↦ ec60404_2604_1_648 (ec60404_2604_1_3549 z)

@[reducible] noncomputable def ec60404_2604_1_3577 :
    Real → Nat → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 25904350386243531658232208) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 25904350386243531658232208) ec60404_2604_1_30) :=
  fun (a0 : Real) (z : Nat) ↦ @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 25904350386243531658232208) ec60404_2604_1_30 (ec60404_2604_1_3431 a0 z) ec60404_2604_1_545

@[reducible] noncomputable def ec60404_2604_1_3579 :
    Nat → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 25629227375830138481541121628) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 25629227375830138481541121628) ec60404_2604_1_82) :=
  fun (z : Nat) ↦ @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 25629227375830138481541121628) ec60404_2604_1_82 (ec60404_2604_1_3429 z) ec60404_2604_1_586

@[reducible] noncomputable def ec60404_2604_1_3580 :
    Nat → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env :=
  fun (z : Nat) ↦ ec60404_2604_1_480 (ec60404_2604_1_3529 z)

@[reducible] noncomputable def ec60404_2604_1_3581 :
    Nat → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env :=
  fun (z : Nat) ↦ ec60404_2604_1_254 (ec60404_2604_1_3525 z)

@[reducible] noncomputable def ec60404_2604_1_3586 :
    Real → Nat → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 25904350386243531658232008) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 25904350386243531658232008) ec60404_2604_1_2) :=
  fun (a0 : Real) (z : Nat) ↦ ec60404_2604_1_121 ec60404_2604_1_208 (ec60404_2604_1_3551 a0 z)

@[reducible] noncomputable def ec60404_2604_1_3597 :
    Real → Nat → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 3238043798280441568690276) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 3238043798280441568690276) ec60404_2604_1_34) :=
  fun (a0 : Real) (z : Nat) ↦ @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 3238043798280441568690276) ec60404_2604_1_34 (ec60404_2604_1_3467 a0 z) ec60404_2604_1_630

@[reducible] noncomputable def ec60404_2604_1_3603 :
    Nat → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 1039644974923419001563497542275801200086385295552855775641600) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 1039644974923419001563497542275801200086385295552855775641600) ec60404_2604_1_156) :=
  fun (z : Nat) ↦ @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 1039644974923419001563497542275801200086385295552855775641600) ec60404_2604_1_156 ec60404_2604_1_989 (ec60404_2604_1_3484 z)

@[reducible] noncomputable def ec60404_2604_1_3607 :
    Nat → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 4309552204638424027433904861876360159592765092961168936072485478000) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 4309552204638424027433904861876360159592765092961168936072485478000) ec60404_2604_1_308) :=
  fun (z : Nat) ↦ @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 4309552204638424027433904861876360159592765092961168936072485478000) ec60404_2604_1_308 ec60404_2604_1_989 (ec60404_2604_1_3497 z)

@[reducible] noncomputable def ec60404_2604_1_3608 :
    Real → Nat → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 49408627293097558316) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 49408627293097558316) ec60404_2604_1_163) :=
  fun (a0 : Real) (z : Nat) ↦ @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 49408627293097558316) ec60404_2604_1_163 (ec60404_2604_1_3467 a0 z) (ec60404_2604_1_931 a0)

@[reducible] noncomputable def ec60404_2604_1_3612 :
    Nat → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 4258450795097256944104649072993650618507651562227854962445516900) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 4258450795097256944104649072993650618507651562227854962445516900) ec60404_2604_1_307) :=
  fun (z : Nat) ↦ @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 4258450795097256944104649072993650618507651562227854962445516900) ec60404_2604_1_307 ec60404_2604_1_989 (ec60404_2604_1_3520 z)

@[reducible] noncomputable def ec60404_2604_1_3613 :
    Real → Nat → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 25629227375830138481541122028) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 25629227375830138481541122028) ec60404_2604_1_56) :=
  fun (a0 : Real) (z : Nat) ↦ ec60404_2604_1_161 (ec60404_2604_1_3554 a0 z) ec60404_2604_1_649

@[reducible] noncomputable def ec60404_2604_1_3614 :
    Nat → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 3359274090604807914148373305755700) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 3359274090604807914148373305755700) ec60404_2604_1_293) :=
  fun (z : Nat) ↦ @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 3359274090604807914148373305755700) ec60404_2604_1_293 ec60404_2604_1_989 (ec60404_2604_1_3517 z)

@[reducible] noncomputable def ec60404_2604_1_3619 :
    Nat → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 120892581961462917477176600) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 120892581961462917477176600) ec60404_2604_1_122) :=
  fun (z : Nat) ↦ @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 120892581961462917477176600) ec60404_2604_1_122 ec60404_2604_1_989 (ec60404_2604_1_3545 z)

@[reducible] noncomputable def ec60404_2604_1_3620 :
    Real → Nat → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env :=
  fun (a0 : Real) (z : Nat) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 25904350386243531658232008) ec60404_2604_1_141 (ec60404_2604_1_3565 a0 z)

@[reducible] noncomputable def ec60404_2604_1_3625 :
    Nat → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 15863723372244552636210064185071429668540689730233968100) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 15863723372244552636210064185071429668540689730233968100) ec60404_2604_1_128) :=
  fun (z : Nat) ↦ @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 15863723372244552636210064185071429668540689730233968100) ec60404_2604_1_128 (ec60404_2604_1_3368 z) (ec60404_2604_1_3474 z)

@[reducible] noncomputable def ec60404_2604_1_3627 :
    Nat → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 20792899498468380031199501761739423460459985024729703514112) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 20792899498468380031199501761739423460459985024729703514112) ec60404_2604_1_181) :=
  fun (z : Nat) ↦ @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 20792899498468380031199501761739423460459985024729703514112) ec60404_2604_1_181 (ec60404_2604_1_3368 z) (ec60404_2604_1_3464 z)

@[reducible] noncomputable def ec60404_2604_1_3629 :
    Nat → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 12) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 12) ec60404_2604_1_154) :=
  fun (z : Nat) ↦ ec60404_2604_1_269 (ec60404_2604_1_3393 z) (ec60404_2604_1_3507 z)

@[reducible] noncomputable def ec60404_2604_1_3632 :
    Real → Nat → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 25904350386243531658232208) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 25904350386243531658232208) ec60404_2604_1_182) :=
  fun (a0 : Real) (z : Nat) ↦ @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 25904350386243531658232208) ec60404_2604_1_182 a0 (ec60404_2604_1_3577 a0 z)

@[reducible] noncomputable def ec60404_2604_1_3633 :
    Real → Nat → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 264) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 264) ec60404_2604_1_35) :=
  fun (a0 : Real) (z : Nat) ↦ @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 264) ec60404_2604_1_35 (ec60404_2604_1_3554 a0 z) ec60404_2604_1_718

@[reducible] noncomputable def ec60404_2604_1_3634 :
    Nat → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 12) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 12) ec60404_2604_1_154) :=
  fun (z : Nat) ↦ ec60404_2604_1_269 (ec60404_2604_1_3448 z) (ec60404_2604_1_3438 z)

@[reducible] noncomputable def ec60404_2604_1_3635 :
    Real → Nat → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 25629227375830138481541121228) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 25629227375830138481541121228) ec60404_2604_1_89) :=
  fun (a0 : Real) (z : Nat) ↦ @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 25629227375830138481541121228) ec60404_2604_1_89 (ec60404_2604_1_3554 a0 z) ec60404_2604_1_583

@[reducible] noncomputable def ec60404_2604_1_3638 :
    Nat → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env :=
  fun (z : Nat) ↦ ec60404_2604_1_434 (ec60404_2604_1_3634 z)

@[reducible] noncomputable def ec60404_2604_1_3647 :
    Real → Nat → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 25629227375830138481541122028) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 25629227375830138481541122028) ec60404_2604_1_152) :=
  fun (a0 : Real) (z : Nat) ↦ ec60404_2604_1_265 (ec60404_2604_1_8 a0) (ec60404_2604_1_3613 a0 z)

@[reducible] noncomputable def ec60404_2604_1_3649 :
    Nat → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env :=
  fun (z : Nat) ↦ ec60404_2604_1_434 (ec60404_2604_1_3629 z)

@[reducible] noncomputable def ec60404_2604_1_3653 :
    Nat → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 25629227375830138481541122028) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 25629227375830138481541122028) ec60404_2604_1_152) :=
  fun (z : Nat) ↦ ec60404_2604_1_265 (ec60404_2604_1_3452 z) (ec60404_2604_1_3486 z)

@[reducible] noncomputable def ec60404_2604_1_3656 :
    Nat → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 49408627293097563416) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 49408627293097563416) ec60404_2604_1_114) :=
  fun (z : Nat) ↦ @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 49408627293097563416) ec60404_2604_1_114 (ec60404_2604_1_3411 z) (ec60404_2604_1_3462 z)

@[reducible] noncomputable def ec60404_2604_1_3657 :
    Nat → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 4835703278458516699086852) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 4835703278458516699086852) ec60404_2604_1_117) :=
  fun (z : Nat) ↦ @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 4835703278458516699086852) ec60404_2604_1_117 (ec60404_2604_1_3416 z) (ec60404_2604_1_3480 z)

@[reducible] noncomputable def ec60404_2604_1_3661 :
    Nat → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 256292273758301384815411416) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 256292273758301384815411416) ec60404_2604_1_160) :=
  fun (z : Nat) ↦ @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 256292273758301384815411416) ec60404_2604_1_160 (ec60404_2604_1_3411 z) (ec60404_2604_1_3470 z)

@[reducible] noncomputable def ec60404_2604_1_3664 :
    Nat → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 3359274090604807914148373305755700) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 3359274090604807914148373305755700) ec60404_2604_1_500) :=
  fun (z : Nat) ↦ @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 3359274090604807914148373305755700) ec60404_2604_1_500 ec60404_2604_1_1020 (ec60404_2604_1_3614 z)

@[reducible] noncomputable def ec60404_2604_1_3666 :
    Nat → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 932238250924572772) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 932238250924572772) ec60404_2604_1_165) :=
  fun (z : Nat) ↦ @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 932238250924572772) ec60404_2604_1_165 (ec60404_2604_1_3416 z) (ec60404_2604_1_3483 z)

@[reducible] noncomputable def ec60404_2604_1_3667 :
    Nat → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 36) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 36) ec60404_2604_1_45) :=
  fun (z : Nat) ↦ @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 36) ec60404_2604_1_45 (ec60404_2604_1_3365 z) (ec60404_2604_1_3547 z)

@[reducible] noncomputable def ec60404_2604_1_3669 :
    Real → Nat → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env :=
  fun (a0 : Real) (z : Nat) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 25629227375830138481541121228) ec60404_2604_1_116 (ec60404_2604_1_3635 a0 z)

@[reducible] noncomputable def ec60404_2604_1_3673 :
    Nat → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 180) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 180) ec60404_2604_1_70) :=
  fun (z : Nat) ↦ @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 180) ec60404_2604_1_70 (ec60404_2604_1_3421 z) (ec60404_2604_1_3521 z)

@[reducible] noncomputable def ec60404_2604_1_3674 :
    Nat → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 25629227375830138481541122028) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 25629227375830138481541122028) ec60404_2604_1_288) :=
  fun (z : Nat) ↦ ec60404_2604_1_385 ec60404_2604_1_113 (ec60404_2604_1_3653 z)

@[reducible] noncomputable def ec60404_2604_1_3677 :
    Nat → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env :=
  fun (z : Nat) ↦ ec60404_2604_1_600 (ec60404_2604_1_3674 z)

@[reducible] noncomputable def ec60404_2604_1_3679 :
    Real → Nat → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 264) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 264) ec60404_2604_1_136) :=
  fun (a0 : Real) (z : Nat) ↦ @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 264) ec60404_2604_1_136 ec60404_2604_1_989 (ec60404_2604_1_3633 a0 z)

@[reducible] noncomputable def ec60404_2604_1_3681 :
    Real → Nat → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 3238043798280441457279176) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 3238043798280441457279176) ec60404_2604_1_138) :=
  fun (a0 : Real) (z : Nat) ↦ @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 3238043798280441457279176) ec60404_2604_1_138 (ec60404_2604_1_3419 a0 z) (ec60404_2604_1_3536 a0 z)

@[reducible] noncomputable def ec60404_2604_1_3683 :
    Nat → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 25629227375830138481541121628) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 25629227375830138481541121628) ec60404_2604_1_142) :=
  fun (z : Nat) ↦ ec60404_2604_1_320 (ec60404_2604_1_3452 z) (ec60404_2604_1_3579 z)

@[reducible] noncomputable def ec60404_2604_1_3684 :
    Nat → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 15863723372244552636210064185071429668540689730233968100) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 15863723372244552636210064185071429668540689730233968100) ec60404_2604_1_250) :=
  fun (z : Nat) ↦ @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 15863723372244552636210064185071429668540689730233968100) ec60404_2604_1_250 ec60404_2604_1_989 (ec60404_2604_1_3625 z)

@[reducible] noncomputable def ec60404_2604_1_3688 :
    Nat → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 1039644974923419001563497542275801200086385295552855775641600) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 1039644974923419001563497542275801200086385295552855775641600) ec60404_2604_1_290) :=
  fun (z : Nat) ↦ @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 1039644974923419001563497542275801200086385295552855775641600) ec60404_2604_1_290 (ec60404_2604_1_3368 z) (ec60404_2604_1_3603 z)

@[reducible] noncomputable def ec60404_2604_1_3696 :
    Nat → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env :=
  fun (z : Nat) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 36) ec60404_2604_1_135 (ec60404_2604_1_3667 z)

@[reducible] noncomputable def ec60404_2604_1_3698 :
    Real → Nat → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 25904350386243531658232708) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 25904350386243531658232708) ec60404_2604_1_185) :=
  fun (a0 : Real) (z : Nat) ↦ @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 25904350386243531658232708) ec60404_2604_1_185 (ec60404_2604_1_3420 a0 z) (ec60404_2604_1_3559 a0 z)

@[reducible] noncomputable def ec60404_2604_1_3704 :
    Nat → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env :=
  fun (z : Nat) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 932238250924572772) ec60404_2604_1_243 (ec60404_2604_1_3666 z)

@[reducible] noncomputable def ec60404_2604_1_3711 :
    Nat → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env :=
  fun (z : Nat) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 49408627293097563416) ec60404_2604_1_256 (ec60404_2604_1_3656 z)

@[reducible] noncomputable def ec60404_2604_1_3714 :
    Nat → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env :=
  fun (z : Nat) ↦ ec60404_2604_1_488 (ec60404_2604_1_3683 z)

@[reducible] noncomputable def ec60404_2604_1_3720 :
    Nat → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env :=
  fun (z : Nat) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 4835703278458516699086852) ec60404_2604_1_277 (ec60404_2604_1_3657 z)

@[reducible] noncomputable def ec60404_2604_1_3724 :
    Nat → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env :=
  fun (z : Nat) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 256292273758301384815411416) ec60404_2604_1_239 (ec60404_2604_1_3661 z)

@[reducible] noncomputable def ec60404_2604_1_3732 :
    Nat → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 25629227375830138481541121628) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 25629227375830138481541121628) ec60404_2604_1_142) :=
  fun (z : Nat) ↦ ec60404_2604_1_320 (ec60404_2604_1_3511 z) (ec60404_2604_1_3579 z)

@[reducible] noncomputable def ec60404_2604_1_3740 :
    Nat → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env :=
  fun (z : Nat) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 180) ec60404_2604_1_145 (ec60404_2604_1_3673 z)

@[reducible] noncomputable def ec60404_2604_1_3743 :
    Nat → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 14224938238052) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 14224938238052) ec60404_2604_1_130) :=
  fun (z : Nat) ↦ @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 14224938238052) ec60404_2604_1_130 (ec60404_2604_1_3485 z) (ec60404_2604_1_3526 z)

@[reducible] noncomputable def ec60404_2604_1_3746 :
    Real → Nat → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 3238043798280441568690276) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 3238043798280441568690276) ec60404_2604_1_164) :=
  fun (a0 : Real) (z : Nat) ↦ @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 3238043798280441568690276) ec60404_2604_1_164 (ec60404_2604_1_3419 a0 z) (ec60404_2604_1_3597 a0 z)

@[reducible] noncomputable def ec60404_2604_1_3749 :
    Nat → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env :=
  fun (z : Nat) ↦ ec60404_2604_1_488 (ec60404_2604_1_3732 z)

@[reducible] noncomputable def ec60404_2604_1_3750 :
    Real → Nat → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 49408627293097558316) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 49408627293097558316) ec60404_2604_1_278) :=
  fun (a0 : Real) (z : Nat) ↦ @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 49408627293097558316) ec60404_2604_1_278 (ec60404_2604_1_3411 z) (ec60404_2604_1_3608 a0 z)

@[reducible] noncomputable def ec60404_2604_1_3757 :
    Real → Nat → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env :=
  fun (a0 : Real) (z : Nat) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 3238043798280441457279176) ec60404_2604_1_296 (ec60404_2604_1_3681 a0 z)

@[reducible] noncomputable def ec60404_2604_1_3758 :
    Real → Nat → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env :=
  fun (a0 : Real) (z : Nat) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 264) ec60404_2604_1_242 (ec60404_2604_1_3679 a0 z)

@[reducible] noncomputable def ec60404_2604_1_3759 :
    Real → Nat → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 25904350386243531658232008) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 25904350386243531658232008) ec60404_2604_1_141) :=
  fun (a0 : Real) (z : Nat) ↦ @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 25904350386243531658232008) ec60404_2604_1_141 (ec60404_2604_1_3444 a0 z) (ec60404_2604_1_3586 a0 z)

@[reducible] noncomputable def ec60404_2604_1_3774 :
    Nat → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 120892581961462917477176600) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 120892581961462917477176600) ec60404_2604_1_237) :=
  fun (z : Nat) ↦ @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 120892581961462917477176600) ec60404_2604_1_237 (ec60404_2604_1_3403 z) (ec60404_2604_1_3619 z)

@[reducible] noncomputable def ec60404_2604_1_3776 :
    Real → Nat → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env :=
  fun (a0 : Real) (z : Nat) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 25904350386243531658232708) ec60404_2604_1_270 (ec60404_2604_1_3698 a0 z)

@[reducible] noncomputable def ec60404_2604_1_3790 :
    Real → Nat → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env :=
  fun (a0 : Real) (z : Nat) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 3238043798280441568690276) ec60404_2604_1_236 (ec60404_2604_1_3746 a0 z)

@[reducible] noncomputable def ec60404_2604_1_3792 :
    Nat → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env :=
  fun (z : Nat) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 14224938238052) ec60404_2604_1_247 (ec60404_2604_1_3743 z)

@[reducible] noncomputable def ec60404_2604_1_3800 :
    Real → Nat → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env :=
  fun (a0 : Real) (z : Nat) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 25904350386243531658232008) ec60404_2604_1_248 (ec60404_2604_1_3759 a0 z)

@[reducible] noncomputable def ec60404_2604_1_3811 :
    Real → Nat → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env :=
  fun (a0 : Real) (z : Nat) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 49408627293097558316) ec60404_2604_1_462 (ec60404_2604_1_3750 a0 z)

@[reducible] noncomputable def ec60404_2604_1_3824 :
    Real → Nat → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 25629227375830138481541122028) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 25629227375830138481541122028) ec60404_2604_1_288) :=
  fun (a0 : Real) (z : Nat) ↦ ec60404_2604_1_385 (ec60404_2604_1_3511 z) (ec60404_2604_1_3647 a0 z)

@[reducible] noncomputable def ec60404_2604_1_3828 :
    Real → Nat → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env :=
  fun (a0 : Real) (z : Nat) ↦ ec60404_2604_1_600 (ec60404_2604_1_3824 a0 z)

@[reducible] noncomputable def ec60404_2604_1_3831 :
    Real → Nat → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 25904350386243531658232208) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 25904350386243531658232208) ec60404_2604_1_286) :=
  fun (a0 : Real) (z : Nat) ↦ @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 25904350386243531658232208) ec60404_2604_1_286 (ec60404_2604_1_3508 a0 z) (ec60404_2604_1_3632 a0 z)

@[reducible] noncomputable def ec60404_2604_1_3850 :
    Nat → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 4194308) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 4194308) ec60404_2604_1_91) :=
  fun (z : Nat) ↦ ec60404_2604_1_184 (ec60404_2604_1_3836 z) ec60404_2604_1_1507

@[reducible] noncomputable def ec60404_2604_1_3851 :
    Nat → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 120892581961462917477176600) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 120892581961462917477176600) ec60404_2604_1_447) :=
  fun (z : Nat) ↦ @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 120892581961462917477176600) ec60404_2604_1_447 (ec60404_2604_1_3370 z) (ec60404_2604_1_3774 z)

@[reducible] noncomputable def ec60404_2604_1_3859 :
    Nat → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env :=
  fun (z : Nat) ↦ ec60404_2604_1_254 (ec60404_2604_1_3850 z)

@[reducible] noncomputable def ec60404_2604_1_3861 :
    Real → Nat → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env :=
  fun (a0 : Real) (z : Nat) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 25904350386243531658232208) ec60404_2604_1_436 (ec60404_2604_1_3831 a0 z)

@[reducible] noncomputable def ec60404_2604_1_3871 :
    Real → Nat → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 4194308) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 4194308) ec60404_2604_1_91) :=
  fun (a0 : Real) (z : Nat) ↦ ec60404_2604_1_184 (ec60404_2604_1_3847 a0 z) ec60404_2604_1_955

@[reducible] noncomputable def ec60404_2604_1_3878 :
    Real → Nat → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env :=
  fun (a0 : Real) (z : Nat) ↦ ec60404_2604_1_254 (ec60404_2604_1_3871 a0 z)

@[reducible] noncomputable def ec60404_2604_1_3893 :
    Nat → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 120892581961462917477176600) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 120892581961462917477176600) ec60404_2604_1_618) :=
  fun (z : Nat) ↦ @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 120892581961462917477176600) ec60404_2604_1_618 (ec60404_2604_1_3416 z) (ec60404_2604_1_3851 z)

@[reducible] noncomputable def ec60404_2604_1_3897 :
    Nat → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env :=
  fun (z : Nat) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 120892581961462917477176600) ec60404_2604_1_782 (ec60404_2604_1_3893 z)

@[reducible] noncomputable def ec60404_2604_1_4150 :
    Nat → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 12) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 12) (nat_lit 1)) :=
  fun (m : Nat) ↦ ec60404_2604_1_83 (ec60404_2604_1_4080 m) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.nil (nat_lit 12))

@[reducible] noncomputable def ec60404_2604_1_4156 :
    Nat → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 16) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 16) ec60404_2604_1_76) :=
  fun (m : Nat) ↦ ec60404_2604_1_146 (ec60404_2604_1_4107 m) ec60404_2604_1_595

@[reducible] noncomputable def ec60404_2604_1_4163 :
    Nat → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 12) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 12) ec60404_2604_1_69) :=
  fun (m : Nat) ↦ ec60404_2604_1_143 (ec60404_2604_1_4107 m) ec60404_2604_1_605

@[reducible] noncomputable def ec60404_2604_1_4198 :
    Nat → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 12) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 12) ec60404_2604_1_154) :=
  fun (m : Nat) ↦ ec60404_2604_1_269 (ec60404_2604_1_4162 m) ec60404_2604_1_1357

@[reducible] noncomputable def ec60404_2604_1_4222 :
    Nat → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env :=
  fun (m : Nat) ↦ ec60404_2604_1_434 (ec60404_2604_1_4198 m)

@[reducible] noncomputable def ec60404_2604_1_4227 :
    Nat → Nat → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 12) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 12) ec60404_2604_1_69) :=
  fun (z m : Nat) ↦ ec60404_2604_1_143 (ec60404_2604_1_3421 z) (ec60404_2604_1_4150 m)

@[reducible] noncomputable def ec60404_2604_1_4240 :
    Nat → Nat → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 170335432691452969216682038287435391536998760466866185969493624800) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 170335432691452969216682038287435391536998760466866185969493624800) ec60404_2604_1_171) :=
  fun (z m : Nat) ↦ @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 170335432691452969216682038287435391536998760466866185969493624800) ec60404_2604_1_171 (ec60404_2604_1_4164 z m) ec60404_2604_1_1048

@[reducible] noncomputable def ec60404_2604_1_4244 :
    Nat → Nat → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 991482710765284539763129073471345016576356070621185200) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 991482710765284539763129073471345016576356070621185200) ec60404_2604_1_22) :=
  fun (z m : Nat) ↦ @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 991482710765284539763129073471345016576356070621185200) ec60404_2604_1_22 (ec60404_2604_1_4164 z m) ec60404_2604_1_681

@[reducible] noncomputable def ec60404_2604_1_4245 :
    Nat → Nat → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 10396762048685810903036733600) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 10396762048685810903036733600) ec60404_2604_1_238) :=
  fun (z m : Nat) ↦ @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 10396762048685810903036733600) ec60404_2604_1_238 (ec60404_2604_1_4167 z m) ec60404_2604_1_1626

@[reducible] noncomputable def ec60404_2604_1_4250 :
    Nat → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 12) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 12) ec60404_2604_1_154) :=
  fun (m : Nat) ↦ ec60404_2604_1_269 (ec60404_2604_1_4037 m) (ec60404_2604_1_4163 m)

@[reducible] noncomputable def ec60404_2604_1_4251 :
    Nat → Nat → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 241785163922925834954355400) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 241785163922925834954355400) ec60404_2604_1_133) :=
  fun (z m : Nat) ↦ @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 241785163922925834954355400) ec60404_2604_1_133 (ec60404_2604_1_4164 z m) ec60404_2604_1_1043

@[reducible] noncomputable def ec60404_2604_1_4257 :
    Nat → Nat → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 212770944252174734759821512) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 212770944252174734759821512) ec60404_2604_1_62) :=
  fun (z m : Nat) ↦ @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 212770944252174734759821512) ec60404_2604_1_62 (ec60404_2604_1_4164 z m) ec60404_2604_1_678

@[reducible] noncomputable def ec60404_2604_1_4267 :
    Nat → Nat → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 1039644974923419001563497542275801200086385295552855775641600) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 1039644974923419001563497542275801200086385295552855775641600) ec60404_2604_1_429) :=
  fun (z m : Nat) ↦ @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 1039644974923419001563497542275801200086385295552855775641600) ec60404_2604_1_429 (ec60404_2604_1_4162 m) (ec60404_2604_1_3688 z)

@[reducible] noncomputable def ec60404_2604_1_4268 :
    Nat → Nat → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 20792899498468380031199501761739423460459985024729703514112) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 20792899498468380031199501761739423460459985024729703514112) ec60404_2604_1_304) :=
  fun (z m : Nat) ↦ @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 20792899498468380031199501761739423460459985024729703514112) ec60404_2604_1_304 (ec60404_2604_1_4162 m) (ec60404_2604_1_3627 z)

@[reducible] noncomputable def ec60404_2604_1_4272 :
    Nat → Nat → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 15863723372244552636210064185071429668540689730233968100) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 15863723372244552636210064185071429668540689730233968100) ec60404_2604_1_398) :=
  fun (z m : Nat) ↦ @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 15863723372244552636210064185071429668540689730233968100) ec60404_2604_1_398 (ec60404_2604_1_4162 m) (ec60404_2604_1_3684 z)

@[reducible] noncomputable def ec60404_2604_1_4274 :
    Nat → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env :=
  fun (m : Nat) ↦ ec60404_2604_1_434 (ec60404_2604_1_4250 m)

@[reducible] noncomputable def ec60404_2604_1_4281 :
    Nat → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 16) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 16) ec60404_2604_1_115) :=
  fun (m : Nat) ↦ @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 16) ec60404_2604_1_115 (ec60404_2604_1_4037 m) (ec60404_2604_1_4156 m)

@[reducible] noncomputable def ec60404_2604_1_4282 :
    Nat → Nat → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 64) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 64) (nat_lit 1)) :=
  fun (z m : Nat) ↦ @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 64) (nat_lit 1) (ec60404_2604_1_4180 z m) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.nil (nat_lit 64))

@[reducible] noncomputable def ec60404_2604_1_4289 :
    Nat → Nat → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 4) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 4) (nat_lit 1)) :=
  fun (z m : Nat) ↦ ec60404_2604_1_63 (ec60404_2604_1_4228 z m) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.nil (nat_lit 4))

@[reducible] noncomputable def ec60404_2604_1_4294 :
    Nat → Nat → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env :=
  fun (z m : Nat) ↦ ec60404_2604_1_190 (ec60404_2604_1_4289 z m)

@[reducible] noncomputable def ec60404_2604_1_4299 :
    Nat → Nat → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 991482710765284539763129073471345016576356070621185200) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 991482710765284539763129073471345016576356070621185200) ec60404_2604_1_150) :=
  fun (z m : Nat) ↦ @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 991482710765284539763129073471345016576356070621185200) ec60404_2604_1_150 ec60404_2604_1_329 (ec60404_2604_1_4244 z m)

@[reducible] noncomputable def ec60404_2604_1_4303 :
    Nat → Nat → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 170335432691452969216682038287435391536998760466866185969493624800) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 170335432691452969216682038287435391536998760466866185969493624800) ec60404_2604_1_249) :=
  fun (z m : Nat) ↦ @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 170335432691452969216682038287435391536998760466866185969493624800) ec60404_2604_1_249 ec60404_2604_1_989 (ec60404_2604_1_4240 z m)

@[reducible] noncomputable def ec60404_2604_1_4312 :
    Nat → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env :=
  fun (m : Nat) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 16) ec60404_2604_1_264 (ec60404_2604_1_4281 m)

@[reducible] noncomputable def ec60404_2604_1_4313 :
    Nat → Nat → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 3359274090604807914148373305755700) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 3359274090604807914148373305755700) ec60404_2604_1_535) :=
  fun (z m : Nat) ↦ ec60404_2604_1_791 (ec60404_2604_1_4286 z m) (ec60404_2604_1_3664 z)

@[reducible] noncomputable def ec60404_2604_1_4320 :
    Nat → Nat → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 1039644974923419001563497542275801200086385295552855775641600) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 1039644974923419001563497542275801200086385295552855775641600) ec60404_2604_1_691) :=
  fun (z m : Nat) ↦ @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 1039644974923419001563497542275801200086385295552855775641600) ec60404_2604_1_691 (ec60404_2604_1_3411 z) (ec60404_2604_1_4267 z m)

@[reducible] noncomputable def ec60404_2604_1_4322 :
    Nat → Nat → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 15863723372244552636210064185071429668540689730233968100) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 15863723372244552636210064185071429668540689730233968100) ec60404_2604_1_567) :=
  fun (z m : Nat) ↦ @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 15863723372244552636210064185071429668540689730233968100) ec60404_2604_1_567 (ec60404_2604_1_3411 z) (ec60404_2604_1_4272 z m)

@[reducible] noncomputable def ec60404_2604_1_4323 :
    Nat → Nat → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 20792899498468380031199501761739423460459985024729703514112) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 20792899498468380031199501761739423460459985024729703514112) ec60404_2604_1_466) :=
  fun (z m : Nat) ↦ @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 20792899498468380031199501761739423460459985024729703514112) ec60404_2604_1_466 (ec60404_2604_1_3411 z) (ec60404_2604_1_4268 z m)

@[reducible] noncomputable def ec60404_2604_1_4326 :
    Nat → Nat → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 12) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 12) ec60404_2604_1_154) :=
  fun (z m : Nat) ↦ ec60404_2604_1_269 (ec60404_2604_1_4168 z m) (ec60404_2604_1_4227 z m)

@[reducible] noncomputable def ec60404_2604_1_4327 :
    Nat → Nat → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 4309552204638424027433904861876360159592765092961168936072485478000) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 4309552204638424027433904861876360159592765092961168936072485478000) ec60404_2604_1_413) :=
  fun (z m : Nat) ↦ @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 4309552204638424027433904861876360159592765092961168936072485478000) ec60404_2604_1_413 (ec60404_2604_1_4286 z m) (ec60404_2604_1_3607 z)

@[reducible] noncomputable def ec60404_2604_1_4334 :
    Nat → Nat → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env :=
  fun (z m : Nat) ↦ ec60404_2604_1_434 (ec60404_2604_1_4326 z m)

@[reducible] noncomputable def ec60404_2604_1_4337 :
    Nat → Nat → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 991482710765284539763129073471345016576356070621185200) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 991482710765284539763129073471345016576356070621185200) ec60404_2604_1_312) :=
  fun (z m : Nat) ↦ @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 991482710765284539763129073471345016576356070621185200) ec60404_2604_1_312 ec60404_2604_1_989 (ec60404_2604_1_4299 z m)

@[reducible] noncomputable def ec60404_2604_1_4340 :
    Real → Nat → Nat → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 1039644974923418770719105112179635446033755314672648165785600) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 1039644974923418770719105112179635446033755314672648165785600) ec60404_2604_1_457) :=
  fun (a0 : Real) (z m : Nat) ↦ @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 1039644974923418770719105112179635446033755314672648165785600) ec60404_2604_1_457 (ec60404_2604_1_4301 z m) (ec60404_2604_1_1798 a0)

@[reducible] noncomputable def ec60404_2604_1_4342 :
    Nat → Nat → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 212770944252174734759821512) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 212770944252174734759821512) ec60404_2604_1_174) :=
  fun (z m : Nat) ↦ @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 212770944252174734759821512) ec60404_2604_1_174 (ec60404_2604_1_4158 z m) (ec60404_2604_1_4257 z m)

@[reducible] noncomputable def ec60404_2604_1_4346 :
    Nat → Nat → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 20792899498468380031199501761739423460459985024729703514112) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 20792899498468380031199501761739423460459985024729703514112) ec60404_2604_1_654) :=
  fun (z m : Nat) ↦ @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 20792899498468380031199501761739423460459985024729703514112) ec60404_2604_1_654 (ec60404_2604_1_3448 z) (ec60404_2604_1_4323 z m)

@[reducible] noncomputable def ec60404_2604_1_4348 :
    Nat → Nat → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 4309552204638424027433904861876360159592765092961168936072485478000) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 4309552204638424027433904861876360159592765092961168936072485478000) ec60404_2604_1_606) :=
  fun (z m : Nat) ↦ @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 4309552204638424027433904861876360159592765092961168936072485478000) ec60404_2604_1_606 (ec60404_2604_1_3370 z) (ec60404_2604_1_4327 z m)

@[reducible] noncomputable def ec60404_2604_1_4349 :
    Real → Nat → Nat → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 991482710765284539763129073471345016576356070621185200) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 991482710765284539763129073471345016576356070621185200) ec60404_2604_1_425) :=
  fun (a0 : Real) (z m : Nat) ↦ @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 991482710765284539763129073471345016576356070621185200) ec60404_2604_1_425 a0 (ec60404_2604_1_4337 z m)

@[reducible] noncomputable def ec60404_2604_1_4350 :
    Nat → Nat → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 10396762048685810903036733600) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 10396762048685810903036733600) ec60404_2604_1_411) :=
  fun (z m : Nat) ↦ @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 10396762048685810903036733600) ec60404_2604_1_411 (ec60404_2604_1_4204 m) (ec60404_2604_1_4245 z m)

@[reducible] noncomputable def ec60404_2604_1_4352 :
    Nat → Nat → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 241785163922925834954355400) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 241785163922925834954355400) ec60404_2604_1_282) :=
  fun (z m : Nat) ↦ @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 241785163922925834954355400) ec60404_2604_1_282 (ec60404_2604_1_4232 z m) (ec60404_2604_1_4251 z m)

@[reducible] noncomputable def ec60404_2604_1_4355 :
    Nat → Nat → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 15863723372244552636210064185071429668540689730233968100) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 15863723372244552636210064185071429668540689730233968100) ec60404_2604_1_774) :=
  fun (z m : Nat) ↦ @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 15863723372244552636210064185071429668540689730233968100) ec60404_2604_1_774 (ec60404_2604_1_4114 m) (ec60404_2604_1_4322 z m)

@[reducible] noncomputable def ec60404_2604_1_4359 :
    Nat → Nat → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 212770944252174734759821512) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 212770944252174734759821512) ec60404_2604_1_267) :=
  fun (z m : Nat) ↦ @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 212770944252174734759821512) ec60404_2604_1_267 (ec60404_2604_1_3370 z) (ec60404_2604_1_4342 z m)

@[reducible] noncomputable def ec60404_2604_1_4362 :
    Nat → Nat → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 20792899498468380031199501761739423460459985024729703514112) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 20792899498468380031199501761739423460459985024729703514112) ec60404_2604_1_794) :=
  fun (z m : Nat) ↦ @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 20792899498468380031199501761739423460459985024729703514112) ec60404_2604_1_794 (ec60404_2604_1_3370 z) (ec60404_2604_1_4346 z m)

@[reducible] noncomputable def ec60404_2604_1_4365 :
    Nat → Nat → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 241785163922925834954355400) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 241785163922925834954355400) ec60404_2604_1_416) :=
  fun (z m : Nat) ↦ @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 241785163922925834954355400) ec60404_2604_1_416 ec60404_2604_1_989 (ec60404_2604_1_4352 z m)

@[reducible] noncomputable def ec60404_2604_1_4366 :
    Nat → Nat → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 3359274090604807914148373305755700) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 3359274090604807914148373305755700) ec60404_2604_1_724) :=
  fun (z m : Nat) ↦ ec60404_2604_1_854 (ec60404_2604_1_4247 z m) (ec60404_2604_1_4313 z m)

@[reducible] noncomputable def ec60404_2604_1_4373 :
    Nat → Nat → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 1039644974923419001563497542275801200086385295552855775641600) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 1039644974923419001563497542275801200086385295552855775641600) ec60404_2604_1_759) :=
  fun (z m : Nat) ↦ @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 1039644974923419001563497542275801200086385295552855775641600) ec60404_2604_1_759 (ec60404_2604_1_4204 m) (ec60404_2604_1_4320 z m)

@[reducible] noncomputable def ec60404_2604_1_4375 :
    Nat → Nat → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 15863723372244552636210064185071429668540689730233968100) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 15863723372244552636210064185071429668540689730233968100) ec60404_2604_1_848) :=
  fun (z m : Nat) ↦ @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 15863723372244552636210064185071429668540689730233968100) ec60404_2604_1_848 ec60404_2604_1_1398 (ec60404_2604_1_4355 z m)

@[reducible] noncomputable def ec60404_2604_1_4378 :
    Nat → Nat → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 3359274090604807914148373305755700) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 3359274090604807914148373305755700) ec60404_2604_1_812) :=
  fun (z m : Nat) ↦ ec60404_2604_1_3451 z (ec60404_2604_1_4366 z m)

@[reducible] noncomputable def ec60404_2604_1_4380 :
    Real → Nat → Nat → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 12) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 12) (nat_lit 1)) :=
  fun (a0 : Real) (z m : Nat) ↦ ec60404_2604_1_83 (ec60404_2604_1_4370 a0 z m) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.nil (nat_lit 12))

@[reducible] noncomputable def ec60404_2604_1_4381 :
    Nat → Nat → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 170335432691452969216682038287435391536998760466866185969493624800) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 170335432691452969216682038287435391536998760466866185969493624800) ec60404_2604_1_505) :=
  fun (z m : Nat) ↦ @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 170335432691452969216682038287435391536998760466866185969493624800) ec60404_2604_1_505 (ec60404_2604_1_4288 z m) (ec60404_2604_1_4303 z m)

@[reducible] noncomputable def ec60404_2604_1_4383 :
    Nat → Nat → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 10396762048685810903036733600) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 10396762048685810903036733600) ec60404_2604_1_607) :=
  fun (z m : Nat) ↦ @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 10396762048685810903036733600) ec60404_2604_1_607 (ec60404_2604_1_4125 m) (ec60404_2604_1_4350 z m)

@[reducible] noncomputable def ec60404_2604_1_4384 :
    Nat → Nat → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 20792899498468380031199501761739423460459985024729703514112) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 20792899498468380031199501761739423460459985024729703514112) ec60404_2604_1_821) :=
  fun (z m : Nat) ↦ @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 20792899498468380031199501761739423460459985024729703514112) ec60404_2604_1_821 (ec60404_2604_1_3416 z) (ec60404_2604_1_4362 z m)

@[reducible] noncomputable def ec60404_2604_1_4385 :
    Nat → Nat → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 3359274090604807914148373305755700) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 3359274090604807914148373305755700) ec60404_2604_1_889) :=
  fun (z m : Nat) ↦ ec60404_2604_1_3501 z (ec60404_2604_1_4378 z m)

@[reducible] noncomputable def ec60404_2604_1_4387 :
    Real → Nat → Nat → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 1039644974923418770719105112179635446033755314672648165785600) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 1039644974923418770719105112179635446033755314672648165785600) ec60404_2604_1_541) :=
  fun (a0 : Real) (z m : Nat) ↦ @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 1039644974923418770719105112179635446033755314672648165785600) ec60404_2604_1_541 (ec60404_2604_1_4202 z m) (ec60404_2604_1_4340 a0 z m)

@[reducible] noncomputable def ec60404_2604_1_4388 :
    Real → Nat → Nat → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 12) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 12) (nat_lit 1)) :=
  fun (a0 : Real) (z m : Nat) ↦ ec60404_2604_1_83 (ec60404_2604_1_4379 a0 z m) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.nil (nat_lit 12))

@[reducible] noncomputable def ec60404_2604_1_4389 :
    Nat → Nat → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 212770944252174734759821512) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 212770944252174734759821512) ec60404_2604_1_424) :=
  fun (z m : Nat) ↦ @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 212770944252174734759821512) ec60404_2604_1_424 (ec60404_2604_1_4080 m) (ec60404_2604_1_4359 z m)

@[reducible] noncomputable def ec60404_2604_1_4392 :
    Nat → Nat → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 1039644974923419001563497542275801200086385295552855775641600) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 1039644974923419001563497542275801200086385295552855775641600) ec60404_2604_1_810) :=
  fun (z m : Nat) ↦ @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 1039644974923419001563497542275801200086385295552855775641600) ec60404_2604_1_810 (ec60404_2604_1_3448 z) (ec60404_2604_1_4373 z m)

@[reducible] noncomputable def ec60404_2604_1_4393 :
    Nat → Nat → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 15863723372244552636210064185071429668540689730233968100) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 15863723372244552636210064185071429668540689730233968100) ec60404_2604_1_895) :=
  fun (z m : Nat) ↦ @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 15863723372244552636210064185071429668540689730233968100) ec60404_2604_1_895 (ec60404_2604_1_3370 z) (ec60404_2604_1_4375 z m)

@[reducible] noncomputable def ec60404_2604_1_4394 :
    Nat → Nat → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 3359274090604807914148373305755700) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 3359274090604807914148373305755700) ec60404_2604_1_934) :=
  fun (z m : Nat) ↦ ec60404_2604_1_3532 z (ec60404_2604_1_4385 z m)

@[reducible] noncomputable def ec60404_2604_1_4396 :
    Real → Nat → Nat → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 170335432691452969216682038287435391536998760466866185969493624800) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 170335432691452969216682038287435391536998760466866185969493624800) ec60404_2604_1_598) :=
  fun (a0 : Real) (z m : Nat) ↦ @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 170335432691452969216682038287435391536998760466866185969493624800) ec60404_2604_1_598 a0 (ec60404_2604_1_4381 z m)

@[reducible] noncomputable def ec60404_2604_1_4397 :
    Nat → Nat → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 3359274090604807914148373305755700) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 3359274090604807914148373305755700) ec60404_2604_1_983) :=
  fun (z m : Nat) ↦ ec60404_2604_1_3541 z (ec60404_2604_1_4394 z m)

@[reducible] noncomputable def ec60404_2604_1_4398 :
    Nat → Nat → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 4309552204638424027433904861876360159592765092961168936072485478000) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 4309552204638424027433904861876360159592765092961168936072485478000) ec60404_2604_1_776) :=
  fun (z m : Nat) ↦ @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 4309552204638424027433904861876360159592765092961168936072485478000) ec60404_2604_1_776 (ec60404_2604_1_4232 z m) (ec60404_2604_1_4348 z m)

@[reducible] noncomputable def ec60404_2604_1_4399 :
    Nat → Nat → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 20792899498468380031199501761739423460459985024729703514112) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 20792899498468380031199501761739423460459985024729703514112) ec60404_2604_1_902) :=
  fun (z m : Nat) ↦ @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 20792899498468380031199501761739423460459985024729703514112) ec60404_2604_1_902 (ec60404_2604_1_3836 z) (ec60404_2604_1_4384 z m)

@[reducible] noncomputable def ec60404_2604_1_4400 :
    Nat → Nat → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 10396762048685810903036733600) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 10396762048685810903036733600) ec60404_2604_1_740) :=
  fun (z m : Nat) ↦ @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 10396762048685810903036733600) ec60404_2604_1_740 (ec60404_2604_1_3370 z) (ec60404_2604_1_4383 z m)

@[reducible] noncomputable def ec60404_2604_1_4401 :
    Real → Nat → Nat → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 1039644974923418770719105112179635446033755314672648165785600) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 1039644974923418770719105112179635446033755314672648165785600) ec60404_2604_1_732) :=
  fun (a0 : Real) (z m : Nat) ↦ @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 1039644974923418770719105112179635446033755314672648165785600) ec60404_2604_1_732 (ec60404_2604_1_3370 z) (ec60404_2604_1_4387 a0 z m)

@[reducible] noncomputable def ec60404_2604_1_4402 :
    Nat → Nat → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 212770944252174734759821512) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 212770944252174734759821512) ec60404_2604_1_542) :=
  fun (z m : Nat) ↦ @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 212770944252174734759821512) ec60404_2604_1_542 (ec60404_2604_1_3416 z) (ec60404_2604_1_4389 z m)

@[reducible] noncomputable def ec60404_2604_1_4403 :
    Nat → Nat → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 3359274090604807914148373305755700) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 3359274090604807914148373305755700) ec60404_2604_1_1029) :=
  fun (z m : Nat) ↦ ec60404_2604_1_3495 z (ec60404_2604_1_4397 z m)

@[reducible] noncomputable def ec60404_2604_1_4404 :
    Nat → Nat → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 241785163922925834954355400) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 241785163922925834954355400) ec60404_2604_1_665) :=
  fun (z m : Nat) ↦ @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 241785163922925834954355400) ec60404_2604_1_665 (ec60404_2604_1_4166 m) (ec60404_2604_1_4365 z m)

@[reducible] noncomputable def ec60404_2604_1_4405 :
    Nat → Nat → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 1039644974923419001563497542275801200086385295552855775641600) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 1039644974923419001563497542275801200086385295552855775641600) ec60404_2604_1_906) :=
  fun (z m : Nat) ↦ @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 1039644974923419001563497542275801200086385295552855775641600) ec60404_2604_1_906 (ec60404_2604_1_3370 z) (ec60404_2604_1_4392 z m)

@[reducible] noncomputable def ec60404_2604_1_4406 :
    Nat → Nat → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 15863723372244552636210064185071429668540689730233968100) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 15863723372244552636210064185071429668540689730233968100) ec60404_2604_1_953) :=
  fun (z m : Nat) ↦ @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 15863723372244552636210064185071429668540689730233968100) ec60404_2604_1_953 (ec60404_2604_1_3448 z) (ec60404_2604_1_4393 z m)

@[reducible] noncomputable def ec60404_2604_1_4407 :
    Nat → Nat → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 3359274090604807914148373305755700) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 3359274090604807914148373305755700) ec60404_2604_1_1058) :=
  fun (z m : Nat) ↦ ec60404_2604_1_1243 (ec60404_2604_1_4403 z m)

@[reducible] noncomputable def ec60404_2604_1_4410 :
    Real → Nat → Nat → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 170335432691452969216682038287435391536998760466866185969493624800) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 170335432691452969216682038287435391536998760466866185969493624800) ec60404_2604_1_766) :=
  fun (a0 : Real) (z m : Nat) ↦ @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 170335432691452969216682038287435391536998760466866185969493624800) ec60404_2604_1_766 (ec60404_2604_1_3370 z) (ec60404_2604_1_4396 a0 z m)

@[reducible] noncomputable def ec60404_2604_1_4411 :
    Nat → Nat → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 10396762048685810903036733600) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 10396762048685810903036733600) ec60404_2604_1_819) :=
  fun (z m : Nat) ↦ @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 10396762048685810903036733600) ec60404_2604_1_819 ec60404_2604_1_1020 (ec60404_2604_1_4400 z m)

@[reducible] noncomputable def ec60404_2604_1_4412 :
    Real → Nat → Nat → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 991482710765284539763129073471345016576356070621185200) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 991482710765284539763129073471345016576356070621185200) ec60404_2604_1_594) :=
  fun (a0 : Real) (z m : Nat) ↦ @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 991482710765284539763129073471345016576356070621185200) ec60404_2604_1_594 (ec60404_2604_1_4301 z m) (ec60404_2604_1_4349 a0 z m)

@[reducible] noncomputable def ec60404_2604_1_4413 :
    Nat → Nat → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 4309552204638424027433904861876360159592765092961168936072485478000) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 4309552204638424027433904861876360159592765092961168936072485478000) ec60404_2604_1_841) :=
  fun (z m : Nat) ↦ @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 4309552204638424027433904861876360159592765092961168936072485478000) ec60404_2604_1_841 (ec60404_2604_1_3416 z) (ec60404_2604_1_4398 z m)

@[reducible] noncomputable def ec60404_2604_1_4414 :
    Nat → Nat → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 3359274090604807914148373305755700) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 3359274090604807914148373305755700) ec60404_2604_1_1141) :=
  fun (z m : Nat) ↦ ec60404_2604_1_3528 z (ec60404_2604_1_4407 z m)

@[reducible] noncomputable def ec60404_2604_1_4416 :
    Real → Nat → Nat → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 1039644974923418770719105112179635446033755314672648165785600) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 1039644974923418770719105112179635446033755314672648165785600) ec60404_2604_1_811) :=
  fun (a0 : Real) (z m : Nat) ↦ @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 1039644974923418770719105112179635446033755314672648165785600) ec60404_2604_1_811 (ec60404_2604_1_3416 z) (ec60404_2604_1_4401 a0 z m)

@[reducible] noncomputable def ec60404_2604_1_4419 :
    Nat → Nat → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 3359274090604807914148373305755700) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 3359274090604807914148373305755700) ec60404_2604_1_1183) :=
  fun (z m : Nat) ↦ ec60404_2604_1_3535 z (ec60404_2604_1_4414 z m)

@[reducible] noncomputable def ec60404_2604_1_4421 :
    Nat → Nat → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 15863723372244552636210064185071429668540689730233968100) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 15863723372244552636210064185071429668540689730233968100) ec60404_2604_1_993) :=
  fun (z m : Nat) ↦ @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 15863723372244552636210064185071429668540689730233968100) ec60404_2604_1_993 (ec60404_2604_1_3416 z) (ec60404_2604_1_4406 z m)

@[reducible] noncomputable def ec60404_2604_1_4423 :
    Nat → Nat → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 1039644974923419001563497542275801200086385295552855775641600) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 1039644974923419001563497542275801200086385295552855775641600) ec60404_2604_1_930) :=
  fun (z m : Nat) ↦ @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 1039644974923419001563497542275801200086385295552855775641600) ec60404_2604_1_930 (ec60404_2604_1_3416 z) (ec60404_2604_1_4405 z m)

@[reducible] noncomputable def ec60404_2604_1_4424 :
    Nat → Nat → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 20792899498468380031199501761739423460459985024729703514112) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 20792899498468380031199501761739423460459985024729703514112) ec60404_2604_1_935) :=
  fun (z m : Nat) ↦ @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 20792899498468380031199501761739423460459985024729703514112) ec60404_2604_1_935 (ec60404_2604_1_4088 m) (ec60404_2604_1_4399 z m)

@[reducible] noncomputable def ec60404_2604_1_4427 :
    Nat → Nat → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 212770944252174734759821512) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 212770944252174734759821512) ec60404_2604_1_758) :=
  fun (z m : Nat) ↦ @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 212770944252174734759821512) ec60404_2604_1_758 (ec60404_2604_1_4090 m) (ec60404_2604_1_4402 z m)

@[reducible] noncomputable def ec60404_2604_1_4428 :
    Nat → Nat → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 3359274090604807914148373305755700) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 3359274090604807914148373305755700) ec60404_2604_1_1213) :=
  fun (z m : Nat) ↦ ec60404_2604_1_3503 z (ec60404_2604_1_4419 z m)

@[reducible] noncomputable def ec60404_2604_1_4432 :
    Nat → Nat → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env :=
  fun (z m : Nat) ↦ ec60404_2604_1_1272 (ec60404_2604_1_4428 z m)

@[reducible] noncomputable def ec60404_2604_1_4434 :
    Nat → Nat → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 10396762048685810903036733600) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 10396762048685810903036733600) ec60404_2604_1_874) :=
  fun (z m : Nat) ↦ @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 10396762048685810903036733600) ec60404_2604_1_874 (ec60404_2604_1_3416 z) (ec60404_2604_1_4411 z m)

@[reducible] noncomputable def ec60404_2604_1_4435 :
    Nat → Nat → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 4309552204638424027433904861876360159592765092961168936072485478000) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 4309552204638424027433904861876360159592765092961168936072485478000) ec60404_2604_1_890) :=
  fun (z m : Nat) ↦ @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 4309552204638424027433904861876360159592765092961168936072485478000) ec60404_2604_1_890 (ec60404_2604_1_3488 z) (ec60404_2604_1_4413 z m)

@[reducible] noncomputable def ec60404_2604_1_4443 :
    Real → Nat → Nat → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 1039644974923418770719105112179635446033755314672648165785600) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 1039644974923418770719105112179635446033755314672648165785600) ec60404_2604_1_888) :=
  fun (a0 : Real) (z m : Nat) ↦ @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 1039644974923418770719105112179635446033755314672648165785600) ec60404_2604_1_888 (ec60404_2604_1_3411 z) (ec60404_2604_1_4416 a0 z m)

@[reducible] noncomputable def ec60404_2604_1_4450 :
    Real → Nat → Nat → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 170335432691452969216682038287435391536998760466866185969493624800) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 170335432691452969216682038287435391536998760466866185969493624800) ec60404_2604_1_836) :=
  fun (a0 : Real) (z m : Nat) ↦ @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 170335432691452969216682038287435391536998760466866185969493624800) ec60404_2604_1_836 (ec60404_2604_1_4080 m) (ec60404_2604_1_4410 a0 z m)

@[reducible] noncomputable def ec60404_2604_1_4456 :
    Nat → Nat → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 15863723372244552636210064185071429668540689730233968100) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 15863723372244552636210064185071429668540689730233968100) ec60404_2604_1_1035) :=
  fun (z m : Nat) ↦ @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 15863723372244552636210064185071429668540689730233968100) ec60404_2604_1_1035 (ec60404_2604_1_3836 z) (ec60404_2604_1_4421 z m)

@[reducible] noncomputable def ec60404_2604_1_4458 :
    Nat → Nat → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 1039644974923419001563497542275801200086385295552855775641600) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 1039644974923419001563497542275801200086385295552855775641600) ec60404_2604_1_969) :=
  fun (z m : Nat) ↦ @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 1039644974923419001563497542275801200086385295552855775641600) ec60404_2604_1_969 (ec60404_2604_1_3836 z) (ec60404_2604_1_4423 z m)

@[reducible] noncomputable def ec60404_2604_1_4464 :
    Nat → Nat → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 20792899498468380031199501761739423460459985024729703514112) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 20792899498468380031199501761739423460459985024729703514112) ec60404_2604_1_980) :=
  fun (z m : Nat) ↦ @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 20792899498468380031199501761739423460459985024729703514112) ec60404_2604_1_980 (ec60404_2604_1_3403 z) (ec60404_2604_1_4424 z m)

@[reducible] noncomputable def ec60404_2604_1_4471 :
    Nat → Nat → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 212770944252174734759821512) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 212770944252174734759821512) ec60404_2604_1_824) :=
  fun (z m : Nat) ↦ @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 212770944252174734759821512) ec60404_2604_1_824 (ec60404_2604_1_3421 z) (ec60404_2604_1_4427 z m)

@[reducible] noncomputable def ec60404_2604_1_4475 :
    Real → Nat → Nat → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 170335432691452969216682038287435391536998760466866185969493624800) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 170335432691452969216682038287435391536998760466866185969493624800) ec60404_2604_1_886) :=
  fun (a0 : Real) (z m : Nat) ↦ @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 170335432691452969216682038287435391536998760466866185969493624800) ec60404_2604_1_886 (ec60404_2604_1_3416 z) (ec60404_2604_1_4450 a0 z m)

@[reducible] noncomputable def ec60404_2604_1_4476 :
    Real → Nat → Nat → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 991482710765284539763129073471345016576356070621185200) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 991482710765284539763129073471345016576356070621185200) ec60404_2604_1_783) :=
  fun (a0 : Real) (z m : Nat) ↦ @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 991482710765284539763129073471345016576356070621185200) ec60404_2604_1_783 (ec60404_2604_1_4202 z m) (ec60404_2604_1_4412 a0 z m)

@[reducible] noncomputable def ec60404_2604_1_4477 :
    Nat → Nat → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 10396762048685810903036733600) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 10396762048685810903036733600) ec60404_2604_1_948) :=
  fun (z m : Nat) ↦ @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 10396762048685810903036733600) ec60404_2604_1_948 (ec60404_2604_1_4088 m) (ec60404_2604_1_4434 z m)

@[reducible] noncomputable def ec60404_2604_1_4478 :
    Real → Nat → Nat → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 1039644974923418770719105112179635446033755314672648165785600) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 1039644974923418770719105112179635446033755314672648165785600) ec60404_2604_1_949) :=
  fun (a0 : Real) (z m : Nat) ↦ @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 1039644974923418770719105112179635446033755314672648165785600) ec60404_2604_1_949 (ec60404_2604_1_4059 a0 z) (ec60404_2604_1_4443 a0 z m)

@[reducible] noncomputable def ec60404_2604_1_4487 :
    Nat → Nat → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 1039644974923419001563497542275801200086385295552855775641600) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 1039644974923419001563497542275801200086385295552855775641600) ec60404_2604_1_1015) :=
  fun (z m : Nat) ↦ @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 1039644974923419001563497542275801200086385295552855775641600) ec60404_2604_1_1015 (ec60404_2604_1_4088 m) (ec60404_2604_1_4458 z m)

@[reducible] noncomputable def ec60404_2604_1_4488 :
    Nat → Nat → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 4309552204638424027433904861876360159592765092961168936072485478000) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 4309552204638424027433904861876360159592765092961168936072485478000) ec60404_2604_1_939) :=
  fun (z m : Nat) ↦ @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 4309552204638424027433904861876360159592765092961168936072485478000) ec60404_2604_1_939 (ec60404_2604_1_4166 m) (ec60404_2604_1_4435 z m)

@[reducible] noncomputable def ec60404_2604_1_4489 :
    Nat → Nat → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 15863723372244552636210064185071429668540689730233968100) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 15863723372244552636210064185071429668540689730233968100) ec60404_2604_1_1065) :=
  fun (z m : Nat) ↦ @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 15863723372244552636210064185071429668540689730233968100) ec60404_2604_1_1065 (ec60404_2604_1_4088 m) (ec60404_2604_1_4456 z m)

@[reducible] noncomputable def ec60404_2604_1_4491 :
    Nat → Nat → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 241785163922925834954355400) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 241785163922925834954355400) ec60404_2604_1_798) :=
  fun (z m : Nat) ↦ @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 241785163922925834954355400) ec60404_2604_1_798 (ec60404_2604_1_4301 z m) (ec60404_2604_1_4404 z m)

@[reducible] noncomputable def ec60404_2604_1_4498 :
    Nat → Nat → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 10396762048685810903036733600) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 10396762048685810903036733600) ec60404_2604_1_992) :=
  fun (z m : Nat) ↦ @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 10396762048685810903036733600) ec60404_2604_1_992 (ec60404_2604_1_3403 z) (ec60404_2604_1_4477 z m)

@[reducible] noncomputable def ec60404_2604_1_4499 :
    Nat → Nat → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 20792899498468380031199501761739423460459985024729703514112) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 20792899498468380031199501761739423460459985024729703514112) ec60404_2604_1_1039) :=
  fun (z m : Nat) ↦ @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 20792899498468380031199501761739423460459985024729703514112) ec60404_2604_1_1039 (ec60404_2604_1_4131 m) (ec60404_2604_1_4464 z m)

@[reducible] noncomputable def ec60404_2604_1_4501 :
    Real → Nat → Nat → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 991482710765284539763129073471345016576356070621185200) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 991482710765284539763129073471345016576356070621185200) ec60404_2604_1_864) :=
  fun (a0 : Real) (z m : Nat) ↦ @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 991482710765284539763129073471345016576356070621185200) ec60404_2604_1_864 (ec60404_2604_1_3370 z) (ec60404_2604_1_4476 a0 z m)

@[reducible] noncomputable def ec60404_2604_1_4503 :
    Real → Nat → Nat → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 170335432691452969216682038287435391536998760466866185969493624800) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 170335432691452969216682038287435391536998760466866185969493624800) ec60404_2604_1_951) :=
  fun (a0 : Real) (z m : Nat) ↦ @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 170335432691452969216682038287435391536998760466866185969493624800) ec60404_2604_1_951 (ec60404_2604_1_4090 m) (ec60404_2604_1_4475 a0 z m)

@[reducible] noncomputable def ec60404_2604_1_4506 :
    Nat → Nat → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 212770944252174734759821512) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 212770944252174734759821512) ec60404_2604_1_872) :=
  fun (z m : Nat) ↦ @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 212770944252174734759821512) ec60404_2604_1_872 (ec60404_2604_1_4168 z m) (ec60404_2604_1_4471 z m)

@[reducible] noncomputable def ec60404_2604_1_4508 :
    Nat → Nat → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 4309552204638424027433904861876360159592765092961168936072485478000) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 4309552204638424027433904861876360159592765092961168936072485478000) ec60404_2604_1_987) :=
  fun (z m : Nat) ↦ @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 4309552204638424027433904861876360159592765092961168936072485478000) ec60404_2604_1_987 (ec60404_2604_1_3433 z) (ec60404_2604_1_4488 z m)

@[reducible] noncomputable def ec60404_2604_1_4511 :
    Nat → Nat → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 1039644974923419001563497542275801200086385295552855775641600) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 1039644974923419001563497542275801200086385295552855775641600) ec60404_2604_1_1069) :=
  fun (z m : Nat) ↦ @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 1039644974923419001563497542275801200086385295552855775641600) ec60404_2604_1_1069 (ec60404_2604_1_3403 z) (ec60404_2604_1_4487 z m)

@[reducible] noncomputable def ec60404_2604_1_4512 :
    Nat → Nat → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env :=
  fun (z m : Nat) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 10396762048685810903036733600) ec60404_2604_1_1008 (ec60404_2604_1_4498 z m)

@[reducible] noncomputable def ec60404_2604_1_4515 :
    Real → Nat → Nat → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 1039644974923418770719105112179635446033755314672648165785600) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 1039644974923418770719105112179635446033755314672648165785600) ec60404_2604_1_973) :=
  fun (a0 : Real) (z m : Nat) ↦ @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 1039644974923418770719105112179635446033755314672648165785600) ec60404_2604_1_973 (ec60404_2604_1_4125 m) (ec60404_2604_1_4478 a0 z m)

@[reducible] noncomputable def ec60404_2604_1_4517 :
    Real → Nat → Nat → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 12) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 12) ec60404_2604_1_69) :=
  fun (a0 : Real) (z m : Nat) ↦ ec60404_2604_1_143 (ec60404_2604_1_4370 a0 z m) (ec60404_2604_1_4388 a0 z m)

@[reducible] noncomputable def ec60404_2604_1_4524 :
    Real → Nat → Nat → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 12) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 12) ec60404_2604_1_69) :=
  fun (a0 : Real) (z m : Nat) ↦ ec60404_2604_1_143 (ec60404_2604_1_4379 a0 z m) (ec60404_2604_1_4380 a0 z m)

@[reducible] noncomputable def ec60404_2604_1_4533 :
    Real → Nat → Nat → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env :=
  fun (a0 : Real) (z m : Nat) ↦ ec60404_2604_1_313 (ec60404_2604_1_4524 a0 z m)

@[reducible] noncomputable def ec60404_2604_1_4535 :
    Real → Nat → Nat → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env :=
  fun (a0 : Real) (z m : Nat) ↦ ec60404_2604_1_313 (ec60404_2604_1_4517 a0 z m)

@[reducible] noncomputable def ec60404_2604_1_4537 :
    Nat → Nat → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env :=
  fun (z m : Nat) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 212770944252174734759821512) ec60404_2604_1_938 (ec60404_2604_1_4506 z m)

@[reducible] noncomputable def ec60404_2604_1_4540 :
    Real → Nat → Nat → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 991482710765284539763129073471345016576356070621185200) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 991482710765284539763129073471345016576356070621185200) ec60404_2604_1_908) :=
  fun (a0 : Real) (z m : Nat) ↦ @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 991482710765284539763129073471345016576356070621185200) ec60404_2604_1_908 (ec60404_2604_1_3416 z) (ec60404_2604_1_4501 a0 z m)

@[reducible] noncomputable def ec60404_2604_1_4549 :
    Real → Nat → Nat → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 170335432691452969216682038287435391536998760466866185969493624800) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 170335432691452969216682038287435391536998760466866185969493624800) ec60404_2604_1_977) :=
  fun (a0 : Real) (z m : Nat) ↦ @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 170335432691452969216682038287435391536998760466866185969493624800) ec60404_2604_1_977 (ec60404_2604_1_3411 z) (ec60404_2604_1_4503 a0 z m)

@[reducible] noncomputable def ec60404_2604_1_4553 :
    Nat → Nat → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 15863723372244552636210064185071429668540689730233968100) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 15863723372244552636210064185071429668540689730233968100) ec60404_2604_1_1114) :=
  fun (z m : Nat) ↦ @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 15863723372244552636210064185071429668540689730233968100) ec60404_2604_1_1114 (ec60404_2604_1_4131 m) (ec60404_2604_1_4489 z m)

@[reducible] noncomputable def ec60404_2604_1_4560 :
    Nat → Nat → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 241785163922925834954355400) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 241785163922925834954355400) ec60404_2604_1_851) :=
  fun (z m : Nat) ↦ @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 241785163922925834954355400) ec60404_2604_1_851 (ec60404_2604_1_4202 z m) (ec60404_2604_1_4491 z m)

@[reducible] noncomputable def ec60404_2604_1_4561 :
    Nat → Nat → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 4309552204638424027433904861876360159592765092961168936072485478000) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 4309552204638424027433904861876360159592765092961168936072485478000) ec60404_2604_1_1013) :=
  fun (z m : Nat) ↦ @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 4309552204638424027433904861876360159592765092961168936072485478000) ec60404_2604_1_1013 (ec60404_2604_1_4088 m) (ec60404_2604_1_4508 z m)

@[reducible] noncomputable def ec60404_2604_1_4562 :
    Real → Nat → Nat → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 991482710765284539763129073471345016576356070621185200) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 991482710765284539763129073471345016576356070621185200) ec60404_2604_1_926) :=
  fun (a0 : Real) (z m : Nat) ↦ @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 991482710765284539763129073471345016576356070621185200) ec60404_2604_1_926 (ec60404_2604_1_3411 z) (ec60404_2604_1_4540 a0 z m)

@[reducible] noncomputable def ec60404_2604_1_4563 :
    Real → Nat → Nat → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 1039644974923418770719105112179635446033755314672648165785600) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 1039644974923418770719105112179635446033755314672648165785600) ec60404_2604_1_1006) :=
  fun (a0 : Real) (z m : Nat) ↦ @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 1039644974923418770719105112179635446033755314672648165785600) ec60404_2604_1_1006 (ec60404_2604_1_4088 m) (ec60404_2604_1_4515 a0 z m)

@[reducible] noncomputable def ec60404_2604_1_4564 :
    Nat → Nat → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 20792899498468380031199501761739423460459985024729703514112) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 20792899498468380031199501761739423460459985024729703514112) ec60404_2604_1_1072) :=
  fun (z m : Nat) ↦ @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 20792899498468380031199501761739423460459985024729703514112) ec60404_2604_1_1072 (ec60404_2604_1_4186 m) (ec60404_2604_1_4499 z m)

@[reducible] noncomputable def ec60404_2604_1_4565 :
    Real → Nat → Nat → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 170335432691452969216682038287435391536998760466866185969493624800) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 170335432691452969216682038287435391536998760466866185969493624800) ec60404_2604_1_1034) :=
  fun (a0 : Real) (z m : Nat) ↦ @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 170335432691452969216682038287435391536998760466866185969493624800) ec60404_2604_1_1034 (ec60404_2604_1_3421 z) (ec60404_2604_1_4549 a0 z m)

@[reducible] noncomputable def ec60404_2604_1_4566 :
    Nat → Nat → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 1039644974923419001563497542275801200086385295552855775641600) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 1039644974923419001563497542275801200086385295552855775641600) ec60404_2604_1_1111) :=
  fun (z m : Nat) ↦ @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 1039644974923419001563497542275801200086385295552855775641600) ec60404_2604_1_1111 (ec60404_2604_1_4131 m) (ec60404_2604_1_4511 z m)

@[reducible] noncomputable def ec60404_2604_1_4570 :
    Real → Nat → Nat → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 1039644974923418770719105112179635446033755314672648165785600) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 1039644974923418770719105112179635446033755314672648165785600) ec60404_2604_1_1076) :=
  fun (a0 : Real) (z m : Nat) ↦ @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 1039644974923418770719105112179635446033755314672648165785600) ec60404_2604_1_1076 ec60404_2604_1_1020 (ec60404_2604_1_4563 a0 z m)

@[reducible] noncomputable def ec60404_2604_1_4574 :
    Nat → Nat → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 20792899498468380031199501761739423460459985024729703514112) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 20792899498468380031199501761739423460459985024729703514112) ec60404_2604_1_1130) :=
  fun (z m : Nat) ↦ @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 20792899498468380031199501761739423460459985024729703514112) ec60404_2604_1_1130 (ec60404_2604_1_3393 z) (ec60404_2604_1_4564 z m)

@[reducible] noncomputable def ec60404_2604_1_4575 :
    Real → Nat → Nat → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 991482710765284539763129073471345016576356070621185200) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 991482710765284539763129073471345016576356070621185200) ec60404_2604_1_971) :=
  fun (a0 : Real) (z m : Nat) ↦ @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 991482710765284539763129073471345016576356070621185200) ec60404_2604_1_971 (ec60404_2604_1_4059 a0 z) (ec60404_2604_1_4562 a0 z m)

@[reducible] noncomputable def ec60404_2604_1_4576 :
    Nat → Nat → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 241785163922925834954355400) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 241785163922925834954355400) ec60404_2604_1_896) :=
  fun (z m : Nat) ↦ @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 241785163922925834954355400) ec60404_2604_1_896 (ec60404_2604_1_4080 m) (ec60404_2604_1_4560 z m)

@[reducible] noncomputable def ec60404_2604_1_4577 :
    Real → Nat → Nat → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 170335432691452969216682038287435391536998760466866185969493624800) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 170335432691452969216682038287435391536998760466866185969493624800) ec60404_2604_1_1094) :=
  fun (a0 : Real) (z m : Nat) ↦ @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 170335432691452969216682038287435391536998760466866185969493624800) ec60404_2604_1_1094 (ec60404_2604_1_4059 a0 z) (ec60404_2604_1_4565 a0 z m)

@[reducible] noncomputable def ec60404_2604_1_4579 :
    Nat → Nat → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 15863723372244552636210064185071429668540689730233968100) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 15863723372244552636210064185071429668540689730233968100) ec60404_2604_1_1177) :=
  fun (z m : Nat) ↦ @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 15863723372244552636210064185071429668540689730233968100) ec60404_2604_1_1177 (ec60404_2604_1_4186 m) (ec60404_2604_1_4553 z m)

@[reducible] noncomputable def ec60404_2604_1_4581 :
    Nat → Nat → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 4309552204638424027433904861876360159592765092961168936072485478000) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 4309552204638424027433904861876360159592765092961168936072485478000) ec60404_2604_1_1063) :=
  fun (z m : Nat) ↦ @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 4309552204638424027433904861876360159592765092961168936072485478000) ec60404_2604_1_1063 (ec60404_2604_1_4131 m) (ec60404_2604_1_4561 z m)

@[reducible] noncomputable def ec60404_2604_1_4582 :
    Nat → Nat → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 241785163922925834954355400) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 241785163922925834954355400) ec60404_2604_1_936) :=
  fun (z m : Nat) ↦ @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 241785163922925834954355400) ec60404_2604_1_936 (ec60404_2604_1_3370 z) (ec60404_2604_1_4576 z m)

@[reducible] noncomputable def ec60404_2604_1_4584 :
    Nat → Nat → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 1039644974923419001563497542275801200086385295552855775641600) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 1039644974923419001563497542275801200086385295552855775641600) ec60404_2604_1_1172) :=
  fun (z m : Nat) ↦ @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 1039644974923419001563497542275801200086385295552855775641600) ec60404_2604_1_1172 (ec60404_2604_1_4186 m) (ec60404_2604_1_4566 z m)

@[reducible] noncomputable def ec60404_2604_1_4585 :
    Real → Nat → Nat → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 1039644974923418770719105112179635446033755314672648165785600) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 1039644974923418770719105112179635446033755314672648165785600) ec60404_2604_1_1123) :=
  fun (a0 : Real) (z m : Nat) ↦ @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 1039644974923418770719105112179635446033755314672648165785600) ec60404_2604_1_1123 (ec60404_2604_1_4131 m) (ec60404_2604_1_4570 a0 z m)

@[reducible] noncomputable def ec60404_2604_1_4587 :
    Nat → Nat → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 20792899498468380031199501761739423460459985024729703514112) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 20792899498468380031199501761739423460459985024729703514112) ec60404_2604_1_1180) :=
  fun (z m : Nat) ↦ @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 20792899498468380031199501761739423460459985024729703514112) ec60404_2604_1_1180 (ec60404_2604_1_4109 z m) (ec60404_2604_1_4574 z m)

@[reducible] noncomputable def ec60404_2604_1_4588 :
    Real → Nat → Nat → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 991482710765284539763129073471345016576356070621185200) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 991482710765284539763129073471345016576356070621185200) ec60404_2604_1_999) :=
  fun (a0 : Real) (z m : Nat) ↦ @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 991482710765284539763129073471345016576356070621185200) ec60404_2604_1_999 (ec60404_2604_1_4125 m) (ec60404_2604_1_4575 a0 z m)

@[reducible] noncomputable def ec60404_2604_1_4589 :
    Nat → Nat → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 15863723372244552636210064185071429668540689730233968100) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 15863723372244552636210064185071429668540689730233968100) ec60404_2604_1_1218) :=
  fun (z m : Nat) ↦ @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 15863723372244552636210064185071429668540689730233968100) ec60404_2604_1_1218 (ec60404_2604_1_4080 m) (ec60404_2604_1_4579 z m)

@[reducible] noncomputable def ec60404_2604_1_4590 :
    Real → Nat → Nat → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 170335432691452969216682038287435391536998760466866185969493624800) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 170335432691452969216682038287435391536998760466866185969493624800) ec60404_2604_1_1118) :=
  fun (a0 : Real) (z m : Nat) ↦ @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 170335432691452969216682038287435391536998760466866185969493624800) ec60404_2604_1_1118 (ec60404_2604_1_4125 m) (ec60404_2604_1_4577 a0 z m)

@[reducible] noncomputable def ec60404_2604_1_4593 :
    Nat → Nat → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 241785163922925834954355400) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 241785163922925834954355400) ec60404_2604_1_981) :=
  fun (z m : Nat) ↦ @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 241785163922925834954355400) ec60404_2604_1_981 (ec60404_2604_1_3416 z) (ec60404_2604_1_4582 z m)

@[reducible] noncomputable def ec60404_2604_1_4596 :
    Nat → Nat → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 1039644974923419001563497542275801200086385295552855775641600) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 1039644974923419001563497542275801200086385295552855775641600) ec60404_2604_1_1229) :=
  fun (z m : Nat) ↦ @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 1039644974923419001563497542275801200086385295552855775641600) ec60404_2604_1_1229 (ec60404_2604_1_3393 z) (ec60404_2604_1_4584 z m)

@[reducible] noncomputable def ec60404_2604_1_4597 :
    Real → Nat → Nat → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 170335432691452969216682038287435391536998760466866185969493624800) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 170335432691452969216682038287435391536998760466866185969493624800) ec60404_2604_1_1170) :=
  fun (a0 : Real) (z m : Nat) ↦ @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 170335432691452969216682038287435391536998760466866185969493624800) ec60404_2604_1_1170 ec60404_2604_1_1020 (ec60404_2604_1_4590 a0 z m)

@[reducible] noncomputable def ec60404_2604_1_4598 :
    Nat → Nat → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 4309552204638424027433904861876360159592765092961168936072485478000) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 4309552204638424027433904861876360159592765092961168936072485478000) ec60404_2604_1_1108) :=
  fun (z m : Nat) ↦ @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 4309552204638424027433904861876360159592765092961168936072485478000) ec60404_2604_1_1108 (ec60404_2604_1_4186 m) (ec60404_2604_1_4581 z m)

@[reducible] noncomputable def ec60404_2604_1_4599 :
    Real → Nat → Nat → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 1039644974923418770719105112179635446033755314672648165785600) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 1039644974923418770719105112179635446033755314672648165785600) ec60404_2604_1_1184) :=
  fun (a0 : Real) (z m : Nat) ↦ @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 1039644974923418770719105112179635446033755314672648165785600) ec60404_2604_1_1184 (ec60404_2604_1_4049 a0 z) (ec60404_2604_1_4585 a0 z m)

@[reducible] noncomputable def ec60404_2604_1_4600 :
    Nat → Nat → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 241785163922925834954355400) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 241785163922925834954355400) ec60404_2604_1_1026) :=
  fun (z m : Nat) ↦ @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 241785163922925834954355400) ec60404_2604_1_1026 (ec60404_2604_1_3403 z) (ec60404_2604_1_4593 z m)

@[reducible] noncomputable def ec60404_2604_1_4601 :
    Nat → Nat → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 15863723372244552636210064185071429668540689730233968100) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 15863723372244552636210064185071429668540689730233968100) ec60404_2604_1_1261) :=
  fun (z m : Nat) ↦ @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 15863723372244552636210064185071429668540689730233968100) ec60404_2604_1_1261 (ec60404_2604_1_4090 m) (ec60404_2604_1_4589 z m)

@[reducible] noncomputable def ec60404_2604_1_4602 :
    Real → Nat → Nat → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 991482710765284539763129073471345016576356070621185200) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 991482710765284539763129073471345016576356070621185200) ec60404_2604_1_1054) :=
  fun (a0 : Real) (z m : Nat) ↦ @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 991482710765284539763129073471345016576356070621185200) ec60404_2604_1_1054 (ec60404_2604_1_4088 m) (ec60404_2604_1_4588 a0 z m)

@[reducible] noncomputable def ec60404_2604_1_4603 :
    Nat → Nat → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 20792899498468380031199501761739423460459985024729703514112) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 20792899498468380031199501761739423460459985024729703514112) ec60404_2604_1_1235) :=
  fun (z m : Nat) ↦ @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 20792899498468380031199501761739423460459985024729703514112) ec60404_2604_1_1235 (ec60404_2604_1_4167 z m) (ec60404_2604_1_4587 z m)

@[reducible] noncomputable def ec60404_2604_1_4605 :
    Nat → Nat → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 1039644974923419001563497542275801200086385295552855775641600) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 1039644974923419001563497542275801200086385295552855775641600) ec60404_2604_1_1250) :=
  fun (z m : Nat) ↦ @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 1039644974923419001563497542275801200086385295552855775641600) ec60404_2604_1_1250 (ec60404_2604_1_4109 z m) (ec60404_2604_1_4596 z m)

@[reducible] noncomputable def ec60404_2604_1_4606 :
    Real → Nat → Nat → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 991482710765284539763129073471345016576356070621185200) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 991482710765284539763129073471345016576356070621185200) ec60404_2604_1_1127) :=
  fun (a0 : Real) (z m : Nat) ↦ @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 991482710765284539763129073471345016576356070621185200) ec60404_2604_1_1127 ec60404_2604_1_1020 (ec60404_2604_1_4602 a0 z m)

@[reducible] noncomputable def ec60404_2604_1_4607 :
    Real → Nat → Nat → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 170335432691452969216682038287435391536998760466866185969493624800) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 170335432691452969216682038287435391536998760466866185969493624800) ec60404_2604_1_1205) :=
  fun (a0 : Real) (z m : Nat) ↦ @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 170335432691452969216682038287435391536998760466866185969493624800) ec60404_2604_1_1205 (ec60404_2604_1_4088 m) (ec60404_2604_1_4597 a0 z m)

@[reducible] noncomputable def ec60404_2604_1_4608 :
    Nat → Nat → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 241785163922925834954355400) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 241785163922925834954355400) ec60404_2604_1_1077) :=
  fun (z m : Nat) ↦ @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 241785163922925834954355400) ec60404_2604_1_1077 (ec60404_2604_1_3421 z) (ec60404_2604_1_4600 z m)

@[reducible] noncomputable def ec60404_2604_1_4609 :
    Nat → Nat → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 15863723372244552636210064185071429668540689730233968100) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 15863723372244552636210064185071429668540689730233968100) ec60404_2604_1_1277) :=
  fun (z m : Nat) ↦ @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 15863723372244552636210064185071429668540689730233968100) ec60404_2604_1_1277 (ec60404_2604_1_3393 z) (ec60404_2604_1_4601 z m)

@[reducible] noncomputable def ec60404_2604_1_4611 :
    Nat → Nat → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 20792899498468380031199501761739423460459985024729703514112) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 20792899498468380031199501761739423460459985024729703514112) ec60404_2604_1_1260) :=
  fun (z m : Nat) ↦ @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 20792899498468380031199501761739423460459985024729703514112) ec60404_2604_1_1260 (ec60404_2604_1_3621 z) (ec60404_2604_1_4603 z m)

@[reducible] noncomputable def ec60404_2604_1_4612 :
    Real → Nat → Nat → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 1039644974923418770719105112179635446033755314672648165785600) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 1039644974923418770719105112179635446033755314672648165785600) ec60404_2604_1_1233) :=
  fun (a0 : Real) (z m : Nat) ↦ @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 1039644974923418770719105112179635446033755314672648165785600) ec60404_2604_1_1233 (ec60404_2604_1_4186 m) (ec60404_2604_1_4599 a0 z m)

@[reducible] noncomputable def ec60404_2604_1_4614 :
    Nat → Nat → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 20792899498468380031199501761739423460459985024729703514112) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 20792899498468380031199501761739423460459985024729703514112) ec60404_2604_1_1282) :=
  fun (z m : Nat) ↦ @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 20792899498468380031199501761739423460459985024729703514112) ec60404_2604_1_1282 (ec60404_2604_1_3387 z) (ec60404_2604_1_4611 z m)

@[reducible] noncomputable def ec60404_2604_1_4615 :
    Nat → Nat → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 4309552204638424027433904861876360159592765092961168936072485478000) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 4309552204638424027433904861876360159592765092961168936072485478000) ec60404_2604_1_1176) :=
  fun (z m : Nat) ↦ @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 4309552204638424027433904861876360159592765092961168936072485478000) ec60404_2604_1_1176 (ec60404_2604_1_4248 z m) (ec60404_2604_1_4598 z m)

@[reducible] noncomputable def ec60404_2604_1_4617 :
    Real → Nat → Nat → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 991482710765284539763129073471345016576356070621185200) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 991482710765284539763129073471345016576356070621185200) ec60404_2604_1_1161) :=
  fun (a0 : Real) (z m : Nat) ↦ @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 991482710765284539763129073471345016576356070621185200) ec60404_2604_1_1161 (ec60404_2604_1_4131 m) (ec60404_2604_1_4606 a0 z m)

@[reducible] noncomputable def ec60404_2604_1_4618 :
    Nat → Nat → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 15863723372244552636210064185071429668540689730233968100) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 15863723372244552636210064185071429668540689730233968100) ec60404_2604_1_1320) :=
  fun (z m : Nat) ↦ @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 15863723372244552636210064185071429668540689730233968100) ec60404_2604_1_1320 (ec60404_2604_1_4125 m) (ec60404_2604_1_4609 z m)

@[reducible] noncomputable def ec60404_2604_1_4620 :
    Nat → Nat → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 1039644974923419001563497542275801200086385295552855775641600) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 1039644974923419001563497542275801200086385295552855775641600) ec60404_2604_1_1295) :=
  fun (z m : Nat) ↦ @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 1039644974923419001563497542275801200086385295552855775641600) ec60404_2604_1_1295 (ec60404_2604_1_4167 z m) (ec60404_2604_1_4605 z m)

@[reducible] noncomputable def ec60404_2604_1_4621 :
    Real → Nat → Nat → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 170335432691452969216682038287435391536998760466866185969493624800) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 170335432691452969216682038287435391536998760466866185969493624800) ec60404_2604_1_1248) :=
  fun (a0 : Real) (z m : Nat) ↦ @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 170335432691452969216682038287435391536998760466866185969493624800) ec60404_2604_1_1248 (ec60404_2604_1_4131 m) (ec60404_2604_1_4607 a0 z m)

@[reducible] noncomputable def ec60404_2604_1_4623 :
    Nat → Nat → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 241785163922925834954355400) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 241785163922925834954355400) ec60404_2604_1_1133) :=
  fun (z m : Nat) ↦ @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 241785163922925834954355400) ec60404_2604_1_1133 (ec60404_2604_1_4125 m) (ec60404_2604_1_4608 z m)

@[reducible] noncomputable def ec60404_2604_1_4626 :
    Nat → Nat → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env :=
  fun (z m : Nat) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 20792899498468380031199501761739423460459985024729703514112) ec60404_2604_1_1326 (ec60404_2604_1_4614 z m)

@[reducible] noncomputable def ec60404_2604_1_4628 :
    Real → Nat → Nat → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 1039644974923418770719105112179635446033755314672648165785600) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 1039644974923418770719105112179635446033755314672648165785600) ec60404_2604_1_1245) :=
  fun (a0 : Real) (z m : Nat) ↦ @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 1039644974923418770719105112179635446033755314672648165785600) ec60404_2604_1_1245 (ec60404_2604_1_4031 a0 z) (ec60404_2604_1_4612 a0 z m)

@[reducible] noncomputable def ec60404_2604_1_4642 :
    Nat → Nat → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 15863723372244552636210064185071429668540689730233968100) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 15863723372244552636210064185071429668540689730233968100) ec60404_2604_1_1343) :=
  fun (z m : Nat) ↦ @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 15863723372244552636210064185071429668540689730233968100) ec60404_2604_1_1343 ec60404_2604_1_1020 (ec60404_2604_1_4618 z m)

@[reducible] noncomputable def ec60404_2604_1_4643 :
    Nat → Nat → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 241785163922925834954355400) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 241785163922925834954355400) ec60404_2604_1_1166) :=
  fun (z m : Nat) ↦ @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 241785163922925834954355400) ec60404_2604_1_1166 ec60404_2604_1_1020 (ec60404_2604_1_4623 z m)

@[reducible] noncomputable def ec60404_2604_1_4644 :
    Real → Nat → Nat → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 991482710765284539763129073471345016576356070621185200) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 991482710765284539763129073471345016576356070621185200) ec60404_2604_1_1215) :=
  fun (a0 : Real) (z m : Nat) ↦ @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 991482710765284539763129073471345016576356070621185200) ec60404_2604_1_1215 (ec60404_2604_1_4049 a0 z) (ec60404_2604_1_4617 a0 z m)

@[reducible] noncomputable def ec60404_2604_1_4646 :
    Nat → Nat → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 1039644974923419001563497542275801200086385295552855775641600) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 1039644974923419001563497542275801200086385295552855775641600) ec60404_2604_1_1321) :=
  fun (z m : Nat) ↦ @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 1039644974923419001563497542275801200086385295552855775641600) ec60404_2604_1_1321 (ec60404_2604_1_3621 z) (ec60404_2604_1_4620 z m)

@[reducible] noncomputable def ec60404_2604_1_4649 :
    Real → Nat → Nat → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 170335432691452969216682038287435391536998760466866185969493624800) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 170335432691452969216682038287435391536998760466866185969493624800) ec60404_2604_1_1278) :=
  fun (a0 : Real) (z m : Nat) ↦ @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 170335432691452969216682038287435391536998760466866185969493624800) ec60404_2604_1_1278 (ec60404_2604_1_4049 a0 z) (ec60404_2604_1_4621 a0 z m)

@[reducible] noncomputable def ec60404_2604_1_4650 :
    Real → Nat → Nat → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 1039644974923418770719105112179635446033755314672648165785600) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 1039644974923418770719105112179635446033755314672648165785600) ec60404_2604_1_1286) :=
  fun (a0 : Real) (z m : Nat) ↦ @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 1039644974923418770719105112179635446033755314672648165785600) ec60404_2604_1_1286 (ec60404_2604_1_4073 a0 z) (ec60404_2604_1_4628 a0 z m)

@[reducible] noncomputable def ec60404_2604_1_4653 :
    Nat → Nat → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 15863723372244552636210064185071429668540689730233968100) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 15863723372244552636210064185071429668540689730233968100) ec60404_2604_1_1394) :=
  fun (z m : Nat) ↦ @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 15863723372244552636210064185071429668540689730233968100) ec60404_2604_1_1394 (ec60404_2604_1_3387 z) (ec60404_2604_1_4642 z m)

@[reducible] noncomputable def ec60404_2604_1_4655 :
    Nat → Nat → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 1039644974923419001563497542275801200086385295552855775641600) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 1039644974923419001563497542275801200086385295552855775641600) ec60404_2604_1_1345) :=
  fun (z m : Nat) ↦ @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 1039644974923419001563497542275801200086385295552855775641600) ec60404_2604_1_1345 (ec60404_2604_1_3387 z) (ec60404_2604_1_4646 z m)

@[reducible] noncomputable def ec60404_2604_1_4660 :
    Nat → Nat → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 241785163922925834954355400) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 241785163922925834954355400) ec60404_2604_1_1234) :=
  fun (z m : Nat) ↦ @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 241785163922925834954355400) ec60404_2604_1_1234 (ec60404_2604_1_4088 m) (ec60404_2604_1_4643 z m)

@[reducible] noncomputable def ec60404_2604_1_4667 :
    Nat → Nat → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env :=
  fun (z m : Nat) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 15863723372244552636210064185071429668540689730233968100) ec60404_2604_1_1426 (ec60404_2604_1_4653 z m)

@[reducible] noncomputable def ec60404_2604_1_4675 :
    Nat → Nat → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env :=
  fun (z m : Nat) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 1039644974923419001563497542275801200086385295552855775641600) ec60404_2604_1_1376 (ec60404_2604_1_4655 z m)

@[reducible] noncomputable def ec60404_2604_1_4685 :
    Real → Nat → Nat → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 1039644974923418770719105112179635446033755314672648165785600) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 1039644974923418770719105112179635446033755314672648165785600) ec60404_2604_1_1307) :=
  fun (a0 : Real) (z m : Nat) ↦ @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 1039644974923418770719105112179635446033755314672648165785600) ec60404_2604_1_1307 (ec60404_2604_1_4028 a0 z) (ec60404_2604_1_4650 a0 z m)

@[reducible] noncomputable def ec60404_2604_1_4700 :
    Nat → Nat → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 4309552204638424027433904861876360159592765092961168936072485478000) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 4309552204638424027433904861876360159592765092961168936072485478000) ec60404_2604_1_1236) :=
  fun (z m : Nat) ↦ @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 4309552204638424027433904861876360159592765092961168936072485478000) ec60404_2604_1_1236 (ec60404_2604_1_4277 z m) (ec60404_2604_1_4615 z m)

@[reducible] noncomputable def ec60404_2604_1_4715 :
    Real → Nat → Nat → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 991482710765284539763129073471345016576356070621185200) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 991482710765284539763129073471345016576356070621185200) ec60404_2604_1_1244) :=
  fun (a0 : Real) (z m : Nat) ↦ @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 991482710765284539763129073471345016576356070621185200) ec60404_2604_1_1244 (ec60404_2604_1_4186 m) (ec60404_2604_1_4644 a0 z m)

@[reducible] noncomputable def ec60404_2604_1_4723 :
    Real → Nat → Nat → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 170335432691452969216682038287435391536998760466866185969493624800) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 170335432691452969216682038287435391536998760466866185969493624800) ec60404_2604_1_1304) :=
  fun (a0 : Real) (z m : Nat) ↦ @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 170335432691452969216682038287435391536998760466866185969493624800) ec60404_2604_1_1304 (ec60404_2604_1_4186 m) (ec60404_2604_1_4649 a0 z m)

@[reducible] noncomputable def ec60404_2604_1_4731 :
    Nat → Nat → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 4309552204638424027433904861876360159592765092961168936072485478000) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 4309552204638424027433904861876360159592765092961168936072485478000) ec60404_2604_1_1255) :=
  fun (z m : Nat) ↦ @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 4309552204638424027433904861876360159592765092961168936072485478000) ec60404_2604_1_1255 (ec60404_2604_1_3397 z) (ec60404_2604_1_4700 z m)

@[reducible] noncomputable def ec60404_2604_1_4732 :
    Real → Nat → Nat → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 1039644974923418770719105112179635446033755314672648165785600) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 1039644974923418770719105112179635446033755314672648165785600) ec60404_2604_1_1342) :=
  fun (a0 : Real) (z m : Nat) ↦ @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 1039644974923418770719105112179635446033755314672648165785600) ec60404_2604_1_1342 (ec60404_2604_1_4063 a0 z) (ec60404_2604_1_4685 a0 z m)

@[reducible] noncomputable def ec60404_2604_1_4733 :
    Nat → Nat → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 241785163922925834954355400) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 241785163922925834954355400) ec60404_2604_1_1262) :=
  fun (z m : Nat) ↦ @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 241785163922925834954355400) ec60404_2604_1_1262 (ec60404_2604_1_4168 z m) (ec60404_2604_1_4660 z m)

@[reducible] noncomputable def ec60404_2604_1_4735 :
    Real → Nat → Nat → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 991482710765284539763129073471345016576356070621185200) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 991482710765284539763129073471345016576356070621185200) ec60404_2604_1_1283) :=
  fun (a0 : Real) (z m : Nat) ↦ @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 991482710765284539763129073471345016576356070621185200) ec60404_2604_1_1283 (ec60404_2604_1_4031 a0 z) (ec60404_2604_1_4715 a0 z m)

@[reducible] noncomputable def ec60404_2604_1_4737 :
    Nat → Nat → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 4309552204638424027433904861876360159592765092961168936072485478000) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 4309552204638424027433904861876360159592765092961168936072485478000) ec60404_2604_1_1274) :=
  fun (z m : Nat) ↦ @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 4309552204638424027433904861876360159592765092961168936072485478000) ec60404_2604_1_1274 (ec60404_2604_1_3453 z) (ec60404_2604_1_4731 z m)

@[reducible] noncomputable def ec60404_2604_1_4738 :
    Real → Nat → Nat → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 1039644974923418770719105112179635446033755314672648165785600) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 1039644974923418770719105112179635446033755314672648165785600) ec60404_2604_1_1377) :=
  fun (a0 : Real) (z m : Nat) ↦ @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 1039644974923418770719105112179635446033755314672648165785600) ec60404_2604_1_1377 (ec60404_2604_1_4074 a0 z) (ec60404_2604_1_4732 a0 z m)

@[reducible] noncomputable def ec60404_2604_1_4740 :
    Nat → Nat → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 4309552204638424027433904861876360159592765092961168936072485478000) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 4309552204638424027433904861876360159592765092961168936072485478000) ec60404_2604_1_1313) :=
  fun (z m : Nat) ↦ @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 4309552204638424027433904861876360159592765092961168936072485478000) ec60404_2604_1_1313 ec60404_2604_1_212 (ec60404_2604_1_4737 z m)

@[reducible] noncomputable def ec60404_2604_1_4741 :
    Real → Nat → Nat → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 991482710765284539763129073471345016576356070621185200) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 991482710765284539763129073471345016576356070621185200) ec60404_2604_1_1327) :=
  fun (a0 : Real) (z m : Nat) ↦ @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 991482710765284539763129073471345016576356070621185200) ec60404_2604_1_1327 (ec60404_2604_1_4073 a0 z) (ec60404_2604_1_4735 a0 z m)

@[reducible] noncomputable def ec60404_2604_1_4742 :
    Real → Nat → Nat → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 170335432691452969216682038287435391536998760466866185969493624800) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 170335432691452969216682038287435391536998760466866185969493624800) ec60404_2604_1_1358) :=
  fun (a0 : Real) (z m : Nat) ↦ @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 170335432691452969216682038287435391536998760466866185969493624800) ec60404_2604_1_1358 (ec60404_2604_1_4179 z m) (ec60404_2604_1_4723 a0 z m)

@[reducible] noncomputable def ec60404_2604_1_4744 :
    Real → Nat → Nat → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 1039644974923418770719105112179635446033755314672648165785600) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 1039644974923418770719105112179635446033755314672648165785600) ec60404_2604_1_1450) :=
  fun (a0 : Real) (z m : Nat) ↦ @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 1039644974923418770719105112179635446033755314672648165785600) ec60404_2604_1_1450 (ec60404_2604_1_8 a0) (ec60404_2604_1_4738 a0 z m)

@[reducible] noncomputable def ec60404_2604_1_4745 :
    Nat → Nat → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 241785163922925834954355400) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 241785163922925834954355400) ec60404_2604_1_1269) :=
  fun (z m : Nat) ↦ @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 241785163922925834954355400) ec60404_2604_1_1269 (ec60404_2604_1_4158 z m) (ec60404_2604_1_4733 z m)

@[reducible] noncomputable def ec60404_2604_1_4746 :
    Nat → Nat → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 4309552204638424027433904861876360159592765092961168936072485478000) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 4309552204638424027433904861876360159592765092961168936072485478000) ec60404_2604_1_1336) :=
  fun (z m : Nat) ↦ @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 4309552204638424027433904861876360159592765092961168936072485478000) ec60404_2604_1_1336 (ec60404_2604_1_3434 z) (ec60404_2604_1_4740 z m)

@[reducible] noncomputable def ec60404_2604_1_4747 :
    Real → Nat → Nat → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 991482710765284539763129073471345016576356070621185200) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 991482710765284539763129073471345016576356070621185200) ec60404_2604_1_1339) :=
  fun (a0 : Real) (z m : Nat) ↦ @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 991482710765284539763129073471345016576356070621185200) ec60404_2604_1_1339 (ec60404_2604_1_4028 a0 z) (ec60404_2604_1_4741 a0 z m)

@[reducible] noncomputable def ec60404_2604_1_4749 :
    Real → Nat → Nat → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 1039644974923418770719105112179635446033755314672648165785600) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 1039644974923418770719105112179635446033755314672648165785600) ec60404_2604_1_1487) :=
  fun (a0 : Real) (z m : Nat) ↦ @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 1039644974923418770719105112179635446033755314672648165785600) ec60404_2604_1_1487 (ec60404_2604_1_4053 a0 z) (ec60404_2604_1_4744 a0 z m)

@[reducible] noncomputable def ec60404_2604_1_4751 :
    Real → Nat → Nat → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 991482710765284539763129073471345016576356070621185200) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 991482710765284539763129073471345016576356070621185200) ec60404_2604_1_1382) :=
  fun (a0 : Real) (z m : Nat) ↦ @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 991482710765284539763129073471345016576356070621185200) ec60404_2604_1_1382 (ec60404_2604_1_4063 a0 z) (ec60404_2604_1_4747 a0 z m)

@[reducible] noncomputable def ec60404_2604_1_4752 :
    Nat → Nat → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 241785163922925834954355400) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 241785163922925834954355400) ec60404_2604_1_1324) :=
  fun (z m : Nat) ↦ @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 241785163922925834954355400) ec60404_2604_1_1324 (ec60404_2604_1_4182 m) (ec60404_2604_1_4745 z m)

@[reducible] noncomputable def ec60404_2604_1_4755 :
    Real → Nat → Nat → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 170335432691452969216682038287435391536998760466866185969493624800) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 170335432691452969216682038287435391536998760466866185969493624800) ec60404_2604_1_1374) :=
  fun (a0 : Real) (z m : Nat) ↦ @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 170335432691452969216682038287435391536998760466866185969493624800) ec60404_2604_1_1374 (ec60404_2604_1_4290 z m) (ec60404_2604_1_4742 a0 z m)

@[reducible] noncomputable def ec60404_2604_1_4756 :
    Nat → Nat → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 4309552204638424027433904861876360159592765092961168936072485478000) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 4309552204638424027433904861876360159592765092961168936072485478000) ec60404_2604_1_1386) :=
  fun (z m : Nat) ↦ @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 4309552204638424027433904861876360159592765092961168936072485478000) ec60404_2604_1_1386 (ec60404_2604_1_4189 z m) (ec60404_2604_1_4746 z m)

@[reducible] noncomputable def ec60404_2604_1_4759 :
    Nat → Nat → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env :=
  fun (z m : Nat) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 241785163922925834954355400) ec60404_2604_1_1337 (ec60404_2604_1_4752 z m)

@[reducible] noncomputable def ec60404_2604_1_4767 :
    Real → Nat → Nat → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 991482710765284539763129073471345016576356070621185200) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 991482710765284539763129073471345016576356070621185200) ec60404_2604_1_1447) :=
  fun (a0 : Real) (z m : Nat) ↦ @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 991482710765284539763129073471345016576356070621185200) ec60404_2604_1_1447 (ec60404_2604_1_4074 a0 z) (ec60404_2604_1_4751 a0 z m)

@[reducible] noncomputable def ec60404_2604_1_4776 :
    Nat → Nat → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 4309552204638424027433904861876360159592765092961168936072485478000) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 4309552204638424027433904861876360159592765092961168936072485478000) ec60404_2604_1_1419) :=
  fun (z m : Nat) ↦ @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 4309552204638424027433904861876360159592765092961168936072485478000) ec60404_2604_1_1419 (ec60404_2604_1_3450 z) (ec60404_2604_1_4756 z m)

@[reducible] noncomputable def ec60404_2604_1_4777 :
    Real → Nat → Nat → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 1039644974923418770719105112179635446033755314672648165785600) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 1039644974923418770719105112179635446033755314672648165785600) ec60404_2604_1_1539) :=
  fun (a0 : Real) (z m : Nat) ↦ @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 1039644974923418770719105112179635446033755314672648165785600) ec60404_2604_1_1539 (ec60404_2604_1_4253 a0 z m) (ec60404_2604_1_4749 a0 z m)

@[reducible] noncomputable def ec60404_2604_1_4779 :
    Real → Nat → Nat → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 991482710765284539763129073471345016576356070621185200) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 991482710765284539763129073471345016576356070621185200) ec60404_2604_1_1478) :=
  fun (a0 : Real) (z m : Nat) ↦ @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 991482710765284539763129073471345016576356070621185200) ec60404_2604_1_1478 (ec60404_2604_1_8 a0) (ec60404_2604_1_4767 a0 z m)

@[reducible] noncomputable def ec60404_2604_1_4780 :
    Real → Nat → Nat → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 991482710765284539763129073471345016576356070621185200) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 991482710765284539763129073471345016576356070621185200) ec60404_2604_1_1516) :=
  fun (a0 : Real) (z m : Nat) ↦ @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 991482710765284539763129073471345016576356070621185200) ec60404_2604_1_1516 (ec60404_2604_1_4053 a0 z) (ec60404_2604_1_4779 a0 z m)

@[reducible] noncomputable def ec60404_2604_1_4781 :
    Real → Nat → Nat → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 170335432691452969216682038287435391536998760466866185969493624800) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 170335432691452969216682038287435391536998760466866185969493624800) ec60404_2604_1_1444) :=
  fun (a0 : Real) (z m : Nat) ↦ @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 170335432691452969216682038287435391536998760466866185969493624800) ec60404_2604_1_1444 (ec60404_2604_1_4248 z m) (ec60404_2604_1_4755 a0 z m)

@[reducible] noncomputable def ec60404_2604_1_4783 :
    Nat → Nat → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 4309552204638424027433904861876360159592765092961168936072485478000) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 4309552204638424027433904861876360159592765092961168936072485478000) ec60404_2604_1_1495) :=
  fun (z m : Nat) ↦ @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 4309552204638424027433904861876360159592765092961168936072485478000) ec60404_2604_1_1495 (ec60404_2604_1_4160 z m) (ec60404_2604_1_4776 z m)

@[reducible] noncomputable def ec60404_2604_1_4785 :
    Real → Nat → Nat → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 1039644974923418770719105112179635446033755314672648165785600) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 1039644974923418770719105112179635446033755314672648165785600) ec60404_2604_1_1562) :=
  fun (a0 : Real) (z m : Nat) ↦ @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 1039644974923418770719105112179635446033755314672648165785600) ec60404_2604_1_1562 (ec60404_2604_1_4158 z m) (ec60404_2604_1_4777 a0 z m)

@[reducible] noncomputable def ec60404_2604_1_4786 :
    Nat → Nat → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 4309552204638424027433904861876360159592765092961168936072485478000) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 4309552204638424027433904861876360159592765092961168936072485478000) ec60404_2604_1_1532) :=
  fun (z m : Nat) ↦ @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 4309552204638424027433904861876360159592765092961168936072485478000) ec60404_2604_1_1532 ec60404_2604_1_1020 (ec60404_2604_1_4783 z m)

@[reducible] noncomputable def ec60404_2604_1_4787 :
    Real → Nat → Nat → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 170335432691452969216682038287435391536998760466866185969493624800) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 170335432691452969216682038287435391536998760466866185969493624800) ec60404_2604_1_1491) :=
  fun (a0 : Real) (z m : Nat) ↦ @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 170335432691452969216682038287435391536998760466866185969493624800) ec60404_2604_1_1491 (ec60404_2604_1_4031 a0 z) (ec60404_2604_1_4781 a0 z m)

@[reducible] noncomputable def ec60404_2604_1_4788 :
    Real → Nat → Nat → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 1039644974923418770719105112179635446033755314672648165785600) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 1039644974923418770719105112179635446033755314672648165785600) ec60404_2604_1_1603) :=
  fun (a0 : Real) (z m : Nat) ↦ @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 1039644974923418770719105112179635446033755314672648165785600) ec60404_2604_1_1603 (ec60404_2604_1_4057 a0 z) (ec60404_2604_1_4785 a0 z m)

@[reducible] noncomputable def ec60404_2604_1_4789 :
    Real → Nat → Nat → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 991482710765284539763129073471345016576356070621185200) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 991482710765284539763129073471345016576356070621185200) ec60404_2604_1_1559) :=
  fun (a0 : Real) (z m : Nat) ↦ @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 991482710765284539763129073471345016576356070621185200) ec60404_2604_1_1559 (ec60404_2604_1_4158 z m) (ec60404_2604_1_4780 a0 z m)

@[reducible] noncomputable def ec60404_2604_1_4792 :
    Real → Nat → Nat → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 1039644974923418770719105112179635446033755314672648165785600) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 1039644974923418770719105112179635446033755314672648165785600) ec60404_2604_1_1636) :=
  fun (a0 : Real) (z m : Nat) ↦ @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 1039644974923418770719105112179635446033755314672648165785600) ec60404_2604_1_1636 (ec60404_2604_1_4030 a0 z) (ec60404_2604_1_4788 a0 z m)

@[reducible] noncomputable def ec60404_2604_1_4793 :
    Real → Nat → Nat → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 991482710765284539763129073471345016576356070621185200) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 991482710765284539763129073471345016576356070621185200) ec60404_2604_1_1614) :=
  fun (a0 : Real) (z m : Nat) ↦ @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 991482710765284539763129073471345016576356070621185200) ec60404_2604_1_1614 (ec60404_2604_1_4030 a0 z) (ec60404_2604_1_4789 a0 z m)

@[reducible] noncomputable def ec60404_2604_1_4795 :
    Real → Nat → Nat → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env :=
  fun (a0 : Real) (z m : Nat) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 1039644974923418770719105112179635446033755314672648165785600) ec60404_2604_1_1679 (ec60404_2604_1_4792 a0 z m)

@[reducible] noncomputable def ec60404_2604_1_4814 :
    Real → Nat → Nat → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env :=
  fun (a0 : Real) (z m : Nat) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 991482710765284539763129073471345016576356070621185200) ec60404_2604_1_1652 (ec60404_2604_1_4793 a0 z m)

@[reducible] noncomputable def ec60404_2604_1_4819 :
    Nat → Nat → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 4309552204638424027433904861876360159592765092961168936072485478000) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 4309552204638424027433904861876360159592765092961168936072485478000) ec60404_2604_1_1556) :=
  fun (z m : Nat) ↦ @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 4309552204638424027433904861876360159592765092961168936072485478000) ec60404_2604_1_1556 (ec60404_2604_1_4247 z m) (ec60404_2604_1_4786 z m)

@[reducible] noncomputable def ec60404_2604_1_4835 :
    Nat → Nat → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 4309552204638424027433904861876360159592765092961168936072485478000) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 4309552204638424027433904861876360159592765092961168936072485478000) ec60404_2604_1_1616) :=
  fun (z m : Nat) ↦ @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 4309552204638424027433904861876360159592765092961168936072485478000) ec60404_2604_1_1616 (ec60404_2604_1_4195 z m) (ec60404_2604_1_4819 z m)

@[reducible] noncomputable def ec60404_2604_1_4838 :
    Nat → Nat → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 4309552204638424027433904861876360159592765092961168936072485478000) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 4309552204638424027433904861876360159592765092961168936072485478000) ec60404_2604_1_1648) :=
  fun (z m : Nat) ↦ @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 4309552204638424027433904861876360159592765092961168936072485478000) ec60404_2604_1_1648 (ec60404_2604_1_3403 z) (ec60404_2604_1_4835 z m)

@[reducible] noncomputable def ec60404_2604_1_4839 :
    Real → Nat → Nat → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 170335432691452969216682038287435391536998760466866185969493624800) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 170335432691452969216682038287435391536998760466866185969493624800) ec60404_2604_1_1511) :=
  fun (a0 : Real) (z m : Nat) ↦ @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 170335432691452969216682038287435391536998760466866185969493624800) ec60404_2604_1_1511 (ec60404_2604_1_4382 a0 z m) (ec60404_2604_1_4787 a0 z m)

@[reducible] noncomputable def ec60404_2604_1_4841 :
    Nat → Nat → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 4309552204638424027433904861876360159592765092961168936072485478000) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 4309552204638424027433904861876360159592765092961168936072485478000) ec60404_2604_1_1672) :=
  fun (z m : Nat) ↦ @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 4309552204638424027433904861876360159592765092961168936072485478000) ec60404_2604_1_1672 (ec60404_2604_1_4152 z m) (ec60404_2604_1_4838 z m)

@[reducible] noncomputable def ec60404_2604_1_4842 :
    Real → Nat → Nat → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 170335432691452969216682038287435391536998760466866185969493624800) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 170335432691452969216682038287435391536998760466866185969493624800) ec60404_2604_1_1572) :=
  fun (a0 : Real) (z m : Nat) ↦ @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 170335432691452969216682038287435391536998760466866185969493624800) ec60404_2604_1_1572 (ec60404_2604_1_4073 a0 z) (ec60404_2604_1_4839 a0 z m)

@[reducible] noncomputable def ec60404_2604_1_4843 :
    Real → Nat → Nat → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 170335432691452969216682038287435391536998760466866185969493624800) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 170335432691452969216682038287435391536998760466866185969493624800) ec60404_2604_1_1605) :=
  fun (a0 : Real) (z m : Nat) ↦ @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 170335432691452969216682038287435391536998760466866185969493624800) ec60404_2604_1_1605 (ec60404_2604_1_4028 a0 z) (ec60404_2604_1_4842 a0 z m)

@[reducible] noncomputable def ec60404_2604_1_4844 :
    Nat → Nat → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 4309552204638424027433904861876360159592765092961168936072485478000) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 4309552204638424027433904861876360159592765092961168936072485478000) ec60404_2604_1_1700) :=
  fun (z m : Nat) ↦ @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 4309552204638424027433904861876360159592765092961168936072485478000) ec60404_2604_1_1700 (ec60404_2604_1_4182 m) (ec60404_2604_1_4841 z m)

@[reducible] noncomputable def ec60404_2604_1_4846 :
    Nat → Nat → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 4309552204638424027433904861876360159592765092961168936072485478000) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 4309552204638424027433904861876360159592765092961168936072485478000) ec60404_2604_1_1752) :=
  fun (z m : Nat) ↦ @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 4309552204638424027433904861876360159592765092961168936072485478000) ec60404_2604_1_1752 (ec60404_2604_1_3411 z) (ec60404_2604_1_4844 z m)

@[reducible] noncomputable def ec60404_2604_1_4849 :
    Nat → Nat → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 4309552204638424027433904861876360159592765092961168936072485478000) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 4309552204638424027433904861876360159592765092961168936072485478000) ec60404_2604_1_1775) :=
  fun (z m : Nat) ↦ @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 4309552204638424027433904861876360159592765092961168936072485478000) ec60404_2604_1_1775 (ec60404_2604_1_4080 m) (ec60404_2604_1_4846 z m)

@[reducible] noncomputable def ec60404_2604_1_4851 :
    Nat → Nat → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 4309552204638424027433904861876360159592765092961168936072485478000) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 4309552204638424027433904861876360159592765092961168936072485478000) ec60404_2604_1_1802) :=
  fun (z m : Nat) ↦ @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 4309552204638424027433904861876360159592765092961168936072485478000) ec60404_2604_1_1802 (ec60404_2604_1_4090 m) (ec60404_2604_1_4849 z m)

@[reducible] noncomputable def ec60404_2604_1_4854 :
    Nat → Nat → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 4309552204638424027433904861876360159592765092961168936072485478000) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 4309552204638424027433904861876360159592765092961168936072485478000) ec60404_2604_1_1855) :=
  fun (z m : Nat) ↦ @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 4309552204638424027433904861876360159592765092961168936072485478000) ec60404_2604_1_1855 (ec60404_2604_1_4125 m) (ec60404_2604_1_4851 z m)

@[reducible] noncomputable def ec60404_2604_1_4855 :
    Real → Nat → Nat → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 170335432691452969216682038287435391536998760466866185969493624800) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 170335432691452969216682038287435391536998760466866185969493624800) ec60404_2604_1_1650) :=
  fun (a0 : Real) (z m : Nat) ↦ @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 170335432691452969216682038287435391536998760466866185969493624800) ec60404_2604_1_1650 (ec60404_2604_1_4374 a0 z m) (ec60404_2604_1_4843 a0 z m)

@[reducible] noncomputable def ec60404_2604_1_4856 :
    Nat → Nat → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 4309552204638424027433904861876360159592765092961168936072485478000) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 4309552204638424027433904861876360159592765092961168936072485478000) ec60404_2604_1_1867) :=
  fun (z m : Nat) ↦ @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 4309552204638424027433904861876360159592765092961168936072485478000) ec60404_2604_1_1867 (ec60404_2604_1_3404 z) (ec60404_2604_1_4854 z m)

@[reducible] noncomputable def ec60404_2604_1_4859 :
    Real → Nat → Nat → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 170335432691452969216682038287435391536998760466866185969493624800) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 170335432691452969216682038287435391536998760466866185969493624800) ec60404_2604_1_1659) :=
  fun (a0 : Real) (z m : Nat) ↦ @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 170335432691452969216682038287435391536998760466866185969493624800) ec60404_2604_1_1659 (ec60404_2604_1_4189 z m) (ec60404_2604_1_4855 a0 z m)

@[reducible] noncomputable def ec60404_2604_1_4869 :
    Nat → Nat → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 4309552204638424027433904861876360159592765092961168936072485478000) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 4309552204638424027433904861876360159592765092961168936072485478000) ec60404_2604_1_1884) :=
  fun (z m : Nat) ↦ @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 4309552204638424027433904861876360159592765092961168936072485478000) ec60404_2604_1_1884 (ec60404_2604_1_4179 z m) (ec60404_2604_1_4856 z m)

@[reducible] noncomputable def ec60404_2604_1_4872 :
    Real → Nat → Nat → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 170335432691452969216682038287435391536998760466866185969493624800) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 170335432691452969216682038287435391536998760466866185969493624800) ec60404_2604_1_1685) :=
  fun (a0 : Real) (z m : Nat) ↦ @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 170335432691452969216682038287435391536998760466866185969493624800) ec60404_2604_1_1685 (ec60404_2604_1_4063 a0 z) (ec60404_2604_1_4859 a0 z m)

@[reducible] noncomputable def ec60404_2604_1_4876 :
    Nat → Nat → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env :=
  fun (z m : Nat) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 4309552204638424027433904861876360159592765092961168936072485478000) ec60404_2604_1_1901 (ec60404_2604_1_4869 z m)

@[reducible] noncomputable def ec60404_2604_1_4894 :
    Real → Nat → Nat → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 170335432691452969216682038287435391536998760466866185969493624800) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 170335432691452969216682038287435391536998760466866185969493624800) ec60404_2604_1_1758) :=
  fun (a0 : Real) (z m : Nat) ↦ @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 170335432691452969216682038287435391536998760466866185969493624800) ec60404_2604_1_1758 (ec60404_2604_1_4074 a0 z) (ec60404_2604_1_4872 a0 z m)

@[reducible] noncomputable def ec60404_2604_1_4899 :
    Real → Nat → Nat → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 170335432691452969216682038287435391536998760466866185969493624800) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 170335432691452969216682038287435391536998760466866185969493624800) ec60404_2604_1_1792) :=
  fun (a0 : Real) (z m : Nat) ↦ @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 170335432691452969216682038287435391536998760466866185969493624800) ec60404_2604_1_1792 (ec60404_2604_1_4363 a0 z m) (ec60404_2604_1_4894 a0 z m)

@[reducible] noncomputable def ec60404_2604_1_4901 :
    Real → Nat → Nat → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 170335432691452969216682038287435391536998760466866185969493624800) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 170335432691452969216682038287435391536998760466866185969493624800) ec60404_2604_1_1818) :=
  fun (a0 : Real) (z m : Nat) ↦ @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 170335432691452969216682038287435391536998760466866185969493624800) ec60404_2604_1_1818 ec60404_2604_1_109 (ec60404_2604_1_4899 a0 z m)

@[reducible] noncomputable def ec60404_2604_1_4903 :
    Real → Nat → Nat → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 170335432691452969216682038287435391536998760466866185969493624800) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 170335432691452969216682038287435391536998760466866185969493624800) ec60404_2604_1_1854) :=
  fun (a0 : Real) (z m : Nat) ↦ @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 170335432691452969216682038287435391536998760466866185969493624800) ec60404_2604_1_1854 (ec60404_2604_1_4160 z m) (ec60404_2604_1_4901 a0 z m)

@[reducible] noncomputable def ec60404_2604_1_4905 :
    Real → Nat → Nat → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 170335432691452969216682038287435391536998760466866185969493624800) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 170335432691452969216682038287435391536998760466866185969493624800) ec60404_2604_1_1865) :=
  fun (a0 : Real) (z m : Nat) ↦ @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 170335432691452969216682038287435391536998760466866185969493624800) ec60404_2604_1_1865 (ec60404_2604_1_8 a0) (ec60404_2604_1_4903 a0 z m)

@[reducible] noncomputable def ec60404_2604_1_4909 :
    Real → Nat → Nat → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 170335432691452969216682038287435391536998760466866185969493624800) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 170335432691452969216682038287435391536998760466866185969493624800) ec60404_2604_1_1889) :=
  fun (a0 : Real) (z m : Nat) ↦ @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 170335432691452969216682038287435391536998760466866185969493624800) ec60404_2604_1_1889 (ec60404_2604_1_4207 a0 z m) (ec60404_2604_1_4905 a0 z m)

@[reducible] noncomputable def ec60404_2604_1_4924 :
    Real → Nat → Nat → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 170335432691452969216682038287435391536998760466866185969493624800) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 170335432691452969216682038287435391536998760466866185969493624800) ec60404_2604_1_1897) :=
  fun (a0 : Real) (z m : Nat) ↦ @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 170335432691452969216682038287435391536998760466866185969493624800) ec60404_2604_1_1897 (ec60404_2604_1_4347 z m) (ec60404_2604_1_4909 a0 z m)

@[reducible] noncomputable def ec60404_2604_1_4927 :
    Real → Nat → Nat → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 170335432691452969216682038287435391536998760466866185969493624800) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 170335432691452969216682038287435391536998760466866185969493624800) ec60404_2604_1_1923) :=
  fun (a0 : Real) (z m : Nat) ↦ @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 170335432691452969216682038287435391536998760466866185969493624800) ec60404_2604_1_1923 (ec60404_2604_1_4206 a0 z m) (ec60404_2604_1_4924 a0 z m)

@[reducible] noncomputable def ec60404_2604_1_4930 :
    Real → Nat → Nat → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 170335432691452969216682038287435391536998760466866185969493624800) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 170335432691452969216682038287435391536998760466866185969493624800) ec60404_2604_1_1950) :=
  fun (a0 : Real) (z m : Nat) ↦ @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 170335432691452969216682038287435391536998760466866185969493624800) ec60404_2604_1_1950 (ec60404_2604_1_4168 z m) (ec60404_2604_1_4927 a0 z m)

@[reducible] noncomputable def ec60404_2604_1_4931 :
    Real → Nat → Nat → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 170335432691452969216682038287435391536998760466866185969493624800) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 170335432691452969216682038287435391536998760466866185969493624800) ec60404_2604_1_1973) :=
  fun (a0 : Real) (z m : Nat) ↦ @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 170335432691452969216682038287435391536998760466866185969493624800) ec60404_2604_1_1973 (ec60404_2604_1_4123 z m) (ec60404_2604_1_4930 a0 z m)

@[reducible] noncomputable def ec60404_2604_1_4936 :
    Real → Nat → Nat → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 170335432691452969216682038287435391536998760466866185969493624800) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 170335432691452969216682038287435391536998760466866185969493624800) ec60404_2604_1_2013) :=
  fun (a0 : Real) (z m : Nat) ↦ @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 170335432691452969216682038287435391536998760466866185969493624800) ec60404_2604_1_2013 (ec60404_2604_1_4188 z m) (ec60404_2604_1_4931 a0 z m)

@[reducible] noncomputable def ec60404_2604_1_4939 :
    Real → Nat → Nat → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 170335432691452969216682038287435391536998760466866185969493624800) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 170335432691452969216682038287435391536998760466866185969493624800) ec60404_2604_1_2034) :=
  fun (a0 : Real) (z m : Nat) ↦ @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 170335432691452969216682038287435391536998760466866185969493624800) ec60404_2604_1_2034 (ec60404_2604_1_4053 a0 z) (ec60404_2604_1_4936 a0 z m)

@[reducible] noncomputable def ec60404_2604_1_4943 :
    Real → Nat → Nat → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 170335432691452969216682038287435391536998760466866185969493624800) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 170335432691452969216682038287435391536998760466866185969493624800) ec60404_2604_1_2049) :=
  fun (a0 : Real) (z m : Nat) ↦ @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 170335432691452969216682038287435391536998760466866185969493624800) ec60404_2604_1_2049 (ec60404_2604_1_4302 z m) (ec60404_2604_1_4939 a0 z m)

@[reducible] noncomputable def ec60404_2604_1_4946 :
    Real → Nat → Nat → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 170335432691452969216682038287435391536998760466866185969493624800) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 170335432691452969216682038287435391536998760466866185969493624800) ec60404_2604_1_2073) :=
  fun (a0 : Real) (z m : Nat) ↦ @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 170335432691452969216682038287435391536998760466866185969493624800) ec60404_2604_1_2073 (ec60404_2604_1_4253 a0 z m) (ec60404_2604_1_4943 a0 z m)

@[reducible] noncomputable def ec60404_2604_1_4949 :
    Real → Nat → Nat → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 170335432691452969216682038287435391536998760466866185969493624800) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 170335432691452969216682038287435391536998760466866185969493624800) ec60404_2604_1_2088) :=
  fun (a0 : Real) (z m : Nat) ↦ @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 170335432691452969216682038287435391536998760466866185969493624800) ec60404_2604_1_2088 (ec60404_2604_1_4158 z m) (ec60404_2604_1_4946 a0 z m)

@[reducible] noncomputable def ec60404_2604_1_4950 :
    Real → Nat → Nat → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 170335432691452969216682038287435391536998760466866185969493624800) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 170335432691452969216682038287435391536998760466866185969493624800) ec60404_2604_1_2105) :=
  fun (a0 : Real) (z m : Nat) ↦ @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 170335432691452969216682038287435391536998760466866185969493624800) ec60404_2604_1_2105 (ec60404_2604_1_4057 a0 z) (ec60404_2604_1_4949 a0 z m)

@[reducible] noncomputable def ec60404_2604_1_4974 :
    Real → Nat → Nat → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 170335432691452969216682038287435391536998760466866185969493624800) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 170335432691452969216682038287435391536998760466866185969493624800) ec60404_2604_1_2128) :=
  fun (a0 : Real) (z m : Nat) ↦ @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 170335432691452969216682038287435391536998760466866185969493624800) ec60404_2604_1_2128 (ec60404_2604_1_4118 z m) (ec60404_2604_1_4950 a0 z m)

@[reducible] noncomputable def ec60404_2604_1_4975 :
    Real → Nat → Nat → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 170335432691452969216682038287435391536998760466866185969493624800) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 170335432691452969216682038287435391536998760466866185969493624800) ec60404_2604_1_2141) :=
  fun (a0 : Real) (z m : Nat) ↦ @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 170335432691452969216682038287435391536998760466866185969493624800) ec60404_2604_1_2141 (ec60404_2604_1_4030 a0 z) (ec60404_2604_1_4974 a0 z m)

@[reducible] noncomputable def ec60404_2604_1_4976 :
    Real → Nat → Nat → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 170335432691452969216682038287435391536998760466866185969493624800) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 170335432691452969216682038287435391536998760466866185969493624800) ec60404_2604_1_2149) :=
  fun (a0 : Real) (z m : Nat) ↦ @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 170335432691452969216682038287435391536998760466866185969493624800) ec60404_2604_1_2149 (ec60404_2604_1_4269 z m) (ec60404_2604_1_4975 a0 z m)

@[reducible] noncomputable def ec60404_2604_1_4978 :
    Real → Nat → Nat → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env :=
  fun (a0 : Real) (z m : Nat) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 170335432691452969216682038287435391536998760466866185969493624800) ec60404_2604_1_2174 (ec60404_2604_1_4976 a0 z m)

@[reducible] noncomputable def ec60404_2604_1_6573 :
    Real → Nat → Nat → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env :=
  fun (a0 : Real) (z m : Nat) ↦ ec60404_2604_1_4535 a0 z m

@[reducible] noncomputable def ec60404_2604_1_6576 :
    Real → Nat → Nat → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 12) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 12) (nat_lit 1)) :=
  fun (a0 : Real) (z m : Nat) ↦ ec60404_2604_1_4388 a0 z m

@[reducible] noncomputable def ec60404_2604_1_6588 :
    Nat → Nat → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 4) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 4) (nat_lit 1)) :=
  fun (z m : Nat) ↦ ec60404_2604_1_4289 z m

@[reducible] noncomputable def ec60404_2604_1_6589 :
    Nat → Nat → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env :=
  fun (z m : Nat) ↦ ec60404_2604_1_4294 z m

@[reducible] noncomputable def ec60404_2604_1_6593 :
    Real → Nat → Nat → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env :=
  fun (a0 : Real) (z m : Nat) ↦ ec60404_2604_1_4533 a0 z m

@[reducible] noncomputable def ec60404_2604_1_6594 :
    Real → Nat → Nat → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 12) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 12) (nat_lit 1)) :=
  fun (a0 : Real) (z m : Nat) ↦ ec60404_2604_1_4380 a0 z m

@[reducible] noncomputable def ec60404_2604_1_6718 :
    Nat → Nat → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 10396762048685810903036733600) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 10396762048685810903036733600) ec60404_2604_1_740) :=
  fun (z m : Nat) ↦ ec60404_2604_1_4400 z m

@[reducible] noncomputable def ec60404_2604_1_6720 :
    Nat → Nat → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 10396762048685810903036733600) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 10396762048685810903036733600) ec60404_2604_1_948) :=
  fun (z m : Nat) ↦ ec60404_2604_1_4477 z m

@[reducible] noncomputable def ec60404_2604_1_6722 :
    Nat → Nat → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 10396762048685810903036733600) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 10396762048685810903036733600) ec60404_2604_1_819) :=
  fun (z m : Nat) ↦ ec60404_2604_1_4411 z m

@[reducible] noncomputable def ec60404_2604_1_6726 :
    Nat → Nat → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 1039644974923419001563497542275801200086385295552855775641600) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 1039644974923419001563497542275801200086385295552855775641600) ec60404_2604_1_1229) :=
  fun (z m : Nat) ↦ ec60404_2604_1_4596 z m

@[reducible] noncomputable def ec60404_2604_1_6728 :
    Nat → Nat → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 10396762048685810903036733600) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 10396762048685810903036733600) ec60404_2604_1_874) :=
  fun (z m : Nat) ↦ ec60404_2604_1_4434 z m

@[reducible] noncomputable def ec60404_2604_1_6736 :
    Nat → Nat → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 10396762048685810903036733600) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 10396762048685810903036733600) ec60404_2604_1_607) :=
  fun (z m : Nat) ↦ ec60404_2604_1_4383 z m

@[reducible] noncomputable def ec60404_2604_1_6745 :
    Nat → Nat → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env :=
  fun (z m : Nat) ↦ ec60404_2604_1_4512 z m

@[reducible] noncomputable def ec60404_3596_1_18 :
    Real → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 32) (nat_lit 1) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 32) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 32) (nat_lit 1)) :=
  @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 32) (nat_lit 1)

@[reducible] noncomputable def ec60404_3596_1_45 :
    Real → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 131220643022555940499644219396) (nat_lit 1) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 131220643022555940499644219396) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 131220643022555940499644219396) (nat_lit 1)) :=
  @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 131220643022555940499644219396) (nat_lit 1)

@[reducible] noncomputable def ec60404_3596_1_76 :
    Real → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 12) (nat_lit 1) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 12) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 12) (nat_lit 1)) :=
  @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 12) (nat_lit 1)

@[reducible] noncomputable def ec60404_3596_1_91 :
    Real → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 6251153939456554322558978039927922381177049864144734931246546387376537600) (nat_lit 1) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 6251153939456554322558978039927922381177049864144734931246546387376537600) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 6251153939456554322558978039927922381177049864144734931246546387376537600) (nat_lit 1)) :=
  @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 6251153939456554322558978039927922381177049864144734931246546387376537600) (nat_lit 1)

@[reducible] noncomputable def ec60404_3596_1_94 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 241785163922925834954343800) (nat_lit 1)

end OAI.NumberTheory.Transcendence.Exponential.ME
end

section
-- module Solutions.OAIQ847CP.Transcendence_MixedTate_LoopD_Scales
attribute [-instance] _root_.AlgebraicGeometry.Scheme.IdealSheafData.instIsReducedSubschemeVanishingIdeal_solutions _root_.OAI.NumberTheory.Transcendence.Arith.Dioph.instIsAlgebraicAlgClosureRat
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

/-!
# Scalar bookkeeping for LoopD

Uses the shared `scl` tactic to verify the rather generous scale choices.
-/

namespace OAI.NumberTheory.Transcendence.LoopD

open Mobile PolyAction Filter

namespace Engine

@[reducible] noncomputable def ec53842_1252_1_7604 :
    Nat :=
  ec53842_1252_1_109 ec53842_1252_1_7481

end Engine

end OAI.NumberTheory.Transcendence.LoopD
end


