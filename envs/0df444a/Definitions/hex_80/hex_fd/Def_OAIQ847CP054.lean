-- Prove2me | Definitions.hex_80.hex_fd.Def_OAIQ847CP054
-- name    : OAIQ847CP054
-- status  : Definition
-- author  : @dbenbenn
-- created : 2026-12-18T00:32:47.661976+00:00
-- url     : https://prove2.me/theorems/80fd8653-3347-5f8f-a3cc-7f91b55c78ff
-- title:
--   Definitions bundle OAIQ847CP054 of the split of OpenAI, Curve-period approximation and subspace results (openai/math family 382, Lean-only)
-- statement:
--   A definitions bundle of the split of OpenAI's proof of `OAI.NumberTheory.Transcendence.CurvePeriods.irrationality_exponent`, `OAI.NumberTheory.Transcendence.CurvePeriods.polynomial_approximation`, `OAI.NumberTheory.Transcendence.CurvePeriods.simultaneous_approximation`, `OAI.NumberTheory.Transcendence.CurvePeriods.projective_subspace`, `OAI.NumberTheory.Transcendence.CurvePeriods.integer_subspace`, `OAI.NumberTheory.Transcendence.CurvePeriods.PiApproximation.polynomial_approximation` and `OAI.NumberTheory.Transcendence.CurvePeriods.PiApproximation.simultaneous_approximation`, carved from OpenAI's openai/math development (OpenAI, *Curve-period approximation and subspace results (openai/math family 382, Lean-only)*, OpenAI Math Release, December 12, 2026, result family 382, [github.com/openai/math](https://github.com/openai/math) at commit 0a7d702, Apache License 2.0) and ported to Lean 4.33.1 and Mathlib 0df444a. The declarations and their proofs are OpenAI's.
--
--   **Contents.** It holds 558 declarations of OpenAI's Lean: 552 definitions, 1 inductive type or structure and 5 theorems. The definitions and types are `OAI.NumberTheory.Transcendence.CurvePeriods.Bridge.Enough`, `OAI.NumberTheory.Transcendence.CurvePeriods.Bridge.Script.ec20782_7070_1_536`, `OAI.NumberTheory.Transcendence.CurvePeriods.Bridge.Script.ec20782_7070_1_537`, `OAI.NumberTheory.Transcendence.CurvePeriods.Bridge.Script.ec20782_7070_1_538`, `OAI.NumberTheory.Transcendence.CurvePeriods.Bridge.Script.ec20782_7070_1_539`, `OAI.NumberTheory.Transcendence.CurvePeriods.Bridge.Script.ec20782_7070_1_540`, `OAI.NumberTheory.Transcendence.CurvePeriods.Bridge.Script.ec20782_7070_1_541`, `OAI.NumberTheory.Transcendence.CurvePeriods.Bridge.Script.ec20782_7070_1_542`, `OAI.NumberTheory.Transcendence.CurvePeriods.Bridge.Script.ec20782_7070_1_543`, `OAI.NumberTheory.Transcendence.CurvePeriods.Bridge.Script.ec20782_7070_1_544`, `OAI.NumberTheory.Transcendence.CurvePeriods.Bridge.Script.ec20782_7070_1_545`, `OAI.NumberTheory.Transcendence.CurvePeriods.Bridge.Script.ec20782_7070_1_546`, `OAI.NumberTheory.Transcendence.CurvePeriods.Bridge.Script.ec20782_7070_1_547`, `OAI.NumberTheory.Transcendence.CurvePeriods.Bridge.Script.ec20782_7070_1_548`, `OAI.NumberTheory.Transcendence.CurvePeriods.Bridge.Script.ec20782_7070_1_549`, `OAI.NumberTheory.Transcendence.CurvePeriods.Bridge.Script.ec20782_7070_1_550`, `OAI.NumberTheory.Transcendence.CurvePeriods.Bridge.Script.ec20782_7070_1_551`, `OAI.NumberTheory.Transcendence.CurvePeriods.Bridge.Script.ec20782_7070_1_552`, `OAI.NumberTheory.Transcendence.CurvePeriods.Bridge.Script.ec20782_7070_1_553`, `OAI.NumberTheory.Transcendence.CurvePeriods.Bridge.Script.ec20782_7070_1_557`, `OAI.NumberTheory.Transcendence.CurvePeriods.Bridge.Script.ec20782_7070_1_558`, `OAI.NumberTheory.Transcendence.CurvePeriods.Bridge.Script.ec20782_7070_1_559`, `OAI.NumberTheory.Transcendence.CurvePeriods.Bridge.Script.ec20782_7070_1_560`, `OAI.NumberTheory.Transcendence.CurvePeriods.Bridge.Script.ec20782_7070_1_561`, `OAI.NumberTheory.Transcendence.CurvePeriods.Bridge.Script.ec20782_7070_1_562`, `OAI.NumberTheory.Transcendence.CurvePeriods.Bridge.Script.ec20782_7070_1_563`, `OAI.NumberTheory.Transcendence.CurvePeriods.Bridge.Script.ec20782_7070_1_564`, `OAI.NumberTheory.Transcendence.CurvePeriods.Bridge.Script.ec20782_7070_1_565`, `OAI.NumberTheory.Transcendence.CurvePeriods.Bridge.Script.ec20782_7070_1_566`, `OAI.NumberTheory.Transcendence.CurvePeriods.Bridge.Script.ec20782_7070_1_568`, `OAI.NumberTheory.Transcendence.CurvePeriods.Bridge.Script.ec20782_7070_1_569`, `OAI.NumberTheory.Transcendence.CurvePeriods.Bridge.Script.ec20782_7070_1_570`, `OAI.NumberTheory.Transcendence.CurvePeriods.Bridge.Script.ec20782_7070_1_571`, `OAI.NumberTheory.Transcendence.CurvePeriods.Bridge.Script.ec20782_7070_1_572`, `OAI.NumberTheory.Transcendence.CurvePeriods.Bridge.Script.ec20782_7070_1_574`, `OAI.NumberTheory.Transcendence.CurvePeriods.Bridge.Script.ec20782_7070_1_576`, `OAI.NumberTheory.Transcendence.CurvePeriods.Bridge.Script.ec20782_7070_1_577`, `OAI.NumberTheory.Transcendence.CurvePeriods.Bridge.Script.ec20782_7070_1_578`, `OAI.NumberTheory.Transcendence.CurvePeriods.Bridge.Script.ec20782_7070_1_579`, `OAI.NumberTheory.Transcendence.CurvePeriods.Bridge.Script.ec20782_7070_1_580` and 513 more.
--
--   **Sources.** They come from these modules of lean/OAI/NumberTheory, in whole or in part: [`Transcendence_CurvePeriods_Bridge_Allowance`](https://github.com/openai/math/blob/0a7d702ba75db81ba09de7600adeefcd637588c1/lean/OAI/NumberTheory/Transcendence/CurvePeriods/Bridge/Allowance.lean), [`Transcendence_CurvePeriods_Bridge_Assembly`](https://github.com/openai/math/blob/0a7d702ba75db81ba09de7600adeefcd637588c1/lean/OAI/NumberTheory/Transcendence/CurvePeriods/Bridge/Assembly.lean), [`Transcendence_CurvePeriods_Bridge_Recovery`](https://github.com/openai/math/blob/0a7d702ba75db81ba09de7600adeefcd637588c1/lean/OAI/NumberTheory/Transcendence/CurvePeriods/Bridge/Recovery.lean), [`Transcendence_Exponential_ME_Estimates`](https://github.com/openai/math/blob/0a7d702ba75db81ba09de7600adeefcd637588c1/lean/OAI/NumberTheory/Transcendence/Exponential/ME/Estimates.lean).
--
--   **Imports.** It imports the bundle `OAIQ847CP053` of this split.
--
--   **Imported by** (directly, in this split): the bundle `OAIQ847CP055`; the proofs of `OAI.NumberTheory.Transcendence.CurvePeriods.Bridge.Script.term_thin_q847` and `OAI.NumberTheory.Transcendence.CurvePeriods.GateKeyFromArm.assembled_q847`.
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
import Mathlib.Algebra.MvPolynomial.Polynomial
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
import Mathlib.Analysis.Normed.Ring.Finite
import Mathlib.Analysis.Normed.Unbundled.RingSeminorm
import Mathlib.Analysis.Real.Pi.Bounds
import Mathlib.Analysis.SpecialFunctions.Complex.Arg
import Mathlib.Analysis.SpecialFunctions.Complex.LogBounds
import Mathlib.Analysis.SpecialFunctions.ExpDeriv
import Mathlib.Analysis.SpecialFunctions.Log.Base
import Mathlib.Analysis.SpecialFunctions.Log.Basic
import Mathlib.Analysis.SpecialFunctions.Pow.Real
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Basic
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Inverse
import Mathlib.Analysis.SpecificLimits.Normed
import Mathlib.Analysis.VonNeumannAlgebra.Basic
import Mathlib.Combinatorics.SimpleGraph.Paths
import Mathlib.Combinatorics.Young.YoungDiagram
import Mathlib.Data.Finite.Prod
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
import Mathlib.Data.Set.Finite.Basic
import Mathlib.Data.Sym.Card
import Mathlib.FieldTheory.AlgebraicClosure
import Mathlib.FieldTheory.Galois.Infinite
import Mathlib.FieldTheory.Galois.Profinite
import Mathlib.Geometry.Manifold.IsManifold.Basic
import Mathlib.GroupTheory.FreeGroup.Basic
import Mathlib.LinearAlgebra.Basis.VectorSpace
import Mathlib.LinearAlgebra.Dual.Lemmas
import Mathlib.LinearAlgebra.Lagrange
import Mathlib.LinearAlgebra.Matrix.GeneralLinearGroup.Defs
import Mathlib.LinearAlgebra.Matrix.Kronecker
import Mathlib.LinearAlgebra.Matrix.Rank
import Mathlib.LinearAlgebra.Pi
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
import Mathlib.RingTheory.Nullstellensatz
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
import Mathlib.Topology.Algebra.MvPolynomial
import Mathlib.Topology.UniformSpace.Matrix
import Definitions.hex_83.hex_e6.Def_OAIQ847CP053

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

variable {D : Type} [Fintype D]

theorem ec20782_7070_1_361 :
    ∀ (L : Nat) (t : OAI.NumberTheory.Transcendence.CurvePeriods.Bridge.Tiles) (p : OAI.NumberTheory.Transcendence.CurvePeriods.Pace L) (Y : Type) (ec_h0 : Fintype Y) (D : Type) (ec_h3 : Fintype D) (x111 : OAI.NumberTheory.Transcendence.CurvePeriods.Bridge.Tiles.D t) (x112 : OAI.NumberTheory.Transcendence.CurvePeriods.Bridge.Tiles.P t) (x12 : OAI.NumberTheory.Transcendence.CurvePeriods.Bridge.Tiles.Rest t L) (x2111 : OAI.NumberTheory.Transcendence.CurvePeriods.Bridge.Tiles.D t) (x2112 : OAI.NumberTheory.Transcendence.CurvePeriods.Bridge.Tiles.P t) (x212 x2211 : D) (x22121 : OAI.NumberTheory.Transcendence.CurvePeriods.Bridge.Tiles.Rest t L) (x221221 : @OAI.NumberTheory.Transcendence.CurvePeriods.Bridge.K₁ L p Y) (x22122211 : OAI.NumberTheory.Transcendence.CurvePeriods.Bridge.Tiles.P t) (x22122212 : @OAI.NumberTheory.Transcendence.CurvePeriods.Bridge.Buffer L p) (x2212222 : OAI.NumberTheory.Transcendence.CurvePeriods.Bridge.Tiles.Tracks t L) (x2221 : @OAI.NumberTheory.Transcendence.CurvePeriods.Bridge.K₁ L p Y) (x222211 : OAI.NumberTheory.Transcendence.CurvePeriods.Bridge.Tiles.P t) (x222212 : @OAI.NumberTheory.Transcendence.CurvePeriods.Bridge.Buffer L p) (x22222 : OAI.NumberTheory.Transcendence.CurvePeriods.Bridge.Tiles.Tracks t L), And (ec20782_7070_1_6 t (ec20782_7070_1_41 L t (ec20782_7070_1_89 L t p Y D (ec20782_7070_1_112 L t p Y ec_h0 D ec_h3 (ec20782_7070_1_38 L t (ec20782_7070_1_34 t x111 x112) x12) (ec20782_7070_1_110 L t p Y ec_h0 D ec_h3 (ec20782_7070_1_18 t D (ec20782_7070_1_34 t x2111 x2112) x212) (ec20782_7070_1_109 L t p Y ec_h0 D ec_h3 (ec20782_7070_1_61 L t p Y D x2211 (ec20782_7070_1_51 L t p Y x22121 (ec20782_7070_1_52 L t p Y x221221 (ec20782_7070_1_49 L t p (ec20782_7070_1_42 L t p x22122211 x22122212) x2212222)))) (ec20782_7070_1_52 L t p Y x2221 (ec20782_7070_1_49 L t p (ec20782_7070_1_42 L t p x222211 x222212) x22222))))))) (ec20782_7070_1_19 t D (ec20782_7070_1_85 L t p Y D (ec20782_7070_1_90 L t p Y D (ec20782_7070_1_112 L t p Y ec_h0 D ec_h3 (ec20782_7070_1_38 L t (ec20782_7070_1_34 t x111 x112) x12) (ec20782_7070_1_110 L t p Y ec_h0 D ec_h3 (ec20782_7070_1_18 t D (ec20782_7070_1_34 t x2111 x2112) x212) (ec20782_7070_1_109 L t p Y ec_h0 D ec_h3 (ec20782_7070_1_61 L t p Y D x2211 (ec20782_7070_1_51 L t p Y x22121 (ec20782_7070_1_52 L t p Y x221221 (ec20782_7070_1_49 L t p (ec20782_7070_1_42 L t p x22122211 x22122212) x2212222)))) (ec20782_7070_1_52 L t p Y x2221 (ec20782_7070_1_49 L t p (ec20782_7070_1_42 L t p x222211 x222212) x22222))))))))) (And (ec20782_7070_1_16 L t (ec20782_7070_1_44 L t (ec20782_7070_1_89 L t p Y D (ec20782_7070_1_112 L t p Y ec_h0 D ec_h3 (ec20782_7070_1_38 L t (ec20782_7070_1_34 t x111 x112) x12) (ec20782_7070_1_110 L t p Y ec_h0 D ec_h3 (ec20782_7070_1_18 t D (ec20782_7070_1_34 t x2111 x2112) x212) (ec20782_7070_1_109 L t p Y ec_h0 D ec_h3 (ec20782_7070_1_61 L t p Y D x2211 (ec20782_7070_1_51 L t p Y x22121 (ec20782_7070_1_52 L t p Y x221221 (ec20782_7070_1_49 L t p (ec20782_7070_1_42 L t p x22122211 x22122212) x2212222)))) (ec20782_7070_1_52 L t p Y x2221 (ec20782_7070_1_49 L t p (ec20782_7070_1_42 L t p x222211 x222212) x22222))))))) (ec20782_7070_1_53 L t p Y (ec20782_7070_1_59 L t p Y D (ec20782_7070_1_70 L t p Y D (ec20782_7070_1_84 L t p Y D (ec20782_7070_1_90 L t p Y D (ec20782_7070_1_112 L t p Y ec_h0 D ec_h3 (ec20782_7070_1_38 L t (ec20782_7070_1_34 t x111 x112) x12) (ec20782_7070_1_110 L t p Y ec_h0 D ec_h3 (ec20782_7070_1_18 t D (ec20782_7070_1_34 t x2111 x2112) x212) (ec20782_7070_1_109 L t p Y ec_h0 D ec_h3 (ec20782_7070_1_61 L t p Y D x2211 (ec20782_7070_1_51 L t p Y x22121 (ec20782_7070_1_52 L t p Y x221221 (ec20782_7070_1_49 L t p (ec20782_7070_1_42 L t p x22122211 x22122212) x2212222)))) (ec20782_7070_1_52 L t p Y x2221 (ec20782_7070_1_49 L t p (ec20782_7070_1_42 L t p x222211 x222212) x22222))))))))))) (And (@Eq D (ec20782_7070_1_20 t D (ec20782_7070_1_85 L t p Y D (ec20782_7070_1_90 L t p Y D (ec20782_7070_1_112 L t p Y ec_h0 D ec_h3 (ec20782_7070_1_38 L t (ec20782_7070_1_34 t x111 x112) x12) (ec20782_7070_1_110 L t p Y ec_h0 D ec_h3 (ec20782_7070_1_18 t D (ec20782_7070_1_34 t x2111 x2112) x212) (ec20782_7070_1_109 L t p Y ec_h0 D ec_h3 (ec20782_7070_1_61 L t p Y D x2211 (ec20782_7070_1_51 L t p Y x22121 (ec20782_7070_1_52 L t p Y x221221 (ec20782_7070_1_49 L t p (ec20782_7070_1_42 L t p x22122211 x22122212) x2212222)))) (ec20782_7070_1_52 L t p Y x2221 (ec20782_7070_1_49 L t p (ec20782_7070_1_42 L t p x222211 x222212) x22222)))))))) (ec20782_7070_1_60 L t p Y D (ec20782_7070_1_70 L t p Y D (ec20782_7070_1_84 L t p Y D (ec20782_7070_1_90 L t p Y D (ec20782_7070_1_112 L t p Y ec_h0 D ec_h3 (ec20782_7070_1_38 L t (ec20782_7070_1_34 t x111 x112) x12) (ec20782_7070_1_110 L t p Y ec_h0 D ec_h3 (ec20782_7070_1_18 t D (ec20782_7070_1_34 t x2111 x2112) x212) (ec20782_7070_1_109 L t p Y ec_h0 D ec_h3 (ec20782_7070_1_61 L t p Y D x2211 (ec20782_7070_1_51 L t p Y x22121 (ec20782_7070_1_52 L t p Y x221221 (ec20782_7070_1_49 L t p (ec20782_7070_1_42 L t p x22122211 x22122212) x2212222)))) (ec20782_7070_1_52 L t p Y x2221 (ec20782_7070_1_49 L t p (ec20782_7070_1_42 L t p x222211 x222212) x22222)))))))))) (ec20782_7070_1_45 L t p Y (ec20782_7070_1_54 L t p Y (ec20782_7070_1_59 L t p Y D (ec20782_7070_1_70 L t p Y D (ec20782_7070_1_84 L t p Y D (ec20782_7070_1_90 L t p Y D (ec20782_7070_1_112 L t p Y ec_h0 D ec_h3 (ec20782_7070_1_38 L t (ec20782_7070_1_34 t x111 x112) x12) (ec20782_7070_1_110 L t p Y ec_h0 D ec_h3 (ec20782_7070_1_18 t D (ec20782_7070_1_34 t x2111 x2112) x212) (ec20782_7070_1_109 L t p Y ec_h0 D ec_h3 (ec20782_7070_1_61 L t p Y D x2211 (ec20782_7070_1_51 L t p Y x22121 (ec20782_7070_1_52 L t p Y x221221 (ec20782_7070_1_49 L t p (ec20782_7070_1_42 L t p x22122211 x22122212) x2212222)))) (ec20782_7070_1_52 L t p Y x2221 (ec20782_7070_1_49 L t p (ec20782_7070_1_42 L t p x222211 x222212) x22222)))))))))) (ec20782_7070_1_73 L t p Y D (ec20782_7070_1_84 L t p Y D (ec20782_7070_1_90 L t p Y D (ec20782_7070_1_112 L t p Y ec_h0 D ec_h3 (ec20782_7070_1_38 L t (ec20782_7070_1_34 t x111 x112) x12) (ec20782_7070_1_110 L t p Y ec_h0 D ec_h3 (ec20782_7070_1_18 t D (ec20782_7070_1_34 t x2111 x2112) x212) (ec20782_7070_1_109 L t p Y ec_h0 D ec_h3 (ec20782_7070_1_61 L t p Y D x2211 (ec20782_7070_1_51 L t p Y x22121 (ec20782_7070_1_52 L t p Y x221221 (ec20782_7070_1_49 L t p (ec20782_7070_1_42 L t p x22122211 x22122212) x2212222)))) (ec20782_7070_1_52 L t p Y x2221 (ec20782_7070_1_49 L t p (ec20782_7070_1_42 L t p x222211 x222212) x22222))))))))))) → And (ec20782_7070_1_302 L t x12 x22121) (And (@Eq D x212 x2211) (ec20782_7070_1_325 L t p Y (ec20782_7070_1_356 L t p Y x221221 x22122211 x22122212 x2212222) (ec20782_7070_1_357 L t p Y x2221 x222211 x222212 x22222))) :=
  fun (L : Nat) (t : OAI.NumberTheory.Transcendence.CurvePeriods.Bridge.Tiles) (p : OAI.NumberTheory.Transcendence.CurvePeriods.Pace L) (Y : Type) (ec_h0 : Fintype Y) (D : Type) (ec_h3 : Fintype D) (x111 : OAI.NumberTheory.Transcendence.CurvePeriods.Bridge.Tiles.D t) (x112 : OAI.NumberTheory.Transcendence.CurvePeriods.Bridge.Tiles.P t) (x12 : OAI.NumberTheory.Transcendence.CurvePeriods.Bridge.Tiles.Rest t L) (x2111 : OAI.NumberTheory.Transcendence.CurvePeriods.Bridge.Tiles.D t) (x2112 : OAI.NumberTheory.Transcendence.CurvePeriods.Bridge.Tiles.P t) (x212 x2211 : D) (x22121 : OAI.NumberTheory.Transcendence.CurvePeriods.Bridge.Tiles.Rest t L) (x221221 : @OAI.NumberTheory.Transcendence.CurvePeriods.Bridge.K₁ L p Y) (x22122211 : OAI.NumberTheory.Transcendence.CurvePeriods.Bridge.Tiles.P t) (x22122212 : @OAI.NumberTheory.Transcendence.CurvePeriods.Bridge.Buffer L p) (x2212222 : OAI.NumberTheory.Transcendence.CurvePeriods.Bridge.Tiles.Tracks t L) (x2221 : @OAI.NumberTheory.Transcendence.CurvePeriods.Bridge.K₁ L p Y) (x222211 : OAI.NumberTheory.Transcendence.CurvePeriods.Bridge.Tiles.P t) (x222212 : @OAI.NumberTheory.Transcendence.CurvePeriods.Bridge.Buffer L p) (x22222 : OAI.NumberTheory.Transcendence.CurvePeriods.Bridge.Tiles.Tracks t L) (h : And (ec20782_7070_1_6 t (ec20782_7070_1_41 L t (ec20782_7070_1_89 L t p Y D (ec20782_7070_1_112 L t p Y ec_h0 D ec_h3 (ec20782_7070_1_38 L t (ec20782_7070_1_34 t x111 x112) x12) (ec20782_7070_1_110 L t p Y ec_h0 D ec_h3 (ec20782_7070_1_18 t D (ec20782_7070_1_34 t x2111 x2112) x212) (ec20782_7070_1_109 L t p Y ec_h0 D ec_h3 (ec20782_7070_1_61 L t p Y D x2211 (ec20782_7070_1_51 L t p Y x22121 (ec20782_7070_1_52 L t p Y x221221 (ec20782_7070_1_49 L t p (ec20782_7070_1_42 L t p x22122211 x22122212) x2212222)))) (ec20782_7070_1_52 L t p Y x2221 (ec20782_7070_1_49 L t p (ec20782_7070_1_42 L t p x222211 x222212) x22222))))))) (ec20782_7070_1_19 t D (ec20782_7070_1_85 L t p Y D (ec20782_7070_1_90 L t p Y D (ec20782_7070_1_112 L t p Y ec_h0 D ec_h3 (ec20782_7070_1_38 L t (ec20782_7070_1_34 t x111 x112) x12) (ec20782_7070_1_110 L t p Y ec_h0 D ec_h3 (ec20782_7070_1_18 t D (ec20782_7070_1_34 t x2111 x2112) x212) (ec20782_7070_1_109 L t p Y ec_h0 D ec_h3 (ec20782_7070_1_61 L t p Y D x2211 (ec20782_7070_1_51 L t p Y x22121 (ec20782_7070_1_52 L t p Y x221221 (ec20782_7070_1_49 L t p (ec20782_7070_1_42 L t p x22122211 x22122212) x2212222)))) (ec20782_7070_1_52 L t p Y x2221 (ec20782_7070_1_49 L t p (ec20782_7070_1_42 L t p x222211 x222212) x22222))))))))) (And (ec20782_7070_1_16 L t (ec20782_7070_1_44 L t (ec20782_7070_1_89 L t p Y D (ec20782_7070_1_112 L t p Y ec_h0 D ec_h3 (ec20782_7070_1_38 L t (ec20782_7070_1_34 t x111 x112) x12) (ec20782_7070_1_110 L t p Y ec_h0 D ec_h3 (ec20782_7070_1_18 t D (ec20782_7070_1_34 t x2111 x2112) x212) (ec20782_7070_1_109 L t p Y ec_h0 D ec_h3 (ec20782_7070_1_61 L t p Y D x2211 (ec20782_7070_1_51 L t p Y x22121 (ec20782_7070_1_52 L t p Y x221221 (ec20782_7070_1_49 L t p (ec20782_7070_1_42 L t p x22122211 x22122212) x2212222)))) (ec20782_7070_1_52 L t p Y x2221 (ec20782_7070_1_49 L t p (ec20782_7070_1_42 L t p x222211 x222212) x22222))))))) (ec20782_7070_1_53 L t p Y (ec20782_7070_1_59 L t p Y D (ec20782_7070_1_70 L t p Y D (ec20782_7070_1_84 L t p Y D (ec20782_7070_1_90 L t p Y D (ec20782_7070_1_112 L t p Y ec_h0 D ec_h3 (ec20782_7070_1_38 L t (ec20782_7070_1_34 t x111 x112) x12) (ec20782_7070_1_110 L t p Y ec_h0 D ec_h3 (ec20782_7070_1_18 t D (ec20782_7070_1_34 t x2111 x2112) x212) (ec20782_7070_1_109 L t p Y ec_h0 D ec_h3 (ec20782_7070_1_61 L t p Y D x2211 (ec20782_7070_1_51 L t p Y x22121 (ec20782_7070_1_52 L t p Y x221221 (ec20782_7070_1_49 L t p (ec20782_7070_1_42 L t p x22122211 x22122212) x2212222)))) (ec20782_7070_1_52 L t p Y x2221 (ec20782_7070_1_49 L t p (ec20782_7070_1_42 L t p x222211 x222212) x22222))))))))))) (And (@Eq D (ec20782_7070_1_20 t D (ec20782_7070_1_85 L t p Y D (ec20782_7070_1_90 L t p Y D (ec20782_7070_1_112 L t p Y ec_h0 D ec_h3 (ec20782_7070_1_38 L t (ec20782_7070_1_34 t x111 x112) x12) (ec20782_7070_1_110 L t p Y ec_h0 D ec_h3 (ec20782_7070_1_18 t D (ec20782_7070_1_34 t x2111 x2112) x212) (ec20782_7070_1_109 L t p Y ec_h0 D ec_h3 (ec20782_7070_1_61 L t p Y D x2211 (ec20782_7070_1_51 L t p Y x22121 (ec20782_7070_1_52 L t p Y x221221 (ec20782_7070_1_49 L t p (ec20782_7070_1_42 L t p x22122211 x22122212) x2212222)))) (ec20782_7070_1_52 L t p Y x2221 (ec20782_7070_1_49 L t p (ec20782_7070_1_42 L t p x222211 x222212) x22222)))))))) (ec20782_7070_1_60 L t p Y D (ec20782_7070_1_70 L t p Y D (ec20782_7070_1_84 L t p Y D (ec20782_7070_1_90 L t p Y D (ec20782_7070_1_112 L t p Y ec_h0 D ec_h3 (ec20782_7070_1_38 L t (ec20782_7070_1_34 t x111 x112) x12) (ec20782_7070_1_110 L t p Y ec_h0 D ec_h3 (ec20782_7070_1_18 t D (ec20782_7070_1_34 t x2111 x2112) x212) (ec20782_7070_1_109 L t p Y ec_h0 D ec_h3 (ec20782_7070_1_61 L t p Y D x2211 (ec20782_7070_1_51 L t p Y x22121 (ec20782_7070_1_52 L t p Y x221221 (ec20782_7070_1_49 L t p (ec20782_7070_1_42 L t p x22122211 x22122212) x2212222)))) (ec20782_7070_1_52 L t p Y x2221 (ec20782_7070_1_49 L t p (ec20782_7070_1_42 L t p x222211 x222212) x22222)))))))))) (ec20782_7070_1_45 L t p Y (ec20782_7070_1_54 L t p Y (ec20782_7070_1_59 L t p Y D (ec20782_7070_1_70 L t p Y D (ec20782_7070_1_84 L t p Y D (ec20782_7070_1_90 L t p Y D (ec20782_7070_1_112 L t p Y ec_h0 D ec_h3 (ec20782_7070_1_38 L t (ec20782_7070_1_34 t x111 x112) x12) (ec20782_7070_1_110 L t p Y ec_h0 D ec_h3 (ec20782_7070_1_18 t D (ec20782_7070_1_34 t x2111 x2112) x212) (ec20782_7070_1_109 L t p Y ec_h0 D ec_h3 (ec20782_7070_1_61 L t p Y D x2211 (ec20782_7070_1_51 L t p Y x22121 (ec20782_7070_1_52 L t p Y x221221 (ec20782_7070_1_49 L t p (ec20782_7070_1_42 L t p x22122211 x22122212) x2212222)))) (ec20782_7070_1_52 L t p Y x2221 (ec20782_7070_1_49 L t p (ec20782_7070_1_42 L t p x222211 x222212) x22222)))))))))) (ec20782_7070_1_73 L t p Y D (ec20782_7070_1_84 L t p Y D (ec20782_7070_1_90 L t p Y D (ec20782_7070_1_112 L t p Y ec_h0 D ec_h3 (ec20782_7070_1_38 L t (ec20782_7070_1_34 t x111 x112) x12) (ec20782_7070_1_110 L t p Y ec_h0 D ec_h3 (ec20782_7070_1_18 t D (ec20782_7070_1_34 t x2111 x2112) x212) (ec20782_7070_1_109 L t p Y ec_h0 D ec_h3 (ec20782_7070_1_61 L t p Y D x2211 (ec20782_7070_1_51 L t p Y x22121 (ec20782_7070_1_52 L t p Y x221221 (ec20782_7070_1_49 L t p (ec20782_7070_1_42 L t p x22122211 x22122212) x2212222)))) (ec20782_7070_1_52 L t p Y x2221 (ec20782_7070_1_49 L t p (ec20782_7070_1_42 L t p x222211 x222212) x22222)))))))))))) ↦ @And.right (ec20782_7070_1_6 t (ec20782_7070_1_312 t x111 x112) (ec20782_7070_1_315 t x2111 x2112)) (And (ec20782_7070_1_302 L t x12 x22121) (And (@Eq D x212 x2211) (ec20782_7070_1_325 L t p Y (ec20782_7070_1_356 L t p Y x221221 x22122211 x22122212 x2212222) (ec20782_7070_1_357 L t p Y x2221 x222211 x222212 x22222)))) h

theorem ec20782_7070_1_371 :
    ∀ (L : Nat) (t : OAI.NumberTheory.Transcendence.CurvePeriods.Bridge.Tiles) (p : OAI.NumberTheory.Transcendence.CurvePeriods.Pace L) (Y : Type) (ec_h0 : Fintype Y) (D : Type) (ec_h3 : Fintype D) (x111 : OAI.NumberTheory.Transcendence.CurvePeriods.Bridge.Tiles.D t) (x112 : OAI.NumberTheory.Transcendence.CurvePeriods.Bridge.Tiles.P t) (x12 : OAI.NumberTheory.Transcendence.CurvePeriods.Bridge.Tiles.Rest t L) (x2111 : OAI.NumberTheory.Transcendence.CurvePeriods.Bridge.Tiles.D t) (x2112 : OAI.NumberTheory.Transcendence.CurvePeriods.Bridge.Tiles.P t) (x212 x2211 : D) (x22121 : OAI.NumberTheory.Transcendence.CurvePeriods.Bridge.Tiles.Rest t L) (x221221 : @OAI.NumberTheory.Transcendence.CurvePeriods.Bridge.K₁ L p Y) (x22122211 : OAI.NumberTheory.Transcendence.CurvePeriods.Bridge.Tiles.P t) (x22122212 : @OAI.NumberTheory.Transcendence.CurvePeriods.Bridge.Buffer L p) (x2212222 : OAI.NumberTheory.Transcendence.CurvePeriods.Bridge.Tiles.Tracks t L) (x2221 : @OAI.NumberTheory.Transcendence.CurvePeriods.Bridge.K₁ L p Y) (x222211 : OAI.NumberTheory.Transcendence.CurvePeriods.Bridge.Tiles.P t) (x222212 : @OAI.NumberTheory.Transcendence.CurvePeriods.Bridge.Buffer L p) (x22222 : OAI.NumberTheory.Transcendence.CurvePeriods.Bridge.Tiles.Tracks t L), And (ec20782_7070_1_6 t (ec20782_7070_1_41 L t (ec20782_7070_1_89 L t p Y D (ec20782_7070_1_112 L t p Y ec_h0 D ec_h3 (ec20782_7070_1_38 L t (ec20782_7070_1_34 t x111 x112) x12) (ec20782_7070_1_110 L t p Y ec_h0 D ec_h3 (ec20782_7070_1_18 t D (ec20782_7070_1_34 t x2111 x2112) x212) (ec20782_7070_1_109 L t p Y ec_h0 D ec_h3 (ec20782_7070_1_61 L t p Y D x2211 (ec20782_7070_1_51 L t p Y x22121 (ec20782_7070_1_52 L t p Y x221221 (ec20782_7070_1_49 L t p (ec20782_7070_1_42 L t p x22122211 x22122212) x2212222)))) (ec20782_7070_1_52 L t p Y x2221 (ec20782_7070_1_49 L t p (ec20782_7070_1_42 L t p x222211 x222212) x22222))))))) (ec20782_7070_1_19 t D (ec20782_7070_1_85 L t p Y D (ec20782_7070_1_90 L t p Y D (ec20782_7070_1_112 L t p Y ec_h0 D ec_h3 (ec20782_7070_1_38 L t (ec20782_7070_1_34 t x111 x112) x12) (ec20782_7070_1_110 L t p Y ec_h0 D ec_h3 (ec20782_7070_1_18 t D (ec20782_7070_1_34 t x2111 x2112) x212) (ec20782_7070_1_109 L t p Y ec_h0 D ec_h3 (ec20782_7070_1_61 L t p Y D x2211 (ec20782_7070_1_51 L t p Y x22121 (ec20782_7070_1_52 L t p Y x221221 (ec20782_7070_1_49 L t p (ec20782_7070_1_42 L t p x22122211 x22122212) x2212222)))) (ec20782_7070_1_52 L t p Y x2221 (ec20782_7070_1_49 L t p (ec20782_7070_1_42 L t p x222211 x222212) x22222))))))))) (And (ec20782_7070_1_16 L t (ec20782_7070_1_44 L t (ec20782_7070_1_89 L t p Y D (ec20782_7070_1_112 L t p Y ec_h0 D ec_h3 (ec20782_7070_1_38 L t (ec20782_7070_1_34 t x111 x112) x12) (ec20782_7070_1_110 L t p Y ec_h0 D ec_h3 (ec20782_7070_1_18 t D (ec20782_7070_1_34 t x2111 x2112) x212) (ec20782_7070_1_109 L t p Y ec_h0 D ec_h3 (ec20782_7070_1_61 L t p Y D x2211 (ec20782_7070_1_51 L t p Y x22121 (ec20782_7070_1_52 L t p Y x221221 (ec20782_7070_1_49 L t p (ec20782_7070_1_42 L t p x22122211 x22122212) x2212222)))) (ec20782_7070_1_52 L t p Y x2221 (ec20782_7070_1_49 L t p (ec20782_7070_1_42 L t p x222211 x222212) x22222))))))) (ec20782_7070_1_53 L t p Y (ec20782_7070_1_59 L t p Y D (ec20782_7070_1_70 L t p Y D (ec20782_7070_1_84 L t p Y D (ec20782_7070_1_90 L t p Y D (ec20782_7070_1_112 L t p Y ec_h0 D ec_h3 (ec20782_7070_1_38 L t (ec20782_7070_1_34 t x111 x112) x12) (ec20782_7070_1_110 L t p Y ec_h0 D ec_h3 (ec20782_7070_1_18 t D (ec20782_7070_1_34 t x2111 x2112) x212) (ec20782_7070_1_109 L t p Y ec_h0 D ec_h3 (ec20782_7070_1_61 L t p Y D x2211 (ec20782_7070_1_51 L t p Y x22121 (ec20782_7070_1_52 L t p Y x221221 (ec20782_7070_1_49 L t p (ec20782_7070_1_42 L t p x22122211 x22122212) x2212222)))) (ec20782_7070_1_52 L t p Y x2221 (ec20782_7070_1_49 L t p (ec20782_7070_1_42 L t p x222211 x222212) x22222))))))))))) (And (@Eq D (ec20782_7070_1_20 t D (ec20782_7070_1_85 L t p Y D (ec20782_7070_1_90 L t p Y D (ec20782_7070_1_112 L t p Y ec_h0 D ec_h3 (ec20782_7070_1_38 L t (ec20782_7070_1_34 t x111 x112) x12) (ec20782_7070_1_110 L t p Y ec_h0 D ec_h3 (ec20782_7070_1_18 t D (ec20782_7070_1_34 t x2111 x2112) x212) (ec20782_7070_1_109 L t p Y ec_h0 D ec_h3 (ec20782_7070_1_61 L t p Y D x2211 (ec20782_7070_1_51 L t p Y x22121 (ec20782_7070_1_52 L t p Y x221221 (ec20782_7070_1_49 L t p (ec20782_7070_1_42 L t p x22122211 x22122212) x2212222)))) (ec20782_7070_1_52 L t p Y x2221 (ec20782_7070_1_49 L t p (ec20782_7070_1_42 L t p x222211 x222212) x22222)))))))) (ec20782_7070_1_60 L t p Y D (ec20782_7070_1_70 L t p Y D (ec20782_7070_1_84 L t p Y D (ec20782_7070_1_90 L t p Y D (ec20782_7070_1_112 L t p Y ec_h0 D ec_h3 (ec20782_7070_1_38 L t (ec20782_7070_1_34 t x111 x112) x12) (ec20782_7070_1_110 L t p Y ec_h0 D ec_h3 (ec20782_7070_1_18 t D (ec20782_7070_1_34 t x2111 x2112) x212) (ec20782_7070_1_109 L t p Y ec_h0 D ec_h3 (ec20782_7070_1_61 L t p Y D x2211 (ec20782_7070_1_51 L t p Y x22121 (ec20782_7070_1_52 L t p Y x221221 (ec20782_7070_1_49 L t p (ec20782_7070_1_42 L t p x22122211 x22122212) x2212222)))) (ec20782_7070_1_52 L t p Y x2221 (ec20782_7070_1_49 L t p (ec20782_7070_1_42 L t p x222211 x222212) x22222)))))))))) (ec20782_7070_1_45 L t p Y (ec20782_7070_1_54 L t p Y (ec20782_7070_1_59 L t p Y D (ec20782_7070_1_70 L t p Y D (ec20782_7070_1_84 L t p Y D (ec20782_7070_1_90 L t p Y D (ec20782_7070_1_112 L t p Y ec_h0 D ec_h3 (ec20782_7070_1_38 L t (ec20782_7070_1_34 t x111 x112) x12) (ec20782_7070_1_110 L t p Y ec_h0 D ec_h3 (ec20782_7070_1_18 t D (ec20782_7070_1_34 t x2111 x2112) x212) (ec20782_7070_1_109 L t p Y ec_h0 D ec_h3 (ec20782_7070_1_61 L t p Y D x2211 (ec20782_7070_1_51 L t p Y x22121 (ec20782_7070_1_52 L t p Y x221221 (ec20782_7070_1_49 L t p (ec20782_7070_1_42 L t p x22122211 x22122212) x2212222)))) (ec20782_7070_1_52 L t p Y x2221 (ec20782_7070_1_49 L t p (ec20782_7070_1_42 L t p x222211 x222212) x22222)))))))))) (ec20782_7070_1_73 L t p Y D (ec20782_7070_1_84 L t p Y D (ec20782_7070_1_90 L t p Y D (ec20782_7070_1_112 L t p Y ec_h0 D ec_h3 (ec20782_7070_1_38 L t (ec20782_7070_1_34 t x111 x112) x12) (ec20782_7070_1_110 L t p Y ec_h0 D ec_h3 (ec20782_7070_1_18 t D (ec20782_7070_1_34 t x2111 x2112) x212) (ec20782_7070_1_109 L t p Y ec_h0 D ec_h3 (ec20782_7070_1_61 L t p Y D x2211 (ec20782_7070_1_51 L t p Y x22121 (ec20782_7070_1_52 L t p Y x221221 (ec20782_7070_1_49 L t p (ec20782_7070_1_42 L t p x22122211 x22122212) x2212222)))) (ec20782_7070_1_52 L t p Y x2221 (ec20782_7070_1_49 L t p (ec20782_7070_1_42 L t p x222211 x222212) x22222))))))))))) → And (@Eq D x212 x2211) (ec20782_7070_1_325 L t p Y (ec20782_7070_1_356 L t p Y x221221 x22122211 x22122212 x2212222) (ec20782_7070_1_357 L t p Y x2221 x222211 x222212 x22222)) :=
  fun (L : Nat) (t : OAI.NumberTheory.Transcendence.CurvePeriods.Bridge.Tiles) (p : OAI.NumberTheory.Transcendence.CurvePeriods.Pace L) (Y : Type) (ec_h0 : Fintype Y) (D : Type) (ec_h3 : Fintype D) (x111 : OAI.NumberTheory.Transcendence.CurvePeriods.Bridge.Tiles.D t) (x112 : OAI.NumberTheory.Transcendence.CurvePeriods.Bridge.Tiles.P t) (x12 : OAI.NumberTheory.Transcendence.CurvePeriods.Bridge.Tiles.Rest t L) (x2111 : OAI.NumberTheory.Transcendence.CurvePeriods.Bridge.Tiles.D t) (x2112 : OAI.NumberTheory.Transcendence.CurvePeriods.Bridge.Tiles.P t) (x212 x2211 : D) (x22121 : OAI.NumberTheory.Transcendence.CurvePeriods.Bridge.Tiles.Rest t L) (x221221 : @OAI.NumberTheory.Transcendence.CurvePeriods.Bridge.K₁ L p Y) (x22122211 : OAI.NumberTheory.Transcendence.CurvePeriods.Bridge.Tiles.P t) (x22122212 : @OAI.NumberTheory.Transcendence.CurvePeriods.Bridge.Buffer L p) (x2212222 : OAI.NumberTheory.Transcendence.CurvePeriods.Bridge.Tiles.Tracks t L) (x2221 : @OAI.NumberTheory.Transcendence.CurvePeriods.Bridge.K₁ L p Y) (x222211 : OAI.NumberTheory.Transcendence.CurvePeriods.Bridge.Tiles.P t) (x222212 : @OAI.NumberTheory.Transcendence.CurvePeriods.Bridge.Buffer L p) (x22222 : OAI.NumberTheory.Transcendence.CurvePeriods.Bridge.Tiles.Tracks t L) (h : And (ec20782_7070_1_6 t (ec20782_7070_1_41 L t (ec20782_7070_1_89 L t p Y D (ec20782_7070_1_112 L t p Y ec_h0 D ec_h3 (ec20782_7070_1_38 L t (ec20782_7070_1_34 t x111 x112) x12) (ec20782_7070_1_110 L t p Y ec_h0 D ec_h3 (ec20782_7070_1_18 t D (ec20782_7070_1_34 t x2111 x2112) x212) (ec20782_7070_1_109 L t p Y ec_h0 D ec_h3 (ec20782_7070_1_61 L t p Y D x2211 (ec20782_7070_1_51 L t p Y x22121 (ec20782_7070_1_52 L t p Y x221221 (ec20782_7070_1_49 L t p (ec20782_7070_1_42 L t p x22122211 x22122212) x2212222)))) (ec20782_7070_1_52 L t p Y x2221 (ec20782_7070_1_49 L t p (ec20782_7070_1_42 L t p x222211 x222212) x22222))))))) (ec20782_7070_1_19 t D (ec20782_7070_1_85 L t p Y D (ec20782_7070_1_90 L t p Y D (ec20782_7070_1_112 L t p Y ec_h0 D ec_h3 (ec20782_7070_1_38 L t (ec20782_7070_1_34 t x111 x112) x12) (ec20782_7070_1_110 L t p Y ec_h0 D ec_h3 (ec20782_7070_1_18 t D (ec20782_7070_1_34 t x2111 x2112) x212) (ec20782_7070_1_109 L t p Y ec_h0 D ec_h3 (ec20782_7070_1_61 L t p Y D x2211 (ec20782_7070_1_51 L t p Y x22121 (ec20782_7070_1_52 L t p Y x221221 (ec20782_7070_1_49 L t p (ec20782_7070_1_42 L t p x22122211 x22122212) x2212222)))) (ec20782_7070_1_52 L t p Y x2221 (ec20782_7070_1_49 L t p (ec20782_7070_1_42 L t p x222211 x222212) x22222))))))))) (And (ec20782_7070_1_16 L t (ec20782_7070_1_44 L t (ec20782_7070_1_89 L t p Y D (ec20782_7070_1_112 L t p Y ec_h0 D ec_h3 (ec20782_7070_1_38 L t (ec20782_7070_1_34 t x111 x112) x12) (ec20782_7070_1_110 L t p Y ec_h0 D ec_h3 (ec20782_7070_1_18 t D (ec20782_7070_1_34 t x2111 x2112) x212) (ec20782_7070_1_109 L t p Y ec_h0 D ec_h3 (ec20782_7070_1_61 L t p Y D x2211 (ec20782_7070_1_51 L t p Y x22121 (ec20782_7070_1_52 L t p Y x221221 (ec20782_7070_1_49 L t p (ec20782_7070_1_42 L t p x22122211 x22122212) x2212222)))) (ec20782_7070_1_52 L t p Y x2221 (ec20782_7070_1_49 L t p (ec20782_7070_1_42 L t p x222211 x222212) x22222))))))) (ec20782_7070_1_53 L t p Y (ec20782_7070_1_59 L t p Y D (ec20782_7070_1_70 L t p Y D (ec20782_7070_1_84 L t p Y D (ec20782_7070_1_90 L t p Y D (ec20782_7070_1_112 L t p Y ec_h0 D ec_h3 (ec20782_7070_1_38 L t (ec20782_7070_1_34 t x111 x112) x12) (ec20782_7070_1_110 L t p Y ec_h0 D ec_h3 (ec20782_7070_1_18 t D (ec20782_7070_1_34 t x2111 x2112) x212) (ec20782_7070_1_109 L t p Y ec_h0 D ec_h3 (ec20782_7070_1_61 L t p Y D x2211 (ec20782_7070_1_51 L t p Y x22121 (ec20782_7070_1_52 L t p Y x221221 (ec20782_7070_1_49 L t p (ec20782_7070_1_42 L t p x22122211 x22122212) x2212222)))) (ec20782_7070_1_52 L t p Y x2221 (ec20782_7070_1_49 L t p (ec20782_7070_1_42 L t p x222211 x222212) x22222))))))))))) (And (@Eq D (ec20782_7070_1_20 t D (ec20782_7070_1_85 L t p Y D (ec20782_7070_1_90 L t p Y D (ec20782_7070_1_112 L t p Y ec_h0 D ec_h3 (ec20782_7070_1_38 L t (ec20782_7070_1_34 t x111 x112) x12) (ec20782_7070_1_110 L t p Y ec_h0 D ec_h3 (ec20782_7070_1_18 t D (ec20782_7070_1_34 t x2111 x2112) x212) (ec20782_7070_1_109 L t p Y ec_h0 D ec_h3 (ec20782_7070_1_61 L t p Y D x2211 (ec20782_7070_1_51 L t p Y x22121 (ec20782_7070_1_52 L t p Y x221221 (ec20782_7070_1_49 L t p (ec20782_7070_1_42 L t p x22122211 x22122212) x2212222)))) (ec20782_7070_1_52 L t p Y x2221 (ec20782_7070_1_49 L t p (ec20782_7070_1_42 L t p x222211 x222212) x22222)))))))) (ec20782_7070_1_60 L t p Y D (ec20782_7070_1_70 L t p Y D (ec20782_7070_1_84 L t p Y D (ec20782_7070_1_90 L t p Y D (ec20782_7070_1_112 L t p Y ec_h0 D ec_h3 (ec20782_7070_1_38 L t (ec20782_7070_1_34 t x111 x112) x12) (ec20782_7070_1_110 L t p Y ec_h0 D ec_h3 (ec20782_7070_1_18 t D (ec20782_7070_1_34 t x2111 x2112) x212) (ec20782_7070_1_109 L t p Y ec_h0 D ec_h3 (ec20782_7070_1_61 L t p Y D x2211 (ec20782_7070_1_51 L t p Y x22121 (ec20782_7070_1_52 L t p Y x221221 (ec20782_7070_1_49 L t p (ec20782_7070_1_42 L t p x22122211 x22122212) x2212222)))) (ec20782_7070_1_52 L t p Y x2221 (ec20782_7070_1_49 L t p (ec20782_7070_1_42 L t p x222211 x222212) x22222)))))))))) (ec20782_7070_1_45 L t p Y (ec20782_7070_1_54 L t p Y (ec20782_7070_1_59 L t p Y D (ec20782_7070_1_70 L t p Y D (ec20782_7070_1_84 L t p Y D (ec20782_7070_1_90 L t p Y D (ec20782_7070_1_112 L t p Y ec_h0 D ec_h3 (ec20782_7070_1_38 L t (ec20782_7070_1_34 t x111 x112) x12) (ec20782_7070_1_110 L t p Y ec_h0 D ec_h3 (ec20782_7070_1_18 t D (ec20782_7070_1_34 t x2111 x2112) x212) (ec20782_7070_1_109 L t p Y ec_h0 D ec_h3 (ec20782_7070_1_61 L t p Y D x2211 (ec20782_7070_1_51 L t p Y x22121 (ec20782_7070_1_52 L t p Y x221221 (ec20782_7070_1_49 L t p (ec20782_7070_1_42 L t p x22122211 x22122212) x2212222)))) (ec20782_7070_1_52 L t p Y x2221 (ec20782_7070_1_49 L t p (ec20782_7070_1_42 L t p x222211 x222212) x22222)))))))))) (ec20782_7070_1_73 L t p Y D (ec20782_7070_1_84 L t p Y D (ec20782_7070_1_90 L t p Y D (ec20782_7070_1_112 L t p Y ec_h0 D ec_h3 (ec20782_7070_1_38 L t (ec20782_7070_1_34 t x111 x112) x12) (ec20782_7070_1_110 L t p Y ec_h0 D ec_h3 (ec20782_7070_1_18 t D (ec20782_7070_1_34 t x2111 x2112) x212) (ec20782_7070_1_109 L t p Y ec_h0 D ec_h3 (ec20782_7070_1_61 L t p Y D x2211 (ec20782_7070_1_51 L t p Y x22121 (ec20782_7070_1_52 L t p Y x221221 (ec20782_7070_1_49 L t p (ec20782_7070_1_42 L t p x22122211 x22122212) x2212222)))) (ec20782_7070_1_52 L t p Y x2221 (ec20782_7070_1_49 L t p (ec20782_7070_1_42 L t p x222211 x222212) x22222)))))))))))) ↦ @And.right (ec20782_7070_1_302 L t x12 x22121) (And (@Eq D x212 x2211) (ec20782_7070_1_325 L t p Y (ec20782_7070_1_356 L t p Y x221221 x22122211 x22122212 x2212222) (ec20782_7070_1_357 L t p Y x2221 x222211 x222212 x22222))) (ec20782_7070_1_361 L t p Y ec_h0 D ec_h3 x111 x112 x12 x2111 x2112 x212 x2211 x22121 x221221 x22122211 x22122212 x2212222 x2221 x222211 x222212 x22222 h)

theorem ec20782_7070_1_372 :
    ∀ (L : Nat) (t : OAI.NumberTheory.Transcendence.CurvePeriods.Bridge.Tiles) (p : OAI.NumberTheory.Transcendence.CurvePeriods.Pace L) (Y : Type) (ec_h0 : Fintype Y) (D : Type) (ec_h3 : Fintype D) (x111 : OAI.NumberTheory.Transcendence.CurvePeriods.Bridge.Tiles.D t) (x112 : OAI.NumberTheory.Transcendence.CurvePeriods.Bridge.Tiles.P t) (x12 : OAI.NumberTheory.Transcendence.CurvePeriods.Bridge.Tiles.Rest t L) (x2111 : OAI.NumberTheory.Transcendence.CurvePeriods.Bridge.Tiles.D t) (x2112 : OAI.NumberTheory.Transcendence.CurvePeriods.Bridge.Tiles.P t) (x212 x2211 : D) (x22121 : OAI.NumberTheory.Transcendence.CurvePeriods.Bridge.Tiles.Rest t L) (x221221 : @OAI.NumberTheory.Transcendence.CurvePeriods.Bridge.K₁ L p Y) (x22122211 : OAI.NumberTheory.Transcendence.CurvePeriods.Bridge.Tiles.P t) (x22122212 : @OAI.NumberTheory.Transcendence.CurvePeriods.Bridge.Buffer L p) (x2212222 : OAI.NumberTheory.Transcendence.CurvePeriods.Bridge.Tiles.Tracks t L) (x2221 : @OAI.NumberTheory.Transcendence.CurvePeriods.Bridge.K₁ L p Y) (x222211 : OAI.NumberTheory.Transcendence.CurvePeriods.Bridge.Tiles.P t) (x222212 : @OAI.NumberTheory.Transcendence.CurvePeriods.Bridge.Buffer L p) (x22222 : OAI.NumberTheory.Transcendence.CurvePeriods.Bridge.Tiles.Tracks t L), And (ec20782_7070_1_6 t (ec20782_7070_1_41 L t (ec20782_7070_1_89 L t p Y D (ec20782_7070_1_112 L t p Y ec_h0 D ec_h3 (ec20782_7070_1_38 L t (ec20782_7070_1_34 t x111 x112) x12) (ec20782_7070_1_110 L t p Y ec_h0 D ec_h3 (ec20782_7070_1_18 t D (ec20782_7070_1_34 t x2111 x2112) x212) (ec20782_7070_1_109 L t p Y ec_h0 D ec_h3 (ec20782_7070_1_61 L t p Y D x2211 (ec20782_7070_1_51 L t p Y x22121 (ec20782_7070_1_52 L t p Y x221221 (ec20782_7070_1_49 L t p (ec20782_7070_1_42 L t p x22122211 x22122212) x2212222)))) (ec20782_7070_1_52 L t p Y x2221 (ec20782_7070_1_49 L t p (ec20782_7070_1_42 L t p x222211 x222212) x22222))))))) (ec20782_7070_1_19 t D (ec20782_7070_1_85 L t p Y D (ec20782_7070_1_90 L t p Y D (ec20782_7070_1_112 L t p Y ec_h0 D ec_h3 (ec20782_7070_1_38 L t (ec20782_7070_1_34 t x111 x112) x12) (ec20782_7070_1_110 L t p Y ec_h0 D ec_h3 (ec20782_7070_1_18 t D (ec20782_7070_1_34 t x2111 x2112) x212) (ec20782_7070_1_109 L t p Y ec_h0 D ec_h3 (ec20782_7070_1_61 L t p Y D x2211 (ec20782_7070_1_51 L t p Y x22121 (ec20782_7070_1_52 L t p Y x221221 (ec20782_7070_1_49 L t p (ec20782_7070_1_42 L t p x22122211 x22122212) x2212222)))) (ec20782_7070_1_52 L t p Y x2221 (ec20782_7070_1_49 L t p (ec20782_7070_1_42 L t p x222211 x222212) x22222))))))))) (And (ec20782_7070_1_16 L t (ec20782_7070_1_44 L t (ec20782_7070_1_89 L t p Y D (ec20782_7070_1_112 L t p Y ec_h0 D ec_h3 (ec20782_7070_1_38 L t (ec20782_7070_1_34 t x111 x112) x12) (ec20782_7070_1_110 L t p Y ec_h0 D ec_h3 (ec20782_7070_1_18 t D (ec20782_7070_1_34 t x2111 x2112) x212) (ec20782_7070_1_109 L t p Y ec_h0 D ec_h3 (ec20782_7070_1_61 L t p Y D x2211 (ec20782_7070_1_51 L t p Y x22121 (ec20782_7070_1_52 L t p Y x221221 (ec20782_7070_1_49 L t p (ec20782_7070_1_42 L t p x22122211 x22122212) x2212222)))) (ec20782_7070_1_52 L t p Y x2221 (ec20782_7070_1_49 L t p (ec20782_7070_1_42 L t p x222211 x222212) x22222))))))) (ec20782_7070_1_53 L t p Y (ec20782_7070_1_59 L t p Y D (ec20782_7070_1_70 L t p Y D (ec20782_7070_1_84 L t p Y D (ec20782_7070_1_90 L t p Y D (ec20782_7070_1_112 L t p Y ec_h0 D ec_h3 (ec20782_7070_1_38 L t (ec20782_7070_1_34 t x111 x112) x12) (ec20782_7070_1_110 L t p Y ec_h0 D ec_h3 (ec20782_7070_1_18 t D (ec20782_7070_1_34 t x2111 x2112) x212) (ec20782_7070_1_109 L t p Y ec_h0 D ec_h3 (ec20782_7070_1_61 L t p Y D x2211 (ec20782_7070_1_51 L t p Y x22121 (ec20782_7070_1_52 L t p Y x221221 (ec20782_7070_1_49 L t p (ec20782_7070_1_42 L t p x22122211 x22122212) x2212222)))) (ec20782_7070_1_52 L t p Y x2221 (ec20782_7070_1_49 L t p (ec20782_7070_1_42 L t p x222211 x222212) x22222))))))))))) (And (@Eq D (ec20782_7070_1_20 t D (ec20782_7070_1_85 L t p Y D (ec20782_7070_1_90 L t p Y D (ec20782_7070_1_112 L t p Y ec_h0 D ec_h3 (ec20782_7070_1_38 L t (ec20782_7070_1_34 t x111 x112) x12) (ec20782_7070_1_110 L t p Y ec_h0 D ec_h3 (ec20782_7070_1_18 t D (ec20782_7070_1_34 t x2111 x2112) x212) (ec20782_7070_1_109 L t p Y ec_h0 D ec_h3 (ec20782_7070_1_61 L t p Y D x2211 (ec20782_7070_1_51 L t p Y x22121 (ec20782_7070_1_52 L t p Y x221221 (ec20782_7070_1_49 L t p (ec20782_7070_1_42 L t p x22122211 x22122212) x2212222)))) (ec20782_7070_1_52 L t p Y x2221 (ec20782_7070_1_49 L t p (ec20782_7070_1_42 L t p x222211 x222212) x22222)))))))) (ec20782_7070_1_60 L t p Y D (ec20782_7070_1_70 L t p Y D (ec20782_7070_1_84 L t p Y D (ec20782_7070_1_90 L t p Y D (ec20782_7070_1_112 L t p Y ec_h0 D ec_h3 (ec20782_7070_1_38 L t (ec20782_7070_1_34 t x111 x112) x12) (ec20782_7070_1_110 L t p Y ec_h0 D ec_h3 (ec20782_7070_1_18 t D (ec20782_7070_1_34 t x2111 x2112) x212) (ec20782_7070_1_109 L t p Y ec_h0 D ec_h3 (ec20782_7070_1_61 L t p Y D x2211 (ec20782_7070_1_51 L t p Y x22121 (ec20782_7070_1_52 L t p Y x221221 (ec20782_7070_1_49 L t p (ec20782_7070_1_42 L t p x22122211 x22122212) x2212222)))) (ec20782_7070_1_52 L t p Y x2221 (ec20782_7070_1_49 L t p (ec20782_7070_1_42 L t p x222211 x222212) x22222)))))))))) (ec20782_7070_1_45 L t p Y (ec20782_7070_1_54 L t p Y (ec20782_7070_1_59 L t p Y D (ec20782_7070_1_70 L t p Y D (ec20782_7070_1_84 L t p Y D (ec20782_7070_1_90 L t p Y D (ec20782_7070_1_112 L t p Y ec_h0 D ec_h3 (ec20782_7070_1_38 L t (ec20782_7070_1_34 t x111 x112) x12) (ec20782_7070_1_110 L t p Y ec_h0 D ec_h3 (ec20782_7070_1_18 t D (ec20782_7070_1_34 t x2111 x2112) x212) (ec20782_7070_1_109 L t p Y ec_h0 D ec_h3 (ec20782_7070_1_61 L t p Y D x2211 (ec20782_7070_1_51 L t p Y x22121 (ec20782_7070_1_52 L t p Y x221221 (ec20782_7070_1_49 L t p (ec20782_7070_1_42 L t p x22122211 x22122212) x2212222)))) (ec20782_7070_1_52 L t p Y x2221 (ec20782_7070_1_49 L t p (ec20782_7070_1_42 L t p x222211 x222212) x22222)))))))))) (ec20782_7070_1_73 L t p Y D (ec20782_7070_1_84 L t p Y D (ec20782_7070_1_90 L t p Y D (ec20782_7070_1_112 L t p Y ec_h0 D ec_h3 (ec20782_7070_1_38 L t (ec20782_7070_1_34 t x111 x112) x12) (ec20782_7070_1_110 L t p Y ec_h0 D ec_h3 (ec20782_7070_1_18 t D (ec20782_7070_1_34 t x2111 x2112) x212) (ec20782_7070_1_109 L t p Y ec_h0 D ec_h3 (ec20782_7070_1_61 L t p Y D x2211 (ec20782_7070_1_51 L t p Y x22121 (ec20782_7070_1_52 L t p Y x221221 (ec20782_7070_1_49 L t p (ec20782_7070_1_42 L t p x22122211 x22122212) x2212222)))) (ec20782_7070_1_52 L t p Y x2221 (ec20782_7070_1_49 L t p (ec20782_7070_1_42 L t p x222211 x222212) x22222))))))))))) → ec20782_7070_1_325 L t p Y (ec20782_7070_1_356 L t p Y x221221 x22122211 x22122212 x2212222) (ec20782_7070_1_357 L t p Y x2221 x222211 x222212 x22222) :=
  fun (L : Nat) (t : OAI.NumberTheory.Transcendence.CurvePeriods.Bridge.Tiles) (p : OAI.NumberTheory.Transcendence.CurvePeriods.Pace L) (Y : Type) (ec_h0 : Fintype Y) (D : Type) (ec_h3 : Fintype D) (x111 : OAI.NumberTheory.Transcendence.CurvePeriods.Bridge.Tiles.D t) (x112 : OAI.NumberTheory.Transcendence.CurvePeriods.Bridge.Tiles.P t) (x12 : OAI.NumberTheory.Transcendence.CurvePeriods.Bridge.Tiles.Rest t L) (x2111 : OAI.NumberTheory.Transcendence.CurvePeriods.Bridge.Tiles.D t) (x2112 : OAI.NumberTheory.Transcendence.CurvePeriods.Bridge.Tiles.P t) (x212 x2211 : D) (x22121 : OAI.NumberTheory.Transcendence.CurvePeriods.Bridge.Tiles.Rest t L) (x221221 : @OAI.NumberTheory.Transcendence.CurvePeriods.Bridge.K₁ L p Y) (x22122211 : OAI.NumberTheory.Transcendence.CurvePeriods.Bridge.Tiles.P t) (x22122212 : @OAI.NumberTheory.Transcendence.CurvePeriods.Bridge.Buffer L p) (x2212222 : OAI.NumberTheory.Transcendence.CurvePeriods.Bridge.Tiles.Tracks t L) (x2221 : @OAI.NumberTheory.Transcendence.CurvePeriods.Bridge.K₁ L p Y) (x222211 : OAI.NumberTheory.Transcendence.CurvePeriods.Bridge.Tiles.P t) (x222212 : @OAI.NumberTheory.Transcendence.CurvePeriods.Bridge.Buffer L p) (x22222 : OAI.NumberTheory.Transcendence.CurvePeriods.Bridge.Tiles.Tracks t L) (h : And (ec20782_7070_1_6 t (ec20782_7070_1_41 L t (ec20782_7070_1_89 L t p Y D (ec20782_7070_1_112 L t p Y ec_h0 D ec_h3 (ec20782_7070_1_38 L t (ec20782_7070_1_34 t x111 x112) x12) (ec20782_7070_1_110 L t p Y ec_h0 D ec_h3 (ec20782_7070_1_18 t D (ec20782_7070_1_34 t x2111 x2112) x212) (ec20782_7070_1_109 L t p Y ec_h0 D ec_h3 (ec20782_7070_1_61 L t p Y D x2211 (ec20782_7070_1_51 L t p Y x22121 (ec20782_7070_1_52 L t p Y x221221 (ec20782_7070_1_49 L t p (ec20782_7070_1_42 L t p x22122211 x22122212) x2212222)))) (ec20782_7070_1_52 L t p Y x2221 (ec20782_7070_1_49 L t p (ec20782_7070_1_42 L t p x222211 x222212) x22222))))))) (ec20782_7070_1_19 t D (ec20782_7070_1_85 L t p Y D (ec20782_7070_1_90 L t p Y D (ec20782_7070_1_112 L t p Y ec_h0 D ec_h3 (ec20782_7070_1_38 L t (ec20782_7070_1_34 t x111 x112) x12) (ec20782_7070_1_110 L t p Y ec_h0 D ec_h3 (ec20782_7070_1_18 t D (ec20782_7070_1_34 t x2111 x2112) x212) (ec20782_7070_1_109 L t p Y ec_h0 D ec_h3 (ec20782_7070_1_61 L t p Y D x2211 (ec20782_7070_1_51 L t p Y x22121 (ec20782_7070_1_52 L t p Y x221221 (ec20782_7070_1_49 L t p (ec20782_7070_1_42 L t p x22122211 x22122212) x2212222)))) (ec20782_7070_1_52 L t p Y x2221 (ec20782_7070_1_49 L t p (ec20782_7070_1_42 L t p x222211 x222212) x22222))))))))) (And (ec20782_7070_1_16 L t (ec20782_7070_1_44 L t (ec20782_7070_1_89 L t p Y D (ec20782_7070_1_112 L t p Y ec_h0 D ec_h3 (ec20782_7070_1_38 L t (ec20782_7070_1_34 t x111 x112) x12) (ec20782_7070_1_110 L t p Y ec_h0 D ec_h3 (ec20782_7070_1_18 t D (ec20782_7070_1_34 t x2111 x2112) x212) (ec20782_7070_1_109 L t p Y ec_h0 D ec_h3 (ec20782_7070_1_61 L t p Y D x2211 (ec20782_7070_1_51 L t p Y x22121 (ec20782_7070_1_52 L t p Y x221221 (ec20782_7070_1_49 L t p (ec20782_7070_1_42 L t p x22122211 x22122212) x2212222)))) (ec20782_7070_1_52 L t p Y x2221 (ec20782_7070_1_49 L t p (ec20782_7070_1_42 L t p x222211 x222212) x22222))))))) (ec20782_7070_1_53 L t p Y (ec20782_7070_1_59 L t p Y D (ec20782_7070_1_70 L t p Y D (ec20782_7070_1_84 L t p Y D (ec20782_7070_1_90 L t p Y D (ec20782_7070_1_112 L t p Y ec_h0 D ec_h3 (ec20782_7070_1_38 L t (ec20782_7070_1_34 t x111 x112) x12) (ec20782_7070_1_110 L t p Y ec_h0 D ec_h3 (ec20782_7070_1_18 t D (ec20782_7070_1_34 t x2111 x2112) x212) (ec20782_7070_1_109 L t p Y ec_h0 D ec_h3 (ec20782_7070_1_61 L t p Y D x2211 (ec20782_7070_1_51 L t p Y x22121 (ec20782_7070_1_52 L t p Y x221221 (ec20782_7070_1_49 L t p (ec20782_7070_1_42 L t p x22122211 x22122212) x2212222)))) (ec20782_7070_1_52 L t p Y x2221 (ec20782_7070_1_49 L t p (ec20782_7070_1_42 L t p x222211 x222212) x22222))))))))))) (And (@Eq D (ec20782_7070_1_20 t D (ec20782_7070_1_85 L t p Y D (ec20782_7070_1_90 L t p Y D (ec20782_7070_1_112 L t p Y ec_h0 D ec_h3 (ec20782_7070_1_38 L t (ec20782_7070_1_34 t x111 x112) x12) (ec20782_7070_1_110 L t p Y ec_h0 D ec_h3 (ec20782_7070_1_18 t D (ec20782_7070_1_34 t x2111 x2112) x212) (ec20782_7070_1_109 L t p Y ec_h0 D ec_h3 (ec20782_7070_1_61 L t p Y D x2211 (ec20782_7070_1_51 L t p Y x22121 (ec20782_7070_1_52 L t p Y x221221 (ec20782_7070_1_49 L t p (ec20782_7070_1_42 L t p x22122211 x22122212) x2212222)))) (ec20782_7070_1_52 L t p Y x2221 (ec20782_7070_1_49 L t p (ec20782_7070_1_42 L t p x222211 x222212) x22222)))))))) (ec20782_7070_1_60 L t p Y D (ec20782_7070_1_70 L t p Y D (ec20782_7070_1_84 L t p Y D (ec20782_7070_1_90 L t p Y D (ec20782_7070_1_112 L t p Y ec_h0 D ec_h3 (ec20782_7070_1_38 L t (ec20782_7070_1_34 t x111 x112) x12) (ec20782_7070_1_110 L t p Y ec_h0 D ec_h3 (ec20782_7070_1_18 t D (ec20782_7070_1_34 t x2111 x2112) x212) (ec20782_7070_1_109 L t p Y ec_h0 D ec_h3 (ec20782_7070_1_61 L t p Y D x2211 (ec20782_7070_1_51 L t p Y x22121 (ec20782_7070_1_52 L t p Y x221221 (ec20782_7070_1_49 L t p (ec20782_7070_1_42 L t p x22122211 x22122212) x2212222)))) (ec20782_7070_1_52 L t p Y x2221 (ec20782_7070_1_49 L t p (ec20782_7070_1_42 L t p x222211 x222212) x22222)))))))))) (ec20782_7070_1_45 L t p Y (ec20782_7070_1_54 L t p Y (ec20782_7070_1_59 L t p Y D (ec20782_7070_1_70 L t p Y D (ec20782_7070_1_84 L t p Y D (ec20782_7070_1_90 L t p Y D (ec20782_7070_1_112 L t p Y ec_h0 D ec_h3 (ec20782_7070_1_38 L t (ec20782_7070_1_34 t x111 x112) x12) (ec20782_7070_1_110 L t p Y ec_h0 D ec_h3 (ec20782_7070_1_18 t D (ec20782_7070_1_34 t x2111 x2112) x212) (ec20782_7070_1_109 L t p Y ec_h0 D ec_h3 (ec20782_7070_1_61 L t p Y D x2211 (ec20782_7070_1_51 L t p Y x22121 (ec20782_7070_1_52 L t p Y x221221 (ec20782_7070_1_49 L t p (ec20782_7070_1_42 L t p x22122211 x22122212) x2212222)))) (ec20782_7070_1_52 L t p Y x2221 (ec20782_7070_1_49 L t p (ec20782_7070_1_42 L t p x222211 x222212) x22222)))))))))) (ec20782_7070_1_73 L t p Y D (ec20782_7070_1_84 L t p Y D (ec20782_7070_1_90 L t p Y D (ec20782_7070_1_112 L t p Y ec_h0 D ec_h3 (ec20782_7070_1_38 L t (ec20782_7070_1_34 t x111 x112) x12) (ec20782_7070_1_110 L t p Y ec_h0 D ec_h3 (ec20782_7070_1_18 t D (ec20782_7070_1_34 t x2111 x2112) x212) (ec20782_7070_1_109 L t p Y ec_h0 D ec_h3 (ec20782_7070_1_61 L t p Y D x2211 (ec20782_7070_1_51 L t p Y x22121 (ec20782_7070_1_52 L t p Y x221221 (ec20782_7070_1_49 L t p (ec20782_7070_1_42 L t p x22122211 x22122212) x2212222)))) (ec20782_7070_1_52 L t p Y x2221 (ec20782_7070_1_49 L t p (ec20782_7070_1_42 L t p x222211 x222212) x22222)))))))))))) ↦ @And.right (@Eq D x212 x2211) (ec20782_7070_1_325 L t p Y (ec20782_7070_1_356 L t p Y x221221 x22122211 x22122212 x2212222) (ec20782_7070_1_357 L t p Y x2221 x222211 x222212 x22222)) (ec20782_7070_1_371 L t p Y ec_h0 D ec_h3 x111 x112 x12 x2111 x2112 x212 x2211 x22121 x221221 x22122211 x22122212 x2212222 x2221 x222211 x222212 x22222 h)

theorem ec20782_7070_1_373 :
    ∀ (L : Nat) (t : OAI.NumberTheory.Transcendence.CurvePeriods.Bridge.Tiles) (p : OAI.NumberTheory.Transcendence.CurvePeriods.Pace L) (Y : Type) (ec_h0 : Fintype Y) (D : Type) (ec_h3 : Fintype D) (x111 : OAI.NumberTheory.Transcendence.CurvePeriods.Bridge.Tiles.D t) (x112 : OAI.NumberTheory.Transcendence.CurvePeriods.Bridge.Tiles.P t) (x12 : OAI.NumberTheory.Transcendence.CurvePeriods.Bridge.Tiles.Rest t L) (x2111 : OAI.NumberTheory.Transcendence.CurvePeriods.Bridge.Tiles.D t) (x2112 : OAI.NumberTheory.Transcendence.CurvePeriods.Bridge.Tiles.P t) (x212 x2211 : D) (x22121 : OAI.NumberTheory.Transcendence.CurvePeriods.Bridge.Tiles.Rest t L) (x221221 : @OAI.NumberTheory.Transcendence.CurvePeriods.Bridge.K₁ L p Y) (x22122211 : OAI.NumberTheory.Transcendence.CurvePeriods.Bridge.Tiles.P t) (x22122212 : @OAI.NumberTheory.Transcendence.CurvePeriods.Bridge.Buffer L p) (x2212222 : OAI.NumberTheory.Transcendence.CurvePeriods.Bridge.Tiles.Tracks t L) (x2221 : @OAI.NumberTheory.Transcendence.CurvePeriods.Bridge.K₁ L p Y) (x222211 : OAI.NumberTheory.Transcendence.CurvePeriods.Bridge.Tiles.P t) (x222212 : @OAI.NumberTheory.Transcendence.CurvePeriods.Bridge.Buffer L p) (x22222 : OAI.NumberTheory.Transcendence.CurvePeriods.Bridge.Tiles.Tracks t L), And (ec20782_7070_1_6 t (ec20782_7070_1_41 L t (ec20782_7070_1_89 L t p Y D (ec20782_7070_1_112 L t p Y ec_h0 D ec_h3 (ec20782_7070_1_38 L t (ec20782_7070_1_34 t x111 x112) x12) (ec20782_7070_1_110 L t p Y ec_h0 D ec_h3 (ec20782_7070_1_18 t D (ec20782_7070_1_34 t x2111 x2112) x212) (ec20782_7070_1_109 L t p Y ec_h0 D ec_h3 (ec20782_7070_1_61 L t p Y D x2211 (ec20782_7070_1_51 L t p Y x22121 (ec20782_7070_1_52 L t p Y x221221 (ec20782_7070_1_49 L t p (ec20782_7070_1_42 L t p x22122211 x22122212) x2212222)))) (ec20782_7070_1_52 L t p Y x2221 (ec20782_7070_1_49 L t p (ec20782_7070_1_42 L t p x222211 x222212) x22222))))))) (ec20782_7070_1_19 t D (ec20782_7070_1_85 L t p Y D (ec20782_7070_1_90 L t p Y D (ec20782_7070_1_112 L t p Y ec_h0 D ec_h3 (ec20782_7070_1_38 L t (ec20782_7070_1_34 t x111 x112) x12) (ec20782_7070_1_110 L t p Y ec_h0 D ec_h3 (ec20782_7070_1_18 t D (ec20782_7070_1_34 t x2111 x2112) x212) (ec20782_7070_1_109 L t p Y ec_h0 D ec_h3 (ec20782_7070_1_61 L t p Y D x2211 (ec20782_7070_1_51 L t p Y x22121 (ec20782_7070_1_52 L t p Y x221221 (ec20782_7070_1_49 L t p (ec20782_7070_1_42 L t p x22122211 x22122212) x2212222)))) (ec20782_7070_1_52 L t p Y x2221 (ec20782_7070_1_49 L t p (ec20782_7070_1_42 L t p x222211 x222212) x22222))))))))) (And (ec20782_7070_1_16 L t (ec20782_7070_1_44 L t (ec20782_7070_1_89 L t p Y D (ec20782_7070_1_112 L t p Y ec_h0 D ec_h3 (ec20782_7070_1_38 L t (ec20782_7070_1_34 t x111 x112) x12) (ec20782_7070_1_110 L t p Y ec_h0 D ec_h3 (ec20782_7070_1_18 t D (ec20782_7070_1_34 t x2111 x2112) x212) (ec20782_7070_1_109 L t p Y ec_h0 D ec_h3 (ec20782_7070_1_61 L t p Y D x2211 (ec20782_7070_1_51 L t p Y x22121 (ec20782_7070_1_52 L t p Y x221221 (ec20782_7070_1_49 L t p (ec20782_7070_1_42 L t p x22122211 x22122212) x2212222)))) (ec20782_7070_1_52 L t p Y x2221 (ec20782_7070_1_49 L t p (ec20782_7070_1_42 L t p x222211 x222212) x22222))))))) (ec20782_7070_1_53 L t p Y (ec20782_7070_1_59 L t p Y D (ec20782_7070_1_70 L t p Y D (ec20782_7070_1_84 L t p Y D (ec20782_7070_1_90 L t p Y D (ec20782_7070_1_112 L t p Y ec_h0 D ec_h3 (ec20782_7070_1_38 L t (ec20782_7070_1_34 t x111 x112) x12) (ec20782_7070_1_110 L t p Y ec_h0 D ec_h3 (ec20782_7070_1_18 t D (ec20782_7070_1_34 t x2111 x2112) x212) (ec20782_7070_1_109 L t p Y ec_h0 D ec_h3 (ec20782_7070_1_61 L t p Y D x2211 (ec20782_7070_1_51 L t p Y x22121 (ec20782_7070_1_52 L t p Y x221221 (ec20782_7070_1_49 L t p (ec20782_7070_1_42 L t p x22122211 x22122212) x2212222)))) (ec20782_7070_1_52 L t p Y x2221 (ec20782_7070_1_49 L t p (ec20782_7070_1_42 L t p x222211 x222212) x22222))))))))))) (And (@Eq D (ec20782_7070_1_20 t D (ec20782_7070_1_85 L t p Y D (ec20782_7070_1_90 L t p Y D (ec20782_7070_1_112 L t p Y ec_h0 D ec_h3 (ec20782_7070_1_38 L t (ec20782_7070_1_34 t x111 x112) x12) (ec20782_7070_1_110 L t p Y ec_h0 D ec_h3 (ec20782_7070_1_18 t D (ec20782_7070_1_34 t x2111 x2112) x212) (ec20782_7070_1_109 L t p Y ec_h0 D ec_h3 (ec20782_7070_1_61 L t p Y D x2211 (ec20782_7070_1_51 L t p Y x22121 (ec20782_7070_1_52 L t p Y x221221 (ec20782_7070_1_49 L t p (ec20782_7070_1_42 L t p x22122211 x22122212) x2212222)))) (ec20782_7070_1_52 L t p Y x2221 (ec20782_7070_1_49 L t p (ec20782_7070_1_42 L t p x222211 x222212) x22222)))))))) (ec20782_7070_1_60 L t p Y D (ec20782_7070_1_70 L t p Y D (ec20782_7070_1_84 L t p Y D (ec20782_7070_1_90 L t p Y D (ec20782_7070_1_112 L t p Y ec_h0 D ec_h3 (ec20782_7070_1_38 L t (ec20782_7070_1_34 t x111 x112) x12) (ec20782_7070_1_110 L t p Y ec_h0 D ec_h3 (ec20782_7070_1_18 t D (ec20782_7070_1_34 t x2111 x2112) x212) (ec20782_7070_1_109 L t p Y ec_h0 D ec_h3 (ec20782_7070_1_61 L t p Y D x2211 (ec20782_7070_1_51 L t p Y x22121 (ec20782_7070_1_52 L t p Y x221221 (ec20782_7070_1_49 L t p (ec20782_7070_1_42 L t p x22122211 x22122212) x2212222)))) (ec20782_7070_1_52 L t p Y x2221 (ec20782_7070_1_49 L t p (ec20782_7070_1_42 L t p x222211 x222212) x22222)))))))))) (ec20782_7070_1_45 L t p Y (ec20782_7070_1_54 L t p Y (ec20782_7070_1_59 L t p Y D (ec20782_7070_1_70 L t p Y D (ec20782_7070_1_84 L t p Y D (ec20782_7070_1_90 L t p Y D (ec20782_7070_1_112 L t p Y ec_h0 D ec_h3 (ec20782_7070_1_38 L t (ec20782_7070_1_34 t x111 x112) x12) (ec20782_7070_1_110 L t p Y ec_h0 D ec_h3 (ec20782_7070_1_18 t D (ec20782_7070_1_34 t x2111 x2112) x212) (ec20782_7070_1_109 L t p Y ec_h0 D ec_h3 (ec20782_7070_1_61 L t p Y D x2211 (ec20782_7070_1_51 L t p Y x22121 (ec20782_7070_1_52 L t p Y x221221 (ec20782_7070_1_49 L t p (ec20782_7070_1_42 L t p x22122211 x22122212) x2212222)))) (ec20782_7070_1_52 L t p Y x2221 (ec20782_7070_1_49 L t p (ec20782_7070_1_42 L t p x222211 x222212) x22222)))))))))) (ec20782_7070_1_73 L t p Y D (ec20782_7070_1_84 L t p Y D (ec20782_7070_1_90 L t p Y D (ec20782_7070_1_112 L t p Y ec_h0 D ec_h3 (ec20782_7070_1_38 L t (ec20782_7070_1_34 t x111 x112) x12) (ec20782_7070_1_110 L t p Y ec_h0 D ec_h3 (ec20782_7070_1_18 t D (ec20782_7070_1_34 t x2111 x2112) x212) (ec20782_7070_1_109 L t p Y ec_h0 D ec_h3 (ec20782_7070_1_61 L t p Y D x2211 (ec20782_7070_1_51 L t p Y x22121 (ec20782_7070_1_52 L t p Y x221221 (ec20782_7070_1_49 L t p (ec20782_7070_1_42 L t p x22122211 x22122212) x2212222)))) (ec20782_7070_1_52 L t p Y x2221 (ec20782_7070_1_49 L t p (ec20782_7070_1_42 L t p x222211 x222212) x22222))))))))))) → @Eq (@OAI.NumberTheory.Transcendence.CurvePeriods.Bridge.Tiles.Deck L t p) (@Prod.snd (@OAI.NumberTheory.Transcendence.CurvePeriods.Bridge.K₁ L p Y) (@OAI.NumberTheory.Transcendence.CurvePeriods.Bridge.Tiles.Deck L t p) (ec20782_7070_1_356 L t p Y x221221 x22122211 x22122212 x2212222)) (@Prod.snd (@OAI.NumberTheory.Transcendence.CurvePeriods.Bridge.K₁ L p Y) (@OAI.NumberTheory.Transcendence.CurvePeriods.Bridge.Tiles.Deck L t p) (ec20782_7070_1_357 L t p Y x2221 x222211 x222212 x22222)) :=
  fun (L : Nat) (t : OAI.NumberTheory.Transcendence.CurvePeriods.Bridge.Tiles) (p : OAI.NumberTheory.Transcendence.CurvePeriods.Pace L) (Y : Type) (ec_h0 : Fintype Y) (D : Type) (ec_h3 : Fintype D) (x111 : OAI.NumberTheory.Transcendence.CurvePeriods.Bridge.Tiles.D t) (x112 : OAI.NumberTheory.Transcendence.CurvePeriods.Bridge.Tiles.P t) (x12 : OAI.NumberTheory.Transcendence.CurvePeriods.Bridge.Tiles.Rest t L) (x2111 : OAI.NumberTheory.Transcendence.CurvePeriods.Bridge.Tiles.D t) (x2112 : OAI.NumberTheory.Transcendence.CurvePeriods.Bridge.Tiles.P t) (x212 x2211 : D) (x22121 : OAI.NumberTheory.Transcendence.CurvePeriods.Bridge.Tiles.Rest t L) (x221221 : @OAI.NumberTheory.Transcendence.CurvePeriods.Bridge.K₁ L p Y) (x22122211 : OAI.NumberTheory.Transcendence.CurvePeriods.Bridge.Tiles.P t) (x22122212 : @OAI.NumberTheory.Transcendence.CurvePeriods.Bridge.Buffer L p) (x2212222 : OAI.NumberTheory.Transcendence.CurvePeriods.Bridge.Tiles.Tracks t L) (x2221 : @OAI.NumberTheory.Transcendence.CurvePeriods.Bridge.K₁ L p Y) (x222211 : OAI.NumberTheory.Transcendence.CurvePeriods.Bridge.Tiles.P t) (x222212 : @OAI.NumberTheory.Transcendence.CurvePeriods.Bridge.Buffer L p) (x22222 : OAI.NumberTheory.Transcendence.CurvePeriods.Bridge.Tiles.Tracks t L) (h : And (ec20782_7070_1_6 t (ec20782_7070_1_41 L t (ec20782_7070_1_89 L t p Y D (ec20782_7070_1_112 L t p Y ec_h0 D ec_h3 (ec20782_7070_1_38 L t (ec20782_7070_1_34 t x111 x112) x12) (ec20782_7070_1_110 L t p Y ec_h0 D ec_h3 (ec20782_7070_1_18 t D (ec20782_7070_1_34 t x2111 x2112) x212) (ec20782_7070_1_109 L t p Y ec_h0 D ec_h3 (ec20782_7070_1_61 L t p Y D x2211 (ec20782_7070_1_51 L t p Y x22121 (ec20782_7070_1_52 L t p Y x221221 (ec20782_7070_1_49 L t p (ec20782_7070_1_42 L t p x22122211 x22122212) x2212222)))) (ec20782_7070_1_52 L t p Y x2221 (ec20782_7070_1_49 L t p (ec20782_7070_1_42 L t p x222211 x222212) x22222))))))) (ec20782_7070_1_19 t D (ec20782_7070_1_85 L t p Y D (ec20782_7070_1_90 L t p Y D (ec20782_7070_1_112 L t p Y ec_h0 D ec_h3 (ec20782_7070_1_38 L t (ec20782_7070_1_34 t x111 x112) x12) (ec20782_7070_1_110 L t p Y ec_h0 D ec_h3 (ec20782_7070_1_18 t D (ec20782_7070_1_34 t x2111 x2112) x212) (ec20782_7070_1_109 L t p Y ec_h0 D ec_h3 (ec20782_7070_1_61 L t p Y D x2211 (ec20782_7070_1_51 L t p Y x22121 (ec20782_7070_1_52 L t p Y x221221 (ec20782_7070_1_49 L t p (ec20782_7070_1_42 L t p x22122211 x22122212) x2212222)))) (ec20782_7070_1_52 L t p Y x2221 (ec20782_7070_1_49 L t p (ec20782_7070_1_42 L t p x222211 x222212) x22222))))))))) (And (ec20782_7070_1_16 L t (ec20782_7070_1_44 L t (ec20782_7070_1_89 L t p Y D (ec20782_7070_1_112 L t p Y ec_h0 D ec_h3 (ec20782_7070_1_38 L t (ec20782_7070_1_34 t x111 x112) x12) (ec20782_7070_1_110 L t p Y ec_h0 D ec_h3 (ec20782_7070_1_18 t D (ec20782_7070_1_34 t x2111 x2112) x212) (ec20782_7070_1_109 L t p Y ec_h0 D ec_h3 (ec20782_7070_1_61 L t p Y D x2211 (ec20782_7070_1_51 L t p Y x22121 (ec20782_7070_1_52 L t p Y x221221 (ec20782_7070_1_49 L t p (ec20782_7070_1_42 L t p x22122211 x22122212) x2212222)))) (ec20782_7070_1_52 L t p Y x2221 (ec20782_7070_1_49 L t p (ec20782_7070_1_42 L t p x222211 x222212) x22222))))))) (ec20782_7070_1_53 L t p Y (ec20782_7070_1_59 L t p Y D (ec20782_7070_1_70 L t p Y D (ec20782_7070_1_84 L t p Y D (ec20782_7070_1_90 L t p Y D (ec20782_7070_1_112 L t p Y ec_h0 D ec_h3 (ec20782_7070_1_38 L t (ec20782_7070_1_34 t x111 x112) x12) (ec20782_7070_1_110 L t p Y ec_h0 D ec_h3 (ec20782_7070_1_18 t D (ec20782_7070_1_34 t x2111 x2112) x212) (ec20782_7070_1_109 L t p Y ec_h0 D ec_h3 (ec20782_7070_1_61 L t p Y D x2211 (ec20782_7070_1_51 L t p Y x22121 (ec20782_7070_1_52 L t p Y x221221 (ec20782_7070_1_49 L t p (ec20782_7070_1_42 L t p x22122211 x22122212) x2212222)))) (ec20782_7070_1_52 L t p Y x2221 (ec20782_7070_1_49 L t p (ec20782_7070_1_42 L t p x222211 x222212) x22222))))))))))) (And (@Eq D (ec20782_7070_1_20 t D (ec20782_7070_1_85 L t p Y D (ec20782_7070_1_90 L t p Y D (ec20782_7070_1_112 L t p Y ec_h0 D ec_h3 (ec20782_7070_1_38 L t (ec20782_7070_1_34 t x111 x112) x12) (ec20782_7070_1_110 L t p Y ec_h0 D ec_h3 (ec20782_7070_1_18 t D (ec20782_7070_1_34 t x2111 x2112) x212) (ec20782_7070_1_109 L t p Y ec_h0 D ec_h3 (ec20782_7070_1_61 L t p Y D x2211 (ec20782_7070_1_51 L t p Y x22121 (ec20782_7070_1_52 L t p Y x221221 (ec20782_7070_1_49 L t p (ec20782_7070_1_42 L t p x22122211 x22122212) x2212222)))) (ec20782_7070_1_52 L t p Y x2221 (ec20782_7070_1_49 L t p (ec20782_7070_1_42 L t p x222211 x222212) x22222)))))))) (ec20782_7070_1_60 L t p Y D (ec20782_7070_1_70 L t p Y D (ec20782_7070_1_84 L t p Y D (ec20782_7070_1_90 L t p Y D (ec20782_7070_1_112 L t p Y ec_h0 D ec_h3 (ec20782_7070_1_38 L t (ec20782_7070_1_34 t x111 x112) x12) (ec20782_7070_1_110 L t p Y ec_h0 D ec_h3 (ec20782_7070_1_18 t D (ec20782_7070_1_34 t x2111 x2112) x212) (ec20782_7070_1_109 L t p Y ec_h0 D ec_h3 (ec20782_7070_1_61 L t p Y D x2211 (ec20782_7070_1_51 L t p Y x22121 (ec20782_7070_1_52 L t p Y x221221 (ec20782_7070_1_49 L t p (ec20782_7070_1_42 L t p x22122211 x22122212) x2212222)))) (ec20782_7070_1_52 L t p Y x2221 (ec20782_7070_1_49 L t p (ec20782_7070_1_42 L t p x222211 x222212) x22222)))))))))) (ec20782_7070_1_45 L t p Y (ec20782_7070_1_54 L t p Y (ec20782_7070_1_59 L t p Y D (ec20782_7070_1_70 L t p Y D (ec20782_7070_1_84 L t p Y D (ec20782_7070_1_90 L t p Y D (ec20782_7070_1_112 L t p Y ec_h0 D ec_h3 (ec20782_7070_1_38 L t (ec20782_7070_1_34 t x111 x112) x12) (ec20782_7070_1_110 L t p Y ec_h0 D ec_h3 (ec20782_7070_1_18 t D (ec20782_7070_1_34 t x2111 x2112) x212) (ec20782_7070_1_109 L t p Y ec_h0 D ec_h3 (ec20782_7070_1_61 L t p Y D x2211 (ec20782_7070_1_51 L t p Y x22121 (ec20782_7070_1_52 L t p Y x221221 (ec20782_7070_1_49 L t p (ec20782_7070_1_42 L t p x22122211 x22122212) x2212222)))) (ec20782_7070_1_52 L t p Y x2221 (ec20782_7070_1_49 L t p (ec20782_7070_1_42 L t p x222211 x222212) x22222)))))))))) (ec20782_7070_1_73 L t p Y D (ec20782_7070_1_84 L t p Y D (ec20782_7070_1_90 L t p Y D (ec20782_7070_1_112 L t p Y ec_h0 D ec_h3 (ec20782_7070_1_38 L t (ec20782_7070_1_34 t x111 x112) x12) (ec20782_7070_1_110 L t p Y ec_h0 D ec_h3 (ec20782_7070_1_18 t D (ec20782_7070_1_34 t x2111 x2112) x212) (ec20782_7070_1_109 L t p Y ec_h0 D ec_h3 (ec20782_7070_1_61 L t p Y D x2211 (ec20782_7070_1_51 L t p Y x22121 (ec20782_7070_1_52 L t p Y x221221 (ec20782_7070_1_49 L t p (ec20782_7070_1_42 L t p x22122211 x22122212) x2212222)))) (ec20782_7070_1_52 L t p Y x2221 (ec20782_7070_1_49 L t p (ec20782_7070_1_42 L t p x222211 x222212) x22222)))))))))))) ↦ OAI.NumberTheory.Transcendence.Shared.Einstein.sndEq (@OAI.NumberTheory.Transcendence.CurvePeriods.Bridge.K₁ L p Y) (@OAI.NumberTheory.Transcendence.CurvePeriods.Bridge.Tiles.Deck L t p) (ec20782_7070_1_356 L t p Y x221221 x22122211 x22122212 x2212222) (ec20782_7070_1_357 L t p Y x2221 x222211 x222212 x22222) (ec20782_7070_1_372 L t p Y ec_h0 D ec_h3 x111 x112 x12 x2111 x2112 x212 x2211 x22121 x221221 x22122211 x22122212 x2212222 x2221 x222211 x222212 x22222 h)

theorem ec20782_7070_1_374 :
    ∀ (L : Nat) (t : OAI.NumberTheory.Transcendence.CurvePeriods.Bridge.Tiles) (p : OAI.NumberTheory.Transcendence.CurvePeriods.Pace L) (Y : Type) (ec_h0 : Fintype Y) (D : Type) (ec_h3 : Fintype D) (x111 : OAI.NumberTheory.Transcendence.CurvePeriods.Bridge.Tiles.D t) (x112 : OAI.NumberTheory.Transcendence.CurvePeriods.Bridge.Tiles.P t) (x12 : OAI.NumberTheory.Transcendence.CurvePeriods.Bridge.Tiles.Rest t L) (x2111 : OAI.NumberTheory.Transcendence.CurvePeriods.Bridge.Tiles.D t) (x2112 : OAI.NumberTheory.Transcendence.CurvePeriods.Bridge.Tiles.P t) (x212 x2211 : D) (x22121 : OAI.NumberTheory.Transcendence.CurvePeriods.Bridge.Tiles.Rest t L) (x221221 : @OAI.NumberTheory.Transcendence.CurvePeriods.Bridge.K₁ L p Y) (x22122211 : OAI.NumberTheory.Transcendence.CurvePeriods.Bridge.Tiles.P t) (x22122212 : @OAI.NumberTheory.Transcendence.CurvePeriods.Bridge.Buffer L p) (x2212222 : OAI.NumberTheory.Transcendence.CurvePeriods.Bridge.Tiles.Tracks t L) (x2221 : @OAI.NumberTheory.Transcendence.CurvePeriods.Bridge.K₁ L p Y) (x222211 : OAI.NumberTheory.Transcendence.CurvePeriods.Bridge.Tiles.P t) (x222212 : @OAI.NumberTheory.Transcendence.CurvePeriods.Bridge.Buffer L p) (x22222 : OAI.NumberTheory.Transcendence.CurvePeriods.Bridge.Tiles.Tracks t L), And (ec20782_7070_1_6 t (ec20782_7070_1_41 L t (ec20782_7070_1_89 L t p Y D (ec20782_7070_1_112 L t p Y ec_h0 D ec_h3 (ec20782_7070_1_38 L t (ec20782_7070_1_34 t x111 x112) x12) (ec20782_7070_1_110 L t p Y ec_h0 D ec_h3 (ec20782_7070_1_18 t D (ec20782_7070_1_34 t x2111 x2112) x212) (ec20782_7070_1_109 L t p Y ec_h0 D ec_h3 (ec20782_7070_1_61 L t p Y D x2211 (ec20782_7070_1_51 L t p Y x22121 (ec20782_7070_1_52 L t p Y x221221 (ec20782_7070_1_49 L t p (ec20782_7070_1_42 L t p x22122211 x22122212) x2212222)))) (ec20782_7070_1_52 L t p Y x2221 (ec20782_7070_1_49 L t p (ec20782_7070_1_42 L t p x222211 x222212) x22222))))))) (ec20782_7070_1_19 t D (ec20782_7070_1_85 L t p Y D (ec20782_7070_1_90 L t p Y D (ec20782_7070_1_112 L t p Y ec_h0 D ec_h3 (ec20782_7070_1_38 L t (ec20782_7070_1_34 t x111 x112) x12) (ec20782_7070_1_110 L t p Y ec_h0 D ec_h3 (ec20782_7070_1_18 t D (ec20782_7070_1_34 t x2111 x2112) x212) (ec20782_7070_1_109 L t p Y ec_h0 D ec_h3 (ec20782_7070_1_61 L t p Y D x2211 (ec20782_7070_1_51 L t p Y x22121 (ec20782_7070_1_52 L t p Y x221221 (ec20782_7070_1_49 L t p (ec20782_7070_1_42 L t p x22122211 x22122212) x2212222)))) (ec20782_7070_1_52 L t p Y x2221 (ec20782_7070_1_49 L t p (ec20782_7070_1_42 L t p x222211 x222212) x22222))))))))) (And (ec20782_7070_1_16 L t (ec20782_7070_1_44 L t (ec20782_7070_1_89 L t p Y D (ec20782_7070_1_112 L t p Y ec_h0 D ec_h3 (ec20782_7070_1_38 L t (ec20782_7070_1_34 t x111 x112) x12) (ec20782_7070_1_110 L t p Y ec_h0 D ec_h3 (ec20782_7070_1_18 t D (ec20782_7070_1_34 t x2111 x2112) x212) (ec20782_7070_1_109 L t p Y ec_h0 D ec_h3 (ec20782_7070_1_61 L t p Y D x2211 (ec20782_7070_1_51 L t p Y x22121 (ec20782_7070_1_52 L t p Y x221221 (ec20782_7070_1_49 L t p (ec20782_7070_1_42 L t p x22122211 x22122212) x2212222)))) (ec20782_7070_1_52 L t p Y x2221 (ec20782_7070_1_49 L t p (ec20782_7070_1_42 L t p x222211 x222212) x22222))))))) (ec20782_7070_1_53 L t p Y (ec20782_7070_1_59 L t p Y D (ec20782_7070_1_70 L t p Y D (ec20782_7070_1_84 L t p Y D (ec20782_7070_1_90 L t p Y D (ec20782_7070_1_112 L t p Y ec_h0 D ec_h3 (ec20782_7070_1_38 L t (ec20782_7070_1_34 t x111 x112) x12) (ec20782_7070_1_110 L t p Y ec_h0 D ec_h3 (ec20782_7070_1_18 t D (ec20782_7070_1_34 t x2111 x2112) x212) (ec20782_7070_1_109 L t p Y ec_h0 D ec_h3 (ec20782_7070_1_61 L t p Y D x2211 (ec20782_7070_1_51 L t p Y x22121 (ec20782_7070_1_52 L t p Y x221221 (ec20782_7070_1_49 L t p (ec20782_7070_1_42 L t p x22122211 x22122212) x2212222)))) (ec20782_7070_1_52 L t p Y x2221 (ec20782_7070_1_49 L t p (ec20782_7070_1_42 L t p x222211 x222212) x22222))))))))))) (And (@Eq D (ec20782_7070_1_20 t D (ec20782_7070_1_85 L t p Y D (ec20782_7070_1_90 L t p Y D (ec20782_7070_1_112 L t p Y ec_h0 D ec_h3 (ec20782_7070_1_38 L t (ec20782_7070_1_34 t x111 x112) x12) (ec20782_7070_1_110 L t p Y ec_h0 D ec_h3 (ec20782_7070_1_18 t D (ec20782_7070_1_34 t x2111 x2112) x212) (ec20782_7070_1_109 L t p Y ec_h0 D ec_h3 (ec20782_7070_1_61 L t p Y D x2211 (ec20782_7070_1_51 L t p Y x22121 (ec20782_7070_1_52 L t p Y x221221 (ec20782_7070_1_49 L t p (ec20782_7070_1_42 L t p x22122211 x22122212) x2212222)))) (ec20782_7070_1_52 L t p Y x2221 (ec20782_7070_1_49 L t p (ec20782_7070_1_42 L t p x222211 x222212) x22222)))))))) (ec20782_7070_1_60 L t p Y D (ec20782_7070_1_70 L t p Y D (ec20782_7070_1_84 L t p Y D (ec20782_7070_1_90 L t p Y D (ec20782_7070_1_112 L t p Y ec_h0 D ec_h3 (ec20782_7070_1_38 L t (ec20782_7070_1_34 t x111 x112) x12) (ec20782_7070_1_110 L t p Y ec_h0 D ec_h3 (ec20782_7070_1_18 t D (ec20782_7070_1_34 t x2111 x2112) x212) (ec20782_7070_1_109 L t p Y ec_h0 D ec_h3 (ec20782_7070_1_61 L t p Y D x2211 (ec20782_7070_1_51 L t p Y x22121 (ec20782_7070_1_52 L t p Y x221221 (ec20782_7070_1_49 L t p (ec20782_7070_1_42 L t p x22122211 x22122212) x2212222)))) (ec20782_7070_1_52 L t p Y x2221 (ec20782_7070_1_49 L t p (ec20782_7070_1_42 L t p x222211 x222212) x22222)))))))))) (ec20782_7070_1_45 L t p Y (ec20782_7070_1_54 L t p Y (ec20782_7070_1_59 L t p Y D (ec20782_7070_1_70 L t p Y D (ec20782_7070_1_84 L t p Y D (ec20782_7070_1_90 L t p Y D (ec20782_7070_1_112 L t p Y ec_h0 D ec_h3 (ec20782_7070_1_38 L t (ec20782_7070_1_34 t x111 x112) x12) (ec20782_7070_1_110 L t p Y ec_h0 D ec_h3 (ec20782_7070_1_18 t D (ec20782_7070_1_34 t x2111 x2112) x212) (ec20782_7070_1_109 L t p Y ec_h0 D ec_h3 (ec20782_7070_1_61 L t p Y D x2211 (ec20782_7070_1_51 L t p Y x22121 (ec20782_7070_1_52 L t p Y x221221 (ec20782_7070_1_49 L t p (ec20782_7070_1_42 L t p x22122211 x22122212) x2212222)))) (ec20782_7070_1_52 L t p Y x2221 (ec20782_7070_1_49 L t p (ec20782_7070_1_42 L t p x222211 x222212) x22222)))))))))) (ec20782_7070_1_73 L t p Y D (ec20782_7070_1_84 L t p Y D (ec20782_7070_1_90 L t p Y D (ec20782_7070_1_112 L t p Y ec_h0 D ec_h3 (ec20782_7070_1_38 L t (ec20782_7070_1_34 t x111 x112) x12) (ec20782_7070_1_110 L t p Y ec_h0 D ec_h3 (ec20782_7070_1_18 t D (ec20782_7070_1_34 t x2111 x2112) x212) (ec20782_7070_1_109 L t p Y ec_h0 D ec_h3 (ec20782_7070_1_61 L t p Y D x2211 (ec20782_7070_1_51 L t p Y x22121 (ec20782_7070_1_52 L t p Y x221221 (ec20782_7070_1_49 L t p (ec20782_7070_1_42 L t p x22122211 x22122212) x2212222)))) (ec20782_7070_1_52 L t p Y x2221 (ec20782_7070_1_49 L t p (ec20782_7070_1_42 L t p x222211 x222212) x22222))))))))))) → @Eq (@OAI.NumberTheory.Transcendence.CurvePeriods.Bridge.Tiles.Head L t p) (@Prod.fst (@OAI.NumberTheory.Transcendence.CurvePeriods.Bridge.Tiles.Head L t p) (OAI.NumberTheory.Transcendence.CurvePeriods.Bridge.Tiles.Tracks t L) (ec20782_7070_1_350 L t p x22122211 x22122212 x2212222)) (@Prod.fst (@OAI.NumberTheory.Transcendence.CurvePeriods.Bridge.Tiles.Head L t p) (OAI.NumberTheory.Transcendence.CurvePeriods.Bridge.Tiles.Tracks t L) (ec20782_7070_1_352 L t p x222211 x222212 x22222)) :=
  fun (L : Nat) (t : OAI.NumberTheory.Transcendence.CurvePeriods.Bridge.Tiles) (p : OAI.NumberTheory.Transcendence.CurvePeriods.Pace L) (Y : Type) (ec_h0 : Fintype Y) (D : Type) (ec_h3 : Fintype D) (x111 : OAI.NumberTheory.Transcendence.CurvePeriods.Bridge.Tiles.D t) (x112 : OAI.NumberTheory.Transcendence.CurvePeriods.Bridge.Tiles.P t) (x12 : OAI.NumberTheory.Transcendence.CurvePeriods.Bridge.Tiles.Rest t L) (x2111 : OAI.NumberTheory.Transcendence.CurvePeriods.Bridge.Tiles.D t) (x2112 : OAI.NumberTheory.Transcendence.CurvePeriods.Bridge.Tiles.P t) (x212 x2211 : D) (x22121 : OAI.NumberTheory.Transcendence.CurvePeriods.Bridge.Tiles.Rest t L) (x221221 : @OAI.NumberTheory.Transcendence.CurvePeriods.Bridge.K₁ L p Y) (x22122211 : OAI.NumberTheory.Transcendence.CurvePeriods.Bridge.Tiles.P t) (x22122212 : @OAI.NumberTheory.Transcendence.CurvePeriods.Bridge.Buffer L p) (x2212222 : OAI.NumberTheory.Transcendence.CurvePeriods.Bridge.Tiles.Tracks t L) (x2221 : @OAI.NumberTheory.Transcendence.CurvePeriods.Bridge.K₁ L p Y) (x222211 : OAI.NumberTheory.Transcendence.CurvePeriods.Bridge.Tiles.P t) (x222212 : @OAI.NumberTheory.Transcendence.CurvePeriods.Bridge.Buffer L p) (x22222 : OAI.NumberTheory.Transcendence.CurvePeriods.Bridge.Tiles.Tracks t L) (h : And (ec20782_7070_1_6 t (ec20782_7070_1_41 L t (ec20782_7070_1_89 L t p Y D (ec20782_7070_1_112 L t p Y ec_h0 D ec_h3 (ec20782_7070_1_38 L t (ec20782_7070_1_34 t x111 x112) x12) (ec20782_7070_1_110 L t p Y ec_h0 D ec_h3 (ec20782_7070_1_18 t D (ec20782_7070_1_34 t x2111 x2112) x212) (ec20782_7070_1_109 L t p Y ec_h0 D ec_h3 (ec20782_7070_1_61 L t p Y D x2211 (ec20782_7070_1_51 L t p Y x22121 (ec20782_7070_1_52 L t p Y x221221 (ec20782_7070_1_49 L t p (ec20782_7070_1_42 L t p x22122211 x22122212) x2212222)))) (ec20782_7070_1_52 L t p Y x2221 (ec20782_7070_1_49 L t p (ec20782_7070_1_42 L t p x222211 x222212) x22222))))))) (ec20782_7070_1_19 t D (ec20782_7070_1_85 L t p Y D (ec20782_7070_1_90 L t p Y D (ec20782_7070_1_112 L t p Y ec_h0 D ec_h3 (ec20782_7070_1_38 L t (ec20782_7070_1_34 t x111 x112) x12) (ec20782_7070_1_110 L t p Y ec_h0 D ec_h3 (ec20782_7070_1_18 t D (ec20782_7070_1_34 t x2111 x2112) x212) (ec20782_7070_1_109 L t p Y ec_h0 D ec_h3 (ec20782_7070_1_61 L t p Y D x2211 (ec20782_7070_1_51 L t p Y x22121 (ec20782_7070_1_52 L t p Y x221221 (ec20782_7070_1_49 L t p (ec20782_7070_1_42 L t p x22122211 x22122212) x2212222)))) (ec20782_7070_1_52 L t p Y x2221 (ec20782_7070_1_49 L t p (ec20782_7070_1_42 L t p x222211 x222212) x22222))))))))) (And (ec20782_7070_1_16 L t (ec20782_7070_1_44 L t (ec20782_7070_1_89 L t p Y D (ec20782_7070_1_112 L t p Y ec_h0 D ec_h3 (ec20782_7070_1_38 L t (ec20782_7070_1_34 t x111 x112) x12) (ec20782_7070_1_110 L t p Y ec_h0 D ec_h3 (ec20782_7070_1_18 t D (ec20782_7070_1_34 t x2111 x2112) x212) (ec20782_7070_1_109 L t p Y ec_h0 D ec_h3 (ec20782_7070_1_61 L t p Y D x2211 (ec20782_7070_1_51 L t p Y x22121 (ec20782_7070_1_52 L t p Y x221221 (ec20782_7070_1_49 L t p (ec20782_7070_1_42 L t p x22122211 x22122212) x2212222)))) (ec20782_7070_1_52 L t p Y x2221 (ec20782_7070_1_49 L t p (ec20782_7070_1_42 L t p x222211 x222212) x22222))))))) (ec20782_7070_1_53 L t p Y (ec20782_7070_1_59 L t p Y D (ec20782_7070_1_70 L t p Y D (ec20782_7070_1_84 L t p Y D (ec20782_7070_1_90 L t p Y D (ec20782_7070_1_112 L t p Y ec_h0 D ec_h3 (ec20782_7070_1_38 L t (ec20782_7070_1_34 t x111 x112) x12) (ec20782_7070_1_110 L t p Y ec_h0 D ec_h3 (ec20782_7070_1_18 t D (ec20782_7070_1_34 t x2111 x2112) x212) (ec20782_7070_1_109 L t p Y ec_h0 D ec_h3 (ec20782_7070_1_61 L t p Y D x2211 (ec20782_7070_1_51 L t p Y x22121 (ec20782_7070_1_52 L t p Y x221221 (ec20782_7070_1_49 L t p (ec20782_7070_1_42 L t p x22122211 x22122212) x2212222)))) (ec20782_7070_1_52 L t p Y x2221 (ec20782_7070_1_49 L t p (ec20782_7070_1_42 L t p x222211 x222212) x22222))))))))))) (And (@Eq D (ec20782_7070_1_20 t D (ec20782_7070_1_85 L t p Y D (ec20782_7070_1_90 L t p Y D (ec20782_7070_1_112 L t p Y ec_h0 D ec_h3 (ec20782_7070_1_38 L t (ec20782_7070_1_34 t x111 x112) x12) (ec20782_7070_1_110 L t p Y ec_h0 D ec_h3 (ec20782_7070_1_18 t D (ec20782_7070_1_34 t x2111 x2112) x212) (ec20782_7070_1_109 L t p Y ec_h0 D ec_h3 (ec20782_7070_1_61 L t p Y D x2211 (ec20782_7070_1_51 L t p Y x22121 (ec20782_7070_1_52 L t p Y x221221 (ec20782_7070_1_49 L t p (ec20782_7070_1_42 L t p x22122211 x22122212) x2212222)))) (ec20782_7070_1_52 L t p Y x2221 (ec20782_7070_1_49 L t p (ec20782_7070_1_42 L t p x222211 x222212) x22222)))))))) (ec20782_7070_1_60 L t p Y D (ec20782_7070_1_70 L t p Y D (ec20782_7070_1_84 L t p Y D (ec20782_7070_1_90 L t p Y D (ec20782_7070_1_112 L t p Y ec_h0 D ec_h3 (ec20782_7070_1_38 L t (ec20782_7070_1_34 t x111 x112) x12) (ec20782_7070_1_110 L t p Y ec_h0 D ec_h3 (ec20782_7070_1_18 t D (ec20782_7070_1_34 t x2111 x2112) x212) (ec20782_7070_1_109 L t p Y ec_h0 D ec_h3 (ec20782_7070_1_61 L t p Y D x2211 (ec20782_7070_1_51 L t p Y x22121 (ec20782_7070_1_52 L t p Y x221221 (ec20782_7070_1_49 L t p (ec20782_7070_1_42 L t p x22122211 x22122212) x2212222)))) (ec20782_7070_1_52 L t p Y x2221 (ec20782_7070_1_49 L t p (ec20782_7070_1_42 L t p x222211 x222212) x22222)))))))))) (ec20782_7070_1_45 L t p Y (ec20782_7070_1_54 L t p Y (ec20782_7070_1_59 L t p Y D (ec20782_7070_1_70 L t p Y D (ec20782_7070_1_84 L t p Y D (ec20782_7070_1_90 L t p Y D (ec20782_7070_1_112 L t p Y ec_h0 D ec_h3 (ec20782_7070_1_38 L t (ec20782_7070_1_34 t x111 x112) x12) (ec20782_7070_1_110 L t p Y ec_h0 D ec_h3 (ec20782_7070_1_18 t D (ec20782_7070_1_34 t x2111 x2112) x212) (ec20782_7070_1_109 L t p Y ec_h0 D ec_h3 (ec20782_7070_1_61 L t p Y D x2211 (ec20782_7070_1_51 L t p Y x22121 (ec20782_7070_1_52 L t p Y x221221 (ec20782_7070_1_49 L t p (ec20782_7070_1_42 L t p x22122211 x22122212) x2212222)))) (ec20782_7070_1_52 L t p Y x2221 (ec20782_7070_1_49 L t p (ec20782_7070_1_42 L t p x222211 x222212) x22222)))))))))) (ec20782_7070_1_73 L t p Y D (ec20782_7070_1_84 L t p Y D (ec20782_7070_1_90 L t p Y D (ec20782_7070_1_112 L t p Y ec_h0 D ec_h3 (ec20782_7070_1_38 L t (ec20782_7070_1_34 t x111 x112) x12) (ec20782_7070_1_110 L t p Y ec_h0 D ec_h3 (ec20782_7070_1_18 t D (ec20782_7070_1_34 t x2111 x2112) x212) (ec20782_7070_1_109 L t p Y ec_h0 D ec_h3 (ec20782_7070_1_61 L t p Y D x2211 (ec20782_7070_1_51 L t p Y x22121 (ec20782_7070_1_52 L t p Y x221221 (ec20782_7070_1_49 L t p (ec20782_7070_1_42 L t p x22122211 x22122212) x2212222)))) (ec20782_7070_1_52 L t p Y x2221 (ec20782_7070_1_49 L t p (ec20782_7070_1_42 L t p x222211 x222212) x22222)))))))))))) ↦ OAI.NumberTheory.Transcendence.Shared.Einstein.fstEq (@OAI.NumberTheory.Transcendence.CurvePeriods.Bridge.Tiles.Head L t p) (OAI.NumberTheory.Transcendence.CurvePeriods.Bridge.Tiles.Tracks t L) (ec20782_7070_1_350 L t p x22122211 x22122212 x2212222) (ec20782_7070_1_352 L t p x222211 x222212 x22222) (ec20782_7070_1_373 L t p Y ec_h0 D ec_h3 x111 x112 x12 x2111 x2112 x212 x2211 x22121 x221221 x22122211 x22122212 x2212222 x2221 x222211 x222212 x22222 h)

@[reducible] noncomputable def ec20782_7070_1_536 :
    (L : Nat) → (t : OAI.NumberTheory.Transcendence.CurvePeriods.Bridge.Tiles) → (p : OAI.NumberTheory.Transcendence.CurvePeriods.Pace L) → (Y : Type) → (ec_h0 : Fintype Y) → (D : Type) → (ec_h3 : Fintype D) → (x111 : OAI.NumberTheory.Transcendence.CurvePeriods.Bridge.Tiles.D t) → (x112 : OAI.NumberTheory.Transcendence.CurvePeriods.Bridge.Tiles.P t) → (x12 : OAI.NumberTheory.Transcendence.CurvePeriods.Bridge.Tiles.Rest t L) → (x2111 : OAI.NumberTheory.Transcendence.CurvePeriods.Bridge.Tiles.D t) → (x2112 : OAI.NumberTheory.Transcendence.CurvePeriods.Bridge.Tiles.P t) → (x212 x2211 : D) → (x22121 : OAI.NumberTheory.Transcendence.CurvePeriods.Bridge.Tiles.Rest t L) → (x221221 : @OAI.NumberTheory.Transcendence.CurvePeriods.Bridge.K₁ L p Y) → (x22122211 : OAI.NumberTheory.Transcendence.CurvePeriods.Bridge.Tiles.P t) → (x22122212 : @OAI.NumberTheory.Transcendence.CurvePeriods.Bridge.Buffer L p) → (x2212222 : OAI.NumberTheory.Transcendence.CurvePeriods.Bridge.Tiles.Tracks t L) → (x2221 : @OAI.NumberTheory.Transcendence.CurvePeriods.Bridge.K₁ L p Y) → (x222211 : OAI.NumberTheory.Transcendence.CurvePeriods.Bridge.Tiles.P t) → (x222212 : @OAI.NumberTheory.Transcendence.CurvePeriods.Bridge.Buffer L p) → (x22222 : OAI.NumberTheory.Transcendence.CurvePeriods.Bridge.Tiles.Tracks t L) → (x : @OAI.NumberTheory.Transcendence.CurvePeriods.Bridge.K₀ L p Y) → (h : And (ec20782_7070_1_6 t (ec20782_7070_1_41 L t (ec20782_7070_1_89 L t p Y D (ec20782_7070_1_112 L t p Y ec_h0 D ec_h3 (ec20782_7070_1_38 L t (ec20782_7070_1_34 t x111 x112) x12) (ec20782_7070_1_110 L t p Y ec_h0 D ec_h3 (ec20782_7070_1_18 t D (ec20782_7070_1_34 t x2111 x2112) x212) (ec20782_7070_1_109 L t p Y ec_h0 D ec_h3 (ec20782_7070_1_61 L t p Y D x2211 (ec20782_7070_1_51 L t p Y x22121 (ec20782_7070_1_52 L t p Y x221221 (ec20782_7070_1_49 L t p (ec20782_7070_1_42 L t p x22122211 x22122212) x2212222)))) (ec20782_7070_1_52 L t p Y x2221 (ec20782_7070_1_49 L t p (ec20782_7070_1_42 L t p x222211 x222212) x22222))))))) (ec20782_7070_1_19 t D (ec20782_7070_1_85 L t p Y D (ec20782_7070_1_90 L t p Y D (ec20782_7070_1_112 L t p Y ec_h0 D ec_h3 (ec20782_7070_1_38 L t (ec20782_7070_1_34 t x111 x112) x12) (ec20782_7070_1_110 L t p Y ec_h0 D ec_h3 (ec20782_7070_1_18 t D (ec20782_7070_1_34 t x2111 x2112) x212) (ec20782_7070_1_109 L t p Y ec_h0 D ec_h3 (ec20782_7070_1_61 L t p Y D x2211 (ec20782_7070_1_51 L t p Y x22121 (ec20782_7070_1_52 L t p Y x221221 (ec20782_7070_1_49 L t p (ec20782_7070_1_42 L t p x22122211 x22122212) x2212222)))) (ec20782_7070_1_52 L t p Y x2221 (ec20782_7070_1_49 L t p (ec20782_7070_1_42 L t p x222211 x222212) x22222))))))))) (And (ec20782_7070_1_16 L t (ec20782_7070_1_44 L t (ec20782_7070_1_89 L t p Y D (ec20782_7070_1_112 L t p Y ec_h0 D ec_h3 (ec20782_7070_1_38 L t (ec20782_7070_1_34 t x111 x112) x12) (ec20782_7070_1_110 L t p Y ec_h0 D ec_h3 (ec20782_7070_1_18 t D (ec20782_7070_1_34 t x2111 x2112) x212) (ec20782_7070_1_109 L t p Y ec_h0 D ec_h3 (ec20782_7070_1_61 L t p Y D x2211 (ec20782_7070_1_51 L t p Y x22121 (ec20782_7070_1_52 L t p Y x221221 (ec20782_7070_1_49 L t p (ec20782_7070_1_42 L t p x22122211 x22122212) x2212222)))) (ec20782_7070_1_52 L t p Y x2221 (ec20782_7070_1_49 L t p (ec20782_7070_1_42 L t p x222211 x222212) x22222))))))) (ec20782_7070_1_53 L t p Y (ec20782_7070_1_59 L t p Y D (ec20782_7070_1_70 L t p Y D (ec20782_7070_1_84 L t p Y D (ec20782_7070_1_90 L t p Y D (ec20782_7070_1_112 L t p Y ec_h0 D ec_h3 (ec20782_7070_1_38 L t (ec20782_7070_1_34 t x111 x112) x12) (ec20782_7070_1_110 L t p Y ec_h0 D ec_h3 (ec20782_7070_1_18 t D (ec20782_7070_1_34 t x2111 x2112) x212) (ec20782_7070_1_109 L t p Y ec_h0 D ec_h3 (ec20782_7070_1_61 L t p Y D x2211 (ec20782_7070_1_51 L t p Y x22121 (ec20782_7070_1_52 L t p Y x221221 (ec20782_7070_1_49 L t p (ec20782_7070_1_42 L t p x22122211 x22122212) x2212222)))) (ec20782_7070_1_52 L t p Y x2221 (ec20782_7070_1_49 L t p (ec20782_7070_1_42 L t p x222211 x222212) x22222))))))))))) (And (@Eq D (ec20782_7070_1_20 t D (ec20782_7070_1_85 L t p Y D (ec20782_7070_1_90 L t p Y D (ec20782_7070_1_112 L t p Y ec_h0 D ec_h3 (ec20782_7070_1_38 L t (ec20782_7070_1_34 t x111 x112) x12) (ec20782_7070_1_110 L t p Y ec_h0 D ec_h3 (ec20782_7070_1_18 t D (ec20782_7070_1_34 t x2111 x2112) x212) (ec20782_7070_1_109 L t p Y ec_h0 D ec_h3 (ec20782_7070_1_61 L t p Y D x2211 (ec20782_7070_1_51 L t p Y x22121 (ec20782_7070_1_52 L t p Y x221221 (ec20782_7070_1_49 L t p (ec20782_7070_1_42 L t p x22122211 x22122212) x2212222)))) (ec20782_7070_1_52 L t p Y x2221 (ec20782_7070_1_49 L t p (ec20782_7070_1_42 L t p x222211 x222212) x22222)))))))) (ec20782_7070_1_60 L t p Y D (ec20782_7070_1_70 L t p Y D (ec20782_7070_1_84 L t p Y D (ec20782_7070_1_90 L t p Y D (ec20782_7070_1_112 L t p Y ec_h0 D ec_h3 (ec20782_7070_1_38 L t (ec20782_7070_1_34 t x111 x112) x12) (ec20782_7070_1_110 L t p Y ec_h0 D ec_h3 (ec20782_7070_1_18 t D (ec20782_7070_1_34 t x2111 x2112) x212) (ec20782_7070_1_109 L t p Y ec_h0 D ec_h3 (ec20782_7070_1_61 L t p Y D x2211 (ec20782_7070_1_51 L t p Y x22121 (ec20782_7070_1_52 L t p Y x221221 (ec20782_7070_1_49 L t p (ec20782_7070_1_42 L t p x22122211 x22122212) x2212222)))) (ec20782_7070_1_52 L t p Y x2221 (ec20782_7070_1_49 L t p (ec20782_7070_1_42 L t p x222211 x222212) x22222)))))))))) (ec20782_7070_1_45 L t p Y (ec20782_7070_1_54 L t p Y (ec20782_7070_1_59 L t p Y D (ec20782_7070_1_70 L t p Y D (ec20782_7070_1_84 L t p Y D (ec20782_7070_1_90 L t p Y D (ec20782_7070_1_112 L t p Y ec_h0 D ec_h3 (ec20782_7070_1_38 L t (ec20782_7070_1_34 t x111 x112) x12) (ec20782_7070_1_110 L t p Y ec_h0 D ec_h3 (ec20782_7070_1_18 t D (ec20782_7070_1_34 t x2111 x2112) x212) (ec20782_7070_1_109 L t p Y ec_h0 D ec_h3 (ec20782_7070_1_61 L t p Y D x2211 (ec20782_7070_1_51 L t p Y x22121 (ec20782_7070_1_52 L t p Y x221221 (ec20782_7070_1_49 L t p (ec20782_7070_1_42 L t p x22122211 x22122212) x2212222)))) (ec20782_7070_1_52 L t p Y x2221 (ec20782_7070_1_49 L t p (ec20782_7070_1_42 L t p x222211 x222212) x22222)))))))))) (ec20782_7070_1_73 L t p Y D (ec20782_7070_1_84 L t p Y D (ec20782_7070_1_90 L t p Y D (ec20782_7070_1_112 L t p Y ec_h0 D ec_h3 (ec20782_7070_1_38 L t (ec20782_7070_1_34 t x111 x112) x12) (ec20782_7070_1_110 L t p Y ec_h0 D ec_h3 (ec20782_7070_1_18 t D (ec20782_7070_1_34 t x2111 x2112) x212) (ec20782_7070_1_109 L t p Y ec_h0 D ec_h3 (ec20782_7070_1_61 L t p Y D x2211 (ec20782_7070_1_51 L t p Y x22121 (ec20782_7070_1_52 L t p Y x221221 (ec20782_7070_1_49 L t p (ec20782_7070_1_42 L t p x22122211 x22122212) x2212222)))) (ec20782_7070_1_52 L t p Y x2221 (ec20782_7070_1_49 L t p (ec20782_7070_1_42 L t p x222211 x222212) x22222)))))))))))) → (h_1 : ec20782_7070_1_4 t x112 x2112) → (h_2 : ec20782_7070_1_302 L t x12 x22121) → (h_3 : @Eq D x212 x2211) → (h_4 : ec20782_7070_1_316 L p Y x221221 x2221) → (h_5 : ec20782_7070_1_4 t x22122211 x222211) → (h_6 : ec20782_7070_1_300 L p x22122212 x222212) → (h_7 : ec20782_7070_1_298 L t x2212222 x22222) → ec20782_7070_1_424 L t p Y ec_h0 D ec_h3 (ec20782_7070_1_425 L t p Y ec_h0 D ec_h3 (ec20782_7070_1_525 L t p Y ec_h0 D ec_h3 x112 x12 x2111 x2112 x212 x2211 x22121 x221221 x22122211 x22122212 x2212222 x2221 x222211 x222212 x22222 x111) (@Prod.mk (@Subtype Unit (ec20782_7070_1_532 L t p Y ec_h0 D ec_h3 x112 x12 x2111 x2112 x212 x2211 x22121 x221221 x22122211 x22122212 x2212222 x2221 x222211 x222212 x22222 x111)) (Prod (Prod (Prod Unit (ec20782_7070_1_29 L p Y (ec20782_7070_1_47 L p Y))) Unit) Unit) (@Subtype.mk Unit (ec20782_7070_1_532 L t p Y ec_h0 D ec_h3 x112 x12 x2111 x2112 x212 x2211 x22121 x221221 x22122211 x22122212 x2212222 x2221 x222211 x222212 x22222 x111) Unit.unit (@And.intro (ec20782_7070_1_6 t (ec20782_7070_1_522 t x112 x111) (ec20782_7070_1_523 t x2111 x2112)) (And (ec20782_7070_1_521 L t x12 x22121) (And (@Eq D x212 x2211) (ec20782_7070_1_524 L t p Y (ec20782_7070_1_427 L t p Y x221221 x22122211 x22122212 x2212222) (ec20782_7070_1_428 L t p Y x2221 x222211 x222212 x22222)))) (@ec20782_7070_1_26 t (ec20782_7070_1_522 t x112 x111) (ec20782_7070_1_523 t x2111 x2112) (OAI.NumberTheory.Transcendence.Shared.Einstein.fstEq (OAI.NumberTheory.Transcendence.CurvePeriods.Bridge.Tiles.D t) (OAI.NumberTheory.Transcendence.CurvePeriods.Bridge.Tiles.P t) (ec20782_7070_1_312 t x111 x112) (ec20782_7070_1_315 t x2111 x2112) (ec20782_7070_1_362 L t p Y ec_h0 D ec_h3 x111 x112 x12 x2111 x2112 x212 x2211 x22121 x221221 x22122211 x22122212 x2212222 x2221 x222211 x222212 x22222 h)) h_1) (ec20782_7070_1_437 L t p Y D x12 x212 x2211 x22121 x221221 x22122211 x22122212 x2212222 x2221 x222211 x222212 x22222 h_2 h_3 h_4 h_5 h_6 h_7))) (ec20782_7070_1_398 L p Y x))) :=
  fun (L : Nat) (t : OAI.NumberTheory.Transcendence.CurvePeriods.Bridge.Tiles) (p : OAI.NumberTheory.Transcendence.CurvePeriods.Pace L) (Y : Type) (ec_h0 : Fintype Y) (D : Type) (ec_h3 : Fintype D) (x111 : OAI.NumberTheory.Transcendence.CurvePeriods.Bridge.Tiles.D t) (x112 : OAI.NumberTheory.Transcendence.CurvePeriods.Bridge.Tiles.P t) (x12 : OAI.NumberTheory.Transcendence.CurvePeriods.Bridge.Tiles.Rest t L) (x2111 : OAI.NumberTheory.Transcendence.CurvePeriods.Bridge.Tiles.D t) (x2112 : OAI.NumberTheory.Transcendence.CurvePeriods.Bridge.Tiles.P t) (x212 x2211 : D) (x22121 : OAI.NumberTheory.Transcendence.CurvePeriods.Bridge.Tiles.Rest t L) (x221221 : @OAI.NumberTheory.Transcendence.CurvePeriods.Bridge.K₁ L p Y) (x22122211 : OAI.NumberTheory.Transcendence.CurvePeriods.Bridge.Tiles.P t) (x22122212 : @OAI.NumberTheory.Transcendence.CurvePeriods.Bridge.Buffer L p) (x2212222 : OAI.NumberTheory.Transcendence.CurvePeriods.Bridge.Tiles.Tracks t L) (x2221 : @OAI.NumberTheory.Transcendence.CurvePeriods.Bridge.K₁ L p Y) (x222211 : OAI.NumberTheory.Transcendence.CurvePeriods.Bridge.Tiles.P t) (x222212 : @OAI.NumberTheory.Transcendence.CurvePeriods.Bridge.Buffer L p) (x22222 : OAI.NumberTheory.Transcendence.CurvePeriods.Bridge.Tiles.Tracks t L) (x : @OAI.NumberTheory.Transcendence.CurvePeriods.Bridge.K₀ L p Y) (h : And (ec20782_7070_1_6 t (ec20782_7070_1_41 L t (ec20782_7070_1_89 L t p Y D (ec20782_7070_1_112 L t p Y ec_h0 D ec_h3 (ec20782_7070_1_38 L t (ec20782_7070_1_34 t x111 x112) x12) (ec20782_7070_1_110 L t p Y ec_h0 D ec_h3 (ec20782_7070_1_18 t D (ec20782_7070_1_34 t x2111 x2112) x212) (ec20782_7070_1_109 L t p Y ec_h0 D ec_h3 (ec20782_7070_1_61 L t p Y D x2211 (ec20782_7070_1_51 L t p Y x22121 (ec20782_7070_1_52 L t p Y x221221 (ec20782_7070_1_49 L t p (ec20782_7070_1_42 L t p x22122211 x22122212) x2212222)))) (ec20782_7070_1_52 L t p Y x2221 (ec20782_7070_1_49 L t p (ec20782_7070_1_42 L t p x222211 x222212) x22222))))))) (ec20782_7070_1_19 t D (ec20782_7070_1_85 L t p Y D (ec20782_7070_1_90 L t p Y D (ec20782_7070_1_112 L t p Y ec_h0 D ec_h3 (ec20782_7070_1_38 L t (ec20782_7070_1_34 t x111 x112) x12) (ec20782_7070_1_110 L t p Y ec_h0 D ec_h3 (ec20782_7070_1_18 t D (ec20782_7070_1_34 t x2111 x2112) x212) (ec20782_7070_1_109 L t p Y ec_h0 D ec_h3 (ec20782_7070_1_61 L t p Y D x2211 (ec20782_7070_1_51 L t p Y x22121 (ec20782_7070_1_52 L t p Y x221221 (ec20782_7070_1_49 L t p (ec20782_7070_1_42 L t p x22122211 x22122212) x2212222)))) (ec20782_7070_1_52 L t p Y x2221 (ec20782_7070_1_49 L t p (ec20782_7070_1_42 L t p x222211 x222212) x22222))))))))) (And (ec20782_7070_1_16 L t (ec20782_7070_1_44 L t (ec20782_7070_1_89 L t p Y D (ec20782_7070_1_112 L t p Y ec_h0 D ec_h3 (ec20782_7070_1_38 L t (ec20782_7070_1_34 t x111 x112) x12) (ec20782_7070_1_110 L t p Y ec_h0 D ec_h3 (ec20782_7070_1_18 t D (ec20782_7070_1_34 t x2111 x2112) x212) (ec20782_7070_1_109 L t p Y ec_h0 D ec_h3 (ec20782_7070_1_61 L t p Y D x2211 (ec20782_7070_1_51 L t p Y x22121 (ec20782_7070_1_52 L t p Y x221221 (ec20782_7070_1_49 L t p (ec20782_7070_1_42 L t p x22122211 x22122212) x2212222)))) (ec20782_7070_1_52 L t p Y x2221 (ec20782_7070_1_49 L t p (ec20782_7070_1_42 L t p x222211 x222212) x22222))))))) (ec20782_7070_1_53 L t p Y (ec20782_7070_1_59 L t p Y D (ec20782_7070_1_70 L t p Y D (ec20782_7070_1_84 L t p Y D (ec20782_7070_1_90 L t p Y D (ec20782_7070_1_112 L t p Y ec_h0 D ec_h3 (ec20782_7070_1_38 L t (ec20782_7070_1_34 t x111 x112) x12) (ec20782_7070_1_110 L t p Y ec_h0 D ec_h3 (ec20782_7070_1_18 t D (ec20782_7070_1_34 t x2111 x2112) x212) (ec20782_7070_1_109 L t p Y ec_h0 D ec_h3 (ec20782_7070_1_61 L t p Y D x2211 (ec20782_7070_1_51 L t p Y x22121 (ec20782_7070_1_52 L t p Y x221221 (ec20782_7070_1_49 L t p (ec20782_7070_1_42 L t p x22122211 x22122212) x2212222)))) (ec20782_7070_1_52 L t p Y x2221 (ec20782_7070_1_49 L t p (ec20782_7070_1_42 L t p x222211 x222212) x22222))))))))))) (And (@Eq D (ec20782_7070_1_20 t D (ec20782_7070_1_85 L t p Y D (ec20782_7070_1_90 L t p Y D (ec20782_7070_1_112 L t p Y ec_h0 D ec_h3 (ec20782_7070_1_38 L t (ec20782_7070_1_34 t x111 x112) x12) (ec20782_7070_1_110 L t p Y ec_h0 D ec_h3 (ec20782_7070_1_18 t D (ec20782_7070_1_34 t x2111 x2112) x212) (ec20782_7070_1_109 L t p Y ec_h0 D ec_h3 (ec20782_7070_1_61 L t p Y D x2211 (ec20782_7070_1_51 L t p Y x22121 (ec20782_7070_1_52 L t p Y x221221 (ec20782_7070_1_49 L t p (ec20782_7070_1_42 L t p x22122211 x22122212) x2212222)))) (ec20782_7070_1_52 L t p Y x2221 (ec20782_7070_1_49 L t p (ec20782_7070_1_42 L t p x222211 x222212) x22222)))))))) (ec20782_7070_1_60 L t p Y D (ec20782_7070_1_70 L t p Y D (ec20782_7070_1_84 L t p Y D (ec20782_7070_1_90 L t p Y D (ec20782_7070_1_112 L t p Y ec_h0 D ec_h3 (ec20782_7070_1_38 L t (ec20782_7070_1_34 t x111 x112) x12) (ec20782_7070_1_110 L t p Y ec_h0 D ec_h3 (ec20782_7070_1_18 t D (ec20782_7070_1_34 t x2111 x2112) x212) (ec20782_7070_1_109 L t p Y ec_h0 D ec_h3 (ec20782_7070_1_61 L t p Y D x2211 (ec20782_7070_1_51 L t p Y x22121 (ec20782_7070_1_52 L t p Y x221221 (ec20782_7070_1_49 L t p (ec20782_7070_1_42 L t p x22122211 x22122212) x2212222)))) (ec20782_7070_1_52 L t p Y x2221 (ec20782_7070_1_49 L t p (ec20782_7070_1_42 L t p x222211 x222212) x22222)))))))))) (ec20782_7070_1_45 L t p Y (ec20782_7070_1_54 L t p Y (ec20782_7070_1_59 L t p Y D (ec20782_7070_1_70 L t p Y D (ec20782_7070_1_84 L t p Y D (ec20782_7070_1_90 L t p Y D (ec20782_7070_1_112 L t p Y ec_h0 D ec_h3 (ec20782_7070_1_38 L t (ec20782_7070_1_34 t x111 x112) x12) (ec20782_7070_1_110 L t p Y ec_h0 D ec_h3 (ec20782_7070_1_18 t D (ec20782_7070_1_34 t x2111 x2112) x212) (ec20782_7070_1_109 L t p Y ec_h0 D ec_h3 (ec20782_7070_1_61 L t p Y D x2211 (ec20782_7070_1_51 L t p Y x22121 (ec20782_7070_1_52 L t p Y x221221 (ec20782_7070_1_49 L t p (ec20782_7070_1_42 L t p x22122211 x22122212) x2212222)))) (ec20782_7070_1_52 L t p Y x2221 (ec20782_7070_1_49 L t p (ec20782_7070_1_42 L t p x222211 x222212) x22222)))))))))) (ec20782_7070_1_73 L t p Y D (ec20782_7070_1_84 L t p Y D (ec20782_7070_1_90 L t p Y D (ec20782_7070_1_112 L t p Y ec_h0 D ec_h3 (ec20782_7070_1_38 L t (ec20782_7070_1_34 t x111 x112) x12) (ec20782_7070_1_110 L t p Y ec_h0 D ec_h3 (ec20782_7070_1_18 t D (ec20782_7070_1_34 t x2111 x2112) x212) (ec20782_7070_1_109 L t p Y ec_h0 D ec_h3 (ec20782_7070_1_61 L t p Y D x2211 (ec20782_7070_1_51 L t p Y x22121 (ec20782_7070_1_52 L t p Y x221221 (ec20782_7070_1_49 L t p (ec20782_7070_1_42 L t p x22122211 x22122212) x2212222)))) (ec20782_7070_1_52 L t p Y x2221 (ec20782_7070_1_49 L t p (ec20782_7070_1_42 L t p x222211 x222212) x22222)))))))))))) ↦ ec20782_7070_1_535 L t p Y ec_h0 D ec_h3 x111 x112 x12 x2111 x2112 x212 x2211 x22121 x221221 x22122211 x22122212 x2212222 x2221 x222211 x222212 x22222 x (OAI.NumberTheory.Transcendence.Shared.Einstein.fstEq (OAI.NumberTheory.Transcendence.CurvePeriods.Bridge.Tiles.D t) (OAI.NumberTheory.Transcendence.CurvePeriods.Bridge.Tiles.P t) (ec20782_7070_1_312 t x111 x112) (ec20782_7070_1_315 t x2111 x2112) (ec20782_7070_1_362 L t p Y ec_h0 D ec_h3 x111 x112 x12 x2111 x2112 x212 x2211 x22121 x221221 x22122211 x22122212 x2212222 x2221 x222211 x222212 x22222 h))

@[reducible] noncomputable def ec20782_7070_1_537 :
    (L : Nat) → (t : OAI.NumberTheory.Transcendence.CurvePeriods.Bridge.Tiles) → (p : OAI.NumberTheory.Transcendence.CurvePeriods.Pace L) → (Y : Type) → (ec_h0 : Fintype Y) → (D : Type) → (ec_h3 : Fintype D) → (x111 : OAI.NumberTheory.Transcendence.CurvePeriods.Bridge.Tiles.D t) → (x112 : OAI.NumberTheory.Transcendence.CurvePeriods.Bridge.Tiles.P t) → (x12 : OAI.NumberTheory.Transcendence.CurvePeriods.Bridge.Tiles.Rest t L) → (x2111 : OAI.NumberTheory.Transcendence.CurvePeriods.Bridge.Tiles.D t) → (x2112 : OAI.NumberTheory.Transcendence.CurvePeriods.Bridge.Tiles.P t) → (x212 x2211 : D) → (x22121 : OAI.NumberTheory.Transcendence.CurvePeriods.Bridge.Tiles.Rest t L) → (x221221 : @OAI.NumberTheory.Transcendence.CurvePeriods.Bridge.K₁ L p Y) → (x22122211 : OAI.NumberTheory.Transcendence.CurvePeriods.Bridge.Tiles.P t) → (x22122212 : @OAI.NumberTheory.Transcendence.CurvePeriods.Bridge.Buffer L p) → (x2212222 : OAI.NumberTheory.Transcendence.CurvePeriods.Bridge.Tiles.Tracks t L) → (x2221 : @OAI.NumberTheory.Transcendence.CurvePeriods.Bridge.K₁ L p Y) → (x222211 : OAI.NumberTheory.Transcendence.CurvePeriods.Bridge.Tiles.P t) → (x222212 : @OAI.NumberTheory.Transcendence.CurvePeriods.Bridge.Buffer L p) → (x22222 : OAI.NumberTheory.Transcendence.CurvePeriods.Bridge.Tiles.Tracks t L) → (x : @OAI.NumberTheory.Transcendence.CurvePeriods.Bridge.K₀ L p Y) → (h : And (ec20782_7070_1_6 t (ec20782_7070_1_41 L t (ec20782_7070_1_89 L t p Y D (ec20782_7070_1_112 L t p Y ec_h0 D ec_h3 (ec20782_7070_1_38 L t (ec20782_7070_1_34 t x111 x112) x12) (ec20782_7070_1_110 L t p Y ec_h0 D ec_h3 (ec20782_7070_1_18 t D (ec20782_7070_1_34 t x2111 x2112) x212) (ec20782_7070_1_109 L t p Y ec_h0 D ec_h3 (ec20782_7070_1_61 L t p Y D x2211 (ec20782_7070_1_51 L t p Y x22121 (ec20782_7070_1_52 L t p Y x221221 (ec20782_7070_1_49 L t p (ec20782_7070_1_42 L t p x22122211 x22122212) x2212222)))) (ec20782_7070_1_52 L t p Y x2221 (ec20782_7070_1_49 L t p (ec20782_7070_1_42 L t p x222211 x222212) x22222))))))) (ec20782_7070_1_19 t D (ec20782_7070_1_85 L t p Y D (ec20782_7070_1_90 L t p Y D (ec20782_7070_1_112 L t p Y ec_h0 D ec_h3 (ec20782_7070_1_38 L t (ec20782_7070_1_34 t x111 x112) x12) (ec20782_7070_1_110 L t p Y ec_h0 D ec_h3 (ec20782_7070_1_18 t D (ec20782_7070_1_34 t x2111 x2112) x212) (ec20782_7070_1_109 L t p Y ec_h0 D ec_h3 (ec20782_7070_1_61 L t p Y D x2211 (ec20782_7070_1_51 L t p Y x22121 (ec20782_7070_1_52 L t p Y x221221 (ec20782_7070_1_49 L t p (ec20782_7070_1_42 L t p x22122211 x22122212) x2212222)))) (ec20782_7070_1_52 L t p Y x2221 (ec20782_7070_1_49 L t p (ec20782_7070_1_42 L t p x222211 x222212) x22222))))))))) (And (ec20782_7070_1_16 L t (ec20782_7070_1_44 L t (ec20782_7070_1_89 L t p Y D (ec20782_7070_1_112 L t p Y ec_h0 D ec_h3 (ec20782_7070_1_38 L t (ec20782_7070_1_34 t x111 x112) x12) (ec20782_7070_1_110 L t p Y ec_h0 D ec_h3 (ec20782_7070_1_18 t D (ec20782_7070_1_34 t x2111 x2112) x212) (ec20782_7070_1_109 L t p Y ec_h0 D ec_h3 (ec20782_7070_1_61 L t p Y D x2211 (ec20782_7070_1_51 L t p Y x22121 (ec20782_7070_1_52 L t p Y x221221 (ec20782_7070_1_49 L t p (ec20782_7070_1_42 L t p x22122211 x22122212) x2212222)))) (ec20782_7070_1_52 L t p Y x2221 (ec20782_7070_1_49 L t p (ec20782_7070_1_42 L t p x222211 x222212) x22222))))))) (ec20782_7070_1_53 L t p Y (ec20782_7070_1_59 L t p Y D (ec20782_7070_1_70 L t p Y D (ec20782_7070_1_84 L t p Y D (ec20782_7070_1_90 L t p Y D (ec20782_7070_1_112 L t p Y ec_h0 D ec_h3 (ec20782_7070_1_38 L t (ec20782_7070_1_34 t x111 x112) x12) (ec20782_7070_1_110 L t p Y ec_h0 D ec_h3 (ec20782_7070_1_18 t D (ec20782_7070_1_34 t x2111 x2112) x212) (ec20782_7070_1_109 L t p Y ec_h0 D ec_h3 (ec20782_7070_1_61 L t p Y D x2211 (ec20782_7070_1_51 L t p Y x22121 (ec20782_7070_1_52 L t p Y x221221 (ec20782_7070_1_49 L t p (ec20782_7070_1_42 L t p x22122211 x22122212) x2212222)))) (ec20782_7070_1_52 L t p Y x2221 (ec20782_7070_1_49 L t p (ec20782_7070_1_42 L t p x222211 x222212) x22222))))))))))) (And (@Eq D (ec20782_7070_1_20 t D (ec20782_7070_1_85 L t p Y D (ec20782_7070_1_90 L t p Y D (ec20782_7070_1_112 L t p Y ec_h0 D ec_h3 (ec20782_7070_1_38 L t (ec20782_7070_1_34 t x111 x112) x12) (ec20782_7070_1_110 L t p Y ec_h0 D ec_h3 (ec20782_7070_1_18 t D (ec20782_7070_1_34 t x2111 x2112) x212) (ec20782_7070_1_109 L t p Y ec_h0 D ec_h3 (ec20782_7070_1_61 L t p Y D x2211 (ec20782_7070_1_51 L t p Y x22121 (ec20782_7070_1_52 L t p Y x221221 (ec20782_7070_1_49 L t p (ec20782_7070_1_42 L t p x22122211 x22122212) x2212222)))) (ec20782_7070_1_52 L t p Y x2221 (ec20782_7070_1_49 L t p (ec20782_7070_1_42 L t p x222211 x222212) x22222)))))))) (ec20782_7070_1_60 L t p Y D (ec20782_7070_1_70 L t p Y D (ec20782_7070_1_84 L t p Y D (ec20782_7070_1_90 L t p Y D (ec20782_7070_1_112 L t p Y ec_h0 D ec_h3 (ec20782_7070_1_38 L t (ec20782_7070_1_34 t x111 x112) x12) (ec20782_7070_1_110 L t p Y ec_h0 D ec_h3 (ec20782_7070_1_18 t D (ec20782_7070_1_34 t x2111 x2112) x212) (ec20782_7070_1_109 L t p Y ec_h0 D ec_h3 (ec20782_7070_1_61 L t p Y D x2211 (ec20782_7070_1_51 L t p Y x22121 (ec20782_7070_1_52 L t p Y x221221 (ec20782_7070_1_49 L t p (ec20782_7070_1_42 L t p x22122211 x22122212) x2212222)))) (ec20782_7070_1_52 L t p Y x2221 (ec20782_7070_1_49 L t p (ec20782_7070_1_42 L t p x222211 x222212) x22222)))))))))) (ec20782_7070_1_45 L t p Y (ec20782_7070_1_54 L t p Y (ec20782_7070_1_59 L t p Y D (ec20782_7070_1_70 L t p Y D (ec20782_7070_1_84 L t p Y D (ec20782_7070_1_90 L t p Y D (ec20782_7070_1_112 L t p Y ec_h0 D ec_h3 (ec20782_7070_1_38 L t (ec20782_7070_1_34 t x111 x112) x12) (ec20782_7070_1_110 L t p Y ec_h0 D ec_h3 (ec20782_7070_1_18 t D (ec20782_7070_1_34 t x2111 x2112) x212) (ec20782_7070_1_109 L t p Y ec_h0 D ec_h3 (ec20782_7070_1_61 L t p Y D x2211 (ec20782_7070_1_51 L t p Y x22121 (ec20782_7070_1_52 L t p Y x221221 (ec20782_7070_1_49 L t p (ec20782_7070_1_42 L t p x22122211 x22122212) x2212222)))) (ec20782_7070_1_52 L t p Y x2221 (ec20782_7070_1_49 L t p (ec20782_7070_1_42 L t p x222211 x222212) x22222)))))))))) (ec20782_7070_1_73 L t p Y D (ec20782_7070_1_84 L t p Y D (ec20782_7070_1_90 L t p Y D (ec20782_7070_1_112 L t p Y ec_h0 D ec_h3 (ec20782_7070_1_38 L t (ec20782_7070_1_34 t x111 x112) x12) (ec20782_7070_1_110 L t p Y ec_h0 D ec_h3 (ec20782_7070_1_18 t D (ec20782_7070_1_34 t x2111 x2112) x212) (ec20782_7070_1_109 L t p Y ec_h0 D ec_h3 (ec20782_7070_1_61 L t p Y D x2211 (ec20782_7070_1_51 L t p Y x22121 (ec20782_7070_1_52 L t p Y x221221 (ec20782_7070_1_49 L t p (ec20782_7070_1_42 L t p x22122211 x22122212) x2212222)))) (ec20782_7070_1_52 L t p Y x2221 (ec20782_7070_1_49 L t p (ec20782_7070_1_42 L t p x222211 x222212) x22222)))))))))))) → (h_1 : ec20782_7070_1_302 L t x12 x22121) → (h_2 : @Eq D x212 x2211) → (h_3 : ec20782_7070_1_316 L p Y x221221 x2221) → (h_4 : ec20782_7070_1_4 t x22122211 x222211) → (h_5 : ec20782_7070_1_300 L p x22122212 x222212) → (h_6 : ec20782_7070_1_298 L t x2212222 x22222) → ec20782_7070_1_424 L t p Y ec_h0 D ec_h3 (ec20782_7070_1_425 L t p Y ec_h0 D ec_h3 (ec20782_7070_1_525 L t p Y ec_h0 D ec_h3 x112 x12 x2111 x2112 x212 x2211 x22121 x221221 x22122211 x22122212 x2212222 x2221 x222211 x222212 x22222 x111) (@Prod.mk (@Subtype Unit (ec20782_7070_1_532 L t p Y ec_h0 D ec_h3 x112 x12 x2111 x2112 x212 x2211 x22121 x221221 x22122211 x22122212 x2212222 x2221 x222211 x222212 x22222 x111)) (Prod (Prod (Prod Unit (ec20782_7070_1_29 L p Y (ec20782_7070_1_47 L p Y))) Unit) Unit) (@Subtype.mk Unit (ec20782_7070_1_532 L t p Y ec_h0 D ec_h3 x112 x12 x2111 x2112 x212 x2211 x22121 x221221 x22122211 x22122212 x2212222 x2221 x222211 x222212 x22222 x111) Unit.unit (@And.intro (ec20782_7070_1_6 t (ec20782_7070_1_522 t x112 x111) (ec20782_7070_1_523 t x2111 x2112)) (And (ec20782_7070_1_521 L t x12 x22121) (And (@Eq D x212 x2211) (ec20782_7070_1_524 L t p Y (ec20782_7070_1_427 L t p Y x221221 x22122211 x22122212 x2212222) (ec20782_7070_1_428 L t p Y x2221 x222211 x222212 x22222)))) (@ec20782_7070_1_26 t (ec20782_7070_1_522 t x112 x111) (ec20782_7070_1_523 t x2111 x2112) (OAI.NumberTheory.Transcendence.Shared.Einstein.fstEq (OAI.NumberTheory.Transcendence.CurvePeriods.Bridge.Tiles.D t) (OAI.NumberTheory.Transcendence.CurvePeriods.Bridge.Tiles.P t) (ec20782_7070_1_312 t x111 x112) (ec20782_7070_1_315 t x2111 x2112) (ec20782_7070_1_362 L t p Y ec_h0 D ec_h3 x111 x112 x12 x2111 x2112 x212 x2211 x22121 x221221 x22122211 x22122212 x2212222 x2221 x222211 x222212 x22222 h)) (OAI.NumberTheory.Transcendence.Shared.Einstein.sndEq (OAI.NumberTheory.Transcendence.CurvePeriods.Bridge.Tiles.D t) (OAI.NumberTheory.Transcendence.CurvePeriods.Bridge.Tiles.P t) (ec20782_7070_1_312 t x111 x112) (ec20782_7070_1_315 t x2111 x2112) (ec20782_7070_1_362 L t p Y ec_h0 D ec_h3 x111 x112 x12 x2111 x2112 x212 x2211 x22121 x221221 x22122211 x22122212 x2212222 x2221 x222211 x222212 x22222 h))) (ec20782_7070_1_437 L t p Y D x12 x212 x2211 x22121 x221221 x22122211 x22122212 x2212222 x2221 x222211 x222212 x22222 h_1 h_2 h_3 h_4 h_5 h_6))) (ec20782_7070_1_398 L p Y x))) :=
  fun (L : Nat) (t : OAI.NumberTheory.Transcendence.CurvePeriods.Bridge.Tiles) (p : OAI.NumberTheory.Transcendence.CurvePeriods.Pace L) (Y : Type) (ec_h0 : Fintype Y) (D : Type) (ec_h3 : Fintype D) (x111 : OAI.NumberTheory.Transcendence.CurvePeriods.Bridge.Tiles.D t) (x112 : OAI.NumberTheory.Transcendence.CurvePeriods.Bridge.Tiles.P t) (x12 : OAI.NumberTheory.Transcendence.CurvePeriods.Bridge.Tiles.Rest t L) (x2111 : OAI.NumberTheory.Transcendence.CurvePeriods.Bridge.Tiles.D t) (x2112 : OAI.NumberTheory.Transcendence.CurvePeriods.Bridge.Tiles.P t) (x212 x2211 : D) (x22121 : OAI.NumberTheory.Transcendence.CurvePeriods.Bridge.Tiles.Rest t L) (x221221 : @OAI.NumberTheory.Transcendence.CurvePeriods.Bridge.K₁ L p Y) (x22122211 : OAI.NumberTheory.Transcendence.CurvePeriods.Bridge.Tiles.P t) (x22122212 : @OAI.NumberTheory.Transcendence.CurvePeriods.Bridge.Buffer L p) (x2212222 : OAI.NumberTheory.Transcendence.CurvePeriods.Bridge.Tiles.Tracks t L) (x2221 : @OAI.NumberTheory.Transcendence.CurvePeriods.Bridge.K₁ L p Y) (x222211 : OAI.NumberTheory.Transcendence.CurvePeriods.Bridge.Tiles.P t) (x222212 : @OAI.NumberTheory.Transcendence.CurvePeriods.Bridge.Buffer L p) (x22222 : OAI.NumberTheory.Transcendence.CurvePeriods.Bridge.Tiles.Tracks t L) (x : @OAI.NumberTheory.Transcendence.CurvePeriods.Bridge.K₀ L p Y) (h : And (ec20782_7070_1_6 t (ec20782_7070_1_41 L t (ec20782_7070_1_89 L t p Y D (ec20782_7070_1_112 L t p Y ec_h0 D ec_h3 (ec20782_7070_1_38 L t (ec20782_7070_1_34 t x111 x112) x12) (ec20782_7070_1_110 L t p Y ec_h0 D ec_h3 (ec20782_7070_1_18 t D (ec20782_7070_1_34 t x2111 x2112) x212) (ec20782_7070_1_109 L t p Y ec_h0 D ec_h3 (ec20782_7070_1_61 L t p Y D x2211 (ec20782_7070_1_51 L t p Y x22121 (ec20782_7070_1_52 L t p Y x221221 (ec20782_7070_1_49 L t p (ec20782_7070_1_42 L t p x22122211 x22122212) x2212222)))) (ec20782_7070_1_52 L t p Y x2221 (ec20782_7070_1_49 L t p (ec20782_7070_1_42 L t p x222211 x222212) x22222))))))) (ec20782_7070_1_19 t D (ec20782_7070_1_85 L t p Y D (ec20782_7070_1_90 L t p Y D (ec20782_7070_1_112 L t p Y ec_h0 D ec_h3 (ec20782_7070_1_38 L t (ec20782_7070_1_34 t x111 x112) x12) (ec20782_7070_1_110 L t p Y ec_h0 D ec_h3 (ec20782_7070_1_18 t D (ec20782_7070_1_34 t x2111 x2112) x212) (ec20782_7070_1_109 L t p Y ec_h0 D ec_h3 (ec20782_7070_1_61 L t p Y D x2211 (ec20782_7070_1_51 L t p Y x22121 (ec20782_7070_1_52 L t p Y x221221 (ec20782_7070_1_49 L t p (ec20782_7070_1_42 L t p x22122211 x22122212) x2212222)))) (ec20782_7070_1_52 L t p Y x2221 (ec20782_7070_1_49 L t p (ec20782_7070_1_42 L t p x222211 x222212) x22222))))))))) (And (ec20782_7070_1_16 L t (ec20782_7070_1_44 L t (ec20782_7070_1_89 L t p Y D (ec20782_7070_1_112 L t p Y ec_h0 D ec_h3 (ec20782_7070_1_38 L t (ec20782_7070_1_34 t x111 x112) x12) (ec20782_7070_1_110 L t p Y ec_h0 D ec_h3 (ec20782_7070_1_18 t D (ec20782_7070_1_34 t x2111 x2112) x212) (ec20782_7070_1_109 L t p Y ec_h0 D ec_h3 (ec20782_7070_1_61 L t p Y D x2211 (ec20782_7070_1_51 L t p Y x22121 (ec20782_7070_1_52 L t p Y x221221 (ec20782_7070_1_49 L t p (ec20782_7070_1_42 L t p x22122211 x22122212) x2212222)))) (ec20782_7070_1_52 L t p Y x2221 (ec20782_7070_1_49 L t p (ec20782_7070_1_42 L t p x222211 x222212) x22222))))))) (ec20782_7070_1_53 L t p Y (ec20782_7070_1_59 L t p Y D (ec20782_7070_1_70 L t p Y D (ec20782_7070_1_84 L t p Y D (ec20782_7070_1_90 L t p Y D (ec20782_7070_1_112 L t p Y ec_h0 D ec_h3 (ec20782_7070_1_38 L t (ec20782_7070_1_34 t x111 x112) x12) (ec20782_7070_1_110 L t p Y ec_h0 D ec_h3 (ec20782_7070_1_18 t D (ec20782_7070_1_34 t x2111 x2112) x212) (ec20782_7070_1_109 L t p Y ec_h0 D ec_h3 (ec20782_7070_1_61 L t p Y D x2211 (ec20782_7070_1_51 L t p Y x22121 (ec20782_7070_1_52 L t p Y x221221 (ec20782_7070_1_49 L t p (ec20782_7070_1_42 L t p x22122211 x22122212) x2212222)))) (ec20782_7070_1_52 L t p Y x2221 (ec20782_7070_1_49 L t p (ec20782_7070_1_42 L t p x222211 x222212) x22222))))))))))) (And (@Eq D (ec20782_7070_1_20 t D (ec20782_7070_1_85 L t p Y D (ec20782_7070_1_90 L t p Y D (ec20782_7070_1_112 L t p Y ec_h0 D ec_h3 (ec20782_7070_1_38 L t (ec20782_7070_1_34 t x111 x112) x12) (ec20782_7070_1_110 L t p Y ec_h0 D ec_h3 (ec20782_7070_1_18 t D (ec20782_7070_1_34 t x2111 x2112) x212) (ec20782_7070_1_109 L t p Y ec_h0 D ec_h3 (ec20782_7070_1_61 L t p Y D x2211 (ec20782_7070_1_51 L t p Y x22121 (ec20782_7070_1_52 L t p Y x221221 (ec20782_7070_1_49 L t p (ec20782_7070_1_42 L t p x22122211 x22122212) x2212222)))) (ec20782_7070_1_52 L t p Y x2221 (ec20782_7070_1_49 L t p (ec20782_7070_1_42 L t p x222211 x222212) x22222)))))))) (ec20782_7070_1_60 L t p Y D (ec20782_7070_1_70 L t p Y D (ec20782_7070_1_84 L t p Y D (ec20782_7070_1_90 L t p Y D (ec20782_7070_1_112 L t p Y ec_h0 D ec_h3 (ec20782_7070_1_38 L t (ec20782_7070_1_34 t x111 x112) x12) (ec20782_7070_1_110 L t p Y ec_h0 D ec_h3 (ec20782_7070_1_18 t D (ec20782_7070_1_34 t x2111 x2112) x212) (ec20782_7070_1_109 L t p Y ec_h0 D ec_h3 (ec20782_7070_1_61 L t p Y D x2211 (ec20782_7070_1_51 L t p Y x22121 (ec20782_7070_1_52 L t p Y x221221 (ec20782_7070_1_49 L t p (ec20782_7070_1_42 L t p x22122211 x22122212) x2212222)))) (ec20782_7070_1_52 L t p Y x2221 (ec20782_7070_1_49 L t p (ec20782_7070_1_42 L t p x222211 x222212) x22222)))))))))) (ec20782_7070_1_45 L t p Y (ec20782_7070_1_54 L t p Y (ec20782_7070_1_59 L t p Y D (ec20782_7070_1_70 L t p Y D (ec20782_7070_1_84 L t p Y D (ec20782_7070_1_90 L t p Y D (ec20782_7070_1_112 L t p Y ec_h0 D ec_h3 (ec20782_7070_1_38 L t (ec20782_7070_1_34 t x111 x112) x12) (ec20782_7070_1_110 L t p Y ec_h0 D ec_h3 (ec20782_7070_1_18 t D (ec20782_7070_1_34 t x2111 x2112) x212) (ec20782_7070_1_109 L t p Y ec_h0 D ec_h3 (ec20782_7070_1_61 L t p Y D x2211 (ec20782_7070_1_51 L t p Y x22121 (ec20782_7070_1_52 L t p Y x221221 (ec20782_7070_1_49 L t p (ec20782_7070_1_42 L t p x22122211 x22122212) x2212222)))) (ec20782_7070_1_52 L t p Y x2221 (ec20782_7070_1_49 L t p (ec20782_7070_1_42 L t p x222211 x222212) x22222)))))))))) (ec20782_7070_1_73 L t p Y D (ec20782_7070_1_84 L t p Y D (ec20782_7070_1_90 L t p Y D (ec20782_7070_1_112 L t p Y ec_h0 D ec_h3 (ec20782_7070_1_38 L t (ec20782_7070_1_34 t x111 x112) x12) (ec20782_7070_1_110 L t p Y ec_h0 D ec_h3 (ec20782_7070_1_18 t D (ec20782_7070_1_34 t x2111 x2112) x212) (ec20782_7070_1_109 L t p Y ec_h0 D ec_h3 (ec20782_7070_1_61 L t p Y D x2211 (ec20782_7070_1_51 L t p Y x22121 (ec20782_7070_1_52 L t p Y x221221 (ec20782_7070_1_49 L t p (ec20782_7070_1_42 L t p x22122211 x22122212) x2212222)))) (ec20782_7070_1_52 L t p Y x2221 (ec20782_7070_1_49 L t p (ec20782_7070_1_42 L t p x222211 x222212) x22222)))))))))))) ↦ ec20782_7070_1_536 L t p Y ec_h0 D ec_h3 x111 x112 x12 x2111 x2112 x212 x2211 x22121 x221221 x22122211 x22122212 x2212222 x2221 x222211 x222212 x22222 x h (OAI.NumberTheory.Transcendence.Shared.Einstein.sndEq (OAI.NumberTheory.Transcendence.CurvePeriods.Bridge.Tiles.D t) (OAI.NumberTheory.Transcendence.CurvePeriods.Bridge.Tiles.P t) (ec20782_7070_1_312 t x111 x112) (ec20782_7070_1_315 t x2111 x2112) (ec20782_7070_1_362 L t p Y ec_h0 D ec_h3 x111 x112 x12 x2111 x2112 x212 x2211 x22121 x221221 x22122211 x22122212 x2212222 x2221 x222211 x222212 x22222 h))

@[reducible] noncomputable def ec20782_7070_1_538 :
    (L : Nat) → (t : OAI.NumberTheory.Transcendence.CurvePeriods.Bridge.Tiles) → (p : OAI.NumberTheory.Transcendence.CurvePeriods.Pace L) → (Y : Type) → (ec_h0 : Fintype Y) → (D : Type) → (ec_h3 : Fintype D) → (x111 : OAI.NumberTheory.Transcendence.CurvePeriods.Bridge.Tiles.D t) → (x112 : OAI.NumberTheory.Transcendence.CurvePeriods.Bridge.Tiles.P t) → (x12 : OAI.NumberTheory.Transcendence.CurvePeriods.Bridge.Tiles.Rest t L) → (x2111 : OAI.NumberTheory.Transcendence.CurvePeriods.Bridge.Tiles.D t) → (x2112 : OAI.NumberTheory.Transcendence.CurvePeriods.Bridge.Tiles.P t) → (x212 x2211 : D) → (x22121 : OAI.NumberTheory.Transcendence.CurvePeriods.Bridge.Tiles.Rest t L) → (x221221 : @OAI.NumberTheory.Transcendence.CurvePeriods.Bridge.K₁ L p Y) → (x22122211 : OAI.NumberTheory.Transcendence.CurvePeriods.Bridge.Tiles.P t) → (x22122212 : @OAI.NumberTheory.Transcendence.CurvePeriods.Bridge.Buffer L p) → (x2212222 : OAI.NumberTheory.Transcendence.CurvePeriods.Bridge.Tiles.Tracks t L) → (x2221 : @OAI.NumberTheory.Transcendence.CurvePeriods.Bridge.K₁ L p Y) → (x222211 : OAI.NumberTheory.Transcendence.CurvePeriods.Bridge.Tiles.P t) → (x222212 : @OAI.NumberTheory.Transcendence.CurvePeriods.Bridge.Buffer L p) → (x22222 : OAI.NumberTheory.Transcendence.CurvePeriods.Bridge.Tiles.Tracks t L) → (x : @OAI.NumberTheory.Transcendence.CurvePeriods.Bridge.K₀ L p Y) → (h : And (ec20782_7070_1_6 t (ec20782_7070_1_41 L t (ec20782_7070_1_89 L t p Y D (ec20782_7070_1_112 L t p Y ec_h0 D ec_h3 (ec20782_7070_1_38 L t (ec20782_7070_1_34 t x111 x112) x12) (ec20782_7070_1_110 L t p Y ec_h0 D ec_h3 (ec20782_7070_1_18 t D (ec20782_7070_1_34 t x2111 x2112) x212) (ec20782_7070_1_109 L t p Y ec_h0 D ec_h3 (ec20782_7070_1_61 L t p Y D x2211 (ec20782_7070_1_51 L t p Y x22121 (ec20782_7070_1_52 L t p Y x221221 (ec20782_7070_1_49 L t p (ec20782_7070_1_42 L t p x22122211 x22122212) x2212222)))) (ec20782_7070_1_52 L t p Y x2221 (ec20782_7070_1_49 L t p (ec20782_7070_1_42 L t p x222211 x222212) x22222))))))) (ec20782_7070_1_19 t D (ec20782_7070_1_85 L t p Y D (ec20782_7070_1_90 L t p Y D (ec20782_7070_1_112 L t p Y ec_h0 D ec_h3 (ec20782_7070_1_38 L t (ec20782_7070_1_34 t x111 x112) x12) (ec20782_7070_1_110 L t p Y ec_h0 D ec_h3 (ec20782_7070_1_18 t D (ec20782_7070_1_34 t x2111 x2112) x212) (ec20782_7070_1_109 L t p Y ec_h0 D ec_h3 (ec20782_7070_1_61 L t p Y D x2211 (ec20782_7070_1_51 L t p Y x22121 (ec20782_7070_1_52 L t p Y x221221 (ec20782_7070_1_49 L t p (ec20782_7070_1_42 L t p x22122211 x22122212) x2212222)))) (ec20782_7070_1_52 L t p Y x2221 (ec20782_7070_1_49 L t p (ec20782_7070_1_42 L t p x222211 x222212) x22222))))))))) (And (ec20782_7070_1_16 L t (ec20782_7070_1_44 L t (ec20782_7070_1_89 L t p Y D (ec20782_7070_1_112 L t p Y ec_h0 D ec_h3 (ec20782_7070_1_38 L t (ec20782_7070_1_34 t x111 x112) x12) (ec20782_7070_1_110 L t p Y ec_h0 D ec_h3 (ec20782_7070_1_18 t D (ec20782_7070_1_34 t x2111 x2112) x212) (ec20782_7070_1_109 L t p Y ec_h0 D ec_h3 (ec20782_7070_1_61 L t p Y D x2211 (ec20782_7070_1_51 L t p Y x22121 (ec20782_7070_1_52 L t p Y x221221 (ec20782_7070_1_49 L t p (ec20782_7070_1_42 L t p x22122211 x22122212) x2212222)))) (ec20782_7070_1_52 L t p Y x2221 (ec20782_7070_1_49 L t p (ec20782_7070_1_42 L t p x222211 x222212) x22222))))))) (ec20782_7070_1_53 L t p Y (ec20782_7070_1_59 L t p Y D (ec20782_7070_1_70 L t p Y D (ec20782_7070_1_84 L t p Y D (ec20782_7070_1_90 L t p Y D (ec20782_7070_1_112 L t p Y ec_h0 D ec_h3 (ec20782_7070_1_38 L t (ec20782_7070_1_34 t x111 x112) x12) (ec20782_7070_1_110 L t p Y ec_h0 D ec_h3 (ec20782_7070_1_18 t D (ec20782_7070_1_34 t x2111 x2112) x212) (ec20782_7070_1_109 L t p Y ec_h0 D ec_h3 (ec20782_7070_1_61 L t p Y D x2211 (ec20782_7070_1_51 L t p Y x22121 (ec20782_7070_1_52 L t p Y x221221 (ec20782_7070_1_49 L t p (ec20782_7070_1_42 L t p x22122211 x22122212) x2212222)))) (ec20782_7070_1_52 L t p Y x2221 (ec20782_7070_1_49 L t p (ec20782_7070_1_42 L t p x222211 x222212) x22222))))))))))) (And (@Eq D (ec20782_7070_1_20 t D (ec20782_7070_1_85 L t p Y D (ec20782_7070_1_90 L t p Y D (ec20782_7070_1_112 L t p Y ec_h0 D ec_h3 (ec20782_7070_1_38 L t (ec20782_7070_1_34 t x111 x112) x12) (ec20782_7070_1_110 L t p Y ec_h0 D ec_h3 (ec20782_7070_1_18 t D (ec20782_7070_1_34 t x2111 x2112) x212) (ec20782_7070_1_109 L t p Y ec_h0 D ec_h3 (ec20782_7070_1_61 L t p Y D x2211 (ec20782_7070_1_51 L t p Y x22121 (ec20782_7070_1_52 L t p Y x221221 (ec20782_7070_1_49 L t p (ec20782_7070_1_42 L t p x22122211 x22122212) x2212222)))) (ec20782_7070_1_52 L t p Y x2221 (ec20782_7070_1_49 L t p (ec20782_7070_1_42 L t p x222211 x222212) x22222)))))))) (ec20782_7070_1_60 L t p Y D (ec20782_7070_1_70 L t p Y D (ec20782_7070_1_84 L t p Y D (ec20782_7070_1_90 L t p Y D (ec20782_7070_1_112 L t p Y ec_h0 D ec_h3 (ec20782_7070_1_38 L t (ec20782_7070_1_34 t x111 x112) x12) (ec20782_7070_1_110 L t p Y ec_h0 D ec_h3 (ec20782_7070_1_18 t D (ec20782_7070_1_34 t x2111 x2112) x212) (ec20782_7070_1_109 L t p Y ec_h0 D ec_h3 (ec20782_7070_1_61 L t p Y D x2211 (ec20782_7070_1_51 L t p Y x22121 (ec20782_7070_1_52 L t p Y x221221 (ec20782_7070_1_49 L t p (ec20782_7070_1_42 L t p x22122211 x22122212) x2212222)))) (ec20782_7070_1_52 L t p Y x2221 (ec20782_7070_1_49 L t p (ec20782_7070_1_42 L t p x222211 x222212) x22222)))))))))) (ec20782_7070_1_45 L t p Y (ec20782_7070_1_54 L t p Y (ec20782_7070_1_59 L t p Y D (ec20782_7070_1_70 L t p Y D (ec20782_7070_1_84 L t p Y D (ec20782_7070_1_90 L t p Y D (ec20782_7070_1_112 L t p Y ec_h0 D ec_h3 (ec20782_7070_1_38 L t (ec20782_7070_1_34 t x111 x112) x12) (ec20782_7070_1_110 L t p Y ec_h0 D ec_h3 (ec20782_7070_1_18 t D (ec20782_7070_1_34 t x2111 x2112) x212) (ec20782_7070_1_109 L t p Y ec_h0 D ec_h3 (ec20782_7070_1_61 L t p Y D x2211 (ec20782_7070_1_51 L t p Y x22121 (ec20782_7070_1_52 L t p Y x221221 (ec20782_7070_1_49 L t p (ec20782_7070_1_42 L t p x22122211 x22122212) x2212222)))) (ec20782_7070_1_52 L t p Y x2221 (ec20782_7070_1_49 L t p (ec20782_7070_1_42 L t p x222211 x222212) x22222)))))))))) (ec20782_7070_1_73 L t p Y D (ec20782_7070_1_84 L t p Y D (ec20782_7070_1_90 L t p Y D (ec20782_7070_1_112 L t p Y ec_h0 D ec_h3 (ec20782_7070_1_38 L t (ec20782_7070_1_34 t x111 x112) x12) (ec20782_7070_1_110 L t p Y ec_h0 D ec_h3 (ec20782_7070_1_18 t D (ec20782_7070_1_34 t x2111 x2112) x212) (ec20782_7070_1_109 L t p Y ec_h0 D ec_h3 (ec20782_7070_1_61 L t p Y D x2211 (ec20782_7070_1_51 L t p Y x22121 (ec20782_7070_1_52 L t p Y x221221 (ec20782_7070_1_49 L t p (ec20782_7070_1_42 L t p x22122211 x22122212) x2212222)))) (ec20782_7070_1_52 L t p Y x2221 (ec20782_7070_1_49 L t p (ec20782_7070_1_42 L t p x222211 x222212) x22222)))))))))))) → (h_1 : @Eq D x212 x2211) → (h_2 : ec20782_7070_1_316 L p Y x221221 x2221) → (h_3 : ec20782_7070_1_4 t x22122211 x222211) → (h_4 : ec20782_7070_1_300 L p x22122212 x222212) → (h_5 : ec20782_7070_1_298 L t x2212222 x22222) → ec20782_7070_1_424 L t p Y ec_h0 D ec_h3 (ec20782_7070_1_425 L t p Y ec_h0 D ec_h3 (ec20782_7070_1_525 L t p Y ec_h0 D ec_h3 x112 x12 x2111 x2112 x212 x2211 x22121 x221221 x22122211 x22122212 x2212222 x2221 x222211 x222212 x22222 x111) (@Prod.mk (@Subtype Unit (ec20782_7070_1_532 L t p Y ec_h0 D ec_h3 x112 x12 x2111 x2112 x212 x2211 x22121 x221221 x22122211 x22122212 x2212222 x2221 x222211 x222212 x22222 x111)) (Prod (Prod (Prod Unit (ec20782_7070_1_29 L p Y (ec20782_7070_1_47 L p Y))) Unit) Unit) (@Subtype.mk Unit (ec20782_7070_1_532 L t p Y ec_h0 D ec_h3 x112 x12 x2111 x2112 x212 x2211 x22121 x221221 x22122211 x22122212 x2212222 x2221 x222211 x222212 x22222 x111) Unit.unit (@And.intro (ec20782_7070_1_6 t (ec20782_7070_1_522 t x112 x111) (ec20782_7070_1_523 t x2111 x2112)) (And (ec20782_7070_1_521 L t x12 x22121) (And (@Eq D x212 x2211) (ec20782_7070_1_524 L t p Y (ec20782_7070_1_427 L t p Y x221221 x22122211 x22122212 x2212222) (ec20782_7070_1_428 L t p Y x2221 x222211 x222212 x22222)))) (@ec20782_7070_1_26 t (ec20782_7070_1_522 t x112 x111) (ec20782_7070_1_523 t x2111 x2112) (OAI.NumberTheory.Transcendence.Shared.Einstein.fstEq (OAI.NumberTheory.Transcendence.CurvePeriods.Bridge.Tiles.D t) (OAI.NumberTheory.Transcendence.CurvePeriods.Bridge.Tiles.P t) (ec20782_7070_1_312 t x111 x112) (ec20782_7070_1_315 t x2111 x2112) (ec20782_7070_1_362 L t p Y ec_h0 D ec_h3 x111 x112 x12 x2111 x2112 x212 x2211 x22121 x221221 x22122211 x22122212 x2212222 x2221 x222211 x222212 x22222 h)) (OAI.NumberTheory.Transcendence.Shared.Einstein.sndEq (OAI.NumberTheory.Transcendence.CurvePeriods.Bridge.Tiles.D t) (OAI.NumberTheory.Transcendence.CurvePeriods.Bridge.Tiles.P t) (ec20782_7070_1_312 t x111 x112) (ec20782_7070_1_315 t x2111 x2112) (ec20782_7070_1_362 L t p Y ec_h0 D ec_h3 x111 x112 x12 x2111 x2112 x212 x2211 x22121 x221221 x22122211 x22122212 x2212222 x2221 x222211 x222212 x22222 h))) (ec20782_7070_1_437 L t p Y D x12 x212 x2211 x22121 x221221 x22122211 x22122212 x2212222 x2221 x222211 x222212 x22222 (@And.left (ec20782_7070_1_302 L t x12 x22121) (And (@Eq D x212 x2211) (ec20782_7070_1_325 L t p Y (ec20782_7070_1_356 L t p Y x221221 x22122211 x22122212 x2212222) (ec20782_7070_1_357 L t p Y x2221 x222211 x222212 x22222))) (ec20782_7070_1_361 L t p Y ec_h0 D ec_h3 x111 x112 x12 x2111 x2112 x212 x2211 x22121 x221221 x22122211 x22122212 x2212222 x2221 x222211 x222212 x22222 h)) h_1 h_2 h_3 h_4 h_5))) (ec20782_7070_1_398 L p Y x))) :=
  fun (L : Nat) (t : OAI.NumberTheory.Transcendence.CurvePeriods.Bridge.Tiles) (p : OAI.NumberTheory.Transcendence.CurvePeriods.Pace L) (Y : Type) (ec_h0 : Fintype Y) (D : Type) (ec_h3 : Fintype D) (x111 : OAI.NumberTheory.Transcendence.CurvePeriods.Bridge.Tiles.D t) (x112 : OAI.NumberTheory.Transcendence.CurvePeriods.Bridge.Tiles.P t) (x12 : OAI.NumberTheory.Transcendence.CurvePeriods.Bridge.Tiles.Rest t L) (x2111 : OAI.NumberTheory.Transcendence.CurvePeriods.Bridge.Tiles.D t) (x2112 : OAI.NumberTheory.Transcendence.CurvePeriods.Bridge.Tiles.P t) (x212 x2211 : D) (x22121 : OAI.NumberTheory.Transcendence.CurvePeriods.Bridge.Tiles.Rest t L) (x221221 : @OAI.NumberTheory.Transcendence.CurvePeriods.Bridge.K₁ L p Y) (x22122211 : OAI.NumberTheory.Transcendence.CurvePeriods.Bridge.Tiles.P t) (x22122212 : @OAI.NumberTheory.Transcendence.CurvePeriods.Bridge.Buffer L p) (x2212222 : OAI.NumberTheory.Transcendence.CurvePeriods.Bridge.Tiles.Tracks t L) (x2221 : @OAI.NumberTheory.Transcendence.CurvePeriods.Bridge.K₁ L p Y) (x222211 : OAI.NumberTheory.Transcendence.CurvePeriods.Bridge.Tiles.P t) (x222212 : @OAI.NumberTheory.Transcendence.CurvePeriods.Bridge.Buffer L p) (x22222 : OAI.NumberTheory.Transcendence.CurvePeriods.Bridge.Tiles.Tracks t L) (x : @OAI.NumberTheory.Transcendence.CurvePeriods.Bridge.K₀ L p Y) (h : And (ec20782_7070_1_6 t (ec20782_7070_1_41 L t (ec20782_7070_1_89 L t p Y D (ec20782_7070_1_112 L t p Y ec_h0 D ec_h3 (ec20782_7070_1_38 L t (ec20782_7070_1_34 t x111 x112) x12) (ec20782_7070_1_110 L t p Y ec_h0 D ec_h3 (ec20782_7070_1_18 t D (ec20782_7070_1_34 t x2111 x2112) x212) (ec20782_7070_1_109 L t p Y ec_h0 D ec_h3 (ec20782_7070_1_61 L t p Y D x2211 (ec20782_7070_1_51 L t p Y x22121 (ec20782_7070_1_52 L t p Y x221221 (ec20782_7070_1_49 L t p (ec20782_7070_1_42 L t p x22122211 x22122212) x2212222)))) (ec20782_7070_1_52 L t p Y x2221 (ec20782_7070_1_49 L t p (ec20782_7070_1_42 L t p x222211 x222212) x22222))))))) (ec20782_7070_1_19 t D (ec20782_7070_1_85 L t p Y D (ec20782_7070_1_90 L t p Y D (ec20782_7070_1_112 L t p Y ec_h0 D ec_h3 (ec20782_7070_1_38 L t (ec20782_7070_1_34 t x111 x112) x12) (ec20782_7070_1_110 L t p Y ec_h0 D ec_h3 (ec20782_7070_1_18 t D (ec20782_7070_1_34 t x2111 x2112) x212) (ec20782_7070_1_109 L t p Y ec_h0 D ec_h3 (ec20782_7070_1_61 L t p Y D x2211 (ec20782_7070_1_51 L t p Y x22121 (ec20782_7070_1_52 L t p Y x221221 (ec20782_7070_1_49 L t p (ec20782_7070_1_42 L t p x22122211 x22122212) x2212222)))) (ec20782_7070_1_52 L t p Y x2221 (ec20782_7070_1_49 L t p (ec20782_7070_1_42 L t p x222211 x222212) x22222))))))))) (And (ec20782_7070_1_16 L t (ec20782_7070_1_44 L t (ec20782_7070_1_89 L t p Y D (ec20782_7070_1_112 L t p Y ec_h0 D ec_h3 (ec20782_7070_1_38 L t (ec20782_7070_1_34 t x111 x112) x12) (ec20782_7070_1_110 L t p Y ec_h0 D ec_h3 (ec20782_7070_1_18 t D (ec20782_7070_1_34 t x2111 x2112) x212) (ec20782_7070_1_109 L t p Y ec_h0 D ec_h3 (ec20782_7070_1_61 L t p Y D x2211 (ec20782_7070_1_51 L t p Y x22121 (ec20782_7070_1_52 L t p Y x221221 (ec20782_7070_1_49 L t p (ec20782_7070_1_42 L t p x22122211 x22122212) x2212222)))) (ec20782_7070_1_52 L t p Y x2221 (ec20782_7070_1_49 L t p (ec20782_7070_1_42 L t p x222211 x222212) x22222))))))) (ec20782_7070_1_53 L t p Y (ec20782_7070_1_59 L t p Y D (ec20782_7070_1_70 L t p Y D (ec20782_7070_1_84 L t p Y D (ec20782_7070_1_90 L t p Y D (ec20782_7070_1_112 L t p Y ec_h0 D ec_h3 (ec20782_7070_1_38 L t (ec20782_7070_1_34 t x111 x112) x12) (ec20782_7070_1_110 L t p Y ec_h0 D ec_h3 (ec20782_7070_1_18 t D (ec20782_7070_1_34 t x2111 x2112) x212) (ec20782_7070_1_109 L t p Y ec_h0 D ec_h3 (ec20782_7070_1_61 L t p Y D x2211 (ec20782_7070_1_51 L t p Y x22121 (ec20782_7070_1_52 L t p Y x221221 (ec20782_7070_1_49 L t p (ec20782_7070_1_42 L t p x22122211 x22122212) x2212222)))) (ec20782_7070_1_52 L t p Y x2221 (ec20782_7070_1_49 L t p (ec20782_7070_1_42 L t p x222211 x222212) x22222))))))))))) (And (@Eq D (ec20782_7070_1_20 t D (ec20782_7070_1_85 L t p Y D (ec20782_7070_1_90 L t p Y D (ec20782_7070_1_112 L t p Y ec_h0 D ec_h3 (ec20782_7070_1_38 L t (ec20782_7070_1_34 t x111 x112) x12) (ec20782_7070_1_110 L t p Y ec_h0 D ec_h3 (ec20782_7070_1_18 t D (ec20782_7070_1_34 t x2111 x2112) x212) (ec20782_7070_1_109 L t p Y ec_h0 D ec_h3 (ec20782_7070_1_61 L t p Y D x2211 (ec20782_7070_1_51 L t p Y x22121 (ec20782_7070_1_52 L t p Y x221221 (ec20782_7070_1_49 L t p (ec20782_7070_1_42 L t p x22122211 x22122212) x2212222)))) (ec20782_7070_1_52 L t p Y x2221 (ec20782_7070_1_49 L t p (ec20782_7070_1_42 L t p x222211 x222212) x22222)))))))) (ec20782_7070_1_60 L t p Y D (ec20782_7070_1_70 L t p Y D (ec20782_7070_1_84 L t p Y D (ec20782_7070_1_90 L t p Y D (ec20782_7070_1_112 L t p Y ec_h0 D ec_h3 (ec20782_7070_1_38 L t (ec20782_7070_1_34 t x111 x112) x12) (ec20782_7070_1_110 L t p Y ec_h0 D ec_h3 (ec20782_7070_1_18 t D (ec20782_7070_1_34 t x2111 x2112) x212) (ec20782_7070_1_109 L t p Y ec_h0 D ec_h3 (ec20782_7070_1_61 L t p Y D x2211 (ec20782_7070_1_51 L t p Y x22121 (ec20782_7070_1_52 L t p Y x221221 (ec20782_7070_1_49 L t p (ec20782_7070_1_42 L t p x22122211 x22122212) x2212222)))) (ec20782_7070_1_52 L t p Y x2221 (ec20782_7070_1_49 L t p (ec20782_7070_1_42 L t p x222211 x222212) x22222)))))))))) (ec20782_7070_1_45 L t p Y (ec20782_7070_1_54 L t p Y (ec20782_7070_1_59 L t p Y D (ec20782_7070_1_70 L t p Y D (ec20782_7070_1_84 L t p Y D (ec20782_7070_1_90 L t p Y D (ec20782_7070_1_112 L t p Y ec_h0 D ec_h3 (ec20782_7070_1_38 L t (ec20782_7070_1_34 t x111 x112) x12) (ec20782_7070_1_110 L t p Y ec_h0 D ec_h3 (ec20782_7070_1_18 t D (ec20782_7070_1_34 t x2111 x2112) x212) (ec20782_7070_1_109 L t p Y ec_h0 D ec_h3 (ec20782_7070_1_61 L t p Y D x2211 (ec20782_7070_1_51 L t p Y x22121 (ec20782_7070_1_52 L t p Y x221221 (ec20782_7070_1_49 L t p (ec20782_7070_1_42 L t p x22122211 x22122212) x2212222)))) (ec20782_7070_1_52 L t p Y x2221 (ec20782_7070_1_49 L t p (ec20782_7070_1_42 L t p x222211 x222212) x22222)))))))))) (ec20782_7070_1_73 L t p Y D (ec20782_7070_1_84 L t p Y D (ec20782_7070_1_90 L t p Y D (ec20782_7070_1_112 L t p Y ec_h0 D ec_h3 (ec20782_7070_1_38 L t (ec20782_7070_1_34 t x111 x112) x12) (ec20782_7070_1_110 L t p Y ec_h0 D ec_h3 (ec20782_7070_1_18 t D (ec20782_7070_1_34 t x2111 x2112) x212) (ec20782_7070_1_109 L t p Y ec_h0 D ec_h3 (ec20782_7070_1_61 L t p Y D x2211 (ec20782_7070_1_51 L t p Y x22121 (ec20782_7070_1_52 L t p Y x221221 (ec20782_7070_1_49 L t p (ec20782_7070_1_42 L t p x22122211 x22122212) x2212222)))) (ec20782_7070_1_52 L t p Y x2221 (ec20782_7070_1_49 L t p (ec20782_7070_1_42 L t p x222211 x222212) x22222)))))))))))) ↦ ec20782_7070_1_537 L t p Y ec_h0 D ec_h3 x111 x112 x12 x2111 x2112 x212 x2211 x22121 x221221 x22122211 x22122212 x2212222 x2221 x222211 x222212 x22222 x h (@And.left (ec20782_7070_1_302 L t x12 x22121) (And (@Eq D x212 x2211) (ec20782_7070_1_325 L t p Y (ec20782_7070_1_356 L t p Y x221221 x22122211 x22122212 x2212222) (ec20782_7070_1_357 L t p Y x2221 x222211 x222212 x22222))) (ec20782_7070_1_361 L t p Y ec_h0 D ec_h3 x111 x112 x12 x2111 x2112 x212 x2211 x22121 x221221 x22122211 x22122212 x2212222 x2221 x222211 x222212 x22222 h))

@[reducible] noncomputable def ec20782_7070_1_539 :
    (L : Nat) → (t : OAI.NumberTheory.Transcendence.CurvePeriods.Bridge.Tiles) → (p : OAI.NumberTheory.Transcendence.CurvePeriods.Pace L) → (Y : Type) → (ec_h0 : Fintype Y) → (D : Type) → (ec_h3 : Fintype D) → (x111 : OAI.NumberTheory.Transcendence.CurvePeriods.Bridge.Tiles.D t) → (x112 : OAI.NumberTheory.Transcendence.CurvePeriods.Bridge.Tiles.P t) → (x12 : OAI.NumberTheory.Transcendence.CurvePeriods.Bridge.Tiles.Rest t L) → (x2111 : OAI.NumberTheory.Transcendence.CurvePeriods.Bridge.Tiles.D t) → (x2112 : OAI.NumberTheory.Transcendence.CurvePeriods.Bridge.Tiles.P t) → (x212 x2211 : D) → (x22121 : OAI.NumberTheory.Transcendence.CurvePeriods.Bridge.Tiles.Rest t L) → (x221221 : @OAI.NumberTheory.Transcendence.CurvePeriods.Bridge.K₁ L p Y) → (x22122211 : OAI.NumberTheory.Transcendence.CurvePeriods.Bridge.Tiles.P t) → (x22122212 : @OAI.NumberTheory.Transcendence.CurvePeriods.Bridge.Buffer L p) → (x2212222 : OAI.NumberTheory.Transcendence.CurvePeriods.Bridge.Tiles.Tracks t L) → (x2221 : @OAI.NumberTheory.Transcendence.CurvePeriods.Bridge.K₁ L p Y) → (x222211 : OAI.NumberTheory.Transcendence.CurvePeriods.Bridge.Tiles.P t) → (x222212 : @OAI.NumberTheory.Transcendence.CurvePeriods.Bridge.Buffer L p) → (x22222 : OAI.NumberTheory.Transcendence.CurvePeriods.Bridge.Tiles.Tracks t L) → (x : @OAI.NumberTheory.Transcendence.CurvePeriods.Bridge.K₀ L p Y) → (h : And (ec20782_7070_1_6 t (ec20782_7070_1_41 L t (ec20782_7070_1_89 L t p Y D (ec20782_7070_1_112 L t p Y ec_h0 D ec_h3 (ec20782_7070_1_38 L t (ec20782_7070_1_34 t x111 x112) x12) (ec20782_7070_1_110 L t p Y ec_h0 D ec_h3 (ec20782_7070_1_18 t D (ec20782_7070_1_34 t x2111 x2112) x212) (ec20782_7070_1_109 L t p Y ec_h0 D ec_h3 (ec20782_7070_1_61 L t p Y D x2211 (ec20782_7070_1_51 L t p Y x22121 (ec20782_7070_1_52 L t p Y x221221 (ec20782_7070_1_49 L t p (ec20782_7070_1_42 L t p x22122211 x22122212) x2212222)))) (ec20782_7070_1_52 L t p Y x2221 (ec20782_7070_1_49 L t p (ec20782_7070_1_42 L t p x222211 x222212) x22222))))))) (ec20782_7070_1_19 t D (ec20782_7070_1_85 L t p Y D (ec20782_7070_1_90 L t p Y D (ec20782_7070_1_112 L t p Y ec_h0 D ec_h3 (ec20782_7070_1_38 L t (ec20782_7070_1_34 t x111 x112) x12) (ec20782_7070_1_110 L t p Y ec_h0 D ec_h3 (ec20782_7070_1_18 t D (ec20782_7070_1_34 t x2111 x2112) x212) (ec20782_7070_1_109 L t p Y ec_h0 D ec_h3 (ec20782_7070_1_61 L t p Y D x2211 (ec20782_7070_1_51 L t p Y x22121 (ec20782_7070_1_52 L t p Y x221221 (ec20782_7070_1_49 L t p (ec20782_7070_1_42 L t p x22122211 x22122212) x2212222)))) (ec20782_7070_1_52 L t p Y x2221 (ec20782_7070_1_49 L t p (ec20782_7070_1_42 L t p x222211 x222212) x22222))))))))) (And (ec20782_7070_1_16 L t (ec20782_7070_1_44 L t (ec20782_7070_1_89 L t p Y D (ec20782_7070_1_112 L t p Y ec_h0 D ec_h3 (ec20782_7070_1_38 L t (ec20782_7070_1_34 t x111 x112) x12) (ec20782_7070_1_110 L t p Y ec_h0 D ec_h3 (ec20782_7070_1_18 t D (ec20782_7070_1_34 t x2111 x2112) x212) (ec20782_7070_1_109 L t p Y ec_h0 D ec_h3 (ec20782_7070_1_61 L t p Y D x2211 (ec20782_7070_1_51 L t p Y x22121 (ec20782_7070_1_52 L t p Y x221221 (ec20782_7070_1_49 L t p (ec20782_7070_1_42 L t p x22122211 x22122212) x2212222)))) (ec20782_7070_1_52 L t p Y x2221 (ec20782_7070_1_49 L t p (ec20782_7070_1_42 L t p x222211 x222212) x22222))))))) (ec20782_7070_1_53 L t p Y (ec20782_7070_1_59 L t p Y D (ec20782_7070_1_70 L t p Y D (ec20782_7070_1_84 L t p Y D (ec20782_7070_1_90 L t p Y D (ec20782_7070_1_112 L t p Y ec_h0 D ec_h3 (ec20782_7070_1_38 L t (ec20782_7070_1_34 t x111 x112) x12) (ec20782_7070_1_110 L t p Y ec_h0 D ec_h3 (ec20782_7070_1_18 t D (ec20782_7070_1_34 t x2111 x2112) x212) (ec20782_7070_1_109 L t p Y ec_h0 D ec_h3 (ec20782_7070_1_61 L t p Y D x2211 (ec20782_7070_1_51 L t p Y x22121 (ec20782_7070_1_52 L t p Y x221221 (ec20782_7070_1_49 L t p (ec20782_7070_1_42 L t p x22122211 x22122212) x2212222)))) (ec20782_7070_1_52 L t p Y x2221 (ec20782_7070_1_49 L t p (ec20782_7070_1_42 L t p x222211 x222212) x22222))))))))))) (And (@Eq D (ec20782_7070_1_20 t D (ec20782_7070_1_85 L t p Y D (ec20782_7070_1_90 L t p Y D (ec20782_7070_1_112 L t p Y ec_h0 D ec_h3 (ec20782_7070_1_38 L t (ec20782_7070_1_34 t x111 x112) x12) (ec20782_7070_1_110 L t p Y ec_h0 D ec_h3 (ec20782_7070_1_18 t D (ec20782_7070_1_34 t x2111 x2112) x212) (ec20782_7070_1_109 L t p Y ec_h0 D ec_h3 (ec20782_7070_1_61 L t p Y D x2211 (ec20782_7070_1_51 L t p Y x22121 (ec20782_7070_1_52 L t p Y x221221 (ec20782_7070_1_49 L t p (ec20782_7070_1_42 L t p x22122211 x22122212) x2212222)))) (ec20782_7070_1_52 L t p Y x2221 (ec20782_7070_1_49 L t p (ec20782_7070_1_42 L t p x222211 x222212) x22222)))))))) (ec20782_7070_1_60 L t p Y D (ec20782_7070_1_70 L t p Y D (ec20782_7070_1_84 L t p Y D (ec20782_7070_1_90 L t p Y D (ec20782_7070_1_112 L t p Y ec_h0 D ec_h3 (ec20782_7070_1_38 L t (ec20782_7070_1_34 t x111 x112) x12) (ec20782_7070_1_110 L t p Y ec_h0 D ec_h3 (ec20782_7070_1_18 t D (ec20782_7070_1_34 t x2111 x2112) x212) (ec20782_7070_1_109 L t p Y ec_h0 D ec_h3 (ec20782_7070_1_61 L t p Y D x2211 (ec20782_7070_1_51 L t p Y x22121 (ec20782_7070_1_52 L t p Y x221221 (ec20782_7070_1_49 L t p (ec20782_7070_1_42 L t p x22122211 x22122212) x2212222)))) (ec20782_7070_1_52 L t p Y x2221 (ec20782_7070_1_49 L t p (ec20782_7070_1_42 L t p x222211 x222212) x22222)))))))))) (ec20782_7070_1_45 L t p Y (ec20782_7070_1_54 L t p Y (ec20782_7070_1_59 L t p Y D (ec20782_7070_1_70 L t p Y D (ec20782_7070_1_84 L t p Y D (ec20782_7070_1_90 L t p Y D (ec20782_7070_1_112 L t p Y ec_h0 D ec_h3 (ec20782_7070_1_38 L t (ec20782_7070_1_34 t x111 x112) x12) (ec20782_7070_1_110 L t p Y ec_h0 D ec_h3 (ec20782_7070_1_18 t D (ec20782_7070_1_34 t x2111 x2112) x212) (ec20782_7070_1_109 L t p Y ec_h0 D ec_h3 (ec20782_7070_1_61 L t p Y D x2211 (ec20782_7070_1_51 L t p Y x22121 (ec20782_7070_1_52 L t p Y x221221 (ec20782_7070_1_49 L t p (ec20782_7070_1_42 L t p x22122211 x22122212) x2212222)))) (ec20782_7070_1_52 L t p Y x2221 (ec20782_7070_1_49 L t p (ec20782_7070_1_42 L t p x222211 x222212) x22222)))))))))) (ec20782_7070_1_73 L t p Y D (ec20782_7070_1_84 L t p Y D (ec20782_7070_1_90 L t p Y D (ec20782_7070_1_112 L t p Y ec_h0 D ec_h3 (ec20782_7070_1_38 L t (ec20782_7070_1_34 t x111 x112) x12) (ec20782_7070_1_110 L t p Y ec_h0 D ec_h3 (ec20782_7070_1_18 t D (ec20782_7070_1_34 t x2111 x2112) x212) (ec20782_7070_1_109 L t p Y ec_h0 D ec_h3 (ec20782_7070_1_61 L t p Y D x2211 (ec20782_7070_1_51 L t p Y x22121 (ec20782_7070_1_52 L t p Y x221221 (ec20782_7070_1_49 L t p (ec20782_7070_1_42 L t p x22122211 x22122212) x2212222)))) (ec20782_7070_1_52 L t p Y x2221 (ec20782_7070_1_49 L t p (ec20782_7070_1_42 L t p x222211 x222212) x22222)))))))))))) → (h_1 : ec20782_7070_1_316 L p Y x221221 x2221) → (h_2 : ec20782_7070_1_4 t x22122211 x222211) → (h_3 : ec20782_7070_1_300 L p x22122212 x222212) → (h_4 : ec20782_7070_1_298 L t x2212222 x22222) → ec20782_7070_1_424 L t p Y ec_h0 D ec_h3 (ec20782_7070_1_425 L t p Y ec_h0 D ec_h3 (ec20782_7070_1_525 L t p Y ec_h0 D ec_h3 x112 x12 x2111 x2112 x212 x2211 x22121 x221221 x22122211 x22122212 x2212222 x2221 x222211 x222212 x22222 x111) (@Prod.mk (@Subtype Unit (ec20782_7070_1_532 L t p Y ec_h0 D ec_h3 x112 x12 x2111 x2112 x212 x2211 x22121 x221221 x22122211 x22122212 x2212222 x2221 x222211 x222212 x22222 x111)) (Prod (Prod (Prod Unit (ec20782_7070_1_29 L p Y (ec20782_7070_1_47 L p Y))) Unit) Unit) (@Subtype.mk Unit (ec20782_7070_1_532 L t p Y ec_h0 D ec_h3 x112 x12 x2111 x2112 x212 x2211 x22121 x221221 x22122211 x22122212 x2212222 x2221 x222211 x222212 x22222 x111) Unit.unit (@And.intro (ec20782_7070_1_6 t (ec20782_7070_1_522 t x112 x111) (ec20782_7070_1_523 t x2111 x2112)) (And (ec20782_7070_1_521 L t x12 x22121) (And (@Eq D x212 x2211) (ec20782_7070_1_524 L t p Y (ec20782_7070_1_427 L t p Y x221221 x22122211 x22122212 x2212222) (ec20782_7070_1_428 L t p Y x2221 x222211 x222212 x22222)))) (@ec20782_7070_1_26 t (ec20782_7070_1_522 t x112 x111) (ec20782_7070_1_523 t x2111 x2112) (OAI.NumberTheory.Transcendence.Shared.Einstein.fstEq (OAI.NumberTheory.Transcendence.CurvePeriods.Bridge.Tiles.D t) (OAI.NumberTheory.Transcendence.CurvePeriods.Bridge.Tiles.P t) (ec20782_7070_1_312 t x111 x112) (ec20782_7070_1_315 t x2111 x2112) (ec20782_7070_1_362 L t p Y ec_h0 D ec_h3 x111 x112 x12 x2111 x2112 x212 x2211 x22121 x221221 x22122211 x22122212 x2212222 x2221 x222211 x222212 x22222 h)) (OAI.NumberTheory.Transcendence.Shared.Einstein.sndEq (OAI.NumberTheory.Transcendence.CurvePeriods.Bridge.Tiles.D t) (OAI.NumberTheory.Transcendence.CurvePeriods.Bridge.Tiles.P t) (ec20782_7070_1_312 t x111 x112) (ec20782_7070_1_315 t x2111 x2112) (ec20782_7070_1_362 L t p Y ec_h0 D ec_h3 x111 x112 x12 x2111 x2112 x212 x2211 x22121 x221221 x22122211 x22122212 x2212222 x2221 x222211 x222212 x22222 h))) (ec20782_7070_1_437 L t p Y D x12 x212 x2211 x22121 x221221 x22122211 x22122212 x2212222 x2221 x222211 x222212 x22222 (@And.left (ec20782_7070_1_302 L t x12 x22121) (And (@Eq D x212 x2211) (ec20782_7070_1_325 L t p Y (ec20782_7070_1_356 L t p Y x221221 x22122211 x22122212 x2212222) (ec20782_7070_1_357 L t p Y x2221 x222211 x222212 x22222))) (ec20782_7070_1_361 L t p Y ec_h0 D ec_h3 x111 x112 x12 x2111 x2112 x212 x2211 x22121 x221221 x22122211 x22122212 x2212222 x2221 x222211 x222212 x22222 h)) (@And.left (@Eq D x212 x2211) (ec20782_7070_1_325 L t p Y (ec20782_7070_1_356 L t p Y x221221 x22122211 x22122212 x2212222) (ec20782_7070_1_357 L t p Y x2221 x222211 x222212 x22222)) (ec20782_7070_1_371 L t p Y ec_h0 D ec_h3 x111 x112 x12 x2111 x2112 x212 x2211 x22121 x221221 x22122211 x22122212 x2212222 x2221 x222211 x222212 x22222 h)) h_1 h_2 h_3 h_4))) (ec20782_7070_1_398 L p Y x))) :=
  fun (L : Nat) (t : OAI.NumberTheory.Transcendence.CurvePeriods.Bridge.Tiles) (p : OAI.NumberTheory.Transcendence.CurvePeriods.Pace L) (Y : Type) (ec_h0 : Fintype Y) (D : Type) (ec_h3 : Fintype D) (x111 : OAI.NumberTheory.Transcendence.CurvePeriods.Bridge.Tiles.D t) (x112 : OAI.NumberTheory.Transcendence.CurvePeriods.Bridge.Tiles.P t) (x12 : OAI.NumberTheory.Transcendence.CurvePeriods.Bridge.Tiles.Rest t L) (x2111 : OAI.NumberTheory.Transcendence.CurvePeriods.Bridge.Tiles.D t) (x2112 : OAI.NumberTheory.Transcendence.CurvePeriods.Bridge.Tiles.P t) (x212 x2211 : D) (x22121 : OAI.NumberTheory.Transcendence.CurvePeriods.Bridge.Tiles.Rest t L) (x221221 : @OAI.NumberTheory.Transcendence.CurvePeriods.Bridge.K₁ L p Y) (x22122211 : OAI.NumberTheory.Transcendence.CurvePeriods.Bridge.Tiles.P t) (x22122212 : @OAI.NumberTheory.Transcendence.CurvePeriods.Bridge.Buffer L p) (x2212222 : OAI.NumberTheory.Transcendence.CurvePeriods.Bridge.Tiles.Tracks t L) (x2221 : @OAI.NumberTheory.Transcendence.CurvePeriods.Bridge.K₁ L p Y) (x222211 : OAI.NumberTheory.Transcendence.CurvePeriods.Bridge.Tiles.P t) (x222212 : @OAI.NumberTheory.Transcendence.CurvePeriods.Bridge.Buffer L p) (x22222 : OAI.NumberTheory.Transcendence.CurvePeriods.Bridge.Tiles.Tracks t L) (x : @OAI.NumberTheory.Transcendence.CurvePeriods.Bridge.K₀ L p Y) (h : And (ec20782_7070_1_6 t (ec20782_7070_1_41 L t (ec20782_7070_1_89 L t p Y D (ec20782_7070_1_112 L t p Y ec_h0 D ec_h3 (ec20782_7070_1_38 L t (ec20782_7070_1_34 t x111 x112) x12) (ec20782_7070_1_110 L t p Y ec_h0 D ec_h3 (ec20782_7070_1_18 t D (ec20782_7070_1_34 t x2111 x2112) x212) (ec20782_7070_1_109 L t p Y ec_h0 D ec_h3 (ec20782_7070_1_61 L t p Y D x2211 (ec20782_7070_1_51 L t p Y x22121 (ec20782_7070_1_52 L t p Y x221221 (ec20782_7070_1_49 L t p (ec20782_7070_1_42 L t p x22122211 x22122212) x2212222)))) (ec20782_7070_1_52 L t p Y x2221 (ec20782_7070_1_49 L t p (ec20782_7070_1_42 L t p x222211 x222212) x22222))))))) (ec20782_7070_1_19 t D (ec20782_7070_1_85 L t p Y D (ec20782_7070_1_90 L t p Y D (ec20782_7070_1_112 L t p Y ec_h0 D ec_h3 (ec20782_7070_1_38 L t (ec20782_7070_1_34 t x111 x112) x12) (ec20782_7070_1_110 L t p Y ec_h0 D ec_h3 (ec20782_7070_1_18 t D (ec20782_7070_1_34 t x2111 x2112) x212) (ec20782_7070_1_109 L t p Y ec_h0 D ec_h3 (ec20782_7070_1_61 L t p Y D x2211 (ec20782_7070_1_51 L t p Y x22121 (ec20782_7070_1_52 L t p Y x221221 (ec20782_7070_1_49 L t p (ec20782_7070_1_42 L t p x22122211 x22122212) x2212222)))) (ec20782_7070_1_52 L t p Y x2221 (ec20782_7070_1_49 L t p (ec20782_7070_1_42 L t p x222211 x222212) x22222))))))))) (And (ec20782_7070_1_16 L t (ec20782_7070_1_44 L t (ec20782_7070_1_89 L t p Y D (ec20782_7070_1_112 L t p Y ec_h0 D ec_h3 (ec20782_7070_1_38 L t (ec20782_7070_1_34 t x111 x112) x12) (ec20782_7070_1_110 L t p Y ec_h0 D ec_h3 (ec20782_7070_1_18 t D (ec20782_7070_1_34 t x2111 x2112) x212) (ec20782_7070_1_109 L t p Y ec_h0 D ec_h3 (ec20782_7070_1_61 L t p Y D x2211 (ec20782_7070_1_51 L t p Y x22121 (ec20782_7070_1_52 L t p Y x221221 (ec20782_7070_1_49 L t p (ec20782_7070_1_42 L t p x22122211 x22122212) x2212222)))) (ec20782_7070_1_52 L t p Y x2221 (ec20782_7070_1_49 L t p (ec20782_7070_1_42 L t p x222211 x222212) x22222))))))) (ec20782_7070_1_53 L t p Y (ec20782_7070_1_59 L t p Y D (ec20782_7070_1_70 L t p Y D (ec20782_7070_1_84 L t p Y D (ec20782_7070_1_90 L t p Y D (ec20782_7070_1_112 L t p Y ec_h0 D ec_h3 (ec20782_7070_1_38 L t (ec20782_7070_1_34 t x111 x112) x12) (ec20782_7070_1_110 L t p Y ec_h0 D ec_h3 (ec20782_7070_1_18 t D (ec20782_7070_1_34 t x2111 x2112) x212) (ec20782_7070_1_109 L t p Y ec_h0 D ec_h3 (ec20782_7070_1_61 L t p Y D x2211 (ec20782_7070_1_51 L t p Y x22121 (ec20782_7070_1_52 L t p Y x221221 (ec20782_7070_1_49 L t p (ec20782_7070_1_42 L t p x22122211 x22122212) x2212222)))) (ec20782_7070_1_52 L t p Y x2221 (ec20782_7070_1_49 L t p (ec20782_7070_1_42 L t p x222211 x222212) x22222))))))))))) (And (@Eq D (ec20782_7070_1_20 t D (ec20782_7070_1_85 L t p Y D (ec20782_7070_1_90 L t p Y D (ec20782_7070_1_112 L t p Y ec_h0 D ec_h3 (ec20782_7070_1_38 L t (ec20782_7070_1_34 t x111 x112) x12) (ec20782_7070_1_110 L t p Y ec_h0 D ec_h3 (ec20782_7070_1_18 t D (ec20782_7070_1_34 t x2111 x2112) x212) (ec20782_7070_1_109 L t p Y ec_h0 D ec_h3 (ec20782_7070_1_61 L t p Y D x2211 (ec20782_7070_1_51 L t p Y x22121 (ec20782_7070_1_52 L t p Y x221221 (ec20782_7070_1_49 L t p (ec20782_7070_1_42 L t p x22122211 x22122212) x2212222)))) (ec20782_7070_1_52 L t p Y x2221 (ec20782_7070_1_49 L t p (ec20782_7070_1_42 L t p x222211 x222212) x22222)))))))) (ec20782_7070_1_60 L t p Y D (ec20782_7070_1_70 L t p Y D (ec20782_7070_1_84 L t p Y D (ec20782_7070_1_90 L t p Y D (ec20782_7070_1_112 L t p Y ec_h0 D ec_h3 (ec20782_7070_1_38 L t (ec20782_7070_1_34 t x111 x112) x12) (ec20782_7070_1_110 L t p Y ec_h0 D ec_h3 (ec20782_7070_1_18 t D (ec20782_7070_1_34 t x2111 x2112) x212) (ec20782_7070_1_109 L t p Y ec_h0 D ec_h3 (ec20782_7070_1_61 L t p Y D x2211 (ec20782_7070_1_51 L t p Y x22121 (ec20782_7070_1_52 L t p Y x221221 (ec20782_7070_1_49 L t p (ec20782_7070_1_42 L t p x22122211 x22122212) x2212222)))) (ec20782_7070_1_52 L t p Y x2221 (ec20782_7070_1_49 L t p (ec20782_7070_1_42 L t p x222211 x222212) x22222)))))))))) (ec20782_7070_1_45 L t p Y (ec20782_7070_1_54 L t p Y (ec20782_7070_1_59 L t p Y D (ec20782_7070_1_70 L t p Y D (ec20782_7070_1_84 L t p Y D (ec20782_7070_1_90 L t p Y D (ec20782_7070_1_112 L t p Y ec_h0 D ec_h3 (ec20782_7070_1_38 L t (ec20782_7070_1_34 t x111 x112) x12) (ec20782_7070_1_110 L t p Y ec_h0 D ec_h3 (ec20782_7070_1_18 t D (ec20782_7070_1_34 t x2111 x2112) x212) (ec20782_7070_1_109 L t p Y ec_h0 D ec_h3 (ec20782_7070_1_61 L t p Y D x2211 (ec20782_7070_1_51 L t p Y x22121 (ec20782_7070_1_52 L t p Y x221221 (ec20782_7070_1_49 L t p (ec20782_7070_1_42 L t p x22122211 x22122212) x2212222)))) (ec20782_7070_1_52 L t p Y x2221 (ec20782_7070_1_49 L t p (ec20782_7070_1_42 L t p x222211 x222212) x22222)))))))))) (ec20782_7070_1_73 L t p Y D (ec20782_7070_1_84 L t p Y D (ec20782_7070_1_90 L t p Y D (ec20782_7070_1_112 L t p Y ec_h0 D ec_h3 (ec20782_7070_1_38 L t (ec20782_7070_1_34 t x111 x112) x12) (ec20782_7070_1_110 L t p Y ec_h0 D ec_h3 (ec20782_7070_1_18 t D (ec20782_7070_1_34 t x2111 x2112) x212) (ec20782_7070_1_109 L t p Y ec_h0 D ec_h3 (ec20782_7070_1_61 L t p Y D x2211 (ec20782_7070_1_51 L t p Y x22121 (ec20782_7070_1_52 L t p Y x221221 (ec20782_7070_1_49 L t p (ec20782_7070_1_42 L t p x22122211 x22122212) x2212222)))) (ec20782_7070_1_52 L t p Y x2221 (ec20782_7070_1_49 L t p (ec20782_7070_1_42 L t p x222211 x222212) x22222)))))))))))) ↦ ec20782_7070_1_538 L t p Y ec_h0 D ec_h3 x111 x112 x12 x2111 x2112 x212 x2211 x22121 x221221 x22122211 x22122212 x2212222 x2221 x222211 x222212 x22222 x h (@And.left (@Eq D x212 x2211) (ec20782_7070_1_325 L t p Y (ec20782_7070_1_356 L t p Y x221221 x22122211 x22122212 x2212222) (ec20782_7070_1_357 L t p Y x2221 x222211 x222212 x22222)) (ec20782_7070_1_371 L t p Y ec_h0 D ec_h3 x111 x112 x12 x2111 x2112 x212 x2211 x22121 x221221 x22122211 x22122212 x2212222 x2221 x222211 x222212 x22222 h))

@[reducible] noncomputable def ec20782_7070_1_540 :
    (L : Nat) → (t : OAI.NumberTheory.Transcendence.CurvePeriods.Bridge.Tiles) → (p : OAI.NumberTheory.Transcendence.CurvePeriods.Pace L) → (Y : Type) → (ec_h0 : Fintype Y) → (D : Type) → (ec_h3 : Fintype D) → (x111 : OAI.NumberTheory.Transcendence.CurvePeriods.Bridge.Tiles.D t) → (x112 : OAI.NumberTheory.Transcendence.CurvePeriods.Bridge.Tiles.P t) → (x12 : OAI.NumberTheory.Transcendence.CurvePeriods.Bridge.Tiles.Rest t L) → (x2111 : OAI.NumberTheory.Transcendence.CurvePeriods.Bridge.Tiles.D t) → (x2112 : OAI.NumberTheory.Transcendence.CurvePeriods.Bridge.Tiles.P t) → (x212 x2211 : D) → (x22121 : OAI.NumberTheory.Transcendence.CurvePeriods.Bridge.Tiles.Rest t L) → (x221221 : @OAI.NumberTheory.Transcendence.CurvePeriods.Bridge.K₁ L p Y) → (x22122211 : OAI.NumberTheory.Transcendence.CurvePeriods.Bridge.Tiles.P t) → (x22122212 : @OAI.NumberTheory.Transcendence.CurvePeriods.Bridge.Buffer L p) → (x2212222 : OAI.NumberTheory.Transcendence.CurvePeriods.Bridge.Tiles.Tracks t L) → (x2221 : @OAI.NumberTheory.Transcendence.CurvePeriods.Bridge.K₁ L p Y) → (x222211 : OAI.NumberTheory.Transcendence.CurvePeriods.Bridge.Tiles.P t) → (x222212 : @OAI.NumberTheory.Transcendence.CurvePeriods.Bridge.Buffer L p) → (x22222 : OAI.NumberTheory.Transcendence.CurvePeriods.Bridge.Tiles.Tracks t L) → (x : @OAI.NumberTheory.Transcendence.CurvePeriods.Bridge.K₀ L p Y) → (h : And (ec20782_7070_1_6 t (ec20782_7070_1_41 L t (ec20782_7070_1_89 L t p Y D (ec20782_7070_1_112 L t p Y ec_h0 D ec_h3 (ec20782_7070_1_38 L t (ec20782_7070_1_34 t x111 x112) x12) (ec20782_7070_1_110 L t p Y ec_h0 D ec_h3 (ec20782_7070_1_18 t D (ec20782_7070_1_34 t x2111 x2112) x212) (ec20782_7070_1_109 L t p Y ec_h0 D ec_h3 (ec20782_7070_1_61 L t p Y D x2211 (ec20782_7070_1_51 L t p Y x22121 (ec20782_7070_1_52 L t p Y x221221 (ec20782_7070_1_49 L t p (ec20782_7070_1_42 L t p x22122211 x22122212) x2212222)))) (ec20782_7070_1_52 L t p Y x2221 (ec20782_7070_1_49 L t p (ec20782_7070_1_42 L t p x222211 x222212) x22222))))))) (ec20782_7070_1_19 t D (ec20782_7070_1_85 L t p Y D (ec20782_7070_1_90 L t p Y D (ec20782_7070_1_112 L t p Y ec_h0 D ec_h3 (ec20782_7070_1_38 L t (ec20782_7070_1_34 t x111 x112) x12) (ec20782_7070_1_110 L t p Y ec_h0 D ec_h3 (ec20782_7070_1_18 t D (ec20782_7070_1_34 t x2111 x2112) x212) (ec20782_7070_1_109 L t p Y ec_h0 D ec_h3 (ec20782_7070_1_61 L t p Y D x2211 (ec20782_7070_1_51 L t p Y x22121 (ec20782_7070_1_52 L t p Y x221221 (ec20782_7070_1_49 L t p (ec20782_7070_1_42 L t p x22122211 x22122212) x2212222)))) (ec20782_7070_1_52 L t p Y x2221 (ec20782_7070_1_49 L t p (ec20782_7070_1_42 L t p x222211 x222212) x22222))))))))) (And (ec20782_7070_1_16 L t (ec20782_7070_1_44 L t (ec20782_7070_1_89 L t p Y D (ec20782_7070_1_112 L t p Y ec_h0 D ec_h3 (ec20782_7070_1_38 L t (ec20782_7070_1_34 t x111 x112) x12) (ec20782_7070_1_110 L t p Y ec_h0 D ec_h3 (ec20782_7070_1_18 t D (ec20782_7070_1_34 t x2111 x2112) x212) (ec20782_7070_1_109 L t p Y ec_h0 D ec_h3 (ec20782_7070_1_61 L t p Y D x2211 (ec20782_7070_1_51 L t p Y x22121 (ec20782_7070_1_52 L t p Y x221221 (ec20782_7070_1_49 L t p (ec20782_7070_1_42 L t p x22122211 x22122212) x2212222)))) (ec20782_7070_1_52 L t p Y x2221 (ec20782_7070_1_49 L t p (ec20782_7070_1_42 L t p x222211 x222212) x22222))))))) (ec20782_7070_1_53 L t p Y (ec20782_7070_1_59 L t p Y D (ec20782_7070_1_70 L t p Y D (ec20782_7070_1_84 L t p Y D (ec20782_7070_1_90 L t p Y D (ec20782_7070_1_112 L t p Y ec_h0 D ec_h3 (ec20782_7070_1_38 L t (ec20782_7070_1_34 t x111 x112) x12) (ec20782_7070_1_110 L t p Y ec_h0 D ec_h3 (ec20782_7070_1_18 t D (ec20782_7070_1_34 t x2111 x2112) x212) (ec20782_7070_1_109 L t p Y ec_h0 D ec_h3 (ec20782_7070_1_61 L t p Y D x2211 (ec20782_7070_1_51 L t p Y x22121 (ec20782_7070_1_52 L t p Y x221221 (ec20782_7070_1_49 L t p (ec20782_7070_1_42 L t p x22122211 x22122212) x2212222)))) (ec20782_7070_1_52 L t p Y x2221 (ec20782_7070_1_49 L t p (ec20782_7070_1_42 L t p x222211 x222212) x22222))))))))))) (And (@Eq D (ec20782_7070_1_20 t D (ec20782_7070_1_85 L t p Y D (ec20782_7070_1_90 L t p Y D (ec20782_7070_1_112 L t p Y ec_h0 D ec_h3 (ec20782_7070_1_38 L t (ec20782_7070_1_34 t x111 x112) x12) (ec20782_7070_1_110 L t p Y ec_h0 D ec_h3 (ec20782_7070_1_18 t D (ec20782_7070_1_34 t x2111 x2112) x212) (ec20782_7070_1_109 L t p Y ec_h0 D ec_h3 (ec20782_7070_1_61 L t p Y D x2211 (ec20782_7070_1_51 L t p Y x22121 (ec20782_7070_1_52 L t p Y x221221 (ec20782_7070_1_49 L t p (ec20782_7070_1_42 L t p x22122211 x22122212) x2212222)))) (ec20782_7070_1_52 L t p Y x2221 (ec20782_7070_1_49 L t p (ec20782_7070_1_42 L t p x222211 x222212) x22222)))))))) (ec20782_7070_1_60 L t p Y D (ec20782_7070_1_70 L t p Y D (ec20782_7070_1_84 L t p Y D (ec20782_7070_1_90 L t p Y D (ec20782_7070_1_112 L t p Y ec_h0 D ec_h3 (ec20782_7070_1_38 L t (ec20782_7070_1_34 t x111 x112) x12) (ec20782_7070_1_110 L t p Y ec_h0 D ec_h3 (ec20782_7070_1_18 t D (ec20782_7070_1_34 t x2111 x2112) x212) (ec20782_7070_1_109 L t p Y ec_h0 D ec_h3 (ec20782_7070_1_61 L t p Y D x2211 (ec20782_7070_1_51 L t p Y x22121 (ec20782_7070_1_52 L t p Y x221221 (ec20782_7070_1_49 L t p (ec20782_7070_1_42 L t p x22122211 x22122212) x2212222)))) (ec20782_7070_1_52 L t p Y x2221 (ec20782_7070_1_49 L t p (ec20782_7070_1_42 L t p x222211 x222212) x22222)))))))))) (ec20782_7070_1_45 L t p Y (ec20782_7070_1_54 L t p Y (ec20782_7070_1_59 L t p Y D (ec20782_7070_1_70 L t p Y D (ec20782_7070_1_84 L t p Y D (ec20782_7070_1_90 L t p Y D (ec20782_7070_1_112 L t p Y ec_h0 D ec_h3 (ec20782_7070_1_38 L t (ec20782_7070_1_34 t x111 x112) x12) (ec20782_7070_1_110 L t p Y ec_h0 D ec_h3 (ec20782_7070_1_18 t D (ec20782_7070_1_34 t x2111 x2112) x212) (ec20782_7070_1_109 L t p Y ec_h0 D ec_h3 (ec20782_7070_1_61 L t p Y D x2211 (ec20782_7070_1_51 L t p Y x22121 (ec20782_7070_1_52 L t p Y x221221 (ec20782_7070_1_49 L t p (ec20782_7070_1_42 L t p x22122211 x22122212) x2212222)))) (ec20782_7070_1_52 L t p Y x2221 (ec20782_7070_1_49 L t p (ec20782_7070_1_42 L t p x222211 x222212) x22222)))))))))) (ec20782_7070_1_73 L t p Y D (ec20782_7070_1_84 L t p Y D (ec20782_7070_1_90 L t p Y D (ec20782_7070_1_112 L t p Y ec_h0 D ec_h3 (ec20782_7070_1_38 L t (ec20782_7070_1_34 t x111 x112) x12) (ec20782_7070_1_110 L t p Y ec_h0 D ec_h3 (ec20782_7070_1_18 t D (ec20782_7070_1_34 t x2111 x2112) x212) (ec20782_7070_1_109 L t p Y ec_h0 D ec_h3 (ec20782_7070_1_61 L t p Y D x2211 (ec20782_7070_1_51 L t p Y x22121 (ec20782_7070_1_52 L t p Y x221221 (ec20782_7070_1_49 L t p (ec20782_7070_1_42 L t p x22122211 x22122212) x2212222)))) (ec20782_7070_1_52 L t p Y x2221 (ec20782_7070_1_49 L t p (ec20782_7070_1_42 L t p x222211 x222212) x22222)))))))))))) → (h_1 : ec20782_7070_1_4 t x22122211 x222211) → (h_2 : ec20782_7070_1_300 L p x22122212 x222212) → (h_3 : ec20782_7070_1_298 L t x2212222 x22222) → ec20782_7070_1_424 L t p Y ec_h0 D ec_h3 (ec20782_7070_1_425 L t p Y ec_h0 D ec_h3 (ec20782_7070_1_525 L t p Y ec_h0 D ec_h3 x112 x12 x2111 x2112 x212 x2211 x22121 x221221 x22122211 x22122212 x2212222 x2221 x222211 x222212 x22222 x111) (@Prod.mk (@Subtype Unit (ec20782_7070_1_532 L t p Y ec_h0 D ec_h3 x112 x12 x2111 x2112 x212 x2211 x22121 x221221 x22122211 x22122212 x2212222 x2221 x222211 x222212 x22222 x111)) (Prod (Prod (Prod Unit (ec20782_7070_1_29 L p Y (ec20782_7070_1_47 L p Y))) Unit) Unit) (@Subtype.mk Unit (ec20782_7070_1_532 L t p Y ec_h0 D ec_h3 x112 x12 x2111 x2112 x212 x2211 x22121 x221221 x22122211 x22122212 x2212222 x2221 x222211 x222212 x22222 x111) Unit.unit (@And.intro (ec20782_7070_1_6 t (ec20782_7070_1_522 t x112 x111) (ec20782_7070_1_523 t x2111 x2112)) (And (ec20782_7070_1_521 L t x12 x22121) (And (@Eq D x212 x2211) (ec20782_7070_1_524 L t p Y (ec20782_7070_1_427 L t p Y x221221 x22122211 x22122212 x2212222) (ec20782_7070_1_428 L t p Y x2221 x222211 x222212 x22222)))) (@ec20782_7070_1_26 t (ec20782_7070_1_522 t x112 x111) (ec20782_7070_1_523 t x2111 x2112) (OAI.NumberTheory.Transcendence.Shared.Einstein.fstEq (OAI.NumberTheory.Transcendence.CurvePeriods.Bridge.Tiles.D t) (OAI.NumberTheory.Transcendence.CurvePeriods.Bridge.Tiles.P t) (ec20782_7070_1_312 t x111 x112) (ec20782_7070_1_315 t x2111 x2112) (ec20782_7070_1_362 L t p Y ec_h0 D ec_h3 x111 x112 x12 x2111 x2112 x212 x2211 x22121 x221221 x22122211 x22122212 x2212222 x2221 x222211 x222212 x22222 h)) (OAI.NumberTheory.Transcendence.Shared.Einstein.sndEq (OAI.NumberTheory.Transcendence.CurvePeriods.Bridge.Tiles.D t) (OAI.NumberTheory.Transcendence.CurvePeriods.Bridge.Tiles.P t) (ec20782_7070_1_312 t x111 x112) (ec20782_7070_1_315 t x2111 x2112) (ec20782_7070_1_362 L t p Y ec_h0 D ec_h3 x111 x112 x12 x2111 x2112 x212 x2211 x22121 x221221 x22122211 x22122212 x2212222 x2221 x222211 x222212 x22222 h))) (ec20782_7070_1_437 L t p Y D x12 x212 x2211 x22121 x221221 x22122211 x22122212 x2212222 x2221 x222211 x222212 x22222 (@And.left (ec20782_7070_1_302 L t x12 x22121) (And (@Eq D x212 x2211) (ec20782_7070_1_325 L t p Y (ec20782_7070_1_356 L t p Y x221221 x22122211 x22122212 x2212222) (ec20782_7070_1_357 L t p Y x2221 x222211 x222212 x22222))) (ec20782_7070_1_361 L t p Y ec_h0 D ec_h3 x111 x112 x12 x2111 x2112 x212 x2211 x22121 x221221 x22122211 x22122212 x2212222 x2221 x222211 x222212 x22222 h)) (@And.left (@Eq D x212 x2211) (ec20782_7070_1_325 L t p Y (ec20782_7070_1_356 L t p Y x221221 x22122211 x22122212 x2212222) (ec20782_7070_1_357 L t p Y x2221 x222211 x222212 x22222)) (ec20782_7070_1_371 L t p Y ec_h0 D ec_h3 x111 x112 x12 x2111 x2112 x212 x2211 x22121 x221221 x22122211 x22122212 x2212222 x2221 x222211 x222212 x22222 h)) (OAI.NumberTheory.Transcendence.Shared.Einstein.fstEq (@OAI.NumberTheory.Transcendence.CurvePeriods.Bridge.K₁ L p Y) (@OAI.NumberTheory.Transcendence.CurvePeriods.Bridge.Tiles.Deck L t p) (ec20782_7070_1_356 L t p Y x221221 x22122211 x22122212 x2212222) (ec20782_7070_1_357 L t p Y x2221 x222211 x222212 x22222) (ec20782_7070_1_372 L t p Y ec_h0 D ec_h3 x111 x112 x12 x2111 x2112 x212 x2211 x22121 x221221 x22122211 x22122212 x2212222 x2221 x222211 x222212 x22222 h)) h_1 h_2 h_3))) (ec20782_7070_1_398 L p Y x))) :=
  fun (L : Nat) (t : OAI.NumberTheory.Transcendence.CurvePeriods.Bridge.Tiles) (p : OAI.NumberTheory.Transcendence.CurvePeriods.Pace L) (Y : Type) (ec_h0 : Fintype Y) (D : Type) (ec_h3 : Fintype D) (x111 : OAI.NumberTheory.Transcendence.CurvePeriods.Bridge.Tiles.D t) (x112 : OAI.NumberTheory.Transcendence.CurvePeriods.Bridge.Tiles.P t) (x12 : OAI.NumberTheory.Transcendence.CurvePeriods.Bridge.Tiles.Rest t L) (x2111 : OAI.NumberTheory.Transcendence.CurvePeriods.Bridge.Tiles.D t) (x2112 : OAI.NumberTheory.Transcendence.CurvePeriods.Bridge.Tiles.P t) (x212 x2211 : D) (x22121 : OAI.NumberTheory.Transcendence.CurvePeriods.Bridge.Tiles.Rest t L) (x221221 : @OAI.NumberTheory.Transcendence.CurvePeriods.Bridge.K₁ L p Y) (x22122211 : OAI.NumberTheory.Transcendence.CurvePeriods.Bridge.Tiles.P t) (x22122212 : @OAI.NumberTheory.Transcendence.CurvePeriods.Bridge.Buffer L p) (x2212222 : OAI.NumberTheory.Transcendence.CurvePeriods.Bridge.Tiles.Tracks t L) (x2221 : @OAI.NumberTheory.Transcendence.CurvePeriods.Bridge.K₁ L p Y) (x222211 : OAI.NumberTheory.Transcendence.CurvePeriods.Bridge.Tiles.P t) (x222212 : @OAI.NumberTheory.Transcendence.CurvePeriods.Bridge.Buffer L p) (x22222 : OAI.NumberTheory.Transcendence.CurvePeriods.Bridge.Tiles.Tracks t L) (x : @OAI.NumberTheory.Transcendence.CurvePeriods.Bridge.K₀ L p Y) (h : And (ec20782_7070_1_6 t (ec20782_7070_1_41 L t (ec20782_7070_1_89 L t p Y D (ec20782_7070_1_112 L t p Y ec_h0 D ec_h3 (ec20782_7070_1_38 L t (ec20782_7070_1_34 t x111 x112) x12) (ec20782_7070_1_110 L t p Y ec_h0 D ec_h3 (ec20782_7070_1_18 t D (ec20782_7070_1_34 t x2111 x2112) x212) (ec20782_7070_1_109 L t p Y ec_h0 D ec_h3 (ec20782_7070_1_61 L t p Y D x2211 (ec20782_7070_1_51 L t p Y x22121 (ec20782_7070_1_52 L t p Y x221221 (ec20782_7070_1_49 L t p (ec20782_7070_1_42 L t p x22122211 x22122212) x2212222)))) (ec20782_7070_1_52 L t p Y x2221 (ec20782_7070_1_49 L t p (ec20782_7070_1_42 L t p x222211 x222212) x22222))))))) (ec20782_7070_1_19 t D (ec20782_7070_1_85 L t p Y D (ec20782_7070_1_90 L t p Y D (ec20782_7070_1_112 L t p Y ec_h0 D ec_h3 (ec20782_7070_1_38 L t (ec20782_7070_1_34 t x111 x112) x12) (ec20782_7070_1_110 L t p Y ec_h0 D ec_h3 (ec20782_7070_1_18 t D (ec20782_7070_1_34 t x2111 x2112) x212) (ec20782_7070_1_109 L t p Y ec_h0 D ec_h3 (ec20782_7070_1_61 L t p Y D x2211 (ec20782_7070_1_51 L t p Y x22121 (ec20782_7070_1_52 L t p Y x221221 (ec20782_7070_1_49 L t p (ec20782_7070_1_42 L t p x22122211 x22122212) x2212222)))) (ec20782_7070_1_52 L t p Y x2221 (ec20782_7070_1_49 L t p (ec20782_7070_1_42 L t p x222211 x222212) x22222))))))))) (And (ec20782_7070_1_16 L t (ec20782_7070_1_44 L t (ec20782_7070_1_89 L t p Y D (ec20782_7070_1_112 L t p Y ec_h0 D ec_h3 (ec20782_7070_1_38 L t (ec20782_7070_1_34 t x111 x112) x12) (ec20782_7070_1_110 L t p Y ec_h0 D ec_h3 (ec20782_7070_1_18 t D (ec20782_7070_1_34 t x2111 x2112) x212) (ec20782_7070_1_109 L t p Y ec_h0 D ec_h3 (ec20782_7070_1_61 L t p Y D x2211 (ec20782_7070_1_51 L t p Y x22121 (ec20782_7070_1_52 L t p Y x221221 (ec20782_7070_1_49 L t p (ec20782_7070_1_42 L t p x22122211 x22122212) x2212222)))) (ec20782_7070_1_52 L t p Y x2221 (ec20782_7070_1_49 L t p (ec20782_7070_1_42 L t p x222211 x222212) x22222))))))) (ec20782_7070_1_53 L t p Y (ec20782_7070_1_59 L t p Y D (ec20782_7070_1_70 L t p Y D (ec20782_7070_1_84 L t p Y D (ec20782_7070_1_90 L t p Y D (ec20782_7070_1_112 L t p Y ec_h0 D ec_h3 (ec20782_7070_1_38 L t (ec20782_7070_1_34 t x111 x112) x12) (ec20782_7070_1_110 L t p Y ec_h0 D ec_h3 (ec20782_7070_1_18 t D (ec20782_7070_1_34 t x2111 x2112) x212) (ec20782_7070_1_109 L t p Y ec_h0 D ec_h3 (ec20782_7070_1_61 L t p Y D x2211 (ec20782_7070_1_51 L t p Y x22121 (ec20782_7070_1_52 L t p Y x221221 (ec20782_7070_1_49 L t p (ec20782_7070_1_42 L t p x22122211 x22122212) x2212222)))) (ec20782_7070_1_52 L t p Y x2221 (ec20782_7070_1_49 L t p (ec20782_7070_1_42 L t p x222211 x222212) x22222))))))))))) (And (@Eq D (ec20782_7070_1_20 t D (ec20782_7070_1_85 L t p Y D (ec20782_7070_1_90 L t p Y D (ec20782_7070_1_112 L t p Y ec_h0 D ec_h3 (ec20782_7070_1_38 L t (ec20782_7070_1_34 t x111 x112) x12) (ec20782_7070_1_110 L t p Y ec_h0 D ec_h3 (ec20782_7070_1_18 t D (ec20782_7070_1_34 t x2111 x2112) x212) (ec20782_7070_1_109 L t p Y ec_h0 D ec_h3 (ec20782_7070_1_61 L t p Y D x2211 (ec20782_7070_1_51 L t p Y x22121 (ec20782_7070_1_52 L t p Y x221221 (ec20782_7070_1_49 L t p (ec20782_7070_1_42 L t p x22122211 x22122212) x2212222)))) (ec20782_7070_1_52 L t p Y x2221 (ec20782_7070_1_49 L t p (ec20782_7070_1_42 L t p x222211 x222212) x22222)))))))) (ec20782_7070_1_60 L t p Y D (ec20782_7070_1_70 L t p Y D (ec20782_7070_1_84 L t p Y D (ec20782_7070_1_90 L t p Y D (ec20782_7070_1_112 L t p Y ec_h0 D ec_h3 (ec20782_7070_1_38 L t (ec20782_7070_1_34 t x111 x112) x12) (ec20782_7070_1_110 L t p Y ec_h0 D ec_h3 (ec20782_7070_1_18 t D (ec20782_7070_1_34 t x2111 x2112) x212) (ec20782_7070_1_109 L t p Y ec_h0 D ec_h3 (ec20782_7070_1_61 L t p Y D x2211 (ec20782_7070_1_51 L t p Y x22121 (ec20782_7070_1_52 L t p Y x221221 (ec20782_7070_1_49 L t p (ec20782_7070_1_42 L t p x22122211 x22122212) x2212222)))) (ec20782_7070_1_52 L t p Y x2221 (ec20782_7070_1_49 L t p (ec20782_7070_1_42 L t p x222211 x222212) x22222)))))))))) (ec20782_7070_1_45 L t p Y (ec20782_7070_1_54 L t p Y (ec20782_7070_1_59 L t p Y D (ec20782_7070_1_70 L t p Y D (ec20782_7070_1_84 L t p Y D (ec20782_7070_1_90 L t p Y D (ec20782_7070_1_112 L t p Y ec_h0 D ec_h3 (ec20782_7070_1_38 L t (ec20782_7070_1_34 t x111 x112) x12) (ec20782_7070_1_110 L t p Y ec_h0 D ec_h3 (ec20782_7070_1_18 t D (ec20782_7070_1_34 t x2111 x2112) x212) (ec20782_7070_1_109 L t p Y ec_h0 D ec_h3 (ec20782_7070_1_61 L t p Y D x2211 (ec20782_7070_1_51 L t p Y x22121 (ec20782_7070_1_52 L t p Y x221221 (ec20782_7070_1_49 L t p (ec20782_7070_1_42 L t p x22122211 x22122212) x2212222)))) (ec20782_7070_1_52 L t p Y x2221 (ec20782_7070_1_49 L t p (ec20782_7070_1_42 L t p x222211 x222212) x22222)))))))))) (ec20782_7070_1_73 L t p Y D (ec20782_7070_1_84 L t p Y D (ec20782_7070_1_90 L t p Y D (ec20782_7070_1_112 L t p Y ec_h0 D ec_h3 (ec20782_7070_1_38 L t (ec20782_7070_1_34 t x111 x112) x12) (ec20782_7070_1_110 L t p Y ec_h0 D ec_h3 (ec20782_7070_1_18 t D (ec20782_7070_1_34 t x2111 x2112) x212) (ec20782_7070_1_109 L t p Y ec_h0 D ec_h3 (ec20782_7070_1_61 L t p Y D x2211 (ec20782_7070_1_51 L t p Y x22121 (ec20782_7070_1_52 L t p Y x221221 (ec20782_7070_1_49 L t p (ec20782_7070_1_42 L t p x22122211 x22122212) x2212222)))) (ec20782_7070_1_52 L t p Y x2221 (ec20782_7070_1_49 L t p (ec20782_7070_1_42 L t p x222211 x222212) x22222)))))))))))) ↦ ec20782_7070_1_539 L t p Y ec_h0 D ec_h3 x111 x112 x12 x2111 x2112 x212 x2211 x22121 x221221 x22122211 x22122212 x2212222 x2221 x222211 x222212 x22222 x h (OAI.NumberTheory.Transcendence.Shared.Einstein.fstEq (@OAI.NumberTheory.Transcendence.CurvePeriods.Bridge.K₁ L p Y) (@OAI.NumberTheory.Transcendence.CurvePeriods.Bridge.Tiles.Deck L t p) (ec20782_7070_1_356 L t p Y x221221 x22122211 x22122212 x2212222) (ec20782_7070_1_357 L t p Y x2221 x222211 x222212 x22222) (ec20782_7070_1_372 L t p Y ec_h0 D ec_h3 x111 x112 x12 x2111 x2112 x212 x2211 x22121 x221221 x22122211 x22122212 x2212222 x2221 x222211 x222212 x22222 h))

@[reducible] noncomputable def ec20782_7070_1_541 :
    (L : Nat) → (t : OAI.NumberTheory.Transcendence.CurvePeriods.Bridge.Tiles) → (p : OAI.NumberTheory.Transcendence.CurvePeriods.Pace L) → (Y : Type) → (ec_h0 : Fintype Y) → (D : Type) → (ec_h3 : Fintype D) → (x111 : OAI.NumberTheory.Transcendence.CurvePeriods.Bridge.Tiles.D t) → (x112 : OAI.NumberTheory.Transcendence.CurvePeriods.Bridge.Tiles.P t) → (x12 : OAI.NumberTheory.Transcendence.CurvePeriods.Bridge.Tiles.Rest t L) → (x2111 : OAI.NumberTheory.Transcendence.CurvePeriods.Bridge.Tiles.D t) → (x2112 : OAI.NumberTheory.Transcendence.CurvePeriods.Bridge.Tiles.P t) → (x212 x2211 : D) → (x22121 : OAI.NumberTheory.Transcendence.CurvePeriods.Bridge.Tiles.Rest t L) → (x221221 : @OAI.NumberTheory.Transcendence.CurvePeriods.Bridge.K₁ L p Y) → (x22122211 : OAI.NumberTheory.Transcendence.CurvePeriods.Bridge.Tiles.P t) → (x22122212 : @OAI.NumberTheory.Transcendence.CurvePeriods.Bridge.Buffer L p) → (x2212222 : OAI.NumberTheory.Transcendence.CurvePeriods.Bridge.Tiles.Tracks t L) → (x2221 : @OAI.NumberTheory.Transcendence.CurvePeriods.Bridge.K₁ L p Y) → (x222211 : OAI.NumberTheory.Transcendence.CurvePeriods.Bridge.Tiles.P t) → (x222212 : @OAI.NumberTheory.Transcendence.CurvePeriods.Bridge.Buffer L p) → (x22222 : OAI.NumberTheory.Transcendence.CurvePeriods.Bridge.Tiles.Tracks t L) → (x : @OAI.NumberTheory.Transcendence.CurvePeriods.Bridge.K₀ L p Y) → (h : And (ec20782_7070_1_6 t (ec20782_7070_1_41 L t (ec20782_7070_1_89 L t p Y D (ec20782_7070_1_112 L t p Y ec_h0 D ec_h3 (ec20782_7070_1_38 L t (ec20782_7070_1_34 t x111 x112) x12) (ec20782_7070_1_110 L t p Y ec_h0 D ec_h3 (ec20782_7070_1_18 t D (ec20782_7070_1_34 t x2111 x2112) x212) (ec20782_7070_1_109 L t p Y ec_h0 D ec_h3 (ec20782_7070_1_61 L t p Y D x2211 (ec20782_7070_1_51 L t p Y x22121 (ec20782_7070_1_52 L t p Y x221221 (ec20782_7070_1_49 L t p (ec20782_7070_1_42 L t p x22122211 x22122212) x2212222)))) (ec20782_7070_1_52 L t p Y x2221 (ec20782_7070_1_49 L t p (ec20782_7070_1_42 L t p x222211 x222212) x22222))))))) (ec20782_7070_1_19 t D (ec20782_7070_1_85 L t p Y D (ec20782_7070_1_90 L t p Y D (ec20782_7070_1_112 L t p Y ec_h0 D ec_h3 (ec20782_7070_1_38 L t (ec20782_7070_1_34 t x111 x112) x12) (ec20782_7070_1_110 L t p Y ec_h0 D ec_h3 (ec20782_7070_1_18 t D (ec20782_7070_1_34 t x2111 x2112) x212) (ec20782_7070_1_109 L t p Y ec_h0 D ec_h3 (ec20782_7070_1_61 L t p Y D x2211 (ec20782_7070_1_51 L t p Y x22121 (ec20782_7070_1_52 L t p Y x221221 (ec20782_7070_1_49 L t p (ec20782_7070_1_42 L t p x22122211 x22122212) x2212222)))) (ec20782_7070_1_52 L t p Y x2221 (ec20782_7070_1_49 L t p (ec20782_7070_1_42 L t p x222211 x222212) x22222))))))))) (And (ec20782_7070_1_16 L t (ec20782_7070_1_44 L t (ec20782_7070_1_89 L t p Y D (ec20782_7070_1_112 L t p Y ec_h0 D ec_h3 (ec20782_7070_1_38 L t (ec20782_7070_1_34 t x111 x112) x12) (ec20782_7070_1_110 L t p Y ec_h0 D ec_h3 (ec20782_7070_1_18 t D (ec20782_7070_1_34 t x2111 x2112) x212) (ec20782_7070_1_109 L t p Y ec_h0 D ec_h3 (ec20782_7070_1_61 L t p Y D x2211 (ec20782_7070_1_51 L t p Y x22121 (ec20782_7070_1_52 L t p Y x221221 (ec20782_7070_1_49 L t p (ec20782_7070_1_42 L t p x22122211 x22122212) x2212222)))) (ec20782_7070_1_52 L t p Y x2221 (ec20782_7070_1_49 L t p (ec20782_7070_1_42 L t p x222211 x222212) x22222))))))) (ec20782_7070_1_53 L t p Y (ec20782_7070_1_59 L t p Y D (ec20782_7070_1_70 L t p Y D (ec20782_7070_1_84 L t p Y D (ec20782_7070_1_90 L t p Y D (ec20782_7070_1_112 L t p Y ec_h0 D ec_h3 (ec20782_7070_1_38 L t (ec20782_7070_1_34 t x111 x112) x12) (ec20782_7070_1_110 L t p Y ec_h0 D ec_h3 (ec20782_7070_1_18 t D (ec20782_7070_1_34 t x2111 x2112) x212) (ec20782_7070_1_109 L t p Y ec_h0 D ec_h3 (ec20782_7070_1_61 L t p Y D x2211 (ec20782_7070_1_51 L t p Y x22121 (ec20782_7070_1_52 L t p Y x221221 (ec20782_7070_1_49 L t p (ec20782_7070_1_42 L t p x22122211 x22122212) x2212222)))) (ec20782_7070_1_52 L t p Y x2221 (ec20782_7070_1_49 L t p (ec20782_7070_1_42 L t p x222211 x222212) x22222))))))))))) (And (@Eq D (ec20782_7070_1_20 t D (ec20782_7070_1_85 L t p Y D (ec20782_7070_1_90 L t p Y D (ec20782_7070_1_112 L t p Y ec_h0 D ec_h3 (ec20782_7070_1_38 L t (ec20782_7070_1_34 t x111 x112) x12) (ec20782_7070_1_110 L t p Y ec_h0 D ec_h3 (ec20782_7070_1_18 t D (ec20782_7070_1_34 t x2111 x2112) x212) (ec20782_7070_1_109 L t p Y ec_h0 D ec_h3 (ec20782_7070_1_61 L t p Y D x2211 (ec20782_7070_1_51 L t p Y x22121 (ec20782_7070_1_52 L t p Y x221221 (ec20782_7070_1_49 L t p (ec20782_7070_1_42 L t p x22122211 x22122212) x2212222)))) (ec20782_7070_1_52 L t p Y x2221 (ec20782_7070_1_49 L t p (ec20782_7070_1_42 L t p x222211 x222212) x22222)))))))) (ec20782_7070_1_60 L t p Y D (ec20782_7070_1_70 L t p Y D (ec20782_7070_1_84 L t p Y D (ec20782_7070_1_90 L t p Y D (ec20782_7070_1_112 L t p Y ec_h0 D ec_h3 (ec20782_7070_1_38 L t (ec20782_7070_1_34 t x111 x112) x12) (ec20782_7070_1_110 L t p Y ec_h0 D ec_h3 (ec20782_7070_1_18 t D (ec20782_7070_1_34 t x2111 x2112) x212) (ec20782_7070_1_109 L t p Y ec_h0 D ec_h3 (ec20782_7070_1_61 L t p Y D x2211 (ec20782_7070_1_51 L t p Y x22121 (ec20782_7070_1_52 L t p Y x221221 (ec20782_7070_1_49 L t p (ec20782_7070_1_42 L t p x22122211 x22122212) x2212222)))) (ec20782_7070_1_52 L t p Y x2221 (ec20782_7070_1_49 L t p (ec20782_7070_1_42 L t p x222211 x222212) x22222)))))))))) (ec20782_7070_1_45 L t p Y (ec20782_7070_1_54 L t p Y (ec20782_7070_1_59 L t p Y D (ec20782_7070_1_70 L t p Y D (ec20782_7070_1_84 L t p Y D (ec20782_7070_1_90 L t p Y D (ec20782_7070_1_112 L t p Y ec_h0 D ec_h3 (ec20782_7070_1_38 L t (ec20782_7070_1_34 t x111 x112) x12) (ec20782_7070_1_110 L t p Y ec_h0 D ec_h3 (ec20782_7070_1_18 t D (ec20782_7070_1_34 t x2111 x2112) x212) (ec20782_7070_1_109 L t p Y ec_h0 D ec_h3 (ec20782_7070_1_61 L t p Y D x2211 (ec20782_7070_1_51 L t p Y x22121 (ec20782_7070_1_52 L t p Y x221221 (ec20782_7070_1_49 L t p (ec20782_7070_1_42 L t p x22122211 x22122212) x2212222)))) (ec20782_7070_1_52 L t p Y x2221 (ec20782_7070_1_49 L t p (ec20782_7070_1_42 L t p x222211 x222212) x22222)))))))))) (ec20782_7070_1_73 L t p Y D (ec20782_7070_1_84 L t p Y D (ec20782_7070_1_90 L t p Y D (ec20782_7070_1_112 L t p Y ec_h0 D ec_h3 (ec20782_7070_1_38 L t (ec20782_7070_1_34 t x111 x112) x12) (ec20782_7070_1_110 L t p Y ec_h0 D ec_h3 (ec20782_7070_1_18 t D (ec20782_7070_1_34 t x2111 x2112) x212) (ec20782_7070_1_109 L t p Y ec_h0 D ec_h3 (ec20782_7070_1_61 L t p Y D x2211 (ec20782_7070_1_51 L t p Y x22121 (ec20782_7070_1_52 L t p Y x221221 (ec20782_7070_1_49 L t p (ec20782_7070_1_42 L t p x22122211 x22122212) x2212222)))) (ec20782_7070_1_52 L t p Y x2221 (ec20782_7070_1_49 L t p (ec20782_7070_1_42 L t p x222211 x222212) x22222)))))))))))) → (h_1 : ec20782_7070_1_300 L p x22122212 x222212) → (h_2 : ec20782_7070_1_298 L t x2212222 x22222) → ec20782_7070_1_424 L t p Y ec_h0 D ec_h3 (ec20782_7070_1_425 L t p Y ec_h0 D ec_h3 (ec20782_7070_1_525 L t p Y ec_h0 D ec_h3 x112 x12 x2111 x2112 x212 x2211 x22121 x221221 x22122211 x22122212 x2212222 x2221 x222211 x222212 x22222 x111) (@Prod.mk (@Subtype Unit (ec20782_7070_1_532 L t p Y ec_h0 D ec_h3 x112 x12 x2111 x2112 x212 x2211 x22121 x221221 x22122211 x22122212 x2212222 x2221 x222211 x222212 x22222 x111)) (Prod (Prod (Prod Unit (ec20782_7070_1_29 L p Y (ec20782_7070_1_47 L p Y))) Unit) Unit) (@Subtype.mk Unit (ec20782_7070_1_532 L t p Y ec_h0 D ec_h3 x112 x12 x2111 x2112 x212 x2211 x22121 x221221 x22122211 x22122212 x2212222 x2221 x222211 x222212 x22222 x111) Unit.unit (@And.intro (ec20782_7070_1_6 t (ec20782_7070_1_522 t x112 x111) (ec20782_7070_1_523 t x2111 x2112)) (And (ec20782_7070_1_521 L t x12 x22121) (And (@Eq D x212 x2211) (ec20782_7070_1_524 L t p Y (ec20782_7070_1_427 L t p Y x221221 x22122211 x22122212 x2212222) (ec20782_7070_1_428 L t p Y x2221 x222211 x222212 x22222)))) (@ec20782_7070_1_26 t (ec20782_7070_1_522 t x112 x111) (ec20782_7070_1_523 t x2111 x2112) (OAI.NumberTheory.Transcendence.Shared.Einstein.fstEq (OAI.NumberTheory.Transcendence.CurvePeriods.Bridge.Tiles.D t) (OAI.NumberTheory.Transcendence.CurvePeriods.Bridge.Tiles.P t) (ec20782_7070_1_312 t x111 x112) (ec20782_7070_1_315 t x2111 x2112) (ec20782_7070_1_362 L t p Y ec_h0 D ec_h3 x111 x112 x12 x2111 x2112 x212 x2211 x22121 x221221 x22122211 x22122212 x2212222 x2221 x222211 x222212 x22222 h)) (OAI.NumberTheory.Transcendence.Shared.Einstein.sndEq (OAI.NumberTheory.Transcendence.CurvePeriods.Bridge.Tiles.D t) (OAI.NumberTheory.Transcendence.CurvePeriods.Bridge.Tiles.P t) (ec20782_7070_1_312 t x111 x112) (ec20782_7070_1_315 t x2111 x2112) (ec20782_7070_1_362 L t p Y ec_h0 D ec_h3 x111 x112 x12 x2111 x2112 x212 x2211 x22121 x221221 x22122211 x22122212 x2212222 x2221 x222211 x222212 x22222 h))) (ec20782_7070_1_437 L t p Y D x12 x212 x2211 x22121 x221221 x22122211 x22122212 x2212222 x2221 x222211 x222212 x22222 (@And.left (ec20782_7070_1_302 L t x12 x22121) (And (@Eq D x212 x2211) (ec20782_7070_1_325 L t p Y (ec20782_7070_1_356 L t p Y x221221 x22122211 x22122212 x2212222) (ec20782_7070_1_357 L t p Y x2221 x222211 x222212 x22222))) (ec20782_7070_1_361 L t p Y ec_h0 D ec_h3 x111 x112 x12 x2111 x2112 x212 x2211 x22121 x221221 x22122211 x22122212 x2212222 x2221 x222211 x222212 x22222 h)) (@And.left (@Eq D x212 x2211) (ec20782_7070_1_325 L t p Y (ec20782_7070_1_356 L t p Y x221221 x22122211 x22122212 x2212222) (ec20782_7070_1_357 L t p Y x2221 x222211 x222212 x22222)) (ec20782_7070_1_371 L t p Y ec_h0 D ec_h3 x111 x112 x12 x2111 x2112 x212 x2211 x22121 x221221 x22122211 x22122212 x2212222 x2221 x222211 x222212 x22222 h)) (OAI.NumberTheory.Transcendence.Shared.Einstein.fstEq (@OAI.NumberTheory.Transcendence.CurvePeriods.Bridge.K₁ L p Y) (@OAI.NumberTheory.Transcendence.CurvePeriods.Bridge.Tiles.Deck L t p) (ec20782_7070_1_356 L t p Y x221221 x22122211 x22122212 x2212222) (ec20782_7070_1_357 L t p Y x2221 x222211 x222212 x22222) (ec20782_7070_1_372 L t p Y ec_h0 D ec_h3 x111 x112 x12 x2111 x2112 x212 x2211 x22121 x221221 x22122211 x22122212 x2212222 x2221 x222211 x222212 x22222 h)) (OAI.NumberTheory.Transcendence.Shared.Einstein.fstEq (OAI.NumberTheory.Transcendence.CurvePeriods.Bridge.Tiles.P t) (@OAI.NumberTheory.Transcendence.CurvePeriods.Bridge.Buffer L p) (ec20782_7070_1_336 L t p x22122211 x22122212) (ec20782_7070_1_337 L t p x222211 x222212) (ec20782_7070_1_374 L t p Y ec_h0 D ec_h3 x111 x112 x12 x2111 x2112 x212 x2211 x22121 x221221 x22122211 x22122212 x2212222 x2221 x222211 x222212 x22222 h)) h_1 h_2))) (ec20782_7070_1_398 L p Y x))) :=
  fun (L : Nat) (t : OAI.NumberTheory.Transcendence.CurvePeriods.Bridge.Tiles) (p : OAI.NumberTheory.Transcendence.CurvePeriods.Pace L) (Y : Type) (ec_h0 : Fintype Y) (D : Type) (ec_h3 : Fintype D) (x111 : OAI.NumberTheory.Transcendence.CurvePeriods.Bridge.Tiles.D t) (x112 : OAI.NumberTheory.Transcendence.CurvePeriods.Bridge.Tiles.P t) (x12 : OAI.NumberTheory.Transcendence.CurvePeriods.Bridge.Tiles.Rest t L) (x2111 : OAI.NumberTheory.Transcendence.CurvePeriods.Bridge.Tiles.D t) (x2112 : OAI.NumberTheory.Transcendence.CurvePeriods.Bridge.Tiles.P t) (x212 x2211 : D) (x22121 : OAI.NumberTheory.Transcendence.CurvePeriods.Bridge.Tiles.Rest t L) (x221221 : @OAI.NumberTheory.Transcendence.CurvePeriods.Bridge.K₁ L p Y) (x22122211 : OAI.NumberTheory.Transcendence.CurvePeriods.Bridge.Tiles.P t) (x22122212 : @OAI.NumberTheory.Transcendence.CurvePeriods.Bridge.Buffer L p) (x2212222 : OAI.NumberTheory.Transcendence.CurvePeriods.Bridge.Tiles.Tracks t L) (x2221 : @OAI.NumberTheory.Transcendence.CurvePeriods.Bridge.K₁ L p Y) (x222211 : OAI.NumberTheory.Transcendence.CurvePeriods.Bridge.Tiles.P t) (x222212 : @OAI.NumberTheory.Transcendence.CurvePeriods.Bridge.Buffer L p) (x22222 : OAI.NumberTheory.Transcendence.CurvePeriods.Bridge.Tiles.Tracks t L) (x : @OAI.NumberTheory.Transcendence.CurvePeriods.Bridge.K₀ L p Y) (h : And (ec20782_7070_1_6 t (ec20782_7070_1_41 L t (ec20782_7070_1_89 L t p Y D (ec20782_7070_1_112 L t p Y ec_h0 D ec_h3 (ec20782_7070_1_38 L t (ec20782_7070_1_34 t x111 x112) x12) (ec20782_7070_1_110 L t p Y ec_h0 D ec_h3 (ec20782_7070_1_18 t D (ec20782_7070_1_34 t x2111 x2112) x212) (ec20782_7070_1_109 L t p Y ec_h0 D ec_h3 (ec20782_7070_1_61 L t p Y D x2211 (ec20782_7070_1_51 L t p Y x22121 (ec20782_7070_1_52 L t p Y x221221 (ec20782_7070_1_49 L t p (ec20782_7070_1_42 L t p x22122211 x22122212) x2212222)))) (ec20782_7070_1_52 L t p Y x2221 (ec20782_7070_1_49 L t p (ec20782_7070_1_42 L t p x222211 x222212) x22222))))))) (ec20782_7070_1_19 t D (ec20782_7070_1_85 L t p Y D (ec20782_7070_1_90 L t p Y D (ec20782_7070_1_112 L t p Y ec_h0 D ec_h3 (ec20782_7070_1_38 L t (ec20782_7070_1_34 t x111 x112) x12) (ec20782_7070_1_110 L t p Y ec_h0 D ec_h3 (ec20782_7070_1_18 t D (ec20782_7070_1_34 t x2111 x2112) x212) (ec20782_7070_1_109 L t p Y ec_h0 D ec_h3 (ec20782_7070_1_61 L t p Y D x2211 (ec20782_7070_1_51 L t p Y x22121 (ec20782_7070_1_52 L t p Y x221221 (ec20782_7070_1_49 L t p (ec20782_7070_1_42 L t p x22122211 x22122212) x2212222)))) (ec20782_7070_1_52 L t p Y x2221 (ec20782_7070_1_49 L t p (ec20782_7070_1_42 L t p x222211 x222212) x22222))))))))) (And (ec20782_7070_1_16 L t (ec20782_7070_1_44 L t (ec20782_7070_1_89 L t p Y D (ec20782_7070_1_112 L t p Y ec_h0 D ec_h3 (ec20782_7070_1_38 L t (ec20782_7070_1_34 t x111 x112) x12) (ec20782_7070_1_110 L t p Y ec_h0 D ec_h3 (ec20782_7070_1_18 t D (ec20782_7070_1_34 t x2111 x2112) x212) (ec20782_7070_1_109 L t p Y ec_h0 D ec_h3 (ec20782_7070_1_61 L t p Y D x2211 (ec20782_7070_1_51 L t p Y x22121 (ec20782_7070_1_52 L t p Y x221221 (ec20782_7070_1_49 L t p (ec20782_7070_1_42 L t p x22122211 x22122212) x2212222)))) (ec20782_7070_1_52 L t p Y x2221 (ec20782_7070_1_49 L t p (ec20782_7070_1_42 L t p x222211 x222212) x22222))))))) (ec20782_7070_1_53 L t p Y (ec20782_7070_1_59 L t p Y D (ec20782_7070_1_70 L t p Y D (ec20782_7070_1_84 L t p Y D (ec20782_7070_1_90 L t p Y D (ec20782_7070_1_112 L t p Y ec_h0 D ec_h3 (ec20782_7070_1_38 L t (ec20782_7070_1_34 t x111 x112) x12) (ec20782_7070_1_110 L t p Y ec_h0 D ec_h3 (ec20782_7070_1_18 t D (ec20782_7070_1_34 t x2111 x2112) x212) (ec20782_7070_1_109 L t p Y ec_h0 D ec_h3 (ec20782_7070_1_61 L t p Y D x2211 (ec20782_7070_1_51 L t p Y x22121 (ec20782_7070_1_52 L t p Y x221221 (ec20782_7070_1_49 L t p (ec20782_7070_1_42 L t p x22122211 x22122212) x2212222)))) (ec20782_7070_1_52 L t p Y x2221 (ec20782_7070_1_49 L t p (ec20782_7070_1_42 L t p x222211 x222212) x22222))))))))))) (And (@Eq D (ec20782_7070_1_20 t D (ec20782_7070_1_85 L t p Y D (ec20782_7070_1_90 L t p Y D (ec20782_7070_1_112 L t p Y ec_h0 D ec_h3 (ec20782_7070_1_38 L t (ec20782_7070_1_34 t x111 x112) x12) (ec20782_7070_1_110 L t p Y ec_h0 D ec_h3 (ec20782_7070_1_18 t D (ec20782_7070_1_34 t x2111 x2112) x212) (ec20782_7070_1_109 L t p Y ec_h0 D ec_h3 (ec20782_7070_1_61 L t p Y D x2211 (ec20782_7070_1_51 L t p Y x22121 (ec20782_7070_1_52 L t p Y x221221 (ec20782_7070_1_49 L t p (ec20782_7070_1_42 L t p x22122211 x22122212) x2212222)))) (ec20782_7070_1_52 L t p Y x2221 (ec20782_7070_1_49 L t p (ec20782_7070_1_42 L t p x222211 x222212) x22222)))))))) (ec20782_7070_1_60 L t p Y D (ec20782_7070_1_70 L t p Y D (ec20782_7070_1_84 L t p Y D (ec20782_7070_1_90 L t p Y D (ec20782_7070_1_112 L t p Y ec_h0 D ec_h3 (ec20782_7070_1_38 L t (ec20782_7070_1_34 t x111 x112) x12) (ec20782_7070_1_110 L t p Y ec_h0 D ec_h3 (ec20782_7070_1_18 t D (ec20782_7070_1_34 t x2111 x2112) x212) (ec20782_7070_1_109 L t p Y ec_h0 D ec_h3 (ec20782_7070_1_61 L t p Y D x2211 (ec20782_7070_1_51 L t p Y x22121 (ec20782_7070_1_52 L t p Y x221221 (ec20782_7070_1_49 L t p (ec20782_7070_1_42 L t p x22122211 x22122212) x2212222)))) (ec20782_7070_1_52 L t p Y x2221 (ec20782_7070_1_49 L t p (ec20782_7070_1_42 L t p x222211 x222212) x22222)))))))))) (ec20782_7070_1_45 L t p Y (ec20782_7070_1_54 L t p Y (ec20782_7070_1_59 L t p Y D (ec20782_7070_1_70 L t p Y D (ec20782_7070_1_84 L t p Y D (ec20782_7070_1_90 L t p Y D (ec20782_7070_1_112 L t p Y ec_h0 D ec_h3 (ec20782_7070_1_38 L t (ec20782_7070_1_34 t x111 x112) x12) (ec20782_7070_1_110 L t p Y ec_h0 D ec_h3 (ec20782_7070_1_18 t D (ec20782_7070_1_34 t x2111 x2112) x212) (ec20782_7070_1_109 L t p Y ec_h0 D ec_h3 (ec20782_7070_1_61 L t p Y D x2211 (ec20782_7070_1_51 L t p Y x22121 (ec20782_7070_1_52 L t p Y x221221 (ec20782_7070_1_49 L t p (ec20782_7070_1_42 L t p x22122211 x22122212) x2212222)))) (ec20782_7070_1_52 L t p Y x2221 (ec20782_7070_1_49 L t p (ec20782_7070_1_42 L t p x222211 x222212) x22222)))))))))) (ec20782_7070_1_73 L t p Y D (ec20782_7070_1_84 L t p Y D (ec20782_7070_1_90 L t p Y D (ec20782_7070_1_112 L t p Y ec_h0 D ec_h3 (ec20782_7070_1_38 L t (ec20782_7070_1_34 t x111 x112) x12) (ec20782_7070_1_110 L t p Y ec_h0 D ec_h3 (ec20782_7070_1_18 t D (ec20782_7070_1_34 t x2111 x2112) x212) (ec20782_7070_1_109 L t p Y ec_h0 D ec_h3 (ec20782_7070_1_61 L t p Y D x2211 (ec20782_7070_1_51 L t p Y x22121 (ec20782_7070_1_52 L t p Y x221221 (ec20782_7070_1_49 L t p (ec20782_7070_1_42 L t p x22122211 x22122212) x2212222)))) (ec20782_7070_1_52 L t p Y x2221 (ec20782_7070_1_49 L t p (ec20782_7070_1_42 L t p x222211 x222212) x22222)))))))))))) ↦ ec20782_7070_1_540 L t p Y ec_h0 D ec_h3 x111 x112 x12 x2111 x2112 x212 x2211 x22121 x221221 x22122211 x22122212 x2212222 x2221 x222211 x222212 x22222 x h (OAI.NumberTheory.Transcendence.Shared.Einstein.fstEq (OAI.NumberTheory.Transcendence.CurvePeriods.Bridge.Tiles.P t) (@OAI.NumberTheory.Transcendence.CurvePeriods.Bridge.Buffer L p) (ec20782_7070_1_336 L t p x22122211 x22122212) (ec20782_7070_1_337 L t p x222211 x222212) (ec20782_7070_1_374 L t p Y ec_h0 D ec_h3 x111 x112 x12 x2111 x2112 x212 x2211 x22121 x221221 x22122211 x22122212 x2212222 x2221 x222211 x222212 x22222 h))

@[reducible] noncomputable def ec20782_7070_1_542 :
    (L : Nat) → (t : OAI.NumberTheory.Transcendence.CurvePeriods.Bridge.Tiles) → (p : OAI.NumberTheory.Transcendence.CurvePeriods.Pace L) → (Y : Type) → (ec_h0 : Fintype Y) → (D : Type) → (ec_h3 : Fintype D) → (x111 : OAI.NumberTheory.Transcendence.CurvePeriods.Bridge.Tiles.D t) → (x112 : OAI.NumberTheory.Transcendence.CurvePeriods.Bridge.Tiles.P t) → (x12 : OAI.NumberTheory.Transcendence.CurvePeriods.Bridge.Tiles.Rest t L) → (x2111 : OAI.NumberTheory.Transcendence.CurvePeriods.Bridge.Tiles.D t) → (x2112 : OAI.NumberTheory.Transcendence.CurvePeriods.Bridge.Tiles.P t) → (x212 x2211 : D) → (x22121 : OAI.NumberTheory.Transcendence.CurvePeriods.Bridge.Tiles.Rest t L) → (x221221 : @OAI.NumberTheory.Transcendence.CurvePeriods.Bridge.K₁ L p Y) → (x22122211 : OAI.NumberTheory.Transcendence.CurvePeriods.Bridge.Tiles.P t) → (x22122212 : @OAI.NumberTheory.Transcendence.CurvePeriods.Bridge.Buffer L p) → (x2212222 : OAI.NumberTheory.Transcendence.CurvePeriods.Bridge.Tiles.Tracks t L) → (x2221 : @OAI.NumberTheory.Transcendence.CurvePeriods.Bridge.K₁ L p Y) → (x222211 : OAI.NumberTheory.Transcendence.CurvePeriods.Bridge.Tiles.P t) → (x222212 : @OAI.NumberTheory.Transcendence.CurvePeriods.Bridge.Buffer L p) → (x22222 : OAI.NumberTheory.Transcendence.CurvePeriods.Bridge.Tiles.Tracks t L) → (x : @OAI.NumberTheory.Transcendence.CurvePeriods.Bridge.K₀ L p Y) → (h : And (ec20782_7070_1_6 t (ec20782_7070_1_41 L t (ec20782_7070_1_89 L t p Y D (ec20782_7070_1_112 L t p Y ec_h0 D ec_h3 (ec20782_7070_1_38 L t (ec20782_7070_1_34 t x111 x112) x12) (ec20782_7070_1_110 L t p Y ec_h0 D ec_h3 (ec20782_7070_1_18 t D (ec20782_7070_1_34 t x2111 x2112) x212) (ec20782_7070_1_109 L t p Y ec_h0 D ec_h3 (ec20782_7070_1_61 L t p Y D x2211 (ec20782_7070_1_51 L t p Y x22121 (ec20782_7070_1_52 L t p Y x221221 (ec20782_7070_1_49 L t p (ec20782_7070_1_42 L t p x22122211 x22122212) x2212222)))) (ec20782_7070_1_52 L t p Y x2221 (ec20782_7070_1_49 L t p (ec20782_7070_1_42 L t p x222211 x222212) x22222))))))) (ec20782_7070_1_19 t D (ec20782_7070_1_85 L t p Y D (ec20782_7070_1_90 L t p Y D (ec20782_7070_1_112 L t p Y ec_h0 D ec_h3 (ec20782_7070_1_38 L t (ec20782_7070_1_34 t x111 x112) x12) (ec20782_7070_1_110 L t p Y ec_h0 D ec_h3 (ec20782_7070_1_18 t D (ec20782_7070_1_34 t x2111 x2112) x212) (ec20782_7070_1_109 L t p Y ec_h0 D ec_h3 (ec20782_7070_1_61 L t p Y D x2211 (ec20782_7070_1_51 L t p Y x22121 (ec20782_7070_1_52 L t p Y x221221 (ec20782_7070_1_49 L t p (ec20782_7070_1_42 L t p x22122211 x22122212) x2212222)))) (ec20782_7070_1_52 L t p Y x2221 (ec20782_7070_1_49 L t p (ec20782_7070_1_42 L t p x222211 x222212) x22222))))))))) (And (ec20782_7070_1_16 L t (ec20782_7070_1_44 L t (ec20782_7070_1_89 L t p Y D (ec20782_7070_1_112 L t p Y ec_h0 D ec_h3 (ec20782_7070_1_38 L t (ec20782_7070_1_34 t x111 x112) x12) (ec20782_7070_1_110 L t p Y ec_h0 D ec_h3 (ec20782_7070_1_18 t D (ec20782_7070_1_34 t x2111 x2112) x212) (ec20782_7070_1_109 L t p Y ec_h0 D ec_h3 (ec20782_7070_1_61 L t p Y D x2211 (ec20782_7070_1_51 L t p Y x22121 (ec20782_7070_1_52 L t p Y x221221 (ec20782_7070_1_49 L t p (ec20782_7070_1_42 L t p x22122211 x22122212) x2212222)))) (ec20782_7070_1_52 L t p Y x2221 (ec20782_7070_1_49 L t p (ec20782_7070_1_42 L t p x222211 x222212) x22222))))))) (ec20782_7070_1_53 L t p Y (ec20782_7070_1_59 L t p Y D (ec20782_7070_1_70 L t p Y D (ec20782_7070_1_84 L t p Y D (ec20782_7070_1_90 L t p Y D (ec20782_7070_1_112 L t p Y ec_h0 D ec_h3 (ec20782_7070_1_38 L t (ec20782_7070_1_34 t x111 x112) x12) (ec20782_7070_1_110 L t p Y ec_h0 D ec_h3 (ec20782_7070_1_18 t D (ec20782_7070_1_34 t x2111 x2112) x212) (ec20782_7070_1_109 L t p Y ec_h0 D ec_h3 (ec20782_7070_1_61 L t p Y D x2211 (ec20782_7070_1_51 L t p Y x22121 (ec20782_7070_1_52 L t p Y x221221 (ec20782_7070_1_49 L t p (ec20782_7070_1_42 L t p x22122211 x22122212) x2212222)))) (ec20782_7070_1_52 L t p Y x2221 (ec20782_7070_1_49 L t p (ec20782_7070_1_42 L t p x222211 x222212) x22222))))))))))) (And (@Eq D (ec20782_7070_1_20 t D (ec20782_7070_1_85 L t p Y D (ec20782_7070_1_90 L t p Y D (ec20782_7070_1_112 L t p Y ec_h0 D ec_h3 (ec20782_7070_1_38 L t (ec20782_7070_1_34 t x111 x112) x12) (ec20782_7070_1_110 L t p Y ec_h0 D ec_h3 (ec20782_7070_1_18 t D (ec20782_7070_1_34 t x2111 x2112) x212) (ec20782_7070_1_109 L t p Y ec_h0 D ec_h3 (ec20782_7070_1_61 L t p Y D x2211 (ec20782_7070_1_51 L t p Y x22121 (ec20782_7070_1_52 L t p Y x221221 (ec20782_7070_1_49 L t p (ec20782_7070_1_42 L t p x22122211 x22122212) x2212222)))) (ec20782_7070_1_52 L t p Y x2221 (ec20782_7070_1_49 L t p (ec20782_7070_1_42 L t p x222211 x222212) x22222)))))))) (ec20782_7070_1_60 L t p Y D (ec20782_7070_1_70 L t p Y D (ec20782_7070_1_84 L t p Y D (ec20782_7070_1_90 L t p Y D (ec20782_7070_1_112 L t p Y ec_h0 D ec_h3 (ec20782_7070_1_38 L t (ec20782_7070_1_34 t x111 x112) x12) (ec20782_7070_1_110 L t p Y ec_h0 D ec_h3 (ec20782_7070_1_18 t D (ec20782_7070_1_34 t x2111 x2112) x212) (ec20782_7070_1_109 L t p Y ec_h0 D ec_h3 (ec20782_7070_1_61 L t p Y D x2211 (ec20782_7070_1_51 L t p Y x22121 (ec20782_7070_1_52 L t p Y x221221 (ec20782_7070_1_49 L t p (ec20782_7070_1_42 L t p x22122211 x22122212) x2212222)))) (ec20782_7070_1_52 L t p Y x2221 (ec20782_7070_1_49 L t p (ec20782_7070_1_42 L t p x222211 x222212) x22222)))))))))) (ec20782_7070_1_45 L t p Y (ec20782_7070_1_54 L t p Y (ec20782_7070_1_59 L t p Y D (ec20782_7070_1_70 L t p Y D (ec20782_7070_1_84 L t p Y D (ec20782_7070_1_90 L t p Y D (ec20782_7070_1_112 L t p Y ec_h0 D ec_h3 (ec20782_7070_1_38 L t (ec20782_7070_1_34 t x111 x112) x12) (ec20782_7070_1_110 L t p Y ec_h0 D ec_h3 (ec20782_7070_1_18 t D (ec20782_7070_1_34 t x2111 x2112) x212) (ec20782_7070_1_109 L t p Y ec_h0 D ec_h3 (ec20782_7070_1_61 L t p Y D x2211 (ec20782_7070_1_51 L t p Y x22121 (ec20782_7070_1_52 L t p Y x221221 (ec20782_7070_1_49 L t p (ec20782_7070_1_42 L t p x22122211 x22122212) x2212222)))) (ec20782_7070_1_52 L t p Y x2221 (ec20782_7070_1_49 L t p (ec20782_7070_1_42 L t p x222211 x222212) x22222)))))))))) (ec20782_7070_1_73 L t p Y D (ec20782_7070_1_84 L t p Y D (ec20782_7070_1_90 L t p Y D (ec20782_7070_1_112 L t p Y ec_h0 D ec_h3 (ec20782_7070_1_38 L t (ec20782_7070_1_34 t x111 x112) x12) (ec20782_7070_1_110 L t p Y ec_h0 D ec_h3 (ec20782_7070_1_18 t D (ec20782_7070_1_34 t x2111 x2112) x212) (ec20782_7070_1_109 L t p Y ec_h0 D ec_h3 (ec20782_7070_1_61 L t p Y D x2211 (ec20782_7070_1_51 L t p Y x22121 (ec20782_7070_1_52 L t p Y x221221 (ec20782_7070_1_49 L t p (ec20782_7070_1_42 L t p x22122211 x22122212) x2212222)))) (ec20782_7070_1_52 L t p Y x2221 (ec20782_7070_1_49 L t p (ec20782_7070_1_42 L t p x222211 x222212) x22222)))))))))))) → (h_1 : ec20782_7070_1_298 L t x2212222 x22222) → ec20782_7070_1_424 L t p Y ec_h0 D ec_h3 (ec20782_7070_1_425 L t p Y ec_h0 D ec_h3 (ec20782_7070_1_525 L t p Y ec_h0 D ec_h3 x112 x12 x2111 x2112 x212 x2211 x22121 x221221 x22122211 x22122212 x2212222 x2221 x222211 x222212 x22222 x111) (@Prod.mk (@Subtype Unit (ec20782_7070_1_532 L t p Y ec_h0 D ec_h3 x112 x12 x2111 x2112 x212 x2211 x22121 x221221 x22122211 x22122212 x2212222 x2221 x222211 x222212 x22222 x111)) (Prod (Prod (Prod Unit (ec20782_7070_1_29 L p Y (ec20782_7070_1_47 L p Y))) Unit) Unit) (@Subtype.mk Unit (ec20782_7070_1_532 L t p Y ec_h0 D ec_h3 x112 x12 x2111 x2112 x212 x2211 x22121 x221221 x22122211 x22122212 x2212222 x2221 x222211 x222212 x22222 x111) Unit.unit (@And.intro (ec20782_7070_1_6 t (ec20782_7070_1_522 t x112 x111) (ec20782_7070_1_523 t x2111 x2112)) (And (ec20782_7070_1_521 L t x12 x22121) (And (@Eq D x212 x2211) (ec20782_7070_1_524 L t p Y (ec20782_7070_1_427 L t p Y x221221 x22122211 x22122212 x2212222) (ec20782_7070_1_428 L t p Y x2221 x222211 x222212 x22222)))) (@ec20782_7070_1_26 t (ec20782_7070_1_522 t x112 x111) (ec20782_7070_1_523 t x2111 x2112) (OAI.NumberTheory.Transcendence.Shared.Einstein.fstEq (OAI.NumberTheory.Transcendence.CurvePeriods.Bridge.Tiles.D t) (OAI.NumberTheory.Transcendence.CurvePeriods.Bridge.Tiles.P t) (ec20782_7070_1_312 t x111 x112) (ec20782_7070_1_315 t x2111 x2112) (ec20782_7070_1_362 L t p Y ec_h0 D ec_h3 x111 x112 x12 x2111 x2112 x212 x2211 x22121 x221221 x22122211 x22122212 x2212222 x2221 x222211 x222212 x22222 h)) (OAI.NumberTheory.Transcendence.Shared.Einstein.sndEq (OAI.NumberTheory.Transcendence.CurvePeriods.Bridge.Tiles.D t) (OAI.NumberTheory.Transcendence.CurvePeriods.Bridge.Tiles.P t) (ec20782_7070_1_312 t x111 x112) (ec20782_7070_1_315 t x2111 x2112) (ec20782_7070_1_362 L t p Y ec_h0 D ec_h3 x111 x112 x12 x2111 x2112 x212 x2211 x22121 x221221 x22122211 x22122212 x2212222 x2221 x222211 x222212 x22222 h))) (ec20782_7070_1_437 L t p Y D x12 x212 x2211 x22121 x221221 x22122211 x22122212 x2212222 x2221 x222211 x222212 x22222 (@And.left (ec20782_7070_1_302 L t x12 x22121) (And (@Eq D x212 x2211) (ec20782_7070_1_325 L t p Y (ec20782_7070_1_356 L t p Y x221221 x22122211 x22122212 x2212222) (ec20782_7070_1_357 L t p Y x2221 x222211 x222212 x22222))) (ec20782_7070_1_361 L t p Y ec_h0 D ec_h3 x111 x112 x12 x2111 x2112 x212 x2211 x22121 x221221 x22122211 x22122212 x2212222 x2221 x222211 x222212 x22222 h)) (@And.left (@Eq D x212 x2211) (ec20782_7070_1_325 L t p Y (ec20782_7070_1_356 L t p Y x221221 x22122211 x22122212 x2212222) (ec20782_7070_1_357 L t p Y x2221 x222211 x222212 x22222)) (ec20782_7070_1_371 L t p Y ec_h0 D ec_h3 x111 x112 x12 x2111 x2112 x212 x2211 x22121 x221221 x22122211 x22122212 x2212222 x2221 x222211 x222212 x22222 h)) (OAI.NumberTheory.Transcendence.Shared.Einstein.fstEq (@OAI.NumberTheory.Transcendence.CurvePeriods.Bridge.K₁ L p Y) (@OAI.NumberTheory.Transcendence.CurvePeriods.Bridge.Tiles.Deck L t p) (ec20782_7070_1_356 L t p Y x221221 x22122211 x22122212 x2212222) (ec20782_7070_1_357 L t p Y x2221 x222211 x222212 x22222) (ec20782_7070_1_372 L t p Y ec_h0 D ec_h3 x111 x112 x12 x2111 x2112 x212 x2211 x22121 x221221 x22122211 x22122212 x2212222 x2221 x222211 x222212 x22222 h)) (OAI.NumberTheory.Transcendence.Shared.Einstein.fstEq (OAI.NumberTheory.Transcendence.CurvePeriods.Bridge.Tiles.P t) (@OAI.NumberTheory.Transcendence.CurvePeriods.Bridge.Buffer L p) (ec20782_7070_1_336 L t p x22122211 x22122212) (ec20782_7070_1_337 L t p x222211 x222212) (ec20782_7070_1_374 L t p Y ec_h0 D ec_h3 x111 x112 x12 x2111 x2112 x212 x2211 x22121 x221221 x22122211 x22122212 x2212222 x2221 x222211 x222212 x22222 h)) (OAI.NumberTheory.Transcendence.Shared.Einstein.sndEq (OAI.NumberTheory.Transcendence.CurvePeriods.Bridge.Tiles.P t) (@OAI.NumberTheory.Transcendence.CurvePeriods.Bridge.Buffer L p) (ec20782_7070_1_336 L t p x22122211 x22122212) (ec20782_7070_1_337 L t p x222211 x222212) (ec20782_7070_1_374 L t p Y ec_h0 D ec_h3 x111 x112 x12 x2111 x2112 x212 x2211 x22121 x221221 x22122211 x22122212 x2212222 x2221 x222211 x222212 x22222 h)) h_1))) (ec20782_7070_1_398 L p Y x))) :=
  fun (L : Nat) (t : OAI.NumberTheory.Transcendence.CurvePeriods.Bridge.Tiles) (p : OAI.NumberTheory.Transcendence.CurvePeriods.Pace L) (Y : Type) (ec_h0 : Fintype Y) (D : Type) (ec_h3 : Fintype D) (x111 : OAI.NumberTheory.Transcendence.CurvePeriods.Bridge.Tiles.D t) (x112 : OAI.NumberTheory.Transcendence.CurvePeriods.Bridge.Tiles.P t) (x12 : OAI.NumberTheory.Transcendence.CurvePeriods.Bridge.Tiles.Rest t L) (x2111 : OAI.NumberTheory.Transcendence.CurvePeriods.Bridge.Tiles.D t) (x2112 : OAI.NumberTheory.Transcendence.CurvePeriods.Bridge.Tiles.P t) (x212 x2211 : D) (x22121 : OAI.NumberTheory.Transcendence.CurvePeriods.Bridge.Tiles.Rest t L) (x221221 : @OAI.NumberTheory.Transcendence.CurvePeriods.Bridge.K₁ L p Y) (x22122211 : OAI.NumberTheory.Transcendence.CurvePeriods.Bridge.Tiles.P t) (x22122212 : @OAI.NumberTheory.Transcendence.CurvePeriods.Bridge.Buffer L p) (x2212222 : OAI.NumberTheory.Transcendence.CurvePeriods.Bridge.Tiles.Tracks t L) (x2221 : @OAI.NumberTheory.Transcendence.CurvePeriods.Bridge.K₁ L p Y) (x222211 : OAI.NumberTheory.Transcendence.CurvePeriods.Bridge.Tiles.P t) (x222212 : @OAI.NumberTheory.Transcendence.CurvePeriods.Bridge.Buffer L p) (x22222 : OAI.NumberTheory.Transcendence.CurvePeriods.Bridge.Tiles.Tracks t L) (x : @OAI.NumberTheory.Transcendence.CurvePeriods.Bridge.K₀ L p Y) (h : And (ec20782_7070_1_6 t (ec20782_7070_1_41 L t (ec20782_7070_1_89 L t p Y D (ec20782_7070_1_112 L t p Y ec_h0 D ec_h3 (ec20782_7070_1_38 L t (ec20782_7070_1_34 t x111 x112) x12) (ec20782_7070_1_110 L t p Y ec_h0 D ec_h3 (ec20782_7070_1_18 t D (ec20782_7070_1_34 t x2111 x2112) x212) (ec20782_7070_1_109 L t p Y ec_h0 D ec_h3 (ec20782_7070_1_61 L t p Y D x2211 (ec20782_7070_1_51 L t p Y x22121 (ec20782_7070_1_52 L t p Y x221221 (ec20782_7070_1_49 L t p (ec20782_7070_1_42 L t p x22122211 x22122212) x2212222)))) (ec20782_7070_1_52 L t p Y x2221 (ec20782_7070_1_49 L t p (ec20782_7070_1_42 L t p x222211 x222212) x22222))))))) (ec20782_7070_1_19 t D (ec20782_7070_1_85 L t p Y D (ec20782_7070_1_90 L t p Y D (ec20782_7070_1_112 L t p Y ec_h0 D ec_h3 (ec20782_7070_1_38 L t (ec20782_7070_1_34 t x111 x112) x12) (ec20782_7070_1_110 L t p Y ec_h0 D ec_h3 (ec20782_7070_1_18 t D (ec20782_7070_1_34 t x2111 x2112) x212) (ec20782_7070_1_109 L t p Y ec_h0 D ec_h3 (ec20782_7070_1_61 L t p Y D x2211 (ec20782_7070_1_51 L t p Y x22121 (ec20782_7070_1_52 L t p Y x221221 (ec20782_7070_1_49 L t p (ec20782_7070_1_42 L t p x22122211 x22122212) x2212222)))) (ec20782_7070_1_52 L t p Y x2221 (ec20782_7070_1_49 L t p (ec20782_7070_1_42 L t p x222211 x222212) x22222))))))))) (And (ec20782_7070_1_16 L t (ec20782_7070_1_44 L t (ec20782_7070_1_89 L t p Y D (ec20782_7070_1_112 L t p Y ec_h0 D ec_h3 (ec20782_7070_1_38 L t (ec20782_7070_1_34 t x111 x112) x12) (ec20782_7070_1_110 L t p Y ec_h0 D ec_h3 (ec20782_7070_1_18 t D (ec20782_7070_1_34 t x2111 x2112) x212) (ec20782_7070_1_109 L t p Y ec_h0 D ec_h3 (ec20782_7070_1_61 L t p Y D x2211 (ec20782_7070_1_51 L t p Y x22121 (ec20782_7070_1_52 L t p Y x221221 (ec20782_7070_1_49 L t p (ec20782_7070_1_42 L t p x22122211 x22122212) x2212222)))) (ec20782_7070_1_52 L t p Y x2221 (ec20782_7070_1_49 L t p (ec20782_7070_1_42 L t p x222211 x222212) x22222))))))) (ec20782_7070_1_53 L t p Y (ec20782_7070_1_59 L t p Y D (ec20782_7070_1_70 L t p Y D (ec20782_7070_1_84 L t p Y D (ec20782_7070_1_90 L t p Y D (ec20782_7070_1_112 L t p Y ec_h0 D ec_h3 (ec20782_7070_1_38 L t (ec20782_7070_1_34 t x111 x112) x12) (ec20782_7070_1_110 L t p Y ec_h0 D ec_h3 (ec20782_7070_1_18 t D (ec20782_7070_1_34 t x2111 x2112) x212) (ec20782_7070_1_109 L t p Y ec_h0 D ec_h3 (ec20782_7070_1_61 L t p Y D x2211 (ec20782_7070_1_51 L t p Y x22121 (ec20782_7070_1_52 L t p Y x221221 (ec20782_7070_1_49 L t p (ec20782_7070_1_42 L t p x22122211 x22122212) x2212222)))) (ec20782_7070_1_52 L t p Y x2221 (ec20782_7070_1_49 L t p (ec20782_7070_1_42 L t p x222211 x222212) x22222))))))))))) (And (@Eq D (ec20782_7070_1_20 t D (ec20782_7070_1_85 L t p Y D (ec20782_7070_1_90 L t p Y D (ec20782_7070_1_112 L t p Y ec_h0 D ec_h3 (ec20782_7070_1_38 L t (ec20782_7070_1_34 t x111 x112) x12) (ec20782_7070_1_110 L t p Y ec_h0 D ec_h3 (ec20782_7070_1_18 t D (ec20782_7070_1_34 t x2111 x2112) x212) (ec20782_7070_1_109 L t p Y ec_h0 D ec_h3 (ec20782_7070_1_61 L t p Y D x2211 (ec20782_7070_1_51 L t p Y x22121 (ec20782_7070_1_52 L t p Y x221221 (ec20782_7070_1_49 L t p (ec20782_7070_1_42 L t p x22122211 x22122212) x2212222)))) (ec20782_7070_1_52 L t p Y x2221 (ec20782_7070_1_49 L t p (ec20782_7070_1_42 L t p x222211 x222212) x22222)))))))) (ec20782_7070_1_60 L t p Y D (ec20782_7070_1_70 L t p Y D (ec20782_7070_1_84 L t p Y D (ec20782_7070_1_90 L t p Y D (ec20782_7070_1_112 L t p Y ec_h0 D ec_h3 (ec20782_7070_1_38 L t (ec20782_7070_1_34 t x111 x112) x12) (ec20782_7070_1_110 L t p Y ec_h0 D ec_h3 (ec20782_7070_1_18 t D (ec20782_7070_1_34 t x2111 x2112) x212) (ec20782_7070_1_109 L t p Y ec_h0 D ec_h3 (ec20782_7070_1_61 L t p Y D x2211 (ec20782_7070_1_51 L t p Y x22121 (ec20782_7070_1_52 L t p Y x221221 (ec20782_7070_1_49 L t p (ec20782_7070_1_42 L t p x22122211 x22122212) x2212222)))) (ec20782_7070_1_52 L t p Y x2221 (ec20782_7070_1_49 L t p (ec20782_7070_1_42 L t p x222211 x222212) x22222)))))))))) (ec20782_7070_1_45 L t p Y (ec20782_7070_1_54 L t p Y (ec20782_7070_1_59 L t p Y D (ec20782_7070_1_70 L t p Y D (ec20782_7070_1_84 L t p Y D (ec20782_7070_1_90 L t p Y D (ec20782_7070_1_112 L t p Y ec_h0 D ec_h3 (ec20782_7070_1_38 L t (ec20782_7070_1_34 t x111 x112) x12) (ec20782_7070_1_110 L t p Y ec_h0 D ec_h3 (ec20782_7070_1_18 t D (ec20782_7070_1_34 t x2111 x2112) x212) (ec20782_7070_1_109 L t p Y ec_h0 D ec_h3 (ec20782_7070_1_61 L t p Y D x2211 (ec20782_7070_1_51 L t p Y x22121 (ec20782_7070_1_52 L t p Y x221221 (ec20782_7070_1_49 L t p (ec20782_7070_1_42 L t p x22122211 x22122212) x2212222)))) (ec20782_7070_1_52 L t p Y x2221 (ec20782_7070_1_49 L t p (ec20782_7070_1_42 L t p x222211 x222212) x22222)))))))))) (ec20782_7070_1_73 L t p Y D (ec20782_7070_1_84 L t p Y D (ec20782_7070_1_90 L t p Y D (ec20782_7070_1_112 L t p Y ec_h0 D ec_h3 (ec20782_7070_1_38 L t (ec20782_7070_1_34 t x111 x112) x12) (ec20782_7070_1_110 L t p Y ec_h0 D ec_h3 (ec20782_7070_1_18 t D (ec20782_7070_1_34 t x2111 x2112) x212) (ec20782_7070_1_109 L t p Y ec_h0 D ec_h3 (ec20782_7070_1_61 L t p Y D x2211 (ec20782_7070_1_51 L t p Y x22121 (ec20782_7070_1_52 L t p Y x221221 (ec20782_7070_1_49 L t p (ec20782_7070_1_42 L t p x22122211 x22122212) x2212222)))) (ec20782_7070_1_52 L t p Y x2221 (ec20782_7070_1_49 L t p (ec20782_7070_1_42 L t p x222211 x222212) x22222)))))))))))) ↦ ec20782_7070_1_541 L t p Y ec_h0 D ec_h3 x111 x112 x12 x2111 x2112 x212 x2211 x22121 x221221 x22122211 x22122212 x2212222 x2221 x222211 x222212 x22222 x h (OAI.NumberTheory.Transcendence.Shared.Einstein.sndEq (OAI.NumberTheory.Transcendence.CurvePeriods.Bridge.Tiles.P t) (@OAI.NumberTheory.Transcendence.CurvePeriods.Bridge.Buffer L p) (ec20782_7070_1_336 L t p x22122211 x22122212) (ec20782_7070_1_337 L t p x222211 x222212) (ec20782_7070_1_374 L t p Y ec_h0 D ec_h3 x111 x112 x12 x2111 x2112 x212 x2211 x22121 x221221 x22122211 x22122212 x2212222 x2221 x222211 x222212 x22222 h))

@[reducible] noncomputable def ec20782_7070_1_543 :
    (L : Nat) → (t : OAI.NumberTheory.Transcendence.CurvePeriods.Bridge.Tiles) → (p : OAI.NumberTheory.Transcendence.CurvePeriods.Pace L) → (Y : Type) → (ec_h0 : Fintype Y) → (D : Type) → (ec_h3 : Fintype D) → (x111 : OAI.NumberTheory.Transcendence.CurvePeriods.Bridge.Tiles.D t) → (x112 : OAI.NumberTheory.Transcendence.CurvePeriods.Bridge.Tiles.P t) → (x12 : OAI.NumberTheory.Transcendence.CurvePeriods.Bridge.Tiles.Rest t L) → (x2111 : OAI.NumberTheory.Transcendence.CurvePeriods.Bridge.Tiles.D t) → (x2112 : OAI.NumberTheory.Transcendence.CurvePeriods.Bridge.Tiles.P t) → (x212 x2211 : D) → (x22121 : OAI.NumberTheory.Transcendence.CurvePeriods.Bridge.Tiles.Rest t L) → (x221221 : @OAI.NumberTheory.Transcendence.CurvePeriods.Bridge.K₁ L p Y) → (x22122211 : OAI.NumberTheory.Transcendence.CurvePeriods.Bridge.Tiles.P t) → (x22122212 : @OAI.NumberTheory.Transcendence.CurvePeriods.Bridge.Buffer L p) → (x2212222 : OAI.NumberTheory.Transcendence.CurvePeriods.Bridge.Tiles.Tracks t L) → (x2221 : @OAI.NumberTheory.Transcendence.CurvePeriods.Bridge.K₁ L p Y) → (x222211 : OAI.NumberTheory.Transcendence.CurvePeriods.Bridge.Tiles.P t) → (x222212 : @OAI.NumberTheory.Transcendence.CurvePeriods.Bridge.Buffer L p) → (x22222 : OAI.NumberTheory.Transcendence.CurvePeriods.Bridge.Tiles.Tracks t L) → (x : @OAI.NumberTheory.Transcendence.CurvePeriods.Bridge.K₀ L p Y) → (h : And (ec20782_7070_1_6 t (ec20782_7070_1_41 L t (ec20782_7070_1_89 L t p Y D (ec20782_7070_1_112 L t p Y ec_h0 D ec_h3 (ec20782_7070_1_38 L t (ec20782_7070_1_34 t x111 x112) x12) (ec20782_7070_1_110 L t p Y ec_h0 D ec_h3 (ec20782_7070_1_18 t D (ec20782_7070_1_34 t x2111 x2112) x212) (ec20782_7070_1_109 L t p Y ec_h0 D ec_h3 (ec20782_7070_1_61 L t p Y D x2211 (ec20782_7070_1_51 L t p Y x22121 (ec20782_7070_1_52 L t p Y x221221 (ec20782_7070_1_49 L t p (ec20782_7070_1_42 L t p x22122211 x22122212) x2212222)))) (ec20782_7070_1_52 L t p Y x2221 (ec20782_7070_1_49 L t p (ec20782_7070_1_42 L t p x222211 x222212) x22222))))))) (ec20782_7070_1_19 t D (ec20782_7070_1_85 L t p Y D (ec20782_7070_1_90 L t p Y D (ec20782_7070_1_112 L t p Y ec_h0 D ec_h3 (ec20782_7070_1_38 L t (ec20782_7070_1_34 t x111 x112) x12) (ec20782_7070_1_110 L t p Y ec_h0 D ec_h3 (ec20782_7070_1_18 t D (ec20782_7070_1_34 t x2111 x2112) x212) (ec20782_7070_1_109 L t p Y ec_h0 D ec_h3 (ec20782_7070_1_61 L t p Y D x2211 (ec20782_7070_1_51 L t p Y x22121 (ec20782_7070_1_52 L t p Y x221221 (ec20782_7070_1_49 L t p (ec20782_7070_1_42 L t p x22122211 x22122212) x2212222)))) (ec20782_7070_1_52 L t p Y x2221 (ec20782_7070_1_49 L t p (ec20782_7070_1_42 L t p x222211 x222212) x22222))))))))) (And (ec20782_7070_1_16 L t (ec20782_7070_1_44 L t (ec20782_7070_1_89 L t p Y D (ec20782_7070_1_112 L t p Y ec_h0 D ec_h3 (ec20782_7070_1_38 L t (ec20782_7070_1_34 t x111 x112) x12) (ec20782_7070_1_110 L t p Y ec_h0 D ec_h3 (ec20782_7070_1_18 t D (ec20782_7070_1_34 t x2111 x2112) x212) (ec20782_7070_1_109 L t p Y ec_h0 D ec_h3 (ec20782_7070_1_61 L t p Y D x2211 (ec20782_7070_1_51 L t p Y x22121 (ec20782_7070_1_52 L t p Y x221221 (ec20782_7070_1_49 L t p (ec20782_7070_1_42 L t p x22122211 x22122212) x2212222)))) (ec20782_7070_1_52 L t p Y x2221 (ec20782_7070_1_49 L t p (ec20782_7070_1_42 L t p x222211 x222212) x22222))))))) (ec20782_7070_1_53 L t p Y (ec20782_7070_1_59 L t p Y D (ec20782_7070_1_70 L t p Y D (ec20782_7070_1_84 L t p Y D (ec20782_7070_1_90 L t p Y D (ec20782_7070_1_112 L t p Y ec_h0 D ec_h3 (ec20782_7070_1_38 L t (ec20782_7070_1_34 t x111 x112) x12) (ec20782_7070_1_110 L t p Y ec_h0 D ec_h3 (ec20782_7070_1_18 t D (ec20782_7070_1_34 t x2111 x2112) x212) (ec20782_7070_1_109 L t p Y ec_h0 D ec_h3 (ec20782_7070_1_61 L t p Y D x2211 (ec20782_7070_1_51 L t p Y x22121 (ec20782_7070_1_52 L t p Y x221221 (ec20782_7070_1_49 L t p (ec20782_7070_1_42 L t p x22122211 x22122212) x2212222)))) (ec20782_7070_1_52 L t p Y x2221 (ec20782_7070_1_49 L t p (ec20782_7070_1_42 L t p x222211 x222212) x22222))))))))))) (And (@Eq D (ec20782_7070_1_20 t D (ec20782_7070_1_85 L t p Y D (ec20782_7070_1_90 L t p Y D (ec20782_7070_1_112 L t p Y ec_h0 D ec_h3 (ec20782_7070_1_38 L t (ec20782_7070_1_34 t x111 x112) x12) (ec20782_7070_1_110 L t p Y ec_h0 D ec_h3 (ec20782_7070_1_18 t D (ec20782_7070_1_34 t x2111 x2112) x212) (ec20782_7070_1_109 L t p Y ec_h0 D ec_h3 (ec20782_7070_1_61 L t p Y D x2211 (ec20782_7070_1_51 L t p Y x22121 (ec20782_7070_1_52 L t p Y x221221 (ec20782_7070_1_49 L t p (ec20782_7070_1_42 L t p x22122211 x22122212) x2212222)))) (ec20782_7070_1_52 L t p Y x2221 (ec20782_7070_1_49 L t p (ec20782_7070_1_42 L t p x222211 x222212) x22222)))))))) (ec20782_7070_1_60 L t p Y D (ec20782_7070_1_70 L t p Y D (ec20782_7070_1_84 L t p Y D (ec20782_7070_1_90 L t p Y D (ec20782_7070_1_112 L t p Y ec_h0 D ec_h3 (ec20782_7070_1_38 L t (ec20782_7070_1_34 t x111 x112) x12) (ec20782_7070_1_110 L t p Y ec_h0 D ec_h3 (ec20782_7070_1_18 t D (ec20782_7070_1_34 t x2111 x2112) x212) (ec20782_7070_1_109 L t p Y ec_h0 D ec_h3 (ec20782_7070_1_61 L t p Y D x2211 (ec20782_7070_1_51 L t p Y x22121 (ec20782_7070_1_52 L t p Y x221221 (ec20782_7070_1_49 L t p (ec20782_7070_1_42 L t p x22122211 x22122212) x2212222)))) (ec20782_7070_1_52 L t p Y x2221 (ec20782_7070_1_49 L t p (ec20782_7070_1_42 L t p x222211 x222212) x22222)))))))))) (ec20782_7070_1_45 L t p Y (ec20782_7070_1_54 L t p Y (ec20782_7070_1_59 L t p Y D (ec20782_7070_1_70 L t p Y D (ec20782_7070_1_84 L t p Y D (ec20782_7070_1_90 L t p Y D (ec20782_7070_1_112 L t p Y ec_h0 D ec_h3 (ec20782_7070_1_38 L t (ec20782_7070_1_34 t x111 x112) x12) (ec20782_7070_1_110 L t p Y ec_h0 D ec_h3 (ec20782_7070_1_18 t D (ec20782_7070_1_34 t x2111 x2112) x212) (ec20782_7070_1_109 L t p Y ec_h0 D ec_h3 (ec20782_7070_1_61 L t p Y D x2211 (ec20782_7070_1_51 L t p Y x22121 (ec20782_7070_1_52 L t p Y x221221 (ec20782_7070_1_49 L t p (ec20782_7070_1_42 L t p x22122211 x22122212) x2212222)))) (ec20782_7070_1_52 L t p Y x2221 (ec20782_7070_1_49 L t p (ec20782_7070_1_42 L t p x222211 x222212) x22222)))))))))) (ec20782_7070_1_73 L t p Y D (ec20782_7070_1_84 L t p Y D (ec20782_7070_1_90 L t p Y D (ec20782_7070_1_112 L t p Y ec_h0 D ec_h3 (ec20782_7070_1_38 L t (ec20782_7070_1_34 t x111 x112) x12) (ec20782_7070_1_110 L t p Y ec_h0 D ec_h3 (ec20782_7070_1_18 t D (ec20782_7070_1_34 t x2111 x2112) x212) (ec20782_7070_1_109 L t p Y ec_h0 D ec_h3 (ec20782_7070_1_61 L t p Y D x2211 (ec20782_7070_1_51 L t p Y x22121 (ec20782_7070_1_52 L t p Y x221221 (ec20782_7070_1_49 L t p (ec20782_7070_1_42 L t p x22122211 x22122212) x2212222)))) (ec20782_7070_1_52 L t p Y x2221 (ec20782_7070_1_49 L t p (ec20782_7070_1_42 L t p x222211 x222212) x22222)))))))))))) → ec20782_7070_1_424 L t p Y ec_h0 D ec_h3 (ec20782_7070_1_425 L t p Y ec_h0 D ec_h3 (ec20782_7070_1_525 L t p Y ec_h0 D ec_h3 x112 x12 x2111 x2112 x212 x2211 x22121 x221221 x22122211 x22122212 x2212222 x2221 x222211 x222212 x22222 x111) (@Prod.mk (@Subtype Unit (ec20782_7070_1_532 L t p Y ec_h0 D ec_h3 x112 x12 x2111 x2112 x212 x2211 x22121 x221221 x22122211 x22122212 x2212222 x2221 x222211 x222212 x22222 x111)) (Prod (Prod (Prod Unit (ec20782_7070_1_29 L p Y (ec20782_7070_1_47 L p Y))) Unit) Unit) (@Subtype.mk Unit (ec20782_7070_1_532 L t p Y ec_h0 D ec_h3 x112 x12 x2111 x2112 x212 x2211 x22121 x221221 x22122211 x22122212 x2212222 x2221 x222211 x222212 x22222 x111) Unit.unit (@And.intro (ec20782_7070_1_6 t (ec20782_7070_1_522 t x112 x111) (ec20782_7070_1_523 t x2111 x2112)) (And (ec20782_7070_1_521 L t x12 x22121) (And (@Eq D x212 x2211) (ec20782_7070_1_524 L t p Y (ec20782_7070_1_427 L t p Y x221221 x22122211 x22122212 x2212222) (ec20782_7070_1_428 L t p Y x2221 x222211 x222212 x22222)))) (@ec20782_7070_1_26 t (ec20782_7070_1_522 t x112 x111) (ec20782_7070_1_523 t x2111 x2112) (OAI.NumberTheory.Transcendence.Shared.Einstein.fstEq (OAI.NumberTheory.Transcendence.CurvePeriods.Bridge.Tiles.D t) (OAI.NumberTheory.Transcendence.CurvePeriods.Bridge.Tiles.P t) (ec20782_7070_1_312 t x111 x112) (ec20782_7070_1_315 t x2111 x2112) (ec20782_7070_1_362 L t p Y ec_h0 D ec_h3 x111 x112 x12 x2111 x2112 x212 x2211 x22121 x221221 x22122211 x22122212 x2212222 x2221 x222211 x222212 x22222 h)) (OAI.NumberTheory.Transcendence.Shared.Einstein.sndEq (OAI.NumberTheory.Transcendence.CurvePeriods.Bridge.Tiles.D t) (OAI.NumberTheory.Transcendence.CurvePeriods.Bridge.Tiles.P t) (ec20782_7070_1_312 t x111 x112) (ec20782_7070_1_315 t x2111 x2112) (ec20782_7070_1_362 L t p Y ec_h0 D ec_h3 x111 x112 x12 x2111 x2112 x212 x2211 x22121 x221221 x22122211 x22122212 x2212222 x2221 x222211 x222212 x22222 h))) (ec20782_7070_1_437 L t p Y D x12 x212 x2211 x22121 x221221 x22122211 x22122212 x2212222 x2221 x222211 x222212 x22222 (@And.left (ec20782_7070_1_302 L t x12 x22121) (And (@Eq D x212 x2211) (ec20782_7070_1_325 L t p Y (ec20782_7070_1_356 L t p Y x221221 x22122211 x22122212 x2212222) (ec20782_7070_1_357 L t p Y x2221 x222211 x222212 x22222))) (ec20782_7070_1_361 L t p Y ec_h0 D ec_h3 x111 x112 x12 x2111 x2112 x212 x2211 x22121 x221221 x22122211 x22122212 x2212222 x2221 x222211 x222212 x22222 h)) (@And.left (@Eq D x212 x2211) (ec20782_7070_1_325 L t p Y (ec20782_7070_1_356 L t p Y x221221 x22122211 x22122212 x2212222) (ec20782_7070_1_357 L t p Y x2221 x222211 x222212 x22222)) (ec20782_7070_1_371 L t p Y ec_h0 D ec_h3 x111 x112 x12 x2111 x2112 x212 x2211 x22121 x221221 x22122211 x22122212 x2212222 x2221 x222211 x222212 x22222 h)) (OAI.NumberTheory.Transcendence.Shared.Einstein.fstEq (@OAI.NumberTheory.Transcendence.CurvePeriods.Bridge.K₁ L p Y) (@OAI.NumberTheory.Transcendence.CurvePeriods.Bridge.Tiles.Deck L t p) (ec20782_7070_1_356 L t p Y x221221 x22122211 x22122212 x2212222) (ec20782_7070_1_357 L t p Y x2221 x222211 x222212 x22222) (ec20782_7070_1_372 L t p Y ec_h0 D ec_h3 x111 x112 x12 x2111 x2112 x212 x2211 x22121 x221221 x22122211 x22122212 x2212222 x2221 x222211 x222212 x22222 h)) (OAI.NumberTheory.Transcendence.Shared.Einstein.fstEq (OAI.NumberTheory.Transcendence.CurvePeriods.Bridge.Tiles.P t) (@OAI.NumberTheory.Transcendence.CurvePeriods.Bridge.Buffer L p) (ec20782_7070_1_336 L t p x22122211 x22122212) (ec20782_7070_1_337 L t p x222211 x222212) (ec20782_7070_1_374 L t p Y ec_h0 D ec_h3 x111 x112 x12 x2111 x2112 x212 x2211 x22121 x221221 x22122211 x22122212 x2212222 x2221 x222211 x222212 x22222 h)) (OAI.NumberTheory.Transcendence.Shared.Einstein.sndEq (OAI.NumberTheory.Transcendence.CurvePeriods.Bridge.Tiles.P t) (@OAI.NumberTheory.Transcendence.CurvePeriods.Bridge.Buffer L p) (ec20782_7070_1_336 L t p x22122211 x22122212) (ec20782_7070_1_337 L t p x222211 x222212) (ec20782_7070_1_374 L t p Y ec_h0 D ec_h3 x111 x112 x12 x2111 x2112 x212 x2211 x22121 x221221 x22122211 x22122212 x2212222 x2221 x222211 x222212 x22222 h)) (OAI.NumberTheory.Transcendence.Shared.Einstein.sndEq (@OAI.NumberTheory.Transcendence.CurvePeriods.Bridge.Tiles.Head L t p) (OAI.NumberTheory.Transcendence.CurvePeriods.Bridge.Tiles.Tracks t L) (ec20782_7070_1_350 L t p x22122211 x22122212 x2212222) (ec20782_7070_1_352 L t p x222211 x222212 x22222) (ec20782_7070_1_373 L t p Y ec_h0 D ec_h3 x111 x112 x12 x2111 x2112 x212 x2211 x22121 x221221 x22122211 x22122212 x2212222 x2221 x222211 x222212 x22222 h))))) (ec20782_7070_1_398 L p Y x))) :=
  fun (L : Nat) (t : OAI.NumberTheory.Transcendence.CurvePeriods.Bridge.Tiles) (p : OAI.NumberTheory.Transcendence.CurvePeriods.Pace L) (Y : Type) (ec_h0 : Fintype Y) (D : Type) (ec_h3 : Fintype D) (x111 : OAI.NumberTheory.Transcendence.CurvePeriods.Bridge.Tiles.D t) (x112 : OAI.NumberTheory.Transcendence.CurvePeriods.Bridge.Tiles.P t) (x12 : OAI.NumberTheory.Transcendence.CurvePeriods.Bridge.Tiles.Rest t L) (x2111 : OAI.NumberTheory.Transcendence.CurvePeriods.Bridge.Tiles.D t) (x2112 : OAI.NumberTheory.Transcendence.CurvePeriods.Bridge.Tiles.P t) (x212 x2211 : D) (x22121 : OAI.NumberTheory.Transcendence.CurvePeriods.Bridge.Tiles.Rest t L) (x221221 : @OAI.NumberTheory.Transcendence.CurvePeriods.Bridge.K₁ L p Y) (x22122211 : OAI.NumberTheory.Transcendence.CurvePeriods.Bridge.Tiles.P t) (x22122212 : @OAI.NumberTheory.Transcendence.CurvePeriods.Bridge.Buffer L p) (x2212222 : OAI.NumberTheory.Transcendence.CurvePeriods.Bridge.Tiles.Tracks t L) (x2221 : @OAI.NumberTheory.Transcendence.CurvePeriods.Bridge.K₁ L p Y) (x222211 : OAI.NumberTheory.Transcendence.CurvePeriods.Bridge.Tiles.P t) (x222212 : @OAI.NumberTheory.Transcendence.CurvePeriods.Bridge.Buffer L p) (x22222 : OAI.NumberTheory.Transcendence.CurvePeriods.Bridge.Tiles.Tracks t L) (x : @OAI.NumberTheory.Transcendence.CurvePeriods.Bridge.K₀ L p Y) (h : And (ec20782_7070_1_6 t (ec20782_7070_1_41 L t (ec20782_7070_1_89 L t p Y D (ec20782_7070_1_112 L t p Y ec_h0 D ec_h3 (ec20782_7070_1_38 L t (ec20782_7070_1_34 t x111 x112) x12) (ec20782_7070_1_110 L t p Y ec_h0 D ec_h3 (ec20782_7070_1_18 t D (ec20782_7070_1_34 t x2111 x2112) x212) (ec20782_7070_1_109 L t p Y ec_h0 D ec_h3 (ec20782_7070_1_61 L t p Y D x2211 (ec20782_7070_1_51 L t p Y x22121 (ec20782_7070_1_52 L t p Y x221221 (ec20782_7070_1_49 L t p (ec20782_7070_1_42 L t p x22122211 x22122212) x2212222)))) (ec20782_7070_1_52 L t p Y x2221 (ec20782_7070_1_49 L t p (ec20782_7070_1_42 L t p x222211 x222212) x22222))))))) (ec20782_7070_1_19 t D (ec20782_7070_1_85 L t p Y D (ec20782_7070_1_90 L t p Y D (ec20782_7070_1_112 L t p Y ec_h0 D ec_h3 (ec20782_7070_1_38 L t (ec20782_7070_1_34 t x111 x112) x12) (ec20782_7070_1_110 L t p Y ec_h0 D ec_h3 (ec20782_7070_1_18 t D (ec20782_7070_1_34 t x2111 x2112) x212) (ec20782_7070_1_109 L t p Y ec_h0 D ec_h3 (ec20782_7070_1_61 L t p Y D x2211 (ec20782_7070_1_51 L t p Y x22121 (ec20782_7070_1_52 L t p Y x221221 (ec20782_7070_1_49 L t p (ec20782_7070_1_42 L t p x22122211 x22122212) x2212222)))) (ec20782_7070_1_52 L t p Y x2221 (ec20782_7070_1_49 L t p (ec20782_7070_1_42 L t p x222211 x222212) x22222))))))))) (And (ec20782_7070_1_16 L t (ec20782_7070_1_44 L t (ec20782_7070_1_89 L t p Y D (ec20782_7070_1_112 L t p Y ec_h0 D ec_h3 (ec20782_7070_1_38 L t (ec20782_7070_1_34 t x111 x112) x12) (ec20782_7070_1_110 L t p Y ec_h0 D ec_h3 (ec20782_7070_1_18 t D (ec20782_7070_1_34 t x2111 x2112) x212) (ec20782_7070_1_109 L t p Y ec_h0 D ec_h3 (ec20782_7070_1_61 L t p Y D x2211 (ec20782_7070_1_51 L t p Y x22121 (ec20782_7070_1_52 L t p Y x221221 (ec20782_7070_1_49 L t p (ec20782_7070_1_42 L t p x22122211 x22122212) x2212222)))) (ec20782_7070_1_52 L t p Y x2221 (ec20782_7070_1_49 L t p (ec20782_7070_1_42 L t p x222211 x222212) x22222))))))) (ec20782_7070_1_53 L t p Y (ec20782_7070_1_59 L t p Y D (ec20782_7070_1_70 L t p Y D (ec20782_7070_1_84 L t p Y D (ec20782_7070_1_90 L t p Y D (ec20782_7070_1_112 L t p Y ec_h0 D ec_h3 (ec20782_7070_1_38 L t (ec20782_7070_1_34 t x111 x112) x12) (ec20782_7070_1_110 L t p Y ec_h0 D ec_h3 (ec20782_7070_1_18 t D (ec20782_7070_1_34 t x2111 x2112) x212) (ec20782_7070_1_109 L t p Y ec_h0 D ec_h3 (ec20782_7070_1_61 L t p Y D x2211 (ec20782_7070_1_51 L t p Y x22121 (ec20782_7070_1_52 L t p Y x221221 (ec20782_7070_1_49 L t p (ec20782_7070_1_42 L t p x22122211 x22122212) x2212222)))) (ec20782_7070_1_52 L t p Y x2221 (ec20782_7070_1_49 L t p (ec20782_7070_1_42 L t p x222211 x222212) x22222))))))))))) (And (@Eq D (ec20782_7070_1_20 t D (ec20782_7070_1_85 L t p Y D (ec20782_7070_1_90 L t p Y D (ec20782_7070_1_112 L t p Y ec_h0 D ec_h3 (ec20782_7070_1_38 L t (ec20782_7070_1_34 t x111 x112) x12) (ec20782_7070_1_110 L t p Y ec_h0 D ec_h3 (ec20782_7070_1_18 t D (ec20782_7070_1_34 t x2111 x2112) x212) (ec20782_7070_1_109 L t p Y ec_h0 D ec_h3 (ec20782_7070_1_61 L t p Y D x2211 (ec20782_7070_1_51 L t p Y x22121 (ec20782_7070_1_52 L t p Y x221221 (ec20782_7070_1_49 L t p (ec20782_7070_1_42 L t p x22122211 x22122212) x2212222)))) (ec20782_7070_1_52 L t p Y x2221 (ec20782_7070_1_49 L t p (ec20782_7070_1_42 L t p x222211 x222212) x22222)))))))) (ec20782_7070_1_60 L t p Y D (ec20782_7070_1_70 L t p Y D (ec20782_7070_1_84 L t p Y D (ec20782_7070_1_90 L t p Y D (ec20782_7070_1_112 L t p Y ec_h0 D ec_h3 (ec20782_7070_1_38 L t (ec20782_7070_1_34 t x111 x112) x12) (ec20782_7070_1_110 L t p Y ec_h0 D ec_h3 (ec20782_7070_1_18 t D (ec20782_7070_1_34 t x2111 x2112) x212) (ec20782_7070_1_109 L t p Y ec_h0 D ec_h3 (ec20782_7070_1_61 L t p Y D x2211 (ec20782_7070_1_51 L t p Y x22121 (ec20782_7070_1_52 L t p Y x221221 (ec20782_7070_1_49 L t p (ec20782_7070_1_42 L t p x22122211 x22122212) x2212222)))) (ec20782_7070_1_52 L t p Y x2221 (ec20782_7070_1_49 L t p (ec20782_7070_1_42 L t p x222211 x222212) x22222)))))))))) (ec20782_7070_1_45 L t p Y (ec20782_7070_1_54 L t p Y (ec20782_7070_1_59 L t p Y D (ec20782_7070_1_70 L t p Y D (ec20782_7070_1_84 L t p Y D (ec20782_7070_1_90 L t p Y D (ec20782_7070_1_112 L t p Y ec_h0 D ec_h3 (ec20782_7070_1_38 L t (ec20782_7070_1_34 t x111 x112) x12) (ec20782_7070_1_110 L t p Y ec_h0 D ec_h3 (ec20782_7070_1_18 t D (ec20782_7070_1_34 t x2111 x2112) x212) (ec20782_7070_1_109 L t p Y ec_h0 D ec_h3 (ec20782_7070_1_61 L t p Y D x2211 (ec20782_7070_1_51 L t p Y x22121 (ec20782_7070_1_52 L t p Y x221221 (ec20782_7070_1_49 L t p (ec20782_7070_1_42 L t p x22122211 x22122212) x2212222)))) (ec20782_7070_1_52 L t p Y x2221 (ec20782_7070_1_49 L t p (ec20782_7070_1_42 L t p x222211 x222212) x22222)))))))))) (ec20782_7070_1_73 L t p Y D (ec20782_7070_1_84 L t p Y D (ec20782_7070_1_90 L t p Y D (ec20782_7070_1_112 L t p Y ec_h0 D ec_h3 (ec20782_7070_1_38 L t (ec20782_7070_1_34 t x111 x112) x12) (ec20782_7070_1_110 L t p Y ec_h0 D ec_h3 (ec20782_7070_1_18 t D (ec20782_7070_1_34 t x2111 x2112) x212) (ec20782_7070_1_109 L t p Y ec_h0 D ec_h3 (ec20782_7070_1_61 L t p Y D x2211 (ec20782_7070_1_51 L t p Y x22121 (ec20782_7070_1_52 L t p Y x221221 (ec20782_7070_1_49 L t p (ec20782_7070_1_42 L t p x22122211 x22122212) x2212222)))) (ec20782_7070_1_52 L t p Y x2221 (ec20782_7070_1_49 L t p (ec20782_7070_1_42 L t p x222211 x222212) x22222)))))))))))) ↦ ec20782_7070_1_542 L t p Y ec_h0 D ec_h3 x111 x112 x12 x2111 x2112 x212 x2211 x22121 x221221 x22122211 x22122212 x2212222 x2221 x222211 x222212 x22222 x h (OAI.NumberTheory.Transcendence.Shared.Einstein.sndEq (@OAI.NumberTheory.Transcendence.CurvePeriods.Bridge.Tiles.Head L t p) (OAI.NumberTheory.Transcendence.CurvePeriods.Bridge.Tiles.Tracks t L) (ec20782_7070_1_350 L t p x22122211 x22122212 x2212222) (ec20782_7070_1_352 L t p x222211 x222212 x22222) (ec20782_7070_1_373 L t p Y ec_h0 D ec_h3 x111 x112 x12 x2111 x2112 x212 x2211 x22121 x221221 x22122211 x22122212 x2212222 x2221 x222211 x222212 x22222 h))

@[reducible] noncomputable def ec20782_7070_1_544 :
    (L : Nat) → (t : OAI.NumberTheory.Transcendence.CurvePeriods.Bridge.Tiles) → (p : OAI.NumberTheory.Transcendence.CurvePeriods.Pace L) → (Y : Type) → (ec_h0 : Fintype Y) → (D : Type) → (ec_h3 : Fintype D) → @Sigma (OAI.NumberTheory.Transcendence.CurvePeriods.Shape.Idx (ec20782_7070_1_108 L t p Y ec_h0 D ec_h3)) (ec20782_7070_1_114 L t p Y ec_h0 D ec_h3) → OAI.NumberTheory.Transcendence.CurvePeriods.Shape.C (ec20782_7070_1_108 L t p Y ec_h0 D ec_h3) :=
  fun (L : Nat) (t : OAI.NumberTheory.Transcendence.CurvePeriods.Bridge.Tiles) (p : OAI.NumberTheory.Transcendence.CurvePeriods.Pace L) (Y : Type) (ec_h0 : Fintype Y) (D : Type) (ec_h3 : Fintype D) (w : @Sigma (OAI.NumberTheory.Transcendence.CurvePeriods.Shape.Idx (ec20782_7070_1_108 L t p Y ec_h0 D ec_h3)) (ec20782_7070_1_114 L t p Y ec_h0 D ec_h3)) ↦ w.1.2.2.2

@[reducible] noncomputable def ec20782_7070_1_545 :
    (L : Nat) → (t : OAI.NumberTheory.Transcendence.CurvePeriods.Bridge.Tiles) → (p : OAI.NumberTheory.Transcendence.CurvePeriods.Pace L) → (Y : Type) → (ec_h0 : Fintype Y) → (D : Type) → (ec_h3 : Fintype D) → @Sigma (OAI.NumberTheory.Transcendence.CurvePeriods.Shape.Idx (ec20782_7070_1_108 L t p Y ec_h0 D ec_h3)) (ec20782_7070_1_114 L t p Y ec_h0 D ec_h3) → OAI.NumberTheory.Transcendence.CurvePeriods.Bridge.Tiles.Track t :=
  fun (L : Nat) (t : OAI.NumberTheory.Transcendence.CurvePeriods.Bridge.Tiles) (p : OAI.NumberTheory.Transcendence.CurvePeriods.Pace L) (Y : Type) (ec_h0 : Fintype Y) (D : Type) (ec_h3 : Fintype D) (w : @Sigma (OAI.NumberTheory.Transcendence.CurvePeriods.Shape.Idx (ec20782_7070_1_108 L t p Y ec_h0 D ec_h3)) (ec20782_7070_1_114 L t p Y ec_h0 D ec_h3)) ↦ w.1.2.1.1

@[reducible] noncomputable def ec20782_7070_1_546 :
    (L : Nat) → (t : OAI.NumberTheory.Transcendence.CurvePeriods.Bridge.Tiles) → (p : OAI.NumberTheory.Transcendence.CurvePeriods.Pace L) → (Y : Type) → (ec_h0 : Fintype Y) → (D : Type) → (ec_h3 : Fintype D) → @Sigma (OAI.NumberTheory.Transcendence.CurvePeriods.Shape.Idx (ec20782_7070_1_108 L t p Y ec_h0 D ec_h3)) (ec20782_7070_1_114 L t p Y ec_h0 D ec_h3) → OAI.NumberTheory.Transcendence.CurvePeriods.Shape.B (ec20782_7070_1_108 L t p Y ec_h0 D ec_h3) :=
  fun (L : Nat) (t : OAI.NumberTheory.Transcendence.CurvePeriods.Bridge.Tiles) (p : OAI.NumberTheory.Transcendence.CurvePeriods.Pace L) (Y : Type) (ec_h0 : Fintype Y) (D : Type) (ec_h3 : Fintype D) (w : @Sigma (OAI.NumberTheory.Transcendence.CurvePeriods.Shape.Idx (ec20782_7070_1_108 L t p Y ec_h0 D ec_h3)) (ec20782_7070_1_114 L t p Y ec_h0 D ec_h3)) ↦ w.1.2.2.1

@[reducible] noncomputable def ec20782_7070_1_547 :
    (L : Nat) → (t : OAI.NumberTheory.Transcendence.CurvePeriods.Bridge.Tiles) → (p : OAI.NumberTheory.Transcendence.CurvePeriods.Pace L) → (Y : Type) → (ec_h0 : Fintype Y) → (D : Type) → (ec_h3 : Fintype D) → @Sigma (OAI.NumberTheory.Transcendence.CurvePeriods.Shape.Idx (ec20782_7070_1_108 L t p Y ec_h0 D ec_h3)) (ec20782_7070_1_114 L t p Y ec_h0 D ec_h3) → Prod (OAI.NumberTheory.Transcendence.CurvePeriods.Bridge.Tiles.Rest t L) (@OAI.NumberTheory.Transcendence.CurvePeriods.Bridge.Aft L t p Y) :=
  fun (L : Nat) (t : OAI.NumberTheory.Transcendence.CurvePeriods.Bridge.Tiles) (p : OAI.NumberTheory.Transcendence.CurvePeriods.Pace L) (Y : Type) (ec_h0 : Fintype Y) (D : Type) (ec_h3 : Fintype D) (w : @Sigma (OAI.NumberTheory.Transcendence.CurvePeriods.Shape.Idx (ec20782_7070_1_108 L t p Y ec_h0 D ec_h3)) (ec20782_7070_1_114 L t p Y ec_h0 D ec_h3)) ↦ (ec20782_7070_1_546 L t p Y ec_h0 D ec_h3 w).2

@[reducible] noncomputable def ec20782_7070_1_548 :
    (L : Nat) → (t : OAI.NumberTheory.Transcendence.CurvePeriods.Bridge.Tiles) → (p : OAI.NumberTheory.Transcendence.CurvePeriods.Pace L) → (Y : Type) → (ec_h0 : Fintype Y) → (D : Type) → (ec_h3 : Fintype D) → @Sigma (OAI.NumberTheory.Transcendence.CurvePeriods.Shape.Idx (ec20782_7070_1_108 L t p Y ec_h0 D ec_h3)) (ec20782_7070_1_114 L t p Y ec_h0 D ec_h3) → @OAI.NumberTheory.Transcendence.CurvePeriods.Bridge.Tiles.Deck L t p :=
  fun (L : Nat) (t : OAI.NumberTheory.Transcendence.CurvePeriods.Bridge.Tiles) (p : OAI.NumberTheory.Transcendence.CurvePeriods.Pace L) (Y : Type) (ec_h0 : Fintype Y) (D : Type) (ec_h3 : Fintype D) (w : @Sigma (OAI.NumberTheory.Transcendence.CurvePeriods.Shape.Idx (ec20782_7070_1_108 L t p Y ec_h0 D ec_h3)) (ec20782_7070_1_114 L t p Y ec_h0 D ec_h3)) ↦ (ec20782_7070_1_544 L t p Y ec_h0 D ec_h3 w).2

@[reducible] noncomputable def ec20782_7070_1_549 :
    (L : Nat) → (t : OAI.NumberTheory.Transcendence.CurvePeriods.Bridge.Tiles) → (p : OAI.NumberTheory.Transcendence.CurvePeriods.Pace L) → (Y : Type) → (ec_h0 : Fintype Y) → (D : Type) → (ec_h3 : Fintype D) → @Sigma (OAI.NumberTheory.Transcendence.CurvePeriods.Shape.Idx (ec20782_7070_1_108 L t p Y ec_h0 D ec_h3)) (ec20782_7070_1_114 L t p Y ec_h0 D ec_h3) → @OAI.NumberTheory.Transcendence.CurvePeriods.Bridge.Tiles.Head L t p :=
  fun (L : Nat) (t : OAI.NumberTheory.Transcendence.CurvePeriods.Bridge.Tiles) (p : OAI.NumberTheory.Transcendence.CurvePeriods.Pace L) (Y : Type) (ec_h0 : Fintype Y) (D : Type) (ec_h3 : Fintype D) (w : @Sigma (OAI.NumberTheory.Transcendence.CurvePeriods.Shape.Idx (ec20782_7070_1_108 L t p Y ec_h0 D ec_h3)) (ec20782_7070_1_114 L t p Y ec_h0 D ec_h3)) ↦ (ec20782_7070_1_548 L t p Y ec_h0 D ec_h3 w).1

@[reducible] noncomputable def ec20782_7070_1_550 :
    (L : Nat) → (t : OAI.NumberTheory.Transcendence.CurvePeriods.Bridge.Tiles) → (p : OAI.NumberTheory.Transcendence.CurvePeriods.Pace L) → (Y : Type) → (ec_h0 : Fintype Y) → (D : Type) → (ec_h3 : Fintype D) → @Sigma (OAI.NumberTheory.Transcendence.CurvePeriods.Shape.Idx (ec20782_7070_1_108 L t p Y ec_h0 D ec_h3)) (ec20782_7070_1_114 L t p Y ec_h0 D ec_h3) → @OAI.NumberTheory.Transcendence.CurvePeriods.Bridge.Aft L t p Y :=
  fun (L : Nat) (t : OAI.NumberTheory.Transcendence.CurvePeriods.Bridge.Tiles) (p : OAI.NumberTheory.Transcendence.CurvePeriods.Pace L) (Y : Type) (ec_h0 : Fintype Y) (D : Type) (ec_h3 : Fintype D) (w : @Sigma (OAI.NumberTheory.Transcendence.CurvePeriods.Shape.Idx (ec20782_7070_1_108 L t p Y ec_h0 D ec_h3)) (ec20782_7070_1_114 L t p Y ec_h0 D ec_h3)) ↦ (ec20782_7070_1_547 L t p Y ec_h0 D ec_h3 w).2

@[reducible] noncomputable def ec20782_7070_1_551 :
    (L : Nat) → (t : OAI.NumberTheory.Transcendence.CurvePeriods.Bridge.Tiles) → (p : OAI.NumberTheory.Transcendence.CurvePeriods.Pace L) → (Y : Type) → (ec_h0 : Fintype Y) → (D : Type) → (ec_h3 : Fintype D) → @Sigma (OAI.NumberTheory.Transcendence.CurvePeriods.Shape.Idx (ec20782_7070_1_108 L t p Y ec_h0 D ec_h3)) (ec20782_7070_1_114 L t p Y ec_h0 D ec_h3) → @OAI.NumberTheory.Transcendence.CurvePeriods.Bridge.Tiles.Deck L t p :=
  fun (L : Nat) (t : OAI.NumberTheory.Transcendence.CurvePeriods.Bridge.Tiles) (p : OAI.NumberTheory.Transcendence.CurvePeriods.Pace L) (Y : Type) (ec_h0 : Fintype Y) (D : Type) (ec_h3 : Fintype D) (w : @Sigma (OAI.NumberTheory.Transcendence.CurvePeriods.Shape.Idx (ec20782_7070_1_108 L t p Y ec_h0 D ec_h3)) (ec20782_7070_1_114 L t p Y ec_h0 D ec_h3)) ↦ (ec20782_7070_1_550 L t p Y ec_h0 D ec_h3 w).2

@[reducible] noncomputable def ec20782_7070_1_552 :
    (L : Nat) → (t : OAI.NumberTheory.Transcendence.CurvePeriods.Bridge.Tiles) → (p : OAI.NumberTheory.Transcendence.CurvePeriods.Pace L) → (Y : Type) → (ec_h0 : Fintype Y) → (D : Type) → (ec_h3 : Fintype D) → @Sigma (OAI.NumberTheory.Transcendence.CurvePeriods.Shape.Idx (ec20782_7070_1_108 L t p Y ec_h0 D ec_h3)) (ec20782_7070_1_114 L t p Y ec_h0 D ec_h3) → @OAI.NumberTheory.Transcendence.CurvePeriods.Bridge.Tiles.Head L t p :=
  fun (L : Nat) (t : OAI.NumberTheory.Transcendence.CurvePeriods.Bridge.Tiles) (p : OAI.NumberTheory.Transcendence.CurvePeriods.Pace L) (Y : Type) (ec_h0 : Fintype Y) (D : Type) (ec_h3 : Fintype D) (w : @Sigma (OAI.NumberTheory.Transcendence.CurvePeriods.Shape.Idx (ec20782_7070_1_108 L t p Y ec_h0 D ec_h3)) (ec20782_7070_1_114 L t p Y ec_h0 D ec_h3)) ↦ (ec20782_7070_1_551 L t p Y ec_h0 D ec_h3 w).1

@[reducible] noncomputable def ec20782_7070_1_553 :
    (L : Nat) → (t : OAI.NumberTheory.Transcendence.CurvePeriods.Bridge.Tiles) → (p : OAI.NumberTheory.Transcendence.CurvePeriods.Pace L) → (Y : Type) → (ec_h0 : Fintype Y) → (D : Type) → (ec_h3 : Fintype D) → (w : @Sigma (OAI.NumberTheory.Transcendence.CurvePeriods.Shape.Idx (ec20782_7070_1_108 L t p Y ec_h0 D ec_h3)) (ec20782_7070_1_114 L t p Y ec_h0 D ec_h3)) → ec20782_7070_1_424 L t p Y ec_h0 D ec_h3 (ec20782_7070_1_425 L t p Y ec_h0 D ec_h3 (ec20782_7070_1_525 L t p Y ec_h0 D ec_h3 w.1.1.1.2 w.1.1.2 (ec20782_7070_1_545 L t p Y ec_h0 D ec_h3 w).1 (ec20782_7070_1_545 L t p Y ec_h0 D ec_h3 w).2 w.1.2.1.2 (ec20782_7070_1_546 L t p Y ec_h0 D ec_h3 w).1 (ec20782_7070_1_547 L t p Y ec_h0 D ec_h3 w).1 (ec20782_7070_1_550 L t p Y ec_h0 D ec_h3 w).1 (ec20782_7070_1_552 L t p Y ec_h0 D ec_h3 w).1 (ec20782_7070_1_552 L t p Y ec_h0 D ec_h3 w).2 (ec20782_7070_1_551 L t p Y ec_h0 D ec_h3 w).2 (ec20782_7070_1_544 L t p Y ec_h0 D ec_h3 w).1 (ec20782_7070_1_549 L t p Y ec_h0 D ec_h3 w).1 (ec20782_7070_1_549 L t p Y ec_h0 D ec_h3 w).2 (ec20782_7070_1_548 L t p Y ec_h0 D ec_h3 w).2 w.1.1.1.1) (@Prod.mk (@Subtype Unit (ec20782_7070_1_532 L t p Y ec_h0 D ec_h3 w.1.1.1.2 w.1.1.2 (ec20782_7070_1_545 L t p Y ec_h0 D ec_h3 w).1 (ec20782_7070_1_545 L t p Y ec_h0 D ec_h3 w).2 w.1.2.1.2 (ec20782_7070_1_546 L t p Y ec_h0 D ec_h3 w).1 (ec20782_7070_1_547 L t p Y ec_h0 D ec_h3 w).1 (ec20782_7070_1_550 L t p Y ec_h0 D ec_h3 w).1 (ec20782_7070_1_552 L t p Y ec_h0 D ec_h3 w).1 (ec20782_7070_1_552 L t p Y ec_h0 D ec_h3 w).2 (ec20782_7070_1_551 L t p Y ec_h0 D ec_h3 w).2 (ec20782_7070_1_544 L t p Y ec_h0 D ec_h3 w).1 (ec20782_7070_1_549 L t p Y ec_h0 D ec_h3 w).1 (ec20782_7070_1_549 L t p Y ec_h0 D ec_h3 w).2 (ec20782_7070_1_548 L t p Y ec_h0 D ec_h3 w).2 w.1.1.1.1)) (Prod (Prod (Prod Unit (ec20782_7070_1_29 L p Y (ec20782_7070_1_47 L p Y))) Unit) Unit) (@Subtype.mk Unit (ec20782_7070_1_532 L t p Y ec_h0 D ec_h3 w.1.1.1.2 w.1.1.2 (ec20782_7070_1_545 L t p Y ec_h0 D ec_h3 w).1 (ec20782_7070_1_545 L t p Y ec_h0 D ec_h3 w).2 w.1.2.1.2 (ec20782_7070_1_546 L t p Y ec_h0 D ec_h3 w).1 (ec20782_7070_1_547 L t p Y ec_h0 D ec_h3 w).1 (ec20782_7070_1_550 L t p Y ec_h0 D ec_h3 w).1 (ec20782_7070_1_552 L t p Y ec_h0 D ec_h3 w).1 (ec20782_7070_1_552 L t p Y ec_h0 D ec_h3 w).2 (ec20782_7070_1_551 L t p Y ec_h0 D ec_h3 w).2 (ec20782_7070_1_544 L t p Y ec_h0 D ec_h3 w).1 (ec20782_7070_1_549 L t p Y ec_h0 D ec_h3 w).1 (ec20782_7070_1_549 L t p Y ec_h0 D ec_h3 w).2 (ec20782_7070_1_548 L t p Y ec_h0 D ec_h3 w).2 w.1.1.1.1) Unit.unit (@And.intro (ec20782_7070_1_6 t (ec20782_7070_1_522 t w.1.1.1.2 w.1.1.1.1) (ec20782_7070_1_523 t (ec20782_7070_1_545 L t p Y ec_h0 D ec_h3 w).1 (ec20782_7070_1_545 L t p Y ec_h0 D ec_h3 w).2)) (And (ec20782_7070_1_521 L t w.1.1.2 (ec20782_7070_1_547 L t p Y ec_h0 D ec_h3 w).1) (And (@Eq D w.1.2.1.2 (ec20782_7070_1_546 L t p Y ec_h0 D ec_h3 w).1) (ec20782_7070_1_524 L t p Y (ec20782_7070_1_427 L t p Y (ec20782_7070_1_550 L t p Y ec_h0 D ec_h3 w).1 (ec20782_7070_1_552 L t p Y ec_h0 D ec_h3 w).1 (ec20782_7070_1_552 L t p Y ec_h0 D ec_h3 w).2 (ec20782_7070_1_551 L t p Y ec_h0 D ec_h3 w).2) (ec20782_7070_1_428 L t p Y (ec20782_7070_1_544 L t p Y ec_h0 D ec_h3 w).1 (ec20782_7070_1_549 L t p Y ec_h0 D ec_h3 w).1 (ec20782_7070_1_549 L t p Y ec_h0 D ec_h3 w).2 (ec20782_7070_1_548 L t p Y ec_h0 D ec_h3 w).2)))) (@ec20782_7070_1_26 t (ec20782_7070_1_522 t w.1.1.1.2 w.1.1.1.1) (ec20782_7070_1_523 t (ec20782_7070_1_545 L t p Y ec_h0 D ec_h3 w).1 (ec20782_7070_1_545 L t p Y ec_h0 D ec_h3 w).2) (OAI.NumberTheory.Transcendence.Shared.Einstein.fstEq (OAI.NumberTheory.Transcendence.CurvePeriods.Bridge.Tiles.D t) (OAI.NumberTheory.Transcendence.CurvePeriods.Bridge.Tiles.P t) (ec20782_7070_1_312 t w.1.1.1.1 w.1.1.1.2) (ec20782_7070_1_315 t (ec20782_7070_1_545 L t p Y ec_h0 D ec_h3 w).1 (ec20782_7070_1_545 L t p Y ec_h0 D ec_h3 w).2) (ec20782_7070_1_362 L t p Y ec_h0 D ec_h3 w.1.1.1.1 w.1.1.1.2 w.1.1.2 (ec20782_7070_1_545 L t p Y ec_h0 D ec_h3 w).1 (ec20782_7070_1_545 L t p Y ec_h0 D ec_h3 w).2 w.1.2.1.2 (ec20782_7070_1_546 L t p Y ec_h0 D ec_h3 w).1 (ec20782_7070_1_547 L t p Y ec_h0 D ec_h3 w).1 (ec20782_7070_1_550 L t p Y ec_h0 D ec_h3 w).1 (ec20782_7070_1_552 L t p Y ec_h0 D ec_h3 w).1 (ec20782_7070_1_552 L t p Y ec_h0 D ec_h3 w).2 (ec20782_7070_1_551 L t p Y ec_h0 D ec_h3 w).2 (ec20782_7070_1_544 L t p Y ec_h0 D ec_h3 w).1 (ec20782_7070_1_549 L t p Y ec_h0 D ec_h3 w).1 (ec20782_7070_1_549 L t p Y ec_h0 D ec_h3 w).2 (ec20782_7070_1_548 L t p Y ec_h0 D ec_h3 w).2 w.2.1.2)) (OAI.NumberTheory.Transcendence.Shared.Einstein.sndEq (OAI.NumberTheory.Transcendence.CurvePeriods.Bridge.Tiles.D t) (OAI.NumberTheory.Transcendence.CurvePeriods.Bridge.Tiles.P t) (ec20782_7070_1_312 t w.1.1.1.1 w.1.1.1.2) (ec20782_7070_1_315 t (ec20782_7070_1_545 L t p Y ec_h0 D ec_h3 w).1 (ec20782_7070_1_545 L t p Y ec_h0 D ec_h3 w).2) (ec20782_7070_1_362 L t p Y ec_h0 D ec_h3 w.1.1.1.1 w.1.1.1.2 w.1.1.2 (ec20782_7070_1_545 L t p Y ec_h0 D ec_h3 w).1 (ec20782_7070_1_545 L t p Y ec_h0 D ec_h3 w).2 w.1.2.1.2 (ec20782_7070_1_546 L t p Y ec_h0 D ec_h3 w).1 (ec20782_7070_1_547 L t p Y ec_h0 D ec_h3 w).1 (ec20782_7070_1_550 L t p Y ec_h0 D ec_h3 w).1 (ec20782_7070_1_552 L t p Y ec_h0 D ec_h3 w).1 (ec20782_7070_1_552 L t p Y ec_h0 D ec_h3 w).2 (ec20782_7070_1_551 L t p Y ec_h0 D ec_h3 w).2 (ec20782_7070_1_544 L t p Y ec_h0 D ec_h3 w).1 (ec20782_7070_1_549 L t p Y ec_h0 D ec_h3 w).1 (ec20782_7070_1_549 L t p Y ec_h0 D ec_h3 w).2 (ec20782_7070_1_548 L t p Y ec_h0 D ec_h3 w).2 w.2.1.2))) (ec20782_7070_1_437 L t p Y D w.1.1.2 w.1.2.1.2 (ec20782_7070_1_546 L t p Y ec_h0 D ec_h3 w).1 (ec20782_7070_1_547 L t p Y ec_h0 D ec_h3 w).1 (ec20782_7070_1_550 L t p Y ec_h0 D ec_h3 w).1 (ec20782_7070_1_552 L t p Y ec_h0 D ec_h3 w).1 (ec20782_7070_1_552 L t p Y ec_h0 D ec_h3 w).2 (ec20782_7070_1_551 L t p Y ec_h0 D ec_h3 w).2 (ec20782_7070_1_544 L t p Y ec_h0 D ec_h3 w).1 (ec20782_7070_1_549 L t p Y ec_h0 D ec_h3 w).1 (ec20782_7070_1_549 L t p Y ec_h0 D ec_h3 w).2 (ec20782_7070_1_548 L t p Y ec_h0 D ec_h3 w).2 (@And.left (ec20782_7070_1_302 L t w.1.1.2 (ec20782_7070_1_547 L t p Y ec_h0 D ec_h3 w).1) (And (@Eq D w.1.2.1.2 (ec20782_7070_1_546 L t p Y ec_h0 D ec_h3 w).1) (ec20782_7070_1_325 L t p Y (ec20782_7070_1_356 L t p Y (ec20782_7070_1_550 L t p Y ec_h0 D ec_h3 w).1 (ec20782_7070_1_552 L t p Y ec_h0 D ec_h3 w).1 (ec20782_7070_1_552 L t p Y ec_h0 D ec_h3 w).2 (ec20782_7070_1_551 L t p Y ec_h0 D ec_h3 w).2) (ec20782_7070_1_357 L t p Y (ec20782_7070_1_544 L t p Y ec_h0 D ec_h3 w).1 (ec20782_7070_1_549 L t p Y ec_h0 D ec_h3 w).1 (ec20782_7070_1_549 L t p Y ec_h0 D ec_h3 w).2 (ec20782_7070_1_548 L t p Y ec_h0 D ec_h3 w).2))) (ec20782_7070_1_361 L t p Y ec_h0 D ec_h3 w.1.1.1.1 w.1.1.1.2 w.1.1.2 (ec20782_7070_1_545 L t p Y ec_h0 D ec_h3 w).1 (ec20782_7070_1_545 L t p Y ec_h0 D ec_h3 w).2 w.1.2.1.2 (ec20782_7070_1_546 L t p Y ec_h0 D ec_h3 w).1 (ec20782_7070_1_547 L t p Y ec_h0 D ec_h3 w).1 (ec20782_7070_1_550 L t p Y ec_h0 D ec_h3 w).1 (ec20782_7070_1_552 L t p Y ec_h0 D ec_h3 w).1 (ec20782_7070_1_552 L t p Y ec_h0 D ec_h3 w).2 (ec20782_7070_1_551 L t p Y ec_h0 D ec_h3 w).2 (ec20782_7070_1_544 L t p Y ec_h0 D ec_h3 w).1 (ec20782_7070_1_549 L t p Y ec_h0 D ec_h3 w).1 (ec20782_7070_1_549 L t p Y ec_h0 D ec_h3 w).2 (ec20782_7070_1_548 L t p Y ec_h0 D ec_h3 w).2 w.2.1.2)) (@And.left (@Eq D w.1.2.1.2 (ec20782_7070_1_546 L t p Y ec_h0 D ec_h3 w).1) (ec20782_7070_1_325 L t p Y (ec20782_7070_1_356 L t p Y (ec20782_7070_1_550 L t p Y ec_h0 D ec_h3 w).1 (ec20782_7070_1_552 L t p Y ec_h0 D ec_h3 w).1 (ec20782_7070_1_552 L t p Y ec_h0 D ec_h3 w).2 (ec20782_7070_1_551 L t p Y ec_h0 D ec_h3 w).2) (ec20782_7070_1_357 L t p Y (ec20782_7070_1_544 L t p Y ec_h0 D ec_h3 w).1 (ec20782_7070_1_549 L t p Y ec_h0 D ec_h3 w).1 (ec20782_7070_1_549 L t p Y ec_h0 D ec_h3 w).2 (ec20782_7070_1_548 L t p Y ec_h0 D ec_h3 w).2)) (ec20782_7070_1_371 L t p Y ec_h0 D ec_h3 w.1.1.1.1 w.1.1.1.2 w.1.1.2 (ec20782_7070_1_545 L t p Y ec_h0 D ec_h3 w).1 (ec20782_7070_1_545 L t p Y ec_h0 D ec_h3 w).2 w.1.2.1.2 (ec20782_7070_1_546 L t p Y ec_h0 D ec_h3 w).1 (ec20782_7070_1_547 L t p Y ec_h0 D ec_h3 w).1 (ec20782_7070_1_550 L t p Y ec_h0 D ec_h3 w).1 (ec20782_7070_1_552 L t p Y ec_h0 D ec_h3 w).1 (ec20782_7070_1_552 L t p Y ec_h0 D ec_h3 w).2 (ec20782_7070_1_551 L t p Y ec_h0 D ec_h3 w).2 (ec20782_7070_1_544 L t p Y ec_h0 D ec_h3 w).1 (ec20782_7070_1_549 L t p Y ec_h0 D ec_h3 w).1 (ec20782_7070_1_549 L t p Y ec_h0 D ec_h3 w).2 (ec20782_7070_1_548 L t p Y ec_h0 D ec_h3 w).2 w.2.1.2)) (OAI.NumberTheory.Transcendence.Shared.Einstein.fstEq (@OAI.NumberTheory.Transcendence.CurvePeriods.Bridge.K₁ L p Y) (@OAI.NumberTheory.Transcendence.CurvePeriods.Bridge.Tiles.Deck L t p) (ec20782_7070_1_356 L t p Y (ec20782_7070_1_550 L t p Y ec_h0 D ec_h3 w).1 (ec20782_7070_1_552 L t p Y ec_h0 D ec_h3 w).1 (ec20782_7070_1_552 L t p Y ec_h0 D ec_h3 w).2 (ec20782_7070_1_551 L t p Y ec_h0 D ec_h3 w).2) (ec20782_7070_1_357 L t p Y (ec20782_7070_1_544 L t p Y ec_h0 D ec_h3 w).1 (ec20782_7070_1_549 L t p Y ec_h0 D ec_h3 w).1 (ec20782_7070_1_549 L t p Y ec_h0 D ec_h3 w).2 (ec20782_7070_1_548 L t p Y ec_h0 D ec_h3 w).2) (ec20782_7070_1_372 L t p Y ec_h0 D ec_h3 w.1.1.1.1 w.1.1.1.2 w.1.1.2 (ec20782_7070_1_545 L t p Y ec_h0 D ec_h3 w).1 (ec20782_7070_1_545 L t p Y ec_h0 D ec_h3 w).2 w.1.2.1.2 (ec20782_7070_1_546 L t p Y ec_h0 D ec_h3 w).1 (ec20782_7070_1_547 L t p Y ec_h0 D ec_h3 w).1 (ec20782_7070_1_550 L t p Y ec_h0 D ec_h3 w).1 (ec20782_7070_1_552 L t p Y ec_h0 D ec_h3 w).1 (ec20782_7070_1_552 L t p Y ec_h0 D ec_h3 w).2 (ec20782_7070_1_551 L t p Y ec_h0 D ec_h3 w).2 (ec20782_7070_1_544 L t p Y ec_h0 D ec_h3 w).1 (ec20782_7070_1_549 L t p Y ec_h0 D ec_h3 w).1 (ec20782_7070_1_549 L t p Y ec_h0 D ec_h3 w).2 (ec20782_7070_1_548 L t p Y ec_h0 D ec_h3 w).2 w.2.1.2)) (OAI.NumberTheory.Transcendence.Shared.Einstein.fstEq (OAI.NumberTheory.Transcendence.CurvePeriods.Bridge.Tiles.P t) (@OAI.NumberTheory.Transcendence.CurvePeriods.Bridge.Buffer L p) (ec20782_7070_1_336 L t p (ec20782_7070_1_552 L t p Y ec_h0 D ec_h3 w).1 (ec20782_7070_1_552 L t p Y ec_h0 D ec_h3 w).2) (ec20782_7070_1_337 L t p (ec20782_7070_1_549 L t p Y ec_h0 D ec_h3 w).1 (ec20782_7070_1_549 L t p Y ec_h0 D ec_h3 w).2) (ec20782_7070_1_374 L t p Y ec_h0 D ec_h3 w.1.1.1.1 w.1.1.1.2 w.1.1.2 (ec20782_7070_1_545 L t p Y ec_h0 D ec_h3 w).1 (ec20782_7070_1_545 L t p Y ec_h0 D ec_h3 w).2 w.1.2.1.2 (ec20782_7070_1_546 L t p Y ec_h0 D ec_h3 w).1 (ec20782_7070_1_547 L t p Y ec_h0 D ec_h3 w).1 (ec20782_7070_1_550 L t p Y ec_h0 D ec_h3 w).1 (ec20782_7070_1_552 L t p Y ec_h0 D ec_h3 w).1 (ec20782_7070_1_552 L t p Y ec_h0 D ec_h3 w).2 (ec20782_7070_1_551 L t p Y ec_h0 D ec_h3 w).2 (ec20782_7070_1_544 L t p Y ec_h0 D ec_h3 w).1 (ec20782_7070_1_549 L t p Y ec_h0 D ec_h3 w).1 (ec20782_7070_1_549 L t p Y ec_h0 D ec_h3 w).2 (ec20782_7070_1_548 L t p Y ec_h0 D ec_h3 w).2 w.2.1.2)) (OAI.NumberTheory.Transcendence.Shared.Einstein.sndEq (OAI.NumberTheory.Transcendence.CurvePeriods.Bridge.Tiles.P t) (@OAI.NumberTheory.Transcendence.CurvePeriods.Bridge.Buffer L p) (ec20782_7070_1_336 L t p (ec20782_7070_1_552 L t p Y ec_h0 D ec_h3 w).1 (ec20782_7070_1_552 L t p Y ec_h0 D ec_h3 w).2) (ec20782_7070_1_337 L t p (ec20782_7070_1_549 L t p Y ec_h0 D ec_h3 w).1 (ec20782_7070_1_549 L t p Y ec_h0 D ec_h3 w).2) (ec20782_7070_1_374 L t p Y ec_h0 D ec_h3 w.1.1.1.1 w.1.1.1.2 w.1.1.2 (ec20782_7070_1_545 L t p Y ec_h0 D ec_h3 w).1 (ec20782_7070_1_545 L t p Y ec_h0 D ec_h3 w).2 w.1.2.1.2 (ec20782_7070_1_546 L t p Y ec_h0 D ec_h3 w).1 (ec20782_7070_1_547 L t p Y ec_h0 D ec_h3 w).1 (ec20782_7070_1_550 L t p Y ec_h0 D ec_h3 w).1 (ec20782_7070_1_552 L t p Y ec_h0 D ec_h3 w).1 (ec20782_7070_1_552 L t p Y ec_h0 D ec_h3 w).2 (ec20782_7070_1_551 L t p Y ec_h0 D ec_h3 w).2 (ec20782_7070_1_544 L t p Y ec_h0 D ec_h3 w).1 (ec20782_7070_1_549 L t p Y ec_h0 D ec_h3 w).1 (ec20782_7070_1_549 L t p Y ec_h0 D ec_h3 w).2 (ec20782_7070_1_548 L t p Y ec_h0 D ec_h3 w).2 w.2.1.2)) (OAI.NumberTheory.Transcendence.Shared.Einstein.sndEq (@OAI.NumberTheory.Transcendence.CurvePeriods.Bridge.Tiles.Head L t p) (OAI.NumberTheory.Transcendence.CurvePeriods.Bridge.Tiles.Tracks t L) (ec20782_7070_1_350 L t p (ec20782_7070_1_552 L t p Y ec_h0 D ec_h3 w).1 (ec20782_7070_1_552 L t p Y ec_h0 D ec_h3 w).2 (ec20782_7070_1_551 L t p Y ec_h0 D ec_h3 w).2) (ec20782_7070_1_352 L t p (ec20782_7070_1_549 L t p Y ec_h0 D ec_h3 w).1 (ec20782_7070_1_549 L t p Y ec_h0 D ec_h3 w).2 (ec20782_7070_1_548 L t p Y ec_h0 D ec_h3 w).2) (ec20782_7070_1_373 L t p Y ec_h0 D ec_h3 w.1.1.1.1 w.1.1.1.2 w.1.1.2 (ec20782_7070_1_545 L t p Y ec_h0 D ec_h3 w).1 (ec20782_7070_1_545 L t p Y ec_h0 D ec_h3 w).2 w.1.2.1.2 (ec20782_7070_1_546 L t p Y ec_h0 D ec_h3 w).1 (ec20782_7070_1_547 L t p Y ec_h0 D ec_h3 w).1 (ec20782_7070_1_550 L t p Y ec_h0 D ec_h3 w).1 (ec20782_7070_1_552 L t p Y ec_h0 D ec_h3 w).1 (ec20782_7070_1_552 L t p Y ec_h0 D ec_h3 w).2 (ec20782_7070_1_551 L t p Y ec_h0 D ec_h3 w).2 (ec20782_7070_1_544 L t p Y ec_h0 D ec_h3 w).1 (ec20782_7070_1_549 L t p Y ec_h0 D ec_h3 w).1 (ec20782_7070_1_549 L t p Y ec_h0 D ec_h3 w).2 (ec20782_7070_1_548 L t p Y ec_h0 D ec_h3 w).2 w.2.1.2))))) (ec20782_7070_1_398 L p Y w.2.2.1.1.2.1))) :=
  fun (L : Nat) (t : OAI.NumberTheory.Transcendence.CurvePeriods.Bridge.Tiles) (p : OAI.NumberTheory.Transcendence.CurvePeriods.Pace L) (Y : Type) (ec_h0 : Fintype Y) (D : Type) (ec_h3 : Fintype D) (w : @Sigma (OAI.NumberTheory.Transcendence.CurvePeriods.Shape.Idx (ec20782_7070_1_108 L t p Y ec_h0 D ec_h3)) (ec20782_7070_1_114 L t p Y ec_h0 D ec_h3)) ↦ ec20782_7070_1_543 L t p Y ec_h0 D ec_h3 w.1.1.1.1 w.1.1.1.2 w.1.1.2 (ec20782_7070_1_545 L t p Y ec_h0 D ec_h3 w).1 (ec20782_7070_1_545 L t p Y ec_h0 D ec_h3 w).2 w.1.2.1.2 (ec20782_7070_1_546 L t p Y ec_h0 D ec_h3 w).1 (ec20782_7070_1_547 L t p Y ec_h0 D ec_h3 w).1 (ec20782_7070_1_550 L t p Y ec_h0 D ec_h3 w).1 (ec20782_7070_1_552 L t p Y ec_h0 D ec_h3 w).1 (ec20782_7070_1_552 L t p Y ec_h0 D ec_h3 w).2 (ec20782_7070_1_551 L t p Y ec_h0 D ec_h3 w).2 (ec20782_7070_1_544 L t p Y ec_h0 D ec_h3 w).1 (ec20782_7070_1_549 L t p Y ec_h0 D ec_h3 w).1 (ec20782_7070_1_549 L t p Y ec_h0 D ec_h3 w).2 (ec20782_7070_1_548 L t p Y ec_h0 D ec_h3 w).2 w.2.2.1.1.2.1 w.2.1.2

@[reducible] noncomputable def ec20782_7070_1_557 :
    (t : OAI.NumberTheory.Transcendence.CurvePeriods.Bridge.Tiles) → OAI.NumberTheory.Transcendence.CurvePeriods.Bridge.Tiles.D t → OAI.NumberTheory.Transcendence.CurvePeriods.Bridge.Tiles.P t → Prod (OAI.NumberTheory.Transcendence.CurvePeriods.Bridge.Tiles.D t) (OAI.NumberTheory.Transcendence.CurvePeriods.Bridge.Tiles.P t) :=
  fun (t : OAI.NumberTheory.Transcendence.CurvePeriods.Bridge.Tiles) (x11 : OAI.NumberTheory.Transcendence.CurvePeriods.Bridge.Tiles.D t) (x12 : OAI.NumberTheory.Transcendence.CurvePeriods.Bridge.Tiles.P t) ↦ ec20782_7070_1_34 t x11 x12

@[reducible] noncomputable def ec20782_7070_1_558 :
    (L : Nat) → (t : OAI.NumberTheory.Transcendence.CurvePeriods.Bridge.Tiles) → (p : OAI.NumberTheory.Transcendence.CurvePeriods.Pace L) → (Y : Type) → (ec_h0 : Fintype Y) → (s : Nat) → (OAI.NumberTheory.Transcendence.CurvePeriods.Bridge.Tiles.Pos t → Matrix (@OAI.NumberTheory.Transcendence.CurvePeriods.Bridge.K₀ L p Y) (@OAI.NumberTheory.Transcendence.CurvePeriods.Bridge.K₀ L p Y) (OAI.NumberTheory.Transcendence.CurvePeriods.Bridge.Poly L)) → (ec_h2 : @NeZero Nat (@MulZeroClass.toZero Nat Nat.instMulZeroClass) (@OAI.NumberTheory.Transcendence.CurvePeriods.Bridge.M L p)) → OAI.NumberTheory.Transcendence.CurvePeriods.Shape.A (@OAI.NumberTheory.Transcendence.CurvePeriods.Bridge.Format L t p Y ec_h0 s ec_h2) → OAI.NumberTheory.Transcendence.CurvePeriods.Bridge.Tiles.D t → @OAI.NumberTheory.Transcendence.CurvePeriods.Bridge.K₀ L p Y → OAI.NumberTheory.Transcendence.CurvePeriods.Bridge.Poly L :=
  fun (L : Nat) (t : OAI.NumberTheory.Transcendence.CurvePeriods.Bridge.Tiles) (p : OAI.NumberTheory.Transcendence.CurvePeriods.Pace L) (Y : Type) (ec_h0 : Fintype Y) (s : Nat) (load : OAI.NumberTheory.Transcendence.CurvePeriods.Bridge.Tiles.Pos t → Matrix (@OAI.NumberTheory.Transcendence.CurvePeriods.Bridge.K₀ L p Y) (@OAI.NumberTheory.Transcendence.CurvePeriods.Bridge.K₀ L p Y) (OAI.NumberTheory.Transcendence.CurvePeriods.Bridge.Poly L)) (ec_h2 : @NeZero Nat (@MulZeroClass.toZero Nat Nat.instMulZeroClass) (@OAI.NumberTheory.Transcendence.CurvePeriods.Bridge.M L p)) (a : OAI.NumberTheory.Transcendence.CurvePeriods.Shape.A (@OAI.NumberTheory.Transcendence.CurvePeriods.Bridge.Format L t p Y ec_h0 s ec_h2)) (x11 : OAI.NumberTheory.Transcendence.CurvePeriods.Bridge.Tiles.D t) (x : @OAI.NumberTheory.Transcendence.CurvePeriods.Bridge.K₀ L p Y) ↦ ec20782_7070_1_58 L t p Y ec_h0 s load ec_h2 a x x11

@[reducible] noncomputable def ec20782_7070_1_559 :
    (L : Nat) → (t : OAI.NumberTheory.Transcendence.CurvePeriods.Bridge.Tiles) → (p : OAI.NumberTheory.Transcendence.CurvePeriods.Pace L) → (Y : Type) → @OAI.NumberTheory.Transcendence.CurvePeriods.Bridge.K₁ L p Y → OAI.NumberTheory.Transcendence.CurvePeriods.Bridge.Tiles.P t → @OAI.NumberTheory.Transcendence.CurvePeriods.Bridge.Buffer L p → OAI.NumberTheory.Transcendence.CurvePeriods.Bridge.Tiles.Tracks t L → Prod (@OAI.NumberTheory.Transcendence.CurvePeriods.Bridge.K₁ L p Y) (@OAI.NumberTheory.Transcendence.CurvePeriods.Bridge.Tiles.Deck L t p) :=
  fun (L : Nat) (t : OAI.NumberTheory.Transcendence.CurvePeriods.Bridge.Tiles) (p : OAI.NumberTheory.Transcendence.CurvePeriods.Pace L) (Y : Type) (x1 : @OAI.NumberTheory.Transcendence.CurvePeriods.Bridge.K₁ L p Y) (x211 : OAI.NumberTheory.Transcendence.CurvePeriods.Bridge.Tiles.P t) (x212 : @OAI.NumberTheory.Transcendence.CurvePeriods.Bridge.Buffer L p) (x22 : OAI.NumberTheory.Transcendence.CurvePeriods.Bridge.Tiles.Tracks t L) ↦ ec20782_7070_1_52 L t p Y x1 (ec20782_7070_1_49 L t p (ec20782_7070_1_42 L t p x211 x212) x22)

@[reducible] noncomputable def ec20782_7070_1_560 :
    (L : Nat) → (t : OAI.NumberTheory.Transcendence.CurvePeriods.Bridge.Tiles) → (p : OAI.NumberTheory.Transcendence.CurvePeriods.Pace L) → (Y : Type) → (ec_h0 : Fintype Y) → (s : Nat) → (ec_h2 : @NeZero Nat (@MulZeroClass.toZero Nat Nat.instMulZeroClass) (@OAI.NumberTheory.Transcendence.CurvePeriods.Bridge.M L p)) → (D : Type) → (@OAI.NumberTheory.Transcendence.CurvePeriods.Bridge.Call L t p Y ec_h0 s → @OAI.NumberTheory.Transcendence.CurvePeriods.Bridge.Aft L t p Y → OAI.NumberTheory.Transcendence.CurvePeriods.Bridge.Tiles.Rest t L → D → OAI.NumberTheory.Transcendence.CurvePeriods.Bridge.Poly L) → OAI.NumberTheory.Transcendence.CurvePeriods.Shape.B (@OAI.NumberTheory.Transcendence.CurvePeriods.Bridge.Format L t p Y ec_h0 s ec_h2) → OAI.NumberTheory.Transcendence.CurvePeriods.Bridge.Tiles.Rest t L → @OAI.NumberTheory.Transcendence.CurvePeriods.Bridge.K₁ L p Y → OAI.NumberTheory.Transcendence.CurvePeriods.Bridge.Tiles.P t → @OAI.NumberTheory.Transcendence.CurvePeriods.Bridge.Buffer L p → OAI.NumberTheory.Transcendence.CurvePeriods.Bridge.Tiles.Tracks t L → D → OAI.NumberTheory.Transcendence.CurvePeriods.Bridge.Poly L :=
  fun (L : Nat) (t : OAI.NumberTheory.Transcendence.CurvePeriods.Bridge.Tiles) (p : OAI.NumberTheory.Transcendence.CurvePeriods.Pace L) (Y : Type) (ec_h0 : Fintype Y) (s : Nat) (ec_h2 : @NeZero Nat (@MulZeroClass.toZero Nat Nat.instMulZeroClass) (@OAI.NumberTheory.Transcendence.CurvePeriods.Bridge.M L p)) (D : Type) (U : @OAI.NumberTheory.Transcendence.CurvePeriods.Bridge.Call L t p Y ec_h0 s → @OAI.NumberTheory.Transcendence.CurvePeriods.Bridge.Aft L t p Y → OAI.NumberTheory.Transcendence.CurvePeriods.Bridge.Tiles.Rest t L → D → OAI.NumberTheory.Transcendence.CurvePeriods.Bridge.Poly L) (b : OAI.NumberTheory.Transcendence.CurvePeriods.Shape.B (@OAI.NumberTheory.Transcendence.CurvePeriods.Bridge.Format L t p Y ec_h0 s ec_h2)) (x2 : OAI.NumberTheory.Transcendence.CurvePeriods.Bridge.Tiles.Rest t L) (x1 : @OAI.NumberTheory.Transcendence.CurvePeriods.Bridge.K₁ L p Y) (x211 : OAI.NumberTheory.Transcendence.CurvePeriods.Bridge.Tiles.P t) (x212 : @OAI.NumberTheory.Transcendence.CurvePeriods.Bridge.Buffer L p) (x22 : OAI.NumberTheory.Transcendence.CurvePeriods.Bridge.Tiles.Tracks t L) (d : D) ↦ U b (ec20782_7070_1_559 L t p Y x1 x211 x212 x22) x2 d

@[reducible] noncomputable def ec20782_7070_1_561 :
    (L : Nat) → (t : OAI.NumberTheory.Transcendence.CurvePeriods.Bridge.Tiles) → (p : OAI.NumberTheory.Transcendence.CurvePeriods.Pace L) → (Y : Type) → (ec_h0 : Fintype Y) → (s : Nat) → (ec_h2 : @NeZero Nat (@MulZeroClass.toZero Nat Nat.instMulZeroClass) (@OAI.NumberTheory.Transcendence.CurvePeriods.Bridge.M L p)) → (D : Type) → Matrix D (@OAI.NumberTheory.Transcendence.CurvePeriods.Bridge.Tiles.GateIdx L t p Y) (OAI.NumberTheory.Transcendence.CurvePeriods.Bridge.Poly L) → OAI.NumberTheory.Transcendence.CurvePeriods.Shape.A (@OAI.NumberTheory.Transcendence.CurvePeriods.Bridge.Format L t p Y ec_h0 s ec_h2) → OAI.NumberTheory.Transcendence.CurvePeriods.Bridge.Tiles.D t → OAI.NumberTheory.Transcendence.CurvePeriods.Bridge.Tiles.P t → @OAI.NumberTheory.Transcendence.CurvePeriods.Bridge.K₀ L p Y → D → OAI.NumberTheory.Transcendence.CurvePeriods.Bridge.Poly L :=
  fun (L : Nat) (t : OAI.NumberTheory.Transcendence.CurvePeriods.Bridge.Tiles) (p : OAI.NumberTheory.Transcendence.CurvePeriods.Pace L) (Y : Type) (ec_h0 : Fintype Y) (s : Nat) (ec_h2 : @NeZero Nat (@MulZeroClass.toZero Nat Nat.instMulZeroClass) (@OAI.NumberTheory.Transcendence.CurvePeriods.Bridge.M L p)) (D : Type) (V : Matrix D (@OAI.NumberTheory.Transcendence.CurvePeriods.Bridge.Tiles.GateIdx L t p Y) (OAI.NumberTheory.Transcendence.CurvePeriods.Bridge.Poly L)) (a : OAI.NumberTheory.Transcendence.CurvePeriods.Shape.A (@OAI.NumberTheory.Transcendence.CurvePeriods.Bridge.Format L t p Y ec_h0 s ec_h2)) (x11 : OAI.NumberTheory.Transcendence.CurvePeriods.Bridge.Tiles.D t) (x12 : OAI.NumberTheory.Transcendence.CurvePeriods.Bridge.Tiles.P t) (x : @OAI.NumberTheory.Transcendence.CurvePeriods.Bridge.K₀ L p Y) (d : D) ↦ V d (ec20782_7070_1_66 L t p Y x (ec20782_7070_1_95 L t p Y ec_h0 s ec_h2 a (ec20782_7070_1_557 t x11 x12)))

@[reducible] noncomputable def ec20782_7070_1_562 :
    (L : Nat) → (t : OAI.NumberTheory.Transcendence.CurvePeriods.Bridge.Tiles) → (p : OAI.NumberTheory.Transcendence.CurvePeriods.Pace L) → (Y : Type) → (ec_h0 : Fintype Y) → (s : Nat) → (ec_h2 : @NeZero Nat (@MulZeroClass.toZero Nat Nat.instMulZeroClass) (@OAI.NumberTheory.Transcendence.CurvePeriods.Bridge.M L p)) → (D : Type) → Matrix D (@OAI.NumberTheory.Transcendence.CurvePeriods.Bridge.Tiles.GateIdx L t p Y) (OAI.NumberTheory.Transcendence.CurvePeriods.Bridge.Poly L) → OAI.NumberTheory.Transcendence.CurvePeriods.Shape.A (@OAI.NumberTheory.Transcendence.CurvePeriods.Bridge.Format L t p Y ec_h0 s ec_h2) → OAI.NumberTheory.Transcendence.CurvePeriods.Bridge.Tiles.D t → OAI.NumberTheory.Transcendence.CurvePeriods.Bridge.Tiles.P t → @OAI.NumberTheory.Transcendence.CurvePeriods.Bridge.K₀ L p Y → D → OAI.NumberTheory.Transcendence.CurvePeriods.Bridge.Poly L → OAI.NumberTheory.Transcendence.CurvePeriods.Bridge.Poly L :=
  fun (L : Nat) (t : OAI.NumberTheory.Transcendence.CurvePeriods.Bridge.Tiles) (p : OAI.NumberTheory.Transcendence.CurvePeriods.Pace L) (Y : Type) (ec_h0 : Fintype Y) (s : Nat) (ec_h2 : @NeZero Nat (@MulZeroClass.toZero Nat Nat.instMulZeroClass) (@OAI.NumberTheory.Transcendence.CurvePeriods.Bridge.M L p)) (D : Type) (V : Matrix D (@OAI.NumberTheory.Transcendence.CurvePeriods.Bridge.Tiles.GateIdx L t p Y) (OAI.NumberTheory.Transcendence.CurvePeriods.Bridge.Poly L)) (a : OAI.NumberTheory.Transcendence.CurvePeriods.Shape.A (@OAI.NumberTheory.Transcendence.CurvePeriods.Bridge.Format L t p Y ec_h0 s ec_h2)) (x11 : OAI.NumberTheory.Transcendence.CurvePeriods.Bridge.Tiles.D t) (x12 : OAI.NumberTheory.Transcendence.CurvePeriods.Bridge.Tiles.P t) (x : @OAI.NumberTheory.Transcendence.CurvePeriods.Bridge.K₀ L p Y) (d : D) ↦ ec20782_7070_1_93 L (ec20782_7070_1_561 L t p Y ec_h0 s ec_h2 D V a x11 x12 x d)

@[reducible] noncomputable def ec20782_7070_1_563 :
    (L : Nat) → (t : OAI.NumberTheory.Transcendence.CurvePeriods.Bridge.Tiles) → (p : OAI.NumberTheory.Transcendence.CurvePeriods.Pace L) → (Y : Type) → (ec_h0 : Fintype Y) → (s : Nat) → Matrix (@OAI.NumberTheory.Transcendence.CurvePeriods.Bridge.Rear L t p Y) (@OAI.NumberTheory.Transcendence.CurvePeriods.Bridge.Aft L t p Y) (OAI.NumberTheory.Transcendence.CurvePeriods.Bridge.Poly L) → (ec_h2 : @NeZero Nat (@MulZeroClass.toZero Nat Nat.instMulZeroClass) (@OAI.NumberTheory.Transcendence.CurvePeriods.Bridge.M L p)) → OAI.NumberTheory.Transcendence.CurvePeriods.Shape.C (@OAI.NumberTheory.Transcendence.CurvePeriods.Bridge.Format L t p Y ec_h0 s ec_h2) → @OAI.NumberTheory.Transcendence.CurvePeriods.Bridge.K₁ L p Y → OAI.NumberTheory.Transcendence.CurvePeriods.Bridge.Tiles.P t → @OAI.NumberTheory.Transcendence.CurvePeriods.Bridge.Buffer L p → OAI.NumberTheory.Transcendence.CurvePeriods.Bridge.Tiles.Tracks t L → OAI.NumberTheory.Transcendence.CurvePeriods.Bridge.Poly L :=
  fun (L : Nat) (t : OAI.NumberTheory.Transcendence.CurvePeriods.Bridge.Tiles) (p : OAI.NumberTheory.Transcendence.CurvePeriods.Pace L) (Y : Type) (ec_h0 : Fintype Y) (s : Nat) (out : Matrix (@OAI.NumberTheory.Transcendence.CurvePeriods.Bridge.Rear L t p Y) (@OAI.NumberTheory.Transcendence.CurvePeriods.Bridge.Aft L t p Y) (OAI.NumberTheory.Transcendence.CurvePeriods.Bridge.Poly L)) (ec_h2 : @NeZero Nat (@MulZeroClass.toZero Nat Nat.instMulZeroClass) (@OAI.NumberTheory.Transcendence.CurvePeriods.Bridge.M L p)) (c : OAI.NumberTheory.Transcendence.CurvePeriods.Shape.C (@OAI.NumberTheory.Transcendence.CurvePeriods.Bridge.Format L t p Y ec_h0 s ec_h2)) (x1 : @OAI.NumberTheory.Transcendence.CurvePeriods.Bridge.K₁ L p Y) (x211 : OAI.NumberTheory.Transcendence.CurvePeriods.Bridge.Tiles.P t) (x212 : @OAI.NumberTheory.Transcendence.CurvePeriods.Bridge.Buffer L p) (x22 : OAI.NumberTheory.Transcendence.CurvePeriods.Bridge.Tiles.Tracks t L) ↦ ec20782_7070_1_57 L t p Y ec_h0 s out ec_h2 c (ec20782_7070_1_559 L t p Y x1 x211 x212 x22)

@[reducible] noncomputable def ec20782_7070_1_564 :
    (L : Nat) → (t : OAI.NumberTheory.Transcendence.CurvePeriods.Bridge.Tiles) → (p : OAI.NumberTheory.Transcendence.CurvePeriods.Pace L) → (Y : Type) → (ec_h0 : Fintype Y) → (s : Nat) → @OAI.NumberTheory.Transcendence.CurvePeriods.Bridge.Script L t p Y ec_h0 s (OAI.NumberTheory.Transcendence.CurvePeriods.Bridge.Poly L) → OAI.NumberTheory.Transcendence.CurvePeriods.Bridge.Rep L → (ec_h2 : @NeZero Nat (@MulZeroClass.toZero Nat Nat.instMulZeroClass) (@OAI.NumberTheory.Transcendence.CurvePeriods.Bridge.M L p)) → OAI.NumberTheory.Transcendence.CurvePeriods.Shape.W (@OAI.NumberTheory.Transcendence.CurvePeriods.Bridge.Format L t p Y ec_h0 s ec_h2) → OAI.NumberTheory.Transcendence.CurvePeriods.Bridge.Tiles.D t → OAI.NumberTheory.Transcendence.CurvePeriods.Bridge.Tiles.P t → OAI.NumberTheory.Transcendence.CurvePeriods.Bridge.Tiles.Rest t L → OAI.NumberTheory.Transcendence.CurvePeriods.Bridge.Poly L :=
  fun (L : Nat) (t : OAI.NumberTheory.Transcendence.CurvePeriods.Bridge.Tiles) (p : OAI.NumberTheory.Transcendence.CurvePeriods.Pace L) (Y : Type) (ec_h0 : Fintype Y) (s : Nat) (S : @OAI.NumberTheory.Transcendence.CurvePeriods.Bridge.Script L t p Y ec_h0 s (OAI.NumberTheory.Transcendence.CurvePeriods.Bridge.Poly L)) (j : OAI.NumberTheory.Transcendence.CurvePeriods.Bridge.Rep L) (ec_h2 : @NeZero Nat (@MulZeroClass.toZero Nat Nat.instMulZeroClass) (@OAI.NumberTheory.Transcendence.CurvePeriods.Bridge.M L p)) (w : OAI.NumberTheory.Transcendence.CurvePeriods.Shape.W (@OAI.NumberTheory.Transcendence.CurvePeriods.Bridge.Format L t p Y ec_h0 s ec_h2)) (x11 : OAI.NumberTheory.Transcendence.CurvePeriods.Bridge.Tiles.D t) (x12 : OAI.NumberTheory.Transcendence.CurvePeriods.Bridge.Tiles.P t) (x2 : OAI.NumberTheory.Transcendence.CurvePeriods.Bridge.Tiles.Rest t L) ↦ ec20782_7070_1_56 L t p Y ec_h0 s S (ec20782_7070_1_106 L t j (ec20782_7070_1_38 L t (ec20782_7070_1_557 t x11 x12) x2)) (ec20782_7070_1_36 L t p Y ec_h0 s ec_h2 w)

@[reducible] noncomputable def ec20782_7070_1_565 :
    (L : Nat) → (t : OAI.NumberTheory.Transcendence.CurvePeriods.Bridge.Tiles) → (p : OAI.NumberTheory.Transcendence.CurvePeriods.Pace L) → (Y : Type) → (ec_h0 : Fintype Y) → (s : Nat) → @OAI.NumberTheory.Transcendence.CurvePeriods.Bridge.Script L t p Y ec_h0 s (OAI.NumberTheory.Transcendence.CurvePeriods.Bridge.Poly L) → OAI.NumberTheory.Transcendence.CurvePeriods.Bridge.Rep L → (ec_h2 : @NeZero Nat (@MulZeroClass.toZero Nat Nat.instMulZeroClass) (@OAI.NumberTheory.Transcendence.CurvePeriods.Bridge.M L p)) → OAI.NumberTheory.Transcendence.CurvePeriods.Shape.W (@OAI.NumberTheory.Transcendence.CurvePeriods.Bridge.Format L t p Y ec_h0 s ec_h2) → OAI.NumberTheory.Transcendence.CurvePeriods.Bridge.Tiles.D t → OAI.NumberTheory.Transcendence.CurvePeriods.Bridge.Tiles.P t → OAI.NumberTheory.Transcendence.CurvePeriods.Bridge.Tiles.Rest t L → OAI.NumberTheory.Transcendence.CurvePeriods.Bridge.Poly L :=
  fun (L : Nat) (t : OAI.NumberTheory.Transcendence.CurvePeriods.Bridge.Tiles) (p : OAI.NumberTheory.Transcendence.CurvePeriods.Pace L) (Y : Type) (ec_h0 : Fintype Y) (s : Nat) (S : @OAI.NumberTheory.Transcendence.CurvePeriods.Bridge.Script L t p Y ec_h0 s (OAI.NumberTheory.Transcendence.CurvePeriods.Bridge.Poly L)) (j : OAI.NumberTheory.Transcendence.CurvePeriods.Bridge.Rep L) (ec_h2 : @NeZero Nat (@MulZeroClass.toZero Nat Nat.instMulZeroClass) (@OAI.NumberTheory.Transcendence.CurvePeriods.Bridge.M L p)) (w : OAI.NumberTheory.Transcendence.CurvePeriods.Shape.W (@OAI.NumberTheory.Transcendence.CurvePeriods.Bridge.Format L t p Y ec_h0 s ec_h2)) (x11 : OAI.NumberTheory.Transcendence.CurvePeriods.Bridge.Tiles.D t) (x12 : OAI.NumberTheory.Transcendence.CurvePeriods.Bridge.Tiles.P t) (x2 : OAI.NumberTheory.Transcendence.CurvePeriods.Bridge.Tiles.Rest t L) ↦ ec20782_7070_1_107 L (ec20782_7070_1_564 L t p Y ec_h0 s S j ec_h2 w x11 x12 x2)

@[reducible] noncomputable def ec20782_7070_1_566 :
    (L : Nat) → (t : OAI.NumberTheory.Transcendence.CurvePeriods.Bridge.Tiles) → (p : OAI.NumberTheory.Transcendence.CurvePeriods.Pace L) → (Y : Type) → (ec_h0 : Fintype Y) → (s : Nat) → @OAI.NumberTheory.Transcendence.CurvePeriods.Bridge.Script L t p Y ec_h0 s (OAI.NumberTheory.Transcendence.CurvePeriods.Bridge.Poly L) → OAI.NumberTheory.Transcendence.CurvePeriods.Bridge.Rep L → (ec_h2 : @NeZero Nat (@MulZeroClass.toZero Nat Nat.instMulZeroClass) (@OAI.NumberTheory.Transcendence.CurvePeriods.Bridge.M L p)) → OAI.NumberTheory.Transcendence.CurvePeriods.Shape.W (@OAI.NumberTheory.Transcendence.CurvePeriods.Bridge.Format L t p Y ec_h0 s ec_h2) → OAI.NumberTheory.Transcendence.CurvePeriods.Bridge.Tiles.D t → OAI.NumberTheory.Transcendence.CurvePeriods.Bridge.Tiles.P t → OAI.NumberTheory.Transcendence.CurvePeriods.Bridge.Tiles.Rest t L → OAI.NumberTheory.Transcendence.CurvePeriods.Bridge.Poly L → OAI.NumberTheory.Transcendence.CurvePeriods.Bridge.Poly L :=
  fun (L : Nat) (t : OAI.NumberTheory.Transcendence.CurvePeriods.Bridge.Tiles) (p : OAI.NumberTheory.Transcendence.CurvePeriods.Pace L) (Y : Type) (ec_h0 : Fintype Y) (s : Nat) (S : @OAI.NumberTheory.Transcendence.CurvePeriods.Bridge.Script L t p Y ec_h0 s (OAI.NumberTheory.Transcendence.CurvePeriods.Bridge.Poly L)) (j : OAI.NumberTheory.Transcendence.CurvePeriods.Bridge.Rep L) (ec_h2 : @NeZero Nat (@MulZeroClass.toZero Nat Nat.instMulZeroClass) (@OAI.NumberTheory.Transcendence.CurvePeriods.Bridge.M L p)) (w : OAI.NumberTheory.Transcendence.CurvePeriods.Shape.W (@OAI.NumberTheory.Transcendence.CurvePeriods.Bridge.Format L t p Y ec_h0 s ec_h2)) (x11 : OAI.NumberTheory.Transcendence.CurvePeriods.Bridge.Tiles.D t) (x12 : OAI.NumberTheory.Transcendence.CurvePeriods.Bridge.Tiles.P t) (x2 : OAI.NumberTheory.Transcendence.CurvePeriods.Bridge.Tiles.Rest t L) ↦ ec20782_7070_1_93 L (ec20782_7070_1_564 L t p Y ec_h0 s S j ec_h2 w x11 x12 x2)

@[reducible] noncomputable def ec20782_7070_1_568 :
    (L : Nat) → (t : OAI.NumberTheory.Transcendence.CurvePeriods.Bridge.Tiles) → (p : OAI.NumberTheory.Transcendence.CurvePeriods.Pace L) → (Y : Type) → (ec_h0 : Fintype Y) → (s : Nat) → (OAI.NumberTheory.Transcendence.CurvePeriods.Bridge.Tiles.Pos t → Matrix (@OAI.NumberTheory.Transcendence.CurvePeriods.Bridge.K₀ L p Y) (@OAI.NumberTheory.Transcendence.CurvePeriods.Bridge.K₀ L p Y) (OAI.NumberTheory.Transcendence.CurvePeriods.Bridge.Poly L)) → (ec_h2 : @NeZero Nat (@MulZeroClass.toZero Nat Nat.instMulZeroClass) (@OAI.NumberTheory.Transcendence.CurvePeriods.Bridge.M L p)) → (D : Type) → Matrix D (@OAI.NumberTheory.Transcendence.CurvePeriods.Bridge.Tiles.GateIdx L t p Y) (OAI.NumberTheory.Transcendence.CurvePeriods.Bridge.Poly L) → OAI.NumberTheory.Transcendence.CurvePeriods.Shape.A (@OAI.NumberTheory.Transcendence.CurvePeriods.Bridge.Format L t p Y ec_h0 s ec_h2) → OAI.NumberTheory.Transcendence.CurvePeriods.Bridge.Tiles.D t → OAI.NumberTheory.Transcendence.CurvePeriods.Bridge.Tiles.P t → @OAI.NumberTheory.Transcendence.CurvePeriods.Bridge.K₀ L p Y → D → OAI.NumberTheory.Transcendence.CurvePeriods.Bridge.Poly L :=
  fun (L : Nat) (t : OAI.NumberTheory.Transcendence.CurvePeriods.Bridge.Tiles) (p : OAI.NumberTheory.Transcendence.CurvePeriods.Pace L) (Y : Type) (ec_h0 : Fintype Y) (s : Nat) (load : OAI.NumberTheory.Transcendence.CurvePeriods.Bridge.Tiles.Pos t → Matrix (@OAI.NumberTheory.Transcendence.CurvePeriods.Bridge.K₀ L p Y) (@OAI.NumberTheory.Transcendence.CurvePeriods.Bridge.K₀ L p Y) (OAI.NumberTheory.Transcendence.CurvePeriods.Bridge.Poly L)) (ec_h2 : @NeZero Nat (@MulZeroClass.toZero Nat Nat.instMulZeroClass) (@OAI.NumberTheory.Transcendence.CurvePeriods.Bridge.M L p)) (D : Type) (V : Matrix D (@OAI.NumberTheory.Transcendence.CurvePeriods.Bridge.Tiles.GateIdx L t p Y) (OAI.NumberTheory.Transcendence.CurvePeriods.Bridge.Poly L)) (a : OAI.NumberTheory.Transcendence.CurvePeriods.Shape.A (@OAI.NumberTheory.Transcendence.CurvePeriods.Bridge.Format L t p Y ec_h0 s ec_h2)) (x11 : OAI.NumberTheory.Transcendence.CurvePeriods.Bridge.Tiles.D t) (x12 : OAI.NumberTheory.Transcendence.CurvePeriods.Bridge.Tiles.P t) (x : @OAI.NumberTheory.Transcendence.CurvePeriods.Bridge.K₀ L p Y) (d : D) ↦ ec20782_7070_1_93 L (ec20782_7070_1_558 L t p Y ec_h0 s load ec_h2 a x11 x) (ec20782_7070_1_561 L t p Y ec_h0 s ec_h2 D V a x11 x12 x d)

@[reducible] noncomputable def ec20782_7070_1_569 :
    (L : Nat) → (t : OAI.NumberTheory.Transcendence.CurvePeriods.Bridge.Tiles) → (p : OAI.NumberTheory.Transcendence.CurvePeriods.Pace L) → (Y : Type) → (ec_h0 : Fintype Y) → (s : Nat) → @OAI.NumberTheory.Transcendence.CurvePeriods.Bridge.Script L t p Y ec_h0 s (OAI.NumberTheory.Transcendence.CurvePeriods.Bridge.Poly L) → OAI.NumberTheory.Transcendence.CurvePeriods.Bridge.Rep L → (OAI.NumberTheory.Transcendence.CurvePeriods.Bridge.Tiles.Pos t → Matrix (@OAI.NumberTheory.Transcendence.CurvePeriods.Bridge.K₀ L p Y) (@OAI.NumberTheory.Transcendence.CurvePeriods.Bridge.K₀ L p Y) (OAI.NumberTheory.Transcendence.CurvePeriods.Bridge.Poly L)) → (ec_h2 : @NeZero Nat (@MulZeroClass.toZero Nat Nat.instMulZeroClass) (@OAI.NumberTheory.Transcendence.CurvePeriods.Bridge.M L p)) → OAI.NumberTheory.Transcendence.CurvePeriods.Shape.W (@OAI.NumberTheory.Transcendence.CurvePeriods.Bridge.Format L t p Y ec_h0 s ec_h2) → OAI.NumberTheory.Transcendence.CurvePeriods.Shape.A (@OAI.NumberTheory.Transcendence.CurvePeriods.Bridge.Format L t p Y ec_h0 s ec_h2) → OAI.NumberTheory.Transcendence.CurvePeriods.Bridge.Tiles.D t → OAI.NumberTheory.Transcendence.CurvePeriods.Bridge.Tiles.P t → OAI.NumberTheory.Transcendence.CurvePeriods.Bridge.Tiles.Rest t L → @OAI.NumberTheory.Transcendence.CurvePeriods.Bridge.K₀ L p Y → OAI.NumberTheory.Transcendence.CurvePeriods.Bridge.Poly L :=
  fun (L : Nat) (t : OAI.NumberTheory.Transcendence.CurvePeriods.Bridge.Tiles) (p : OAI.NumberTheory.Transcendence.CurvePeriods.Pace L) (Y : Type) (ec_h0 : Fintype Y) (s : Nat) (S : @OAI.NumberTheory.Transcendence.CurvePeriods.Bridge.Script L t p Y ec_h0 s (OAI.NumberTheory.Transcendence.CurvePeriods.Bridge.Poly L)) (j : OAI.NumberTheory.Transcendence.CurvePeriods.Bridge.Rep L) (load : OAI.NumberTheory.Transcendence.CurvePeriods.Bridge.Tiles.Pos t → Matrix (@OAI.NumberTheory.Transcendence.CurvePeriods.Bridge.K₀ L p Y) (@OAI.NumberTheory.Transcendence.CurvePeriods.Bridge.K₀ L p Y) (OAI.NumberTheory.Transcendence.CurvePeriods.Bridge.Poly L)) (ec_h2 : @NeZero Nat (@MulZeroClass.toZero Nat Nat.instMulZeroClass) (@OAI.NumberTheory.Transcendence.CurvePeriods.Bridge.M L p)) (w : OAI.NumberTheory.Transcendence.CurvePeriods.Shape.W (@OAI.NumberTheory.Transcendence.CurvePeriods.Bridge.Format L t p Y ec_h0 s ec_h2)) (a : OAI.NumberTheory.Transcendence.CurvePeriods.Shape.A (@OAI.NumberTheory.Transcendence.CurvePeriods.Bridge.Format L t p Y ec_h0 s ec_h2)) (x11 : OAI.NumberTheory.Transcendence.CurvePeriods.Bridge.Tiles.D t) (x12 : OAI.NumberTheory.Transcendence.CurvePeriods.Bridge.Tiles.P t) (x2 : OAI.NumberTheory.Transcendence.CurvePeriods.Bridge.Tiles.Rest t L) (x : @OAI.NumberTheory.Transcendence.CurvePeriods.Bridge.K₀ L p Y) ↦ ec20782_7070_1_566 L t p Y ec_h0 s S j ec_h2 w x11 x12 x2 (ec20782_7070_1_558 L t p Y ec_h0 s load ec_h2 a x11 x)

@[reducible] noncomputable def ec20782_7070_1_570 :
    (L : Nat) → (t : OAI.NumberTheory.Transcendence.CurvePeriods.Bridge.Tiles) → (p : OAI.NumberTheory.Transcendence.CurvePeriods.Pace L) → (Y : Type) → (ec_h0 : Fintype Y) → (s : Nat) → (ec_h2 : @NeZero Nat (@MulZeroClass.toZero Nat Nat.instMulZeroClass) (@OAI.NumberTheory.Transcendence.CurvePeriods.Bridge.M L p)) → (D : Type) → Matrix D (@OAI.NumberTheory.Transcendence.CurvePeriods.Bridge.Tiles.GateIdx L t p Y) (OAI.NumberTheory.Transcendence.CurvePeriods.Bridge.Poly L) → (@OAI.NumberTheory.Transcendence.CurvePeriods.Bridge.Call L t p Y ec_h0 s → @OAI.NumberTheory.Transcendence.CurvePeriods.Bridge.Aft L t p Y → OAI.NumberTheory.Transcendence.CurvePeriods.Bridge.Tiles.Rest t L → D → OAI.NumberTheory.Transcendence.CurvePeriods.Bridge.Poly L) → OAI.NumberTheory.Transcendence.CurvePeriods.Shape.A (@OAI.NumberTheory.Transcendence.CurvePeriods.Bridge.Format L t p Y ec_h0 s ec_h2) → OAI.NumberTheory.Transcendence.CurvePeriods.Shape.B (@OAI.NumberTheory.Transcendence.CurvePeriods.Bridge.Format L t p Y ec_h0 s ec_h2) → OAI.NumberTheory.Transcendence.CurvePeriods.Bridge.Tiles.D t → OAI.NumberTheory.Transcendence.CurvePeriods.Bridge.Tiles.P t → OAI.NumberTheory.Transcendence.CurvePeriods.Bridge.Tiles.Rest t L → @OAI.NumberTheory.Transcendence.CurvePeriods.Bridge.K₀ L p Y → @OAI.NumberTheory.Transcendence.CurvePeriods.Bridge.K₁ L p Y → OAI.NumberTheory.Transcendence.CurvePeriods.Bridge.Tiles.P t → @OAI.NumberTheory.Transcendence.CurvePeriods.Bridge.Buffer L p → OAI.NumberTheory.Transcendence.CurvePeriods.Bridge.Tiles.Tracks t L → D → OAI.NumberTheory.Transcendence.CurvePeriods.Bridge.Poly L :=
  fun (L : Nat) (t : OAI.NumberTheory.Transcendence.CurvePeriods.Bridge.Tiles) (p : OAI.NumberTheory.Transcendence.CurvePeriods.Pace L) (Y : Type) (ec_h0 : Fintype Y) (s : Nat) (ec_h2 : @NeZero Nat (@MulZeroClass.toZero Nat Nat.instMulZeroClass) (@OAI.NumberTheory.Transcendence.CurvePeriods.Bridge.M L p)) (D : Type) (V : Matrix D (@OAI.NumberTheory.Transcendence.CurvePeriods.Bridge.Tiles.GateIdx L t p Y) (OAI.NumberTheory.Transcendence.CurvePeriods.Bridge.Poly L)) (U : @OAI.NumberTheory.Transcendence.CurvePeriods.Bridge.Call L t p Y ec_h0 s → @OAI.NumberTheory.Transcendence.CurvePeriods.Bridge.Aft L t p Y → OAI.NumberTheory.Transcendence.CurvePeriods.Bridge.Tiles.Rest t L → D → OAI.NumberTheory.Transcendence.CurvePeriods.Bridge.Poly L) (a : OAI.NumberTheory.Transcendence.CurvePeriods.Shape.A (@OAI.NumberTheory.Transcendence.CurvePeriods.Bridge.Format L t p Y ec_h0 s ec_h2)) (b : OAI.NumberTheory.Transcendence.CurvePeriods.Shape.B (@OAI.NumberTheory.Transcendence.CurvePeriods.Bridge.Format L t p Y ec_h0 s ec_h2)) (x11 : OAI.NumberTheory.Transcendence.CurvePeriods.Bridge.Tiles.D t) (x12 : OAI.NumberTheory.Transcendence.CurvePeriods.Bridge.Tiles.P t) (x2 : OAI.NumberTheory.Transcendence.CurvePeriods.Bridge.Tiles.Rest t L) (x : @OAI.NumberTheory.Transcendence.CurvePeriods.Bridge.K₀ L p Y) (x1 : @OAI.NumberTheory.Transcendence.CurvePeriods.Bridge.K₁ L p Y) (x211 : OAI.NumberTheory.Transcendence.CurvePeriods.Bridge.Tiles.P t) (x212 : @OAI.NumberTheory.Transcendence.CurvePeriods.Bridge.Buffer L p) (x22 : OAI.NumberTheory.Transcendence.CurvePeriods.Bridge.Tiles.Tracks t L) (d : D) ↦ ec20782_7070_1_93 L (ec20782_7070_1_560 L t p Y ec_h0 s ec_h2 D U b x2 x1 x211 x212 x22 d) (ec20782_7070_1_561 L t p Y ec_h0 s ec_h2 D V a x11 x12 x d)

@[reducible] noncomputable def ec20782_7070_1_571 :
    (L : Nat) → (t : OAI.NumberTheory.Transcendence.CurvePeriods.Bridge.Tiles) → (p : OAI.NumberTheory.Transcendence.CurvePeriods.Pace L) → (Y : Type) → (ec_h0 : Fintype Y) → (s : Nat) → (ec_h2 : @NeZero Nat (@MulZeroClass.toZero Nat Nat.instMulZeroClass) (@OAI.NumberTheory.Transcendence.CurvePeriods.Bridge.M L p)) → (D : Type) → Matrix D (@OAI.NumberTheory.Transcendence.CurvePeriods.Bridge.Tiles.GateIdx L t p Y) (OAI.NumberTheory.Transcendence.CurvePeriods.Bridge.Poly L) → (@OAI.NumberTheory.Transcendence.CurvePeriods.Bridge.Call L t p Y ec_h0 s → @OAI.NumberTheory.Transcendence.CurvePeriods.Bridge.Aft L t p Y → OAI.NumberTheory.Transcendence.CurvePeriods.Bridge.Tiles.Rest t L → D → OAI.NumberTheory.Transcendence.CurvePeriods.Bridge.Poly L) → OAI.NumberTheory.Transcendence.CurvePeriods.Shape.A (@OAI.NumberTheory.Transcendence.CurvePeriods.Bridge.Format L t p Y ec_h0 s ec_h2) → OAI.NumberTheory.Transcendence.CurvePeriods.Shape.B (@OAI.NumberTheory.Transcendence.CurvePeriods.Bridge.Format L t p Y ec_h0 s ec_h2) → OAI.NumberTheory.Transcendence.CurvePeriods.Bridge.Tiles.D t → OAI.NumberTheory.Transcendence.CurvePeriods.Bridge.Tiles.P t → OAI.NumberTheory.Transcendence.CurvePeriods.Bridge.Tiles.Rest t L → @OAI.NumberTheory.Transcendence.CurvePeriods.Bridge.K₀ L p Y → @OAI.NumberTheory.Transcendence.CurvePeriods.Bridge.K₁ L p Y → OAI.NumberTheory.Transcendence.CurvePeriods.Bridge.Tiles.P t → @OAI.NumberTheory.Transcendence.CurvePeriods.Bridge.Buffer L p → OAI.NumberTheory.Transcendence.CurvePeriods.Bridge.Tiles.Tracks t L → D → OAI.NumberTheory.Transcendence.CurvePeriods.Bridge.Poly L :=
  fun (L : Nat) (t : OAI.NumberTheory.Transcendence.CurvePeriods.Bridge.Tiles) (p : OAI.NumberTheory.Transcendence.CurvePeriods.Pace L) (Y : Type) (ec_h0 : Fintype Y) (s : Nat) (ec_h2 : @NeZero Nat (@MulZeroClass.toZero Nat Nat.instMulZeroClass) (@OAI.NumberTheory.Transcendence.CurvePeriods.Bridge.M L p)) (D : Type) (V : Matrix D (@OAI.NumberTheory.Transcendence.CurvePeriods.Bridge.Tiles.GateIdx L t p Y) (OAI.NumberTheory.Transcendence.CurvePeriods.Bridge.Poly L)) (U : @OAI.NumberTheory.Transcendence.CurvePeriods.Bridge.Call L t p Y ec_h0 s → @OAI.NumberTheory.Transcendence.CurvePeriods.Bridge.Aft L t p Y → OAI.NumberTheory.Transcendence.CurvePeriods.Bridge.Tiles.Rest t L → D → OAI.NumberTheory.Transcendence.CurvePeriods.Bridge.Poly L) (a : OAI.NumberTheory.Transcendence.CurvePeriods.Shape.A (@OAI.NumberTheory.Transcendence.CurvePeriods.Bridge.Format L t p Y ec_h0 s ec_h2)) (b : OAI.NumberTheory.Transcendence.CurvePeriods.Shape.B (@OAI.NumberTheory.Transcendence.CurvePeriods.Bridge.Format L t p Y ec_h0 s ec_h2)) (x11 : OAI.NumberTheory.Transcendence.CurvePeriods.Bridge.Tiles.D t) (x12 : OAI.NumberTheory.Transcendence.CurvePeriods.Bridge.Tiles.P t) (x2 : OAI.NumberTheory.Transcendence.CurvePeriods.Bridge.Tiles.Rest t L) (x : @OAI.NumberTheory.Transcendence.CurvePeriods.Bridge.K₀ L p Y) (x1 : @OAI.NumberTheory.Transcendence.CurvePeriods.Bridge.K₁ L p Y) (x211 : OAI.NumberTheory.Transcendence.CurvePeriods.Bridge.Tiles.P t) (x212 : @OAI.NumberTheory.Transcendence.CurvePeriods.Bridge.Buffer L p) (x22 : OAI.NumberTheory.Transcendence.CurvePeriods.Bridge.Tiles.Tracks t L) (d : D) ↦ ec20782_7070_1_562 L t p Y ec_h0 s ec_h2 D V a x11 x12 x d (ec20782_7070_1_560 L t p Y ec_h0 s ec_h2 D U b x2 x1 x211 x212 x22 d)

@[reducible] noncomputable def ec20782_7070_1_572 :
    (L : Nat) → (t : OAI.NumberTheory.Transcendence.CurvePeriods.Bridge.Tiles) → (p : OAI.NumberTheory.Transcendence.CurvePeriods.Pace L) → (Y : Type) → (ec_h0 : Fintype Y) → (s : Nat) → @OAI.NumberTheory.Transcendence.CurvePeriods.Bridge.Script L t p Y ec_h0 s (OAI.NumberTheory.Transcendence.CurvePeriods.Bridge.Poly L) → OAI.NumberTheory.Transcendence.CurvePeriods.Bridge.Rep L → (OAI.NumberTheory.Transcendence.CurvePeriods.Bridge.Tiles.Pos t → Matrix (@OAI.NumberTheory.Transcendence.CurvePeriods.Bridge.K₀ L p Y) (@OAI.NumberTheory.Transcendence.CurvePeriods.Bridge.K₀ L p Y) (OAI.NumberTheory.Transcendence.CurvePeriods.Bridge.Poly L)) → (ec_h2 : @NeZero Nat (@MulZeroClass.toZero Nat Nat.instMulZeroClass) (@OAI.NumberTheory.Transcendence.CurvePeriods.Bridge.M L p)) → OAI.NumberTheory.Transcendence.CurvePeriods.Shape.W (@OAI.NumberTheory.Transcendence.CurvePeriods.Bridge.Format L t p Y ec_h0 s ec_h2) → OAI.NumberTheory.Transcendence.CurvePeriods.Shape.A (@OAI.NumberTheory.Transcendence.CurvePeriods.Bridge.Format L t p Y ec_h0 s ec_h2) → OAI.NumberTheory.Transcendence.CurvePeriods.Bridge.Tiles.D t → OAI.NumberTheory.Transcendence.CurvePeriods.Bridge.Tiles.P t → OAI.NumberTheory.Transcendence.CurvePeriods.Bridge.Tiles.Rest t L → @OAI.NumberTheory.Transcendence.CurvePeriods.Bridge.K₀ L p Y → OAI.NumberTheory.Transcendence.CurvePeriods.Bridge.Poly L :=
  fun (L : Nat) (t : OAI.NumberTheory.Transcendence.CurvePeriods.Bridge.Tiles) (p : OAI.NumberTheory.Transcendence.CurvePeriods.Pace L) (Y : Type) (ec_h0 : Fintype Y) (s : Nat) (S : @OAI.NumberTheory.Transcendence.CurvePeriods.Bridge.Script L t p Y ec_h0 s (OAI.NumberTheory.Transcendence.CurvePeriods.Bridge.Poly L)) (j : OAI.NumberTheory.Transcendence.CurvePeriods.Bridge.Rep L) (load : OAI.NumberTheory.Transcendence.CurvePeriods.Bridge.Tiles.Pos t → Matrix (@OAI.NumberTheory.Transcendence.CurvePeriods.Bridge.K₀ L p Y) (@OAI.NumberTheory.Transcendence.CurvePeriods.Bridge.K₀ L p Y) (OAI.NumberTheory.Transcendence.CurvePeriods.Bridge.Poly L)) (ec_h2 : @NeZero Nat (@MulZeroClass.toZero Nat Nat.instMulZeroClass) (@OAI.NumberTheory.Transcendence.CurvePeriods.Bridge.M L p)) (w : OAI.NumberTheory.Transcendence.CurvePeriods.Shape.W (@OAI.NumberTheory.Transcendence.CurvePeriods.Bridge.Format L t p Y ec_h0 s ec_h2)) (a : OAI.NumberTheory.Transcendence.CurvePeriods.Shape.A (@OAI.NumberTheory.Transcendence.CurvePeriods.Bridge.Format L t p Y ec_h0 s ec_h2)) (x11 : OAI.NumberTheory.Transcendence.CurvePeriods.Bridge.Tiles.D t) (x12 : OAI.NumberTheory.Transcendence.CurvePeriods.Bridge.Tiles.P t) (x2 : OAI.NumberTheory.Transcendence.CurvePeriods.Bridge.Tiles.Rest t L) (x : @OAI.NumberTheory.Transcendence.CurvePeriods.Bridge.K₀ L p Y) ↦ ec20782_7070_1_107 L (ec20782_7070_1_569 L t p Y ec_h0 s S j load ec_h2 w a x11 x12 x2 x)

@[reducible] noncomputable def ec20782_7070_1_574 :
    (L : Nat) → (t : OAI.NumberTheory.Transcendence.CurvePeriods.Bridge.Tiles) → (p : OAI.NumberTheory.Transcendence.CurvePeriods.Pace L) → (Y : Type) → (ec_h0 : Fintype Y) → (s : Nat) → Matrix (@OAI.NumberTheory.Transcendence.CurvePeriods.Bridge.Rear L t p Y) (@OAI.NumberTheory.Transcendence.CurvePeriods.Bridge.Aft L t p Y) (OAI.NumberTheory.Transcendence.CurvePeriods.Bridge.Poly L) → (ec_h2 : @NeZero Nat (@MulZeroClass.toZero Nat Nat.instMulZeroClass) (@OAI.NumberTheory.Transcendence.CurvePeriods.Bridge.M L p)) → (D : Type) → Matrix D (@OAI.NumberTheory.Transcendence.CurvePeriods.Bridge.Tiles.GateIdx L t p Y) (OAI.NumberTheory.Transcendence.CurvePeriods.Bridge.Poly L) → OAI.NumberTheory.Transcendence.CurvePeriods.Shape.A (@OAI.NumberTheory.Transcendence.CurvePeriods.Bridge.Format L t p Y ec_h0 s ec_h2) → OAI.NumberTheory.Transcendence.CurvePeriods.Shape.C (@OAI.NumberTheory.Transcendence.CurvePeriods.Bridge.Format L t p Y ec_h0 s ec_h2) → OAI.NumberTheory.Transcendence.CurvePeriods.Bridge.Tiles.D t → OAI.NumberTheory.Transcendence.CurvePeriods.Bridge.Tiles.P t → @OAI.NumberTheory.Transcendence.CurvePeriods.Bridge.K₀ L p Y → @OAI.NumberTheory.Transcendence.CurvePeriods.Bridge.K₁ L p Y → OAI.NumberTheory.Transcendence.CurvePeriods.Bridge.Tiles.P t → @OAI.NumberTheory.Transcendence.CurvePeriods.Bridge.Buffer L p → OAI.NumberTheory.Transcendence.CurvePeriods.Bridge.Tiles.Tracks t L → D → OAI.NumberTheory.Transcendence.CurvePeriods.Bridge.Poly L :=
  fun (L : Nat) (t : OAI.NumberTheory.Transcendence.CurvePeriods.Bridge.Tiles) (p : OAI.NumberTheory.Transcendence.CurvePeriods.Pace L) (Y : Type) (ec_h0 : Fintype Y) (s : Nat) (out : Matrix (@OAI.NumberTheory.Transcendence.CurvePeriods.Bridge.Rear L t p Y) (@OAI.NumberTheory.Transcendence.CurvePeriods.Bridge.Aft L t p Y) (OAI.NumberTheory.Transcendence.CurvePeriods.Bridge.Poly L)) (ec_h2 : @NeZero Nat (@MulZeroClass.toZero Nat Nat.instMulZeroClass) (@OAI.NumberTheory.Transcendence.CurvePeriods.Bridge.M L p)) (D : Type) (V : Matrix D (@OAI.NumberTheory.Transcendence.CurvePeriods.Bridge.Tiles.GateIdx L t p Y) (OAI.NumberTheory.Transcendence.CurvePeriods.Bridge.Poly L)) (a : OAI.NumberTheory.Transcendence.CurvePeriods.Shape.A (@OAI.NumberTheory.Transcendence.CurvePeriods.Bridge.Format L t p Y ec_h0 s ec_h2)) (c : OAI.NumberTheory.Transcendence.CurvePeriods.Shape.C (@OAI.NumberTheory.Transcendence.CurvePeriods.Bridge.Format L t p Y ec_h0 s ec_h2)) (x11 : OAI.NumberTheory.Transcendence.CurvePeriods.Bridge.Tiles.D t) (x12 : OAI.NumberTheory.Transcendence.CurvePeriods.Bridge.Tiles.P t) (x : @OAI.NumberTheory.Transcendence.CurvePeriods.Bridge.K₀ L p Y) (x1 : @OAI.NumberTheory.Transcendence.CurvePeriods.Bridge.K₁ L p Y) (x211 : OAI.NumberTheory.Transcendence.CurvePeriods.Bridge.Tiles.P t) (x212 : @OAI.NumberTheory.Transcendence.CurvePeriods.Bridge.Buffer L p) (x22 : OAI.NumberTheory.Transcendence.CurvePeriods.Bridge.Tiles.Tracks t L) (d : D) ↦ ec20782_7070_1_562 L t p Y ec_h0 s ec_h2 D V a x11 x12 x d (ec20782_7070_1_563 L t p Y ec_h0 s out ec_h2 c x1 x211 x212 x22)

@[reducible] noncomputable def ec20782_7070_1_576 :
    (L : Nat) → (t : OAI.NumberTheory.Transcendence.CurvePeriods.Bridge.Tiles) → (p : OAI.NumberTheory.Transcendence.CurvePeriods.Pace L) → (Y : Type) → (ec_h0 : Fintype Y) → (s : Nat) → @OAI.NumberTheory.Transcendence.CurvePeriods.Bridge.Script L t p Y ec_h0 s (OAI.NumberTheory.Transcendence.CurvePeriods.Bridge.Poly L) → OAI.NumberTheory.Transcendence.CurvePeriods.Bridge.Rep L → (OAI.NumberTheory.Transcendence.CurvePeriods.Bridge.Tiles.Pos t → Matrix (@OAI.NumberTheory.Transcendence.CurvePeriods.Bridge.K₀ L p Y) (@OAI.NumberTheory.Transcendence.CurvePeriods.Bridge.K₀ L p Y) (OAI.NumberTheory.Transcendence.CurvePeriods.Bridge.Poly L)) → (ec_h2 : @NeZero Nat (@MulZeroClass.toZero Nat Nat.instMulZeroClass) (@OAI.NumberTheory.Transcendence.CurvePeriods.Bridge.M L p)) → (D : Type) → Matrix D (@OAI.NumberTheory.Transcendence.CurvePeriods.Bridge.Tiles.GateIdx L t p Y) (OAI.NumberTheory.Transcendence.CurvePeriods.Bridge.Poly L) → OAI.NumberTheory.Transcendence.CurvePeriods.Shape.W (@OAI.NumberTheory.Transcendence.CurvePeriods.Bridge.Format L t p Y ec_h0 s ec_h2) → OAI.NumberTheory.Transcendence.CurvePeriods.Shape.A (@OAI.NumberTheory.Transcendence.CurvePeriods.Bridge.Format L t p Y ec_h0 s ec_h2) → OAI.NumberTheory.Transcendence.CurvePeriods.Bridge.Tiles.D t → OAI.NumberTheory.Transcendence.CurvePeriods.Bridge.Tiles.P t → OAI.NumberTheory.Transcendence.CurvePeriods.Bridge.Tiles.Rest t L → @OAI.NumberTheory.Transcendence.CurvePeriods.Bridge.K₀ L p Y → D → OAI.NumberTheory.Transcendence.CurvePeriods.Bridge.Poly L :=
  fun (L : Nat) (t : OAI.NumberTheory.Transcendence.CurvePeriods.Bridge.Tiles) (p : OAI.NumberTheory.Transcendence.CurvePeriods.Pace L) (Y : Type) (ec_h0 : Fintype Y) (s : Nat) (S : @OAI.NumberTheory.Transcendence.CurvePeriods.Bridge.Script L t p Y ec_h0 s (OAI.NumberTheory.Transcendence.CurvePeriods.Bridge.Poly L)) (j : OAI.NumberTheory.Transcendence.CurvePeriods.Bridge.Rep L) (load : OAI.NumberTheory.Transcendence.CurvePeriods.Bridge.Tiles.Pos t → Matrix (@OAI.NumberTheory.Transcendence.CurvePeriods.Bridge.K₀ L p Y) (@OAI.NumberTheory.Transcendence.CurvePeriods.Bridge.K₀ L p Y) (OAI.NumberTheory.Transcendence.CurvePeriods.Bridge.Poly L)) (ec_h2 : @NeZero Nat (@MulZeroClass.toZero Nat Nat.instMulZeroClass) (@OAI.NumberTheory.Transcendence.CurvePeriods.Bridge.M L p)) (D : Type) (V : Matrix D (@OAI.NumberTheory.Transcendence.CurvePeriods.Bridge.Tiles.GateIdx L t p Y) (OAI.NumberTheory.Transcendence.CurvePeriods.Bridge.Poly L)) (w : OAI.NumberTheory.Transcendence.CurvePeriods.Shape.W (@OAI.NumberTheory.Transcendence.CurvePeriods.Bridge.Format L t p Y ec_h0 s ec_h2)) (a : OAI.NumberTheory.Transcendence.CurvePeriods.Shape.A (@OAI.NumberTheory.Transcendence.CurvePeriods.Bridge.Format L t p Y ec_h0 s ec_h2)) (x11 : OAI.NumberTheory.Transcendence.CurvePeriods.Bridge.Tiles.D t) (x12 : OAI.NumberTheory.Transcendence.CurvePeriods.Bridge.Tiles.P t) (x2 : OAI.NumberTheory.Transcendence.CurvePeriods.Bridge.Tiles.Rest t L) (x : @OAI.NumberTheory.Transcendence.CurvePeriods.Bridge.K₀ L p Y) (d : D) ↦ ec20782_7070_1_566 L t p Y ec_h0 s S j ec_h2 w x11 x12 x2 (ec20782_7070_1_568 L t p Y ec_h0 s load ec_h2 D V a x11 x12 x d)

@[reducible] noncomputable def ec20782_7070_1_577 :
    (L : Nat) → (t : OAI.NumberTheory.Transcendence.CurvePeriods.Bridge.Tiles) → (p : OAI.NumberTheory.Transcendence.CurvePeriods.Pace L) → (Y : Type) → (ec_h0 : Fintype Y) → (s : Nat) → Matrix (@OAI.NumberTheory.Transcendence.CurvePeriods.Bridge.Rear L t p Y) (@OAI.NumberTheory.Transcendence.CurvePeriods.Bridge.Aft L t p Y) (OAI.NumberTheory.Transcendence.CurvePeriods.Bridge.Poly L) → (ec_h2 : @NeZero Nat (@MulZeroClass.toZero Nat Nat.instMulZeroClass) (@OAI.NumberTheory.Transcendence.CurvePeriods.Bridge.M L p)) → (D : Type) → Matrix D (@OAI.NumberTheory.Transcendence.CurvePeriods.Bridge.Tiles.GateIdx L t p Y) (OAI.NumberTheory.Transcendence.CurvePeriods.Bridge.Poly L) → (@OAI.NumberTheory.Transcendence.CurvePeriods.Bridge.Call L t p Y ec_h0 s → @OAI.NumberTheory.Transcendence.CurvePeriods.Bridge.Aft L t p Y → OAI.NumberTheory.Transcendence.CurvePeriods.Bridge.Tiles.Rest t L → D → OAI.NumberTheory.Transcendence.CurvePeriods.Bridge.Poly L) → OAI.NumberTheory.Transcendence.CurvePeriods.Shape.A (@OAI.NumberTheory.Transcendence.CurvePeriods.Bridge.Format L t p Y ec_h0 s ec_h2) → OAI.NumberTheory.Transcendence.CurvePeriods.Shape.B (@OAI.NumberTheory.Transcendence.CurvePeriods.Bridge.Format L t p Y ec_h0 s ec_h2) → OAI.NumberTheory.Transcendence.CurvePeriods.Shape.C (@OAI.NumberTheory.Transcendence.CurvePeriods.Bridge.Format L t p Y ec_h0 s ec_h2) → OAI.NumberTheory.Transcendence.CurvePeriods.Bridge.Tiles.D t → OAI.NumberTheory.Transcendence.CurvePeriods.Bridge.Tiles.P t → OAI.NumberTheory.Transcendence.CurvePeriods.Bridge.Tiles.Rest t L → @OAI.NumberTheory.Transcendence.CurvePeriods.Bridge.K₀ L p Y → @OAI.NumberTheory.Transcendence.CurvePeriods.Bridge.K₁ L p Y → OAI.NumberTheory.Transcendence.CurvePeriods.Bridge.Tiles.P t → @OAI.NumberTheory.Transcendence.CurvePeriods.Bridge.Buffer L p → OAI.NumberTheory.Transcendence.CurvePeriods.Bridge.Tiles.Tracks t L → D → OAI.NumberTheory.Transcendence.CurvePeriods.Bridge.Poly L :=
  fun (L : Nat) (t : OAI.NumberTheory.Transcendence.CurvePeriods.Bridge.Tiles) (p : OAI.NumberTheory.Transcendence.CurvePeriods.Pace L) (Y : Type) (ec_h0 : Fintype Y) (s : Nat) (out : Matrix (@OAI.NumberTheory.Transcendence.CurvePeriods.Bridge.Rear L t p Y) (@OAI.NumberTheory.Transcendence.CurvePeriods.Bridge.Aft L t p Y) (OAI.NumberTheory.Transcendence.CurvePeriods.Bridge.Poly L)) (ec_h2 : @NeZero Nat (@MulZeroClass.toZero Nat Nat.instMulZeroClass) (@OAI.NumberTheory.Transcendence.CurvePeriods.Bridge.M L p)) (D : Type) (V : Matrix D (@OAI.NumberTheory.Transcendence.CurvePeriods.Bridge.Tiles.GateIdx L t p Y) (OAI.NumberTheory.Transcendence.CurvePeriods.Bridge.Poly L)) (U : @OAI.NumberTheory.Transcendence.CurvePeriods.Bridge.Call L t p Y ec_h0 s → @OAI.NumberTheory.Transcendence.CurvePeriods.Bridge.Aft L t p Y → OAI.NumberTheory.Transcendence.CurvePeriods.Bridge.Tiles.Rest t L → D → OAI.NumberTheory.Transcendence.CurvePeriods.Bridge.Poly L) (a : OAI.NumberTheory.Transcendence.CurvePeriods.Shape.A (@OAI.NumberTheory.Transcendence.CurvePeriods.Bridge.Format L t p Y ec_h0 s ec_h2)) (b : OAI.NumberTheory.Transcendence.CurvePeriods.Shape.B (@OAI.NumberTheory.Transcendence.CurvePeriods.Bridge.Format L t p Y ec_h0 s ec_h2)) (c : OAI.NumberTheory.Transcendence.CurvePeriods.Shape.C (@OAI.NumberTheory.Transcendence.CurvePeriods.Bridge.Format L t p Y ec_h0 s ec_h2)) (x11 : OAI.NumberTheory.Transcendence.CurvePeriods.Bridge.Tiles.D t) (x12 : OAI.NumberTheory.Transcendence.CurvePeriods.Bridge.Tiles.P t) (x2 : OAI.NumberTheory.Transcendence.CurvePeriods.Bridge.Tiles.Rest t L) (x : @OAI.NumberTheory.Transcendence.CurvePeriods.Bridge.K₀ L p Y) (x1 : @OAI.NumberTheory.Transcendence.CurvePeriods.Bridge.K₁ L p Y) (x211 : OAI.NumberTheory.Transcendence.CurvePeriods.Bridge.Tiles.P t) (x212 : @OAI.NumberTheory.Transcendence.CurvePeriods.Bridge.Buffer L p) (x22 : OAI.NumberTheory.Transcendence.CurvePeriods.Bridge.Tiles.Tracks t L) (d : D) ↦ ec20782_7070_1_93 L (ec20782_7070_1_571 L t p Y ec_h0 s ec_h2 D V U a b x11 x12 x2 x x1 x211 x212 x22 d) (ec20782_7070_1_563 L t p Y ec_h0 s out ec_h2 c x1 x211 x212 x22)

@[reducible] noncomputable def ec20782_7070_1_578 :
    (L : Nat) → (t : OAI.NumberTheory.Transcendence.CurvePeriods.Bridge.Tiles) → (p : OAI.NumberTheory.Transcendence.CurvePeriods.Pace L) → (Y : Type) → (ec_h0 : Fintype Y) → (s : Nat) → Matrix (@OAI.NumberTheory.Transcendence.CurvePeriods.Bridge.Rear L t p Y) (@OAI.NumberTheory.Transcendence.CurvePeriods.Bridge.Aft L t p Y) (OAI.NumberTheory.Transcendence.CurvePeriods.Bridge.Poly L) → (ec_h2 : @NeZero Nat (@MulZeroClass.toZero Nat Nat.instMulZeroClass) (@OAI.NumberTheory.Transcendence.CurvePeriods.Bridge.M L p)) → (D : Type) → Matrix D (@OAI.NumberTheory.Transcendence.CurvePeriods.Bridge.Tiles.GateIdx L t p Y) (OAI.NumberTheory.Transcendence.CurvePeriods.Bridge.Poly L) → (@OAI.NumberTheory.Transcendence.CurvePeriods.Bridge.Call L t p Y ec_h0 s → @OAI.NumberTheory.Transcendence.CurvePeriods.Bridge.Aft L t p Y → OAI.NumberTheory.Transcendence.CurvePeriods.Bridge.Tiles.Rest t L → D → OAI.NumberTheory.Transcendence.CurvePeriods.Bridge.Poly L) → OAI.NumberTheory.Transcendence.CurvePeriods.Shape.A (@OAI.NumberTheory.Transcendence.CurvePeriods.Bridge.Format L t p Y ec_h0 s ec_h2) → OAI.NumberTheory.Transcendence.CurvePeriods.Shape.B (@OAI.NumberTheory.Transcendence.CurvePeriods.Bridge.Format L t p Y ec_h0 s ec_h2) → OAI.NumberTheory.Transcendence.CurvePeriods.Shape.C (@OAI.NumberTheory.Transcendence.CurvePeriods.Bridge.Format L t p Y ec_h0 s ec_h2) → OAI.NumberTheory.Transcendence.CurvePeriods.Bridge.Tiles.D t → OAI.NumberTheory.Transcendence.CurvePeriods.Bridge.Tiles.P t → OAI.NumberTheory.Transcendence.CurvePeriods.Bridge.Tiles.Rest t L → @OAI.NumberTheory.Transcendence.CurvePeriods.Bridge.K₀ L p Y → @OAI.NumberTheory.Transcendence.CurvePeriods.Bridge.K₁ L p Y → OAI.NumberTheory.Transcendence.CurvePeriods.Bridge.Tiles.P t → @OAI.NumberTheory.Transcendence.CurvePeriods.Bridge.Buffer L p → OAI.NumberTheory.Transcendence.CurvePeriods.Bridge.Tiles.Tracks t L → D → OAI.NumberTheory.Transcendence.CurvePeriods.Bridge.Poly L :=
  fun (L : Nat) (t : OAI.NumberTheory.Transcendence.CurvePeriods.Bridge.Tiles) (p : OAI.NumberTheory.Transcendence.CurvePeriods.Pace L) (Y : Type) (ec_h0 : Fintype Y) (s : Nat) (out : Matrix (@OAI.NumberTheory.Transcendence.CurvePeriods.Bridge.Rear L t p Y) (@OAI.NumberTheory.Transcendence.CurvePeriods.Bridge.Aft L t p Y) (OAI.NumberTheory.Transcendence.CurvePeriods.Bridge.Poly L)) (ec_h2 : @NeZero Nat (@MulZeroClass.toZero Nat Nat.instMulZeroClass) (@OAI.NumberTheory.Transcendence.CurvePeriods.Bridge.M L p)) (D : Type) (V : Matrix D (@OAI.NumberTheory.Transcendence.CurvePeriods.Bridge.Tiles.GateIdx L t p Y) (OAI.NumberTheory.Transcendence.CurvePeriods.Bridge.Poly L)) (U : @OAI.NumberTheory.Transcendence.CurvePeriods.Bridge.Call L t p Y ec_h0 s → @OAI.NumberTheory.Transcendence.CurvePeriods.Bridge.Aft L t p Y → OAI.NumberTheory.Transcendence.CurvePeriods.Bridge.Tiles.Rest t L → D → OAI.NumberTheory.Transcendence.CurvePeriods.Bridge.Poly L) (a : OAI.NumberTheory.Transcendence.CurvePeriods.Shape.A (@OAI.NumberTheory.Transcendence.CurvePeriods.Bridge.Format L t p Y ec_h0 s ec_h2)) (b : OAI.NumberTheory.Transcendence.CurvePeriods.Shape.B (@OAI.NumberTheory.Transcendence.CurvePeriods.Bridge.Format L t p Y ec_h0 s ec_h2)) (c : OAI.NumberTheory.Transcendence.CurvePeriods.Shape.C (@OAI.NumberTheory.Transcendence.CurvePeriods.Bridge.Format L t p Y ec_h0 s ec_h2)) (x11 : OAI.NumberTheory.Transcendence.CurvePeriods.Bridge.Tiles.D t) (x12 : OAI.NumberTheory.Transcendence.CurvePeriods.Bridge.Tiles.P t) (x2 : OAI.NumberTheory.Transcendence.CurvePeriods.Bridge.Tiles.Rest t L) (x : @OAI.NumberTheory.Transcendence.CurvePeriods.Bridge.K₀ L p Y) (x1 : @OAI.NumberTheory.Transcendence.CurvePeriods.Bridge.K₁ L p Y) (x211 : OAI.NumberTheory.Transcendence.CurvePeriods.Bridge.Tiles.P t) (x212 : @OAI.NumberTheory.Transcendence.CurvePeriods.Bridge.Buffer L p) (x22 : OAI.NumberTheory.Transcendence.CurvePeriods.Bridge.Tiles.Tracks t L) (d : D) ↦ ec20782_7070_1_93 L (ec20782_7070_1_570 L t p Y ec_h0 s ec_h2 D V U a b x11 x12 x2 x x1 x211 x212 x22 d) (ec20782_7070_1_563 L t p Y ec_h0 s out ec_h2 c x1 x211 x212 x22)

@[reducible] noncomputable def ec20782_7070_1_579 :
    (L : Nat) → (t : OAI.NumberTheory.Transcendence.CurvePeriods.Bridge.Tiles) → (p : OAI.NumberTheory.Transcendence.CurvePeriods.Pace L) → (Y : Type) → (ec_h0 : Fintype Y) → (s : Nat) → @OAI.NumberTheory.Transcendence.CurvePeriods.Bridge.Script L t p Y ec_h0 s (OAI.NumberTheory.Transcendence.CurvePeriods.Bridge.Poly L) → OAI.NumberTheory.Transcendence.CurvePeriods.Bridge.Rep L → (OAI.NumberTheory.Transcendence.CurvePeriods.Bridge.Tiles.Pos t → Matrix (@OAI.NumberTheory.Transcendence.CurvePeriods.Bridge.K₀ L p Y) (@OAI.NumberTheory.Transcendence.CurvePeriods.Bridge.K₀ L p Y) (OAI.NumberTheory.Transcendence.CurvePeriods.Bridge.Poly L)) → (ec_h2 : @NeZero Nat (@MulZeroClass.toZero Nat Nat.instMulZeroClass) (@OAI.NumberTheory.Transcendence.CurvePeriods.Bridge.M L p)) → (D : Type) → Matrix D (@OAI.NumberTheory.Transcendence.CurvePeriods.Bridge.Tiles.GateIdx L t p Y) (OAI.NumberTheory.Transcendence.CurvePeriods.Bridge.Poly L) → (@OAI.NumberTheory.Transcendence.CurvePeriods.Bridge.Call L t p Y ec_h0 s → @OAI.NumberTheory.Transcendence.CurvePeriods.Bridge.Aft L t p Y → OAI.NumberTheory.Transcendence.CurvePeriods.Bridge.Tiles.Rest t L → D → OAI.NumberTheory.Transcendence.CurvePeriods.Bridge.Poly L) → OAI.NumberTheory.Transcendence.CurvePeriods.Shape.W (@OAI.NumberTheory.Transcendence.CurvePeriods.Bridge.Format L t p Y ec_h0 s ec_h2) → OAI.NumberTheory.Transcendence.CurvePeriods.Shape.A (@OAI.NumberTheory.Transcendence.CurvePeriods.Bridge.Format L t p Y ec_h0 s ec_h2) → OAI.NumberTheory.Transcendence.CurvePeriods.Shape.B (@OAI.NumberTheory.Transcendence.CurvePeriods.Bridge.Format L t p Y ec_h0 s ec_h2) → OAI.NumberTheory.Transcendence.CurvePeriods.Bridge.Tiles.D t → OAI.NumberTheory.Transcendence.CurvePeriods.Bridge.Tiles.P t → OAI.NumberTheory.Transcendence.CurvePeriods.Bridge.Tiles.Rest t L → @OAI.NumberTheory.Transcendence.CurvePeriods.Bridge.K₀ L p Y → @OAI.NumberTheory.Transcendence.CurvePeriods.Bridge.K₁ L p Y → OAI.NumberTheory.Transcendence.CurvePeriods.Bridge.Tiles.P t → @OAI.NumberTheory.Transcendence.CurvePeriods.Bridge.Buffer L p → OAI.NumberTheory.Transcendence.CurvePeriods.Bridge.Tiles.Tracks t L → D → OAI.NumberTheory.Transcendence.CurvePeriods.Bridge.Poly L :=
  fun (L : Nat) (t : OAI.NumberTheory.Transcendence.CurvePeriods.Bridge.Tiles) (p : OAI.NumberTheory.Transcendence.CurvePeriods.Pace L) (Y : Type) (ec_h0 : Fintype Y) (s : Nat) (S : @OAI.NumberTheory.Transcendence.CurvePeriods.Bridge.Script L t p Y ec_h0 s (OAI.NumberTheory.Transcendence.CurvePeriods.Bridge.Poly L)) (j : OAI.NumberTheory.Transcendence.CurvePeriods.Bridge.Rep L) (load : OAI.NumberTheory.Transcendence.CurvePeriods.Bridge.Tiles.Pos t → Matrix (@OAI.NumberTheory.Transcendence.CurvePeriods.Bridge.K₀ L p Y) (@OAI.NumberTheory.Transcendence.CurvePeriods.Bridge.K₀ L p Y) (OAI.NumberTheory.Transcendence.CurvePeriods.Bridge.Poly L)) (ec_h2 : @NeZero Nat (@MulZeroClass.toZero Nat Nat.instMulZeroClass) (@OAI.NumberTheory.Transcendence.CurvePeriods.Bridge.M L p)) (D : Type) (V : Matrix D (@OAI.NumberTheory.Transcendence.CurvePeriods.Bridge.Tiles.GateIdx L t p Y) (OAI.NumberTheory.Transcendence.CurvePeriods.Bridge.Poly L)) (U : @OAI.NumberTheory.Transcendence.CurvePeriods.Bridge.Call L t p Y ec_h0 s → @OAI.NumberTheory.Transcendence.CurvePeriods.Bridge.Aft L t p Y → OAI.NumberTheory.Transcendence.CurvePeriods.Bridge.Tiles.Rest t L → D → OAI.NumberTheory.Transcendence.CurvePeriods.Bridge.Poly L) (w : OAI.NumberTheory.Transcendence.CurvePeriods.Shape.W (@OAI.NumberTheory.Transcendence.CurvePeriods.Bridge.Format L t p Y ec_h0 s ec_h2)) (a : OAI.NumberTheory.Transcendence.CurvePeriods.Shape.A (@OAI.NumberTheory.Transcendence.CurvePeriods.Bridge.Format L t p Y ec_h0 s ec_h2)) (b : OAI.NumberTheory.Transcendence.CurvePeriods.Shape.B (@OAI.NumberTheory.Transcendence.CurvePeriods.Bridge.Format L t p Y ec_h0 s ec_h2)) (x11 : OAI.NumberTheory.Transcendence.CurvePeriods.Bridge.Tiles.D t) (x12 : OAI.NumberTheory.Transcendence.CurvePeriods.Bridge.Tiles.P t) (x2 : OAI.NumberTheory.Transcendence.CurvePeriods.Bridge.Tiles.Rest t L) (x : @OAI.NumberTheory.Transcendence.CurvePeriods.Bridge.K₀ L p Y) (x1 : @OAI.NumberTheory.Transcendence.CurvePeriods.Bridge.K₁ L p Y) (x211 : OAI.NumberTheory.Transcendence.CurvePeriods.Bridge.Tiles.P t) (x212 : @OAI.NumberTheory.Transcendence.CurvePeriods.Bridge.Buffer L p) (x22 : OAI.NumberTheory.Transcendence.CurvePeriods.Bridge.Tiles.Tracks t L) (d : D) ↦ ec20782_7070_1_93 L (ec20782_7070_1_576 L t p Y ec_h0 s S j load ec_h2 D V w a x11 x12 x2 x d) (ec20782_7070_1_560 L t p Y ec_h0 s ec_h2 D U b x2 x1 x211 x212 x22 d)

@[reducible] noncomputable def ec20782_7070_1_580 :
    (L : Nat) → (t : OAI.NumberTheory.Transcendence.CurvePeriods.Bridge.Tiles) → (p : OAI.NumberTheory.Transcendence.CurvePeriods.Pace L) → (Y : Type) → (ec_h0 : Fintype Y) → (s : Nat) → @OAI.NumberTheory.Transcendence.CurvePeriods.Bridge.Script L t p Y ec_h0 s (OAI.NumberTheory.Transcendence.CurvePeriods.Bridge.Poly L) → OAI.NumberTheory.Transcendence.CurvePeriods.Bridge.Rep L → (OAI.NumberTheory.Transcendence.CurvePeriods.Bridge.Tiles.Pos t → Matrix (@OAI.NumberTheory.Transcendence.CurvePeriods.Bridge.K₀ L p Y) (@OAI.NumberTheory.Transcendence.CurvePeriods.Bridge.K₀ L p Y) (OAI.NumberTheory.Transcendence.CurvePeriods.Bridge.Poly L)) → (ec_h2 : @NeZero Nat (@MulZeroClass.toZero Nat Nat.instMulZeroClass) (@OAI.NumberTheory.Transcendence.CurvePeriods.Bridge.M L p)) → (D : Type) → Matrix D (@OAI.NumberTheory.Transcendence.CurvePeriods.Bridge.Tiles.GateIdx L t p Y) (OAI.NumberTheory.Transcendence.CurvePeriods.Bridge.Poly L) → (@OAI.NumberTheory.Transcendence.CurvePeriods.Bridge.Call L t p Y ec_h0 s → @OAI.NumberTheory.Transcendence.CurvePeriods.Bridge.Aft L t p Y → OAI.NumberTheory.Transcendence.CurvePeriods.Bridge.Tiles.Rest t L → D → OAI.NumberTheory.Transcendence.CurvePeriods.Bridge.Poly L) → OAI.NumberTheory.Transcendence.CurvePeriods.Shape.W (@OAI.NumberTheory.Transcendence.CurvePeriods.Bridge.Format L t p Y ec_h0 s ec_h2) → OAI.NumberTheory.Transcendence.CurvePeriods.Shape.A (@OAI.NumberTheory.Transcendence.CurvePeriods.Bridge.Format L t p Y ec_h0 s ec_h2) → OAI.NumberTheory.Transcendence.CurvePeriods.Shape.B (@OAI.NumberTheory.Transcendence.CurvePeriods.Bridge.Format L t p Y ec_h0 s ec_h2) → OAI.NumberTheory.Transcendence.CurvePeriods.Bridge.Tiles.D t → OAI.NumberTheory.Transcendence.CurvePeriods.Bridge.Tiles.P t → OAI.NumberTheory.Transcendence.CurvePeriods.Bridge.Tiles.Rest t L → @OAI.NumberTheory.Transcendence.CurvePeriods.Bridge.K₀ L p Y → @OAI.NumberTheory.Transcendence.CurvePeriods.Bridge.K₁ L p Y → OAI.NumberTheory.Transcendence.CurvePeriods.Bridge.Tiles.P t → @OAI.NumberTheory.Transcendence.CurvePeriods.Bridge.Buffer L p → OAI.NumberTheory.Transcendence.CurvePeriods.Bridge.Tiles.Tracks t L → D → OAI.NumberTheory.Transcendence.CurvePeriods.Bridge.Poly L :=
  fun (L : Nat) (t : OAI.NumberTheory.Transcendence.CurvePeriods.Bridge.Tiles) (p : OAI.NumberTheory.Transcendence.CurvePeriods.Pace L) (Y : Type) (ec_h0 : Fintype Y) (s : Nat) (S : @OAI.NumberTheory.Transcendence.CurvePeriods.Bridge.Script L t p Y ec_h0 s (OAI.NumberTheory.Transcendence.CurvePeriods.Bridge.Poly L)) (j : OAI.NumberTheory.Transcendence.CurvePeriods.Bridge.Rep L) (load : OAI.NumberTheory.Transcendence.CurvePeriods.Bridge.Tiles.Pos t → Matrix (@OAI.NumberTheory.Transcendence.CurvePeriods.Bridge.K₀ L p Y) (@OAI.NumberTheory.Transcendence.CurvePeriods.Bridge.K₀ L p Y) (OAI.NumberTheory.Transcendence.CurvePeriods.Bridge.Poly L)) (ec_h2 : @NeZero Nat (@MulZeroClass.toZero Nat Nat.instMulZeroClass) (@OAI.NumberTheory.Transcendence.CurvePeriods.Bridge.M L p)) (D : Type) (V : Matrix D (@OAI.NumberTheory.Transcendence.CurvePeriods.Bridge.Tiles.GateIdx L t p Y) (OAI.NumberTheory.Transcendence.CurvePeriods.Bridge.Poly L)) (U : @OAI.NumberTheory.Transcendence.CurvePeriods.Bridge.Call L t p Y ec_h0 s → @OAI.NumberTheory.Transcendence.CurvePeriods.Bridge.Aft L t p Y → OAI.NumberTheory.Transcendence.CurvePeriods.Bridge.Tiles.Rest t L → D → OAI.NumberTheory.Transcendence.CurvePeriods.Bridge.Poly L) (w : OAI.NumberTheory.Transcendence.CurvePeriods.Shape.W (@OAI.NumberTheory.Transcendence.CurvePeriods.Bridge.Format L t p Y ec_h0 s ec_h2)) (a : OAI.NumberTheory.Transcendence.CurvePeriods.Shape.A (@OAI.NumberTheory.Transcendence.CurvePeriods.Bridge.Format L t p Y ec_h0 s ec_h2)) (b : OAI.NumberTheory.Transcendence.CurvePeriods.Shape.B (@OAI.NumberTheory.Transcendence.CurvePeriods.Bridge.Format L t p Y ec_h0 s ec_h2)) (x11 : OAI.NumberTheory.Transcendence.CurvePeriods.Bridge.Tiles.D t) (x12 : OAI.NumberTheory.Transcendence.CurvePeriods.Bridge.Tiles.P t) (x2 : OAI.NumberTheory.Transcendence.CurvePeriods.Bridge.Tiles.Rest t L) (x : @OAI.NumberTheory.Transcendence.CurvePeriods.Bridge.K₀ L p Y) (x1 : @OAI.NumberTheory.Transcendence.CurvePeriods.Bridge.K₁ L p Y) (x211 : OAI.NumberTheory.Transcendence.CurvePeriods.Bridge.Tiles.P t) (x212 : @OAI.NumberTheory.Transcendence.CurvePeriods.Bridge.Buffer L p) (x22 : OAI.NumberTheory.Transcendence.CurvePeriods.Bridge.Tiles.Tracks t L) (d : D) ↦ ec20782_7070_1_93 L (ec20782_7070_1_569 L t p Y ec_h0 s S j load ec_h2 w a x11 x12 x2 x) (ec20782_7070_1_570 L t p Y ec_h0 s ec_h2 D V U a b x11 x12 x2 x x1 x211 x212 x22 d)

@[reducible] noncomputable def ec20782_7070_1_581 :
    (L : Nat) → (t : OAI.NumberTheory.Transcendence.CurvePeriods.Bridge.Tiles) → (p : OAI.NumberTheory.Transcendence.CurvePeriods.Pace L) → (Y : Type) → (ec_h0 : Fintype Y) → (s : Nat) → @OAI.NumberTheory.Transcendence.CurvePeriods.Bridge.Script L t p Y ec_h0 s (OAI.NumberTheory.Transcendence.CurvePeriods.Bridge.Poly L) → OAI.NumberTheory.Transcendence.CurvePeriods.Bridge.Rep L → (OAI.NumberTheory.Transcendence.CurvePeriods.Bridge.Tiles.Pos t → Matrix (@OAI.NumberTheory.Transcendence.CurvePeriods.Bridge.K₀ L p Y) (@OAI.NumberTheory.Transcendence.CurvePeriods.Bridge.K₀ L p Y) (OAI.NumberTheory.Transcendence.CurvePeriods.Bridge.Poly L)) → Matrix (@OAI.NumberTheory.Transcendence.CurvePeriods.Bridge.Rear L t p Y) (@OAI.NumberTheory.Transcendence.CurvePeriods.Bridge.Aft L t p Y) (OAI.NumberTheory.Transcendence.CurvePeriods.Bridge.Poly L) → (ec_h2 : @NeZero Nat (@MulZeroClass.toZero Nat Nat.instMulZeroClass) (@OAI.NumberTheory.Transcendence.CurvePeriods.Bridge.M L p)) → (D : Type) → Matrix D (@OAI.NumberTheory.Transcendence.CurvePeriods.Bridge.Tiles.GateIdx L t p Y) (OAI.NumberTheory.Transcendence.CurvePeriods.Bridge.Poly L) → (@OAI.NumberTheory.Transcendence.CurvePeriods.Bridge.Call L t p Y ec_h0 s → @OAI.NumberTheory.Transcendence.CurvePeriods.Bridge.Aft L t p Y → OAI.NumberTheory.Transcendence.CurvePeriods.Bridge.Tiles.Rest t L → D → OAI.NumberTheory.Transcendence.CurvePeriods.Bridge.Poly L) → OAI.NumberTheory.Transcendence.CurvePeriods.Shape.W (@OAI.NumberTheory.Transcendence.CurvePeriods.Bridge.Format L t p Y ec_h0 s ec_h2) → OAI.NumberTheory.Transcendence.CurvePeriods.Shape.A (@OAI.NumberTheory.Transcendence.CurvePeriods.Bridge.Format L t p Y ec_h0 s ec_h2) → OAI.NumberTheory.Transcendence.CurvePeriods.Shape.B (@OAI.NumberTheory.Transcendence.CurvePeriods.Bridge.Format L t p Y ec_h0 s ec_h2) → OAI.NumberTheory.Transcendence.CurvePeriods.Shape.C (@OAI.NumberTheory.Transcendence.CurvePeriods.Bridge.Format L t p Y ec_h0 s ec_h2) → OAI.NumberTheory.Transcendence.CurvePeriods.Bridge.Tiles.D t → OAI.NumberTheory.Transcendence.CurvePeriods.Bridge.Tiles.P t → OAI.NumberTheory.Transcendence.CurvePeriods.Bridge.Tiles.Rest t L → @OAI.NumberTheory.Transcendence.CurvePeriods.Bridge.K₀ L p Y → @OAI.NumberTheory.Transcendence.CurvePeriods.Bridge.K₁ L p Y → OAI.NumberTheory.Transcendence.CurvePeriods.Bridge.Tiles.P t → @OAI.NumberTheory.Transcendence.CurvePeriods.Bridge.Buffer L p → OAI.NumberTheory.Transcendence.CurvePeriods.Bridge.Tiles.Tracks t L → D → OAI.NumberTheory.Transcendence.CurvePeriods.Bridge.Poly L :=
  fun (L : Nat) (t : OAI.NumberTheory.Transcendence.CurvePeriods.Bridge.Tiles) (p : OAI.NumberTheory.Transcendence.CurvePeriods.Pace L) (Y : Type) (ec_h0 : Fintype Y) (s : Nat) (S : @OAI.NumberTheory.Transcendence.CurvePeriods.Bridge.Script L t p Y ec_h0 s (OAI.NumberTheory.Transcendence.CurvePeriods.Bridge.Poly L)) (j : OAI.NumberTheory.Transcendence.CurvePeriods.Bridge.Rep L) (load : OAI.NumberTheory.Transcendence.CurvePeriods.Bridge.Tiles.Pos t → Matrix (@OAI.NumberTheory.Transcendence.CurvePeriods.Bridge.K₀ L p Y) (@OAI.NumberTheory.Transcendence.CurvePeriods.Bridge.K₀ L p Y) (OAI.NumberTheory.Transcendence.CurvePeriods.Bridge.Poly L)) (out : Matrix (@OAI.NumberTheory.Transcendence.CurvePeriods.Bridge.Rear L t p Y) (@OAI.NumberTheory.Transcendence.CurvePeriods.Bridge.Aft L t p Y) (OAI.NumberTheory.Transcendence.CurvePeriods.Bridge.Poly L)) (ec_h2 : @NeZero Nat (@MulZeroClass.toZero Nat Nat.instMulZeroClass) (@OAI.NumberTheory.Transcendence.CurvePeriods.Bridge.M L p)) (D : Type) (V : Matrix D (@OAI.NumberTheory.Transcendence.CurvePeriods.Bridge.Tiles.GateIdx L t p Y) (OAI.NumberTheory.Transcendence.CurvePeriods.Bridge.Poly L)) (U : @OAI.NumberTheory.Transcendence.CurvePeriods.Bridge.Call L t p Y ec_h0 s → @OAI.NumberTheory.Transcendence.CurvePeriods.Bridge.Aft L t p Y → OAI.NumberTheory.Transcendence.CurvePeriods.Bridge.Tiles.Rest t L → D → OAI.NumberTheory.Transcendence.CurvePeriods.Bridge.Poly L) (w : OAI.NumberTheory.Transcendence.CurvePeriods.Shape.W (@OAI.NumberTheory.Transcendence.CurvePeriods.Bridge.Format L t p Y ec_h0 s ec_h2)) (a : OAI.NumberTheory.Transcendence.CurvePeriods.Shape.A (@OAI.NumberTheory.Transcendence.CurvePeriods.Bridge.Format L t p Y ec_h0 s ec_h2)) (b : OAI.NumberTheory.Transcendence.CurvePeriods.Shape.B (@OAI.NumberTheory.Transcendence.CurvePeriods.Bridge.Format L t p Y ec_h0 s ec_h2)) (c : OAI.NumberTheory.Transcendence.CurvePeriods.Shape.C (@OAI.NumberTheory.Transcendence.CurvePeriods.Bridge.Format L t p Y ec_h0 s ec_h2)) (x11 : OAI.NumberTheory.Transcendence.CurvePeriods.Bridge.Tiles.D t) (x12 : OAI.NumberTheory.Transcendence.CurvePeriods.Bridge.Tiles.P t) (x2 : OAI.NumberTheory.Transcendence.CurvePeriods.Bridge.Tiles.Rest t L) (x : @OAI.NumberTheory.Transcendence.CurvePeriods.Bridge.K₀ L p Y) (x1 : @OAI.NumberTheory.Transcendence.CurvePeriods.Bridge.K₁ L p Y) (x211 : OAI.NumberTheory.Transcendence.CurvePeriods.Bridge.Tiles.P t) (x212 : @OAI.NumberTheory.Transcendence.CurvePeriods.Bridge.Buffer L p) (x22 : OAI.NumberTheory.Transcendence.CurvePeriods.Bridge.Tiles.Tracks t L) (d : D) ↦ ec20782_7070_1_93 L (ec20782_7070_1_579 L t p Y ec_h0 s S j load ec_h2 D V U w a b x11 x12 x2 x x1 x211 x212 x22 d) (ec20782_7070_1_563 L t p Y ec_h0 s out ec_h2 c x1 x211 x212 x22)

end

open scoped Matrix.Norms.Operator OAI.NumberTheory.Transcendence.MvPolynomialNorm

end Script
end OAI.NumberTheory.Transcendence.CurvePeriods.Bridge
end
end
end

section
-- module Solutions.OAIQ847CP.Transcendence_CurvePeriods_Bridge_Allowance
attribute [-instance] _root_.AlgebraicGeometry.Scheme.IdealSheafData.instIsReducedSubschemeVanishingIdeal_solutions _root_.OAI.NumberTheory.Transcendence.numberField_bot _root_.OAI.NumberTheory.Transcendence.numberField_map _root_.OAI.NumberTheory.Transcendence.numberField_sup _root_.OAI.NumberTheory.Transcendence.zhatFact _root_.OAI.NumberTheory.Transcendence.Arith.Dioph.instIsAlgebraicAlgClosureRat
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

/-!
# Recovery price accounting

Following paper 6 §i18, we check the budgets. For the regular term
only the bare wire and slow/head-inventory costs are allowed, plus a
small overhead. For the rank-loss term we may also spend the gathers of
scalar resources; we still need a saving. Two points requiring close
estimates are the moment-code loss and the change between slow-clock
masks; we need both losses in *total* (over all tracks and samples)
to be small even in bits.
-/

section
noncomputable section
namespace OAI.NumberTheory.Transcendence.CurvePeriods.Bridge

set_option maxSynthPendingDepth 4
open Filter Pace Seed Tiles Shape
open OAI.NumberTheory.Transcendence.Tensor (bits bits_eq bits_nonneg )

variable {L : ℕ} {t : Tiles} {p : Pace L} {Y : Type} [Fintype Y]

def pot (t : Tiles) (p : Pace L) (Y : Type) [Fintype Y] :=
  40 * bits (t.Code L) + 21 * (bits (t.Head p) + bits (SlowMono p Y))

def packet (p : Pace L) := bits (S₀ p) + 20 * bits (S₁ p)

end OAI.NumberTheory.Transcendence.CurvePeriods.Bridge
end
end
end

section
-- module Solutions.OAIQ847CP.Transcendence_CurvePeriods_Bridge_Assembly
attribute [-instance] _root_.AlgebraicGeometry.Scheme.IdealSheafData.instIsReducedSubschemeVanishingIdeal_solutions _root_.OAI.NumberTheory.Transcendence.numberField_bot _root_.OAI.NumberTheory.Transcendence.numberField_map _root_.OAI.NumberTheory.Transcendence.numberField_sup _root_.OAI.NumberTheory.Transcendence.zhatFact _root_.OAI.NumberTheory.Transcendence.Arith.Dioph.instIsAlgebraicAlgClosureRat
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

/-!
# From exchange to bridge

The analogue of paper 6 Bridge (§i12, i17–18). Our variant is directly
in a protocol/price language and uses the exchange and Weyl filtration
adapted to our choice of seeds. Here we combine:

* Amplification and the high path formula;
* Low-side recovery and its price analysis;
* Arithmetic tuning and precision tracking.
-/
section
noncomputable section
namespace OAI.NumberTheory.Transcendence.CurvePeriods.Bridge

open Pace Seed Tiles Filter MvPolynomial
open scoped Matrix Matrix.Norms.Operator Kronecker OAI.NumberTheory.Transcendence.MvPolynomialNorm

set_option maxSynthPendingDepth 4

variable {L : ℕ} {p : Pace L}

open Real (exp)

/-- Log gain from amplification of fault suppression. -/
def saving (p : Pace L) : ℝ := copies L * (M p : ℝ)

def request (p : Pace L) : ℝ := (m L : ℝ) ^ 20 * p.N

structure Enough (p : Pace L) : Prop where
  height : tally p ≤ lam L ^ 4 * p.N
  error :
    exp (tally p - digits p) + exp (22*p.light - saving p) ≤ exp (-request p)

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

@[reducible] noncomputable def ec60404_3596_1_2898 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 101527848947409576234552016730929308695058229989270880256) ec60404_3596_1_2790

@[reducible] noncomputable def ec60404_3596_1_2962 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 101527848947409576234552016730929308695058229989270880256) ec60404_3596_1_2898

@[reducible] noncomputable def ec60404_3596_1_3022 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 101527848947409576234552016730929308695058229989270880256) ec60404_3596_1_2962

@[reducible] noncomputable def ec60404_3596_1_3117 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 101527848947409576234552016730929308695058229989270880256) ec60404_3596_1_3022

@[reducible] noncomputable def ec60404_3596_1_3190 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 101527848947409576234552016730929308695058229989270880256) ec60404_3596_1_3117

@[reducible] noncomputable def ec60404_3596_1_3244 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 101527848947409576234552016730929308695058229989270880256) ec60404_3596_1_3190

@[reducible] noncomputable def ec60404_3596_1_3268 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 101527848947409576234552016730929308695058229989270880256) ec60404_3596_1_3244

@[reducible] noncomputable def ec60404_3596_1_3336 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 101527848947409576234552016730929308695058229989270880256) ec60404_3596_1_3268

@[reducible] noncomputable def ec60404_3596_1_3383 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 101527848947409576234552016730929308695058229989270880256) ec60404_3596_1_3336

@[reducible] noncomputable def ec60404_3596_1_3463 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 101527848947409576234552016730929308695058229989270880256) ec60404_3596_1_3383

@[reducible] noncomputable def ec60404_3596_1_3501 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 101527848947409576234552016730929308695058229989270880256) ec60404_3596_1_3463

@[reducible] noncomputable def ec60404_3596_1_3529 :
    Nat → Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.pos ec60404_3596_1_3501

@[reducible] noncomputable def ec60404_3596_1_3535 :
    Nat → Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.neg ec60404_3596_1_3501

@[reducible] noncomputable def ec60404_3596_1_3585 :
    Nat :=
  ec60404_3596_1_3529 (nat_lit 1)

@[reducible] noncomputable def ec60404_3596_1_3589 :
    Nat :=
  ec60404_3596_1_3535 (nat_lit 1)

@[reducible] noncomputable def ec60404_3596_1_3613 :
    Nat :=
  ec60404_3596_1_3529 ec60404_3596_1_69

@[reducible] noncomputable def ec60404_3596_1_3615 :
    Nat :=
  Nat.add (nat_lit 0) ec60404_3596_1_3585

@[reducible] noncomputable def ec60404_3596_1_3616 :
    Nat :=
  Nat.mul (nat_lit 1048576) ec60404_3596_1_3585

@[reducible] noncomputable def ec60404_3596_1_3632 :
    Nat :=
  ec60404_3596_1_3535 ec60404_3596_1_69

@[reducible] noncomputable def ec60404_3596_1_3658 :
    Nat :=
  ec60404_3596_1_3535 ec60404_3596_1_345

@[reducible] noncomputable def ec60404_3596_1_3682 :
    Nat :=
  ec60404_3596_1_3529 ec60404_3596_1_345

@[reducible] noncomputable def ec60404_3596_1_3694 :
    Nat :=
  Nat.mul (Nat.succ (nat_lit 7614548488293026078138479349074100758415647800111923199)) ec60404_3596_1_3615

@[reducible] noncomputable def ec60404_3596_1_3710 :
    Nat :=
  ec60404_3596_1_3529 ec60404_3596_1_584

@[reducible] noncomputable def ec60404_3596_1_3725 :
    Nat :=
  ec60404_3596_1_3535 ec60404_3596_1_584

@[reducible] noncomputable def ec60404_3596_1_3737 :
    Nat :=
  ec60404_3596_1_3529 ec60404_3596_1_847

@[reducible] noncomputable def ec60404_3596_1_3758 :
    Nat :=
  Nat.mul (nat_lit 1048576) ec60404_3596_1_3725

@[reducible] noncomputable def ec60404_3596_1_3766 :
    Nat :=
  ec60404_3596_1_3535 ec60404_3596_1_847

@[reducible] noncomputable def ec60404_3596_1_3793 :
    Nat :=
  ec60404_3596_1_3535 ec60404_3596_1_1266

@[reducible] noncomputable def ec60404_3596_1_3795 :
    Nat :=
  ec60404_3596_1_3529 ec60404_3596_1_1266

@[reducible] noncomputable def ec60404_3596_1_3814 :
    Nat :=
  Nat.mul (nat_lit 53) ec60404_3596_1_3793

@[reducible] noncomputable def ec60404_3596_1_3816 :
    Nat :=
  Nat.mul (nat_lit 44) ec60404_3596_1_3793

@[reducible] noncomputable def ec60404_3596_1_3831 :
    Nat :=
  ec60404_3596_1_3535 ec60404_3596_1_1681

@[reducible] noncomputable def ec60404_3596_1_3836 :
    Nat :=
  ec60404_3596_1_3529 ec60404_3596_1_1681

@[reducible] noncomputable def ec60404_3596_1_3864 :
    Nat :=
  ec60404_3596_1_3529 ec60404_3596_1_1946

@[reducible] noncomputable def ec60404_3596_1_3865 :
    Nat :=
  Nat.mul (nat_lit 65536) ec60404_3596_1_3831

@[reducible] noncomputable def ec60404_3596_1_3868 :
    Nat :=
  ec60404_3596_1_3535 ec60404_3596_1_1946

@[reducible] noncomputable def ec60404_3596_1_3886 :
    Nat :=
  ec60404_3596_1_3529 ec60404_3596_1_2114

@[reducible] noncomputable def ec60404_3596_1_3902 :
    Nat :=
  Nat.mul (nat_lit 65536) ec60404_3596_1_3868

@[reducible] noncomputable def ec60404_3596_1_3904 :
    Nat :=
  ec60404_3596_1_3535 ec60404_3596_1_2114

@[reducible] noncomputable def ec60404_3596_1_3915 :
    Nat :=
  ec60404_3596_1_3529 ec60404_3596_1_2242

@[reducible] noncomputable def ec60404_3596_1_3935 :
    Nat :=
  ec60404_3596_1_3535 ec60404_3596_1_2242

@[reducible] noncomputable def ec60404_3596_1_3947 :
    Nat :=
  ec60404_3596_1_3529 ec60404_3596_1_2285

@[reducible] noncomputable def ec60404_3596_1_3948 :
    Nat :=
  ec60404_3596_1_3535 ec60404_3596_1_2285

@[reducible] noncomputable def ec60404_3596_1_3969 :
    Nat :=
  ec60404_3596_1_3529 ec60404_3596_1_2369

@[reducible] noncomputable def ec60404_3596_1_3977 :
    Nat :=
  Nat.mul (nat_lit 65536) ec60404_3596_1_3948

@[reducible] noncomputable def ec60404_3596_1_3990 :
    Nat :=
  ec60404_3596_1_3535 ec60404_3596_1_2369

@[reducible] noncomputable def ec60404_3596_1_4001 :
    Nat :=
  ec60404_3596_1_3529 ec60404_3596_1_2482

@[reducible] noncomputable def ec60404_3596_1_4011 :
    Nat :=
  ec60404_3596_1_3535 ec60404_3596_1_2482

@[reducible] noncomputable def ec60404_3596_1_4019 :
    Nat :=
  Nat.mul (nat_lit 65536) ec60404_3596_1_3990

@[reducible] noncomputable def ec60404_3596_1_4040 :
    Nat :=
  ec60404_3596_1_3535 ec60404_3596_1_2522

@[reducible] noncomputable def ec60404_3596_1_4055 :
    Nat :=
  ec60404_3596_1_3529 ec60404_3596_1_2522

@[reducible] noncomputable def ec60404_3596_1_4056 :
    Nat :=
  Nat.mul (nat_lit 65536) ec60404_3596_1_4011

@[reducible] noncomputable def ec60404_3596_1_4085 :
    Nat :=
  ec60404_3596_1_3529 ec60404_3596_1_2627

@[reducible] noncomputable def ec60404_3596_1_4088 :
    Nat :=
  ec60404_3596_1_3535 ec60404_3596_1_2627

@[reducible] noncomputable def ec60404_3596_1_4100 :
    Nat :=
  Nat.mul (nat_lit 65536) ec60404_3596_1_4088

@[reducible] noncomputable def ec60404_3596_1_4107 :
    Nat :=
  ec60404_3596_1_3529 ec60404_3596_1_2688

@[reducible] noncomputable def ec60404_3596_1_4117 :
    Nat :=
  ec60404_3596_1_3535 ec60404_3596_1_2688

@[reducible] noncomputable def ec60404_3596_1_4144 :
    Nat :=
  ec60404_3596_1_3535 ec60404_3596_1_2790

@[reducible] noncomputable def ec60404_3596_1_4150 :
    Nat :=
  ec60404_3596_1_3529 ec60404_3596_1_2790

@[reducible] noncomputable def ec60404_3596_1_4192 :
    Nat :=
  ec60404_3596_1_3535 ec60404_3596_1_2898

@[reducible] noncomputable def ec60404_3596_1_4200 :
    Nat :=
  Nat.mul (nat_lit 1048576) ec60404_3596_1_4144

@[reducible] noncomputable def ec60404_3596_1_4213 :
    Nat :=
  ec60404_3596_1_3529 ec60404_3596_1_2898

@[reducible] noncomputable def ec60404_3596_1_4241 :
    Nat :=
  ec60404_3596_1_3529 ec60404_3596_1_2962

@[reducible] noncomputable def ec60404_3596_1_4254 :
    Nat :=
  ec60404_3596_1_3535 ec60404_3596_1_2962

@[reducible] noncomputable def ec60404_3596_1_4292 :
    Nat :=
  ec60404_3596_1_3529 ec60404_3596_1_3022

@[reducible] noncomputable def ec60404_3596_1_4301 :
    Nat :=
  ec60404_3596_1_3535 ec60404_3596_1_3022

@[reducible] noncomputable def ec60404_3596_1_4326 :
    Nat :=
  ec60404_3596_1_3529 ec60404_3596_1_3117

@[reducible] noncomputable def ec60404_3596_1_4351 :
    Nat :=
  ec60404_3596_1_3535 ec60404_3596_1_3117

@[reducible] noncomputable def ec60404_3596_1_4380 :
    Nat :=
  ec60404_3596_1_3529 ec60404_3596_1_3190

@[reducible] noncomputable def ec60404_3596_1_4386 :
    Nat :=
  ec60404_3596_1_3535 ec60404_3596_1_3190

@[reducible] noncomputable def ec60404_3596_1_4403 :
    Nat :=
  ec60404_3596_1_3529 ec60404_3596_1_3244

@[reducible] noncomputable def ec60404_3596_1_4415 :
    Nat :=
  ec60404_3596_1_3535 ec60404_3596_1_3244

@[reducible] noncomputable def ec60404_3596_1_4425 :
    Nat :=
  Nat.mul (nat_lit 8) ec60404_3596_1_4386

@[reducible] noncomputable def ec60404_3596_1_4447 :
    Nat :=
  ec60404_3596_1_3535 ec60404_3596_1_3268

@[reducible] noncomputable def ec60404_3596_1_4450 :
    Nat :=
  ec60404_3596_1_3529 ec60404_3596_1_3268

@[reducible] noncomputable def ec60404_3596_1_4474 :
    Nat :=
  ec60404_3596_1_3535 ec60404_3596_1_3336

@[reducible] noncomputable def ec60404_3596_1_4489 :
    Nat :=
  Nat.mul (nat_lit 65536) ec60404_3596_1_4447

@[reducible] noncomputable def ec60404_3596_1_4502 :
    Nat :=
  ec60404_3596_1_3529 ec60404_3596_1_3336

@[reducible] noncomputable def ec60404_3596_1_4513 :
    Nat :=
  ec60404_3596_1_3529 ec60404_3596_1_3383

@[reducible] noncomputable def ec60404_3596_1_4525 :
    Nat :=
  ec60404_3596_1_3535 ec60404_3596_1_3383

@[reducible] noncomputable def ec60404_3596_1_4539 :
    Nat :=
  ec60404_3596_1_3529 ec60404_3596_1_3463

@[reducible] noncomputable def ec60404_3596_1_4549 :
    Nat :=
  Nat.mul (nat_lit 1048576) ec60404_3596_1_4525

@[reducible] noncomputable def ec60404_3596_1_4552 :
    Nat :=
  ec60404_3596_1_3535 ec60404_3596_1_3463

@[reducible] noncomputable def ec60404_3596_1_4582 :
    Nat :=
  Nat.mul (nat_lit 3) ec60404_3596_1_4552

@[reducible] noncomputable def ec60404_3596_1_4697 :
    Nat :=
  Nat.add ec60404_3596_1_3589 ec60404_3596_1_3613

@[reducible] noncomputable def ec60404_3596_1_4726 :
    Nat :=
  ec60404_3596_1_9 ec60404_3596_1_4697

@[reducible] noncomputable def ec60404_3596_1_4794 :
    Nat :=
  Nat.add ec60404_3596_1_3658 ec60404_3596_1_3710

@[reducible] noncomputable def ec60404_3596_1_4816 :
    Nat :=
  Nat.add ec60404_3596_1_3795 ec60404_3596_1_3616

@[reducible] noncomputable def ec60404_3596_1_4833 :
    Nat :=
  ec60404_3596_1_79 ec60404_3596_1_4794

@[reducible] noncomputable def ec60404_3596_1_4839 :
    Nat :=
  Nat.add ec60404_3596_1_3836 ec60404_3596_1_3616

@[reducible] noncomputable def ec60404_3596_1_4922 :
    Nat :=
  Nat.add ec60404_3596_1_3915 ec60404_3596_1_3616

@[reducible] noncomputable def ec60404_3596_1_4942 :
    Nat :=
  Nat.add ec60404_3596_1_3766 ec60404_3596_1_3864

@[reducible] noncomputable def ec60404_3596_1_4953 :
    Nat :=
  Nat.add ec60404_3596_1_3947 ec60404_3596_1_3616

@[reducible] noncomputable def ec60404_3596_1_4965 :
    Nat :=
  Nat.add ec60404_3596_1_3969 ec60404_3596_1_3616

@[reducible] noncomputable def ec60404_3596_1_4970 :
    Nat :=
  Nat.add ec60404_3596_1_3758 ec60404_3596_1_3886

@[reducible] noncomputable def ec60404_3596_1_4973 :
    Nat :=
  ec60404_3596_1_15 ec60404_3596_1_4942

@[reducible] noncomputable def ec60404_3596_1_4994 :
    Nat :=
  Nat.add ec60404_3596_1_4055 ec60404_3596_1_3616

@[reducible] noncomputable def ec60404_3596_1_5010 :
    Nat :=
  Nat.add ec60404_3596_1_4040 ec60404_3596_1_3682

@[reducible] noncomputable def ec60404_3596_1_5054 :
    Nat :=
  ec60404_3596_1_79 ec60404_3596_1_5010

@[reducible] noncomputable def ec60404_3596_1_5058 :
    Nat :=
  Nat.add ec60404_3596_1_4192 ec60404_3596_1_3589

@[reducible] noncomputable def ec60404_3596_1_5116 :
    Nat :=
  Nat.add ec60404_3596_1_3904 ec60404_3596_1_4001

@[reducible] noncomputable def ec60404_3596_1_5146 :
    Nat :=
  Nat.mul (Nat.succ (nat_lit 19342813113834066795298815)) ec60404_3596_1_5116

@[reducible] noncomputable def ec60404_3596_1_5175 :
    Nat :=
  Nat.add ec60404_3596_1_4403 ec60404_3596_1_3616

@[reducible] noncomputable def ec60404_3596_1_5198 :
    Nat :=
  Nat.add ec60404_3596_1_3816 ec60404_3596_1_4241

@[reducible] noncomputable def ec60404_3596_1_5214 :
    Nat :=
  Nat.add ec60404_3596_1_4200 ec60404_3596_1_3886

@[reducible] noncomputable def ec60404_3596_1_5233 :
    Nat :=
  ec60404_3596_1_127 ec60404_3596_1_5198

@[reducible] noncomputable def ec60404_3596_1_5247 :
    Nat :=
  Nat.mul (Nat.succ (nat_lit 19342813113834066795298814)) ec60404_3596_1_5214

@[reducible] noncomputable def ec60404_3596_1_5253 :
    Nat :=
  Nat.add ec60404_3596_1_3632 ec60404_3596_1_4539

@[reducible] noncomputable def ec60404_3596_1_5276 :
    Nat :=
  Nat.add ec60404_3596_1_3935 ec60404_3596_1_4292

@[reducible] noncomputable def ec60404_3596_1_5277 :
    Nat :=
  ec60404_3596_1_9 ec60404_3596_1_5253

@[reducible] noncomputable def ec60404_3596_1_5284 :
    Nat :=
  Nat.add ec60404_3596_1_3814 ec60404_3596_1_4450

@[reducible] noncomputable def ec60404_3596_1_5291 :
    Nat :=
  ec60404_3596_1_127 ec60404_3596_1_5276

@[reducible] noncomputable def ec60404_3596_1_5296 :
    Nat :=
  Nat.add ec60404_3596_1_4549 ec60404_3596_1_3737

@[reducible] noncomputable def ec60404_3596_1_5300 :
    Nat :=
  Nat.mul (Nat.succ (nat_lit 10633823966279326983230455932486942719)) ec60404_3596_1_5284

@[reducible] noncomputable def ec60404_3596_1_5313 :
    Nat :=
  ec60404_3596_1_15 ec60404_3596_1_5296

@[reducible] noncomputable def ec60404_3596_1_5329 :
    Nat :=
  Nat.add ec60404_3596_1_4117 ec60404_3596_1_4254

@[reducible] noncomputable def ec60404_3596_1_5335 :
    Nat :=
  Nat.add ec60404_3596_1_4301 ec60404_3596_1_4107

@[reducible] noncomputable def ec60404_3596_1_5347 :
    Nat :=
  ec60404_3596_1_127 ec60404_3596_1_5335

@[reducible] noncomputable def ec60404_3596_1_5360 :
    Nat :=
  Nat.add ec60404_3596_1_4351 ec60404_3596_1_4213

@[reducible] noncomputable def ec60404_3596_1_5369 :
    Nat :=
  Nat.add ec60404_3596_1_4474 ec60404_3596_1_4085

@[reducible] noncomputable def ec60404_3596_1_5373 :
    Nat :=
  ec60404_3596_1_5 ec60404_3596_1_5360

@[reducible] noncomputable def ec60404_3596_1_5387 :
    Nat :=
  ec60404_3596_1_127 ec60404_3596_1_5369

@[reducible] noncomputable def ec60404_3596_1_5418 :
    Nat :=
  Nat.add ec60404_3596_1_4425 ec60404_3596_1_4326

@[reducible] noncomputable def ec60404_3596_1_5420 :
    Nat :=
  Nat.add ec60404_3596_1_3865 ec60404_3596_1_4816

@[reducible] noncomputable def ec60404_3596_1_5428 :
    Nat :=
  Nat.add ec60404_3596_1_4415 ec60404_3596_1_4380

@[reducible] noncomputable def ec60404_3596_1_5438 :
    Nat :=
  Nat.mul (Nat.succ (nat_lit 563592670212804330111214167445464940543)) ec60404_3596_1_5420

@[reducible] noncomputable def ec60404_3596_1_5439 :
    Nat :=
  ec60404_3596_1_5 ec60404_3596_1_5418

@[reducible] noncomputable def ec60404_3596_1_5442 :
    Nat :=
  Nat.add ec60404_3596_1_3694 ec60404_3596_1_4973

@[reducible] noncomputable def ec60404_3596_1_5445 :
    Nat :=
  Nat.add ec60404_3596_1_3902 ec60404_3596_1_4839

@[reducible] noncomputable def ec60404_3596_1_5450 :
    Nat :=
  ec60404_3596_1_4 ec60404_3596_1_5428

@[reducible] noncomputable def ec60404_3596_1_5466 :
    Nat :=
  Nat.mul (Nat.succ (nat_lit 36935609235066344578168531677705990343491583)) ec60404_3596_1_5445

@[reducible] noncomputable def ec60404_3596_1_5507 :
    Nat :=
  Nat.add ec60404_3596_1_3977 ec60404_3596_1_4922

@[reducible] noncomputable def ec60404_3596_1_5519 :
    Nat :=
  ec60404_3596_1_127 ec60404_3596_1_5507

@[reducible] noncomputable def ec60404_3596_1_5520 :
    Nat :=
  Nat.add ec60404_3596_1_4019 ec60404_3596_1_4953

@[reducible] noncomputable def ec60404_3596_1_5523 :
    Nat :=
  Nat.add ec60404_3596_1_4582 ec60404_3596_1_4513

@[reducible] noncomputable def ec60404_3596_1_5531 :
    Nat :=
  Nat.mul (Nat.succ (nat_lit 2538195739559128421656012146113395853257410555699789823)) ec60404_3596_1_5523

@[reducible] noncomputable def ec60404_3596_1_5533 :
    Nat :=
  Nat.mul (Nat.succ (nat_lit 4503599627370495)) ec60404_3596_1_5520

@[reducible] noncomputable def ec60404_3596_1_5535 :
    Nat :=
  Nat.add ec60404_3596_1_4056 ec60404_3596_1_4965

@[reducible] noncomputable def ec60404_3596_1_5550 :
    Nat :=
  Nat.mul (Nat.succ (nat_lit 295147905179352825855)) ec60404_3596_1_5535

@[reducible] noncomputable def ec60404_3596_1_5573 :
    Nat :=
  Nat.add ec60404_3596_1_4100 ec60404_3596_1_4994

@[reducible] noncomputable def ec60404_3596_1_5584 :
    Nat :=
  ec60404_3596_1_79 ec60404_3596_1_5573

@[reducible] noncomputable def ec60404_3596_1_5605 :
    Nat :=
  Nat.add ec60404_3596_1_5058 ec60404_3596_1_4150

@[reducible] noncomputable def ec60404_3596_1_5621 :
    Nat :=
  ec60404_3596_1_5 ec60404_3596_1_5605

@[reducible] noncomputable def ec60404_3596_1_5735 :
    Nat :=
  Nat.add ec60404_3596_1_4489 ec60404_3596_1_5175

@[reducible] noncomputable def ec60404_3596_1_5748 :
    Nat :=
  ec60404_3596_1_4 ec60404_3596_1_5735

@[reducible] noncomputable def ec60404_3596_1_5784 :
    Nat :=
  Nat.add ec60404_3596_1_5146 ec60404_3596_1_4726

@[reducible] noncomputable def ec60404_3596_1_5804 :
    Nat :=
  Nat.add ec60404_3596_1_5329 ec60404_3596_1_4502

@[reducible] noncomputable def ec60404_3596_1_5810 :
    Nat :=
  ec60404_3596_1_127 ec60404_3596_1_5804

@[reducible] noncomputable def ec60404_3596_1_5885 :
    Nat :=
  Nat.add ec60404_3596_1_5313 ec60404_3596_1_4970

@[reducible] noncomputable def ec60404_3596_1_5915 :
    Nat :=
  Nat.add ec60404_3596_1_4833 ec60404_3596_1_5442

@[reducible] noncomputable def ec60404_3596_1_5922 :
    Nat :=
  Nat.add ec60404_3596_1_5054 ec60404_3596_1_5347

@[reducible] noncomputable def ec60404_3596_1_5947 :
    Nat :=
  Nat.add ec60404_3596_1_5233 ec60404_3596_1_5291

@[reducible] noncomputable def ec60404_3596_1_6017 :
    Nat :=
  Nat.add ec60404_3596_1_5450 ec60404_3596_1_5300

@[reducible] noncomputable def ec60404_3596_1_6026 :
    Nat :=
  Nat.add ec60404_3596_1_5247 ec60404_3596_1_5519

@[reducible] noncomputable def ec60404_3596_1_6039 :
    Nat :=
  Nat.add ec60404_3596_1_5531 ec60404_3596_1_5277

@[reducible] noncomputable def ec60404_3596_1_6040 :
    Nat :=
  Nat.add ec60404_3596_1_5373 ec60404_3596_1_5439

@[reducible] noncomputable def ec60404_3596_1_6087 :
    Nat :=
  Nat.add ec60404_3596_1_5466 ec60404_3596_1_5533

@[reducible] noncomputable def ec60404_3596_1_6137 :
    Nat :=
  Nat.add ec60404_3596_1_5748 ec60404_3596_1_5438

@[reducible] noncomputable def ec60404_3596_1_6179 :
    Nat :=
  Nat.add ec60404_3596_1_5550 ec60404_3596_1_5810

@[reducible] noncomputable def ec60404_3596_1_6212 :
    Nat :=
  Nat.add ec60404_3596_1_5621 ec60404_3596_1_5947

@[reducible] noncomputable def ec60404_3596_1_6214 :
    Nat :=
  Nat.add ec60404_3596_1_5387 ec60404_3596_1_6039

@[reducible] noncomputable def ec60404_3596_1_6225 :
    Nat :=
  Nat.add ec60404_3596_1_5784 ec60404_3596_1_5922

@[reducible] noncomputable def ec60404_3596_1_6254 :
    Nat :=
  Nat.add ec60404_3596_1_5885 ec60404_3596_1_6026

@[reducible] noncomputable def ec60404_3596_1_6256 :
    Nat :=
  Nat.add ec60404_3596_1_5584 ec60404_3596_1_6137

@[reducible] noncomputable def ec60404_3596_1_6274 :
    Nat :=
  Nat.add ec60404_3596_1_6040 ec60404_3596_1_6017

@[reducible] noncomputable def ec60404_3596_1_6319 :
    Nat :=
  Nat.add ec60404_3596_1_6087 ec60404_3596_1_6179

@[reducible] noncomputable def ec60404_3596_1_6320 :
    Nat :=
  Nat.add ec60404_3596_1_5915 ec60404_3596_1_6225

@[reducible] noncomputable def ec60404_3596_1_6374 :
    Nat :=
  Nat.add ec60404_3596_1_6214 ec60404_3596_1_6254

@[reducible] noncomputable def ec60404_3596_1_6383 :
    Nat :=
  Nat.add ec60404_3596_1_6212 ec60404_3596_1_6274

@[reducible] noncomputable def ec60404_3596_1_6402 :
    Nat :=
  Nat.add ec60404_3596_1_6256 ec60404_3596_1_6319

@[reducible] noncomputable def ec60404_3596_1_6435 :
    Nat :=
  Nat.add ec60404_3596_1_6320 ec60404_3596_1_6383

@[reducible] noncomputable def ec60404_3596_1_6448 :
    Nat :=
  Nat.add ec60404_3596_1_6374 ec60404_3596_1_6402

@[reducible] noncomputable def ec60404_3596_1_9159 :
    Nat → Nat → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env :=
  fun (z m : Nat) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 241785163922925834954344400) ec60404_3596_1_2311 (ec60404_3596_1_9145 z m)

@[reducible] noncomputable def ec60404_3596_1_9184 :
    Nat → Nat → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env :=
  fun (z m : Nat) ↦ ec60404_3596_1_2875 (ec60404_3596_1_9179 z m)

@[reducible] noncomputable def ec60404_3596_1_9197 :
    Nat → Nat → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env :=
  fun (z m : Nat) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 20309953769525770136164783600) ec60404_3596_1_2554 (ec60404_3596_1_9178 z m)

@[reducible] noncomputable def ec60404_3596_1_9229 :
    Real → Nat → Nat → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 526158104339377675214286983432180447505677883701902448167647990272) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 526158104339377675214286983432180447505677883701902448167647990272) ec60404_3596_1_2523) :=
  fun (c : Real) (z m : Nat) ↦ @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 526158104339377675214286983432180447505677883701902448167647990272) ec60404_3596_1_2523 (ec60404_3596_1_7937 c z) (ec60404_3596_1_9181 z m)

@[reducible] noncomputable def ec60404_3596_1_9230 :
    Nat → Nat → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 15863723372244549113751058282884391592731901416072806400) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 15863723372244549113751058282884391592731901416072806400) ec60404_3596_1_2906) :=
  fun (z m : Nat) ↦ @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 15863723372244549113751058282884391592731901416072806400) ec60404_3596_1_2906 (ec60404_3596_1_8164 m) (ec60404_3596_1_9154 z m)

@[reducible] noncomputable def ec60404_3596_1_9232 :
    Real → Nat → Nat → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 526158104339377675214286983432180447505677883701902448167647990208) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 526158104339377675214286983432180447505677883701902448167647990208) ec60404_3596_1_2518) :=
  fun (c : Real) (z m : Nat) ↦ @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 526158104339377675214286983432180447505677883701902448167647990208) ec60404_3596_1_2518 (ec60404_3596_1_7937 c z) (ec60404_3596_1_9180 z m)

@[reducible] noncomputable def ec60404_3596_1_9237 :
    Nat → Nat → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env :=
  fun (z m : Nat) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 241785163922925834954343800) ec60404_3596_1_2408 (ec60404_3596_1_9221 z m)

@[reducible] noncomputable def ec60404_3596_1_9238 :
    Real → Nat → Nat → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 348922348893540414811490497320307916800) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 348922348893540414811490497320307916800) ec60404_3596_1_2941) :=
  fun (c : Real) (z m : Nat) ↦ ec60404_3596_1_6723 z (ec60404_3596_1_9228 c z m)

@[reducible] noncomputable def ec60404_3596_1_9246 :
    Real → Nat → Nat → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 8307674973655722361425165907355238400) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 8307674973655722361425165907355238400) ec60404_3596_1_2975) :=
  fun (c : Real) (z m : Nat) ↦ ec60404_3596_1_3014 (ec60404_3596_1_8305 z m) (ec60404_3596_1_9172 c z m)

@[reducible] noncomputable def ec60404_3596_1_9250 :
    Real → Nat → Nat → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 101527848947409576234552016730929308695058229989270880256) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 101527848947409576234552016730929308695058229989270880256) ec60404_3596_1_2688) :=
  fun (a0 : Real) (z m : Nat) ↦ @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 101527848947409576234552016730929308695058229989270880256) ec60404_3596_1_2688 (ec60404_3596_1_8029 m) (ec60404_3596_1_9185 a0 z m)

@[reducible] noncomputable def ec60404_3596_1_9252 :
    Real → Nat → Nat → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 8307674973655722361425165907355238400) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 8307674973655722361425165907355238400) ec60404_3596_1_3007) :=
  fun (c : Real) (z m : Nat) ↦ ec60404_3596_1_6707 z (ec60404_3596_1_9246 c z m)

@[reducible] noncomputable def ec60404_3596_1_9254 :
    Real → Nat → Nat → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env :=
  fun (c : Real) (z m : Nat) ↦ ec60404_3596_1_3171 (ec60404_3596_1_9252 c z m)

@[reducible] noncomputable def ec60404_3596_1_9257 :
    Nat → Nat → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 51982248746170950078333138328376454551586600804534153380640) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 51982248746170950078333138328376454551586600804534153380640) ec60404_3596_1_2612) :=
  fun (z m : Nat) ↦ @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 51982248746170950078333138328376454551586600804534153380640) ec60404_3596_1_2612 (ec60404_3596_1_8868 z m) (ec60404_3596_1_9059 z m)

@[reducible] noncomputable def ec60404_3596_1_9260 :
    Nat → Nat → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 15863723372244549113751058282884391592731901416072806400) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 15863723372244549113751058282884391592731901416072806400) ec60404_3596_1_2957) :=
  fun (z m : Nat) ↦ @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 15863723372244549113751058282884391592731901416072806400) ec60404_3596_1_2957 (ec60404_3596_1_6719 z) (ec60404_3596_1_9230 z m)

@[reducible] noncomputable def ec60404_3596_1_9267 :
    (Nat → Real) → Nat → Nat → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 6251153939456554322558978039927922381177049864144734931246546387376537600) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 6251153939456554322558978039927922381177049864144734931246546387376537600) ec60404_3596_1_3179) :=
  fun (V : Nat → Real) (z m : Nat) ↦ ec60404_3596_1_3245 (ec60404_3596_1_8152 z m) (ec60404_3596_1_9219 V z m)

@[reducible] noncomputable def ec60404_3596_1_9273 :
    Real → Nat → Nat → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 526158104339377675214286983432180447505677883701902448167647990208) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 526158104339377675214286983432180447505677883701902448167647990208) ec60404_3596_1_2647) :=
  fun (c : Real) (z m : Nat) ↦ @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 526158104339377675214286983432180447505677883701902448167647990208) ec60404_3596_1_2647 (ec60404_3596_1_7963 m) (ec60404_3596_1_9232 c z m)

@[reducible] noncomputable def ec60404_3596_1_9274 :
    Real → Nat → Nat → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 526158104339377675214286983432180447505677883701902448167647990272) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 526158104339377675214286983432180447505677883701902448167647990272) ec60404_3596_1_2631) :=
  fun (c : Real) (z m : Nat) ↦ @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 526158104339377675214286983432180447505677883701902448167647990272) ec60404_3596_1_2631 (ec60404_3596_1_7963 m) (ec60404_3596_1_9229 c z m)

@[reducible] noncomputable def ec60404_3596_1_9275 :
    Nat → Nat → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 26175143564203511849746605878487393353960858354183054480) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 26175143564203511849746605878487393353960858354183054480) ec60404_3596_1_3161) :=
  fun (z m : Nat) ↦ @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 26175143564203511849746605878487393353960858354183054480) ec60404_3596_1_3161 (ec60404_3596_1_8148 z m) (ec60404_3596_1_9220 z m)

@[reducible] noncomputable def ec60404_3596_1_9277 :
    Real → Nat → Nat → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 101527848947409576234552016730929308695058229989270880256) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 101527848947409576234552016730929308695058229989270880256) ec60404_3596_1_2790) :=
  fun (a0 : Real) (z m : Nat) ↦ @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 101527848947409576234552016730929308695058229989270880256) ec60404_3596_1_2790 (ec60404_3596_1_6719 z) (ec60404_3596_1_9250 a0 z m)

@[reducible] noncomputable def ec60404_3596_1_9279 :
    (Nat → Real) → Nat → Nat → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 6251153939456554322558978039927922381177049864144734931246546387376537600) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 6251153939456554322558978039927922381177049864144734931246546387376537600) ec60404_3596_1_3222) :=
  fun (V : Nat → Real) (z m : Nat) ↦ ec60404_3596_1_6718 z (ec60404_3596_1_9267 V z m)

@[reducible] noncomputable def ec60404_3596_1_9282 :
    Nat → Nat → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 77974166302399272236594884293198049403744178734314401294240) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 77974166302399272236594884293198049403744178734314401294240) ec60404_3596_1_2613) :=
  fun (z m : Nat) ↦ @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 77974166302399272236594884293198049403744178734314401294240) ec60404_3596_1_2613 (ec60404_3596_1_8416 z m) (ec60404_3596_1_9176 z m)

@[reducible] noncomputable def ec60404_3596_1_9285 :
    Real → Nat → Nat → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 316311906097726581956107476861505894380534252221491209838800) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 316311906097726581956107476861505894380534252221491209838800) ec60404_3596_1_2857) :=
  fun (c : Real) (z m : Nat) ↦ @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 316311906097726581956107476861505894380534252221491209838800) ec60404_3596_1_2857 (ec60404_3596_1_8362 z m) (ec60404_3596_1_9194 c z m)

@[reducible] noncomputable def ec60404_3596_1_9286 :
    (Nat → Real) → Nat → Nat → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 6251153939456554322558978039927922381177049864144734931246546387376537600) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 6251153939456554322558978039927922381177049864144734931246546387376537600) ec60404_3596_1_3279) :=
  fun (V : Nat → Real) (z m : Nat) ↦ ec60404_3596_1_6715 z (ec60404_3596_1_9279 V z m)

@[reducible] noncomputable def ec60404_3596_1_9287 :
    Nat → Nat → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 15863723372244549113751058282884391592731901416072806400) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 15863723372244549113751058282884391592731901416072806400) ec60404_3596_1_3041) :=
  fun (z m : Nat) ↦ @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 15863723372244549113751058282884391592731901416072806400) ec60404_3596_1_3041 (ec60404_3596_1_6621 z) (ec60404_3596_1_9260 z m)

@[reducible] noncomputable def ec60404_3596_1_9288 :
    Real → Nat → Nat → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 348922348893540414811490497320307916800) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 348922348893540414811490497320307916800) ec60404_3596_1_3049) :=
  fun (c : Real) (z m : Nat) ↦ ec60404_3596_1_3102 (ec60404_3596_1_8333 z m) (ec60404_3596_1_9238 c z m)

@[reducible] noncomputable def ec60404_3596_1_9289 :
    Nat → Nat → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 51982248746170950078333138328376454551586600804534153380640) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 51982248746170950078333138328376454551586600804534153380640) ec60404_3596_1_2734) :=
  fun (z m : Nat) ↦ @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 51982248746170950078333138328376454551586600804534153380640) ec60404_3596_1_2734 (ec60404_3596_1_8027 m) (ec60404_3596_1_9257 z m)

@[reducible] noncomputable def ec60404_3596_1_9290 :
    Real → Nat → Nat → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 101527848947409576234552016730929308695058229989270880256) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 101527848947409576234552016730929308695058229989270880256) ec60404_3596_1_2898) :=
  fun (a0 : Real) (z m : Nat) ↦ @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 101527848947409576234552016730929308695058229989270880256) ec60404_3596_1_2898 (ec60404_3596_1_6621 z) (ec60404_3596_1_9277 a0 z m)

@[reducible] noncomputable def ec60404_3596_1_9291 :
    (Nat → Real) → Nat → Nat → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 6251153939456554322558978039927922381177049864144734931246546387376537600) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 6251153939456554322558978039927922381177049864144734931246546387376537600) ec60404_3596_1_3351) :=
  fun (V : Nat → Real) (z m : Nat) ↦ ec60404_3596_1_6803 V z (ec60404_3596_1_9286 V z m)

@[reducible] noncomputable def ec60404_3596_1_9292 :
    Nat → Nat → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 26175143564203511849746605878487393353960858354183054480) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 26175143564203511849746605878487393353960858354183054480) ec60404_3596_1_3250) :=
  fun (z m : Nat) ↦ @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 26175143564203511849746605878487393353960858354183054480) ec60404_3596_1_3250 (ec60404_3596_1_6632 z) (ec60404_3596_1_9275 z m)

@[reducible] noncomputable def ec60404_3596_1_9294 :
    Real → Nat → Nat → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 526158104339377675214286983432180447505677883701902448167647990272) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 526158104339377675214286983432180447505677883701902448167647990272) ec60404_3596_1_2731) :=
  fun (c : Real) (z m : Nat) ↦ @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 526158104339377675214286983432180447505677883701902448167647990272) ec60404_3596_1_2731 (ec60404_3596_1_7988 m) (ec60404_3596_1_9274 c z m)

@[reducible] noncomputable def ec60404_3596_1_9295 :
    Real → Nat → Nat → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 348922348893540414811490497320307916800) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 348922348893540414811490497320307916800) ec60404_3596_1_3111) :=
  fun (c : Real) (z m : Nat) ↦ ec60404_3596_1_6760 z (ec60404_3596_1_9288 c z m)

@[reducible] noncomputable def ec60404_3596_1_9296 :
    Real → Nat → Nat → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 526158104339377675214286983432180447505677883701902448167647990208) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 526158104339377675214286983432180447505677883701902448167647990208) ec60404_3596_1_2730) :=
  fun (c : Real) (z m : Nat) ↦ @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 526158104339377675214286983432180447505677883701902448167647990208) ec60404_3596_1_2730 (ec60404_3596_1_7988 m) (ec60404_3596_1_9273 c z m)

@[reducible] noncomputable def ec60404_3596_1_9299 :
    Real → Nat → Nat → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env :=
  fun (c : Real) (z m : Nat) ↦ ec60404_3596_1_3254 (ec60404_3596_1_9295 c z m)

@[reducible] noncomputable def ec60404_3596_1_9316 :
    Real → Nat → Nat → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 101527848947409576234552016730929308695058229989270880256) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 101527848947409576234552016730929308695058229989270880256) ec60404_3596_1_2962) :=
  fun (a0 : Real) (z m : Nat) ↦ @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 101527848947409576234552016730929308695058229989270880256) ec60404_3596_1_2962 (ec60404_3596_1_6683 z) (ec60404_3596_1_9290 a0 z m)

@[reducible] noncomputable def ec60404_3596_1_9325 :
    Nat → Nat → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 77974166302399272236594884293198049403744178734314401294240) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 77974166302399272236594884293198049403744178734314401294240) ec60404_3596_1_2685) :=
  fun (z m : Nat) ↦ @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 77974166302399272236594884293198049403744178734314401294240) ec60404_3596_1_2685 (ec60404_3596_1_8264 z m) (ec60404_3596_1_9282 z m)

@[reducible] noncomputable def ec60404_3596_1_9328 :
    Real → Nat → Nat → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 316311906097726581956107476861505894380534252221491209838800) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 316311906097726581956107476861505894380534252221491209838800) ec60404_3596_1_2945) :=
  fun (c : Real) (z m : Nat) ↦ @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 316311906097726581956107476861505894380534252221491209838800) ec60404_3596_1_2945 (ec60404_3596_1_8228 z m) (ec60404_3596_1_9285 c z m)

@[reducible] noncomputable def ec60404_3596_1_9329 :
    Real → Nat → Nat → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 526158104339377675214286983432180447505677883701902448167647990208) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 526158104339377675214286983432180447505677883701902448167647990208) ec60404_3596_1_2801) :=
  fun (c : Real) (z m : Nat) ↦ @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 526158104339377675214286983432180447505677883701902448167647990208) ec60404_3596_1_2801 (ec60404_3596_1_7996 m) (ec60404_3596_1_9296 c z m)

@[reducible] noncomputable def ec60404_3596_1_9330 :
    Real → Nat → Nat → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 526158104339377675214286983432180447505677883701902448167647990272) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 526158104339377675214286983432180447505677883701902448167647990272) ec60404_3596_1_2776) :=
  fun (c : Real) (z m : Nat) ↦ @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 526158104339377675214286983432180447505677883701902448167647990272) ec60404_3596_1_2776 (ec60404_3596_1_7996 m) (ec60404_3596_1_9294 c z m)

@[reducible] noncomputable def ec60404_3596_1_9334 :
    Nat → Nat → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 15863723372244549113751058282884391592731901416072806400) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 15863723372244549113751058282884391592731901416072806400) ec60404_3596_1_3120) :=
  fun (z m : Nat) ↦ @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 15863723372244549113751058282884391592731901416072806400) ec60404_3596_1_3120 (ec60404_3596_1_8342 z m) (ec60404_3596_1_9287 z m)

@[reducible] noncomputable def ec60404_3596_1_9335 :
    Nat → Nat → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 26175143564203511849746605878487393353960858354183054480) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 26175143564203511849746605878487393353960858354183054480) ec60404_3596_1_3298) :=
  fun (z m : Nat) ↦ @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 26175143564203511849746605878487393353960858354183054480) ec60404_3596_1_3298 (ec60404_3596_1_8147 z m) (ec60404_3596_1_9292 z m)

@[reducible] noncomputable def ec60404_3596_1_9339 :
    Real → Nat → Nat → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 101527848947409576234552016730929308695058229989270880256) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 101527848947409576234552016730929308695058229989270880256) ec60404_3596_1_3022) :=
  fun (a0 : Real) (z m : Nat) ↦ @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 101527848947409576234552016730929308695058229989270880256) ec60404_3596_1_3022 (ec60404_3596_1_7972 m) (ec60404_3596_1_9316 a0 z m)

@[reducible] noncomputable def ec60404_3596_1_9350 :
    Nat → Nat → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 26175143564203511849746605878487393353960858354183054480) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 26175143564203511849746605878487393353960858354183054480) ec60404_3596_1_3356) :=
  fun (z m : Nat) ↦ @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 26175143564203511849746605878487393353960858354183054480) ec60404_3596_1_3356 (ec60404_3596_1_6578 z) (ec60404_3596_1_9335 z m)

@[reducible] noncomputable def ec60404_3596_1_9351 :
    (Nat → Real) → Nat → Nat → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 6251153939456554322558978039927922381177049864144734931246546387376537600) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 6251153939456554322558978039927922381177049864144734931246546387376537600) ec60404_3596_1_3388) :=
  fun (V : Nat → Real) (z m : Nat) ↦ ec60404_3596_1_3441 (ec60404_3596_1_8499 V z m) (ec60404_3596_1_9291 V z m)

@[reducible] noncomputable def ec60404_3596_1_9355 :
    Real → Nat → Nat → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 526158104339377675214286983432180447505677883701902448167647990272) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 526158104339377675214286983432180447505677883701902448167647990272) ec60404_3596_1_2853) :=
  fun (c : Real) (z m : Nat) ↦ @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 526158104339377675214286983432180447505677883701902448167647990272) ec60404_3596_1_2853 (ec60404_3596_1_8078 m) (ec60404_3596_1_9330 c z m)

@[reducible] noncomputable def ec60404_3596_1_9356 :
    Real → Nat → Nat → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 526158104339377675214286983432180447505677883701902448167647990208) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 526158104339377675214286983432180447505677883701902448167647990208) ec60404_3596_1_2892) :=
  fun (c : Real) (z m : Nat) ↦ @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 526158104339377675214286983432180447505677883701902448167647990208) ec60404_3596_1_2892 (ec60404_3596_1_8078 m) (ec60404_3596_1_9329 c z m)

@[reducible] noncomputable def ec60404_3596_1_9357 :
    Real → Nat → Nat → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 101527848947409576234552016730929308695058229989270880256) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 101527848947409576234552016730929308695058229989270880256) ec60404_3596_1_3117) :=
  fun (a0 : Real) (z m : Nat) ↦ @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 101527848947409576234552016730929308695058229989270880256) ec60404_3596_1_3117 (ec60404_3596_1_6632 z) (ec60404_3596_1_9339 a0 z m)

@[reducible] noncomputable def ec60404_3596_1_9360 :
    Nat → Nat → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env :=
  fun (z m : Nat) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 26175143564203511849746605878487393353960858354183054480) ec60404_3596_1_3397 (ec60404_3596_1_9350 z m)

@[reducible] noncomputable def ec60404_3596_1_9361 :
    (Nat → Real) → Nat → Nat → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 6251153939456554322558978039927922381177049864144734931246546387376537600) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 6251153939456554322558978039927922381177049864144734931246546387376537600) ec60404_3596_1_3443) :=
  fun (V : Nat → Real) (z m : Nat) ↦ ec60404_3596_1_6740 z (ec60404_3596_1_9351 V z m)

@[reducible] noncomputable def ec60404_3596_1_9377 :
    Nat → Nat → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 15863723372244549113751058282884391592731901416072806400) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 15863723372244549113751058282884391592731901416072806400) ec60404_3596_1_3152) :=
  fun (z m : Nat) ↦ @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 15863723372244549113751058282884391592731901416072806400) ec60404_3596_1_3152 (ec60404_3596_1_8148 z m) (ec60404_3596_1_9334 z m)

@[reducible] noncomputable def ec60404_3596_1_9379 :
    Nat → Nat → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 77974166302399272236594884293198049403744178734314401294240) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 77974166302399272236594884293198049403744178734314401294240) ec60404_3596_1_2785) :=
  fun (z m : Nat) ↦ @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 77974166302399272236594884293198049403744178734314401294240) ec60404_3596_1_2785 (ec60404_3596_1_8362 z m) (ec60404_3596_1_9325 z m)

@[reducible] noncomputable def ec60404_3596_1_9380 :
    Real → Nat → Nat → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 316311906097726581956107476861505894380534252221491209838800) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 316311906097726581956107476861505894380534252221491209838800) ec60404_3596_1_3012) :=
  fun (c : Real) (z m : Nat) ↦ @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 316311906097726581956107476861505894380534252221491209838800) ec60404_3596_1_3012 (ec60404_3596_1_8378 c z m) (ec60404_3596_1_9328 c z m)

@[reducible] noncomputable def ec60404_3596_1_9381 :
    Real → Nat → Nat → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 101527848947409576234552016730929308695058229989270880256) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 101527848947409576234552016730929308695058229989270880256) ec60404_3596_1_3190) :=
  fun (a0 : Real) (z m : Nat) ↦ @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 101527848947409576234552016730929308695058229989270880256) ec60404_3596_1_3190 (ec60404_3596_1_6578 z) (ec60404_3596_1_9357 a0 z m)

@[reducible] noncomputable def ec60404_3596_1_9383 :
    Nat → Nat → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 15863723372244549113751058282884391592731901416072806400) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 15863723372244549113751058282884391592731901416072806400) ec60404_3596_1_3218) :=
  fun (z m : Nat) ↦ @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 15863723372244549113751058282884391592731901416072806400) ec60404_3596_1_3218 (ec60404_3596_1_6937 z) (ec60404_3596_1_9377 z m)

@[reducible] noncomputable def ec60404_3596_1_9384 :
    Real → Nat → Nat → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 101527848947409576234552016730929308695058229989270880256) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 101527848947409576234552016730929308695058229989270880256) ec60404_3596_1_3244) :=
  fun (a0 : Real) (z m : Nat) ↦ @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 101527848947409576234552016730929308695058229989270880256) ec60404_3596_1_3244 (ec60404_3596_1_6576 z) (ec60404_3596_1_9381 a0 z m)

@[reducible] noncomputable def ec60404_3596_1_9385 :
    Real → Nat → Nat → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 526158104339377675214286983432180447505677883701902448167647990208) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 526158104339377675214286983432180447505677883701902448167647990208) ec60404_3596_1_2923) :=
  fun (c : Real) (z m : Nat) ↦ @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 526158104339377675214286983432180447505677883701902448167647990208) ec60404_3596_1_2923 (ec60404_3596_1_8177 m) (ec60404_3596_1_9356 c z m)

@[reducible] noncomputable def ec60404_3596_1_9386 :
    Real → Nat → Nat → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 526158104339377675214286983432180447505677883701902448167647990272) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 526158104339377675214286983432180447505677883701902448167647990272) ec60404_3596_1_2935) :=
  fun (c : Real) (z m : Nat) ↦ @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 526158104339377675214286983432180447505677883701902448167647990272) ec60404_3596_1_2935 (ec60404_3596_1_8177 m) (ec60404_3596_1_9355 c z m)

@[reducible] noncomputable def ec60404_3596_1_9387 :
    Nat → Nat → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 15863723372244549113751058282884391592731901416072806400) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 15863723372244549113751058282884391592731901416072806400) ec60404_3596_1_3306) :=
  fun (z m : Nat) ↦ @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 15863723372244549113751058282884391592731901416072806400) ec60404_3596_1_3306 (ec60404_3596_1_6632 z) (ec60404_3596_1_9383 z m)

@[reducible] noncomputable def ec60404_3596_1_9389 :
    (Nat → Real) → Nat → Nat → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 6251153939456554322558978039927922381177049864144734931246546387376537600) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 6251153939456554322558978039927922381177049864144734931246546387376537600) ec60404_3596_1_3506) :=
  fun (V : Nat → Real) (z m : Nat) ↦ ec60404_3596_1_3564 (ec60404_3596_1_8358 z m) (ec60404_3596_1_9361 V z m)

@[reducible] noncomputable def ec60404_3596_1_9390 :
    Nat → Nat → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 77974166302399272236594884293198049403744178734314401294240) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 77974166302399272236594884293198049403744178734314401294240) ec60404_3596_1_2864) :=
  fun (z m : Nat) ↦ @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 77974166302399272236594884293198049403744178734314401294240) ec60404_3596_1_2864 (ec60404_3596_1_8090 z m) (ec60404_3596_1_9379 z m)

@[reducible] noncomputable def ec60404_3596_1_9392 :
    Nat → Nat → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 51982248746170950078333138328376454551586600804534153380640) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 51982248746170950078333138328376454551586600804534153380640) ec60404_3596_1_2819) :=
  fun (z m : Nat) ↦ @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 51982248746170950078333138328376454551586600804534153380640) ec60404_3596_1_2819 (ec60404_3596_1_8796 z m) (ec60404_3596_1_9289 z m)

@[reducible] noncomputable def ec60404_3596_1_9395 :
    Real → Nat → Nat → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 101527848947409576234552016730929308695058229989270880256) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 101527848947409576234552016730929308695058229989270880256) ec60404_3596_1_3268) :=
  fun (a0 : Real) (z m : Nat) ↦ @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 101527848947409576234552016730929308695058229989270880256) ec60404_3596_1_3268 (ec60404_3596_1_6664 z) (ec60404_3596_1_9384 a0 z m)

@[reducible] noncomputable def ec60404_3596_1_9396 :
    Real → Nat → Nat → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 316311906097726581956107476861505894380534252221491209838800) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 316311906097726581956107476861505894380534252221491209838800) ec60404_3596_1_3094) :=
  fun (c : Real) (z m : Nat) ↦ @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 316311906097726581956107476861505894380534252221491209838800) ec60404_3596_1_3094 (ec60404_3596_1_8220 z m) (ec60404_3596_1_9380 c z m)

@[reducible] noncomputable def ec60404_3596_1_9397 :
    Real → Nat → Nat → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 526158104339377675214286983432180447505677883701902448167647990208) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 526158104339377675214286983432180447505677883701902448167647990208) ec60404_3596_1_3059) :=
  fun (c : Real) (z m : Nat) ↦ @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 526158104339377675214286983432180447505677883701902448167647990208) ec60404_3596_1_3059 (ec60404_3596_1_6568 z) (ec60404_3596_1_9385 c z m)

@[reducible] noncomputable def ec60404_3596_1_9398 :
    (Nat → Real) → Nat → Nat → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 6251153939456554322558978039927922381177049864144734931246546387376537600) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 6251153939456554322558978039927922381177049864144734931246546387376537600) ec60404_3596_1_3576) :=
  fun (V : Nat → Real) (z m : Nat) ↦ ec60404_3596_1_6902 V z (ec60404_3596_1_9389 V z m)

@[reducible] noncomputable def ec60404_3596_1_9399 :
    Real → Nat → Nat → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 526158104339377675214286983432180447505677883701902448167647990272) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 526158104339377675214286983432180447505677883701902448167647990272) ec60404_3596_1_3034) :=
  fun (c : Real) (z m : Nat) ↦ @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 526158104339377675214286983432180447505677883701902448167647990272) ec60404_3596_1_3034 (ec60404_3596_1_6568 z) (ec60404_3596_1_9386 c z m)

@[reducible] noncomputable def ec60404_3596_1_9403 :
    Nat → Nat → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 15863723372244549113751058282884391592731901416072806400) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 15863723372244549113751058282884391592731901416072806400) ec60404_3596_1_3361) :=
  fun (z m : Nat) ↦ @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 15863723372244549113751058282884391592731901416072806400) ec60404_3596_1_3361 (ec60404_3596_1_8147 z m) (ec60404_3596_1_9387 z m)

@[reducible] noncomputable def ec60404_3596_1_9404 :
    (Nat → Real) → Nat → Nat → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 6251153939456554322558978039927922381177049864144734931246546387376537600) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 6251153939456554322558978039927922381177049864144734931246546387376537600) ec60404_3596_1_3618) :=
  fun (V : Nat → Real) (z m : Nat) ↦ ec60404_3596_1_3686 (ec60404_3596_1_8128 m) (ec60404_3596_1_9398 V z m)

@[reducible] noncomputable def ec60404_3596_1_9406 :
    Real → Nat → Nat → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 316311906097726581956107476861505894380534252221491209838800) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 316311906097726581956107476861505894380534252221491209838800) ec60404_3596_1_3168) :=
  fun (c : Real) (z m : Nat) ↦ @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 316311906097726581956107476861505894380534252221491209838800) ec60404_3596_1_3168 (ec60404_3596_1_8110 z m) (ec60404_3596_1_9396 c z m)

@[reducible] noncomputable def ec60404_3596_1_9407 :
    Real → Nat → Nat → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 101527848947409576234552016730929308695058229989270880256) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 101527848947409576234552016730929308695058229989270880256) ec60404_3596_1_3336) :=
  fun (a0 : Real) (z m : Nat) ↦ @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 101527848947409576234552016730929308695058229989270880256) ec60404_3596_1_3336 (ec60404_3596_1_8194 z m) (ec60404_3596_1_9395 a0 z m)

@[reducible] noncomputable def ec60404_3596_1_9408 :
    Nat → Nat → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 51982248746170950078333138328376454551586600804534153380640) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 51982248746170950078333138328376454551586600804534153380640) ec60404_3596_1_2851) :=
  fun (z m : Nat) ↦ @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 51982248746170950078333138328376454551586600804534153380640) ec60404_3596_1_2851 (ec60404_3596_1_8302 z m) (ec60404_3596_1_9392 z m)

@[reducible] noncomputable def ec60404_3596_1_9409 :
    Nat → Nat → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 15863723372244549113751058282884391592731901416072806400) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 15863723372244549113751058282884391592731901416072806400) ec60404_3596_1_3409) :=
  fun (z m : Nat) ↦ @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 15863723372244549113751058282884391592731901416072806400) ec60404_3596_1_3409 (ec60404_3596_1_6578 z) (ec60404_3596_1_9403 z m)

@[reducible] noncomputable def ec60404_3596_1_9411 :
    Real → Nat → Nat → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 526158104339377675214286983432180447505677883701902448167647990208) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 526158104339377675214286983432180447505677883701902448167647990208) ec60404_3596_1_3095) :=
  fun (c : Real) (z m : Nat) ↦ @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 526158104339377675214286983432180447505677883701902448167647990208) ec60404_3596_1_3095 (ec60404_3596_1_8302 z m) (ec60404_3596_1_9397 c z m)

@[reducible] noncomputable def ec60404_3596_1_9412 :
    Real → Nat → Nat → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 526158104339377675214286983432180447505677883701902448167647990272) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 526158104339377675214286983432180447505677883701902448167647990272) ec60404_3596_1_3106) :=
  fun (c : Real) (z m : Nat) ↦ @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 526158104339377675214286983432180447505677883701902448167647990272) ec60404_3596_1_3106 (ec60404_3596_1_8302 z m) (ec60404_3596_1_9399 c z m)

@[reducible] noncomputable def ec60404_3596_1_9413 :
    Real → Nat → Nat → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 101527848947409576234552016730929308695058229989270880256) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 101527848947409576234552016730929308695058229989270880256) ec60404_3596_1_3383) :=
  fun (a0 : Real) (z m : Nat) ↦ @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 101527848947409576234552016730929308695058229989270880256) ec60404_3596_1_3383 ec60404_3596_1_204 (ec60404_3596_1_9407 a0 z m)

@[reducible] noncomputable def ec60404_3596_1_9418 :
    Nat → Nat → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env :=
  fun (z m : Nat) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 15863723372244549113751058282884391592731901416072806400) ec60404_3596_1_3452 (ec60404_3596_1_9409 z m)

@[reducible] noncomputable def ec60404_3596_1_9430 :
    Real → Nat → Nat → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 101527848947409576234552016730929308695058229989270880256) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 101527848947409576234552016730929308695058229989270880256) ec60404_3596_1_3463) :=
  fun (a0 : Real) (z m : Nat) ↦ @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 101527848947409576234552016730929308695058229989270880256) ec60404_3596_1_3463 ec60404_3596_1_209 (ec60404_3596_1_9413 a0 z m)

@[reducible] noncomputable def ec60404_3596_1_9433 :
    (Nat → Real) → Nat → Nat → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 6251153939456554322558978039927922381177049864144734931246546387376537600) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 6251153939456554322558978039927922381177049864144734931246546387376537600) ec60404_3596_1_3673) :=
  fun (V : Nat → Real) (z m : Nat) ↦ ec60404_3596_1_3720 (ec60404_3596_1_8371 z m) (ec60404_3596_1_9404 V z m)

@[reducible] noncomputable def ec60404_3596_1_9437 :
    Real → Nat → Nat → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env :=
  fun (a0 : Real) (z m : Nat) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 101527848947409576234552016730929308695058229989270880256) ec60404_3596_1_3501 (ec60404_3596_1_9430 a0 z m)

@[reducible] noncomputable def ec60404_3596_1_9439 :
    Real → Nat → Nat → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 316311906097726581956107476861505894380534252221491209838800) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 316311906097726581956107476861505894380534252221491209838800) ec60404_3596_1_3258) :=
  fun (c : Real) (z m : Nat) ↦ @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 316311906097726581956107476861505894380534252221491209838800) ec60404_3596_1_3258 (ec60404_3596_1_8164 m) (ec60404_3596_1_9406 c z m)

@[reducible] noncomputable def ec60404_3596_1_9448 :
    Real → Nat → Nat → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 526158104339377675214286983432180447505677883701902448167647990272) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 526158104339377675214286983432180447505677883701902448167647990272) ec60404_3596_1_3169) :=
  fun (c : Real) (z m : Nat) ↦ @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 526158104339377675214286983432180447505677883701902448167647990272) ec60404_3596_1_3169 (ec60404_3596_1_8152 z m) (ec60404_3596_1_9412 c z m)

@[reducible] noncomputable def ec60404_3596_1_9449 :
    Real → Nat → Nat → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 526158104339377675214286983432180447505677883701902448167647990208) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 526158104339377675214286983432180447505677883701902448167647990208) ec60404_3596_1_3184) :=
  fun (c : Real) (z m : Nat) ↦ @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 526158104339377675214286983432180447505677883701902448167647990208) ec60404_3596_1_3184 (ec60404_3596_1_8152 z m) (ec60404_3596_1_9411 c z m)

@[reducible] noncomputable def ec60404_3596_1_9453 :
    Real → Nat → Nat → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 316311906097726581956107476861505894380534252221491209838800) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 316311906097726581956107476861505894380534252221491209838800) ec60404_3596_1_3291) :=
  fun (c : Real) (z m : Nat) ↦ @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 316311906097726581956107476861505894380534252221491209838800) ec60404_3596_1_3291 (ec60404_3596_1_6571 z) (ec60404_3596_1_9439 c z m)

@[reducible] noncomputable def ec60404_3596_1_9455 :
    (Nat → Real) → Nat → Nat → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 6251153939456554322558978039927922381177049864144734931246546387376537600) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 6251153939456554322558978039927922381177049864144734931246546387376537600) ec60404_3596_1_3702) :=
  fun (V : Nat → Real) (z m : Nat) ↦ ec60404_3596_1_3756 (ec60404_3596_1_8141 m) (ec60404_3596_1_9433 V z m)

@[reducible] noncomputable def ec60404_3596_1_9456 :
    (Nat → Real) → Nat → Nat → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 6251153939456554322558978039927922381177049864144734931246546387376537600) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 6251153939456554322558978039927922381177049864144734931246546387376537600) ec60404_3596_1_3741) :=
  fun (V : Nat → Real) (z m : Nat) ↦ ec60404_3596_1_5160 (ec60404_3596_1_9455 V z m)

@[reducible] noncomputable def ec60404_3596_1_9457 :
    Real → Nat → Nat → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 316311906097726581956107476861505894380534252221491209838800) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 316311906097726581956107476861505894380534252221491209838800) ec60404_3596_1_3343) :=
  fun (c : Real) (z m : Nat) ↦ @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 316311906097726581956107476861505894380534252221491209838800) ec60404_3596_1_3343 (ec60404_3596_1_6644 z) (ec60404_3596_1_9453 c z m)

@[reducible] noncomputable def ec60404_3596_1_9458 :
    Nat → Nat → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 51982248746170950078333138328376454551586600804534153380640) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 51982248746170950078333138328376454551586600804534153380640) ec60404_3596_1_2964) :=
  fun (z m : Nat) ↦ @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 51982248746170950078333138328376454551586600804534153380640) ec60404_3596_1_2964 (ec60404_3596_1_8586 z m) (ec60404_3596_1_9408 z m)

@[reducible] noncomputable def ec60404_3596_1_9461 :
    Real → Nat → Nat → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 526158104339377675214286983432180447505677883701902448167647990272) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 526158104339377675214286983432180447505677883701902448167647990272) ec60404_3596_1_3246) :=
  fun (c : Real) (z m : Nat) ↦ @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 526158104339377675214286983432180447505677883701902448167647990272) ec60404_3596_1_3246 (ec60404_3596_1_8317 z m) (ec60404_3596_1_9448 c z m)

@[reducible] noncomputable def ec60404_3596_1_9463 :
    Real → Nat → Nat → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 526158104339377675214286983432180447505677883701902448167647990208) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 526158104339377675214286983432180447505677883701902448167647990208) ec60404_3596_1_3247) :=
  fun (c : Real) (z m : Nat) ↦ @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 526158104339377675214286983432180447505677883701902448167647990208) ec60404_3596_1_3247 (ec60404_3596_1_8317 z m) (ec60404_3596_1_9449 c z m)

@[reducible] noncomputable def ec60404_3596_1_9464 :
    (Nat → Real) → Nat → Nat → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 6251153939456554322558978039927922381177049864144734931246546387376537600) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 6251153939456554322558978039927922381177049864144734931246546387376537600) ec60404_3596_1_3788) :=
  fun (V : Nat → Real) (z m : Nat) ↦ ec60404_3596_1_3820 (ec60404_3596_1_8221 m) (ec60404_3596_1_9456 V z m)

@[reducible] noncomputable def ec60404_3596_1_9465 :
    Nat → Nat → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 51982248746170950078333138328376454551586600804534153380640) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 51982248746170950078333138328376454551586600804534153380640) ec60404_3596_1_3057) :=
  fun (z m : Nat) ↦ @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 51982248746170950078333138328376454551586600804534153380640) ec60404_3596_1_3057 (ec60404_3596_1_7963 m) (ec60404_3596_1_9458 z m)

@[reducible] noncomputable def ec60404_3596_1_9466 :
    Real → Nat → Nat → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 316311906097726581956107476861505894380534252221491209838800) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 316311906097726581956107476861505894380534252221491209838800) ec60404_3596_1_3406) :=
  fun (c : Real) (z m : Nat) ↦ @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 316311906097726581956107476861505894380534252221491209838800) ec60404_3596_1_3406 (ec60404_3596_1_8141 m) (ec60404_3596_1_9457 c z m)

@[reducible] noncomputable def ec60404_3596_1_9467 :
    Real → Nat → Nat → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 526158104339377675214286983432180447505677883701902448167647990208) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 526158104339377675214286983432180447505677883701902448167647990208) ec60404_3596_1_3267) :=
  fun (c : Real) (z m : Nat) ↦ @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 526158104339377675214286983432180447505677883701902448167647990208) ec60404_3596_1_3267 (ec60404_3596_1_6934 z) (ec60404_3596_1_9463 c z m)

@[reducible] noncomputable def ec60404_3596_1_9468 :
    Real → Nat → Nat → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 526158104339377675214286983432180447505677883701902448167647990272) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 526158104339377675214286983432180447505677883701902448167647990272) ec60404_3596_1_3274) :=
  fun (c : Real) (z m : Nat) ↦ @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 526158104339377675214286983432180447505677883701902448167647990272) ec60404_3596_1_3274 (ec60404_3596_1_6934 z) (ec60404_3596_1_9461 c z m)

@[reducible] noncomputable def ec60404_3596_1_9470 :
    Real → Nat → Nat → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 526158104339377675214286983432180447505677883701902448167647990272) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 526158104339377675214286983432180447505677883701902448167647990272) ec60404_3596_1_3333) :=
  fun (c : Real) (z m : Nat) ↦ @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 526158104339377675214286983432180447505677883701902448167647990272) ec60404_3596_1_3333 (ec60404_3596_1_6593 z) (ec60404_3596_1_9468 c z m)

@[reducible] noncomputable def ec60404_3596_1_9471 :
    Real → Nat → Nat → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 526158104339377675214286983432180447505677883701902448167647990208) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 526158104339377675214286983432180447505677883701902448167647990208) ec60404_3596_1_3359) :=
  fun (c : Real) (z m : Nat) ↦ @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 526158104339377675214286983432180447505677883701902448167647990208) ec60404_3596_1_3359 (ec60404_3596_1_6593 z) (ec60404_3596_1_9467 c z m)

@[reducible] noncomputable def ec60404_3596_1_9472 :
    Nat → Nat → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 51982248746170950078333138328376454551586600804534153380640) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 51982248746170950078333138328376454551586600804534153380640) ec60404_3596_1_3101) :=
  fun (z m : Nat) ↦ @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 51982248746170950078333138328376454551586600804534153380640) ec60404_3596_1_3101 (ec60404_3596_1_7996 m) (ec60404_3596_1_9465 z m)

@[reducible] noncomputable def ec60404_3596_1_9473 :
    (Nat → Real) → Nat → Nat → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 6251153939456554322558978039927922381177049864144734931246546387376537600) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 6251153939456554322558978039927922381177049864144734931246546387376537600) ec60404_3596_1_3837) :=
  fun (V : Nat → Real) (z m : Nat) ↦ ec60404_3596_1_3849 (ec60404_3596_1_8164 m) (ec60404_3596_1_9464 V z m)

@[reducible] noncomputable def ec60404_3596_1_9474 :
    (Nat → Real) → Nat → Nat → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 6251153939456554322558978039927922381177049864144734931246546387376537600) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 6251153939456554322558978039927922381177049864144734931246546387376537600) ec60404_3596_1_3854) :=
  fun (V : Nat → Real) (z m : Nat) ↦ ec60404_3596_1_6862 z (ec60404_3596_1_9473 V z m)

@[reducible] noncomputable def ec60404_3596_1_9475 :
    (Nat → Real) → Nat → Nat → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 6251153939456554322558978039927922381177049864144734931246546387376537600) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 6251153939456554322558978039927922381177049864144734931246546387376537600) ec60404_3596_1_3889) :=
  fun (V : Nat → Real) (z m : Nat) ↦ ec60404_3596_1_4002 (ec60404_3596_1_9474 V z m)

@[reducible] noncomputable def ec60404_3596_1_9477 :
    (Nat → Real) → Nat → Nat → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 6251153939456554322558978039927922381177049864144734931246546387376537600) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 6251153939456554322558978039927922381177049864144734931246546387376537600) ec60404_3596_1_3932) :=
  fun (V : Nat → Real) (z m : Nat) ↦ ec60404_3596_1_6840 z (ec60404_3596_1_9475 V z m)

@[reducible] noncomputable def ec60404_3596_1_9478 :
    (Nat → Real) → Nat → Nat → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 6251153939456554322558978039927922381177049864144734931246546387376537600) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 6251153939456554322558978039927922381177049864144734931246546387376537600) ec60404_3596_1_3941) :=
  fun (V : Nat → Real) (z m : Nat) ↦ ec60404_3596_1_4711 (ec60404_3596_1_9477 V z m)

@[reducible] noncomputable def ec60404_3596_1_9480 :
    Real → Nat → Nat → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 316311906097726581956107476861505894380534252221491209838800) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 316311906097726581956107476861505894380534252221491209838800) ec60404_3596_1_3459) :=
  fun (c : Real) (z m : Nat) ↦ @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 316311906097726581956107476861505894380534252221491209838800) ec60404_3596_1_3459 (ec60404_3596_1_8305 z m) (ec60404_3596_1_9466 c z m)

@[reducible] noncomputable def ec60404_3596_1_9481 :
    Real → Nat → Nat → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 526158104339377675214286983432180447505677883701902448167647990208) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 526158104339377675214286983432180447505677883701902448167647990208) ec60404_3596_1_3411) :=
  fun (c : Real) (z m : Nat) ↦ @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 526158104339377675214286983432180447505677883701902448167647990208) ec60404_3596_1_3411 (ec60404_3596_1_8092 m) (ec60404_3596_1_9471 c z m)

@[reducible] noncomputable def ec60404_3596_1_9483 :
    Nat → Nat → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 51982248746170950078333138328376454551586600804534153380640) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 51982248746170950078333138328376454551586600804534153380640) ec60404_3596_1_3166) :=
  fun (z m : Nat) ↦ @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 51982248746170950078333138328376454551586600804534153380640) ec60404_3596_1_3166 (ec60404_3596_1_8152 z m) (ec60404_3596_1_9472 z m)

@[reducible] noncomputable def ec60404_3596_1_9484 :
    (Nat → Real) → Nat → Nat → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 6251153939456554322558978039927922381177049864144734931246546387376537600) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 6251153939456554322558978039927922381177049864144734931246546387376537600) ec60404_3596_1_3985) :=
  fun (V : Nat → Real) (z m : Nat) ↦ ec60404_3596_1_4024 (ec60404_3596_1_7963 m) (ec60404_3596_1_9478 V z m)

@[reducible] noncomputable def ec60404_3596_1_9485 :
    Real → Nat → Nat → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 316311906097726581956107476861505894380534252221491209838800) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 316311906097726581956107476861505894380534252221491209838800) ec60404_3596_1_3520) :=
  fun (c : Real) (z m : Nat) ↦ @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 316311906097726581956107476861505894380534252221491209838800) ec60404_3596_1_3520 ec60404_3596_1_211 (ec60404_3596_1_9480 c z m)

@[reducible] noncomputable def ec60404_3596_1_9487 :
    Real → Nat → Nat → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 526158104339377675214286983432180447505677883701902448167647990208) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 526158104339377675214286983432180447505677883701902448167647990208) ec60404_3596_1_3436) :=
  fun (c : Real) (z m : Nat) ↦ @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 526158104339377675214286983432180447505677883701902448167647990208) ec60404_3596_1_3436 ec60404_3596_1_2382 (ec60404_3596_1_9481 c z m)

@[reducible] noncomputable def ec60404_3596_1_9489 :
    Real → Nat → Nat → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env :=
  fun (c : Real) (z m : Nat) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 316311906097726581956107476861505894380534252221491209838800) ec60404_3596_1_3546 (ec60404_3596_1_9485 c z m)

@[reducible] noncomputable def ec60404_3596_1_9505 :
    (Nat → Real) → Nat → Nat → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 6251153939456554322558978039927922381177049864144734931246546387376537600) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 6251153939456554322558978039927922381177049864144734931246546387376537600) ec60404_3596_1_4014) :=
  fun (V : Nat → Real) (z m : Nat) ↦ ec60404_3596_1_4044 (ec60404_3596_1_7996 m) (ec60404_3596_1_9484 V z m)

@[reducible] noncomputable def ec60404_3596_1_9508 :
    (Nat → Real) → Nat → Nat → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 6251153939456554322558978039927922381177049864144734931246546387376537600) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 6251153939456554322558978039927922381177049864144734931246546387376537600) ec60404_3596_1_4047) :=
  fun (V : Nat → Real) (z m : Nat) ↦ ec60404_3596_1_6747 z (ec60404_3596_1_9505 V z m)

@[reducible] noncomputable def ec60404_3596_1_9509 :
    (Nat → Real) → Nat → Nat → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env :=
  fun (V : Nat → Real) (z m : Nat) ↦ ec60404_3596_1_4124 (ec60404_3596_1_9508 V z m)

@[reducible] noncomputable def ec60404_3596_1_9533 :
    Nat → Nat → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 51982248746170950078333138328376454551586600804534153380640) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 51982248746170950078333138328376454551586600804534153380640) ec60404_3596_1_3234) :=
  fun (z m : Nat) ↦ @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 51982248746170950078333138328376454551586600804534153380640) ec60404_3596_1_3234 (ec60404_3596_1_8407 z m) (ec60404_3596_1_9483 z m)

@[reducible] noncomputable def ec60404_3596_1_9534 :
    Real → Nat → Nat → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 526158104339377675214286983432180447505677883701902448167647990208) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 526158104339377675214286983432180447505677883701902448167647990208) ec60404_3596_1_3486) :=
  fun (c : Real) (z m : Nat) ↦ @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 526158104339377675214286983432180447505677883701902448167647990208) ec60404_3596_1_3486 (ec60404_3596_1_8373 c z m) (ec60404_3596_1_9487 c z m)

@[reducible] noncomputable def ec60404_3596_1_9536 :
    Real → Nat → Nat → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 526158104339377675214286983432180447505677883701902448167647990208) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 526158104339377675214286983432180447505677883701902448167647990208) ec60404_3596_1_3572) :=
  fun (c : Real) (z m : Nat) ↦ @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 526158104339377675214286983432180447505677883701902448167647990208) ec60404_3596_1_3572 (ec60404_3596_1_6686 z) (ec60404_3596_1_9534 c z m)

@[reducible] noncomputable def ec60404_3596_1_9539 :
    Nat → Nat → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 51982248746170950078333138328376454551586600804534153380640) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 51982248746170950078333138328376454551586600804534153380640) ec60404_3596_1_3293) :=
  fun (z m : Nat) ↦ @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 51982248746170950078333138328376454551586600804534153380640) ec60404_3596_1_3293 (ec60404_3596_1_8173 z m) (ec60404_3596_1_9533 z m)

@[reducible] noncomputable def ec60404_3596_1_9542 :
    Real → Nat → Nat → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 526158104339377675214286983432180447505677883701902448167647990208) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 526158104339377675214286983432180447505677883701902448167647990208) ec60404_3596_1_3617) :=
  fun (c : Real) (z m : Nat) ↦ @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 526158104339377675214286983432180447505677883701902448167647990208) ec60404_3596_1_3617 (ec60404_3596_1_8279 z m) (ec60404_3596_1_9536 c z m)

@[reducible] noncomputable def ec60404_3596_1_9543 :
    Nat → Nat → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 51982248746170950078333138328376454551586600804534153380640) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 51982248746170950078333138328376454551586600804534153380640) ec60404_3596_1_3349) :=
  fun (z m : Nat) ↦ @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 51982248746170950078333138328376454551586600804534153380640) ec60404_3596_1_3349 (ec60404_3596_1_8164 m) (ec60404_3596_1_9539 z m)

@[reducible] noncomputable def ec60404_3596_1_9544 :
    Nat → Nat → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 51982248746170950078333138328376454551586600804534153380640) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 51982248746170950078333138328376454551586600804534153380640) ec60404_3596_1_3392) :=
  fun (z m : Nat) ↦ @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 51982248746170950078333138328376454551586600804534153380640) ec60404_3596_1_3392 (ec60404_3596_1_8092 m) (ec60404_3596_1_9543 z m)

@[reducible] noncomputable def ec60404_3596_1_9546 :
    Real → Nat → Nat → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 526158104339377675214286983432180447505677883701902448167647990208) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 526158104339377675214286983432180447505677883701902448167647990208) ec60404_3596_1_3684) :=
  fun (c : Real) (z m : Nat) ↦ @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 526158104339377675214286983432180447505677883701902448167647990208) ec60404_3596_1_3684 (ec60404_3596_1_8362 z m) (ec60404_3596_1_9542 c z m)

@[reducible] noncomputable def ec60404_3596_1_9549 :
    Nat → Nat → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 51982248746170950078333138328376454551586600804534153380640) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 51982248746170950078333138328376454551586600804534153380640) ec60404_3596_1_3449) :=
  fun (z m : Nat) ↦ @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 51982248746170950078333138328376454551586600804534153380640) ec60404_3596_1_3449 ec60404_3596_1_2382 (ec60404_3596_1_9544 z m)

@[reducible] noncomputable def ec60404_3596_1_9552 :
    Real → Nat → Nat → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 526158104339377675214286983432180447505677883701902448167647990208) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 526158104339377675214286983432180447505677883701902448167647990208) ec60404_3596_1_3724) :=
  fun (c : Real) (z m : Nat) ↦ @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 526158104339377675214286983432180447505677883701902448167647990208) ec60404_3596_1_3724 (ec60404_3596_1_8228 z m) (ec60404_3596_1_9546 c z m)

@[reducible] noncomputable def ec60404_3596_1_9554 :
    Nat → Nat → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 51982248746170950078333138328376454551586600804534153380640) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 51982248746170950078333138328376454551586600804534153380640) ec60404_3596_1_3498) :=
  fun (z m : Nat) ↦ @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 51982248746170950078333138328376454551586600804534153380640) ec60404_3596_1_3498 (ec60404_3596_1_8279 z m) (ec60404_3596_1_9549 z m)

@[reducible] noncomputable def ec60404_3596_1_9559 :
    Real → Nat → Nat → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 526158104339377675214286983432180447505677883701902448167647990208) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 526158104339377675214286983432180447505677883701902448167647990208) ec60404_3596_1_3742) :=
  fun (c : Real) (z m : Nat) ↦ @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 526158104339377675214286983432180447505677883701902448167647990208) ec60404_3596_1_3742 (ec60404_3596_1_8378 c z m) (ec60404_3596_1_9552 c z m)

@[reducible] noncomputable def ec60404_3596_1_9561 :
    Nat → Nat → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 51982248746170950078333138328376454551586600804534153380640) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 51982248746170950078333138328376454551586600804534153380640) ec60404_3596_1_3586) :=
  fun (z m : Nat) ↦ @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 51982248746170950078333138328376454551586600804534153380640) ec60404_3596_1_3586 (ec60404_3596_1_8415 z m) (ec60404_3596_1_9554 z m)

@[reducible] noncomputable def ec60404_3596_1_9564 :
    Nat → Nat → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 51982248746170950078333138328376454551586600804534153380640) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 51982248746170950078333138328376454551586600804534153380640) ec60404_3596_1_3612) :=
  fun (z m : Nat) ↦ @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 51982248746170950078333138328376454551586600804534153380640) ec60404_3596_1_3612 (ec60404_3596_1_6719 z) (ec60404_3596_1_9561 z m)

@[reducible] noncomputable def ec60404_3596_1_9565 :
    Real → Nat → Nat → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 526158104339377675214286983432180447505677883701902448167647990208) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 526158104339377675214286983432180447505677883701902448167647990208) ec60404_3596_1_3798) :=
  fun (c : Real) (z m : Nat) ↦ @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 526158104339377675214286983432180447505677883701902448167647990208) ec60404_3596_1_3798 (ec60404_3596_1_8220 z m) (ec60404_3596_1_9559 c z m)

@[reducible] noncomputable def ec60404_3596_1_9570 :
    Real → Nat → Nat → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 526158104339377675214286983432180447505677883701902448167647990208) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 526158104339377675214286983432180447505677883701902448167647990208) ec60404_3596_1_3817) :=
  fun (c : Real) (z m : Nat) ↦ @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 526158104339377675214286983432180447505677883701902448167647990208) ec60404_3596_1_3817 (ec60404_3596_1_8110 z m) (ec60404_3596_1_9565 c z m)

@[reducible] noncomputable def ec60404_3596_1_9571 :
    Nat → Nat → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 51982248746170950078333138328376454551586600804534153380640) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 51982248746170950078333138328376454551586600804534153380640) ec60404_3596_1_3672) :=
  fun (z m : Nat) ↦ @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 51982248746170950078333138328376454551586600804534153380640) ec60404_3596_1_3672 (ec60404_3596_1_8196 z m) (ec60404_3596_1_9564 z m)

@[reducible] noncomputable def ec60404_3596_1_9575 :
    Nat → Nat → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 51982248746170950078333138328376454551586600804534153380640) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 51982248746170950078333138328376454551586600804534153380640) ec60404_3596_1_3727) :=
  fun (z m : Nat) ↦ @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 51982248746170950078333138328376454551586600804534153380640) ec60404_3596_1_3727 (ec60404_3596_1_6621 z) (ec60404_3596_1_9571 z m)

@[reducible] noncomputable def ec60404_3596_1_9577 :
    Nat → Nat → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 51982248746170950078333138328376454551586600804534153380640) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 51982248746170950078333138328376454551586600804534153380640) ec60404_3596_1_3736) :=
  fun (z m : Nat) ↦ @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 51982248746170950078333138328376454551586600804534153380640) ec60404_3596_1_3736 (ec60404_3596_1_6632 z) (ec60404_3596_1_9575 z m)

@[reducible] noncomputable def ec60404_3596_1_9578 :
    Nat → Nat → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 51982248746170950078333138328376454551586600804534153380640) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 51982248746170950078333138328376454551586600804534153380640) ec60404_3596_1_3792) :=
  fun (z m : Nat) ↦ @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 51982248746170950078333138328376454551586600804534153380640) ec60404_3596_1_3792 (ec60404_3596_1_6578 z) (ec60404_3596_1_9577 z m)

@[reducible] noncomputable def ec60404_3596_1_9581 :
    Nat → Nat → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env :=
  fun (z m : Nat) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 51982248746170950078333138328376454551586600804534153380640) ec60404_3596_1_3810 (ec60404_3596_1_9578 z m)

@[reducible] noncomputable def ec60404_3596_1_12050 :
    Nat → Nat → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 16) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 16) ec60404_3596_1_68) :=
  fun (z m : Nat) ↦ ec60404_3596_1_8111 z m

@[reducible] noncomputable def ec60404_3596_1_12055 :
    Nat → Nat → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 241785163922925834954344400) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 241785163922925834954344400) ec60404_3596_1_577) :=
  fun (z m : Nat) ↦ ec60404_3596_1_8661 z m

@[reducible] noncomputable def ec60404_3596_1_12062 :
    Nat → Nat → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env :=
  fun (z m : Nat) ↦ ec60404_3596_1_9237 z m

@[reducible] noncomputable def ec60404_3596_1_12071 :
    Nat → Nat → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 241785163922925834954343800) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 241785163922925834954343800) ec60404_3596_1_2214) :=
  fun (z m : Nat) ↦ ec60404_3596_1_9112 z m

@[reducible] noncomputable def ec60404_3596_1_12077 :
    Nat → Nat → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env :=
  fun (z m : Nat) ↦ ec60404_3596_1_9159 z m

@[reducible] noncomputable def ec60404_3596_1_12083 :
    Nat → Nat → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env :=
  fun (z m : Nat) ↦ ec60404_3596_1_8515 z m

@[reducible] noncomputable def ec60404_3596_1_12092 :
    Nat → Nat → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 241785163922925834954344400) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 241785163922925834954344400) ec60404_3596_1_1509) :=
  fun (z m : Nat) ↦ ec60404_3596_1_8933 z m

@[reducible] noncomputable def ec60404_3596_1_12093 :
    Nat → Nat → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 241785163922925834954343800) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 241785163922925834954343800) ec60404_3596_1_527) :=
  fun (z m : Nat) ↦ ec60404_3596_1_8862 z m

@[reducible] noncomputable def ec60404_3596_1_12097 :
    Nat → Nat → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 241785163922925834954344400) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 241785163922925834954344400) ec60404_3596_1_1651) :=
  fun (z m : Nat) ↦ ec60404_3596_1_9001 z m

@[reducible] noncomputable def ec60404_3596_1_12105 :
    Nat → Nat → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 241785163922925834954343800) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 241785163922925834954343800) ec60404_3596_1_2115) :=
  fun (z m : Nat) ↦ ec60404_3596_1_9080 z m

@[reducible] noncomputable def ec60404_3596_1_12114 :
    Nat → Nat → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 241785163922925834954343800) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 241785163922925834954343800) ec60404_3596_1_1774) :=
  fun (z m : Nat) ↦ ec60404_3596_1_9000 z m

@[reducible] noncomputable def ec60404_3596_1_12115 :
    Nat → Nat → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 241785163922925834954343800) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 241785163922925834954343800) ec60404_3596_1_2292) :=
  fun (z m : Nat) ↦ ec60404_3596_1_9138 z m

@[reducible] noncomputable def ec60404_3596_1_12118 :
    Nat → Nat → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 241785163922925834954343800) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 241785163922925834954343800) ec60404_3596_1_2021) :=
  fun (z m : Nat) ↦ ec60404_3596_1_9035 z m

@[reducible] noncomputable def ec60404_3596_1_12142 :
    Nat → Nat → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 241785163922925834954344400) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 241785163922925834954344400) ec60404_3596_1_2053) :=
  fun (z m : Nat) ↦ ec60404_3596_1_9084 z m

@[reducible] noncomputable def ec60404_3596_1_12143 :
    Nat → Nat → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 241785163922925834954343800) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 241785163922925834954343800) ec60404_3596_1_1044) :=
  fun (z m : Nat) ↦ ec60404_3596_1_8924 z m

@[reducible] noncomputable def ec60404_3596_1_12147 :
    Nat → Nat → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 12) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 12) ec60404_3596_1_61) :=
  fun (z m : Nat) ↦ ec60404_3596_1_8150 z m

@[reducible] noncomputable def ec60404_3596_1_12149 :
    Nat → Nat → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 241785163922925834954344400) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 241785163922925834954344400) ec60404_3596_1_163) :=
  fun (z m : Nat) ↦ ec60404_3596_1_8475 z m

@[reducible] noncomputable def ec60404_3596_1_12155 :
    Nat → Nat → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 241785163922925834954343800) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 241785163922925834954343800) ec60404_3596_1_376) :=
  fun (z m : Nat) ↦ ec60404_3596_1_8601 z m

@[reducible] noncomputable def ec60404_3596_1_12156 :
    Nat → Nat → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env :=
  fun (z m : Nat) ↦ ec60404_3596_1_8510 z m

@[reducible] noncomputable def ec60404_3596_1_12161 :
    Nat → Nat → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 26175143564203511849746605878487393353960858354183054480) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 26175143564203511849746605878487393353960858354183054480) ec60404_3596_1_2927) :=
  fun (z m : Nat) ↦ ec60404_3596_1_9125 z m

@[reducible] noncomputable def ec60404_3596_1_12163 :
    Nat → Nat → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 241785163922925834954344400) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 241785163922925834954344400) ec60404_3596_1_1995) :=
  fun (z m : Nat) ↦ ec60404_3596_1_9029 z m

@[reducible] noncomputable def ec60404_3596_1_12169 :
    Nat → Nat → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 241785163922925834954344400) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 241785163922925834954344400) ec60404_3596_1_845) :=
  fun (z m : Nat) ↦ ec60404_3596_1_8897 z m

@[reducible] noncomputable def ec60404_3596_1_12172 :
    Nat → Nat → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 241785163922925834954343800) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 241785163922925834954343800) ec60404_3596_1_1206) :=
  fun (z m : Nat) ↦ ec60404_3596_1_8939 z m

@[reducible] noncomputable def ec60404_3596_1_12192 :
    Nat → Nat → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 4) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 4) (nat_lit 1)) :=
  fun (z m : Nat) ↦ ec60404_3596_1_8284 z m

@[reducible] noncomputable def ec60404_3596_1_12195 :
    Nat → Nat → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env :=
  fun (z m : Nat) ↦ ec60404_3596_1_8330 z m

@[reducible] noncomputable def ec60404_3596_1_12239 :
    Nat → Nat → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 20309953769525770136164783600) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 20309953769525770136164783600) ec60404_3596_1_2390) :=
  fun (z m : Nat) ↦ ec60404_3596_1_9127 z m

@[reducible] noncomputable def ec60404_3596_1_12245 :
    Nat → Nat → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env :=
  fun (z m : Nat) ↦ ec60404_3596_1_9197 z m

@[reducible] noncomputable def ec60404_3596_1_12265 :
    Nat → Nat → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env :=
  fun (z m : Nat) ↦ ec60404_3596_1_8736 z m

@[reducible] noncomputable def ec60404_3596_1_12275 :
    Nat → Nat → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env :=
  fun (z m : Nat) ↦ ec60404_3596_1_8759 z m

@[reducible] noncomputable def ec60404_3596_1_12294 :
    Nat → Nat → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 12) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 12) ec60404_3596_1_61) :=
  fun (z m : Nat) ↦ ec60404_3596_1_8509 z m

@[reducible] noncomputable def ec60404_3596_1_12301 :
    Nat → Nat → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 131220643022627997543913488396) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 131220643022627997543913488396) ec60404_3596_1_319) :=
  fun (z m : Nat) ↦ ec60404_3596_1_8539 z m

@[reducible] noncomputable def ec60404_3596_1_12303 :
    Nat → Nat → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env :=
  fun (z m : Nat) ↦ ec60404_3596_1_8726 z m

@[reducible] noncomputable def ec60404_3596_1_12305 :
    Nat → Nat → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env :=
  fun (z m : Nat) ↦ ec60404_3596_1_8890 z m

@[reducible] noncomputable def ec60404_3596_1_12310 :
    Nat → Nat → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 12) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 12) (nat_lit 1)) :=
  fun (z m : Nat) ↦ ec60404_3596_1_8427 z m

@[reducible] noncomputable def ec60404_3596_1_12327 :
    Nat → Nat → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 8599992973776283173934490802454532) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 8599992973776283173934490802454532) ec60404_3596_1_180) :=
  fun (z m : Nat) ↦ ec60404_3596_1_8370 z m

@[reducible] noncomputable def ec60404_3596_1_12344 :
    Nat → Nat → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env :=
  fun (z m : Nat) ↦ ec60404_3596_1_8721 z m

@[reducible] noncomputable def ec60404_3596_1_12346 :
    Nat → Nat → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 131225478725834399016334393356) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 131225478725834399016334393356) ec60404_3596_1_243) :=
  fun (z m : Nat) ↦ ec60404_3596_1_8471 z m

@[reducible] noncomputable def ec60404_3596_1_12357 :
    Nat → Nat → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 8599676061130948447037914374995972) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 8599676061130948447037914374995972) ec60404_3596_1_24) :=
  fun (z m : Nat) ↦ ec60404_3596_1_8420 z m

@[reducible] noncomputable def ec60404_3596_1_12381 :
    Real → Nat → Nat → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 40) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 40) ec60404_3596_1_221) :=
  fun (c : Real) (z m : Nat) ↦ ec60404_3596_1_8936 c z m

@[reducible] noncomputable def ec60404_3596_1_12383 :
    Real → Nat → Nat → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 40) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 40) (nat_lit 1)) :=
  fun (c : Real) (z m : Nat) ↦ ec60404_3596_1_8480 c z m

@[reducible] noncomputable def ec60404_3596_1_12412 :
    Real → Nat → Nat → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 2100) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 2100) ec60404_3596_1_285) :=
  fun (c : Real) (z m : Nat) ↦ ec60404_3596_1_8937 c z m

@[reducible] noncomputable def ec60404_3596_1_12465 :
    Real → Nat → Nat → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env :=
  fun (c : Real) (z m : Nat) ↦ ec60404_3596_1_9011 c z m

@[reducible] noncomputable def ec60404_3596_1_12467 :
    Real → Nat → Nat → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 40) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 40) ec60404_3596_1_144) :=
  fun (c : Real) (z m : Nat) ↦ ec60404_3596_1_8827 c z m

@[reducible] noncomputable def ec60404_3596_1_12505 :
    Nat → Nat → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 12) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 12) ec60404_3596_1_61) :=
  fun (z m : Nat) ↦ ec60404_3596_1_12294 z m

@[reducible] noncomputable def ec60404_3596_1_12508 :
    Nat → Nat → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env :=
  fun (z m : Nat) ↦ ec60404_3596_1_12344 z m

@[reducible] noncomputable def ec60404_3596_1_12518 :
    Nat → Nat → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 12) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 12) (nat_lit 1)) :=
  fun (z m : Nat) ↦ ec60404_3596_1_12310 z m

@[reducible] noncomputable def ec60404_3596_1_12525 :
    Nat → Nat → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env :=
  fun (z m : Nat) ↦ ec60404_3596_1_12275 z m

@[reducible] noncomputable def ec60404_3596_1_12542 :
    Nat → Nat → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 131225478725834399016334393356) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 131225478725834399016334393356) ec60404_3596_1_243) :=
  fun (z m : Nat) ↦ ec60404_3596_1_12346 z m

@[reducible] noncomputable def ec60404_3596_1_12545 :
    Nat → Nat → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 8599992973776283173934490802454532) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 8599992973776283173934490802454532) ec60404_3596_1_180) :=
  fun (z m : Nat) ↦ ec60404_3596_1_12327 z m

@[reducible] noncomputable def ec60404_3596_1_12550 :
    Nat → Nat → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 8599676061130948447037914374995972) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 8599676061130948447037914374995972) ec60404_3596_1_24) :=
  fun (z m : Nat) ↦ ec60404_3596_1_12357 z m

@[reducible] noncomputable def ec60404_3596_1_12553 :
    Nat → Nat → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env :=
  fun (z m : Nat) ↦ ec60404_3596_1_12303 z m

@[reducible] noncomputable def ec60404_3596_1_12564 :
    Nat → Nat → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env :=
  fun (z m : Nat) ↦ ec60404_3596_1_12265 z m

@[reducible] noncomputable def ec60404_3596_1_12578 :
    Nat → Nat → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 131220643022627997543913488396) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 131220643022627997543913488396) ec60404_3596_1_319) :=
  fun (z m : Nat) ↦ ec60404_3596_1_12301 z m

@[reducible] noncomputable def ec60404_3596_1_12580 :
    Nat → Nat → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env :=
  fun (z m : Nat) ↦ ec60404_3596_1_12305 z m

@[reducible] noncomputable def ec60404_3596_1_12584 :
    Real → Nat → Nat → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 40) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 40) ec60404_3596_1_144) :=
  fun (c : Real) (z m : Nat) ↦ ec60404_3596_1_12467 c z m

@[reducible] noncomputable def ec60404_3596_1_12597 :
    Real → Nat → Nat → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env :=
  fun (c : Real) (z m : Nat) ↦ ec60404_3596_1_12465 c z m

@[reducible] noncomputable def ec60404_3596_1_12604 :
    Real → Nat → Nat → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 2100) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 2100) ec60404_3596_1_285) :=
  fun (c : Real) (z m : Nat) ↦ ec60404_3596_1_12412 c z m

@[reducible] noncomputable def ec60404_3596_1_12611 :
    Real → Nat → Nat → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 40) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 40) (nat_lit 1)) :=
  fun (c : Real) (z m : Nat) ↦ ec60404_3596_1_12383 c z m

@[reducible] noncomputable def ec60404_3596_1_12632 :
    Real → Nat → Nat → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 40) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 40) ec60404_3596_1_221) :=
  fun (c : Real) (z m : Nat) ↦ ec60404_3596_1_12381 c z m

@[reducible] noncomputable def ec60404_3596_1_12680 :
    Nat → Nat → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env :=
  fun (z m : Nat) ↦ ec60404_3596_1_12580 z m

@[reducible] noncomputable def ec60404_3596_1_12686 :
    Nat → Nat → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 8599992973776283173934490802454532) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 8599992973776283173934490802454532) ec60404_3596_1_180) :=
  fun (z m : Nat) ↦ ec60404_3596_1_12545 z m

@[reducible] noncomputable def ec60404_3596_1_12689 :
    Nat → Nat → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 131220643022627997543913488396) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 131220643022627997543913488396) ec60404_3596_1_319) :=
  fun (z m : Nat) ↦ ec60404_3596_1_12578 z m

@[reducible] noncomputable def ec60404_3596_1_12692 :
    Nat → Nat → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env :=
  fun (z m : Nat) ↦ ec60404_3596_1_12564 z m

@[reducible] noncomputable def ec60404_3596_1_12698 :
    Nat → Nat → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env :=
  fun (z m : Nat) ↦ ec60404_3596_1_12553 z m

@[reducible] noncomputable def ec60404_3596_1_12718 :
    Nat → Nat → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 8599676061130948447037914374995972) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 8599676061130948447037914374995972) ec60404_3596_1_24) :=
  fun (z m : Nat) ↦ ec60404_3596_1_12550 z m

@[reducible] noncomputable def ec60404_3596_1_12723 :
    Nat → Nat → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 131225478725834399016334393356) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 131225478725834399016334393356) ec60404_3596_1_243) :=
  fun (z m : Nat) ↦ ec60404_3596_1_12542 z m

@[reducible] noncomputable def ec60404_3596_1_12724 :
    Nat → Nat → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env :=
  fun (z m : Nat) ↦ ec60404_3596_1_12525 z m

@[reducible] noncomputable def ec60404_3596_1_12773 :
    Real → Nat → Nat → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 2100) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 2100) ec60404_3596_1_285) :=
  fun (c : Real) (z m : Nat) ↦ ec60404_3596_1_12604 c z m

@[reducible] noncomputable def ec60404_3596_1_12784 :
    Real → Nat → Nat → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 40) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 40) ec60404_3596_1_144) :=
  fun (c : Real) (z m : Nat) ↦ ec60404_3596_1_12584 c z m

@[reducible] noncomputable def ec60404_3596_1_12791 :
    Real → Nat → Nat → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 40) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 40) ec60404_3596_1_221) :=
  fun (c : Real) (z m : Nat) ↦ ec60404_3596_1_12632 c z m

@[reducible] noncomputable def ec60404_3596_1_12793 :
    Real → Nat → Nat → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 40) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 40) (nat_lit 1)) :=
  fun (c : Real) (z m : Nat) ↦ ec60404_3596_1_12611 c z m

@[reducible] noncomputable def ec60404_3596_1_12796 :
    Real → Nat → Nat → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env :=
  fun (c : Real) (z m : Nat) ↦ ec60404_3596_1_12597 c z m

@[reducible] noncomputable def ec60404_3596_1_12834 :
    Real → Nat → Nat → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 40) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 40) (nat_lit 1)) :=
  fun (c : Real) (z m : Nat) ↦ ec60404_3596_1_12793 c z m

@[reducible] noncomputable def ec60404_3596_1_12835 :
    Real → Nat → Nat → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 2100) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 2100) ec60404_3596_1_285) :=
  fun (c : Real) (z m : Nat) ↦ ec60404_3596_1_12773 c z m

@[reducible] noncomputable def ec60404_3596_1_12848 :
    Real → Nat → Nat → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 40) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 40) ec60404_3596_1_221) :=
  fun (c : Real) (z m : Nat) ↦ ec60404_3596_1_12791 c z m

@[reducible] noncomputable def ec60404_3596_1_12852 :
    Real → Nat → Nat → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env :=
  fun (c : Real) (z m : Nat) ↦ ec60404_3596_1_12796 c z m

@[reducible] noncomputable def ec60404_3596_1_12858 :
    Real → Nat → Nat → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 40) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 40) ec60404_3596_1_144) :=
  fun (c : Real) (z m : Nat) ↦ ec60404_3596_1_12784 c z m

@[reducible] noncomputable def ec60404_4710_1_0 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 680) (nat_lit 1)

@[reducible] noncomputable def ec60404_4710_1_9 :
    Real → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 4194308) (nat_lit 1) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 4194308) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 4194308) (nat_lit 1)) :=
  @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 4194308) (nat_lit 1)

@[reducible] noncomputable def ec60404_4710_1_19 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 1352) (nat_lit 1)

@[reducible] noncomputable def ec60404_4710_1_20 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 3129968892664491404482545188028885409102936025574677308941300) (nat_lit 1)

@[reducible] noncomputable def ec60404_4710_1_36 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 12582916) (nat_lit 1)

@[reducible] noncomputable def ec60404_4710_1_44 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 39231885846166754776100481140656256640673403620977088922200) (nat_lit 1)

@[reducible] noncomputable def ec60404_4710_1_60 :
    Real → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 20) (nat_lit 1) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 20) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 20) (nat_lit 1)) :=
  @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 20) (nat_lit 1)

@[reducible] noncomputable def ec60404_4710_1_79 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 12) (nat_lit 1)

@[reducible] noncomputable def ec60404_4710_1_84 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 16) (nat_lit 1)

@[reducible] noncomputable def ec60404_4710_1_89 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 20) (nat_lit 1)

@[reducible] noncomputable def ec60404_4710_1_90 :
    Real → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 12) (nat_lit 1) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 12) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 12) (nat_lit 1)) :=
  @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 12) (nat_lit 1)

@[reducible] noncomputable def ec60404_4710_1_100 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 4194308) (nat_lit 1)

@[reducible] noncomputable def ec60404_4710_1_101 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 1476) (nat_lit 1)

@[reducible] noncomputable def ec60404_4710_1_108 :
    Real → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 16) (nat_lit 1) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 16) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 16) (nat_lit 1)) :=
  @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 16) (nat_lit 1)

@[reducible] noncomputable def ec60404_4710_1_115 :
    Real → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 83888720) (nat_lit 1) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 83888720) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 83888720) (nat_lit 1)) :=
  @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 83888720) (nat_lit 1)

@[reducible] noncomputable def ec60404_4710_1_117 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 83888720) (nat_lit 1)

@[reducible] noncomputable def ec60404_4710_1_142 :
    Real → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 20) ec60404_4710_1_89 → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 20) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 20) ec60404_4710_1_89) :=
  @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 20) ec60404_4710_1_89

@[reducible] noncomputable def ec60404_4710_1_144 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 39231885846166754776100481140656256640673403620977088922200) ec60404_4710_1_44

@[reducible] noncomputable def ec60404_4710_1_148 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 12) ec60404_4710_1_79

@[reducible] noncomputable def ec60404_4710_1_163 :
    Real → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 12) ec60404_4710_1_79 → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 12) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 12) ec60404_4710_1_79) :=
  @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 12) ec60404_4710_1_79

@[reducible] noncomputable def ec60404_4710_1_166 :
    Real → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 1352) ec60404_4710_1_19 → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 1352) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 1352) ec60404_4710_1_19) :=
  @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 1352) ec60404_4710_1_19

@[reducible] noncomputable def ec60404_4710_1_172 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 1352) ec60404_4710_1_19

@[reducible] noncomputable def ec60404_4710_1_175 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 4194308) ec60404_4710_1_100

@[reducible] noncomputable def ec60404_4710_1_177 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 20) ec60404_4710_1_89

@[reducible] noncomputable def ec60404_4710_1_184 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 3129968892664491404482545188028885409102936025574677308941300) ec60404_4710_1_20

@[reducible] noncomputable def ec60404_4710_1_186 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 1476) ec60404_4710_1_101

@[reducible] noncomputable def ec60404_4710_1_188 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 83888720) ec60404_4710_1_117

@[reducible] noncomputable def ec60404_4710_1_189 :
    Real → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 1476) ec60404_4710_1_101 → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 1476) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 1476) ec60404_4710_1_101) :=
  @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 1476) ec60404_4710_1_101

@[reducible] noncomputable def ec60404_4710_1_193 :
    Real → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 4194308) ec60404_4710_1_100 → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 4194308) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 4194308) ec60404_4710_1_100) :=
  @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 4194308) ec60404_4710_1_100

@[reducible] noncomputable def ec60404_4710_1_210 :
    Real → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 16) ec60404_4710_1_84 → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 16) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 16) ec60404_4710_1_84) :=
  @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 16) ec60404_4710_1_84

@[reducible] noncomputable def ec60404_4710_1_212 :
    Real → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 83888720) ec60404_4710_1_117 → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 83888720) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 83888720) ec60404_4710_1_117) :=
  @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 83888720) ec60404_4710_1_117

@[reducible] noncomputable def ec60404_4710_1_219 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 16) ec60404_4710_1_84

@[reducible] noncomputable def ec60404_4710_1_221 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 12582916) ec60404_4710_1_36

@[reducible] noncomputable def ec60404_4710_1_250 :
    Real → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 12) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 12) (nat_lit 1)) :=
  fun (R : Real) ↦ ec60404_4710_1_90 R (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.nil (nat_lit 12))

@[reducible] noncomputable def ec60404_4710_1_259 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 12) ec60404_4710_1_148

@[reducible] noncomputable def ec60404_4710_1_269 :
    Real → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 12582916) ec60404_4710_1_221 → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 12582916) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 12582916) ec60404_4710_1_221) :=
  @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 12582916) ec60404_4710_1_221

@[reducible] noncomputable def ec60404_4710_1_273 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 12582916) ec60404_4710_1_221

@[reducible] noncomputable def ec60404_4710_1_277 :
    Real → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 12) ec60404_4710_1_148 → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 12) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 12) ec60404_4710_1_148) :=
  @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 12) ec60404_4710_1_148

@[reducible] noncomputable def ec60404_4710_1_291 :
    OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 1352) ec60404_4710_1_172 → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 1352) ec60404_4710_1_172

@[reducible] noncomputable def ec60404_4710_1_296 :
    Real → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 1476) ec60404_4710_1_186 → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 1476) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 1476) ec60404_4710_1_186) :=
  @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 1476) ec60404_4710_1_186

@[reducible] noncomputable def ec60404_4710_1_298 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 83888720) ec60404_4710_1_188

@[reducible] noncomputable def ec60404_4710_1_303 :
    OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 4194308) ec60404_4710_1_175 → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 4194308) ec60404_4710_1_175

@[reducible] noncomputable def ec60404_4710_1_309 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 1476) ec60404_4710_1_186

@[reducible] noncomputable def ec60404_4710_1_310 :
    Real → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 16) ec60404_4710_1_219 → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 16) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 16) ec60404_4710_1_219) :=
  @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 16) ec60404_4710_1_219

@[reducible] noncomputable def ec60404_4710_1_316 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 3129968892664491404482545188028885409102936025574677308941300) ec60404_4710_1_184

@[reducible] noncomputable def ec60404_4710_1_321 :
    Real → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 83888720) ec60404_4710_1_188 → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 83888720) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 83888720) ec60404_4710_1_188) :=
  @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 83888720) ec60404_4710_1_188

@[reducible] noncomputable def ec60404_4710_1_334 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 39231885846166754776100481140656256640673403620977088922200) ec60404_4710_1_144

@[reducible] noncomputable def ec60404_4710_1_342 :
    OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 20) ec60404_4710_1_177 → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 20) ec60404_4710_1_177

@[reducible] noncomputable def ec60404_4710_1_343 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 16) ec60404_4710_1_219

@[reducible] noncomputable def ec60404_4710_1_346 :
    Real → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 20) ec60404_4710_1_177 → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 20) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 20) ec60404_4710_1_177) :=
  @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 20) ec60404_4710_1_177

@[reducible] noncomputable def ec60404_4710_1_350 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 20) ec60404_4710_1_177

@[reducible] noncomputable def ec60404_4710_1_351 :
    OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 12) ec60404_4710_1_148 → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 12) ec60404_4710_1_148

@[reducible] noncomputable def ec60404_4710_1_390 :
    Real → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 12) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 12) (nat_lit 1)) :=
  fun (R : Real) ↦ ec60404_4710_1_90 (ec60404_4710_1_55 R) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.nil (nat_lit 12))

@[reducible] noncomputable def ec60404_4710_1_430 :
    Real → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 83888720) ec60404_4710_1_298 → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 83888720) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 83888720) ec60404_4710_1_298) :=
  @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 83888720) ec60404_4710_1_298

@[reducible] noncomputable def ec60404_4710_1_434 :
    Nat → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 12) ec60404_4710_1_79 → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 12) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 12) ec60404_4710_1_79) :=
  fun (j : Nat) ↦ ec60404_4710_1_163 (ec60404_4710_1_133 j)

@[reducible] noncomputable def ec60404_4710_1_437 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 39231885846166754776100481140656256640673403620977088922200) ec60404_4710_1_334

@[reducible] noncomputable def ec60404_4710_1_444 :
    OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 16) ec60404_4710_1_343 → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 16) ec60404_4710_1_343

@[reducible] noncomputable def ec60404_4710_1_447 :
    OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 12582916) ec60404_4710_1_273 → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 12582916) ec60404_4710_1_273

@[reducible] noncomputable def ec60404_4710_1_449 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 83888720) ec60404_4710_1_298

@[reducible] noncomputable def ec60404_4710_1_454 :
    Real → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 16) ec60404_4710_1_343 → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 16) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 16) ec60404_4710_1_343) :=
  @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 16) ec60404_4710_1_343

@[reducible] noncomputable def ec60404_4710_1_458 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 3129968892664491404482545188028885409102936025574677308941300) ec60404_4710_1_316

@[reducible] noncomputable def ec60404_4710_1_466 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 20) ec60404_4710_1_350

@[reducible] noncomputable def ec60404_4710_1_474 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 16) ec60404_4710_1_343

@[reducible] noncomputable def ec60404_4710_1_477 :
    OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 12) ec60404_4710_1_259 → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 12) ec60404_4710_1_259

@[reducible] noncomputable def ec60404_4710_1_495 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 1476) ec60404_4710_1_309

@[reducible] noncomputable def ec60404_4710_1_515 :
    Real → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 1476) ec60404_4710_1_309 → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 1476) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 1476) ec60404_4710_1_309) :=
  @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 1476) ec60404_4710_1_309

@[reducible] noncomputable def ec60404_4710_1_544 :
    OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 12582916) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 12582916) (nat_lit 1)) :=
  @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 12582916) (nat_lit 1) ec60404_4710_1_232 (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.nil (nat_lit 12582916))

@[reducible] noncomputable def ec60404_4710_1_545 :
    OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 39231885846166754776100481140656256640673403620977088922200) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 39231885846166754776100481140656256640673403620977088922200) (nat_lit 1)) :=
  @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 39231885846166754776100481140656256640673403620977088922200) (nat_lit 1) ec60404_4710_1_232 (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.nil (nat_lit 39231885846166754776100481140656256640673403620977088922200))

@[reducible] noncomputable def ec60404_4710_1_550 :
    OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 6990774909668588788497175965597700) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 6990774909668588788497175965597700) (nat_lit 1)) :=
  @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 6990774909668588788497175965597700) (nat_lit 1) ec60404_4710_1_232 (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.nil (nat_lit 6990774909668588788497175965597700))

@[reducible] noncomputable def ec60404_4710_1_552 :
    OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 483570327845851669908691200) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 483570327845851669908691200) (nat_lit 1)) :=
  @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 483570327845851669908691200) (nat_lit 1) ec60404_4710_1_232 (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.nil (nat_lit 483570327845851669908691200))

@[reducible] noncomputable def ec60404_4710_1_553 :
    OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 9578097130411805365258898605664279979980645398996582500) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 9578097130411805365258898605664279979980645398996582500) (nat_lit 1)) :=
  @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 9578097130411805365258898605664279979980645398996582500) (nat_lit 1) ec60404_4710_1_232 (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.nil (nat_lit 9578097130411805365258898605664279979980645398996582500))

@[reducible] noncomputable def ec60404_4710_1_554 :
    OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 37414441915671114708034680810623805595347451268300900) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 37414441915671114708034680810623805595347451268300900) (nat_lit 1)) :=
  @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 37414441915671114708034680810623805595347451268300900) (nat_lit 1) ec60404_4710_1_232 (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.nil (nat_lit 37414441915671114708034680810623805595347451268300900))

@[reducible] noncomputable def ec60404_4710_1_564 :
    OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 24) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 24) (nat_lit 1)) :=
  @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 24) (nat_lit 1) ec60404_4710_1_232 (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.nil (nat_lit 24))

@[reducible] noncomputable def ec60404_4710_1_567 :
    OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 48357032784585166990869320) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 48357032784585166990869320) (nat_lit 1)) :=
  @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 48357032784585166990869320) (nat_lit 1) ec60404_4710_1_232 (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.nil (nat_lit 48357032784585166990869320))

@[reducible] noncomputable def ec60404_4710_1_571 :
    OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 6990774909668588788497175961141252) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 6990774909668588788497175961141252) (nat_lit 1)) :=
  @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 6990774909668588788497175961141252) (nat_lit 1) ec60404_4710_1_232 (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.nil (nat_lit 6990774909668588788497175961141252))

@[reducible] noncomputable def ec60404_4710_1_573 :
    OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 83888720) ec60404_4710_1_449 → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 83888720) ec60404_4710_1_449

@[reducible] noncomputable def ec60404_4710_1_574 :
    OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 24787807951004893188) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 24787807951004893188) (nat_lit 1)) :=
  @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 24787807951004893188) (nat_lit 1) ec60404_4710_1_232 (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.nil (nat_lit 24787807951004893188))

@[reducible] noncomputable def ec60404_4710_1_576 :
    OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 1569273039322387588093571004596561740600893594530111238974600) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 1569273039322387588093571004596561740600893594530111238974600) (nat_lit 1)) :=
  @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 1569273039322387588093571004596561740600893594530111238974600) (nat_lit 1) ec60404_4710_1_232 (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.nil (nat_lit 1569273039322387588093571004596561740600893594530111238974600))

@[reducible] noncomputable def ec60404_4710_1_581 :
    OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 207935240973716217869107376) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 207935240973716217869107376) (nat_lit 1)) :=
  @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 207935240973716217869107376) (nat_lit 1) ec60404_4710_1_232 (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.nil (nat_lit 207935240973716217869107376))

@[reducible] noncomputable def ec60404_4710_1_585 :
    OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 52717846605786576730385022546224807355064152269064988262400) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 52717846605786576730385022546224807355064152269064988262400) (nat_lit 1)) :=
  @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 52717846605786576730385022546224807355064152269064988262400) (nat_lit 1) ec60404_4710_1_232 (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.nil (nat_lit 52717846605786576730385022546224807355064152269064988262400))

@[reducible] noncomputable def ec60404_4710_1_586 :
    OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 1915619426082361073052869900649052273281475344018964500) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 1915619426082361073052869900649052273281475344018964500) (nat_lit 1)) :=
  @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 1915619426082361073052869900649052273281475344018964500) (nat_lit 1) ec60404_4710_1_232 (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.nil (nat_lit 1915619426082361073052869900649052273281475344018964500))

@[reducible] noncomputable def ec60404_4710_1_587 :
    OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 4194308) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 4194308) (nat_lit 1)) :=
  ec60404_4710_1_9 ec60404_4710_1_232 (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.nil (nat_lit 4194308))

@[reducible] noncomputable def ec60404_4710_1_596 :
    OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 1076) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 1076) (nat_lit 1)) :=
  @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 1076) (nat_lit 1) ec60404_4710_1_232 (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.nil (nat_lit 1076))

@[reducible] noncomputable def ec60404_4710_1_597 :
    OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 5450897460088804465268406452224100) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 5450897460088804465268406452224100) (nat_lit 1)) :=
  @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 5450897460088804465268406452224100) (nat_lit 1) ec60404_4710_1_232 (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.nil (nat_lit 5450897460088804465268406452224100))

@[reducible] noncomputable def ec60404_4710_1_599 :
    OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 86008548605082944207313589041061605645708019334477616367595680565660900) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 86008548605082944207313589041061605645708019334477616367595680565660900) (nat_lit 1)) :=
  @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 86008548605082944207313589041061605645708019334477616367595680565660900) (nat_lit 1) ec60404_4710_1_232 (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.nil (nat_lit 86008548605082944207313589041061605645708019334477616367595680565660900))

@[reducible] noncomputable def ec60404_4710_1_603 :
    OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 23639500259332) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 23639500259332) (nat_lit 1)) :=
  @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 23639500259332) (nat_lit 1) ec60404_4710_1_232 (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.nil (nat_lit 23639500259332))

@[reducible] noncomputable def ec60404_4710_1_604 :
    OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 360710320) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 360710320) (nat_lit 1)) :=
  @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 360710320) (nat_lit 1) ec60404_4710_1_232 (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.nil (nat_lit 360710320))

@[reducible] noncomputable def ec60404_4710_1_605 :
    OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 1197262141301475670658044678257689099105142062999145200) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 1197262141301475670658044678257689099105142062999145200) (nat_lit 1)) :=
  @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 1197262141301475670658044678257689099105142062999145200) (nat_lit 1) ec60404_4710_1_232 (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.nil (nat_lit 1197262141301475670658044678257689099105142062999145200))

@[reducible] noncomputable def ec60404_4710_1_609 :
    OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 20) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 20) (nat_lit 1)) :=
  ec60404_4710_1_60 ec60404_4710_1_232 (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.nil (nat_lit 20))

@[reducible] noncomputable def ec60404_4710_1_610 :
    OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 83888720) ec60404_4710_1_117 → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 83888720) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 83888720) ec60404_4710_1_117) :=
  ec60404_4710_1_212 ec60404_4710_1_232

@[reducible] noncomputable def ec60404_4710_1_612 :
    OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 4835703278458516699086852) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 4835703278458516699086852) (nat_lit 1)) :=
  @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 4835703278458516699086852) (nat_lit 1) ec60404_4710_1_232 (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.nil (nat_lit 4835703278458516699086852))

@[reducible] noncomputable def ec60404_4710_1_620 :
    OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 106462824489076771887861727244) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 106462824489076771887861727244) (nat_lit 1)) :=
  @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 106462824489076771887861727244) (nat_lit 1) ec60404_4710_1_232 (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.nil (nat_lit 106462824489076771887861727244))

@[reducible] noncomputable def ec60404_4710_1_629 :
    OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 1476) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 1476) (nat_lit 1)) :=
  @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 1476) (nat_lit 1) ec60404_4710_1_232 (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.nil (nat_lit 1476))

@[reducible] noncomputable def ec60404_4710_1_630 :
    OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 5450897460088804465268407815372900) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 5450897460088804465268407815372900) (nat_lit 1)) :=
  @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 5450897460088804465268407815372900) (nat_lit 1) ec60404_4710_1_232 (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.nil (nat_lit 5450897460088804465268407815372900))

@[reducible] noncomputable def ec60404_4710_1_631 :
    OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 676) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 676) (nat_lit 1)) :=
  @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 676) (nat_lit 1) ec60404_4710_1_232 (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.nil (nat_lit 676))

@[reducible] noncomputable def ec60404_4710_1_633 :
    OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 106670759730050488105730834444) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 106670759730050488105730834444) (nat_lit 1)) :=
  @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 106670759730050488105730834444) (nat_lit 1) ec60404_4710_1_232 (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.nil (nat_lit 106670759730050488105730834444))

@[reducible] noncomputable def ec60404_4710_1_634 :
    Nat → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 12) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 12) (nat_lit 1)) :=
  fun (D : Nat) ↦ ec60404_4710_1_90 (ec60404_4710_1_244 D) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.nil (nat_lit 12))

@[reducible] noncomputable def ec60404_4710_1_635 :
    OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 3129968892664491404482545188028885409102936025574677308941300) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 3129968892664491404482545188028885409102936025574677308941300) (nat_lit 1)) :=
  @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 3129968892664491404482545188028885409102936025574677308941300) (nat_lit 1) ec60404_4710_1_232 (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.nil (nat_lit 3129968892664491404482545188028885409102936025574677308941300))

@[reducible] noncomputable def ec60404_4710_1_636 :
    OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 1476) ec60404_4710_1_495 → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 1476) ec60404_4710_1_495

@[reducible] noncomputable def ec60404_4710_1_637 :
    OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 680) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 680) (nat_lit 1)) :=
  @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 680) (nat_lit 1) ec60404_4710_1_232 (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.nil (nat_lit 680))

@[reducible] noncomputable def ec60404_4710_1_640 :
    OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 16) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 16) (nat_lit 1)) :=
  ec60404_4710_1_108 ec60404_4710_1_232 (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.nil (nat_lit 16))

@[reducible] noncomputable def ec60404_4710_1_642 :
    OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 106462824489076771887866183684) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 106462824489076771887866183684) (nat_lit 1)) :=
  @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 106462824489076771887866183684) (nat_lit 1) ec60404_4710_1_232 (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.nil (nat_lit 106462824489076771887866183684))

@[reducible] noncomputable def ec60404_4710_1_646 :
    Nat → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 16) ec60404_4710_1_219 → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 16) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 16) ec60404_4710_1_219) :=
  fun (j : Nat) ↦ ec60404_4710_1_310 (ec60404_4710_1_133 j)

@[reducible] noncomputable def ec60404_4710_1_647 :
    OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 16) ec60404_4710_1_474 → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 16) ec60404_4710_1_474

@[reducible] noncomputable def ec60404_4710_1_648 :
    OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 12) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 12) (nat_lit 1)) :=
  ec60404_4710_1_90 ec60404_4710_1_232 (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.nil (nat_lit 12))

@[reducible] noncomputable def ec60404_4710_1_664 :
    OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 1624493781876781802061828) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 1624493781876781802061828) (nat_lit 1)) :=
  @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 1624493781876781802061828) (nat_lit 1) ec60404_4710_1_232 (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.nil (nat_lit 1624493781876781802061828))

@[reducible] noncomputable def ec60404_4710_1_672 :
    OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 20) ec60404_4710_1_466 → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 20) ec60404_4710_1_466

@[reducible] noncomputable def ec60404_4710_1_674 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 39231885846166754776100481140656256640673403620977088922200) ec60404_4710_1_437

@[reducible] noncomputable def ec60404_4710_1_677 :
    OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 1352) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 1352) (nat_lit 1)) :=
  @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 1352) (nat_lit 1) ec60404_4710_1_232 (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.nil (nat_lit 1352))

@[reducible] noncomputable def ec60404_4710_1_683 :
    OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 5077488442381442534041195600) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 5077488442381442534041195600) (nat_lit 1)) :=
  @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 5077488442381442534041195600) (nat_lit 1) ec60404_4710_1_232 (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.nil (nat_lit 5077488442381442534041195600))

@[reducible] noncomputable def ec60404_4710_1_685 :
    OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 5198381024342905451518367000) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 5198381024342905451518367000) (nat_lit 1)) :=
  @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 5198381024342905451518367000) (nat_lit 1) ec60404_4710_1_232 (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.nil (nat_lit 5198381024342905451518367000))

@[reducible] noncomputable def ec60404_4710_1_689 :
    OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 2571140102700230607761297232515189091459812853107974618251264400) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 2571140102700230607761297232515189091459812853107974618251264400) (nat_lit 1)) :=
  @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 2571140102700230607761297232515189091459812853107974618251264400) (nat_lit 1) ec60404_4710_1_232 (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.nil (nat_lit 2571140102700230607761297232515189091459812853107974618251264400))

@[reducible] noncomputable def ec60404_4710_1_693 :
    OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 83888720) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 83888720) (nat_lit 1)) :=
  ec60404_4710_1_115 ec60404_4710_1_232 (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.nil (nat_lit 83888720))

@[reducible] noncomputable def ec60404_4710_1_740 :
    OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 12) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 12) (nat_lit 1)) :=
  ec60404_4710_1_90 ec60404_4710_1_364 (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.nil (nat_lit 12))

@[reducible] noncomputable def ec60404_4710_1_742 :
    OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 12) ec60404_4710_1_79 → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 12) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 12) ec60404_4710_1_79) :=
  ec60404_4710_1_163 ec60404_4710_1_365

@[reducible] noncomputable def ec60404_4710_1_776 :
    OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 12) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 12) (nat_lit 1)) :=
  ec60404_4710_1_90 ec60404_4710_1_365 (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.nil (nat_lit 12))

@[reducible] noncomputable def ec60404_4710_1_792 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 39231885846166754776100481140656256640673403620977088922200) ec60404_4710_1_674

@[reducible] noncomputable def ec60404_4710_1_847 :
    OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 83888720) ec60404_4710_1_188 → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 83888720) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 83888720) ec60404_4710_1_188) :=
  ec60404_4710_1_321 ec60404_4710_1_364

@[reducible] noncomputable def ec60404_4710_1_864 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 39231885846166754776100481140656256640673403620977088922200) ec60404_4710_1_792

@[reducible] noncomputable def ec60404_4710_1_872 :
    OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 16) ec60404_4710_1_219 → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 16) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 16) ec60404_4710_1_219) :=
  ec60404_4710_1_310 ec60404_4710_1_382

@[reducible] noncomputable def ec60404_4710_1_874 :
    OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 12) ec60404_4710_1_148 → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 12) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 12) ec60404_4710_1_148) :=
  ec60404_4710_1_277 ec60404_4710_1_382

@[reducible] noncomputable def ec60404_4710_1_898 :
    Real → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 12) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 12) ec60404_4710_1_79) :=
  fun (R : Real) ↦ ec60404_4710_1_163 ec60404_4710_1_130 (ec60404_4710_1_390 R)

@[reducible] noncomputable def ec60404_4710_1_903 :
    OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 20) ec60404_4710_1_350 → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 20) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 20) ec60404_4710_1_350) :=
  @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 20) ec60404_4710_1_350 ec60404_4710_1_382

@[reducible] noncomputable def ec60404_4710_1_905 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 39231885846166754776100481140656256640673403620977088922200) ec60404_4710_1_864

@[reducible] noncomputable def ec60404_4710_1_987 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 39231885846166754776100481140656256640673403620977088922200) ec60404_4710_1_905

@[reducible] noncomputable def ec60404_4710_1_989 :
    Real → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 1476) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 1476) ec60404_4710_1_101) :=
  fun (R : Real) ↦ ec60404_4710_1_189 (ec60404_4710_1_55 R) ec60404_4710_1_629

@[reducible] noncomputable def ec60404_4710_1_1002 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 39231885846166754776100481140656256640673403620977088922200) ec60404_4710_1_987

end OAI.NumberTheory.Transcendence.Exponential.ME
end


