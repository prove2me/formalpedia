-- Prove2me | Definitions.hex_a0.hex_16.Def_OAIQ846ER003
-- name    : OAIQ846ER003
-- status  : Definition
-- author  : @dbenbenn
-- created : 2026-12-16T14:28:56.572336+00:00
-- url     : https://prove2.me/theorems/a01686e0-4333-5f16-8800-a53c40ff689f
-- title:
--   Definitions bundle OAIQ846ER003 of the split of OpenAI, The extended Riemann hypothesis for Dedekind zeta functions
-- statement:
--   A definitions bundle of the split of OpenAI's proof of `OAI.NumberTheory.ExtendedRiemannHypothesis.exists_heckeLFunction`, `OAI.NumberTheory.ExtendedRiemannHypothesis.exists_artinLFunction` and `OAI.NumberTheory.ERH.extended_riemann_hypothesis`, carved from OpenAI's openai/math development (OpenAI, *The extended Riemann hypothesis for Dedekind zeta functions*, OpenAI Math Release, December 11, 2026, result family 384, [github.com/openai/math](https://github.com/openai/math) at commit 0a7d702, Apache License 2.0) and ported to Lean 4.33.1 and Mathlib 0df444a. The declarations and their proofs are OpenAI's.
--
--   **Contents.** It holds 1221 declarations of OpenAI's Lean: 1194 definitions, 3 inductive types or structures and 24 theorems. The definitions and types are `OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Geometry.Frame.Anchor`, `OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Geometry.Frame.Forward`, `OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Geometry.Frame.Letter`, `OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Geometry.Frame.Target`, `OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Geometry.Frame.closeTime`, `OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Geometry.Frame.ec24571_2517_1_10`, `OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Geometry.Frame.ec24571_2517_1_100`, `OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Geometry.Frame.ec24571_2517_1_101`, `OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Geometry.Frame.ec24571_2517_1_102`, `OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Geometry.Frame.ec24571_2517_1_103`, `OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Geometry.Frame.ec24571_2517_1_109`, `OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Geometry.Frame.ec24571_2517_1_11`, `OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Geometry.Frame.ec24571_2517_1_110`, `OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Geometry.Frame.ec24571_2517_1_111`, `OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Geometry.Frame.ec24571_2517_1_112`, `OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Geometry.Frame.ec24571_2517_1_113`, `OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Geometry.Frame.ec24571_2517_1_114`, `OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Geometry.Frame.ec24571_2517_1_115`, `OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Geometry.Frame.ec24571_2517_1_116`, `OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Geometry.Frame.ec24571_2517_1_117`, `OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Geometry.Frame.ec24571_2517_1_118`, `OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Geometry.Frame.ec24571_2517_1_119`, `OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Geometry.Frame.ec24571_2517_1_12`, `OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Geometry.Frame.ec24571_2517_1_120`, `OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Geometry.Frame.ec24571_2517_1_121`, `OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Geometry.Frame.ec24571_2517_1_122`, `OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Geometry.Frame.ec24571_2517_1_123`, `OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Geometry.Frame.ec24571_2517_1_124`, `OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Geometry.Frame.ec24571_2517_1_125`, `OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Geometry.Frame.ec24571_2517_1_126`, `OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Geometry.Frame.ec24571_2517_1_127`, `OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Geometry.Frame.ec24571_2517_1_128`, `OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Geometry.Frame.ec24571_2517_1_13`, `OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Geometry.Frame.ec24571_2517_1_132`, `OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Geometry.Frame.ec24571_2517_1_138`, `OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Geometry.Frame.ec24571_2517_1_14`, `OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Geometry.Frame.ec24571_2517_1_157`, `OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Geometry.Frame.ec24571_2517_1_16`, `OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Geometry.Frame.ec24571_2517_1_167`, `OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Geometry.Frame.ec24571_2517_1_168` and 1157 more.
--
--   **Sources.** They come from these modules of lean/OAI/NumberTheory, in whole or in part: [`ExtendedRiemannHypothesis_Clock_Geometry_Frame`](https://github.com/openai/math/blob/0a7d702ba75db81ba09de7600adeefcd637588c1/lean/OAI/NumberTheory/ExtendedRiemannHypothesis/Clock/Geometry/Frame.lean), [`ExtendedRiemannHypothesis_Clock_Geometry_Grid`](https://github.com/openai/math/blob/0a7d702ba75db81ba09de7600adeefcd637588c1/lean/OAI/NumberTheory/ExtendedRiemannHypothesis/Clock/Geometry/Grid.lean), [`ExtendedRiemannHypothesis_Clock_Geometry_Motion`](https://github.com/openai/math/blob/0a7d702ba75db81ba09de7600adeefcd637588c1/lean/OAI/NumberTheory/ExtendedRiemannHypothesis/Clock/Geometry/Motion.lean), [`ExtendedRiemannHypothesis_Clock_Geometry_Peel`](https://github.com/openai/math/blob/0a7d702ba75db81ba09de7600adeefcd637588c1/lean/OAI/NumberTheory/ExtendedRiemannHypothesis/Clock/Geometry/Peel.lean), [`ExtendedRiemannHypothesis_Clock_Geometry_Rigid`](https://github.com/openai/math/blob/0a7d702ba75db81ba09de7600adeefcd637588c1/lean/OAI/NumberTheory/ExtendedRiemannHypothesis/Clock/Geometry/Rigid.lean), [`ExtendedRiemannHypothesis_Clock_Tag_Speed`](https://github.com/openai/math/blob/0a7d702ba75db81ba09de7600adeefcd637588c1/lean/OAI/NumberTheory/ExtendedRiemannHypothesis/Clock/Tag/Speed.lean), [`ExtendedRiemannHypothesis_Reflection_Fan_Basic`](https://github.com/openai/math/blob/0a7d702ba75db81ba09de7600adeefcd637588c1/lean/OAI/NumberTheory/ExtendedRiemannHypothesis/Reflection/Fan/Basic.lean), [`Transcendence_Arith_Scl_Pack`](https://github.com/openai/math/blob/0a7d702ba75db81ba09de7600adeefcd637588c1/lean/OAI/NumberTheory/Transcendence/Arith/Scl/Pack.lean), [`Transcendence_Arith_Scl_Rules`](https://github.com/openai/math/blob/0a7d702ba75db81ba09de7600adeefcd637588c1/lean/OAI/NumberTheory/Transcendence/Arith/Scl/Rules.lean).
--
--   **Imports.** It imports the bundles `OAIQ846ER000` and `OAIQ846ER001` of this split.
--
--   **Imported by** (directly, in this split): the bundles `OAIQ846ER013`, `OAIQ846ER015`, `OAIQ846ER016`, `OAIQ846ER017`, `OAIQ846ER019`, `OAIQ846ER020` and `OAIQ846ER046`; the statements `OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Geometry.Frame.abs_ell_le_q846`, `OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Geometry.Frame.ec76579_5155_1_1006_q846`, `OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Geometry.Frame.ec76579_5155_1_21_q846`, `OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Geometry.Frame.exists_grid_q846`, `OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Geometry.Frame.output_times_q846`, `OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Geometry.Frame.step_rigid_q846`, `OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Geometry.Frame.tiny_letter_q846`, `OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Geometry.Frame.tiny_q846`, `OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Geometry.rates_q846`, `ec4519_5863_1_215_q846`, `ec4519_5863_1_217_q846`, `ec4519_5863_1_218_q846`, `ec4519_5863_1_220_q846`, `ec4519_5863_1_221_q846`, `ec4519_5863_1_222_q846`, `ec4519_5863_1_237_q846`, `ec4519_5863_1_239_q846`, `ec4519_5863_1_241_q846`, `ec4519_5863_1_242_q846`, `ec4519_5863_1_243_q846`, `ec4519_5863_1_244_q846`, `ec4519_5863_1_245_q846`, `ec4519_5863_1_246_q846`, `ec4519_5863_1_247_q846`, `ec4519_5863_1_248_q846`, `ec4519_5863_1_250_q846`, `ec4519_5863_1_252_q846`, `ec4519_5863_1_253_q846`, `ec4519_5863_1_254_q846`, `ec4519_5863_1_260_q846`, `ec4519_5863_1_262_q846`, `ec4519_5863_1_263_q846`, `ec4519_5863_1_264_q846`, `ec4519_5863_1_265_q846`, `ec4519_5863_1_266_q846`, `ec4519_5863_1_267_q846` and `ec4519_5863_1_268_q846`; the proofs of `OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Geometry.Frame.ec76579_5155_1_21_q846`, `ec4519_5863_1_215_q846`, `ec4519_5863_1_217_q846`, `ec4519_5863_1_218_q846`, `ec4519_5863_1_220_q846`, `ec4519_5863_1_221_q846`, `ec4519_5863_1_222_q846`, `ec4519_5863_1_237_q846`, `ec4519_5863_1_239_q846`, `ec4519_5863_1_241_q846`, `ec4519_5863_1_242_q846`, `ec4519_5863_1_243_q846`, `ec4519_5863_1_244_q846`, `ec4519_5863_1_245_q846`, `ec4519_5863_1_246_q846`, `ec4519_5863_1_247_q846`, `ec4519_5863_1_248_q846`, `ec4519_5863_1_250_q846`, `ec4519_5863_1_252_q846`, `ec4519_5863_1_253_q846`, `ec4519_5863_1_254_q846`, `ec4519_5863_1_260_q846`, `ec4519_5863_1_262_q846`, `ec4519_5863_1_263_q846`, `ec4519_5863_1_264_q846`, `ec4519_5863_1_265_q846`, `ec4519_5863_1_266_q846`, `ec4519_5863_1_267_q846` and `ec4519_5863_1_268_q846`.
-- source:
--   OpenAI, The extended Riemann hypothesis for Dedekind zeta functions, OpenAI Math Release, December 11, 2026, https://github.com/openai/math (result family 384; paper: https://github.com/openai/math/blob/0a7d702ba75db81ba09de7600adeefcd637588c1/preprints/The-extended-Riemann-hypothesis-for-Dedekind-zeta-functions-December-11-2026/paper.pdf; Apache License 2.0); definitions carved from lean/OAI/NumberTheory at commit 0a7d702

import Lean
import Mathlib.Algebra.BigOperators.Finprod
import Mathlib.Algebra.MvPolynomial.Basic
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Algebra.Order.BigOperators.Ring.Finset
import Mathlib.Algebra.Ring.Defs
import Mathlib.Analysis.CStarAlgebra.ContinuousFunctionalCalculus.Order
import Mathlib.Analysis.CStarAlgebra.ContinuousFunctionalCalculus.Range
import Mathlib.Analysis.CStarAlgebra.GelfandNaimarkSegal
import Mathlib.Analysis.CStarAlgebra.Hom
import Mathlib.Analysis.Complex.Circle
import Mathlib.Analysis.Complex.Exponential
import Mathlib.Analysis.Complex.ExponentialBounds
import Mathlib.Analysis.Distribution.SchwartzSpace.Basic
import Mathlib.Analysis.InnerProductSpace.PiL2
import Mathlib.Analysis.InnerProductSpace.Positive
import Mathlib.Analysis.InnerProductSpace.StarOrder
import Mathlib.Analysis.Matrix.Order
import Mathlib.Analysis.Normed.Algebra.Spectrum
import Mathlib.Analysis.SpecialFunctions.Log.Base
import Mathlib.Analysis.VonNeumannAlgebra.Basic
import Mathlib.Combinatorics.SimpleGraph.Paths
import Mathlib.Combinatorics.Young.YoungDiagram
import Mathlib.Data.Fintype.Pi
import Mathlib.Data.Fintype.Prod
import Mathlib.Data.List.Nodup
import Mathlib.Data.Nat.Squarefree
import Mathlib.Data.Real.Basic
import Mathlib.Geometry.Manifold.IsManifold.Basic
import Mathlib.GroupTheory.FreeGroup.Basic
import Mathlib.LinearAlgebra.FiniteDimensional.Defs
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
import Mathlib.Order.Filter.Basic
import Mathlib.Probability.Distributions.Gaussian.Multivariate
import Mathlib.Probability.HasLaw
import Mathlib.Probability.Kernel.CompProdEqIff
import Mathlib.Probability.Kernel.Composition.AbsolutelyContinuous
import Mathlib.Probability.Kernel.Composition.MeasureComp
import Mathlib.Probability.Kernel.CondDistrib
import Mathlib.Probability.Kernel.Defs
import Mathlib.Probability.Kernel.RadonNikodym
import Mathlib.Probability.Kernel.WithDensity
import Mathlib.Topology.Algebra.LinearMapCompletion
import Mathlib.Topology.Algebra.Module.FiniteDimension
import Mathlib.Topology.Instances.EReal.Lemmas
import Mathlib.Topology.UnitInterval
import Definitions.hex_2a.hex_6c.Def_OAIQ846ER000
import Definitions.hex_5a.hex_23.Def_OAIQ846ER001

section
-- module Solutions.OAIQ846ER.Transcendence_Arith_Scl_Pack
attribute [-instance] _root_.OAI.NumberTheory.Transcendence.Arith.instCharZeroClosureAt _root_.OAI.NumberTheory.Transcendence.Arith.instSMulCommClassAlgEquivRingOfIntegers_solutions _root_.OAI.NumberTheory.Transcendence.numberField_map _root_.OAI.NumberTheory.Transcendence.zhatFact
attribute [-simp] _root_.MvPolynomial.coeff_monomial_apply _root_.MvPolynomial.coeff_zero_apply _root_.OAI.NumberTheory.ExtendedRiemannHypothesis.SeriesBlocks.renameEquiv_C _root_.OAI.NumberTheory.ExtendedRiemannHypothesis.SeriesBlocks.renameEquiv_X
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

/-!
# Farkas certificates by Kronecker packing

We want to derive a real linear inequality from a finite family of
inequalities (or equalities), by linear combination. Write everything
as nonnegativity (or positivity) conditions on linear expressions.
It remains to show that some *linear expression* evaluates to zero.
We'll do this by Kronecker packing: substitute powers of a sufficiently
large natural number and compute.

* `Slots`: an environment of real variables, annotated by the
  corresponding powers of the base.
* `Word e x k`: in environment e there's a not-too-big linear form
  evaluating to x, whose Kronecker encoding is congruent to k
  modulo the *next* power ("cap"). Think of k as produced by a
  signed evaluation with a positive bias — each occurrence of a
  variable or its negation contributes at least cap. Thus k also
  bounds coefficient sizes.
* `Pass e k s`: a valid nonnegativity assertion (strict if s) about a word
  of score k.
* Certificate theorems in `Pack`, building from slots to words to
  nonnegativity to conclusion. Numeric index is a **single** natural,
  usually computed by an addition. Score expressions are built symbolically and only reduced
  at the final check.
* Meta API: `Farkas.emit`.

Proof heart of this module: `digits`, that coefficients less than
the base in absolute value can't give a zero below the next power
without all vanishing (hence evaluation at the variables is zero too).
Applied for decoding as follows. Our word vouches that score k
is congruent to the Kronecker encoding z modulo the next power c,
and that each coefficient has modulus ≤ k / c. If the score is a
multiple of c less than c times the base, then z is also a multiple
of c; by `digits`, the latter forces zero, as desired.

At the meta level we expect to hit these decoding conditions because:
the score is computed on syntax (distribute signs through, turn each
signed variable of weight d into 2*c ± d, and apply nonnegative scalings
and addition). Thus if there's exact linear cancellation, we expect
score exactly 2*c times the "mass" (total absolute weight of all
occurrences, before any cancellation); set base larger than twice the mass.

Part of the `scl` tactic; may also be useful independently.
-/

namespace OAI.NumberTheory.Transcendence.Arith.Scl

namespace Pack
open RealTerm

variable {b c : Nat}

/-- There are integer coefficients of modulus ≤ m such that the linear
form evaluates to x in this environment, and evaluates to z at the
corresponding powers of the base b + 1. -/
def Reps {c : Nat} (s : Slots b c) (m : Nat) (x : ℝ) (z : ℤ) : Prop :=
  match s with
  | .nil => x = 0 ∧ z = 0
  | .cons d y t => ∃ a : ℤ, |a| ≤ m ∧ Reps t m (x - a * y) (z - a * d)

theorem reps_zero (s : Slots b c) (m : Nat) : Reps s m 0 0 := by
  induction s with
  | nil => simp [Reps]
  | cons d y t ih => rw [Reps]; exact ⟨0, by simp, by simpa⟩

theorem reps_add (s : Slots b c) (m n : Nat) (x x' : ℝ) (z z' : ℤ)
    (h : Reps s m x z) (k : Reps s n x' z') :
    Reps s (m + n) (x + x') (z + z') := by
  induction s generalizing x x' z z' with
  | nil =>
    simp only [Reps] at *
    simp [h.1, h.2, k.1, k.2]
  | cons d y t ih =>
    rw [Reps] at h k ⊢
    obtain ⟨a, ha, h⟩ := h
    obtain ⟨a', ha', k⟩ := k
    refine ⟨a + a', ?_, ?_⟩
    · rw [Nat.cast_add]
      exact (abs_add_le ..).trans (add_le_add ha ha')
    · rw [Int.cast_add, add_mul, add_mul, add_sub_add_comm, add_sub_add_comm z]
      exact ih _ _ _ _ h k

theorem digits (s : Slots b c) (m : Nat) (hm : m ≤ b) (x : ℝ) (z : ℤ)
    (h : Reps s m x z) :
    |z| < c ∧ (z = 0 → x = 0) := by
  induction s generalizing x z with
  | nil =>
    rw [Reps] at h
    simp [h.1, h.2]
  | cons d y t ih =>
    rw [Reps] at h
    obtain ⟨a, ha, h⟩ := h
    obtain ⟨hsmall, hzero⟩ := ih _ _ h
    constructor
    · calc |z|
        _ ≤ |z - a * d| + |a * d| := by simpa using abs_add_le (z - a * d) (a * d)
        _ < d + (b : ℤ) * d := by
          refine add_lt_add_of_lt_of_le hsmall ?_
          rw [abs_mul, abs_of_nonneg (Int.natCast_nonneg d)]
          exact mul_le_mul_of_nonneg_right (ha.trans (by exact_mod_cast hm)) (by first | (simp; done) | exact WithTop.coe_le_coe.2 le_top | exact_mod_cast le_top)
        _ = _ := by
          change _ = ((b.succ * d : Nat) : ℤ)
          simp [add_mul, add_comm]
    · intro hz
      rw [hz, zero_sub, abs_neg, abs_mul, abs_of_nonneg (Int.natCast_nonneg d)] at hsmall
      have : a = 0 := by
        by_contra h
        exact hsmall.not_ge (le_mul_of_one_le_left (by simp) (by have := abs_pos.mpr h; omega))
      simpa [hz, this] using hzero

def Word (e : Env) (x : ℝ) (k : Nat) : Prop :=
  ∃ (m : Nat) (z : ℤ), Reps e.slots m x z ∧
    (e.cap : ℤ) ∣ k - z ∧ m * e.cap ≤ k

@[expose] def check (b c k : Nat) : Bool :=
  Nat.ble k.succ (up b c) && Nat.beq (Nat.mod k c) 0

theorem decode (e : Env) (x : ℝ) (k : Nat) (h : Word e x k)
    (hk : check e.b e.cap k = true) : x = 0 := by
  obtain ⟨m, z, r, d, hm⟩ := h
  unfold check at hk
  rw [Bool.and_eq_true] at hk
  have hk' : k < e.b.succ * e.cap := Nat.le_of_ble_eq_true hk.1
  have hdiv : e.cap ∣ k := Nat.dvd_of_mod_eq_zero (Nat.eq_of_beq_eq_true hk.2)
  obtain ⟨hz, h⟩ := digits e.slots m
    (Nat.lt_succ_iff.mp (lt_of_mul_lt_mul_right' (hm.trans_lt hk'))) x z r
  have dz : (e.cap : ℤ) ∣ z := by
    simpa using dvd_sub (show (e.cap : ℤ) ∣ (k : ℤ) by exact_mod_cast hdiv) d
  apply h
  by_contra h
  exact hz.not_ge (Int.le_of_dvd (abs_pos.mpr h)
    (by rcases abs_choice z with e|e <;> simpa [e]))

def Suffix (s : Slots b c) {d : Nat} (t : Slots b d) : Prop :=
  d ≤ c ∧ ∀ m x z, Reps t m x z → Reps s m x z

theorem full (b c : Nat) (s : Slots b c) : Suffix s s :=
  ⟨le_rfl, fun _ _ _ => id⟩

theorem smaller (b d : Nat) : d ≤ up b d :=
  Nat.le_mul_of_pos_left d (Nat.succ_pos b)

section
variable (b c : Nat) (s : Slots b c) (d : Nat) (x : ℝ) (t : Slots b d)
variable (h : Suffix s (.cons d x t))
include h

theorem tail : Suffix s t :=
  ⟨(smaller b d).trans h.1, fun m y z r => h.2 m y z (by
    rw [Reps]; exact ⟨0, by simp, by simpa⟩)⟩

theorem atomP : Word ⟨b, c, s⟩ x (pos c d) := by
  refine ⟨1, d, h.2 1 x d ?_, ?_, ?_⟩
  · rw [Reps]; exact ⟨1, by simp, by simp [reps_zero]⟩
  · change (c : ℤ) ∣ ((c + c + d : Nat) : ℤ) - d
    rw [Nat.cast_add, add_sub_cancel_right, Nat.cast_add]
    exact dvd_add dvd_rfl dvd_rfl
  · change 1 * c ≤ c + c + d; omega

theorem atomM : Word ⟨b, c, s⟩ (RealTerm.neg x) (neg c d) := by
  have := (smaller b d).trans h.1
  refine ⟨1, -d, h.2 1 (-x) (-d) ?_, ?_, ?_⟩
  · rw [Reps]; exact ⟨-1, by simp, by simp [reps_zero]⟩
  · change (c : ℤ) ∣ ((c + c - d : Nat) : ℤ) - -d
    rw [Nat.cast_sub (by omega), sub_neg_eq_add, sub_add_cancel, Nat.cast_add]
    exact dvd_add dvd_rfl dvd_rfl
  · change 1 * c ≤ c + c - d; omega

end

section
variable (e : Env)

theorem zeroP : Word e RealTerm.zero 0 :=
  ⟨0, 0, reps_zero _ _, by simp, by simp⟩

theorem zeroM : Word e (RealTerm.neg RealTerm.zero) 0 := by
  rw [RealTerm.neg, RealTerm.zero, neg_zero]; exact zeroP e

theorem addP (x y : ℝ) (k l : Nat) (h : Word e x k) (g : Word e y l) :
    Word e (add x y) (Nat.add k l) := by
  obtain ⟨m, z, r, d, b⟩ := h
  obtain ⟨n, z', r', d', b'⟩ := g
  refine ⟨m + n, z + z', reps_add _ _ _ _ _ _ _ r r', ?_, ?_⟩
  · change _ ∣ ((k + l : Nat) : ℤ) - _
    rw [Nat.cast_add, add_sub_add_comm]
    exact dvd_add d d'
  · rw [add_mul]
    exact Nat.add_le_add b b'

theorem scaleP (x : ℝ) (k n : Nat) (h : Word e x k) :
    Word e (scale n x) (Nat.mul n k) := by
  change Word e (n * x) (n * k)
  induction n with
  | zero => simpa using zeroP e
  | succ n ih =>
    rw [Nat.cast_succ, add_mul, one_mul, Nat.succ_mul]
    exact addP e _ _ _ _ ih h

theorem scaleM (x : ℝ) (k n : Nat) (h : Word e (RealTerm.neg x) k) :
    Word e (RealTerm.neg (scale n x)) (Nat.mul n k) := by
  simpa using scaleP e (-x) k n h

/-- A word of score k is nonnegative (positive if s). -/
def Pass (k : Nat) (s : Bool) : Prop :=
  ∃ x, Word e x k ∧ (bif s then 0 < x else 0 ≤ x)

section
variable (x y : ℝ) (k l : Nat) (h : Word e (RealTerm.neg x) k) (g : Word e y l)
include h g

theorem ofLE (p : x ≤ y) : Pass e (Nat.add k l) false :=
  ⟨-x + y, addP e _ _ _ _ h g, by change 0 ≤ -x + y; simpa using add_le_add_right p (-x)⟩

theorem ofLT (p : x < y) : Pass e (Nat.add k l) true :=
  ⟨-x + y, addP e _ _ _ _ h g, by change 0 < -x + y; simpa using add_lt_add_right p (-x)⟩

theorem ofEqRev (p : y = x) : Pass e (Nat.add k l) false :=
  ofLE e x y k l h g p.ge

end

theorem sum (k l : Nat) (s t : Bool) (h : Pass e k s) (g : Pass e l t) :
    Pass e (Nat.add k l) (s || t) := by
  obtain ⟨x, r, p⟩ := h
  obtain ⟨y, r', p'⟩ := g
  refine ⟨x + y, addP e _ _ _ _ r r', ?_⟩
  cases s <;> cases t
  · exact add_nonneg p p'
  · exact add_pos_of_nonneg_of_pos p p'
  · exact add_pos_of_pos_of_nonneg p p'
  · exact add_pos p p'

theorem mul (k : Nat) (s : Bool) (n : Nat) (h : Pass e k s) :
    Pass e (Nat.mul n.succ k) s := by
  obtain ⟨x, r, p⟩ := h
  refine ⟨_, scaleP e x k n.succ r, ?_⟩
  have pos : (0:ℝ) < n.succ := Nat.cast_pos.mpr n.succ_pos
  cases s
  · exact mul_nonneg pos.le p
  · exact mul_pos pos p

end

section
variable (b c : Nat) (slots : Slots b c)

theorem finish (k : Nat) (h : Pass ⟨b, c, slots⟩ k true)
    (d : check b c k = true) : False := by
  obtain ⟨x, r, p⟩ := h
  exact (show 0 < x from p).ne' (decode _ x k r d)

variable (k : Nat) (x y : ℝ) (kx ky : Nat)
variable (hx : Word ⟨b, c, slots⟩ x kx) (hy : Word ⟨b, c, slots⟩ (RealTerm.neg y) ky)
variable (n : Nat) (d : check b c (Nat.add k (Nat.mul n.succ (Nat.add ky kx))) = true)
include hx hy d

theorem concludeLE (s : Bool) (h : Pass ⟨b, c, slots⟩ k s) : x ≤ y := by
  by_contra! p
  cases s <;> exact finish b c slots _
    (sum _ _ _ _ true h (mul _ _ true n (ofLT _ _ _ _ _ hy hx p))) d

end

end Pack

end OAI.NumberTheory.Transcendence.Arith.Scl
end

section
-- module Solutions.OAIQ846ER.Transcendence_Arith_Scl_Rules
attribute [-instance] _root_.OAI.NumberTheory.Transcendence.Arith.instCharZeroClosureAt _root_.OAI.NumberTheory.Transcendence.Arith.instSMulCommClassAlgEquivRingOfIntegers_solutions _root_.OAI.NumberTheory.Transcendence.numberField_map _root_.OAI.NumberTheory.Transcendence.zhatFact
attribute [-simp] _root_.MvPolynomial.coeff_monomial_apply _root_.MvPolynomial.coeff_zero_apply _root_.OAI.NumberTheory.ExtendedRiemannHypothesis.SeriesBlocks.renameEquiv_C _root_.OAI.NumberTheory.ExtendedRiemannHypothesis.SeriesBlocks.renameEquiv_X
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

/-!
# Inference rules for `scl`

First the log-linear rules, then some for asymptotics. Finally define
the shared metavocabulary for the solver (`Pf`, `Rule`, `Edges`, `LP`).

We use a single logarithm `L` globally within a problem. It transforms
products into sums; we choose its scale (base 2 or natural) according to
the input. Like Mathlib's logarithm, it is even and zero at zero.
-/

noncomputable section
namespace OAI.NumberTheory.Transcendence.Arith.Scl.Rules

variable {b : Bool} {x y : ℝ}

local infix:70 " ⋆ₗ " => RealTerm.scale

-- The shape of the following lemmas is used by a light-weight rule parser.
section

/-! ## Rational scaling
A compact path for literals and multiplications/divisions by them.
We do not aim to normalize arbitrary numerical expressions.
-/

namespace Scale

@[expose] def coeff (n : Nat) (x : ℝ) := bif n.beq 1 then x else n ⋆ₗ x

theorem coeff_eq (n : Nat) (x : ℝ) : coeff n x = n * x := by
  by_cases h : n = 1
  · simp [h]; rfl
  · have : n.beq 1 = false := Bool.eq_false_iff.mpr (fun h' => h (Nat.eq_of_beq_eq_true h'))
    rw [coeff, this]; rfl

theorem linear (z x : ℝ) (s : Bool) (n d : Nat) (h : Scale z x s n (d + 1)) :
    coeff (d + 1) z = sgn s (coeff n x) := by
  unfold Scale at h
  rw [coeff_eq, h, coeff_eq]
  cases s <;> simp only [sgn, Bool.cond_true, Bool.cond_false, mul_neg, ← mul_assoc,
    mul_div_cancel₀ _ (show ((d + 1 : Nat):ℝ) ≠ 0 by positivity)]

end Scale

end
end OAI.NumberTheory.Transcendence.Arith.Scl.Rules
end

/-!
# More inference rules: asymptotics

At a generic point, event hypotheses can be used directly, and
a function tending to +infinity can beat any finite collection of
terms in the outer context—even after taking logs any fixed number
of times. We use a common threshold `t` enveloping such terms.
-/

/-!
# Proof-producing linear solver interface

Compiles simplex oracle certificates into Lean proofs using Pack.
-/
end

section
-- module Solutions.OAIQ846ER.ExtendedRiemannHypothesis_Clock_Geometry_Frame
attribute [-instance] _root_.OAI.NumberTheory.ExtendedRiemannHypothesis.Cell.instSetLikePlane _root_.OAI.NumberTheory.ExtendedRiemannHypothesis.Pair.instCoeFunForallPlaneReal _root_.OAI.NumberTheory.ExtendedRiemannHypothesis.Profile.instFunLikePlaneReal _root_.OAI.NumberTheory.ExtendedRiemannHypothesis.instFunLikePLPlaneReal _root_.OAI.NumberTheory.Transcendence.Arith.Place.instFactForallIsOpenUnitsCompletionCoeSubgroupSubgroup _root_.OAI.NumberTheory.Transcendence.Arith.instSMulCommClassAlgEquivRingOfIntegers_solutions _root_.OAI.NumberTheory.Transcendence.numberField_map _root_.OAI.NumberTheory.Transcendence.zhatFact
attribute [-simp] _root_.MvPolynomial.coeff_monomial_apply _root_.MvPolynomial.coeff_zero_apply _root_.OAI.NumberTheory.ExtendedRiemannHypothesis.Activation.Line.pair_apply _root_.OAI.NumberTheory.ExtendedRiemannHypothesis.Activation.Line.pair_site _root_.OAI.NumberTheory.ExtendedRiemannHypothesis.Activation.Tent.mask_headProfile _root_.OAI.NumberTheory.ExtendedRiemannHypothesis.Cell.coe_inf _root_.OAI.NumberTheory.ExtendedRiemannHypothesis.Cell.coe_zero _root_.OAI.NumberTheory.ExtendedRiemannHypothesis.Cell.hull_singleton _root_.OAI.NumberTheory.ExtendedRiemannHypothesis.Cell.mem_inf _root_.OAI.NumberTheory.ExtendedRiemannHypothesis.Cell.mem_seg _root_.OAI.NumberTheory.ExtendedRiemannHypothesis.Cell.mem_zero _root_.OAI.NumberTheory.ExtendedRiemannHypothesis.Cell.support_at_zero _root_.OAI.NumberTheory.ExtendedRiemannHypothesis.Cell.support_seg _root_.OAI.NumberTheory.ExtendedRiemannHypothesis.Cell.zero_mem _root_.OAI.NumberTheory.ExtendedRiemannHypothesis.Graded.degreeView_rel _root_.OAI.NumberTheory.ExtendedRiemannHypothesis.Low.dest_comap _root_.OAI.NumberTheory.ExtendedRiemannHypothesis.Mask.profile_zero _root_.OAI.NumberTheory.ExtendedRiemannHypothesis.Mask.scale_headProfile_apply _root_.OAI.NumberTheory.ExtendedRiemannHypothesis.Mask.shift_headProfile_apply _root_.OAI.NumberTheory.ExtendedRiemannHypothesis.Mask.sideProfile_zero _root_.OAI.NumberTheory.ExtendedRiemannHypothesis.PL.add_apply _root_.OAI.NumberTheory.ExtendedRiemannHypothesis.PL.const_apply _root_.OAI.NumberTheory.ExtendedRiemannHypothesis.PL.evalLat_apply _root_.OAI.NumberTheory.ExtendedRiemannHypothesis.PL.evalLinear_apply _root_.OAI.NumberTheory.ExtendedRiemannHypothesis.PL.finInf_apply _root_.OAI.NumberTheory.ExtendedRiemannHypothesis.PL.finSup_apply _root_.OAI.NumberTheory.ExtendedRiemannHypothesis.PL.inf'_apply _root_.OAI.NumberTheory.ExtendedRiemannHypothesis.PL.inf_apply _root_.OAI.NumberTheory.ExtendedRiemannHypothesis.PL.mk_apply _root_.OAI.NumberTheory.ExtendedRiemannHypothesis.PL.neg_apply _root_.OAI.NumberTheory.ExtendedRiemannHypothesis.PL.nsmul_apply _root_.OAI.NumberTheory.ExtendedRiemannHypothesis.PL.preScale_apply _root_.OAI.NumberTheory.ExtendedRiemannHypothesis.PL.rescale_apply _root_.OAI.NumberTheory.ExtendedRiemannHypothesis.PL.smul_apply _root_.OAI.NumberTheory.ExtendedRiemannHypothesis.PL.sub_apply _root_.OAI.NumberTheory.ExtendedRiemannHypothesis.PL.sum_apply _root_.OAI.NumberTheory.ExtendedRiemannHypothesis.PL.sup'_apply _root_.OAI.NumberTheory.ExtendedRiemannHypothesis.PL.sup_apply _root_.OAI.NumberTheory.ExtendedRiemannHypothesis.PL.zero_apply _root_.OAI.NumberTheory.ExtendedRiemannHypothesis.PL.zsmul_apply _root_.OAI.NumberTheory.ExtendedRiemannHypothesis.Pair.add_apply _root_.OAI.NumberTheory.ExtendedRiemannHypothesis.Pair.add_site _root_.OAI.NumberTheory.ExtendedRiemannHypothesis.Pair.apply_zero _root_.OAI.NumberTheory.ExtendedRiemannHypothesis.Pair.evalLinear_apply _root_.OAI.NumberTheory.ExtendedRiemannHypothesis.Pair.mk_apply _root_.OAI.NumberTheory.ExtendedRiemannHypothesis.Pair.neg_apply _root_.OAI.NumberTheory.ExtendedRiemannHypothesis.Pair.neg_site _root_.OAI.NumberTheory.ExtendedRiemannHypothesis.Pair.pl_apply _root_.OAI.NumberTheory.ExtendedRiemannHypothesis.Pair.prodIso_apply _root_.OAI.NumberTheory.ExtendedRiemannHypothesis.Pair.prodIso_symm_apply _root_.OAI.NumberTheory.ExtendedRiemannHypothesis.Pair.rescale_site _root_.OAI.NumberTheory.ExtendedRiemannHypothesis.Pair.siteLinear_apply _root_.OAI.NumberTheory.ExtendedRiemannHypothesis.Pair.smul_apply _root_.OAI.NumberTheory.ExtendedRiemannHypothesis.Pair.smul_site _root_.OAI.NumberTheory.ExtendedRiemannHypothesis.Pair.sub_apply _root_.OAI.NumberTheory.ExtendedRiemannHypothesis.Pair.sub_site _root_.OAI.NumberTheory.ExtendedRiemannHypothesis.Pair.sum_apply _root_.OAI.NumberTheory.ExtendedRiemannHypothesis.Pair.sum_site _root_.OAI.NumberTheory.ExtendedRiemannHypothesis.Pair.zero_apply _root_.OAI.NumberTheory.ExtendedRiemannHypothesis.Pair.zero_site _root_.OAI.NumberTheory.ExtendedRiemannHypothesis.Profile.add_apply _root_.OAI.NumberTheory.ExtendedRiemannHypothesis.Profile.finset_inf'_apply _root_.OAI.NumberTheory.ExtendedRiemannHypothesis.Profile.inf_apply _root_.OAI.NumberTheory.ExtendedRiemannHypothesis.Profile.sup_apply _root_.OAI.NumberTheory.ExtendedRiemannHypothesis.Profile.toPL_apply _root_.OAI.NumberTheory.ExtendedRiemannHypothesis.Profile.zero_apply _root_.OAI.NumberTheory.ExtendedRiemannHypothesis.SeriesBlocks.renameEquiv_C _root_.OAI.NumberTheory.ExtendedRiemannHypothesis.SeriesBlocks.renameEquiv_X _root_.OAI.NumberTheory.ExtendedRiemannHypothesis.View.rel_read _root_.OAI.NumberTheory.ExtendedRiemannHypothesis.View.rel_withLows
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

/-!
# Angular clock coordinates

Clock frame for a high-seed summand (geometry `ClockTriple`).
* `ell P` measures the vertical displacement from the slope of the bit sector in
  units of the gap between bit and anchor sectors.
* `lag t P` is `P 0 - t * ell P`. Thus, in the region `ell > 0`, the sign of
  `lag t` expresses time `(P 0)/(ell P)` compared to `t`.

Time is only needed near the path from the anchor to an endpoint. We restrict time to
`[L,H] = [1 - 1/q, 1 + 3/q]`, and later use a grid on that interval for fan splits.
This simpler time assignment (only bin times are used, no global Lipschitz clock
required) will suffice also in Peel.
-/

noncomputable section

open OAI.NumberTheory.Transcendence.Tensor (Plane)
open scoped RealInnerProductSpace

namespace OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Geometry

variable (p : Params)

/-- Lower end of the clock interval. -/
def L : ℝ := 1 - ρ p

/-- Upper end of the clock interval. -/
def H : ℝ := 1 + 3 * ρ p

/-- Grid resolution and one-step slack. -/
def δ : ℝ := p.a / 100

namespace Frame

variable {p} (c : Frame p)

/-- The other coordinate vector defining the clock `s / ℓ`. -/
def normal : Plane :=
  c.gap⁻¹ • (EuclideanSpace.single 1 1 - c.Ix.hi • axis)

/-- Normal representing the lag functional. -/
def normalLag (t : ℝ) : Plane := axis - t • c.normal

/-- Coordinate adapted to the slope gap. -/
def ell (P : Plane) : ℝ := ⟪c.normal, P⟫

/-- Linear functional comparing angular time to `t`. -/
def lag (t : ℝ) (P : Plane) : ℝ := P 0 - t * c.ell P

lemma normal_1 : c.normal 1 = c.gap⁻¹ := by
  simp [normal]

@[reducible] noncomputable def ec76579_4939_1_0 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 47024) (nat_lit 1)

@[reducible] noncomputable def ec76579_4939_1_1 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 32) (nat_lit 1)

@[reducible] noncomputable def ec76579_4939_1_2 :
    Real → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 8) (nat_lit 1) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 8) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 8) (nat_lit 1)) :=
  @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 8) (nat_lit 1)

@[reducible] noncomputable def ec76579_4939_1_4 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 8) (nat_lit 1)

@[reducible] noncomputable def ec76579_4939_1_5 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 3400) (nat_lit 1)

@[reducible] noncomputable def ec76579_4939_1_7 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 16) (nat_lit 1)

@[reducible] noncomputable def ec76579_4939_1_13 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 35760) (nat_lit 1)

@[reducible] noncomputable def ec76579_4939_1_15 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 20) (nat_lit 1)

@[reducible] noncomputable def ec76579_4939_1_16 :
    Real → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 12) (nat_lit 1) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 12) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 12) (nat_lit 1)) :=
  @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 12) (nat_lit 1)

@[reducible] noncomputable def ec76579_4939_1_17 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 12) (nat_lit 1)

@[reducible] noncomputable def ec76579_4939_1_18 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 52) (nat_lit 1)

@[reducible] noncomputable def ec76579_4939_1_20 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 4004) (nat_lit 1)

@[reducible] noncomputable def ec76579_4939_1_21 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 4) (nat_lit 1)

@[reducible] noncomputable def ec76579_4939_1_23 :
    Real :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Rules.Scale.K Bool.true (nat_lit 125) (nat_lit 1)

@[reducible] noncomputable def ec76579_4939_1_25 :
    Real :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Rules.Scale.K Bool.true (nat_lit 1000) (nat_lit 1)

@[reducible] noncomputable def ec76579_4939_1_27 :
    Real :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Rules.Scale.K Bool.true (nat_lit 2) (nat_lit 1)

@[reducible] noncomputable def ec76579_4939_1_28 :
    Real :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Rules.Scale.K Bool.true (nat_lit 5) (nat_lit 1)

@[reducible] noncomputable def ec76579_4939_1_34 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 32) ec76579_4939_1_1

@[reducible] noncomputable def ec76579_4939_1_36 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 20) ec76579_4939_1_15

@[reducible] noncomputable def ec76579_4939_1_38 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 52) ec76579_4939_1_18

@[reducible] noncomputable def ec76579_4939_1_40 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 12) ec76579_4939_1_17

@[reducible] noncomputable def ec76579_4939_1_41 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 8) ec76579_4939_1_4

@[reducible] noncomputable def ec76579_4939_1_43 :
    Real → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 12) ec76579_4939_1_17 → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 12) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 12) ec76579_4939_1_17) :=
  @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 12) ec76579_4939_1_17

@[reducible] noncomputable def ec76579_4939_1_44 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 16) ec76579_4939_1_7

@[reducible] noncomputable def ec76579_4939_1_45 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 4004) ec76579_4939_1_20

@[reducible] noncomputable def ec76579_4939_1_48 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 47024) ec76579_4939_1_0

@[reducible] noncomputable def ec76579_4939_1_49 :
    Real → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 8) ec76579_4939_1_4 → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 8) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 8) ec76579_4939_1_4) :=
  @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 8) ec76579_4939_1_4

@[reducible] noncomputable def ec76579_4939_1_51 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 35760) ec76579_4939_1_13

@[reducible] noncomputable def ec76579_4939_1_52 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 3400) ec76579_4939_1_5

@[reducible] noncomputable def ec76579_4939_1_81 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 12) ec76579_4939_1_40

@[reducible] noncomputable def ec76579_4939_1_82 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 35760) ec76579_4939_1_51

@[reducible] noncomputable def ec76579_4939_1_85 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 32) ec76579_4939_1_34

@[reducible] noncomputable def ec76579_4939_1_92 :
    OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 8) ec76579_4939_1_41 → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 8) ec76579_4939_1_41

@[reducible] noncomputable def ec76579_4939_1_94 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 47024) ec76579_4939_1_48

@[reducible] noncomputable def ec76579_4939_1_95 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 20) ec76579_4939_1_36

@[reducible] noncomputable def ec76579_4939_1_97 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 52) ec76579_4939_1_38

@[reducible] noncomputable def ec76579_4939_1_110 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 47024) ec76579_4939_1_94

@[reducible] noncomputable def ec76579_4939_1_118 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 35760) ec76579_4939_1_82

@[reducible] noncomputable def ec76579_4939_1_125 :
    OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 16) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 16) (nat_lit 1)) :=
  @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 16) (nat_lit 1) ec76579_4939_1_23 (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.nil (nat_lit 16))

@[reducible] noncomputable def ec76579_4939_1_126 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 32) ec76579_4939_1_85

@[reducible] noncomputable def ec76579_4939_1_127 :
    OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 20) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 20) (nat_lit 1)) :=
  @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 20) (nat_lit 1) ec76579_4939_1_25 (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.nil (nat_lit 20))

@[reducible] noncomputable def ec76579_4939_1_130 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 52) ec76579_4939_1_97

@[reducible] noncomputable def ec76579_4939_1_137 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 52) ec76579_4939_1_130

@[reducible] noncomputable def ec76579_4939_1_138 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 47024) ec76579_4939_1_110

@[reducible] noncomputable def ec76579_4939_1_143 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 32) ec76579_4939_1_126

@[reducible] noncomputable def ec76579_4939_1_145 :
    OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 4004) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 4004) (nat_lit 1)) :=
  @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 4004) (nat_lit 1) ec76579_4939_1_54 (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.nil (nat_lit 4004))

@[reducible] noncomputable def ec76579_4939_1_148 :
    OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 47024) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 47024) (nat_lit 1)) :=
  @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 47024) (nat_lit 1) ec76579_4939_1_54 (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.nil (nat_lit 47024))

@[reducible] noncomputable def ec76579_4939_1_151 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 35760) ec76579_4939_1_118

@[reducible] noncomputable def ec76579_4939_1_154 :
    OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 35760) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 35760) (nat_lit 1)) :=
  @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 35760) (nat_lit 1) ec76579_4939_1_54 (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.nil (nat_lit 35760))

@[reducible] noncomputable def ec76579_4939_1_169 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 52) ec76579_4939_1_137

@[reducible] noncomputable def ec76579_4939_1_172 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 35760) ec76579_4939_1_151

@[reducible] noncomputable def ec76579_4939_1_173 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 47024) ec76579_4939_1_138

@[reducible] noncomputable def ec76579_4939_1_186 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 52) ec76579_4939_1_169

@[reducible] noncomputable def ec76579_4939_1_188 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 47024) ec76579_4939_1_173

@[reducible] noncomputable def ec76579_4939_1_192 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 35760) ec76579_4939_1_172

@[reducible] noncomputable def ec76579_4939_1_199 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 35760) ec76579_4939_1_192

@[reducible] noncomputable def ec76579_4939_1_202 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 47024) ec76579_4939_1_188

@[reducible] noncomputable def ec76579_4939_1_206 :
    OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 16) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 16) ec76579_4939_1_7) :=
  @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 16) ec76579_4939_1_7 ec76579_4939_1_28 ec76579_4939_1_125

@[reducible] noncomputable def ec76579_4939_1_208 :
    OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 20) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 20) ec76579_4939_1_15) :=
  @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 20) ec76579_4939_1_15 ec76579_4939_1_27 ec76579_4939_1_127

@[reducible] noncomputable def ec76579_4939_1_209 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 47024) ec76579_4939_1_202

@[reducible] noncomputable def ec76579_4939_1_212 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 35760) ec76579_4939_1_199

@[reducible] noncomputable def ec76579_4939_1_223 :
    Real :=
  @OfNat.ofNat Real (nat_lit 1000) (@instOfNatAtLeastTwo Real (nat_lit 1000) Real.instNatCast (@Nat.instAtLeastTwoHAddOfNat (@OfNat.ofNat Nat (nat_lit 999) (instOfNatNat (nat_lit 999))) (@Nat.instNeZeroSucc (@OfNat.ofNat Nat (nat_lit 998) (instOfNatNat (nat_lit 998))))))

@[reducible] noncomputable def ec76579_4939_1_228 :
    Fin ec76579_4939_1_35 :=
  @ec76579_4939_1_91 (nat_lit 0) (@ec76579_4939_1_165 (nat_lit 0))

@[reducible] noncomputable def ec76579_4939_1_229 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 35760) ec76579_4939_1_212

@[reducible] noncomputable def ec76579_4939_1_231 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 47024) ec76579_4939_1_209

@[reducible] noncomputable def ec76579_4939_1_232 :
    Real :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.true (@OfNat.ofNat Real (nat_lit 2) (@instOfNatAtLeastTwo Real (nat_lit 2) Real.instNatCast (@Nat.instAtLeastTwoHAddOfNat ec76579_4939_1_50 (@Nat.instNeZeroSucc (@OfNat.ofNat Nat (nat_lit 0) (instOfNatNat (nat_lit 0)))))))

@[reducible] noncomputable def ec76579_4939_1_233 :
    Real :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.true ec76579_4939_1_223

@[reducible] noncomputable def ec76579_4939_1_238 :
    OAI.NumberTheory.Transcendence.Tensor.Plane → Fin ec76579_4939_1_35 → Real :=
  fun (P : OAI.NumberTheory.Transcendence.Tensor.Plane) ↦ @WithLp.ofLp ec76579_4939_1_159 (Fin ec76579_4939_1_35 → Real) P

@[reducible] noncomputable def ec76579_4939_1_245 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 47024) ec76579_4939_1_231

@[reducible] noncomputable def ec76579_4939_1_247 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 35760) ec76579_4939_1_229

@[reducible] noncomputable def ec76579_4939_1_249 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 47024) ec76579_4939_1_245

@[reducible] noncomputable def ec76579_4939_1_250 :
    OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 16) ec76579_4939_1_44 ec76579_4939_1_206

@[reducible] noncomputable def ec76579_4939_1_257 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 35760) ec76579_4939_1_247

@[reducible] noncomputable def ec76579_4939_1_258 :
    OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 3400) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 3400) (nat_lit 1)) :=
  @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 3400) (nat_lit 1) ec76579_4939_1_232 (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.nil (nat_lit 3400))

@[reducible] noncomputable def ec76579_4939_1_267 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 47024) ec76579_4939_1_249

@[reducible] noncomputable def ec76579_4939_1_268 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 35760) ec76579_4939_1_257

@[reducible] noncomputable def ec76579_4939_1_270 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 47024) ec76579_4939_1_267

@[reducible] noncomputable def ec76579_4939_1_271 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 35760) ec76579_4939_1_268

@[reducible] noncomputable def ec76579_4939_1_276 :
    OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 20) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 20) ec76579_4939_1_36) :=
  @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 20) ec76579_4939_1_36 ec76579_4939_1_23 ec76579_4939_1_208

@[reducible] noncomputable def ec76579_4939_1_277 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 35760) ec76579_4939_1_271

@[reducible] noncomputable def ec76579_4939_1_278 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 47024) ec76579_4939_1_270

@[reducible] noncomputable def ec76579_4939_1_280 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 47024) ec76579_4939_1_278

@[reducible] noncomputable def ec76579_4939_1_281 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 35760) ec76579_4939_1_277

@[reducible] noncomputable def ec76579_4939_1_284 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 35760) ec76579_4939_1_281

@[reducible] noncomputable def ec76579_4939_1_285 :
    OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 4004) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 4004) ec76579_4939_1_20) :=
  @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 4004) ec76579_4939_1_20 ec76579_4939_1_223 ec76579_4939_1_145

@[reducible] noncomputable def ec76579_4939_1_286 :
    OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 3400) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 3400) ec76579_4939_1_5) :=
  @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 3400) ec76579_4939_1_5 ec76579_4939_1_28 ec76579_4939_1_258

@[reducible] noncomputable def ec76579_4939_1_287 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 47024) ec76579_4939_1_280

@[reducible] noncomputable def ec76579_4939_1_288 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 35760) ec76579_4939_1_284

@[reducible] noncomputable def ec76579_4939_1_290 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 47024) ec76579_4939_1_287

@[reducible] noncomputable def ec76579_4939_1_301 :
    OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 20) ec76579_4939_1_95 ec76579_4939_1_276

@[reducible] noncomputable def ec76579_4939_1_306 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 47024) ec76579_4939_1_290

@[reducible] noncomputable def ec76579_4939_1_316 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 47024) ec76579_4939_1_306

@[reducible] noncomputable def ec76579_4939_1_317 :
    OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 3400) ec76579_4939_1_52 ec76579_4939_1_286

@[reducible] noncomputable def ec76579_4939_1_322 :
    OAI.NumberTheory.Transcendence.Tensor.Plane → Real :=
  fun (P : OAI.NumberTheory.Transcendence.Tensor.Plane) ↦ ec76579_4939_1_238 P ec76579_4939_1_226

@[reducible] noncomputable def ec76579_4939_1_325 :
    OAI.NumberTheory.Transcendence.Tensor.Plane → Real :=
  fun (P : OAI.NumberTheory.Transcendence.Tensor.Plane) ↦ ec76579_4939_1_238 P ec76579_4939_1_228

@[reducible] noncomputable def ec76579_4939_1_326 :
    OAI.NumberTheory.Transcendence.Tensor.Plane → Real :=
  fun (P : OAI.NumberTheory.Transcendence.Tensor.Plane) ↦ @Norm.norm OAI.NumberTheory.Transcendence.Tensor.Plane (@PiLp.instNorm ec76579_4939_1_159 (Fin ec76579_4939_1_35) (fun (x : Fin ec76579_4939_1_35) ↦ Real) (Fin.fintype ec76579_4939_1_35) fun (i : Fin ec76579_4939_1_35) ↦ Real.norm) P

@[reducible] noncomputable def ec76579_4939_1_327 :
    OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 4004) ec76579_4939_1_45 ec76579_4939_1_285

@[reducible] noncomputable def ec76579_4939_1_329 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 47024) ec76579_4939_1_316

@[reducible] noncomputable def ec76579_4939_1_330 :
    OAI.NumberTheory.Transcendence.Tensor.Plane → Real :=
  fun (P : OAI.NumberTheory.Transcendence.Tensor.Plane) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg (ec76579_4939_1_326 P)

@[reducible] noncomputable def ec76579_4939_1_333 :
    OAI.NumberTheory.Transcendence.Tensor.Plane → Real :=
  fun (P : OAI.NumberTheory.Transcendence.Tensor.Plane) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.true (ec76579_4939_1_322 P)

@[reducible] noncomputable def ec76579_4939_1_334 :
    OAI.NumberTheory.Transcendence.Tensor.Plane → Real :=
  fun (P : OAI.NumberTheory.Transcendence.Tensor.Plane) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.true (ec76579_4939_1_326 P)

@[reducible] noncomputable def ec76579_4939_1_335 :
    OAI.NumberTheory.Transcendence.Tensor.Plane → Real :=
  fun (P : OAI.NumberTheory.Transcendence.Tensor.Plane) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.true (ec76579_4939_1_325 P)

@[reducible] noncomputable def ec76579_4939_1_342 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 47024) ec76579_4939_1_329

@[reducible] noncomputable def ec76579_4939_1_344 :
    OAI.NumberTheory.Transcendence.Tensor.Plane → Real :=
  fun (P : OAI.NumberTheory.Transcendence.Tensor.Plane) ↦ ec76579_4939_1_29 (ec76579_4939_1_325 P)

@[reducible] noncomputable def ec76579_4939_1_345 :
    OAI.NumberTheory.Transcendence.Tensor.Plane → Real :=
  fun (P : OAI.NumberTheory.Transcendence.Tensor.Plane) ↦ ec76579_4939_1_29 (ec76579_4939_1_326 P)

@[reducible] noncomputable def ec76579_4939_1_346 :
    OAI.NumberTheory.Transcendence.Tensor.Plane → Real :=
  fun (P : OAI.NumberTheory.Transcendence.Tensor.Plane) ↦ ec76579_4939_1_29 (ec76579_4939_1_322 P)

@[reducible] noncomputable def ec76579_4939_1_350 :
    OAI.NumberTheory.Transcendence.Tensor.Plane → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 8) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 8) (nat_lit 1)) :=
  fun (P : OAI.NumberTheory.Transcendence.Tensor.Plane) ↦ ec76579_4939_1_2 (ec76579_4939_1_322 P) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.nil (nat_lit 8))

@[reducible] noncomputable def ec76579_4939_1_351 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 47024) ec76579_4939_1_342

@[reducible] noncomputable def ec76579_4939_1_353 :
    OAI.NumberTheory.Transcendence.Tensor.Plane → Real :=
  fun (P : OAI.NumberTheory.Transcendence.Tensor.Plane) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.true (ec76579_4939_1_344 P)

@[reducible] noncomputable def ec76579_4939_1_355 :
    OAI.NumberTheory.Transcendence.Tensor.Plane → Real :=
  fun (P : OAI.NumberTheory.Transcendence.Tensor.Plane) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.true (ec76579_4939_1_346 P)

@[reducible] noncomputable def ec76579_4939_1_377 :
    OAI.NumberTheory.Transcendence.Tensor.Plane → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 8) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 8) (nat_lit 1)) :=
  fun (P : OAI.NumberTheory.Transcendence.Tensor.Plane) ↦ ec76579_4939_1_2 (ec76579_4939_1_345 P) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.nil (nat_lit 8))

@[reducible] noncomputable def ec76579_4939_1_383 :
    (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params) → OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Geometry.Frame p → OAI.NumberTheory.Transcendence.Tensor.Plane → Real :=
  fun (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params) (c : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Geometry.Frame p) (P : OAI.NumberTheory.Transcendence.Tensor.Plane) ↦ ec76579_4939_1_84 (ec76579_4939_1_24 p c) (ec76579_4939_1_325 P)

@[reducible] noncomputable def ec76579_4939_1_394 :
    (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params) → OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Geometry.Frame p → OAI.NumberTheory.Transcendence.Tensor.Plane → Real :=
  fun (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params) (c : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Geometry.Frame p) (P : OAI.NumberTheory.Transcendence.Tensor.Plane) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg (ec76579_4939_1_383 p c P)

@[reducible] noncomputable def ec76579_4939_1_398 :
    (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params) → OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Geometry.Frame p → OAI.NumberTheory.Transcendence.Tensor.Plane → Real :=
  fun (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params) (c : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Geometry.Frame p) (P : OAI.NumberTheory.Transcendence.Tensor.Plane) ↦ ec76579_4939_1_171 p c (ec76579_4939_1_322 P)

@[reducible] noncomputable def ec76579_4939_1_399 :
    (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params) → OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Geometry.Frame p → OAI.NumberTheory.Transcendence.Tensor.Plane → Real :=
  fun (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params) (c : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Geometry.Frame p) (P : OAI.NumberTheory.Transcendence.Tensor.Plane) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.true (ec76579_4939_1_383 p c P)

@[reducible] noncomputable def ec76579_4939_1_405 :
    (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params) → OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Geometry.Frame p → OAI.NumberTheory.Transcendence.Tensor.Plane → Real :=
  fun (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params) (c : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Geometry.Frame p) (P : OAI.NumberTheory.Transcendence.Tensor.Plane) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg (ec76579_4939_1_398 p c P)

@[reducible] noncomputable def ec76579_4939_1_410 :
    (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params) → OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Geometry.Frame p → OAI.NumberTheory.Transcendence.Tensor.Plane → Real :=
  fun (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params) (c : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Geometry.Frame p) (P : OAI.NumberTheory.Transcendence.Tensor.Plane) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.true (ec76579_4939_1_398 p c P)

@[reducible] noncomputable def ec76579_4939_1_412 :
    (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params) → OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Geometry.Frame p → OAI.NumberTheory.Transcendence.Tensor.Plane → Real :=
  fun (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params) (c : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Geometry.Frame p) (P : OAI.NumberTheory.Transcendence.Tensor.Plane) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale (nat_lit 2) (ec76579_4939_1_398 p c P)

@[reducible] noncomputable def ec76579_4939_1_413 :
    (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params) → OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Geometry.Frame p → OAI.NumberTheory.Transcendence.Tensor.Plane → Real :=
  fun (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params) (c : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Geometry.Frame p) (P : OAI.NumberTheory.Transcendence.Tensor.Plane) ↦ ec76579_4939_1_29 (ec76579_4939_1_383 p c P)

@[reducible] noncomputable def ec76579_4939_1_419 :
    (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params) → OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Geometry.Frame p → OAI.NumberTheory.Transcendence.Tensor.Plane → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 12) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 12) (nat_lit 1)) :=
  fun (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params) (c : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Geometry.Frame p) (P : OAI.NumberTheory.Transcendence.Tensor.Plane) ↦ ec76579_4939_1_16 (ec76579_4939_1_383 p c P) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.nil (nat_lit 12))

@[reducible] noncomputable def ec76579_4939_1_420 :
    (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params) → OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Geometry.Frame p → OAI.NumberTheory.Transcendence.Tensor.Plane → Real :=
  fun (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params) (c : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Geometry.Frame p) (P : OAI.NumberTheory.Transcendence.Tensor.Plane) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale (nat_lit 2) (ec76579_4939_1_405 p c P)

@[reducible] noncomputable def ec76579_4939_1_421 :
    (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params) → OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Geometry.Frame p → OAI.NumberTheory.Transcendence.Tensor.Plane → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 8) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 8) (nat_lit 1)) :=
  fun (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params) (c : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Geometry.Frame p) (P : OAI.NumberTheory.Transcendence.Tensor.Plane) ↦ ec76579_4939_1_2 (ec76579_4939_1_383 p c P) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.nil (nat_lit 8))

@[reducible] noncomputable def ec76579_4939_1_424 :
    (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params) → OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Geometry.Frame p → OAI.NumberTheory.Transcendence.Tensor.Plane → Real :=
  fun (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params) (c : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Geometry.Frame p) (P : OAI.NumberTheory.Transcendence.Tensor.Plane) ↦ ec76579_4939_1_29 (ec76579_4939_1_398 p c P)

@[reducible] noncomputable def ec76579_4939_1_427 :
    (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params) → OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Geometry.Frame p → OAI.NumberTheory.Transcendence.Tensor.Plane → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 12) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 12) (nat_lit 1)) :=
  fun (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params) (c : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Geometry.Frame p) (P : OAI.NumberTheory.Transcendence.Tensor.Plane) ↦ ec76579_4939_1_16 (ec76579_4939_1_398 p c P) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.nil (nat_lit 12))

@[reducible] noncomputable def ec76579_4939_1_443 :
    (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params) → OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Geometry.Frame p → OAI.NumberTheory.Transcendence.Tensor.Plane → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 8) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 8) (nat_lit 1)) :=
  fun (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params) (c : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Geometry.Frame p) (P : OAI.NumberTheory.Transcendence.Tensor.Plane) ↦ ec76579_4939_1_2 (ec76579_4939_1_424 p c P) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.nil (nat_lit 8))

@[reducible] noncomputable def ec76579_4939_1_449 :
    OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params → OAI.NumberTheory.Transcendence.Tensor.Plane → Real :=
  fun (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params) (P : OAI.NumberTheory.Transcendence.Tensor.Plane) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.add (ec76579_4939_1_236 p) (ec76579_4939_1_334 P)

@[reducible] noncomputable def ec76579_4939_1_451 :
    (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params) → OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Geometry.Frame p → OAI.NumberTheory.Transcendence.Tensor.Plane → Real :=
  fun (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params) (c : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Geometry.Frame p) (P : OAI.NumberTheory.Transcendence.Tensor.Plane) ↦ ec76579_4939_1_171 p c (ec76579_4939_1_383 p c P)

@[reducible] noncomputable def ec76579_4939_1_454 :
    (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params) → OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Geometry.Frame p → OAI.NumberTheory.Transcendence.Tensor.Plane → Real :=
  fun (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params) (c : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Geometry.Frame p) (P : OAI.NumberTheory.Transcendence.Tensor.Plane) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg (ec76579_4939_1_451 p c P)

@[reducible] noncomputable def ec76579_4939_1_459 :
    (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params) → OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Geometry.Frame p → OAI.NumberTheory.Transcendence.Tensor.Plane → Real :=
  fun (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params) (c : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Geometry.Frame p) (P : OAI.NumberTheory.Transcendence.Tensor.Plane) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.true (ec76579_4939_1_451 p c P)

@[reducible] noncomputable def ec76579_4939_1_460 :
    OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params → OAI.NumberTheory.Transcendence.Tensor.Plane → Real :=
  fun (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params) (P : OAI.NumberTheory.Transcendence.Tensor.Plane) ↦ ec76579_4939_1_84 (ec76579_4939_1_213 p) (ec76579_4939_1_326 P)

@[reducible] noncomputable def ec76579_4939_1_462 :
    OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params → OAI.NumberTheory.Transcendence.Tensor.Plane → Real → Prop :=
  fun (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params) (P : OAI.NumberTheory.Transcendence.Tensor.Plane) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.le (ec76579_4939_1_460 p P)

@[reducible] noncomputable def ec76579_4939_1_468 :
    (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params) → OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Geometry.Frame p → OAI.NumberTheory.Transcendence.Tensor.Plane → Real :=
  fun (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params) (c : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Geometry.Frame p) (P : OAI.NumberTheory.Transcendence.Tensor.Plane) ↦ ec76579_4939_1_29 (ec76579_4939_1_451 p c P)

@[reducible] noncomputable def ec76579_4939_1_469 :
    OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params → OAI.NumberTheory.Transcendence.Tensor.Plane → Real :=
  fun (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params) (P : OAI.NumberTheory.Transcendence.Tensor.Plane) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.true (ec76579_4939_1_460 p P)

@[reducible] noncomputable def ec76579_4939_1_478 :
    OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params → OAI.NumberTheory.Transcendence.Tensor.Plane → Real :=
  fun (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params) (P : OAI.NumberTheory.Transcendence.Tensor.Plane) ↦ ec76579_4939_1_29 (ec76579_4939_1_460 p P)

@[reducible] noncomputable def ec76579_4939_1_482 :
    (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params) → OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Geometry.Frame p → OAI.NumberTheory.Transcendence.Tensor.Plane → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 35760) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 35760) ec76579_4939_1_13) :=
  fun (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params) (c : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Geometry.Frame p) (P : OAI.NumberTheory.Transcendence.Tensor.Plane) ↦ @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 35760) ec76579_4939_1_13 (ec76579_4939_1_410 p c P) ec76579_4939_1_154

@[reducible] noncomputable def ec76579_4939_1_504 :
    OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params → OAI.NumberTheory.Transcendence.Tensor.Plane → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 47024) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 47024) ec76579_4939_1_0) :=
  fun (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params) (P : OAI.NumberTheory.Transcendence.Tensor.Plane) ↦ @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 47024) ec76579_4939_1_0 (ec76579_4939_1_469 p P) ec76579_4939_1_148

@[reducible] noncomputable def ec76579_4939_1_522 :
    (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params) → OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Geometry.Frame p → OAI.NumberTheory.Transcendence.Tensor.Plane → Real :=
  fun (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params) (c : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Geometry.Frame p) (P : OAI.NumberTheory.Transcendence.Tensor.Plane) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.add (ec76579_4939_1_322 P) (ec76579_4939_1_394 p c P)

@[reducible] noncomputable def ec76579_4939_1_523 :
    OAI.NumberTheory.Transcendence.Tensor.Plane → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 8) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 8) ec76579_4939_1_4) :=
  fun (P : OAI.NumberTheory.Transcendence.Tensor.Plane) ↦ ec76579_4939_1_49 (ec76579_4939_1_346 P) (ec76579_4939_1_350 P)

@[reducible] noncomputable def ec76579_4939_1_524 :
    OAI.NumberTheory.Transcendence.Tensor.Plane → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 8) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 8) ec76579_4939_1_4) :=
  fun (P : OAI.NumberTheory.Transcendence.Tensor.Plane) ↦ ec76579_4939_1_49 (ec76579_4939_1_326 P) (ec76579_4939_1_377 P)

@[reducible] noncomputable def ec76579_4939_1_526 :
    (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params) → OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Geometry.Frame p → OAI.NumberTheory.Transcendence.Tensor.Plane → Real :=
  fun (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params) (c : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Geometry.Frame p) (P : OAI.NumberTheory.Transcendence.Tensor.Plane) ↦ @HSub.hSub Real Real Real (@instHSub Real Real.instSub) (ec76579_4939_1_322 P) (ec76579_4939_1_383 p c P)

@[reducible] noncomputable def ec76579_4939_1_530 :
    OAI.NumberTheory.Transcendence.Tensor.Plane → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env :=
  fun (P : OAI.NumberTheory.Transcendence.Tensor.Plane) ↦ ec76579_4939_1_92 (ec76579_4939_1_523 P)

@[reducible] noncomputable def ec76579_4939_1_534 :
    OAI.NumberTheory.Transcendence.Tensor.Plane → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env :=
  fun (P : OAI.NumberTheory.Transcendence.Tensor.Plane) ↦ ec76579_4939_1_92 (ec76579_4939_1_524 P)

@[reducible] noncomputable def ec76579_4939_1_545 :
    (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params) → OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Geometry.Frame p → OAI.NumberTheory.Transcendence.Tensor.Plane → Real → Real :=
  fun (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params) (c : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Geometry.Frame p) (P : OAI.NumberTheory.Transcendence.Tensor.Plane) ↦ ec76579_4939_1_84 (ec76579_4939_1_526 p c P)

@[reducible] noncomputable def ec76579_4939_1_554 :
    (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params) → OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Geometry.Frame p → OAI.NumberTheory.Transcendence.Tensor.Plane → Real :=
  fun (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params) (c : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Geometry.Frame p) (P : OAI.NumberTheory.Transcendence.Tensor.Plane) ↦ ec76579_4939_1_545 p c P (ec76579_4939_1_61 p c)

@[reducible] noncomputable def ec76579_4939_1_555 :
    (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params) → OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Geometry.Frame p → OAI.NumberTheory.Transcendence.Tensor.Plane → Real :=
  fun (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params) (c : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Geometry.Frame p) (P : OAI.NumberTheory.Transcendence.Tensor.Plane) ↦ ec76579_4939_1_545 p c P ec76579_4939_1_54

@[reducible] noncomputable def ec76579_4939_1_557 :
    (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params) → OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Geometry.Frame p → OAI.NumberTheory.Transcendence.Tensor.Plane → Real :=
  fun (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params) (c : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Geometry.Frame p) (P : OAI.NumberTheory.Transcendence.Tensor.Plane) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg (ec76579_4939_1_554 p c P)

@[reducible] noncomputable def ec76579_4939_1_561 :
    (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params) → OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Geometry.Frame p → OAI.NumberTheory.Transcendence.Tensor.Plane → Real :=
  fun (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params) (c : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Geometry.Frame p) (P : OAI.NumberTheory.Transcendence.Tensor.Plane) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.true (ec76579_4939_1_554 p c P)

@[reducible] noncomputable def ec76579_4939_1_564 :
    (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params) → OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Geometry.Frame p → OAI.NumberTheory.Transcendence.Tensor.Plane → Real :=
  fun (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params) (c : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Geometry.Frame p) (P : OAI.NumberTheory.Transcendence.Tensor.Plane) ↦ ec76579_4939_1_29 (@HDiv.hDiv Real Real Real (@instHDiv Real (@DivInvMonoid.toDiv Real Real.instDivInvMonoid)) (ec76579_4939_1_526 p c P) (ec76579_4939_1_22 p c))

@[reducible] noncomputable def ec76579_4939_1_567 :
    (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params) → OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Geometry.Frame p → OAI.NumberTheory.Transcendence.Tensor.Plane → Real :=
  fun (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params) (c : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Geometry.Frame p) (P : OAI.NumberTheory.Transcendence.Tensor.Plane) ↦ ec76579_4939_1_29 (ec76579_4939_1_554 p c P)

@[reducible] noncomputable def ec76579_4939_1_571 :
    (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params) → OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Geometry.Frame p → OAI.NumberTheory.Transcendence.Tensor.Plane → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 4) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 4) (nat_lit 1)) :=
  fun (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params) (c : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Geometry.Frame p) (P : OAI.NumberTheory.Transcendence.Tensor.Plane) ↦ @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 4) (nat_lit 1) (ec76579_4939_1_554 p c P) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.nil (nat_lit 4))

@[reducible] noncomputable def ec76579_4939_1_572 :
    (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params) → OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Geometry.Frame p → OAI.NumberTheory.Transcendence.Tensor.Plane → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 8) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 8) ec76579_4939_1_4) :=
  fun (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params) (c : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Geometry.Frame p) (P : OAI.NumberTheory.Transcendence.Tensor.Plane) ↦ ec76579_4939_1_49 (ec76579_4939_1_413 p c P) (ec76579_4939_1_421 p c P)

@[reducible] noncomputable def ec76579_4939_1_573 :
    (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params) → OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Geometry.Frame p → OAI.NumberTheory.Transcendence.Tensor.Plane → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 8) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 8) (nat_lit 1)) :=
  fun (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params) (c : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Geometry.Frame p) (P : OAI.NumberTheory.Transcendence.Tensor.Plane) ↦ ec76579_4939_1_2 (ec76579_4939_1_554 p c P) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.nil (nat_lit 8))

@[reducible] noncomputable def ec76579_4939_1_574 :
    (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params) → OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Geometry.Frame p → OAI.NumberTheory.Transcendence.Tensor.Plane → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 52) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 52) (nat_lit 1)) :=
  fun (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params) (c : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Geometry.Frame p) (P : OAI.NumberTheory.Transcendence.Tensor.Plane) ↦ @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 52) (nat_lit 1) (ec76579_4939_1_554 p c P) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.nil (nat_lit 52))

@[reducible] noncomputable def ec76579_4939_1_575 :
    (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params) → OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Geometry.Frame p → OAI.NumberTheory.Transcendence.Tensor.Plane → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 32) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 32) (nat_lit 1)) :=
  fun (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params) (c : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Geometry.Frame p) (P : OAI.NumberTheory.Transcendence.Tensor.Plane) ↦ @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 32) (nat_lit 1) (ec76579_4939_1_554 p c P) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.nil (nat_lit 32))

@[reducible] noncomputable def ec76579_4939_1_577 :
    (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params) → OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Geometry.Frame p → OAI.NumberTheory.Transcendence.Tensor.Plane → Real :=
  fun (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params) (c : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Geometry.Frame p) (P : OAI.NumberTheory.Transcendence.Tensor.Plane) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.true (ec76579_4939_1_567 p c P)

@[reducible] noncomputable def ec76579_4939_1_580 :
    (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params) → OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Geometry.Frame p → OAI.NumberTheory.Transcendence.Tensor.Plane → Real :=
  fun (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params) (c : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Geometry.Frame p) (P : OAI.NumberTheory.Transcendence.Tensor.Plane) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.add (ec76579_4939_1_398 p c P) (ec76579_4939_1_454 p c P)

@[reducible] noncomputable def ec76579_4939_1_582 :
    (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params) → OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Geometry.Frame p → OAI.NumberTheory.Transcendence.Tensor.Plane → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 8) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 8) ec76579_4939_1_4) :=
  fun (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params) (c : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Geometry.Frame p) (P : OAI.NumberTheory.Transcendence.Tensor.Plane) ↦ ec76579_4939_1_49 (ec76579_4939_1_398 p c P) (ec76579_4939_1_443 p c P)

@[reducible] noncomputable def ec76579_4939_1_585 :
    (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params) → OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Geometry.Frame p → OAI.NumberTheory.Transcendence.Tensor.Plane → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env :=
  fun (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params) (c : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Geometry.Frame p) (P : OAI.NumberTheory.Transcendence.Tensor.Plane) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 4) ec76579_4939_1_21 (ec76579_4939_1_571 p c P)

@[reducible] noncomputable def ec76579_4939_1_592 :
    (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params) → OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Geometry.Frame p → OAI.NumberTheory.Transcendence.Tensor.Plane → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env :=
  fun (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params) (c : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Geometry.Frame p) (P : OAI.NumberTheory.Transcendence.Tensor.Plane) ↦ ec76579_4939_1_92 (ec76579_4939_1_572 p c P)

@[reducible] noncomputable def ec76579_4939_1_599 :
    (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params) → OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Geometry.Frame p → OAI.NumberTheory.Transcendence.Tensor.Plane → Real :=
  fun (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params) (c : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Geometry.Frame p) (P : OAI.NumberTheory.Transcendence.Tensor.Plane) ↦ ec76579_4939_1_545 p c P (ec76579_4939_1_219 p c)

@[reducible] noncomputable def ec76579_4939_1_605 :
    (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params) → OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Geometry.Frame p → OAI.NumberTheory.Transcendence.Tensor.Plane → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env :=
  fun (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params) (c : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Geometry.Frame p) (P : OAI.NumberTheory.Transcendence.Tensor.Plane) ↦ ec76579_4939_1_92 (ec76579_4939_1_582 p c P)

@[reducible] noncomputable def ec76579_4939_1_613 :
    (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params) → OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Geometry.Frame p → OAI.NumberTheory.Transcendence.Tensor.Plane → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 12) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 12) ec76579_4939_1_17) :=
  fun (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params) (c : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Geometry.Frame p) (P : OAI.NumberTheory.Transcendence.Tensor.Plane) ↦ ec76579_4939_1_43 (ec76579_4939_1_460 p P) (ec76579_4939_1_427 p c P)

@[reducible] noncomputable def ec76579_4939_1_629 :
    (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params) → OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Geometry.Frame p → OAI.NumberTheory.Transcendence.Tensor.Plane → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env :=
  fun (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params) (c : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Geometry.Frame p) (P : OAI.NumberTheory.Transcendence.Tensor.Plane) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 12) ec76579_4939_1_40 (ec76579_4939_1_613 p c P)

@[reducible] noncomputable def ec76579_4939_1_644 :
    (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params) → OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Geometry.Frame p → OAI.NumberTheory.Transcendence.Tensor.Plane → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 35760) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 35760) ec76579_4939_1_51) :=
  fun (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params) (c : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Geometry.Frame p) (P : OAI.NumberTheory.Transcendence.Tensor.Plane) ↦ @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 35760) ec76579_4939_1_51 (ec76579_4939_1_469 p P) (ec76579_4939_1_482 p c P)

@[reducible] noncomputable def ec76579_4939_1_652 :
    (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params) → OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Geometry.Frame p → OAI.NumberTheory.Transcendence.Tensor.Plane → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 47024) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 47024) ec76579_4939_1_48) :=
  fun (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params) (c : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Geometry.Frame p) (P : OAI.NumberTheory.Transcendence.Tensor.Plane) ↦ @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 47024) ec76579_4939_1_48 (ec76579_4939_1_459 p c P) (ec76579_4939_1_504 p P)

@[reducible] noncomputable def ec76579_4939_1_657 :
    (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params) → OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Geometry.Frame p → OAI.NumberTheory.Transcendence.Tensor.Plane → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 12) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 12) ec76579_4939_1_17) :=
  fun (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params) (c : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Geometry.Frame p) (P : OAI.NumberTheory.Transcendence.Tensor.Plane) ↦ ec76579_4939_1_43 (ec76579_4939_1_526 p c P) (ec76579_4939_1_419 p c P)

@[reducible] noncomputable def ec76579_4939_1_675 :
    (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params) → OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Geometry.Frame p → OAI.NumberTheory.Transcendence.Tensor.Plane → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 35760) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 35760) ec76579_4939_1_82) :=
  fun (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params) (c : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Geometry.Frame p) (P : OAI.NumberTheory.Transcendence.Tensor.Plane) ↦ @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 35760) ec76579_4939_1_82 ec76579_4939_1_232 (ec76579_4939_1_644 p c P)

@[reducible] noncomputable def ec76579_4939_1_682 :
    (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params) → OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Geometry.Frame p → OAI.NumberTheory.Transcendence.Tensor.Plane → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 47024) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 47024) ec76579_4939_1_94) :=
  fun (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params) (c : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Geometry.Frame p) (P : OAI.NumberTheory.Transcendence.Tensor.Plane) ↦ @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 47024) ec76579_4939_1_94 ec76579_4939_1_232 (ec76579_4939_1_652 p c P)

@[reducible] noncomputable def ec76579_4939_1_686 :
    (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params) → OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Geometry.Frame p → OAI.NumberTheory.Transcendence.Tensor.Plane → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 35760) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 35760) ec76579_4939_1_118) :=
  fun (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params) (c : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Geometry.Frame p) (P : OAI.NumberTheory.Transcendence.Tensor.Plane) ↦ @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 35760) ec76579_4939_1_118 (ec76579_4939_1_236 p) (ec76579_4939_1_675 p c P)

@[reducible] noncomputable def ec76579_4939_1_687 :
    (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params) → OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Geometry.Frame p → OAI.NumberTheory.Transcendence.Tensor.Plane → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 12) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 12) ec76579_4939_1_40) :=
  fun (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params) (c : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Geometry.Frame p) (P : OAI.NumberTheory.Transcendence.Tensor.Plane) ↦ @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 12) ec76579_4939_1_40 (ec76579_4939_1_322 P) (ec76579_4939_1_657 p c P)

@[reducible] noncomputable def ec76579_4939_1_693 :
    (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params) → OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Geometry.Frame p → OAI.NumberTheory.Transcendence.Tensor.Plane → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 47024) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 47024) ec76579_4939_1_110) :=
  fun (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params) (c : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Geometry.Frame p) (P : OAI.NumberTheory.Transcendence.Tensor.Plane) ↦ @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 47024) ec76579_4939_1_110 (ec76579_4939_1_236 p) (ec76579_4939_1_682 p c P)

@[reducible] noncomputable def ec76579_4939_1_697 :
    (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params) → OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Geometry.Frame p → OAI.NumberTheory.Transcendence.Tensor.Plane → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env :=
  fun (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params) (c : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Geometry.Frame p) (P : OAI.NumberTheory.Transcendence.Tensor.Plane) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 12) ec76579_4939_1_81 (ec76579_4939_1_687 p c P)

@[reducible] noncomputable def ec76579_4939_1_706 :
    (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params) → OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Geometry.Frame p → OAI.NumberTheory.Transcendence.Tensor.Plane → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 32) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 32) ec76579_4939_1_1) :=
  fun (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params) (c : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Geometry.Frame p) (P : OAI.NumberTheory.Transcendence.Tensor.Plane) ↦ @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 32) ec76579_4939_1_1 (ec76579_4939_1_567 p c P) (ec76579_4939_1_575 p c P)

@[reducible] noncomputable def ec76579_4939_1_707 :
    (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params) → OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Geometry.Frame p → OAI.NumberTheory.Transcendence.Tensor.Plane → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 52) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 52) ec76579_4939_1_18) :=
  fun (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params) (c : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Geometry.Frame p) (P : OAI.NumberTheory.Transcendence.Tensor.Plane) ↦ @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 52) ec76579_4939_1_18 (ec76579_4939_1_567 p c P) (ec76579_4939_1_574 p c P)

@[reducible] noncomputable def ec76579_4939_1_708 :
    (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params) → OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Geometry.Frame p → OAI.NumberTheory.Transcendence.Tensor.Plane → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 8) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 8) ec76579_4939_1_4) :=
  fun (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params) (c : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Geometry.Frame p) (P : OAI.NumberTheory.Transcendence.Tensor.Plane) ↦ ec76579_4939_1_49 (ec76579_4939_1_567 p c P) (ec76579_4939_1_573 p c P)

@[reducible] noncomputable def ec76579_4939_1_710 :
    (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params) → OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Geometry.Frame p → OAI.NumberTheory.Transcendence.Tensor.Plane → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env :=
  fun (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params) (c : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Geometry.Frame p) (P : OAI.NumberTheory.Transcendence.Tensor.Plane) ↦ ec76579_4939_1_92 (ec76579_4939_1_708 p c P)

@[reducible] noncomputable def ec76579_4939_1_717 :
    (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params) → OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Geometry.Frame p → OAI.NumberTheory.Transcendence.Tensor.Plane → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 35760) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 35760) ec76579_4939_1_151) :=
  fun (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params) (c : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Geometry.Frame p) (P : OAI.NumberTheory.Transcendence.Tensor.Plane) ↦ @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 35760) ec76579_4939_1_151 (ec76579_4939_1_334 P) (ec76579_4939_1_686 p c P)

@[reducible] noncomputable def ec76579_4939_1_722 :
    (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params) → OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Geometry.Frame p → OAI.NumberTheory.Transcendence.Tensor.Plane → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 47024) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 47024) ec76579_4939_1_138) :=
  fun (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params) (c : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Geometry.Frame p) (P : OAI.NumberTheory.Transcendence.Tensor.Plane) ↦ @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 47024) ec76579_4939_1_138 (ec76579_4939_1_334 P) (ec76579_4939_1_693 p c P)

@[reducible] noncomputable def ec76579_4939_1_725 :
    (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params) → OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Geometry.Frame p → OAI.NumberTheory.Transcendence.Tensor.Plane → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 35760) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 35760) ec76579_4939_1_172) :=
  fun (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params) (c : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Geometry.Frame p) (P : OAI.NumberTheory.Transcendence.Tensor.Plane) ↦ @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 35760) ec76579_4939_1_172 ec76579_4939_1_233 (ec76579_4939_1_717 p c P)

@[reducible] noncomputable def ec76579_4939_1_727 :
    (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params) → OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Geometry.Frame p → OAI.NumberTheory.Transcendence.Tensor.Plane → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 32) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 32) ec76579_4939_1_34) :=
  fun (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params) (c : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Geometry.Frame p) (P : OAI.NumberTheory.Transcendence.Tensor.Plane) ↦ @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 32) ec76579_4939_1_34 (ec76579_4939_1_398 p c P) (ec76579_4939_1_706 p c P)

@[reducible] noncomputable def ec76579_4939_1_732 :
    (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params) → OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Geometry.Frame p → OAI.NumberTheory.Transcendence.Tensor.Plane → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 47024) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 47024) ec76579_4939_1_173) :=
  fun (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params) (c : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Geometry.Frame p) (P : OAI.NumberTheory.Transcendence.Tensor.Plane) ↦ @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 47024) ec76579_4939_1_173 ec76579_4939_1_233 (ec76579_4939_1_722 p c P)

@[reducible] noncomputable def ec76579_4939_1_733 :
    (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params) → OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Geometry.Frame p → OAI.NumberTheory.Transcendence.Tensor.Plane → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 52) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 52) ec76579_4939_1_38) :=
  fun (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params) (c : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Geometry.Frame p) (P : OAI.NumberTheory.Transcendence.Tensor.Plane) ↦ @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 52) ec76579_4939_1_38 (ec76579_4939_1_468 p c P) (ec76579_4939_1_707 p c P)

@[reducible] noncomputable def ec76579_4939_1_734 :
    (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params) → OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Geometry.Frame p → OAI.NumberTheory.Transcendence.Tensor.Plane → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 35760) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 35760) ec76579_4939_1_192) :=
  fun (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params) (c : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Geometry.Frame p) (P : OAI.NumberTheory.Transcendence.Tensor.Plane) ↦ @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 35760) ec76579_4939_1_192 ec76579_4939_1_25 (ec76579_4939_1_725 p c P)

@[reducible] noncomputable def ec76579_4939_1_735 :
    (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params) → OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Geometry.Frame p → OAI.NumberTheory.Transcendence.Tensor.Plane → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 47024) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 47024) ec76579_4939_1_188) :=
  fun (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params) (c : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Geometry.Frame p) (P : OAI.NumberTheory.Transcendence.Tensor.Plane) ↦ @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 47024) ec76579_4939_1_188 ec76579_4939_1_25 (ec76579_4939_1_732 p c P)

@[reducible] noncomputable def ec76579_4939_1_737 :
    (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params) → OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Geometry.Frame p → OAI.NumberTheory.Transcendence.Tensor.Plane → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 35760) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 35760) ec76579_4939_1_199) :=
  fun (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params) (c : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Geometry.Frame p) (P : OAI.NumberTheory.Transcendence.Tensor.Plane) ↦ @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 35760) ec76579_4939_1_199 ec76579_4939_1_27 (ec76579_4939_1_734 p c P)

@[reducible] noncomputable def ec76579_4939_1_739 :
    (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params) → OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Geometry.Frame p → OAI.NumberTheory.Transcendence.Tensor.Plane → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 47024) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 47024) ec76579_4939_1_202) :=
  fun (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params) (c : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Geometry.Frame p) (P : OAI.NumberTheory.Transcendence.Tensor.Plane) ↦ @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 47024) ec76579_4939_1_202 ec76579_4939_1_27 (ec76579_4939_1_735 p c P)

@[reducible] noncomputable def ec76579_4939_1_742 :
    (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params) → OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Geometry.Frame p → OAI.NumberTheory.Transcendence.Tensor.Plane → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 35760) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 35760) ec76579_4939_1_212) :=
  fun (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params) (c : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Geometry.Frame p) (P : OAI.NumberTheory.Transcendence.Tensor.Plane) ↦ @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 35760) ec76579_4939_1_212 ec76579_4939_1_23 (ec76579_4939_1_737 p c P)

@[reducible] noncomputable def ec76579_4939_1_743 :
    (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params) → OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Geometry.Frame p → OAI.NumberTheory.Transcendence.Tensor.Plane → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 32) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 32) ec76579_4939_1_85) :=
  fun (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params) (c : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Geometry.Frame p) (P : OAI.NumberTheory.Transcendence.Tensor.Plane) ↦ @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 32) ec76579_4939_1_85 (ec76579_4939_1_451 p c P) (ec76579_4939_1_727 p c P)

@[reducible] noncomputable def ec76579_4939_1_745 :
    (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params) → OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Geometry.Frame p → OAI.NumberTheory.Transcendence.Tensor.Plane → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 35760) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 35760) ec76579_4939_1_229) :=
  fun (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params) (c : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Geometry.Frame p) (P : OAI.NumberTheory.Transcendence.Tensor.Plane) ↦ @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 35760) ec76579_4939_1_229 ec76579_4939_1_28 (ec76579_4939_1_742 p c P)

@[reducible] noncomputable def ec76579_4939_1_746 :
    (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params) → OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Geometry.Frame p → OAI.NumberTheory.Transcendence.Tensor.Plane → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 52) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 52) ec76579_4939_1_97) :=
  fun (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params) (c : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Geometry.Frame p) (P : OAI.NumberTheory.Transcendence.Tensor.Plane) ↦ @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 52) ec76579_4939_1_97 (ec76579_4939_1_478 p P) (ec76579_4939_1_733 p c P)

@[reducible] noncomputable def ec76579_4939_1_752 :
    (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params) → OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Geometry.Frame p → OAI.NumberTheory.Transcendence.Tensor.Plane → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 35760) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 35760) ec76579_4939_1_247) :=
  fun (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params) (c : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Geometry.Frame p) (P : OAI.NumberTheory.Transcendence.Tensor.Plane) ↦ @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 35760) ec76579_4939_1_247 (ec76579_4939_1_102 p c) (ec76579_4939_1_745 p c P)

@[reducible] noncomputable def ec76579_4939_1_756 :
    (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params) → OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Geometry.Frame p → OAI.NumberTheory.Transcendence.Tensor.Plane → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 32) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 32) ec76579_4939_1_126) :=
  fun (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params) (c : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Geometry.Frame p) (P : OAI.NumberTheory.Transcendence.Tensor.Plane) ↦ @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 32) ec76579_4939_1_126 (ec76579_4939_1_460 p P) (ec76579_4939_1_743 p c P)

@[reducible] noncomputable def ec76579_4939_1_757 :
    (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params) → OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Geometry.Frame p → OAI.NumberTheory.Transcendence.Tensor.Plane → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 35760) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 35760) ec76579_4939_1_257) :=
  fun (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params) (c : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Geometry.Frame p) (P : OAI.NumberTheory.Transcendence.Tensor.Plane) ↦ @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 35760) ec76579_4939_1_257 (ec76579_4939_1_26 p) (ec76579_4939_1_752 p c P)

@[reducible] noncomputable def ec76579_4939_1_758 :
    (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params) → OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Geometry.Frame p → OAI.NumberTheory.Transcendence.Tensor.Plane → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 52) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 52) ec76579_4939_1_130) :=
  fun (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params) (c : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Geometry.Frame p) (P : OAI.NumberTheory.Transcendence.Tensor.Plane) ↦ @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 52) ec76579_4939_1_130 (ec76579_4939_1_398 p c P) (ec76579_4939_1_746 p c P)

@[reducible] noncomputable def ec76579_4939_1_760 :
    (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params) → OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Geometry.Frame p → OAI.NumberTheory.Transcendence.Tensor.Plane → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env :=
  fun (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params) (c : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Geometry.Frame p) (P : OAI.NumberTheory.Transcendence.Tensor.Plane) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 32) ec76579_4939_1_143 (ec76579_4939_1_756 p c P)

@[reducible] noncomputable def ec76579_4939_1_774 :
    (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params) → OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Geometry.Frame p → OAI.NumberTheory.Transcendence.Tensor.Plane → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 47024) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 47024) ec76579_4939_1_209) :=
  fun (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params) (c : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Geometry.Frame p) (P : OAI.NumberTheory.Transcendence.Tensor.Plane) ↦ @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 47024) ec76579_4939_1_209 (ec76579_4939_1_561 p c P) (ec76579_4939_1_739 p c P)

@[reducible] noncomputable def ec76579_4939_1_775 :
    (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params) → OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Geometry.Frame p → OAI.NumberTheory.Transcendence.Tensor.Plane → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 35760) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 35760) ec76579_4939_1_268) :=
  fun (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params) (c : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Geometry.Frame p) (P : OAI.NumberTheory.Transcendence.Tensor.Plane) ↦ @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 35760) ec76579_4939_1_268 (ec76579_4939_1_47 p c) (ec76579_4939_1_757 p c P)

@[reducible] noncomputable def ec76579_4939_1_779 :
    (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params) → OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Geometry.Frame p → OAI.NumberTheory.Transcendence.Tensor.Plane → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 47024) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 47024) ec76579_4939_1_231) :=
  fun (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params) (c : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Geometry.Frame p) (P : OAI.NumberTheory.Transcendence.Tensor.Plane) ↦ @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 47024) ec76579_4939_1_231 ec76579_4939_1_23 (ec76579_4939_1_774 p c P)

@[reducible] noncomputable def ec76579_4939_1_780 :
    (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params) → OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Geometry.Frame p → OAI.NumberTheory.Transcendence.Tensor.Plane → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 52) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 52) ec76579_4939_1_137) :=
  fun (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params) (c : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Geometry.Frame p) (P : OAI.NumberTheory.Transcendence.Tensor.Plane) ↦ @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 52) ec76579_4939_1_137 (ec76579_4939_1_451 p c P) (ec76579_4939_1_758 p c P)

@[reducible] noncomputable def ec76579_4939_1_781 :
    (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params) → OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Geometry.Frame p → OAI.NumberTheory.Transcendence.Tensor.Plane → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 35760) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 35760) ec76579_4939_1_271) :=
  fun (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params) (c : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Geometry.Frame p) (P : OAI.NumberTheory.Transcendence.Tensor.Plane) ↦ @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 35760) ec76579_4939_1_271 (ec76579_4939_1_225 p) (ec76579_4939_1_775 p c P)

@[reducible] noncomputable def ec76579_4939_1_782 :
    (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params) → OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Geometry.Frame p → OAI.NumberTheory.Transcendence.Tensor.Plane → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 47024) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 47024) ec76579_4939_1_245) :=
  fun (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params) (c : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Geometry.Frame p) (P : OAI.NumberTheory.Transcendence.Tensor.Plane) ↦ @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 47024) ec76579_4939_1_245 ec76579_4939_1_28 (ec76579_4939_1_779 p c P)

@[reducible] noncomputable def ec76579_4939_1_785 :
    (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params) → OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Geometry.Frame p → OAI.NumberTheory.Transcendence.Tensor.Plane → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 47024) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 47024) ec76579_4939_1_249) :=
  fun (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params) (c : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Geometry.Frame p) (P : OAI.NumberTheory.Transcendence.Tensor.Plane) ↦ @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 47024) ec76579_4939_1_249 (ec76579_4939_1_102 p c) (ec76579_4939_1_782 p c P)

@[reducible] noncomputable def ec76579_4939_1_786 :
    (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params) → OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Geometry.Frame p → OAI.NumberTheory.Transcendence.Tensor.Plane → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 35760) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 35760) ec76579_4939_1_277) :=
  fun (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params) (c : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Geometry.Frame p) (P : OAI.NumberTheory.Transcendence.Tensor.Plane) ↦ @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 35760) ec76579_4939_1_277 (ec76579_4939_1_90 p) (ec76579_4939_1_781 p c P)

@[reducible] noncomputable def ec76579_4939_1_790 :
    (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params) → OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Geometry.Frame p → OAI.NumberTheory.Transcendence.Tensor.Plane → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 52) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 52) ec76579_4939_1_169) :=
  fun (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params) (c : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Geometry.Frame p) (P : OAI.NumberTheory.Transcendence.Tensor.Plane) ↦ @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 52) ec76579_4939_1_169 (ec76579_4939_1_460 p P) (ec76579_4939_1_780 p c P)

@[reducible] noncomputable def ec76579_4939_1_793 :
    (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params) → OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Geometry.Frame p → OAI.NumberTheory.Transcendence.Tensor.Plane → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env :=
  fun (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params) (c : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Geometry.Frame p) (P : OAI.NumberTheory.Transcendence.Tensor.Plane) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 52) ec76579_4939_1_186 (ec76579_4939_1_790 p c P)

@[reducible] noncomputable def ec76579_4939_1_811 :
    (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params) → OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Geometry.Frame p → OAI.NumberTheory.Transcendence.Tensor.Plane → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 35760) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 35760) ec76579_4939_1_281) :=
  fun (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params) (c : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Geometry.Frame p) (P : OAI.NumberTheory.Transcendence.Tensor.Plane) ↦ @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 35760) ec76579_4939_1_281 (ec76579_4939_1_355 P) (ec76579_4939_1_786 p c P)

@[reducible] noncomputable def ec76579_4939_1_816 :
    (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params) → OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Geometry.Frame p → OAI.NumberTheory.Transcendence.Tensor.Plane → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 47024) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 47024) ec76579_4939_1_267) :=
  fun (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params) (c : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Geometry.Frame p) (P : OAI.NumberTheory.Transcendence.Tensor.Plane) ↦ @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 47024) ec76579_4939_1_267 (ec76579_4939_1_577 p c P) (ec76579_4939_1_785 p c P)

@[reducible] noncomputable def ec76579_4939_1_818 :
    (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params) → OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Geometry.Frame p → OAI.NumberTheory.Transcendence.Tensor.Plane → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 35760) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 35760) ec76579_4939_1_284) :=
  fun (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params) (c : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Geometry.Frame p) (P : OAI.NumberTheory.Transcendence.Tensor.Plane) ↦ @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 35760) ec76579_4939_1_284 (ec76579_4939_1_333 P) (ec76579_4939_1_811 p c P)

@[reducible] noncomputable def ec76579_4939_1_820 :
    (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params) → OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Geometry.Frame p → OAI.NumberTheory.Transcendence.Tensor.Plane → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 47024) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 47024) ec76579_4939_1_270) :=
  fun (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params) (c : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Geometry.Frame p) (P : OAI.NumberTheory.Transcendence.Tensor.Plane) ↦ @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 47024) ec76579_4939_1_270 (ec76579_4939_1_26 p) (ec76579_4939_1_816 p c P)

@[reducible] noncomputable def ec76579_4939_1_821 :
    (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params) → OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Geometry.Frame p → OAI.NumberTheory.Transcendence.Tensor.Plane → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env :=
  fun (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params) (c : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Geometry.Frame p) (P : OAI.NumberTheory.Transcendence.Tensor.Plane) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 35760) ec76579_4939_1_288 (ec76579_4939_1_818 p c P)

@[reducible] noncomputable def ec76579_4939_1_835 :
    (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params) → OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Geometry.Frame p → OAI.NumberTheory.Transcendence.Tensor.Plane → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 47024) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 47024) ec76579_4939_1_278) :=
  fun (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params) (c : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Geometry.Frame p) (P : OAI.NumberTheory.Transcendence.Tensor.Plane) ↦ @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 47024) ec76579_4939_1_278 (ec76579_4939_1_134 p c) (ec76579_4939_1_820 p c P)

@[reducible] noncomputable def ec76579_4939_1_836 :
    (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params) → OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Geometry.Frame p → OAI.NumberTheory.Transcendence.Tensor.Plane → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 47024) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 47024) ec76579_4939_1_280) :=
  fun (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params) (c : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Geometry.Frame p) (P : OAI.NumberTheory.Transcendence.Tensor.Plane) ↦ @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 47024) ec76579_4939_1_280 (ec76579_4939_1_60 p c) (ec76579_4939_1_835 p c P)

@[reducible] noncomputable def ec76579_4939_1_837 :
    (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params) → OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Geometry.Frame p → OAI.NumberTheory.Transcendence.Tensor.Plane → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 47024) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 47024) ec76579_4939_1_287) :=
  fun (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params) (c : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Geometry.Frame p) (P : OAI.NumberTheory.Transcendence.Tensor.Plane) ↦ @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 47024) ec76579_4939_1_287 (ec76579_4939_1_225 p) (ec76579_4939_1_836 p c P)

@[reducible] noncomputable def ec76579_4939_1_842 :
    (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params) → OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Geometry.Frame p → OAI.NumberTheory.Transcendence.Tensor.Plane → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 47024) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 47024) ec76579_4939_1_290) :=
  fun (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params) (c : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Geometry.Frame p) (P : OAI.NumberTheory.Transcendence.Tensor.Plane) ↦ @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 47024) ec76579_4939_1_290 (ec76579_4939_1_47 p c) (ec76579_4939_1_837 p c P)

@[reducible] noncomputable def ec76579_4939_1_844 :
    (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params) → OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Geometry.Frame p → OAI.NumberTheory.Transcendence.Tensor.Plane → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 47024) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 47024) ec76579_4939_1_306) :=
  fun (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params) (c : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Geometry.Frame p) (P : OAI.NumberTheory.Transcendence.Tensor.Plane) ↦ @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 47024) ec76579_4939_1_306 (ec76579_4939_1_90 p) (ec76579_4939_1_842 p c P)

@[reducible] noncomputable def ec76579_4939_1_850 :
    (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params) → OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Geometry.Frame p → OAI.NumberTheory.Transcendence.Tensor.Plane → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 47024) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 47024) ec76579_4939_1_316) :=
  fun (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params) (c : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Geometry.Frame p) (P : OAI.NumberTheory.Transcendence.Tensor.Plane) ↦ @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 47024) ec76579_4939_1_316 (ec76579_4939_1_353 P) (ec76579_4939_1_844 p c P)

@[reducible] noncomputable def ec76579_4939_1_855 :
    (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params) → OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Geometry.Frame p → OAI.NumberTheory.Transcendence.Tensor.Plane → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 47024) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 47024) ec76579_4939_1_329) :=
  fun (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params) (c : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Geometry.Frame p) (P : OAI.NumberTheory.Transcendence.Tensor.Plane) ↦ @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 47024) ec76579_4939_1_329 (ec76579_4939_1_399 p c P) (ec76579_4939_1_850 p c P)

@[reducible] noncomputable def ec76579_4939_1_860 :
    (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params) → OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Geometry.Frame p → OAI.NumberTheory.Transcendence.Tensor.Plane → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 47024) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 47024) ec76579_4939_1_342) :=
  fun (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params) (c : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Geometry.Frame p) (P : OAI.NumberTheory.Transcendence.Tensor.Plane) ↦ @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 47024) ec76579_4939_1_342 (ec76579_4939_1_335 P) (ec76579_4939_1_855 p c P)

@[reducible] noncomputable def ec76579_4939_1_864 :
    (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params) → OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Geometry.Frame p → OAI.NumberTheory.Transcendence.Tensor.Plane → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env :=
  fun (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params) (c : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Geometry.Frame p) (P : OAI.NumberTheory.Transcendence.Tensor.Plane) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 47024) ec76579_4939_1_351 (ec76579_4939_1_860 p c P)

@[reducible] noncomputable def ec76579_4939_1_1274 :
    OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params → OAI.NumberTheory.Transcendence.Tensor.Plane → Real → Prop :=
  fun (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params) (P : OAI.NumberTheory.Transcendence.Tensor.Plane) ↦ ec76579_4939_1_462 p P

@[reducible] noncomputable def ec76579_4939_1_1276 :
    (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params) → OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Geometry.Frame p → Real :=
  fun (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params) (c : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Geometry.Frame p) ↦ ec76579_4939_1_61 p c

@[reducible] noncomputable def ec76579_4939_1_1277 :
    OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params → OAI.NumberTheory.Transcendence.Tensor.Plane → Real :=
  fun (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params) (P : OAI.NumberTheory.Transcendence.Tensor.Plane) ↦ ec76579_4939_1_478 p P

@[reducible] noncomputable def ec76579_4939_1_1278 :
    (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params) → OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Geometry.Frame p → Real :=
  fun (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params) (c : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Geometry.Frame p) ↦ ec76579_4939_1_22 p c

@[reducible] noncomputable def ec76579_4939_1_1280 :
    OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params → OAI.NumberTheory.Transcendence.Tensor.Plane → Real :=
  fun (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params) (P : OAI.NumberTheory.Transcendence.Tensor.Plane) ↦ ec76579_4939_1_460 p P

@[reducible] noncomputable def ec76579_4939_1_1285 :
    (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params) → OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Geometry.Frame p → OAI.NumberTheory.Transcendence.Tensor.Plane → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env :=
  fun (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params) (c : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Geometry.Frame p) (P : OAI.NumberTheory.Transcendence.Tensor.Plane) ↦ ec76579_4939_1_605 p c P

@[reducible] noncomputable def ec76579_4939_1_1291 :
    (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params) → OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Geometry.Frame p → OAI.NumberTheory.Transcendence.Tensor.Plane → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env :=
  fun (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params) (c : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Geometry.Frame p) (P : OAI.NumberTheory.Transcendence.Tensor.Plane) ↦ ec76579_4939_1_697 p c P

@[reducible] noncomputable def ec76579_4939_1_1308 :
    (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params) → OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Geometry.Frame p → OAI.NumberTheory.Transcendence.Tensor.Plane → Real :=
  fun (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params) (c : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Geometry.Frame p) (P : OAI.NumberTheory.Transcendence.Tensor.Plane) ↦ ec76579_4939_1_554 p c P

@[reducible] noncomputable def ec76579_4939_1_1317 :
    (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params) → OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Geometry.Frame p → OAI.NumberTheory.Transcendence.Tensor.Plane → Real :=
  fun (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params) (c : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Geometry.Frame p) (P : OAI.NumberTheory.Transcendence.Tensor.Plane) ↦ ec76579_4939_1_454 p c P

@[reducible] noncomputable def ec76579_4939_1_1319 :
    (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params) → OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Geometry.Frame p → OAI.NumberTheory.Transcendence.Tensor.Plane → Real :=
  fun (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params) (c : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Geometry.Frame p) (P : OAI.NumberTheory.Transcendence.Tensor.Plane) ↦ ec76579_4939_1_522 p c P

@[reducible] noncomputable def ec76579_4939_1_1321 :
    (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params) → OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Geometry.Frame p → OAI.NumberTheory.Transcendence.Tensor.Plane → Real :=
  fun (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params) (c : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Geometry.Frame p) (P : OAI.NumberTheory.Transcendence.Tensor.Plane) ↦ ec76579_4939_1_567 p c P

@[reducible] noncomputable def ec76579_4939_1_1335 :
    (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params) → OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Geometry.Frame p → OAI.NumberTheory.Transcendence.Tensor.Plane → Real :=
  fun (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params) (c : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Geometry.Frame p) (P : OAI.NumberTheory.Transcendence.Tensor.Plane) ↦ ec76579_4939_1_420 p c P

@[reducible] noncomputable def ec76579_4939_1_1339 :
    (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params) → OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Geometry.Frame p → OAI.NumberTheory.Transcendence.Tensor.Plane → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 52) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 52) ec76579_4939_1_38) :=
  fun (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params) (c : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Geometry.Frame p) (P : OAI.NumberTheory.Transcendence.Tensor.Plane) ↦ ec76579_4939_1_733 p c P

@[reducible] noncomputable def ec76579_4939_1_1340 :
    (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params) → OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Geometry.Frame p → OAI.NumberTheory.Transcendence.Tensor.Plane → Real :=
  fun (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params) (c : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Geometry.Frame p) (P : OAI.NumberTheory.Transcendence.Tensor.Plane) ↦ ec76579_4939_1_413 p c P

@[reducible] noncomputable def ec76579_4939_1_1342 :
    (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params) → OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Geometry.Frame p → OAI.NumberTheory.Transcendence.Tensor.Plane → Real :=
  fun (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params) (c : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Geometry.Frame p) (P : OAI.NumberTheory.Transcendence.Tensor.Plane) ↦ ec76579_4939_1_557 p c P

@[reducible] noncomputable def ec76579_4939_1_1345 :
    (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params) → OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Geometry.Frame p → OAI.NumberTheory.Transcendence.Tensor.Plane → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env :=
  fun (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params) (c : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Geometry.Frame p) (P : OAI.NumberTheory.Transcendence.Tensor.Plane) ↦ ec76579_4939_1_629 p c P

@[reducible] noncomputable def ec76579_4939_1_1346 :
    (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params) → OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Geometry.Frame p → OAI.NumberTheory.Transcendence.Tensor.Plane → Real :=
  fun (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params) (c : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Geometry.Frame p) (P : OAI.NumberTheory.Transcendence.Tensor.Plane) ↦ ec76579_4939_1_383 p c P

@[reducible] noncomputable def ec76579_4939_1_1347 :
    (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params) → OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Geometry.Frame p → OAI.NumberTheory.Transcendence.Tensor.Plane → Real :=
  fun (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params) (c : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Geometry.Frame p) (P : OAI.NumberTheory.Transcendence.Tensor.Plane) ↦ ec76579_4939_1_424 p c P

@[reducible] noncomputable def ec76579_4939_1_1348 :
    (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params) → OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Geometry.Frame p → OAI.NumberTheory.Transcendence.Tensor.Plane → Real :=
  fun (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params) (c : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Geometry.Frame p) (P : OAI.NumberTheory.Transcendence.Tensor.Plane) ↦ ec76579_4939_1_451 p c P

@[reducible] noncomputable def ec76579_4939_1_1349 :
    (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params) → OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Geometry.Frame p → OAI.NumberTheory.Transcendence.Tensor.Plane → Real :=
  fun (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params) (c : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Geometry.Frame p) (P : OAI.NumberTheory.Transcendence.Tensor.Plane) ↦ ec76579_4939_1_398 p c P

@[reducible] noncomputable def ec76579_4939_1_1381 :
    (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params) → OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Geometry.Frame p → OAI.NumberTheory.Transcendence.Tensor.Plane → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env :=
  fun (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params) (c : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Geometry.Frame p) (P : OAI.NumberTheory.Transcendence.Tensor.Plane) ↦ ec76579_4939_1_585 p c P

@[reducible] noncomputable def ec76579_4939_1_1382 :
    (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params) → OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Geometry.Frame p → OAI.NumberTheory.Transcendence.Tensor.Plane → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env :=
  fun (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params) (c : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Geometry.Frame p) (P : OAI.NumberTheory.Transcendence.Tensor.Plane) ↦ ec76579_4939_1_592 p c P

@[reducible] noncomputable def ec76579_4939_1_1388 :
    (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params) → OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Geometry.Frame p → OAI.NumberTheory.Transcendence.Tensor.Plane → Real :=
  fun (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params) (c : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Geometry.Frame p) (P : OAI.NumberTheory.Transcendence.Tensor.Plane) ↦ ec76579_4939_1_526 p c P

@[reducible] noncomputable def ec76579_4939_1_1391 :
    (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params) → OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Geometry.Frame p → OAI.NumberTheory.Transcendence.Tensor.Plane → Real :=
  fun (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params) (c : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Geometry.Frame p) (P : OAI.NumberTheory.Transcendence.Tensor.Plane) ↦ ec76579_4939_1_412 p c P

@[reducible] noncomputable def ec76579_4939_1_1395 :
    (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params) → OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Geometry.Frame p → OAI.NumberTheory.Transcendence.Tensor.Plane → Real :=
  fun (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params) (c : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Geometry.Frame p) (P : OAI.NumberTheory.Transcendence.Tensor.Plane) ↦ ec76579_4939_1_468 p c P

@[reducible] noncomputable def ec76579_4939_1_1398 :
    (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params) → OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Geometry.Frame p → OAI.NumberTheory.Transcendence.Tensor.Plane → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 8) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 8) (nat_lit 1)) :=
  fun (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params) (c : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Geometry.Frame p) (P : OAI.NumberTheory.Transcendence.Tensor.Plane) ↦ ec76579_4939_1_443 p c P

@[reducible] noncomputable def ec76579_4939_1_1401 :
    (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params) → OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Geometry.Frame p → OAI.NumberTheory.Transcendence.Tensor.Plane → Real :=
  fun (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params) (c : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Geometry.Frame p) (P : OAI.NumberTheory.Transcendence.Tensor.Plane) ↦ ec76579_4939_1_394 p c P

@[reducible] noncomputable def ec76579_4939_1_1403 :
    (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params) → OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Geometry.Frame p → OAI.NumberTheory.Transcendence.Tensor.Plane → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 4) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 4) (nat_lit 1)) :=
  fun (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params) (c : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Geometry.Frame p) (P : OAI.NumberTheory.Transcendence.Tensor.Plane) ↦ ec76579_4939_1_571 p c P

@[reducible] noncomputable def ec76579_4939_1_1404 :
    (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params) → OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Geometry.Frame p → OAI.NumberTheory.Transcendence.Tensor.Plane → Real :=
  fun (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params) (c : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Geometry.Frame p) (P : OAI.NumberTheory.Transcendence.Tensor.Plane) ↦ ec76579_4939_1_405 p c P

@[reducible] noncomputable def ec76579_4939_1_1421 :
    OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params → OAI.NumberTheory.Transcendence.Tensor.Plane → Real :=
  fun (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params) (P : OAI.NumberTheory.Transcendence.Tensor.Plane) ↦ ec76579_4939_1_1277 p P

@[reducible] noncomputable def ec76579_4939_1_1424 :
    OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params → OAI.NumberTheory.Transcendence.Tensor.Plane → Real :=
  fun (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params) (P : OAI.NumberTheory.Transcendence.Tensor.Plane) ↦ ec76579_4939_1_1280 p P

@[reducible] noncomputable def ec76579_4939_1_1425 :
    (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params) → OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Geometry.Frame p → Real :=
  fun (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params) (c : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Geometry.Frame p) ↦ ec76579_4939_1_1278 p c

@[reducible] noncomputable def ec76579_4939_1_1426 :
    (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params) → OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Geometry.Frame p → Real :=
  fun (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params) (c : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Geometry.Frame p) ↦ ec76579_4939_1_1276 p c

@[reducible] noncomputable def ec76579_4939_1_1430 :
    (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params) → OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Geometry.Frame p → OAI.NumberTheory.Transcendence.Tensor.Plane → Real :=
  fun (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params) (c : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Geometry.Frame p) (P : OAI.NumberTheory.Transcendence.Tensor.Plane) ↦ ec76579_4939_1_1317 p c P

@[reducible] noncomputable def ec76579_4939_1_1435 :
    (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params) → OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Geometry.Frame p → OAI.NumberTheory.Transcendence.Tensor.Plane → Real :=
  fun (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params) (c : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Geometry.Frame p) (P : OAI.NumberTheory.Transcendence.Tensor.Plane) ↦ ec76579_4939_1_1346 p c P

@[reducible] noncomputable def ec76579_4939_1_1436 :
    (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params) → OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Geometry.Frame p → OAI.NumberTheory.Transcendence.Tensor.Plane → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 52) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 52) ec76579_4939_1_38) :=
  fun (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params) (c : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Geometry.Frame p) (P : OAI.NumberTheory.Transcendence.Tensor.Plane) ↦ ec76579_4939_1_1339 p c P

@[reducible] noncomputable def ec76579_4939_1_1437 :
    (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params) → OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Geometry.Frame p → OAI.NumberTheory.Transcendence.Tensor.Plane → Real :=
  fun (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params) (c : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Geometry.Frame p) (P : OAI.NumberTheory.Transcendence.Tensor.Plane) ↦ ec76579_4939_1_1340 p c P

@[reducible] noncomputable def ec76579_4939_1_1438 :
    (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params) → OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Geometry.Frame p → OAI.NumberTheory.Transcendence.Tensor.Plane → Real :=
  fun (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params) (c : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Geometry.Frame p) (P : OAI.NumberTheory.Transcendence.Tensor.Plane) ↦ ec76579_4939_1_1321 p c P

@[reducible] noncomputable def ec76579_4939_1_1439 :
    (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params) → OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Geometry.Frame p → OAI.NumberTheory.Transcendence.Tensor.Plane → Real :=
  fun (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params) (c : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Geometry.Frame p) (P : OAI.NumberTheory.Transcendence.Tensor.Plane) ↦ ec76579_4939_1_1388 p c P

@[reducible] noncomputable def ec76579_4939_1_1440 :
    (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params) → OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Geometry.Frame p → OAI.NumberTheory.Transcendence.Tensor.Plane → Real :=
  fun (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params) (c : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Geometry.Frame p) (P : OAI.NumberTheory.Transcendence.Tensor.Plane) ↦ ec76579_4939_1_1349 p c P

@[reducible] noncomputable def ec76579_4939_1_1442 :
    (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params) → OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Geometry.Frame p → OAI.NumberTheory.Transcendence.Tensor.Plane → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env :=
  fun (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params) (c : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Geometry.Frame p) (P : OAI.NumberTheory.Transcendence.Tensor.Plane) ↦ ec76579_4939_1_1345 p c P

@[reducible] noncomputable def ec76579_4939_1_1446 :
    (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params) → OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Geometry.Frame p → OAI.NumberTheory.Transcendence.Tensor.Plane → Real :=
  fun (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params) (c : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Geometry.Frame p) (P : OAI.NumberTheory.Transcendence.Tensor.Plane) ↦ ec76579_4939_1_1308 p c P

@[reducible] noncomputable def ec76579_4939_1_1449 :
    (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params) → OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Geometry.Frame p → OAI.NumberTheory.Transcendence.Tensor.Plane → Real :=
  fun (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params) (c : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Geometry.Frame p) (P : OAI.NumberTheory.Transcendence.Tensor.Plane) ↦ ec76579_4939_1_1401 p c P

@[reducible] noncomputable def ec76579_4939_1_1450 :
    (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params) → OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Geometry.Frame p → OAI.NumberTheory.Transcendence.Tensor.Plane → Real :=
  fun (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params) (c : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Geometry.Frame p) (P : OAI.NumberTheory.Transcendence.Tensor.Plane) ↦ ec76579_4939_1_1391 p c P

@[reducible] noncomputable def ec76579_4939_1_1454 :
    (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params) → OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Geometry.Frame p → OAI.NumberTheory.Transcendence.Tensor.Plane → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env :=
  fun (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params) (c : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Geometry.Frame p) (P : OAI.NumberTheory.Transcendence.Tensor.Plane) ↦ ec76579_4939_1_1291 p c P

@[reducible] noncomputable def ec76579_4939_1_1461 :
    (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params) → OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Geometry.Frame p → Real :=
  fun (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params) (c : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Geometry.Frame p) ↦ ec76579_4939_1_1426 p c

@[reducible] noncomputable def ec76579_4939_1_1462 :
    (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params) → OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Geometry.Frame p → OAI.NumberTheory.Transcendence.Tensor.Plane → Real :=
  fun (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params) (c : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Geometry.Frame p) (P : OAI.NumberTheory.Transcendence.Tensor.Plane) ↦ ec76579_4939_1_1449 p c P

@[reducible] noncomputable def ec76579_4939_1_1465 :
    (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params) → OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Geometry.Frame p → OAI.NumberTheory.Transcendence.Tensor.Plane → Real :=
  fun (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params) (c : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Geometry.Frame p) (P : OAI.NumberTheory.Transcendence.Tensor.Plane) ↦ ec76579_4939_1_1435 p c P

@[reducible] noncomputable def ec76579_4939_1_1466 :
    (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params) → OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Geometry.Frame p → OAI.NumberTheory.Transcendence.Tensor.Plane → Real :=
  fun (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params) (c : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Geometry.Frame p) (P : OAI.NumberTheory.Transcendence.Tensor.Plane) ↦ ec76579_4939_1_1437 p c P

@[reducible] noncomputable def ec76579_4939_1_1467 :
    (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params) → OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Geometry.Frame p → OAI.NumberTheory.Transcendence.Tensor.Plane → Real :=
  fun (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params) (c : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Geometry.Frame p) (P : OAI.NumberTheory.Transcendence.Tensor.Plane) ↦ ec76579_4939_1_1446 p c P

@[reducible] noncomputable def ec76579_4939_1_1468 :
    (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params) → OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Geometry.Frame p → OAI.NumberTheory.Transcendence.Tensor.Plane → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env :=
  fun (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params) (c : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Geometry.Frame p) (P : OAI.NumberTheory.Transcendence.Tensor.Plane) ↦ ec76579_4939_1_1454 p c P

@[reducible] noncomputable def ec76579_4939_1_1470 :
    (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params) → OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Geometry.Frame p → OAI.NumberTheory.Transcendence.Tensor.Plane → Real :=
  fun (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params) (c : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Geometry.Frame p) (P : OAI.NumberTheory.Transcendence.Tensor.Plane) ↦ ec76579_4939_1_1439 p c P

@[reducible] noncomputable def ec76579_4939_1_1475 :
    OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params → OAI.NumberTheory.Transcendence.Tensor.Plane → Real :=
  fun (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params) (P : OAI.NumberTheory.Transcendence.Tensor.Plane) ↦ ec76579_4939_1_1424 p P

@[reducible] noncomputable def ec76579_4939_1_1476 :
    OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params → OAI.NumberTheory.Transcendence.Tensor.Plane → Real :=
  fun (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params) (P : OAI.NumberTheory.Transcendence.Tensor.Plane) ↦ ec76579_4939_1_1421 p P

@[reducible] noncomputable def ec76579_4939_1_1478 :
    (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params) → OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Geometry.Frame p → OAI.NumberTheory.Transcendence.Tensor.Plane → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env :=
  fun (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params) (c : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Geometry.Frame p) (P : OAI.NumberTheory.Transcendence.Tensor.Plane) ↦ ec76579_4939_1_1442 p c P

@[reducible] noncomputable def ec76579_4939_1_1480 :
    (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params) → OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Geometry.Frame p → OAI.NumberTheory.Transcendence.Tensor.Plane → Real :=
  fun (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params) (c : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Geometry.Frame p) (P : OAI.NumberTheory.Transcendence.Tensor.Plane) ↦ ec76579_4939_1_1440 p c P

@[reducible] noncomputable def ec76579_4939_1_1482 :
    (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params) → OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Geometry.Frame p → OAI.NumberTheory.Transcendence.Tensor.Plane → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 52) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 52) ec76579_4939_1_38) :=
  fun (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params) (c : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Geometry.Frame p) (P : OAI.NumberTheory.Transcendence.Tensor.Plane) ↦ ec76579_4939_1_1436 p c P

@[reducible] noncomputable def ec76579_4939_1_1483 :
    (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params) → OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Geometry.Frame p → OAI.NumberTheory.Transcendence.Tensor.Plane → Real :=
  fun (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params) (c : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Geometry.Frame p) (P : OAI.NumberTheory.Transcendence.Tensor.Plane) ↦ ec76579_4939_1_1446 p c P

@[reducible] noncomputable def ec76579_4939_1_1484 :
    (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params) → OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Geometry.Frame p → OAI.NumberTheory.Transcendence.Tensor.Plane → Real :=
  fun (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params) (c : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Geometry.Frame p) (P : OAI.NumberTheory.Transcendence.Tensor.Plane) ↦ ec76579_4939_1_1450 p c P

@[reducible] noncomputable def ec76579_4939_1_1485 :
    (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params) → OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Geometry.Frame p → OAI.NumberTheory.Transcendence.Tensor.Plane → Real :=
  fun (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params) (c : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Geometry.Frame p) (P : OAI.NumberTheory.Transcendence.Tensor.Plane) ↦ ec76579_4939_1_1438 p c P

@[reducible] noncomputable def ec76579_4939_1_1493 :
    (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params) → OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Geometry.Frame p → OAI.NumberTheory.Transcendence.Tensor.Plane → Real :=
  fun (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params) (c : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Geometry.Frame p) (P : OAI.NumberTheory.Transcendence.Tensor.Plane) ↦ ec76579_4939_1_1430 p c P

@[reducible] noncomputable def ec76579_4939_1_1503 :
    OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params → OAI.NumberTheory.Transcendence.Tensor.Plane → Real :=
  fun (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params) (P : OAI.NumberTheory.Transcendence.Tensor.Plane) ↦ ec76579_4939_1_1475 p P

@[reducible] noncomputable def ec76579_4939_1_1504 :
    (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params) → OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Geometry.Frame p → OAI.NumberTheory.Transcendence.Tensor.Plane → Real :=
  fun (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params) (c : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Geometry.Frame p) (P : OAI.NumberTheory.Transcendence.Tensor.Plane) ↦ ec76579_4939_1_1480 p c P

@[reducible] noncomputable def ec76579_4939_1_1505 :
    (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params) → OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Geometry.Frame p → OAI.NumberTheory.Transcendence.Tensor.Plane → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env :=
  fun (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params) (c : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Geometry.Frame p) (P : OAI.NumberTheory.Transcendence.Tensor.Plane) ↦ ec76579_4939_1_1478 p c P

@[reducible] noncomputable def ec76579_4939_1_1510 :
    OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params → OAI.NumberTheory.Transcendence.Tensor.Plane → Real :=
  fun (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params) (P : OAI.NumberTheory.Transcendence.Tensor.Plane) ↦ ec76579_4939_1_1475 p P

@[reducible] noncomputable def ec76579_4939_1_1511 :
    OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params → OAI.NumberTheory.Transcendence.Tensor.Plane → Real :=
  fun (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params) (P : OAI.NumberTheory.Transcendence.Tensor.Plane) ↦ ec76579_4939_1_1476 p P

@[reducible] noncomputable def ec76579_4939_1_1517 :
    (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params) → OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Geometry.Frame p → OAI.NumberTheory.Transcendence.Tensor.Plane → Real :=
  fun (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params) (c : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Geometry.Frame p) (P : OAI.NumberTheory.Transcendence.Tensor.Plane) ↦ ec76579_4939_1_1485 p c P

@[reducible] noncomputable def ec76579_4939_1_1518 :
    (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params) → OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Geometry.Frame p → OAI.NumberTheory.Transcendence.Tensor.Plane → Real :=
  fun (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params) (c : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Geometry.Frame p) (P : OAI.NumberTheory.Transcendence.Tensor.Plane) ↦ ec76579_4939_1_1493 p c P

@[reducible] noncomputable def ec76579_4939_1_1519 :
    (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params) → OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Geometry.Frame p → OAI.NumberTheory.Transcendence.Tensor.Plane → Real :=
  fun (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params) (c : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Geometry.Frame p) (P : OAI.NumberTheory.Transcendence.Tensor.Plane) ↦ ec76579_4939_1_1484 p c P

@[reducible] noncomputable def ec76579_4939_1_1520 :
    (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params) → OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Geometry.Frame p → OAI.NumberTheory.Transcendence.Tensor.Plane → Real :=
  fun (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params) (c : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Geometry.Frame p) (P : OAI.NumberTheory.Transcendence.Tensor.Plane) ↦ ec76579_4939_1_1483 p c P

@[reducible] noncomputable def ec76579_4939_1_1525 :
    (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params) → OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Geometry.Frame p → OAI.NumberTheory.Transcendence.Tensor.Plane → Real :=
  fun (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params) (c : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Geometry.Frame p) (P : OAI.NumberTheory.Transcendence.Tensor.Plane) ↦ ec76579_4939_1_1480 p c P

@[reducible] noncomputable def ec76579_4939_1_1526 :
    (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params) → OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Geometry.Frame p → OAI.NumberTheory.Transcendence.Tensor.Plane → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 52) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 52) ec76579_4939_1_38) :=
  fun (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params) (c : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Geometry.Frame p) (P : OAI.NumberTheory.Transcendence.Tensor.Plane) ↦ ec76579_4939_1_1482 p c P

@[reducible] noncomputable def ec76579_4939_1_1534 :
    OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params → OAI.NumberTheory.Transcendence.Tensor.Plane → Real :=
  fun (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params) (P : OAI.NumberTheory.Transcendence.Tensor.Plane) ↦ ec76579_4939_1_1277 p P

@[reducible] noncomputable def ec76579_4939_1_1537 :
    OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params → OAI.NumberTheory.Transcendence.Tensor.Plane → Real :=
  fun (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params) (P : OAI.NumberTheory.Transcendence.Tensor.Plane) ↦ ec76579_4939_1_1280 p P

@[reducible] noncomputable def ec76579_4939_1_1538 :
    (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params) → OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Geometry.Frame p → Real :=
  fun (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params) (c : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Geometry.Frame p) ↦ ec76579_4939_1_1278 p c

@[reducible] noncomputable def ec76579_4939_1_1539 :
    (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params) → OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Geometry.Frame p → Real :=
  fun (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params) (c : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Geometry.Frame p) ↦ ec76579_4939_1_1276 p c

@[reducible] noncomputable def ec76579_4939_1_1543 :
    (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params) → OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Geometry.Frame p → OAI.NumberTheory.Transcendence.Tensor.Plane → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 4) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 4) (nat_lit 1)) :=
  fun (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params) (c : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Geometry.Frame p) (P : OAI.NumberTheory.Transcendence.Tensor.Plane) ↦ ec76579_4939_1_1403 p c P

@[reducible] noncomputable def ec76579_4939_1_1549 :
    (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params) → OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Geometry.Frame p → OAI.NumberTheory.Transcendence.Tensor.Plane → Real :=
  fun (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params) (c : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Geometry.Frame p) (P : OAI.NumberTheory.Transcendence.Tensor.Plane) ↦ ec76579_4939_1_1348 p c P

@[reducible] noncomputable def ec76579_4939_1_1550 :
    (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params) → OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Geometry.Frame p → OAI.NumberTheory.Transcendence.Tensor.Plane → Real :=
  fun (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params) (c : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Geometry.Frame p) (P : OAI.NumberTheory.Transcendence.Tensor.Plane) ↦ ec76579_4939_1_1346 p c P

@[reducible] noncomputable def ec76579_4939_1_1551 :
    (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params) → OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Geometry.Frame p → OAI.NumberTheory.Transcendence.Tensor.Plane → Real :=
  fun (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params) (c : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Geometry.Frame p) (P : OAI.NumberTheory.Transcendence.Tensor.Plane) ↦ ec76579_4939_1_1340 p c P

@[reducible] noncomputable def ec76579_4939_1_1553 :
    (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params) → OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Geometry.Frame p → OAI.NumberTheory.Transcendence.Tensor.Plane → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env :=
  fun (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params) (c : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Geometry.Frame p) (P : OAI.NumberTheory.Transcendence.Tensor.Plane) ↦ ec76579_4939_1_1381 p c P

@[reducible] noncomputable def ec76579_4939_1_1554 :
    (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params) → OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Geometry.Frame p → OAI.NumberTheory.Transcendence.Tensor.Plane → Real :=
  fun (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params) (c : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Geometry.Frame p) (P : OAI.NumberTheory.Transcendence.Tensor.Plane) ↦ ec76579_4939_1_1388 p c P

@[reducible] noncomputable def ec76579_4939_1_1556 :
    (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params) → OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Geometry.Frame p → OAI.NumberTheory.Transcendence.Tensor.Plane → Real :=
  fun (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params) (c : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Geometry.Frame p) (P : OAI.NumberTheory.Transcendence.Tensor.Plane) ↦ ec76579_4939_1_1349 p c P

@[reducible] noncomputable def ec76579_4939_1_1561 :
    (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params) → OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Geometry.Frame p → OAI.NumberTheory.Transcendence.Tensor.Plane → Real :=
  fun (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params) (c : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Geometry.Frame p) (P : OAI.NumberTheory.Transcendence.Tensor.Plane) ↦ ec76579_4939_1_1308 p c P

@[reducible] noncomputable def ec76579_4939_1_1563 :
    (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params) → OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Geometry.Frame p → OAI.NumberTheory.Transcendence.Tensor.Plane → Real :=
  fun (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params) (c : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Geometry.Frame p) (P : OAI.NumberTheory.Transcendence.Tensor.Plane) ↦ ec76579_4939_1_1347 p c P

@[reducible] noncomputable def ec76579_4939_1_1564 :
    (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params) → OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Geometry.Frame p → OAI.NumberTheory.Transcendence.Tensor.Plane → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 52) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 52) ec76579_4939_1_38) :=
  fun (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params) (c : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Geometry.Frame p) (P : OAI.NumberTheory.Transcendence.Tensor.Plane) ↦ ec76579_4939_1_1339 p c P

@[reducible] noncomputable def ec76579_4939_1_1567 :
    (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params) → OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Geometry.Frame p → OAI.NumberTheory.Transcendence.Tensor.Plane → Real :=
  fun (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params) (c : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Geometry.Frame p) (P : OAI.NumberTheory.Transcendence.Tensor.Plane) ↦ ec76579_4939_1_1342 p c P

@[reducible] noncomputable def ec76579_4939_1_1568 :
    (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params) → OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Geometry.Frame p → OAI.NumberTheory.Transcendence.Tensor.Plane → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env :=
  fun (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params) (c : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Geometry.Frame p) (P : OAI.NumberTheory.Transcendence.Tensor.Plane) ↦ ec76579_4939_1_1285 p c P

@[reducible] noncomputable def ec76579_4939_1_1571 :
    (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params) → OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Geometry.Frame p → OAI.NumberTheory.Transcendence.Tensor.Plane → Real :=
  fun (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params) (c : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Geometry.Frame p) (P : OAI.NumberTheory.Transcendence.Tensor.Plane) ↦ ec76579_4939_1_1335 p c P

@[reducible] noncomputable def ec76579_4939_1_1574 :
    (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params) → OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Geometry.Frame p → OAI.NumberTheory.Transcendence.Tensor.Plane → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 8) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 8) (nat_lit 1)) :=
  fun (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params) (c : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Geometry.Frame p) (P : OAI.NumberTheory.Transcendence.Tensor.Plane) ↦ ec76579_4939_1_1398 p c P

@[reducible] noncomputable def ec76579_4939_1_1575 :
    (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params) → OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Geometry.Frame p → OAI.NumberTheory.Transcendence.Tensor.Plane → Real :=
  fun (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params) (c : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Geometry.Frame p) (P : OAI.NumberTheory.Transcendence.Tensor.Plane) ↦ ec76579_4939_1_1404 p c P

@[reducible] noncomputable def ec76579_4939_1_1577 :
    (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params) → OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Geometry.Frame p → OAI.NumberTheory.Transcendence.Tensor.Plane → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env :=
  fun (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params) (c : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Geometry.Frame p) (P : OAI.NumberTheory.Transcendence.Tensor.Plane) ↦ ec76579_4939_1_1291 p c P

@[reducible] noncomputable def ec76579_4939_1_1582 :
    (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params) → OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Geometry.Frame p → Real :=
  fun (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params) (c : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Geometry.Frame p) ↦ ec76579_4939_1_1539 p c

@[reducible] noncomputable def ec76579_4939_1_1583 :
    (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params) → OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Geometry.Frame p → OAI.NumberTheory.Transcendence.Tensor.Plane → Real :=
  fun (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params) (c : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Geometry.Frame p) (P : OAI.NumberTheory.Transcendence.Tensor.Plane) ↦ ec76579_4939_1_1550 p c P

@[reducible] noncomputable def ec76579_4939_1_1585 :
    (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params) → OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Geometry.Frame p → OAI.NumberTheory.Transcendence.Tensor.Plane → Real :=
  fun (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params) (c : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Geometry.Frame p) (P : OAI.NumberTheory.Transcendence.Tensor.Plane) ↦ ec76579_4939_1_1554 p c P

@[reducible] noncomputable def ec76579_4939_1_1586 :
    (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params) → OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Geometry.Frame p → OAI.NumberTheory.Transcendence.Tensor.Plane → Real :=
  fun (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params) (c : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Geometry.Frame p) (P : OAI.NumberTheory.Transcendence.Tensor.Plane) ↦ ec76579_4939_1_1551 p c P

@[reducible] noncomputable def ec76579_4939_1_1587 :
    (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params) → OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Geometry.Frame p → OAI.NumberTheory.Transcendence.Tensor.Plane → Real :=
  fun (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params) (c : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Geometry.Frame p) (P : OAI.NumberTheory.Transcendence.Tensor.Plane) ↦ ec76579_4939_1_1561 p c P

@[reducible] noncomputable def ec76579_4939_1_1590 :
    (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params) → OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Geometry.Frame p → OAI.NumberTheory.Transcendence.Tensor.Plane → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env :=
  fun (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params) (c : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Geometry.Frame p) (P : OAI.NumberTheory.Transcendence.Tensor.Plane) ↦ ec76579_4939_1_1577 p c P

@[reducible] noncomputable def ec76579_4939_1_1592 :
    OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params → OAI.NumberTheory.Transcendence.Tensor.Plane → Real :=
  fun (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params) (P : OAI.NumberTheory.Transcendence.Tensor.Plane) ↦ ec76579_4939_1_1537 p P

@[reducible] noncomputable def ec76579_4939_1_1593 :
    OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params → OAI.NumberTheory.Transcendence.Tensor.Plane → Real :=
  fun (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params) (P : OAI.NumberTheory.Transcendence.Tensor.Plane) ↦ ec76579_4939_1_1534 p P

@[reducible] noncomputable def ec76579_4939_1_1597 :
    (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params) → OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Geometry.Frame p → OAI.NumberTheory.Transcendence.Tensor.Plane → Real :=
  fun (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params) (c : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Geometry.Frame p) (P : OAI.NumberTheory.Transcendence.Tensor.Plane) ↦ ec76579_4939_1_1571 p c P

@[reducible] noncomputable def ec76579_4939_1_1601 :
    (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params) → OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Geometry.Frame p → OAI.NumberTheory.Transcendence.Tensor.Plane → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env :=
  fun (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params) (c : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Geometry.Frame p) (P : OAI.NumberTheory.Transcendence.Tensor.Plane) ↦ ec76579_4939_1_1568 p c P

@[reducible] noncomputable def ec76579_4939_1_1602 :
    (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params) → OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Geometry.Frame p → OAI.NumberTheory.Transcendence.Tensor.Plane → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 52) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 52) ec76579_4939_1_38) :=
  fun (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params) (c : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Geometry.Frame p) (P : OAI.NumberTheory.Transcendence.Tensor.Plane) ↦ ec76579_4939_1_1564 p c P

@[reducible] noncomputable def ec76579_4939_1_1603 :
    (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params) → OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Geometry.Frame p → OAI.NumberTheory.Transcendence.Tensor.Plane → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env :=
  fun (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params) (c : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Geometry.Frame p) (P : OAI.NumberTheory.Transcendence.Tensor.Plane) ↦ ec76579_4939_1_1553 p c P

@[reducible] noncomputable def ec76579_4939_1_1604 :
    (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params) → OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Geometry.Frame p → OAI.NumberTheory.Transcendence.Tensor.Plane → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 4) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 4) (nat_lit 1)) :=
  fun (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params) (c : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Geometry.Frame p) (P : OAI.NumberTheory.Transcendence.Tensor.Plane) ↦ ec76579_4939_1_1543 p c P

@[reducible] noncomputable def ec76579_4939_1_1606 :
    (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params) → OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Geometry.Frame p → OAI.NumberTheory.Transcendence.Tensor.Plane → Real :=
  fun (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params) (c : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Geometry.Frame p) (P : OAI.NumberTheory.Transcendence.Tensor.Plane) ↦ ec76579_4939_1_1567 p c P

@[reducible] noncomputable def ec76579_4939_1_1610 :
    (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params) → OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Geometry.Frame p → OAI.NumberTheory.Transcendence.Tensor.Plane → Real :=
  fun (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params) (c : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Geometry.Frame p) (P : OAI.NumberTheory.Transcendence.Tensor.Plane) ↦ ec76579_4939_1_1561 p c P

@[reducible] noncomputable def ec76579_4939_1_1612 :
    (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params) → OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Geometry.Frame p → OAI.NumberTheory.Transcendence.Tensor.Plane → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 8) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 8) (nat_lit 1)) :=
  fun (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params) (c : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Geometry.Frame p) (P : OAI.NumberTheory.Transcendence.Tensor.Plane) ↦ ec76579_4939_1_1574 p c P

@[reducible] noncomputable def ec76579_4939_1_1616 :
    (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params) → OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Geometry.Frame p → OAI.NumberTheory.Transcendence.Tensor.Plane → Real :=
  fun (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params) (c : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Geometry.Frame p) (P : OAI.NumberTheory.Transcendence.Tensor.Plane) ↦ ec76579_4939_1_1556 p c P

@[reducible] noncomputable def ec76579_4939_1_1617 :
    (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params) → OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Geometry.Frame p → OAI.NumberTheory.Transcendence.Tensor.Plane → Real :=
  fun (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params) (c : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Geometry.Frame p) (P : OAI.NumberTheory.Transcendence.Tensor.Plane) ↦ ec76579_4939_1_1563 p c P

@[reducible] noncomputable def ec76579_4939_1_1621 :
    (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params) → OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Geometry.Frame p → OAI.NumberTheory.Transcendence.Tensor.Plane → Real :=
  fun (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params) (c : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Geometry.Frame p) (P : OAI.NumberTheory.Transcendence.Tensor.Plane) ↦ ec76579_4939_1_1549 p c P

@[reducible] noncomputable def ec76579_4939_1_1622 :
    (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params) → OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Geometry.Frame p → OAI.NumberTheory.Transcendence.Tensor.Plane → Real :=
  fun (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params) (c : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Geometry.Frame p) (P : OAI.NumberTheory.Transcendence.Tensor.Plane) ↦ ec76579_4939_1_1575 p c P

@[reducible] noncomputable def ec76579_4939_1_1633 :
    OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params → OAI.NumberTheory.Transcendence.Tensor.Plane → Real :=
  fun (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params) (P : OAI.NumberTheory.Transcendence.Tensor.Plane) ↦ ec76579_4939_1_1592 p P

@[reducible] noncomputable def ec76579_4939_1_1636 :
    (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params) → OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Geometry.Frame p → OAI.NumberTheory.Transcendence.Tensor.Plane → Real :=
  fun (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params) (c : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Geometry.Frame p) (P : OAI.NumberTheory.Transcendence.Tensor.Plane) ↦ ec76579_4939_1_1622 p c P

@[reducible] noncomputable def ec76579_4939_1_1641 :
    (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params) → OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Geometry.Frame p → OAI.NumberTheory.Transcendence.Tensor.Plane → Real :=
  fun (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params) (c : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Geometry.Frame p) (P : OAI.NumberTheory.Transcendence.Tensor.Plane) ↦ ec76579_4939_1_1616 p c P

@[reducible] noncomputable def ec76579_4939_1_1642 :
    (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params) → OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Geometry.Frame p → OAI.NumberTheory.Transcendence.Tensor.Plane → Real :=
  fun (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params) (c : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Geometry.Frame p) (P : OAI.NumberTheory.Transcendence.Tensor.Plane) ↦ ec76579_4939_1_1617 p c P

@[reducible] noncomputable def ec76579_4939_1_1645 :
    (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params) → OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Geometry.Frame p → OAI.NumberTheory.Transcendence.Tensor.Plane → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env :=
  fun (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params) (c : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Geometry.Frame p) (P : OAI.NumberTheory.Transcendence.Tensor.Plane) ↦ ec76579_4939_1_1601 p c P

@[reducible] noncomputable def ec76579_4939_1_1646 :
    (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params) → OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Geometry.Frame p → OAI.NumberTheory.Transcendence.Tensor.Plane → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 8) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 8) (nat_lit 1)) :=
  fun (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params) (c : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Geometry.Frame p) (P : OAI.NumberTheory.Transcendence.Tensor.Plane) ↦ ec76579_4939_1_1612 p c P

@[reducible] noncomputable def ec76579_4939_1_1649 :
    OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params → OAI.NumberTheory.Transcendence.Tensor.Plane → Real :=
  fun (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params) (P : OAI.NumberTheory.Transcendence.Tensor.Plane) ↦ ec76579_4939_1_1593 p P

@[reducible] noncomputable def ec76579_4939_1_1650 :
    OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params → OAI.NumberTheory.Transcendence.Tensor.Plane → Real :=
  fun (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params) (P : OAI.NumberTheory.Transcendence.Tensor.Plane) ↦ ec76579_4939_1_1592 p P

@[reducible] noncomputable def ec76579_4939_1_1653 :
    (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params) → OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Geometry.Frame p → OAI.NumberTheory.Transcendence.Tensor.Plane → Real :=
  fun (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params) (c : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Geometry.Frame p) (P : OAI.NumberTheory.Transcendence.Tensor.Plane) ↦ ec76579_4939_1_1616 p c P

@[reducible] noncomputable def ec76579_4939_1_1656 :
    (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params) → OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Geometry.Frame p → OAI.NumberTheory.Transcendence.Tensor.Plane → Real :=
  fun (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params) (c : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Geometry.Frame p) (P : OAI.NumberTheory.Transcendence.Tensor.Plane) ↦ ec76579_4939_1_1606 p c P

@[reducible] noncomputable def ec76579_4939_1_1657 :
    (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params) → OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Geometry.Frame p → OAI.NumberTheory.Transcendence.Tensor.Plane → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env :=
  fun (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params) (c : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Geometry.Frame p) (P : OAI.NumberTheory.Transcendence.Tensor.Plane) ↦ ec76579_4939_1_1603 p c P

@[reducible] noncomputable def ec76579_4939_1_1664 :
    (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params) → OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Geometry.Frame p → OAI.NumberTheory.Transcendence.Tensor.Plane → Real :=
  fun (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params) (c : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Geometry.Frame p) (P : OAI.NumberTheory.Transcendence.Tensor.Plane) ↦ ec76579_4939_1_1622 p c P

@[reducible] noncomputable def ec76579_4939_1_1665 :
    (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params) → OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Geometry.Frame p → OAI.NumberTheory.Transcendence.Tensor.Plane → Real :=
  fun (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params) (c : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Geometry.Frame p) (P : OAI.NumberTheory.Transcendence.Tensor.Plane) ↦ ec76579_4939_1_1610 p c P

@[reducible] noncomputable def ec76579_4939_1_1666 :
    (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params) → OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Geometry.Frame p → OAI.NumberTheory.Transcendence.Tensor.Plane → Real :=
  fun (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params) (c : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Geometry.Frame p) (P : OAI.NumberTheory.Transcendence.Tensor.Plane) ↦ ec76579_4939_1_1597 p c P

@[reducible] noncomputable def ec76579_4939_1_1668 :
    (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params) → OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Geometry.Frame p → OAI.NumberTheory.Transcendence.Tensor.Plane → Real :=
  fun (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params) (c : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Geometry.Frame p) (P : OAI.NumberTheory.Transcendence.Tensor.Plane) ↦ ec76579_4939_1_1621 p c P

@[reducible] noncomputable def ec76579_4939_1_1669 :
    (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params) → OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Geometry.Frame p → OAI.NumberTheory.Transcendence.Tensor.Plane → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 52) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 52) ec76579_4939_1_38) :=
  fun (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params) (c : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Geometry.Frame p) (P : OAI.NumberTheory.Transcendence.Tensor.Plane) ↦ ec76579_4939_1_1602 p c P

@[reducible] noncomputable def ec76579_4939_1_1670 :
    (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params) → OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Geometry.Frame p → OAI.NumberTheory.Transcendence.Tensor.Plane → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 4) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 4) (nat_lit 1)) :=
  fun (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params) (c : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Geometry.Frame p) (P : OAI.NumberTheory.Transcendence.Tensor.Plane) ↦ ec76579_4939_1_1604 p c P

@[reducible] noncomputable def ec76579_5155_1_2 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 32) (nat_lit 1)

@[reducible] noncomputable def ec76579_5155_1_3 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 31664) (nat_lit 1)

@[reducible] noncomputable def ec76579_5155_1_4 :
    Real → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 8) (nat_lit 1) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 8) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 8) (nat_lit 1)) :=
  @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 8) (nat_lit 1)

@[reducible] noncomputable def ec76579_5155_1_5 :
    Real → Real :=
  fun (t : Real) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.true t

@[reducible] noncomputable def ec76579_5155_1_7 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 8) (nat_lit 1)

@[reducible] noncomputable def ec76579_5155_1_11 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 4004) (nat_lit 1)

@[reducible] noncomputable def ec76579_5155_1_13 :
    Real → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 12) (nat_lit 1) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 12) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 12) (nat_lit 1)) :=
  @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 12) (nat_lit 1)

@[reducible] noncomputable def ec76579_5155_1_14 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 12) (nat_lit 1)

@[reducible] noncomputable def ec76579_5155_1_16 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 4) (nat_lit 1)

@[reducible] noncomputable def ec76579_5155_1_17 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 52) (nat_lit 1)

@[reducible] noncomputable def ec76579_5155_1_19 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 43952) (nat_lit 1)

@[reducible] noncomputable def ec76579_5155_1_23 :
    Real :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Rules.Scale.K Bool.true (nat_lit 5) (nat_lit 1)

@[reducible] noncomputable def ec76579_5155_1_25 :
    Real :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Rules.Scale.K Bool.true (nat_lit 125) (nat_lit 1)

@[reducible] noncomputable def ec76579_5155_1_26 :
    Real :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Rules.Scale.K Bool.true (nat_lit 2) (nat_lit 1)

@[reducible] noncomputable def ec76579_5155_1_27 :
    (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params) → OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Geometry.Frame p → OAI.NumberTheory.Transcendence.Tensor.Plane → Real :=
  fun (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params) (c : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Geometry.Frame p) (P : OAI.NumberTheory.Transcendence.Tensor.Plane) ↦ @OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Geometry.Frame.ell p c P

@[reducible] noncomputable def ec76579_5155_1_28 :
    OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params → Real :=
  fun (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.true (OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params.M p)

@[reducible] noncomputable def ec76579_5155_1_29 :
    Real :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Rules.Scale.K Bool.true (nat_lit 1000) (nat_lit 1)

@[reducible] noncomputable def ec76579_5155_1_30 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 31664) ec76579_5155_1_3

@[reducible] noncomputable def ec76579_5155_1_31 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 8) ec76579_5155_1_7

@[reducible] noncomputable def ec76579_5155_1_33 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 43952) ec76579_5155_1_19

@[reducible] noncomputable def ec76579_5155_1_34 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 4004) ec76579_5155_1_11

@[reducible] noncomputable def ec76579_5155_1_35 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 32) ec76579_5155_1_2

@[reducible] noncomputable def ec76579_5155_1_36 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 52) ec76579_5155_1_17

@[reducible] noncomputable def ec76579_5155_1_37 :
    Real → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 8) ec76579_5155_1_7 → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 8) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 8) ec76579_5155_1_7) :=
  @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 8) ec76579_5155_1_7

@[reducible] noncomputable def ec76579_5155_1_38 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 12) ec76579_5155_1_14

@[reducible] noncomputable def ec76579_5155_1_39 :
    Real → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 12) ec76579_5155_1_14 → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 12) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 12) ec76579_5155_1_14) :=
  @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 12) ec76579_5155_1_14

@[reducible] noncomputable def ec76579_5155_1_52 :
    (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params) → OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Geometry.Frame p → OAI.NumberTheory.Transcendence.Tensor.Plane → Real :=
  fun (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params) (c : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Geometry.Frame p) (P : OAI.NumberTheory.Transcendence.Tensor.Plane) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.true (ec76579_5155_1_27 p c P)

@[reducible] noncomputable def ec76579_5155_1_55 :
    OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params → Real :=
  fun (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale (nat_lit 4) (ec76579_5155_1_28 p)

@[reducible] noncomputable def ec76579_5155_1_59 :
    Real → Real :=
  fun (t : Real) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.true (ec76579_5155_1_44 t)

@[reducible] noncomputable def ec76579_5155_1_66 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 31664) ec76579_5155_1_30

@[reducible] noncomputable def ec76579_5155_1_67 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 52) ec76579_5155_1_36

@[reducible] noncomputable def ec76579_5155_1_70 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 12) ec76579_5155_1_38

@[reducible] noncomputable def ec76579_5155_1_71 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 43952) ec76579_5155_1_33

@[reducible] noncomputable def ec76579_5155_1_75 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 32) ec76579_5155_1_35

@[reducible] noncomputable def ec76579_5155_1_76 :
    OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 8) ec76579_5155_1_31 → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 8) ec76579_5155_1_31

@[reducible] noncomputable def ec76579_5155_1_79 :
    (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params) → OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Geometry.Frame p → OAI.NumberTheory.Transcendence.Tensor.Plane → Real :=
  fun (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params) (c : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Geometry.Frame p) (P : OAI.NumberTheory.Transcendence.Tensor.Plane) ↦ ec76579_5155_1_24 (ec76579_5155_1_27 p c P)

@[reducible] noncomputable def ec76579_5155_1_89 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 31664) ec76579_5155_1_66

@[reducible] noncomputable def ec76579_5155_1_95 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 32) ec76579_5155_1_75

@[reducible] noncomputable def ec76579_5155_1_99 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 43952) ec76579_5155_1_71

@[reducible] noncomputable def ec76579_5155_1_101 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 52) ec76579_5155_1_67

@[reducible] noncomputable def ec76579_5155_1_104 :
    (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params) → OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Geometry.Frame p → OAI.NumberTheory.Transcendence.Tensor.Plane → Real :=
  fun (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params) (c : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Geometry.Frame p) (P : OAI.NumberTheory.Transcendence.Tensor.Plane) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.true (ec76579_5155_1_79 p c P)

@[reducible] noncomputable def ec76579_5155_1_107 :
    OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 31664) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 31664) (nat_lit 1)) :=
  @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 31664) (nat_lit 1) ec76579_5155_1_46 (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.nil (nat_lit 31664))

@[reducible] noncomputable def ec76579_5155_1_108 :
    OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 4004) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 4004) (nat_lit 1)) :=
  @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 4004) (nat_lit 1) ec76579_5155_1_46 (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.nil (nat_lit 4004))

@[reducible] noncomputable def ec76579_5155_1_109 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 52) ec76579_5155_1_101

@[reducible] noncomputable def ec76579_5155_1_110 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 32) ec76579_5155_1_95

@[reducible] noncomputable def ec76579_5155_1_115 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 43952) ec76579_5155_1_99

@[reducible] noncomputable def ec76579_5155_1_116 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 31664) ec76579_5155_1_89

@[reducible] noncomputable def ec76579_5155_1_118 :
    OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 43952) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 43952) (nat_lit 1)) :=
  @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 43952) (nat_lit 1) ec76579_5155_1_46 (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.nil (nat_lit 43952))

@[reducible] noncomputable def ec76579_5155_1_122 :
    (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params) → OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Geometry.Frame p → Real → OAI.NumberTheory.Transcendence.Tensor.Plane → Real :=
  fun (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params) (c : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Geometry.Frame p) (t : Real) (P : OAI.NumberTheory.Transcendence.Tensor.Plane) ↦ ec76579_5155_1_68 t (ec76579_5155_1_27 p c P)

@[reducible] noncomputable def ec76579_5155_1_132 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 52) ec76579_5155_1_109

@[reducible] noncomputable def ec76579_5155_1_134 :
    (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params) → OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Geometry.Frame p → Real → OAI.NumberTheory.Transcendence.Tensor.Plane → Real :=
  fun (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params) (c : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Geometry.Frame p) (t : Real) (P : OAI.NumberTheory.Transcendence.Tensor.Plane) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg (ec76579_5155_1_122 p c t P)

@[reducible] noncomputable def ec76579_5155_1_138 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 43952) ec76579_5155_1_115

@[reducible] noncomputable def ec76579_5155_1_139 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 31664) ec76579_5155_1_116

@[reducible] noncomputable def ec76579_5155_1_142 :
    OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params → Nat → Real :=
  fun (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params) ↦ @HPow.hPow Real Nat Real (@instHPow Real Nat (@NPow.toPow Real (@Monoid.toNPow Real Real.instMonoid))) (OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params.M p)

@[reducible] noncomputable def ec76579_5155_1_144 :
    (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params) → OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Geometry.Frame p → Real → OAI.NumberTheory.Transcendence.Tensor.Plane → Real :=
  fun (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params) (c : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Geometry.Frame p) (t : Real) (P : OAI.NumberTheory.Transcendence.Tensor.Plane) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.true (ec76579_5155_1_122 p c t P)

@[reducible] noncomputable def ec76579_5155_1_147 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 31664) ec76579_5155_1_139

@[reducible] noncomputable def ec76579_5155_1_148 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 43952) ec76579_5155_1_138

@[reducible] noncomputable def ec76579_5155_1_150 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 52) ec76579_5155_1_132

@[reducible] noncomputable def ec76579_5155_1_157 :
    (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params) → OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Geometry.Frame p → Real → OAI.NumberTheory.Transcendence.Tensor.Plane → Real :=
  fun (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params) (c : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Geometry.Frame p) (t : Real) (P : OAI.NumberTheory.Transcendence.Tensor.Plane) ↦ ec76579_5155_1_24 (ec76579_5155_1_122 p c t P)

@[reducible] noncomputable def ec76579_5155_1_163 :
    (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params) → OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Geometry.Frame p → Real → OAI.NumberTheory.Transcendence.Tensor.Plane → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 12) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 12) (nat_lit 1)) :=
  fun (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params) (c : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Geometry.Frame p) (t : Real) (P : OAI.NumberTheory.Transcendence.Tensor.Plane) ↦ ec76579_5155_1_13 (ec76579_5155_1_122 p c t P) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.nil (nat_lit 12))

@[reducible] noncomputable def ec76579_5155_1_164 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 31664) ec76579_5155_1_147

@[reducible] noncomputable def ec76579_5155_1_165 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 43952) ec76579_5155_1_148

@[reducible] noncomputable def ec76579_5155_1_167 :
    (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params) → OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Geometry.Frame p → Real → OAI.NumberTheory.Transcendence.Tensor.Plane → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 8) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 8) (nat_lit 1)) :=
  fun (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params) (c : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Geometry.Frame p) (t : Real) (P : OAI.NumberTheory.Transcendence.Tensor.Plane) ↦ ec76579_5155_1_4 (ec76579_5155_1_122 p c t P) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.nil (nat_lit 8))

@[reducible] noncomputable def ec76579_5155_1_170 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 43952) ec76579_5155_1_165

@[reducible] noncomputable def ec76579_5155_1_174 :
    OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params → Real :=
  fun (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params) ↦ ec76579_5155_1_142 p ec76579_5155_1_42

@[reducible] noncomputable def ec76579_5155_1_175 :
    Real :=
  @OfNat.ofNat Real (nat_lit 1000) (@instOfNatAtLeastTwo Real (nat_lit 1000) Real.instNatCast (@Nat.instAtLeastTwoHAddOfNat (@OfNat.ofNat Nat (nat_lit 999) (instOfNatNat (nat_lit 999))) (@Nat.instNeZeroSucc (@OfNat.ofNat Nat (nat_lit 998) (instOfNatNat (nat_lit 998))))))

@[reducible] noncomputable def ec76579_5155_1_177 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 31664) ec76579_5155_1_164

@[reducible] noncomputable def ec76579_5155_1_181 :
    OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params → Real :=
  fun (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params) ↦ ec76579_5155_1_142 p ec76579_5155_1_43

@[reducible] noncomputable def ec76579_5155_1_185 :
    OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params → Real :=
  fun (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.true (ec76579_5155_1_174 p)

@[reducible] noncomputable def ec76579_5155_1_188 :
    Real :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.true ec76579_5155_1_173

@[reducible] noncomputable def ec76579_5155_1_189 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 31664) ec76579_5155_1_177

@[reducible] noncomputable def ec76579_5155_1_193 :
    OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params → Real :=
  fun (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.true (ec76579_5155_1_181 p)

@[reducible] noncomputable def ec76579_5155_1_195 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 43952) ec76579_5155_1_170

@[reducible] noncomputable def ec76579_5155_1_196 :
    Real :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.true ec76579_5155_1_175

@[reducible] noncomputable def ec76579_5155_1_198 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 43952) ec76579_5155_1_195

@[reducible] noncomputable def ec76579_5155_1_199 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 31664) ec76579_5155_1_189

@[reducible] noncomputable def ec76579_5155_1_207 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 31664) ec76579_5155_1_199

@[reducible] noncomputable def ec76579_5155_1_208 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 43952) ec76579_5155_1_198

@[reducible] noncomputable def ec76579_5155_1_213 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 43952) ec76579_5155_1_208

@[reducible] noncomputable def ec76579_5155_1_214 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 31664) ec76579_5155_1_207

@[reducible] noncomputable def ec76579_5155_1_223 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 43952) ec76579_5155_1_213

@[reducible] noncomputable def ec76579_5155_1_227 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 43952) ec76579_5155_1_223

@[reducible] noncomputable def ec76579_5155_1_234 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 43952) ec76579_5155_1_227

@[reducible] noncomputable def ec76579_5155_1_238 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 43952) ec76579_5155_1_234

@[reducible] noncomputable def ec76579_5155_1_243 :
    OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 4004) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 4004) ec76579_5155_1_11) :=
  @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 4004) ec76579_5155_1_11 ec76579_5155_1_175 ec76579_5155_1_108

@[reducible] noncomputable def ec76579_5155_1_247 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 43952) ec76579_5155_1_238

@[reducible] noncomputable def ec76579_5155_1_251 :
    (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params) → OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Geometry.Frame p → Real → OAI.NumberTheory.Transcendence.Tensor.Plane → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 8) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 8) ec76579_5155_1_7) :=
  fun (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params) (c : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Geometry.Frame p) (t : Real) (P : OAI.NumberTheory.Transcendence.Tensor.Plane) ↦ ec76579_5155_1_37 (ec76579_5155_1_157 p c t P) (ec76579_5155_1_167 p c t P)

@[reducible] noncomputable def ec76579_5155_1_255 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 43952) ec76579_5155_1_247

@[reducible] noncomputable def ec76579_5155_1_261 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 43952) ec76579_5155_1_255

@[reducible] noncomputable def ec76579_5155_1_264 :
    OAI.NumberTheory.Transcendence.Tensor.Plane → Real :=
  fun (P : OAI.NumberTheory.Transcendence.Tensor.Plane) ↦ @Norm.norm OAI.NumberTheory.Transcendence.Tensor.Plane (@PiLp.instNorm ec76579_5155_1_121 (Fin ec76579_5155_1_41) (fun (x : Fin ec76579_5155_1_41) ↦ Real) (Fin.fintype ec76579_5155_1_41) fun (i : Fin ec76579_5155_1_41) ↦ Real.norm) P

@[reducible] noncomputable def ec76579_5155_1_267 :
    OAI.NumberTheory.Transcendence.Tensor.Plane → Real :=
  fun (P : OAI.NumberTheory.Transcendence.Tensor.Plane) ↦ @WithLp.ofLp ec76579_5155_1_121 (Fin ec76579_5155_1_41 → Real) P (@OfNat.ofNat (Fin ec76579_5155_1_41) (nat_lit 0) (@Fin.instOfNat ec76579_5155_1_41 (@Nat.instNeZeroSucc ec76579_5155_1_45) (nat_lit 0)))

@[reducible] noncomputable def ec76579_5155_1_270 :
    OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 4004) ec76579_5155_1_34 ec76579_5155_1_243

@[reducible] noncomputable def ec76579_5155_1_272 :
    OAI.NumberTheory.Transcendence.Tensor.Plane → Real :=
  fun (P : OAI.NumberTheory.Transcendence.Tensor.Plane) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg (ec76579_5155_1_267 P)

@[reducible] noncomputable def ec76579_5155_1_275 :
    OAI.NumberTheory.Transcendence.Tensor.Plane → Real :=
  fun (P : OAI.NumberTheory.Transcendence.Tensor.Plane) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg (ec76579_5155_1_264 P)

@[reducible] noncomputable def ec76579_5155_1_279 :
    OAI.NumberTheory.Transcendence.Tensor.Plane → Real :=
  fun (P : OAI.NumberTheory.Transcendence.Tensor.Plane) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale (nat_lit 2) (ec76579_5155_1_267 P)

@[reducible] noncomputable def ec76579_5155_1_280 :
    OAI.NumberTheory.Transcendence.Tensor.Plane → Real :=
  fun (P : OAI.NumberTheory.Transcendence.Tensor.Plane) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.true (ec76579_5155_1_267 P)

@[reducible] noncomputable def ec76579_5155_1_281 :
    OAI.NumberTheory.Transcendence.Tensor.Plane → Real :=
  fun (P : OAI.NumberTheory.Transcendence.Tensor.Plane) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.true (ec76579_5155_1_264 P)

@[reducible] noncomputable def ec76579_5155_1_292 :
    (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params) → OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Geometry.Frame p → Real → OAI.NumberTheory.Transcendence.Tensor.Plane → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env :=
  fun (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params) (c : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Geometry.Frame p) (t : Real) (P : OAI.NumberTheory.Transcendence.Tensor.Plane) ↦ ec76579_5155_1_76 (ec76579_5155_1_251 p c t P)

@[reducible] noncomputable def ec76579_5155_1_295 :
    OAI.NumberTheory.Transcendence.Tensor.Plane → Real :=
  fun (P : OAI.NumberTheory.Transcendence.Tensor.Plane) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale (nat_lit 2) (ec76579_5155_1_272 P)

@[reducible] noncomputable def ec76579_5155_1_302 :
    OAI.NumberTheory.Transcendence.Tensor.Plane → Real :=
  fun (P : OAI.NumberTheory.Transcendence.Tensor.Plane) ↦ ec76579_5155_1_24 (ec76579_5155_1_267 P)

@[reducible] noncomputable def ec76579_5155_1_303 :
    OAI.NumberTheory.Transcendence.Tensor.Plane → Real :=
  fun (P : OAI.NumberTheory.Transcendence.Tensor.Plane) ↦ ec76579_5155_1_24 (ec76579_5155_1_264 P)

@[reducible] noncomputable def ec76579_5155_1_307 :
    OAI.NumberTheory.Transcendence.Tensor.Plane → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 8) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 8) (nat_lit 1)) :=
  fun (P : OAI.NumberTheory.Transcendence.Tensor.Plane) ↦ ec76579_5155_1_4 (ec76579_5155_1_267 P) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.nil (nat_lit 8))

@[reducible] noncomputable def ec76579_5155_1_313 :
    OAI.NumberTheory.Transcendence.Tensor.Plane → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 12) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 12) (nat_lit 1)) :=
  fun (P : OAI.NumberTheory.Transcendence.Tensor.Plane) ↦ ec76579_5155_1_13 (ec76579_5155_1_267 P) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.nil (nat_lit 12))

@[reducible] noncomputable def ec76579_5155_1_314 :
    OAI.NumberTheory.Transcendence.Tensor.Plane → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 8) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 8) (nat_lit 1)) :=
  fun (P : OAI.NumberTheory.Transcendence.Tensor.Plane) ↦ ec76579_5155_1_4 (ec76579_5155_1_264 P) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.nil (nat_lit 8))

@[reducible] noncomputable def ec76579_5155_1_320 :
    OAI.NumberTheory.Transcendence.Tensor.Plane → Real :=
  fun (P : OAI.NumberTheory.Transcendence.Tensor.Plane) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.true (ec76579_5155_1_302 P)

@[reducible] noncomputable def ec76579_5155_1_351 :
    (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params) → OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Geometry.Frame p → Real → OAI.NumberTheory.Transcendence.Tensor.Plane → Real :=
  fun (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params) (c : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Geometry.Frame p) (t : Real) (P : OAI.NumberTheory.Transcendence.Tensor.Plane) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.add (ec76579_5155_1_267 P) (ec76579_5155_1_134 p c t P)

@[reducible] noncomputable def ec76579_5155_1_361 :
    (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params) → OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Geometry.Frame p → Real → OAI.NumberTheory.Transcendence.Tensor.Plane → Real :=
  fun (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params) (c : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Geometry.Frame p) (t : Real) (P : OAI.NumberTheory.Transcendence.Tensor.Plane) ↦ @HSub.hSub Real Real Real (@instHSub Real Real.instSub) (ec76579_5155_1_267 P) (ec76579_5155_1_122 p c t P)

@[reducible] noncomputable def ec76579_5155_1_364 :
    (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params) → OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Geometry.Frame p → Real → OAI.NumberTheory.Transcendence.Tensor.Plane → Real :=
  fun (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params) (c : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Geometry.Frame p) (t : Real) (P : OAI.NumberTheory.Transcendence.Tensor.Plane) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg (ec76579_5155_1_361 p c t P)

@[reducible] noncomputable def ec76579_5155_1_366 :
    (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params) → OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Geometry.Frame p → Real → OAI.NumberTheory.Transcendence.Tensor.Plane → Real :=
  fun (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params) (c : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Geometry.Frame p) (t : Real) (P : OAI.NumberTheory.Transcendence.Tensor.Plane) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.true (ec76579_5155_1_361 p c t P)

@[reducible] noncomputable def ec76579_5155_1_371 :
    (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params) → OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Geometry.Frame p → Real → OAI.NumberTheory.Transcendence.Tensor.Plane → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 12) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 12) ec76579_5155_1_14) :=
  fun (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params) (c : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Geometry.Frame p) (t : Real) (P : OAI.NumberTheory.Transcendence.Tensor.Plane) ↦ ec76579_5155_1_39 (ec76579_5155_1_267 P) (ec76579_5155_1_163 p c t P)

@[reducible] noncomputable def ec76579_5155_1_376 :
    (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params) → OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Geometry.Frame p → Real → OAI.NumberTheory.Transcendence.Tensor.Plane → Real :=
  fun (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params) (c : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Geometry.Frame p) (t : Real) (P : OAI.NumberTheory.Transcendence.Tensor.Plane) ↦ ec76579_5155_1_24 (ec76579_5155_1_361 p c t P)

@[reducible] noncomputable def ec76579_5155_1_380 :
    (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params) → OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Geometry.Frame p → Real → OAI.NumberTheory.Transcendence.Tensor.Plane → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 4) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 4) (nat_lit 1)) :=
  fun (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params) (c : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Geometry.Frame p) (t : Real) (P : OAI.NumberTheory.Transcendence.Tensor.Plane) ↦ @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 4) (nat_lit 1) (ec76579_5155_1_361 p c t P) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.nil (nat_lit 4))

@[reducible] noncomputable def ec76579_5155_1_381 :
    OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params → OAI.NumberTheory.Transcendence.Tensor.Plane → Real :=
  fun (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params) (P : OAI.NumberTheory.Transcendence.Tensor.Plane) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.add (ec76579_5155_1_185 p) (ec76579_5155_1_281 P)

@[reducible] noncomputable def ec76579_5155_1_384 :
    (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params) → OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Geometry.Frame p → Real → OAI.NumberTheory.Transcendence.Tensor.Plane → Real :=
  fun (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params) (c : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Geometry.Frame p) (t : Real) (P : OAI.NumberTheory.Transcendence.Tensor.Plane) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.true (ec76579_5155_1_376 p c t P)

@[reducible] noncomputable def ec76579_5155_1_385 :
    OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params → OAI.NumberTheory.Transcendence.Tensor.Plane → Real :=
  fun (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params) (P : OAI.NumberTheory.Transcendence.Tensor.Plane) ↦ ec76579_5155_1_68 (ec76579_5155_1_181 p) (ec76579_5155_1_264 P)

@[reducible] noncomputable def ec76579_5155_1_386 :
    OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params → OAI.NumberTheory.Transcendence.Tensor.Plane → Real :=
  fun (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params) (P : OAI.NumberTheory.Transcendence.Tensor.Plane) ↦ ec76579_5155_1_68 (ec76579_5155_1_174 p) (ec76579_5155_1_264 P)

@[reducible] noncomputable def ec76579_5155_1_391 :
    OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params → OAI.NumberTheory.Transcendence.Tensor.Plane → Real → Prop :=
  fun (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params) (P : OAI.NumberTheory.Transcendence.Tensor.Plane) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.le (ec76579_5155_1_386 p P)

@[reducible] noncomputable def ec76579_5155_1_393 :
    (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params) → OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Geometry.Frame p → Real → OAI.NumberTheory.Transcendence.Tensor.Plane → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 32) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 32) (nat_lit 1)) :=
  fun (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params) (c : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Geometry.Frame p) (t : Real) (P : OAI.NumberTheory.Transcendence.Tensor.Plane) ↦ @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 32) (nat_lit 1) (ec76579_5155_1_376 p c t P) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.nil (nat_lit 32))

@[reducible] noncomputable def ec76579_5155_1_394 :
    OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params → OAI.NumberTheory.Transcendence.Tensor.Plane → Real :=
  fun (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params) (P : OAI.NumberTheory.Transcendence.Tensor.Plane) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.true (ec76579_5155_1_385 p P)

@[reducible] noncomputable def ec76579_5155_1_395 :
    (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params) → OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Geometry.Frame p → Real → OAI.NumberTheory.Transcendence.Tensor.Plane → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 52) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 52) (nat_lit 1)) :=
  fun (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params) (c : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Geometry.Frame p) (t : Real) (P : OAI.NumberTheory.Transcendence.Tensor.Plane) ↦ @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 52) (nat_lit 1) (ec76579_5155_1_376 p c t P) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.nil (nat_lit 52))

@[reducible] noncomputable def ec76579_5155_1_396 :
    (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params) → OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Geometry.Frame p → Real → OAI.NumberTheory.Transcendence.Tensor.Plane → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 8) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 8) (nat_lit 1)) :=
  fun (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params) (c : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Geometry.Frame p) (t : Real) (P : OAI.NumberTheory.Transcendence.Tensor.Plane) ↦ ec76579_5155_1_4 (ec76579_5155_1_376 p c t P) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.nil (nat_lit 8))

@[reducible] noncomputable def ec76579_5155_1_397 :
    OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params → OAI.NumberTheory.Transcendence.Tensor.Plane → Real :=
  fun (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params) (P : OAI.NumberTheory.Transcendence.Tensor.Plane) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.true (ec76579_5155_1_386 p P)

@[reducible] noncomputable def ec76579_5155_1_402 :
    (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params) → OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Geometry.Frame p → Real → OAI.NumberTheory.Transcendence.Tensor.Plane → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env :=
  fun (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params) (c : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Geometry.Frame p) (t : Real) (P : OAI.NumberTheory.Transcendence.Tensor.Plane) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 4) ec76579_5155_1_16 (ec76579_5155_1_380 p c t P)

@[reducible] noncomputable def ec76579_5155_1_405 :
    OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params → OAI.NumberTheory.Transcendence.Tensor.Plane → Real :=
  fun (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params) (P : OAI.NumberTheory.Transcendence.Tensor.Plane) ↦ ec76579_5155_1_24 (ec76579_5155_1_386 p P)

@[reducible] noncomputable def ec76579_5155_1_434 :
    OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params → OAI.NumberTheory.Transcendence.Tensor.Plane → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 43952) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 43952) ec76579_5155_1_19) :=
  fun (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params) (P : OAI.NumberTheory.Transcendence.Tensor.Plane) ↦ @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 43952) ec76579_5155_1_19 (ec76579_5155_1_397 p P) ec76579_5155_1_118

@[reducible] noncomputable def ec76579_5155_1_435 :
    OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params → OAI.NumberTheory.Transcendence.Tensor.Plane → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 31664) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 31664) ec76579_5155_1_3) :=
  fun (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params) (P : OAI.NumberTheory.Transcendence.Tensor.Plane) ↦ @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 31664) ec76579_5155_1_3 (ec76579_5155_1_397 p P) ec76579_5155_1_107

@[reducible] noncomputable def ec76579_5155_1_437 :
    (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params) → OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Geometry.Frame p → Real → OAI.NumberTheory.Transcendence.Tensor.Plane → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 32) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 32) ec76579_5155_1_2) :=
  fun (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params) (c : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Geometry.Frame p) (t : Real) (P : OAI.NumberTheory.Transcendence.Tensor.Plane) ↦ @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 32) ec76579_5155_1_2 (ec76579_5155_1_122 p c t P) (ec76579_5155_1_393 p c t P)

@[reducible] noncomputable def ec76579_5155_1_438 :
    (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params) → OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Geometry.Frame p → Real → OAI.NumberTheory.Transcendence.Tensor.Plane → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 52) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 52) ec76579_5155_1_17) :=
  fun (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params) (c : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Geometry.Frame p) (t : Real) (P : OAI.NumberTheory.Transcendence.Tensor.Plane) ↦ @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 52) ec76579_5155_1_17 (ec76579_5155_1_122 p c t P) (ec76579_5155_1_395 p c t P)

@[reducible] noncomputable def ec76579_5155_1_451 :
    OAI.NumberTheory.Transcendence.Tensor.Plane → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 8) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 8) ec76579_5155_1_7) :=
  fun (P : OAI.NumberTheory.Transcendence.Tensor.Plane) ↦ ec76579_5155_1_37 (ec76579_5155_1_303 P) (ec76579_5155_1_314 P)

@[reducible] noncomputable def ec76579_5155_1_452 :
    OAI.NumberTheory.Transcendence.Tensor.Plane → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 8) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 8) ec76579_5155_1_7) :=
  fun (P : OAI.NumberTheory.Transcendence.Tensor.Plane) ↦ ec76579_5155_1_37 (ec76579_5155_1_302 P) (ec76579_5155_1_307 P)

@[reducible] noncomputable def ec76579_5155_1_461 :
    OAI.NumberTheory.Transcendence.Tensor.Plane → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env :=
  fun (P : OAI.NumberTheory.Transcendence.Tensor.Plane) ↦ ec76579_5155_1_76 (ec76579_5155_1_451 P)

@[reducible] noncomputable def ec76579_5155_1_466 :
    OAI.NumberTheory.Transcendence.Tensor.Plane → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env :=
  fun (P : OAI.NumberTheory.Transcendence.Tensor.Plane) ↦ ec76579_5155_1_76 (ec76579_5155_1_452 P)

@[reducible] noncomputable def ec76579_5155_1_479 :
    OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params → OAI.NumberTheory.Transcendence.Tensor.Plane → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 31664) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 31664) ec76579_5155_1_30) :=
  fun (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params) (P : OAI.NumberTheory.Transcendence.Tensor.Plane) ↦ @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 31664) ec76579_5155_1_30 (ec76579_5155_1_185 p) (ec76579_5155_1_435 p P)

@[reducible] noncomputable def ec76579_5155_1_480 :
    OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params → OAI.NumberTheory.Transcendence.Tensor.Plane → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 43952) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 43952) ec76579_5155_1_33) :=
  fun (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params) (P : OAI.NumberTheory.Transcendence.Tensor.Plane) ↦ @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 43952) ec76579_5155_1_33 (ec76579_5155_1_185 p) (ec76579_5155_1_434 p P)

@[reducible] noncomputable def ec76579_5155_1_487 :
    OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params → OAI.NumberTheory.Transcendence.Tensor.Plane → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 12) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 12) ec76579_5155_1_14) :=
  fun (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params) (P : OAI.NumberTheory.Transcendence.Tensor.Plane) ↦ ec76579_5155_1_39 (ec76579_5155_1_386 p P) (ec76579_5155_1_313 P)

@[reducible] noncomputable def ec76579_5155_1_500 :
    OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params → OAI.NumberTheory.Transcendence.Tensor.Plane → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env :=
  fun (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params) (P : OAI.NumberTheory.Transcendence.Tensor.Plane) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 12) ec76579_5155_1_38 (ec76579_5155_1_487 p P)

@[reducible] noncomputable def ec76579_5155_1_509 :
    (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params) → OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Geometry.Frame p → Real → OAI.NumberTheory.Transcendence.Tensor.Plane → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 12) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 12) ec76579_5155_1_38) :=
  fun (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params) (c : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Geometry.Frame p) (t : Real) (P : OAI.NumberTheory.Transcendence.Tensor.Plane) ↦ @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 12) ec76579_5155_1_38 (ec76579_5155_1_361 p c t P) (ec76579_5155_1_371 p c t P)

@[reducible] noncomputable def ec76579_5155_1_512 :
    (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params) → OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Geometry.Frame p → Real → OAI.NumberTheory.Transcendence.Tensor.Plane → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 8) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 8) ec76579_5155_1_7) :=
  fun (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params) (c : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Geometry.Frame p) (t : Real) (P : OAI.NumberTheory.Transcendence.Tensor.Plane) ↦ ec76579_5155_1_37 (ec76579_5155_1_361 p c t P) (ec76579_5155_1_396 p c t P)

@[reducible] noncomputable def ec76579_5155_1_513 :
    (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params) → OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Geometry.Frame p → Real → OAI.NumberTheory.Transcendence.Tensor.Plane → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 52) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 52) ec76579_5155_1_36) :=
  fun (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params) (c : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Geometry.Frame p) (t : Real) (P : OAI.NumberTheory.Transcendence.Tensor.Plane) ↦ @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 52) ec76579_5155_1_36 (ec76579_5155_1_267 P) (ec76579_5155_1_438 p c t P)

@[reducible] noncomputable def ec76579_5155_1_514 :
    (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params) → OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Geometry.Frame p → Real → OAI.NumberTheory.Transcendence.Tensor.Plane → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 32) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 32) ec76579_5155_1_35) :=
  fun (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params) (c : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Geometry.Frame p) (t : Real) (P : OAI.NumberTheory.Transcendence.Tensor.Plane) ↦ @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 32) ec76579_5155_1_35 (ec76579_5155_1_267 P) (ec76579_5155_1_437 p c t P)

@[reducible] noncomputable def ec76579_5155_1_522 :
    (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params) → OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Geometry.Frame p → Real → OAI.NumberTheory.Transcendence.Tensor.Plane → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env :=
  fun (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params) (c : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Geometry.Frame p) (t : Real) (P : OAI.NumberTheory.Transcendence.Tensor.Plane) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 12) ec76579_5155_1_70 (ec76579_5155_1_509 p c t P)

@[reducible] noncomputable def ec76579_5155_1_533 :
    (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params) → OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Geometry.Frame p → Real → OAI.NumberTheory.Transcendence.Tensor.Plane → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env :=
  fun (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params) (c : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Geometry.Frame p) (t : Real) (P : OAI.NumberTheory.Transcendence.Tensor.Plane) ↦ ec76579_5155_1_76 (ec76579_5155_1_512 p c t P)

@[reducible] noncomputable def ec76579_5155_1_538 :
    OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params → OAI.NumberTheory.Transcendence.Tensor.Plane → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 31664) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 31664) ec76579_5155_1_66) :=
  fun (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params) (P : OAI.NumberTheory.Transcendence.Tensor.Plane) ↦ @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 31664) ec76579_5155_1_66 ec76579_5155_1_188 (ec76579_5155_1_479 p P)

@[reducible] noncomputable def ec76579_5155_1_540 :
    OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params → OAI.NumberTheory.Transcendence.Tensor.Plane → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 43952) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 43952) ec76579_5155_1_71) :=
  fun (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params) (P : OAI.NumberTheory.Transcendence.Tensor.Plane) ↦ @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 43952) ec76579_5155_1_71 ec76579_5155_1_188 (ec76579_5155_1_480 p P)

@[reducible] noncomputable def ec76579_5155_1_546 :
    OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params → OAI.NumberTheory.Transcendence.Tensor.Plane → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 31664) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 31664) ec76579_5155_1_89) :=
  fun (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params) (P : OAI.NumberTheory.Transcendence.Tensor.Plane) ↦ @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 31664) ec76579_5155_1_89 (ec76579_5155_1_28 p) (ec76579_5155_1_538 p P)

@[reducible] noncomputable def ec76579_5155_1_549 :
    (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params) → OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Geometry.Frame p → Real → OAI.NumberTheory.Transcendence.Tensor.Plane → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 52) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 52) ec76579_5155_1_67) :=
  fun (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params) (c : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Geometry.Frame p) (t : Real) (P : OAI.NumberTheory.Transcendence.Tensor.Plane) ↦ @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 52) ec76579_5155_1_67 (ec76579_5155_1_157 p c t P) (ec76579_5155_1_513 p c t P)

@[reducible] noncomputable def ec76579_5155_1_563 :
    OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params → OAI.NumberTheory.Transcendence.Tensor.Plane → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 31664) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 31664) ec76579_5155_1_116) :=
  fun (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params) (P : OAI.NumberTheory.Transcendence.Tensor.Plane) ↦ @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 31664) ec76579_5155_1_116 ec76579_5155_1_196 (ec76579_5155_1_546 p P)

@[reducible] noncomputable def ec76579_5155_1_572 :
    OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params → OAI.NumberTheory.Transcendence.Tensor.Plane → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 31664) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 31664) ec76579_5155_1_139) :=
  fun (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params) (P : OAI.NumberTheory.Transcendence.Tensor.Plane) ↦ @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 31664) ec76579_5155_1_139 ec76579_5155_1_29 (ec76579_5155_1_563 p P)

@[reducible] noncomputable def ec76579_5155_1_573 :
    (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params) → OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Geometry.Frame p → Real → OAI.NumberTheory.Transcendence.Tensor.Plane → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 32) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 32) ec76579_5155_1_75) :=
  fun (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params) (c : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Geometry.Frame p) (t : Real) (P : OAI.NumberTheory.Transcendence.Tensor.Plane) ↦ @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 32) ec76579_5155_1_75 (ec76579_5155_1_386 p P) (ec76579_5155_1_514 p c t P)

@[reducible] noncomputable def ec76579_5155_1_575 :
    (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params) → OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Geometry.Frame p → Real → OAI.NumberTheory.Transcendence.Tensor.Plane → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 43952) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 43952) ec76579_5155_1_99) :=
  fun (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params) (c : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Geometry.Frame p) (t : Real) (P : OAI.NumberTheory.Transcendence.Tensor.Plane) ↦ @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 43952) ec76579_5155_1_99 (ec76579_5155_1_384 p c t P) (ec76579_5155_1_540 p P)

@[reducible] noncomputable def ec76579_5155_1_578 :
    (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params) → OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Geometry.Frame p → Real → OAI.NumberTheory.Transcendence.Tensor.Plane → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 52) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 52) ec76579_5155_1_101) :=
  fun (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params) (c : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Geometry.Frame p) (t : Real) (P : OAI.NumberTheory.Transcendence.Tensor.Plane) ↦ @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 52) ec76579_5155_1_101 (ec76579_5155_1_405 p P) (ec76579_5155_1_549 p c t P)

@[reducible] noncomputable def ec76579_5155_1_583 :
    OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params → OAI.NumberTheory.Transcendence.Tensor.Plane → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 31664) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 31664) ec76579_5155_1_147) :=
  fun (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params) (P : OAI.NumberTheory.Transcendence.Tensor.Plane) ↦ @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 31664) ec76579_5155_1_147 (ec76579_5155_1_320 P) (ec76579_5155_1_572 p P)

@[reducible] noncomputable def ec76579_5155_1_586 :
    (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params) → OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Geometry.Frame p → Real → OAI.NumberTheory.Transcendence.Tensor.Plane → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 32) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 32) ec76579_5155_1_95) :=
  fun (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params) (c : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Geometry.Frame p) (t : Real) (P : OAI.NumberTheory.Transcendence.Tensor.Plane) ↦ @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 32) ec76579_5155_1_95 (ec76579_5155_1_361 p c t P) (ec76579_5155_1_573 p c t P)

@[reducible] noncomputable def ec76579_5155_1_589 :
    (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params) → OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Geometry.Frame p → Real → OAI.NumberTheory.Transcendence.Tensor.Plane → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env :=
  fun (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params) (c : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Geometry.Frame p) (t : Real) (P : OAI.NumberTheory.Transcendence.Tensor.Plane) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 32) ec76579_5155_1_110 (ec76579_5155_1_586 p c t P)

@[reducible] noncomputable def ec76579_5155_1_593 :
    (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params) → OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Geometry.Frame p → Real → OAI.NumberTheory.Transcendence.Tensor.Plane → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 43952) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 43952) ec76579_5155_1_115) :=
  fun (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params) (c : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Geometry.Frame p) (t : Real) (P : OAI.NumberTheory.Transcendence.Tensor.Plane) ↦ @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 43952) ec76579_5155_1_115 (ec76579_5155_1_366 p c t P) (ec76579_5155_1_575 p c t P)

@[reducible] noncomputable def ec76579_5155_1_600 :
    OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params → OAI.NumberTheory.Transcendence.Tensor.Plane → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 31664) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 31664) ec76579_5155_1_164) :=
  fun (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params) (P : OAI.NumberTheory.Transcendence.Tensor.Plane) ↦ @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 31664) ec76579_5155_1_164 ec76579_5155_1_26 (ec76579_5155_1_583 p P)

@[reducible] noncomputable def ec76579_5155_1_604 :
    (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params) → OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Geometry.Frame p → Real → OAI.NumberTheory.Transcendence.Tensor.Plane → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 43952) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 43952) ec76579_5155_1_138) :=
  fun (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params) (c : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Geometry.Frame p) (t : Real) (P : OAI.NumberTheory.Transcendence.Tensor.Plane) ↦ @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 43952) ec76579_5155_1_138 (ec76579_5155_1_28 p) (ec76579_5155_1_593 p c t P)

@[reducible] noncomputable def ec76579_5155_1_605 :
    (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params) → OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Geometry.Frame p → Real → OAI.NumberTheory.Transcendence.Tensor.Plane → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 52) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 52) ec76579_5155_1_109) :=
  fun (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params) (c : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Geometry.Frame p) (t : Real) (P : OAI.NumberTheory.Transcendence.Tensor.Plane) ↦ @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 52) ec76579_5155_1_109 (ec76579_5155_1_386 p P) (ec76579_5155_1_578 p c t P)

@[reducible] noncomputable def ec76579_5155_1_610 :
    (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params) → OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Geometry.Frame p → Real → OAI.NumberTheory.Transcendence.Tensor.Plane → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 43952) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 43952) ec76579_5155_1_148) :=
  fun (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params) (c : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Geometry.Frame p) (t : Real) (P : OAI.NumberTheory.Transcendence.Tensor.Plane) ↦ @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 43952) ec76579_5155_1_148 (ec76579_5155_1_144 p c t P) (ec76579_5155_1_604 p c t P)

@[reducible] noncomputable def ec76579_5155_1_614 :
    OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params → OAI.NumberTheory.Transcendence.Tensor.Plane → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 31664) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 31664) ec76579_5155_1_177) :=
  fun (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params) (P : OAI.NumberTheory.Transcendence.Tensor.Plane) ↦ @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 31664) ec76579_5155_1_177 (ec76579_5155_1_280 P) (ec76579_5155_1_600 p P)

@[reducible] noncomputable def ec76579_5155_1_618 :
    (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params) → OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Geometry.Frame p → Real → OAI.NumberTheory.Transcendence.Tensor.Plane → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 43952) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 43952) ec76579_5155_1_165) :=
  fun (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params) (c : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Geometry.Frame p) (t : Real) (P : OAI.NumberTheory.Transcendence.Tensor.Plane) ↦ @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 43952) ec76579_5155_1_165 ec76579_5155_1_196 (ec76579_5155_1_610 p c t P)

@[reducible] noncomputable def ec76579_5155_1_619 :
    OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params → OAI.NumberTheory.Transcendence.Tensor.Plane → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 31664) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 31664) ec76579_5155_1_189) :=
  fun (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params) (P : OAI.NumberTheory.Transcendence.Tensor.Plane) ↦ @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 31664) ec76579_5155_1_189 ec76579_5155_1_25 (ec76579_5155_1_614 p P)

@[reducible] noncomputable def ec76579_5155_1_620 :
    (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params) → OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Geometry.Frame p → Real → OAI.NumberTheory.Transcendence.Tensor.Plane → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 52) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 52) ec76579_5155_1_132) :=
  fun (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params) (c : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Geometry.Frame p) (t : Real) (P : OAI.NumberTheory.Transcendence.Tensor.Plane) ↦ @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 52) ec76579_5155_1_132 (ec76579_5155_1_361 p c t P) (ec76579_5155_1_605 p c t P)

@[reducible] noncomputable def ec76579_5155_1_624 :
    (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params) → OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Geometry.Frame p → Real → OAI.NumberTheory.Transcendence.Tensor.Plane → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 43952) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 43952) ec76579_5155_1_170) :=
  fun (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params) (c : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Geometry.Frame p) (t : Real) (P : OAI.NumberTheory.Transcendence.Tensor.Plane) ↦ @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 43952) ec76579_5155_1_170 (ec76579_5155_1_59 t) (ec76579_5155_1_618 p c t P)

@[reducible] noncomputable def ec76579_5155_1_630 :
    (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params) → OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Geometry.Frame p → Real → OAI.NumberTheory.Transcendence.Tensor.Plane → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env :=
  fun (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params) (c : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Geometry.Frame p) (t : Real) (P : OAI.NumberTheory.Transcendence.Tensor.Plane) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 52) ec76579_5155_1_150 (ec76579_5155_1_620 p c t P)

@[reducible] noncomputable def ec76579_5155_1_640 :
    OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params → OAI.NumberTheory.Transcendence.Tensor.Plane → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 31664) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 31664) ec76579_5155_1_199) :=
  fun (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params) (P : OAI.NumberTheory.Transcendence.Tensor.Plane) ↦ @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 31664) ec76579_5155_1_199 ec76579_5155_1_23 (ec76579_5155_1_619 p P)

@[reducible] noncomputable def ec76579_5155_1_642 :
    (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params) → OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Geometry.Frame p → Real → OAI.NumberTheory.Transcendence.Tensor.Plane → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 43952) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 43952) ec76579_5155_1_195) :=
  fun (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params) (c : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Geometry.Frame p) (t : Real) (P : OAI.NumberTheory.Transcendence.Tensor.Plane) ↦ @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 43952) ec76579_5155_1_195 (ec76579_5155_1_5 t) (ec76579_5155_1_624 p c t P)

@[reducible] noncomputable def ec76579_5155_1_648 :
    (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params) → OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Geometry.Frame p → Real → OAI.NumberTheory.Transcendence.Tensor.Plane → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 43952) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 43952) ec76579_5155_1_198) :=
  fun (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params) (c : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Geometry.Frame p) (t : Real) (P : OAI.NumberTheory.Transcendence.Tensor.Plane) ↦ @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 43952) ec76579_5155_1_198 ec76579_5155_1_29 (ec76579_5155_1_642 p c t P)

@[reducible] noncomputable def ec76579_5155_1_652 :
    OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params → OAI.NumberTheory.Transcendence.Tensor.Plane → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 31664) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 31664) ec76579_5155_1_207) :=
  fun (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params) (P : OAI.NumberTheory.Transcendence.Tensor.Plane) ↦ @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 31664) ec76579_5155_1_207 (ec76579_5155_1_281 P) (ec76579_5155_1_640 p P)

@[reducible] noncomputable def ec76579_5155_1_653 :
    (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params) → OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Geometry.Frame p → Real → OAI.NumberTheory.Transcendence.Tensor.Plane → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 43952) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 43952) ec76579_5155_1_208) :=
  fun (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params) (c : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Geometry.Frame p) (t : Real) (P : OAI.NumberTheory.Transcendence.Tensor.Plane) ↦ @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 43952) ec76579_5155_1_208 ec76579_5155_1_26 (ec76579_5155_1_648 p c t P)

@[reducible] noncomputable def ec76579_5155_1_657 :
    OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params → OAI.NumberTheory.Transcendence.Tensor.Plane → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env :=
  fun (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params) (P : OAI.NumberTheory.Transcendence.Tensor.Plane) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 31664) ec76579_5155_1_214 (ec76579_5155_1_652 p P)

@[reducible] noncomputable def ec76579_5155_1_667 :
    (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params) → OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Geometry.Frame p → Real → OAI.NumberTheory.Transcendence.Tensor.Plane → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 43952) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 43952) ec76579_5155_1_213) :=
  fun (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params) (c : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Geometry.Frame p) (t : Real) (P : OAI.NumberTheory.Transcendence.Tensor.Plane) ↦ @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 43952) ec76579_5155_1_213 ec76579_5155_1_25 (ec76579_5155_1_653 p c t P)

@[reducible] noncomputable def ec76579_5155_1_671 :
    (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params) → OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Geometry.Frame p → Real → OAI.NumberTheory.Transcendence.Tensor.Plane → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 43952) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 43952) ec76579_5155_1_223) :=
  fun (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params) (c : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Geometry.Frame p) (t : Real) (P : OAI.NumberTheory.Transcendence.Tensor.Plane) ↦ @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 43952) ec76579_5155_1_223 ec76579_5155_1_23 (ec76579_5155_1_667 p c t P)

@[reducible] noncomputable def ec76579_5155_1_672 :
    (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params) → OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Geometry.Frame p → Real → OAI.NumberTheory.Transcendence.Tensor.Plane → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 43952) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 43952) ec76579_5155_1_227) :=
  fun (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params) (c : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Geometry.Frame p) (t : Real) (P : OAI.NumberTheory.Transcendence.Tensor.Plane) ↦ @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 43952) ec76579_5155_1_227 (ec76579_5155_1_104 p c P) (ec76579_5155_1_671 p c t P)

@[reducible] noncomputable def ec76579_5155_1_678 :
    (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params) → OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Geometry.Frame p → Real → OAI.NumberTheory.Transcendence.Tensor.Plane → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 43952) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 43952) ec76579_5155_1_234) :=
  fun (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params) (c : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Geometry.Frame p) (t : Real) (P : OAI.NumberTheory.Transcendence.Tensor.Plane) ↦ @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 43952) ec76579_5155_1_234 (ec76579_5155_1_52 p c P) (ec76579_5155_1_672 p c t P)

@[reducible] noncomputable def ec76579_5155_1_683 :
    (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params) → OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Geometry.Frame p → Real → OAI.NumberTheory.Transcendence.Tensor.Plane → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 43952) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 43952) ec76579_5155_1_238) :=
  fun (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params) (c : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Geometry.Frame p) (t : Real) (P : OAI.NumberTheory.Transcendence.Tensor.Plane) ↦ @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 43952) ec76579_5155_1_238 (ec76579_5155_1_394 p P) (ec76579_5155_1_678 p c t P)

@[reducible] noncomputable def ec76579_5155_1_688 :
    (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params) → OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Geometry.Frame p → Real → OAI.NumberTheory.Transcendence.Tensor.Plane → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 43952) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 43952) ec76579_5155_1_247) :=
  fun (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params) (c : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Geometry.Frame p) (t : Real) (P : OAI.NumberTheory.Transcendence.Tensor.Plane) ↦ @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 43952) ec76579_5155_1_247 (ec76579_5155_1_193 p) (ec76579_5155_1_683 p c t P)

@[reducible] noncomputable def ec76579_5155_1_692 :
    (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params) → OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Geometry.Frame p → Real → OAI.NumberTheory.Transcendence.Tensor.Plane → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 43952) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 43952) ec76579_5155_1_255) :=
  fun (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params) (c : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Geometry.Frame p) (t : Real) (P : OAI.NumberTheory.Transcendence.Tensor.Plane) ↦ @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 43952) ec76579_5155_1_255 (ec76579_5155_1_281 P) (ec76579_5155_1_688 p c t P)

@[reducible] noncomputable def ec76579_5155_1_696 :
    (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params) → OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Geometry.Frame p → Real → OAI.NumberTheory.Transcendence.Tensor.Plane → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env :=
  fun (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params) (c : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Geometry.Frame p) (t : Real) (P : OAI.NumberTheory.Transcendence.Tensor.Plane) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 43952) ec76579_5155_1_261 (ec76579_5155_1_692 p c t P)

@[reducible] noncomputable def ec76579_5155_1_984 :
    OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params → OAI.NumberTheory.Transcendence.Tensor.Plane → Real :=
  fun (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params) (P : OAI.NumberTheory.Transcendence.Tensor.Plane) ↦ ec76579_5155_1_386 p P

@[reducible] noncomputable def ec76579_5155_1_985 :
    OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params → OAI.NumberTheory.Transcendence.Tensor.Plane → Real :=
  fun (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params) (P : OAI.NumberTheory.Transcendence.Tensor.Plane) ↦ ec76579_5155_1_405 p P

@[reducible] noncomputable def ec76579_5155_1_986 :
    OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params → OAI.NumberTheory.Transcendence.Tensor.Plane → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env :=
  fun (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params) (P : OAI.NumberTheory.Transcendence.Tensor.Plane) ↦ ec76579_5155_1_500 p P

@[reducible] noncomputable def ec76579_5155_1_997 :
    OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params → OAI.NumberTheory.Transcendence.Tensor.Plane → Real → Prop :=
  fun (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params) (P : OAI.NumberTheory.Transcendence.Tensor.Plane) ↦ ec76579_5155_1_391 p P

@[reducible] noncomputable def ec76579_5155_1_1005 :
    (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params) → OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Geometry.Frame p → OAI.NumberTheory.Transcendence.Tensor.Plane → Real :=
  fun (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params) (c : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Geometry.Frame p) (P : OAI.NumberTheory.Transcendence.Tensor.Plane) ↦ ec76579_5155_1_79 p c P

@[reducible] noncomputable def ec76579_5155_1_1010 :
    (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params) → OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Geometry.Frame p → Real → OAI.NumberTheory.Transcendence.Tensor.Plane → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env :=
  fun (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params) (c : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Geometry.Frame p) (t : Real) (P : OAI.NumberTheory.Transcendence.Tensor.Plane) ↦ ec76579_5155_1_292 p c t P

@[reducible] noncomputable def ec76579_5155_1_1023 :
    (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params) → OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Geometry.Frame p → Real → OAI.NumberTheory.Transcendence.Tensor.Plane → Real :=
  fun (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params) (c : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Geometry.Frame p) (t : Real) (P : OAI.NumberTheory.Transcendence.Tensor.Plane) ↦ ec76579_5155_1_157 p c t P

@[reducible] noncomputable def ec76579_5155_1_1025 :
    (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params) → OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Geometry.Frame p → Real → OAI.NumberTheory.Transcendence.Tensor.Plane → Real :=
  fun (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params) (c : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Geometry.Frame p) (t : Real) (P : OAI.NumberTheory.Transcendence.Tensor.Plane) ↦ ec76579_5155_1_376 p c t P

@[reducible] noncomputable def ec76579_5155_1_1027 :
    (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params) → OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Geometry.Frame p → Real → OAI.NumberTheory.Transcendence.Tensor.Plane → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 4) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 4) (nat_lit 1)) :=
  fun (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params) (c : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Geometry.Frame p) (t : Real) (P : OAI.NumberTheory.Transcendence.Tensor.Plane) ↦ ec76579_5155_1_380 p c t P

@[reducible] noncomputable def ec76579_5155_1_1039 :
    (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params) → OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Geometry.Frame p → Real → OAI.NumberTheory.Transcendence.Tensor.Plane → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 52) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 52) ec76579_5155_1_67) :=
  fun (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params) (c : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Geometry.Frame p) (t : Real) (P : OAI.NumberTheory.Transcendence.Tensor.Plane) ↦ ec76579_5155_1_549 p c t P

@[reducible] noncomputable def ec76579_5155_1_1040 :
    (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params) → OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Geometry.Frame p → Real → OAI.NumberTheory.Transcendence.Tensor.Plane → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env :=
  fun (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params) (c : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Geometry.Frame p) (t : Real) (P : OAI.NumberTheory.Transcendence.Tensor.Plane) ↦ ec76579_5155_1_402 p c t P

@[reducible] noncomputable def ec76579_5155_1_1044 :
    (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params) → OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Geometry.Frame p → Real → OAI.NumberTheory.Transcendence.Tensor.Plane → Real :=
  fun (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params) (c : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Geometry.Frame p) (t : Real) (P : OAI.NumberTheory.Transcendence.Tensor.Plane) ↦ ec76579_5155_1_361 p c t P

@[reducible] noncomputable def ec76579_5155_1_1045 :
    (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params) → OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Geometry.Frame p → Real → OAI.NumberTheory.Transcendence.Tensor.Plane → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env :=
  fun (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params) (c : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Geometry.Frame p) (t : Real) (P : OAI.NumberTheory.Transcendence.Tensor.Plane) ↦ ec76579_5155_1_522 p c t P

@[reducible] noncomputable def ec76579_5155_1_1068 :
    (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params) → OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Geometry.Frame p → Real → OAI.NumberTheory.Transcendence.Tensor.Plane → Real :=
  fun (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params) (c : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Geometry.Frame p) (t : Real) (P : OAI.NumberTheory.Transcendence.Tensor.Plane) ↦ ec76579_5155_1_122 p c t P

@[reducible] noncomputable def ec76579_5155_1_1070 :
    (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params) → OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Geometry.Frame p → Real → OAI.NumberTheory.Transcendence.Tensor.Plane → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env :=
  fun (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params) (c : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Geometry.Frame p) (t : Real) (P : OAI.NumberTheory.Transcendence.Tensor.Plane) ↦ ec76579_5155_1_589 p c t P

@[reducible] noncomputable def ec76579_5155_1_1071 :
    (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params) → OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Geometry.Frame p → Real → OAI.NumberTheory.Transcendence.Tensor.Plane → Real :=
  fun (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params) (c : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Geometry.Frame p) (t : Real) (P : OAI.NumberTheory.Transcendence.Tensor.Plane) ↦ ec76579_5155_1_134 p c t P

@[reducible] noncomputable def ec76579_5155_1_1084 :
    (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params) → OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Geometry.Frame p → Real → OAI.NumberTheory.Transcendence.Tensor.Plane → Real :=
  fun (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params) (c : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Geometry.Frame p) (t : Real) (P : OAI.NumberTheory.Transcendence.Tensor.Plane) ↦ ec76579_5155_1_351 p c t P

@[reducible] noncomputable def ec76579_5155_1_1088 :
    (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params) → OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Geometry.Frame p → Real → OAI.NumberTheory.Transcendence.Tensor.Plane → Real :=
  fun (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params) (c : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Geometry.Frame p) (t : Real) (P : OAI.NumberTheory.Transcendence.Tensor.Plane) ↦ ec76579_5155_1_364 p c t P

@[reducible] noncomputable def ec76579_5155_1_1103 :
    OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params → OAI.NumberTheory.Transcendence.Tensor.Plane → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env :=
  fun (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params) (P : OAI.NumberTheory.Transcendence.Tensor.Plane) ↦ ec76579_5155_1_986 p P

@[reducible] noncomputable def ec76579_5155_1_1104 :
    OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params → OAI.NumberTheory.Transcendence.Tensor.Plane → Real :=
  fun (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params) (P : OAI.NumberTheory.Transcendence.Tensor.Plane) ↦ ec76579_5155_1_985 p P

@[reducible] noncomputable def ec76579_5155_1_1105 :
    OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params → OAI.NumberTheory.Transcendence.Tensor.Plane → Real :=
  fun (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params) (P : OAI.NumberTheory.Transcendence.Tensor.Plane) ↦ ec76579_5155_1_984 p P

@[reducible] noncomputable def ec76579_5155_1_1108 :
    (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params) → OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Geometry.Frame p → OAI.NumberTheory.Transcendence.Tensor.Plane → Real :=
  fun (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params) (c : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Geometry.Frame p) (P : OAI.NumberTheory.Transcendence.Tensor.Plane) ↦ ec76579_5155_1_1005 p c P

@[reducible] noncomputable def ec76579_5155_1_1110 :
    (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params) → OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Geometry.Frame p → Real → OAI.NumberTheory.Transcendence.Tensor.Plane → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env :=
  fun (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params) (c : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Geometry.Frame p) (t : Real) (P : OAI.NumberTheory.Transcendence.Tensor.Plane) ↦ ec76579_5155_1_1045 p c t P

@[reducible] noncomputable def ec76579_5155_1_1113 :
    (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params) → OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Geometry.Frame p → Real → OAI.NumberTheory.Transcendence.Tensor.Plane → Real :=
  fun (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params) (c : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Geometry.Frame p) (t : Real) (P : OAI.NumberTheory.Transcendence.Tensor.Plane) ↦ ec76579_5155_1_1071 p c t P

@[reducible] noncomputable def ec76579_5155_1_1117 :
    (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params) → OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Geometry.Frame p → Real → OAI.NumberTheory.Transcendence.Tensor.Plane → Real :=
  fun (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params) (c : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Geometry.Frame p) (t : Real) (P : OAI.NumberTheory.Transcendence.Tensor.Plane) ↦ ec76579_5155_1_1023 p c t P

@[reducible] noncomputable def ec76579_5155_1_1119 :
    (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params) → OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Geometry.Frame p → Real → OAI.NumberTheory.Transcendence.Tensor.Plane → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 52) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 52) ec76579_5155_1_67) :=
  fun (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params) (c : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Geometry.Frame p) (t : Real) (P : OAI.NumberTheory.Transcendence.Tensor.Plane) ↦ ec76579_5155_1_1039 p c t P

@[reducible] noncomputable def ec76579_5155_1_1120 :
    (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params) → OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Geometry.Frame p → Real → OAI.NumberTheory.Transcendence.Tensor.Plane → Real :=
  fun (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params) (c : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Geometry.Frame p) (t : Real) (P : OAI.NumberTheory.Transcendence.Tensor.Plane) ↦ ec76579_5155_1_1084 p c t P

@[reducible] noncomputable def ec76579_5155_1_1127 :
    (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params) → OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Geometry.Frame p → Real → OAI.NumberTheory.Transcendence.Tensor.Plane → Real :=
  fun (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params) (c : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Geometry.Frame p) (t : Real) (P : OAI.NumberTheory.Transcendence.Tensor.Plane) ↦ ec76579_5155_1_1025 p c t P

@[reducible] noncomputable def ec76579_5155_1_1129 :
    (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params) → OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Geometry.Frame p → Real → OAI.NumberTheory.Transcendence.Tensor.Plane → Real :=
  fun (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params) (c : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Geometry.Frame p) (t : Real) (P : OAI.NumberTheory.Transcendence.Tensor.Plane) ↦ ec76579_5155_1_1068 p c t P

@[reducible] noncomputable def ec76579_5155_1_1131 :
    (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params) → OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Geometry.Frame p → Real → OAI.NumberTheory.Transcendence.Tensor.Plane → Real :=
  fun (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params) (c : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Geometry.Frame p) (t : Real) (P : OAI.NumberTheory.Transcendence.Tensor.Plane) ↦ ec76579_5155_1_1044 p c t P

@[reducible] noncomputable def ec76579_5155_1_1137 :
    (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params) → OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Geometry.Frame p → OAI.NumberTheory.Transcendence.Tensor.Plane → Real :=
  fun (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params) (c : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Geometry.Frame p) (P : OAI.NumberTheory.Transcendence.Tensor.Plane) ↦ ec76579_5155_1_1108 p c P

@[reducible] noncomputable def ec76579_5155_1_1140 :
    (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params) → OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Geometry.Frame p → Real → OAI.NumberTheory.Transcendence.Tensor.Plane → Real :=
  fun (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params) (c : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Geometry.Frame p) (t : Real) (P : OAI.NumberTheory.Transcendence.Tensor.Plane) ↦ ec76579_5155_1_1117 p c t P

@[reducible] noncomputable def ec76579_5155_1_1141 :
    (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params) → OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Geometry.Frame p → Real → OAI.NumberTheory.Transcendence.Tensor.Plane → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env :=
  fun (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params) (c : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Geometry.Frame p) (t : Real) (P : OAI.NumberTheory.Transcendence.Tensor.Plane) ↦ ec76579_5155_1_1110 p c t P

@[reducible] noncomputable def ec76579_5155_1_1142 :
    (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params) → OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Geometry.Frame p → Real → OAI.NumberTheory.Transcendence.Tensor.Plane → Real :=
  fun (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params) (c : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Geometry.Frame p) (t : Real) (P : OAI.NumberTheory.Transcendence.Tensor.Plane) ↦ ec76579_5155_1_1129 p c t P

@[reducible] noncomputable def ec76579_5155_1_1143 :
    (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params) → OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Geometry.Frame p → Real → OAI.NumberTheory.Transcendence.Tensor.Plane → Real :=
  fun (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params) (c : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Geometry.Frame p) (t : Real) (P : OAI.NumberTheory.Transcendence.Tensor.Plane) ↦ ec76579_5155_1_1131 p c t P

@[reducible] noncomputable def ec76579_5155_1_1145 :
    (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params) → OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Geometry.Frame p → Real → OAI.NumberTheory.Transcendence.Tensor.Plane → Real :=
  fun (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params) (c : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Geometry.Frame p) (t : Real) (P : OAI.NumberTheory.Transcendence.Tensor.Plane) ↦ ec76579_5155_1_1113 p c t P

@[reducible] noncomputable def ec76579_5155_1_1150 :
    OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params → OAI.NumberTheory.Transcendence.Tensor.Plane → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env :=
  fun (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params) (P : OAI.NumberTheory.Transcendence.Tensor.Plane) ↦ ec76579_5155_1_1103 p P

@[reducible] noncomputable def ec76579_5155_1_1151 :
    OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params → OAI.NumberTheory.Transcendence.Tensor.Plane → Real :=
  fun (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params) (P : OAI.NumberTheory.Transcendence.Tensor.Plane) ↦ ec76579_5155_1_1105 p P

@[reducible] noncomputable def ec76579_5155_1_1153 :
    OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params → OAI.NumberTheory.Transcendence.Tensor.Plane → Real :=
  fun (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params) (P : OAI.NumberTheory.Transcendence.Tensor.Plane) ↦ ec76579_5155_1_1104 p P

@[reducible] noncomputable def ec76579_5155_1_1156 :
    (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params) → OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Geometry.Frame p → Real → OAI.NumberTheory.Transcendence.Tensor.Plane → Real :=
  fun (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params) (c : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Geometry.Frame p) (t : Real) (P : OAI.NumberTheory.Transcendence.Tensor.Plane) ↦ ec76579_5155_1_1131 p c t P

@[reducible] noncomputable def ec76579_5155_1_1157 :
    (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params) → OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Geometry.Frame p → Real → OAI.NumberTheory.Transcendence.Tensor.Plane → Real :=
  fun (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params) (c : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Geometry.Frame p) (t : Real) (P : OAI.NumberTheory.Transcendence.Tensor.Plane) ↦ ec76579_5155_1_1113 p c t P

@[reducible] noncomputable def ec76579_5155_1_1160 :
    (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params) → OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Geometry.Frame p → Real → OAI.NumberTheory.Transcendence.Tensor.Plane → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 52) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 52) ec76579_5155_1_67) :=
  fun (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params) (c : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Geometry.Frame p) (t : Real) (P : OAI.NumberTheory.Transcendence.Tensor.Plane) ↦ ec76579_5155_1_1119 p c t P

@[reducible] noncomputable def ec76579_5155_1_1161 :
    (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params) → OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Geometry.Frame p → Real → OAI.NumberTheory.Transcendence.Tensor.Plane → Real :=
  fun (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params) (c : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Geometry.Frame p) (t : Real) (P : OAI.NumberTheory.Transcendence.Tensor.Plane) ↦ ec76579_5155_1_1127 p c t P

@[reducible] noncomputable def ec76579_5155_1_1174 :
    OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params → OAI.NumberTheory.Transcendence.Tensor.Plane → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env :=
  fun (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params) (P : OAI.NumberTheory.Transcendence.Tensor.Plane) ↦ ec76579_5155_1_1150 p P

@[reducible] noncomputable def ec76579_5155_1_1175 :
    OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params → OAI.NumberTheory.Transcendence.Tensor.Plane → Real :=
  fun (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params) (P : OAI.NumberTheory.Transcendence.Tensor.Plane) ↦ ec76579_5155_1_1151 p P

@[reducible] noncomputable def ec76579_5155_1_1178 :
    OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params → OAI.NumberTheory.Transcendence.Tensor.Plane → Real :=
  fun (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params) (P : OAI.NumberTheory.Transcendence.Tensor.Plane) ↦ ec76579_5155_1_1151 p P

@[reducible] noncomputable def ec76579_5155_1_1180 :
    OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params → OAI.NumberTheory.Transcendence.Tensor.Plane → Real :=
  fun (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params) (P : OAI.NumberTheory.Transcendence.Tensor.Plane) ↦ ec76579_5155_1_1153 p P

@[reducible] noncomputable def ec76579_5155_1_1184 :
    (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params) → OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Geometry.Frame p → Real → OAI.NumberTheory.Transcendence.Tensor.Plane → Real :=
  fun (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params) (c : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Geometry.Frame p) (t : Real) (P : OAI.NumberTheory.Transcendence.Tensor.Plane) ↦ ec76579_5155_1_1157 p c t P

@[reducible] noncomputable def ec76579_5155_1_1188 :
    (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params) → OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Geometry.Frame p → Real → OAI.NumberTheory.Transcendence.Tensor.Plane → Real :=
  fun (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params) (c : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Geometry.Frame p) (t : Real) (P : OAI.NumberTheory.Transcendence.Tensor.Plane) ↦ ec76579_5155_1_1156 p c t P

@[reducible] noncomputable def ec76579_5155_1_1190 :
    (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params) → OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Geometry.Frame p → Real → OAI.NumberTheory.Transcendence.Tensor.Plane → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 52) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 52) ec76579_5155_1_67) :=
  fun (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params) (c : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Geometry.Frame p) (t : Real) (P : OAI.NumberTheory.Transcendence.Tensor.Plane) ↦ ec76579_5155_1_1160 p c t P

@[reducible] noncomputable def ec76579_5155_1_1191 :
    (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params) → OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Geometry.Frame p → Real → OAI.NumberTheory.Transcendence.Tensor.Plane → Real :=
  fun (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params) (c : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Geometry.Frame p) (t : Real) (P : OAI.NumberTheory.Transcendence.Tensor.Plane) ↦ ec76579_5155_1_1161 p c t P

@[reducible] noncomputable def ec76579_5155_1_1200 :
    OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params → OAI.NumberTheory.Transcendence.Tensor.Plane → Real :=
  fun (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params) (P : OAI.NumberTheory.Transcendence.Tensor.Plane) ↦ ec76579_5155_1_985 p P

@[reducible] noncomputable def ec76579_5155_1_1201 :
    OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params → OAI.NumberTheory.Transcendence.Tensor.Plane → Real :=
  fun (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params) (P : OAI.NumberTheory.Transcendence.Tensor.Plane) ↦ ec76579_5155_1_984 p P

@[reducible] noncomputable def ec76579_5155_1_1205 :
    (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params) → OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Geometry.Frame p → OAI.NumberTheory.Transcendence.Tensor.Plane → Real :=
  fun (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params) (c : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Geometry.Frame p) (P : OAI.NumberTheory.Transcendence.Tensor.Plane) ↦ ec76579_5155_1_1005 p c P

@[reducible] noncomputable def ec76579_5155_1_1206 :
    (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params) → OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Geometry.Frame p → Real → OAI.NumberTheory.Transcendence.Tensor.Plane → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env :=
  fun (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params) (c : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Geometry.Frame p) (t : Real) (P : OAI.NumberTheory.Transcendence.Tensor.Plane) ↦ ec76579_5155_1_1040 p c t P

@[reducible] noncomputable def ec76579_5155_1_1207 :
    (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params) → OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Geometry.Frame p → Real → OAI.NumberTheory.Transcendence.Tensor.Plane → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 4) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 4) (nat_lit 1)) :=
  fun (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params) (c : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Geometry.Frame p) (t : Real) (P : OAI.NumberTheory.Transcendence.Tensor.Plane) ↦ ec76579_5155_1_1027 p c t P

@[reducible] noncomputable def ec76579_5155_1_1209 :
    (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params) → OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Geometry.Frame p → Real → OAI.NumberTheory.Transcendence.Tensor.Plane → Real :=
  fun (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params) (c : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Geometry.Frame p) (t : Real) (P : OAI.NumberTheory.Transcendence.Tensor.Plane) ↦ ec76579_5155_1_1071 p c t P

@[reducible] noncomputable def ec76579_5155_1_1211 :
    (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params) → OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Geometry.Frame p → Real → OAI.NumberTheory.Transcendence.Tensor.Plane → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 52) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 52) ec76579_5155_1_67) :=
  fun (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params) (c : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Geometry.Frame p) (t : Real) (P : OAI.NumberTheory.Transcendence.Tensor.Plane) ↦ ec76579_5155_1_1039 p c t P

@[reducible] noncomputable def ec76579_5155_1_1212 :
    (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params) → OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Geometry.Frame p → Real → OAI.NumberTheory.Transcendence.Tensor.Plane → Real :=
  fun (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params) (c : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Geometry.Frame p) (t : Real) (P : OAI.NumberTheory.Transcendence.Tensor.Plane) ↦ ec76579_5155_1_1023 p c t P

@[reducible] noncomputable def ec76579_5155_1_1215 :
    (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params) → OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Geometry.Frame p → Real → OAI.NumberTheory.Transcendence.Tensor.Plane → Real :=
  fun (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params) (c : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Geometry.Frame p) (t : Real) (P : OAI.NumberTheory.Transcendence.Tensor.Plane) ↦ ec76579_5155_1_1088 p c t P

@[reducible] noncomputable def ec76579_5155_1_1216 :
    (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params) → OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Geometry.Frame p → Real → OAI.NumberTheory.Transcendence.Tensor.Plane → Real :=
  fun (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params) (c : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Geometry.Frame p) (t : Real) (P : OAI.NumberTheory.Transcendence.Tensor.Plane) ↦ ec76579_5155_1_1084 p c t P

@[reducible] noncomputable def ec76579_5155_1_1219 :
    (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params) → OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Geometry.Frame p → Real → OAI.NumberTheory.Transcendence.Tensor.Plane → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env :=
  fun (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params) (c : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Geometry.Frame p) (t : Real) (P : OAI.NumberTheory.Transcendence.Tensor.Plane) ↦ ec76579_5155_1_1045 p c t P

@[reducible] noncomputable def ec76579_5155_1_1220 :
    (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params) → OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Geometry.Frame p → Real → OAI.NumberTheory.Transcendence.Tensor.Plane → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env :=
  fun (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params) (c : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Geometry.Frame p) (t : Real) (P : OAI.NumberTheory.Transcendence.Tensor.Plane) ↦ ec76579_5155_1_1070 p c t P

@[reducible] noncomputable def ec76579_5155_1_1229 :
    (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params) → OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Geometry.Frame p → Real → OAI.NumberTheory.Transcendence.Tensor.Plane → Real :=
  fun (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params) (c : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Geometry.Frame p) (t : Real) (P : OAI.NumberTheory.Transcendence.Tensor.Plane) ↦ ec76579_5155_1_1068 p c t P

@[reducible] noncomputable def ec76579_5155_1_1232 :
    (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params) → OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Geometry.Frame p → Real → OAI.NumberTheory.Transcendence.Tensor.Plane → Real :=
  fun (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params) (c : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Geometry.Frame p) (t : Real) (P : OAI.NumberTheory.Transcendence.Tensor.Plane) ↦ ec76579_5155_1_1044 p c t P

@[reducible] noncomputable def ec76579_5155_1_1235 :
    (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params) → OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Geometry.Frame p → OAI.NumberTheory.Transcendence.Tensor.Plane → Real :=
  fun (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params) (c : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Geometry.Frame p) (P : OAI.NumberTheory.Transcendence.Tensor.Plane) ↦ ec76579_5155_1_1205 p c P

@[reducible] noncomputable def ec76579_5155_1_1237 :
    (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params) → OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Geometry.Frame p → Real → OAI.NumberTheory.Transcendence.Tensor.Plane → Real :=
  fun (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params) (c : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Geometry.Frame p) (t : Real) (P : OAI.NumberTheory.Transcendence.Tensor.Plane) ↦ ec76579_5155_1_1232 p c t P

@[reducible] noncomputable def ec76579_5155_1_1240 :
    (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params) → OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Geometry.Frame p → Real → OAI.NumberTheory.Transcendence.Tensor.Plane → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env :=
  fun (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params) (c : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Geometry.Frame p) (t : Real) (P : OAI.NumberTheory.Transcendence.Tensor.Plane) ↦ ec76579_5155_1_1219 p c t P

@[reducible] noncomputable def ec76579_5155_1_1241 :
    (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params) → OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Geometry.Frame p → Real → OAI.NumberTheory.Transcendence.Tensor.Plane → Real :=
  fun (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params) (c : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Geometry.Frame p) (t : Real) (P : OAI.NumberTheory.Transcendence.Tensor.Plane) ↦ ec76579_5155_1_1229 p c t P

@[reducible] noncomputable def ec76579_5155_1_1242 :
    (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params) → OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Geometry.Frame p → Real → OAI.NumberTheory.Transcendence.Tensor.Plane → Real :=
  fun (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params) (c : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Geometry.Frame p) (t : Real) (P : OAI.NumberTheory.Transcendence.Tensor.Plane) ↦ ec76579_5155_1_1212 p c t P

@[reducible] noncomputable def ec76579_5155_1_1246 :
    OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params → OAI.NumberTheory.Transcendence.Tensor.Plane → Real :=
  fun (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params) (P : OAI.NumberTheory.Transcendence.Tensor.Plane) ↦ ec76579_5155_1_1201 p P

@[reducible] noncomputable def ec76579_5155_1_1247 :
    OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params → OAI.NumberTheory.Transcendence.Tensor.Plane → Real :=
  fun (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params) (P : OAI.NumberTheory.Transcendence.Tensor.Plane) ↦ ec76579_5155_1_1200 p P

@[reducible] noncomputable def ec76579_5155_1_1250 :
    (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params) → OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Geometry.Frame p → Real → OAI.NumberTheory.Transcendence.Tensor.Plane → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 4) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 4) (nat_lit 1)) :=
  fun (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params) (c : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Geometry.Frame p) (t : Real) (P : OAI.NumberTheory.Transcendence.Tensor.Plane) ↦ ec76579_5155_1_1207 p c t P

@[reducible] noncomputable def ec76579_5155_1_1253 :
    (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params) → OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Geometry.Frame p → Real → OAI.NumberTheory.Transcendence.Tensor.Plane → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env :=
  fun (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params) (c : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Geometry.Frame p) (t : Real) (P : OAI.NumberTheory.Transcendence.Tensor.Plane) ↦ ec76579_5155_1_1206 p c t P

@[reducible] noncomputable def ec76579_5155_1_1256 :
    (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params) → OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Geometry.Frame p → Real → OAI.NumberTheory.Transcendence.Tensor.Plane → Real :=
  fun (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params) (c : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Geometry.Frame p) (t : Real) (P : OAI.NumberTheory.Transcendence.Tensor.Plane) ↦ ec76579_5155_1_1229 p c t P

@[reducible] noncomputable def ec76579_5155_1_1258 :
    (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params) → OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Geometry.Frame p → Real → OAI.NumberTheory.Transcendence.Tensor.Plane → Real :=
  fun (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params) (c : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Geometry.Frame p) (t : Real) (P : OAI.NumberTheory.Transcendence.Tensor.Plane) ↦ ec76579_5155_1_1232 p c t P

@[reducible] noncomputable def ec76579_5155_1_1262 :
    (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params) → OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Geometry.Frame p → Real → OAI.NumberTheory.Transcendence.Tensor.Plane → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env :=
  fun (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params) (c : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Geometry.Frame p) (t : Real) (P : OAI.NumberTheory.Transcendence.Tensor.Plane) ↦ ec76579_5155_1_1220 p c t P

@[reducible] noncomputable def ec76579_5155_1_1266 :
    (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params) → OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Geometry.Frame p → Real → OAI.NumberTheory.Transcendence.Tensor.Plane → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 52) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 52) ec76579_5155_1_67) :=
  fun (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params) (c : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Geometry.Frame p) (t : Real) (P : OAI.NumberTheory.Transcendence.Tensor.Plane) ↦ ec76579_5155_1_1211 p c t P

@[reducible] noncomputable def ec76579_5155_1_1267 :
    (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params) → OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Geometry.Frame p → Real → OAI.NumberTheory.Transcendence.Tensor.Plane → Real :=
  fun (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params) (c : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Geometry.Frame p) (t : Real) (P : OAI.NumberTheory.Transcendence.Tensor.Plane) ↦ ec76579_5155_1_1215 p c t P

@[reducible] noncomputable def ec76579_5155_1_1273 :
    OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params → OAI.NumberTheory.Transcendence.Tensor.Plane → Real :=
  fun (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params) (P : OAI.NumberTheory.Transcendence.Tensor.Plane) ↦ ec76579_5155_1_1246 p P

@[reducible] noncomputable def ec76579_5155_1_1276 :
    OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params → OAI.NumberTheory.Transcendence.Tensor.Plane → Real :=
  fun (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params) (P : OAI.NumberTheory.Transcendence.Tensor.Plane) ↦ ec76579_5155_1_1246 p P

@[reducible] noncomputable def ec76579_5155_1_1278 :
    OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params → OAI.NumberTheory.Transcendence.Tensor.Plane → Real :=
  fun (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params) (P : OAI.NumberTheory.Transcendence.Tensor.Plane) ↦ ec76579_5155_1_1247 p P

@[reducible] noncomputable def ec76579_5155_1_1282 :
    (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params) → OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Geometry.Frame p → Real → OAI.NumberTheory.Transcendence.Tensor.Plane → Real :=
  fun (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params) (c : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Geometry.Frame p) (t : Real) (P : OAI.NumberTheory.Transcendence.Tensor.Plane) ↦ ec76579_5155_1_1258 p c t P

@[reducible] noncomputable def ec76579_5155_1_1283 :
    (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params) → OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Geometry.Frame p → Real → OAI.NumberTheory.Transcendence.Tensor.Plane → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env :=
  fun (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params) (c : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Geometry.Frame p) (t : Real) (P : OAI.NumberTheory.Transcendence.Tensor.Plane) ↦ ec76579_5155_1_1253 p c t P

@[reducible] noncomputable def ec76579_5155_1_1286 :
    (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params) → OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Geometry.Frame p → Real → OAI.NumberTheory.Transcendence.Tensor.Plane → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 4) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 4) (nat_lit 1)) :=
  fun (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params) (c : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Geometry.Frame p) (t : Real) (P : OAI.NumberTheory.Transcendence.Tensor.Plane) ↦ ec76579_5155_1_1250 p c t P

@[reducible] noncomputable def ec76579_5155_1_1287 :
    (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params) → OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Geometry.Frame p → Real → OAI.NumberTheory.Transcendence.Tensor.Plane → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 52) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 52) ec76579_5155_1_67) :=
  fun (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params) (c : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Geometry.Frame p) (t : Real) (P : OAI.NumberTheory.Transcendence.Tensor.Plane) ↦ ec76579_5155_1_1266 p c t P

@[reducible] noncomputable def ec76579_5155_1_1289 :
    (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params) → OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Geometry.Frame p → Real → OAI.NumberTheory.Transcendence.Tensor.Plane → Real :=
  fun (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params) (c : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Geometry.Frame p) (t : Real) (P : OAI.NumberTheory.Transcendence.Tensor.Plane) ↦ ec76579_5155_1_1267 p c t P

@[reducible] noncomputable def ec76579_5155_1_1293 :
    (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params) → OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Geometry.Frame p → Real → OAI.NumberTheory.Transcendence.Tensor.Plane → Real :=
  fun (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params) (c : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Geometry.Frame p) (t : Real) (P : OAI.NumberTheory.Transcendence.Tensor.Plane) ↦ ec76579_5155_1_1256 p c t P

@[reducible] noncomputable def ec76579_5155_1_1297 :
    (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params) → OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Geometry.Frame p → Real → OAI.NumberTheory.Transcendence.Tensor.Plane → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env :=
  fun (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params) (c : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Geometry.Frame p) (t : Real) (P : OAI.NumberTheory.Transcendence.Tensor.Plane) ↦ ec76579_5155_1_1262 p c t P

/-! ## Slope geometry -/

/-- Second-to-first coordinate ratio (`ell/s`) as a function of slope. -/
def ratio (t : ℝ) : ℝ := (t - c.Ix.hi) / c.gap

/-- Lower endpoint of times in the output sector. -/
def openTime : ℝ := (c.ratio c.Iw.hi)⁻¹

/-- Upper endpoint of times in the output sector. -/
def closeTime : ℝ := (c.ratio c.Iw.lo)⁻¹

end Frame

end OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Geometry
end
end

section
-- module Solutions.OAIQ846ER.ExtendedRiemannHypothesis_Reflection_Fan_Basic
attribute [-instance] _root_.OAI.NumberTheory.ExtendedRiemannHypothesis.Cell.instSetLikePlane _root_.OAI.NumberTheory.ExtendedRiemannHypothesis.Pair.instCoeFunForallPlaneReal _root_.OAI.NumberTheory.ExtendedRiemannHypothesis.Profile.instFunLikePlaneReal _root_.OAI.NumberTheory.ExtendedRiemannHypothesis.instFunLikePLPlaneReal _root_.OAI.NumberTheory.Transcendence.Arith.Place.instFactForallIsOpenUnitsCompletionCoeSubgroupSubgroup _root_.OAI.NumberTheory.Transcendence.Arith.instSMulCommClassAlgEquivRingOfIntegers_solutions _root_.OAI.NumberTheory.Transcendence.numberField_map _root_.OAI.NumberTheory.Transcendence.zhatFact
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

/-!
# Slope fans

The partitions of the momentum plane used in Section "A partition into angular sectors".
They use two linear forms, cutting first on the sign of the first form and then on
the ratio of the second to the first form. There is no requirement that
consecutive cuts be distinct.

The open bins are disjoint. The closed bins cover the plane; each is obtained from
the corresponding open bin by replacing all the strict inequalities with weak
inequalities. In particular an empty open bin between coincident cuts still has
a closed bin.
-/

section
noncomputable section

open OAI.NumberTheory.Transcendence.Tensor (Plane)
open scoped RealInnerProductSpace

namespace OAI.NumberTheory.ExtendedRiemannHypothesis

/-- A slope fan with `n` bounded intervals, two tails, and one back half. -/
structure Fan (n : ℕ) where
  /-- denominator -/
  x : Plane
  /-- numerator -/
  y : Plane
  x_ne_zero : x ≠ 0
  diff_ne (r : ℝ) : y - r • x ≠ 0
  cut : Fin (n+1) → ℝ
  mono : Monotone cut

namespace Fan
variable {n : ℕ} (f : Fan n)

/-- The open sectors. -/
def inside : Bin n → Set Plane
  | .back => {P | ⟪f.x, P⟫ < 0}
  | .low => {P | 0 < ⟪f.x, P⟫ ∧ ⟪f.y, P⟫ < f.cut 0 * ⟪f.x, P⟫}
  | .mid i => {P | 0 < ⟪f.x, P⟫ ∧ f.cut i.castSucc * ⟪f.x, P⟫ < ⟪f.y, P⟫ ∧
                     ⟪f.y, P⟫ < f.cut i.succ * ⟪f.x, P⟫}
  | .high => {P | 0 < ⟪f.x, P⟫ ∧ f.cut (Fin.last _) * ⟪f.x, P⟫ < ⟪f.y, P⟫}

/-- The closed sectors. -/
def cover : Bin n → Set Plane
  | .back => {P | ⟪f.x, P⟫ ≤ 0}
  | .low => {P | 0 ≤ ⟪f.x, P⟫ ∧ ⟪f.y, P⟫ ≤ f.cut 0 * ⟪f.x, P⟫}
  | .mid i => {P | 0 ≤ ⟪f.x, P⟫ ∧ f.cut i.castSucc * ⟪f.x, P⟫ ≤ ⟪f.y, P⟫ ∧
                     ⟪f.y, P⟫ ≤ f.cut i.succ * ⟪f.x, P⟫}
  | .high => {P | 0 ≤ ⟪f.x, P⟫ ∧ f.cut (Fin.last _) * ⟪f.x, P⟫ ≤ ⟪f.y, P⟫}

end Fan
end OAI.NumberTheory.ExtendedRiemannHypothesis
end
end
end

section
-- module Solutions.OAIQ846ER.ExtendedRiemannHypothesis_Clock_Geometry_Grid
attribute [-instance] _root_.OAI.NumberTheory.Transcendence.Arith.instSMulCommClassAlgEquivRingOfIntegers_solutions _root_.OAI.NumberTheory.Transcendence.numberField_map _root_.OAI.NumberTheory.Transcendence.zhatFact
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

/-!
# Clock grid

We use a fan in the coordinate system (`ell`, `s`), cutting the half-plane
`ell > 0` into bins by time `s / ell`. The *end bins* cover the output sector;
a closed bin can only meet the sector interior if it's an end bin.
-/

noncomputable section

open OAI.NumberTheory.Transcendence.Tensor (Plane)
open scoped RealInnerProductSpace

namespace OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Geometry

variable {p : Params}

/-- Grid of time cuts including both boundaries of the output sector. -/
structure Grid (c : Frame p) where
  n : ℕ
  size : (n : ℝ) + 3 ≤ Real.exp ((p.B : ℝ) ^ 4)
  cut : Fin (n + 1) → ℝ
  mono : Monotone cut
  first : cut 0 = L p
  last : cut (Fin.last _) = H p
  small (i : Fin n) : cut i.succ - cut i.castSucc ≤ δ p
  has_openTime : c.openTime ∈ Set.range cut
  has_closeTime : c.closeTime ∈ Set.range cut

@[reducible] noncomputable def ec20330_2932_1_0 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 850232) (nat_lit 1)

@[reducible] noncomputable def ec20330_2932_1_1 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 120892581961462917539994800) (nat_lit 1)

@[reducible] noncomputable def ec20330_2932_1_3 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 16124) (nat_lit 1)

@[reducible] noncomputable def ec20330_2932_1_6 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 939262208) (nat_lit 1)

@[reducible] noncomputable def ec20330_2932_1_7 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 4000004) (nat_lit 1)

@[reducible] noncomputable def ec20330_2932_1_8 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 669746724868) (nat_lit 1)

@[reducible] noncomputable def ec20330_2932_1_9 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 309720) (nat_lit 1)

@[reducible] noncomputable def ec20330_2932_1_10 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 120892581961462917503386700) (nat_lit 1)

@[reducible] noncomputable def ec20330_2932_1_13 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 16) (nat_lit 1)

@[reducible] noncomputable def ec20330_2932_1_14 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 1076) (nat_lit 1)

@[reducible] noncomputable def ec20330_2932_1_15 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 3907172) (nat_lit 1)

@[reducible] noncomputable def ec20330_2932_1_16 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 1844674407370955164000) (nat_lit 1)

@[reducible] noncomputable def ec20330_2932_1_18 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 669742268428) (nat_lit 1)

@[reducible] noncomputable def ec20330_2932_1_19 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 669742268412) (nat_lit 1)

@[reducible] noncomputable def ec20330_2932_1_22 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 503944) (nat_lit 1)

@[reducible] noncomputable def ec20330_2932_1_24 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 55670000) (nat_lit 1)

@[reducible] noncomputable def ec20330_2932_1_25 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 61424) (nat_lit 1)

@[reducible] noncomputable def ec20330_2932_1_26 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 680) (nat_lit 1)

@[reducible] noncomputable def ec20330_2932_1_29 :
    Real :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Rules.Scale.K Bool.false (nat_lit 3) (nat_lit 1)

@[reducible] noncomputable def ec20330_2932_1_30 :
    Real :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Rules.Scale.K Bool.false (nat_lit 5) (nat_lit 1)

@[reducible] noncomputable def ec20330_2932_1_31 :
    Real :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Rules.Scale.K Bool.false (nat_lit 15625) (nat_lit 1)

@[reducible] noncomputable def ec20330_2932_1_32 :
    Real :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Rules.Scale.K Bool.false (nat_lit 1000000) (nat_lit 1)

@[reducible] noncomputable def ec20330_2932_1_33 :
    Real :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Rules.Scale.K Bool.false (nat_lit 2) (nat_lit 1)

@[reducible] noncomputable def ec20330_2932_1_34 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 4000004) ec20330_2932_1_7

@[reducible] noncomputable def ec20330_2932_1_35 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 669742268412) ec20330_2932_1_19

@[reducible] noncomputable def ec20330_2932_1_37 :
    OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params → Real :=
  fun (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params) ↦ ec20330_2932_1_21 (OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params.B p)

@[reducible] noncomputable def ec20330_2932_1_38 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 669742268428) ec20330_2932_1_18

@[reducible] noncomputable def ec20330_2932_1_39 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 16) ec20330_2932_1_13

@[reducible] noncomputable def ec20330_2932_1_40 :
    OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params → Real :=
  fun (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params) ↦ ec20330_2932_1_21 (OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params.m p)

@[reducible] noncomputable def ec20330_2932_1_41 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 309720) ec20330_2932_1_9

@[reducible] noncomputable def ec20330_2932_1_43 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 850232) ec20330_2932_1_0

@[reducible] noncomputable def ec20330_2932_1_44 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 1076) ec20330_2932_1_14

@[reducible] noncomputable def ec20330_2932_1_45 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 669746724868) ec20330_2932_1_8

@[reducible] noncomputable def ec20330_2932_1_48 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 61424) ec20330_2932_1_25

@[reducible] noncomputable def ec20330_2932_1_49 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 16124) ec20330_2932_1_3

@[reducible] noncomputable def ec20330_2932_1_50 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 3907172) ec20330_2932_1_15

@[reducible] noncomputable def ec20330_2932_1_51 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 939262208) ec20330_2932_1_6

@[reducible] noncomputable def ec20330_2932_1_52 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 55670000) ec20330_2932_1_24

@[reducible] noncomputable def ec20330_2932_1_53 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 120892581961462917503386700) ec20330_2932_1_10

@[reducible] noncomputable def ec20330_2932_1_54 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 1844674407370955164000) ec20330_2932_1_16

@[reducible] noncomputable def ec20330_2932_1_55 :
    OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params → Real :=
  fun (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params) ↦ ec20330_2932_1_21 (OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params.q p)

@[reducible] noncomputable def ec20330_2932_1_56 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 120892581961462917539994800) ec20330_2932_1_1

@[reducible] noncomputable def ec20330_2932_1_57 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 680) ec20330_2932_1_26

@[reducible] noncomputable def ec20330_2932_1_60 :
    Real → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 16124) ec20330_2932_1_3 → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 16124) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 16124) ec20330_2932_1_3) :=
  @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 16124) ec20330_2932_1_3

@[reducible] noncomputable def ec20330_2932_1_61 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 503944) ec20330_2932_1_22

@[reducible] noncomputable def ec20330_2932_1_71 :
    OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params → Real :=
  fun (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params) ↦ Real.exp (ec20330_2932_1_37 p)

@[reducible] noncomputable def ec20330_2932_1_78 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 503944) ec20330_2932_1_61

@[reducible] noncomputable def ec20330_2932_1_79 :
    OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params → Real :=
  fun (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.false (ec20330_2932_1_40 p)

@[reducible] noncomputable def ec20330_2932_1_80 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 669746724868) ec20330_2932_1_45

@[reducible] noncomputable def ec20330_2932_1_81 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 120892581961462917539994800) ec20330_2932_1_56

@[reducible] noncomputable def ec20330_2932_1_82 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 1076) ec20330_2932_1_44

@[reducible] noncomputable def ec20330_2932_1_83 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 669742268412) ec20330_2932_1_35

@[reducible] noncomputable def ec20330_2932_1_85 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 120892581961462917503386700) ec20330_2932_1_53

@[reducible] noncomputable def ec20330_2932_1_86 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 1844674407370955164000) ec20330_2932_1_54

@[reducible] noncomputable def ec20330_2932_1_87 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 309720) ec20330_2932_1_41

@[reducible] noncomputable def ec20330_2932_1_89 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 3907172) ec20330_2932_1_50

@[reducible] noncomputable def ec20330_2932_1_90 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 55670000) ec20330_2932_1_52

@[reducible] noncomputable def ec20330_2932_1_91 :
    Real → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 16124) ec20330_2932_1_49 → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 16124) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 16124) ec20330_2932_1_49) :=
  @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 16124) ec20330_2932_1_49

@[reducible] noncomputable def ec20330_2932_1_92 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 669742268428) ec20330_2932_1_38

@[reducible] noncomputable def ec20330_2932_1_93 :
    OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params → Real :=
  fun (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.false (ec20330_2932_1_55 p)

@[reducible] noncomputable def ec20330_2932_1_94 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 850232) ec20330_2932_1_43

@[reducible] noncomputable def ec20330_2932_1_97 :
    OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params → Real :=
  fun (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.false (ec20330_2932_1_37 p)

@[reducible] noncomputable def ec20330_2932_1_99 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 61424) ec20330_2932_1_48

@[reducible] noncomputable def ec20330_2932_1_100 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 16) ec20330_2932_1_39

@[reducible] noncomputable def ec20330_2932_1_101 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 16124) ec20330_2932_1_49

@[reducible] noncomputable def ec20330_2932_1_102 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 939262208) ec20330_2932_1_51

@[reducible] noncomputable def ec20330_2932_1_114 :
    Real :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.false ec20330_2932_1_72

@[reducible] noncomputable def ec20330_2932_1_115 :
    Real :=
  OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale (nat_lit 1048576) ec20330_2932_1_72

@[reducible] noncomputable def ec20330_2932_1_126 :
    OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params → Real :=
  fun (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.false (ec20330_2932_1_71 p)

@[reducible] noncomputable def ec20330_2932_1_140 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 309720) ec20330_2932_1_87

@[reducible] noncomputable def ec20330_2932_1_145 :
    OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params → Real :=
  fun (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale (nat_lit 256) (ec20330_2932_1_97 p)

@[reducible] noncomputable def ec20330_2932_1_146 :
    OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 16124) ec20330_2932_1_101 → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 16124) ec20330_2932_1_101

@[reducible] noncomputable def ec20330_2932_1_147 :
    OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params → Real :=
  fun (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale (nat_lit 4) (ec20330_2932_1_97 p)

@[reducible] noncomputable def ec20330_2932_1_150 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 3907172) ec20330_2932_1_89

@[reducible] noncomputable def ec20330_2932_1_151 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 120892581961462917503386700) ec20330_2932_1_85

@[reducible] noncomputable def ec20330_2932_1_166 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 669742268428) ec20330_2932_1_92

@[reducible] noncomputable def ec20330_2932_1_168 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 1844674407370955164000) ec20330_2932_1_86

@[reducible] noncomputable def ec20330_2932_1_170 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 55670000) ec20330_2932_1_90

@[reducible] noncomputable def ec20330_2932_1_172 :
    OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params → Real :=
  fun (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale (nat_lit 256) (ec20330_2932_1_93 p)

@[reducible] noncomputable def ec20330_2932_1_178 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 120892581961462917539994800) ec20330_2932_1_81

@[reducible] noncomputable def ec20330_2932_1_186 :
    Real :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.false ec20330_2932_1_109

@[reducible] noncomputable def ec20330_2932_1_190 :
    OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 1076) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 1076) (nat_lit 1)) :=
  @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 1076) (nat_lit 1) ec20330_2932_1_72 (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.nil (nat_lit 1076))

@[reducible] noncomputable def ec20330_2932_1_194 :
    OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 669742268428) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 669742268428) (nat_lit 1)) :=
  @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 669742268428) (nat_lit 1) ec20330_2932_1_72 (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.nil (nat_lit 669742268428))

@[reducible] noncomputable def ec20330_2932_1_196 :
    OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 120892581961462917539994800) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 120892581961462917539994800) (nat_lit 1)) :=
  @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 120892581961462917539994800) (nat_lit 1) ec20330_2932_1_72 (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.nil (nat_lit 120892581961462917539994800))

@[reducible] noncomputable def ec20330_2932_1_201 :
    OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 55670000) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 55670000) (nat_lit 1)) :=
  @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 55670000) (nat_lit 1) ec20330_2932_1_72 (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.nil (nat_lit 55670000))

@[reducible] noncomputable def ec20330_2932_1_202 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 3907172) ec20330_2932_1_150

@[reducible] noncomputable def ec20330_2932_1_203 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 120892581961462917539994800) ec20330_2932_1_178

@[reducible] noncomputable def ec20330_2932_1_205 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 120892581961462917503386700) ec20330_2932_1_151

@[reducible] noncomputable def ec20330_2932_1_207 :
    OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 850232) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 850232) (nat_lit 1)) :=
  @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 850232) (nat_lit 1) ec20330_2932_1_72 (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.nil (nat_lit 850232))

@[reducible] noncomputable def ec20330_2932_1_210 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 1844674407370955164000) ec20330_2932_1_168

@[reducible] noncomputable def ec20330_2932_1_213 :
    OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 61424) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 61424) (nat_lit 1)) :=
  @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 61424) (nat_lit 1) ec20330_2932_1_72 (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.nil (nat_lit 61424))

@[reducible] noncomputable def ec20330_2932_1_214 :
    OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 680) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 680) (nat_lit 1)) :=
  @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 680) (nat_lit 1) ec20330_2932_1_72 (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.nil (nat_lit 680))

@[reducible] noncomputable def ec20330_2932_1_217 :
    OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 939262208) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 939262208) (nat_lit 1)) :=
  @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 939262208) (nat_lit 1) ec20330_2932_1_72 (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.nil (nat_lit 939262208))

@[reducible] noncomputable def ec20330_2932_1_221 :
    OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 4000004) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 4000004) (nat_lit 1)) :=
  @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 4000004) (nat_lit 1) ec20330_2932_1_72 (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.nil (nat_lit 4000004))

@[reducible] noncomputable def ec20330_2932_1_222 :
    OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 503944) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 503944) (nat_lit 1)) :=
  @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 503944) (nat_lit 1) ec20330_2932_1_72 (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.nil (nat_lit 503944))

@[reducible] noncomputable def ec20330_2932_1_223 :
    OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 669742268412) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 669742268412) (nat_lit 1)) :=
  @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 669742268412) (nat_lit 1) ec20330_2932_1_72 (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.nil (nat_lit 669742268412))

@[reducible] noncomputable def ec20330_2932_1_227 :
    OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 669746724868) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 669746724868) (nat_lit 1)) :=
  @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 669746724868) (nat_lit 1) ec20330_2932_1_72 (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.nil (nat_lit 669746724868))

@[reducible] noncomputable def ec20330_2932_1_233 :
    OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 16124) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 16124) (nat_lit 1)) :=
  @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 16124) (nat_lit 1) ec20330_2932_1_72 (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.nil (nat_lit 16124))

@[reducible] noncomputable def ec20330_2932_1_238 :
    OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 3907172) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 3907172) (nat_lit 1)) :=
  @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 3907172) (nat_lit 1) ec20330_2932_1_72 (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.nil (nat_lit 3907172))

@[reducible] noncomputable def ec20330_2932_1_243 :
    OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 309720) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 309720) (nat_lit 1)) :=
  @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 309720) (nat_lit 1) ec20330_2932_1_72 (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.nil (nat_lit 309720))

@[reducible] noncomputable def ec20330_2932_1_267 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 1844674407370955164000) ec20330_2932_1_210

@[reducible] noncomputable def ec20330_2932_1_274 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 3907172) ec20330_2932_1_202

@[reducible] noncomputable def ec20330_2932_1_278 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 120892581961462917503386700) ec20330_2932_1_205

@[reducible] noncomputable def ec20330_2932_1_286 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 120892581961462917539994800) ec20330_2932_1_203

@[reducible] noncomputable def ec20330_2932_1_290 :
    OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 16124) ec20330_2932_1_49 → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 16124) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 16124) ec20330_2932_1_49) :=
  fun (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params) ↦ ec20330_2932_1_91 (ec20330_2932_1_93 p)

@[reducible] noncomputable def ec20330_2932_1_292 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 120892581961462917503386700) ec20330_2932_1_278

@[reducible] noncomputable def ec20330_2932_1_301 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 1844674407370955164000) ec20330_2932_1_267

@[reducible] noncomputable def ec20330_2932_1_305 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 3907172) ec20330_2932_1_274

@[reducible] noncomputable def ec20330_2932_1_307 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 120892581961462917539994800) ec20330_2932_1_286

@[reducible] noncomputable def ec20330_2932_1_314 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 120892581961462917539994800) ec20330_2932_1_307

@[reducible] noncomputable def ec20330_2932_1_320 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 1844674407370955164000) ec20330_2932_1_301

@[reducible] noncomputable def ec20330_2932_1_321 :
    OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params → Nat → Real :=
  fun (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params) ↦ ec20330_2932_1_246 (ec20330_2932_1_37 p)

@[reducible] noncomputable def ec20330_2932_1_324 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 3907172) ec20330_2932_1_305

@[reducible] noncomputable def ec20330_2932_1_326 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 120892581961462917503386700) ec20330_2932_1_292

@[reducible] noncomputable def ec20330_2932_1_328 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 3907172) ec20330_2932_1_324

@[reducible] noncomputable def ec20330_2932_1_332 :
    OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params → Nat :=
  fun (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params) ↦ ec20330_2932_1_245 (OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params.m p) ec20330_2932_1_47

@[reducible] noncomputable def ec20330_2932_1_333 :
    OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params → Nat :=
  fun (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params) ↦ ec20330_2932_1_245 (OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params.B p) ec20330_2932_1_42

@[reducible] noncomputable def ec20330_2932_1_334 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 120892581961462917539994800) ec20330_2932_1_314

@[reducible] noncomputable def ec20330_2932_1_336 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 1844674407370955164000) ec20330_2932_1_320

@[reducible] noncomputable def ec20330_2932_1_338 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 120892581961462917503386700) ec20330_2932_1_326

@[reducible] noncomputable def ec20330_2932_1_339 :
    OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 850232) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 850232) ec20330_2932_1_0) :=
  @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 850232) ec20330_2932_1_0 ec20330_2932_1_31 ec20330_2932_1_207

@[reducible] noncomputable def ec20330_2932_1_340 :
    OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 55670000) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 55670000) ec20330_2932_1_24) :=
  @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 55670000) ec20330_2932_1_24 ec20330_2932_1_32 ec20330_2932_1_201

@[reducible] noncomputable def ec20330_2932_1_343 :
    OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 16124) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 16124) ec20330_2932_1_3) :=
  ec20330_2932_1_60 ec20330_2932_1_32 ec20330_2932_1_233

@[reducible] noncomputable def ec20330_2932_1_344 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 3907172) ec20330_2932_1_328

@[reducible] noncomputable def ec20330_2932_1_345 :
    Real :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.false (@OfNat.ofNat Real (nat_lit 2) (@instOfNatAtLeastTwo Real (nat_lit 2) Real.instNatCast (@Nat.instAtLeastTwoHAddOfNat ec20330_2932_1_62 (@Nat.instNeZeroSucc (@OfNat.ofNat Nat (nat_lit 0) (instOfNatNat (nat_lit 0)))))))

@[reducible] noncomputable def ec20330_2932_1_348 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 120892581961462917503386700) ec20330_2932_1_338

@[reducible] noncomputable def ec20330_2932_1_351 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 120892581961462917539994800) ec20330_2932_1_334

@[reducible] noncomputable def ec20330_2932_1_352 :
    OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params → Real :=
  fun (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params) ↦ ec20330_2932_1_246 (ec20330_2932_1_40 p) ec20330_2932_1_47

@[reducible] noncomputable def ec20330_2932_1_353 :
    OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params → Real :=
  fun (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params) ↦ ec20330_2932_1_21 (ec20330_2932_1_333 p)

@[reducible] noncomputable def ec20330_2932_1_354 :
    OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params → Real :=
  fun (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params) ↦ ec20330_2932_1_321 p ec20330_2932_1_59

@[reducible] noncomputable def ec20330_2932_1_355 :
    OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params → Real :=
  fun (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params) ↦ ec20330_2932_1_21 (ec20330_2932_1_332 p)

@[reducible] noncomputable def ec20330_2932_1_358 :
    OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params → Real :=
  fun (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params) ↦ ec20330_2932_1_321 p ec20330_2932_1_42

@[reducible] noncomputable def ec20330_2932_1_363 :
    OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 61424) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 61424) ec20330_2932_1_25) :=
  fun (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params) ↦ @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 61424) ec20330_2932_1_25 (ec20330_2932_1_97 p) ec20330_2932_1_213

@[reducible] noncomputable def ec20330_2932_1_365 :
    OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params → Real :=
  fun (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params) ↦ Real.exp (ec20330_2932_1_354 p)

@[reducible] noncomputable def ec20330_2932_1_371 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 120892581961462917539994800) ec20330_2932_1_351

@[reducible] noncomputable def ec20330_2932_1_372 :
    Real :=
  OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale (nat_lit 2) ec20330_2932_1_345

@[reducible] noncomputable def ec20330_2932_1_373 :
    OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 16124) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 16124) ec20330_2932_1_3) :=
  fun (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params) ↦ ec20330_2932_1_60 (ec20330_2932_1_97 p) ec20330_2932_1_233

@[reducible] noncomputable def ec20330_2932_1_377 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 120892581961462917503386700) ec20330_2932_1_348

@[reducible] noncomputable def ec20330_2932_1_380 :
    OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params → Real :=
  fun (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.false (ec20330_2932_1_352 p)

@[reducible] noncomputable def ec20330_2932_1_381 :
    OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 4000004) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 4000004) ec20330_2932_1_7) :=
  @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 4000004) ec20330_2932_1_7 ec20330_2932_1_109 ec20330_2932_1_221

@[reducible] noncomputable def ec20330_2932_1_383 :
    OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params → Real :=
  fun (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale (nat_lit 4) (ec20330_2932_1_352 p)

@[reducible] noncomputable def ec20330_2932_1_384 :
    OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params → Real :=
  fun (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.false (ec20330_2932_1_354 p)

@[reducible] noncomputable def ec20330_2932_1_386 :
    OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params → Real :=
  fun (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.false (ec20330_2932_1_355 p)

@[reducible] noncomputable def ec20330_2932_1_387 :
    OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 309720) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 309720) ec20330_2932_1_9) :=
  @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 309720) ec20330_2932_1_9 ec20330_2932_1_114 ec20330_2932_1_243

@[reducible] noncomputable def ec20330_2932_1_388 :
    OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params → Real :=
  fun (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale (nat_lit 3) (ec20330_2932_1_355 p)

@[reducible] noncomputable def ec20330_2932_1_393 :
    OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params → Real :=
  fun (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.false (ec20330_2932_1_365 p)

@[reducible] noncomputable def ec20330_2932_1_408 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 120892581961462917539994800) ec20330_2932_1_371

@[reducible] noncomputable def ec20330_2932_1_412 :
    OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params → Real :=
  fun (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale (nat_lit 64) (ec20330_2932_1_384 p)

@[reducible] noncomputable def ec20330_2932_1_413 :
    OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params → Real :=
  fun (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale (nat_lit 65536) (ec20330_2932_1_380 p)

@[reducible] noncomputable def ec20330_2932_1_415 :
    OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 16124) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 16124) ec20330_2932_1_3) :=
  ec20330_2932_1_60 ec20330_2932_1_186 ec20330_2932_1_233

@[reducible] noncomputable def ec20330_2932_1_416 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 120892581961462917539994800) ec20330_2932_1_408

@[reducible] noncomputable def ec20330_2932_1_446 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 120892581961462917539994800) ec20330_2932_1_416

@[reducible] noncomputable def ec20330_2932_1_455 :
    OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 120892581961462917503386700) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 120892581961462917503386700) (nat_lit 1)) :=
  fun (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params) ↦ @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 120892581961462917503386700) (nat_lit 1) (ec20330_2932_1_393 p) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.nil (nat_lit 120892581961462917503386700))

@[reducible] noncomputable def ec20330_2932_1_457 :
    OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 1844674407370955164000) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 1844674407370955164000) (nat_lit 1)) :=
  fun (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params) ↦ @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 1844674407370955164000) (nat_lit 1) (ec20330_2932_1_393 p) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.nil (nat_lit 1844674407370955164000))

@[reducible] noncomputable def ec20330_2932_1_460 :
    OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 55670000) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 55670000) ec20330_2932_1_52) :=
  @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 55670000) ec20330_2932_1_52 ec20330_2932_1_33 ec20330_2932_1_340

@[reducible] noncomputable def ec20330_2932_1_462 :
    OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 850232) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 850232) ec20330_2932_1_43) :=
  @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 850232) ec20330_2932_1_43 ec20330_2932_1_30 ec20330_2932_1_339

@[reducible] noncomputable def ec20330_2932_1_467 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 120892581961462917539994800) ec20330_2932_1_446

@[reducible] noncomputable def ec20330_2932_1_468 :
    OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 4000004) ec20330_2932_1_34 ec20330_2932_1_381

@[reducible] noncomputable def ec20330_2932_1_476 :
    OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params → Real :=
  fun (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.add (ec20330_2932_1_352 p) ec20330_2932_1_115

@[reducible] noncomputable def ec20330_2932_1_484 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 120892581961462917539994800) ec20330_2932_1_467

@[reducible] noncomputable def ec20330_2932_1_492 :
    OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params → Real :=
  fun (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params) ↦ ec20330_2932_1_21 (@HMul.hMul Nat Nat Nat (@instHMul Nat instMulNat) ec20330_2932_1_58 (ec20330_2932_1_332 p))

@[reducible] noncomputable def ec20330_2932_1_499 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 120892581961462917539994800) ec20330_2932_1_484

@[reducible] noncomputable def ec20330_2932_1_506 :
    OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params → Real :=
  fun (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.false (ec20330_2932_1_492 p)

@[reducible] noncomputable def ec20330_2932_1_511 :
    OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 680) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 680) ec20330_2932_1_26) :=
  @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 680) ec20330_2932_1_26 ec20330_2932_1_345 ec20330_2932_1_214

@[reducible] noncomputable def ec20330_2932_1_512 :
    OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 16124) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 16124) ec20330_2932_1_49) :=
  fun (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params) ↦ ec20330_2932_1_290 p (ec20330_2932_1_373 p)

@[reducible] noncomputable def ec20330_2932_1_516 :
    OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 503944) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 503944) ec20330_2932_1_22) :=
  @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 503944) ec20330_2932_1_22 ec20330_2932_1_345 ec20330_2932_1_222

@[reducible] noncomputable def ec20330_2932_1_518 :
    OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params → Real :=
  fun (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params) ↦ @HMul.hMul Real Real Real (@instHMul Real Real.instMul) ec20330_2932_1_112 (ec20330_2932_1_355 p)

@[reducible] noncomputable def ec20330_2932_1_519 :
    OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 16124) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 16124) ec20330_2932_1_49) :=
  ec20330_2932_1_91 ec20330_2932_1_186 ec20330_2932_1_343

@[reducible] noncomputable def ec20330_2932_1_524 :
    OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 3907172) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 3907172) ec20330_2932_1_15) :=
  @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 3907172) ec20330_2932_1_15 ec20330_2932_1_345 ec20330_2932_1_238

@[reducible] noncomputable def ec20330_2932_1_525 :
    OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 1076) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 1076) ec20330_2932_1_14) :=
  @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 1076) ec20330_2932_1_14 ec20330_2932_1_345 ec20330_2932_1_190

@[reducible] noncomputable def ec20330_2932_1_529 :
    OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 939262208) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 939262208) ec20330_2932_1_6) :=
  fun (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params) ↦ @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 939262208) ec20330_2932_1_6 (ec20330_2932_1_354 p) ec20330_2932_1_217

@[reducible] noncomputable def ec20330_2932_1_535 :
    OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 16) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 16) (nat_lit 1)) :=
  fun (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params) ↦ @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 16) (nat_lit 1) (ec20330_2932_1_492 p) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.nil (nat_lit 16))

@[reducible] noncomputable def ec20330_2932_1_544 :
    OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params → Real :=
  fun (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.false (ec20330_2932_1_518 p)

@[reducible] noncomputable def ec20330_2932_1_549 :
    OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 850232) ec20330_2932_1_94 ec20330_2932_1_462

@[reducible] noncomputable def ec20330_2932_1_552 :
    OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 16124) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 16124) ec20330_2932_1_49) :=
  fun (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params) ↦ ec20330_2932_1_290 p ec20330_2932_1_415

@[reducible] noncomputable def ec20330_2932_1_559 :
    OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 1844674407370955164000) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 1844674407370955164000) ec20330_2932_1_16) :=
  fun (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params) ↦ @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 1844674407370955164000) ec20330_2932_1_16 ec20330_2932_1_72 (ec20330_2932_1_457 p)

@[reducible] noncomputable def ec20330_2932_1_564 :
    OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 669746724868) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 669746724868) ec20330_2932_1_8) :=
  fun (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params) ↦ @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 669746724868) ec20330_2932_1_8 (ec20330_2932_1_393 p) ec20330_2932_1_227

@[reducible] noncomputable def ec20330_2932_1_566 :
    OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 120892581961462917503386700) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 120892581961462917503386700) ec20330_2932_1_10) :=
  fun (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params) ↦ @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 120892581961462917503386700) ec20330_2932_1_10 ec20330_2932_1_72 (ec20330_2932_1_455 p)

@[reducible] noncomputable def ec20330_2932_1_575 :
    OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 55670000) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 55670000) ec20330_2932_1_90) :=
  @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 55670000) ec20330_2932_1_90 ec20330_2932_1_31 ec20330_2932_1_460

@[reducible] noncomputable def ec20330_2932_1_576 :
    OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 680) ec20330_2932_1_57 ec20330_2932_1_511

@[reducible] noncomputable def ec20330_2932_1_589 :
    OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env :=
  ec20330_2932_1_146 ec20330_2932_1_519

@[reducible] noncomputable def ec20330_2932_1_592 :
    OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env :=
  fun (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params) ↦ ec20330_2932_1_146 (ec20330_2932_1_512 p)

@[reducible] noncomputable def ec20330_2932_1_606 :
    OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 503944) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 503944) ec20330_2932_1_61) :=
  @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 503944) ec20330_2932_1_61 ec20330_2932_1_30 ec20330_2932_1_516

@[reducible] noncomputable def ec20330_2932_1_607 :
    OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 1076) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 1076) ec20330_2932_1_44) :=
  @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 1076) ec20330_2932_1_44 ec20330_2932_1_33 ec20330_2932_1_525

@[reducible] noncomputable def ec20330_2932_1_608 :
    OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params → Real :=
  fun (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.add (ec20330_2932_1_380 p) ec20330_2932_1_372

@[reducible] noncomputable def ec20330_2932_1_618 :
    OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env :=
  fun (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params) ↦ ec20330_2932_1_146 (ec20330_2932_1_552 p)

@[reducible] noncomputable def ec20330_2932_1_622 :
    OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 669742268428) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 669742268428) ec20330_2932_1_18) :=
  fun (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params) ↦ @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 669742268428) ec20330_2932_1_18 (ec20330_2932_1_492 p) ec20330_2932_1_194

@[reducible] noncomputable def ec20330_2932_1_623 :
    OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 669742268412) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 669742268412) ec20330_2932_1_19) :=
  fun (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params) ↦ @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 669742268412) ec20330_2932_1_19 (ec20330_2932_1_492 p) ec20330_2932_1_223

@[reducible] noncomputable def ec20330_2932_1_624 :
    OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 3907172) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 3907172) ec20330_2932_1_50) :=
  fun (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params) ↦ @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 3907172) ec20330_2932_1_50 (ec20330_2932_1_97 p) ec20330_2932_1_524

@[reducible] noncomputable def ec20330_2932_1_627 :
    OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 309720) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 309720) ec20330_2932_1_41) :=
  @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 309720) ec20330_2932_1_41 ec20330_2932_1_345 ec20330_2932_1_387

@[reducible] noncomputable def ec20330_2932_1_636 :
    OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 61424) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 61424) ec20330_2932_1_48) :=
  fun (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params) ↦ @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 61424) ec20330_2932_1_48 (ec20330_2932_1_384 p) (ec20330_2932_1_363 p)

@[reducible] noncomputable def ec20330_2932_1_638 :
    OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params → Real :=
  fun (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.add (ec20330_2932_1_492 p) ec20330_2932_1_329

@[reducible] noncomputable def ec20330_2932_1_646 :
    OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 55670000) ec20330_2932_1_170 ec20330_2932_1_575

@[reducible] noncomputable def ec20330_2932_1_663 :
    OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 1076) ec20330_2932_1_82 ec20330_2932_1_607

@[reducible] noncomputable def ec20330_2932_1_667 :
    OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 503944) ec20330_2932_1_78 ec20330_2932_1_606

@[reducible] noncomputable def ec20330_2932_1_680 :
    OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params → Real :=
  fun (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params) ↦ @HAdd.hAdd Real Real Real (@instHAdd Real Real.instAdd) (ec20330_2932_1_492 p) ec20330_2932_1_329

@[reducible] noncomputable def ec20330_2932_1_686 :
    OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params → Real :=
  fun (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.false (ec20330_2932_1_680 p)

@[reducible] noncomputable def ec20330_2932_1_688 :
    OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env :=
  fun (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 61424) ec20330_2932_1_99 (ec20330_2932_1_636 p)

@[reducible] noncomputable def ec20330_2932_1_694 :
    OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 16) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 16) ec20330_2932_1_13) :=
  fun (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params) ↦ @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 16) ec20330_2932_1_13 ec20330_2932_1_329 (ec20330_2932_1_535 p)

@[reducible] noncomputable def ec20330_2932_1_700 :
    OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 3907172) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 3907172) ec20330_2932_1_89) :=
  fun (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params) ↦ @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 3907172) ec20330_2932_1_89 ec20330_2932_1_32 (ec20330_2932_1_624 p)

@[reducible] noncomputable def ec20330_2932_1_711 :
    OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 939262208) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 939262208) ec20330_2932_1_51) :=
  fun (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params) ↦ @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 939262208) ec20330_2932_1_51 (ec20330_2932_1_384 p) (ec20330_2932_1_529 p)

@[reducible] noncomputable def ec20330_2932_1_720 :
    OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 120892581961462917503386700) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 120892581961462917503386700) ec20330_2932_1_53) :=
  fun (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params) ↦ @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 120892581961462917503386700) ec20330_2932_1_53 (ec20330_2932_1_354 p) (ec20330_2932_1_566 p)

@[reducible] noncomputable def ec20330_2932_1_725 :
    OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 669746724868) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 669746724868) ec20330_2932_1_45) :=
  fun (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params) ↦ @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 669746724868) ec20330_2932_1_45 (ec20330_2932_1_365 p) (ec20330_2932_1_564 p)

@[reducible] noncomputable def ec20330_2932_1_734 :
    OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 669742268412) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 669742268412) ec20330_2932_1_35) :=
  fun (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params) ↦ @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 669742268412) ec20330_2932_1_35 ec20330_2932_1_329 (ec20330_2932_1_623 p)

@[reducible] noncomputable def ec20330_2932_1_735 :
    OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 669742268428) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 669742268428) ec20330_2932_1_38) :=
  fun (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params) ↦ @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 669742268428) ec20330_2932_1_38 ec20330_2932_1_329 (ec20330_2932_1_622 p)

@[reducible] noncomputable def ec20330_2932_1_737 :
    OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 120892581961462917539994800) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 120892581961462917539994800) ec20330_2932_1_1) :=
  fun (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params) ↦ @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 120892581961462917539994800) ec20330_2932_1_1 (ec20330_2932_1_686 p) ec20330_2932_1_196

@[reducible] noncomputable def ec20330_2932_1_739 :
    OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env :=
  fun (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 939262208) ec20330_2932_1_102 (ec20330_2932_1_711 p)

@[reducible] noncomputable def ec20330_2932_1_751 :
    OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env :=
  fun (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 669746724868) ec20330_2932_1_80 (ec20330_2932_1_725 p)

@[reducible] noncomputable def ec20330_2932_1_766 :
    OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 309720) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 309720) ec20330_2932_1_87) :=
  fun (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params) ↦ @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 309720) ec20330_2932_1_87 (ec20330_2932_1_384 p) ec20330_2932_1_627

@[reducible] noncomputable def ec20330_2932_1_769 :
    OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env :=
  fun (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 669742268412) ec20330_2932_1_83 (ec20330_2932_1_734 p)

@[reducible] noncomputable def ec20330_2932_1_787 :
    OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env :=
  fun (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 309720) ec20330_2932_1_140 (ec20330_2932_1_766 p)

@[reducible] noncomputable def ec20330_2932_1_800 :
    OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 3907172) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 3907172) ec20330_2932_1_150) :=
  fun (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params) ↦ @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 3907172) ec20330_2932_1_150 (ec20330_2932_1_384 p) (ec20330_2932_1_700 p)

@[reducible] noncomputable def ec20330_2932_1_816 :
    OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 1844674407370955164000) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 1844674407370955164000) ec20330_2932_1_54) :=
  fun (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params) ↦ @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 1844674407370955164000) ec20330_2932_1_54 (ec20330_2932_1_686 p) (ec20330_2932_1_559 p)

@[reducible] noncomputable def ec20330_2932_1_818 :
    OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 120892581961462917503386700) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 120892581961462917503386700) ec20330_2932_1_85) :=
  fun (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params) ↦ @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 120892581961462917503386700) ec20330_2932_1_85 (ec20330_2932_1_492 p) (ec20330_2932_1_720 p)

@[reducible] noncomputable def ec20330_2932_1_822 :
    OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 3907172) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 3907172) ec20330_2932_1_202) :=
  fun (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params) ↦ @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 3907172) ec20330_2932_1_202 ec20330_2932_1_33 (ec20330_2932_1_800 p)

@[reducible] noncomputable def ec20330_2932_1_828 :
    OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 120892581961462917539994800) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 120892581961462917539994800) ec20330_2932_1_56) :=
  fun (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params) ↦ @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 120892581961462917539994800) ec20330_2932_1_56 (ec20330_2932_1_506 p) (ec20330_2932_1_737 p)

@[reducible] noncomputable def ec20330_2932_1_838 :
    OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 16) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 16) ec20330_2932_1_39) :=
  fun (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params) ↦ @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 16) ec20330_2932_1_39 (ec20330_2932_1_680 p) (ec20330_2932_1_694 p)

@[reducible] noncomputable def ec20330_2932_1_843 :
    OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 3907172) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 3907172) ec20330_2932_1_274) :=
  fun (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params) ↦ @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 3907172) ec20330_2932_1_274 ec20330_2932_1_31 (ec20330_2932_1_822 p)

@[reducible] noncomputable def ec20330_2932_1_850 :
    OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env :=
  fun (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 16) ec20330_2932_1_100 (ec20330_2932_1_838 p)

@[reducible] noncomputable def ec20330_2932_1_851 :
    OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 1844674407370955164000) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 1844674407370955164000) ec20330_2932_1_86) :=
  fun (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params) ↦ @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 1844674407370955164000) ec20330_2932_1_86 (ec20330_2932_1_354 p) (ec20330_2932_1_816 p)

@[reducible] noncomputable def ec20330_2932_1_853 :
    OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 120892581961462917503386700) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 120892581961462917503386700) ec20330_2932_1_151) :=
  fun (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params) ↦ @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 120892581961462917503386700) ec20330_2932_1_151 ec20330_2932_1_329 (ec20330_2932_1_818 p)

@[reducible] noncomputable def ec20330_2932_1_855 :
    OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 669742268428) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 669742268428) ec20330_2932_1_92) :=
  fun (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params) ↦ @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 669742268428) ec20330_2932_1_92 (ec20330_2932_1_680 p) (ec20330_2932_1_735 p)

@[reducible] noncomputable def ec20330_2932_1_857 :
    OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 120892581961462917539994800) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 120892581961462917539994800) ec20330_2932_1_81) :=
  fun (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params) ↦ @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 120892581961462917539994800) ec20330_2932_1_81 ec20330_2932_1_345 (ec20330_2932_1_828 p)

@[reducible] noncomputable def ec20330_2932_1_862 :
    OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env :=
  fun (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 669742268428) ec20330_2932_1_166 (ec20330_2932_1_855 p)

@[reducible] noncomputable def ec20330_2932_1_869 :
    OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 3907172) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 3907172) ec20330_2932_1_305) :=
  fun (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params) ↦ @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 3907172) ec20330_2932_1_305 ec20330_2932_1_186 (ec20330_2932_1_843 p)

@[reducible] noncomputable def ec20330_2932_1_873 :
    OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 1844674407370955164000) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 1844674407370955164000) ec20330_2932_1_168) :=
  fun (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params) ↦ @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 1844674407370955164000) ec20330_2932_1_168 ec20330_2932_1_345 (ec20330_2932_1_851 p)

@[reducible] noncomputable def ec20330_2932_1_877 :
    OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 120892581961462917503386700) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 120892581961462917503386700) ec20330_2932_1_205) :=
  fun (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params) ↦ @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 120892581961462917503386700) ec20330_2932_1_205 ec20330_2932_1_345 (ec20330_2932_1_853 p)

@[reducible] noncomputable def ec20330_2932_1_882 :
    OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 3907172) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 3907172) ec20330_2932_1_324) :=
  fun (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params) ↦ @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 3907172) ec20330_2932_1_324 ec20330_2932_1_30 (ec20330_2932_1_869 p)

@[reducible] noncomputable def ec20330_2932_1_885 :
    OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 1844674407370955164000) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 1844674407370955164000) ec20330_2932_1_210) :=
  fun (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params) ↦ @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 1844674407370955164000) ec20330_2932_1_210 (ec20330_2932_1_37 p) (ec20330_2932_1_873 p)

@[reducible] noncomputable def ec20330_2932_1_889 :
    OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 120892581961462917539994800) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 120892581961462917539994800) ec20330_2932_1_178) :=
  fun (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params) ↦ @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 120892581961462917539994800) ec20330_2932_1_178 (ec20330_2932_1_544 p) (ec20330_2932_1_857 p)

@[reducible] noncomputable def ec20330_2932_1_893 :
    OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 3907172) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 3907172) ec20330_2932_1_328) :=
  fun (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params) ↦ @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 3907172) ec20330_2932_1_328 (ec20330_2932_1_93 p) (ec20330_2932_1_882 p)

@[reducible] noncomputable def ec20330_2932_1_897 :
    OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 120892581961462917503386700) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 120892581961462917503386700) ec20330_2932_1_278) :=
  fun (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params) ↦ @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 120892581961462917503386700) ec20330_2932_1_278 (ec20330_2932_1_518 p) (ec20330_2932_1_877 p)

@[reducible] noncomputable def ec20330_2932_1_899 :
    OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 1844674407370955164000) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 1844674407370955164000) ec20330_2932_1_267) :=
  fun (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params) ↦ @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 1844674407370955164000) ec20330_2932_1_267 (ec20330_2932_1_380 p) (ec20330_2932_1_885 p)

@[reducible] noncomputable def ec20330_2932_1_902 :
    OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env :=
  fun (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 3907172) ec20330_2932_1_344 (ec20330_2932_1_893 p)

@[reducible] noncomputable def ec20330_2932_1_915 :
    OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 120892581961462917539994800) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 120892581961462917539994800) ec20330_2932_1_203) :=
  fun (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params) ↦ @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 120892581961462917539994800) ec20330_2932_1_203 (ec20330_2932_1_386 p) (ec20330_2932_1_889 p)

@[reducible] noncomputable def ec20330_2932_1_922 :
    OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 1844674407370955164000) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 1844674407370955164000) ec20330_2932_1_301) :=
  fun (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params) ↦ @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 1844674407370955164000) ec20330_2932_1_301 (ec20330_2932_1_79 p) (ec20330_2932_1_899 p)

@[reducible] noncomputable def ec20330_2932_1_923 :
    OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 120892581961462917539994800) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 120892581961462917539994800) ec20330_2932_1_286) :=
  fun (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params) ↦ @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 120892581961462917539994800) ec20330_2932_1_286 ec20330_2932_1_29 (ec20330_2932_1_915 p)

@[reducible] noncomputable def ec20330_2932_1_925 :
    OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 120892581961462917503386700) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 120892581961462917503386700) ec20330_2932_1_292) :=
  fun (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params) ↦ @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 120892581961462917503386700) ec20330_2932_1_292 (ec20330_2932_1_355 p) (ec20330_2932_1_897 p)

@[reducible] noncomputable def ec20330_2932_1_929 :
    OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 1844674407370955164000) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 1844674407370955164000) ec20330_2932_1_320) :=
  fun (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params) ↦ @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 1844674407370955164000) ec20330_2932_1_320 (ec20330_2932_1_126 p) (ec20330_2932_1_922 p)

@[reducible] noncomputable def ec20330_2932_1_933 :
    OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 120892581961462917539994800) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 120892581961462917539994800) ec20330_2932_1_307) :=
  fun (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params) ↦ @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 120892581961462917539994800) ec20330_2932_1_307 (ec20330_2932_1_365 p) (ec20330_2932_1_923 p)

@[reducible] noncomputable def ec20330_2932_1_936 :
    OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env :=
  fun (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 1844674407370955164000) ec20330_2932_1_336 (ec20330_2932_1_929 p)

@[reducible] noncomputable def ec20330_2932_1_948 :
    OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 120892581961462917503386700) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 120892581961462917503386700) ec20330_2932_1_326) :=
  fun (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params) ↦ @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 120892581961462917503386700) ec20330_2932_1_326 (ec20330_2932_1_352 p) (ec20330_2932_1_925 p)

@[reducible] noncomputable def ec20330_2932_1_952 :
    OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 120892581961462917503386700) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 120892581961462917503386700) ec20330_2932_1_338) :=
  fun (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params) ↦ @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 120892581961462917503386700) ec20330_2932_1_338 (ec20330_2932_1_380 p) (ec20330_2932_1_948 p)

@[reducible] noncomputable def ec20330_2932_1_956 :
    OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 120892581961462917539994800) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 120892581961462917539994800) ec20330_2932_1_314) :=
  fun (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params) ↦ @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 120892581961462917539994800) ec20330_2932_1_314 (ec20330_2932_1_680 p) (ec20330_2932_1_933 p)

@[reducible] noncomputable def ec20330_2932_1_961 :
    OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 120892581961462917539994800) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 120892581961462917539994800) ec20330_2932_1_334) :=
  fun (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params) ↦ @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 120892581961462917539994800) ec20330_2932_1_334 (ec20330_2932_1_393 p) (ec20330_2932_1_956 p)

@[reducible] noncomputable def ec20330_2932_1_964 :
    OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 120892581961462917503386700) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 120892581961462917503386700) ec20330_2932_1_348) :=
  fun (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params) ↦ @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 120892581961462917503386700) ec20330_2932_1_348 (ec20330_2932_1_680 p) (ec20330_2932_1_952 p)

@[reducible] noncomputable def ec20330_2932_1_968 :
    OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env :=
  fun (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 120892581961462917503386700) ec20330_2932_1_377 (ec20330_2932_1_964 p)

@[reducible] noncomputable def ec20330_2932_1_978 :
    OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 120892581961462917539994800) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 120892581961462917539994800) ec20330_2932_1_351) :=
  fun (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params) ↦ @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 120892581961462917539994800) ec20330_2932_1_351 (ec20330_2932_1_354 p) (ec20330_2932_1_961 p)

@[reducible] noncomputable def ec20330_2932_1_984 :
    OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 120892581961462917539994800) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 120892581961462917539994800) ec20330_2932_1_371) :=
  fun (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params) ↦ @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 120892581961462917539994800) ec20330_2932_1_371 (ec20330_2932_1_492 p) (ec20330_2932_1_978 p)

@[reducible] noncomputable def ec20330_2932_1_987 :
    OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 120892581961462917539994800) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 120892581961462917539994800) ec20330_2932_1_408) :=
  fun (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params) ↦ @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 120892581961462917539994800) ec20330_2932_1_408 ec20330_2932_1_329 (ec20330_2932_1_984 p)

@[reducible] noncomputable def ec20330_2932_1_989 :
    OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 120892581961462917539994800) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 120892581961462917539994800) ec20330_2932_1_416) :=
  fun (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params) ↦ @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 120892581961462917539994800) ec20330_2932_1_416 (ec20330_2932_1_518 p) (ec20330_2932_1_987 p)

@[reducible] noncomputable def ec20330_2932_1_994 :
    OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 120892581961462917539994800) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 120892581961462917539994800) ec20330_2932_1_446) :=
  fun (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params) ↦ @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 120892581961462917539994800) ec20330_2932_1_446 (ec20330_2932_1_355 p) (ec20330_2932_1_989 p)

@[reducible] noncomputable def ec20330_2932_1_995 :
    OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 120892581961462917539994800) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 120892581961462917539994800) ec20330_2932_1_467) :=
  fun (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params) ↦ @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 120892581961462917539994800) ec20330_2932_1_467 (ec20330_2932_1_352 p) (ec20330_2932_1_994 p)

@[reducible] noncomputable def ec20330_2932_1_997 :
    OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 120892581961462917539994800) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 120892581961462917539994800) ec20330_2932_1_484) :=
  fun (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params) ↦ @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 120892581961462917539994800) ec20330_2932_1_484 (ec20330_2932_1_380 p) (ec20330_2932_1_995 p)

@[reducible] noncomputable def ec20330_2932_1_998 :
    OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env :=
  fun (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 120892581961462917539994800) ec20330_2932_1_499 (ec20330_2932_1_997 p)

@[reducible] noncomputable def ec20330_3365_1_0 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 29046896) (nat_lit 1)

@[reducible] noncomputable def ec20330_3365_1_1 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 20) (nat_lit 1)

@[reducible] noncomputable def ec20330_3365_1_4 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 4000004) (nat_lit 1)

@[reducible] noncomputable def ec20330_3365_1_6 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 44) (nat_lit 1)

@[reducible] noncomputable def ec20330_3365_1_9 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 404) (nat_lit 1)

@[reducible] noncomputable def ec20330_3365_1_11 :
    Real :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Rules.Scale.K Bool.true (nat_lit 1000000) (nat_lit 1)

@[reducible] noncomputable def ec20330_3365_1_13 :
    Real :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Rules.Scale.K Bool.true (nat_lit 2) (nat_lit 1)

@[reducible] noncomputable def ec20330_3365_1_14 :
    Real :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Rules.Scale.K Bool.true (nat_lit 5) (nat_lit 1)

@[reducible] noncomputable def ec20330_3365_1_15 :
    Real :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Rules.Scale.K Bool.true (nat_lit 25) (nat_lit 1)

@[reducible] noncomputable def ec20330_3365_1_16 :
    Real :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Rules.Scale.K Bool.true (nat_lit 1) (nat_lit 100)

@[reducible] noncomputable def ec20330_3365_1_17 :
    Real :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Rules.Scale.K Bool.true (nat_lit 15625) (nat_lit 1)

@[reducible] noncomputable def ec20330_3365_1_18 :
    Real :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Rules.Scale.K Bool.true (nat_lit 100) (nat_lit 1)

@[reducible] noncomputable def ec20330_3365_1_19 :
    Real :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Rules.Scale.K Bool.true (nat_lit 4) (nat_lit 1)

@[reducible] noncomputable def ec20330_3365_1_20 :
    Real :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Rules.Scale.K Bool.true (nat_lit 10) (nat_lit 1)

@[reducible] noncomputable def ec20330_3365_1_21 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 29046896) ec20330_3365_1_0

@[reducible] noncomputable def ec20330_3365_1_23 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 44) ec20330_3365_1_6

@[reducible] noncomputable def ec20330_3365_1_24 :
    OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params → Real :=
  fun (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params) ↦ ec20330_3365_1_5 (OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params.q p)

@[reducible] noncomputable def ec20330_3365_1_25 :
    OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params → Real :=
  fun (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params) ↦ ec20330_3365_1_5 (OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params.m p)

@[reducible] noncomputable def ec20330_3365_1_27 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 20) ec20330_3365_1_1

@[reducible] noncomputable def ec20330_3365_1_28 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 404) ec20330_3365_1_9

@[reducible] noncomputable def ec20330_3365_1_31 :
    OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params → Real :=
  fun (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params) ↦ ec20330_3365_1_5 (OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params.B p)

@[reducible] noncomputable def ec20330_3365_1_32 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 4000004) ec20330_3365_1_4

@[reducible] noncomputable def ec20330_3365_1_49 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 29046896) ec20330_3365_1_21

@[reducible] noncomputable def ec20330_3365_1_50 :
    OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params → Real :=
  fun (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.true (ec20330_3365_1_24 p)

@[reducible] noncomputable def ec20330_3365_1_51 :
    OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params → Real :=
  fun (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.true (ec20330_3365_1_25 p)

@[reducible] noncomputable def ec20330_3365_1_54 :
    OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params → Real :=
  fun (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.true (ec20330_3365_1_31 p)

@[reducible] noncomputable def ec20330_3365_1_62 :
    OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params → Real :=
  fun (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params) ↦ ec20330_3365_1_3 (ec20330_3365_1_24 p)

@[reducible] noncomputable def ec20330_3365_1_74 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 29046896) ec20330_3365_1_49

@[reducible] noncomputable def ec20330_3365_1_82 :
    Real :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.true ec20330_3365_1_68

@[reducible] noncomputable def ec20330_3365_1_83 :
    OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params → Real :=
  fun (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.true (ec20330_3365_1_62 p)

@[reducible] noncomputable def ec20330_3365_1_87 :
    OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 4000004) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 4000004) (nat_lit 1)) :=
  @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 4000004) (nat_lit 1) ec20330_3365_1_45 (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.nil (nat_lit 4000004))

@[reducible] noncomputable def ec20330_3365_1_88 :
    OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 29046896) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 29046896) (nat_lit 1)) :=
  @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 29046896) (nat_lit 1) ec20330_3365_1_45 (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.nil (nat_lit 29046896))

@[reducible] noncomputable def ec20330_3365_1_90 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 29046896) ec20330_3365_1_74

@[reducible] noncomputable def ec20330_3365_1_97 :
    OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params → Real → Real :=
  fun (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params) ↦ ec20330_3365_1_53 (ec20330_3365_1_31 p)

@[reducible] noncomputable def ec20330_3365_1_100 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 29046896) ec20330_3365_1_90

@[reducible] noncomputable def ec20330_3365_1_101 :
    OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params → Nat :=
  fun (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params) ↦ ec20330_3365_1_59 ec20330_3365_1_22 (OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params.m p)

@[reducible] noncomputable def ec20330_3365_1_105 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 29046896) ec20330_3365_1_100

@[reducible] noncomputable def ec20330_3365_1_108 :
    OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params → Real :=
  fun (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params) ↦ ec20330_3365_1_5 (ec20330_3365_1_101 p)

@[reducible] noncomputable def ec20330_3365_1_109 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 29046896) ec20330_3365_1_105

@[reducible] noncomputable def ec20330_3365_1_111 :
    OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params → Real :=
  fun (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params) ↦ ec20330_3365_1_97 p ec20330_3365_1_45

@[reducible] noncomputable def ec20330_3365_1_117 :
    OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params → Nat :=
  fun (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params) ↦ ec20330_3365_1_95 (OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params.B p) ec20330_3365_1_30

@[reducible] noncomputable def ec20330_3365_1_118 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 29046896) ec20330_3365_1_109

@[reducible] noncomputable def ec20330_3365_1_120 :
    OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params → Real :=
  fun (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params) ↦ ec20330_3365_1_53 ec20330_3365_1_67 (ec20330_3365_1_24 p)

@[reducible] noncomputable def ec20330_3365_1_121 :
    OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params → Real :=
  fun (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params) ↦ ec20330_3365_1_53 ec20330_3365_1_64 (ec20330_3365_1_25 p)

@[reducible] noncomputable def ec20330_3365_1_122 :
    OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params → Real :=
  fun (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params) ↦ ec20330_3365_1_104 (ec20330_3365_1_24 p)

@[reducible] noncomputable def ec20330_3365_1_123 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 29046896) ec20330_3365_1_118

@[reducible] noncomputable def ec20330_3365_1_124 :
    OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params → Real :=
  fun (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params) ↦ ec20330_3365_1_99 (ec20330_3365_1_62 p)

@[reducible] noncomputable def ec20330_3365_1_125 :
    Real :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.true (@OfNat.ofNat Real (nat_lit 2) (@instOfNatAtLeastTwo Real (nat_lit 2) Real.instNatCast (@Nat.instAtLeastTwoHAddOfNat (@OfNat.ofNat Nat (nat_lit 1) (instOfNatNat (nat_lit 1))) (@Nat.instNeZeroSucc (@OfNat.ofNat Nat (nat_lit 0) (instOfNatNat (nat_lit 0)))))))

@[reducible] noncomputable def ec20330_3365_1_126 :
    OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params → Real :=
  fun (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.true (ec20330_3365_1_120 p)

@[reducible] noncomputable def ec20330_3365_1_127 :
    OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params → Real :=
  fun (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params) ↦ ec20330_3365_1_5 (ec20330_3365_1_95 (OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params.m p) ec20330_3365_1_29)

@[reducible] noncomputable def ec20330_3365_1_128 :
    OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params → Real :=
  fun (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params) ↦ ec20330_3365_1_96 (ec20330_3365_1_31 p) ec20330_3365_1_30

@[reducible] noncomputable def ec20330_3365_1_129 :
    OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params → Real :=
  fun (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.true (ec20330_3365_1_121 p)

@[reducible] noncomputable def ec20330_3365_1_130 :
    OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params → Real :=
  fun (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params) ↦ ec20330_3365_1_96 (ec20330_3365_1_25 p) ec20330_3365_1_29

@[reducible] noncomputable def ec20330_3365_1_131 :
    OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params → Real :=
  fun (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params) ↦ ec20330_3365_1_5 (ec20330_3365_1_117 p)

@[reducible] noncomputable def ec20330_3365_1_132 :
    OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params → Real :=
  fun (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.true (ec20330_3365_1_124 p)

@[reducible] noncomputable def ec20330_3365_1_133 :
    OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params → Nat :=
  fun (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params) ↦ ec20330_3365_1_59 (ec20330_3365_1_101 p) (OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params.B p)

@[reducible] noncomputable def ec20330_3365_1_134 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 29046896) ec20330_3365_1_123

@[reducible] noncomputable def ec20330_3365_1_136 :
    OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params → Real :=
  fun (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.true (ec20330_3365_1_130 p)

@[reducible] noncomputable def ec20330_3365_1_137 :
    OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params → Real → Real :=
  fun (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params) ↦ ec20330_3365_1_53 (ec20330_3365_1_108 p)

@[reducible] noncomputable def ec20330_3365_1_138 :
    OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 4000004) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 4000004) ec20330_3365_1_4) :=
  @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 4000004) ec20330_3365_1_4 ec20330_3365_1_68 ec20330_3365_1_87

@[reducible] noncomputable def ec20330_3365_1_139 :
    OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params → Real :=
  fun (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.true (ec20330_3365_1_127 p)

@[reducible] noncomputable def ec20330_3365_1_140 :
    OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params → Real :=
  fun (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.true (ec20330_3365_1_131 p)

@[reducible] noncomputable def ec20330_3365_1_141 :
    OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params → Real :=
  fun (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.true (ec20330_3365_1_128 p)

@[reducible] noncomputable def ec20330_3365_1_142 :
    OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params → Real :=
  fun (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params) ↦ ec20330_3365_1_3 (ec20330_3365_1_127 p)

@[reducible] noncomputable def ec20330_3365_1_143 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 29046896) ec20330_3365_1_134

@[reducible] noncomputable def ec20330_3365_1_144 :
    OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 20) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 20) (nat_lit 1)) :=
  fun (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params) ↦ @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 20) (nat_lit 1) (ec20330_3365_1_121 p) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.nil (nat_lit 20))

@[reducible] noncomputable def ec20330_3365_1_145 :
    OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 44) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 44) (nat_lit 1)) :=
  fun (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params) ↦ @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 44) (nat_lit 1) (ec20330_3365_1_120 p) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.nil (nat_lit 44))

@[reducible] noncomputable def ec20330_3365_1_147 :
    OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params → Real :=
  fun (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params) ↦ ec20330_3365_1_5 (ec20330_3365_1_133 p)

@[reducible] noncomputable def ec20330_3365_1_148 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 29046896) ec20330_3365_1_143

@[reducible] noncomputable def ec20330_3365_1_150 :
    OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params → Real :=
  fun (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.true (ec20330_3365_1_142 p)

@[reducible] noncomputable def ec20330_3365_1_151 :
    OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params → Real :=
  fun (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.true (ec20330_3365_1_147 p)

@[reducible] noncomputable def ec20330_3365_1_152 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 29046896) ec20330_3365_1_148

@[reducible] noncomputable def ec20330_3365_1_153 :
    OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params → Real :=
  fun (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params) ↦ ec20330_3365_1_137 p (ec20330_3365_1_31 p)

@[reducible] noncomputable def ec20330_3365_1_154 :
    OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params → Real :=
  fun (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params) ↦ ec20330_3365_1_137 p ec20330_3365_1_45

@[reducible] noncomputable def ec20330_3365_1_157 :
    OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params → Real :=
  fun (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.true (ec20330_3365_1_153 p)

@[reducible] noncomputable def ec20330_3365_1_159 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 29046896) ec20330_3365_1_152

@[reducible] noncomputable def ec20330_3365_1_160 :
    OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 4000004) ec20330_3365_1_32 ec20330_3365_1_138

@[reducible] noncomputable def ec20330_3365_1_162 :
    OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params → Real :=
  fun (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params) ↦ ec20330_3365_1_97 p (ec20330_3365_1_121 p)

@[reducible] noncomputable def ec20330_3365_1_163 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 29046896) ec20330_3365_1_159

@[reducible] noncomputable def ec20330_3365_1_164 :
    OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params → Real :=
  fun (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.true (ec20330_3365_1_162 p)

@[reducible] noncomputable def ec20330_3365_1_166 :
    OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 44) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 44) ec20330_3365_1_6) :=
  fun (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params) ↦ @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 44) ec20330_3365_1_6 (ec20330_3365_1_24 p) (ec20330_3365_1_145 p)

@[reducible] noncomputable def ec20330_3365_1_167 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 29046896) ec20330_3365_1_163

@[reducible] noncomputable def ec20330_3365_1_168 :
    OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 20) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 20) ec20330_3365_1_1) :=
  fun (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params) ↦ @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 20) ec20330_3365_1_1 (ec20330_3365_1_25 p) (ec20330_3365_1_144 p)

@[reducible] noncomputable def ec20330_3365_1_169 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 29046896) ec20330_3365_1_167

@[reducible] noncomputable def ec20330_3365_1_170 :
    OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 29046896) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 29046896) ec20330_3365_1_0) :=
  @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 29046896) ec20330_3365_1_0 ec20330_3365_1_125 ec20330_3365_1_88

@[reducible] noncomputable def ec20330_3365_1_171 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 29046896) ec20330_3365_1_169

@[reducible] noncomputable def ec20330_3365_1_172 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 29046896) ec20330_3365_1_171

@[reducible] noncomputable def ec20330_3365_1_173 :
    OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params → Real :=
  fun (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params) ↦ ec20330_3365_1_97 p (ec20330_3365_1_154 p)

@[reducible] noncomputable def ec20330_3365_1_176 :
    OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env :=
  fun (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 44) ec20330_3365_1_23 (ec20330_3365_1_166 p)

@[reducible] noncomputable def ec20330_3365_1_179 :
    OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env :=
  fun (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 20) ec20330_3365_1_27 (ec20330_3365_1_168 p)

@[reducible] noncomputable def ec20330_3365_1_182 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 29046896) ec20330_3365_1_172

@[reducible] noncomputable def ec20330_3365_1_185 :
    OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params → Real :=
  fun (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params) ↦ ec20330_3365_1_53 ec20330_3365_1_94 (ec20330_3365_1_142 p)

@[reducible] noncomputable def ec20330_3365_1_186 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 29046896) ec20330_3365_1_182

@[reducible] noncomputable def ec20330_3365_1_187 :
    OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params → Real :=
  fun (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.true (ec20330_3365_1_185 p)

@[reducible] noncomputable def ec20330_3365_1_188 :
    OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params → Real :=
  fun (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params) ↦ ec20330_3365_1_53 ec20330_3365_1_113 (ec20330_3365_1_122 p)

@[reducible] noncomputable def ec20330_3365_1_189 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 29046896) ec20330_3365_1_186

@[reducible] noncomputable def ec20330_3365_1_191 :
    OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params → Real :=
  fun (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.true (ec20330_3365_1_188 p)

@[reducible] noncomputable def ec20330_3365_1_192 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 29046896) ec20330_3365_1_189

@[reducible] noncomputable def ec20330_3365_1_194 :
    OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params → Real :=
  fun (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params) ↦ @ec20330_3365_1_12 (@instHDiv Real (@DivInvMonoid.toDiv Real (@GroupWithZero.toDivInvMonoid Real (@DivisionSemiring.toGroupWithZero Real (@Semifield.toDivisionSemiring Real (@Field.toSemifield Real Real.instField)))))) ec20330_3365_1_94 (ec20330_3365_1_127 p)

@[reducible] noncomputable def ec20330_3365_1_195 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 29046896) ec20330_3365_1_192

@[reducible] noncomputable def ec20330_3365_1_197 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 29046896) ec20330_3365_1_195

@[reducible] noncomputable def ec20330_3365_1_198 :
    OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params → Real :=
  fun (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params) ↦ ec20330_3365_1_53 (ec20330_3365_1_120 p) (ec20330_3365_1_147 p)

@[reducible] noncomputable def ec20330_3365_1_200 :
    OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 29046896) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 29046896) ec20330_3365_1_21) :=
  @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 29046896) ec20330_3365_1_21 ec20330_3365_1_82 ec20330_3365_1_170

@[reducible] noncomputable def ec20330_3365_1_201 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 29046896) ec20330_3365_1_197

@[reducible] noncomputable def ec20330_3365_1_203 :
    OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params → Real :=
  fun (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.true (ec20330_3365_1_198 p)

@[reducible] noncomputable def ec20330_3365_1_205 :
    OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params → Real :=
  fun (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params) ↦ ec20330_3365_1_3 (ec20330_3365_1_198 p)

@[reducible] noncomputable def ec20330_3365_1_206 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 29046896) ec20330_3365_1_201

@[reducible] noncomputable def ec20330_3365_1_207 :
    OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params → Real :=
  fun (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.true (ec20330_3365_1_205 p)

@[reducible] noncomputable def ec20330_3365_1_208 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 29046896) ec20330_3365_1_206

@[reducible] noncomputable def ec20330_3365_1_209 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 29046896) ec20330_3365_1_208

@[reducible] noncomputable def ec20330_3365_1_210 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 29046896) ec20330_3365_1_209

@[reducible] noncomputable def ec20330_3365_1_211 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 29046896) ec20330_3365_1_210

@[reducible] noncomputable def ec20330_3365_1_212 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 29046896) ec20330_3365_1_211

@[reducible] noncomputable def ec20330_3365_1_213 :
    OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params → Real :=
  fun (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params) ↦ ec20330_3365_1_104 (ec20330_3365_1_198 p)

@[reducible] noncomputable def ec20330_3365_1_214 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 29046896) ec20330_3365_1_212

@[reducible] noncomputable def ec20330_3365_1_215 :
    OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params → Real :=
  fun (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params) ↦ ec20330_3365_1_99 (ec20330_3365_1_205 p)

@[reducible] noncomputable def ec20330_3365_1_219 :
    OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params → Real :=
  fun (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.true (ec20330_3365_1_215 p)

@[reducible] noncomputable def ec20330_3365_1_238 :
    OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params → Real :=
  fun (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params) ↦ ec20330_3365_1_79 (ec20330_3365_1_213 p) ec20330_3365_1_63

@[reducible] noncomputable def ec20330_3365_1_241 :
    OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params → Real :=
  fun (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params) ↦ ec20330_3365_1_53 (ec20330_3365_1_213 p) ec20330_3365_1_92

@[reducible] noncomputable def ec20330_3365_1_243 :
    OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 29046896) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 29046896) ec20330_3365_1_49) :=
  fun (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params) ↦ @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 29046896) ec20330_3365_1_49 (ec20330_3365_1_140 p) ec20330_3365_1_200

@[reducible] noncomputable def ec20330_3365_1_245 :
    OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params → Real :=
  fun (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.true (ec20330_3365_1_241 p)

@[reducible] noncomputable def ec20330_3365_1_248 :
    OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 404) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 404) (nat_lit 1)) :=
  fun (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params) ↦ @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 404) (nat_lit 1) (ec20330_3365_1_241 p) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.nil (nat_lit 404))

@[reducible] noncomputable def ec20330_3365_1_265 :
    OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params → Real :=
  fun (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params) ↦ ec20330_3365_1_53 (ec20330_3365_1_188 p) (ec20330_3365_1_194 p)

@[reducible] noncomputable def ec20330_3365_1_268 :
    OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params → Real :=
  fun (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.true (ec20330_3365_1_265 p)

@[reducible] noncomputable def ec20330_3365_1_315 :
    OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 404) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 404) ec20330_3365_1_9) :=
  fun (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params) ↦ @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 404) ec20330_3365_1_9 (ec20330_3365_1_215 p) (ec20330_3365_1_248 p)

@[reducible] noncomputable def ec20330_3365_1_322 :
    OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env :=
  fun (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 404) ec20330_3365_1_28 (ec20330_3365_1_315 p)

@[reducible] noncomputable def ec20330_3365_1_329 :
    OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 29046896) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 29046896) ec20330_3365_1_74) :=
  fun (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params) ↦ @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 29046896) ec20330_3365_1_74 (ec20330_3365_1_245 p) (ec20330_3365_1_243 p)

@[reducible] noncomputable def ec20330_3365_1_384 :
    OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 29046896) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 29046896) ec20330_3365_1_90) :=
  fun (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params) ↦ @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 29046896) ec20330_3365_1_90 (ec20330_3365_1_219 p) (ec20330_3365_1_329 p)

@[reducible] noncomputable def ec20330_3365_1_405 :
    OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 29046896) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 29046896) ec20330_3365_1_100) :=
  fun (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params) ↦ @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 29046896) ec20330_3365_1_100 (ec20330_3365_1_268 p) (ec20330_3365_1_384 p)

@[reducible] noncomputable def ec20330_3365_1_411 :
    OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 29046896) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 29046896) ec20330_3365_1_105) :=
  fun (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params) ↦ @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 29046896) ec20330_3365_1_105 (ec20330_3365_1_191 p) (ec20330_3365_1_405 p)

@[reducible] noncomputable def ec20330_3365_1_414 :
    OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 29046896) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 29046896) ec20330_3365_1_109) :=
  fun (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params) ↦ @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 29046896) ec20330_3365_1_109 ec20330_3365_1_11 (ec20330_3365_1_411 p)

@[reducible] noncomputable def ec20330_3365_1_420 :
    OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 29046896) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 29046896) ec20330_3365_1_118) :=
  fun (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params) ↦ @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 29046896) ec20330_3365_1_118 (ec20330_3365_1_187 p) (ec20330_3365_1_414 p)

@[reducible] noncomputable def ec20330_3365_1_422 :
    OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 29046896) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 29046896) ec20330_3365_1_123) :=
  fun (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params) ↦ @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 29046896) ec20330_3365_1_123 ec20330_3365_1_16 (ec20330_3365_1_420 p)

@[reducible] noncomputable def ec20330_3365_1_425 :
    OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 29046896) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 29046896) ec20330_3365_1_134) :=
  fun (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params) ↦ @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 29046896) ec20330_3365_1_134 (ec20330_3365_1_141 p) (ec20330_3365_1_422 p)

@[reducible] noncomputable def ec20330_3365_1_428 :
    OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 29046896) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 29046896) ec20330_3365_1_143) :=
  fun (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params) ↦ @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 29046896) ec20330_3365_1_143 ec20330_3365_1_17 (ec20330_3365_1_425 p)

@[reducible] noncomputable def ec20330_3365_1_429 :
    OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 29046896) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 29046896) ec20330_3365_1_148) :=
  fun (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params) ↦ @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 29046896) ec20330_3365_1_148 (ec20330_3365_1_54 p) (ec20330_3365_1_428 p)

@[reducible] noncomputable def ec20330_3365_1_430 :
    OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 29046896) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 29046896) ec20330_3365_1_152) :=
  fun (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params) ↦ @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 29046896) ec20330_3365_1_152 ec20330_3365_1_18 (ec20330_3365_1_429 p)

@[reducible] noncomputable def ec20330_3365_1_431 :
    OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 29046896) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 29046896) ec20330_3365_1_159) :=
  fun (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params) ↦ @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 29046896) ec20330_3365_1_159 ec20330_3365_1_15 (ec20330_3365_1_430 p)

@[reducible] noncomputable def ec20330_3365_1_435 :
    OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 29046896) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 29046896) ec20330_3365_1_163) :=
  fun (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params) ↦ @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 29046896) ec20330_3365_1_163 (ec20330_3365_1_132 p) (ec20330_3365_1_431 p)

@[reducible] noncomputable def ec20330_3365_1_437 :
    OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 29046896) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 29046896) ec20330_3365_1_167) :=
  fun (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params) ↦ @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 29046896) ec20330_3365_1_167 ec20330_3365_1_19 (ec20330_3365_1_435 p)

@[reducible] noncomputable def ec20330_3365_1_442 :
    OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 29046896) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 29046896) ec20330_3365_1_169) :=
  fun (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params) ↦ @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 29046896) ec20330_3365_1_169 (ec20330_3365_1_150 p) (ec20330_3365_1_437 p)

@[reducible] noncomputable def ec20330_3365_1_446 :
    OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 29046896) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 29046896) ec20330_3365_1_171) :=
  fun (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params) ↦ @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 29046896) ec20330_3365_1_171 (ec20330_3365_1_207 p) (ec20330_3365_1_442 p)

@[reducible] noncomputable def ec20330_3365_1_449 :
    OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 29046896) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 29046896) ec20330_3365_1_172) :=
  fun (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params) ↦ @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 29046896) ec20330_3365_1_172 (ec20330_3365_1_203 p) (ec20330_3365_1_446 p)

@[reducible] noncomputable def ec20330_3365_1_450 :
    OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 29046896) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 29046896) ec20330_3365_1_182) :=
  fun (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params) ↦ @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 29046896) ec20330_3365_1_182 (ec20330_3365_1_139 p) (ec20330_3365_1_449 p)

@[reducible] noncomputable def ec20330_3365_1_452 :
    OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 29046896) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 29046896) ec20330_3365_1_186) :=
  fun (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params) ↦ @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 29046896) ec20330_3365_1_186 (ec20330_3365_1_83 p) (ec20330_3365_1_450 p)

@[reducible] noncomputable def ec20330_3365_1_453 :
    OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 29046896) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 29046896) ec20330_3365_1_189) :=
  fun (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params) ↦ @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 29046896) ec20330_3365_1_189 ec20330_3365_1_13 (ec20330_3365_1_452 p)

@[reducible] noncomputable def ec20330_3365_1_455 :
    OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 29046896) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 29046896) ec20330_3365_1_192) :=
  fun (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params) ↦ @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 29046896) ec20330_3365_1_192 (ec20330_3365_1_126 p) (ec20330_3365_1_453 p)

@[reducible] noncomputable def ec20330_3365_1_457 :
    OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 29046896) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 29046896) ec20330_3365_1_195) :=
  fun (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params) ↦ @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 29046896) ec20330_3365_1_195 (ec20330_3365_1_151 p) (ec20330_3365_1_455 p)

@[reducible] noncomputable def ec20330_3365_1_458 :
    OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 29046896) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 29046896) ec20330_3365_1_197) :=
  fun (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params) ↦ @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 29046896) ec20330_3365_1_197 (ec20330_3365_1_50 p) (ec20330_3365_1_457 p)

@[reducible] noncomputable def ec20330_3365_1_459 :
    OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 29046896) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 29046896) ec20330_3365_1_201) :=
  fun (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params) ↦ @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 29046896) ec20330_3365_1_201 ec20330_3365_1_20 (ec20330_3365_1_458 p)

@[reducible] noncomputable def ec20330_3365_1_461 :
    OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 29046896) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 29046896) ec20330_3365_1_206) :=
  fun (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params) ↦ @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 29046896) ec20330_3365_1_206 (ec20330_3365_1_136 p) (ec20330_3365_1_459 p)

@[reducible] noncomputable def ec20330_3365_1_462 :
    OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 29046896) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 29046896) ec20330_3365_1_208) :=
  fun (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params) ↦ @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 29046896) ec20330_3365_1_208 (ec20330_3365_1_51 p) (ec20330_3365_1_461 p)

@[reducible] noncomputable def ec20330_3365_1_463 :
    OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 29046896) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 29046896) ec20330_3365_1_209) :=
  fun (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params) ↦ @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 29046896) ec20330_3365_1_209 (ec20330_3365_1_157 p) (ec20330_3365_1_462 p)

@[reducible] noncomputable def ec20330_3365_1_464 :
    OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 29046896) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 29046896) ec20330_3365_1_210) :=
  fun (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params) ↦ @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 29046896) ec20330_3365_1_210 ec20330_3365_1_14 (ec20330_3365_1_463 p)

@[reducible] noncomputable def ec20330_3365_1_465 :
    OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 29046896) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 29046896) ec20330_3365_1_211) :=
  fun (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params) ↦ @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 29046896) ec20330_3365_1_211 (ec20330_3365_1_164 p) (ec20330_3365_1_464 p)

@[reducible] noncomputable def ec20330_3365_1_466 :
    OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 29046896) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 29046896) ec20330_3365_1_212) :=
  fun (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params) ↦ @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 29046896) ec20330_3365_1_212 (ec20330_3365_1_129 p) (ec20330_3365_1_465 p)

@[reducible] noncomputable def ec20330_3365_1_470 :
    OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env :=
  fun (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 29046896) ec20330_3365_1_214 (ec20330_3365_1_466 p)

namespace Grid

variable {c : Frame p} (g : Grid c)

/-- Indices of bins on the clock fan. -/
abbrev Bin := Fan.Bin g.n

/-- Bin time: lower endpoint for finite bins, edge of grid for tails. -/
def time : g.Bin → ℝ
  | .back | .low => L p
  | .mid i => g.cut i.castSucc
  | .high => H p

/-- End bins, assigned to the output time window. -/
def IsEnd : g.Bin → Prop
  | .mid i => c.openTime ≤ g.cut i.castSucc ∧ g.cut i.succ ≤ c.closeTime
  | _ => False

open scoped Classical in
/-- Set of indices satisfying `IsEnd`. -/
def ends : Finset g.Bin := Finset.univ.filter g.IsEnd

end Grid

end OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Geometry
end
end

section
-- module Solutions.OAIQ846ER.ExtendedRiemannHypothesis_Clock_Geometry_Motion
attribute [-instance] _root_.OAI.NumberTheory.ExtendedRiemannHypothesis.Cell.instSetLikePlane _root_.OAI.NumberTheory.ExtendedRiemannHypothesis.Pair.instCoeFunForallPlaneReal _root_.OAI.NumberTheory.ExtendedRiemannHypothesis.Profile.instFunLikePlaneReal _root_.OAI.NumberTheory.ExtendedRiemannHypothesis.instFunLikePLPlaneReal _root_.OAI.NumberTheory.Transcendence.Arith.instSMulCommClassAlgEquivRingOfIntegers_solutions _root_.OAI.NumberTheory.Transcendence.numberField_map _root_.OAI.NumberTheory.Transcendence.zhatFact
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

/-!
# Speed geometry: forward and backward invariants

In a transition from `P` to `R = Q + P`, letter momentum `Q` is in the bit sector or
extremely small. In particular, up to the one-step slack `δ`, it can only
* increase the horizontal coordinate,
* decrease `ell`, and
* increase `lag t` for `0 ≤ t ≤ 2`.

This monotonicity lets us bound trajectories both **forward** (from the anchor)
and **backward** (from the endpoint). Intersecting the two invariants pins `ell`
between `0.8` and `2`, and horizontal coordinate divided by `ell` between `L` and
`H`. Now the bins track this time near-exactly, so we can compare time displacement
with horizontal letter momentum locally.

Here we prove the estimates on the plane, for later transfer.
-/

noncomputable section

open OAI.NumberTheory.Transcendence.Tensor (Plane)

namespace OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Geometry

variable {p : Params}

/-- A little above the lowest time `L`. -/
def L' (p : Params) : ℝ := 1 - ρ p / 2

namespace Frame

variable (c : Frame p)

/-- Forward invariant at degree `n`. -/
def Forward (n : ℕ) (P : Plane) : Prop :=
  -(ρ p / 100) - n * δ p ≤ c.lag (L' p) P

/-- Backward invariant at degree `n`. -/
def Target (n : ℕ) (P : Plane) : Prop :=
  0.8 + n * δ p ≤ c.ell P ∧
  P 0 ≤ 1.2 - n * δ p ∧
  c.lag (H p) P ≤ -(n * δ p)

/-- The anchor's momentum is here (inside its sector or small). -/
def Anchor (P : Plane) : Prop :=
  c.Iy.interior P ∨ p.M ^ 10 * ‖P‖ ≤ 1

/-- Each letter's momentum is here (inside the bit sector or small). -/
def Letter (P : Plane) : Prop :=
  c.Ix.interior P ∨ p.Z * ‖P‖ ≤ 1

@[reducible] noncomputable def ec24571_2517_1_3 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 4000004) (nat_lit 1)

@[reducible] noncomputable def ec24571_2517_1_5 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 236784) (nat_lit 1)

@[reducible] noncomputable def ec24571_2517_1_6 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 404) (nat_lit 1)

@[reducible] noncomputable def ec24571_2517_1_8 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 4004) (nat_lit 1)

@[reducible] noncomputable def ec24571_2517_1_10 :
    Real :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Rules.Scale.K Bool.true (nat_lit 1000000) (nat_lit 1)

@[reducible] noncomputable def ec24571_2517_1_11 :
    Real :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Rules.Scale.K Bool.true (nat_lit 2) (nat_lit 1)

@[reducible] noncomputable def ec24571_2517_1_12 :
    Real :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Rules.Scale.K Bool.true (nat_lit 1000) (nat_lit 1)

@[reducible] noncomputable def ec24571_2517_1_13 :
    Real :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Rules.Scale.K Bool.true (nat_lit 15625) (nat_lit 1)

@[reducible] noncomputable def ec24571_2517_1_14 :
    Real :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Rules.Scale.K Bool.true (nat_lit 125) (nat_lit 1)

@[reducible] noncomputable def ec24571_2517_1_16 :
    OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params → Real :=
  fun (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.true (OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params.M p)

@[reducible] noncomputable def ec24571_2517_1_17 :
    Real :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Rules.Scale.K Bool.true (nat_lit 5) (nat_lit 1)

@[reducible] noncomputable def ec24571_2517_1_18 :
    Real :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Rules.Scale.K Bool.true (nat_lit 1) (nat_lit 100)

@[reducible] noncomputable def ec24571_2517_1_19 :
    Real :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Rules.Scale.K Bool.true (nat_lit 25) (nat_lit 1)

@[reducible] noncomputable def ec24571_2517_1_20 :
    Real :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Rules.Scale.K Bool.true (nat_lit 100) (nat_lit 1)

@[reducible] noncomputable def ec24571_2517_1_21 :
    OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params → Real :=
  fun (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params) ↦ ec24571_2517_1_7 (OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params.q p)

@[reducible] noncomputable def ec24571_2517_1_22 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 4004) ec24571_2517_1_8

@[reducible] noncomputable def ec24571_2517_1_24 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 236784) ec24571_2517_1_5

@[reducible] noncomputable def ec24571_2517_1_27 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 404) ec24571_2517_1_6

@[reducible] noncomputable def ec24571_2517_1_29 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 4000004) ec24571_2517_1_3

@[reducible] noncomputable def ec24571_2517_1_43 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 236784) ec24571_2517_1_24

@[reducible] noncomputable def ec24571_2517_1_45 :
    OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params → Real :=
  fun (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.true (ec24571_2517_1_21 p)

@[reducible] noncomputable def ec24571_2517_1_53 :
    OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params → Real :=
  fun (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params) ↦ ec24571_2517_1_0 (ec24571_2517_1_21 p)

@[reducible] noncomputable def ec24571_2517_1_54 :
    Real :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.true ec24571_2517_1_32

@[reducible] noncomputable def ec24571_2517_1_55 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 236784) ec24571_2517_1_43

@[reducible] noncomputable def ec24571_2517_1_65 :
    OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 236784) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 236784) (nat_lit 1)) :=
  @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 236784) (nat_lit 1) ec24571_2517_1_13 (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.nil (nat_lit 236784))

@[reducible] noncomputable def ec24571_2517_1_67 :
    OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params → Real :=
  fun (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.true (ec24571_2517_1_53 p)

@[reducible] noncomputable def ec24571_2517_1_68 :
    Real :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.true ec24571_2517_1_52

@[reducible] noncomputable def ec24571_2517_1_70 :
    OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 4004) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 4004) (nat_lit 1)) :=
  fun (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params) ↦ @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 4004) (nat_lit 1) (ec24571_2517_1_21 p) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.nil (nat_lit 4004))

@[reducible] noncomputable def ec24571_2517_1_71 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 236784) ec24571_2517_1_55

@[reducible] noncomputable def ec24571_2517_1_72 :
    OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 4000004) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 4000004) (nat_lit 1)) :=
  @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 4000004) (nat_lit 1) ec24571_2517_1_32 (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.nil (nat_lit 4000004))

@[reducible] noncomputable def ec24571_2517_1_77 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 236784) ec24571_2517_1_71

@[reducible] noncomputable def ec24571_2517_1_78 :
    OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params → Nat → Real :=
  fun (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params) ↦ @HPow.hPow Real Nat Real (@instHPow Real Nat (@NPow.toPow Real (@Monoid.toNPow Real Real.instMonoid))) (OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params.M p)

@[reducible] noncomputable def ec24571_2517_1_79 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 236784) ec24571_2517_1_77

@[reducible] noncomputable def ec24571_2517_1_80 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 236784) ec24571_2517_1_79

@[reducible] noncomputable def ec24571_2517_1_81 :
    OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params → Real :=
  fun (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params) ↦ ec24571_2517_1_78 p ec24571_2517_1_26

@[reducible] noncomputable def ec24571_2517_1_84 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 236784) ec24571_2517_1_80

@[reducible] noncomputable def ec24571_2517_1_85 :
    OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params → Real :=
  fun (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params) ↦ ec24571_2517_1_78 p ec24571_2517_1_23

@[reducible] noncomputable def ec24571_2517_1_89 :
    OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 236784) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 236784) ec24571_2517_1_5) :=
  @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 236784) ec24571_2517_1_5 ec24571_2517_1_32 ec24571_2517_1_65

@[reducible] noncomputable def ec24571_2517_1_90 :
    OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params → Real :=
  fun (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params) ↦ ec24571_2517_1_59 ec24571_2517_1_32 (ec24571_2517_1_21 p)

@[reducible] noncomputable def ec24571_2517_1_91 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 236784) ec24571_2517_1_84

@[reducible] noncomputable def ec24571_2517_1_92 :
    OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params → Real :=
  fun (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.true (ec24571_2517_1_81 p)

@[reducible] noncomputable def ec24571_2517_1_93 :
    Real :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.true (@OfNat.ofNat Real (nat_lit 2) (@instOfNatAtLeastTwo Real (nat_lit 2) Real.instNatCast (@Nat.instAtLeastTwoHAddOfNat (@OfNat.ofNat Nat (nat_lit 1) (instOfNatNat (nat_lit 1))) (@Nat.instNeZeroSucc (@OfNat.ofNat Nat (nat_lit 0) (instOfNatNat (nat_lit 0)))))))

@[reducible] noncomputable def ec24571_2517_1_94 :
    OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params → Real :=
  fun (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params) ↦ ec24571_2517_1_49 ec24571_2517_1_32 (ec24571_2517_1_53 p)

@[reducible] noncomputable def ec24571_2517_1_95 :
    OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params → Real :=
  fun (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.true (ec24571_2517_1_85 p)

@[reducible] noncomputable def ec24571_2517_1_97 :
    OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params → Real :=
  fun (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.true (ec24571_2517_1_94 p)

@[reducible] noncomputable def ec24571_2517_1_98 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 236784) ec24571_2517_1_91

@[reducible] noncomputable def ec24571_2517_1_99 :
    OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 4000004) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 4000004) ec24571_2517_1_3) :=
  @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 4000004) ec24571_2517_1_3 ec24571_2517_1_52 ec24571_2517_1_72

@[reducible] noncomputable def ec24571_2517_1_100 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 236784) ec24571_2517_1_98

@[reducible] noncomputable def ec24571_2517_1_101 :
    OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 404) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 404) (nat_lit 1)) :=
  fun (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params) ↦ @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 404) (nat_lit 1) (ec24571_2517_1_94 p) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.nil (nat_lit 404))

@[reducible] noncomputable def ec24571_2517_1_102 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 236784) ec24571_2517_1_100

@[reducible] noncomputable def ec24571_2517_1_103 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 236784) ec24571_2517_1_102

@[reducible] noncomputable def ec24571_2517_1_109 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 236784) ec24571_2517_1_103

@[reducible] noncomputable def ec24571_2517_1_110 :
    OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 4000004) ec24571_2517_1_29 ec24571_2517_1_99

@[reducible] noncomputable def ec24571_2517_1_111 :
    OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 236784) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 236784) ec24571_2517_1_24) :=
  @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 236784) ec24571_2517_1_24 ec24571_2517_1_14 ec24571_2517_1_89

@[reducible] noncomputable def ec24571_2517_1_112 :
    OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params → Real :=
  fun (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params) ↦ ec24571_2517_1_49 ec24571_2517_1_87 (ec24571_2517_1_21 p)

@[reducible] noncomputable def ec24571_2517_1_113 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 236784) ec24571_2517_1_109

@[reducible] noncomputable def ec24571_2517_1_114 :
    OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params → Real :=
  fun (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.true (ec24571_2517_1_112 p)

@[reducible] noncomputable def ec24571_2517_1_115 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 236784) ec24571_2517_1_113

@[reducible] noncomputable def ec24571_2517_1_116 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 236784) ec24571_2517_1_115

@[reducible] noncomputable def ec24571_2517_1_117 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 236784) ec24571_2517_1_116

@[reducible] noncomputable def ec24571_2517_1_118 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 236784) ec24571_2517_1_117

@[reducible] noncomputable def ec24571_2517_1_119 :
    OAI.NumberTheory.Transcendence.Tensor.Plane → Real :=
  fun (P : OAI.NumberTheory.Transcendence.Tensor.Plane) ↦ @Norm.norm OAI.NumberTheory.Transcendence.Tensor.Plane (@PiLp.instNorm (@OfNat.ofNat ENNReal (nat_lit 2) (@instOfNatAtLeastTwo ENNReal (nat_lit 2) (@AddMonoidWithOne.toNatCast ENNReal (@AddCommMonoidWithOne.toAddMonoidWithOne ENNReal ENNReal.instAddCommMonoidWithOne)) PiLp.innerProductSpace._proof_1)) (Fin ec24571_2517_1_28) (fun (x : Fin ec24571_2517_1_28) ↦ Real) (Fin.fintype ec24571_2517_1_28) fun (i : Fin ec24571_2517_1_28) ↦ Real.norm) P

@[reducible] noncomputable def ec24571_2517_1_120 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 236784) ec24571_2517_1_118

@[reducible] noncomputable def ec24571_2517_1_121 :
    OAI.NumberTheory.Transcendence.Tensor.Plane → Real :=
  fun (P : OAI.NumberTheory.Transcendence.Tensor.Plane) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.true (ec24571_2517_1_119 P)

@[reducible] noncomputable def ec24571_2517_1_122 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 236784) ec24571_2517_1_120

@[reducible] noncomputable def ec24571_2517_1_123 :
    OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 4004) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 4004) ec24571_2517_1_8) :=
  fun (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params) ↦ @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 4004) ec24571_2517_1_8 (ec24571_2517_1_112 p) (ec24571_2517_1_70 p)

@[reducible] noncomputable def ec24571_2517_1_124 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 236784) ec24571_2517_1_122

@[reducible] noncomputable def ec24571_2517_1_125 :
    OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 236784) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 236784) ec24571_2517_1_43) :=
  @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 236784) ec24571_2517_1_43 ec24571_2517_1_54 ec24571_2517_1_111

@[reducible] noncomputable def ec24571_2517_1_126 :
    OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params → Real :=
  fun (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params) ↦ ec24571_2517_1_59 (ec24571_2517_1_90 p) ec24571_2517_1_83

@[reducible] noncomputable def ec24571_2517_1_127 :
    OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params → Real :=
  fun (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params) ↦ ec24571_2517_1_49 (ec24571_2517_1_90 p) ec24571_2517_1_96

@[reducible] noncomputable def ec24571_2517_1_128 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 236784) ec24571_2517_1_124

@[reducible] noncomputable def ec24571_2517_1_132 :
    OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params → Real :=
  fun (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.true (ec24571_2517_1_127 p)

@[reducible] noncomputable def ec24571_2517_1_138 :
    OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env :=
  fun (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 4004) ec24571_2517_1_22 (ec24571_2517_1_123 p)

@[reducible] noncomputable def ec24571_2517_1_157 :
    OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 236784) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 236784) ec24571_2517_1_55) :=
  @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 236784) ec24571_2517_1_55 ec24571_2517_1_20 ec24571_2517_1_125

@[reducible] noncomputable def ec24571_2517_1_167 :
    OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params → OAI.NumberTheory.Transcendence.Tensor.Plane → Real :=
  fun (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params) (P : OAI.NumberTheory.Transcendence.Tensor.Plane) ↦ ec24571_2517_1_49 (ec24571_2517_1_85 p) (ec24571_2517_1_119 P)

@[reducible] noncomputable def ec24571_2517_1_168 :
    OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params → OAI.NumberTheory.Transcendence.Tensor.Plane → Real :=
  fun (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params) (P : OAI.NumberTheory.Transcendence.Tensor.Plane) ↦ ec24571_2517_1_49 (ec24571_2517_1_81 p) (ec24571_2517_1_119 P)

@[reducible] noncomputable def ec24571_2517_1_171 :
    OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params → OAI.NumberTheory.Transcendence.Tensor.Plane → Real :=
  fun (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params) (P : OAI.NumberTheory.Transcendence.Tensor.Plane) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.true (ec24571_2517_1_167 p P)

@[reducible] noncomputable def ec24571_2517_1_172 :
    OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params → OAI.NumberTheory.Transcendence.Tensor.Plane → Real :=
  fun (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params) (P : OAI.NumberTheory.Transcendence.Tensor.Plane) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.true (ec24571_2517_1_168 p P)

@[reducible] noncomputable def ec24571_2517_1_186 :
    OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 236784) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 236784) ec24571_2517_1_71) :=
  @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 236784) ec24571_2517_1_71 ec24571_2517_1_17 ec24571_2517_1_157

@[reducible] noncomputable def ec24571_2517_1_187 :
    OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 404) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 404) ec24571_2517_1_6) :=
  fun (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params) ↦ @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 404) ec24571_2517_1_6 (ec24571_2517_1_127 p) (ec24571_2517_1_101 p)

@[reducible] noncomputable def ec24571_2517_1_196 :
    OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env :=
  fun (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 404) ec24571_2517_1_27 (ec24571_2517_1_187 p)

@[reducible] noncomputable def ec24571_2517_1_218 :
    OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 236784) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 236784) ec24571_2517_1_77) :=
  @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 236784) ec24571_2517_1_77 ec24571_2517_1_93 ec24571_2517_1_186

@[reducible] noncomputable def ec24571_2517_1_232 :
    OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 236784) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 236784) ec24571_2517_1_79) :=
  @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 236784) ec24571_2517_1_79 ec24571_2517_1_19 ec24571_2517_1_218

@[reducible] noncomputable def ec24571_2517_1_266 :
    OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params → OAI.NumberTheory.Transcendence.Tensor.Plane → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 236784) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 236784) ec24571_2517_1_80) :=
  fun (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params) (P : OAI.NumberTheory.Transcendence.Tensor.Plane) ↦ @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 236784) ec24571_2517_1_80 (ec24571_2517_1_171 p P) ec24571_2517_1_232

@[reducible] noncomputable def ec24571_2517_1_278 :
    OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params → OAI.NumberTheory.Transcendence.Tensor.Plane → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 236784) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 236784) ec24571_2517_1_84) :=
  fun (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params) (P : OAI.NumberTheory.Transcendence.Tensor.Plane) ↦ @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 236784) ec24571_2517_1_84 (ec24571_2517_1_95 p) (ec24571_2517_1_266 p P)

@[reducible] noncomputable def ec24571_2517_1_283 :
    OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params → OAI.NumberTheory.Transcendence.Tensor.Plane → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 236784) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 236784) ec24571_2517_1_91) :=
  fun (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params) (P : OAI.NumberTheory.Transcendence.Tensor.Plane) ↦ @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 236784) ec24571_2517_1_91 (ec24571_2517_1_121 P) (ec24571_2517_1_278 p P)

@[reducible] noncomputable def ec24571_2517_1_289 :
    OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params → OAI.NumberTheory.Transcendence.Tensor.Plane → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 236784) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 236784) ec24571_2517_1_98) :=
  fun (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params) (P : OAI.NumberTheory.Transcendence.Tensor.Plane) ↦ @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 236784) ec24571_2517_1_98 (ec24571_2517_1_172 p P) (ec24571_2517_1_283 p P)

@[reducible] noncomputable def ec24571_2517_1_292 :
    OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params → OAI.NumberTheory.Transcendence.Tensor.Plane → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 236784) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 236784) ec24571_2517_1_100) :=
  fun (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params) (P : OAI.NumberTheory.Transcendence.Tensor.Plane) ↦ @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 236784) ec24571_2517_1_100 (ec24571_2517_1_92 p) (ec24571_2517_1_289 p P)

@[reducible] noncomputable def ec24571_2517_1_296 :
    OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params → OAI.NumberTheory.Transcendence.Tensor.Plane → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 236784) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 236784) ec24571_2517_1_102) :=
  fun (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params) (P : OAI.NumberTheory.Transcendence.Tensor.Plane) ↦ @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 236784) ec24571_2517_1_102 (ec24571_2517_1_16 p) (ec24571_2517_1_292 p P)

@[reducible] noncomputable def ec24571_2517_1_297 :
    OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params → OAI.NumberTheory.Transcendence.Tensor.Plane → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 236784) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 236784) ec24571_2517_1_103) :=
  fun (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params) (P : OAI.NumberTheory.Transcendence.Tensor.Plane) ↦ @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 236784) ec24571_2517_1_103 (ec24571_2517_1_67 p) (ec24571_2517_1_296 p P)

@[reducible] noncomputable def ec24571_2517_1_298 :
    OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params → OAI.NumberTheory.Transcendence.Tensor.Plane → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 236784) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 236784) ec24571_2517_1_109) :=
  fun (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params) (P : OAI.NumberTheory.Transcendence.Tensor.Plane) ↦ @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 236784) ec24571_2517_1_109 (ec24571_2517_1_45 p) (ec24571_2517_1_297 p P)

@[reducible] noncomputable def ec24571_2517_1_300 :
    OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params → OAI.NumberTheory.Transcendence.Tensor.Plane → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 236784) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 236784) ec24571_2517_1_113) :=
  fun (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params) (P : OAI.NumberTheory.Transcendence.Tensor.Plane) ↦ @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 236784) ec24571_2517_1_113 ec24571_2517_1_68 (ec24571_2517_1_298 p P)

@[reducible] noncomputable def ec24571_2517_1_302 :
    OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params → OAI.NumberTheory.Transcendence.Tensor.Plane → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 236784) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 236784) ec24571_2517_1_115) :=
  fun (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params) (P : OAI.NumberTheory.Transcendence.Tensor.Plane) ↦ @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 236784) ec24571_2517_1_115 (ec24571_2517_1_114 p) (ec24571_2517_1_300 p P)

@[reducible] noncomputable def ec24571_2517_1_304 :
    OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params → OAI.NumberTheory.Transcendence.Tensor.Plane → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 236784) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 236784) ec24571_2517_1_116) :=
  fun (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params) (P : OAI.NumberTheory.Transcendence.Tensor.Plane) ↦ @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 236784) ec24571_2517_1_116 (ec24571_2517_1_132 p) (ec24571_2517_1_302 p P)

@[reducible] noncomputable def ec24571_2517_1_307 :
    OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params → OAI.NumberTheory.Transcendence.Tensor.Plane → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 236784) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 236784) ec24571_2517_1_117) :=
  fun (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params) (P : OAI.NumberTheory.Transcendence.Tensor.Plane) ↦ @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 236784) ec24571_2517_1_117 (ec24571_2517_1_97 p) (ec24571_2517_1_304 p P)

@[reducible] noncomputable def ec24571_2517_1_310 :
    OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params → OAI.NumberTheory.Transcendence.Tensor.Plane → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 236784) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 236784) ec24571_2517_1_118) :=
  fun (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params) (P : OAI.NumberTheory.Transcendence.Tensor.Plane) ↦ @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 236784) ec24571_2517_1_118 ec24571_2517_1_10 (ec24571_2517_1_307 p P)

@[reducible] noncomputable def ec24571_2517_1_311 :
    OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params → OAI.NumberTheory.Transcendence.Tensor.Plane → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 236784) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 236784) ec24571_2517_1_120) :=
  fun (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params) (P : OAI.NumberTheory.Transcendence.Tensor.Plane) ↦ @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 236784) ec24571_2517_1_120 ec24571_2517_1_12 (ec24571_2517_1_310 p P)

@[reducible] noncomputable def ec24571_2517_1_313 :
    OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params → OAI.NumberTheory.Transcendence.Tensor.Plane → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 236784) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 236784) ec24571_2517_1_122) :=
  fun (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params) (P : OAI.NumberTheory.Transcendence.Tensor.Plane) ↦ @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 236784) ec24571_2517_1_122 ec24571_2517_1_18 (ec24571_2517_1_311 p P)

@[reducible] noncomputable def ec24571_2517_1_314 :
    OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params → OAI.NumberTheory.Transcendence.Tensor.Plane → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 236784) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 236784) ec24571_2517_1_124) :=
  fun (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params) (P : OAI.NumberTheory.Transcendence.Tensor.Plane) ↦ @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 236784) ec24571_2517_1_124 ec24571_2517_1_11 (ec24571_2517_1_313 p P)

@[reducible] noncomputable def ec24571_2517_1_320 :
    OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params → OAI.NumberTheory.Transcendence.Tensor.Plane → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env :=
  fun (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params) (P : OAI.NumberTheory.Transcendence.Tensor.Plane) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 236784) ec24571_2517_1_128 (ec24571_2517_1_314 p P)

@[reducible] noncomputable def ec24571_2517_1_551 :
    OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params → OAI.NumberTheory.Transcendence.Tensor.Plane → Real :=
  fun (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params) (P : OAI.NumberTheory.Transcendence.Tensor.Plane) ↦ ec24571_2517_1_168 p P

@[reducible] noncomputable def ec24571_2671_1_2 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 4000004) (nat_lit 1)

@[reducible] noncomputable def ec24571_2671_1_4 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 20) (nat_lit 1)

@[reducible] noncomputable def ec24571_2671_1_15 :
    OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params → Real :=
  fun (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.true (OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params.M p)

@[reducible] noncomputable def ec24571_2671_1_28 :
    OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params → Real :=
  fun (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params) ↦ ec24571_2671_1_9 (OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params.B p)

@[reducible] noncomputable def ec24571_2671_1_34 :
    OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params → Real :=
  fun (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params) ↦ ec24571_2671_1_9 (OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params.m p)

@[reducible] noncomputable def ec24571_2671_1_36 :
    OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params → Real :=
  fun (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params) ↦ ec24571_2671_1_9 (OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params.q p)

@[reducible] noncomputable def ec24571_2671_1_58 :
    OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params → Real :=
  fun (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.true (ec24571_2671_1_36 p)

@[reducible] noncomputable def ec24571_2671_1_60 :
    OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params → Real :=
  fun (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.true (ec24571_2671_1_28 p)

@[reducible] noncomputable def ec24571_2671_1_63 :
    OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params → Real :=
  fun (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.true (ec24571_2671_1_34 p)

@[reducible] noncomputable def ec24571_2671_1_78 :
    OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params → Real → Real :=
  fun (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.add (ec24571_2671_1_63 p)

@[reducible] noncomputable def ec24571_2671_1_79 :
    OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params → Real → Real :=
  fun (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.add (ec24571_2671_1_58 p)

@[reducible] noncomputable def ec24571_2671_1_102 :
    OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 4004) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 4004) (nat_lit 1)) :=
  fun (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params) ↦ @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 4004) (nat_lit 1) (ec24571_2671_1_36 p) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.nil (nat_lit 4004))

@[reducible] noncomputable def ec24571_2671_1_103 :
    OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 20) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 20) (nat_lit 1)) :=
  fun (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params) ↦ @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 20) (nat_lit 1) (ec24571_2671_1_34 p) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.nil (nat_lit 20))

@[reducible] noncomputable def ec24571_2671_1_110 :
    OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 4000004) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 4000004) (nat_lit 1)) :=
  @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 4000004) (nat_lit 1) ec24571_2671_1_45 (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.nil (nat_lit 4000004))

@[reducible] noncomputable def ec24571_2671_1_112 :
    OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params → Real → Real :=
  fun (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params) ↦ ec24571_2671_1_64 (ec24571_2671_1_28 p)

@[reducible] noncomputable def ec24571_2671_1_118 :
    OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params → Real :=
  fun (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params) ↦ ec24571_2671_1_64 (ec24571_2671_1_34 p) (OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params.M p)

@[reducible] noncomputable def ec24571_2671_1_119 :
    OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params → Nat :=
  fun (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params) ↦ ec24571_2671_1_71 ec24571_2671_1_39 (OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params.m p)

@[reducible] noncomputable def ec24571_2671_1_122 :
    OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params → Real :=
  fun (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.true (ec24571_2671_1_118 p)

@[reducible] noncomputable def ec24571_2671_1_124 :
    OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params → Real :=
  fun (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params) ↦ ec24571_2671_1_9 (ec24571_2671_1_119 p)

@[reducible] noncomputable def ec24571_2671_1_127 :
    OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params → Real :=
  fun (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params) ↦ ec24571_2671_1_112 p ec24571_2671_1_45

@[reducible] noncomputable def ec24571_2671_1_129 :
    OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params → Nat :=
  fun (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params) ↦ @HPow.hPow Nat Nat Nat (@instHPow Nat Nat (@NPow.toPow Nat (@Monoid.toNPow Nat Nat.instMonoid))) (OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params.B p) ec24571_2671_1_35

@[reducible] noncomputable def ec24571_2671_1_137 :
    OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params → Real :=
  fun (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params) ↦ ec24571_2671_1_114 (OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params.M p) ec24571_2671_1_39

@[reducible] noncomputable def ec24571_2671_1_138 :
    OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params → Real :=
  fun (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params) ↦ ec24571_2671_1_64 ec24571_2671_1_77 (ec24571_2671_1_34 p)

@[reducible] noncomputable def ec24571_2671_1_139 :
    OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params → Real :=
  fun (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params) ↦ ec24571_2671_1_64 ec24571_2671_1_83 (ec24571_2671_1_36 p)

@[reducible] noncomputable def ec24571_2671_1_140 :
    OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params → Real :=
  fun (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.true (ec24571_2671_1_137 p)

@[reducible] noncomputable def ec24571_2671_1_143 :
    OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params → Real :=
  fun (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.true (ec24571_2671_1_138 p)

@[reducible] noncomputable def ec24571_2671_1_144 :
    OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params → Real :=
  fun (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.true (ec24571_2671_1_139 p)

@[reducible] noncomputable def ec24571_2671_1_145 :
    OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params → Real :=
  fun (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params) ↦ ec24571_2671_1_114 (ec24571_2671_1_28 p) ec24571_2671_1_35

@[reducible] noncomputable def ec24571_2671_1_146 :
    OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params → Real :=
  fun (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params) ↦ ec24571_2671_1_9 (ec24571_2671_1_129 p)

@[reducible] noncomputable def ec24571_2671_1_149 :
    OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params → Nat :=
  fun (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params) ↦ ec24571_2671_1_71 (ec24571_2671_1_119 p) (OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params.B p)

@[reducible] noncomputable def ec24571_2671_1_150 :
    OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params → Real :=
  fun (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.true (ec24571_2671_1_146 p)

@[reducible] noncomputable def ec24571_2671_1_151 :
    OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params → Real :=
  fun (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.true (ec24571_2671_1_145 p)

@[reducible] noncomputable def ec24571_2671_1_152 :
    OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 4000004) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 4000004) ec24571_2671_1_2) :=
  @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 4000004) ec24571_2671_1_2 ec24571_2671_1_81 ec24571_2671_1_110

@[reducible] noncomputable def ec24571_2671_1_153 :
    OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params → Real → Real :=
  fun (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params) ↦ ec24571_2671_1_64 (ec24571_2671_1_124 p)

@[reducible] noncomputable def ec24571_2671_1_155 :
    OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 44) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 44) (nat_lit 1)) :=
  fun (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params) ↦ @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 44) (nat_lit 1) (ec24571_2671_1_139 p) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.nil (nat_lit 44))

@[reducible] noncomputable def ec24571_2671_1_158 :
    OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params → Real :=
  fun (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params) ↦ ec24571_2671_1_9 (ec24571_2671_1_149 p)

end Frame

end OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Geometry
end
end

section
-- module Solutions.OAIQ846ER.ExtendedRiemannHypothesis_Clock_Geometry_Peel
attribute [-instance] _root_.OAI.NumberTheory.ExtendedRiemannHypothesis.Cell.instSetLikePlane _root_.OAI.NumberTheory.ExtendedRiemannHypothesis.Pair.instCoeFunForallPlaneReal _root_.OAI.NumberTheory.ExtendedRiemannHypothesis.Profile.instFunLikePlaneReal _root_.OAI.NumberTheory.ExtendedRiemannHypothesis.instFunLikePLPlaneReal _root_.OAI.NumberTheory.Transcendence.Arith.instSMulCommClassAlgEquivRingOfIntegers_solutions _root_.OAI.NumberTheory.Transcendence.numberField_map _root_.OAI.NumberTheory.Transcendence.zhatFact
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

/-!
# Peel profile and fast-step inequality

The profile `h = 10 max(ell, 0)` guarantees end reads and is held on the letter
body. In Peel, if the source and destination times are separated, we need a bound
on `h` at the destination by a multiple of the length of the momentum move.
This follows directly from linear separation in clock coordinates — even for
the tail bins which are timestamped at the endpoints of our time interval.
-/

noncomputable section

open OAI.NumberTheory.Transcendence.Tensor (Plane)

namespace OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Geometry

variable {p : Params} {c : Frame p} (g : Grid c)

/-- Peel propagation profile. -/
def Frame.h (c : Frame p) (P : Plane) : ℝ := max (10 * c.ell P) 0

end OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Geometry
end
end

section
-- module Solutions.OAIQ846ER.ExtendedRiemannHypothesis_Clock_Geometry_Rigid
attribute [-instance] _root_.OAI.NumberTheory.ExtendedRiemannHypothesis.Cell.instSetLikePlane _root_.OAI.NumberTheory.ExtendedRiemannHypothesis.Pair.instCoeFunForallPlaneReal _root_.OAI.NumberTheory.ExtendedRiemannHypothesis.Profile.instFunLikePlaneReal _root_.OAI.NumberTheory.ExtendedRiemannHypothesis.instFunLikePLPlaneReal _root_.OAI.NumberTheory.Transcendence.Arith.instSMulCommClassAlgEquivRingOfIntegers_solutions _root_.OAI.NumberTheory.Transcendence.numberField_map _root_.OAI.NumberTheory.Transcendence.zhatFact
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

/-!
# Transfer of finite geometry to compactified momenta

The rigid approximation filter `P.rigid` on the plane remembers about a momentum `P` not
just each finite tuple of linear coordinates approximately, but all its comparisons with
real numbers (including equalities). In `RigidBase`, finite-dimensionality implies this
filter is nontrivial. Moreover when `P + Q = R` in the closed-relation sense, they admit
joint rigid realizations as well (`SumsTo.realize`).
-/

noncomputable section

open OAI.NumberTheory.Transcendence.Tensor (Plane)
open scoped RealInnerProductSpace
open Filter Topology

namespace OAI.NumberTheory.ExtendedRiemannHypothesis.Momentum

open RigidApprox

/-- Rigid approximation of a momentum `P` by points in the plane. -/
def rigid (P : Momentum) : Filter Plane :=
  approx (fun u x ↦ (of x).coord u) P.coord

end OAI.NumberTheory.ExtendedRiemannHypothesis.Momentum
end
end

section
-- module Solutions.OAIQ846ER.ExtendedRiemannHypothesis_Clock_Tag_Speed
attribute [-instance] _root_.OAI.NumberTheory.Transcendence.Arith.instSMulCommClassAlgEquivRingOfIntegers_solutions _root_.OAI.NumberTheory.Transcendence.numberField_map _root_.OAI.NumberTheory.Transcendence.zhatFact
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

/-!
# Speed estimates needed in the tag verification

Geometric input, abstracted away from details of the angular partition. The displacement
bounds are the local version of the estimates on contributing paths in ERH manuscript
§"Speed and multiplicity". `forward n` bounds the momenta after up to `n` letter steps
starting at an anchor; `target n` bounds those that could still reach the desired endpoint
after up to `2k - n` further steps.
-/

section

namespace OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Tag

/-- Regions associated to the fan of one job. -/
structure Scene (C : Type) where
  time : C → ℝ
  ends : Finset C
  /-- Closed cell used as spectral bound on linear cuts. -/
  cone : C → Set Momentum
  /-- Spectral bound on outputs of integral splits, from their walls. -/
  safe : C → Set Momentum
  /-- Spectral bound on the anchor. -/
  anchor : Set Momentum
  /-- Spectral bound on letters. -/
  letter : Set Momentum
  /-- Endpoints: where the seed packet may contribute. -/
  endpoint : Set Momentum
  /-- Remaining momenta in the horizontal strip. -/
  rest : Set Momentum

end OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Tag
end
end


