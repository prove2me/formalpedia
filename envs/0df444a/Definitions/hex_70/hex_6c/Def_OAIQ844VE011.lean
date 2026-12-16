-- Prove2me | Definitions.hex_70.hex_6c.Def_OAIQ844VE011
-- name    : OAIQ844VE011
-- status  : Definition
-- author  : @dbenbenn
-- created : 2026-12-16T16:44:48.232992+00:00
-- url     : https://prove2.me/theorems/706c1c61-6820-5242-ba05-e409a996bb02
-- title:
--   Definitions bundle OAIQ844VE011 of the split of OpenAI, Vojta's conjecture and strong Bombieri-Lang
-- statement:
--   A definitions bundle of the split of OpenAI's proof of `OAI.NumberTheory.EffectiveVojta.Solvers.solve_correct`, `OAI.NumberTheory.EffectiveVojta.Solvers.prescribed_correct` and `OAI.NumberTheory.EffectiveVojta.Solvers.coverage`, carved from OpenAI's openai/math development (OpenAI, *Vojta's conjecture and strong Bombieri-Lang*, OpenAI Math Release, December 11, 2026, result family 383, [github.com/openai/math](https://github.com/openai/math) at commit 0a7d702, Apache License 2.0) and ported to Lean 4.33.1 and Mathlib 0df444a. The declarations and their proofs are OpenAI's.
--
--   **Contents.** It holds 367 declarations of OpenAI's Lean: 339 definitions and 28 theorems. The definitions and types are `OAI.NumberTheory.EffectiveVojta.Jacobian.Gluing.Augmented.ec48127_4810_1_121`, `OAI.NumberTheory.EffectiveVojta.Jacobian.Gluing.Augmented.ec48127_4810_1_18`, `OAI.NumberTheory.EffectiveVojta.Jacobian.Gluing.Augmented.ec48127_4810_1_20`, `OAI.NumberTheory.EffectiveVojta.Jacobian.Gluing.Augmented.ec48127_4810_1_31`, `OAI.NumberTheory.EffectiveVojta.Jacobian.Gluing.Augmented.ec48127_4810_1_60`, `OAI.NumberTheory.EffectiveVojta.Jacobian.Gluing.Augmented.ec48127_4810_1_7`, `OAI.NumberTheory.EffectiveVojta.Jacobian.Gluing.Augmented.ec48127_4810_1_8`, `OAI.NumberTheory.EffectiveVojta.Jacobian.Gluing.Augmented.ec48127_8529_1_1`, `OAI.NumberTheory.EffectiveVojta.Jacobian.Gluing.Augmented.ec48127_8529_1_10`, `OAI.NumberTheory.EffectiveVojta.Jacobian.Gluing.Augmented.ec48127_8529_1_108`, `OAI.NumberTheory.EffectiveVojta.Jacobian.Gluing.Augmented.ec48127_8529_1_11`, `OAI.NumberTheory.EffectiveVojta.Jacobian.Gluing.Augmented.ec48127_8529_1_14`, `OAI.NumberTheory.EffectiveVojta.Jacobian.Gluing.Augmented.ec48127_8529_1_15`, `OAI.NumberTheory.EffectiveVojta.Jacobian.Gluing.Augmented.ec48127_8529_1_17`, `OAI.NumberTheory.EffectiveVojta.Jacobian.Gluing.Augmented.ec48127_8529_1_171`, `OAI.NumberTheory.EffectiveVojta.Jacobian.Gluing.Augmented.ec48127_8529_1_19`, `OAI.NumberTheory.EffectiveVojta.Jacobian.Gluing.Augmented.ec48127_8529_1_196`, `OAI.NumberTheory.EffectiveVojta.Jacobian.Gluing.Augmented.ec48127_8529_1_20`, `OAI.NumberTheory.EffectiveVojta.Jacobian.Gluing.Augmented.ec48127_8529_1_227`, `OAI.NumberTheory.EffectiveVojta.Jacobian.Gluing.Augmented.ec48127_8529_1_24`, `OAI.NumberTheory.EffectiveVojta.Jacobian.Gluing.Augmented.ec48127_8529_1_28`, `OAI.NumberTheory.EffectiveVojta.Jacobian.Gluing.Augmented.ec48127_8529_1_31`, `OAI.NumberTheory.EffectiveVojta.Jacobian.Gluing.Augmented.ec48127_8529_1_32`, `OAI.NumberTheory.EffectiveVojta.Jacobian.Gluing.Augmented.ec48127_8529_1_34`, `OAI.NumberTheory.EffectiveVojta.Jacobian.Gluing.Augmented.ec48127_8529_1_4`, `OAI.NumberTheory.EffectiveVojta.Jacobian.Gluing.Augmented.ec48127_8529_1_40`, `OAI.NumberTheory.EffectiveVojta.Jacobian.Gluing.Augmented.ec48127_8529_1_5`, `OAI.NumberTheory.EffectiveVojta.Jacobian.Gluing.Augmented.ec48127_8529_1_69`, `OAI.NumberTheory.EffectiveVojta.Jacobian.Gluing.Augmented.ec48127_8529_1_96`, `OAI.NumberTheory.EffectiveVojta.Jacobian.Gluing.Augmented.ec48127_9062_1_1`, `OAI.NumberTheory.EffectiveVojta.Jacobian.Gluing.Augmented.ec48127_9062_1_1000`, `OAI.NumberTheory.EffectiveVojta.Jacobian.Gluing.Augmented.ec48127_9062_1_1001`, `OAI.NumberTheory.EffectiveVojta.Jacobian.Gluing.Augmented.ec48127_9062_1_111`, `OAI.NumberTheory.EffectiveVojta.Jacobian.Gluing.Augmented.ec48127_9062_1_1138`, `OAI.NumberTheory.EffectiveVojta.Jacobian.Gluing.Augmented.ec48127_9062_1_1148`, `OAI.NumberTheory.EffectiveVojta.Jacobian.Gluing.Augmented.ec48127_9062_1_1168`, `OAI.NumberTheory.EffectiveVojta.Jacobian.Gluing.Augmented.ec48127_9062_1_117`, `OAI.NumberTheory.EffectiveVojta.Jacobian.Gluing.Augmented.ec48127_9062_1_1170`, `OAI.NumberTheory.EffectiveVojta.Jacobian.Gluing.Augmented.ec48127_9062_1_1174`, `OAI.NumberTheory.EffectiveVojta.Jacobian.Gluing.Augmented.ec48127_9062_1_1178` and 299 more.
--
--   **Sources.** They come from these modules of lean/OAI/NumberTheory, in whole or in part: [`EffectiveVojta_Jacobian_GluingCorrection`](https://github.com/openai/math/blob/0a7d702ba75db81ba09de7600adeefcd637588c1/lean/OAI/NumberTheory/EffectiveVojta/Jacobian/GluingCorrection.lean), [`EffectiveVojta_Jacobian_RowTransference`](https://github.com/openai/math/blob/0a7d702ba75db81ba09de7600adeefcd637588c1/lean/OAI/NumberTheory/EffectiveVojta/Jacobian/RowTransference.lean), [`EffectiveVojta_Jacobian_ShortRows`](https://github.com/openai/math/blob/0a7d702ba75db81ba09de7600adeefcd637588c1/lean/OAI/NumberTheory/EffectiveVojta/Jacobian/ShortRows.lean), [`EffectiveVojta_Jacobian_SingleTargetGluing`](https://github.com/openai/math/blob/0a7d702ba75db81ba09de7600adeefcd637588c1/lean/OAI/NumberTheory/EffectiveVojta/Jacobian/SingleTargetGluing.lean), [`EffectiveVojta_Jacobian_TargetDigits`](https://github.com/openai/math/blob/0a7d702ba75db81ba09de7600adeefcd637588c1/lean/OAI/NumberTheory/EffectiveVojta/Jacobian/TargetDigits.lean), [`EffectiveVojta_Jacobian_TargetSplitting`](https://github.com/openai/math/blob/0a7d702ba75db81ba09de7600adeefcd637588c1/lean/OAI/NumberTheory/EffectiveVojta/Jacobian/TargetSplitting.lean), [`Transcendence_Arith_Scl_Pack`](https://github.com/openai/math/blob/0a7d702ba75db81ba09de7600adeefcd637588c1/lean/OAI/NumberTheory/Transcendence/Arith/Scl/Pack.lean), [`Transcendence_Shared_PolyAction_Basic`](https://github.com/openai/math/blob/0a7d702ba75db81ba09de7600adeefcd637588c1/lean/OAI/NumberTheory/Transcendence/Shared/PolyAction/Basic.lean).
--
--   **Imports.** It imports no bundle or statement, only Mathlib.
--
--   **Imported by** (directly, in this split): the bundles `OAIQ844VE029`, `OAIQ844VE031`, `OAIQ844VE033`, `OAIQ844VE034`, `OAIQ844VE035`, `OAIQ844VE036`, `OAIQ844VE037` and `OAIQ844VE038`.
-- source:
--   OpenAI, Vojta's conjecture and strong Bombieri-Lang, OpenAI Math Release, December 11, 2026, https://github.com/openai/math (result family 383; paper: https://github.com/openai/math/blob/0a7d702ba75db81ba09de7600adeefcd637588c1/preprints/Vojtas-conjecture-and-strong-Bombieri-Lang-December-11-2026/paper.pdf; Apache License 2.0); definitions carved from lean/OAI/NumberTheory at commit 0a7d702

import Lean
import Mathlib.Algebra.CharP.Defs
import Mathlib.Algebra.Group.ForwardDiff
import Mathlib.Algebra.Module.ZLattice.Basic
import Mathlib.Algebra.MvPolynomial.Basic
import Mathlib.Algebra.MvPolynomial.CommRing
import Mathlib.Algebra.MvPolynomial.Degrees
import Mathlib.Algebra.MvPolynomial.Division
import Mathlib.Algebra.MvPolynomial.Equiv
import Mathlib.Algebra.MvPolynomial.Eval
import Mathlib.Algebra.MvPolynomial.Monad
import Mathlib.Algebra.MvPolynomial.PDeriv
import Mathlib.Algebra.Order.Archimedean.Real.Basic
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Algebra.Order.BigOperators.Ring.Finset
import Mathlib.Algebra.Polynomial.Roots
import Mathlib.Algebra.Ring.TransferInstance
import Mathlib.Analysis.CStarAlgebra.ContinuousFunctionalCalculus.Order
import Mathlib.Analysis.CStarAlgebra.ContinuousFunctionalCalculus.Range
import Mathlib.Analysis.CStarAlgebra.GelfandNaimarkSegal
import Mathlib.Analysis.CStarAlgebra.Hom
import Mathlib.Analysis.Complex.Circle
import Mathlib.Analysis.Complex.Exponential
import Mathlib.Analysis.Complex.ExponentialBounds
import Mathlib.Analysis.Distribution.SchwartzSpace.Basic
import Mathlib.Analysis.InnerProductSpace.Dual
import Mathlib.Analysis.InnerProductSpace.PiL2
import Mathlib.Analysis.InnerProductSpace.Positive
import Mathlib.Analysis.InnerProductSpace.StarOrder
import Mathlib.Analysis.Matrix.Order
import Mathlib.Analysis.Normed.Algebra.Spectrum
import Mathlib.Analysis.Normed.Unbundled.RingSeminorm
import Mathlib.Analysis.RCLike.Extend
import Mathlib.Analysis.SpecialFunctions.Log.Base
import Mathlib.Analysis.SpecialFunctions.Log.Basic
import Mathlib.Analysis.VonNeumannAlgebra.Basic
import Mathlib.Combinatorics.SimpleGraph.Paths
import Mathlib.Combinatorics.Young.YoungDiagram
import Mathlib.Data.Finsupp.Multiset
import Mathlib.Data.Finsupp.Option
import Mathlib.Data.Finsupp.Weight
import Mathlib.Data.List.Nodup
import Mathlib.Data.Matrix.Mul
import Mathlib.Data.Nat.Choose.Dvd
import Mathlib.Data.Nat.Squarefree
import Mathlib.Data.Real.Basic
import Mathlib.Data.Sym.Card
import Mathlib.Data.ZMod.Basic
import Mathlib.FieldTheory.Perfect
import Mathlib.Geometry.Manifold.IsManifold.Basic
import Mathlib.GroupTheory.FreeGroup.Basic
import Mathlib.LinearAlgebra.Matrix.Adjugate
import Mathlib.LinearAlgebra.Matrix.Determinant.Basic
import Mathlib.LinearAlgebra.Matrix.GeneralLinearGroup.Defs
import Mathlib.LinearAlgebra.Matrix.Gershgorin
import Mathlib.LinearAlgebra.Matrix.Nondegenerate
import Mathlib.LinearAlgebra.Matrix.ToLinearEquiv
import Mathlib.LinearAlgebra.Matrix.Trace
import Mathlib.LinearAlgebra.TensorProduct.Basic
import Mathlib.MeasureTheory.Constructions.BorelSpace.Complex
import Mathlib.MeasureTheory.Function.AbsolutelyContinuous
import Mathlib.MeasureTheory.Function.ConvergenceInDistribution
import Mathlib.MeasureTheory.Function.JacobianOneDim
import Mathlib.MeasureTheory.Function.UniformIntegrable
import Mathlib.MeasureTheory.Group.GeometryOfNumbers
import Mathlib.MeasureTheory.MeasurableSpace.Constructions
import Mathlib.MeasureTheory.MeasurableSpace.Embedding
import Mathlib.MeasureTheory.Measure.CharacteristicFunction.Basic
import Mathlib.MeasureTheory.Measure.FiniteMeasure
import Mathlib.MeasureTheory.Measure.LevyConvergence
import Mathlib.MeasureTheory.Measure.ProbabilityMeasure
import Mathlib.MeasureTheory.Measure.Typeclasses.Probability
import Mathlib.NumberTheory.Zsqrtd.GaussianInt
import Mathlib.Order.Filter.AtTopBot.Basic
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
import Mathlib.RingTheory.Derivation.Basic
import Mathlib.RingTheory.MvPolynomial.Basic
import Mathlib.RingTheory.MvPolynomial.Expand
import Mathlib.RingTheory.Nilpotent.Basic
import Mathlib.RingTheory.WittVector.Identities
import Mathlib.RingTheory.WittVector.Teichmuller
import Mathlib.RingTheory.WittVector.Truncated
import Mathlib.Tactic.DeriveFintype
import Mathlib.Topology.Algebra.LinearMapCompletion

section
-- module Solutions.OAIQ844VE.Transcendence_Arith_Scl_Pack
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
noncomputable section
section
namespace RealTerm

abbrev eq (a b : ℝ) := a = b

end RealTerm
end
end

end OAI.NumberTheory.Transcendence.Arith.Scl
end

section
-- module Solutions.OAIQ844VE.EffectiveVojta_Jacobian_TargetDigits
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

/-!
# Signed digits for the target

The digit base `θ` is itself a coordinate. We record degree bounds both
including and excluding this coordinate. Adjusting the units digit gives
exact equality on lifts.

The signed representation adapts `OAI.NumberTheory.ABC.Rational.ProbesDigits`
and uses the decoding and degree estimates of the bounded-degree Jacobian argument.
-/

noncomputable section
namespace OAI.NumberTheory.EffectiveVojta.Jacobian.Gluing

open MvPolynomial
open Real (exp log)

namespace Augmented

variable {B K H : ℝ}

/-! ## Bounds -/

theorem ec48127_4810_1_2 :
    ∀ {a b c : Real}, @LE.le.{0} Real (@Preorder.toLE.{0} Real Real.instPreorder) a b → @LE.le.{0} Real (@Preorder.toLE.{0} Real Real.instPreorder) b c → @LE.le.{0} Real (@Preorder.toLE.{0} Real Real.instPreorder) a c :=
  @LE.le.trans.{0} Real Real.instPreorder

@[reducible] noncomputable def ec48127_4810_1_7 :
    Nat → Nat :=
  Nat.mul (Nat.succ (nat_lit 53687091199))

@[reducible] noncomputable def ec48127_4810_1_8 :
    Nat → Nat :=
  Nat.mul (Nat.succ (nat_lit 65535))

theorem ec48127_4810_1_17 :
    ∀ {a₁ a₂ : Real} (f : Real → Prop), @Eq.{1} Real a₁ a₂ → @Eq.{1} Prop (f a₁) (f a₂) :=
  @congrArg.{1, 1} Real Prop

@[reducible] noncomputable def ec48127_4810_1_18 :
    Nat → Nat :=
  Nat.mul (Nat.succ (nat_lit 819199))

@[reducible] noncomputable def ec48127_4810_1_20 :
    Nat → Nat :=
  Nat.mul (Nat.succ (nat_lit 9))

@[reducible] noncomputable def ec48127_4810_1_31 :
    MulOneClass.{0} Real :=
  @MulZeroOneClass.toMulOneClass.{0} Real (@instMulZeroOneClassOfSemiring.{0} Real Real.semiring)

theorem ec48127_4810_1_42 :
    @PosMulMono.{0} Real (@Distrib.toMul.{0} Real (@instDistribOfSemiring.{0} Real Real.semiring)) (@MulZeroClass.toZero.{0} Real (@instMulZeroClassOfSemiring.{0} Real Real.semiring)) (@PartialOrder.toPreorder.{0} Real Real.partialOrder) :=
  @IsOrderedRing.toPosMulMono.{0} Real Real.semiring Real.partialOrder Real.instIsOrderedRing

@[reducible] noncomputable def ec48127_4810_1_60 :
    MulOne.{0} Real :=
  @MulOneClass.toMulOne.{0} Real ec48127_4810_1_31

@[reducible] noncomputable def ec48127_4810_1_121 :
    Real → Real :=
  fun (K : Real) ↦ Real.exp (@Nat.iterate.{1} Real Real.exp (@OfNat.ofNat.{0} Nat (nat_lit 2) (instOfNatNat (nat_lit 2))) K)

/-! ## Target -/

lemma signed {z b : ℤ} {n : ℕ} (hb : 0 ≤ b) (h : |z| < b ^ n) :
    ∃ d : Fin n → ℤ, (∑ i, d i * b ^ i.val) = z ∧ ∀ i, |d i| ≤ b := by
  lift b to ℕ using hb
  have h' : z.natAbs < b ^ n := by
    rw [← Nat.cast_lt (α := ℤ), Int.natCast_natAbs, Nat.cast_pow]
    exact h
  obtain ⟨c, hc⟩ := finFunctionFinEquiv.surjective (⟨z.natAbs, h'⟩ : Fin (b ^ n))
  refine ⟨fun i => z.sign * (c i).val, ?_, fun i => ?_⟩
  · have e : ∑ i, (c i).val * b ^ i.val = z.natAbs := by
      rw [← finFunctionFinEquiv_apply, hc]
    simp only [mul_assoc, ← Finset.mul_sum]
    refine Eq.trans ?_ (Int.sign_mul_natAbs _)
    rw [← e]
    push_cast
    rfl
  · have hi : ((c i).val : ℤ) ≤ b := by exact_mod_cast (c i).isLt.le
    rcases Int.sign_trichotomy z with h | h | h <;> simp [h, hi]

/-! ## Lift -/

lemma eval_congr {σ : Type} {x y : σ → ℤ} {q : ℤ}
    (h : ∀ i, x i ≡ y i [ZMOD q]) (f : MvPolynomial σ ℤ) :
    eval x f ≡ eval y f [ZMOD q] := by
  induction f using MvPolynomial.induction_on with
  | C => rw [eval_C, eval_C]
  | add _ _ hf hg => rw [map_add, map_add]; exact hf.add hg
  | mul_X _ i hf => rw [map_mul, map_mul, eval_X, eval_X]; exact hf.mul (h i)

@[reducible] noncomputable def ec48127_8529_1_1 :
    Nat → Nat :=
  Nat.mul (Nat.succ (nat_lit 65535))

theorem ec48127_8529_1_2 :
    ∀ {a b c : Real}, @LE.le.{0} Real (@Preorder.toLE.{0} Real Real.instPreorder) a b → @LE.le.{0} Real (@Preorder.toLE.{0} Real Real.instPreorder) b c → @LE.le.{0} Real (@Preorder.toLE.{0} Real Real.instPreorder) a c :=
  @LE.le.trans.{0} Real Real.instPreorder

@[reducible] noncomputable def ec48127_8529_1_4 :
    Nat → Nat :=
  Nat.mul (Nat.succ (nat_lit 1638299))

@[reducible] noncomputable def ec48127_8529_1_5 :
    Nat → Nat :=
  Nat.mul (Nat.succ (nat_lit 99))

@[reducible] noncomputable def ec48127_8529_1_10 :
    Nat → Nat :=
  Nat.mul (Nat.succ (nat_lit 9))

@[reducible] noncomputable def ec48127_8529_1_11 :
    Nat → Nat :=
  Nat.mul (Nat.succ (nat_lit 819199))

@[reducible] noncomputable def ec48127_8529_1_14 :
    Nat → Nat :=
  Nat.mul (Nat.succ (nat_lit 53687091199))

@[reducible] noncomputable def ec48127_8529_1_15 :
    Nat → Nat :=
  Nat.mul (Nat.succ (nat_lit 536870911))

@[reducible] noncomputable def ec48127_8529_1_17 :
    Nat → Real :=
  @Nat.cast.{0} Real Real.instNatCast

@[reducible] noncomputable def ec48127_8529_1_19 :
    Nat → Nat :=
  Nat.mul (Nat.succ (nat_lit 255))

@[reducible] noncomputable def ec48127_8529_1_20 :
    Preorder.{0} Real :=
  @PartialOrder.toPreorder.{0} Real Real.partialOrder

@[reducible] noncomputable def ec48127_8529_1_24 :
    SeminormedCommRing.{0} Int :=
  @NormedCommRing.toSeminormedCommRing.{0} Int Int.instNormedCommRing

@[reducible] noncomputable def ec48127_8529_1_28 :
    Nat → Nat :=
  Nat.mul (Nat.succ (nat_lit 12799))

@[reducible] noncomputable def ec48127_8529_1_31 :
    Semiring.{0} Real :=
  @Ring.toSemiring.{0} Real Real.instRing

@[reducible] noncomputable def ec48127_8529_1_32 :
    Nat → Nat :=
  Nat.mul (Nat.succ (nat_lit 24))

@[reducible] noncomputable def ec48127_8529_1_34 :
    Nat → Nat :=
  Nat.mul (Nat.succ (nat_lit 1638399))

@[reducible] noncomputable def ec48127_8529_1_40 :
    AddGroupWithOne.{0} Real :=
  @Ring.toAddGroupWithOne.{0} Real Real.instRing

@[reducible] noncomputable def ec48127_8529_1_69 :
    AddMonoidWithOne.{0} Real :=
  @AddGroupWithOne.toAddMonoidWithOne.{0} Real ec48127_8529_1_40

@[reducible] noncomputable def ec48127_8529_1_96 :
    Real :=
  @OfNat.ofNat.{0} Real (nat_lit 0) (@Zero.toOfNat0.{0} Real Real.instZero)

@[reducible] noncomputable def ec48127_8529_1_108 :
    CommSemiring.{0} Int :=
  @CommRing.toCommSemiring.{0} Int (@SeminormedCommRing.toCommRing.{0} Int ec48127_8529_1_24)

@[reducible] noncomputable def ec48127_8529_1_171 :
    Semiring.{0} Int :=
  @CommSemiring.toSemiring.{0} Int ec48127_8529_1_108

@[reducible] noncomputable def ec48127_8529_1_196 :
    PartialOrder.{0} Real :=
  @SemilatticeInf.toPartialOrder.{0} Real (@Lattice.toSemilatticeInf.{0} Real (@DistribLattice.toLattice.{0} Real (@instDistribLatticeOfLinearOrder.{0} Real Real.linearOrder)))

@[reducible] noncomputable def ec48127_8529_1_227 :
    NonAssocSemiring.{0} Int :=
  @Semiring.toNonAssocSemiring.{0} Int ec48127_8529_1_171

theorem ec48127_8529_1_264 :
    ∀ {b : Real}, @LT.lt.{0} Real (@Preorder.toLT.{0} Real ec48127_8529_1_20) ec48127_8529_1_96 b → @LE.le.{0} Real (@Preorder.toLE.{0} Real ec48127_8529_1_20) ec48127_8529_1_96 b :=
  @le_of_lt.{0} Real ec48127_8529_1_20 ec48127_8529_1_96

@[reducible] noncomputable def ec48127_9062_1_1 :
    Nat → Nat :=
  Nat.mul (Nat.succ (nat_lit 819199))

theorem ec48127_9062_1_2 :
    ∀ {a b c : Real}, @LE.le.{0} Real (@Preorder.toLE.{0} Real Real.instPreorder) a b → @LE.le.{0} Real (@Preorder.toLE.{0} Real Real.instPreorder) b c → @LE.le.{0} Real (@Preorder.toLE.{0} Real Real.instPreorder) a c :=
  @LE.le.trans.{0} Real Real.instPreorder

@[reducible] noncomputable def ec48127_9062_1_9 :
    Nat → Nat :=
  Nat.mul (Nat.succ (nat_lit 99))

@[reducible] noncomputable def ec48127_9062_1_13 :
    Nat → Nat :=
  Nat.mul (Nat.succ (nat_lit 12799))

@[reducible] noncomputable def ec48127_9062_1_14 :
    Real → Real :=
  fun (K : Real) ↦ Real.exp (Real.exp K)

@[reducible] noncomputable def ec48127_9062_1_17 :
    Nat → Nat :=
  Nat.mul (Nat.succ (nat_lit 417791999))

@[reducible] noncomputable def ec48127_9062_1_18 :
    Nat → Nat :=
  Nat.mul (Nat.succ (nat_lit 9))

@[reducible] noncomputable def ec48127_9062_1_20 :
    Nat → Nat :=
  Nat.mul (Nat.succ (nat_lit 1638399))

@[reducible] noncomputable def ec48127_9062_1_23 :
    Nat → Nat :=
  Nat.mul (Nat.succ (nat_lit 255))

@[reducible] noncomputable def ec48127_9062_1_24 :
    Nat → Nat :=
  Nat.mul (Nat.succ (nat_lit 24))

theorem ec48127_9062_1_27 :
    ∀ {a₁ a₂ : Int} (f : Int → Prop), @Eq.{1} Int a₁ a₂ → @Eq.{1} Prop (f a₁) (f a₂) :=
  @congrArg.{1, 1} Int Prop

@[reducible] noncomputable def ec48127_9062_1_28 :
    Nat → Nat :=
  Nat.mul (Nat.succ (nat_lit 819174))

@[reducible] noncomputable def ec48127_9062_1_30 :
    Nat → Nat :=
  Nat.mul (Nat.succ (nat_lit 6399))

@[reducible] noncomputable def ec48127_9062_1_31 :
    Preorder.{0} Real :=
  @PartialOrder.toPreorder.{0} Real Real.partialOrder

@[reducible] noncomputable def ec48127_9062_1_33 :
    OfNat.{0} Int (nat_lit 0) → Int :=
  @OfNat.ofNat.{0} Int (nat_lit 0)

@[reducible] noncomputable def ec48127_9062_1_38 :
    HSub.{0, 0, 0} Int Int Int → Int → Int → Int :=
  @HSub.hSub.{0, 0, 0} Int Int Int

@[reducible] noncomputable def ec48127_9062_1_45 :
    Int :=
  ec48127_9062_1_33 (@instOfNat (nat_lit 0))

theorem ec48127_9062_1_46 :
    @AddLeftMono.{0} Real (@AddZero.toAdd.{0} Real (@AddZeroClass.toAddZero.{0} Real (@AddMonoid.toAddZeroClass.{0} Real (@AddCommMonoid.toAddMonoid.{0} Real Real.instAddCommMonoid)))) (@Preorder.toLE.{0} Real Real.instPreorder) :=
  @IsOrderedAddMonoid.toAddLeftMono.{0} Real Real.instAddCommMonoid Real.instPreorder Real.instIsOrderedAddMonoid

@[reducible] noncomputable def ec48127_9062_1_51 :
    Nat :=
  @OfNat.ofNat.{0} Nat (nat_lit 0) (instOfNatNat (nat_lit 0))

theorem ec48127_9062_1_54 :
    @AddRightMono.{0} Real (@AddZero.toAdd.{0} Real (@AddZeroClass.toAddZero.{0} Real (@AddMonoid.toAddZeroClass.{0} Real (@AddCommMonoid.toAddMonoid.{0} Real Real.instAddCommMonoid)))) (@Preorder.toLE.{0} Real Real.instPreorder) :=
  @IsOrderedAddMonoid.toAddRightMono.{0} Real Real.instAddCommMonoid Real.instPreorder Real.instIsOrderedAddMonoid

@[reducible] noncomputable def ec48127_9062_1_55 :
    Nat :=
  @OfNat.ofNat.{0} Nat (nat_lit 10) (instOfNatNat (nat_lit 10))

@[reducible] noncomputable def ec48127_9062_1_68 :
    Nat :=
  @OfNat.ofNat.{0} Nat (nat_lit 2) (instOfNatNat (nat_lit 2))

@[reducible] noncomputable def ec48127_9062_1_78 :
    Real :=
  @OfNat.ofNat.{0} Real (nat_lit 1) (@One.toOfNat1.{0} Real Real.instOne)

@[reducible] noncomputable def ec48127_9062_1_86 :
    Real :=
  @OfNat.ofNat.{0} Real (nat_lit 0) (@Zero.toOfNat0.{0} Real Real.instZero)

@[reducible] noncomputable def ec48127_9062_1_97 :
    Real → Real → Real :=
  @HAdd.hAdd.{0, 0, 0} Real Real Real (@instHAdd.{0} Real Real.instAdd)

@[reducible] noncomputable def ec48127_9062_1_98 :
    Real → Real → Real :=
  @HMul.hMul.{0, 0, 0} Real Real Real (@instHMul.{0} Real Real.instMul)

@[reducible] noncomputable def ec48127_9062_1_111 :
    Int → Int → Int :=
  ec48127_9062_1_38 (@instHSub.{0} Int Int.instSub)

@[reducible] noncomputable def ec48127_9062_1_117 :
    Real → Real → Real :=
  fun (J : Real) ↦ ec48127_9062_1_98 J

@[reducible] noncomputable def ec48127_9062_1_154 :
    Real → Real → Real :=
  fun (K : Real) ↦ ec48127_9062_1_98 (Real.exp K)

@[reducible] noncomputable def ec48127_9062_1_177 :
    Real → Real → Real :=
  fun (K J : Real) ↦ ec48127_9062_1_154 K J

@[reducible] noncomputable def ec48127_9062_1_189 :
    Real → Real → Real :=
  fun (K J : Real) ↦ ec48127_9062_1_98 (ec48127_9062_1_14 K) J

@[reducible] noncomputable def ec48127_9062_1_203 :
    Real → Real → Real :=
  fun (K J : Real) ↦ Real.exp (ec48127_9062_1_177 K J)

@[reducible] noncomputable def ec48127_9062_1_220 :
    SeminormedAddGroup.{0} Int :=
  @SeminormedAddCommGroup.toSeminormedAddGroup.{0} Int (@NonUnitalSeminormedRing.toSeminormedAddCommGroup.{0} Int (@NonUnitalSeminormedCommRing.toNonUnitalSeminormedRing.{0} Int (@SeminormedCommRing.toNonUnitalSeminormedCommRing.{0} Int (@NormedCommRing.toSeminormedCommRing.{0} Int Int.instNormedCommRing))))

@[reducible] noncomputable def ec48127_9062_1_239 :
    Real → Nat → Real :=
  @HPow.hPow.{0, 0, 0} Real Nat Real (@instHPow.{0, 0} Real Nat (@NPow.toPow.{0} Real (@Monoid.toNPow.{0} Real Real.instMonoid)))

@[reducible] noncomputable def ec48127_9062_1_241 :
    Real → Real → Real :=
  fun (K J : Real) ↦ Real.exp (ec48127_9062_1_189 K J)

@[reducible] noncomputable def ec48127_9062_1_261 :
    AddGroup.{0} Int :=
  @SeminormedAddGroup.toAddGroup.{0} Int ec48127_9062_1_220

@[reducible] noncomputable def ec48127_9062_1_282 :
    Real → Real :=
  fun (J : Real) ↦ ec48127_9062_1_117 J ec48127_9062_1_78

@[reducible] noncomputable def ec48127_9062_1_289 :
    SubNegMonoid.{0} Int :=
  @AddGroup.toSubNegMonoid.{0} Int ec48127_9062_1_261

@[reducible] noncomputable def ec48127_9062_1_291 :
    Real → Real :=
  fun (K : Real) ↦ ec48127_9062_1_154 K ec48127_9062_1_78

@[reducible] noncomputable def ec48127_9062_1_296 :
    Int → Real :=
  @Norm.norm.{0} Int (@SeminormedAddGroup.toNorm.{0} Int ec48127_9062_1_220)

@[reducible] noncomputable def ec48127_9062_1_328 :
    Real → Real :=
  fun (K : Real) ↦ ec48127_9062_1_239 K ec48127_9062_1_68

@[reducible] noncomputable def ec48127_9062_1_330 :
    Real → Real → Real :=
  fun (K J : Real) ↦ Real.exp (ec48127_9062_1_98 (@Nat.iterate.{1} Real Real.exp ec48127_9062_1_68 K) J)

@[reducible] noncomputable def ec48127_9062_1_347 :
    Real :=
  ec48127_9062_1_296 ec48127_9062_1_45

@[reducible] noncomputable def ec48127_9062_1_373 :
    Real → Real → Real :=
  fun (K J : Real) ↦ ec48127_9062_1_117 J (ec48127_9062_1_291 K)

@[reducible] noncomputable def ec48127_9062_1_396 :
    Real → Real → Real :=
  fun (K : Real) ↦ ec48127_9062_1_98 (ec48127_9062_1_328 K)

@[reducible] noncomputable def ec48127_9062_1_399 :
    Real → Real → Real :=
  fun (K J : Real) ↦ ec48127_9062_1_396 K J

@[reducible] noncomputable def ec48127_9062_1_413 :
    Real → Real → Real :=
  fun (K J : Real) ↦ Real.exp (ec48127_9062_1_399 K J)

@[reducible] noncomputable def ec48127_9062_1_449 :
    Real → Real :=
  fun (K : Real) ↦ ec48127_9062_1_396 K ec48127_9062_1_78

@[reducible] noncomputable def ec48127_9062_1_481 :
    Real → Real → Real → Real :=
  fun (K J : Real) ↦ ec48127_9062_1_97 (ec48127_9062_1_413 K J)

@[reducible] noncomputable def ec48127_9062_1_514 :
    Real → Real → Real :=
  fun (K J : Real) ↦ ec48127_9062_1_117 J (ec48127_9062_1_449 K)

@[reducible] noncomputable def ec48127_9062_1_556 :
    Real → Real → Real :=
  fun (K J : Real) ↦ ec48127_9062_1_481 K J (ec48127_9062_1_203 K J)

@[reducible] noncomputable def ec48127_9062_1_679 :
    Real → Real → Real :=
  fun (K J : Real) ↦ ec48127_9062_1_481 K J (ec48127_9062_1_556 K J)

theorem ec48127_9062_1_886 :
    ∀ (K J : Real), @LE.le.{0} Real (@Preorder.toLE.{0} Real Real.instPreorder) ec48127_9062_1_347 (ec48127_9062_1_556 K J) :=
  fun (K J : Real) ↦ @Eq.mpr.{0} (@LE.le.{0} Real (@Preorder.toLE.{0} Real Real.instPreorder) ec48127_9062_1_347 (ec48127_9062_1_556 K J)) (@LE.le.{0} Real (@Preorder.toLE.{0} Real Real.instPreorder) ec48127_9062_1_86 (ec48127_9062_1_556 K J)) ((by (try delta instOfNat); exact (@congrArg.{1, 1} Real Prop (ec48127_9062_1_296 (ec48127_9062_1_33 (@Zero.toOfNat0.{0} Int (@NegZeroClass.toZero.{0} Int (@SubNegZeroMonoid.toNegZeroClass.{0} Int (@SubtractionMonoid.toSubNegZeroMonoid.{0} Int (@AddGroup.toSubtractionMonoid.{0} Int ec48127_9062_1_261))))))) ec48127_9062_1_86 (fun (_a : Real) ↦ @LE.le.{0} Real (@Preorder.toLE.{0} Real Real.instPreorder) _a (ec48127_9062_1_556 K J)) (@norm_zero.{0} Int ec48127_9062_1_220)))) (@le_of_lt.{0} Real ec48127_9062_1_31 ec48127_9062_1_86 (ec48127_9062_1_556 K J) (@lt_add_of_lt_of_pos.{0} Real (@AddMonoid.toAddZeroClass.{0} Real Real.instAddMonoid) ec48127_9062_1_31 _ (ec48127_9062_1_203 K J) ec48127_9062_1_86 (ec48127_9062_1_413 K J) (Real.exp_pos (ec48127_9062_1_399 K J)) (Real.exp_pos (ec48127_9062_1_177 K J))))

@[reducible] noncomputable def ec48127_9062_1_969 :
    Real → Real → Real :=
  fun (K J : Real) ↦ ec48127_9062_1_556 K J

@[reducible] noncomputable def ec48127_9062_1_979 :
    Real → Real → Real :=
  fun (K J : Real) ↦ ec48127_9062_1_969 K J

@[reducible] noncomputable def ec48127_9062_1_1000 :
    Real → Real → Real :=
  fun (K J : Real) ↦ ec48127_9062_1_979 K J

@[reducible] noncomputable def ec48127_9062_1_1001 :
    Real → Real → Real :=
  fun (K J : Real) ↦ ec48127_9062_1_979 K J

@[reducible] noncomputable def ec48127_9062_1_1138 :
    Real → Real → Real :=
  fun (K J : Real) ↦ ec48127_9062_1_679 K J

@[reducible] noncomputable def ec48127_9062_1_1148 :
    Real → Real → Real :=
  fun (K J : Real) ↦ ec48127_9062_1_399 K J

@[reducible] noncomputable def ec48127_9062_1_1168 :
    Real → Real → Real :=
  fun (K J : Real) ↦ ec48127_9062_1_556 K J

@[reducible] noncomputable def ec48127_9062_1_1170 :
    Real → Real → Real :=
  fun (K J : Real) ↦ ec48127_9062_1_203 K J

@[reducible] noncomputable def ec48127_9062_1_1174 :
    Real → Real → Real :=
  fun (K J : Real) ↦ ec48127_9062_1_413 K J

@[reducible] noncomputable def ec48127_9062_1_1178 :
    Real → Real → Real :=
  fun (K J : Real) ↦ ec48127_9062_1_177 K J

@[reducible] noncomputable def ec48127_9062_1_1179 :
    Real → Real → Real :=
  fun (K J : Real) ↦ ec48127_9062_1_241 K J

end Augmented

end OAI.NumberTheory.EffectiveVojta.Jacobian.Gluing
end
end

section
-- module Solutions.OAIQ844VE.EffectiveVojta_Jacobian_TargetSplitting
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

/-!
# Degree and energy bounds for division by a base power

Divide by the `L`-th power of `basePower` in the digit base coordinate.
The degree away from the base ignores this coordinate. Together with the
energy bound, it controls the degree of the remainder because high powers
in the base slot have been removed.

We adjust the term at the threshold to make the remainder vanish at the target.
-/

noncomputable section
namespace OAI.NumberTheory.EffectiveVojta.Jacobian.Gluing

open MvPolynomial

variable {s p : ℕ} {ι : Type} {D E D' E' : ℝ}

namespace DegreeEnergyBounds

/-! ## Splitting -/

lemma support_rem {σ : Type} {f : MvPolynomial σ (ZMod p)} {v : σ} {n : ℕ}
    {m : σ →₀ ℕ} (hm : m ∈ (modMonomial f (Finsupp.single v n)).support) :
    m ∈ f.support ∧ m v ≤ n := by
  rw [mem_support_iff] at hm
  have h : ¬ Finsupp.single v n ≤ m := fun h => hm (coeff_modMonomial_of_le f h)
  rw [coeff_modMonomial_of_not_le f h] at hm
  rw [Finsupp.single_le_iff] at h
  exact ⟨mem_support_iff.mpr hm, le_of_not_ge h⟩

end DegreeEnergyBounds
end OAI.NumberTheory.EffectiveVojta.Jacobian.Gluing
end
end

section
-- module Solutions.OAIQ844VE.EffectiveVojta_Jacobian_GluingCorrection
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

/-!
# Correction of jet discrepancies

After digit substitution, split the discrepancy multipliers by the exponent
of the base slot. Adjust the coefficient at the threshold so that the
low-degree part vanishes at the target. Subtract that part times the
corresponding discrepancy factor. On jets the remainder has the full
prescribed factor by the splitting and the two-scale discrepancy identities.

The energy bounds are independent of the digit parameter `K`.
-/

noncomputable section
namespace OAI.NumberTheory.EffectiveVojta.Jacobian.Gluing

open MvPolynomial Filter

variable {B K H : ℝ}

namespace Augmented

variable {p : ℕ}
  [Fact p.Prime]

/-! ## Digit substitution -/

/-! ## Degree and energy bounds -/

section

omit [Fact p.Prime] in
@[reducible] noncomputable def ec73929_3569_1_3 :
    (p : Nat) → {M : Type} → (inst : Semiring.{0} (ZMod p)) → AddMonoid.{0} M → Semiring.{0} (@AddMonoidAlgebra.{0, 0} (ZMod p) M inst) :=
  fun (p : Nat) ↦ @AddMonoidAlgebra.semiring.{0, 0} (ZMod p)

omit [Fact p.Prime] in
@[reducible] noncomputable def ec73929_3569_1_9 :
    Mul.{0} Real :=
  @Semigroup.toMul.{0} Real Real.instSemigroup

omit [Fact p.Prime] in
@[reducible] noncomputable def ec73929_3569_1_29 :
    Nat :=
  @OfNat.ofNat.{0} Nat (nat_lit 10) (instOfNatNat (nat_lit 10))

omit [Fact p.Prime] in
@[reducible] noncomputable def ec73929_3569_1_44 :
    Real → Real → Real :=
  @HAdd.hAdd.{0, 0, 0} Real Real Real (@instHAdd.{0} Real Real.instAdd)

omit [Fact p.Prime] in
@[reducible] noncomputable def ec73929_3569_1_71 :
    (p : Nat) → Fact (Nat.Prime p) → CommSemiring.{0} (ZMod p) :=
  fun (p : Nat) (ec_h0 : Fact (Nat.Prime p)) ↦ @Semifield.toCommSemiring.{0} (ZMod p) (@Field.toSemifield.{0} (ZMod p) (@ZMod.instField p ec_h0))

omit [Fact p.Prime] in
@[reducible] noncomputable def ec73929_3569_1_124 :
    Real :=
  @OfNat.ofNat.{0} Real (nat_lit 2) (@instOfNatAtLeastTwo.{0} Real (nat_lit 2) Real.instNatCast (@Nat.instAtLeastTwoHAddOfNat (@OfNat.ofNat.{0} Nat (nat_lit 1) (instOfNatNat (nat_lit 1))) (@Nat.instNeZeroSucc (@OfNat.ofNat.{0} Nat (nat_lit 0) (instOfNatNat (nat_lit 0))))))

end

/-! ## Single correction -/

/-! ## Correcting -/

end Augmented

end OAI.NumberTheory.EffectiveVojta.Jacobian.Gluing
end
end

section
-- module Solutions.OAIQ844VE.EffectiveVojta_Jacobian_RowTransference
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

/-!
# Short rows for the base equations

For an integer tuple avoiding small linear relations and any sufficiently
large modulus, we construct a nonsingular matrix of short rows, each congruent
to a multiple of the tuple. The absence of short vectors in the dual lattice
lets us approximate a small multiple of the identity with even smaller error
by inhomogeneous transference.
-/

namespace OAI.NumberTheory.EffectiveVojta.Jacobian.Gluing

open Fintype (card)
open OAI.NumberTheory.Transcendence.Arith

variable {I : Type}

def grid (a : I → ℤ) (t : ℤ) : AddSubgroup (I → ℝ) where
  carrier := {z | ∃ (u : ℤ) (w : I → ℤ), ∀ i, z i = ↑(u * a i + t * w i)}
  zero_mem' := ⟨0, 0, by simp⟩
  add_mem' := by
    rintro x y ⟨u, w, hx⟩ ⟨v, b, hy⟩
    exact ⟨u + v, w + b, fun i => by simp [hx, hy] <;> ring⟩
  neg_mem' := by
    rintro x ⟨u, w, hx⟩
    exact ⟨-u, -w, fun i => by simp [hx] <;> ring⟩

variable {a : I → ℤ} {t : ℤ} {A E : ℝ}

/-- Use the usual range for the coefficient of `a`. -/
lemma grid_rep (ht : t ≠ 0) {z : I → ℝ} (hz : z ∈ grid a t) :
    ∃ (u : ℤ) (w : I → ℤ), |(u : ℝ)| ≤ |(t : ℝ)| ∧
      ∀ i, z i = ↑(u * a i + t * w i) := by
  obtain ⟨b, w, hz⟩ := hz
  refine ⟨b % t, fun i => w i + (b / t) * a i, ?_, fun i => ?_⟩
  · norm_cast
    rw [abs_of_nonneg (Int.emod_nonneg b ht)]
    exact (Int.emod_lt_abs b ht).le
  · rw [hz]
    congr 1
    linear_combination - (a i) * Int.emod_add_mul_ediv b t

variable [Fintype I]

lemma dual_zero (ht : t ≠ 0) (hA : ∀ i, |(a i : ℝ)| ≤ A) (hE : 0 < E)
    (hsize : card I * E * A < |(t : ℝ)|)
    (avoid : ∀ b : I → ℤ, (∀ i, |(b i : ℝ)| ≤ E) → b ⬝ᵥ a = 0 → b = 0)
    (y : I → ℝ) (hy : ∀ i, |y i| ≤ E / |(t : ℝ)|)
    (hdual : ∀ z ∈ grid a t, ∃ n : ℤ, y ⬝ᵥ z = n) :
    y = 0 := by
  classical
  have hne : (t : ℝ) ≠ 0 := by exact_mod_cast ht
  have hp := abs_pos.mpr hne
  -- Pairing with a is integral and too small, so zero.
  let x : I → ℝ := fun i => a i
  obtain ⟨n, hn⟩ := hdual x ⟨1, 0, by simp [x]⟩
  have hn' : |(n : ℝ)| < 1 := calc
    _ = |∑ i, y i * x i| := congrArg _ hn.symm
    _ ≤ ∑ _i : I, E / |(t : ℝ)| * A := by
      refine (Finset.abs_sum_le_sum_abs ..).trans (Finset.sum_le_sum fun i _ => ?_)
      rw [abs_mul]
      exact mul_le_mul (hy i) (hA i) (abs_nonneg _) (by positivity)
    _ < 1 := by
      rw [Finset.sum_const, Finset.card_univ, nsmul_eq_mul, div_mul_eq_mul_div,
        ← mul_div_assoc, ← mul_assoc, div_lt_one hp]
      exact hsize
  have hn0 : n = 0 := Int.abs_lt_one_iff.mp (by exact_mod_cast hn')
  -- Pairing with axes shows ty is integral, so invoke avoidance.
  have claim (i : I) : ∃ m : ℤ, y i * t = m := by
    rw [← dotProduct_single]
    exact hdual _ ⟨0, Pi.single i 1, fun j => by
      by_cases h : j = i <;> simp [h]⟩
  choose b hb using claim
  have zero : b = 0 := by
    apply avoid
    · intro i
      rw [← hb, abs_mul]
      exact (le_div_iff₀ hp).mp (hy i)
    · apply Int.cast_injective (α := ℝ)
      simp_rw [dotProduct, Int.cast_sum, Int.cast_mul, ← hb,
        mul_right_comm _ (t : ℝ), ← Finset.sum_mul]
      change (y ⬝ᵥ x) * t = _
      rw [hn, hn0, Int.cast_zero, zero_mul]
  ext i
  exact (mul_eq_zero.mp (by rw [hb, zero]; simp)).resolve_right hne

lemma near_diagonal [DecidableEq I] (M : Matrix I I ℝ) {r S : ℝ} (hr : 0 ≤ r)
    (h : card I * r < S / 2)
    (approx : ∀ i, ‖M i - Pi.single i (S / 2)‖ ≤ r) :
    M.det ≠ 0 ∧ ∀ i j, |M i j| ≤ S := by
  have diff (i j) : |M i j - (Pi.single i (S / 2) : I → ℝ) j| ≤ r :=
    (norm_le_pi_norm (_ - _) j).trans (approx i)
  constructor
  · apply det_ne_zero_of_sum_row_lt_diag
    intro i
    simp only [Real.norm_eq_abs]
    calc
      _ ≤ ∑ _ ∈ Finset.univ.erase i, r := Finset.sum_le_sum fun j hj => by
        simpa [(Finset.mem_erase.mp hj).1] using diff i j
      _ < S / 2 - r := by
        rwa [lt_sub_iff_add_lt, Finset.sum_erase_add _ (fun _ => r) (Finset.mem_univ i),
          Finset.sum_const, Finset.card_univ, nsmul_eq_mul]
      _ ≤ M i i := sub_le_comm.mp (abs_sub_le_iff.mp (by simpa using diff i i)).2
      _ ≤ _ := le_abs_self _
  · intro i j
    have : Nonempty I := ⟨i⟩
    have h1 : (1 : ℝ) ≤ card I := by exact_mod_cast Fintype.card_pos
    have h2 := (le_mul_of_one_le_left hr h1).trans h.le
    calc
      _ ≤ ‖M i‖ := norm_le_pi_norm _ _
      _ ≤ ‖M i - Pi.single i (S / 2)‖ + S / 2 := by
        simpa only [Pi.norm_single, Real.norm_eq_abs, abs_of_nonneg (hr.trans h2)] using
          norm_le_norm_sub_add (M i) (Pi.single i (S / 2))
      _ ≤ S := by rw [← le_sub_iff_add_le, sub_half]; exact (approx i).trans h2

end OAI.NumberTheory.EffectiveVojta.Jacobian.Gluing
end

section
-- module Solutions.OAIQ844VE.Transcendence_Shared_PolyAction_Basic
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

/-!
# Composition of polynomial substitutions

Generic composition and evaluation laws, under a closure condition `ClosedOn` checking
support containment in a chosen monomial list. Their affine specializations on the
monomials of degree `≤ d` have no side conditions.

Also weight estimates for supports, including the following flag preservation. Given
weights per variable, if nonzero entries in the affine map entail input weight ≤
output weight (taking input weight zero for translations), then nonzero entries of
its monomial substitution matrix also entail input weight ≤ output weight (for
additive weights on monomials).

`AGL.sym` is the representation of the affine group on monomial values.

-/

section
noncomputable section

namespace OAI.NumberTheory.Transcendence.PolyAction

variable {σ τ υ : Type*} {R S : Type*} {I J K : Type*} {d : ℕ}

section

variable [CommMonoid R] [CommMonoid S]

/-- Value of a monomial. -/
def monoEval (m : σ →₀ ℕ) (x : σ → R) : R :=
  m.prod (fun i n => x i ^ n)

@[simp] lemma monoEval_zero (x : σ → R) : monoEval 0 x = 1 := by
  simp [monoEval]

lemma monoEval_add (m n : σ →₀ ℕ) (x : σ → R) :
    monoEval (m + n) x = monoEval m x * monoEval n x := by
  unfold monoEval
  exact Finsupp.prod_add_index' (fun _ => pow_zero _) (fun _ => pow_add _)

@[simp] lemma monoEval_single (i : σ) (n : ℕ) (x : σ → R) :
    monoEval (Finsupp.single i n) x = (x i) ^ n := by
  simp [monoEval]

end

open MvPolynomial
open scoped Matrix

end OAI.NumberTheory.Transcendence.PolyAction

/-!
## Affine group on monomials

The representation on monomial evaluations and its polynomial formula.
In positive characteristic, still uses ordinary monomials (do not identify
it with a symmetrized tensor power via division).
-/
end
end
end

section
-- module Solutions.OAIQ844VE.EffectiveVojta_Jacobian_ShortRows
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

/-!
# Augmenting the seed label with short rows

Use all monomials up to the elimination degree bound to index the rows.
Adjoin the digit base `θ` and all row entries to the seed label. Each
monomial value is multiplied by the seed's auxiliary factor `b`, and
the congruences use the modulus `θ^L * d`.

We construct a target and small lifts satisfying these equations. The
bounds on row length give a degree saving relative to `θ^L * d` even
when `b` is large.
-/

noncomputable section
namespace OAI.NumberTheory.EffectiveVojta.Jacobian.Gluing.Preparation

open Real (exp log)
open Fintype (card)
open OAI.NumberTheory.Transcendence.PolyAction

/-! ## Setting -/

variable {A D κ H c B K : ℝ}

section

/-- Degree cutoff for elimination. -/
def cut (A : ℝ) : ℝ := exp^[3] A

end

/-! ## Monomial estimates -/

namespace Setup

@[reducible] noncomputable def ec27162_3608_1_2 :
    Nat → Nat :=
  Nat.mul (Nat.succ (nat_lit 1638399))

@[reducible] noncomputable def ec27162_3608_1_5 :
    Nat → Nat :=
  Nat.mul (Nat.succ (nat_lit 24))

@[reducible] noncomputable def ec27162_3608_1_9 :
    Nat → Nat :=
  Nat.mul (Nat.succ (nat_lit 107374182349))

@[reducible] noncomputable def ec27162_3608_1_10 :
    Real → Real :=
  fun (A : Real) ↦ Real.exp (OAI.NumberTheory.EffectiveVojta.Jacobian.Gluing.Preparation.cut A)

@[reducible] noncomputable def ec27162_3608_1_12 :
    Real → Real :=
  fun (A : Real) ↦ Real.exp (ec27162_3608_1_10 A)

@[reducible] noncomputable def ec27162_3608_1_19 :
    Nat :=
  @OfNat.ofNat.{0} Nat (nat_lit 10) (instOfNatNat (nat_lit 10))

@[reducible] noncomputable def ec27162_3608_1_28 :
    Real :=
  @OfNat.ofNat.{0} Real (nat_lit 1) (@One.toOfNat1.{0} Real Real.instOne)

@[reducible] noncomputable def ec27162_3608_1_36 :
    Real → Real → Real :=
  @HMul.hMul.{0, 0, 0} Real Real Real (@instHMul.{0} Real Real.instMul)

@[reducible] noncomputable def ec27162_3608_1_68 :
    Real → Real :=
  fun (A : Real) ↦ @HAdd.hAdd.{0, 0, 0} Real Real Real (@instHAdd.{0} Real Real.instAdd) ec27162_3608_1_28 (OAI.NumberTheory.EffectiveVojta.Jacobian.Gluing.Preparation.cut A)

@[reducible] noncomputable def ec27162_3608_1_74 :
    Real :=
  @OfNat.ofNat.{0} Real (nat_lit 100) (@instOfNatAtLeastTwo.{0} Real (nat_lit 100) Real.instNatCast (@Nat.instAtLeastTwoHAddOfNat (@OfNat.ofNat.{0} Nat (nat_lit 99) (instOfNatNat (nat_lit 99))) (@Nat.instNeZeroSucc (@OfNat.ofNat.{0} Nat (nat_lit 98) (instOfNatNat (nat_lit 98))))))

@[reducible] noncomputable def ec27162_3608_1_75 :
    Real :=
  @OfNat.ofNat.{0} Real (nat_lit 10) (@instOfNatAtLeastTwo.{0} Real (nat_lit 10) Real.instNatCast (@Nat.instAtLeastTwoHAddOfNat (@OfNat.ofNat.{0} Nat (nat_lit 9) (instOfNatNat (nat_lit 9))) (@Nat.instNeZeroSucc (@OfNat.ofNat.{0} Nat (nat_lit 8) (instOfNatNat (nat_lit 8))))))

@[reducible] noncomputable def ec27162_3608_1_82 :
    Real :=
  @Inv.inv.{0} Real Real.instInv ec27162_3608_1_74

@[reducible] noncomputable def ec27162_3608_1_84 :
    Real → Real :=
  fun (A : Real) ↦ ec27162_3608_1_36 (ec27162_3608_1_68 A) A

@[reducible] noncomputable def ec27162_3608_1_89 :
    Real → Real :=
  fun (B : Real) ↦ @HDiv.hDiv.{0, 0, 0} Real Real Real (@instHDiv.{0} Real (@DivInvMonoid.toDiv.{0} Real Real.instDivInvMonoid)) B ec27162_3608_1_74

@[reducible] noncomputable def ec27162_3608_1_90 :
    Real → Real :=
  fun (B : Real) ↦ ec27162_3608_1_36 B ec27162_3608_1_82

@[reducible] noncomputable def ec27162_3608_1_96 :
    Real :=
  @HPow.hPow.{0, 0, 0} Real Nat Real (@instHPow.{0, 0} Real Nat (@NPow.toPow.{0} Real (@Monoid.toNPow.{0} Real Real.instMonoid))) ec27162_3608_1_75 ec27162_3608_1_19

@[reducible] noncomputable def ec27162_4222_1_1 :
    Nat → Nat :=
  Nat.mul (Nat.succ (nat_lit 1073741823))

@[reducible] noncomputable def ec27162_4222_1_4 :
    Nat → Nat :=
  Nat.mul (Nat.succ (nat_lit 99))

@[reducible] noncomputable def ec27162_4222_1_5 :
    Nat → Nat :=
  Nat.mul (Nat.succ (nat_lit 3276799))

@[reducible] noncomputable def ec27162_4222_1_9 :
    Nat → Nat :=
  Nat.mul (Nat.succ (nat_lit 9))

@[reducible] noncomputable def ec27162_4222_1_10 :
    Nat → Nat :=
  Nat.mul (Nat.succ (nat_lit 107374182374))

@[reducible] noncomputable def ec27162_4222_1_11 :
    Real → Real :=
  fun (A : Real) ↦ Real.exp (OAI.NumberTheory.EffectiveVojta.Jacobian.Gluing.Preparation.cut A)

@[reducible] noncomputable def ec27162_4222_1_14 :
    Nat → Nat :=
  Nat.mul (Nat.succ (nat_lit 409599))

@[reducible] noncomputable def ec27162_4222_1_15 :
    Nat → Real :=
  @Nat.cast.{0} Real Real.instNatCast

@[reducible] noncomputable def ec27162_4222_1_20 :
    Nat → Nat :=
  Nat.mul (Nat.succ (nat_lit 255))

@[reducible] noncomputable def ec27162_4222_1_25 :
    Nat → Nat :=
  Nat.mul (Nat.succ (nat_lit 65535))

@[reducible] noncomputable def ec27162_4222_1_27 :
    Nat → Nat :=
  Nat.mul (Nat.succ (nat_lit 2147483647))

@[reducible] noncomputable def ec27162_4222_1_29 :
    Nat → Nat :=
  Nat.mul (Nat.succ (nat_lit 429496729599))

@[reducible] noncomputable def ec27162_4222_1_31 :
    Nat → Nat :=
  Nat.mul (Nat.succ (nat_lit 2))

@[reducible] noncomputable def ec27162_4222_1_34 :
    Nat → Nat :=
  Nat.mul (Nat.succ (nat_lit 12799))

@[reducible] noncomputable def ec27162_4222_1_37 :
    Nat → Nat :=
  Nat.mul (Nat.succ (nat_lit 6553599))

@[reducible] noncomputable def ec27162_4222_1_38 :
    Nat → Nat :=
  Nat.mul (Nat.succ (nat_lit 107372543974))

@[reducible] noncomputable def ec27162_4222_1_40 :
    Nat → Nat :=
  Nat.mul (Nat.succ (nat_lit 1638399))

@[reducible] noncomputable def ec27162_4222_1_41 :
    Nat → Nat :=
  Nat.mul (Nat.succ (nat_lit 49))

theorem ec27162_4222_1_42 :
    ∀ {a₁ a₂ : Nat} (f : Nat → Prop), @Eq.{1} Nat a₁ a₂ → @Eq.{1} Prop (f a₁) (f a₂) :=
  @congrArg.{1, 1} Nat Prop

@[reducible] noncomputable def ec27162_4222_1_45 :
    Nat → Nat :=
  Nat.mul (Nat.succ (nat_lit 24))

@[reducible] noncomputable def ec27162_4222_1_49 :
    Nat → Nat :=
  Nat.mul (Nat.succ (nat_lit 107374182399))

@[reducible] noncomputable def ec27162_4222_1_52 :
    Nat → Nat :=
  Nat.mul (Nat.succ (nat_lit 199))

@[reducible] noncomputable def ec27162_4222_1_56 :
    Real → Real :=
  fun (A : Real) ↦ Real.exp (ec27162_4222_1_11 A)

@[reducible] noncomputable def ec27162_4222_1_74 :
    Nat :=
  @OfNat.ofNat.{0} Nat (nat_lit 10) (instOfNatNat (nat_lit 10))

@[reducible] noncomputable def ec27162_4222_1_102 :
    Real :=
  @OfNat.ofNat.{0} Real (nat_lit 1) (@One.toOfNat1.{0} Real Real.instOne)

@[reducible] noncomputable def ec27162_4222_1_154 :
    Nat → Nat → Nat :=
  @HAdd.hAdd.{0, 0, 0} Nat Nat Nat (@instHAdd.{0} Nat instAddNat)

@[reducible] noncomputable def ec27162_4222_1_157 :
    Real → Real → Real :=
  @HMul.hMul.{0, 0, 0} Real Real Real (@instHMul.{0} Real Real.instMul)

@[reducible] noncomputable def ec27162_4222_1_338 :
    Real → Nat → Real :=
  @HPow.hPow.{0, 0, 0} Real Nat Real (@instHPow.{0, 0} Real Nat (@NPow.toPow.{0} Real (@Monoid.toNPow.{0} Real Real.instMonoid)))

@[reducible] noncomputable def ec27162_4222_1_409 :
    Real → Real :=
  fun (A : Real) ↦ @HAdd.hAdd.{0, 0, 0} Real Real Real (@instHAdd.{0} Real Real.instAdd) (OAI.NumberTheory.EffectiveVojta.Jacobian.Gluing.Preparation.cut A) ec27162_4222_1_102

@[reducible] noncomputable def ec27162_4222_1_459 :
    Real :=
  @OfNat.ofNat.{0} Real (nat_lit 10) (@instOfNatAtLeastTwo.{0} Real (nat_lit 10) Real.instNatCast (@Nat.instAtLeastTwoHAddOfNat (@OfNat.ofNat.{0} Nat (nat_lit 9) (instOfNatNat (nat_lit 9))) (@Nat.instNeZeroSucc (@OfNat.ofNat.{0} Nat (nat_lit 8) (instOfNatNat (nat_lit 8))))))

@[reducible] noncomputable def ec27162_4222_1_672 :
    Real :=
  ec27162_4222_1_338 ec27162_4222_1_459 ec27162_4222_1_74

end Setup

/-! ## Target -/

@[reducible] noncomputable def ec27162_7006_1_2 :
    OfNat.{0} Real (nat_lit 2) → Real :=
  @OfNat.ofNat.{0} Real (nat_lit 2)

@[reducible] noncomputable def ec27162_7006_1_7 :
    OfNat.{0} Real (nat_lit 0) → Real :=
  @OfNat.ofNat.{0} Real (nat_lit 0)

@[reducible] noncomputable def ec27162_7006_1_24 :
    Real → Real :=
  @Inv.inv.{0} Real Real.instInv

@[reducible] noncomputable def ec27162_7006_1_25 :
    Nat → Real :=
  @Nat.cast.{0} Real Real.instNatCast

@[reducible] noncomputable def ec27162_7006_1_31 :
    OfNat.{0} Int (nat_lit 0) → Int :=
  @OfNat.ofNat.{0} Int (nat_lit 0)

@[reducible] noncomputable def ec27162_7006_1_38 :
    MonoidWithZero.{0} Int :=
  @Semiring.toMonoidWithZero.{0} Int Int.instSemiring

@[reducible] noncomputable def ec27162_7006_1_40 :
    NatCast.{0} Real → Nat.AtLeastTwo (nat_lit 2) → OfNat.{0} Real (nat_lit 2) :=
  @instOfNatAtLeastTwo.{0} Real (nat_lit 2)

@[reducible] noncomputable def ec27162_7006_1_49 :
    Pow.{0, 0} Int Nat → HPow.{0, 0, 0} Int Nat Int :=
  @instHPow.{0, 0} Int Nat

@[reducible] noncomputable def ec27162_7006_1_57 :
    OfNat.{0} Real (nat_lit 1) → Real :=
  @OfNat.ofNat.{0} Real (nat_lit 1)

@[reducible] noncomputable def ec27162_7006_1_73 :
    Int → Real :=
  @Int.cast.{0} Real Real.instIntCast

@[reducible] noncomputable def ec27162_7006_1_79 :
    HPow.{0, 0, 0} Int Nat Int → Int → Nat → Int :=
  @HPow.hPow.{0, 0, 0} Int Nat Int

@[reducible] noncomputable def ec27162_7006_1_82 :
    HMul.{0, 0, 0} Real Real Real → Real → Real → Real :=
  @HMul.hMul.{0, 0, 0} Real Real Real

@[reducible] noncomputable def ec27162_7006_1_88 :
    Real → Real :=
  fun (K : Real) ↦ ec27162_7006_1_24 K

@[reducible] noncomputable def ec27162_7006_1_93 :
    HDiv.{0, 0, 0} Real Real Real → Real → Real → Real :=
  @HDiv.hDiv.{0, 0, 0} Real Real Real

@[reducible] noncomputable def ec27162_7006_1_100 :
    Real → Real :=
  @abs.{0} Real Real.lattice Real.instAddGroup

@[reducible] noncomputable def ec27162_7006_1_102 :
    Real → Real :=
  fun (H : Real) ↦ ec27162_7006_1_24 H

@[reducible] noncomputable def ec27162_7006_1_106 :
    @FloorSemiring.{0} Real (@Ring.toSemiring.{0} Real Real.instRing) (@SemilatticeInf.toPartialOrder.{0} Real (@Lattice.toSemilatticeInf.{0} Real (@DistribLattice.toLattice.{0} Real (@instDistribLatticeOfLinearOrder.{0} Real Real.linearOrder)))) :=
  @FloorRing.toFloorSemiring.{0} Real Real.instRing Real.linearOrder Real.instFloorRing

@[reducible] noncomputable def ec27162_7006_1_111 :
    Nat :=
  @OfNat.ofNat.{0} Nat (nat_lit 0) (instOfNatNat (nat_lit 0))

@[reducible] noncomputable def ec27162_7006_1_123 :
    Nat :=
  @OfNat.ofNat.{0} Nat (nat_lit 10) (instOfNatNat (nat_lit 10))

@[reducible] noncomputable def ec27162_7006_1_135 :
    Int :=
  ec27162_7006_1_31 (@instOfNat (nat_lit 0))

@[reducible] noncomputable def ec27162_7006_1_157 :
    Real :=
  ec27162_7006_1_57 (@One.toOfNat1.{0} Real Real.instOne)

@[reducible] noncomputable def ec27162_7006_1_165 :
    Real :=
  ec27162_7006_1_7 (@Zero.toOfNat0.{0} Real Real.instZero)

@[reducible] noncomputable def ec27162_7006_1_191 :
    Int → Int → Int :=
  @HMul.hMul.{0, 0, 0} Int Int Int (@instHMul.{0} Int Int.instMul)

@[reducible] noncomputable def ec27162_7006_1_241 :
    Real → Real → Real :=
  ec27162_7006_1_82 (@instHMul.{0} Real Real.instMul)

@[reducible] noncomputable def ec27162_7006_1_271 :
    Real :=
  ec27162_7006_1_73 ec27162_7006_1_135

@[reducible] noncomputable def ec27162_7006_1_272 :
    Real → Real → Real :=
  fun (B : Real) ↦ ec27162_7006_1_241 B

@[reducible] noncomputable def ec27162_7006_1_305 :
    Real → Real → Real :=
  ec27162_7006_1_93 (@instHDiv.{0} Real (@DivInvMonoid.toDiv.{0} Real Real.instDivInvMonoid))

@[reducible] noncomputable def ec27162_7006_1_313 :
    Real → Real → Real :=
  fun (B K : Real) ↦ ec27162_7006_1_241 K B

@[reducible] noncomputable def ec27162_7006_1_315 :
    Real → Real → Real :=
  fun (A H : Real) ↦ ec27162_7006_1_241 A H

@[reducible] noncomputable def ec27162_7006_1_386 :
    Real → Real → Real :=
  fun (A H : Real) ↦ Real.exp (ec27162_7006_1_315 A H)

@[reducible] noncomputable def ec27162_7006_1_486 :
    Real → Real → Real :=
  fun (H K : Real) ↦ ec27162_7006_1_305 H K

@[reducible] noncomputable def ec27162_7006_1_507 :
    Int → Nat → Int :=
  ec27162_7006_1_79 (ec27162_7006_1_49 (@NPow.toPow.{0} Int (@Monoid.toNPow.{0} Int Int.instMonoid)))

theorem ec27162_7006_1_508 :
    Nat.AtLeastTwo (@HAdd.hAdd.{0, 0, 0} Nat Nat Nat (@instHAdd.{0} Nat instAddNat) (@OfNat.ofNat.{0} Nat (nat_lit 1) (instOfNatNat (nat_lit 1))) (@OfNat.ofNat.{0} Nat (nat_lit 1) (instOfNatNat (nat_lit 1)))) :=
  @Nat.instAtLeastTwoHAddOfNat (@OfNat.ofNat.{0} Nat (nat_lit 1) (instOfNatNat (nat_lit 1))) (@Nat.instNeZeroSucc ec27162_7006_1_111)

@[reducible] noncomputable def ec27162_7006_1_509 :
    Real → Nat → Real :=
  @HPow.hPow.{0, 0, 0} Real Nat Real (@instHPow.{0, 0} Real Nat (@NPow.toPow.{0} Real (@Monoid.toNPow.{0} Real Real.instMonoid)))

@[reducible] noncomputable def ec27162_7006_1_512 :
    Real → Real → Real :=
  fun (H K : Real) ↦ Real.exp (ec27162_7006_1_486 H K)

@[reducible] noncomputable def ec27162_7006_1_515 :
    Real → Real → Real :=
  fun (H K : Real) ↦ ec27162_7006_1_241 H (ec27162_7006_1_88 K)

@[reducible] noncomputable def ec27162_7006_1_672 :
    Real → Real → Int :=
  fun (H K : Real) ↦ @Int.ceil.{0} Real Real.instRing Real.linearOrder Real.instFloorRing (ec27162_7006_1_512 H K)

@[reducible] noncomputable def ec27162_7006_1_693 :
    Real :=
  @OfNat.ofNat.{0} Real (nat_lit 10) (@instOfNatAtLeastTwo.{0} Real (nat_lit 10) Real.instNatCast (@Nat.instAtLeastTwoHAddOfNat (@OfNat.ofNat.{0} Nat (nat_lit 9) (instOfNatNat (nat_lit 9))) (@Nat.instNeZeroSucc (@OfNat.ofNat.{0} Nat (nat_lit 8) (instOfNatNat (nat_lit 8))))))

@[reducible] noncomputable def ec27162_7006_1_695 :
    Real :=
  ec27162_7006_1_2 (ec27162_7006_1_40 Real.instNatCast ec27162_7006_1_508)

@[reducible] noncomputable def ec27162_7006_1_697 :
    Real :=
  @OfNat.ofNat.{0} Real (nat_lit 100) (@instOfNatAtLeastTwo.{0} Real (nat_lit 100) Real.instNatCast (@Nat.instAtLeastTwoHAddOfNat (@OfNat.ofNat.{0} Nat (nat_lit 99) (instOfNatNat (nat_lit 99))) (@Nat.instNeZeroSucc (@OfNat.ofNat.{0} Nat (nat_lit 98) (instOfNatNat (nat_lit 98))))))

@[reducible] noncomputable def ec27162_7006_1_723 :
    Real → Real → Real :=
  fun (H K : Real) ↦ ec27162_7006_1_73 (ec27162_7006_1_672 H K)

@[reducible] noncomputable def ec27162_7006_1_756 :
    Real :=
  ec27162_7006_1_24 ec27162_7006_1_693

@[reducible] noncomputable def ec27162_7006_1_759 :
    Real :=
  ec27162_7006_1_24 ec27162_7006_1_697

@[reducible] noncomputable def ec27162_7006_1_859 :
    Real → Real → Nat → Int :=
  fun (H K : Real) ↦ ec27162_7006_1_507 (ec27162_7006_1_672 H K)

@[reducible] noncomputable def ec27162_7006_1_871 :
    Real → Real :=
  fun (B : Real) ↦ ec27162_7006_1_272 B ec27162_7006_1_756

@[reducible] noncomputable def ec27162_7006_1_874 :
    Real → Real :=
  fun (B : Real) ↦ ec27162_7006_1_272 B ec27162_7006_1_759

@[reducible] noncomputable def ec27162_7006_1_951 :
    Real :=
  ec27162_7006_1_509 ec27162_7006_1_693 ec27162_7006_1_123

@[reducible] noncomputable def ec27162_7006_1_967 :
    Real → Real → Real :=
  fun (B K : Real) ↦ ec27162_7006_1_305 (ec27162_7006_1_313 B K) ec27162_7006_1_693

@[reducible] noncomputable def ec27162_7006_1_978 :
    Real → Real → Real :=
  fun (H K : Real) ↦ ec27162_7006_1_241 ec27162_7006_1_695 (ec27162_7006_1_512 H K)

@[reducible] noncomputable def ec27162_7006_1_979 :
    Real → Real → Real :=
  fun (B K : Real) ↦ ec27162_7006_1_241 (ec27162_7006_1_313 B K) ec27162_7006_1_756

@[reducible] noncomputable def ec27162_7006_1_1092 :
    Real → Real → Nat :=
  fun (B K : Real) ↦ @Nat.ceil.{0} Real Real.semiring Real.partialOrder ec27162_7006_1_106 (ec27162_7006_1_967 B K)

@[reducible] noncomputable def ec27162_7006_1_1093 :
    Real → Real → Real :=
  fun (B K : Real) ↦ @Max.max.{0} Real Real.instMax (ec27162_7006_1_967 B K) ec27162_7006_1_165

@[reducible] noncomputable def ec27162_7006_1_1129 :
    Real → Real → Real :=
  fun (B K : Real) ↦ ec27162_7006_1_25 (ec27162_7006_1_1092 B K)

@[reducible] noncomputable def ec27162_7006_1_1417 :
    Real → Real → Real → Int :=
  fun (H B K : Real) ↦ ec27162_7006_1_859 H K (ec27162_7006_1_1092 B K)

@[reducible] noncomputable def ec27162_7006_1_1436 :
    Real → Real → Real → Real :=
  fun (H B K : Real) ↦ ec27162_7006_1_509 (ec27162_7006_1_723 H K) (ec27162_7006_1_1092 B K)

@[reducible] noncomputable def ec27162_7006_1_1437 :
    Real → Real → Real → Real :=
  fun (H B K : Real) ↦ ec27162_7006_1_73 (ec27162_7006_1_1417 H B K)

@[reducible] noncomputable def ec27162_7006_1_1441 :
    Real → Real → Real → Int :=
  fun (H B K : Real) ↦ ec27162_7006_1_79 (ec27162_7006_1_49 (@NPow.toPow.{0} Int (@Monoid.toNPow.{0} Int (@MonoidWithZero.toMonoid.{0} Int ec27162_7006_1_38)))) (ec27162_7006_1_672 H K) (ec27162_7006_1_1092 B K)

@[reducible] noncomputable def ec27162_7006_1_1467 :
    Real → Real → Real → Real → Real :=
  fun (H B K : Real) ↦ ec27162_7006_1_241 (ec27162_7006_1_1437 H B K)

@[reducible] noncomputable def ec27162_7006_1_1479 :
    Real → Real → Real → Real :=
  fun (H B K : Real) ↦ ec27162_7006_1_1467 H B K ec27162_7006_1_157

@[reducible] noncomputable def ec27162_8072_1_2 :
    OfNat.{0} Real (nat_lit 2) → Real :=
  @OfNat.ofNat.{0} Real (nat_lit 2)

@[reducible] noncomputable def ec27162_8072_1_4 :
    OfNat.{0} Nat (nat_lit 0) → Nat :=
  @OfNat.ofNat.{0} Nat (nat_lit 0)

@[reducible] noncomputable def ec27162_8072_1_32 :
    MulZeroClass.{0} Real :=
  @instMulZeroClassOfSemiring.{0} Real Real.semiring

@[reducible] noncomputable def ec27162_8072_1_33 :
    Real → Real :=
  @Inv.inv.{0} Real Real.instInv

@[reducible] noncomputable def ec27162_8072_1_62 :
    NatCast.{0} Real → Nat.AtLeastTwo (nat_lit 2) → OfNat.{0} Real (nat_lit 2) :=
  @instOfNatAtLeastTwo.{0} Real (nat_lit 2)

@[reducible] noncomputable def ec27162_8072_1_74 :
    Int → Real :=
  @Int.cast.{0} Real Real.instIntCast

@[reducible] noncomputable def ec27162_8072_1_86 :
    Nat → Real :=
  @Nat.cast.{0} Real Real.instNatCast

@[reducible] noncomputable def ec27162_8072_1_89 :
    Pow.{0, 0} Real Nat → HPow.{0, 0, 0} Real Nat Real :=
  @instHPow.{0, 0} Real Nat

@[reducible] noncomputable def ec27162_8072_1_106 :
    OfNat.{0} Real (nat_lit 10) → Real :=
  @OfNat.ofNat.{0} Real (nat_lit 10)

@[reducible] noncomputable def ec27162_8072_1_112 :
    OfNat.{0} Real (nat_lit 1) → Real :=
  @OfNat.ofNat.{0} Real (nat_lit 1)

@[reducible] noncomputable def ec27162_8072_1_123 :
    NatCast.{0} Real → Nat.AtLeastTwo (nat_lit 10) → OfNat.{0} Real (nat_lit 10) :=
  @instOfNatAtLeastTwo.{0} Real (nat_lit 10)

@[reducible] noncomputable def ec27162_8072_1_128 :
    HPow.{0, 0, 0} Real Nat Real → Real → Nat → Real :=
  @HPow.hPow.{0, 0, 0} Real Nat Real

@[reducible] noncomputable def ec27162_8072_1_130 :
    Real → Real :=
  fun (B : Real) ↦ ec27162_8072_1_33 B

@[reducible] noncomputable def ec27162_8072_1_132 :
    Real → Real :=
  @abs.{0} Real Real.lattice Real.instAddGroup

@[reducible] noncomputable def ec27162_8072_1_134 :
    Real → Real :=
  fun (c : Real) ↦ ec27162_8072_1_33 c

@[reducible] noncomputable def ec27162_8072_1_140 :
    HAdd.{0, 0, 0} Real Real Real → Real → Real → Real :=
  @HAdd.hAdd.{0, 0, 0} Real Real Real

@[reducible] noncomputable def ec27162_8072_1_143 :
    Real → Real :=
  fun (K : Real) ↦ ec27162_8072_1_33 K

@[reducible] noncomputable def ec27162_8072_1_145 :
    HDiv.{0, 0, 0} Real Real Real → Real → Real → Real :=
  @HDiv.hDiv.{0, 0, 0} Real Real Real

@[reducible] noncomputable def ec27162_8072_1_150 :
    HMul.{0, 0, 0} Real Real Real → Real → Real → Real :=
  @HMul.hMul.{0, 0, 0} Real Real Real

@[reducible] noncomputable def ec27162_8072_1_171 :
    Mul.{0} Real :=
  @MulZeroClass.toMul.{0} Real ec27162_8072_1_32

@[reducible] noncomputable def ec27162_8072_1_181 :
    @FloorSemiring.{0} Real (@Ring.toSemiring.{0} Real Real.instRing) (@SemilatticeInf.toPartialOrder.{0} Real (@Lattice.toSemilatticeInf.{0} Real (@DistribLattice.toLattice.{0} Real (@instDistribLatticeOfLinearOrder.{0} Real Real.linearOrder)))) :=
  @FloorRing.toFloorSemiring.{0} Real Real.instRing Real.linearOrder Real.instFloorRing

@[reducible] noncomputable def ec27162_8072_1_214 :
    Nat :=
  ec27162_8072_1_4 (instOfNatNat (nat_lit 0))

@[reducible] noncomputable def ec27162_8072_1_222 :
    Nat :=
  @OfNat.ofNat.{0} Nat (nat_lit 3) (instOfNatNat (nat_lit 3))

@[reducible] noncomputable def ec27162_8072_1_227 :
    NonUnitalNonAssocCommRing.{0} Real :=
  @NonUnitalCommRing.toNonUnitalNonAssocCommRing.{0} Real (@CommRing.toNonUnitalCommRing.{0} Real Real.commRing)

@[reducible] noncomputable def ec27162_8072_1_230 :
    Nat :=
  @OfNat.ofNat.{0} Nat (nat_lit 1) (instOfNatNat (nat_lit 1))

@[reducible] noncomputable def ec27162_8072_1_233 :
    Nat :=
  @OfNat.ofNat.{0} Nat (nat_lit 10) (instOfNatNat (nat_lit 10))

theorem ec27162_8072_1_271 :
    @NeZero.{0} Nat (@Zero.ofOfNat0.{0} Nat (instOfNatNat (nat_lit 0))) (@HAdd.hAdd.{0, 0, 0} Nat Nat Nat (@instHAdd.{0} Nat instAddNat) ec27162_8072_1_214 (@OfNat.ofNat.{0} Nat (nat_lit 1) (instOfNatNat (nat_lit 1)))) :=
  @Nat.instNeZeroSucc ec27162_8072_1_214

@[reducible] noncomputable def ec27162_8072_1_276 :
    Real :=
  ec27162_8072_1_112 (@One.toOfNat1.{0} Real Real.instOne)

@[reducible] noncomputable def ec27162_8072_1_303 :
    Int → Int → Int :=
  @HMul.hMul.{0, 0, 0} Int Int Int (@instHMul.{0} Int Int.instMul)

@[reducible] noncomputable def ec27162_8072_1_342 :
    Real → Real → Real :=
  ec27162_8072_1_150 (@instHMul.{0} Real Real.instMul)

@[reducible] noncomputable def ec27162_8072_1_351 :
    NonUnitalNonAssocRing.{0} Real :=
  @NonUnitalNonAssocCommRing.toNonUnitalNonAssocRing.{0} Real ec27162_8072_1_227

@[reducible] noncomputable def ec27162_8072_1_398 :
    Real → Real → Real :=
  fun (H : Real) ↦ ec27162_8072_1_342 H

@[reducible] noncomputable def ec27162_8072_1_409 :
    Real → Real → Real :=
  fun (B : Real) ↦ ec27162_8072_1_342 B

@[reducible] noncomputable def ec27162_8072_1_449 :
    Real → Real → Real :=
  ec27162_8072_1_145 (@instHDiv.{0} Real (@DivInvMonoid.toDiv.{0} Real Real.instDivInvMonoid))

@[reducible] noncomputable def ec27162_8072_1_467 :
    CommMagma.{0} Real :=
  @NonUnitalNonAssocCommSemiring.toCommMagma.{0} Real (@NonUnitalNonAssocCommRing.toNonUnitalNonAssocCommSemiring.{0} Real ec27162_8072_1_227)

@[reducible] noncomputable def ec27162_8072_1_487 :
    Real → Real → Real :=
  ec27162_8072_1_150 (@instHMul.{0} Real (@Semigroup.toMul.{0} Real Real.instSemigroup))

@[reducible] noncomputable def ec27162_8072_1_551 :
    Real → Real → Real :=
  fun (H B : Real) ↦ ec27162_8072_1_409 B H

@[reducible] noncomputable def ec27162_8072_1_559 :
    Real → Real → Real :=
  fun (B : Real) ↦ ec27162_8072_1_449 B

@[reducible] noncomputable def ec27162_8072_1_566 :
    Real → Real → Real :=
  fun (H : Real) ↦ ec27162_8072_1_449 H

@[reducible] noncomputable def ec27162_8072_1_569 :
    Real → Real → Real :=
  fun (H B : Real) ↦ Real.exp (ec27162_8072_1_551 H B)

@[reducible] noncomputable def ec27162_8072_1_622 :
    Real → Real → Real :=
  fun (H K : Real) ↦ ec27162_8072_1_566 H K

@[reducible] noncomputable def ec27162_8072_1_660 :
    Real → Real → Real :=
  fun (H c : Real) ↦ ec27162_8072_1_566 H c

@[reducible] noncomputable def ec27162_8072_1_763 :
    Real → Nat → Real :=
  ec27162_8072_1_128 (ec27162_8072_1_89 (@NPow.toPow.{0} Real (@Monoid.toNPow.{0} Real Real.instMonoid)))

@[reducible] noncomputable def ec27162_8072_1_765 :
    Real → Real → Real :=
  fun (H B : Real) ↦ ec27162_8072_1_398 H (ec27162_8072_1_130 B)

@[reducible] noncomputable def ec27162_8072_1_769 :
    Real → Real → Real :=
  fun (H K : Real) ↦ ec27162_8072_1_398 H (ec27162_8072_1_143 K)

@[reducible] noncomputable def ec27162_8072_1_773 :
    Int → Nat → Int :=
  @HPow.hPow.{0, 0, 0} Int Nat Int (@instHPow.{0, 0} Int Nat (@NPow.toPow.{0} Int (@Monoid.toNPow.{0} Int Int.instMonoid)))

@[reducible] noncomputable def ec27162_8072_1_788 :
    Real → Real → Real :=
  fun (H K : Real) ↦ Real.exp (ec27162_8072_1_622 H K)

@[reducible] noncomputable def ec27162_8072_1_789 :
    Real → Real → Real :=
  fun (H c : Real) ↦ ec27162_8072_1_398 H (ec27162_8072_1_134 c)

@[reducible] noncomputable def ec27162_8072_1_793 :
    Real → Real → Real :=
  fun (H c : Real) ↦ Real.exp (ec27162_8072_1_660 H c)

@[reducible] noncomputable def ec27162_8072_1_1030 :
    Real → Real :=
  fun (B : Real) ↦ ec27162_8072_1_449 ec27162_8072_1_276 B

@[reducible] noncomputable def ec27162_8072_1_1093 :
    Real → Real → Real :=
  ec27162_8072_1_150 (@instHMul.{0} Real (@CommMagma.toMul.{0} Real ec27162_8072_1_467))

@[reducible] noncomputable def ec27162_8072_1_1124 :
    Real :=
  ec27162_8072_1_2 (ec27162_8072_1_62 Real.instNatCast (@Nat.instAtLeastTwoHAddOfNat ec27162_8072_1_230 ec27162_8072_1_271))

@[reducible] noncomputable def ec27162_8072_1_1125 :
    Real :=
  ec27162_8072_1_106 (ec27162_8072_1_123 Real.instNatCast (@Nat.instAtLeastTwoHAddOfNat (@OfNat.ofNat.{0} Nat (nat_lit 9) (instOfNatNat (nat_lit 9))) (@Nat.instNeZeroSucc (@OfNat.ofNat.{0} Nat (nat_lit 8) (instOfNatNat (nat_lit 8))))))

@[reducible] noncomputable def ec27162_8072_1_1145 :
    Real → Real → Real :=
  ec27162_8072_1_150 (@instHMul.{0} Real (@Distrib.toMul.{0} Real (@NonUnitalNonAssocSemiring.toDistrib.{0} Real (@NonUnitalNonAssocRing.toNonUnitalNonAssocSemiring.{0} Real ec27162_8072_1_351))))

@[reducible] noncomputable def ec27162_8072_1_1155 :
    Real :=
  @OfNat.ofNat.{0} Real (nat_lit 100) (@instOfNatAtLeastTwo.{0} Real (nat_lit 100) Real.instNatCast (@Nat.instAtLeastTwoHAddOfNat (@OfNat.ofNat.{0} Nat (nat_lit 99) (instOfNatNat (nat_lit 99))) (@Nat.instNeZeroSucc (@OfNat.ofNat.{0} Nat (nat_lit 98) (instOfNatNat (nat_lit 98))))))

@[reducible] noncomputable def ec27162_8072_1_1188 :
    Real :=
  ec27162_8072_1_33 ec27162_8072_1_1155

@[reducible] noncomputable def ec27162_8072_1_1190 :
    Real :=
  ec27162_8072_1_33 ec27162_8072_1_1125

@[reducible] noncomputable def ec27162_8072_1_1329 :
    Real → Real :=
  fun (B : Real) ↦ ec27162_8072_1_559 B ec27162_8072_1_1155

@[reducible] noncomputable def ec27162_8072_1_1343 :
    Real → Real :=
  fun (B : Real) ↦ ec27162_8072_1_409 B ec27162_8072_1_1188

@[reducible] noncomputable def ec27162_8072_1_1349 :
    Real → Real :=
  fun (B : Real) ↦ ec27162_8072_1_409 B ec27162_8072_1_1190

@[reducible] noncomputable def ec27162_8072_1_1486 :
    Real → Real → Real :=
  fun (H B : Real) ↦ ec27162_8072_1_1145 (ec27162_8072_1_1030 B) H

@[reducible] noncomputable def ec27162_8072_1_1493 :
    Real :=
  ec27162_8072_1_763 ec27162_8072_1_1125 ec27162_8072_1_233

@[reducible] noncomputable def ec27162_8072_1_1526 :
    Real → Real → Real :=
  fun (H B : Real) ↦ ec27162_8072_1_342 (ec27162_8072_1_1329 B) H

@[reducible] noncomputable def ec27162_8072_1_1527 :
    Real → Real → Real :=
  fun (H B : Real) ↦ Real.exp (ec27162_8072_1_1486 H B)

@[reducible] noncomputable def ec27162_8072_1_1535 :
    Real → Real → Real :=
  fun (H B : Real) ↦ Real.exp (ec27162_8072_1_1526 H B)

@[reducible] noncomputable def ec27162_8072_1_1544 :
    Real → Real → Real :=
  fun (H K : Real) ↦ ec27162_8072_1_342 ec27162_8072_1_1124 (ec27162_8072_1_788 H K)

@[reducible] noncomputable def ec27162_8072_1_1786 :
    Real → Real → Real :=
  fun (H B : Real) ↦ ec27162_8072_1_140 (@instHAdd.{0} Real Real.instAdd) ec27162_8072_1_276 (ec27162_8072_1_1535 H B)

@[reducible] noncomputable def ec27162_8072_1_2068 :
    Real → Real → Real :=
  fun (H B : Real) ↦ ec27162_8072_1_150 (@instHMul.{0} Real ec27162_8072_1_171) (ec27162_8072_1_1527 H B) ec27162_8072_1_1124

@[reducible] noncomputable def ec27162_8072_1_3555 :
    Real → Real → Real :=
  fun (H c : Real) ↦ ec27162_8072_1_789 H c

@[reducible] noncomputable def ec27162_8072_1_3604 :
    Real → Real → Real :=
  fun (H K : Real) ↦ ec27162_8072_1_769 H K

@[reducible] noncomputable def ec27162_8072_1_3606 :
    Int → Real :=
  fun (θ : Int) ↦ ec27162_8072_1_132 (ec27162_8072_1_74 θ)

@[reducible] noncomputable def ec27162_8072_1_3613 :
    Real → Real → Real :=
  fun (H B : Real) ↦ ec27162_8072_1_1526 H B

@[reducible] noncomputable def ec27162_8072_1_3762 :
    Real → Real → Real :=
  fun (H B : Real) ↦ ec27162_8072_1_3613 H B

@[reducible] noncomputable def ec27162_8072_1_3828 :
    Real → Real → Real :=
  fun (H c : Real) ↦ ec27162_8072_1_3555 H c

@[reducible] noncomputable def ec27162_8072_1_3957 :
    Real → Real → Real :=
  fun (H c : Real) ↦ ec27162_8072_1_3828 H c

@[reducible] noncomputable def ec27162_8072_1_4053 :
    Real → Real → Real :=
  fun (H T : Real) ↦ ec27162_8072_1_342 T H

@[reducible] noncomputable def ec27162_8072_1_4073 :
    Real → Real → Real :=
  fun (H B : Real) ↦ ec27162_8072_1_3762 H B

@[reducible] noncomputable def ec27162_8072_1_4134 :
    Real → Real → Real :=
  fun (H T : Real) ↦ Real.exp (ec27162_8072_1_4053 H T)

@[reducible] noncomputable def ec27162_8072_1_4181 :
    Real → Real → Real → Real :=
  fun (H T : Real) ↦ ec27162_8072_1_487 (ec27162_8072_1_4134 H T)

/-! ## Lift -/

@[reducible] noncomputable def ec27162_10641_1_0 :
    Semiring.{0} Real :=
  @Ring.toSemiring.{0} Real Real.instRing

@[reducible] noncomputable def ec27162_10641_1_1 :
    Nat → Nat :=
  Nat.mul (Nat.succ (nat_lit 819199))

@[reducible] noncomputable def ec27162_10641_1_9 :
    Nat → Nat :=
  Nat.mul (Nat.succ (nat_lit 99))

theorem ec27162_10641_1_11 :
    ∀ {f g : Real → Real}, @Eq.{1} (Real → Real) f g → ∀ (a : Real), @Eq.{1} Real (f a) (g a) :=
  @congrFun'.{1, 1} Real Real

theorem ec27162_10641_1_14 :
    ∀ {a₁ a₂ : Real} (f : Real → Prop), @Eq.{1} Real a₁ a₂ → @Eq.{1} Prop (f a₁) (f a₂) :=
  @congrArg.{1, 1} Real Prop

@[reducible] noncomputable def ec27162_10641_1_20 :
    Nat → Nat :=
  Nat.mul (Nat.succ (nat_lit 819174))

@[reducible] noncomputable def ec27162_10641_1_27 :
    Nat → Nat :=
  Nat.mul (Nat.succ (nat_lit 24))

@[reducible] noncomputable def ec27162_10641_1_33 :
    Nat → Nat :=
  Nat.mul (Nat.succ (nat_lit 49))

@[reducible] noncomputable def ec27162_10641_1_34 :
    Pow.{0, 0} Real Nat → HPow.{0, 0, 0} Real Nat Real :=
  @instHPow.{0, 0} Real Nat

@[reducible] noncomputable def ec27162_10641_1_36 :
    AddGroupWithOne.{0} Real :=
  @Ring.toAddGroupWithOne.{0} Real Real.instRing

@[reducible] noncomputable def ec27162_10641_1_45 :
    HPow.{0, 0, 0} Real Nat Real → Real → Nat → Real :=
  @HPow.hPow.{0, 0, 0} Real Nat Real

@[reducible] noncomputable def ec27162_10641_1_47 :
    HAdd.{0, 0, 0} Real Real Real → Real → Real → Real :=
  @HAdd.hAdd.{0, 0, 0} Real Real Real

@[reducible] noncomputable def ec27162_10641_1_49 :
    Nat → Real :=
  fun (L : Nat) ↦ @Nat.cast.{0} Real Real.instNatCast L

@[reducible] noncomputable def ec27162_10641_1_51 :
    HMul.{0, 0, 0} Real Real Real → Real → Real → Real :=
  @HMul.hMul.{0, 0, 0} Real Real Real

@[reducible] noncomputable def ec27162_10641_1_53 :
    NonAssocRing.{0} Real :=
  @NonAssocCommRing.toNonAssocRing.{0} Real (@CommRing.toNonAssocCommRing.{0} Real Real.commRing)

@[reducible] noncomputable def ec27162_10641_1_59 :
    Nat :=
  @OfNat.ofNat.{0} Nat (nat_lit 2) (instOfNatNat (nat_lit 2))

@[reducible] noncomputable def ec27162_10641_1_78 :
    Nat :=
  @OfNat.ofNat.{0} Nat (nat_lit 10) (instOfNatNat (nat_lit 10))

@[reducible] noncomputable def ec27162_10641_1_81 :
    Real :=
  @OfNat.ofNat.{0} Real (nat_lit 1) (@One.toOfNat1.{0} Real Real.instOne)

theorem ec27162_10641_1_104 :
    @MulPosMono.{0} Real (@Distrib.toMul.{0} Real (@instDistribOfSemiring.{0} Real ec27162_10641_1_0)) (@MulZeroClass.toZero.{0} Real (@instMulZeroClassOfSemiring.{0} Real ec27162_10641_1_0)) (@PartialOrder.toPreorder.{0} Real Real.partialOrder) :=
  @IsOrderedRing.toMulPosMono.{0} Real ec27162_10641_1_0 Real.partialOrder Real.instIsOrderedRing

theorem ec27162_10641_1_109 :
    ∀ (m n : Int), @Eq.{1} Real (@Int.cast.{0} Real (@AddGroupWithOne.toIntCast.{0} Real (@AddCommGroupWithOne.toAddGroupWithOne.{0} Real (@NonAssocRing.toAddCommGroupWithOne.{0} Real ec27162_10641_1_53))) (@HMul.hMul.{0, 0, 0} Int Int Int (@instHMul.{0} Int Int.instMul) m n)) (@HMul.hMul.{0, 0, 0} Real Real Real (@instHMul.{0} Real (@Distrib.toMul.{0} Real (@NonUnitalNonAssocSemiring.toDistrib.{0} Real (@NonUnitalNonAssocRing.toNonUnitalNonAssocSemiring.{0} Real (@NonAssocRing.toNonUnitalNonAssocRing.{0} Real ec27162_10641_1_53))))) (@Int.cast.{0} Real (@AddGroupWithOne.toIntCast.{0} Real (@AddCommGroupWithOne.toAddGroupWithOne.{0} Real (@NonAssocRing.toAddCommGroupWithOne.{0} Real ec27162_10641_1_53))) m) (@Int.cast.{0} Real (@AddGroupWithOne.toIntCast.{0} Real (@AddCommGroupWithOne.toAddGroupWithOne.{0} Real (@NonAssocRing.toAddCommGroupWithOne.{0} Real ec27162_10641_1_53))) n)) :=
  @Int.cast_mul.{0} Real ec27162_10641_1_53

@[reducible] noncomputable def ec27162_10641_1_110 :
    Real → Real → Real :=
  ec27162_10641_1_51 (@instHMul.{0} Real Real.instMul)

theorem ec27162_10641_1_119 :
    @PosMulMono.{0} Real (@Distrib.toMul.{0} Real (@instDistribOfSemiring.{0} Real ec27162_10641_1_0)) (@MulZeroClass.toZero.{0} Real (@instMulZeroClassOfSemiring.{0} Real ec27162_10641_1_0)) (@PartialOrder.toPreorder.{0} Real Real.partialOrder) :=
  @IsOrderedRing.toPosMulMono.{0} Real ec27162_10641_1_0 Real.partialOrder Real.instIsOrderedRing

@[reducible] noncomputable def ec27162_10641_1_120 :
    Preorder.{0} Real :=
  @PartialOrder.toPreorder.{0} Real (@SemilatticeInf.toPartialOrder.{0} Real (@Lattice.toSemilatticeInf.{0} Real Real.lattice))

@[reducible] noncomputable def ec27162_10641_1_125 :
    Int → Real :=
  @Int.cast.{0} Real (@AddGroupWithOne.toIntCast.{0} Real ec27162_10641_1_36)

@[reducible] noncomputable def ec27162_10641_1_132 :
    Int → Real :=
  fun (θ : Int) ↦ ec27162_10641_1_125 θ

@[reducible] noncomputable def ec27162_10641_1_149 :
    Real → Real → Real :=
  fun (B J : Real) ↦ ec27162_10641_1_110 B J

@[reducible] noncomputable def ec27162_10641_1_151 :
    Real → Real → Real :=
  fun (B K : Real) ↦ ec27162_10641_1_110 K B

@[reducible] noncomputable def ec27162_10641_1_178 :
    Real → Real → Real :=
  fun (B J : Real) ↦ Real.exp (ec27162_10641_1_149 B J)

@[reducible] noncomputable def ec27162_10641_1_235 :
    Real → Nat → Real :=
  ec27162_10641_1_45 (ec27162_10641_1_34 (@NPow.toPow.{0} Real (@Monoid.toNPow.{0} Real Real.instMonoid)))

@[reducible] noncomputable def ec27162_10641_1_314 :
    Real → Real → Real → Real :=
  fun (B J : Real) ↦ ec27162_10641_1_110 (ec27162_10641_1_178 B J)

@[reducible] noncomputable def ec27162_10641_1_324 :
    Real → Real :=
  fun (K : Real) ↦ ec27162_10641_1_235 K ec27162_10641_1_59

@[reducible] noncomputable def ec27162_10641_1_333 :
    Real :=
  @OfNat.ofNat.{0} Real (nat_lit 10) (@instOfNatAtLeastTwo.{0} Real (nat_lit 10) Real.instNatCast (@Nat.instAtLeastTwoHAddOfNat (@OfNat.ofNat.{0} Nat (nat_lit 9) (instOfNatNat (nat_lit 9))) (@Nat.instNeZeroSucc (@OfNat.ofNat.{0} Nat (nat_lit 8) (instOfNatNat (nat_lit 8))))))

@[reducible] noncomputable def ec27162_10641_1_366 :
    Real → Real → Nat → Real :=
  fun (B J : Real) (L : Nat) ↦ ec27162_10641_1_235 (ec27162_10641_1_178 B J) L

@[reducible] noncomputable def ec27162_10641_1_407 :
    Real → Real → Real :=
  fun (K J : Real) ↦ ec27162_10641_1_110 (ec27162_10641_1_324 K) J

@[reducible] noncomputable def ec27162_10641_1_413 :
    Real → Real → Real :=
  fun (K J : Real) ↦ Real.exp (ec27162_10641_1_407 K J)

@[reducible] noncomputable def ec27162_10641_1_432 :
    Real → Real → Real :=
  fun (B J : Real) ↦ ec27162_10641_1_314 B J (ec27162_10641_1_178 B J)

@[reducible] noncomputable def ec27162_10641_1_465 :
    Real → Real → Nat → Real → Real :=
  fun (B J : Real) (L : Nat) ↦ ec27162_10641_1_110 (ec27162_10641_1_366 B J L)

@[reducible] noncomputable def ec27162_10641_1_522 :
    Real :=
  ec27162_10641_1_235 ec27162_10641_1_333 ec27162_10641_1_78

@[reducible] noncomputable def ec27162_10641_1_561 :
    Real → Real → Nat → Real :=
  fun (B J : Real) (L : Nat) ↦ ec27162_10641_1_465 B J L (ec27162_10641_1_178 B J)

@[reducible] noncomputable def ec27162_10641_1_665 :
    Real → Real → Nat → Real :=
  fun (B J : Real) (L : Nat) ↦ ec27162_10641_1_110 (ec27162_10641_1_561 B J L) (ec27162_10641_1_178 B J)

@[reducible] noncomputable def ec27162_10641_1_762 :
    Real → Real → Nat → Real :=
  fun (B J : Real) (L : Nat) ↦ ec27162_10641_1_47 (@instHAdd.{0} Real Real.instAdd) (ec27162_10641_1_432 B J) (ec27162_10641_1_665 B J L)

end OAI.NumberTheory.EffectiveVojta.Jacobian.Gluing.Preparation
end
end

section
-- module Solutions.OAIQ844VE.EffectiveVojta_Jacobian_SingleTargetGluing
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

/-!
# Single-target gluing

We choose the scales explicitly so the short-row construction and subsequent
correction turn any seed into a witness of `Obstruction.JetAgreement`.
-/

namespace OAI.NumberTheory.EffectiveVojta.Jacobian
open Gluing
open Real (exp)

@[reducible] noncomputable def ec30303_784_1_0 :
    OfNat.{0} Real (nat_lit 0) → Real :=
  @OfNat.ofNat.{0} Real (nat_lit 0)

@[reducible] noncomputable def ec30303_784_1_8 :
    Nat → Real → Real :=
  @Nat.iterate.{1} Real Real.exp

@[reducible] noncomputable def ec30303_784_1_11 :
    OfNat.{0} Real (nat_lit 10) → Real :=
  @OfNat.ofNat.{0} Real (nat_lit 10)

theorem ec30303_784_1_12 :
    ∀ {a : Real}, @LE.le.{0} Real (@Preorder.toLE.{0} Real Real.instPreorder) a a :=
  @le_rfl.{0} Real Real.instPreorder

@[reducible] noncomputable def ec30303_784_1_13 :
    Nat.AtLeastTwo (nat_lit 10) → OfNat.{0} Real (nat_lit 10) :=
  @instOfNatAtLeastTwo.{0} Real (nat_lit 10) Real.instNatCast

@[reducible] noncomputable def ec30303_784_1_16 :
    Nat :=
  @OfNat.ofNat.{0} Nat (nat_lit 21) (instOfNatNat (nat_lit 21))

@[reducible] noncomputable def ec30303_784_1_17 :
    Nat :=
  @OfNat.ofNat.{0} Nat (nat_lit 10) (instOfNatNat (nat_lit 10))

@[reducible] noncomputable def ec30303_784_1_19 :
    Nat :=
  @OfNat.ofNat.{0} Nat (nat_lit 1) (instOfNatNat (nat_lit 1))

@[reducible] noncomputable def ec30303_784_1_22 :
    Nat :=
  @OfNat.ofNat.{0} Nat (nat_lit 9) (instOfNatNat (nat_lit 9))

@[reducible] noncomputable def ec30303_784_1_24 :
    Nat :=
  @OfNat.ofNat.{0} Nat (nat_lit 5) (instOfNatNat (nat_lit 5))

@[reducible] noncomputable def ec30303_784_1_27 :
    Real :=
  @OfNat.ofNat.{0} Real (nat_lit 1) (@One.toOfNat1.{0} Real Real.instOne)

@[reducible] noncomputable def ec30303_784_1_30 :
    Real → Real → Real :=
  @HAdd.hAdd.{0, 0, 0} Real Real Real (@instHAdd.{0} Real Real.instAdd)

@[reducible] noncomputable def ec30303_784_1_43 :
    Real → Real :=
  ec30303_784_1_8 ec30303_784_1_22

@[reducible] noncomputable def ec30303_784_1_46 :
    Real → Real :=
  ec30303_784_1_8 ec30303_784_1_16

@[reducible] noncomputable def ec30303_784_1_48 :
    Real :=
  ec30303_784_1_11 (ec30303_784_1_13 (show Nat.AtLeastTwo (@HAdd.hAdd.{0, 0, 0} Nat Nat Nat (@instHAdd.{0} Nat instAddNat) (@OfNat.ofNat.{0} Nat (nat_lit 9) (instOfNatNat (nat_lit 9))) (@OfNat.ofNat.{0} Nat (nat_lit 1) (instOfNatNat (nat_lit 1)))) from inferInstance))

@[reducible] noncomputable def ec30303_784_1_64 :
    Decidable (@LE.le.{0} Nat instLENat ec30303_784_1_24 ec30303_784_1_22) :=
  Nat.decLe ec30303_784_1_24 ec30303_784_1_22

@[reducible] noncomputable def ec30303_784_1_65 :
    Decidable (@LE.le.{0} Nat instLENat ec30303_784_1_19 ec30303_784_1_22) :=
  Nat.decLe ec30303_784_1_19 ec30303_784_1_22

@[reducible] noncomputable def ec30303_784_1_69 :
    Real → Nat → Real :=
  @HPow.hPow.{0, 0, 0} Real Nat Real (@instHPow.{0, 0} Real Nat (@NPow.toPow.{0} Real (@Monoid.toNPow.{0} Real Real.instMonoid)))

@[reducible] noncomputable def ec30303_784_1_99 :
    Real :=
  @OfNat.ofNat.{0} Real (nat_lit 100) (@instOfNatAtLeastTwo.{0} Real (nat_lit 100) Real.instNatCast (@Nat.instAtLeastTwoHAddOfNat (@OfNat.ofNat.{0} Nat (nat_lit 99) (instOfNatNat (nat_lit 99))) (@Nat.instNeZeroSucc (@OfNat.ofNat.{0} Nat (nat_lit 98) (instOfNatNat (nat_lit 98))))))

@[reducible] noncomputable def ec30303_784_1_120 :
    Real :=
  @Inv.inv.{0} Real Real.instInv ec30303_784_1_99

@[reducible] noncomputable def ec30303_784_1_134 :
    Real :=
  ec30303_784_1_69 ec30303_784_1_48 ec30303_784_1_17

@[reducible] noncomputable def ec30303_784_1_217 :
    Real → Real → Real :=
  fun (A c : Real) ↦ ec30303_784_1_30 A c

@[reducible] noncomputable def ec30303_784_1_222 :
    Real → Real → Real :=
  fun (A c : Real) ↦ ec30303_784_1_43 (ec30303_784_1_217 A c)

@[reducible] noncomputable def ec30303_784_1_228 :
    Real → Real → Real :=
  fun (A c : Real) ↦ ec30303_784_1_46 (ec30303_784_1_222 A c)

end OAI.NumberTheory.EffectiveVojta.Jacobian
end


