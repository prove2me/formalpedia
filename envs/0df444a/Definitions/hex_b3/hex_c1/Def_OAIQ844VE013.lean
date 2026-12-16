-- Prove2me | Definitions.hex_b3.hex_c1.Def_OAIQ844VE013
-- name    : OAIQ844VE013
-- status  : Definition
-- author  : @dbenbenn
-- created : 2026-12-16T16:47:05.053483+00:00
-- url     : https://prove2.me/theorems/b3c15781-0263-5d07-9f73-4e0bbe44db87
-- title:
--   Definitions bundle OAIQ844VE013 of the split of OpenAI, Vojta's conjecture and strong Bombieri-Lang
-- statement:
--   A definitions bundle of the split of OpenAI's proof of `OAI.NumberTheory.EffectiveVojta.Solvers.solve_correct`, `OAI.NumberTheory.EffectiveVojta.Solvers.prescribed_correct` and `OAI.NumberTheory.EffectiveVojta.Solvers.coverage`, carved from OpenAI's openai/math development (OpenAI, *Vojta's conjecture and strong Bombieri-Lang*, OpenAI Math Release, December 11, 2026, result family 383, [github.com/openai/math](https://github.com/openai/math) at commit 0a7d702, Apache License 2.0) and ported to Lean 4.33.1 and Mathlib 0df444a. The declarations and their proofs are OpenAI's.
--
--   **Contents.** It holds 609 declarations of OpenAI's Lean: 388 definitions and 221 theorems. The definitions and types are `OAI.NumberTheory.EffectiveVojta.Jacobian.Gluing.Augmented.ec73929_3569_1_10`, `OAI.NumberTheory.EffectiveVojta.Jacobian.Gluing.Augmented.ec73929_3569_1_117`, `OAI.NumberTheory.EffectiveVojta.Jacobian.Gluing.Augmented.ec73929_3569_1_125`, `OAI.NumberTheory.EffectiveVojta.Jacobian.Gluing.Augmented.ec73929_3569_1_13`, `OAI.NumberTheory.EffectiveVojta.Jacobian.Gluing.Augmented.ec73929_3569_1_28`, `OAI.NumberTheory.EffectiveVojta.Jacobian.Gluing.Augmented.ec73929_3569_1_32`, `OAI.NumberTheory.EffectiveVojta.Jacobian.Gluing.Augmented.ec73929_3569_1_33`, `OAI.NumberTheory.EffectiveVojta.Jacobian.Gluing.Augmented.ec73929_3569_1_5`, `OAI.NumberTheory.EffectiveVojta.Jacobian.Gluing.Augmented.ec73929_3569_1_94`, `OAI.NumberTheory.EffectiveVojta.Jacobian.Gluing.Augmented.ec73929_4268_1_103`, `OAI.NumberTheory.EffectiveVojta.Jacobian.Gluing.Augmented.ec73929_4268_1_127`, `OAI.NumberTheory.EffectiveVojta.Jacobian.Gluing.Augmented.ec73929_4268_1_129`, `OAI.NumberTheory.EffectiveVojta.Jacobian.Gluing.Augmented.ec73929_4268_1_13`, `OAI.NumberTheory.EffectiveVojta.Jacobian.Gluing.Augmented.ec73929_4268_1_160`, `OAI.NumberTheory.EffectiveVojta.Jacobian.Gluing.Augmented.ec73929_4268_1_168`, `OAI.NumberTheory.EffectiveVojta.Jacobian.Gluing.Augmented.ec73929_4268_1_20`, `OAI.NumberTheory.EffectiveVojta.Jacobian.Gluing.Augmented.ec73929_4268_1_27`, `OAI.NumberTheory.EffectiveVojta.Jacobian.Gluing.Augmented.ec73929_4268_1_30`, `OAI.NumberTheory.EffectiveVojta.Jacobian.Gluing.Augmented.ec73929_4268_1_32`, `OAI.NumberTheory.EffectiveVojta.Jacobian.Gluing.Augmented.ec73929_4268_1_34`, `OAI.NumberTheory.EffectiveVojta.Jacobian.Gluing.Augmented.ec73929_4268_1_35`, `OAI.NumberTheory.EffectiveVojta.Jacobian.Gluing.Augmented.ec73929_4268_1_45`, `OAI.NumberTheory.EffectiveVojta.Jacobian.Gluing.Augmented.ec73929_4268_1_48`, `OAI.NumberTheory.EffectiveVojta.Jacobian.Gluing.Augmented.ec73929_4268_1_55`, `OAI.NumberTheory.EffectiveVojta.Jacobian.Gluing.Augmented.ec73929_4268_1_59`, `OAI.NumberTheory.EffectiveVojta.Jacobian.Gluing.Augmented.ec73929_4268_1_60`, `OAI.NumberTheory.EffectiveVojta.Jacobian.Gluing.Augmented.ec73929_4268_1_71`, `OAI.NumberTheory.EffectiveVojta.Jacobian.Gluing.Augmented.ec73929_4268_1_75`, `OAI.NumberTheory.EffectiveVojta.Jacobian.Gluing.Augmented.ec73929_4268_1_76`, `OAI.NumberTheory.EffectiveVojta.Jacobian.Gluing.Augmented.ec73929_4268_1_8`, `OAI.NumberTheory.EffectiveVojta.Jacobian.Gluing.Augmented.ec73929_4268_1_83`, `OAI.NumberTheory.EffectiveVojta.Jacobian.Gluing.Augmented.ec73929_4268_1_97`, `OAI.NumberTheory.EffectiveVojta.Jacobian.Gluing.Augmented.ec73929_4268_1_98`, `OAI.NumberTheory.EffectiveVojta.Jacobian.Gluing.Augmented.ec73929_4665_1_1`, `OAI.NumberTheory.EffectiveVojta.Jacobian.Gluing.Augmented.ec73929_4665_1_15`, `OAI.NumberTheory.EffectiveVojta.Jacobian.Gluing.Augmented.ec73929_4665_1_19`, `OAI.NumberTheory.EffectiveVojta.Jacobian.Gluing.Augmented.ec73929_4665_1_25`, `OAI.NumberTheory.EffectiveVojta.Jacobian.Gluing.Augmented.ec73929_4665_1_27`, `OAI.NumberTheory.EffectiveVojta.Jacobian.Gluing.Augmented.ec73929_4665_1_3`, `OAI.NumberTheory.EffectiveVojta.Jacobian.Gluing.Augmented.ec73929_4665_1_42` and 348 more.
--
--   **Sources.** They come from these modules of lean/OAI/NumberTheory, in whole or in part: [`EffectiveVojta_Jacobian_GluingCorrection`](https://github.com/openai/math/blob/0a7d702ba75db81ba09de7600adeefcd637588c1/lean/OAI/NumberTheory/EffectiveVojta/Jacobian/GluingCorrection.lean), [`EffectiveVojta_Jacobian_ShortRows`](https://github.com/openai/math/blob/0a7d702ba75db81ba09de7600adeefcd637588c1/lean/OAI/NumberTheory/EffectiveVojta/Jacobian/ShortRows.lean), [`EffectiveVojta_Obstruction_TransportParameters`](https://github.com/openai/math/blob/0a7d702ba75db81ba09de7600adeefcd637588c1/lean/OAI/NumberTheory/EffectiveVojta/Obstruction/TransportParameters.lean).
--
--   **Imports.** It imports no bundle or statement, only Mathlib.
--
--   **Imported by** (directly, in this split): the bundles `OAIQ844VE036`, `OAIQ844VE037` and `OAIQ844VE038`.
-- source:
--   OpenAI, Vojta's conjecture and strong Bombieri-Lang, OpenAI Math Release, December 11, 2026, https://github.com/openai/math (result family 383; paper: https://github.com/openai/math/blob/0a7d702ba75db81ba09de7600adeefcd637588c1/preprints/Vojtas-conjecture-and-strong-Bombieri-Lang-December-11-2026/paper.pdf; Apache License 2.0); definitions carved from lean/OAI/NumberTheory at commit 0a7d702

import Lean
import Mathlib.Algebra.BigOperators.Fin
import Mathlib.Algebra.Field.ZMod
import Mathlib.Algebra.Group.Pointwise.Set.Basic
import Mathlib.Algebra.Group.Pointwise.Set.ListOfFn
import Mathlib.Algebra.Module.ZLattice.Basic
import Mathlib.Algebra.MvPolynomial.Basic
import Mathlib.Algebra.MvPolynomial.CommRing
import Mathlib.Algebra.MvPolynomial.Degrees
import Mathlib.Algebra.MvPolynomial.Division
import Mathlib.Algebra.MvPolynomial.Equiv
import Mathlib.Algebra.MvPolynomial.Eval
import Mathlib.Algebra.MvPolynomial.Monad
import Mathlib.Algebra.Order.Archimedean.Real.Basic
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Algebra.Order.BigOperators.Ring.Finset
import Mathlib.Algebra.Polynomial.Taylor
import Mathlib.Algebra.Ring.TransferInstance
import Mathlib.Analysis.CStarAlgebra.ContinuousFunctionalCalculus.Order
import Mathlib.Analysis.CStarAlgebra.ContinuousFunctionalCalculus.Range
import Mathlib.Analysis.CStarAlgebra.GelfandNaimarkSegal
import Mathlib.Analysis.CStarAlgebra.Hom
import Mathlib.Analysis.Complex.Circle
import Mathlib.Analysis.Complex.ExponentialBounds
import Mathlib.Analysis.Distribution.SchwartzSpace.Basic
import Mathlib.Analysis.InnerProductSpace.Dual
import Mathlib.Analysis.InnerProductSpace.PiL2
import Mathlib.Analysis.InnerProductSpace.Positive
import Mathlib.Analysis.InnerProductSpace.StarOrder
import Mathlib.Analysis.Matrix.Order
import Mathlib.Analysis.Normed.Algebra.Spectrum
import Mathlib.Analysis.Normed.Ring.Basic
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
import Mathlib.Data.Matrix.Basic
import Mathlib.Data.Matrix.ColumnRowPartitioned
import Mathlib.Data.Matrix.Mul
import Mathlib.Data.Nat.Squarefree
import Mathlib.Data.Real.Basic
import Mathlib.Data.Sym.Card
import Mathlib.Data.ZMod.Basic
import Mathlib.FieldTheory.Perfect
import Mathlib.Geometry.Manifold.IsManifold.Basic
import Mathlib.GroupTheory.FreeGroup.Basic
import Mathlib.LinearAlgebra.Dimension.Finrank
import Mathlib.LinearAlgebra.Matrix.Block
import Mathlib.LinearAlgebra.Matrix.Determinant.Basic
import Mathlib.LinearAlgebra.Matrix.GeneralLinearGroup.Defs
import Mathlib.LinearAlgebra.Matrix.Gershgorin
import Mathlib.LinearAlgebra.Matrix.Kronecker
import Mathlib.LinearAlgebra.Matrix.Rank
import Mathlib.LinearAlgebra.Matrix.ToLin
import Mathlib.LinearAlgebra.Matrix.Transvection
import Mathlib.LinearAlgebra.TensorProduct.Basic
import Mathlib.Logic.Equiv.Fintype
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
import Mathlib.RingTheory.MvPolynomial.Basic
import Mathlib.RingTheory.Nilpotent.Basic
import Mathlib.RingTheory.WittVector.Identities
import Mathlib.RingTheory.WittVector.Teichmuller
import Mathlib.RingTheory.WittVector.Truncated
import Mathlib.Tactic.DeriveFintype
import Mathlib.Tactic.GCongr
import Mathlib.Topology.Algebra.LinearMapCompletion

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
@[reducible] noncomputable def ec73929_3569_1_5 :
    Nat → Nat :=
  Nat.mul (Nat.succ (nat_lit 127))

omit [Fact p.Prime] in
theorem ec73929_3569_1_6 :
    ∀ (a b c : Real), @Eq.{1} Real (@HMul.hMul.{0, 0, 0} Real Real Real (@instHMul.{0} Real (@Semigroup.toMul.{0} Real Real.instSemigroup)) (@HMul.hMul.{0, 0, 0} Real Real Real (@instHMul.{0} Real (@Semigroup.toMul.{0} Real Real.instSemigroup)) a b) c) (@HMul.hMul.{0, 0, 0} Real Real Real (@instHMul.{0} Real (@Semigroup.toMul.{0} Real Real.instSemigroup)) a (@HMul.hMul.{0, 0, 0} Real Real Real (@instHMul.{0} Real (@Semigroup.toMul.{0} Real Real.instSemigroup)) b c)) :=
  @mul_assoc.{0} Real Real.instSemigroup

omit [Fact p.Prime] in
@[reducible] noncomputable def ec73929_3569_1_10 :
    Preorder.{0} Real :=
  @PartialOrder.toPreorder.{0} Real Real.partialOrder

omit [Fact p.Prime] in
theorem ec73929_3569_1_11 :
    ∀ {a₁ a₂ : Real} (f : Real → Prop), @Eq.{1} Real a₁ a₂ → @Eq.{1} Prop (f a₁) (f a₂) :=
  @congrArg.{1, 1} Real Prop

omit [Fact p.Prime] in
@[reducible] noncomputable def ec73929_3569_1_13 :
    Nat → Nat :=
  Nat.mul (Nat.succ (nat_lit 4121))

omit [Fact p.Prime] in
theorem ec73929_3569_1_21 :
    ∀ (K b c : Real), @Eq.{1} Real (@HMul.hMul.{0, 0, 0} Real Real Real (@instHMul.{0} Real (@Semigroup.toMul.{0} Real Real.instSemigroup)) (@HMul.hMul.{0, 0, 0} Real Real Real (@instHMul.{0} Real (@Semigroup.toMul.{0} Real Real.instSemigroup)) K b) c) (@HMul.hMul.{0, 0, 0} Real Real Real (@instHMul.{0} Real (@Semigroup.toMul.{0} Real Real.instSemigroup)) K (@HMul.hMul.{0, 0, 0} Real Real Real (@instHMul.{0} Real (@Semigroup.toMul.{0} Real Real.instSemigroup)) b c)) :=
  fun (K : Real) ↦ ec73929_3569_1_6 K

omit [Fact p.Prime] in
@[reducible] noncomputable def ec73929_3569_1_28 :
    (p : Nat) → CommSemiring.{0} (ZMod p) :=
  fun (p : Nat) ↦ @CommRing.toCommSemiring.{0} (ZMod p) (ZMod.commRing p)

omit [Fact p.Prime] in
@[reducible] noncomputable def ec73929_3569_1_32 :
    (p : Nat) → {M : Type} → (inst : CommSemiring.{0} (ZMod p)) → (inst_1 : Semiring.{0} (ZMod p)) → @Algebra.{0, 0} (ZMod p) (ZMod p) inst inst_1 → (inst_3 : AddMonoid.{0} M) → @Algebra.{0, 0} (ZMod p) (@AddMonoidAlgebra.{0, 0} (ZMod p) M inst_1) inst (@AddMonoidAlgebra.semiring.{0, 0} (ZMod p) M inst_1 inst_3) :=
  fun (p : Nat) ↦ @AddMonoidAlgebra.algebra.{0, 0, 0} (ZMod p) (ZMod p)

omit [Fact p.Prime] in
@[reducible] noncomputable def ec73929_3569_1_33 :
    Nat :=
  @OfNat.ofNat.{0} Nat (nat_lit 3) (instOfNatNat (nat_lit 3))

omit [Fact p.Prime] in
theorem ec73929_3569_1_66 :
    ∀ (a b c : Real), @Eq.{1} Real (@HMul.hMul.{0, 0, 0} Real Real Real (@instHMul.{0} Real Real.instMul) (@HAdd.hAdd.{0, 0, 0} Real Real Real (@instHAdd.{0} Real Real.instAdd) a b) c) (@HAdd.hAdd.{0, 0, 0} Real Real Real (@instHAdd.{0} Real Real.instAdd) (@HMul.hMul.{0, 0, 0} Real Real Real (@instHMul.{0} Real Real.instMul) a c) (@HMul.hMul.{0, 0, 0} Real Real Real (@instHMul.{0} Real Real.instMul) b c)) :=
  @add_mul.{0} Real Real.instMul Real.instAdd (@Distrib.rightDistribClass.{0} Real (@instDistribOfSemiring.{0} Real Real.semiring))

omit [Fact p.Prime] in
@[reducible] noncomputable def ec73929_3569_1_94 :
    Real → Nat → Real :=
  @HPow.hPow.{0, 0, 0} Real Nat Real (@instHPow.{0, 0} Real Nat (@NPow.toPow.{0} Real (@Monoid.toNPow.{0} Real Real.instMonoid)))

omit [Fact p.Prime] in
@[reducible] noncomputable def ec73929_3569_1_117 :
    Real → Real :=
  fun (B : Real) ↦ ec73929_3569_1_94 B ec73929_3569_1_33

omit [Fact p.Prime] in
@[reducible] noncomputable def ec73929_3569_1_125 :
    Real :=
  @OfNat.ofNat.{0} Real (nat_lit 10) (@instOfNatAtLeastTwo.{0} Real (nat_lit 10) Real.instNatCast (@Nat.instAtLeastTwoHAddOfNat (@OfNat.ofNat.{0} Nat (nat_lit 9) (instOfNatNat (nat_lit 9))) (@Nat.instNeZeroSucc (@OfNat.ofNat.{0} Nat (nat_lit 8) (instOfNatNat (nat_lit 8))))))

omit [Fact p.Prime] in
@[reducible] noncomputable def ec73929_4268_1_8 :
    (p : Nat) → {M : Type} → (inst : Semiring.{0} (ZMod p)) → AddMonoid.{0} M → Semiring.{0} (@AddMonoidAlgebra.{0, 0} (ZMod p) M inst) :=
  fun (p : Nat) ↦ @AddMonoidAlgebra.semiring.{0, 0} (ZMod p)

omit [Fact p.Prime] in
@[reducible] noncomputable def ec73929_4268_1_13 :
    Zero.{0} Nat :=
  @MulZeroClass.toZero.{0} Nat Nat.instMulZeroClass

omit [Fact p.Prime] in
@[reducible] noncomputable def ec73929_4268_1_20 :
    HMul.{0, 0, 0} Real Real Real → Real → Real → Real :=
  @HMul.hMul.{0, 0, 0} Real Real Real

omit [Fact p.Prime] in
@[reducible] noncomputable def ec73929_4268_1_27 :
    Nat :=
  @OfNat.ofNat.{0} Nat (nat_lit 10) (instOfNatNat (nat_lit 10))

omit [Fact p.Prime] in
@[reducible] noncomputable def ec73929_4268_1_30 :
    Nat :=
  @OfNat.ofNat.{0} Nat (nat_lit 2) (instOfNatNat (nat_lit 2))

omit [Fact p.Prime] in
@[reducible] noncomputable def ec73929_4268_1_32 :
    Nat :=
  @OfNat.ofNat.{0} Nat (nat_lit 3) (instOfNatNat (nat_lit 3))

omit [Fact p.Prime] in
@[reducible] noncomputable def ec73929_4268_1_34 :
    (p : Nat) → {M : Type} → (inst : CommSemiring.{0} (ZMod p)) → (inst_1 : Semiring.{0} (ZMod p)) → @Algebra.{0, 0} (ZMod p) (ZMod p) inst inst_1 → (inst_3 : AddMonoid.{0} M) → @Algebra.{0, 0} (ZMod p) (@AddMonoidAlgebra.{0, 0} (ZMod p) M inst_1) inst (@AddMonoidAlgebra.semiring.{0, 0} (ZMod p) M inst_1 inst_3) :=
  fun (p : Nat) ↦ @AddMonoidAlgebra.algebra.{0, 0, 0} (ZMod p) (ZMod p)

omit [Fact p.Prime] in
@[reducible] noncomputable def ec73929_4268_1_35 :
    Real :=
  @OfNat.ofNat.{0} Real (nat_lit 1) (@One.toOfNat1.{0} Real Real.instOne)

omit [Fact p.Prime] in
@[reducible] noncomputable def ec73929_4268_1_45 :
    Real → Real → Real :=
  ec73929_4268_1_20 (@instHMul.{0} Real Real.instMul)

omit [Fact p.Prime] in
@[reducible] noncomputable def ec73929_4268_1_48 :
    Real → Real → Real :=
  fun (B : Real) ↦ ec73929_4268_1_45 B

omit [Fact p.Prime] in
@[reducible] noncomputable def ec73929_4268_1_55 :
    (p : Nat) → Fact (Nat.Prime p) → CommSemiring.{0} (ZMod p) :=
  fun (p : Nat) (ec_h0 : Fact (Nat.Prime p)) ↦ @Semifield.toCommSemiring.{0} (ZMod p) (@Field.toSemifield.{0} (ZMod p) (@ZMod.instField p ec_h0))

omit [Fact p.Prime] in
@[reducible] noncomputable def ec73929_4268_1_59 :
    Real → Real → Real :=
  ec73929_4268_1_20 (@instHMul.{0} Real (@Semigroup.toMul.{0} Real Real.instSemigroup))

omit [Fact p.Prime] in
@[reducible] noncomputable def ec73929_4268_1_60 :
    Real → Real → Real :=
  fun (B : Real) ↦ ec73929_4268_1_59 B

omit [Fact p.Prime] in
@[reducible] noncomputable def ec73929_4268_1_71 :
    (p : Nat) → (ec_h0 : Fact (Nat.Prime p)) → @Algebra.{0, 0} (ZMod p) (ZMod p) (ec73929_4268_1_55 p ec_h0) (@CommSemiring.toSemiring.{0} (ZMod p) (ec73929_4268_1_55 p ec_h0)) :=
  fun (p : Nat) (ec_h0 : Fact (Nat.Prime p)) ↦ @Algebra.id.{0} (ZMod p) (ec73929_4268_1_55 p ec_h0)

omit [Fact p.Prime] in
@[reducible] noncomputable def ec73929_4268_1_75 :
    (p : Nat) → Fact (Nat.Prime p) → Semiring.{0} (ZMod p) :=
  fun (p : Nat) (ec_h0 : Fact (Nat.Prime p)) ↦ @CommSemiring.toSemiring.{0} (ZMod p) (ec73929_4268_1_55 p ec_h0)

omit [Fact p.Prime] in
@[reducible] noncomputable def ec73929_4268_1_76 :
    Real → Nat → Real :=
  @HPow.hPow.{0, 0, 0} Real Nat Real (@instHPow.{0, 0} Real Nat (@NPow.toPow.{0} Real (@Monoid.toNPow.{0} Real Real.instMonoid)))

omit [Fact p.Prime] in
@[reducible] noncomputable def ec73929_4268_1_83 :
    Real → Nat → Real :=
  fun (B : Real) ↦ ec73929_4268_1_76 B

omit [Fact p.Prime] in
@[reducible] noncomputable def ec73929_4268_1_97 :
    Real → Real :=
  fun (B : Real) ↦ ec73929_4268_1_83 B ec73929_4268_1_32

omit [Fact p.Prime] in
@[reducible] noncomputable def ec73929_4268_1_98 :
    Real → Real :=
  fun (B : Real) ↦ ec73929_4268_1_83 B ec73929_4268_1_30

omit [Fact p.Prime] in
@[reducible] noncomputable def ec73929_4268_1_103 :
    Real :=
  @OfNat.ofNat.{0} Real (nat_lit 10) (@instOfNatAtLeastTwo.{0} Real (nat_lit 10) Real.instNatCast (@Nat.instAtLeastTwoHAddOfNat (@OfNat.ofNat.{0} Nat (nat_lit 9) (instOfNatNat (nat_lit 9))) (@Nat.instNeZeroSucc (@OfNat.ofNat.{0} Nat (nat_lit 8) (instOfNatNat (nat_lit 8))))))

omit [Fact p.Prime] in
@[reducible] noncomputable def ec73929_4268_1_127 :
    Real → Real → Real :=
  fun (B K : Real) ↦ ec73929_4268_1_45 (ec73929_4268_1_97 B) K

omit [Fact p.Prime] in
@[reducible] noncomputable def ec73929_4268_1_129 :
    Real → Real → Real :=
  fun (B K : Real) ↦ ec73929_4268_1_45 K (ec73929_4268_1_98 B)

omit [Fact p.Prime] in
@[reducible] noncomputable def ec73929_4268_1_160 :
    Real → Real → Real :=
  fun (B K : Real) ↦ @HAdd.hAdd.{0, 0, 0} Real Real Real (@instHAdd.{0} Real Real.instAdd) (ec73929_4268_1_129 B K) B

omit [Fact p.Prime] in
@[reducible] noncomputable def ec73929_4268_1_168 :
    Real :=
  ec73929_4268_1_76 ec73929_4268_1_103 ec73929_4268_1_27

omit [Fact p.Prime] in
@[reducible] noncomputable def ec73929_4665_1_1 :
    Nat → Nat :=
  Nat.mul (Nat.succ (nat_lit 63))

omit [Fact p.Prime] in
@[reducible] noncomputable def ec73929_4665_1_3 :
    AddZeroClass.{0} Nat :=
  @AddMonoid.toAddZeroClass.{0} Nat Nat.instAddMonoid

omit [Fact p.Prime] in
@[reducible] noncomputable def ec73929_4665_1_5 :
    Zero.{0} Nat :=
  @MulZeroClass.toZero.{0} Nat Nat.instMulZeroClass

omit [Fact p.Prime] in
@[reducible] noncomputable def ec73929_4665_1_7 :
    Nat → Nat :=
  Nat.mul (Nat.succ (nat_lit 127))

omit [Fact p.Prime] in
@[reducible] noncomputable def ec73929_4665_1_8 :
    Nat → Nat :=
  Nat.mul (Nat.succ (nat_lit 4185))

omit [Fact p.Prime] in
@[reducible] noncomputable def ec73929_4665_1_15 :
    Nat :=
  @OfNat.ofNat.{0} Nat (nat_lit 10) (instOfNatNat (nat_lit 10))

omit [Fact p.Prime] in
@[reducible] noncomputable def ec73929_4665_1_19 :
    Nat :=
  @OfNat.ofNat.{0} Nat (nat_lit 3) (instOfNatNat (nat_lit 3))

omit [Fact p.Prime] in
@[reducible] noncomputable def ec73929_4665_1_25 :
    Real :=
  @OfNat.ofNat.{0} Real (nat_lit 1) (@One.toOfNat1.{0} Real Real.instOne)

omit [Fact p.Prime] in
@[reducible] noncomputable def ec73929_4665_1_27 :
    Real → Real → Real :=
  @HMul.hMul.{0, 0, 0} Real Real Real (@instHMul.{0} Real Real.instMul)

omit [Fact p.Prime] in
@[reducible] noncomputable def ec73929_4665_1_42 :
    (p : Nat) → Fact (Nat.Prime p) → CommSemiring.{0} (ZMod p) :=
  fun (p : Nat) (ec_h0 : Fact (Nat.Prime p)) ↦ @Semifield.toCommSemiring.{0} (ZMod p) (@Field.toSemifield.{0} (ZMod p) (@ZMod.instField p ec_h0))

omit [Fact p.Prime] in
@[reducible] noncomputable def ec73929_4665_1_49 :
    Real → Nat → Real :=
  @HPow.hPow.{0, 0, 0} Real Nat Real (@instHPow.{0, 0} Real Nat (@NPow.toPow.{0} Real (@Monoid.toNPow.{0} Real Real.instMonoid)))

omit [Fact p.Prime] in
@[reducible] noncomputable def ec73929_4665_1_55 :
    Real → Real :=
  fun (B : Real) ↦ ec73929_4665_1_49 B ec73929_4665_1_19

omit [Fact p.Prime] in
@[reducible] noncomputable def ec73929_4665_1_59 :
    Real :=
  @OfNat.ofNat.{0} Real (nat_lit 10) (@instOfNatAtLeastTwo.{0} Real (nat_lit 10) Real.instNatCast (@Nat.instAtLeastTwoHAddOfNat (@OfNat.ofNat.{0} Nat (nat_lit 9) (instOfNatNat (nat_lit 9))) (@Nat.instNeZeroSucc (@OfNat.ofNat.{0} Nat (nat_lit 8) (instOfNatNat (nat_lit 8))))))

omit [Fact p.Prime] in
@[reducible] noncomputable def ec73929_4665_1_92 :
    Real :=
  ec73929_4665_1_49 ec73929_4665_1_59 ec73929_4665_1_15

end

omit [Fact p.Prime] in
theorem ec73929_4902_1_1 :
    ∀ (b : Real), @Eq.{1} Real (@HAdd.hAdd.{0, 0, 0} Real Real Real (@instHAdd.{0} Real (@Distrib.toAdd.{0} Real (@instDistribOfSemiring.{0} Real (@CommSemiring.toSemiring.{0} Real Real.instCommSemiring)))) (@OfNat.ofNat.{0} Real (nat_lit 0) (@Zero.toOfNat0.{0} Real (@MulZeroClass.toZero.{0} Real (@instMulZeroClassOfSemiring.{0} Real (@CommSemiring.toSemiring.{0} Real Real.instCommSemiring))))) b) b :=
  @Mathlib.Tactic.Ring.Common.add_pf_zero_add.{0} Real Real.instCommSemiring

omit [Fact p.Prime] in
@[reducible] noncomputable def ec73929_4902_1_2 :
    OfNat.{0} Nat (nat_lit 0) → Nat :=
  @OfNat.ofNat.{0} Nat (nat_lit 0)

omit [Fact p.Prime] in
theorem ec73929_4902_1_4 :
    ∀ {a b₃ c : Real} (b₁ : Real) (b₂ : Nat), @Eq.{1} Real (@HMul.hMul.{0, 0, 0} Real Real Real (@instHMul.{0} Real (@Distrib.toMul.{0} Real (@instDistribOfSemiring.{0} Real (@CommSemiring.toSemiring.{0} Real Real.instCommSemiring)))) a b₃) c → @Eq.{1} Real (@HMul.hMul.{0, 0, 0} Real Real Real (@instHMul.{0} Real (@Distrib.toMul.{0} Real (@instDistribOfSemiring.{0} Real (@CommSemiring.toSemiring.{0} Real Real.instCommSemiring)))) a (@HMul.hMul.{0, 0, 0} Real Real Real (@instHMul.{0} Real (@Distrib.toMul.{0} Real (@instDistribOfSemiring.{0} Real (@CommSemiring.toSemiring.{0} Real Real.instCommSemiring)))) (@HPow.hPow.{0, 0, 0} Real Nat Real (@instHPow.{0, 0} Real Nat (@NPow.toPow.{0} Real (@Monoid.toNPow.{0} Real (@Semiring.toMonoid.{0} Real (@CommSemiring.toSemiring.{0} Real Real.instCommSemiring))))) b₁ b₂) b₃)) (@HMul.hMul.{0, 0, 0} Real Real Real (@instHMul.{0} Real (@Distrib.toMul.{0} Real (@instDistribOfSemiring.{0} Real (@CommSemiring.toSemiring.{0} Real Real.instCommSemiring)))) (@HPow.hPow.{0, 0, 0} Real Nat Real (@instHPow.{0, 0} Real Nat (@NPow.toPow.{0} Real (@Monoid.toNPow.{0} Real (@Semiring.toMonoid.{0} Real (@CommSemiring.toSemiring.{0} Real Real.instCommSemiring))))) b₁ b₂) c) :=
  @Mathlib.Tactic.Ring.Common.mul_pf_right.{0} Real Real.instCommSemiring

omit [Fact p.Prime] in
@[reducible] noncomputable def ec73929_4902_1_7 :
    Semiring.{0} Nat :=
  @CommSemiring.toSemiring.{0} Nat Nat.instCommSemiring

omit [Fact p.Prime] in
theorem ec73929_4902_1_10 :
    ∀ {a₁ a₂ b₁ b₂ c : Real}, @Mathlib.Meta.NormNum.IsNat.{0} Real (@AddCommMonoidWithOne.toAddMonoidWithOne.{0} Real (@NonAssocSemiring.toAddCommMonoidWithOne.{0} Real (@Semiring.toNonAssocSemiring.{0} Real (@CommSemiring.toSemiring.{0} Real Real.instCommSemiring)))) (@HAdd.hAdd.{0, 0, 0} Real Real Real (@instHAdd.{0} Real (@Distrib.toAdd.{0} Real (@instDistribOfSemiring.{0} Real (@CommSemiring.toSemiring.{0} Real Real.instCommSemiring)))) a₁ b₁) (nat_lit 0) → @Eq.{1} Real (@HAdd.hAdd.{0, 0, 0} Real Real Real (@instHAdd.{0} Real (@Distrib.toAdd.{0} Real (@instDistribOfSemiring.{0} Real (@CommSemiring.toSemiring.{0} Real Real.instCommSemiring)))) a₂ b₂) c → @Eq.{1} Real (@HAdd.hAdd.{0, 0, 0} Real Real Real (@instHAdd.{0} Real (@Distrib.toAdd.{0} Real (@instDistribOfSemiring.{0} Real (@CommSemiring.toSemiring.{0} Real Real.instCommSemiring)))) (@HAdd.hAdd.{0, 0, 0} Real Real Real (@instHAdd.{0} Real (@Distrib.toAdd.{0} Real (@instDistribOfSemiring.{0} Real (@CommSemiring.toSemiring.{0} Real Real.instCommSemiring)))) a₁ a₂) (@HAdd.hAdd.{0, 0, 0} Real Real Real (@instHAdd.{0} Real (@Distrib.toAdd.{0} Real (@instDistribOfSemiring.{0} Real (@CommSemiring.toSemiring.{0} Real Real.instCommSemiring)))) b₁ b₂)) c :=
  @Mathlib.Tactic.Ring.Common.add_pf_add_overlap_zero.{0} Real Real.instCommSemiring

omit [Fact p.Prime] in
theorem ec73929_4902_1_11 :
    ∀ (a : Real), @Eq.{1} Real (@HMul.hMul.{0, 0, 0} Real Real Real (@instHMul.{0} Real (@Distrib.toMul.{0} Real (@instDistribOfSemiring.{0} Real (@CommSemiring.toSemiring.{0} Real Real.instCommSemiring)))) a (@OfNat.ofNat.{0} Real (nat_lit 0) (@Zero.toOfNat0.{0} Real (@MulZeroClass.toZero.{0} Real (@instMulZeroClassOfSemiring.{0} Real (@CommSemiring.toSemiring.{0} Real Real.instCommSemiring)))))) (@OfNat.ofNat.{0} Real (nat_lit 0) (@Zero.toOfNat0.{0} Real (@MulZeroClass.toZero.{0} Real (@instMulZeroClassOfSemiring.{0} Real (@CommSemiring.toSemiring.{0} Real Real.instCommSemiring))))) :=
  @Mathlib.Tactic.Ring.Common.mul_zero.{0} Real Real.instCommSemiring

omit [Fact p.Prime] in
theorem ec73929_4902_1_12 :
    ∀ {a a' b b' c : Real}, @Eq.{1} Real a a' → @Eq.{1} Real b b' → @Eq.{1} Real (@HMul.hMul.{0, 0, 0} Real Real Real (@instHMul.{0} Real (@Distrib.toMul.{0} Real (@instDistribOfSemiring.{0} Real (@CommSemiring.toSemiring.{0} Real Real.instCommSemiring)))) a' b') c → @Eq.{1} Real (@HMul.hMul.{0, 0, 0} Real Real Real (@instHMul.{0} Real (@Distrib.toMul.{0} Real (@instDistribOfSemiring.{0} Real (@CommSemiring.toSemiring.{0} Real Real.instCommSemiring)))) a b) c :=
  @Mathlib.Tactic.Ring.Common.mul_congr.{0} Real Real.instCommSemiring

omit [Fact p.Prime] in
@[reducible] noncomputable def ec73929_4902_1_14 :
    OfNat.{0} Real (nat_lit 0) → Real :=
  @OfNat.ofNat.{0} Real (nat_lit 0)

omit [Fact p.Prime] in
theorem ec73929_4902_1_16 :
    ∀ {a a' b b' c : Real}, @Eq.{1} Real a a' → @Eq.{1} Real b b' → @Eq.{1} Real (@HSub.hSub.{0, 0, 0} Real Real Real (@instHSub.{0} Real (@SubNegMonoid.toSub.{0} Real (@AddGroup.toSubNegMonoid.{0} Real (@AddGroupWithOne.toAddGroup.{0} Real (@Ring.toAddGroupWithOne.{0} Real (@CommRing.toRing.{0} Real Real.commRing)))))) a' b') c → @Eq.{1} Real (@HSub.hSub.{0, 0, 0} Real Real Real (@instHSub.{0} Real (@SubNegMonoid.toSub.{0} Real (@AddGroup.toSubNegMonoid.{0} Real (@AddGroupWithOne.toAddGroup.{0} Real (@Ring.toAddGroupWithOne.{0} Real (@CommRing.toRing.{0} Real Real.commRing)))))) a b) c :=
  @Mathlib.Tactic.Ring.Common.sub_congr.{0} Real Real.commRing

omit [Fact p.Prime] in
@[reducible] noncomputable def ec73929_4902_1_17 :
    Semiring.{0} Real :=
  @CommSemiring.toSemiring.{0} Real Real.instCommSemiring

omit [Fact p.Prime] in
theorem ec73929_4902_1_20 :
    ∀ {a a' b b' c : Real}, @Eq.{1} Real a a' → @Eq.{1} Real b b' → @Eq.{1} Real (@HAdd.hAdd.{0, 0, 0} Real Real Real (@instHAdd.{0} Real (@Distrib.toAdd.{0} Real (@instDistribOfSemiring.{0} Real (@CommSemiring.toSemiring.{0} Real Real.instCommSemiring)))) a' b') c → @Eq.{1} Real (@HAdd.hAdd.{0, 0, 0} Real Real Real (@instHAdd.{0} Real (@Distrib.toAdd.{0} Real (@instDistribOfSemiring.{0} Real (@CommSemiring.toSemiring.{0} Real Real.instCommSemiring)))) a b) c :=
  @Mathlib.Tactic.Ring.Common.add_congr.{0} Real Real.instCommSemiring

omit [Fact p.Prime] in
theorem ec73929_4902_1_22 :
    ∀ (b : Real), @Eq.{1} Real (@HMul.hMul.{0, 0, 0} Real Real Real (@instHMul.{0} Real (@Distrib.toMul.{0} Real (@instDistribOfSemiring.{0} Real (@CommSemiring.toSemiring.{0} Real Real.instCommSemiring)))) (@OfNat.ofNat.{0} Real (nat_lit 0) (@Zero.toOfNat0.{0} Real (@MulZeroClass.toZero.{0} Real (@instMulZeroClassOfSemiring.{0} Real (@CommSemiring.toSemiring.{0} Real Real.instCommSemiring))))) b) (@OfNat.ofNat.{0} Real (nat_lit 0) (@Zero.toOfNat0.{0} Real (@MulZeroClass.toZero.{0} Real (@instMulZeroClassOfSemiring.{0} Real (@CommSemiring.toSemiring.{0} Real Real.instCommSemiring))))) :=
  @Mathlib.Tactic.Ring.Common.zero_mul.{0} Real Real.instCommSemiring

omit [Fact p.Prime] in
theorem ec73929_4902_1_23 :
    ∀ (a : Real), @Eq.{1} Real (@HAdd.hAdd.{0, 0, 0} Real Real Real (@instHAdd.{0} Real (@Distrib.toAdd.{0} Real (@instDistribOfSemiring.{0} Real (@CommSemiring.toSemiring.{0} Real Real.instCommSemiring)))) a (@OfNat.ofNat.{0} Real (nat_lit 0) (@Zero.toOfNat0.{0} Real (@MulZeroClass.toZero.{0} Real (@instMulZeroClassOfSemiring.{0} Real (@CommSemiring.toSemiring.{0} Real Real.instCommSemiring)))))) a :=
  @Mathlib.Tactic.Ring.Common.add_pf_add_zero.{0} Real Real.instCommSemiring

omit [Fact p.Prime] in
@[reducible] noncomputable def ec73929_4902_1_24 :
    Semifield.{0} Real :=
  @Field.toSemifield.{0} Real Real.instField

omit [Fact p.Prime] in
theorem ec73929_4902_1_26 :
    ∀ {a b₁ b₂ c₁ c₂ d : Real}, @Eq.{1} Real (@HMul.hMul.{0, 0, 0} Real Real Real (@instHMul.{0} Real (@Distrib.toMul.{0} Real (@instDistribOfSemiring.{0} Real (@CommSemiring.toSemiring.{0} Real Real.instCommSemiring)))) a b₁) c₁ → @Eq.{1} Real (@HMul.hMul.{0, 0, 0} Real Real Real (@instHMul.{0} Real (@Distrib.toMul.{0} Real (@instDistribOfSemiring.{0} Real (@CommSemiring.toSemiring.{0} Real Real.instCommSemiring)))) a b₂) c₂ → @Eq.{1} Real (@HAdd.hAdd.{0, 0, 0} Real Real Real (@instHAdd.{0} Real (@Distrib.toAdd.{0} Real (@instDistribOfSemiring.{0} Real (@CommSemiring.toSemiring.{0} Real Real.instCommSemiring)))) (@HAdd.hAdd.{0, 0, 0} Real Real Real (@instHAdd.{0} Real (@Distrib.toAdd.{0} Real (@instDistribOfSemiring.{0} Real (@CommSemiring.toSemiring.{0} Real Real.instCommSemiring)))) c₁ (@OfNat.ofNat.{0} Real (nat_lit 0) (@Zero.toOfNat0.{0} Real (@MulZeroClass.toZero.{0} Real (@instMulZeroClassOfSemiring.{0} Real (@CommSemiring.toSemiring.{0} Real Real.instCommSemiring)))))) c₂) d → @Eq.{1} Real (@HMul.hMul.{0, 0, 0} Real Real Real (@instHMul.{0} Real (@Distrib.toMul.{0} Real (@instDistribOfSemiring.{0} Real (@CommSemiring.toSemiring.{0} Real Real.instCommSemiring)))) a (@HAdd.hAdd.{0, 0, 0} Real Real Real (@instHAdd.{0} Real (@Distrib.toAdd.{0} Real (@instDistribOfSemiring.{0} Real (@CommSemiring.toSemiring.{0} Real Real.instCommSemiring)))) b₁ b₂)) d :=
  @Mathlib.Tactic.Ring.Common.mul_add.{0} Real Real.instCommSemiring

omit [Fact p.Prime] in
theorem ec73929_4902_1_30 :
    ∀ {a b₂ c : Real} (b₁ : Real), @Eq.{1} Real (@HAdd.hAdd.{0, 0, 0} Real Real Real (@instHAdd.{0} Real (@Distrib.toAdd.{0} Real (@instDistribOfSemiring.{0} Real (@CommSemiring.toSemiring.{0} Real Real.instCommSemiring)))) a b₂) c → @Eq.{1} Real (@HAdd.hAdd.{0, 0, 0} Real Real Real (@instHAdd.{0} Real (@Distrib.toAdd.{0} Real (@instDistribOfSemiring.{0} Real (@CommSemiring.toSemiring.{0} Real Real.instCommSemiring)))) a (@HAdd.hAdd.{0, 0, 0} Real Real Real (@instHAdd.{0} Real (@Distrib.toAdd.{0} Real (@instDistribOfSemiring.{0} Real (@CommSemiring.toSemiring.{0} Real Real.instCommSemiring)))) b₁ b₂)) (@HAdd.hAdd.{0, 0, 0} Real Real Real (@instHAdd.{0} Real (@Distrib.toAdd.{0} Real (@instDistribOfSemiring.{0} Real (@CommSemiring.toSemiring.{0} Real Real.instCommSemiring)))) b₁ c) :=
  @Mathlib.Tactic.Ring.Common.add_pf_add_gt.{0} Real Real.instCommSemiring

omit [Fact p.Prime] in
theorem ec73929_4902_1_31 :
    ∀ (a₁ : Real) (a₂ : Nat) {a₃ b : Real}, @Eq.{1} Real (@Neg.neg.{0} Real (@NegZeroClass.toNeg.{0} Real (@SubNegZeroMonoid.toNegZeroClass.{0} Real (@SubtractionMonoid.toSubNegZeroMonoid.{0} Real (@SubtractionCommMonoid.toSubtractionMonoid.{0} Real (@AddCommGroup.toDivisionAddCommMonoid.{0} Real (@Ring.toAddCommGroup.{0} Real (@CommRing.toRing.{0} Real Real.commRing))))))) a₃) b → @Eq.{1} Real (@Neg.neg.{0} Real (@NegZeroClass.toNeg.{0} Real (@SubNegZeroMonoid.toNegZeroClass.{0} Real (@SubtractionMonoid.toSubNegZeroMonoid.{0} Real (@SubtractionCommMonoid.toSubtractionMonoid.{0} Real (@AddCommGroup.toDivisionAddCommMonoid.{0} Real (@Ring.toAddCommGroup.{0} Real (@CommRing.toRing.{0} Real Real.commRing))))))) (@HMul.hMul.{0, 0, 0} Real Real Real (@instHMul.{0} Real (@Distrib.toMul.{0} Real (@instDistribOfSemiring.{0} Real (@CommSemiring.toSemiring.{0} Real (@CommRing.toCommSemiring.{0} Real Real.commRing))))) (@HPow.hPow.{0, 0, 0} Real Nat Real (@instHPow.{0, 0} Real Nat (@NPow.toPow.{0} Real (@Monoid.toNPow.{0} Real (@Semiring.toMonoid.{0} Real (@CommSemiring.toSemiring.{0} Real (@CommRing.toCommSemiring.{0} Real Real.commRing)))))) a₁ a₂) a₃)) (@HMul.hMul.{0, 0, 0} Real Real Real (@instHMul.{0} Real (@Distrib.toMul.{0} Real (@instDistribOfSemiring.{0} Real (@CommSemiring.toSemiring.{0} Real (@CommRing.toCommSemiring.{0} Real Real.commRing))))) (@HPow.hPow.{0, 0, 0} Real Nat Real (@instHPow.{0, 0} Real Nat (@NPow.toPow.{0} Real (@Monoid.toNPow.{0} Real (@Semiring.toMonoid.{0} Real (@CommSemiring.toSemiring.{0} Real (@CommRing.toCommSemiring.{0} Real Real.commRing)))))) a₁ a₂) b) :=
  @Mathlib.Tactic.Ring.Common.neg_mul.{0} Real Real.commRing

omit [Fact p.Prime] in
theorem ec73929_4902_1_32 :
    ∀ {a₂ b c : Real} (a₁ : Real), @Eq.{1} Real (@HAdd.hAdd.{0, 0, 0} Real Real Real (@instHAdd.{0} Real (@Distrib.toAdd.{0} Real (@instDistribOfSemiring.{0} Real (@CommSemiring.toSemiring.{0} Real Real.instCommSemiring)))) a₂ b) c → @Eq.{1} Real (@HAdd.hAdd.{0, 0, 0} Real Real Real (@instHAdd.{0} Real (@Distrib.toAdd.{0} Real (@instDistribOfSemiring.{0} Real (@CommSemiring.toSemiring.{0} Real Real.instCommSemiring)))) (@HAdd.hAdd.{0, 0, 0} Real Real Real (@instHAdd.{0} Real (@Distrib.toAdd.{0} Real (@instDistribOfSemiring.{0} Real (@CommSemiring.toSemiring.{0} Real Real.instCommSemiring)))) a₁ a₂) b) (@HAdd.hAdd.{0, 0, 0} Real Real Real (@instHAdd.{0} Real (@Distrib.toAdd.{0} Real (@instDistribOfSemiring.{0} Real (@CommSemiring.toSemiring.{0} Real Real.instCommSemiring)))) a₁ c) :=
  @Mathlib.Tactic.Ring.Common.add_pf_add_lt.{0} Real Real.instCommSemiring

omit [Fact p.Prime] in
theorem ec73929_4902_1_34 :
    ∀ {a₁ a₂ b c₁ c₂ d : Real}, @Eq.{1} Real (@HMul.hMul.{0, 0, 0} Real Real Real (@instHMul.{0} Real (@Distrib.toMul.{0} Real (@instDistribOfSemiring.{0} Real (@CommSemiring.toSemiring.{0} Real Real.instCommSemiring)))) a₁ b) c₁ → @Eq.{1} Real (@HMul.hMul.{0, 0, 0} Real Real Real (@instHMul.{0} Real (@Distrib.toMul.{0} Real (@instDistribOfSemiring.{0} Real (@CommSemiring.toSemiring.{0} Real Real.instCommSemiring)))) a₂ b) c₂ → @Eq.{1} Real (@HAdd.hAdd.{0, 0, 0} Real Real Real (@instHAdd.{0} Real (@Distrib.toAdd.{0} Real (@instDistribOfSemiring.{0} Real (@CommSemiring.toSemiring.{0} Real Real.instCommSemiring)))) c₁ c₂) d → @Eq.{1} Real (@HMul.hMul.{0, 0, 0} Real Real Real (@instHMul.{0} Real (@Distrib.toMul.{0} Real (@instDistribOfSemiring.{0} Real (@CommSemiring.toSemiring.{0} Real Real.instCommSemiring)))) (@HAdd.hAdd.{0, 0, 0} Real Real Real (@instHAdd.{0} Real (@Distrib.toAdd.{0} Real (@instDistribOfSemiring.{0} Real (@CommSemiring.toSemiring.{0} Real Real.instCommSemiring)))) a₁ a₂) b) d :=
  @Mathlib.Tactic.Ring.Common.add_mul.{0} Real Real.instCommSemiring

omit [Fact p.Prime] in
theorem ec73929_4902_1_36 :
    ∀ {a b c d : Real}, @Eq.{1} Real (@Neg.neg.{0} Real (@NegZeroClass.toNeg.{0} Real (@SubNegZeroMonoid.toNegZeroClass.{0} Real (@SubtractionMonoid.toSubNegZeroMonoid.{0} Real (@SubtractionCommMonoid.toSubtractionMonoid.{0} Real (@AddCommGroup.toDivisionAddCommMonoid.{0} Real (@Ring.toAddCommGroup.{0} Real (@CommRing.toRing.{0} Real Real.commRing))))))) b) c → @Eq.{1} Real (@HAdd.hAdd.{0, 0, 0} Real Real Real (@instHAdd.{0} Real (@Distrib.toAdd.{0} Real (@instDistribOfSemiring.{0} Real (@CommSemiring.toSemiring.{0} Real (@CommRing.toCommSemiring.{0} Real Real.commRing))))) a c) d → @Eq.{1} Real (@HSub.hSub.{0, 0, 0} Real Real Real (@instHSub.{0} Real (@SubNegMonoid.toSub.{0} Real (@AddGroup.toSubNegMonoid.{0} Real (@AddGroupWithOne.toAddGroup.{0} Real (@Ring.toAddGroupWithOne.{0} Real (@CommRing.toRing.{0} Real Real.commRing)))))) a b) d :=
  @Mathlib.Tactic.Ring.Common.sub_pf.{0} Real Real.commRing

omit [Fact p.Prime] in
theorem ec73929_4902_1_38 :
    @Eq.{1} Real (@Neg.neg.{0} Real (@NegZeroClass.toNeg.{0} Real (@SubNegZeroMonoid.toNegZeroClass.{0} Real (@SubtractionMonoid.toSubNegZeroMonoid.{0} Real (@SubtractionCommMonoid.toSubtractionMonoid.{0} Real (@AddCommGroup.toDivisionAddCommMonoid.{0} Real (@Ring.toAddCommGroup.{0} Real (@CommRing.toRing.{0} Real Real.commRing))))))) (@OfNat.ofNat.{0} Real (nat_lit 0) (@Zero.toOfNat0.{0} Real (@MulZeroClass.toZero.{0} Real (@instMulZeroClassOfSemiring.{0} Real (@CommSemiring.toSemiring.{0} Real (@CommRing.toCommSemiring.{0} Real Real.commRing))))))) (@OfNat.ofNat.{0} Real (nat_lit 0) (@Zero.toOfNat0.{0} Real (@MulZeroClass.toZero.{0} Real (@instMulZeroClassOfSemiring.{0} Real (@CommSemiring.toSemiring.{0} Real (@CommRing.toCommSemiring.{0} Real Real.commRing)))))) :=
  @Mathlib.Tactic.Ring.Common.neg_zero.{0} Real Real.commRing

omit [Fact p.Prime] in
theorem ec73929_4902_1_42 :
    ∀ {a b : Real} (x : Real) (e : Nat), @Mathlib.Meta.NormNum.IsNat.{0} Real (@AddCommMonoidWithOne.toAddMonoidWithOne.{0} Real (@NonAssocSemiring.toAddCommMonoidWithOne.{0} Real (@Semiring.toNonAssocSemiring.{0} Real (@CommSemiring.toSemiring.{0} Real Real.instCommSemiring)))) (@HAdd.hAdd.{0, 0, 0} Real Real Real (@instHAdd.{0} Real (@Distrib.toAdd.{0} Real (@instDistribOfSemiring.{0} Real (@CommSemiring.toSemiring.{0} Real Real.instCommSemiring)))) a b) (nat_lit 0) → @Mathlib.Meta.NormNum.IsNat.{0} Real (@AddCommMonoidWithOne.toAddMonoidWithOne.{0} Real (@NonAssocSemiring.toAddCommMonoidWithOne.{0} Real (@Semiring.toNonAssocSemiring.{0} Real (@CommSemiring.toSemiring.{0} Real Real.instCommSemiring)))) (@HAdd.hAdd.{0, 0, 0} Real Real Real (@instHAdd.{0} Real (@Distrib.toAdd.{0} Real (@instDistribOfSemiring.{0} Real (@CommSemiring.toSemiring.{0} Real Real.instCommSemiring)))) (@HMul.hMul.{0, 0, 0} Real Real Real (@instHMul.{0} Real (@Distrib.toMul.{0} Real (@instDistribOfSemiring.{0} Real (@CommSemiring.toSemiring.{0} Real Real.instCommSemiring)))) (@HPow.hPow.{0, 0, 0} Real Nat Real (@instHPow.{0, 0} Real Nat (@NPow.toPow.{0} Real (@Monoid.toNPow.{0} Real (@Semiring.toMonoid.{0} Real (@CommSemiring.toSemiring.{0} Real Real.instCommSemiring))))) x e) a) (@HMul.hMul.{0, 0, 0} Real Real Real (@instHMul.{0} Real (@Distrib.toMul.{0} Real (@instDistribOfSemiring.{0} Real (@CommSemiring.toSemiring.{0} Real Real.instCommSemiring)))) (@HPow.hPow.{0, 0, 0} Real Nat Real (@instHPow.{0, 0} Real Nat (@NPow.toPow.{0} Real (@Monoid.toNPow.{0} Real (@Semiring.toMonoid.{0} Real (@CommSemiring.toSemiring.{0} Real Real.instCommSemiring))))) x e) b)) (nat_lit 0) :=
  @Mathlib.Tactic.Ring.Common.add_overlap_pf_zero.{0} Real Real.instCommSemiring

omit [Fact p.Prime] in
theorem ec73929_4902_1_43 :
    ∀ {a₁ a₂ b₁ b₂ : Real}, @Eq.{1} Real (@Neg.neg.{0} Real (@NegZeroClass.toNeg.{0} Real (@SubNegZeroMonoid.toNegZeroClass.{0} Real (@SubtractionMonoid.toSubNegZeroMonoid.{0} Real (@SubtractionCommMonoid.toSubtractionMonoid.{0} Real (@AddCommGroup.toDivisionAddCommMonoid.{0} Real (@Ring.toAddCommGroup.{0} Real (@CommRing.toRing.{0} Real Real.commRing))))))) a₁) b₁ → @Eq.{1} Real (@Neg.neg.{0} Real (@NegZeroClass.toNeg.{0} Real (@SubNegZeroMonoid.toNegZeroClass.{0} Real (@SubtractionMonoid.toSubNegZeroMonoid.{0} Real (@SubtractionCommMonoid.toSubtractionMonoid.{0} Real (@AddCommGroup.toDivisionAddCommMonoid.{0} Real (@Ring.toAddCommGroup.{0} Real (@CommRing.toRing.{0} Real Real.commRing))))))) a₂) b₂ → @Eq.{1} Real (@Neg.neg.{0} Real (@NegZeroClass.toNeg.{0} Real (@SubNegZeroMonoid.toNegZeroClass.{0} Real (@SubtractionMonoid.toSubNegZeroMonoid.{0} Real (@SubtractionCommMonoid.toSubtractionMonoid.{0} Real (@AddCommGroup.toDivisionAddCommMonoid.{0} Real (@Ring.toAddCommGroup.{0} Real (@CommRing.toRing.{0} Real Real.commRing))))))) (@HAdd.hAdd.{0, 0, 0} Real Real Real (@instHAdd.{0} Real (@Distrib.toAdd.{0} Real (@instDistribOfSemiring.{0} Real (@CommSemiring.toSemiring.{0} Real (@CommRing.toCommSemiring.{0} Real Real.commRing))))) a₁ a₂)) (@HAdd.hAdd.{0, 0, 0} Real Real Real (@instHAdd.{0} Real (@Distrib.toAdd.{0} Real (@instDistribOfSemiring.{0} Real (@CommSemiring.toSemiring.{0} Real (@CommRing.toCommSemiring.{0} Real Real.commRing))))) b₁ b₂) :=
  @Mathlib.Tactic.Ring.Common.neg_add.{0} Real Real.commRing

omit [Fact p.Prime] in
theorem ec73929_4902_1_44 :
    ∀ {a₃ b c : Real} (a₁ : Real) (a₂ : Nat), @Eq.{1} Real (@HMul.hMul.{0, 0, 0} Real Real Real (@instHMul.{0} Real (@Distrib.toMul.{0} Real (@instDistribOfSemiring.{0} Real (@CommSemiring.toSemiring.{0} Real Real.instCommSemiring)))) a₃ b) c → @Eq.{1} Real (@HMul.hMul.{0, 0, 0} Real Real Real (@instHMul.{0} Real (@Distrib.toMul.{0} Real (@instDistribOfSemiring.{0} Real (@CommSemiring.toSemiring.{0} Real Real.instCommSemiring)))) (@HMul.hMul.{0, 0, 0} Real Real Real (@instHMul.{0} Real (@Distrib.toMul.{0} Real (@instDistribOfSemiring.{0} Real (@CommSemiring.toSemiring.{0} Real Real.instCommSemiring)))) (@HPow.hPow.{0, 0, 0} Real Nat Real (@instHPow.{0, 0} Real Nat (@NPow.toPow.{0} Real (@Monoid.toNPow.{0} Real (@Semiring.toMonoid.{0} Real (@CommSemiring.toSemiring.{0} Real Real.instCommSemiring))))) a₁ a₂) a₃) b) (@HMul.hMul.{0, 0, 0} Real Real Real (@instHMul.{0} Real (@Distrib.toMul.{0} Real (@instDistribOfSemiring.{0} Real (@CommSemiring.toSemiring.{0} Real Real.instCommSemiring)))) (@HPow.hPow.{0, 0, 0} Real Nat Real (@instHPow.{0, 0} Real Nat (@NPow.toPow.{0} Real (@Monoid.toNPow.{0} Real (@Semiring.toMonoid.{0} Real (@CommSemiring.toSemiring.{0} Real Real.instCommSemiring))))) a₁ a₂) c) :=
  @Mathlib.Tactic.Ring.Common.mul_pf_left.{0} Real Real.instCommSemiring

omit [Fact p.Prime] in
theorem ec73929_4902_1_45 :
    ∀ {b : Real} (a : Real) {e : Nat}, @Eq.{1} Nat (@Nat.rawCast.{0} Nat Nat.instAddMonoidWithOne (nat_lit 1)) e → @Eq.{1} Real (@HMul.hMul.{0, 0, 0} Real Real Real (@instHMul.{0} Real (@Distrib.toMul.{0} Real (@instDistribOfSemiring.{0} Real (@CommSemiring.toSemiring.{0} Real Real.instCommSemiring)))) (@HPow.hPow.{0, 0, 0} Real Nat Real (@instHPow.{0, 0} Real Nat (@NPow.toPow.{0} Real (@Monoid.toNPow.{0} Real (@Semiring.toMonoid.{0} Real (@CommSemiring.toSemiring.{0} Real Real.instCommSemiring))))) a e) (@Nat.rawCast.{0} Real (@AddCommMonoidWithOne.toAddMonoidWithOne.{0} Real (@NonAssocSemiring.toAddCommMonoidWithOne.{0} Real (@Semiring.toNonAssocSemiring.{0} Real (@CommSemiring.toSemiring.{0} Real Real.instCommSemiring)))) (nat_lit 1))) b → @Eq.{1} Real a (@HAdd.hAdd.{0, 0, 0} Real Real Real (@instHAdd.{0} Real (@Distrib.toAdd.{0} Real (@instDistribOfSemiring.{0} Real (@CommSemiring.toSemiring.{0} Real Real.instCommSemiring)))) b (@OfNat.ofNat.{0} Real (nat_lit 0) (@Zero.toOfNat0.{0} Real (@MulZeroClass.toZero.{0} Real (@instMulZeroClassOfSemiring.{0} Real (@CommSemiring.toSemiring.{0} Real Real.instCommSemiring)))))) :=
  @Mathlib.Tactic.Ring.Common.atom_pf.{0} Real Real.instCommSemiring

omit [Fact p.Prime] in
@[reducible] noncomputable def ec73929_4902_1_49 :
    Pow.{0, 0} Real Nat → HPow.{0, 0, 0} Real Nat Real :=
  @instHPow.{0, 0} Real Nat

omit [Fact p.Prime] in
theorem ec73929_4902_1_55 :
    @Eq.{1} Nat (nat_lit 1) (nat_lit 1) :=
  @Eq.refl.{1} Nat (nat_lit 1)

omit [Fact p.Prime] in
theorem ec73929_4902_1_57 :
    ∀ (a : Real → Real → Real), @Eq.{1} (Real → Real → Real) a a :=
  @Eq.refl.{1} (Real → Real → Real)

omit [Fact p.Prime] in
theorem ec73929_4902_1_59 :
    @Eq.{1} Int (Int.negOfNat (nat_lit 1)) (Int.negOfNat (nat_lit 1)) :=
  @Eq.refl.{1} Int (Int.negOfNat (nat_lit 1))

omit [Fact p.Prime] in
@[reducible] noncomputable def ec73929_4902_1_60 :
    HMul.{0, 0, 0} Real Real Real → Real → Real → Real :=
  @HMul.hMul.{0, 0, 0} Real Real Real

omit [Fact p.Prime] in
@[reducible] noncomputable def ec73929_4902_1_62 :
    HAdd.{0, 0, 0} Real Real Real → Real → Real → Real :=
  @HAdd.hAdd.{0, 0, 0} Real Real Real

omit [Fact p.Prime] in
@[reducible] noncomputable def ec73929_4902_1_68 :
    HPow.{0, 0, 0} Real Nat Real → Real → Nat → Real :=
  @HPow.hPow.{0, 0, 0} Real Nat Real

omit [Fact p.Prime] in
@[reducible] noncomputable def ec73929_4902_1_69 :
    HSub.{0, 0, 0} Real Real Real → Real → Real → Real :=
  @HSub.hSub.{0, 0, 0} Real Real Real

omit [Fact p.Prime] in
theorem ec73929_4902_1_70 :
    @Eq.{1} Int (Int.ofNat (nat_lit 0)) (Int.ofNat (nat_lit 0)) :=
  @Eq.refl.{1} Int (Int.ofNat (nat_lit 0))

omit [Fact p.Prime] in
@[reducible] noncomputable def ec73929_4902_1_73 :
    Nat :=
  @OfNat.ofNat.{0} Nat (nat_lit 3) (instOfNatNat (nat_lit 3))

omit [Fact p.Prime] in
theorem ec73929_4902_1_77 :
    ∀ {a a' b b' c : Real}, @Eq.{1} Real a a' → @Eq.{1} Real b b' → @Eq.{1} Real (@HDiv.hDiv.{0, 0, 0} Real Real Real (@instHDiv.{0} Real (@DivInvMonoid.toDiv.{0} Real (@GroupWithZero.toDivInvMonoid.{0} Real (@DivisionSemiring.toGroupWithZero.{0} Real (@Semifield.toDivisionSemiring.{0} Real ec73929_4902_1_24))))) a' b') c → @Eq.{1} Real (@HDiv.hDiv.{0, 0, 0} Real Real Real (@instHDiv.{0} Real (@DivInvMonoid.toDiv.{0} Real (@GroupWithZero.toDivInvMonoid.{0} Real (@DivisionSemiring.toGroupWithZero.{0} Real (@Semifield.toDivisionSemiring.{0} Real ec73929_4902_1_24))))) a b) c :=
  @Mathlib.Tactic.Ring.Common.div_congr.{0} Real ec73929_4902_1_24

omit [Fact p.Prime] in
theorem ec73929_4902_1_79 :
    ∀ {a b c d : Real}, @Eq.{1} Real (@Inv.inv.{0} Real (@InvOneClass.toInv.{0} Real (@DivInvOneMonoid.toInvOneClass.{0} Real (@DivisionMonoid.toDivInvOneMonoid.{0} Real (@DivisionCommMonoid.toDivisionMonoid.{0} Real (@CommGroupWithZero.toDivisionCommMonoid.{0} Real (@Semifield.toCommGroupWithZero.{0} Real ec73929_4902_1_24)))))) b) c → @Eq.{1} Real (@HMul.hMul.{0, 0, 0} Real Real Real (@instHMul.{0} Real (@Distrib.toMul.{0} Real (@instDistribOfSemiring.{0} Real (@CommSemiring.toSemiring.{0} Real (@Semifield.toCommSemiring.{0} Real ec73929_4902_1_24))))) a c) d → @Eq.{1} Real (@HDiv.hDiv.{0, 0, 0} Real Real Real (@instHDiv.{0} Real (@DivInvMonoid.toDiv.{0} Real (@GroupWithZero.toDivInvMonoid.{0} Real (@DivisionSemiring.toGroupWithZero.{0} Real (@Semifield.toDivisionSemiring.{0} Real ec73929_4902_1_24))))) a b) d :=
  @Mathlib.Tactic.Ring.Common.div_pf.{0} Real ec73929_4902_1_24

omit [Fact p.Prime] in
theorem ec73929_4902_1_82 :
    ∀ {a b : Real}, @Eq.{1} Real (@Inv.inv.{0} Real (@InvOneClass.toInv.{0} Real (@DivInvOneMonoid.toInvOneClass.{0} Real (@DivisionMonoid.toDivInvOneMonoid.{0} Real (@DivisionCommMonoid.toDivisionMonoid.{0} Real (@CommGroupWithZero.toDivisionCommMonoid.{0} Real (@Semifield.toCommGroupWithZero.{0} Real ec73929_4902_1_24)))))) a) b → @Eq.{1} Real (@Inv.inv.{0} Real (@InvOneClass.toInv.{0} Real (@DivInvOneMonoid.toInvOneClass.{0} Real (@DivisionMonoid.toDivInvOneMonoid.{0} Real (@DivisionCommMonoid.toDivisionMonoid.{0} Real (@CommGroupWithZero.toDivisionCommMonoid.{0} Real (@Semifield.toCommGroupWithZero.{0} Real ec73929_4902_1_24)))))) (@HAdd.hAdd.{0, 0, 0} Real Real Real (@instHAdd.{0} Real (@Distrib.toAdd.{0} Real (@instDistribOfSemiring.{0} Real (@CommSemiring.toSemiring.{0} Real (@Semifield.toCommSemiring.{0} Real ec73929_4902_1_24))))) a (@OfNat.ofNat.{0} Real (nat_lit 0) (@Zero.toOfNat0.{0} Real (@MulZeroClass.toZero.{0} Real (@instMulZeroClassOfSemiring.{0} Real (@CommSemiring.toSemiring.{0} Real (@Semifield.toCommSemiring.{0} Real ec73929_4902_1_24)))))))) (@HAdd.hAdd.{0, 0, 0} Real Real Real (@instHAdd.{0} Real (@Distrib.toAdd.{0} Real (@instDistribOfSemiring.{0} Real (@CommSemiring.toSemiring.{0} Real (@Semifield.toCommSemiring.{0} Real ec73929_4902_1_24))))) b (@OfNat.ofNat.{0} Real (nat_lit 0) (@Zero.toOfNat0.{0} Real (@MulZeroClass.toZero.{0} Real (@instMulZeroClassOfSemiring.{0} Real (@CommSemiring.toSemiring.{0} Real (@Semifield.toCommSemiring.{0} Real ec73929_4902_1_24))))))) :=
  @Mathlib.Tactic.Ring.Common.inv_single.{0} Real ec73929_4902_1_24

omit [Fact p.Prime] in
@[reducible] noncomputable def ec73929_4902_1_85 :
    AddMonoidWithOne.{0} Real :=
  @AddGroupWithOne.toAddMonoidWithOne.{0} Real (@Ring.toAddGroupWithOne.{0} Real Real.instRing)

omit [Fact p.Prime] in
@[reducible] noncomputable def ec73929_4902_1_92 :
    Distrib.{0} Nat :=
  @instDistribOfSemiring.{0} Nat ec73929_4902_1_7

omit [Fact p.Prime] in
@[reducible] noncomputable def ec73929_4902_1_93 :
    Distrib.{0} Real :=
  @instDistribOfSemiring.{0} Real ec73929_4902_1_17

omit [Fact p.Prime] in
@[reducible] noncomputable def ec73929_4902_1_99 :
    Nat :=
  ec73929_4902_1_2 (instOfNatNat (nat_lit 0))

omit [Fact p.Prime] in
@[reducible] noncomputable def ec73929_4902_1_101 :
    DivisionSemiring.{0} Real :=
  @Semifield.toDivisionSemiring.{0} Real ec73929_4902_1_24

omit [Fact p.Prime] in
@[reducible] noncomputable def ec73929_4902_1_102 :
    Nat :=
  @OfNat.ofNat.{0} Nat (nat_lit 1) (instOfNatNat (nat_lit 1))

omit [Fact p.Prime] in
@[reducible] noncomputable def ec73929_4902_1_107 :
    Real :=
  @OfNat.ofNat.{0} Real (nat_lit 1) (@One.toOfNat1.{0} Real Real.instOne)

omit [Fact p.Prime] in
theorem ec73929_4902_1_116 :
    ∀ (B : Real) {a₂ : Nat} {a₃ b₁ b₃ c : Real}, @Eq.{1} Real (@Inv.inv.{0} Real (@InvOneClass.toInv.{0} Real (@DivInvOneMonoid.toInvOneClass.{0} Real (@DivisionMonoid.toDivInvOneMonoid.{0} Real (@DivisionCommMonoid.toDivisionMonoid.{0} Real (@CommGroupWithZero.toDivisionCommMonoid.{0} Real (@Semifield.toCommGroupWithZero.{0} Real ec73929_4902_1_24)))))) B) b₁ → @Eq.{1} Real (@Inv.inv.{0} Real (@InvOneClass.toInv.{0} Real (@DivInvOneMonoid.toInvOneClass.{0} Real (@DivisionMonoid.toDivInvOneMonoid.{0} Real (@DivisionCommMonoid.toDivisionMonoid.{0} Real (@CommGroupWithZero.toDivisionCommMonoid.{0} Real (@Semifield.toCommGroupWithZero.{0} Real ec73929_4902_1_24)))))) a₃) b₃ → @Eq.{1} Real (@HMul.hMul.{0, 0, 0} Real Real Real (@instHMul.{0} Real (@Distrib.toMul.{0} Real (@instDistribOfSemiring.{0} Real (@CommSemiring.toSemiring.{0} Real (@Semifield.toCommSemiring.{0} Real ec73929_4902_1_24))))) b₃ (@HMul.hMul.{0, 0, 0} Real Real Real (@instHMul.{0} Real (@Distrib.toMul.{0} Real (@instDistribOfSemiring.{0} Real (@CommSemiring.toSemiring.{0} Real (@Semifield.toCommSemiring.{0} Real ec73929_4902_1_24))))) (@HPow.hPow.{0, 0, 0} Real Nat Real (@instHPow.{0, 0} Real Nat (@NPow.toPow.{0} Real (@Monoid.toNPow.{0} Real (@Semiring.toMonoid.{0} Real (@CommSemiring.toSemiring.{0} Real (@Semifield.toCommSemiring.{0} Real ec73929_4902_1_24)))))) b₁ a₂) (@Nat.rawCast.{0} Real (@AddCommMonoidWithOne.toAddMonoidWithOne.{0} Real (@NonAssocSemiring.toAddCommMonoidWithOne.{0} Real (@Semiring.toNonAssocSemiring.{0} Real (@CommSemiring.toSemiring.{0} Real (@Semifield.toCommSemiring.{0} Real ec73929_4902_1_24))))) (nat_lit 1)))) c → @Eq.{1} Real (@Inv.inv.{0} Real (@InvOneClass.toInv.{0} Real (@DivInvOneMonoid.toInvOneClass.{0} Real (@DivisionMonoid.toDivInvOneMonoid.{0} Real (@DivisionCommMonoid.toDivisionMonoid.{0} Real (@CommGroupWithZero.toDivisionCommMonoid.{0} Real (@Semifield.toCommGroupWithZero.{0} Real ec73929_4902_1_24)))))) (@HMul.hMul.{0, 0, 0} Real Real Real (@instHMul.{0} Real (@Distrib.toMul.{0} Real (@instDistribOfSemiring.{0} Real (@CommSemiring.toSemiring.{0} Real (@Semifield.toCommSemiring.{0} Real ec73929_4902_1_24))))) (@HPow.hPow.{0, 0, 0} Real Nat Real (@instHPow.{0, 0} Real Nat (@NPow.toPow.{0} Real (@Monoid.toNPow.{0} Real (@Semiring.toMonoid.{0} Real (@CommSemiring.toSemiring.{0} Real (@Semifield.toCommSemiring.{0} Real ec73929_4902_1_24)))))) B a₂) a₃)) c :=
  fun (B : Real) ↦ @Mathlib.Tactic.Ring.Common.inv_mul.{0} Real ec73929_4902_1_24 B

omit [Fact p.Prime] in
@[reducible] noncomputable def ec73929_4902_1_118 :
    Ring.{0} Real :=
  @inferInstance.{1} (Ring.{0} Real) (@CommRing.toRing.{0} Real Real.commRing)

omit [Fact p.Prime] in
theorem ec73929_4902_1_119 :
    ∀ {a : Real} {n : Nat}, @Eq.{1} Real (@Nat.cast.{0} Real (@AddMonoidWithOne.toNatCast.{0} Real ec73929_4902_1_85) n) a → @Mathlib.Meta.NormNum.IsNat.{0} Real ec73929_4902_1_85 a n :=
  @Mathlib.Meta.NormNum.isNat_ofNat.{0} Real ec73929_4902_1_85

omit [Fact p.Prime] in
@[reducible] noncomputable def ec73929_4902_1_120 :
    Semiring.{0} Real :=
  @DivisionSemiring.toSemiring.{0} Real ec73929_4902_1_101

omit [Fact p.Prime] in
@[reducible] noncomputable def ec73929_4902_1_124 :
    Real → Real → Real :=
  ec73929_4902_1_62 (@instHAdd.{0} Real Real.instAdd)

omit [Fact p.Prime] in
@[reducible] noncomputable def ec73929_4902_1_128 :
    Real → Real → Real :=
  ec73929_4902_1_60 (@instHMul.{0} Real Real.instMul)

omit [Fact p.Prime] in
theorem ec73929_4902_1_157 :
    ∀ {a : Real} {n : Nat}, @Mathlib.Meta.NormNum.IsInt.{0} Real ec73929_4902_1_118 a (Int.ofNat n) → @Mathlib.Meta.NormNum.IsNat.{0} Real (@AddGroupWithOne.toAddMonoidWithOne.{0} Real (@Ring.toAddGroupWithOne.{0} Real ec73929_4902_1_118)) a n :=
  @Mathlib.Meta.NormNum.IsInt.to_isNat.{0} Real ec73929_4902_1_118

omit [Fact p.Prime] in
@[reducible] noncomputable def ec73929_4902_1_159 :
    Real → Real → Real :=
  fun (K : Real) ↦ ec73929_4902_1_128 K

omit [Fact p.Prime] in
@[reducible] noncomputable def ec73929_4902_1_170 :
    Real → Real → Real :=
  @HDiv.hDiv.{0, 0, 0} Real Real Real (@instHDiv.{0} Real (@DivInvMonoid.toDiv.{0} Real Real.instDivInvMonoid))

omit [Fact p.Prime] in
@[reducible] noncomputable def ec73929_4902_1_187 :
    AddMonoidWithOne.{0} Nat :=
  @AddCommMonoidWithOne.toAddMonoidWithOne.{0} Nat (@NonAssocSemiring.toAddCommMonoidWithOne.{0} Nat (@Semiring.toNonAssocSemiring.{0} Nat ec73929_4902_1_7))

omit [Fact p.Prime] in
@[reducible] noncomputable def ec73929_4902_1_189 :
    AddMonoidWithOne.{0} Real :=
  @AddCommMonoidWithOne.toAddMonoidWithOne.{0} Real (@NonAssocSemiring.toAddCommMonoidWithOne.{0} Real (@Semiring.toNonAssocSemiring.{0} Real ec73929_4902_1_17))

omit [Fact p.Prime] in
@[reducible] noncomputable def ec73929_4902_1_190 :
    AddMonoidWithOne.{0} Real :=
  @Mathlib.Meta.NormNum.instAddMonoidWithOne'.{0} Real ec73929_4902_1_120

omit [Fact p.Prime] in
@[reducible] noncomputable def ec73929_4902_1_195 :
    Real :=
  @Int.rawCast.{0} Real ec73929_4902_1_118 (Int.negOfNat (nat_lit 1))

omit [Fact p.Prime] in
theorem ec73929_4902_1_198 :
    @Mathlib.Meta.NormNum.IsInt.{0} Real ec73929_4902_1_118 (@Int.rawCast.{0} Real ec73929_4902_1_118 (Int.negOfNat (nat_lit 1))) (Int.negOfNat (nat_lit 1)) :=
  @Mathlib.Meta.NormNum.IsInt.of_raw.{0} Real ec73929_4902_1_118 (Int.negOfNat (nat_lit 1))

omit [Fact p.Prime] in
@[reducible] noncomputable def ec73929_4902_1_199 :
    Real → Real → Real :=
  fun (K : Real) ↦ ec73929_4902_1_170 K

omit [Fact p.Prime] in
@[reducible] noncomputable def ec73929_4902_1_210 :
    Real → Real → Real :=
  fun (B K : Real) ↦ ec73929_4902_1_199 K B

omit [Fact p.Prime] in
theorem ec73929_4902_1_214 :
    ∀ (n : Nat), @Mathlib.Meta.NormNum.IsNat.{0} Nat ec73929_4902_1_187 (@Nat.rawCast.{0} Nat ec73929_4902_1_187 n) n :=
  @Mathlib.Meta.NormNum.IsNat.of_raw.{0} Nat ec73929_4902_1_187

omit [Fact p.Prime] in
@[reducible] noncomputable def ec73929_4902_1_219 :
    Nat → Nat :=
  @Nat.rawCast.{0} Nat ec73929_4902_1_187

omit [Fact p.Prime] in
@[reducible] noncomputable def ec73929_4902_1_243 :
    Real :=
  ec73929_4902_1_14 (@Zero.toOfNat0.{0} Real (@MulZeroClass.toZero.{0} Real (@instMulZeroClassOfSemiring.{0} Real ec73929_4902_1_17)))

omit [Fact p.Prime] in
@[reducible] noncomputable def ec73929_4902_1_245 :
    Real :=
  @Nat.rawCast.{0} Real ec73929_4902_1_189 (nat_lit 1)

omit [Fact p.Prime] in
@[reducible] noncomputable def ec73929_4902_1_247 :
    Nat :=
  ec73929_4902_1_219 (nat_lit 1)

omit [Fact p.Prime] in
theorem ec73929_4902_1_248 :
    @Mathlib.Meta.NormNum.IsNat.{0} Real ec73929_4902_1_189 (@Nat.rawCast.{0} Real ec73929_4902_1_189 (nat_lit 1)) (nat_lit 1) :=
  @Mathlib.Meta.NormNum.IsNat.of_raw.{0} Real ec73929_4902_1_189 (nat_lit 1)

omit [Fact p.Prime] in
@[reducible] noncomputable def ec73929_4902_1_249 :
    Nat :=
  ec73929_4902_1_219 (nat_lit 3)

omit [Fact p.Prime] in
@[reducible] noncomputable def ec73929_4902_1_250 :
    Real → Nat → Real :=
  ec73929_4902_1_68 (ec73929_4902_1_49 (@NPow.toPow.{0} Real (@Monoid.toNPow.{0} Real Real.instMonoid)))

omit [Fact p.Prime] in
@[reducible] noncomputable def ec73929_4902_1_252 :
    Real :=
  @Nat.rawCast.{0} Real ec73929_4902_1_190 (nat_lit 1)

omit [Fact p.Prime] in
@[reducible] noncomputable def ec73929_4902_1_264 :
    Nat → Nat → Nat :=
  @HMul.hMul.{0, 0, 0} Nat Nat Nat (@instHMul.{0} Nat (@Distrib.toMul.{0} Nat ec73929_4902_1_92))

omit [Fact p.Prime] in
@[reducible] noncomputable def ec73929_4902_1_265 :
    Real → Real → Real :=
  ec73929_4902_1_62 (@instHAdd.{0} Real (@AddCommMagma.toAdd.{0} Real (@AddCommSemigroup.toAddCommMagma.{0} Real (@AddCommMonoid.toAddCommSemigroup.{0} Real Real.instAddCommMonoid))))

omit [Fact p.Prime] in
@[reducible] noncomputable def ec73929_4902_1_273 :
    Real → Real → Real :=
  ec73929_4902_1_60 (@instHMul.{0} Real (@Distrib.toMul.{0} Real ec73929_4902_1_93))

omit [Fact p.Prime] in
@[reducible] noncomputable def ec73929_4902_1_282 :
    Real → Real → Real :=
  ec73929_4902_1_62 (@instHAdd.{0} Real (@Distrib.toAdd.{0} Real ec73929_4902_1_93))

omit [Fact p.Prime] in
theorem ec73929_4902_1_289 :
    @Eq.{1} Real ec73929_4902_1_245 ec73929_4902_1_245 :=
  @rfl.{1} Real ec73929_4902_1_245

omit [Fact p.Prime] in
theorem ec73929_4902_1_291 :
    @Eq.{1} Nat ec73929_4902_1_247 ec73929_4902_1_247 :=
  @rfl.{1} Nat ec73929_4902_1_247

omit [Fact p.Prime] in
theorem ec73929_4902_1_292 :
    @Eq.{1} Real (@HMul.hMul.{0, 0, 0} Real Real Real (@instHMul.{0} Real (@Distrib.toMul.{0} Real (@instDistribOfSemiring.{0} Real (@CommSemiring.toSemiring.{0} Real Real.instCommSemiring)))) ec73929_4902_1_245 (@OfNat.ofNat.{0} Real (nat_lit 0) (@Zero.toOfNat0.{0} Real (@MulZeroClass.toZero.{0} Real (@instMulZeroClassOfSemiring.{0} Real (@CommSemiring.toSemiring.{0} Real Real.instCommSemiring)))))) (@OfNat.ofNat.{0} Real (nat_lit 0) (@Zero.toOfNat0.{0} Real (@MulZeroClass.toZero.{0} Real (@instMulZeroClassOfSemiring.{0} Real (@CommSemiring.toSemiring.{0} Real Real.instCommSemiring))))) :=
  ec73929_4902_1_11 ec73929_4902_1_245

omit [Fact p.Prime] in
theorem ec73929_4902_1_297 :
    ∀ {b c : Real} (a₁ : Real) (a₂ : Nat), @Eq.{1} Real (@HMul.hMul.{0, 0, 0} Real Real Real (@instHMul.{0} Real (@Distrib.toMul.{0} Real (@instDistribOfSemiring.{0} Real (@CommSemiring.toSemiring.{0} Real Real.instCommSemiring)))) ec73929_4902_1_245 b) c → @Eq.{1} Real (@HMul.hMul.{0, 0, 0} Real Real Real (@instHMul.{0} Real (@Distrib.toMul.{0} Real (@instDistribOfSemiring.{0} Real (@CommSemiring.toSemiring.{0} Real Real.instCommSemiring)))) (@HMul.hMul.{0, 0, 0} Real Real Real (@instHMul.{0} Real (@Distrib.toMul.{0} Real (@instDistribOfSemiring.{0} Real (@CommSemiring.toSemiring.{0} Real Real.instCommSemiring)))) (@HPow.hPow.{0, 0, 0} Real Nat Real (@instHPow.{0, 0} Real Nat (@NPow.toPow.{0} Real (@Monoid.toNPow.{0} Real (@Semiring.toMonoid.{0} Real (@CommSemiring.toSemiring.{0} Real Real.instCommSemiring))))) a₁ a₂) ec73929_4902_1_245) b) (@HMul.hMul.{0, 0, 0} Real Real Real (@instHMul.{0} Real (@Distrib.toMul.{0} Real (@instDistribOfSemiring.{0} Real (@CommSemiring.toSemiring.{0} Real Real.instCommSemiring)))) (@HPow.hPow.{0, 0, 0} Real Nat Real (@instHPow.{0, 0} Real Nat (@NPow.toPow.{0} Real (@Monoid.toNPow.{0} Real (@Semiring.toMonoid.{0} Real (@CommSemiring.toSemiring.{0} Real Real.instCommSemiring))))) a₁ a₂) c) :=
  @ec73929_4902_1_44 ec73929_4902_1_245

omit [Fact p.Prime] in
theorem ec73929_4902_1_298 :
    ∀ {b₁ b₂ c₁ c₂ d : Real}, @Eq.{1} Real (@HMul.hMul.{0, 0, 0} Real Real Real (@instHMul.{0} Real (@Distrib.toMul.{0} Real (@instDistribOfSemiring.{0} Real (@CommSemiring.toSemiring.{0} Real Real.instCommSemiring)))) ec73929_4902_1_245 b₁) c₁ → @Eq.{1} Real (@HMul.hMul.{0, 0, 0} Real Real Real (@instHMul.{0} Real (@Distrib.toMul.{0} Real (@instDistribOfSemiring.{0} Real (@CommSemiring.toSemiring.{0} Real Real.instCommSemiring)))) ec73929_4902_1_245 b₂) c₂ → @Eq.{1} Real (@HAdd.hAdd.{0, 0, 0} Real Real Real (@instHAdd.{0} Real (@Distrib.toAdd.{0} Real (@instDistribOfSemiring.{0} Real (@CommSemiring.toSemiring.{0} Real Real.instCommSemiring)))) (@HAdd.hAdd.{0, 0, 0} Real Real Real (@instHAdd.{0} Real (@Distrib.toAdd.{0} Real (@instDistribOfSemiring.{0} Real (@CommSemiring.toSemiring.{0} Real Real.instCommSemiring)))) c₁ (@OfNat.ofNat.{0} Real (nat_lit 0) (@Zero.toOfNat0.{0} Real (@MulZeroClass.toZero.{0} Real (@instMulZeroClassOfSemiring.{0} Real (@CommSemiring.toSemiring.{0} Real Real.instCommSemiring)))))) c₂) d → @Eq.{1} Real (@HMul.hMul.{0, 0, 0} Real Real Real (@instHMul.{0} Real (@Distrib.toMul.{0} Real (@instDistribOfSemiring.{0} Real (@CommSemiring.toSemiring.{0} Real Real.instCommSemiring)))) ec73929_4902_1_245 (@HAdd.hAdd.{0, 0, 0} Real Real Real (@instHAdd.{0} Real (@Distrib.toAdd.{0} Real (@instDistribOfSemiring.{0} Real (@CommSemiring.toSemiring.{0} Real Real.instCommSemiring)))) b₁ b₂)) d :=
  @ec73929_4902_1_26 ec73929_4902_1_245

omit [Fact p.Prime] in
theorem ec73929_4902_1_300 :
    ∀ {b₃ c : Real} (b₁ : Real) (b₂ : Nat), @Eq.{1} Real (@HMul.hMul.{0, 0, 0} Real Real Real (@instHMul.{0} Real (@Distrib.toMul.{0} Real (@instDistribOfSemiring.{0} Real (@CommSemiring.toSemiring.{0} Real Real.instCommSemiring)))) ec73929_4902_1_245 b₃) c → @Eq.{1} Real (@HMul.hMul.{0, 0, 0} Real Real Real (@instHMul.{0} Real (@Distrib.toMul.{0} Real (@instDistribOfSemiring.{0} Real (@CommSemiring.toSemiring.{0} Real Real.instCommSemiring)))) ec73929_4902_1_245 (@HMul.hMul.{0, 0, 0} Real Real Real (@instHMul.{0} Real (@Distrib.toMul.{0} Real (@instDistribOfSemiring.{0} Real (@CommSemiring.toSemiring.{0} Real Real.instCommSemiring)))) (@HPow.hPow.{0, 0, 0} Real Nat Real (@instHPow.{0, 0} Real Nat (@NPow.toPow.{0} Real (@Monoid.toNPow.{0} Real (@Semiring.toMonoid.{0} Real (@CommSemiring.toSemiring.{0} Real Real.instCommSemiring))))) b₁ b₂) b₃)) (@HMul.hMul.{0, 0, 0} Real Real Real (@instHMul.{0} Real (@Distrib.toMul.{0} Real (@instDistribOfSemiring.{0} Real (@CommSemiring.toSemiring.{0} Real Real.instCommSemiring)))) (@HPow.hPow.{0, 0, 0} Real Nat Real (@instHPow.{0, 0} Real Nat (@NPow.toPow.{0} Real (@Monoid.toNPow.{0} Real (@Semiring.toMonoid.{0} Real (@CommSemiring.toSemiring.{0} Real Real.instCommSemiring))))) b₁ b₂) c) :=
  @ec73929_4902_1_4 ec73929_4902_1_245

omit [Fact p.Prime] in
@[reducible] noncomputable def ec73929_4902_1_307 :
    Real → Real :=
  ec73929_4902_1_170 ec73929_4902_1_107

omit [Fact p.Prime] in
theorem ec73929_4902_1_308 :
    @Eq.{1} Real (@HAdd.hAdd.{0, 0, 0} Real Real Real (@instHAdd.{0} Real (@Distrib.toAdd.{0} Real (@instDistribOfSemiring.{0} Real (@CommSemiring.toSemiring.{0} Real Real.instCommSemiring)))) (@OfNat.ofNat.{0} Real (nat_lit 0) (@Zero.toOfNat0.{0} Real (@MulZeroClass.toZero.{0} Real (@instMulZeroClassOfSemiring.{0} Real (@CommSemiring.toSemiring.{0} Real Real.instCommSemiring))))) ec73929_4902_1_243) ec73929_4902_1_243 :=
  ec73929_4902_1_1 ec73929_4902_1_243

omit [Fact p.Prime] in
theorem ec73929_4902_1_309 :
    ∀ {b c : Real} (a₁ : Real), @Eq.{1} Real (@HAdd.hAdd.{0, 0, 0} Real Real Real (@instHAdd.{0} Real (@Distrib.toAdd.{0} Real (@instDistribOfSemiring.{0} Real (@CommSemiring.toSemiring.{0} Real Real.instCommSemiring)))) ec73929_4902_1_243 b) c → @Eq.{1} Real (@HAdd.hAdd.{0, 0, 0} Real Real Real (@instHAdd.{0} Real (@Distrib.toAdd.{0} Real (@instDistribOfSemiring.{0} Real (@CommSemiring.toSemiring.{0} Real Real.instCommSemiring)))) (@HAdd.hAdd.{0, 0, 0} Real Real Real (@instHAdd.{0} Real (@Distrib.toAdd.{0} Real (@instDistribOfSemiring.{0} Real (@CommSemiring.toSemiring.{0} Real Real.instCommSemiring)))) a₁ ec73929_4902_1_243) b) (@HAdd.hAdd.{0, 0, 0} Real Real Real (@instHAdd.{0} Real (@Distrib.toAdd.{0} Real (@instDistribOfSemiring.{0} Real (@CommSemiring.toSemiring.{0} Real Real.instCommSemiring)))) a₁ c) :=
  @ec73929_4902_1_32 ec73929_4902_1_243

omit [Fact p.Prime] in
@[reducible] noncomputable def ec73929_4902_1_312 :
    Real → Real :=
  fun (B : Real) ↦ ec73929_4902_1_307 B

omit [Fact p.Prime] in
@[reducible] noncomputable def ec73929_4902_1_313 :
    Real → Nat → Real :=
  ec73929_4902_1_68 (ec73929_4902_1_49 (@NPow.toPow.{0} Real (@Monoid.toNPow.{0} Real (@Semiring.toMonoid.{0} Real ec73929_4902_1_17))))

omit [Fact p.Prime] in
theorem ec73929_4902_1_320 :
    @Eq.{1} (Real → Real → Real) ec73929_4902_1_282 ec73929_4902_1_282 :=
  ec73929_4902_1_57 ec73929_4902_1_282

omit [Fact p.Prime] in
@[reducible] noncomputable def ec73929_4902_1_322 :
    Real → Nat → Real :=
  fun (B : Real) ↦ ec73929_4902_1_313 B

omit [Fact p.Prime] in
theorem ec73929_4902_1_326 :
    @Eq.{1} (Real → Real → Real) ec73929_4902_1_273 ec73929_4902_1_273 :=
  ec73929_4902_1_57 ec73929_4902_1_273

omit [Fact p.Prime] in
theorem ec73929_4902_1_328 :
    ∀ {a b : Real} {a' b' c : Nat}, @Eq.{1} (Real → Real → Real) ec73929_4902_1_273 (@HMul.hMul.{0, 0, 0} Real Real Real (@instHMul.{0} Real (@Distrib.toMul.{0} Real (@instDistribOfSemiring.{0} Real ec73929_4902_1_17)))) → @Mathlib.Meta.NormNum.IsNat.{0} Real (@AddCommMonoidWithOne.toAddMonoidWithOne.{0} Real (@NonAssocSemiring.toAddCommMonoidWithOne.{0} Real (@Semiring.toNonAssocSemiring.{0} Real ec73929_4902_1_17))) a a' → @Mathlib.Meta.NormNum.IsNat.{0} Real (@AddCommMonoidWithOne.toAddMonoidWithOne.{0} Real (@NonAssocSemiring.toAddCommMonoidWithOne.{0} Real (@Semiring.toNonAssocSemiring.{0} Real ec73929_4902_1_17))) b b' → @Eq.{1} Nat (Nat.mul a' b') c → @Mathlib.Meta.NormNum.IsNat.{0} Real (@AddCommMonoidWithOne.toAddMonoidWithOne.{0} Real (@NonAssocSemiring.toAddCommMonoidWithOne.{0} Real (@Semiring.toNonAssocSemiring.{0} Real ec73929_4902_1_17))) (@HMul.hMul.{0, 0, 0} Real Real Real (@instHMul.{0} Real (@Distrib.toMul.{0} Real (@instDistribOfSemiring.{0} Real ec73929_4902_1_17))) a b) c :=
  @Mathlib.Meta.NormNum.isNat_mul.{0} Real ec73929_4902_1_17 ec73929_4902_1_273

omit [Fact p.Prime] in
@[reducible] noncomputable def ec73929_4902_1_329 :
    Real → Real :=
  fun (B : Real) ↦ ec73929_4902_1_250 B ec73929_4902_1_73

omit [Fact p.Prime] in
@[reducible] noncomputable def ec73929_4902_1_332 :
    Real → Real → Real :=
  ec73929_4902_1_60 (@instHMul.{0} Real (@Distrib.toMul.{0} Real (@instDistribOfSemiring.{0} Real (@Ring.toSemiring.{0} Real ec73929_4902_1_118))))

omit [Fact p.Prime] in
@[reducible] noncomputable def ec73929_4902_1_333 :
    Real → Real :=
  fun (B : Real) ↦ @Inv.inv.{0} Real (@InvOneClass.toInv.{0} Real (@DivInvOneMonoid.toInvOneClass.{0} Real (@DivisionMonoid.toDivInvOneMonoid.{0} Real (@DivisionCommMonoid.toDivisionMonoid.{0} Real (@CommGroupWithZero.toDivisionCommMonoid.{0} Real (@Semifield.toCommGroupWithZero.{0} Real ec73929_4902_1_24)))))) B

omit [Fact p.Prime] in
@[reducible] noncomputable def ec73929_4902_1_347 :
    Real → Real :=
  @Neg.neg.{0} Real (@NegZeroClass.toNeg.{0} Real (@SubNegZeroMonoid.toNegZeroClass.{0} Real (@SubtractionMonoid.toSubNegZeroMonoid.{0} Real (@SubtractionCommMonoid.toSubtractionMonoid.{0} Real (@AddCommGroup.toDivisionAddCommMonoid.{0} Real (@Ring.toAddCommGroup.{0} Real ec73929_4902_1_118))))))

omit [Fact p.Prime] in
theorem ec73929_4902_1_350 :
    ∀ (B : Real), @Eq.{1} Real (ec73929_4902_1_333 B) (ec73929_4902_1_333 B) :=
  fun (B : Real) ↦ @Eq.refl.{1} Real (ec73929_4902_1_333 B)

omit [Fact p.Prime] in
theorem ec73929_4902_1_351 :
    ∀ {a b : Real} {a' b' c : Int}, @Eq.{1} (Real → Real → Real) ec73929_4902_1_282 (@HAdd.hAdd.{0, 0, 0} Real Real Real (@instHAdd.{0} Real (@Distrib.toAdd.{0} Real (@instDistribOfSemiring.{0} Real (@Ring.toSemiring.{0} Real ec73929_4902_1_118))))) → @Mathlib.Meta.NormNum.IsInt.{0} Real ec73929_4902_1_118 a a' → @Mathlib.Meta.NormNum.IsInt.{0} Real ec73929_4902_1_118 b b' → @Eq.{1} Int (Int.add a' b') c → @Mathlib.Meta.NormNum.IsInt.{0} Real ec73929_4902_1_118 (ec73929_4902_1_282 a b) c :=
  @Mathlib.Meta.NormNum.isInt_add.{0} Real ec73929_4902_1_118 ec73929_4902_1_282

omit [Fact p.Prime] in
theorem ec73929_4902_1_357 :
    ∀ (B : Real) (a₂ : Nat) {a₃ b : Real}, @Eq.{1} Real (@Neg.neg.{0} Real (@NegZeroClass.toNeg.{0} Real (@SubNegZeroMonoid.toNegZeroClass.{0} Real (@SubtractionMonoid.toSubNegZeroMonoid.{0} Real (@SubtractionCommMonoid.toSubtractionMonoid.{0} Real (@AddCommGroup.toDivisionAddCommMonoid.{0} Real (@Ring.toAddCommGroup.{0} Real (@CommRing.toRing.{0} Real Real.commRing))))))) a₃) b → @Eq.{1} Real (@Neg.neg.{0} Real (@NegZeroClass.toNeg.{0} Real (@SubNegZeroMonoid.toNegZeroClass.{0} Real (@SubtractionMonoid.toSubNegZeroMonoid.{0} Real (@SubtractionCommMonoid.toSubtractionMonoid.{0} Real (@AddCommGroup.toDivisionAddCommMonoid.{0} Real (@Ring.toAddCommGroup.{0} Real (@CommRing.toRing.{0} Real Real.commRing))))))) (@HMul.hMul.{0, 0, 0} Real Real Real (@instHMul.{0} Real (@Distrib.toMul.{0} Real (@instDistribOfSemiring.{0} Real (@CommSemiring.toSemiring.{0} Real (@CommRing.toCommSemiring.{0} Real Real.commRing))))) (@HPow.hPow.{0, 0, 0} Real Nat Real (@instHPow.{0, 0} Real Nat (@NPow.toPow.{0} Real (@Monoid.toNPow.{0} Real (@Semiring.toMonoid.{0} Real (@CommSemiring.toSemiring.{0} Real (@CommRing.toCommSemiring.{0} Real Real.commRing)))))) (ec73929_4902_1_333 B) a₂) a₃)) (@HMul.hMul.{0, 0, 0} Real Real Real (@instHMul.{0} Real (@Distrib.toMul.{0} Real (@instDistribOfSemiring.{0} Real (@CommSemiring.toSemiring.{0} Real (@CommRing.toCommSemiring.{0} Real Real.commRing))))) (@HPow.hPow.{0, 0, 0} Real Nat Real (@instHPow.{0, 0} Real Nat (@NPow.toPow.{0} Real (@Monoid.toNPow.{0} Real (@Semiring.toMonoid.{0} Real (@CommSemiring.toSemiring.{0} Real (@CommRing.toCommSemiring.{0} Real Real.commRing)))))) (ec73929_4902_1_333 B) a₂) b) :=
  fun (B : Real) ↦ ec73929_4902_1_31 (ec73929_4902_1_333 B)

omit [Fact p.Prime] in
theorem ec73929_4902_1_360 :
    @Eq.{1} (Real → Real → Real) ec73929_4902_1_332 ec73929_4902_1_332 :=
  ec73929_4902_1_57 ec73929_4902_1_332

omit [Fact p.Prime] in
@[reducible] noncomputable def ec73929_4902_1_378 :
    Real → Real → Real :=
  fun (B : Real) ↦ ec73929_4902_1_124 (ec73929_4902_1_329 B)

omit [Fact p.Prime] in
@[reducible] noncomputable def ec73929_4902_1_379 :
    Real → Real :=
  ec73929_4902_1_282 ec73929_4902_1_245

omit [Fact p.Prime] in
@[reducible] noncomputable def ec73929_4902_1_389 :
    Real → Real :=
  ec73929_4902_1_273 ec73929_4902_1_245

omit [Fact p.Prime] in
theorem ec73929_4902_1_391 :
    ∀ {a b : Real} {a' b' c : Int}, @Eq.{1} (Real → Real → Real) ec73929_4902_1_332 (@HMul.hMul.{0, 0, 0} Real Real Real (@instHMul.{0} Real (@Distrib.toMul.{0} Real (@instDistribOfSemiring.{0} Real (@Ring.toSemiring.{0} Real ec73929_4902_1_118))))) → @Mathlib.Meta.NormNum.IsInt.{0} Real ec73929_4902_1_118 a a' → @Mathlib.Meta.NormNum.IsInt.{0} Real ec73929_4902_1_118 b b' → @Eq.{1} Int (Int.mul a' b') c → @Mathlib.Meta.NormNum.IsInt.{0} Real ec73929_4902_1_118 (@HMul.hMul.{0, 0, 0} Real Real Real (@instHMul.{0} Real (@Distrib.toMul.{0} Real (@instDistribOfSemiring.{0} Real (@Ring.toSemiring.{0} Real ec73929_4902_1_118)))) a b) c :=
  @Mathlib.Meta.NormNum.isInt_mul.{0} Real ec73929_4902_1_118 ec73929_4902_1_332

omit [Fact p.Prime] in
@[reducible] noncomputable def ec73929_4902_1_392 :
    Real → Real :=
  fun (B : Real) ↦ ec73929_4902_1_378 B B

omit [Fact p.Prime] in
theorem ec73929_4902_1_397 :
    ∀ {b c₁ c₂ d : Real}, @Eq.{1} Real (@HMul.hMul.{0, 0, 0} Real Real Real (@instHMul.{0} Real (@Distrib.toMul.{0} Real (@instDistribOfSemiring.{0} Real (@CommSemiring.toSemiring.{0} Real Real.instCommSemiring)))) ec73929_4902_1_245 b) c₁ → @Eq.{1} Real (@HMul.hMul.{0, 0, 0} Real Real Real (@instHMul.{0} Real (@Distrib.toMul.{0} Real (@instDistribOfSemiring.{0} Real (@CommSemiring.toSemiring.{0} Real Real.instCommSemiring)))) ec73929_4902_1_243 b) c₂ → @Eq.{1} Real (@HAdd.hAdd.{0, 0, 0} Real Real Real (@instHAdd.{0} Real (@Distrib.toAdd.{0} Real (@instDistribOfSemiring.{0} Real (@CommSemiring.toSemiring.{0} Real Real.instCommSemiring)))) c₁ c₂) d → @Eq.{1} Real (@HMul.hMul.{0, 0, 0} Real Real Real (@instHMul.{0} Real (@Distrib.toMul.{0} Real (@instDistribOfSemiring.{0} Real (@CommSemiring.toSemiring.{0} Real Real.instCommSemiring)))) (@HAdd.hAdd.{0, 0, 0} Real Real Real (@instHAdd.{0} Real (@Distrib.toAdd.{0} Real (@instDistribOfSemiring.{0} Real (@CommSemiring.toSemiring.{0} Real Real.instCommSemiring)))) ec73929_4902_1_245 ec73929_4902_1_243) b) d :=
  @ec73929_4902_1_34 ec73929_4902_1_245 ec73929_4902_1_243

omit [Fact p.Prime] in
theorem ec73929_4902_1_402 :
    ∀ (f : Real → Prop), @Eq.{1} Real ec73929_4902_1_245 ec73929_4902_1_245 → @Eq.{1} Prop (f ec73929_4902_1_245) (f ec73929_4902_1_245) :=
  @congrArg.{1, 1} Real Prop ec73929_4902_1_245 ec73929_4902_1_245

omit [Fact p.Prime] in
@[reducible] noncomputable def ec73929_4902_1_415 :
    Real → Real → Real :=
  fun (B K : Real) ↦ ec73929_4902_1_199 K (ec73929_4902_1_329 B)

omit [Fact p.Prime] in
@[reducible] noncomputable def ec73929_4902_1_418 :
    Real :=
  @Inv.inv.{0} Real (@InvOneClass.toInv.{0} Real (@DivInvOneMonoid.toInvOneClass.{0} Real (@DivisionMonoid.toDivInvOneMonoid.{0} Real (@GroupWithZero.toDivisionMonoid.{0} Real (@DivisionSemiring.toGroupWithZero.{0} Real ec73929_4902_1_101))))) ec73929_4902_1_245

omit [Fact p.Prime] in
theorem ec73929_4902_1_437 :
    @Eq.{1} Real ec73929_4902_1_107 (@HAdd.hAdd.{0, 0, 0} Real Real Real (@instHAdd.{0} Real (@Distrib.toAdd.{0} Real (@instDistribOfSemiring.{0} Real (@CommSemiring.toSemiring.{0} Real Real.instCommSemiring)))) (@Nat.rawCast.{0} Real (@AddCommMonoidWithOne.toAddMonoidWithOne.{0} Real (@NonAssocSemiring.toAddCommMonoidWithOne.{0} Real (@Semiring.toNonAssocSemiring.{0} Real (@CommSemiring.toSemiring.{0} Real Real.instCommSemiring)))) (nat_lit 1)) (@OfNat.ofNat.{0} Real (nat_lit 0) (@Zero.toOfNat0.{0} Real (@MulZeroClass.toZero.{0} Real (@instMulZeroClassOfSemiring.{0} Real (@CommSemiring.toSemiring.{0} Real Real.instCommSemiring)))))) :=
  @Mathlib.Tactic.Ring.cast_pos.{0} Real Real.instCommSemiring ec73929_4902_1_107 (nat_lit 1) (@ec73929_4902_1_119 ec73929_4902_1_107 (nat_lit 1) (@Nat.cast_one.{0} Real ec73929_4902_1_85))

omit [Fact p.Prime] in
@[reducible] noncomputable def ec73929_4902_1_451 :
    Real → Real :=
  fun (B : Real) ↦ ec73929_4902_1_307 (ec73929_4902_1_329 B)

omit [Fact p.Prime] in
theorem ec73929_4902_1_456 :
    @Mathlib.Meta.NormNum.IsInt.{0} Real ec73929_4902_1_118 ec73929_4902_1_245 (Int.ofNat (nat_lit 1)) :=
  @Mathlib.Meta.NormNum.IsNat.to_isInt.{0} Real ec73929_4902_1_118 ec73929_4902_1_245 (nat_lit 1) ec73929_4902_1_248

omit [Fact p.Prime] in
@[reducible] noncomputable def ec73929_4902_1_463 :
    Real → Nat → Real :=
  fun (B : Real) ↦ ec73929_4902_1_313 (ec73929_4902_1_333 B)

omit [Fact p.Prime] in
@[reducible] noncomputable def ec73929_4902_1_492 :
    Real :=
  ec73929_4902_1_379 ec73929_4902_1_243

omit [Fact p.Prime] in
theorem ec73929_4902_1_496 :
    ∀ (a₁ : Real) (a₂ : Nat), @Eq.{1} Real (@HMul.hMul.{0, 0, 0} Real Real Real (@instHMul.{0} Real (@Distrib.toMul.{0} Real (@instDistribOfSemiring.{0} Real (@CommSemiring.toSemiring.{0} Real Real.instCommSemiring)))) ec73929_4902_1_245 ec73929_4902_1_245) ec73929_4902_1_245 → @Eq.{1} Real (@HMul.hMul.{0, 0, 0} Real Real Real (@instHMul.{0} Real (@Distrib.toMul.{0} Real (@instDistribOfSemiring.{0} Real (@CommSemiring.toSemiring.{0} Real Real.instCommSemiring)))) (@HMul.hMul.{0, 0, 0} Real Real Real (@instHMul.{0} Real (@Distrib.toMul.{0} Real (@instDistribOfSemiring.{0} Real (@CommSemiring.toSemiring.{0} Real Real.instCommSemiring)))) (@HPow.hPow.{0, 0, 0} Real Nat Real (@instHPow.{0, 0} Real Nat (@NPow.toPow.{0} Real (@Monoid.toNPow.{0} Real (@Semiring.toMonoid.{0} Real (@CommSemiring.toSemiring.{0} Real Real.instCommSemiring))))) a₁ a₂) ec73929_4902_1_245) ec73929_4902_1_245) (@HMul.hMul.{0, 0, 0} Real Real Real (@instHMul.{0} Real (@Distrib.toMul.{0} Real (@instDistribOfSemiring.{0} Real (@CommSemiring.toSemiring.{0} Real Real.instCommSemiring)))) (@HPow.hPow.{0, 0, 0} Real Nat Real (@instHPow.{0, 0} Real Nat (@NPow.toPow.{0} Real (@Monoid.toNPow.{0} Real (@Semiring.toMonoid.{0} Real (@CommSemiring.toSemiring.{0} Real Real.instCommSemiring))))) a₁ a₂) ec73929_4902_1_245) :=
  @ec73929_4902_1_297 ec73929_4902_1_245 ec73929_4902_1_245

omit [Fact p.Prime] in
theorem ec73929_4902_1_498 :
    ∀ (b₁ : Real) (b₂ : Nat), @Eq.{1} Real (@HMul.hMul.{0, 0, 0} Real Real Real (@instHMul.{0} Real (@Distrib.toMul.{0} Real (@instDistribOfSemiring.{0} Real (@CommSemiring.toSemiring.{0} Real Real.instCommSemiring)))) ec73929_4902_1_245 ec73929_4902_1_245) ec73929_4902_1_245 → @Eq.{1} Real (@HMul.hMul.{0, 0, 0} Real Real Real (@instHMul.{0} Real (@Distrib.toMul.{0} Real (@instDistribOfSemiring.{0} Real (@CommSemiring.toSemiring.{0} Real Real.instCommSemiring)))) ec73929_4902_1_245 (@HMul.hMul.{0, 0, 0} Real Real Real (@instHMul.{0} Real (@Distrib.toMul.{0} Real (@instDistribOfSemiring.{0} Real (@CommSemiring.toSemiring.{0} Real Real.instCommSemiring)))) (@HPow.hPow.{0, 0, 0} Real Nat Real (@instHPow.{0, 0} Real Nat (@NPow.toPow.{0} Real (@Monoid.toNPow.{0} Real (@Semiring.toMonoid.{0} Real (@CommSemiring.toSemiring.{0} Real Real.instCommSemiring))))) b₁ b₂) ec73929_4902_1_245)) (@HMul.hMul.{0, 0, 0} Real Real Real (@instHMul.{0} Real (@Distrib.toMul.{0} Real (@instDistribOfSemiring.{0} Real (@CommSemiring.toSemiring.{0} Real Real.instCommSemiring)))) (@HPow.hPow.{0, 0, 0} Real Nat Real (@instHPow.{0, 0} Real Nat (@NPow.toPow.{0} Real (@Monoid.toNPow.{0} Real (@Semiring.toMonoid.{0} Real (@CommSemiring.toSemiring.{0} Real Real.instCommSemiring))))) b₁ b₂) ec73929_4902_1_245) :=
  @ec73929_4902_1_300 ec73929_4902_1_245 ec73929_4902_1_245

omit [Fact p.Prime] in
theorem ec73929_4902_1_506 :
    @Eq.{1} Real ec73929_4902_1_245 ec73929_4902_1_245 :=
  @Eq.symm.{1} Real ec73929_4902_1_245 ec73929_4902_1_245 ec73929_4902_1_289

omit [Fact p.Prime] in
@[reducible] noncomputable def ec73929_4902_1_518 :
    Real → Real → Real :=
  fun (B : Real) ↦ ec73929_4902_1_273 (ec73929_4902_1_322 B ec73929_4902_1_249)

omit [Fact p.Prime] in
theorem ec73929_4902_1_519 :
    ∀ {b c d : Real}, @Eq.{1} Real (@Inv.inv.{0} Real (@InvOneClass.toInv.{0} Real (@DivInvOneMonoid.toInvOneClass.{0} Real (@DivisionMonoid.toDivInvOneMonoid.{0} Real (@DivisionCommMonoid.toDivisionMonoid.{0} Real (@CommGroupWithZero.toDivisionCommMonoid.{0} Real (@Semifield.toCommGroupWithZero.{0} Real ec73929_4902_1_24)))))) b) c → @Eq.{1} Real (@HMul.hMul.{0, 0, 0} Real Real Real (@instHMul.{0} Real (@Distrib.toMul.{0} Real (@instDistribOfSemiring.{0} Real (@CommSemiring.toSemiring.{0} Real (@Semifield.toCommSemiring.{0} Real ec73929_4902_1_24))))) ec73929_4902_1_492 c) d → @Eq.{1} Real (@HDiv.hDiv.{0, 0, 0} Real Real Real (@instHDiv.{0} Real (@DivInvMonoid.toDiv.{0} Real (@GroupWithZero.toDivInvMonoid.{0} Real (@DivisionSemiring.toGroupWithZero.{0} Real (@Semifield.toDivisionSemiring.{0} Real ec73929_4902_1_24))))) ec73929_4902_1_492 b) d :=
  @ec73929_4902_1_79 ec73929_4902_1_492

omit [Fact p.Prime] in
@[reducible] noncomputable def ec73929_4902_1_520 :
    Real → Real → Real :=
  fun (K : Real) ↦ ec73929_4902_1_273 (ec73929_4902_1_313 K ec73929_4902_1_247)

omit [Fact p.Prime] in
@[reducible] noncomputable def ec73929_4902_1_521 :
    Real → Real → Real :=
  fun (B : Real) ↦ ec73929_4902_1_273 (ec73929_4902_1_322 B ec73929_4902_1_247)

omit [Fact p.Prime] in
theorem ec73929_4902_1_526 :
    ∀ (B : Real) (e : Nat), @Mathlib.Meta.NormNum.IsNat.{0} Real (@AddCommMonoidWithOne.toAddMonoidWithOne.{0} Real (@NonAssocSemiring.toAddCommMonoidWithOne.{0} Real (@Semiring.toNonAssocSemiring.{0} Real (@CommSemiring.toSemiring.{0} Real Real.instCommSemiring)))) (@HAdd.hAdd.{0, 0, 0} Real Real Real (@instHAdd.{0} Real (@Distrib.toAdd.{0} Real (@instDistribOfSemiring.{0} Real (@CommSemiring.toSemiring.{0} Real Real.instCommSemiring)))) ec73929_4902_1_195 ec73929_4902_1_245) (nat_lit 0) → @Mathlib.Meta.NormNum.IsNat.{0} Real (@AddCommMonoidWithOne.toAddMonoidWithOne.{0} Real (@NonAssocSemiring.toAddCommMonoidWithOne.{0} Real (@Semiring.toNonAssocSemiring.{0} Real (@CommSemiring.toSemiring.{0} Real Real.instCommSemiring)))) (@HAdd.hAdd.{0, 0, 0} Real Real Real (@instHAdd.{0} Real (@Distrib.toAdd.{0} Real (@instDistribOfSemiring.{0} Real (@CommSemiring.toSemiring.{0} Real Real.instCommSemiring)))) (@HMul.hMul.{0, 0, 0} Real Real Real (@instHMul.{0} Real (@Distrib.toMul.{0} Real (@instDistribOfSemiring.{0} Real (@CommSemiring.toSemiring.{0} Real Real.instCommSemiring)))) (@HPow.hPow.{0, 0, 0} Real Nat Real (@instHPow.{0, 0} Real Nat (@NPow.toPow.{0} Real (@Monoid.toNPow.{0} Real (@Semiring.toMonoid.{0} Real (@CommSemiring.toSemiring.{0} Real Real.instCommSemiring))))) (ec73929_4902_1_333 B) e) ec73929_4902_1_195) (@HMul.hMul.{0, 0, 0} Real Real Real (@instHMul.{0} Real (@Distrib.toMul.{0} Real (@instDistribOfSemiring.{0} Real (@CommSemiring.toSemiring.{0} Real Real.instCommSemiring)))) (@HPow.hPow.{0, 0, 0} Real Nat Real (@instHPow.{0, 0} Real Nat (@NPow.toPow.{0} Real (@Monoid.toNPow.{0} Real (@Semiring.toMonoid.{0} Real (@CommSemiring.toSemiring.{0} Real Real.instCommSemiring))))) (ec73929_4902_1_333 B) e) ec73929_4902_1_245)) (nat_lit 0) :=
  fun (B : Real) ↦ @ec73929_4902_1_42 ec73929_4902_1_195 ec73929_4902_1_245 (ec73929_4902_1_333 B)

omit [Fact p.Prime] in
theorem ec73929_4902_1_551 :
    ∀ {b b' c : Real}, @Eq.{1} Real ec73929_4902_1_107 ec73929_4902_1_492 → @Eq.{1} Real b b' → @Eq.{1} Real (@HDiv.hDiv.{0, 0, 0} Real Real Real (@instHDiv.{0} Real (@DivInvMonoid.toDiv.{0} Real (@GroupWithZero.toDivInvMonoid.{0} Real (@DivisionSemiring.toGroupWithZero.{0} Real (@Semifield.toDivisionSemiring.{0} Real ec73929_4902_1_24))))) ec73929_4902_1_492 b') c → @Eq.{1} Real (@HDiv.hDiv.{0, 0, 0} Real Real Real (@instHDiv.{0} Real (@DivInvMonoid.toDiv.{0} Real (@GroupWithZero.toDivInvMonoid.{0} Real (@DivisionSemiring.toGroupWithZero.{0} Real (@Semifield.toDivisionSemiring.{0} Real ec73929_4902_1_24))))) ec73929_4902_1_107 b) c :=
  @ec73929_4902_1_77 ec73929_4902_1_107 ec73929_4902_1_492

omit [Fact p.Prime] in
@[reducible] noncomputable def ec73929_4902_1_561 :
    Real → Real :=
  fun (B : Real) ↦ ec73929_4902_1_518 B ec73929_4902_1_195

omit [Fact p.Prime] in
@[reducible] noncomputable def ec73929_4902_1_562 :
    Real → Real :=
  fun (B : Real) ↦ ec73929_4902_1_521 B ec73929_4902_1_195

omit [Fact p.Prime] in
@[reducible] noncomputable def ec73929_4902_1_571 :
    Real → Real :=
  fun (K : Real) ↦ ec73929_4902_1_520 K ec73929_4902_1_245

omit [Fact p.Prime] in
@[reducible] noncomputable def ec73929_4902_1_572 :
    Real → Real :=
  fun (B : Real) ↦ ec73929_4902_1_521 B ec73929_4902_1_245

omit [Fact p.Prime] in
@[reducible] noncomputable def ec73929_4902_1_573 :
    Real → Real :=
  fun (B : Real) ↦ ec73929_4902_1_518 B ec73929_4902_1_245

omit [Fact p.Prime] in
theorem ec73929_4902_1_604 :
    ∀ (K : Real), @Eq.{1} Real (@HMul.hMul.{0, 0, 0} Real Real Real (@instHMul.{0} Real (@Distrib.toMul.{0} Real (@instDistribOfSemiring.{0} Real (@CommSemiring.toSemiring.{0} Real Real.instCommSemiring)))) (ec73929_4902_1_571 K) (@OfNat.ofNat.{0} Real (nat_lit 0) (@Zero.toOfNat0.{0} Real (@MulZeroClass.toZero.{0} Real (@instMulZeroClassOfSemiring.{0} Real (@CommSemiring.toSemiring.{0} Real Real.instCommSemiring)))))) (@OfNat.ofNat.{0} Real (nat_lit 0) (@Zero.toOfNat0.{0} Real (@MulZeroClass.toZero.{0} Real (@instMulZeroClassOfSemiring.{0} Real (@CommSemiring.toSemiring.{0} Real Real.instCommSemiring))))) :=
  fun (K : Real) ↦ ec73929_4902_1_11 (ec73929_4902_1_571 K)

omit [Fact p.Prime] in
theorem ec73929_4902_1_609 :
    ∀ (K : Real) {b₁ b₂ c₁ c₂ d : Real}, @Eq.{1} Real (@HMul.hMul.{0, 0, 0} Real Real Real (@instHMul.{0} Real (@Distrib.toMul.{0} Real (@instDistribOfSemiring.{0} Real (@CommSemiring.toSemiring.{0} Real Real.instCommSemiring)))) (ec73929_4902_1_571 K) b₁) c₁ → @Eq.{1} Real (@HMul.hMul.{0, 0, 0} Real Real Real (@instHMul.{0} Real (@Distrib.toMul.{0} Real (@instDistribOfSemiring.{0} Real (@CommSemiring.toSemiring.{0} Real Real.instCommSemiring)))) (ec73929_4902_1_571 K) b₂) c₂ → @Eq.{1} Real (@HAdd.hAdd.{0, 0, 0} Real Real Real (@instHAdd.{0} Real (@Distrib.toAdd.{0} Real (@instDistribOfSemiring.{0} Real (@CommSemiring.toSemiring.{0} Real Real.instCommSemiring)))) (@HAdd.hAdd.{0, 0, 0} Real Real Real (@instHAdd.{0} Real (@Distrib.toAdd.{0} Real (@instDistribOfSemiring.{0} Real (@CommSemiring.toSemiring.{0} Real Real.instCommSemiring)))) c₁ (@OfNat.ofNat.{0} Real (nat_lit 0) (@Zero.toOfNat0.{0} Real (@MulZeroClass.toZero.{0} Real (@instMulZeroClassOfSemiring.{0} Real (@CommSemiring.toSemiring.{0} Real Real.instCommSemiring)))))) c₂) d → @Eq.{1} Real (@HMul.hMul.{0, 0, 0} Real Real Real (@instHMul.{0} Real (@Distrib.toMul.{0} Real (@instDistribOfSemiring.{0} Real (@CommSemiring.toSemiring.{0} Real Real.instCommSemiring)))) (ec73929_4902_1_571 K) (@HAdd.hAdd.{0, 0, 0} Real Real Real (@instHAdd.{0} Real (@Distrib.toAdd.{0} Real (@instDistribOfSemiring.{0} Real (@CommSemiring.toSemiring.{0} Real Real.instCommSemiring)))) b₁ b₂)) d :=
  fun (K : Real) ↦ @ec73929_4902_1_26 (ec73929_4902_1_571 K)

omit [Fact p.Prime] in
theorem ec73929_4902_1_614 :
    ∀ (B : Real) (b₂ : Nat), @Eq.{1} Real (@HMul.hMul.{0, 0, 0} Real Real Real (@instHMul.{0} Real (@Distrib.toMul.{0} Real (@instDistribOfSemiring.{0} Real (@CommSemiring.toSemiring.{0} Real Real.instCommSemiring)))) ec73929_4902_1_245 ec73929_4902_1_245) ec73929_4902_1_245 → @Eq.{1} Real (@HMul.hMul.{0, 0, 0} Real Real Real (@instHMul.{0} Real (@Distrib.toMul.{0} Real (@instDistribOfSemiring.{0} Real (@CommSemiring.toSemiring.{0} Real Real.instCommSemiring)))) ec73929_4902_1_245 (@HMul.hMul.{0, 0, 0} Real Real Real (@instHMul.{0} Real (@Distrib.toMul.{0} Real (@instDistribOfSemiring.{0} Real (@CommSemiring.toSemiring.{0} Real Real.instCommSemiring)))) (@HPow.hPow.{0, 0, 0} Real Nat Real (@instHPow.{0, 0} Real Nat (@NPow.toPow.{0} Real (@Monoid.toNPow.{0} Real (@Semiring.toMonoid.{0} Real (@CommSemiring.toSemiring.{0} Real Real.instCommSemiring))))) (ec73929_4902_1_333 B) b₂) ec73929_4902_1_245)) (@HMul.hMul.{0, 0, 0} Real Real Real (@instHMul.{0} Real (@Distrib.toMul.{0} Real (@instDistribOfSemiring.{0} Real (@CommSemiring.toSemiring.{0} Real Real.instCommSemiring)))) (@HPow.hPow.{0, 0, 0} Real Nat Real (@instHPow.{0, 0} Real Nat (@NPow.toPow.{0} Real (@Monoid.toNPow.{0} Real (@Semiring.toMonoid.{0} Real (@CommSemiring.toSemiring.{0} Real Real.instCommSemiring))))) (ec73929_4902_1_333 B) b₂) ec73929_4902_1_245) :=
  fun (B : Real) ↦ ec73929_4902_1_498 (ec73929_4902_1_333 B)

omit [Fact p.Prime] in
theorem ec73929_4902_1_616 :
    ∀ (B : Real) (b₂ : Nat), @Eq.{1} Real (@HMul.hMul.{0, 0, 0} Real Real Real (@instHMul.{0} Real (@Distrib.toMul.{0} Real (@instDistribOfSemiring.{0} Real (@CommSemiring.toSemiring.{0} Real Real.instCommSemiring)))) ec73929_4902_1_252 ec73929_4902_1_245) ec73929_4902_1_245 → @Eq.{1} Real (@HMul.hMul.{0, 0, 0} Real Real Real (@instHMul.{0} Real (@Distrib.toMul.{0} Real (@instDistribOfSemiring.{0} Real (@CommSemiring.toSemiring.{0} Real Real.instCommSemiring)))) ec73929_4902_1_252 (@HMul.hMul.{0, 0, 0} Real Real Real (@instHMul.{0} Real (@Distrib.toMul.{0} Real (@instDistribOfSemiring.{0} Real (@CommSemiring.toSemiring.{0} Real Real.instCommSemiring)))) (@HPow.hPow.{0, 0, 0} Real Nat Real (@instHPow.{0, 0} Real Nat (@NPow.toPow.{0} Real (@Monoid.toNPow.{0} Real (@Semiring.toMonoid.{0} Real (@CommSemiring.toSemiring.{0} Real Real.instCommSemiring))))) (ec73929_4902_1_333 B) b₂) ec73929_4902_1_245)) (@HMul.hMul.{0, 0, 0} Real Real Real (@instHMul.{0} Real (@Distrib.toMul.{0} Real (@instDistribOfSemiring.{0} Real (@CommSemiring.toSemiring.{0} Real Real.instCommSemiring)))) (@HPow.hPow.{0, 0, 0} Real Nat Real (@instHPow.{0, 0} Real Nat (@NPow.toPow.{0} Real (@Monoid.toNPow.{0} Real (@Semiring.toMonoid.{0} Real (@CommSemiring.toSemiring.{0} Real Real.instCommSemiring))))) (ec73929_4902_1_333 B) b₂) ec73929_4902_1_245) :=
  fun (B : Real) ↦ @ec73929_4902_1_4 ec73929_4902_1_252 ec73929_4902_1_245 ec73929_4902_1_245 (ec73929_4902_1_333 B)

omit [Fact p.Prime] in
@[reducible] noncomputable def ec73929_4902_1_627 :
    Real → Real → Real :=
  fun (B : Real) ↦ ec73929_4902_1_273 (ec73929_4902_1_463 B ec73929_4902_1_249)

omit [Fact p.Prime] in
@[reducible] noncomputable def ec73929_4902_1_629 :
    Real → Real → Real :=
  fun (B : Real) ↦ ec73929_4902_1_273 (ec73929_4902_1_463 B ec73929_4902_1_247)

omit [Fact p.Prime] in
@[reducible] noncomputable def ec73929_4902_1_637 :
    Real → Real → Real :=
  fun (B K : Real) ↦ ec73929_4902_1_124 (ec73929_4902_1_392 B) (ec73929_4902_1_415 B K)

omit [Fact p.Prime] in
@[reducible] noncomputable def ec73929_4902_1_643 :
    Real → Real → Real :=
  fun (B : Real) ↦ ec73929_4902_1_282 (ec73929_4902_1_573 B)

omit [Fact p.Prime] in
@[reducible] noncomputable def ec73929_4902_1_647 :
    Real → Real → Real :=
  fun (B : Real) ↦ ec73929_4902_1_282 (ec73929_4902_1_572 B)

omit [Fact p.Prime] in
theorem ec73929_4902_1_651 :
    ∀ (K : Real) {b c₁ c₂ d : Real}, @Eq.{1} Real (@HMul.hMul.{0, 0, 0} Real Real Real (@instHMul.{0} Real (@Distrib.toMul.{0} Real (@instDistribOfSemiring.{0} Real (@CommSemiring.toSemiring.{0} Real Real.instCommSemiring)))) (ec73929_4902_1_571 K) b) c₁ → @Eq.{1} Real (@HMul.hMul.{0, 0, 0} Real Real Real (@instHMul.{0} Real (@Distrib.toMul.{0} Real (@instDistribOfSemiring.{0} Real (@CommSemiring.toSemiring.{0} Real Real.instCommSemiring)))) ec73929_4902_1_243 b) c₂ → @Eq.{1} Real (@HAdd.hAdd.{0, 0, 0} Real Real Real (@instHAdd.{0} Real (@Distrib.toAdd.{0} Real (@instDistribOfSemiring.{0} Real (@CommSemiring.toSemiring.{0} Real Real.instCommSemiring)))) c₁ c₂) d → @Eq.{1} Real (@HMul.hMul.{0, 0, 0} Real Real Real (@instHMul.{0} Real (@Distrib.toMul.{0} Real (@instDistribOfSemiring.{0} Real (@CommSemiring.toSemiring.{0} Real Real.instCommSemiring)))) (@HAdd.hAdd.{0, 0, 0} Real Real Real (@instHAdd.{0} Real (@Distrib.toAdd.{0} Real (@instDistribOfSemiring.{0} Real (@CommSemiring.toSemiring.{0} Real Real.instCommSemiring)))) (ec73929_4902_1_571 K) ec73929_4902_1_243) b) d :=
  fun (K : Real) ↦ @ec73929_4902_1_34 (ec73929_4902_1_571 K) ec73929_4902_1_243

omit [Fact p.Prime] in
@[reducible] noncomputable def ec73929_4902_1_652 :
    Real → Real :=
  fun (B : Real) ↦ ec73929_4902_1_627 B ec73929_4902_1_195

omit [Fact p.Prime] in
@[reducible] noncomputable def ec73929_4902_1_655 :
    Real → Real :=
  fun (B : Real) ↦ ec73929_4902_1_629 B ec73929_4902_1_195

omit [Fact p.Prime] in
@[reducible] noncomputable def ec73929_4902_1_660 :
    Real → Real :=
  fun (B : Real) ↦ ec73929_4902_1_627 B ec73929_4902_1_245

omit [Fact p.Prime] in
@[reducible] noncomputable def ec73929_4902_1_661 :
    Real → Real :=
  fun (B : Real) ↦ ec73929_4902_1_629 B ec73929_4902_1_245

omit [Fact p.Prime] in
@[reducible] noncomputable def ec73929_4902_1_688 :
    Real → Real :=
  fun (B : Real) ↦ ec73929_4902_1_647 B ec73929_4902_1_243

omit [Fact p.Prime] in
@[reducible] noncomputable def ec73929_4902_1_690 :
    Real → Real :=
  fun (B : Real) ↦ ec73929_4902_1_643 B ec73929_4902_1_243

omit [Fact p.Prime] in
@[reducible] noncomputable def ec73929_4902_1_692 :
    Real → Real :=
  fun (K : Real) ↦ ec73929_4902_1_282 (ec73929_4902_1_571 K) ec73929_4902_1_243

omit [Fact p.Prime] in
theorem ec73929_4902_1_698 :
    ∀ (B : Real), @Eq.{1} Real (@HAdd.hAdd.{0, 0, 0} Real Real Real (@instHAdd.{0} Real (@Distrib.toAdd.{0} Real (@instDistribOfSemiring.{0} Real (@CommSemiring.toSemiring.{0} Real Real.instCommSemiring)))) (ec73929_4902_1_690 B) (@OfNat.ofNat.{0} Real (nat_lit 0) (@Zero.toOfNat0.{0} Real (@MulZeroClass.toZero.{0} Real (@instMulZeroClassOfSemiring.{0} Real (@CommSemiring.toSemiring.{0} Real Real.instCommSemiring)))))) (ec73929_4902_1_690 B) :=
  fun (B : Real) ↦ ec73929_4902_1_23 (ec73929_4902_1_690 B)

omit [Fact p.Prime] in
theorem ec73929_4902_1_700 :
    ∀ (B : Real) {b₂ c : Real} (b₁ : Real), @Eq.{1} Real (@HAdd.hAdd.{0, 0, 0} Real Real Real (@instHAdd.{0} Real (@Distrib.toAdd.{0} Real (@instDistribOfSemiring.{0} Real (@CommSemiring.toSemiring.{0} Real Real.instCommSemiring)))) (ec73929_4902_1_690 B) b₂) c → @Eq.{1} Real (@HAdd.hAdd.{0, 0, 0} Real Real Real (@instHAdd.{0} Real (@Distrib.toAdd.{0} Real (@instDistribOfSemiring.{0} Real (@CommSemiring.toSemiring.{0} Real Real.instCommSemiring)))) (ec73929_4902_1_690 B) (@HAdd.hAdd.{0, 0, 0} Real Real Real (@instHAdd.{0} Real (@Distrib.toAdd.{0} Real (@instDistribOfSemiring.{0} Real (@CommSemiring.toSemiring.{0} Real Real.instCommSemiring)))) b₁ b₂)) (@HAdd.hAdd.{0, 0, 0} Real Real Real (@instHAdd.{0} Real (@Distrib.toAdd.{0} Real (@instDistribOfSemiring.{0} Real (@CommSemiring.toSemiring.{0} Real Real.instCommSemiring)))) b₁ c) :=
  fun (B : Real) ↦ @ec73929_4902_1_30 (ec73929_4902_1_690 B)

omit [Fact p.Prime] in
theorem ec73929_4902_1_705 :
    ∀ (K : Real) {b c d : Real}, @Eq.{1} Real (@Inv.inv.{0} Real (@InvOneClass.toInv.{0} Real (@DivInvOneMonoid.toInvOneClass.{0} Real (@DivisionMonoid.toDivInvOneMonoid.{0} Real (@DivisionCommMonoid.toDivisionMonoid.{0} Real (@CommGroupWithZero.toDivisionCommMonoid.{0} Real (@Semifield.toCommGroupWithZero.{0} Real ec73929_4902_1_24)))))) b) c → @Eq.{1} Real (@HMul.hMul.{0, 0, 0} Real Real Real (@instHMul.{0} Real (@Distrib.toMul.{0} Real (@instDistribOfSemiring.{0} Real (@CommSemiring.toSemiring.{0} Real (@Semifield.toCommSemiring.{0} Real ec73929_4902_1_24))))) (ec73929_4902_1_692 K) c) d → @Eq.{1} Real (@HDiv.hDiv.{0, 0, 0} Real Real Real (@instHDiv.{0} Real (@DivInvMonoid.toDiv.{0} Real (@GroupWithZero.toDivInvMonoid.{0} Real (@DivisionSemiring.toGroupWithZero.{0} Real (@Semifield.toDivisionSemiring.{0} Real ec73929_4902_1_24))))) (ec73929_4902_1_692 K) b) d :=
  fun (K : Real) ↦ @ec73929_4902_1_79 (ec73929_4902_1_692 K)

omit [Fact p.Prime] in
theorem ec73929_4902_1_706 :
    ∀ (K : Real) {b b' c : Real}, @Eq.{1} Real K (ec73929_4902_1_692 K) → @Eq.{1} Real b b' → @Eq.{1} Real (@HDiv.hDiv.{0, 0, 0} Real Real Real (@instHDiv.{0} Real (@DivInvMonoid.toDiv.{0} Real (@GroupWithZero.toDivInvMonoid.{0} Real (@DivisionSemiring.toGroupWithZero.{0} Real (@Semifield.toDivisionSemiring.{0} Real ec73929_4902_1_24))))) (ec73929_4902_1_692 K) b') c → @Eq.{1} Real (@HDiv.hDiv.{0, 0, 0} Real Real Real (@instHDiv.{0} Real (@DivInvMonoid.toDiv.{0} Real (@GroupWithZero.toDivInvMonoid.{0} Real (@DivisionSemiring.toGroupWithZero.{0} Real (@Semifield.toDivisionSemiring.{0} Real ec73929_4902_1_24))))) K b) c :=
  fun (K : Real) ↦ @ec73929_4902_1_77 K (ec73929_4902_1_692 K)

omit [Fact p.Prime] in
@[reducible] noncomputable def ec73929_4902_1_735 :
    Real → Real :=
  fun (B : Real) ↦ ec73929_4902_1_282 (ec73929_4902_1_655 B) ec73929_4902_1_243

omit [Fact p.Prime] in
@[reducible] noncomputable def ec73929_4902_1_736 :
    Real → Real :=
  fun (B : Real) ↦ ec73929_4902_1_282 (ec73929_4902_1_652 B) ec73929_4902_1_243

omit [Fact p.Prime] in
@[reducible] noncomputable def ec73929_4902_1_740 :
    Real → Real :=
  fun (B : Real) ↦ ec73929_4902_1_282 (ec73929_4902_1_660 B) ec73929_4902_1_243

omit [Fact p.Prime] in
@[reducible] noncomputable def ec73929_4902_1_741 :
    Real → Real :=
  fun (B : Real) ↦ ec73929_4902_1_282 (ec73929_4902_1_661 B) ec73929_4902_1_243

omit [Fact p.Prime] in
theorem ec73929_4902_1_744 :
    ∀ (B : Real), @Eq.{1} Real (@HMul.hMul.{0, 0, 0} Real Real Real (@instHMul.{0} Real (@Distrib.toMul.{0} Real (@instDistribOfSemiring.{0} Real (@CommSemiring.toSemiring.{0} Real Real.instCommSemiring)))) (@OfNat.ofNat.{0} Real (nat_lit 0) (@Zero.toOfNat0.{0} Real (@MulZeroClass.toZero.{0} Real (@instMulZeroClassOfSemiring.{0} Real (@CommSemiring.toSemiring.{0} Real Real.instCommSemiring))))) (ec73929_4902_1_741 B)) (@OfNat.ofNat.{0} Real (nat_lit 0) (@Zero.toOfNat0.{0} Real (@MulZeroClass.toZero.{0} Real (@instMulZeroClassOfSemiring.{0} Real (@CommSemiring.toSemiring.{0} Real Real.instCommSemiring))))) :=
  fun (B : Real) ↦ ec73929_4902_1_22 (ec73929_4902_1_741 B)

omit [Fact p.Prime] in
theorem ec73929_4902_1_746 :
    ∀ (B : Real), @Eq.{1} Real (@HAdd.hAdd.{0, 0, 0} Real Real Real (@instHAdd.{0} Real (@Distrib.toAdd.{0} Real (@instDistribOfSemiring.{0} Real (@CommSemiring.toSemiring.{0} Real Real.instCommSemiring)))) (ec73929_4902_1_741 B) (@OfNat.ofNat.{0} Real (nat_lit 0) (@Zero.toOfNat0.{0} Real (@MulZeroClass.toZero.{0} Real (@instMulZeroClassOfSemiring.{0} Real (@CommSemiring.toSemiring.{0} Real Real.instCommSemiring)))))) (ec73929_4902_1_741 B) :=
  fun (B : Real) ↦ ec73929_4902_1_23 (ec73929_4902_1_741 B)

omit [Fact p.Prime] in
theorem ec73929_4902_1_747 :
    ∀ (B : Real), @Eq.{1} Real (@HMul.hMul.{0, 0, 0} Real Real Real (@instHMul.{0} Real (@Distrib.toMul.{0} Real (@instDistribOfSemiring.{0} Real (@CommSemiring.toSemiring.{0} Real Real.instCommSemiring)))) (@OfNat.ofNat.{0} Real (nat_lit 0) (@Zero.toOfNat0.{0} Real (@MulZeroClass.toZero.{0} Real (@instMulZeroClassOfSemiring.{0} Real (@CommSemiring.toSemiring.{0} Real Real.instCommSemiring))))) (ec73929_4902_1_740 B)) (@OfNat.ofNat.{0} Real (nat_lit 0) (@Zero.toOfNat0.{0} Real (@MulZeroClass.toZero.{0} Real (@instMulZeroClassOfSemiring.{0} Real (@CommSemiring.toSemiring.{0} Real Real.instCommSemiring))))) :=
  fun (B : Real) ↦ ec73929_4902_1_22 (ec73929_4902_1_740 B)

omit [Fact p.Prime] in
theorem ec73929_4902_1_749 :
    ∀ (B : Real) {b b' c : Real}, @Eq.{1} Real (ec73929_4902_1_329 B) (ec73929_4902_1_690 B) → @Eq.{1} Real b b' → @Eq.{1} Real (@HAdd.hAdd.{0, 0, 0} Real Real Real (@instHAdd.{0} Real (@Distrib.toAdd.{0} Real (@instDistribOfSemiring.{0} Real (@CommSemiring.toSemiring.{0} Real Real.instCommSemiring)))) (ec73929_4902_1_690 B) b') c → @Eq.{1} Real (@HAdd.hAdd.{0, 0, 0} Real Real Real (@instHAdd.{0} Real (@Distrib.toAdd.{0} Real (@instDistribOfSemiring.{0} Real (@CommSemiring.toSemiring.{0} Real Real.instCommSemiring)))) (ec73929_4902_1_329 B) b) c :=
  fun (B : Real) ↦ @ec73929_4902_1_20 (ec73929_4902_1_329 B) (ec73929_4902_1_690 B)

omit [Fact p.Prime] in
@[reducible] noncomputable def ec73929_4902_1_758 :
    Real → Real → Real :=
  fun (B K : Real) ↦ ec73929_4902_1_520 K (ec73929_4902_1_655 B)

omit [Fact p.Prime] in
@[reducible] noncomputable def ec73929_4902_1_759 :
    Real → Real → Real :=
  fun (B K : Real) ↦ ec73929_4902_1_520 K (ec73929_4902_1_652 B)

omit [Fact p.Prime] in
@[reducible] noncomputable def ec73929_4902_1_763 :
    Real → Real → Real :=
  fun (B K : Real) ↦ ec73929_4902_1_520 K (ec73929_4902_1_661 B)

omit [Fact p.Prime] in
@[reducible] noncomputable def ec73929_4902_1_764 :
    Real → Real → Real :=
  fun (B K : Real) ↦ ec73929_4902_1_520 K (ec73929_4902_1_660 B)

omit [Fact p.Prime] in
@[reducible] noncomputable def ec73929_4902_1_788 :
    Real → Real → Real :=
  fun (B K : Real) ↦ ec73929_4902_1_282 (ec73929_4902_1_759 B K) ec73929_4902_1_243

omit [Fact p.Prime] in
@[reducible] noncomputable def ec73929_4902_1_789 :
    Real → Real → Real :=
  fun (B K : Real) ↦ ec73929_4902_1_282 (ec73929_4902_1_758 B K) ec73929_4902_1_243

omit [Fact p.Prime] in
theorem ec73929_4902_1_792 :
    @Eq.{1} Real (ec73929_4902_1_389 ec73929_4902_1_245) (@Nat.rawCast.{0} Real ec73929_4902_1_189 (nat_lit 1)) :=
  @Mathlib.Meta.NormNum.IsNat.to_raw_eq.{0} Real (ec73929_4902_1_389 ec73929_4902_1_245) (nat_lit 1) ec73929_4902_1_189 (@ec73929_4902_1_328 ec73929_4902_1_245 ec73929_4902_1_245 (nat_lit 1) (nat_lit 1) (nat_lit 1) ec73929_4902_1_326 ec73929_4902_1_248 ec73929_4902_1_248 ec73929_4902_1_55)

omit [Fact p.Prime] in
@[reducible] noncomputable def ec73929_4902_1_793 :
    Real → Real → Real :=
  fun (B K : Real) ↦ ec73929_4902_1_282 (ec73929_4902_1_764 B K) ec73929_4902_1_243

omit [Fact p.Prime] in
@[reducible] noncomputable def ec73929_4902_1_794 :
    Real → Real → Real :=
  fun (B K : Real) ↦ ec73929_4902_1_282 (ec73929_4902_1_763 B K) ec73929_4902_1_243

omit [Fact p.Prime] in
theorem ec73929_4902_1_795 :
    @Eq.{1} Real (ec73929_4902_1_273 ec73929_4902_1_252 ec73929_4902_1_245) (@Nat.rawCast.{0} Real ec73929_4902_1_189 (nat_lit 1)) :=
  @Mathlib.Meta.NormNum.IsNat.to_raw_eq.{0} Real (ec73929_4902_1_273 ec73929_4902_1_252 ec73929_4902_1_245) (nat_lit 1) ec73929_4902_1_189 (@ec73929_4902_1_328 ec73929_4902_1_252 ec73929_4902_1_245 (nat_lit 1) (nat_lit 1) (nat_lit 1) ec73929_4902_1_326 (@Mathlib.Meta.NormNum.IsNat.of_raw.{0} Real ec73929_4902_1_190 (nat_lit 1)) ec73929_4902_1_248 ec73929_4902_1_55)

omit [Fact p.Prime] in
theorem ec73929_4902_1_799 :
    ∀ (B K : Real), @Eq.{1} Real (@HAdd.hAdd.{0, 0, 0} Real Real Real (@instHAdd.{0} Real (@Distrib.toAdd.{0} Real (@instDistribOfSemiring.{0} Real (@CommSemiring.toSemiring.{0} Real Real.instCommSemiring)))) (ec73929_4902_1_794 B K) (@OfNat.ofNat.{0} Real (nat_lit 0) (@Zero.toOfNat0.{0} Real (@MulZeroClass.toZero.{0} Real (@instMulZeroClassOfSemiring.{0} Real (@CommSemiring.toSemiring.{0} Real Real.instCommSemiring)))))) (ec73929_4902_1_794 B K) :=
  fun (B K : Real) ↦ ec73929_4902_1_23 (ec73929_4902_1_794 B K)

omit [Fact p.Prime] in
theorem ec73929_4902_1_800 :
    ∀ (B K : Real), @Eq.{1} Real (@HAdd.hAdd.{0, 0, 0} Real Real Real (@instHAdd.{0} Real (@Distrib.toAdd.{0} Real (@instDistribOfSemiring.{0} Real (@CommSemiring.toSemiring.{0} Real Real.instCommSemiring)))) (ec73929_4902_1_793 B K) (@OfNat.ofNat.{0} Real (nat_lit 0) (@Zero.toOfNat0.{0} Real (@MulZeroClass.toZero.{0} Real (@instMulZeroClassOfSemiring.{0} Real (@CommSemiring.toSemiring.{0} Real Real.instCommSemiring)))))) (ec73929_4902_1_793 B K) :=
  fun (B K : Real) ↦ ec73929_4902_1_23 (ec73929_4902_1_793 B K)

omit [Fact p.Prime] in
theorem ec73929_4902_1_801 :
    @Eq.{1} Real ec73929_4902_1_418 (@Nat.rawCast.{0} Real ec73929_4902_1_190 (nat_lit 1)) :=
  @Mathlib.Meta.NormNum.IsNat.to_raw_eq.{0} Real ec73929_4902_1_418 (nat_lit 1) ec73929_4902_1_190 (@Mathlib.Meta.NormNum.IsNNRat.to_isNat.{0} Real ec73929_4902_1_120 ec73929_4902_1_418 (nat_lit 1) (@Mathlib.Meta.NormNum.isNNRat_inv_pos.{0} Real ec73929_4902_1_101 (@FloorSemiring.instCharZero.{0} Real Real.semiring Real.partialOrder (@FloorRing.toFloorSemiring.{0} Real Real.instRing Real.linearOrder Real.instFloorRing)) ec73929_4902_1_245 (nat_lit 0) (nat_lit 1) (@Mathlib.Meta.NormNum.IsNat.to_isNNRat.{0} Real ec73929_4902_1_120 ec73929_4902_1_245 (nat_lit 1) ec73929_4902_1_248)))

omit [Fact p.Prime] in
@[reducible] noncomputable def ec73929_4902_1_803 :
    Real → Real :=
  fun (B : Real) ↦ ec73929_4902_1_647 B (ec73929_4902_1_690 B)

omit [Fact p.Prime] in
theorem ec73929_4902_1_804 :
    @Eq.{1} Real (ec73929_4902_1_347 ec73929_4902_1_245) (@Int.rawCast.{0} Real ec73929_4902_1_118 (Int.negOfNat (nat_lit 1))) :=
  @Mathlib.Meta.NormNum.IsInt.to_raw_eq.{0} Real (ec73929_4902_1_347 ec73929_4902_1_245) (Int.negOfNat (nat_lit 1)) ec73929_4902_1_118 (@Mathlib.Meta.NormNum.isInt_neg.{0} Real ec73929_4902_1_118 ec73929_4902_1_347 ec73929_4902_1_245 (Int.ofNat (nat_lit 1)) (Int.negOfNat (nat_lit 1)) (@Eq.refl.{1} (Real → Real) ec73929_4902_1_347) ec73929_4902_1_456 ec73929_4902_1_59)

omit [Fact p.Prime] in
theorem ec73929_4902_1_809 :
    @Mathlib.Meta.NormNum.IsNat.{0} Real (@AddGroupWithOne.toAddMonoidWithOne.{0} Real (@Ring.toAddGroupWithOne.{0} Real ec73929_4902_1_118)) (ec73929_4902_1_282 ec73929_4902_1_195 ec73929_4902_1_245) (nat_lit 0) :=
  @ec73929_4902_1_157 (ec73929_4902_1_282 ec73929_4902_1_195 ec73929_4902_1_245) (nat_lit 0) (@ec73929_4902_1_351 ec73929_4902_1_195 ec73929_4902_1_245 (Int.negOfNat (nat_lit 1)) (Int.ofNat (nat_lit 1)) (Int.ofNat (nat_lit 0)) ec73929_4902_1_320 ec73929_4902_1_198 ec73929_4902_1_456 ec73929_4902_1_70)

omit [Fact p.Prime] in
theorem ec73929_4902_1_824 :
    ∀ (B : Real), @Eq.{1} Real (@HMul.hMul.{0, 0, 0} Real Real Real (@instHMul.{0} Real (@Distrib.toMul.{0} Real (@instDistribOfSemiring.{0} Real (@CommSemiring.toSemiring.{0} Real Real.instCommSemiring)))) (@HMul.hMul.{0, 0, 0} Real Real Real (@instHMul.{0} Real (@Distrib.toMul.{0} Real (@instDistribOfSemiring.{0} Real (@CommSemiring.toSemiring.{0} Real Real.instCommSemiring)))) (@HPow.hPow.{0, 0, 0} Real Nat Real (@instHPow.{0, 0} Real Nat (@NPow.toPow.{0} Real (@Monoid.toNPow.{0} Real (@Semiring.toMonoid.{0} Real (@CommSemiring.toSemiring.{0} Real Real.instCommSemiring))))) B ec73929_4902_1_249) ec73929_4902_1_245) ec73929_4902_1_245) (@HMul.hMul.{0, 0, 0} Real Real Real (@instHMul.{0} Real (@Distrib.toMul.{0} Real (@instDistribOfSemiring.{0} Real (@CommSemiring.toSemiring.{0} Real Real.instCommSemiring)))) (@HPow.hPow.{0, 0, 0} Real Nat Real (@instHPow.{0, 0} Real Nat (@NPow.toPow.{0} Real (@Monoid.toNPow.{0} Real (@Semiring.toMonoid.{0} Real (@CommSemiring.toSemiring.{0} Real Real.instCommSemiring))))) B ec73929_4902_1_249) ec73929_4902_1_245) :=
  fun (B : Real) ↦ ec73929_4902_1_496 B ec73929_4902_1_249 ec73929_4902_1_792

omit [Fact p.Prime] in
@[reducible] noncomputable def ec73929_4902_1_831 :
    Real → Real → Real :=
  fun (B K : Real) ↦ ec73929_4902_1_643 B (ec73929_4902_1_793 B K)

omit [Fact p.Prime] in
theorem ec73929_4902_1_832 :
    ∀ (B : Real), @Eq.{1} Real (@HMul.hMul.{0, 0, 0} Real Real Real (@instHMul.{0} Real (@Distrib.toMul.{0} Real (@instDistribOfSemiring.{0} Real (@CommSemiring.toSemiring.{0} Real Real.instCommSemiring)))) ec73929_4902_1_245 (@HMul.hMul.{0, 0, 0} Real Real Real (@instHMul.{0} Real (@Distrib.toMul.{0} Real (@instDistribOfSemiring.{0} Real (@CommSemiring.toSemiring.{0} Real Real.instCommSemiring)))) (@HPow.hPow.{0, 0, 0} Real Nat Real (@instHPow.{0, 0} Real Nat (@NPow.toPow.{0} Real (@Monoid.toNPow.{0} Real (@Semiring.toMonoid.{0} Real (@CommSemiring.toSemiring.{0} Real Real.instCommSemiring))))) (ec73929_4902_1_333 B) ec73929_4902_1_249) ec73929_4902_1_245)) (@HMul.hMul.{0, 0, 0} Real Real Real (@instHMul.{0} Real (@Distrib.toMul.{0} Real (@instDistribOfSemiring.{0} Real (@CommSemiring.toSemiring.{0} Real Real.instCommSemiring)))) (@HPow.hPow.{0, 0, 0} Real Nat Real (@instHPow.{0, 0} Real Nat (@NPow.toPow.{0} Real (@Monoid.toNPow.{0} Real (@Semiring.toMonoid.{0} Real (@CommSemiring.toSemiring.{0} Real Real.instCommSemiring))))) (ec73929_4902_1_333 B) ec73929_4902_1_249) ec73929_4902_1_245) :=
  fun (B : Real) ↦ ec73929_4902_1_614 B ec73929_4902_1_249 ec73929_4902_1_792

omit [Fact p.Prime] in
theorem ec73929_4902_1_833 :
    ∀ (B : Real), @Eq.{1} Real (@HMul.hMul.{0, 0, 0} Real Real Real (@instHMul.{0} Real (@Distrib.toMul.{0} Real (@instDistribOfSemiring.{0} Real (@CommSemiring.toSemiring.{0} Real Real.instCommSemiring)))) ec73929_4902_1_245 (@HMul.hMul.{0, 0, 0} Real Real Real (@instHMul.{0} Real (@Distrib.toMul.{0} Real (@instDistribOfSemiring.{0} Real (@CommSemiring.toSemiring.{0} Real Real.instCommSemiring)))) (@HPow.hPow.{0, 0, 0} Real Nat Real (@instHPow.{0, 0} Real Nat (@NPow.toPow.{0} Real (@Monoid.toNPow.{0} Real (@Semiring.toMonoid.{0} Real (@CommSemiring.toSemiring.{0} Real Real.instCommSemiring))))) (ec73929_4902_1_333 B) ec73929_4902_1_247) ec73929_4902_1_245)) (@HMul.hMul.{0, 0, 0} Real Real Real (@instHMul.{0} Real (@Distrib.toMul.{0} Real (@instDistribOfSemiring.{0} Real (@CommSemiring.toSemiring.{0} Real Real.instCommSemiring)))) (@HPow.hPow.{0, 0, 0} Real Nat Real (@instHPow.{0, 0} Real Nat (@NPow.toPow.{0} Real (@Monoid.toNPow.{0} Real (@Semiring.toMonoid.{0} Real (@CommSemiring.toSemiring.{0} Real Real.instCommSemiring))))) (ec73929_4902_1_333 B) ec73929_4902_1_247) ec73929_4902_1_245) :=
  fun (B : Real) ↦ ec73929_4902_1_614 B ec73929_4902_1_247 ec73929_4902_1_792

omit [Fact p.Prime] in
@[reducible] noncomputable def ec73929_4902_1_871 :
    Real → Real → Real :=
  fun (B K : Real) ↦ ec73929_4902_1_647 B (ec73929_4902_1_831 B K)

omit [Fact p.Prime] in
theorem ec73929_4902_1_929 :
    ∀ (B : Real), @Eq.{1} Real B (@HAdd.hAdd.{0, 0, 0} Real Real Real (@instHAdd.{0} Real (@Distrib.toAdd.{0} Real (@instDistribOfSemiring.{0} Real (@CommSemiring.toSemiring.{0} Real Real.instCommSemiring)))) (ec73929_4902_1_572 B) (@OfNat.ofNat.{0} Real (nat_lit 0) (@Zero.toOfNat0.{0} Real (@MulZeroClass.toZero.{0} Real (@instMulZeroClassOfSemiring.{0} Real (@CommSemiring.toSemiring.{0} Real Real.instCommSemiring)))))) :=
  fun (B : Real) ↦ @ec73929_4902_1_45 (ec73929_4902_1_572 B) B ec73929_4902_1_247 ec73929_4902_1_291 (@Eq.mpr.{0} (@Eq.{1} Real (ec73929_4902_1_572 B) (ec73929_4902_1_572 B)) (@Eq.{1} Real (ec73929_4902_1_572 B) (ec73929_4902_1_572 B)) (@id.{0} (@Eq.{1} Prop (@Eq.{1} Real (ec73929_4902_1_572 B) (ec73929_4902_1_572 B)) (@Eq.{1} Real (ec73929_4902_1_572 B) (ec73929_4902_1_572 B))) (ec73929_4902_1_402 (fun (_a : Real) ↦ @Eq.{1} Real (ec73929_4902_1_572 B) (ec73929_4902_1_521 B _a)) ec73929_4902_1_506)) (@Eq.refl.{1} Real (ec73929_4902_1_572 B)))

omit [Fact p.Prime] in
theorem ec73929_4902_1_930 :
    ∀ (K : Real), @Eq.{1} Real K (@HAdd.hAdd.{0, 0, 0} Real Real Real (@instHAdd.{0} Real (@Distrib.toAdd.{0} Real (@instDistribOfSemiring.{0} Real (@CommSemiring.toSemiring.{0} Real Real.instCommSemiring)))) (ec73929_4902_1_571 K) (@OfNat.ofNat.{0} Real (nat_lit 0) (@Zero.toOfNat0.{0} Real (@MulZeroClass.toZero.{0} Real (@instMulZeroClassOfSemiring.{0} Real (@CommSemiring.toSemiring.{0} Real Real.instCommSemiring)))))) :=
  fun (K : Real) ↦ @ec73929_4902_1_45 (ec73929_4902_1_571 K) K ec73929_4902_1_247 ec73929_4902_1_291 (@Eq.mpr.{0} (@Eq.{1} Real (ec73929_4902_1_571 K) (ec73929_4902_1_571 K)) (@Eq.{1} Real (ec73929_4902_1_571 K) (ec73929_4902_1_571 K)) (@id.{0} (@Eq.{1} Prop (@Eq.{1} Real (ec73929_4902_1_571 K) (ec73929_4902_1_571 K)) (@Eq.{1} Real (ec73929_4902_1_571 K) (ec73929_4902_1_571 K))) (ec73929_4902_1_402 (fun (_a : Real) ↦ @Eq.{1} Real (ec73929_4902_1_571 K) (ec73929_4902_1_520 K _a)) ec73929_4902_1_506)) (@Eq.refl.{1} Real (ec73929_4902_1_571 K)))

omit [Fact p.Prime] in
theorem ec73929_4902_1_946 :
    ∀ (B : Real), @Eq.{1} Real (@Inv.inv.{0} Real (@InvOneClass.toInv.{0} Real (@DivInvOneMonoid.toInvOneClass.{0} Real (@DivisionMonoid.toDivInvOneMonoid.{0} Real (@DivisionCommMonoid.toDivisionMonoid.{0} Real (@CommGroupWithZero.toDivisionCommMonoid.{0} Real (@Semifield.toCommGroupWithZero.{0} Real ec73929_4902_1_24)))))) (@HAdd.hAdd.{0, 0, 0} Real Real Real (@instHAdd.{0} Real (@Distrib.toAdd.{0} Real (@instDistribOfSemiring.{0} Real (@CommSemiring.toSemiring.{0} Real (@Semifield.toCommSemiring.{0} Real ec73929_4902_1_24))))) (ec73929_4902_1_573 B) (@OfNat.ofNat.{0} Real (nat_lit 0) (@Zero.toOfNat0.{0} Real (@MulZeroClass.toZero.{0} Real (@instMulZeroClassOfSemiring.{0} Real (@CommSemiring.toSemiring.{0} Real (@Semifield.toCommSemiring.{0} Real ec73929_4902_1_24)))))))) (@HAdd.hAdd.{0, 0, 0} Real Real Real (@instHAdd.{0} Real (@Distrib.toAdd.{0} Real (@instDistribOfSemiring.{0} Real (@CommSemiring.toSemiring.{0} Real (@Semifield.toCommSemiring.{0} Real ec73929_4902_1_24))))) (ec73929_4902_1_660 B) (@OfNat.ofNat.{0} Real (nat_lit 0) (@Zero.toOfNat0.{0} Real (@MulZeroClass.toZero.{0} Real (@instMulZeroClassOfSemiring.{0} Real (@CommSemiring.toSemiring.{0} Real (@Semifield.toCommSemiring.{0} Real ec73929_4902_1_24))))))) :=
  fun (B : Real) ↦ @ec73929_4902_1_82 (ec73929_4902_1_573 B) (ec73929_4902_1_660 B) (@ec73929_4902_1_116 B ec73929_4902_1_249 ec73929_4902_1_245 (ec73929_4902_1_333 B) ec73929_4902_1_252 (ec73929_4902_1_660 B) (ec73929_4902_1_350 B) ec73929_4902_1_801 (@Eq.rec.{0, 1} Real (ec73929_4902_1_660 B) (fun (x : Real) (h : @Eq.{1} Real (ec73929_4902_1_660 B) x) ↦ @Eq.{1} Real (ec73929_4902_1_60 (@instHMul.{0} Real (@Distrib.toMul.{0} Real (@instDistribOfSemiring.{0} Real (@CommSemiring.toSemiring.{0} Real (@Semifield.toCommSemiring.{0} Real ec73929_4902_1_24))))) ec73929_4902_1_252 x) (ec73929_4902_1_660 B)) (ec73929_4902_1_616 B ec73929_4902_1_249 ec73929_4902_1_795) (ec73929_4902_1_660 B) (@Eq.symm.{1} Real (ec73929_4902_1_660 B) (ec73929_4902_1_660 B) (@Eq.mpr.{0} (@Eq.{1} Real (ec73929_4902_1_660 B) (ec73929_4902_1_660 B)) (@Eq.{1} Real (ec73929_4902_1_660 B) (ec73929_4902_1_660 B)) (@id.{0} (@Eq.{1} Prop (@Eq.{1} Real (ec73929_4902_1_660 B) (ec73929_4902_1_660 B)) (@Eq.{1} Real (ec73929_4902_1_660 B) (ec73929_4902_1_660 B))) (ec73929_4902_1_402 (fun (_a : Real) ↦ @Eq.{1} Real (ec73929_4902_1_660 B) (ec73929_4902_1_627 B _a)) ec73929_4902_1_506)) (@Eq.refl.{1} Real (ec73929_4902_1_660 B))))))

omit [Fact p.Prime] in
theorem ec73929_4902_1_947 :
    ∀ (B : Real), @Eq.{1} Real (@Inv.inv.{0} Real (@InvOneClass.toInv.{0} Real (@DivInvOneMonoid.toInvOneClass.{0} Real (@DivisionMonoid.toDivInvOneMonoid.{0} Real (@DivisionCommMonoid.toDivisionMonoid.{0} Real (@CommGroupWithZero.toDivisionCommMonoid.{0} Real (@Semifield.toCommGroupWithZero.{0} Real ec73929_4902_1_24)))))) (@HAdd.hAdd.{0, 0, 0} Real Real Real (@instHAdd.{0} Real (@Distrib.toAdd.{0} Real (@instDistribOfSemiring.{0} Real (@CommSemiring.toSemiring.{0} Real (@Semifield.toCommSemiring.{0} Real ec73929_4902_1_24))))) (ec73929_4902_1_572 B) (@OfNat.ofNat.{0} Real (nat_lit 0) (@Zero.toOfNat0.{0} Real (@MulZeroClass.toZero.{0} Real (@instMulZeroClassOfSemiring.{0} Real (@CommSemiring.toSemiring.{0} Real (@Semifield.toCommSemiring.{0} Real ec73929_4902_1_24)))))))) (@HAdd.hAdd.{0, 0, 0} Real Real Real (@instHAdd.{0} Real (@Distrib.toAdd.{0} Real (@instDistribOfSemiring.{0} Real (@CommSemiring.toSemiring.{0} Real (@Semifield.toCommSemiring.{0} Real ec73929_4902_1_24))))) (ec73929_4902_1_661 B) (@OfNat.ofNat.{0} Real (nat_lit 0) (@Zero.toOfNat0.{0} Real (@MulZeroClass.toZero.{0} Real (@instMulZeroClassOfSemiring.{0} Real (@CommSemiring.toSemiring.{0} Real (@Semifield.toCommSemiring.{0} Real ec73929_4902_1_24))))))) :=
  fun (B : Real) ↦ @ec73929_4902_1_82 (ec73929_4902_1_572 B) (ec73929_4902_1_661 B) (@ec73929_4902_1_116 B ec73929_4902_1_247 ec73929_4902_1_245 (ec73929_4902_1_333 B) ec73929_4902_1_252 (ec73929_4902_1_661 B) (ec73929_4902_1_350 B) ec73929_4902_1_801 (@Eq.rec.{0, 1} Real (ec73929_4902_1_661 B) (fun (x : Real) (h : @Eq.{1} Real (ec73929_4902_1_661 B) x) ↦ @Eq.{1} Real (ec73929_4902_1_60 (@instHMul.{0} Real (@Distrib.toMul.{0} Real (@instDistribOfSemiring.{0} Real (@CommSemiring.toSemiring.{0} Real (@Semifield.toCommSemiring.{0} Real ec73929_4902_1_24))))) ec73929_4902_1_252 x) (ec73929_4902_1_661 B)) (ec73929_4902_1_616 B ec73929_4902_1_247 ec73929_4902_1_795) (ec73929_4902_1_661 B) (@Eq.symm.{1} Real (ec73929_4902_1_661 B) (ec73929_4902_1_661 B) (@Eq.mpr.{0} (@Eq.{1} Real (ec73929_4902_1_661 B) (ec73929_4902_1_661 B)) (@Eq.{1} Real (ec73929_4902_1_661 B) (ec73929_4902_1_661 B)) (@id.{0} (@Eq.{1} Prop (@Eq.{1} Real (ec73929_4902_1_661 B) (ec73929_4902_1_661 B)) (@Eq.{1} Real (ec73929_4902_1_661 B) (ec73929_4902_1_661 B))) (ec73929_4902_1_402 (fun (_a : Real) ↦ @Eq.{1} Real (ec73929_4902_1_661 B) (ec73929_4902_1_629 B _a)) ec73929_4902_1_506)) (@Eq.refl.{1} Real (ec73929_4902_1_661 B))))))

omit [Fact p.Prime] in
theorem ec73929_4902_1_960 :
    ∀ (B : Real), @Eq.{1} Real (@HPow.hPow.{0, 0, 0} Real Nat Real (@instHPow.{0, 0} Real Nat (@NPow.toPow.{0} Real (@Monoid.toNPow.{0} Real (@Semiring.toMonoid.{0} Real (@CommSemiring.toSemiring.{0} Real Real.instCommSemiring))))) B ec73929_4902_1_73) (ec73929_4902_1_690 B) :=
  fun (B : Real) ↦ @Mathlib.Tactic.Ring.Common.pow_congr.{0} Real Real.instCommSemiring B (ec73929_4902_1_688 B) (ec73929_4902_1_690 B) ec73929_4902_1_73 (@HAdd.hAdd.{0, 0, 0} Nat Nat Nat (@instHAdd.{0} Nat (@Distrib.toAdd.{0} Nat ec73929_4902_1_92)) ec73929_4902_1_249 (ec73929_4902_1_2 (@Zero.toOfNat0.{0} Nat (@MulZeroClass.toZero.{0} Nat (@instMulZeroClassOfSemiring.{0} Nat ec73929_4902_1_7))))) (ec73929_4902_1_929 B) (@Mathlib.Tactic.Ring.cast_pos.{0} Nat Nat.instCommSemiring ec73929_4902_1_73 (nat_lit 3) (@Mathlib.Meta.NormNum.isNat_ofNat.{0} Nat Nat.instAddMonoidWithOne ec73929_4902_1_73 (nat_lit 3) (@Eq.refl.{1} Nat ec73929_4902_1_73))) (@Mathlib.Tactic.Ring.Common.pow_add.{0} Real Real.instCommSemiring (ec73929_4902_1_688 B) (ec73929_4902_1_690 B) ec73929_4902_1_492 ec73929_4902_1_249 ec73929_4902_1_99 (ec73929_4902_1_690 B) (@Mathlib.Tactic.Ring.Common.single_pow.{0} Real Real.instCommSemiring (ec73929_4902_1_572 B) (ec73929_4902_1_573 B) ec73929_4902_1_249 (@Mathlib.Tactic.Ring.Common.mul_pow_mul.{0} Real Real.instCommSemiring ec73929_4902_1_245 ec73929_4902_1_245 ec73929_4902_1_247 ec73929_4902_1_249 ec73929_4902_1_249 B (ec73929_4902_1_573 B) (ec73929_4902_1_573 B) (@Mathlib.Meta.NormNum.IsNat.to_raw_eq.{0} Nat (ec73929_4902_1_264 ec73929_4902_1_247 ec73929_4902_1_249) (nat_lit 3) ec73929_4902_1_187 (@Mathlib.Meta.NormNum.isNat_mul.{0} Nat ec73929_4902_1_7 ec73929_4902_1_264 ec73929_4902_1_247 ec73929_4902_1_249 (nat_lit 1) (nat_lit 3) (nat_lit 3) (@Eq.refl.{1} (Nat → Nat → Nat) ec73929_4902_1_264) (ec73929_4902_1_214 (nat_lit 1)) (ec73929_4902_1_214 (nat_lit 3)) (@Eq.refl.{1} Nat (nat_lit 3)))) (@Mathlib.Tactic.Ring.Common.one_pow.{0} Real Real.instCommSemiring ec73929_4902_1_245 ec73929_4902_1_249 (@Mathlib.Meta.NormNum.IsNat.mk.{0} Real ec73929_4902_1_189 ec73929_4902_1_245 ec73929_4902_1_102 ec73929_4902_1_289)) (@Eq.mpr.{0} (@Eq.{1} Real (ec73929_4902_1_573 B) (ec73929_4902_1_573 B)) (@Eq.{1} Real (ec73929_4902_1_573 B) (ec73929_4902_1_573 B)) (@id.{0} (@Eq.{1} Prop (@Eq.{1} Real (ec73929_4902_1_573 B) (ec73929_4902_1_573 B)) (@Eq.{1} Real (ec73929_4902_1_573 B) (ec73929_4902_1_573 B))) (ec73929_4902_1_402 (fun (_a : Real) ↦ @Eq.{1} Real (ec73929_4902_1_573 B) (ec73929_4902_1_518 B _a)) ec73929_4902_1_506)) (@Eq.refl.{1} Real (ec73929_4902_1_573 B))) (ec73929_4902_1_824 B))) (@Mathlib.Tactic.Ring.Common.pow_zero.{0} Real Real.instCommSemiring (ec73929_4902_1_688 B) ec73929_4902_1_245 ec73929_4902_1_289) (@ec73929_4902_1_34 (ec73929_4902_1_573 B) ec73929_4902_1_243 ec73929_4902_1_492 (ec73929_4902_1_690 B) ec73929_4902_1_243 (ec73929_4902_1_690 B) (@ec73929_4902_1_26 (ec73929_4902_1_573 B) ec73929_4902_1_245 ec73929_4902_1_243 (ec73929_4902_1_573 B) ec73929_4902_1_243 (ec73929_4902_1_690 B) (ec73929_4902_1_824 B) (ec73929_4902_1_11 (ec73929_4902_1_573 B)) (ec73929_4902_1_698 B)) (ec73929_4902_1_22 ec73929_4902_1_492) (ec73929_4902_1_698 B)))

/-! ## Single correction -/

omit [Fact p.Prime] in
@[reducible] noncomputable def ec73929_5836_1_0 :
    (p : Nat) → Mul.{0} (ZMod p) → HMul.{0, 0, 0} (ZMod p) (ZMod p) (ZMod p) :=
  fun (p : Nat) ↦ @instHMul.{0} (ZMod p)

omit [Fact p.Prime] in
theorem ec73929_5836_1_1 :
    ∀ (b : Real), @Eq.{1} Real (@HAdd.hAdd.{0, 0, 0} Real Real Real (@instHAdd.{0} Real (@Distrib.toAdd.{0} Real (@instDistribOfSemiring.{0} Real (@CommSemiring.toSemiring.{0} Real Real.instCommSemiring)))) (@OfNat.ofNat.{0} Real (nat_lit 0) (@Zero.toOfNat0.{0} Real (@MulZeroClass.toZero.{0} Real (@instMulZeroClassOfSemiring.{0} Real (@CommSemiring.toSemiring.{0} Real Real.instCommSemiring))))) b) b :=
  @Mathlib.Tactic.Ring.Common.add_pf_zero_add.{0} Real Real.instCommSemiring

omit [Fact p.Prime] in
@[reducible] noncomputable def ec73929_5836_1_2 :
    (p : Nat) → MulOneClass.{0} (ZMod p) → MulOne.{0} (ZMod p) :=
  fun (p : Nat) ↦ @MulOneClass.toMulOne.{0} (ZMod p)

omit [Fact p.Prime] in
@[reducible] noncomputable def ec73929_5836_1_3 :
    OfNat.{0} Real (nat_lit 2) → Real :=
  @OfNat.ofNat.{0} Real (nat_lit 2)

omit [Fact p.Prime] in
@[reducible] noncomputable def ec73929_5836_1_4 :
    OfNat.{0} Nat (nat_lit 0) → Nat :=
  @OfNat.ofNat.{0} Nat (nat_lit 0)

omit [Fact p.Prime] in
theorem ec73929_5836_1_5 :
    ∀ {a b₃ c : Real} (b₁ : Real) (b₂ : Nat), @Eq.{1} Real (@HMul.hMul.{0, 0, 0} Real Real Real (@instHMul.{0} Real (@Distrib.toMul.{0} Real (@instDistribOfSemiring.{0} Real (@CommSemiring.toSemiring.{0} Real Real.instCommSemiring)))) a b₃) c → @Eq.{1} Real (@HMul.hMul.{0, 0, 0} Real Real Real (@instHMul.{0} Real (@Distrib.toMul.{0} Real (@instDistribOfSemiring.{0} Real (@CommSemiring.toSemiring.{0} Real Real.instCommSemiring)))) a (@HMul.hMul.{0, 0, 0} Real Real Real (@instHMul.{0} Real (@Distrib.toMul.{0} Real (@instDistribOfSemiring.{0} Real (@CommSemiring.toSemiring.{0} Real Real.instCommSemiring)))) (@HPow.hPow.{0, 0, 0} Real Nat Real (@instHPow.{0, 0} Real Nat (@NPow.toPow.{0} Real (@Monoid.toNPow.{0} Real (@Semiring.toMonoid.{0} Real (@CommSemiring.toSemiring.{0} Real Real.instCommSemiring))))) b₁ b₂) b₃)) (@HMul.hMul.{0, 0, 0} Real Real Real (@instHMul.{0} Real (@Distrib.toMul.{0} Real (@instDistribOfSemiring.{0} Real (@CommSemiring.toSemiring.{0} Real Real.instCommSemiring)))) (@HPow.hPow.{0, 0, 0} Real Nat Real (@instHPow.{0, 0} Real Nat (@NPow.toPow.{0} Real (@Monoid.toNPow.{0} Real (@Semiring.toMonoid.{0} Real (@CommSemiring.toSemiring.{0} Real Real.instCommSemiring))))) b₁ b₂) c) :=
  @Mathlib.Tactic.Ring.Common.mul_pf_right.{0} Real Real.instCommSemiring

omit [Fact p.Prime] in
@[reducible] noncomputable def ec73929_5836_1_6 :
    Zero.{0} Nat :=
  @MulZeroClass.toZero.{0} Nat Nat.instMulZeroClass

omit [Fact p.Prime] in
@[reducible] noncomputable def ec73929_5836_1_7 :
    Semiring.{0} Nat :=
  @CommSemiring.toSemiring.{0} Nat Nat.instCommSemiring

omit [Fact p.Prime] in
@[reducible] noncomputable def ec73929_5836_1_9 :
    (p : Nat) → Semiring.{0} (ZMod p) → Monoid.{0} (ZMod p) :=
  fun (p : Nat) ↦ @Semiring.toMonoid.{0} (ZMod p)

omit [Fact p.Prime] in
theorem ec73929_5836_1_10 :
    ∀ {a₁ a₂ b₁ b₂ c : Real}, @Mathlib.Meta.NormNum.IsNat.{0} Real (@AddCommMonoidWithOne.toAddMonoidWithOne.{0} Real (@NonAssocSemiring.toAddCommMonoidWithOne.{0} Real (@Semiring.toNonAssocSemiring.{0} Real (@CommSemiring.toSemiring.{0} Real Real.instCommSemiring)))) (@HAdd.hAdd.{0, 0, 0} Real Real Real (@instHAdd.{0} Real (@Distrib.toAdd.{0} Real (@instDistribOfSemiring.{0} Real (@CommSemiring.toSemiring.{0} Real Real.instCommSemiring)))) a₁ b₁) (nat_lit 0) → @Eq.{1} Real (@HAdd.hAdd.{0, 0, 0} Real Real Real (@instHAdd.{0} Real (@Distrib.toAdd.{0} Real (@instDistribOfSemiring.{0} Real (@CommSemiring.toSemiring.{0} Real Real.instCommSemiring)))) a₂ b₂) c → @Eq.{1} Real (@HAdd.hAdd.{0, 0, 0} Real Real Real (@instHAdd.{0} Real (@Distrib.toAdd.{0} Real (@instDistribOfSemiring.{0} Real (@CommSemiring.toSemiring.{0} Real Real.instCommSemiring)))) (@HAdd.hAdd.{0, 0, 0} Real Real Real (@instHAdd.{0} Real (@Distrib.toAdd.{0} Real (@instDistribOfSemiring.{0} Real (@CommSemiring.toSemiring.{0} Real Real.instCommSemiring)))) a₁ a₂) (@HAdd.hAdd.{0, 0, 0} Real Real Real (@instHAdd.{0} Real (@Distrib.toAdd.{0} Real (@instDistribOfSemiring.{0} Real (@CommSemiring.toSemiring.{0} Real Real.instCommSemiring)))) b₁ b₂)) c :=
  @Mathlib.Tactic.Ring.Common.add_pf_add_overlap_zero.{0} Real Real.instCommSemiring

omit [Fact p.Prime] in
theorem ec73929_5836_1_11 :
    ∀ (a : Real), @Eq.{1} Real (@HMul.hMul.{0, 0, 0} Real Real Real (@instHMul.{0} Real (@Distrib.toMul.{0} Real (@instDistribOfSemiring.{0} Real (@CommSemiring.toSemiring.{0} Real Real.instCommSemiring)))) a (@OfNat.ofNat.{0} Real (nat_lit 0) (@Zero.toOfNat0.{0} Real (@MulZeroClass.toZero.{0} Real (@instMulZeroClassOfSemiring.{0} Real (@CommSemiring.toSemiring.{0} Real Real.instCommSemiring)))))) (@OfNat.ofNat.{0} Real (nat_lit 0) (@Zero.toOfNat0.{0} Real (@MulZeroClass.toZero.{0} Real (@instMulZeroClassOfSemiring.{0} Real (@CommSemiring.toSemiring.{0} Real Real.instCommSemiring))))) :=
  @Mathlib.Tactic.Ring.Common.mul_zero.{0} Real Real.instCommSemiring

omit [Fact p.Prime] in
theorem ec73929_5836_1_12 :
    ∀ {a a' b b' c : Real}, @Eq.{1} Real a a' → @Eq.{1} Real b b' → @Eq.{1} Real (@HMul.hMul.{0, 0, 0} Real Real Real (@instHMul.{0} Real (@Distrib.toMul.{0} Real (@instDistribOfSemiring.{0} Real (@CommSemiring.toSemiring.{0} Real Real.instCommSemiring)))) a' b') c → @Eq.{1} Real (@HMul.hMul.{0, 0, 0} Real Real Real (@instHMul.{0} Real (@Distrib.toMul.{0} Real (@instDistribOfSemiring.{0} Real (@CommSemiring.toSemiring.{0} Real Real.instCommSemiring)))) a b) c :=
  @Mathlib.Tactic.Ring.Common.mul_congr.{0} Real Real.instCommSemiring

omit [Fact p.Prime] in
@[reducible] noncomputable def ec73929_5836_1_13 :
    OfNat.{0} Real (nat_lit 0) → Real :=
  @OfNat.ofNat.{0} Real (nat_lit 0)

omit [Fact p.Prime] in
theorem ec73929_5836_1_14 :
    ∀ (a₁ : Real) (a₂ : Nat) {a₃ b : Real}, @Eq.{1} Real (@Neg.neg.{0} Real (@NegZeroClass.toNeg.{0} Real (@SubNegZeroMonoid.toNegZeroClass.{0} Real (@SubtractionMonoid.toSubNegZeroMonoid.{0} Real (@SubtractionCommMonoid.toSubtractionMonoid.{0} Real (@AddCommGroup.toDivisionAddCommMonoid.{0} Real (@Ring.toAddCommGroup.{0} Real (@CommRing.toRing.{0} Real Real.commRing))))))) a₃) b → @Eq.{1} Real (@Neg.neg.{0} Real (@NegZeroClass.toNeg.{0} Real (@SubNegZeroMonoid.toNegZeroClass.{0} Real (@SubtractionMonoid.toSubNegZeroMonoid.{0} Real (@SubtractionCommMonoid.toSubtractionMonoid.{0} Real (@AddCommGroup.toDivisionAddCommMonoid.{0} Real (@Ring.toAddCommGroup.{0} Real (@CommRing.toRing.{0} Real Real.commRing))))))) (@HMul.hMul.{0, 0, 0} Real Real Real (@instHMul.{0} Real (@Distrib.toMul.{0} Real (@instDistribOfSemiring.{0} Real (@CommSemiring.toSemiring.{0} Real (@CommRing.toCommSemiring.{0} Real Real.commRing))))) (@HPow.hPow.{0, 0, 0} Real Nat Real (@instHPow.{0, 0} Real Nat (@NPow.toPow.{0} Real (@Monoid.toNPow.{0} Real (@Semiring.toMonoid.{0} Real (@CommSemiring.toSemiring.{0} Real (@CommRing.toCommSemiring.{0} Real Real.commRing)))))) a₁ a₂) a₃)) (@HMul.hMul.{0, 0, 0} Real Real Real (@instHMul.{0} Real (@Distrib.toMul.{0} Real (@instDistribOfSemiring.{0} Real (@CommSemiring.toSemiring.{0} Real (@CommRing.toCommSemiring.{0} Real Real.commRing))))) (@HPow.hPow.{0, 0, 0} Real Nat Real (@instHPow.{0, 0} Real Nat (@NPow.toPow.{0} Real (@Monoid.toNPow.{0} Real (@Semiring.toMonoid.{0} Real (@CommSemiring.toSemiring.{0} Real (@CommRing.toCommSemiring.{0} Real Real.commRing)))))) a₁ a₂) b) :=
  @Mathlib.Tactic.Ring.Common.neg_mul.{0} Real Real.commRing

omit [Fact p.Prime] in
@[reducible] noncomputable def ec73929_5836_1_15 :
    NatCast.{0} Real → Nat.AtLeastTwo (nat_lit 2) → OfNat.{0} Real (nat_lit 2) :=
  @instOfNatAtLeastTwo.{0} Real (nat_lit 2)

omit [Fact p.Prime] in
@[reducible] noncomputable def ec73929_5836_1_16 :
    (p : Nat) → {M : Type} → (inst : Semiring.{0} (ZMod p)) → Add.{0} M → Mul.{0} (@AddMonoidAlgebra.{0, 0} (ZMod p) M inst) :=
  fun (p : Nat) ↦ @AddMonoidAlgebra.instMul.{0, 0} (ZMod p)

omit [Fact p.Prime] in
@[reducible] noncomputable def ec73929_5836_1_17 :
    (p : Nat) → (inst : MulOne.{0} (ZMod p)) → @MonoidHom.{0, 0} (ZMod p) (ZMod p) inst inst :=
  fun (p : Nat) ↦ @MonoidHom.id.{0} (ZMod p)

omit [Fact p.Prime] in
theorem ec73929_5836_1_18 :
    @Eq.{1} Real (@Neg.neg.{0} Real (@NegZeroClass.toNeg.{0} Real (@SubNegZeroMonoid.toNegZeroClass.{0} Real (@SubtractionMonoid.toSubNegZeroMonoid.{0} Real (@SubtractionCommMonoid.toSubtractionMonoid.{0} Real (@AddCommGroup.toDivisionAddCommMonoid.{0} Real (@Ring.toAddCommGroup.{0} Real (@CommRing.toRing.{0} Real Real.commRing))))))) (@OfNat.ofNat.{0} Real (nat_lit 0) (@Zero.toOfNat0.{0} Real (@MulZeroClass.toZero.{0} Real (@instMulZeroClassOfSemiring.{0} Real (@CommSemiring.toSemiring.{0} Real (@CommRing.toCommSemiring.{0} Real Real.commRing))))))) (@OfNat.ofNat.{0} Real (nat_lit 0) (@Zero.toOfNat0.{0} Real (@MulZeroClass.toZero.{0} Real (@instMulZeroClassOfSemiring.{0} Real (@CommSemiring.toSemiring.{0} Real (@CommRing.toCommSemiring.{0} Real Real.commRing)))))) :=
  @Mathlib.Tactic.Ring.Common.neg_zero.{0} Real Real.commRing

omit [Fact p.Prime] in
theorem ec73929_5836_1_19 :
    ∀ {a₂ b c : Real} (a₁ : Real), @Eq.{1} Real (@HAdd.hAdd.{0, 0, 0} Real Real Real (@instHAdd.{0} Real (@Distrib.toAdd.{0} Real (@instDistribOfSemiring.{0} Real (@CommSemiring.toSemiring.{0} Real Real.instCommSemiring)))) a₂ b) c → @Eq.{1} Real (@HAdd.hAdd.{0, 0, 0} Real Real Real (@instHAdd.{0} Real (@Distrib.toAdd.{0} Real (@instDistribOfSemiring.{0} Real (@CommSemiring.toSemiring.{0} Real Real.instCommSemiring)))) (@HAdd.hAdd.{0, 0, 0} Real Real Real (@instHAdd.{0} Real (@Distrib.toAdd.{0} Real (@instDistribOfSemiring.{0} Real (@CommSemiring.toSemiring.{0} Real Real.instCommSemiring)))) a₁ a₂) b) (@HAdd.hAdd.{0, 0, 0} Real Real Real (@instHAdd.{0} Real (@Distrib.toAdd.{0} Real (@instDistribOfSemiring.{0} Real (@CommSemiring.toSemiring.{0} Real Real.instCommSemiring)))) a₁ c) :=
  @Mathlib.Tactic.Ring.Common.add_pf_add_lt.{0} Real Real.instCommSemiring

omit [Fact p.Prime] in
@[reducible] noncomputable def ec73929_5836_1_20 :
    (p : Nat) → Fact (Nat.Prime p) → Field.{0} (ZMod p) :=
  fun (p : Nat) (ec_h0 : Fact (Nat.Prime p)) ↦ @ZMod.instField p ec_h0

omit [Fact p.Prime] in
theorem ec73929_5836_1_21 :
    ∀ {a a' b b' c : Real}, @Eq.{1} Real a a' → @Eq.{1} Real b b' → @Eq.{1} Real (@HSub.hSub.{0, 0, 0} Real Real Real (@instHSub.{0} Real (@SubNegMonoid.toSub.{0} Real (@AddGroup.toSubNegMonoid.{0} Real (@AddGroupWithOne.toAddGroup.{0} Real (@Ring.toAddGroupWithOne.{0} Real (@CommRing.toRing.{0} Real Real.commRing)))))) a' b') c → @Eq.{1} Real (@HSub.hSub.{0, 0, 0} Real Real Real (@instHSub.{0} Real (@SubNegMonoid.toSub.{0} Real (@AddGroup.toSubNegMonoid.{0} Real (@AddGroupWithOne.toAddGroup.{0} Real (@Ring.toAddGroupWithOne.{0} Real (@CommRing.toRing.{0} Real Real.commRing)))))) a b) c :=
  @Mathlib.Tactic.Ring.Common.sub_congr.{0} Real Real.commRing

omit [Fact p.Prime] in
@[reducible] noncomputable def ec73929_5836_1_22 :
    Semiring.{0} Real :=
  @CommSemiring.toSemiring.{0} Real Real.instCommSemiring

omit [Fact p.Prime] in
theorem ec73929_5836_1_23 :
    ∀ {a a' b b' c : Real}, @Eq.{1} Real a a' → @Eq.{1} Real b b' → @Eq.{1} Real (@HAdd.hAdd.{0, 0, 0} Real Real Real (@instHAdd.{0} Real (@Distrib.toAdd.{0} Real (@instDistribOfSemiring.{0} Real (@CommSemiring.toSemiring.{0} Real Real.instCommSemiring)))) a' b') c → @Eq.{1} Real (@HAdd.hAdd.{0, 0, 0} Real Real Real (@instHAdd.{0} Real (@Distrib.toAdd.{0} Real (@instDistribOfSemiring.{0} Real (@CommSemiring.toSemiring.{0} Real Real.instCommSemiring)))) a b) c :=
  @Mathlib.Tactic.Ring.Common.add_congr.{0} Real Real.instCommSemiring

omit [Fact p.Prime] in
theorem ec73929_5836_1_24 :
    ∀ (b : Real), @Eq.{1} Real (@HMul.hMul.{0, 0, 0} Real Real Real (@instHMul.{0} Real (@Distrib.toMul.{0} Real (@instDistribOfSemiring.{0} Real (@CommSemiring.toSemiring.{0} Real Real.instCommSemiring)))) (@OfNat.ofNat.{0} Real (nat_lit 0) (@Zero.toOfNat0.{0} Real (@MulZeroClass.toZero.{0} Real (@instMulZeroClassOfSemiring.{0} Real (@CommSemiring.toSemiring.{0} Real Real.instCommSemiring))))) b) (@OfNat.ofNat.{0} Real (nat_lit 0) (@Zero.toOfNat0.{0} Real (@MulZeroClass.toZero.{0} Real (@instMulZeroClassOfSemiring.{0} Real (@CommSemiring.toSemiring.{0} Real Real.instCommSemiring))))) :=
  @Mathlib.Tactic.Ring.Common.zero_mul.{0} Real Real.instCommSemiring

omit [Fact p.Prime] in
theorem ec73929_5836_1_25 :
    ∀ {a b c : Real} (x : Real) (e : Nat), @Eq.{1} Real (@HAdd.hAdd.{0, 0, 0} Real Real Real (@instHAdd.{0} Real (@Distrib.toAdd.{0} Real (@instDistribOfSemiring.{0} Real (@CommSemiring.toSemiring.{0} Real Real.instCommSemiring)))) a b) c → @Eq.{1} Real (@HAdd.hAdd.{0, 0, 0} Real Real Real (@instHAdd.{0} Real (@Distrib.toAdd.{0} Real (@instDistribOfSemiring.{0} Real (@CommSemiring.toSemiring.{0} Real Real.instCommSemiring)))) (@HMul.hMul.{0, 0, 0} Real Real Real (@instHMul.{0} Real (@Distrib.toMul.{0} Real (@instDistribOfSemiring.{0} Real (@CommSemiring.toSemiring.{0} Real Real.instCommSemiring)))) (@HPow.hPow.{0, 0, 0} Real Nat Real (@instHPow.{0, 0} Real Nat (@NPow.toPow.{0} Real (@Monoid.toNPow.{0} Real (@Semiring.toMonoid.{0} Real (@CommSemiring.toSemiring.{0} Real Real.instCommSemiring))))) x e) a) (@HMul.hMul.{0, 0, 0} Real Real Real (@instHMul.{0} Real (@Distrib.toMul.{0} Real (@instDistribOfSemiring.{0} Real (@CommSemiring.toSemiring.{0} Real Real.instCommSemiring)))) (@HPow.hPow.{0, 0, 0} Real Nat Real (@instHPow.{0, 0} Real Nat (@NPow.toPow.{0} Real (@Monoid.toNPow.{0} Real (@Semiring.toMonoid.{0} Real (@CommSemiring.toSemiring.{0} Real Real.instCommSemiring))))) x e) b)) (@HMul.hMul.{0, 0, 0} Real Real Real (@instHMul.{0} Real (@Distrib.toMul.{0} Real (@instDistribOfSemiring.{0} Real (@CommSemiring.toSemiring.{0} Real Real.instCommSemiring)))) (@HPow.hPow.{0, 0, 0} Real Nat Real (@instHPow.{0, 0} Real Nat (@NPow.toPow.{0} Real (@Monoid.toNPow.{0} Real (@Semiring.toMonoid.{0} Real (@CommSemiring.toSemiring.{0} Real Real.instCommSemiring))))) x e) c) :=
  @Mathlib.Tactic.Ring.Common.add_overlap_pf.{0} Real Real.instCommSemiring

omit [Fact p.Prime] in
@[reducible] noncomputable def ec73929_5836_1_26 :
    (p : Nat) → {A : Type} → {x : CommSemiring.{0} (ZMod p)} → {x_1 : Semiring.{0} A} → @Algebra.{0, 0} (ZMod p) A x x_1 → @Module.{0, 0} (ZMod p) A (@CommSemiring.toSemiring.{0} (ZMod p) x) (@Semiring.toAddCommMonoid.{0} A x_1) :=
  fun (p : Nat) ↦ @Algebra.toModule.{0, 0} (ZMod p)

omit [Fact p.Prime] in
theorem ec73929_5836_1_27 :
    ∀ {a₁ a₂ : Real} (f : Real → Prop), @Eq.{1} Real a₁ a₂ → @Eq.{1} Prop (f a₁) (f a₂) :=
  @congrArg.{1, 1} Real Prop

omit [Fact p.Prime] in
theorem ec73929_5836_1_28 :
    ∀ (a : Real), @Eq.{1} Real (@HAdd.hAdd.{0, 0, 0} Real Real Real (@instHAdd.{0} Real (@Distrib.toAdd.{0} Real (@instDistribOfSemiring.{0} Real (@CommSemiring.toSemiring.{0} Real Real.instCommSemiring)))) a (@OfNat.ofNat.{0} Real (nat_lit 0) (@Zero.toOfNat0.{0} Real (@MulZeroClass.toZero.{0} Real (@instMulZeroClassOfSemiring.{0} Real (@CommSemiring.toSemiring.{0} Real Real.instCommSemiring)))))) a :=
  @Mathlib.Tactic.Ring.Common.add_pf_add_zero.{0} Real Real.instCommSemiring

omit [Fact p.Prime] in
@[reducible] noncomputable def ec73929_5836_1_29 :
    Semifield.{0} Real :=
  @Field.toSemifield.{0} Real Real.instField

omit [Fact p.Prime] in
theorem ec73929_5836_1_30 :
    ∀ {a b₁ b₂ c₁ c₂ d : Real}, @Eq.{1} Real (@HMul.hMul.{0, 0, 0} Real Real Real (@instHMul.{0} Real (@Distrib.toMul.{0} Real (@instDistribOfSemiring.{0} Real (@CommSemiring.toSemiring.{0} Real Real.instCommSemiring)))) a b₁) c₁ → @Eq.{1} Real (@HMul.hMul.{0, 0, 0} Real Real Real (@instHMul.{0} Real (@Distrib.toMul.{0} Real (@instDistribOfSemiring.{0} Real (@CommSemiring.toSemiring.{0} Real Real.instCommSemiring)))) a b₂) c₂ → @Eq.{1} Real (@HAdd.hAdd.{0, 0, 0} Real Real Real (@instHAdd.{0} Real (@Distrib.toAdd.{0} Real (@instDistribOfSemiring.{0} Real (@CommSemiring.toSemiring.{0} Real Real.instCommSemiring)))) (@HAdd.hAdd.{0, 0, 0} Real Real Real (@instHAdd.{0} Real (@Distrib.toAdd.{0} Real (@instDistribOfSemiring.{0} Real (@CommSemiring.toSemiring.{0} Real Real.instCommSemiring)))) c₁ (@OfNat.ofNat.{0} Real (nat_lit 0) (@Zero.toOfNat0.{0} Real (@MulZeroClass.toZero.{0} Real (@instMulZeroClassOfSemiring.{0} Real (@CommSemiring.toSemiring.{0} Real Real.instCommSemiring)))))) c₂) d → @Eq.{1} Real (@HMul.hMul.{0, 0, 0} Real Real Real (@instHMul.{0} Real (@Distrib.toMul.{0} Real (@instDistribOfSemiring.{0} Real (@CommSemiring.toSemiring.{0} Real Real.instCommSemiring)))) a (@HAdd.hAdd.{0, 0, 0} Real Real Real (@instHAdd.{0} Real (@Distrib.toAdd.{0} Real (@instDistribOfSemiring.{0} Real (@CommSemiring.toSemiring.{0} Real Real.instCommSemiring)))) b₁ b₂)) d :=
  @Mathlib.Tactic.Ring.Common.mul_add.{0} Real Real.instCommSemiring

omit [Fact p.Prime] in
theorem ec73929_5836_1_31 :
    ∀ {a b₂ c : Real} (b₁ : Real), @Eq.{1} Real (@HAdd.hAdd.{0, 0, 0} Real Real Real (@instHAdd.{0} Real (@Distrib.toAdd.{0} Real (@instDistribOfSemiring.{0} Real (@CommSemiring.toSemiring.{0} Real Real.instCommSemiring)))) a b₂) c → @Eq.{1} Real (@HAdd.hAdd.{0, 0, 0} Real Real Real (@instHAdd.{0} Real (@Distrib.toAdd.{0} Real (@instDistribOfSemiring.{0} Real (@CommSemiring.toSemiring.{0} Real Real.instCommSemiring)))) a (@HAdd.hAdd.{0, 0, 0} Real Real Real (@instHAdd.{0} Real (@Distrib.toAdd.{0} Real (@instDistribOfSemiring.{0} Real (@CommSemiring.toSemiring.{0} Real Real.instCommSemiring)))) b₁ b₂)) (@HAdd.hAdd.{0, 0, 0} Real Real Real (@instHAdd.{0} Real (@Distrib.toAdd.{0} Real (@instDistribOfSemiring.{0} Real (@CommSemiring.toSemiring.{0} Real Real.instCommSemiring)))) b₁ c) :=
  @Mathlib.Tactic.Ring.Common.add_pf_add_gt.{0} Real Real.instCommSemiring

omit [Fact p.Prime] in
@[reducible] noncomputable def ec73929_5836_1_32 :
    (p : Nat) → (inst : CommSemiring.{0} (ZMod p)) → @Algebra.{0, 0} (ZMod p) (ZMod p) inst (@CommSemiring.toSemiring.{0} (ZMod p) inst) :=
  fun (p : Nat) ↦ @Algebra.id.{0} (ZMod p)

omit [Fact p.Prime] in
theorem ec73929_5836_1_33 :
    ∀ {a₁ a₂ b c₁ c₂ d : Real}, @Eq.{1} Real (@HMul.hMul.{0, 0, 0} Real Real Real (@instHMul.{0} Real (@Distrib.toMul.{0} Real (@instDistribOfSemiring.{0} Real (@CommSemiring.toSemiring.{0} Real Real.instCommSemiring)))) a₁ b) c₁ → @Eq.{1} Real (@HMul.hMul.{0, 0, 0} Real Real Real (@instHMul.{0} Real (@Distrib.toMul.{0} Real (@instDistribOfSemiring.{0} Real (@CommSemiring.toSemiring.{0} Real Real.instCommSemiring)))) a₂ b) c₂ → @Eq.{1} Real (@HAdd.hAdd.{0, 0, 0} Real Real Real (@instHAdd.{0} Real (@Distrib.toAdd.{0} Real (@instDistribOfSemiring.{0} Real (@CommSemiring.toSemiring.{0} Real Real.instCommSemiring)))) c₁ c₂) d → @Eq.{1} Real (@HMul.hMul.{0, 0, 0} Real Real Real (@instHMul.{0} Real (@Distrib.toMul.{0} Real (@instDistribOfSemiring.{0} Real (@CommSemiring.toSemiring.{0} Real Real.instCommSemiring)))) (@HAdd.hAdd.{0, 0, 0} Real Real Real (@instHAdd.{0} Real (@Distrib.toAdd.{0} Real (@instDistribOfSemiring.{0} Real (@CommSemiring.toSemiring.{0} Real Real.instCommSemiring)))) a₁ a₂) b) d :=
  @Mathlib.Tactic.Ring.Common.add_mul.{0} Real Real.instCommSemiring

omit [Fact p.Prime] in
theorem ec73929_5836_1_34 :
    ∀ {a b c d : Real}, @Eq.{1} Real (@Neg.neg.{0} Real (@NegZeroClass.toNeg.{0} Real (@SubNegZeroMonoid.toNegZeroClass.{0} Real (@SubtractionMonoid.toSubNegZeroMonoid.{0} Real (@SubtractionCommMonoid.toSubtractionMonoid.{0} Real (@AddCommGroup.toDivisionAddCommMonoid.{0} Real (@Ring.toAddCommGroup.{0} Real (@CommRing.toRing.{0} Real Real.commRing))))))) b) c → @Eq.{1} Real (@HAdd.hAdd.{0, 0, 0} Real Real Real (@instHAdd.{0} Real (@Distrib.toAdd.{0} Real (@instDistribOfSemiring.{0} Real (@CommSemiring.toSemiring.{0} Real (@CommRing.toCommSemiring.{0} Real Real.commRing))))) a c) d → @Eq.{1} Real (@HSub.hSub.{0, 0, 0} Real Real Real (@instHSub.{0} Real (@SubNegMonoid.toSub.{0} Real (@AddGroup.toSubNegMonoid.{0} Real (@AddGroupWithOne.toAddGroup.{0} Real (@Ring.toAddGroupWithOne.{0} Real (@CommRing.toRing.{0} Real Real.commRing)))))) a b) d :=
  @Mathlib.Tactic.Ring.Common.sub_pf.{0} Real Real.commRing

omit [Fact p.Prime] in
theorem ec73929_5836_1_35 :
    ∀ {a₃ b c : Real} (a₁ : Real) (a₂ : Nat), @Eq.{1} Real (@HMul.hMul.{0, 0, 0} Real Real Real (@instHMul.{0} Real (@Distrib.toMul.{0} Real (@instDistribOfSemiring.{0} Real (@CommSemiring.toSemiring.{0} Real Real.instCommSemiring)))) a₃ b) c → @Eq.{1} Real (@HMul.hMul.{0, 0, 0} Real Real Real (@instHMul.{0} Real (@Distrib.toMul.{0} Real (@instDistribOfSemiring.{0} Real (@CommSemiring.toSemiring.{0} Real Real.instCommSemiring)))) (@HMul.hMul.{0, 0, 0} Real Real Real (@instHMul.{0} Real (@Distrib.toMul.{0} Real (@instDistribOfSemiring.{0} Real (@CommSemiring.toSemiring.{0} Real Real.instCommSemiring)))) (@HPow.hPow.{0, 0, 0} Real Nat Real (@instHPow.{0, 0} Real Nat (@NPow.toPow.{0} Real (@Monoid.toNPow.{0} Real (@Semiring.toMonoid.{0} Real (@CommSemiring.toSemiring.{0} Real Real.instCommSemiring))))) a₁ a₂) a₃) b) (@HMul.hMul.{0, 0, 0} Real Real Real (@instHMul.{0} Real (@Distrib.toMul.{0} Real (@instDistribOfSemiring.{0} Real (@CommSemiring.toSemiring.{0} Real Real.instCommSemiring)))) (@HPow.hPow.{0, 0, 0} Real Nat Real (@instHPow.{0, 0} Real Nat (@NPow.toPow.{0} Real (@Monoid.toNPow.{0} Real (@Semiring.toMonoid.{0} Real (@CommSemiring.toSemiring.{0} Real Real.instCommSemiring))))) a₁ a₂) c) :=
  @Mathlib.Tactic.Ring.Common.mul_pf_left.{0} Real Real.instCommSemiring

omit [Fact p.Prime] in
@[reducible] noncomputable def ec73929_5836_1_36 :
    (p : Nat) → {M : Type} → (inst : Semiring.{0} (ZMod p)) → AddMonoid.{0} M → Semiring.{0} (@AddMonoidAlgebra.{0, 0} (ZMod p) M inst) :=
  fun (p : Nat) ↦ @AddMonoidAlgebra.semiring.{0, 0} (ZMod p)

omit [Fact p.Prime] in
@[reducible] noncomputable def ec73929_5836_1_37 :
    (p : Nat) → CommSemiring.{0} (ZMod p) → Semiring.{0} (ZMod p) :=
  fun (p : Nat) ↦ @CommSemiring.toSemiring.{0} (ZMod p)

omit [Fact p.Prime] in
@[reducible] noncomputable def ec73929_5836_1_38 :
    Nat → Real :=
  @Nat.cast.{0} Real Real.instNatCast

omit [Fact p.Prime] in
@[reducible] noncomputable def ec73929_5836_1_39 :
    (p : Nat) → {A B : Type} → (inst : CommSemiring.{0} (ZMod p)) → (inst_1 : Semiring.{0} A) → (inst_2 : Semiring.{0} B) → (inst_3 : @Algebra.{0, 0} (ZMod p) A inst inst_1) → (inst_4 : @Algebra.{0, 0} (ZMod p) B inst inst_2) → FunLike.{1, 1, 1} (@AlgHom.{0, 0, 0} (ZMod p) A B inst inst_1 inst_2 inst_3 inst_4) A B :=
  fun (p : Nat) ↦ @AlgHom.funLike.{0, 0, 0} (ZMod p)

omit [Fact p.Prime] in
theorem ec73929_5836_1_40 :
    ∀ {a b : Real} (x : Real) (e : Nat), @Mathlib.Meta.NormNum.IsNat.{0} Real (@AddCommMonoidWithOne.toAddMonoidWithOne.{0} Real (@NonAssocSemiring.toAddCommMonoidWithOne.{0} Real (@Semiring.toNonAssocSemiring.{0} Real (@CommSemiring.toSemiring.{0} Real Real.instCommSemiring)))) (@HAdd.hAdd.{0, 0, 0} Real Real Real (@instHAdd.{0} Real (@Distrib.toAdd.{0} Real (@instDistribOfSemiring.{0} Real (@CommSemiring.toSemiring.{0} Real Real.instCommSemiring)))) a b) (nat_lit 0) → @Mathlib.Meta.NormNum.IsNat.{0} Real (@AddCommMonoidWithOne.toAddMonoidWithOne.{0} Real (@NonAssocSemiring.toAddCommMonoidWithOne.{0} Real (@Semiring.toNonAssocSemiring.{0} Real (@CommSemiring.toSemiring.{0} Real Real.instCommSemiring)))) (@HAdd.hAdd.{0, 0, 0} Real Real Real (@instHAdd.{0} Real (@Distrib.toAdd.{0} Real (@instDistribOfSemiring.{0} Real (@CommSemiring.toSemiring.{0} Real Real.instCommSemiring)))) (@HMul.hMul.{0, 0, 0} Real Real Real (@instHMul.{0} Real (@Distrib.toMul.{0} Real (@instDistribOfSemiring.{0} Real (@CommSemiring.toSemiring.{0} Real Real.instCommSemiring)))) (@HPow.hPow.{0, 0, 0} Real Nat Real (@instHPow.{0, 0} Real Nat (@NPow.toPow.{0} Real (@Monoid.toNPow.{0} Real (@Semiring.toMonoid.{0} Real (@CommSemiring.toSemiring.{0} Real Real.instCommSemiring))))) x e) a) (@HMul.hMul.{0, 0, 0} Real Real Real (@instHMul.{0} Real (@Distrib.toMul.{0} Real (@instDistribOfSemiring.{0} Real (@CommSemiring.toSemiring.{0} Real Real.instCommSemiring)))) (@HPow.hPow.{0, 0, 0} Real Nat Real (@instHPow.{0, 0} Real Nat (@NPow.toPow.{0} Real (@Monoid.toNPow.{0} Real (@Semiring.toMonoid.{0} Real (@CommSemiring.toSemiring.{0} Real Real.instCommSemiring))))) x e) b)) (nat_lit 0) :=
  @Mathlib.Tactic.Ring.Common.add_overlap_pf_zero.{0} Real Real.instCommSemiring

omit [Fact p.Prime] in
@[reducible] noncomputable def ec73929_5836_1_41 :
    AddZeroClass.{0} Nat :=
  @AddMonoid.toAddZeroClass.{0} Nat Nat.instAddMonoid

omit [Fact p.Prime] in
@[reducible] noncomputable def ec73929_5836_1_42 :
    (p : Nat) → Monoid.{0} (ZMod p) → MulOneClass.{0} (ZMod p) :=
  fun (p : Nat) ↦ @Monoid.toMulOneClass.{0} (ZMod p)

omit [Fact p.Prime] in
@[reducible] noncomputable def ec73929_5836_1_43 :
    Pow.{0, 0} Real Nat → HPow.{0, 0, 0} Real Nat Real :=
  @instHPow.{0, 0} Real Nat

omit [Fact p.Prime] in
theorem ec73929_5836_1_44 :
    ∀ {b : Real} (a : Real) {e : Nat}, @Eq.{1} Nat (@Nat.rawCast.{0} Nat Nat.instAddMonoidWithOne (nat_lit 1)) e → @Eq.{1} Real (@HMul.hMul.{0, 0, 0} Real Real Real (@instHMul.{0} Real (@Distrib.toMul.{0} Real (@instDistribOfSemiring.{0} Real (@CommSemiring.toSemiring.{0} Real Real.instCommSemiring)))) (@HPow.hPow.{0, 0, 0} Real Nat Real (@instHPow.{0, 0} Real Nat (@NPow.toPow.{0} Real (@Monoid.toNPow.{0} Real (@Semiring.toMonoid.{0} Real (@CommSemiring.toSemiring.{0} Real Real.instCommSemiring))))) a e) (@Nat.rawCast.{0} Real (@AddCommMonoidWithOne.toAddMonoidWithOne.{0} Real (@NonAssocSemiring.toAddCommMonoidWithOne.{0} Real (@Semiring.toNonAssocSemiring.{0} Real (@CommSemiring.toSemiring.{0} Real Real.instCommSemiring)))) (nat_lit 1))) b → @Eq.{1} Real a (@HAdd.hAdd.{0, 0, 0} Real Real Real (@instHAdd.{0} Real (@Distrib.toAdd.{0} Real (@instDistribOfSemiring.{0} Real (@CommSemiring.toSemiring.{0} Real Real.instCommSemiring)))) b (@OfNat.ofNat.{0} Real (nat_lit 0) (@Zero.toOfNat0.{0} Real (@MulZeroClass.toZero.{0} Real (@instMulZeroClassOfSemiring.{0} Real (@CommSemiring.toSemiring.{0} Real Real.instCommSemiring)))))) :=
  @Mathlib.Tactic.Ring.Common.atom_pf.{0} Real Real.instCommSemiring

omit [Fact p.Prime] in
theorem ec73929_5836_1_45 :
    ∀ {a b : Real}, @Eq.{1} Real a b → @LE.le.{0} Real (@Preorder.toLE.{0} Real Real.instPreorder) a b :=
  @Eq.le.{0} Real Real.instPreorder

omit [Fact p.Prime] in
@[reducible] noncomputable def ec73929_5836_1_46 :
    Preorder.{0} Real :=
  @PartialOrder.toPreorder.{0} Real Real.partialOrder

omit [Fact p.Prime] in
@[reducible] noncomputable def ec73929_5836_1_47 :
    MulZeroClass.{0} Real :=
  @instMulZeroClassOfSemiring.{0} Real Real.semiring

omit [Fact p.Prime] in
theorem ec73929_5836_1_48 :
    ∀ {a₁ a₂ b₁ b₂ : Real}, @Eq.{1} Real (@Neg.neg.{0} Real (@NegZeroClass.toNeg.{0} Real (@SubNegZeroMonoid.toNegZeroClass.{0} Real (@SubtractionMonoid.toSubNegZeroMonoid.{0} Real (@SubtractionCommMonoid.toSubtractionMonoid.{0} Real (@AddCommGroup.toDivisionAddCommMonoid.{0} Real (@Ring.toAddCommGroup.{0} Real (@CommRing.toRing.{0} Real Real.commRing))))))) a₁) b₁ → @Eq.{1} Real (@Neg.neg.{0} Real (@NegZeroClass.toNeg.{0} Real (@SubNegZeroMonoid.toNegZeroClass.{0} Real (@SubtractionMonoid.toSubNegZeroMonoid.{0} Real (@SubtractionCommMonoid.toSubtractionMonoid.{0} Real (@AddCommGroup.toDivisionAddCommMonoid.{0} Real (@Ring.toAddCommGroup.{0} Real (@CommRing.toRing.{0} Real Real.commRing))))))) a₂) b₂ → @Eq.{1} Real (@Neg.neg.{0} Real (@NegZeroClass.toNeg.{0} Real (@SubNegZeroMonoid.toNegZeroClass.{0} Real (@SubtractionMonoid.toSubNegZeroMonoid.{0} Real (@SubtractionCommMonoid.toSubtractionMonoid.{0} Real (@AddCommGroup.toDivisionAddCommMonoid.{0} Real (@Ring.toAddCommGroup.{0} Real (@CommRing.toRing.{0} Real Real.commRing))))))) (@HAdd.hAdd.{0, 0, 0} Real Real Real (@instHAdd.{0} Real (@Distrib.toAdd.{0} Real (@instDistribOfSemiring.{0} Real (@CommSemiring.toSemiring.{0} Real (@CommRing.toCommSemiring.{0} Real Real.commRing))))) a₁ a₂)) (@HAdd.hAdd.{0, 0, 0} Real Real Real (@instHAdd.{0} Real (@Distrib.toAdd.{0} Real (@instDistribOfSemiring.{0} Real (@CommSemiring.toSemiring.{0} Real (@CommRing.toCommSemiring.{0} Real Real.commRing))))) b₁ b₂) :=
  @Mathlib.Tactic.Ring.Common.neg_add.{0} Real Real.commRing

omit [Fact p.Prime] in
theorem ec73929_5836_1_49 :
    @Eq.{1} Nat (nat_lit 1) (nat_lit 1) :=
  @Eq.refl.{1} Nat (nat_lit 1)

omit [Fact p.Prime] in
@[reducible] noncomputable def ec73929_5836_1_51 :
    HSub.{0, 0, 0} Real Real Real → Real → Real → Real :=
  @HSub.hSub.{0, 0, 0} Real Real Real

omit [Fact p.Prime] in
theorem ec73929_5836_1_52 :
    ∀ (a : Real → Real → Real), @Eq.{1} (Real → Real → Real) a a :=
  @Eq.refl.{1} (Real → Real → Real)

omit [Fact p.Prime] in
@[reducible] noncomputable def ec73929_5836_1_53 :
    HDiv.{0, 0, 0} Real Real Real → Real → Real → Real :=
  @HDiv.hDiv.{0, 0, 0} Real Real Real

omit [Fact p.Prime] in
@[reducible] noncomputable def ec73929_5836_1_54 :
    HAdd.{0, 0, 0} Real Real Real → Real → Real → Real :=
  @HAdd.hAdd.{0, 0, 0} Real Real Real

omit [Fact p.Prime] in
@[reducible] noncomputable def ec73929_5836_1_55 :
    HPow.{0, 0, 0} Real Nat Real → Real → Nat → Real :=
  @HPow.hPow.{0, 0, 0} Real Nat Real

omit [Fact p.Prime] in
theorem ec73929_5836_1_56 :
    ∀ (B : Real) (a₂ : Nat) {a₃ b : Real}, @Eq.{1} Real (@Neg.neg.{0} Real (@NegZeroClass.toNeg.{0} Real (@SubNegZeroMonoid.toNegZeroClass.{0} Real (@SubtractionMonoid.toSubNegZeroMonoid.{0} Real (@SubtractionCommMonoid.toSubtractionMonoid.{0} Real (@AddCommGroup.toDivisionAddCommMonoid.{0} Real (@Ring.toAddCommGroup.{0} Real (@CommRing.toRing.{0} Real Real.commRing))))))) a₃) b → @Eq.{1} Real (@Neg.neg.{0} Real (@NegZeroClass.toNeg.{0} Real (@SubNegZeroMonoid.toNegZeroClass.{0} Real (@SubtractionMonoid.toSubNegZeroMonoid.{0} Real (@SubtractionCommMonoid.toSubtractionMonoid.{0} Real (@AddCommGroup.toDivisionAddCommMonoid.{0} Real (@Ring.toAddCommGroup.{0} Real (@CommRing.toRing.{0} Real Real.commRing))))))) (@HMul.hMul.{0, 0, 0} Real Real Real (@instHMul.{0} Real (@Distrib.toMul.{0} Real (@instDistribOfSemiring.{0} Real (@CommSemiring.toSemiring.{0} Real (@CommRing.toCommSemiring.{0} Real Real.commRing))))) (@HPow.hPow.{0, 0, 0} Real Nat Real (@instHPow.{0, 0} Real Nat (@NPow.toPow.{0} Real (@Monoid.toNPow.{0} Real (@Semiring.toMonoid.{0} Real (@CommSemiring.toSemiring.{0} Real (@CommRing.toCommSemiring.{0} Real Real.commRing)))))) B a₂) a₃)) (@HMul.hMul.{0, 0, 0} Real Real Real (@instHMul.{0} Real (@Distrib.toMul.{0} Real (@instDistribOfSemiring.{0} Real (@CommSemiring.toSemiring.{0} Real (@CommRing.toCommSemiring.{0} Real Real.commRing))))) (@HPow.hPow.{0, 0, 0} Real Nat Real (@instHPow.{0, 0} Real Nat (@NPow.toPow.{0} Real (@Monoid.toNPow.{0} Real (@Semiring.toMonoid.{0} Real (@CommSemiring.toSemiring.{0} Real (@CommRing.toCommSemiring.{0} Real Real.commRing)))))) B a₂) b) :=
  fun (B : Real) ↦ ec73929_5836_1_14 B

omit [Fact p.Prime] in
theorem ec73929_5836_1_57 :
    @Eq.{1} Int (Int.negOfNat (nat_lit 1)) (Int.negOfNat (nat_lit 1)) :=
  @Eq.refl.{1} Int (Int.negOfNat (nat_lit 1))

omit [Fact p.Prime] in
theorem ec73929_5836_1_58 :
    @Eq.{1} Int (Int.ofNat (nat_lit 0)) (Int.ofNat (nat_lit 0)) :=
  @Eq.refl.{1} Int (Int.ofNat (nat_lit 0))

omit [Fact p.Prime] in
@[reducible] noncomputable def ec73929_5836_1_59 :
    HMul.{0, 0, 0} Real Real Real → Real → Real → Real :=
  @HMul.hMul.{0, 0, 0} Real Real Real

omit [Fact p.Prime] in
@[reducible] noncomputable def ec73929_5836_1_62 :
    (p : Nat) → {M : Type} → (inst : CommSemiring.{0} (ZMod p)) → (inst_1 : Semiring.{0} (ZMod p)) → @Algebra.{0, 0} (ZMod p) (ZMod p) inst inst_1 → (inst_3 : AddMonoid.{0} M) → @Algebra.{0, 0} (ZMod p) (@AddMonoidAlgebra.{0, 0} (ZMod p) M inst_1) inst (@AddMonoidAlgebra.semiring.{0, 0} (ZMod p) M inst_1 inst_3) :=
  fun (p : Nat) ↦ @AddMonoidAlgebra.algebra.{0, 0, 0} (ZMod p) (ZMod p)

omit [Fact p.Prime] in
@[reducible] noncomputable def ec73929_5836_1_63 :
    DivisionSemiring.{0} Real :=
  @Semifield.toDivisionSemiring.{0} Real ec73929_5836_1_29

omit [Fact p.Prime] in
@[reducible] noncomputable def ec73929_5836_1_64 :
    @FloorSemiring.{0} Real (@Ring.toSemiring.{0} Real Real.instRing) (@SemilatticeInf.toPartialOrder.{0} Real (@Lattice.toSemilatticeInf.{0} Real (@DistribLattice.toLattice.{0} Real (@instDistribLatticeOfLinearOrder.{0} Real Real.linearOrder)))) :=
  @FloorRing.toFloorSemiring.{0} Real Real.instRing Real.linearOrder Real.instFloorRing

omit [Fact p.Prime] in
@[reducible] noncomputable def ec73929_5836_1_65 :
    Nat :=
  ec73929_5836_1_4 (instOfNatNat (nat_lit 0))

omit [Fact p.Prime] in
@[reducible] noncomputable def ec73929_5836_1_67 :
    (p : Nat) → CommSemiring.{0} (ZMod p) :=
  fun (p : Nat) ↦ @CommRing.toCommSemiring.{0} (ZMod p) (ZMod.commRing p)

omit [Fact p.Prime] in
theorem ec73929_5836_1_69 :
    @PosMulStrictMono.{0} Real (@Distrib.toMul.{0} Real (@instDistribOfSemiring.{0} Real Real.semiring)) (@MulZeroClass.toZero.{0} Real (@instMulZeroClassOfSemiring.{0} Real Real.semiring)) (@PartialOrder.toPreorder.{0} Real Real.partialOrder) :=
  @IsStrictOrderedRing.toPosMulStrictMono.{0} Real Real.semiring Real.partialOrder Real.instIsStrictOrderedRing

omit [Fact p.Prime] in
@[reducible] noncomputable def ec73929_5836_1_70 :
    AddMonoidWithOne.{0} Real :=
  @AddGroupWithOne.toAddMonoidWithOne.{0} Real (@Ring.toAddGroupWithOne.{0} Real Real.instRing)

omit [Fact p.Prime] in
@[reducible] noncomputable def ec73929_5836_1_71 :
    Nat :=
  @OfNat.ofNat.{0} Nat (nat_lit 1) (instOfNatNat (nat_lit 1))

omit [Fact p.Prime] in
@[reducible] noncomputable def ec73929_5836_1_72 :
    Distrib.{0} Nat :=
  @instDistribOfSemiring.{0} Nat ec73929_5836_1_7

omit [Fact p.Prime] in
@[reducible] noncomputable def ec73929_5836_1_73 :
    Nat :=
  @OfNat.ofNat.{0} Nat (nat_lit 3) (instOfNatNat (nat_lit 3))

omit [Fact p.Prime] in
@[reducible] noncomputable def ec73929_5836_1_74 :
    Distrib.{0} Real :=
  @instDistribOfSemiring.{0} Real ec73929_5836_1_22

omit [Fact p.Prime] in
theorem ec73929_5836_1_76 :
    ∀ {a b : Real}, @Eq.{1} Real (@Inv.inv.{0} Real (@InvOneClass.toInv.{0} Real (@DivInvOneMonoid.toInvOneClass.{0} Real (@DivisionMonoid.toDivInvOneMonoid.{0} Real (@DivisionCommMonoid.toDivisionMonoid.{0} Real (@CommGroupWithZero.toDivisionCommMonoid.{0} Real (@Semifield.toCommGroupWithZero.{0} Real ec73929_5836_1_29)))))) a) b → @Eq.{1} Real (@Inv.inv.{0} Real (@InvOneClass.toInv.{0} Real (@DivInvOneMonoid.toInvOneClass.{0} Real (@DivisionMonoid.toDivInvOneMonoid.{0} Real (@DivisionCommMonoid.toDivisionMonoid.{0} Real (@CommGroupWithZero.toDivisionCommMonoid.{0} Real (@Semifield.toCommGroupWithZero.{0} Real ec73929_5836_1_29)))))) (@HAdd.hAdd.{0, 0, 0} Real Real Real (@instHAdd.{0} Real (@Distrib.toAdd.{0} Real (@instDistribOfSemiring.{0} Real (@CommSemiring.toSemiring.{0} Real (@Semifield.toCommSemiring.{0} Real ec73929_5836_1_29))))) a (@OfNat.ofNat.{0} Real (nat_lit 0) (@Zero.toOfNat0.{0} Real (@MulZeroClass.toZero.{0} Real (@instMulZeroClassOfSemiring.{0} Real (@CommSemiring.toSemiring.{0} Real (@Semifield.toCommSemiring.{0} Real ec73929_5836_1_29)))))))) (@HAdd.hAdd.{0, 0, 0} Real Real Real (@instHAdd.{0} Real (@Distrib.toAdd.{0} Real (@instDistribOfSemiring.{0} Real (@CommSemiring.toSemiring.{0} Real (@Semifield.toCommSemiring.{0} Real ec73929_5836_1_29))))) b (@OfNat.ofNat.{0} Real (nat_lit 0) (@Zero.toOfNat0.{0} Real (@MulZeroClass.toZero.{0} Real (@instMulZeroClassOfSemiring.{0} Real (@CommSemiring.toSemiring.{0} Real (@Semifield.toCommSemiring.{0} Real ec73929_5836_1_29))))))) :=
  @Mathlib.Tactic.Ring.Common.inv_single.{0} Real ec73929_5836_1_29

omit [Fact p.Prime] in
theorem ec73929_5836_1_77 :
    ∀ (B : Real) {a₂ : Nat} {a₃ b₁ b₃ c : Real}, @Eq.{1} Real (@Inv.inv.{0} Real (@InvOneClass.toInv.{0} Real (@DivInvOneMonoid.toInvOneClass.{0} Real (@DivisionMonoid.toDivInvOneMonoid.{0} Real (@DivisionCommMonoid.toDivisionMonoid.{0} Real (@CommGroupWithZero.toDivisionCommMonoid.{0} Real (@Semifield.toCommGroupWithZero.{0} Real ec73929_5836_1_29)))))) B) b₁ → @Eq.{1} Real (@Inv.inv.{0} Real (@InvOneClass.toInv.{0} Real (@DivInvOneMonoid.toInvOneClass.{0} Real (@DivisionMonoid.toDivInvOneMonoid.{0} Real (@DivisionCommMonoid.toDivisionMonoid.{0} Real (@CommGroupWithZero.toDivisionCommMonoid.{0} Real (@Semifield.toCommGroupWithZero.{0} Real ec73929_5836_1_29)))))) a₃) b₃ → @Eq.{1} Real (@HMul.hMul.{0, 0, 0} Real Real Real (@instHMul.{0} Real (@Distrib.toMul.{0} Real (@instDistribOfSemiring.{0} Real (@CommSemiring.toSemiring.{0} Real (@Semifield.toCommSemiring.{0} Real ec73929_5836_1_29))))) b₃ (@HMul.hMul.{0, 0, 0} Real Real Real (@instHMul.{0} Real (@Distrib.toMul.{0} Real (@instDistribOfSemiring.{0} Real (@CommSemiring.toSemiring.{0} Real (@Semifield.toCommSemiring.{0} Real ec73929_5836_1_29))))) (@HPow.hPow.{0, 0, 0} Real Nat Real (@instHPow.{0, 0} Real Nat (@NPow.toPow.{0} Real (@Monoid.toNPow.{0} Real (@Semiring.toMonoid.{0} Real (@CommSemiring.toSemiring.{0} Real (@Semifield.toCommSemiring.{0} Real ec73929_5836_1_29)))))) b₁ a₂) (@Nat.rawCast.{0} Real (@AddCommMonoidWithOne.toAddMonoidWithOne.{0} Real (@NonAssocSemiring.toAddCommMonoidWithOne.{0} Real (@Semiring.toNonAssocSemiring.{0} Real (@CommSemiring.toSemiring.{0} Real (@Semifield.toCommSemiring.{0} Real ec73929_5836_1_29))))) (nat_lit 1)))) c → @Eq.{1} Real (@Inv.inv.{0} Real (@InvOneClass.toInv.{0} Real (@DivInvOneMonoid.toInvOneClass.{0} Real (@DivisionMonoid.toDivInvOneMonoid.{0} Real (@DivisionCommMonoid.toDivisionMonoid.{0} Real (@CommGroupWithZero.toDivisionCommMonoid.{0} Real (@Semifield.toCommGroupWithZero.{0} Real ec73929_5836_1_29)))))) (@HMul.hMul.{0, 0, 0} Real Real Real (@instHMul.{0} Real (@Distrib.toMul.{0} Real (@instDistribOfSemiring.{0} Real (@CommSemiring.toSemiring.{0} Real (@Semifield.toCommSemiring.{0} Real ec73929_5836_1_29))))) (@HPow.hPow.{0, 0, 0} Real Nat Real (@instHPow.{0, 0} Real Nat (@NPow.toPow.{0} Real (@Monoid.toNPow.{0} Real (@Semiring.toMonoid.{0} Real (@CommSemiring.toSemiring.{0} Real (@Semifield.toCommSemiring.{0} Real ec73929_5836_1_29)))))) B a₂) a₃)) c :=
  fun (B : Real) ↦ @Mathlib.Tactic.Ring.Common.inv_mul.{0} Real ec73929_5836_1_29 B

omit [Fact p.Prime] in
@[reducible] noncomputable def ec73929_5836_1_78 :
    Ring.{0} Real :=
  @inferInstance.{1} (Ring.{0} Real) (@CommRing.toRing.{0} Real Real.commRing)

omit [Fact p.Prime] in
@[reducible] noncomputable def ec73929_5836_1_79 :
    Real :=
  @OfNat.ofNat.{0} Real (nat_lit 1) (@One.toOfNat1.{0} Real Real.instOne)

omit [Fact p.Prime] in
theorem ec73929_5836_1_80 :
    ∀ {a : Real} {n : Nat}, @Eq.{1} Real (@Nat.cast.{0} Real (@AddMonoidWithOne.toNatCast.{0} Real ec73929_5836_1_70) n) a → @Mathlib.Meta.NormNum.IsNat.{0} Real ec73929_5836_1_70 a n :=
  @Mathlib.Meta.NormNum.isNat_ofNat.{0} Real ec73929_5836_1_70

omit [Fact p.Prime] in
@[reducible] noncomputable def ec73929_5836_1_83 :
    GroupWithZero.{0} Real :=
  @DivisionSemiring.toGroupWithZero.{0} Real ec73929_5836_1_63

omit [Fact p.Prime] in
@[reducible] noncomputable def ec73929_5836_1_84 :
    Real → Real → Real :=
  ec73929_5836_1_51 (@instHSub.{0} Real Real.instSub)

omit [Fact p.Prime] in
@[reducible] noncomputable def ec73929_5836_1_85 :
    Real → Real → Real :=
  ec73929_5836_1_59 (@instHMul.{0} Real Real.instMul)

omit [Fact p.Prime] in
@[reducible] noncomputable def ec73929_5836_1_86 :
    Real → Real → Real :=
  ec73929_5836_1_54 (@instHAdd.{0} Real Real.instAdd)

omit [Fact p.Prime] in
@[reducible] noncomputable def ec73929_5836_1_87 :
    Semiring.{0} Real :=
  @DivisionSemiring.toSemiring.{0} Real ec73929_5836_1_63

omit [Fact p.Prime] in
@[reducible] noncomputable def ec73929_5836_1_88 :
    (p : Nat) → HMul.{0, 0, 0} (ZMod p) (ZMod p) (ZMod p) → ZMod p → ZMod p → ZMod p :=
  fun (p : Nat) ↦ @HMul.hMul.{0, 0, 0} (ZMod p) (ZMod p) (ZMod p)

omit [Fact p.Prime] in
@[reducible] noncomputable def ec73929_5836_1_89 :
    Int → Real :=
  @Int.rawCast.{0} Real ec73929_5836_1_78

omit [Fact p.Prime] in
@[reducible] noncomputable def ec73929_5836_1_90 :
    Real → Real → Real :=
  fun (K : Real) ↦ ec73929_5836_1_85 K

omit [Fact p.Prime] in
theorem ec73929_5836_1_91 :
    ∀ (n : Int), @Mathlib.Meta.NormNum.IsInt.{0} Real ec73929_5836_1_78 (@Int.rawCast.{0} Real ec73929_5836_1_78 n) n :=
  @Mathlib.Meta.NormNum.IsInt.of_raw.{0} Real ec73929_5836_1_78

omit [Fact p.Prime] in
theorem ec73929_5836_1_92 :
    ∀ {a : Real} {n : Nat}, @Mathlib.Meta.NormNum.IsInt.{0} Real ec73929_5836_1_78 a (Int.ofNat n) → @Mathlib.Meta.NormNum.IsNat.{0} Real (@AddGroupWithOne.toAddMonoidWithOne.{0} Real (@Ring.toAddGroupWithOne.{0} Real ec73929_5836_1_78)) a n :=
  @Mathlib.Meta.NormNum.IsInt.to_isNat.{0} Real ec73929_5836_1_78

omit [Fact p.Prime] in
@[reducible] noncomputable def ec73929_5836_1_93 :
    (p : Nat) → Semiring.{0} (ZMod p) :=
  fun (p : Nat) ↦ ec73929_5836_1_37 p (ec73929_5836_1_67 p)

omit [Fact p.Prime] in
@[reducible] noncomputable def ec73929_5836_1_95 :
    AddMonoidWithOne.{0} Real :=
  @Mathlib.Meta.NormNum.instAddMonoidWithOne.{0} Real ec73929_5836_1_78

omit [Fact p.Prime] in
theorem ec73929_5836_1_97 :
    ∀ {a : Real} {n : Nat}, @Mathlib.Meta.NormNum.IsNat.{0} Real (@AddGroupWithOne.toAddMonoidWithOne.{0} Real (@Ring.toAddGroupWithOne.{0} Real ec73929_5836_1_78)) a n → @Mathlib.Meta.NormNum.IsInt.{0} Real ec73929_5836_1_78 a (Int.ofNat n) :=
  @Mathlib.Meta.NormNum.IsNat.to_isInt.{0} Real ec73929_5836_1_78

omit [Fact p.Prime] in
@[reducible] noncomputable def ec73929_5836_1_98 :
    (p : Nat) → @Algebra.{0, 0} (ZMod p) (ZMod p) (ec73929_5836_1_67 p) (@CommSemiring.toSemiring.{0} (ZMod p) (ec73929_5836_1_67 p)) :=
  fun (p : Nat) ↦ ec73929_5836_1_32 p (ec73929_5836_1_67 p)

omit [Fact p.Prime] in
@[reducible] noncomputable def ec73929_5836_1_99 :
    AddMonoidWithOne.{0} Real :=
  @AddCommMonoidWithOne.toAddMonoidWithOne.{0} Real (@NonAssocSemiring.toAddCommMonoidWithOne.{0} Real (@Semiring.toNonAssocSemiring.{0} Real ec73929_5836_1_22))

omit [Fact p.Prime] in
@[reducible] noncomputable def ec73929_5836_1_100 :
    AddMonoidWithOne.{0} Real :=
  @Mathlib.Meta.NormNum.instAddMonoidWithOne'.{0} Real ec73929_5836_1_87

omit [Fact p.Prime] in
@[reducible] noncomputable def ec73929_5836_1_101 :
    AddMonoidWithOne.{0} Nat :=
  @AddCommMonoidWithOne.toAddMonoidWithOne.{0} Nat (@NonAssocSemiring.toAddCommMonoidWithOne.{0} Nat (@Semiring.toNonAssocSemiring.{0} Nat ec73929_5836_1_7))

omit [Fact p.Prime] in
@[reducible] noncomputable def ec73929_5836_1_102 :
    (p : Nat) → Fact (Nat.Prime p) → Ring.{0} (ZMod p) :=
  fun (p : Nat) (ec_h0 : Fact (Nat.Prime p)) ↦ @DivisionRing.toRing.{0} (ZMod p) (@Field.toDivisionRing.{0} (ZMod p) (ec73929_5836_1_20 p ec_h0))

omit [Fact p.Prime] in
@[reducible] noncomputable def ec73929_5836_1_103 :
    (p : Nat) → Fact (Nat.Prime p) → CommSemiring.{0} (ZMod p) :=
  fun (p : Nat) (ec_h0 : Fact (Nat.Prime p)) ↦ @Semifield.toCommSemiring.{0} (ZMod p) (@Field.toSemifield.{0} (ZMod p) (ec73929_5836_1_20 p ec_h0))

omit [Fact p.Prime] in
@[reducible] noncomputable def ec73929_5836_1_104 :
    Real → Real → Real :=
  ec73929_5836_1_53 (@instHDiv.{0} Real (@DivInvMonoid.toDiv.{0} Real Real.instDivInvMonoid))

omit [Fact p.Prime] in
@[reducible] noncomputable def ec73929_5836_1_105 :
    Real :=
  ec73929_5836_1_89 (Int.negOfNat (nat_lit 2))

omit [Fact p.Prime] in
theorem ec73929_5836_1_106 :
    @Mathlib.Meta.NormNum.IsInt.{0} Real ec73929_5836_1_78 (@Int.rawCast.{0} Real ec73929_5836_1_78 (Int.negOfNat (nat_lit 1))) (Int.negOfNat (nat_lit 1)) :=
  ec73929_5836_1_91 (Int.negOfNat (nat_lit 1))

omit [Fact p.Prime] in
@[reducible] noncomputable def ec73929_5836_1_107 :
    Real :=
  ec73929_5836_1_89 (Int.negOfNat (nat_lit 1))

omit [Fact p.Prime] in
@[reducible] noncomputable def ec73929_5836_1_109 :
    Real :=
  @Nat.rawCast.{0} Real ec73929_5836_1_95 (nat_lit 1)

omit [Fact p.Prime] in
@[reducible] noncomputable def ec73929_5836_1_110 :
    (p : Nat) → Monoid.{0} (ZMod p) :=
  fun (p : Nat) ↦ ec73929_5836_1_9 p (ec73929_5836_1_93 p)

omit [Fact p.Prime] in
@[reducible] noncomputable def ec73929_5836_1_111 :
    Nat → Nat :=
  @Nat.rawCast.{0} Nat ec73929_5836_1_101

omit [Fact p.Prime] in
theorem ec73929_5836_1_112 :
    ∀ (n : Nat), @Mathlib.Meta.NormNum.IsNat.{0} Nat ec73929_5836_1_101 (@Nat.rawCast.{0} Nat ec73929_5836_1_101 n) n :=
  @Mathlib.Meta.NormNum.IsNat.of_raw.{0} Nat ec73929_5836_1_101

omit [Fact p.Prime] in
@[reducible] noncomputable def ec73929_5836_1_113 :
    Nat → Real :=
  @Nat.rawCast.{0} Real ec73929_5836_1_99

omit [Fact p.Prime] in
theorem ec73929_5836_1_114 :
    ∀ {b : Real}, @LT.lt.{0} Real (@Preorder.toLT.{0} Real ec73929_5836_1_46) (ec73929_5836_1_13 (@Zero.toOfNat0.{0} Real Real.instZero)) b → @LE.le.{0} Real (@Preorder.toLE.{0} Real ec73929_5836_1_46) (ec73929_5836_1_13 (@Zero.toOfNat0.{0} Real Real.instZero)) b :=
  @le_of_lt.{0} Real ec73929_5836_1_46 (ec73929_5836_1_13 (@Zero.toOfNat0.{0} Real Real.instZero))

omit [Fact p.Prime] in
theorem ec73929_5836_1_115 :
    ∀ (n : Nat), @Mathlib.Meta.NormNum.IsNat.{0} Real ec73929_5836_1_99 (@Nat.rawCast.{0} Real ec73929_5836_1_99 n) n :=
  @Mathlib.Meta.NormNum.IsNat.of_raw.{0} Real ec73929_5836_1_99

omit [Fact p.Prime] in
@[reducible] noncomputable def ec73929_5836_1_116 :
    Real :=
  @Nat.rawCast.{0} Real ec73929_5836_1_100 (nat_lit 1)

omit [Fact p.Prime] in
theorem ec73929_5836_1_117 :
    Nat.AtLeastTwo (@HAdd.hAdd.{0, 0, 0} Nat Nat Nat (@instHAdd.{0} Nat instAddNat) ec73929_5836_1_71 (@OfNat.ofNat.{0} Nat (nat_lit 1) (instOfNatNat (nat_lit 1)))) :=
  @Nat.instAtLeastTwoHAddOfNat ec73929_5836_1_71 (@Nat.instNeZeroSucc ec73929_5836_1_65)

omit [Fact p.Prime] in
@[reducible] noncomputable def ec73929_5836_1_118 :
    Nat :=
  ec73929_5836_1_111 (nat_lit 1)

omit [Fact p.Prime] in
@[reducible] noncomputable def ec73929_5836_1_119 :
    (p : Nat) → (ec_h0 : Fact (Nat.Prime p)) → @Algebra.{0, 0} (ZMod p) (ZMod p) (ec73929_5836_1_103 p ec_h0) (@CommSemiring.toSemiring.{0} (ZMod p) (ec73929_5836_1_103 p ec_h0)) :=
  fun (p : Nat) (ec_h0 : Fact (Nat.Prime p)) ↦ ec73929_5836_1_32 p (ec73929_5836_1_103 p ec_h0)

omit [Fact p.Prime] in
theorem ec73929_5836_1_120 :
    @Mathlib.Meta.NormNum.IsNat.{0} Real ec73929_5836_1_99 (@Nat.rawCast.{0} Real ec73929_5836_1_99 (nat_lit 1)) (nat_lit 1) :=
  ec73929_5836_1_115 (nat_lit 1)

omit [Fact p.Prime] in
@[reducible] noncomputable def ec73929_5836_1_121 :
    Nat :=
  ec73929_5836_1_111 (nat_lit 3)

omit [Fact p.Prime] in
@[reducible] noncomputable def ec73929_5836_1_122 :
    (p : Nat) → Fact (Nat.Prime p) → Semiring.{0} (ZMod p) :=
  fun (p : Nat) (ec_h0 : Fact (Nat.Prime p)) ↦ ec73929_5836_1_37 p (ec73929_5836_1_103 p ec_h0)

omit [Fact p.Prime] in
@[reducible] noncomputable def ec73929_5836_1_123 :
    Real :=
  ec73929_5836_1_113 (nat_lit 1)

omit [Fact p.Prime] in
@[reducible] noncomputable def ec73929_5836_1_124 :
    Real :=
  ec73929_5836_1_113 (nat_lit 2)

omit [Fact p.Prime] in
@[reducible] noncomputable def ec73929_5836_1_126 :
    Real :=
  ec73929_5836_1_13 (@Zero.toOfNat0.{0} Real (@MulZeroClass.toZero.{0} Real (@instMulZeroClassOfSemiring.{0} Real ec73929_5836_1_22)))

omit [Fact p.Prime] in
@[reducible] noncomputable def ec73929_5836_1_127 :
    Nat → Nat → Nat :=
  @HMul.hMul.{0, 0, 0} Nat Nat Nat (@instHMul.{0} Nat (@Distrib.toMul.{0} Nat ec73929_5836_1_72))

omit [Fact p.Prime] in
@[reducible] noncomputable def ec73929_5836_1_128 :
    Real → Real → Real :=
  ec73929_5836_1_59 (@instHMul.{0} Real (@Distrib.toMul.{0} Real ec73929_5836_1_74))

omit [Fact p.Prime] in
@[reducible] noncomputable def ec73929_5836_1_130 :
    Real → Real → Real :=
  ec73929_5836_1_54 (@instHAdd.{0} Real (@AddCommMagma.toAdd.{0} Real (@AddCommSemigroup.toAddCommMagma.{0} Real (@AddCommMonoid.toAddCommSemigroup.{0} Real Real.instAddCommMonoid))))

omit [Fact p.Prime] in
@[reducible] noncomputable def ec73929_5836_1_132 :
    Real → Real → Real :=
  ec73929_5836_1_54 (@instHAdd.{0} Real (@Distrib.toAdd.{0} Real ec73929_5836_1_74))

omit [Fact p.Prime] in
theorem ec73929_5836_1_133 :
    @Eq.{1} Real ec73929_5836_1_123 ec73929_5836_1_123 :=
  @rfl.{1} Real ec73929_5836_1_123

omit [Fact p.Prime] in
theorem ec73929_5836_1_134 :
    @Eq.{1} Nat ec73929_5836_1_118 ec73929_5836_1_118 :=
  @rfl.{1} Nat ec73929_5836_1_118

omit [Fact p.Prime] in
theorem ec73929_5836_1_135 :
    @Eq.{1} Real (@HMul.hMul.{0, 0, 0} Real Real Real (@instHMul.{0} Real (@Distrib.toMul.{0} Real (@instDistribOfSemiring.{0} Real (@CommSemiring.toSemiring.{0} Real Real.instCommSemiring)))) ec73929_5836_1_123 (@OfNat.ofNat.{0} Real (nat_lit 0) (@Zero.toOfNat0.{0} Real (@MulZeroClass.toZero.{0} Real (@instMulZeroClassOfSemiring.{0} Real (@CommSemiring.toSemiring.{0} Real Real.instCommSemiring)))))) (@OfNat.ofNat.{0} Real (nat_lit 0) (@Zero.toOfNat0.{0} Real (@MulZeroClass.toZero.{0} Real (@instMulZeroClassOfSemiring.{0} Real (@CommSemiring.toSemiring.{0} Real Real.instCommSemiring))))) :=
  ec73929_5836_1_11 ec73929_5836_1_123

omit [Fact p.Prime] in
theorem ec73929_5836_1_136 :
    ∀ {b c : Real} (a₁ : Real), @Eq.{1} Real (@HAdd.hAdd.{0, 0, 0} Real Real Real (@instHAdd.{0} Real (@Distrib.toAdd.{0} Real (@instDistribOfSemiring.{0} Real (@CommSemiring.toSemiring.{0} Real Real.instCommSemiring)))) ec73929_5836_1_126 b) c → @Eq.{1} Real (@HAdd.hAdd.{0, 0, 0} Real Real Real (@instHAdd.{0} Real (@Distrib.toAdd.{0} Real (@instDistribOfSemiring.{0} Real (@CommSemiring.toSemiring.{0} Real Real.instCommSemiring)))) (@HAdd.hAdd.{0, 0, 0} Real Real Real (@instHAdd.{0} Real (@Distrib.toAdd.{0} Real (@instDistribOfSemiring.{0} Real (@CommSemiring.toSemiring.{0} Real Real.instCommSemiring)))) a₁ ec73929_5836_1_126) b) (@HAdd.hAdd.{0, 0, 0} Real Real Real (@instHAdd.{0} Real (@Distrib.toAdd.{0} Real (@instDistribOfSemiring.{0} Real (@CommSemiring.toSemiring.{0} Real Real.instCommSemiring)))) a₁ c) :=
  @ec73929_5836_1_19 ec73929_5836_1_126

omit [Fact p.Prime] in
theorem ec73929_5836_1_138 :
    @Eq.{1} Real (@HAdd.hAdd.{0, 0, 0} Real Real Real (@instHAdd.{0} Real (@Distrib.toAdd.{0} Real (@instDistribOfSemiring.{0} Real (@CommSemiring.toSemiring.{0} Real Real.instCommSemiring)))) (@OfNat.ofNat.{0} Real (nat_lit 0) (@Zero.toOfNat0.{0} Real (@MulZeroClass.toZero.{0} Real (@instMulZeroClassOfSemiring.{0} Real (@CommSemiring.toSemiring.{0} Real Real.instCommSemiring))))) ec73929_5836_1_126) ec73929_5836_1_126 :=
  ec73929_5836_1_1 ec73929_5836_1_126

omit [Fact p.Prime] in
theorem ec73929_5836_1_139 :
    ∀ {b₁ b₂ c₁ c₂ d : Real}, @Eq.{1} Real (@HMul.hMul.{0, 0, 0} Real Real Real (@instHMul.{0} Real (@Distrib.toMul.{0} Real (@instDistribOfSemiring.{0} Real (@CommSemiring.toSemiring.{0} Real Real.instCommSemiring)))) ec73929_5836_1_123 b₁) c₁ → @Eq.{1} Real (@HMul.hMul.{0, 0, 0} Real Real Real (@instHMul.{0} Real (@Distrib.toMul.{0} Real (@instDistribOfSemiring.{0} Real (@CommSemiring.toSemiring.{0} Real Real.instCommSemiring)))) ec73929_5836_1_123 b₂) c₂ → @Eq.{1} Real (@HAdd.hAdd.{0, 0, 0} Real Real Real (@instHAdd.{0} Real (@Distrib.toAdd.{0} Real (@instDistribOfSemiring.{0} Real (@CommSemiring.toSemiring.{0} Real Real.instCommSemiring)))) (@HAdd.hAdd.{0, 0, 0} Real Real Real (@instHAdd.{0} Real (@Distrib.toAdd.{0} Real (@instDistribOfSemiring.{0} Real (@CommSemiring.toSemiring.{0} Real Real.instCommSemiring)))) c₁ (@OfNat.ofNat.{0} Real (nat_lit 0) (@Zero.toOfNat0.{0} Real (@MulZeroClass.toZero.{0} Real (@instMulZeroClassOfSemiring.{0} Real (@CommSemiring.toSemiring.{0} Real Real.instCommSemiring)))))) c₂) d → @Eq.{1} Real (@HMul.hMul.{0, 0, 0} Real Real Real (@instHMul.{0} Real (@Distrib.toMul.{0} Real (@instDistribOfSemiring.{0} Real (@CommSemiring.toSemiring.{0} Real Real.instCommSemiring)))) ec73929_5836_1_123 (@HAdd.hAdd.{0, 0, 0} Real Real Real (@instHAdd.{0} Real (@Distrib.toAdd.{0} Real (@instDistribOfSemiring.{0} Real (@CommSemiring.toSemiring.{0} Real Real.instCommSemiring)))) b₁ b₂)) d :=
  @ec73929_5836_1_30 ec73929_5836_1_123

omit [Fact p.Prime] in
theorem ec73929_5836_1_140 :
    ∀ {b c : Real} (a₁ : Real) (a₂ : Nat), @Eq.{1} Real (@HMul.hMul.{0, 0, 0} Real Real Real (@instHMul.{0} Real (@Distrib.toMul.{0} Real (@instDistribOfSemiring.{0} Real (@CommSemiring.toSemiring.{0} Real Real.instCommSemiring)))) ec73929_5836_1_123 b) c → @Eq.{1} Real (@HMul.hMul.{0, 0, 0} Real Real Real (@instHMul.{0} Real (@Distrib.toMul.{0} Real (@instDistribOfSemiring.{0} Real (@CommSemiring.toSemiring.{0} Real Real.instCommSemiring)))) (@HMul.hMul.{0, 0, 0} Real Real Real (@instHMul.{0} Real (@Distrib.toMul.{0} Real (@instDistribOfSemiring.{0} Real (@CommSemiring.toSemiring.{0} Real Real.instCommSemiring)))) (@HPow.hPow.{0, 0, 0} Real Nat Real (@instHPow.{0, 0} Real Nat (@NPow.toPow.{0} Real (@Monoid.toNPow.{0} Real (@Semiring.toMonoid.{0} Real (@CommSemiring.toSemiring.{0} Real Real.instCommSemiring))))) a₁ a₂) ec73929_5836_1_123) b) (@HMul.hMul.{0, 0, 0} Real Real Real (@instHMul.{0} Real (@Distrib.toMul.{0} Real (@instDistribOfSemiring.{0} Real (@CommSemiring.toSemiring.{0} Real Real.instCommSemiring)))) (@HPow.hPow.{0, 0, 0} Real Nat Real (@instHPow.{0, 0} Real Nat (@NPow.toPow.{0} Real (@Monoid.toNPow.{0} Real (@Semiring.toMonoid.{0} Real (@CommSemiring.toSemiring.{0} Real Real.instCommSemiring))))) a₁ a₂) c) :=
  @ec73929_5836_1_35 ec73929_5836_1_123

omit [Fact p.Prime] in
@[reducible] noncomputable def ec73929_5836_1_141 :
    Real → Real :=
  ec73929_5836_1_104 ec73929_5836_1_79

omit [Fact p.Prime] in
@[reducible] noncomputable def ec73929_5836_1_144 :
    (p : Nat) → Fact (Nat.Prime p) → MulZeroClass.{0} (ZMod p) :=
  fun (p : Nat) (ec_h0 : Fact (Nat.Prime p)) ↦ @instMulZeroClassOfSemiring.{0} (ZMod p) (ec73929_5836_1_122 p ec_h0)

omit [Fact p.Prime] in
theorem ec73929_5836_1_145 :
    ∀ {b₃ c : Real} (b₁ : Real) (b₂ : Nat), @Eq.{1} Real (@HMul.hMul.{0, 0, 0} Real Real Real (@instHMul.{0} Real (@Distrib.toMul.{0} Real (@instDistribOfSemiring.{0} Real (@CommSemiring.toSemiring.{0} Real Real.instCommSemiring)))) ec73929_5836_1_123 b₃) c → @Eq.{1} Real (@HMul.hMul.{0, 0, 0} Real Real Real (@instHMul.{0} Real (@Distrib.toMul.{0} Real (@instDistribOfSemiring.{0} Real (@CommSemiring.toSemiring.{0} Real Real.instCommSemiring)))) ec73929_5836_1_123 (@HMul.hMul.{0, 0, 0} Real Real Real (@instHMul.{0} Real (@Distrib.toMul.{0} Real (@instDistribOfSemiring.{0} Real (@CommSemiring.toSemiring.{0} Real Real.instCommSemiring)))) (@HPow.hPow.{0, 0, 0} Real Nat Real (@instHPow.{0, 0} Real Nat (@NPow.toPow.{0} Real (@Monoid.toNPow.{0} Real (@Semiring.toMonoid.{0} Real (@CommSemiring.toSemiring.{0} Real Real.instCommSemiring))))) b₁ b₂) b₃)) (@HMul.hMul.{0, 0, 0} Real Real Real (@instHMul.{0} Real (@Distrib.toMul.{0} Real (@instDistribOfSemiring.{0} Real (@CommSemiring.toSemiring.{0} Real Real.instCommSemiring)))) (@HPow.hPow.{0, 0, 0} Real Nat Real (@instHPow.{0, 0} Real Nat (@NPow.toPow.{0} Real (@Monoid.toNPow.{0} Real (@Semiring.toMonoid.{0} Real (@CommSemiring.toSemiring.{0} Real Real.instCommSemiring))))) b₁ b₂) c) :=
  @ec73929_5836_1_5 ec73929_5836_1_123

omit [Fact p.Prime] in
theorem ec73929_5836_1_146 :
    ∀ (K : Real) {a₃ b : Real}, @Eq.{1} Real (@Neg.neg.{0} Real (@NegZeroClass.toNeg.{0} Real (@SubNegZeroMonoid.toNegZeroClass.{0} Real (@SubtractionMonoid.toSubNegZeroMonoid.{0} Real (@SubtractionCommMonoid.toSubtractionMonoid.{0} Real (@AddCommGroup.toDivisionAddCommMonoid.{0} Real (@Ring.toAddCommGroup.{0} Real (@CommRing.toRing.{0} Real Real.commRing))))))) a₃) b → @Eq.{1} Real (@Neg.neg.{0} Real (@NegZeroClass.toNeg.{0} Real (@SubNegZeroMonoid.toNegZeroClass.{0} Real (@SubtractionMonoid.toSubNegZeroMonoid.{0} Real (@SubtractionCommMonoid.toSubtractionMonoid.{0} Real (@AddCommGroup.toDivisionAddCommMonoid.{0} Real (@Ring.toAddCommGroup.{0} Real (@CommRing.toRing.{0} Real Real.commRing))))))) (@HMul.hMul.{0, 0, 0} Real Real Real (@instHMul.{0} Real (@Distrib.toMul.{0} Real (@instDistribOfSemiring.{0} Real (@CommSemiring.toSemiring.{0} Real (@CommRing.toCommSemiring.{0} Real Real.commRing))))) (@HPow.hPow.{0, 0, 0} Real Nat Real (@instHPow.{0, 0} Real Nat (@NPow.toPow.{0} Real (@Monoid.toNPow.{0} Real (@Semiring.toMonoid.{0} Real (@CommSemiring.toSemiring.{0} Real (@CommRing.toCommSemiring.{0} Real Real.commRing)))))) K ec73929_5836_1_118) a₃)) (@HMul.hMul.{0, 0, 0} Real Real Real (@instHMul.{0} Real (@Distrib.toMul.{0} Real (@instDistribOfSemiring.{0} Real (@CommSemiring.toSemiring.{0} Real (@CommRing.toCommSemiring.{0} Real Real.commRing))))) (@HPow.hPow.{0, 0, 0} Real Nat Real (@instHPow.{0, 0} Real Nat (@NPow.toPow.{0} Real (@Monoid.toNPow.{0} Real (@Semiring.toMonoid.{0} Real (@CommSemiring.toSemiring.{0} Real (@CommRing.toCommSemiring.{0} Real Real.commRing)))))) K ec73929_5836_1_118) b) :=
  fun (K : Real) ↦ @ec73929_5836_1_14 K ec73929_5836_1_118

omit [Fact p.Prime] in
@[reducible] noncomputable def ec73929_5836_1_148 :
    Real → Real :=
  fun (B : Real) ↦ ec73929_5836_1_141 B

omit [Fact p.Prime] in
@[reducible] noncomputable def ec73929_5836_1_150 :
    Real :=
  ec73929_5836_1_13 (@Zero.toOfNat0.{0} Real (@NegZeroClass.toZero.{0} Real (@SubNegZeroMonoid.toNegZeroClass.{0} Real (@SubtractionMonoid.toSubNegZeroMonoid.{0} Real (@SubtractionCommMonoid.toSubtractionMonoid.{0} Real (@AddCommGroup.toDivisionAddCommMonoid.{0} Real Real.instAddCommGroup))))))

omit [Fact p.Prime] in
@[reducible] noncomputable def ec73929_5836_1_151 :
    Real → Nat → Real :=
  ec73929_5836_1_55 (ec73929_5836_1_43 (@NPow.toPow.{0} Real (@Monoid.toNPow.{0} Real (@Semiring.toMonoid.{0} Real ec73929_5836_1_22))))

omit [Fact p.Prime] in
theorem ec73929_5836_1_152 :
    @Eq.{1} (Real → Real → Real) ec73929_5836_1_128 ec73929_5836_1_128 :=
  ec73929_5836_1_52 ec73929_5836_1_128

omit [Fact p.Prime] in
@[reducible] noncomputable def ec73929_5836_1_153 :
    Real → Real → Real :=
  ec73929_5836_1_54 (@instHAdd.{0} Real (@Distrib.toAdd.{0} Real (@instDistribOfSemiring.{0} Real ec73929_5836_1_87)))

omit [Fact p.Prime] in
@[reducible] noncomputable def ec73929_5836_1_154 :
    Real → Nat → Real :=
  fun (B : Real) ↦ ec73929_5836_1_151 B

omit [Fact p.Prime] in
theorem ec73929_5836_1_155 :
    @Eq.{1} (Real → Real → Real) ec73929_5836_1_132 ec73929_5836_1_132 :=
  ec73929_5836_1_52 ec73929_5836_1_132

omit [Fact p.Prime] in
@[reducible] noncomputable def ec73929_5836_1_157 :
    Real → Real → Real :=
  ec73929_5836_1_53 (@instHDiv.{0} Real (@DivInvMonoid.toDiv.{0} Real (@GroupWithZero.toDivInvMonoid.{0} Real ec73929_5836_1_83)))

omit [Fact p.Prime] in
theorem ec73929_5836_1_159 :
    ∀ {a b : Real} {a' b' c : Nat}, @Eq.{1} (Real → Real → Real) ec73929_5836_1_128 (@HMul.hMul.{0, 0, 0} Real Real Real (@instHMul.{0} Real (@Distrib.toMul.{0} Real (@instDistribOfSemiring.{0} Real ec73929_5836_1_22)))) → @Mathlib.Meta.NormNum.IsNat.{0} Real (@AddCommMonoidWithOne.toAddMonoidWithOne.{0} Real (@NonAssocSemiring.toAddCommMonoidWithOne.{0} Real (@Semiring.toNonAssocSemiring.{0} Real ec73929_5836_1_22))) a a' → @Mathlib.Meta.NormNum.IsNat.{0} Real (@AddCommMonoidWithOne.toAddMonoidWithOne.{0} Real (@NonAssocSemiring.toAddCommMonoidWithOne.{0} Real (@Semiring.toNonAssocSemiring.{0} Real ec73929_5836_1_22))) b b' → @Eq.{1} Nat (Nat.mul a' b') c → @Mathlib.Meta.NormNum.IsNat.{0} Real (@AddCommMonoidWithOne.toAddMonoidWithOne.{0} Real (@NonAssocSemiring.toAddCommMonoidWithOne.{0} Real (@Semiring.toNonAssocSemiring.{0} Real ec73929_5836_1_22))) (@HMul.hMul.{0, 0, 0} Real Real Real (@instHMul.{0} Real (@Distrib.toMul.{0} Real (@instDistribOfSemiring.{0} Real ec73929_5836_1_22))) a b) c :=
  @Mathlib.Meta.NormNum.isNat_mul.{0} Real ec73929_5836_1_22 ec73929_5836_1_128

omit [Fact p.Prime] in
@[reducible] noncomputable def ec73929_5836_1_160 :
    Real → Real → Real :=
  ec73929_5836_1_59 (@instHMul.{0} Real (@Distrib.toMul.{0} Real (@instDistribOfSemiring.{0} Real (@Ring.toSemiring.{0} Real ec73929_5836_1_78))))

omit [Fact p.Prime] in
@[reducible] noncomputable def ec73929_5836_1_161 :
    Real → Real :=
  fun (B : Real) ↦ @Inv.inv.{0} Real (@InvOneClass.toInv.{0} Real (@DivInvOneMonoid.toInvOneClass.{0} Real (@DivisionMonoid.toDivInvOneMonoid.{0} Real (@DivisionCommMonoid.toDivisionMonoid.{0} Real (@CommGroupWithZero.toDivisionCommMonoid.{0} Real (@Semifield.toCommGroupWithZero.{0} Real ec73929_5836_1_29)))))) B

omit [Fact p.Prime] in
@[reducible] noncomputable def ec73929_5836_1_162 :
    (p : Nat) → Fact (Nat.Prime p) → Mul.{0} (ZMod p) :=
  fun (p : Nat) (ec_h0 : Fact (Nat.Prime p)) ↦ @Distrib.toMul.{0} (ZMod p) (@instDistribOfSemiring.{0} (ZMod p) (ec73929_5836_1_122 p ec_h0))

omit [Fact p.Prime] in
@[reducible] noncomputable def ec73929_5836_1_163 :
    Real → Real :=
  fun (B : Real) ↦ ec73929_5836_1_55 (ec73929_5836_1_43 (@NPow.toPow.{0} Real (@Monoid.toNPow.{0} Real Real.instMonoid))) B ec73929_5836_1_73

omit [Fact p.Prime] in
@[reducible] noncomputable def ec73929_5836_1_165 :
    Real :=
  ec73929_5836_1_3 (ec73929_5836_1_15 Real.instNatCast ec73929_5836_1_117)

omit [Fact p.Prime] in
theorem ec73929_5836_1_169 :
    ∀ (B : Real), @Eq.{1} Real (ec73929_5836_1_161 B) (ec73929_5836_1_161 B) :=
  fun (B : Real) ↦ @Eq.refl.{1} Real (ec73929_5836_1_161 B)

omit [Fact p.Prime] in
@[reducible] noncomputable def ec73929_5836_1_171 :
    Real → Real :=
  @Neg.neg.{0} Real (@NegZeroClass.toNeg.{0} Real (@SubNegZeroMonoid.toNegZeroClass.{0} Real (@SubtractionMonoid.toSubNegZeroMonoid.{0} Real (@SubtractionCommMonoid.toSubtractionMonoid.{0} Real (@AddCommGroup.toDivisionAddCommMonoid.{0} Real (@Ring.toAddCommGroup.{0} Real ec73929_5836_1_78))))))

omit [Fact p.Prime] in
theorem ec73929_5836_1_175 :
    ∀ (B : Real) (a₂ : Nat) {a₃ b : Real}, @Eq.{1} Real (@Neg.neg.{0} Real (@NegZeroClass.toNeg.{0} Real (@SubNegZeroMonoid.toNegZeroClass.{0} Real (@SubtractionMonoid.toSubNegZeroMonoid.{0} Real (@SubtractionCommMonoid.toSubtractionMonoid.{0} Real (@AddCommGroup.toDivisionAddCommMonoid.{0} Real (@Ring.toAddCommGroup.{0} Real (@CommRing.toRing.{0} Real Real.commRing))))))) a₃) b → @Eq.{1} Real (@Neg.neg.{0} Real (@NegZeroClass.toNeg.{0} Real (@SubNegZeroMonoid.toNegZeroClass.{0} Real (@SubtractionMonoid.toSubNegZeroMonoid.{0} Real (@SubtractionCommMonoid.toSubtractionMonoid.{0} Real (@AddCommGroup.toDivisionAddCommMonoid.{0} Real (@Ring.toAddCommGroup.{0} Real (@CommRing.toRing.{0} Real Real.commRing))))))) (@HMul.hMul.{0, 0, 0} Real Real Real (@instHMul.{0} Real (@Distrib.toMul.{0} Real (@instDistribOfSemiring.{0} Real (@CommSemiring.toSemiring.{0} Real (@CommRing.toCommSemiring.{0} Real Real.commRing))))) (@HPow.hPow.{0, 0, 0} Real Nat Real (@instHPow.{0, 0} Real Nat (@NPow.toPow.{0} Real (@Monoid.toNPow.{0} Real (@Semiring.toMonoid.{0} Real (@CommSemiring.toSemiring.{0} Real (@CommRing.toCommSemiring.{0} Real Real.commRing)))))) (ec73929_5836_1_161 B) a₂) a₃)) (@HMul.hMul.{0, 0, 0} Real Real Real (@instHMul.{0} Real (@Distrib.toMul.{0} Real (@instDistribOfSemiring.{0} Real (@CommSemiring.toSemiring.{0} Real (@CommRing.toCommSemiring.{0} Real Real.commRing))))) (@HPow.hPow.{0, 0, 0} Real Nat Real (@instHPow.{0, 0} Real Nat (@NPow.toPow.{0} Real (@Monoid.toNPow.{0} Real (@Semiring.toMonoid.{0} Real (@CommSemiring.toSemiring.{0} Real (@CommRing.toCommSemiring.{0} Real Real.commRing)))))) (ec73929_5836_1_161 B) a₂) b) :=
  fun (B : Real) ↦ ec73929_5836_1_14 (ec73929_5836_1_161 B)

omit [Fact p.Prime] in
theorem ec73929_5836_1_176 :
    ∀ {a b : Real} {a' b' c : Int}, @Eq.{1} (Real → Real → Real) ec73929_5836_1_132 (@HAdd.hAdd.{0, 0, 0} Real Real Real (@instHAdd.{0} Real (@Distrib.toAdd.{0} Real (@instDistribOfSemiring.{0} Real (@Ring.toSemiring.{0} Real ec73929_5836_1_78))))) → @Mathlib.Meta.NormNum.IsInt.{0} Real ec73929_5836_1_78 a a' → @Mathlib.Meta.NormNum.IsInt.{0} Real ec73929_5836_1_78 b b' → @Eq.{1} Int (Int.add a' b') c → @Mathlib.Meta.NormNum.IsInt.{0} Real ec73929_5836_1_78 (ec73929_5836_1_132 a b) c :=
  @Mathlib.Meta.NormNum.isInt_add.{0} Real ec73929_5836_1_78 ec73929_5836_1_132

omit [Fact p.Prime] in
theorem ec73929_5836_1_179 :
    @Eq.{1} (Real → Real → Real) ec73929_5836_1_160 ec73929_5836_1_160 :=
  ec73929_5836_1_52 ec73929_5836_1_160

omit [Fact p.Prime] in
theorem ec73929_5836_1_181 :
    @Eq.{1} (Real → Real) ec73929_5836_1_171 ec73929_5836_1_171 :=
  @Eq.refl.{1} (Real → Real) ec73929_5836_1_171

omit [Fact p.Prime] in
@[reducible] noncomputable def ec73929_5836_1_189 :
    (p : Nat) → Fact (Nat.Prime p) → ZMod p :=
  fun (p : Nat) (ec_h0 : Fact (Nat.Prime p)) ↦ @OfNat.ofNat.{0} (ZMod p) (nat_lit 0) (@Zero.toOfNat0.{0} (ZMod p) (@MulZeroClass.toZero.{0} (ZMod p) (ec73929_5836_1_144 p ec_h0)))

omit [Fact p.Prime] in
@[reducible] noncomputable def ec73929_5836_1_190 :
    Real → Real :=
  ec73929_5836_1_132 ec73929_5836_1_123

omit [Fact p.Prime] in
theorem ec73929_5836_1_191 :
    ∀ (x : Real) (e : Nat), @Mathlib.Meta.NormNum.IsNat.{0} Real (@AddCommMonoidWithOne.toAddMonoidWithOne.{0} Real (@NonAssocSemiring.toAddCommMonoidWithOne.{0} Real (@Semiring.toNonAssocSemiring.{0} Real (@CommSemiring.toSemiring.{0} Real Real.instCommSemiring)))) (@HAdd.hAdd.{0, 0, 0} Real Real Real (@instHAdd.{0} Real (@Distrib.toAdd.{0} Real (@instDistribOfSemiring.{0} Real (@CommSemiring.toSemiring.{0} Real Real.instCommSemiring)))) ec73929_5836_1_123 ec73929_5836_1_107) (nat_lit 0) → @Mathlib.Meta.NormNum.IsNat.{0} Real (@AddCommMonoidWithOne.toAddMonoidWithOne.{0} Real (@NonAssocSemiring.toAddCommMonoidWithOne.{0} Real (@Semiring.toNonAssocSemiring.{0} Real (@CommSemiring.toSemiring.{0} Real Real.instCommSemiring)))) (@HAdd.hAdd.{0, 0, 0} Real Real Real (@instHAdd.{0} Real (@Distrib.toAdd.{0} Real (@instDistribOfSemiring.{0} Real (@CommSemiring.toSemiring.{0} Real Real.instCommSemiring)))) (@HMul.hMul.{0, 0, 0} Real Real Real (@instHMul.{0} Real (@Distrib.toMul.{0} Real (@instDistribOfSemiring.{0} Real (@CommSemiring.toSemiring.{0} Real Real.instCommSemiring)))) (@HPow.hPow.{0, 0, 0} Real Nat Real (@instHPow.{0, 0} Real Nat (@NPow.toPow.{0} Real (@Monoid.toNPow.{0} Real (@Semiring.toMonoid.{0} Real (@CommSemiring.toSemiring.{0} Real Real.instCommSemiring))))) x e) ec73929_5836_1_123) (@HMul.hMul.{0, 0, 0} Real Real Real (@instHMul.{0} Real (@Distrib.toMul.{0} Real (@instDistribOfSemiring.{0} Real (@CommSemiring.toSemiring.{0} Real Real.instCommSemiring)))) (@HPow.hPow.{0, 0, 0} Real Nat Real (@instHPow.{0, 0} Real Nat (@NPow.toPow.{0} Real (@Monoid.toNPow.{0} Real (@Semiring.toMonoid.{0} Real (@CommSemiring.toSemiring.{0} Real Real.instCommSemiring))))) x e) ec73929_5836_1_107)) (nat_lit 0) :=
  @ec73929_5836_1_40 ec73929_5836_1_123 ec73929_5836_1_107

omit [Fact p.Prime] in
theorem ec73929_5836_1_192 :
    ∀ (a : Real), @Eq.{1} Real (@HAdd.hAdd.{0, 0, 0} Real Real Real (@instHAdd.{0} Real (@Distrib.toAdd.{0} Real (@instDistribOfSemiring.{0} Real (@DivisionSemiring.toSemiring.{0} Real ec73929_5836_1_63)))) (@HDiv.hDiv.{0, 0, 0} Real Real Real (@instHDiv.{0} Real (@DivInvMonoid.toDiv.{0} Real (@GroupWithZero.toDivInvMonoid.{0} Real (@DivisionSemiring.toGroupWithZero.{0} Real ec73929_5836_1_63)))) a (@OfNat.ofNat.{0} Real (nat_lit 2) (@instOfNatAtLeastTwo.{0} Real (nat_lit 2) (@AddMonoidWithOne.toNatCast.{0} Real (@AddCommMonoidWithOne.toAddMonoidWithOne.{0} Real (@NonAssocSemiring.toAddCommMonoidWithOne.{0} Real (@Semiring.toNonAssocSemiring.{0} Real (@DivisionSemiring.toSemiring.{0} Real ec73929_5836_1_63))))) (@Nat.instAtLeastTwoHAddOfNat (@OfNat.ofNat.{0} Nat (nat_lit 1) (instOfNatNat (nat_lit 1))) (@Nat.instNeZeroSucc (@OfNat.ofNat.{0} Nat (nat_lit 0) (instOfNatNat (nat_lit 0)))))))) (@HDiv.hDiv.{0, 0, 0} Real Real Real (@instHDiv.{0} Real (@DivInvMonoid.toDiv.{0} Real (@GroupWithZero.toDivInvMonoid.{0} Real (@DivisionSemiring.toGroupWithZero.{0} Real ec73929_5836_1_63)))) a (@OfNat.ofNat.{0} Real (nat_lit 2) (@instOfNatAtLeastTwo.{0} Real (nat_lit 2) (@AddMonoidWithOne.toNatCast.{0} Real (@AddCommMonoidWithOne.toAddMonoidWithOne.{0} Real (@NonAssocSemiring.toAddCommMonoidWithOne.{0} Real (@Semiring.toNonAssocSemiring.{0} Real (@DivisionSemiring.toSemiring.{0} Real ec73929_5836_1_63))))) (@Nat.instAtLeastTwoHAddOfNat (@OfNat.ofNat.{0} Nat (nat_lit 1) (instOfNatNat (nat_lit 1))) (@Nat.instNeZeroSucc (@OfNat.ofNat.{0} Nat (nat_lit 0) (instOfNatNat (nat_lit 0))))))))) a :=
  @add_halves.{0} Real ec73929_5836_1_63 (@CharZero.NeZero.two.{0} Real ec73929_5836_1_70 (@FloorSemiring.instCharZero.{0} Real (@Ring.toSemiring.{0} Real Real.instRing) Real.partialOrder ec73929_5836_1_64))

omit [Fact p.Prime] in
@[reducible] noncomputable def ec73929_5836_1_193 :
    Real → Real :=
  ec73929_5836_1_128 ec73929_5836_1_123

omit [Fact p.Prime] in
@[reducible] noncomputable def ec73929_5836_1_195 :
    Real → Real → Real :=
  fun (B K : Real) ↦ ec73929_5836_1_85 (ec73929_5836_1_163 B) K

omit [Fact p.Prime] in
theorem ec73929_5836_1_196 :
    ∀ (B : Real) (e : Nat), @Mathlib.Meta.NormNum.IsNat.{0} Real (@AddCommMonoidWithOne.toAddMonoidWithOne.{0} Real (@NonAssocSemiring.toAddCommMonoidWithOne.{0} Real (@Semiring.toNonAssocSemiring.{0} Real (@CommSemiring.toSemiring.{0} Real Real.instCommSemiring)))) (@HAdd.hAdd.{0, 0, 0} Real Real Real (@instHAdd.{0} Real (@Distrib.toAdd.{0} Real (@instDistribOfSemiring.{0} Real (@CommSemiring.toSemiring.{0} Real Real.instCommSemiring)))) ec73929_5836_1_123 ec73929_5836_1_107) (nat_lit 0) → @Mathlib.Meta.NormNum.IsNat.{0} Real (@AddCommMonoidWithOne.toAddMonoidWithOne.{0} Real (@NonAssocSemiring.toAddCommMonoidWithOne.{0} Real (@Semiring.toNonAssocSemiring.{0} Real (@CommSemiring.toSemiring.{0} Real Real.instCommSemiring)))) (@HAdd.hAdd.{0, 0, 0} Real Real Real (@instHAdd.{0} Real (@Distrib.toAdd.{0} Real (@instDistribOfSemiring.{0} Real (@CommSemiring.toSemiring.{0} Real Real.instCommSemiring)))) (@HMul.hMul.{0, 0, 0} Real Real Real (@instHMul.{0} Real (@Distrib.toMul.{0} Real (@instDistribOfSemiring.{0} Real (@CommSemiring.toSemiring.{0} Real Real.instCommSemiring)))) (@HPow.hPow.{0, 0, 0} Real Nat Real (@instHPow.{0, 0} Real Nat (@NPow.toPow.{0} Real (@Monoid.toNPow.{0} Real (@Semiring.toMonoid.{0} Real (@CommSemiring.toSemiring.{0} Real Real.instCommSemiring))))) B e) ec73929_5836_1_123) (@HMul.hMul.{0, 0, 0} Real Real Real (@instHMul.{0} Real (@Distrib.toMul.{0} Real (@instDistribOfSemiring.{0} Real (@CommSemiring.toSemiring.{0} Real Real.instCommSemiring)))) (@HPow.hPow.{0, 0, 0} Real Nat Real (@instHPow.{0, 0} Real Nat (@NPow.toPow.{0} Real (@Monoid.toNPow.{0} Real (@Semiring.toMonoid.{0} Real (@CommSemiring.toSemiring.{0} Real Real.instCommSemiring))))) B e) ec73929_5836_1_107)) (nat_lit 0) :=
  fun (B : Real) ↦ ec73929_5836_1_191 B

omit [Fact p.Prime] in
theorem ec73929_5836_1_198 :
    ∀ {a b : Real} {a' b' c : Int}, @Eq.{1} (Real → Real → Real) ec73929_5836_1_160 (@HMul.hMul.{0, 0, 0} Real Real Real (@instHMul.{0} Real (@Distrib.toMul.{0} Real (@instDistribOfSemiring.{0} Real (@Ring.toSemiring.{0} Real ec73929_5836_1_78))))) → @Mathlib.Meta.NormNum.IsInt.{0} Real ec73929_5836_1_78 a a' → @Mathlib.Meta.NormNum.IsInt.{0} Real ec73929_5836_1_78 b b' → @Eq.{1} Int (Int.mul a' b') c → @Mathlib.Meta.NormNum.IsInt.{0} Real ec73929_5836_1_78 (@HMul.hMul.{0, 0, 0} Real Real Real (@instHMul.{0} Real (@Distrib.toMul.{0} Real (@instDistribOfSemiring.{0} Real (@Ring.toSemiring.{0} Real ec73929_5836_1_78)))) a b) c :=
  @Mathlib.Meta.NormNum.isInt_mul.{0} Real ec73929_5836_1_78 ec73929_5836_1_160

omit [Fact p.Prime] in
theorem ec73929_5836_1_200 :
    ∀ {b c₁ c₂ d : Real}, @Eq.{1} Real (@HMul.hMul.{0, 0, 0} Real Real Real (@instHMul.{0} Real (@Distrib.toMul.{0} Real (@instDistribOfSemiring.{0} Real (@CommSemiring.toSemiring.{0} Real Real.instCommSemiring)))) ec73929_5836_1_123 b) c₁ → @Eq.{1} Real (@HMul.hMul.{0, 0, 0} Real Real Real (@instHMul.{0} Real (@Distrib.toMul.{0} Real (@instDistribOfSemiring.{0} Real (@CommSemiring.toSemiring.{0} Real Real.instCommSemiring)))) ec73929_5836_1_126 b) c₂ → @Eq.{1} Real (@HAdd.hAdd.{0, 0, 0} Real Real Real (@instHAdd.{0} Real (@Distrib.toAdd.{0} Real (@instDistribOfSemiring.{0} Real (@CommSemiring.toSemiring.{0} Real Real.instCommSemiring)))) c₁ c₂) d → @Eq.{1} Real (@HMul.hMul.{0, 0, 0} Real Real Real (@instHMul.{0} Real (@Distrib.toMul.{0} Real (@instDistribOfSemiring.{0} Real (@CommSemiring.toSemiring.{0} Real Real.instCommSemiring)))) (@HAdd.hAdd.{0, 0, 0} Real Real Real (@instHAdd.{0} Real (@Distrib.toAdd.{0} Real (@instDistribOfSemiring.{0} Real (@CommSemiring.toSemiring.{0} Real Real.instCommSemiring)))) ec73929_5836_1_123 ec73929_5836_1_126) b) d :=
  @ec73929_5836_1_33 ec73929_5836_1_123 ec73929_5836_1_126

omit [Fact p.Prime] in
theorem ec73929_5836_1_201 :
    ∀ (f : Real → Prop), @Eq.{1} Real ec73929_5836_1_123 ec73929_5836_1_123 → @Eq.{1} Prop (f ec73929_5836_1_123) (f ec73929_5836_1_123) :=
  @ec73929_5836_1_27 ec73929_5836_1_123 ec73929_5836_1_123

omit [Fact p.Prime] in
@[reducible] noncomputable def ec73929_5836_1_203 :
    (p : Nat) → Fact (Nat.Prime p) → ZMod p → ZMod p → ZMod p :=
  fun (p : Nat) (ec_h0 : Fact (Nat.Prime p)) ↦ ec73929_5836_1_88 p (ec73929_5836_1_0 p (ec73929_5836_1_162 p ec_h0))

omit [Fact p.Prime] in
theorem ec73929_5836_1_204 :
    ∀ {a : Real} {a' b : Int}, @Eq.{1} (Real → Real) ec73929_5836_1_171 (@Neg.neg.{0} Real (@NegZeroClass.toNeg.{0} Real (@SubNegZeroMonoid.toNegZeroClass.{0} Real (@SubtractionMonoid.toSubNegZeroMonoid.{0} Real (@SubtractionCommMonoid.toSubtractionMonoid.{0} Real (@AddCommGroup.toDivisionAddCommMonoid.{0} Real (@Ring.toAddCommGroup.{0} Real ec73929_5836_1_78))))))) → @Mathlib.Meta.NormNum.IsInt.{0} Real ec73929_5836_1_78 a a' → @Eq.{1} Int (Int.neg a') b → @Mathlib.Meta.NormNum.IsInt.{0} Real ec73929_5836_1_78 (@Neg.neg.{0} Real (@NegZeroClass.toNeg.{0} Real (@SubNegZeroMonoid.toNegZeroClass.{0} Real (@SubtractionMonoid.toSubNegZeroMonoid.{0} Real (@SubtractionCommMonoid.toSubtractionMonoid.{0} Real (@AddCommGroup.toDivisionAddCommMonoid.{0} Real (@Ring.toAddCommGroup.{0} Real ec73929_5836_1_78)))))) a) b :=
  @Mathlib.Meta.NormNum.isInt_neg.{0} Real ec73929_5836_1_78 ec73929_5836_1_171

omit [Fact p.Prime] in
@[reducible] noncomputable def ec73929_5836_1_205 :
    Real :=
  @Inv.inv.{0} Real (@InvOneClass.toInv.{0} Real (@DivInvOneMonoid.toInvOneClass.{0} Real (@DivisionMonoid.toDivInvOneMonoid.{0} Real (@GroupWithZero.toDivisionMonoid.{0} Real ec73929_5836_1_83)))) ec73929_5836_1_123

omit [Fact p.Prime] in
@[reducible] noncomputable def ec73929_5836_1_209 :
    Real :=
  ec73929_5836_1_171 ec73929_5836_1_107

omit [Fact p.Prime] in
theorem ec73929_5836_1_211 :
    @Eq.{1} Real ec73929_5836_1_79 (@HAdd.hAdd.{0, 0, 0} Real Real Real (@instHAdd.{0} Real (@Distrib.toAdd.{0} Real (@instDistribOfSemiring.{0} Real (@CommSemiring.toSemiring.{0} Real Real.instCommSemiring)))) (@Nat.rawCast.{0} Real (@AddCommMonoidWithOne.toAddMonoidWithOne.{0} Real (@NonAssocSemiring.toAddCommMonoidWithOne.{0} Real (@Semiring.toNonAssocSemiring.{0} Real (@CommSemiring.toSemiring.{0} Real Real.instCommSemiring)))) (nat_lit 1)) (@OfNat.ofNat.{0} Real (nat_lit 0) (@Zero.toOfNat0.{0} Real (@MulZeroClass.toZero.{0} Real (@instMulZeroClassOfSemiring.{0} Real (@CommSemiring.toSemiring.{0} Real Real.instCommSemiring)))))) :=
  @Mathlib.Tactic.Ring.cast_pos.{0} Real Real.instCommSemiring ec73929_5836_1_79 (nat_lit 1) (@ec73929_5836_1_80 ec73929_5836_1_79 (nat_lit 1) (@Nat.cast_one.{0} Real ec73929_5836_1_70))

omit [Fact p.Prime] in
@[reducible] noncomputable def ec73929_5836_1_212 :
    Real :=
  ec73929_5836_1_3 (ec73929_5836_1_15 (@AddMonoidWithOne.toNatCast.{0} Real (@AddCommMonoidWithOne.toAddMonoidWithOne.{0} Real (@NonAssocSemiring.toAddCommMonoidWithOne.{0} Real (@Semiring.toNonAssocSemiring.{0} Real ec73929_5836_1_87)))) ec73929_5836_1_117)

omit [Fact p.Prime] in
theorem ec73929_5836_1_214 :
    @Mathlib.Meta.NormNum.IsInt.{0} Real ec73929_5836_1_78 ec73929_5836_1_123 (Int.ofNat (nat_lit 1)) :=
  @ec73929_5836_1_97 ec73929_5836_1_123 (nat_lit 1) ec73929_5836_1_120

omit [Fact p.Prime] in
theorem ec73929_5836_1_215 :
    ∀ (B : Real) {a₃ b : Real}, @Eq.{1} Real (@Neg.neg.{0} Real (@NegZeroClass.toNeg.{0} Real (@SubNegZeroMonoid.toNegZeroClass.{0} Real (@SubtractionMonoid.toSubNegZeroMonoid.{0} Real (@SubtractionCommMonoid.toSubtractionMonoid.{0} Real (@AddCommGroup.toDivisionAddCommMonoid.{0} Real (@Ring.toAddCommGroup.{0} Real (@CommRing.toRing.{0} Real Real.commRing))))))) a₃) b → @Eq.{1} Real (@Neg.neg.{0} Real (@NegZeroClass.toNeg.{0} Real (@SubNegZeroMonoid.toNegZeroClass.{0} Real (@SubtractionMonoid.toSubNegZeroMonoid.{0} Real (@SubtractionCommMonoid.toSubtractionMonoid.{0} Real (@AddCommGroup.toDivisionAddCommMonoid.{0} Real (@Ring.toAddCommGroup.{0} Real (@CommRing.toRing.{0} Real Real.commRing))))))) (@HMul.hMul.{0, 0, 0} Real Real Real (@instHMul.{0} Real (@Distrib.toMul.{0} Real (@instDistribOfSemiring.{0} Real (@CommSemiring.toSemiring.{0} Real (@CommRing.toCommSemiring.{0} Real Real.commRing))))) (@HPow.hPow.{0, 0, 0} Real Nat Real (@instHPow.{0, 0} Real Nat (@NPow.toPow.{0} Real (@Monoid.toNPow.{0} Real (@Semiring.toMonoid.{0} Real (@CommSemiring.toSemiring.{0} Real (@CommRing.toCommSemiring.{0} Real Real.commRing)))))) (ec73929_5836_1_161 B) ec73929_5836_1_118) a₃)) (@HMul.hMul.{0, 0, 0} Real Real Real (@instHMul.{0} Real (@Distrib.toMul.{0} Real (@instDistribOfSemiring.{0} Real (@CommSemiring.toSemiring.{0} Real (@CommRing.toCommSemiring.{0} Real Real.commRing))))) (@HPow.hPow.{0, 0, 0} Real Nat Real (@instHPow.{0, 0} Real Nat (@NPow.toPow.{0} Real (@Monoid.toNPow.{0} Real (@Semiring.toMonoid.{0} Real (@CommSemiring.toSemiring.{0} Real (@CommRing.toCommSemiring.{0} Real Real.commRing)))))) (ec73929_5836_1_161 B) ec73929_5836_1_118) b) :=
  fun (B : Real) ↦ @ec73929_5836_1_175 B ec73929_5836_1_118

omit [Fact p.Prime] in
@[reducible] noncomputable def ec73929_5836_1_216 :
    Real → Real :=
  fun (B : Real) ↦ ec73929_5836_1_141 (ec73929_5836_1_163 B)

omit [Fact p.Prime] in
theorem ec73929_5836_1_217 :
    @Mathlib.Meta.NormNum.IsInt.{0} Real ec73929_5836_1_78 ec73929_5836_1_124 (Int.ofNat (nat_lit 2)) :=
  @ec73929_5836_1_97 ec73929_5836_1_124 (nat_lit 2) (ec73929_5836_1_115 (nat_lit 2))

omit [Fact p.Prime] in
theorem ec73929_5836_1_218 :
    ∀ (B : Real) {a₃ b : Real}, @Eq.{1} Real (@Neg.neg.{0} Real (@NegZeroClass.toNeg.{0} Real (@SubNegZeroMonoid.toNegZeroClass.{0} Real (@SubtractionMonoid.toSubNegZeroMonoid.{0} Real (@SubtractionCommMonoid.toSubtractionMonoid.{0} Real (@AddCommGroup.toDivisionAddCommMonoid.{0} Real (@Ring.toAddCommGroup.{0} Real (@CommRing.toRing.{0} Real Real.commRing))))))) a₃) b → @Eq.{1} Real (@Neg.neg.{0} Real (@NegZeroClass.toNeg.{0} Real (@SubNegZeroMonoid.toNegZeroClass.{0} Real (@SubtractionMonoid.toSubNegZeroMonoid.{0} Real (@SubtractionCommMonoid.toSubtractionMonoid.{0} Real (@AddCommGroup.toDivisionAddCommMonoid.{0} Real (@Ring.toAddCommGroup.{0} Real (@CommRing.toRing.{0} Real Real.commRing))))))) (@HMul.hMul.{0, 0, 0} Real Real Real (@instHMul.{0} Real (@Distrib.toMul.{0} Real (@instDistribOfSemiring.{0} Real (@CommSemiring.toSemiring.{0} Real (@CommRing.toCommSemiring.{0} Real Real.commRing))))) (@HPow.hPow.{0, 0, 0} Real Nat Real (@instHPow.{0, 0} Real Nat (@NPow.toPow.{0} Real (@Monoid.toNPow.{0} Real (@Semiring.toMonoid.{0} Real (@CommSemiring.toSemiring.{0} Real (@CommRing.toCommSemiring.{0} Real Real.commRing)))))) (ec73929_5836_1_161 B) ec73929_5836_1_121) a₃)) (@HMul.hMul.{0, 0, 0} Real Real Real (@instHMul.{0} Real (@Distrib.toMul.{0} Real (@instDistribOfSemiring.{0} Real (@CommSemiring.toSemiring.{0} Real (@CommRing.toCommSemiring.{0} Real Real.commRing))))) (@HPow.hPow.{0, 0, 0} Real Nat Real (@instHPow.{0, 0} Real Nat (@NPow.toPow.{0} Real (@Monoid.toNPow.{0} Real (@Semiring.toMonoid.{0} Real (@CommSemiring.toSemiring.{0} Real (@CommRing.toCommSemiring.{0} Real Real.commRing)))))) (ec73929_5836_1_161 B) ec73929_5836_1_121) b) :=
  fun (B : Real) ↦ @ec73929_5836_1_175 B ec73929_5836_1_121

omit [Fact p.Prime] in
@[reducible] noncomputable def ec73929_5836_1_222 :
    Real → Nat → Real :=
  fun (B : Real) ↦ ec73929_5836_1_151 (ec73929_5836_1_161 B)

omit [Fact p.Prime] in
theorem ec73929_5836_1_223 :
    ∀ {a b : Real}, @LT.lt.{0} Real (@Preorder.toLT.{0} Real (@PartialOrder.toPreorder.{0} Real Real.partialOrder)) (@OfNat.ofNat.{0} Real (nat_lit 0) (@Zero.toOfNat0.{0} Real (@MulZeroClass.toZero.{0} Real (@MulZeroOneClass.toMulZeroClass.{0} Real (@MonoidWithZero.toMulZeroOneClass.{0} Real (@GroupWithZero.toMonoidWithZero.{0} Real ec73929_5836_1_83)))))) a → @LT.lt.{0} Real (@Preorder.toLT.{0} Real (@PartialOrder.toPreorder.{0} Real Real.partialOrder)) (@OfNat.ofNat.{0} Real (nat_lit 0) (@Zero.toOfNat0.{0} Real (@MulZeroClass.toZero.{0} Real (@MulZeroOneClass.toMulZeroClass.{0} Real (@MonoidWithZero.toMulZeroOneClass.{0} Real (@GroupWithZero.toMonoidWithZero.{0} Real ec73929_5836_1_83)))))) b → @LT.lt.{0} Real (@Preorder.toLT.{0} Real (@PartialOrder.toPreorder.{0} Real Real.partialOrder)) (@OfNat.ofNat.{0} Real (nat_lit 0) (@Zero.toOfNat0.{0} Real (@MulZeroClass.toZero.{0} Real (@MulZeroOneClass.toMulZeroClass.{0} Real (@MonoidWithZero.toMulZeroOneClass.{0} Real (@GroupWithZero.toMonoidWithZero.{0} Real ec73929_5836_1_83)))))) (@HDiv.hDiv.{0, 0, 0} Real Real Real (@instHDiv.{0} Real (@DivInvMonoid.toDiv.{0} Real (@GroupWithZero.toDivInvMonoid.{0} Real ec73929_5836_1_83))) a b) :=
  @div_pos.{0} Real ec73929_5836_1_83 Real.partialOrder (@PosMulReflectLE.toPosMulReflectLT.{0} Real ec73929_5836_1_47 Real.partialOrder (@PosMulStrictMono.toPosMulReflectLE.{0} Real (@MulZeroClass.toMul.{0} Real ec73929_5836_1_47) (@MulZeroClass.toZero.{0} Real ec73929_5836_1_47) Real.linearOrder ec73929_5836_1_69))

omit [Fact p.Prime] in
@[reducible] noncomputable def ec73929_5836_1_226 :
    Real :=
  ec73929_5836_1_190 ec73929_5836_1_126

omit [Fact p.Prime] in
theorem ec73929_5836_1_230 :
    ∀ (b₁ : Real) (b₂ : Nat), @Eq.{1} Real (@HMul.hMul.{0, 0, 0} Real Real Real (@instHMul.{0} Real (@Distrib.toMul.{0} Real (@instDistribOfSemiring.{0} Real (@CommSemiring.toSemiring.{0} Real Real.instCommSemiring)))) ec73929_5836_1_123 ec73929_5836_1_123) ec73929_5836_1_123 → @Eq.{1} Real (@HMul.hMul.{0, 0, 0} Real Real Real (@instHMul.{0} Real (@Distrib.toMul.{0} Real (@instDistribOfSemiring.{0} Real (@CommSemiring.toSemiring.{0} Real Real.instCommSemiring)))) ec73929_5836_1_123 (@HMul.hMul.{0, 0, 0} Real Real Real (@instHMul.{0} Real (@Distrib.toMul.{0} Real (@instDistribOfSemiring.{0} Real (@CommSemiring.toSemiring.{0} Real Real.instCommSemiring)))) (@HPow.hPow.{0, 0, 0} Real Nat Real (@instHPow.{0, 0} Real Nat (@NPow.toPow.{0} Real (@Monoid.toNPow.{0} Real (@Semiring.toMonoid.{0} Real (@CommSemiring.toSemiring.{0} Real Real.instCommSemiring))))) b₁ b₂) ec73929_5836_1_123)) (@HMul.hMul.{0, 0, 0} Real Real Real (@instHMul.{0} Real (@Distrib.toMul.{0} Real (@instDistribOfSemiring.{0} Real (@CommSemiring.toSemiring.{0} Real Real.instCommSemiring)))) (@HPow.hPow.{0, 0, 0} Real Nat Real (@instHPow.{0, 0} Real Nat (@NPow.toPow.{0} Real (@Monoid.toNPow.{0} Real (@Semiring.toMonoid.{0} Real (@CommSemiring.toSemiring.{0} Real Real.instCommSemiring))))) b₁ b₂) ec73929_5836_1_123) :=
  @ec73929_5836_1_145 ec73929_5836_1_123 ec73929_5836_1_123

omit [Fact p.Prime] in
theorem ec73929_5836_1_232 :
    ∀ (a₁ : Real) (a₂ : Nat), @Eq.{1} Real (@HMul.hMul.{0, 0, 0} Real Real Real (@instHMul.{0} Real (@Distrib.toMul.{0} Real (@instDistribOfSemiring.{0} Real (@CommSemiring.toSemiring.{0} Real Real.instCommSemiring)))) ec73929_5836_1_123 ec73929_5836_1_123) ec73929_5836_1_123 → @Eq.{1} Real (@HMul.hMul.{0, 0, 0} Real Real Real (@instHMul.{0} Real (@Distrib.toMul.{0} Real (@instDistribOfSemiring.{0} Real (@CommSemiring.toSemiring.{0} Real Real.instCommSemiring)))) (@HMul.hMul.{0, 0, 0} Real Real Real (@instHMul.{0} Real (@Distrib.toMul.{0} Real (@instDistribOfSemiring.{0} Real (@CommSemiring.toSemiring.{0} Real Real.instCommSemiring)))) (@HPow.hPow.{0, 0, 0} Real Nat Real (@instHPow.{0, 0} Real Nat (@NPow.toPow.{0} Real (@Monoid.toNPow.{0} Real (@Semiring.toMonoid.{0} Real (@CommSemiring.toSemiring.{0} Real Real.instCommSemiring))))) a₁ a₂) ec73929_5836_1_123) ec73929_5836_1_123) (@HMul.hMul.{0, 0, 0} Real Real Real (@instHMul.{0} Real (@Distrib.toMul.{0} Real (@instDistribOfSemiring.{0} Real (@CommSemiring.toSemiring.{0} Real Real.instCommSemiring)))) (@HPow.hPow.{0, 0, 0} Real Nat Real (@instHPow.{0, 0} Real Nat (@NPow.toPow.{0} Real (@Monoid.toNPow.{0} Real (@Semiring.toMonoid.{0} Real (@CommSemiring.toSemiring.{0} Real Real.instCommSemiring))))) a₁ a₂) ec73929_5836_1_123) :=
  @ec73929_5836_1_140 ec73929_5836_1_123 ec73929_5836_1_123

omit [Fact p.Prime] in
theorem ec73929_5836_1_233 :
    @Eq.{1} Real ec73929_5836_1_123 ec73929_5836_1_123 :=
  @Eq.symm.{1} Real ec73929_5836_1_123 ec73929_5836_1_123 ec73929_5836_1_133

omit [Fact p.Prime] in
theorem ec73929_5836_1_234 :
    ∀ (B : Real) (e : Nat), @Mathlib.Meta.NormNum.IsNat.{0} Real (@AddCommMonoidWithOne.toAddMonoidWithOne.{0} Real (@NonAssocSemiring.toAddCommMonoidWithOne.{0} Real (@Semiring.toNonAssocSemiring.{0} Real (@CommSemiring.toSemiring.{0} Real Real.instCommSemiring)))) (@HAdd.hAdd.{0, 0, 0} Real Real Real (@instHAdd.{0} Real (@Distrib.toAdd.{0} Real (@instDistribOfSemiring.{0} Real (@CommSemiring.toSemiring.{0} Real Real.instCommSemiring)))) ec73929_5836_1_107 ec73929_5836_1_109) (nat_lit 0) → @Mathlib.Meta.NormNum.IsNat.{0} Real (@AddCommMonoidWithOne.toAddMonoidWithOne.{0} Real (@NonAssocSemiring.toAddCommMonoidWithOne.{0} Real (@Semiring.toNonAssocSemiring.{0} Real (@CommSemiring.toSemiring.{0} Real Real.instCommSemiring)))) (@HAdd.hAdd.{0, 0, 0} Real Real Real (@instHAdd.{0} Real (@Distrib.toAdd.{0} Real (@instDistribOfSemiring.{0} Real (@CommSemiring.toSemiring.{0} Real Real.instCommSemiring)))) (@HMul.hMul.{0, 0, 0} Real Real Real (@instHMul.{0} Real (@Distrib.toMul.{0} Real (@instDistribOfSemiring.{0} Real (@CommSemiring.toSemiring.{0} Real Real.instCommSemiring)))) (@HPow.hPow.{0, 0, 0} Real Nat Real (@instHPow.{0, 0} Real Nat (@NPow.toPow.{0} Real (@Monoid.toNPow.{0} Real (@Semiring.toMonoid.{0} Real (@CommSemiring.toSemiring.{0} Real Real.instCommSemiring))))) (ec73929_5836_1_161 B) e) ec73929_5836_1_107) (@HMul.hMul.{0, 0, 0} Real Real Real (@instHMul.{0} Real (@Distrib.toMul.{0} Real (@instDistribOfSemiring.{0} Real (@CommSemiring.toSemiring.{0} Real Real.instCommSemiring)))) (@HPow.hPow.{0, 0, 0} Real Nat Real (@instHPow.{0, 0} Real Nat (@NPow.toPow.{0} Real (@Monoid.toNPow.{0} Real (@Semiring.toMonoid.{0} Real (@CommSemiring.toSemiring.{0} Real Real.instCommSemiring))))) (ec73929_5836_1_161 B) e) ec73929_5836_1_109)) (nat_lit 0) :=
  fun (B : Real) ↦ @ec73929_5836_1_40 ec73929_5836_1_107 ec73929_5836_1_109 (ec73929_5836_1_161 B)

omit [Fact p.Prime] in
@[reducible] noncomputable def ec73929_5836_1_235 :
    Real → Real → Real :=
  fun (B : Real) ↦ ec73929_5836_1_128 (ec73929_5836_1_154 B ec73929_5836_1_118)

omit [Fact p.Prime] in
theorem ec73929_5836_1_236 :
    ∀ {b c d : Real}, @Eq.{1} Real (@Inv.inv.{0} Real (@InvOneClass.toInv.{0} Real (@DivInvOneMonoid.toInvOneClass.{0} Real (@DivisionMonoid.toDivInvOneMonoid.{0} Real (@DivisionCommMonoid.toDivisionMonoid.{0} Real (@CommGroupWithZero.toDivisionCommMonoid.{0} Real (@Semifield.toCommGroupWithZero.{0} Real ec73929_5836_1_29)))))) b) c → @Eq.{1} Real (@HMul.hMul.{0, 0, 0} Real Real Real (@instHMul.{0} Real (@Distrib.toMul.{0} Real (@instDistribOfSemiring.{0} Real (@CommSemiring.toSemiring.{0} Real (@Semifield.toCommSemiring.{0} Real ec73929_5836_1_29))))) ec73929_5836_1_226 c) d → @Eq.{1} Real (@HDiv.hDiv.{0, 0, 0} Real Real Real (@instHDiv.{0} Real (@DivInvMonoid.toDiv.{0} Real (@GroupWithZero.toDivInvMonoid.{0} Real (@DivisionSemiring.toGroupWithZero.{0} Real (@Semifield.toDivisionSemiring.{0} Real ec73929_5836_1_29))))) ec73929_5836_1_226 b) d :=
  @Mathlib.Tactic.Ring.Common.div_pf.{0} Real ec73929_5836_1_29 ec73929_5836_1_226

omit [Fact p.Prime] in
@[reducible] noncomputable def ec73929_5836_1_238 :
    Real → Real → Real :=
  fun (K : Real) ↦ ec73929_5836_1_128 (ec73929_5836_1_151 K ec73929_5836_1_118)

omit [Fact p.Prime] in
@[reducible] noncomputable def ec73929_5836_1_239 :
    Real → Real → Real :=
  fun (B : Real) ↦ ec73929_5836_1_128 (ec73929_5836_1_154 B ec73929_5836_1_121)

omit [Fact p.Prime] in
theorem ec73929_5836_1_240 :
    ∀ (B : Real), @Eq.{1} Real (@HAdd.hAdd.{0, 0, 0} Real Real Real (@instHAdd.{0} Real (@Distrib.toAdd.{0} Real (@instDistribOfSemiring.{0} Real (@DivisionSemiring.toSemiring.{0} Real ec73929_5836_1_63)))) (@HDiv.hDiv.{0, 0, 0} Real Real Real (@instHDiv.{0} Real (@DivInvMonoid.toDiv.{0} Real (@GroupWithZero.toDivInvMonoid.{0} Real (@DivisionSemiring.toGroupWithZero.{0} Real ec73929_5836_1_63)))) (ec73929_5836_1_163 B) (@OfNat.ofNat.{0} Real (nat_lit 2) (@instOfNatAtLeastTwo.{0} Real (nat_lit 2) (@AddMonoidWithOne.toNatCast.{0} Real (@AddCommMonoidWithOne.toAddMonoidWithOne.{0} Real (@NonAssocSemiring.toAddCommMonoidWithOne.{0} Real (@Semiring.toNonAssocSemiring.{0} Real (@DivisionSemiring.toSemiring.{0} Real ec73929_5836_1_63))))) (@Nat.instAtLeastTwoHAddOfNat (@OfNat.ofNat.{0} Nat (nat_lit 1) (instOfNatNat (nat_lit 1))) (@Nat.instNeZeroSucc (@OfNat.ofNat.{0} Nat (nat_lit 0) (instOfNatNat (nat_lit 0)))))))) (@HDiv.hDiv.{0, 0, 0} Real Real Real (@instHDiv.{0} Real (@DivInvMonoid.toDiv.{0} Real (@GroupWithZero.toDivInvMonoid.{0} Real (@DivisionSemiring.toGroupWithZero.{0} Real ec73929_5836_1_63)))) (ec73929_5836_1_163 B) (@OfNat.ofNat.{0} Real (nat_lit 2) (@instOfNatAtLeastTwo.{0} Real (nat_lit 2) (@AddMonoidWithOne.toNatCast.{0} Real (@AddCommMonoidWithOne.toAddMonoidWithOne.{0} Real (@NonAssocSemiring.toAddCommMonoidWithOne.{0} Real (@Semiring.toNonAssocSemiring.{0} Real (@DivisionSemiring.toSemiring.{0} Real ec73929_5836_1_63))))) (@Nat.instAtLeastTwoHAddOfNat (@OfNat.ofNat.{0} Nat (nat_lit 1) (instOfNatNat (nat_lit 1))) (@Nat.instNeZeroSucc (@OfNat.ofNat.{0} Nat (nat_lit 0) (instOfNatNat (nat_lit 0))))))))) (ec73929_5836_1_163 B) :=
  fun (B : Real) ↦ ec73929_5836_1_192 (ec73929_5836_1_163 B)

omit [Fact p.Prime] in
@[reducible] noncomputable def ec73929_5836_1_246 :
    Real → Real :=
  fun (B : Real) ↦ ec73929_5836_1_104 (ec73929_5836_1_163 B) ec73929_5836_1_165

omit [Fact p.Prime] in
theorem ec73929_5836_1_250 :
    ∀ {b b' c : Real}, @Eq.{1} Real ec73929_5836_1_79 ec73929_5836_1_226 → @Eq.{1} Real b b' → @Eq.{1} Real (@HDiv.hDiv.{0, 0, 0} Real Real Real (@instHDiv.{0} Real (@DivInvMonoid.toDiv.{0} Real (@GroupWithZero.toDivInvMonoid.{0} Real (@DivisionSemiring.toGroupWithZero.{0} Real (@Semifield.toDivisionSemiring.{0} Real ec73929_5836_1_29))))) ec73929_5836_1_226 b') c → @Eq.{1} Real (@HDiv.hDiv.{0, 0, 0} Real Real Real (@instHDiv.{0} Real (@DivInvMonoid.toDiv.{0} Real (@GroupWithZero.toDivInvMonoid.{0} Real (@DivisionSemiring.toGroupWithZero.{0} Real (@Semifield.toDivisionSemiring.{0} Real ec73929_5836_1_29))))) ec73929_5836_1_79 b) c :=
  @Mathlib.Tactic.Ring.Common.div_congr.{0} Real ec73929_5836_1_29 ec73929_5836_1_79 ec73929_5836_1_226

omit [Fact p.Prime] in
@[reducible] noncomputable def ec73929_5836_1_255 :
    Real → Real :=
  fun (B : Real) ↦ ec73929_5836_1_239 B ec73929_5836_1_107

omit [Fact p.Prime] in
@[reducible] noncomputable def ec73929_5836_1_256 :
    Real → Real :=
  fun (B : Real) ↦ ec73929_5836_1_235 B ec73929_5836_1_107

omit [Fact p.Prime] in
@[reducible] noncomputable def ec73929_5836_1_258 :
    Real → Real :=
  fun (B : Real) ↦ ec73929_5836_1_239 B ec73929_5836_1_123

omit [Fact p.Prime] in
@[reducible] noncomputable def ec73929_5836_1_259 :
    Real → Real :=
  fun (K : Real) ↦ ec73929_5836_1_238 K ec73929_5836_1_123

omit [Fact p.Prime] in
@[reducible] noncomputable def ec73929_5836_1_260 :
    Real → Real → Real :=
  fun (B K : Real) ↦ ec73929_5836_1_104 (ec73929_5836_1_195 B K) ec73929_5836_1_165

omit [Fact p.Prime] in
@[reducible] noncomputable def ec73929_5836_1_261 :
    Real → Real :=
  fun (B : Real) ↦ ec73929_5836_1_235 B ec73929_5836_1_123

omit [Fact p.Prime] in
theorem ec73929_5836_1_264 :
    ∀ (K : Real) {b₁ b₂ c₁ c₂ d : Real}, @Eq.{1} Real (@HMul.hMul.{0, 0, 0} Real Real Real (@instHMul.{0} Real (@Distrib.toMul.{0} Real (@instDistribOfSemiring.{0} Real (@CommSemiring.toSemiring.{0} Real Real.instCommSemiring)))) (ec73929_5836_1_259 K) b₁) c₁ → @Eq.{1} Real (@HMul.hMul.{0, 0, 0} Real Real Real (@instHMul.{0} Real (@Distrib.toMul.{0} Real (@instDistribOfSemiring.{0} Real (@CommSemiring.toSemiring.{0} Real Real.instCommSemiring)))) (ec73929_5836_1_259 K) b₂) c₂ → @Eq.{1} Real (@HAdd.hAdd.{0, 0, 0} Real Real Real (@instHAdd.{0} Real (@Distrib.toAdd.{0} Real (@instDistribOfSemiring.{0} Real (@CommSemiring.toSemiring.{0} Real Real.instCommSemiring)))) (@HAdd.hAdd.{0, 0, 0} Real Real Real (@instHAdd.{0} Real (@Distrib.toAdd.{0} Real (@instDistribOfSemiring.{0} Real (@CommSemiring.toSemiring.{0} Real Real.instCommSemiring)))) c₁ (@OfNat.ofNat.{0} Real (nat_lit 0) (@Zero.toOfNat0.{0} Real (@MulZeroClass.toZero.{0} Real (@instMulZeroClassOfSemiring.{0} Real (@CommSemiring.toSemiring.{0} Real Real.instCommSemiring)))))) c₂) d → @Eq.{1} Real (@HMul.hMul.{0, 0, 0} Real Real Real (@instHMul.{0} Real (@Distrib.toMul.{0} Real (@instDistribOfSemiring.{0} Real (@CommSemiring.toSemiring.{0} Real Real.instCommSemiring)))) (ec73929_5836_1_259 K) (@HAdd.hAdd.{0, 0, 0} Real Real Real (@instHAdd.{0} Real (@Distrib.toAdd.{0} Real (@instDistribOfSemiring.{0} Real (@CommSemiring.toSemiring.{0} Real Real.instCommSemiring)))) b₁ b₂)) d :=
  fun (K : Real) ↦ @ec73929_5836_1_30 (ec73929_5836_1_259 K)

omit [Fact p.Prime] in
theorem ec73929_5836_1_266 :
    ∀ (B : Real) (b₂ : Nat), @Eq.{1} Real (@HMul.hMul.{0, 0, 0} Real Real Real (@instHMul.{0} Real (@Distrib.toMul.{0} Real (@instDistribOfSemiring.{0} Real (@CommSemiring.toSemiring.{0} Real Real.instCommSemiring)))) ec73929_5836_1_123 ec73929_5836_1_123) ec73929_5836_1_123 → @Eq.{1} Real (@HMul.hMul.{0, 0, 0} Real Real Real (@instHMul.{0} Real (@Distrib.toMul.{0} Real (@instDistribOfSemiring.{0} Real (@CommSemiring.toSemiring.{0} Real Real.instCommSemiring)))) ec73929_5836_1_123 (@HMul.hMul.{0, 0, 0} Real Real Real (@instHMul.{0} Real (@Distrib.toMul.{0} Real (@instDistribOfSemiring.{0} Real (@CommSemiring.toSemiring.{0} Real Real.instCommSemiring)))) (@HPow.hPow.{0, 0, 0} Real Nat Real (@instHPow.{0, 0} Real Nat (@NPow.toPow.{0} Real (@Monoid.toNPow.{0} Real (@Semiring.toMonoid.{0} Real (@CommSemiring.toSemiring.{0} Real Real.instCommSemiring))))) (ec73929_5836_1_161 B) b₂) ec73929_5836_1_123)) (@HMul.hMul.{0, 0, 0} Real Real Real (@instHMul.{0} Real (@Distrib.toMul.{0} Real (@instDistribOfSemiring.{0} Real (@CommSemiring.toSemiring.{0} Real Real.instCommSemiring)))) (@HPow.hPow.{0, 0, 0} Real Nat Real (@instHPow.{0, 0} Real Nat (@NPow.toPow.{0} Real (@Monoid.toNPow.{0} Real (@Semiring.toMonoid.{0} Real (@CommSemiring.toSemiring.{0} Real Real.instCommSemiring))))) (ec73929_5836_1_161 B) b₂) ec73929_5836_1_123) :=
  fun (B : Real) ↦ ec73929_5836_1_230 (ec73929_5836_1_161 B)

omit [Fact p.Prime] in
theorem ec73929_5836_1_267 :
    ∀ (B : Real) (b₂ : Nat), @Eq.{1} Real (@HMul.hMul.{0, 0, 0} Real Real Real (@instHMul.{0} Real (@Distrib.toMul.{0} Real (@instDistribOfSemiring.{0} Real (@CommSemiring.toSemiring.{0} Real Real.instCommSemiring)))) ec73929_5836_1_116 ec73929_5836_1_123) ec73929_5836_1_123 → @Eq.{1} Real (@HMul.hMul.{0, 0, 0} Real Real Real (@instHMul.{0} Real (@Distrib.toMul.{0} Real (@instDistribOfSemiring.{0} Real (@CommSemiring.toSemiring.{0} Real Real.instCommSemiring)))) ec73929_5836_1_116 (@HMul.hMul.{0, 0, 0} Real Real Real (@instHMul.{0} Real (@Distrib.toMul.{0} Real (@instDistribOfSemiring.{0} Real (@CommSemiring.toSemiring.{0} Real Real.instCommSemiring)))) (@HPow.hPow.{0, 0, 0} Real Nat Real (@instHPow.{0, 0} Real Nat (@NPow.toPow.{0} Real (@Monoid.toNPow.{0} Real (@Semiring.toMonoid.{0} Real (@CommSemiring.toSemiring.{0} Real Real.instCommSemiring))))) (ec73929_5836_1_161 B) b₂) ec73929_5836_1_123)) (@HMul.hMul.{0, 0, 0} Real Real Real (@instHMul.{0} Real (@Distrib.toMul.{0} Real (@instDistribOfSemiring.{0} Real (@CommSemiring.toSemiring.{0} Real Real.instCommSemiring)))) (@HPow.hPow.{0, 0, 0} Real Nat Real (@instHPow.{0, 0} Real Nat (@NPow.toPow.{0} Real (@Monoid.toNPow.{0} Real (@Semiring.toMonoid.{0} Real (@CommSemiring.toSemiring.{0} Real Real.instCommSemiring))))) (ec73929_5836_1_161 B) b₂) ec73929_5836_1_123) :=
  fun (B : Real) ↦ @ec73929_5836_1_5 ec73929_5836_1_116 ec73929_5836_1_123 ec73929_5836_1_123 (ec73929_5836_1_161 B)

omit [Fact p.Prime] in
theorem ec73929_5836_1_268 :
    ∀ (K : Real), @Eq.{1} Real (@HMul.hMul.{0, 0, 0} Real Real Real (@instHMul.{0} Real (@Distrib.toMul.{0} Real (@instDistribOfSemiring.{0} Real (@CommSemiring.toSemiring.{0} Real Real.instCommSemiring)))) (ec73929_5836_1_259 K) (@OfNat.ofNat.{0} Real (nat_lit 0) (@Zero.toOfNat0.{0} Real (@MulZeroClass.toZero.{0} Real (@instMulZeroClassOfSemiring.{0} Real (@CommSemiring.toSemiring.{0} Real Real.instCommSemiring)))))) (@OfNat.ofNat.{0} Real (nat_lit 0) (@Zero.toOfNat0.{0} Real (@MulZeroClass.toZero.{0} Real (@instMulZeroClassOfSemiring.{0} Real (@CommSemiring.toSemiring.{0} Real Real.instCommSemiring))))) :=
  fun (K : Real) ↦ ec73929_5836_1_11 (ec73929_5836_1_259 K)

omit [Fact p.Prime] in
@[reducible] noncomputable def ec73929_5836_1_272 :
    Real → Real → Real :=
  fun (B : Real) ↦ ec73929_5836_1_128 (ec73929_5836_1_222 B ec73929_5836_1_121)

omit [Fact p.Prime] in
@[reducible] noncomputable def ec73929_5836_1_273 :
    Real → Real → Real :=
  fun (B : Real) ↦ ec73929_5836_1_128 (ec73929_5836_1_222 B ec73929_5836_1_118)

omit [Fact p.Prime] in
@[reducible] noncomputable def ec73929_5836_1_278 :
    Real → Real → Real :=
  fun (B : Real) ↦ ec73929_5836_1_132 (ec73929_5836_1_261 B)

omit [Fact p.Prime] in
@[reducible] noncomputable def ec73929_5836_1_280 :
    Real → Real → Real :=
  fun (B : Real) ↦ ec73929_5836_1_132 (ec73929_5836_1_258 B)

omit [Fact p.Prime] in
@[reducible] noncomputable def ec73929_5836_1_283 :
    Real → Real :=
  fun (B : Real) ↦ ec73929_5836_1_157 (ec73929_5836_1_163 B) ec73929_5836_1_212

omit [Fact p.Prime] in
theorem ec73929_5836_1_284 :
    ∀ (K : Real) {b c₁ c₂ d : Real}, @Eq.{1} Real (@HMul.hMul.{0, 0, 0} Real Real Real (@instHMul.{0} Real (@Distrib.toMul.{0} Real (@instDistribOfSemiring.{0} Real (@CommSemiring.toSemiring.{0} Real Real.instCommSemiring)))) (ec73929_5836_1_259 K) b) c₁ → @Eq.{1} Real (@HMul.hMul.{0, 0, 0} Real Real Real (@instHMul.{0} Real (@Distrib.toMul.{0} Real (@instDistribOfSemiring.{0} Real (@CommSemiring.toSemiring.{0} Real Real.instCommSemiring)))) ec73929_5836_1_126 b) c₂ → @Eq.{1} Real (@HAdd.hAdd.{0, 0, 0} Real Real Real (@instHAdd.{0} Real (@Distrib.toAdd.{0} Real (@instDistribOfSemiring.{0} Real (@CommSemiring.toSemiring.{0} Real Real.instCommSemiring)))) c₁ c₂) d → @Eq.{1} Real (@HMul.hMul.{0, 0, 0} Real Real Real (@instHMul.{0} Real (@Distrib.toMul.{0} Real (@instDistribOfSemiring.{0} Real (@CommSemiring.toSemiring.{0} Real Real.instCommSemiring)))) (@HAdd.hAdd.{0, 0, 0} Real Real Real (@instHAdd.{0} Real (@Distrib.toAdd.{0} Real (@instDistribOfSemiring.{0} Real (@CommSemiring.toSemiring.{0} Real Real.instCommSemiring)))) (ec73929_5836_1_259 K) ec73929_5836_1_126) b) d :=
  fun (K : Real) ↦ @ec73929_5836_1_33 (ec73929_5836_1_259 K) ec73929_5836_1_126

omit [Fact p.Prime] in
@[reducible] noncomputable def ec73929_5836_1_285 :
    Real → Real :=
  fun (B : Real) ↦ ec73929_5836_1_273 B ec73929_5836_1_107

omit [Fact p.Prime] in
@[reducible] noncomputable def ec73929_5836_1_288 :
    Real → Real :=
  fun (B : Real) ↦ ec73929_5836_1_272 B ec73929_5836_1_107

omit [Fact p.Prime] in
@[reducible] noncomputable def ec73929_5836_1_290 :
    Real → Real :=
  fun (B : Real) ↦ ec73929_5836_1_273 B ec73929_5836_1_109

omit [Fact p.Prime] in
@[reducible] noncomputable def ec73929_5836_1_291 :
    Real → Real :=
  fun (B : Real) ↦ ec73929_5836_1_272 B ec73929_5836_1_109

omit [Fact p.Prime] in
@[reducible] noncomputable def ec73929_5836_1_292 :
    Real → Real :=
  fun (B : Real) ↦ ec73929_5836_1_273 B ec73929_5836_1_123

omit [Fact p.Prime] in
@[reducible] noncomputable def ec73929_5836_1_293 :
    Real → Real :=
  fun (B : Real) ↦ ec73929_5836_1_272 B ec73929_5836_1_123

omit [Fact p.Prime] in
theorem ec73929_5836_1_302 :
    @LT.lt.{0} Real (@Preorder.toLT.{0} Real (@PartialOrder.toPreorder.{0} Real Real.partialOrder)) (@OfNat.ofNat.{0} Real (nat_lit 0) (@Zero.toOfNat0.{0} Real (@MulZeroClass.toZero.{0} Real (@instMulZeroClassOfSemiring.{0} Real Real.semiring)))) ec73929_5836_1_165 :=
  @Mathlib.Meta.Positivity.pos_of_isNat.{0} Real ec73929_5836_1_165 (nat_lit 2) Real.semiring Real.partialOrder Real.instIsOrderedRing Real.instNontrivial (@ec73929_5836_1_80 ec73929_5836_1_165 (nat_lit 2) (@Eq.refl.{1} Real (ec73929_5836_1_3 (ec73929_5836_1_15 (@AddMonoidWithOne.toNatCast.{0} Real ec73929_5836_1_70) (Mathlib.Meta.NormNum.instAtLeastTwo (nat_lit 0)))))) (@Eq.refl.{1} Bool (Nat.ble ec73929_5836_1_71 (nat_lit 2)))

omit [Fact p.Prime] in
@[reducible] noncomputable def ec73929_5836_1_303 :
    Real → Real :=
  fun (K : Real) ↦ ec73929_5836_1_132 (ec73929_5836_1_259 K) ec73929_5836_1_126

omit [Fact p.Prime] in
@[reducible] noncomputable def ec73929_5836_1_304 :
    Real → Real :=
  fun (B : Real) ↦ ec73929_5836_1_278 B ec73929_5836_1_126

omit [Fact p.Prime] in
@[reducible] noncomputable def ec73929_5836_1_305 :
    Real → Real :=
  fun (B : Real) ↦ ec73929_5836_1_280 B ec73929_5836_1_126

omit [Fact p.Prime] in
theorem ec73929_5836_1_306 :
    ∀ (B : Real) {b₂ c : Real} (b₁ : Real), @Eq.{1} Real (@HAdd.hAdd.{0, 0, 0} Real Real Real (@instHAdd.{0} Real (@Distrib.toAdd.{0} Real (@instDistribOfSemiring.{0} Real (@CommSemiring.toSemiring.{0} Real Real.instCommSemiring)))) (ec73929_5836_1_305 B) b₂) c → @Eq.{1} Real (@HAdd.hAdd.{0, 0, 0} Real Real Real (@instHAdd.{0} Real (@Distrib.toAdd.{0} Real (@instDistribOfSemiring.{0} Real (@CommSemiring.toSemiring.{0} Real Real.instCommSemiring)))) (ec73929_5836_1_305 B) (@HAdd.hAdd.{0, 0, 0} Real Real Real (@instHAdd.{0} Real (@Distrib.toAdd.{0} Real (@instDistribOfSemiring.{0} Real (@CommSemiring.toSemiring.{0} Real Real.instCommSemiring)))) b₁ b₂)) (@HAdd.hAdd.{0, 0, 0} Real Real Real (@instHAdd.{0} Real (@Distrib.toAdd.{0} Real (@instDistribOfSemiring.{0} Real (@CommSemiring.toSemiring.{0} Real Real.instCommSemiring)))) b₁ c) :=
  fun (B : Real) ↦ @ec73929_5836_1_31 (ec73929_5836_1_305 B)

omit [Fact p.Prime] in
@[reducible] noncomputable def ec73929_5836_1_307 :
    Real → Real → Real :=
  fun (B : Real) ↦ ec73929_5836_1_132 (ec73929_5836_1_288 B)

omit [Fact p.Prime] in
theorem ec73929_5836_1_308 :
    ∀ (B : Real), @Eq.{1} Real (@HAdd.hAdd.{0, 0, 0} Real Real Real (@instHAdd.{0} Real (@Distrib.toAdd.{0} Real (@instDistribOfSemiring.{0} Real (@CommSemiring.toSemiring.{0} Real Real.instCommSemiring)))) (ec73929_5836_1_305 B) (@OfNat.ofNat.{0} Real (nat_lit 0) (@Zero.toOfNat0.{0} Real (@MulZeroClass.toZero.{0} Real (@instMulZeroClassOfSemiring.{0} Real (@CommSemiring.toSemiring.{0} Real Real.instCommSemiring)))))) (ec73929_5836_1_305 B) :=
  fun (B : Real) ↦ ec73929_5836_1_28 (ec73929_5836_1_305 B)

omit [Fact p.Prime] in
@[reducible] noncomputable def ec73929_5836_1_310 :
    Real → Real → Real :=
  fun (B : Real) ↦ ec73929_5836_1_132 (ec73929_5836_1_285 B)

omit [Fact p.Prime] in
theorem ec73929_5836_1_311 :
    ∀ (K : Real) {b b' c : Real}, @Eq.{1} Real K (ec73929_5836_1_303 K) → @Eq.{1} Real b b' → @Eq.{1} Real (@HMul.hMul.{0, 0, 0} Real Real Real (@instHMul.{0} Real (@Distrib.toMul.{0} Real (@instDistribOfSemiring.{0} Real (@CommSemiring.toSemiring.{0} Real Real.instCommSemiring)))) (ec73929_5836_1_303 K) b') c → @Eq.{1} Real (@HMul.hMul.{0, 0, 0} Real Real Real (@instHMul.{0} Real (@Distrib.toMul.{0} Real (@instDistribOfSemiring.{0} Real (@CommSemiring.toSemiring.{0} Real Real.instCommSemiring)))) K b) c :=
  fun (K : Real) ↦ @ec73929_5836_1_12 K (ec73929_5836_1_303 K)

omit [Fact p.Prime] in
@[reducible] noncomputable def ec73929_5836_1_320 :
    Real → Real :=
  fun (B : Real) ↦ ec73929_5836_1_310 B ec73929_5836_1_126

omit [Fact p.Prime] in
@[reducible] noncomputable def ec73929_5836_1_322 :
    Real → Real :=
  fun (B : Real) ↦ ec73929_5836_1_132 (ec73929_5836_1_292 B) ec73929_5836_1_126

omit [Fact p.Prime] in
@[reducible] noncomputable def ec73929_5836_1_323 :
    Real → Real :=
  fun (B : Real) ↦ ec73929_5836_1_132 (ec73929_5836_1_293 B) ec73929_5836_1_126

omit [Fact p.Prime] in
theorem ec73929_5836_1_326 :
    ∀ (B : Real), @Eq.{1} Real (@HAdd.hAdd.{0, 0, 0} Real Real Real (@instHAdd.{0} Real (@Distrib.toAdd.{0} Real (@instDistribOfSemiring.{0} Real (@CommSemiring.toSemiring.{0} Real Real.instCommSemiring)))) (ec73929_5836_1_322 B) (@OfNat.ofNat.{0} Real (nat_lit 0) (@Zero.toOfNat0.{0} Real (@MulZeroClass.toZero.{0} Real (@instMulZeroClassOfSemiring.{0} Real (@CommSemiring.toSemiring.{0} Real Real.instCommSemiring)))))) (ec73929_5836_1_322 B) :=
  fun (B : Real) ↦ ec73929_5836_1_28 (ec73929_5836_1_322 B)

omit [Fact p.Prime] in
theorem ec73929_5836_1_327 :
    ∀ (B : Real), @Eq.{1} Real (@HAdd.hAdd.{0, 0, 0} Real Real Real (@instHAdd.{0} Real (@Distrib.toAdd.{0} Real (@instDistribOfSemiring.{0} Real (@CommSemiring.toSemiring.{0} Real Real.instCommSemiring)))) (ec73929_5836_1_323 B) (@OfNat.ofNat.{0} Real (nat_lit 0) (@Zero.toOfNat0.{0} Real (@MulZeroClass.toZero.{0} Real (@instMulZeroClassOfSemiring.{0} Real (@CommSemiring.toSemiring.{0} Real Real.instCommSemiring)))))) (ec73929_5836_1_323 B) :=
  fun (B : Real) ↦ ec73929_5836_1_28 (ec73929_5836_1_323 B)

omit [Fact p.Prime] in
@[reducible] noncomputable def ec73929_5836_1_328 :
    Real → Real :=
  fun (B : Real) ↦ ec73929_5836_1_86 (ec73929_5836_1_246 B) (ec73929_5836_1_246 B)

omit [Fact p.Prime] in
@[reducible] noncomputable def ec73929_5836_1_333 :
    Real → Real → Real :=
  fun (B K : Real) ↦ ec73929_5836_1_238 K (ec73929_5836_1_288 B)

omit [Fact p.Prime] in
@[reducible] noncomputable def ec73929_5836_1_335 :
    Real → Real → Real :=
  fun (B K : Real) ↦ ec73929_5836_1_238 K (ec73929_5836_1_285 B)

omit [Fact p.Prime] in
@[reducible] noncomputable def ec73929_5836_1_336 :
    Real → Real → Real :=
  fun (B K : Real) ↦ ec73929_5836_1_238 K (ec73929_5836_1_290 B)

omit [Fact p.Prime] in
@[reducible] noncomputable def ec73929_5836_1_337 :
    Real → Real → Real :=
  fun (B K : Real) ↦ ec73929_5836_1_238 K (ec73929_5836_1_291 B)

omit [Fact p.Prime] in
@[reducible] noncomputable def ec73929_5836_1_342 :
    Real → Real → Real → Real :=
  fun (B K : Real) ↦ ec73929_5836_1_132 (ec73929_5836_1_333 B K)

omit [Fact p.Prime] in
@[reducible] noncomputable def ec73929_5836_1_343 :
    Real → Real → Real → Real :=
  fun (B K : Real) ↦ ec73929_5836_1_132 (ec73929_5836_1_335 B K)

omit [Fact p.Prime] in
theorem ec73929_5836_1_347 :
    ∀ (B K : Real) {b₂ c₁ c₂ d : Real}, @Eq.{1} Real (@HMul.hMul.{0, 0, 0} Real Real Real (@instHMul.{0} Real (@Distrib.toMul.{0} Real (@instDistribOfSemiring.{0} Real (@CommSemiring.toSemiring.{0} Real Real.instCommSemiring)))) (ec73929_5836_1_259 K) (ec73929_5836_1_285 B)) c₁ → @Eq.{1} Real (@HMul.hMul.{0, 0, 0} Real Real Real (@instHMul.{0} Real (@Distrib.toMul.{0} Real (@instDistribOfSemiring.{0} Real (@CommSemiring.toSemiring.{0} Real Real.instCommSemiring)))) (ec73929_5836_1_259 K) b₂) c₂ → @Eq.{1} Real (@HAdd.hAdd.{0, 0, 0} Real Real Real (@instHAdd.{0} Real (@Distrib.toAdd.{0} Real (@instDistribOfSemiring.{0} Real (@CommSemiring.toSemiring.{0} Real Real.instCommSemiring)))) (@HAdd.hAdd.{0, 0, 0} Real Real Real (@instHAdd.{0} Real (@Distrib.toAdd.{0} Real (@instDistribOfSemiring.{0} Real (@CommSemiring.toSemiring.{0} Real Real.instCommSemiring)))) c₁ (@OfNat.ofNat.{0} Real (nat_lit 0) (@Zero.toOfNat0.{0} Real (@MulZeroClass.toZero.{0} Real (@instMulZeroClassOfSemiring.{0} Real (@CommSemiring.toSemiring.{0} Real Real.instCommSemiring)))))) c₂) d → @Eq.{1} Real (@HMul.hMul.{0, 0, 0} Real Real Real (@instHMul.{0} Real (@Distrib.toMul.{0} Real (@instDistribOfSemiring.{0} Real (@CommSemiring.toSemiring.{0} Real Real.instCommSemiring)))) (ec73929_5836_1_259 K) (@HAdd.hAdd.{0, 0, 0} Real Real Real (@instHAdd.{0} Real (@Distrib.toAdd.{0} Real (@instDistribOfSemiring.{0} Real (@CommSemiring.toSemiring.{0} Real Real.instCommSemiring)))) (ec73929_5836_1_285 B) b₂)) d :=
  fun (B K : Real) ↦ @ec73929_5836_1_264 K (ec73929_5836_1_285 B)

omit [Fact p.Prime] in
@[reducible] noncomputable def ec73929_5836_1_351 :
    Real → Real → Real :=
  fun (B K : Real) ↦ ec73929_5836_1_343 B K ec73929_5836_1_126

omit [Fact p.Prime] in
@[reducible] noncomputable def ec73929_5836_1_352 :
    Real → Real → Real :=
  fun (B K : Real) ↦ ec73929_5836_1_342 B K ec73929_5836_1_126

omit [Fact p.Prime] in
theorem ec73929_5836_1_354 :
    @Eq.{1} Real (ec73929_5836_1_193 ec73929_5836_1_123) (@Nat.rawCast.{0} Real ec73929_5836_1_99 (nat_lit 1)) :=
  @Mathlib.Meta.NormNum.IsNat.to_raw_eq.{0} Real (ec73929_5836_1_193 ec73929_5836_1_123) (nat_lit 1) ec73929_5836_1_99 (@ec73929_5836_1_159 ec73929_5836_1_123 ec73929_5836_1_123 (nat_lit 1) (nat_lit 1) (nat_lit 1) ec73929_5836_1_152 ec73929_5836_1_120 ec73929_5836_1_120 ec73929_5836_1_49)

omit [Fact p.Prime] in
theorem ec73929_5836_1_355 :
    @Eq.{1} Real (ec73929_5836_1_128 ec73929_5836_1_116 ec73929_5836_1_123) (@Nat.rawCast.{0} Real ec73929_5836_1_99 (nat_lit 1)) :=
  @Mathlib.Meta.NormNum.IsNat.to_raw_eq.{0} Real (ec73929_5836_1_128 ec73929_5836_1_116 ec73929_5836_1_123) (nat_lit 1) ec73929_5836_1_99 (@ec73929_5836_1_159 ec73929_5836_1_116 ec73929_5836_1_123 (nat_lit 1) (nat_lit 1) (nat_lit 1) ec73929_5836_1_152 (@Mathlib.Meta.NormNum.IsNat.of_raw.{0} Real ec73929_5836_1_100 (nat_lit 1)) ec73929_5836_1_120 ec73929_5836_1_49)

omit [Fact p.Prime] in
theorem ec73929_5836_1_360 :
    @Eq.{1} Real ec73929_5836_1_205 (@Nat.rawCast.{0} Real ec73929_5836_1_100 (nat_lit 1)) :=
  @Mathlib.Meta.NormNum.IsNat.to_raw_eq.{0} Real ec73929_5836_1_205 (nat_lit 1) ec73929_5836_1_100 (@Mathlib.Meta.NormNum.IsNNRat.to_isNat.{0} Real ec73929_5836_1_87 ec73929_5836_1_205 (nat_lit 1) (@Mathlib.Meta.NormNum.isNNRat_inv_pos.{0} Real ec73929_5836_1_63 (@FloorSemiring.instCharZero.{0} Real Real.semiring Real.partialOrder ec73929_5836_1_64) ec73929_5836_1_123 (nat_lit 0) (nat_lit 1) (@Mathlib.Meta.NormNum.IsNat.to_isNNRat.{0} Real ec73929_5836_1_87 ec73929_5836_1_123 (nat_lit 1) ec73929_5836_1_120)))

omit [Fact p.Prime] in
theorem ec73929_5836_1_362 :
    @Eq.{1} Real (ec73929_5836_1_171 ec73929_5836_1_123) (@Int.rawCast.{0} Real ec73929_5836_1_78 (Int.negOfNat (nat_lit 1))) :=
  @Mathlib.Meta.NormNum.IsInt.to_raw_eq.{0} Real (ec73929_5836_1_171 ec73929_5836_1_123) (Int.negOfNat (nat_lit 1)) ec73929_5836_1_78 (@ec73929_5836_1_204 ec73929_5836_1_123 (Int.ofNat (nat_lit 1)) (Int.negOfNat (nat_lit 1)) ec73929_5836_1_181 ec73929_5836_1_214 ec73929_5836_1_57)

omit [Fact p.Prime] in
theorem ec73929_5836_1_365 :
    @Mathlib.Meta.NormNum.IsNat.{0} Real (@AddGroupWithOne.toAddMonoidWithOne.{0} Real (@Ring.toAddGroupWithOne.{0} Real ec73929_5836_1_78)) (ec73929_5836_1_132 ec73929_5836_1_107 ec73929_5836_1_109) (nat_lit 0) :=
  @ec73929_5836_1_92 (ec73929_5836_1_132 ec73929_5836_1_107 ec73929_5836_1_109) (nat_lit 0) (@ec73929_5836_1_176 ec73929_5836_1_107 ec73929_5836_1_109 (Int.negOfNat (nat_lit 1)) (Int.ofNat (nat_lit 1)) (Int.ofNat (nat_lit 0)) ec73929_5836_1_155 ec73929_5836_1_106 (@ec73929_5836_1_97 ec73929_5836_1_109 (nat_lit 1) (@Mathlib.Meta.NormNum.IsNat.of_raw.{0} Real ec73929_5836_1_95 (nat_lit 1))) ec73929_5836_1_58)

omit [Fact p.Prime] in
@[reducible] noncomputable def ec73929_5836_1_366 :
    Real → Real :=
  fun (B : Real) ↦ ec73929_5836_1_153 (ec73929_5836_1_283 B) (ec73929_5836_1_283 B)

omit [Fact p.Prime] in
theorem ec73929_5836_1_367 :
    @Mathlib.Meta.NormNum.IsNat.{0} Real (@AddGroupWithOne.toAddMonoidWithOne.{0} Real (@Ring.toAddGroupWithOne.{0} Real ec73929_5836_1_78)) (ec73929_5836_1_190 ec73929_5836_1_107) (nat_lit 0) :=
  @ec73929_5836_1_92 (ec73929_5836_1_190 ec73929_5836_1_107) (nat_lit 0) (@ec73929_5836_1_176 ec73929_5836_1_123 ec73929_5836_1_107 (Int.ofNat (nat_lit 1)) (Int.negOfNat (nat_lit 1)) (Int.ofNat (nat_lit 0)) ec73929_5836_1_155 ec73929_5836_1_214 ec73929_5836_1_106 ec73929_5836_1_58)

omit [Fact p.Prime] in
theorem ec73929_5836_1_368 :
    @Eq.{1} Real ec73929_5836_1_209 (@Nat.rawCast.{0} Real ec73929_5836_1_95 (nat_lit 1)) :=
  @Mathlib.Meta.NormNum.IsNat.to_raw_eq.{0} Real ec73929_5836_1_209 (nat_lit 1) ec73929_5836_1_95 (@ec73929_5836_1_92 ec73929_5836_1_209 (nat_lit 1) (@ec73929_5836_1_204 ec73929_5836_1_107 (Int.negOfNat (nat_lit 1)) (Int.ofNat (nat_lit 1)) ec73929_5836_1_181 ec73929_5836_1_106 (@Eq.refl.{1} Int (Int.ofNat (nat_lit 1)))))

omit [Fact p.Prime] in
theorem ec73929_5836_1_377 :
    ∀ (B : Real), @Eq.{1} Real (@HMul.hMul.{0, 0, 0} Real Real Real (@instHMul.{0} Real (@Distrib.toMul.{0} Real (@instDistribOfSemiring.{0} Real (@CommSemiring.toSemiring.{0} Real Real.instCommSemiring)))) (@HMul.hMul.{0, 0, 0} Real Real Real (@instHMul.{0} Real (@Distrib.toMul.{0} Real (@instDistribOfSemiring.{0} Real (@CommSemiring.toSemiring.{0} Real Real.instCommSemiring)))) (@HPow.hPow.{0, 0, 0} Real Nat Real (@instHPow.{0, 0} Real Nat (@NPow.toPow.{0} Real (@Monoid.toNPow.{0} Real (@Semiring.toMonoid.{0} Real (@CommSemiring.toSemiring.{0} Real Real.instCommSemiring))))) B ec73929_5836_1_121) ec73929_5836_1_123) ec73929_5836_1_123) (@HMul.hMul.{0, 0, 0} Real Real Real (@instHMul.{0} Real (@Distrib.toMul.{0} Real (@instDistribOfSemiring.{0} Real (@CommSemiring.toSemiring.{0} Real Real.instCommSemiring)))) (@HPow.hPow.{0, 0, 0} Real Nat Real (@instHPow.{0, 0} Real Nat (@NPow.toPow.{0} Real (@Monoid.toNPow.{0} Real (@Semiring.toMonoid.{0} Real (@CommSemiring.toSemiring.{0} Real Real.instCommSemiring))))) B ec73929_5836_1_121) ec73929_5836_1_123) :=
  fun (B : Real) ↦ ec73929_5836_1_232 B ec73929_5836_1_121 ec73929_5836_1_354

omit [Fact p.Prime] in
theorem ec73929_5836_1_382 :
    ∀ (B : Real), @LE.le.{0} Real (@Preorder.toLE.{0} Real Real.instPreorder) (ec73929_5836_1_366 B) (ec73929_5836_1_163 B) :=
  fun (B : Real) ↦ @ec73929_5836_1_45 (ec73929_5836_1_366 B) (ec73929_5836_1_163 B) (ec73929_5836_1_240 B)

omit [Fact p.Prime] in
theorem ec73929_5836_1_403 :
    ∀ (B : Real), @Eq.{1} Real (@Neg.neg.{0} Real (@NegZeroClass.toNeg.{0} Real (@SubNegZeroMonoid.toNegZeroClass.{0} Real (@SubtractionMonoid.toSubNegZeroMonoid.{0} Real (@SubtractionCommMonoid.toSubtractionMonoid.{0} Real (@AddCommGroup.toDivisionAddCommMonoid.{0} Real (@Ring.toAddCommGroup.{0} Real (@CommRing.toRing.{0} Real Real.commRing))))))) (@HAdd.hAdd.{0, 0, 0} Real Real Real (@instHAdd.{0} Real (@Distrib.toAdd.{0} Real (@instDistribOfSemiring.{0} Real (@CommSemiring.toSemiring.{0} Real (@CommRing.toCommSemiring.{0} Real Real.commRing))))) (ec73929_5836_1_292 B) ec73929_5836_1_126)) (@HAdd.hAdd.{0, 0, 0} Real Real Real (@instHAdd.{0} Real (@Distrib.toAdd.{0} Real (@instDistribOfSemiring.{0} Real (@CommSemiring.toSemiring.{0} Real (@CommRing.toCommSemiring.{0} Real Real.commRing))))) (ec73929_5836_1_285 B) ec73929_5836_1_126) :=
  fun (B : Real) ↦ @ec73929_5836_1_48 (ec73929_5836_1_292 B) ec73929_5836_1_126 (ec73929_5836_1_285 B) ec73929_5836_1_126 (@ec73929_5836_1_215 B ec73929_5836_1_123 ec73929_5836_1_107 ec73929_5836_1_362) ec73929_5836_1_18

omit [Fact p.Prime] in
theorem ec73929_5836_1_411 :
    ∀ (B K : Real), @Eq.{1} Real (@HMul.hMul.{0, 0, 0} Real Real Real (@instHMul.{0} Real (@Distrib.toMul.{0} Real (@instDistribOfSemiring.{0} Real (@CommSemiring.toSemiring.{0} Real Real.instCommSemiring)))) (@HMul.hMul.{0, 0, 0} Real Real Real (@instHMul.{0} Real (@Distrib.toMul.{0} Real (@instDistribOfSemiring.{0} Real (@CommSemiring.toSemiring.{0} Real Real.instCommSemiring)))) (@HPow.hPow.{0, 0, 0} Real Nat Real (@instHPow.{0, 0} Real Nat (@NPow.toPow.{0} Real (@Monoid.toNPow.{0} Real (@Semiring.toMonoid.{0} Real (@CommSemiring.toSemiring.{0} Real Real.instCommSemiring))))) K ec73929_5836_1_118) ec73929_5836_1_123) (ec73929_5836_1_285 B)) (@HMul.hMul.{0, 0, 0} Real Real Real (@instHMul.{0} Real (@Distrib.toMul.{0} Real (@instDistribOfSemiring.{0} Real (@CommSemiring.toSemiring.{0} Real Real.instCommSemiring)))) (@HPow.hPow.{0, 0, 0} Real Nat Real (@instHPow.{0, 0} Real Nat (@NPow.toPow.{0} Real (@Monoid.toNPow.{0} Real (@Semiring.toMonoid.{0} Real (@CommSemiring.toSemiring.{0} Real Real.instCommSemiring))))) K ec73929_5836_1_118) (ec73929_5836_1_285 B)) :=
  fun (B K : Real) ↦ @ec73929_5836_1_140 (ec73929_5836_1_285 B) (ec73929_5836_1_285 B) K ec73929_5836_1_118 (@ec73929_5836_1_145 ec73929_5836_1_107 ec73929_5836_1_107 (ec73929_5836_1_161 B) ec73929_5836_1_118 (@Mathlib.Meta.NormNum.IsInt.to_raw_eq.{0} Real (ec73929_5836_1_193 ec73929_5836_1_107) (Int.negOfNat (nat_lit 1)) ec73929_5836_1_78 (@ec73929_5836_1_198 ec73929_5836_1_123 ec73929_5836_1_107 (Int.ofNat (nat_lit 1)) (Int.negOfNat (nat_lit 1)) (Int.negOfNat (nat_lit 1)) ec73929_5836_1_179 ec73929_5836_1_214 ec73929_5836_1_106 ec73929_5836_1_57)))

omit [Fact p.Prime] in
theorem ec73929_5836_1_434 :
    ∀ (B : Real), @Eq.{1} Real B (@HAdd.hAdd.{0, 0, 0} Real Real Real (@instHAdd.{0} Real (@Distrib.toAdd.{0} Real (@instDistribOfSemiring.{0} Real (@CommSemiring.toSemiring.{0} Real Real.instCommSemiring)))) (ec73929_5836_1_261 B) (@OfNat.ofNat.{0} Real (nat_lit 0) (@Zero.toOfNat0.{0} Real (@MulZeroClass.toZero.{0} Real (@instMulZeroClassOfSemiring.{0} Real (@CommSemiring.toSemiring.{0} Real Real.instCommSemiring)))))) :=
  fun (B : Real) ↦ @ec73929_5836_1_44 (ec73929_5836_1_261 B) B ec73929_5836_1_118 ec73929_5836_1_134 (@Eq.mpr.{0} (@Eq.{1} Real (ec73929_5836_1_261 B) (ec73929_5836_1_261 B)) (@Eq.{1} Real (ec73929_5836_1_261 B) (ec73929_5836_1_261 B)) (@id.{0} (@Eq.{1} Prop (@Eq.{1} Real (ec73929_5836_1_261 B) (ec73929_5836_1_261 B)) (@Eq.{1} Real (ec73929_5836_1_261 B) (ec73929_5836_1_261 B))) (ec73929_5836_1_201 (fun (_a : Real) ↦ @Eq.{1} Real (ec73929_5836_1_261 B) (ec73929_5836_1_235 B _a)) ec73929_5836_1_233)) (@Eq.refl.{1} Real (ec73929_5836_1_261 B)))

omit [Fact p.Prime] in
theorem ec73929_5836_1_435 :
    ∀ (K : Real), @Eq.{1} Real K (@HAdd.hAdd.{0, 0, 0} Real Real Real (@instHAdd.{0} Real (@Distrib.toAdd.{0} Real (@instDistribOfSemiring.{0} Real (@CommSemiring.toSemiring.{0} Real Real.instCommSemiring)))) (ec73929_5836_1_259 K) (@OfNat.ofNat.{0} Real (nat_lit 0) (@Zero.toOfNat0.{0} Real (@MulZeroClass.toZero.{0} Real (@instMulZeroClassOfSemiring.{0} Real (@CommSemiring.toSemiring.{0} Real Real.instCommSemiring)))))) :=
  fun (K : Real) ↦ @ec73929_5836_1_44 (ec73929_5836_1_259 K) K ec73929_5836_1_118 ec73929_5836_1_134 (@Eq.mpr.{0} (@Eq.{1} Real (ec73929_5836_1_259 K) (ec73929_5836_1_259 K)) (@Eq.{1} Real (ec73929_5836_1_259 K) (ec73929_5836_1_259 K)) (@id.{0} (@Eq.{1} Prop (@Eq.{1} Real (ec73929_5836_1_259 K) (ec73929_5836_1_259 K)) (@Eq.{1} Real (ec73929_5836_1_259 K) (ec73929_5836_1_259 K))) (ec73929_5836_1_201 (fun (_a : Real) ↦ @Eq.{1} Real (ec73929_5836_1_259 K) (ec73929_5836_1_238 K _a)) ec73929_5836_1_233)) (@Eq.refl.{1} Real (ec73929_5836_1_259 K)))

omit [Fact p.Prime] in
theorem ec73929_5836_1_450 :
    ∀ (B : Real), @Eq.{1} Real (@HPow.hPow.{0, 0, 0} Real Nat Real (@instHPow.{0, 0} Real Nat (@NPow.toPow.{0} Real (@Monoid.toNPow.{0} Real (@Semiring.toMonoid.{0} Real (@CommSemiring.toSemiring.{0} Real Real.instCommSemiring))))) B ec73929_5836_1_73) (ec73929_5836_1_305 B) :=
  fun (B : Real) ↦ @Mathlib.Tactic.Ring.Common.pow_congr.{0} Real Real.instCommSemiring B (ec73929_5836_1_304 B) (ec73929_5836_1_305 B) ec73929_5836_1_73 (@HAdd.hAdd.{0, 0, 0} Nat Nat Nat (@instHAdd.{0} Nat (@Distrib.toAdd.{0} Nat ec73929_5836_1_72)) ec73929_5836_1_121 (ec73929_5836_1_4 (@Zero.toOfNat0.{0} Nat (@MulZeroClass.toZero.{0} Nat (@instMulZeroClassOfSemiring.{0} Nat ec73929_5836_1_7))))) (ec73929_5836_1_434 B) (@Mathlib.Tactic.Ring.cast_pos.{0} Nat Nat.instCommSemiring ec73929_5836_1_73 (nat_lit 3) (@Mathlib.Meta.NormNum.isNat_ofNat.{0} Nat Nat.instAddMonoidWithOne ec73929_5836_1_73 (nat_lit 3) (@Eq.refl.{1} Nat ec73929_5836_1_73))) (@Mathlib.Tactic.Ring.Common.pow_add.{0} Real Real.instCommSemiring (ec73929_5836_1_304 B) (ec73929_5836_1_305 B) ec73929_5836_1_226 ec73929_5836_1_121 ec73929_5836_1_65 (ec73929_5836_1_305 B) (@Mathlib.Tactic.Ring.Common.single_pow.{0} Real Real.instCommSemiring (ec73929_5836_1_261 B) (ec73929_5836_1_258 B) ec73929_5836_1_121 (@Mathlib.Tactic.Ring.Common.mul_pow_mul.{0} Real Real.instCommSemiring ec73929_5836_1_123 ec73929_5836_1_123 ec73929_5836_1_118 ec73929_5836_1_121 ec73929_5836_1_121 B (ec73929_5836_1_258 B) (ec73929_5836_1_258 B) (@Mathlib.Meta.NormNum.IsNat.to_raw_eq.{0} Nat (ec73929_5836_1_127 ec73929_5836_1_118 ec73929_5836_1_121) (nat_lit 3) ec73929_5836_1_101 (@Mathlib.Meta.NormNum.isNat_mul.{0} Nat ec73929_5836_1_7 ec73929_5836_1_127 ec73929_5836_1_118 ec73929_5836_1_121 (nat_lit 1) (nat_lit 3) (nat_lit 3) (@Eq.refl.{1} (Nat → Nat → Nat) ec73929_5836_1_127) (ec73929_5836_1_112 (nat_lit 1)) (ec73929_5836_1_112 (nat_lit 3)) (@Eq.refl.{1} Nat (nat_lit 3)))) (@Mathlib.Tactic.Ring.Common.one_pow.{0} Real Real.instCommSemiring ec73929_5836_1_123 ec73929_5836_1_121 (@Mathlib.Meta.NormNum.IsNat.mk.{0} Real ec73929_5836_1_99 ec73929_5836_1_123 ec73929_5836_1_71 ec73929_5836_1_133)) (@Eq.mpr.{0} (@Eq.{1} Real (ec73929_5836_1_258 B) (ec73929_5836_1_258 B)) (@Eq.{1} Real (ec73929_5836_1_258 B) (ec73929_5836_1_258 B)) (@id.{0} (@Eq.{1} Prop (@Eq.{1} Real (ec73929_5836_1_258 B) (ec73929_5836_1_258 B)) (@Eq.{1} Real (ec73929_5836_1_258 B) (ec73929_5836_1_258 B))) (ec73929_5836_1_201 (fun (_a : Real) ↦ @Eq.{1} Real (ec73929_5836_1_258 B) (ec73929_5836_1_239 B _a)) ec73929_5836_1_233)) (@Eq.refl.{1} Real (ec73929_5836_1_258 B))) (ec73929_5836_1_377 B))) (@Mathlib.Tactic.Ring.Common.pow_zero.{0} Real Real.instCommSemiring (ec73929_5836_1_304 B) ec73929_5836_1_123 ec73929_5836_1_133) (@ec73929_5836_1_33 (ec73929_5836_1_258 B) ec73929_5836_1_126 ec73929_5836_1_226 (ec73929_5836_1_305 B) ec73929_5836_1_126 (ec73929_5836_1_305 B) (@ec73929_5836_1_30 (ec73929_5836_1_258 B) ec73929_5836_1_123 ec73929_5836_1_126 (ec73929_5836_1_258 B) ec73929_5836_1_126 (ec73929_5836_1_305 B) (ec73929_5836_1_377 B) (ec73929_5836_1_11 (ec73929_5836_1_258 B)) (ec73929_5836_1_308 B)) (ec73929_5836_1_24 ec73929_5836_1_226) (ec73929_5836_1_308 B)))

omit [Fact p.Prime] in
theorem ec73929_5836_1_451 :
    ∀ (B : Real), @Eq.{1} Real (@HDiv.hDiv.{0, 0, 0} Real Real Real (@instHDiv.{0} Real (@DivInvMonoid.toDiv.{0} Real (@GroupWithZero.toDivInvMonoid.{0} Real (@DivisionSemiring.toGroupWithZero.{0} Real (@Semifield.toDivisionSemiring.{0} Real ec73929_5836_1_29))))) ec73929_5836_1_79 B) (ec73929_5836_1_322 B) :=
  fun (B : Real) ↦ @ec73929_5836_1_250 B (ec73929_5836_1_304 B) (ec73929_5836_1_322 B) ec73929_5836_1_211 (ec73929_5836_1_434 B) (@ec73929_5836_1_236 (ec73929_5836_1_304 B) (ec73929_5836_1_322 B) (ec73929_5836_1_322 B) (@ec73929_5836_1_76 (ec73929_5836_1_261 B) (ec73929_5836_1_292 B) (@ec73929_5836_1_77 B ec73929_5836_1_118 ec73929_5836_1_123 (ec73929_5836_1_161 B) ec73929_5836_1_116 (ec73929_5836_1_292 B) (ec73929_5836_1_169 B) ec73929_5836_1_360 (@Eq.rec.{0, 1} Real (ec73929_5836_1_292 B) (fun (x : Real) (h : @Eq.{1} Real (ec73929_5836_1_292 B) x) ↦ @Eq.{1} Real (ec73929_5836_1_59 (@instHMul.{0} Real (@Distrib.toMul.{0} Real (@instDistribOfSemiring.{0} Real (@CommSemiring.toSemiring.{0} Real (@Semifield.toCommSemiring.{0} Real ec73929_5836_1_29))))) ec73929_5836_1_116 x) (ec73929_5836_1_292 B)) (ec73929_5836_1_267 B ec73929_5836_1_118 ec73929_5836_1_355) (ec73929_5836_1_292 B) (@Eq.symm.{1} Real (ec73929_5836_1_292 B) (ec73929_5836_1_292 B) (@Eq.mpr.{0} (@Eq.{1} Real (ec73929_5836_1_292 B) (ec73929_5836_1_292 B)) (@Eq.{1} Real (ec73929_5836_1_292 B) (ec73929_5836_1_292 B)) (@id.{0} (@Eq.{1} Prop (@Eq.{1} Real (ec73929_5836_1_292 B) (ec73929_5836_1_292 B)) (@Eq.{1} Real (ec73929_5836_1_292 B) (ec73929_5836_1_292 B))) (ec73929_5836_1_201 (fun (_a : Real) ↦ @Eq.{1} Real (ec73929_5836_1_292 B) (ec73929_5836_1_273 B _a)) ec73929_5836_1_233)) (@Eq.refl.{1} Real (ec73929_5836_1_292 B))))))) (@ec73929_5836_1_200 (ec73929_5836_1_322 B) (ec73929_5836_1_322 B) ec73929_5836_1_126 (ec73929_5836_1_322 B) (@ec73929_5836_1_139 (ec73929_5836_1_292 B) ec73929_5836_1_126 (ec73929_5836_1_292 B) ec73929_5836_1_126 (ec73929_5836_1_322 B) (ec73929_5836_1_266 B ec73929_5836_1_118 ec73929_5836_1_354) ec73929_5836_1_135 (ec73929_5836_1_326 B)) (ec73929_5836_1_24 (ec73929_5836_1_322 B)) (ec73929_5836_1_326 B)))

omit [Fact p.Prime] in
@[reducible] noncomputable def ec73929_5836_1_493 :
    (p : Nat) → Fact (Nat.Prime p) → ZMod p → ZMod p → ZMod p :=
  fun (p : Nat) (ec_h0 : Fact (Nat.Prime p)) ↦ ec73929_5836_1_203 p ec_h0

/-! ## Correcting -/

omit [Fact p.Prime] in
@[reducible] noncomputable def ec73929_6895_1_0 :
    (p : Nat) → (inst : CommSemiring.{0} (ZMod p)) → @Algebra.{0, 0} (ZMod p) (ZMod p) inst (@CommSemiring.toSemiring.{0} (ZMod p) inst) :=
  fun (p : Nat) ↦ @Algebra.id.{0} (ZMod p)

omit [Fact p.Prime] in
@[reducible] noncomputable def ec73929_6895_1_2 :
    OfNat.{0} Real (nat_lit 2) → Real :=
  @OfNat.ofNat.{0} Real (nat_lit 2)

omit [Fact p.Prime] in
@[reducible] noncomputable def ec73929_6895_1_3 :
    (p : Nat) → Fact (Nat.Prime p) → Field.{0} (ZMod p) :=
  fun (p : Nat) (ec_h0 : Fact (Nat.Prime p)) ↦ @ZMod.instField p ec_h0

omit [Fact p.Prime] in
@[reducible] noncomputable def ec73929_6895_1_6 :
    (p : Nat) → {M : Type} → (inst : Semiring.{0} (ZMod p)) → Add.{0} M → Mul.{0} (@AddMonoidAlgebra.{0, 0} (ZMod p) M inst) :=
  fun (p : Nat) ↦ @AddMonoidAlgebra.instMul.{0, 0} (ZMod p)

omit [Fact p.Prime] in
@[reducible] noncomputable def ec73929_6895_1_8 :
    (p : Nat) → CommRing.{0} (ZMod p) → Ring.{0} (ZMod p) :=
  fun (p : Nat) ↦ @CommRing.toRing.{0} (ZMod p)

omit [Fact p.Prime] in
@[reducible] noncomputable def ec73929_6895_1_9 :
    (p : Nat) → CommSemiring.{0} (ZMod p) → Semiring.{0} (ZMod p) :=
  fun (p : Nat) ↦ @CommSemiring.toSemiring.{0} (ZMod p)

omit [Fact p.Prime] in
@[reducible] noncomputable def ec73929_6895_1_10 :
    (p : Nat) → {A : Type} → {x : CommSemiring.{0} (ZMod p)} → {x_1 : Semiring.{0} A} → @Algebra.{0, 0} (ZMod p) A x x_1 → @Module.{0, 0} (ZMod p) A (@CommSemiring.toSemiring.{0} (ZMod p) x) (@Semiring.toAddCommMonoid.{0} A x_1) :=
  fun (p : Nat) ↦ @Algebra.toModule.{0, 0} (ZMod p)

omit [Fact p.Prime] in
@[reducible] noncomputable def ec73929_6895_1_13 :
    (p : Nat) → (inst : Ring.{0} (ZMod p)) → @Algebra.{0, 0} Int (ZMod p) Int.instCommSemiring (@Ring.toSemiring.{0} (ZMod p) inst) :=
  fun (p : Nat) ↦ @Ring.toIntAlgebra.{0} (ZMod p)

omit [Fact p.Prime] in
@[reducible] noncomputable def ec73929_6895_1_14 :
    (p : Nat) → {M : Type} → (inst : Semiring.{0} (ZMod p)) → AddCommMonoid.{0} (@AddMonoidAlgebra.{0, 0} (ZMod p) M inst) :=
  fun (p : Nat) ↦ @AddMonoidAlgebra.instAddCommMonoid.{0, 0} (ZMod p)

omit [Fact p.Prime] in
@[reducible] noncomputable def ec73929_6895_1_15 :
    (p : Nat) → {M : Type} → (inst : Semiring.{0} (ZMod p)) → Add.{0} M → NonUnitalNonAssocSemiring.{0} (@AddMonoidAlgebra.{0, 0} (ZMod p) M inst) :=
  fun (p : Nat) ↦ @AddMonoidAlgebra.nonUnitalNonAssocSemiring.{0, 0} (ZMod p)

omit [Fact p.Prime] in
@[reducible] noncomputable def ec73929_6895_1_16 :
    (p : Nat) → {A B : Type} → (inst : CommSemiring.{0} (ZMod p)) → (inst_1 : Semiring.{0} A) → (inst_2 : Semiring.{0} B) → (inst_3 : @Algebra.{0, 0} (ZMod p) A inst inst_1) → (inst_4 : @Algebra.{0, 0} (ZMod p) B inst inst_2) → FunLike.{1, 1, 1} (@AlgHom.{0, 0, 0} (ZMod p) A B inst inst_1 inst_2 inst_3 inst_4) A B :=
  fun (p : Nat) ↦ @AlgHom.funLike.{0, 0, 0} (ZMod p)

omit [Fact p.Prime] in
@[reducible] noncomputable def ec73929_6895_1_18 :
    Zero.{0} Nat :=
  @MulZeroClass.toZero.{0} Nat Nat.instMulZeroClass

omit [Fact p.Prime] in
@[reducible] noncomputable def ec73929_6895_1_20 :
    Nat → Real :=
  @Nat.cast.{0} Real Real.instNatCast

omit [Fact p.Prime] in
@[reducible] noncomputable def ec73929_6895_1_21 :
    AddZeroClass.{0} Nat :=
  @AddMonoid.toAddZeroClass.{0} Nat Nat.instAddMonoid

omit [Fact p.Prime] in
@[reducible] noncomputable def ec73929_6895_1_22 :
    (p : Nat) → {M : Type} → (inst : Semiring.{0} (ZMod p)) → AddMonoid.{0} M → Semiring.{0} (@AddMonoidAlgebra.{0, 0} (ZMod p) M inst) :=
  fun (p : Nat) ↦ @AddMonoidAlgebra.semiring.{0, 0} (ZMod p)

omit [Fact p.Prime] in
@[reducible] noncomputable def ec73929_6895_1_25 :
    Semiring.{0} Int :=
  @CommSemiring.toSemiring.{0} Int Int.instCommSemiring

omit [Fact p.Prime] in
@[reducible] noncomputable def ec73929_6895_1_27 :
    (p : Nat) → {M : Type} → {inst : Semiring.{0} (ZMod p)} → {inst_1 : AddCommMonoid.{0} M} → @Module.{0, 0} (ZMod p) M inst inst_1 → @DistribMulAction.{0, 0} (ZMod p) M (@Semiring.toMonoid.{0} (ZMod p) inst) (@AddCommMonoid.toAddMonoid.{0} M inst_1) :=
  fun (p : Nat) ↦ @Module.toDistribMulAction.{0, 0} (ZMod p)

omit [Fact p.Prime] in
@[reducible] noncomputable def ec73929_6895_1_28 :
    (p : Nat) → Zero.{0} (ZMod p) → OfNat.{0} (ZMod p) (nat_lit 0) :=
  fun (p : Nat) ↦ @Zero.toOfNat0.{0} (ZMod p)

omit [Fact p.Prime] in
@[reducible] noncomputable def ec73929_6895_1_29 :
    (p : Nat) → OfNat.{0} (ZMod p) (nat_lit 0) → ZMod p :=
  fun (p : Nat) ↦ @OfNat.ofNat.{0} (ZMod p) (nat_lit 0)

omit [Fact p.Prime] in
@[reducible] noncomputable def ec73929_6895_1_30 :
    Nat.AtLeastTwo (nat_lit 2) → OfNat.{0} Real (nat_lit 2) :=
  @instOfNatAtLeastTwo.{0} Real (nat_lit 2) Real.instNatCast

omit [Fact p.Prime] in
@[reducible] noncomputable def ec73929_6895_1_31 :
    HAdd.{0, 0, 0} Real Real Real → Real → Real → Real :=
  @HAdd.hAdd.{0, 0, 0} Real Real Real

omit [Fact p.Prime] in
@[reducible] noncomputable def ec73929_6895_1_33 :
    Nat :=
  @OfNat.ofNat.{0} Nat (nat_lit 3) (instOfNatNat (nat_lit 3))

omit [Fact p.Prime] in
@[reducible] noncomputable def ec73929_6895_1_34 :
    (p : Nat) → {M : Type} → (inst : CommSemiring.{0} (ZMod p)) → (inst_1 : Semiring.{0} (ZMod p)) → @Algebra.{0, 0} (ZMod p) (ZMod p) inst inst_1 → (inst_3 : AddMonoid.{0} M) → @Algebra.{0, 0} (ZMod p) (@AddMonoidAlgebra.{0, 0} (ZMod p) M inst_1) inst (@AddMonoidAlgebra.semiring.{0, 0} (ZMod p) M inst_1 inst_3) :=
  fun (p : Nat) ↦ @AddMonoidAlgebra.algebra.{0, 0, 0} (ZMod p) (ZMod p)

omit [Fact p.Prime] in
@[reducible] noncomputable def ec73929_6895_1_35 :
    (p : Nat) → CommSemiring.{0} (ZMod p) :=
  fun (p : Nat) ↦ @CommRing.toCommSemiring.{0} (ZMod p) (ZMod.commRing p)

omit [Fact p.Prime] in
@[reducible] noncomputable def ec73929_6895_1_44 :
    Nat :=
  @OfNat.ofNat.{0} Nat (nat_lit 1) (instOfNatNat (nat_lit 1))

omit [Fact p.Prime] in
@[reducible] noncomputable def ec73929_6895_1_45 :
    (p : Nat) → {M : Type} → (inst inst_1 : Semiring.{0} (ZMod p)) → @Module.{0, 0} (ZMod p) (ZMod p) inst (@Semiring.toAddCommMonoid.{0} (ZMod p) inst_1) → @Module.{0, 0} (ZMod p) (@AddMonoidAlgebra.{0, 0} (ZMod p) M inst_1) inst (@AddMonoidAlgebra.instAddCommMonoid.{0, 0} (ZMod p) M inst_1) :=
  fun (p : Nat) ↦ @AddMonoidAlgebra.instModule.{0, 0, 0} (ZMod p) (ZMod p)

omit [Fact p.Prime] in
@[reducible] noncomputable def ec73929_6895_1_49 :
    Real → Real → Real :=
  @HMul.hMul.{0, 0, 0} Real Real Real (@instHMul.{0} Real Real.instMul)

omit [Fact p.Prime] in
@[reducible] noncomputable def ec73929_6895_1_50 :
    Real → Real → Real :=
  @HSub.hSub.{0, 0, 0} Real Real Real (@instHSub.{0} Real Real.instSub)

omit [Fact p.Prime] in
@[reducible] noncomputable def ec73929_6895_1_54 :
    (p : Nat) → @Algebra.{0, 0} (ZMod p) (ZMod p) (ec73929_6895_1_35 p) (@CommSemiring.toSemiring.{0} (ZMod p) (ec73929_6895_1_35 p)) :=
  fun (p : Nat) ↦ ec73929_6895_1_0 p (ec73929_6895_1_35 p)

omit [Fact p.Prime] in
@[reducible] noncomputable def ec73929_6895_1_55 :
    (p : Nat) → Semiring.{0} (ZMod p) :=
  fun (p : Nat) ↦ ec73929_6895_1_9 p (ec73929_6895_1_35 p)

omit [Fact p.Prime] in
@[reducible] noncomputable def ec73929_6895_1_57 :
    Real → Real → Real :=
  @HDiv.hDiv.{0, 0, 0} Real Real Real (@instHDiv.{0} Real (@DivInvMonoid.toDiv.{0} Real Real.instDivInvMonoid))

omit [Fact p.Prime] in
@[reducible] noncomputable def ec73929_6895_1_58 :
    (p : Nat) → Fact (Nat.Prime p) → Ring.{0} (ZMod p) :=
  fun (p : Nat) (ec_h0 : Fact (Nat.Prime p)) ↦ @DivisionRing.toRing.{0} (ZMod p) (@Field.toDivisionRing.{0} (ZMod p) (ec73929_6895_1_3 p ec_h0))

omit [Fact p.Prime] in
@[reducible] noncomputable def ec73929_6895_1_59 :
    (p : Nat) → Fact (Nat.Prime p) → CommSemiring.{0} (ZMod p) :=
  fun (p : Nat) (ec_h0 : Fact (Nat.Prime p)) ↦ @Semifield.toCommSemiring.{0} (ZMod p) (@Field.toSemifield.{0} (ZMod p) (ec73929_6895_1_3 p ec_h0))

omit [Fact p.Prime] in
@[reducible] noncomputable def ec73929_6895_1_69 :
    (p : Nat) → (ec_h0 : Fact (Nat.Prime p)) → @Algebra.{0, 0} (ZMod p) (ZMod p) (ec73929_6895_1_59 p ec_h0) (@CommSemiring.toSemiring.{0} (ZMod p) (ec73929_6895_1_59 p ec_h0)) :=
  fun (p : Nat) (ec_h0 : Fact (Nat.Prime p)) ↦ ec73929_6895_1_0 p (ec73929_6895_1_59 p ec_h0)

omit [Fact p.Prime] in
@[reducible] noncomputable def ec73929_6895_1_71 :
    (p : Nat) → Fact (Nat.Prime p) → Semiring.{0} (ZMod p) :=
  fun (p : Nat) (ec_h0 : Fact (Nat.Prime p)) ↦ ec73929_6895_1_9 p (ec73929_6895_1_59 p ec_h0)

omit [Fact p.Prime] in
@[reducible] noncomputable def ec73929_6895_1_75 :
    (p : Nat) → (ec_h0 : Fact (Nat.Prime p)) → @Module.{0, 0} (ZMod p) (ZMod p) (ec73929_6895_1_71 p ec_h0) (@Semiring.toAddCommMonoid.{0} (ZMod p) (ec73929_6895_1_71 p ec_h0)) :=
  fun (p : Nat) (ec_h0 : Fact (Nat.Prime p)) ↦ @Semiring.toModule.{0} (ZMod p) (ec73929_6895_1_71 p ec_h0)

omit [Fact p.Prime] in
@[reducible] noncomputable def ec73929_6895_1_76 :
    (p : Nat) → Fact (Nat.Prime p) → AddCommMonoid.{0} (ZMod p) :=
  fun (p : Nat) (ec_h0 : Fact (Nat.Prime p)) ↦ @Semiring.toAddCommMonoid.{0} (ZMod p) (ec73929_6895_1_71 p ec_h0)

omit [Fact p.Prime] in
@[reducible] noncomputable def ec73929_6895_1_77 :
    Real → Real :=
  ec73929_6895_1_57 (@OfNat.ofNat.{0} Real (nat_lit 1) (@One.toOfNat1.{0} Real Real.instOne))

omit [Fact p.Prime] in
@[reducible] noncomputable def ec73929_6895_1_83 :
    Real → Real :=
  fun (B : Real) ↦ ec73929_6895_1_77 B

omit [Fact p.Prime] in
@[reducible] noncomputable def ec73929_6895_1_86 :
    Real → Real :=
  fun (B : Real) ↦ @HPow.hPow.{0, 0, 0} Real Nat Real (@instHPow.{0, 0} Real Nat (@NPow.toPow.{0} Real (@Monoid.toNPow.{0} Real Real.instMonoid))) B ec73929_6895_1_33

omit [Fact p.Prime] in
@[reducible] noncomputable def ec73929_6895_1_89 :
    (p : Nat) → Fact (Nat.Prime p) → SubtractionMonoid.{0} (ZMod p) :=
  fun (p : Nat) (ec_h0 : Fact (Nat.Prime p)) ↦ @SubtractionCommMonoid.toSubtractionMonoid.{0} (ZMod p) (@AddCommGroup.toDivisionAddCommMonoid.{0} (ZMod p) (@Ring.toAddCommGroup.{0} (ZMod p) (ec73929_6895_1_58 p ec_h0)))

omit [Fact p.Prime] in
@[reducible] noncomputable def ec73929_6895_1_98 :
    Real :=
  ec73929_6895_1_2 (ec73929_6895_1_30 (@Nat.instAtLeastTwoHAddOfNat ec73929_6895_1_44 (@Nat.instNeZeroSucc (@OfNat.ofNat.{0} Nat (nat_lit 0) (instOfNatNat (nat_lit 0))))))

omit [Fact p.Prime] in
@[reducible] noncomputable def ec73929_6895_1_121 :
    Real → Real → Real :=
  fun (B : Real) ↦ ec73929_6895_1_49 (ec73929_6895_1_86 B)

omit [Fact p.Prime] in
@[reducible] noncomputable def ec73929_6895_1_122 :
    (p : Nat) → Fact (Nat.Prime p) → ZMod p :=
  fun (p : Nat) (ec_h0 : Fact (Nat.Prime p)) ↦ ec73929_6895_1_29 p (ec73929_6895_1_28 p (@MulZeroClass.toZero.{0} (ZMod p) (@instMulZeroClassOfSemiring.{0} (ZMod p) (ec73929_6895_1_71 p ec_h0))))

omit [Fact p.Prime] in
@[reducible] noncomputable def ec73929_6895_1_123 :
    Real → Real → Real :=
  fun (B K : Real) ↦ ec73929_6895_1_121 B K

omit [Fact p.Prime] in
@[reducible] noncomputable def ec73929_6895_1_138 :
    (p : Nat) → Fact (Nat.Prime p) → ZMod p → ZMod p → ZMod p :=
  fun (p : Nat) (ec_h0 : Fact (Nat.Prime p)) ↦ @HSub.hSub.{0, 0, 0} (ZMod p) (ZMod p) (ZMod p) (@instHSub.{0} (ZMod p) (@SubNegMonoid.toSub.{0} (ZMod p) (@SubtractionMonoid.toSubNegMonoid.{0} (ZMod p) (ec73929_6895_1_89 p ec_h0))))

omit [Fact p.Prime] in
@[reducible] noncomputable def ec73929_6895_1_228 :
    (p : Nat) → Fact (Nat.Prime p) → ZMod p → ZMod p → ZMod p :=
  fun (p : Nat) (ec_h0 : Fact (Nat.Prime p)) ↦ ec73929_6895_1_138 p ec_h0

omit [Fact p.Prime] in
@[reducible] noncomputable def ec73929_6895_1_229 :
    Real → Real → Real :=
  fun (B K : Real) ↦ ec73929_6895_1_123 B K

omit [Fact p.Prime] in
@[reducible] noncomputable def ec73929_6895_1_231 :
    (p : Nat) → Fact (Nat.Prime p) → ZMod p :=
  fun (p : Nat) (ec_h0 : Fact (Nat.Prime p)) ↦ ec73929_6895_1_122 p ec_h0

omit [Fact p.Prime] in
@[reducible] noncomputable def ec73929_6895_1_323 :
    Real → Real → Real :=
  fun (B K : Real) ↦ ec73929_6895_1_229 B K

omit [Fact p.Prime] in
@[reducible] noncomputable def ec73929_6895_1_325 :
    (p : Nat) → Fact (Nat.Prime p) → ZMod p :=
  fun (p : Nat) (ec_h0 : Fact (Nat.Prime p)) ↦ ec73929_6895_1_231 p ec_h0

omit [Fact p.Prime] in
@[reducible] noncomputable def ec73929_6895_1_329 :
    (p : Nat) → Fact (Nat.Prime p) → ZMod p → ZMod p → ZMod p :=
  fun (p : Nat) (ec_h0 : Fact (Nat.Prime p)) ↦ ec73929_6895_1_228 p ec_h0

omit [Fact p.Prime] in
@[reducible] noncomputable def ec73929_6895_1_332 :
    (I : Type) → Fintype.{0} I → Finset.{0} I :=
  fun (I : Type) (fin : Fintype.{0} I) ↦ @Finset.univ.{0} I fin

omit [Fact p.Prime] in
@[reducible] noncomputable def ec73929_6895_1_423 :
    (p : Nat) → Fact (Nat.Prime p) → ZMod p → ZMod p → ZMod p :=
  fun (p : Nat) (ec_h0 : Fact (Nat.Prime p)) ↦ ec73929_6895_1_329 p ec_h0

omit [Fact p.Prime] in
@[reducible] noncomputable def ec73929_6895_1_428 :
    (p : Nat) → Fact (Nat.Prime p) → ZMod p :=
  fun (p : Nat) (ec_h0 : Fact (Nat.Prime p)) ↦ ec73929_6895_1_325 p ec_h0

omit [Fact p.Prime] in
@[reducible] noncomputable def ec73929_6895_1_429 :
    Real → Real → Real :=
  fun (B K : Real) ↦ ec73929_6895_1_323 B K

omit [Fact p.Prime] in
@[reducible] noncomputable def ec73929_6895_1_523 :
    Real → Real → Real :=
  fun (B K : Real) ↦ ec73929_6895_1_429 B K

omit [Fact p.Prime] in
@[reducible] noncomputable def ec73929_6895_1_525 :
    (p : Nat) → Fact (Nat.Prime p) → ZMod p :=
  fun (p : Nat) (ec_h0 : Fact (Nat.Prime p)) ↦ ec73929_6895_1_428 p ec_h0

omit [Fact p.Prime] in
@[reducible] noncomputable def ec73929_6895_1_618 :
    (p : Nat) → Fact (Nat.Prime p) → ZMod p :=
  fun (p : Nat) (ec_h0 : Fact (Nat.Prime p)) ↦ ec73929_6895_1_525 p ec_h0

omit [Fact p.Prime] in
@[reducible] noncomputable def ec73929_6895_1_626 :
    Real → Real → Real :=
  fun (B K : Real) ↦ ec73929_6895_1_523 B K

omit [Fact p.Prime] in
@[reducible] noncomputable def ec73929_6895_1_724 :
    (p : Nat) → Fact (Nat.Prime p) → ZMod p :=
  fun (p : Nat) (ec_h0 : Fact (Nat.Prime p)) ↦ ec73929_6895_1_618 p ec_h0

omit [Fact p.Prime] in
@[reducible] noncomputable def ec73929_6895_1_725 :
    Real → Real → Real :=
  fun (B K : Real) ↦ ec73929_6895_1_626 B K

omit [Fact p.Prime] in
@[reducible] noncomputable def ec73929_6895_1_824 :
    (p : Nat) → Fact (Nat.Prime p) → ZMod p :=
  fun (p : Nat) (ec_h0 : Fact (Nat.Prime p)) ↦ ec73929_6895_1_724 p ec_h0

omit [Fact p.Prime] in
@[reducible] noncomputable def ec73929_6895_1_829 :
    Real → Real → Real :=
  fun (B K : Real) ↦ ec73929_6895_1_725 B K

omit [Fact p.Prime] in
@[reducible] noncomputable def ec73929_6895_1_929 :
    Real → Real → Real :=
  fun (B K : Real) ↦ ec73929_6895_1_829 B K

omit [Fact p.Prime] in
@[reducible] noncomputable def ec73929_6895_1_935 :
    (p : Nat) → Fact (Nat.Prime p) → ZMod p :=
  fun (p : Nat) (ec_h0 : Fact (Nat.Prime p)) ↦ ec73929_6895_1_824 p ec_h0

omit [Fact p.Prime] in
@[reducible] noncomputable def ec73929_6895_1_1030 :
    (p : Nat) → Fact (Nat.Prime p) → ZMod p :=
  fun (p : Nat) (ec_h0 : Fact (Nat.Prime p)) ↦ ec73929_6895_1_935 p ec_h0

omit [Fact p.Prime] in
@[reducible] noncomputable def ec73929_6895_1_1038 :
    Real → Real → Real :=
  fun (B K : Real) ↦ ec73929_6895_1_929 B K

omit [Fact p.Prime] in
@[reducible] noncomputable def ec73929_6895_1_1133 :
    Real → Real → Real :=
  fun (B K : Real) ↦ ec73929_6895_1_1038 B K

omit [Fact p.Prime] in
@[reducible] noncomputable def ec73929_6895_1_1143 :
    (p : Nat) → Fact (Nat.Prime p) → ZMod p :=
  fun (p : Nat) (ec_h0 : Fact (Nat.Prime p)) ↦ ec73929_6895_1_1030 p ec_h0

omit [Fact p.Prime] in
@[reducible] noncomputable def ec73929_6895_1_1243 :
    (p : Nat) → Fact (Nat.Prime p) → ZMod p :=
  fun (p : Nat) (ec_h0 : Fact (Nat.Prime p)) ↦ ec73929_6895_1_1143 p ec_h0

omit [Fact p.Prime] in
@[reducible] noncomputable def ec73929_6895_1_1245 :
    Real → Real → Real :=
  fun (B K : Real) ↦ ec73929_6895_1_1133 B K

omit [Fact p.Prime] in
@[reducible] noncomputable def ec73929_6895_1_1343 :
    Real → Real → Real :=
  fun (B K : Real) ↦ ec73929_6895_1_1245 B K

omit [Fact p.Prime] in
@[reducible] noncomputable def ec73929_6895_1_1346 :
    (p : Nat) → Fact (Nat.Prime p) → ZMod p :=
  fun (p : Nat) (ec_h0 : Fact (Nat.Prime p)) ↦ ec73929_6895_1_1243 p ec_h0

omit [Fact p.Prime] in
@[reducible] noncomputable def ec73929_6895_1_1442 :
    (p : Nat) → Fact (Nat.Prime p) → ZMod p :=
  fun (p : Nat) (ec_h0 : Fact (Nat.Prime p)) ↦ ec73929_6895_1_1346 p ec_h0

omit [Fact p.Prime] in
@[reducible] noncomputable def ec73929_6895_1_1447 :
    Real → Real → Real :=
  fun (B K : Real) ↦ ec73929_6895_1_1343 B K

omit [Fact p.Prime] in
@[reducible] noncomputable def ec73929_6895_1_1543 :
    Real → Real → Real :=
  fun (B K : Real) ↦ ec73929_6895_1_1447 B K

omit [Fact p.Prime] in
@[reducible] noncomputable def ec73929_6895_1_1549 :
    (p : Nat) → Fact (Nat.Prime p) → ZMod p :=
  fun (p : Nat) (ec_h0 : Fact (Nat.Prime p)) ↦ ec73929_6895_1_1442 p ec_h0

end Augmented

end OAI.NumberTheory.EffectiveVojta.Jacobian.Gluing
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

/-! ## Setting -/

variable {A D κ H c B K : ℝ}

/-! ## Monomial estimates -/

/-! ## Target -/

@[reducible] noncomputable def ec27162_7006_1_9 :
    Nat → Nat :=
  Nat.mul (Nat.succ (nat_lit 99))

@[reducible] noncomputable def ec27162_7006_1_12 :
    Nat → Nat :=
  Nat.mul (Nat.succ (nat_lit 2828))

theorem ec27162_7006_1_14 :
    ∀ {a₁ a₂ : Real} (f : Real → Prop), @Eq.{1} Real a₁ a₂ → @Eq.{1} Prop (f a₁) (f a₂) :=
  @congrArg.{1, 1} Real Prop

@[reducible] noncomputable def ec27162_7006_1_16 :
    Nat → Nat :=
  Nat.mul (Nat.succ (nat_lit 9))

@[reducible] noncomputable def ec27162_7006_1_29 :
    Semiring.{0} Real :=
  @Ring.toSemiring.{0} Real Real.instRing

@[reducible] noncomputable def ec27162_7006_1_30 :
    Nat → Nat :=
  Nat.mul (Nat.succ (nat_lit 255))

@[reducible] noncomputable def ec27162_7006_1_32 :
    MulZeroClass.{0} Real :=
  @instMulZeroClassOfSemiring.{0} Real Real.semiring

@[reducible] noncomputable def ec27162_7006_1_41 :
    Nat → Nat :=
  Nat.mul (Nat.succ (nat_lit 589823))

@[reducible] noncomputable def ec27162_7006_1_45 :
    Nat → Nat :=
  Nat.mul (Nat.succ (nat_lit 12799))

@[reducible] noncomputable def ec27162_7006_1_48 :
    Nat → Nat :=
  Nat.mul (Nat.succ (nat_lit 1))

@[reducible] noncomputable def ec27162_7006_1_58 :
    Nat → Nat :=
  Nat.mul (Nat.succ (nat_lit 2559))

theorem ec27162_7006_1_64 :
    ∀ {a₁ a₂ : Prop} (f : Prop → Prop), @Eq.{1} Prop a₁ a₂ → @Eq.{1} Prop (f a₁) (f a₂) :=
  @congrArg.{1, 1} Prop Prop

@[reducible] noncomputable def ec27162_7006_1_65 :
    NonAssocSemiring.{0} Real :=
  @Semiring.toNonAssocSemiring.{0} Real Real.semiring

theorem ec27162_7006_1_66 :
    ∀ {a b : Real}, @LT.lt.{0} Real (@Preorder.toLT.{0} Real Real.instPreorder) b a → @Ne.{1} Real a b :=
  @LT.lt.ne'.{0} Real Real.instPreorder

theorem ec27162_7006_1_67 :
    ∀ {a₁ a₂ : Int} (f : Int → Prop), @Eq.{1} Int a₁ a₂ → @Eq.{1} Prop (f a₁) (f a₂) :=
  @congrArg.{1, 1} Int Prop

@[reducible] noncomputable def ec27162_7006_1_69 :
    Nat → Nat :=
  Nat.mul (Nat.succ (nat_lit 49))

@[reducible] noncomputable def ec27162_7006_1_70 :
    Nat → Nat :=
  Nat.mul (Nat.succ (nat_lit 6399))

@[reducible] noncomputable def ec27162_7006_1_72 :
    AddGroupWithOne.{0} Real :=
  @Ring.toAddGroupWithOne.{0} Real Real.instRing

@[reducible] noncomputable def ec27162_7006_1_74 :
    Nat → Nat :=
  Nat.mul (Nat.succ (nat_lit 40))

@[reducible] noncomputable def ec27162_7006_1_84 :
    HAdd.{0, 0, 0} Real Real Real → Real → Real → Real :=
  @HAdd.hAdd.{0, 0, 0} Real Real Real

@[reducible] noncomputable def ec27162_7006_1_115 :
    AddMonoidWithOne.{0} Int :=
  @AddGroupWithOne.toAddMonoidWithOne.{0} Int (@Ring.toAddGroupWithOne.{0} Int Int.instRing)

@[reducible] noncomputable def ec27162_7006_1_137 :
    AddMonoidWithOne.{0} Real :=
  @AddGroupWithOne.toAddMonoidWithOne.{0} Real ec27162_7006_1_72

theorem ec27162_7006_1_170 :
    @NoZeroDivisors.{0} Int (@Distrib.toMul.{0} Int (@instDistribOfSemiring.{0} Int (@Ring.toSemiring.{0} Int (@NormedRing.toRing.{0} Int (@NormedCommRing.toNormedRing.{0} Int Int.instNormedCommRing))))) (@MulZeroClass.toZero.{0} Int (@instMulZeroClassOfSemiring.{0} Int (@Ring.toSemiring.{0} Int (@NormedRing.toRing.{0} Int (@NormedCommRing.toNormedRing.{0} Int Int.instNormedCommRing))))) :=
  @NormMulClass.toNoZeroDivisors.{0} Int (@NormedCommRing.toNormedRing.{0} Int Int.instNormedCommRing) Int.instNormMulClass

@[reducible] noncomputable def ec27162_7006_1_190 :
    Int → Real :=
  @Int.cast.{0} Real (@AddGroupWithOne.toIntCast.{0} Real ec27162_7006_1_72)

@[reducible] noncomputable def ec27162_7006_1_195 :
    Add.{0} Real :=
  @Distrib.toAdd.{0} Real (@instDistribOfSemiring.{0} Real ec27162_7006_1_29)

theorem ec27162_7006_1_196 :
    @Eq.{1} Real (@Nat.cast.{0} Real (@AddMonoidWithOne.toNatCast.{0} Real ec27162_7006_1_137) (@OfNat.ofNat.{0} Nat (nat_lit 0) (instOfNatNat (nat_lit 0)))) (@OfNat.ofNat.{0} Real (nat_lit 0) (@Zero.toOfNat0.{0} Real (@AddZero.toZero.{0} Real (@AddZeroClass.toAddZero.{0} Real (@AddMonoid.toAddZeroClass.{0} Real (@AddMonoidWithOne.toAddMonoid.{0} Real ec27162_7006_1_137)))))) :=
  @Nat.cast_zero.{0} Real ec27162_7006_1_137

@[reducible] noncomputable def ec27162_7006_1_205 :
    Distrib.{0} Real :=
  @NonUnitalNonAssocSemiring.toDistrib.{0} Real (@NonAssocSemiring.toNonUnitalNonAssocSemiring.{0} Real ec27162_7006_1_65)

@[reducible] noncomputable def ec27162_7006_1_218 :
    GroupWithZero.{0} Real :=
  @DivisionSemiring.toGroupWithZero.{0} Real (@Semifield.toDivisionSemiring.{0} Real (@Field.toSemifield.{0} Real Real.instField))

theorem ec27162_7006_1_225 :
    @Eq.{1} Int (@Nat.cast.{0} Int (@AddMonoidWithOne.toNatCast.{0} Int ec27162_7006_1_115) (@OfNat.ofNat.{0} Nat (nat_lit 0) (instOfNatNat (nat_lit 0)))) (@OfNat.ofNat.{0} Int (nat_lit 0) (@Zero.toOfNat0.{0} Int (@AddZero.toZero.{0} Int (@AddZeroClass.toAddZero.{0} Int (@AddMonoid.toAddZeroClass.{0} Int (@AddMonoidWithOne.toAddMonoid.{0} Int ec27162_7006_1_115)))))) :=
  @Nat.cast_zero.{0} Int ec27162_7006_1_115

@[reducible] noncomputable def ec27162_7006_1_425 :
    Preorder.{0} Real :=
  @PartialOrder.toPreorder.{0} Real (@SemilatticeInf.toPartialOrder.{0} Real (@Lattice.toSemilatticeInf.{0} Real (@DistribLattice.toLattice.{0} Real (@instDistribLatticeOfLinearOrder.{0} Real Real.linearOrder))))

theorem ec27162_8072_1_15 :
    ∀ (a : Real), @Eq.{1} Real (@HAdd.hAdd.{0, 0, 0} Real Real Real (@instHAdd.{0} Real (@Distrib.toAdd.{0} Real (@instDistribOfSemiring.{0} Real (@CommSemiring.toSemiring.{0} Real Real.instCommSemiring)))) a (@OfNat.ofNat.{0} Real (nat_lit 0) (@Zero.toOfNat0.{0} Real (@MulZeroClass.toZero.{0} Real (@instMulZeroClassOfSemiring.{0} Real (@CommSemiring.toSemiring.{0} Real Real.instCommSemiring)))))) a :=
  @Mathlib.Tactic.Ring.Common.add_pf_add_zero.{0} Real Real.instCommSemiring

theorem ec27162_8072_1_19 :
    ∀ {a b₂ c : Real} (b₁ : Real), @Eq.{1} Real (@HAdd.hAdd.{0, 0, 0} Real Real Real (@instHAdd.{0} Real (@Distrib.toAdd.{0} Real (@instDistribOfSemiring.{0} Real (@CommSemiring.toSemiring.{0} Real Real.instCommSemiring)))) a b₂) c → @Eq.{1} Real (@HAdd.hAdd.{0, 0, 0} Real Real Real (@instHAdd.{0} Real (@Distrib.toAdd.{0} Real (@instDistribOfSemiring.{0} Real (@CommSemiring.toSemiring.{0} Real Real.instCommSemiring)))) a (@HAdd.hAdd.{0, 0, 0} Real Real Real (@instHAdd.{0} Real (@Distrib.toAdd.{0} Real (@instDistribOfSemiring.{0} Real (@CommSemiring.toSemiring.{0} Real Real.instCommSemiring)))) b₁ b₂)) (@HAdd.hAdd.{0, 0, 0} Real Real Real (@instHAdd.{0} Real (@Distrib.toAdd.{0} Real (@instDistribOfSemiring.{0} Real (@CommSemiring.toSemiring.{0} Real Real.instCommSemiring)))) b₁ c) :=
  @Mathlib.Tactic.Ring.Common.add_pf_add_gt.{0} Real Real.instCommSemiring

theorem ec27162_8072_1_22 :
    ∀ {a : Real} {n : Nat}, @Mathlib.Meta.NormNum.IsNat.{0} Real (@AddCommMonoidWithOne.toAddMonoidWithOne.{0} Real (@NonAssocSemiring.toAddCommMonoidWithOne.{0} Real (@Semiring.toNonAssocSemiring.{0} Real (@CommSemiring.toSemiring.{0} Real Real.instCommSemiring)))) a n → @Eq.{1} Real a (@HAdd.hAdd.{0, 0, 0} Real Real Real (@instHAdd.{0} Real (@Distrib.toAdd.{0} Real (@instDistribOfSemiring.{0} Real (@CommSemiring.toSemiring.{0} Real Real.instCommSemiring)))) (@Nat.rawCast.{0} Real (@AddCommMonoidWithOne.toAddMonoidWithOne.{0} Real (@NonAssocSemiring.toAddCommMonoidWithOne.{0} Real (@Semiring.toNonAssocSemiring.{0} Real (@CommSemiring.toSemiring.{0} Real Real.instCommSemiring)))) n) (@OfNat.ofNat.{0} Real (nat_lit 0) (@Zero.toOfNat0.{0} Real (@MulZeroClass.toZero.{0} Real (@instMulZeroClassOfSemiring.{0} Real (@CommSemiring.toSemiring.{0} Real Real.instCommSemiring)))))) :=
  @Mathlib.Tactic.Ring.cast_pos.{0} Real Real.instCommSemiring

theorem ec27162_8072_1_34 :
    ∀ {a b₃ c : Real} (b₁ : Real) (b₂ : Nat), @Eq.{1} Real (@HMul.hMul.{0, 0, 0} Real Real Real (@instHMul.{0} Real (@Distrib.toMul.{0} Real (@instDistribOfSemiring.{0} Real (@CommSemiring.toSemiring.{0} Real Real.instCommSemiring)))) a b₃) c → @Eq.{1} Real (@HMul.hMul.{0, 0, 0} Real Real Real (@instHMul.{0} Real (@Distrib.toMul.{0} Real (@instDistribOfSemiring.{0} Real (@CommSemiring.toSemiring.{0} Real Real.instCommSemiring)))) a (@HMul.hMul.{0, 0, 0} Real Real Real (@instHMul.{0} Real (@Distrib.toMul.{0} Real (@instDistribOfSemiring.{0} Real (@CommSemiring.toSemiring.{0} Real Real.instCommSemiring)))) (@HPow.hPow.{0, 0, 0} Real Nat Real (@instHPow.{0, 0} Real Nat (@NPow.toPow.{0} Real (@Monoid.toNPow.{0} Real (@Semiring.toMonoid.{0} Real (@CommSemiring.toSemiring.{0} Real Real.instCommSemiring))))) b₁ b₂) b₃)) (@HMul.hMul.{0, 0, 0} Real Real Real (@instHMul.{0} Real (@Distrib.toMul.{0} Real (@instDistribOfSemiring.{0} Real (@CommSemiring.toSemiring.{0} Real Real.instCommSemiring)))) (@HPow.hPow.{0, 0, 0} Real Nat Real (@instHPow.{0, 0} Real Nat (@NPow.toPow.{0} Real (@Monoid.toNPow.{0} Real (@Semiring.toMonoid.{0} Real (@CommSemiring.toSemiring.{0} Real Real.instCommSemiring))))) b₁ b₂) c) :=
  @Mathlib.Tactic.Ring.Common.mul_pf_right.{0} Real Real.instCommSemiring

theorem ec27162_8072_1_38 :
    ∀ {a₁ a₂ b₁ b₂ c : Real}, @Mathlib.Meta.NormNum.IsNat.{0} Real (@AddCommMonoidWithOne.toAddMonoidWithOne.{0} Real (@NonAssocSemiring.toAddCommMonoidWithOne.{0} Real (@Semiring.toNonAssocSemiring.{0} Real (@CommSemiring.toSemiring.{0} Real Real.instCommSemiring)))) (@HAdd.hAdd.{0, 0, 0} Real Real Real (@instHAdd.{0} Real (@Distrib.toAdd.{0} Real (@instDistribOfSemiring.{0} Real (@CommSemiring.toSemiring.{0} Real Real.instCommSemiring)))) a₁ b₁) (nat_lit 0) → @Eq.{1} Real (@HAdd.hAdd.{0, 0, 0} Real Real Real (@instHAdd.{0} Real (@Distrib.toAdd.{0} Real (@instDistribOfSemiring.{0} Real (@CommSemiring.toSemiring.{0} Real Real.instCommSemiring)))) a₂ b₂) c → @Eq.{1} Real (@HAdd.hAdd.{0, 0, 0} Real Real Real (@instHAdd.{0} Real (@Distrib.toAdd.{0} Real (@instDistribOfSemiring.{0} Real (@CommSemiring.toSemiring.{0} Real Real.instCommSemiring)))) (@HAdd.hAdd.{0, 0, 0} Real Real Real (@instHAdd.{0} Real (@Distrib.toAdd.{0} Real (@instDistribOfSemiring.{0} Real (@CommSemiring.toSemiring.{0} Real Real.instCommSemiring)))) a₁ a₂) (@HAdd.hAdd.{0, 0, 0} Real Real Real (@instHAdd.{0} Real (@Distrib.toAdd.{0} Real (@instDistribOfSemiring.{0} Real (@CommSemiring.toSemiring.{0} Real Real.instCommSemiring)))) b₁ b₂)) c :=
  @Mathlib.Tactic.Ring.Common.add_pf_add_overlap_zero.{0} Real Real.instCommSemiring

theorem ec27162_8072_1_39 :
    ∀ (a : Real), @Eq.{1} Real (@HMul.hMul.{0, 0, 0} Real Real Real (@instHMul.{0} Real (@Distrib.toMul.{0} Real (@instDistribOfSemiring.{0} Real (@CommSemiring.toSemiring.{0} Real Real.instCommSemiring)))) a (@OfNat.ofNat.{0} Real (nat_lit 0) (@Zero.toOfNat0.{0} Real (@MulZeroClass.toZero.{0} Real (@instMulZeroClassOfSemiring.{0} Real (@CommSemiring.toSemiring.{0} Real Real.instCommSemiring)))))) (@OfNat.ofNat.{0} Real (nat_lit 0) (@Zero.toOfNat0.{0} Real (@MulZeroClass.toZero.{0} Real (@instMulZeroClassOfSemiring.{0} Real (@CommSemiring.toSemiring.{0} Real Real.instCommSemiring))))) :=
  @Mathlib.Tactic.Ring.Common.mul_zero.{0} Real Real.instCommSemiring

theorem ec27162_8072_1_44 :
    ∀ {a a' b b' c : Real}, @Eq.{1} Real a a' → @Eq.{1} Real b b' → @Eq.{1} Real (@HSub.hSub.{0, 0, 0} Real Real Real (@instHSub.{0} Real (@SubNegMonoid.toSub.{0} Real (@AddGroup.toSubNegMonoid.{0} Real (@AddGroupWithOne.toAddGroup.{0} Real (@Ring.toAddGroupWithOne.{0} Real (@CommRing.toRing.{0} Real Real.commRing)))))) a' b') c → @Eq.{1} Real (@HSub.hSub.{0, 0, 0} Real Real Real (@instHSub.{0} Real (@SubNegMonoid.toSub.{0} Real (@AddGroup.toSubNegMonoid.{0} Real (@AddGroupWithOne.toAddGroup.{0} Real (@Ring.toAddGroupWithOne.{0} Real (@CommRing.toRing.{0} Real Real.commRing)))))) a b) c :=
  @Mathlib.Tactic.Ring.Common.sub_congr.{0} Real Real.commRing

theorem ec27162_8072_1_49 :
    ∀ (b : Real), @Eq.{1} Real (@HMul.hMul.{0, 0, 0} Real Real Real (@instHMul.{0} Real (@Distrib.toMul.{0} Real (@instDistribOfSemiring.{0} Real (@CommSemiring.toSemiring.{0} Real Real.instCommSemiring)))) (@OfNat.ofNat.{0} Real (nat_lit 0) (@Zero.toOfNat0.{0} Real (@MulZeroClass.toZero.{0} Real (@instMulZeroClassOfSemiring.{0} Real (@CommSemiring.toSemiring.{0} Real Real.instCommSemiring))))) b) (@OfNat.ofNat.{0} Real (nat_lit 0) (@Zero.toOfNat0.{0} Real (@MulZeroClass.toZero.{0} Real (@instMulZeroClassOfSemiring.{0} Real (@CommSemiring.toSemiring.{0} Real Real.instCommSemiring))))) :=
  @Mathlib.Tactic.Ring.Common.zero_mul.{0} Real Real.instCommSemiring

@[reducible] noncomputable def ec27162_8072_1_58 :
    Semiring.{0} Nat :=
  @CommSemiring.toSemiring.{0} Nat Nat.instCommSemiring

theorem ec27162_8072_1_63 :
    ∀ {a b c d : Real}, @Eq.{1} Real (@Neg.neg.{0} Real (@NegZeroClass.toNeg.{0} Real (@SubNegZeroMonoid.toNegZeroClass.{0} Real (@SubtractionMonoid.toSubNegZeroMonoid.{0} Real (@SubtractionCommMonoid.toSubtractionMonoid.{0} Real (@AddCommGroup.toDivisionAddCommMonoid.{0} Real (@Ring.toAddCommGroup.{0} Real (@CommRing.toRing.{0} Real Real.commRing))))))) b) c → @Eq.{1} Real (@HAdd.hAdd.{0, 0, 0} Real Real Real (@instHAdd.{0} Real (@Distrib.toAdd.{0} Real (@instDistribOfSemiring.{0} Real (@CommSemiring.toSemiring.{0} Real (@CommRing.toCommSemiring.{0} Real Real.commRing))))) a c) d → @Eq.{1} Real (@HSub.hSub.{0, 0, 0} Real Real Real (@instHSub.{0} Real (@SubNegMonoid.toSub.{0} Real (@AddGroup.toSubNegMonoid.{0} Real (@AddGroupWithOne.toAddGroup.{0} Real (@Ring.toAddGroupWithOne.{0} Real (@CommRing.toRing.{0} Real Real.commRing)))))) a b) d :=
  @Mathlib.Tactic.Ring.Common.sub_pf.{0} Real Real.commRing

theorem ec27162_8072_1_66 :
    ∀ {b : Real} (a : Real) {e : Nat}, @Eq.{1} Nat (@Nat.rawCast.{0} Nat Nat.instAddMonoidWithOne (nat_lit 1)) e → @Eq.{1} Real (@HMul.hMul.{0, 0, 0} Real Real Real (@instHMul.{0} Real (@Distrib.toMul.{0} Real (@instDistribOfSemiring.{0} Real (@CommSemiring.toSemiring.{0} Real Real.instCommSemiring)))) (@HPow.hPow.{0, 0, 0} Real Nat Real (@instHPow.{0, 0} Real Nat (@NPow.toPow.{0} Real (@Monoid.toNPow.{0} Real (@Semiring.toMonoid.{0} Real (@CommSemiring.toSemiring.{0} Real Real.instCommSemiring))))) a e) (@Nat.rawCast.{0} Real (@AddCommMonoidWithOne.toAddMonoidWithOne.{0} Real (@NonAssocSemiring.toAddCommMonoidWithOne.{0} Real (@Semiring.toNonAssocSemiring.{0} Real (@CommSemiring.toSemiring.{0} Real Real.instCommSemiring)))) (nat_lit 1))) b → @Eq.{1} Real a (@HAdd.hAdd.{0, 0, 0} Real Real Real (@instHAdd.{0} Real (@Distrib.toAdd.{0} Real (@instDistribOfSemiring.{0} Real (@CommSemiring.toSemiring.{0} Real Real.instCommSemiring)))) b (@OfNat.ofNat.{0} Real (nat_lit 0) (@Zero.toOfNat0.{0} Real (@MulZeroClass.toZero.{0} Real (@instMulZeroClassOfSemiring.{0} Real (@CommSemiring.toSemiring.{0} Real Real.instCommSemiring)))))) :=
  @Mathlib.Tactic.Ring.Common.atom_pf.{0} Real Real.instCommSemiring

theorem ec27162_8072_1_68 :
    ∀ {a₁ a₂ b₁ b₂ : Real}, @Eq.{1} Real (@Neg.neg.{0} Real (@NegZeroClass.toNeg.{0} Real (@SubNegZeroMonoid.toNegZeroClass.{0} Real (@SubtractionMonoid.toSubNegZeroMonoid.{0} Real (@SubtractionCommMonoid.toSubtractionMonoid.{0} Real (@AddCommGroup.toDivisionAddCommMonoid.{0} Real (@Ring.toAddCommGroup.{0} Real (@CommRing.toRing.{0} Real Real.commRing))))))) a₁) b₁ → @Eq.{1} Real (@Neg.neg.{0} Real (@NegZeroClass.toNeg.{0} Real (@SubNegZeroMonoid.toNegZeroClass.{0} Real (@SubtractionMonoid.toSubNegZeroMonoid.{0} Real (@SubtractionCommMonoid.toSubtractionMonoid.{0} Real (@AddCommGroup.toDivisionAddCommMonoid.{0} Real (@Ring.toAddCommGroup.{0} Real (@CommRing.toRing.{0} Real Real.commRing))))))) a₂) b₂ → @Eq.{1} Real (@Neg.neg.{0} Real (@NegZeroClass.toNeg.{0} Real (@SubNegZeroMonoid.toNegZeroClass.{0} Real (@SubtractionMonoid.toSubNegZeroMonoid.{0} Real (@SubtractionCommMonoid.toSubtractionMonoid.{0} Real (@AddCommGroup.toDivisionAddCommMonoid.{0} Real (@Ring.toAddCommGroup.{0} Real (@CommRing.toRing.{0} Real Real.commRing))))))) (@HAdd.hAdd.{0, 0, 0} Real Real Real (@instHAdd.{0} Real (@Distrib.toAdd.{0} Real (@instDistribOfSemiring.{0} Real (@CommSemiring.toSemiring.{0} Real (@CommRing.toCommSemiring.{0} Real Real.commRing))))) a₁ a₂)) (@HAdd.hAdd.{0, 0, 0} Real Real Real (@instHAdd.{0} Real (@Distrib.toAdd.{0} Real (@instDistribOfSemiring.{0} Real (@CommSemiring.toSemiring.{0} Real (@CommRing.toCommSemiring.{0} Real Real.commRing))))) b₁ b₂) :=
  @Mathlib.Tactic.Ring.Common.neg_add.{0} Real Real.commRing

theorem ec27162_8072_1_80 :
    ∀ {a a' b b' c : Real}, @Eq.{1} Real a a' → @Eq.{1} Real b b' → @Eq.{1} Real (@HAdd.hAdd.{0, 0, 0} Real Real Real (@instHAdd.{0} Real (@Distrib.toAdd.{0} Real (@instDistribOfSemiring.{0} Real (@CommSemiring.toSemiring.{0} Real Real.instCommSemiring)))) a' b') c → @Eq.{1} Real (@HAdd.hAdd.{0, 0, 0} Real Real Real (@instHAdd.{0} Real (@Distrib.toAdd.{0} Real (@instDistribOfSemiring.{0} Real (@CommSemiring.toSemiring.{0} Real Real.instCommSemiring)))) a b) c :=
  @Mathlib.Tactic.Ring.Common.add_congr.{0} Real Real.instCommSemiring

theorem ec27162_8072_1_95 :
    ∀ {a a' b b' c : Real}, @Eq.{1} Real a a' → @Eq.{1} Real b b' → @Eq.{1} Real (@HMul.hMul.{0, 0, 0} Real Real Real (@instHMul.{0} Real (@Distrib.toMul.{0} Real (@instDistribOfSemiring.{0} Real (@CommSemiring.toSemiring.{0} Real Real.instCommSemiring)))) a' b') c → @Eq.{1} Real (@HMul.hMul.{0, 0, 0} Real Real Real (@instHMul.{0} Real (@Distrib.toMul.{0} Real (@instDistribOfSemiring.{0} Real (@CommSemiring.toSemiring.{0} Real Real.instCommSemiring)))) a b) c :=
  @Mathlib.Tactic.Ring.Common.mul_congr.{0} Real Real.instCommSemiring

theorem ec27162_8072_1_96 :
    ∀ (a₁ : Real) (a₂ : Nat) {a₃ b : Real}, @Eq.{1} Real (@Neg.neg.{0} Real (@NegZeroClass.toNeg.{0} Real (@SubNegZeroMonoid.toNegZeroClass.{0} Real (@SubtractionMonoid.toSubNegZeroMonoid.{0} Real (@SubtractionCommMonoid.toSubtractionMonoid.{0} Real (@AddCommGroup.toDivisionAddCommMonoid.{0} Real (@Ring.toAddCommGroup.{0} Real (@CommRing.toRing.{0} Real Real.commRing))))))) a₃) b → @Eq.{1} Real (@Neg.neg.{0} Real (@NegZeroClass.toNeg.{0} Real (@SubNegZeroMonoid.toNegZeroClass.{0} Real (@SubtractionMonoid.toSubNegZeroMonoid.{0} Real (@SubtractionCommMonoid.toSubtractionMonoid.{0} Real (@AddCommGroup.toDivisionAddCommMonoid.{0} Real (@Ring.toAddCommGroup.{0} Real (@CommRing.toRing.{0} Real Real.commRing))))))) (@HMul.hMul.{0, 0, 0} Real Real Real (@instHMul.{0} Real (@Distrib.toMul.{0} Real (@instDistribOfSemiring.{0} Real (@CommSemiring.toSemiring.{0} Real (@CommRing.toCommSemiring.{0} Real Real.commRing))))) (@HPow.hPow.{0, 0, 0} Real Nat Real (@instHPow.{0, 0} Real Nat (@NPow.toPow.{0} Real (@Monoid.toNPow.{0} Real (@Semiring.toMonoid.{0} Real (@CommSemiring.toSemiring.{0} Real (@CommRing.toCommSemiring.{0} Real Real.commRing)))))) a₁ a₂) a₃)) (@HMul.hMul.{0, 0, 0} Real Real Real (@instHMul.{0} Real (@Distrib.toMul.{0} Real (@instDistribOfSemiring.{0} Real (@CommSemiring.toSemiring.{0} Real (@CommRing.toCommSemiring.{0} Real Real.commRing))))) (@HPow.hPow.{0, 0, 0} Real Nat Real (@instHPow.{0, 0} Real Nat (@NPow.toPow.{0} Real (@Monoid.toNPow.{0} Real (@Semiring.toMonoid.{0} Real (@CommSemiring.toSemiring.{0} Real (@CommRing.toCommSemiring.{0} Real Real.commRing)))))) a₁ a₂) b) :=
  @Mathlib.Tactic.Ring.Common.neg_mul.{0} Real Real.commRing

theorem ec27162_8072_1_105 :
    ∀ (b : Real), @Eq.{1} Real (@HAdd.hAdd.{0, 0, 0} Real Real Real (@instHAdd.{0} Real (@Distrib.toAdd.{0} Real (@instDistribOfSemiring.{0} Real (@CommSemiring.toSemiring.{0} Real Real.instCommSemiring)))) (@OfNat.ofNat.{0} Real (nat_lit 0) (@Zero.toOfNat0.{0} Real (@MulZeroClass.toZero.{0} Real (@instMulZeroClassOfSemiring.{0} Real (@CommSemiring.toSemiring.{0} Real Real.instCommSemiring))))) b) b :=
  @Mathlib.Tactic.Ring.Common.add_pf_zero_add.{0} Real Real.instCommSemiring

theorem ec27162_8072_1_149 :
    @Eq.{1} Int (Int.ofNat (nat_lit 0)) (Int.ofNat (nat_lit 0)) :=
  @Eq.refl.{1} Int (Int.ofNat (nat_lit 0))

theorem ec27162_8072_1_156 :
    @Eq.{1} Int (Int.negOfNat (nat_lit 10)) (Int.negOfNat (nat_lit 10)) :=
  @Eq.refl.{1} Int (Int.negOfNat (nat_lit 10))

@[reducible] noncomputable def ec27162_8072_1_754 :
    Nat → Nat :=
  @Nat.rawCast.{0} Nat (@AddCommMonoidWithOne.toAddMonoidWithOne.{0} Nat (@NonAssocSemiring.toAddCommMonoidWithOne.{0} Nat (@Semiring.toNonAssocSemiring.{0} Nat ec27162_8072_1_58)))

@[reducible] noncomputable def ec27162_8072_1_776 :
    Nat :=
  ec27162_8072_1_754 (nat_lit 10)

@[reducible] noncomputable def ec27162_8072_1_784 :
    Nat :=
  ec27162_8072_1_754 (nat_lit 1)

theorem ec27162_8072_1_931 :
    @Eq.{1} Nat ec27162_8072_1_784 ec27162_8072_1_784 :=
  @rfl.{1} Nat ec27162_8072_1_784

/-! ## Lift -/

end OAI.NumberTheory.EffectiveVojta.Jacobian.Gluing.Preparation
end
end

section
-- module Solutions.OAIQ844VE.EffectiveVojta_Obstruction_TransportParameters
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

/-!
# Quantitative bounds for simultaneous transport

A cost `d` bounds the leakage and, after multiplication by the rate
at the given label, the logarithm of each absolute row sum. These
bounds add under composition.

The hierarchy bounds `S^300` by `X`, `exp (10000 * X)` by `H`, and
`H²` by `log q`. We use `span P a` for `exp (-a * X) * H`. In particular
`span P 388` bounds the log size of the helper values.
-/

section
noncomputable section

namespace OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport

open Real

namespace Setup

variable {P}

@[reducible] noncomputable def ec74239_2671_1_0 :
    Nat → Real :=
  @Nat.cast.{0} Real Real.instNatCast

end Setup

end OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport
end
end
end


