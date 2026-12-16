-- Prove2me | Definitions.hex_4c.hex_bc.Def_OAIQ844VE038
-- name    : OAIQ844VE038
-- status  : Definition
-- author  : @dbenbenn
-- created : 2026-12-16T16:53:31.054481+00:00
-- url     : https://prove2.me/theorems/4cbce12b-714a-559e-816d-3a2ff6a36229
-- title:
--   Definitions bundle OAIQ844VE038 of the split of OpenAI, Vojta's conjecture and strong Bombieri-Lang
-- statement:
--   A definitions bundle of the split of OpenAI's proof of `OAI.NumberTheory.EffectiveVojta.Solvers.solve_correct`, `OAI.NumberTheory.EffectiveVojta.Solvers.prescribed_correct` and `OAI.NumberTheory.EffectiveVojta.Solvers.coverage`, carved from OpenAI's openai/math development (OpenAI, *Vojta's conjecture and strong Bombieri-Lang*, OpenAI Math Release, December 11, 2026, result family 383, [github.com/openai/math](https://github.com/openai/math) at commit 0a7d702, Apache License 2.0) and ported to Lean 4.33.1 and Mathlib 0df444a. The declarations and their proofs are OpenAI's.
--
--   **Contents.** It holds 1064 declarations of OpenAI's Lean: 962 definitions, 1 inductive type or structure and 101 theorems. The definitions and types are `OAI.NumberTheory.EffectiveVojta.Jacobian.Gluing.Augmented.ec73929_3569_1_104`, `OAI.NumberTheory.EffectiveVojta.Jacobian.Gluing.Augmented.ec73929_3569_1_17`, `OAI.NumberTheory.EffectiveVojta.Jacobian.Gluing.Augmented.ec73929_3569_1_18`, `OAI.NumberTheory.EffectiveVojta.Jacobian.Gluing.Augmented.ec73929_3569_1_19`, `OAI.NumberTheory.EffectiveVojta.Jacobian.Gluing.Augmented.ec73929_3569_1_20`, `OAI.NumberTheory.EffectiveVojta.Jacobian.Gluing.Augmented.ec73929_3569_1_43`, `OAI.NumberTheory.EffectiveVojta.Jacobian.Gluing.Augmented.ec73929_4268_1_105`, `OAI.NumberTheory.EffectiveVojta.Jacobian.Gluing.Augmented.ec73929_4268_1_108`, `OAI.NumberTheory.EffectiveVojta.Jacobian.Gluing.Augmented.ec73929_4268_1_109`, `OAI.NumberTheory.EffectiveVojta.Jacobian.Gluing.Augmented.ec73929_4268_1_111`, `OAI.NumberTheory.EffectiveVojta.Jacobian.Gluing.Augmented.ec73929_4268_1_117`, `OAI.NumberTheory.EffectiveVojta.Jacobian.Gluing.Augmented.ec73929_4268_1_119`, `OAI.NumberTheory.EffectiveVojta.Jacobian.Gluing.Augmented.ec73929_4268_1_12`, `OAI.NumberTheory.EffectiveVojta.Jacobian.Gluing.Augmented.ec73929_4268_1_120`, `OAI.NumberTheory.EffectiveVojta.Jacobian.Gluing.Augmented.ec73929_4268_1_123`, `OAI.NumberTheory.EffectiveVojta.Jacobian.Gluing.Augmented.ec73929_4268_1_133`, `OAI.NumberTheory.EffectiveVojta.Jacobian.Gluing.Augmented.ec73929_4268_1_134`, `OAI.NumberTheory.EffectiveVojta.Jacobian.Gluing.Augmented.ec73929_4268_1_136`, `OAI.NumberTheory.EffectiveVojta.Jacobian.Gluing.Augmented.ec73929_4268_1_15`, `OAI.NumberTheory.EffectiveVojta.Jacobian.Gluing.Augmented.ec73929_4268_1_16`, `OAI.NumberTheory.EffectiveVojta.Jacobian.Gluing.Augmented.ec73929_4268_1_17`, `OAI.NumberTheory.EffectiveVojta.Jacobian.Gluing.Augmented.ec73929_4268_1_176`, `OAI.NumberTheory.EffectiveVojta.Jacobian.Gluing.Augmented.ec73929_4268_1_18`, `OAI.NumberTheory.EffectiveVojta.Jacobian.Gluing.Augmented.ec73929_4268_1_19`, `OAI.NumberTheory.EffectiveVojta.Jacobian.Gluing.Augmented.ec73929_4268_1_200`, `OAI.NumberTheory.EffectiveVojta.Jacobian.Gluing.Augmented.ec73929_4268_1_216`, `OAI.NumberTheory.EffectiveVojta.Jacobian.Gluing.Augmented.ec73929_4268_1_221`, `OAI.NumberTheory.EffectiveVojta.Jacobian.Gluing.Augmented.ec73929_4268_1_223`, `OAI.NumberTheory.EffectiveVojta.Jacobian.Gluing.Augmented.ec73929_4268_1_33`, `OAI.NumberTheory.EffectiveVojta.Jacobian.Gluing.Augmented.ec73929_4268_1_39`, `OAI.NumberTheory.EffectiveVojta.Jacobian.Gluing.Augmented.ec73929_4268_1_40`, `OAI.NumberTheory.EffectiveVojta.Jacobian.Gluing.Augmented.ec73929_4268_1_41`, `OAI.NumberTheory.EffectiveVojta.Jacobian.Gluing.Augmented.ec73929_4268_1_49`, `OAI.NumberTheory.EffectiveVojta.Jacobian.Gluing.Augmented.ec73929_4268_1_493`, `OAI.NumberTheory.EffectiveVojta.Jacobian.Gluing.Augmented.ec73929_4268_1_496`, `OAI.NumberTheory.EffectiveVojta.Jacobian.Gluing.Augmented.ec73929_4268_1_497`, `OAI.NumberTheory.EffectiveVojta.Jacobian.Gluing.Augmented.ec73929_4268_1_500`, `OAI.NumberTheory.EffectiveVojta.Jacobian.Gluing.Augmented.ec73929_4268_1_63`, `OAI.NumberTheory.EffectiveVojta.Jacobian.Gluing.Augmented.ec73929_4268_1_88`, `OAI.NumberTheory.EffectiveVojta.Jacobian.Gluing.Augmented.ec73929_4665_1_10` and 923 more.
--
--   **Sources.** They come from these modules of lean/OAI/NumberTheory, in whole or in part: `EffectiveVojta_Jacobian_GluingCorrection`, `EffectiveVojta_Jacobian_ShortRows`, `EffectiveVojta_Obstruction_CongruenceCorrection`, `EffectiveVojta_Obstruction_ElementaryTransport`, `EffectiveVojta_Obstruction_HermiteCost`, `EffectiveVojta_Obstruction_HighPrecisionTransport`, `EffectiveVojta_Obstruction_NetworkExistence`, `EffectiveVojta_Obstruction_PaddedPath`, `EffectiveVojta_Obstruction_Padding`, `EffectiveVojta_Obstruction_ProbeParameters`, `EffectiveVojta_Obstruction_ShiftCongruences`, `EffectiveVojta_Obstruction_SmallMasks`, `EffectiveVojta_Obstruction_TranslationPath`, `EffectiveVojta_Obstruction_TransportNetwork`, `EffectiveVojta_Obstruction_TransportParameters`, `EffectiveVojta_Obstruction_TransportSchedule`, `Transcendence_Arith_Scl_Rules`, `Transcendence_MatrixApprox_Basic`.
--
--   **Imports.** It imports the bundles `OAIQ844VE003`, `OAIQ844VE004`, `OAIQ844VE006`, `OAIQ844VE007`, `OAIQ844VE008`, `OAIQ844VE010`, `OAIQ844VE011`, `OAIQ844VE012`, `OAIQ844VE013` and `OAIQ844VE014` of this split.
--
--   **Imported by** (directly, in this split): the bundles `OAIQ844VE062`, `OAIQ844VE063`, `OAIQ844VE065`, `OAIQ844VE069`, `OAIQ844VE070` and `OAIQ844VE071`.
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
import Mathlib.Algebra.Polynomial.FieldDivision
import Mathlib.Algebra.Polynomial.Roots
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
import Mathlib.Data.ZMod.Units
import Mathlib.FieldTheory.Perfect
import Mathlib.Geometry.Manifold.IsManifold.Basic
import Mathlib.GroupTheory.FreeGroup.Basic
import Mathlib.LinearAlgebra.Dimension.Finrank
import Mathlib.LinearAlgebra.FiniteDimensional.Lemmas
import Mathlib.LinearAlgebra.Matrix.Block
import Mathlib.LinearAlgebra.Matrix.Determinant.Basic
import Mathlib.LinearAlgebra.Matrix.GeneralLinearGroup.Defs
import Mathlib.LinearAlgebra.Matrix.Gershgorin
import Mathlib.LinearAlgebra.Matrix.Kronecker
import Mathlib.LinearAlgebra.Matrix.NonsingularInverse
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
import Mathlib.RingTheory.Polynomial.Basic
import Mathlib.RingTheory.WittVector.Identities
import Mathlib.RingTheory.WittVector.Teichmuller
import Mathlib.RingTheory.WittVector.Truncated
import Mathlib.Tactic.DeriveFintype
import Mathlib.Tactic.GCongr
import Mathlib.Topology.Algebra.LinearMapCompletion
import Definitions.hex_7f.hex_3a.Def_OAIQ844VE003
import Definitions.hex_72.hex_2d.Def_OAIQ844VE004
import Definitions.hex_3e.hex_a4.Def_OAIQ844VE006
import Definitions.hex_fb.hex_1c.Def_OAIQ844VE007
import Definitions.hex_23.hex_da.Def_OAIQ844VE008
import Definitions.hex_69.hex_ad.Def_OAIQ844VE010
import Definitions.hex_70.hex_6c.Def_OAIQ844VE011
import Definitions.hex_07.hex_bf.Def_OAIQ844VE012
import Definitions.hex_b3.hex_c1.Def_OAIQ844VE013
import Definitions.hex_5d.hex_dd.Def_OAIQ844VE014

section
-- module Solutions.OAIQ844VE.Transcendence_Arith_Scl_Rules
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

local prefix:75 "-ₗ " => RealTerm.neg

-- The shape of the following lemmas is used by a light-weight rule parser.
section

theorem neg_rule (x : ℝ) : -x = -ₗ x := rfl

/-! ## Rational scaling
A compact path for literals and multiplications/divisions by them.
We do not aim to normalize arbitrary numerical expressions.
-/

namespace Scale

theorem negate (x : ℝ) (s : Bool) (n d : Nat) (h : Scale x 1 s n d) :
    Scale (-x) 1 (!s) n d := by
  unfold Scale at *
  rw [h]
  cases s <;> simp [sgn]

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

open OAI.NumberTheory.ABC.Witt MvPolynomial Filter

variable {B K H : ℝ}

namespace Augmented

variable {p : ℕ}
  [Fact p.Prime]

/-! ## Digit substitution -/

/-! ## Degree and energy bounds -/

variable (g : Scale B K H)
include g

section

omit g [Fact p.Prime] in
@[reducible] noncomputable def ec73929_3569_1_17 :
    Real :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Rules.Scale.K Bool.true (nat_lit 5) (nat_lit 1)

omit g [Fact p.Prime] in
@[reducible] noncomputable def ec73929_3569_1_18 :
    Real :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Rules.Scale.K Bool.true (nat_lit 9765625) (nat_lit 1)

omit g [Fact p.Prime] in
@[reducible] noncomputable def ec73929_3569_1_19 :
    Real :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Rules.Scale.K Bool.true (nat_lit 10000000000) (nat_lit 1)

omit g [Fact p.Prime] in
@[reducible] noncomputable def ec73929_3569_1_20 :
    Real :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Rules.Scale.K Bool.true (nat_lit 2) (nat_lit 1)

omit g [Fact p.Prime] in
theorem ec73929_3569_1_25 :
    ∀ (B K H : Real), OAI.NumberTheory.EffectiveVojta.Jacobian.Gluing.Scale B K H → @LE.le.{0} Real Real.instLE (@HPow.hPow.{0, 0, 0} Real Nat Real (@instHPow.{0, 0} Real Nat (@NPow.toPow.{0} Real (@Monoid.toNPow.{0} Real Real.instMonoid))) (@OfNat.ofNat.{0} Real (nat_lit 10) (@instOfNatAtLeastTwo.{0} Real (nat_lit 10) Real.instNatCast (@Nat.instAtLeastTwoHAddOfNat (@OfNat.ofNat.{0} Nat (nat_lit 9) (instOfNatNat (nat_lit 9))) (@Nat.instNeZeroSucc (@OfNat.ofNat.{0} Nat (nat_lit 8) (instOfNatNat (nat_lit 8))))))) (@OfNat.ofNat.{0} Nat (nat_lit 10) (instOfNatNat (nat_lit 10)))) B :=
  fun (B K H : Real) (g : OAI.NumberTheory.EffectiveVojta.Jacobian.Gluing.Scale B K H) ↦ @OAI.NumberTheory.EffectiveVojta.Jacobian.Gluing.Scale.hB B K H g

omit g [Fact p.Prime] in
@[reducible] noncomputable def ec73929_3569_1_43 :
    Real :=
  OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale (nat_lit 10) ec73929_3569_1_20

omit g [Fact p.Prime] in
theorem ec73929_3569_1_92 :
    ∀ (B : Real), And (@LT.lt.{0} Real Real.instLT (@OfNat.ofNat.{0} Real (nat_lit 0) (@Zero.toOfNat0.{0} Real Real.instZero)) B → @LT.lt.{0} Real Real.instLT (@OfNat.ofNat.{0} Real (nat_lit 0) (@Zero.toOfNat0.{0} Real Real.instZero)) (@HPow.hPow.{0, 0, 0} Real Nat Real (@instHPow.{0, 0} Real Nat (@NPow.toPow.{0} Real (@Monoid.toNPow.{0} Real Real.instMonoid))) B ec73929_3569_1_33)) (And (@Eq.{1} Real (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.true (@HPow.hPow.{0, 0, 0} Real Nat Real (@instHPow.{0, 0} Real Nat (@NPow.toPow.{0} Real (@Monoid.toNPow.{0} Real Real.instMonoid))) B ec73929_3569_1_33)) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale ec73929_3569_1_33 (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.true B))) (@LE.le.{0} Real Real.instLE (@OfNat.ofNat.{0} Real (nat_lit 0) (@Zero.toOfNat0.{0} Real Real.instZero)) B → @LE.le.{0} Real Real.instLE B (@OfNat.ofNat.{0} Real (nat_lit 0) (@Zero.toOfNat0.{0} Real Real.instZero)) → @Eq.{1} Real (@HPow.hPow.{0, 0, 0} Real Nat Real (@instHPow.{0, 0} Real Nat (@NPow.toPow.{0} Real (@Monoid.toNPow.{0} Real Real.instMonoid))) B ec73929_3569_1_33) (@OfNat.ofNat.{0} Real (nat_lit 0) (@Zero.toOfNat0.{0} Real Real.instZero)))) :=
  fun (B : Real) ↦ (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.npowLit Bool.true B ec73929_3569_1_33 (@Eq.refl.{1} Bool Bool.true)).2

omit g [Fact p.Prime] in
@[reducible] noncomputable def ec73929_3569_1_104 :
    Real → Real :=
  fun (B : Real) ↦ ec73929_3569_1_57 B ec73929_3569_1_38

omit g [Fact p.Prime] in
theorem ec73929_4268_1_0 :
    ∀ (B : Real) (n : Nat), @Eq.{1} Bool (Nat.ble (@OfNat.ofNat.{0} Nat (nat_lit 1) (instOfNatNat (nat_lit 1))) n) Bool.true → And (@LE.le.{0} Real Real.instLE (@OfNat.ofNat.{0} Real (nat_lit 0) (@Zero.toOfNat0.{0} Real Real.instZero)) B → @LE.le.{0} Real Real.instLE (@OfNat.ofNat.{0} Real (nat_lit 0) (@Zero.toOfNat0.{0} Real Real.instZero)) (@HPow.hPow.{0, 0, 0} Real Nat Real (@instHPow.{0, 0} Real Nat (@NPow.toPow.{0} Real (@Monoid.toNPow.{0} Real Real.instMonoid))) B n)) (And (@LT.lt.{0} Real Real.instLT (@OfNat.ofNat.{0} Real (nat_lit 0) (@Zero.toOfNat0.{0} Real Real.instZero)) B → @LT.lt.{0} Real Real.instLT (@OfNat.ofNat.{0} Real (nat_lit 0) (@Zero.toOfNat0.{0} Real Real.instZero)) (@HPow.hPow.{0, 0, 0} Real Nat Real (@instHPow.{0, 0} Real Nat (@NPow.toPow.{0} Real (@Monoid.toNPow.{0} Real Real.instMonoid))) B n)) (And (@Eq.{1} Real (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.true (@HPow.hPow.{0, 0, 0} Real Nat Real (@instHPow.{0, 0} Real Nat (@NPow.toPow.{0} Real (@Monoid.toNPow.{0} Real Real.instMonoid))) B n)) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale n (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.true B))) (@LE.le.{0} Real Real.instLE (@OfNat.ofNat.{0} Real (nat_lit 0) (@Zero.toOfNat0.{0} Real Real.instZero)) B → @LE.le.{0} Real Real.instLE B (@OfNat.ofNat.{0} Real (nat_lit 0) (@Zero.toOfNat0.{0} Real Real.instZero)) → @Eq.{1} Real (@HPow.hPow.{0, 0, 0} Real Nat Real (@instHPow.{0, 0} Real Nat (@NPow.toPow.{0} Real (@Monoid.toNPow.{0} Real Real.instMonoid))) B n) (@OfNat.ofNat.{0} Real (nat_lit 0) (@Zero.toOfNat0.{0} Real Real.instZero))))) :=
  fun (B : Real) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Rules.npowLit Bool.true B

omit g [Fact p.Prime] in
@[reducible] noncomputable def ec73929_4268_1_12 :
    Real → Real :=
  fun (B : Real) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.true B

omit g [Fact p.Prime] in
@[reducible] noncomputable def ec73929_4268_1_15 :
    Real → Real :=
  fun (K : Real) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.true K

omit g [Fact p.Prime] in
@[reducible] noncomputable def ec73929_4268_1_16 :
    Real :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Rules.Scale.K Bool.true (nat_lit 9765625) (nat_lit 1)

omit g [Fact p.Prime] in
@[reducible] noncomputable def ec73929_4268_1_17 :
    Real :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Rules.Scale.K Bool.true (nat_lit 5) (nat_lit 1)

omit g [Fact p.Prime] in
@[reducible] noncomputable def ec73929_4268_1_18 :
    Real :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Rules.Scale.K Bool.true (nat_lit 2) (nat_lit 1)

omit g [Fact p.Prime] in
@[reducible] noncomputable def ec73929_4268_1_19 :
    Real :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Rules.Scale.K Bool.true (nat_lit 10000000000) (nat_lit 1)

omit g [Fact p.Prime] in
theorem ec73929_4268_1_22 :
    ∀ (B K H : Real), OAI.NumberTheory.EffectiveVojta.Jacobian.Gluing.Scale B K H → @LE.le.{0} Real Real.instLE (@HPow.hPow.{0, 0, 0} Real Nat Real (@instHPow.{0, 0} Real Nat (@NPow.toPow.{0} Real (@Monoid.toNPow.{0} Real Real.instMonoid))) (@OfNat.ofNat.{0} Real (nat_lit 10) (@instOfNatAtLeastTwo.{0} Real (nat_lit 10) Real.instNatCast (@Nat.instAtLeastTwoHAddOfNat (@OfNat.ofNat.{0} Nat (nat_lit 9) (instOfNatNat (nat_lit 9))) (@Nat.instNeZeroSucc (@OfNat.ofNat.{0} Nat (nat_lit 8) (instOfNatNat (nat_lit 8))))))) (@OfNat.ofNat.{0} Nat (nat_lit 10) (instOfNatNat (nat_lit 10)))) B :=
  fun (B K H : Real) (g : OAI.NumberTheory.EffectiveVojta.Jacobian.Gluing.Scale B K H) ↦ @OAI.NumberTheory.EffectiveVojta.Jacobian.Gluing.Scale.hB B K H g

omit g [Fact p.Prime] in
theorem ec73929_4268_1_23 :
    ∀ (B K H : Real), OAI.NumberTheory.EffectiveVojta.Jacobian.Gluing.Scale B K H → @LE.le.{0} Real Real.instLE (@OfNat.ofNat.{0} Real (nat_lit 1) (@One.toOfNat1.{0} Real Real.instOne)) K :=
  fun (B K H : Real) (g : OAI.NumberTheory.EffectiveVojta.Jacobian.Gluing.Scale B K H) ↦ @OAI.NumberTheory.EffectiveVojta.Jacobian.Gluing.Scale.oneK B K H g

omit g [Fact p.Prime] in
@[reducible] noncomputable def ec73929_4268_1_33 :
    Real → Real :=
  fun (B : Real) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale (nat_lit 2) (ec73929_4268_1_12 B)

omit g [Fact p.Prime] in
@[reducible] noncomputable def ec73929_4268_1_39 :
    Real :=
  OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale (nat_lit 10) ec73929_4268_1_18

omit g [Fact p.Prime] in
@[reducible] noncomputable def ec73929_4268_1_40 :
    Real :=
  OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale (nat_lit 10) ec73929_4268_1_17

omit g [Fact p.Prime] in
@[reducible] noncomputable def ec73929_4268_1_41 :
    Real :=
  OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale (nat_lit 256) ec73929_4268_1_17

omit g [Fact p.Prime] in
@[reducible] noncomputable def ec73929_4268_1_49 :
    Real :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.true ec73929_4268_1_35

omit g [Fact p.Prime] in
@[reducible] noncomputable def ec73929_4268_1_63 :
    Real :=
  OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.add ec73929_4268_1_39 ec73929_4268_1_16

omit g [Fact p.Prime] in
theorem ec73929_4268_1_68 :
    ∀ (B : Real), And (@LT.lt.{0} Real Real.instLT (@OfNat.ofNat.{0} Real (nat_lit 0) (@Zero.toOfNat0.{0} Real Real.instZero)) B → @LT.lt.{0} Real Real.instLT (@OfNat.ofNat.{0} Real (nat_lit 0) (@Zero.toOfNat0.{0} Real Real.instZero)) (@HPow.hPow.{0, 0, 0} Real Nat Real (@instHPow.{0, 0} Real Nat (@NPow.toPow.{0} Real (@Monoid.toNPow.{0} Real Real.instMonoid))) B ec73929_4268_1_30)) (And (@Eq.{1} Real (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.true (@HPow.hPow.{0, 0, 0} Real Nat Real (@instHPow.{0, 0} Real Nat (@NPow.toPow.{0} Real (@Monoid.toNPow.{0} Real Real.instMonoid))) B ec73929_4268_1_30)) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale ec73929_4268_1_30 (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.true B))) (@LE.le.{0} Real Real.instLE (@OfNat.ofNat.{0} Real (nat_lit 0) (@Zero.toOfNat0.{0} Real Real.instZero)) B → @LE.le.{0} Real Real.instLE B (@OfNat.ofNat.{0} Real (nat_lit 0) (@Zero.toOfNat0.{0} Real Real.instZero)) → @Eq.{1} Real (@HPow.hPow.{0, 0, 0} Real Nat Real (@instHPow.{0, 0} Real Nat (@NPow.toPow.{0} Real (@Monoid.toNPow.{0} Real Real.instMonoid))) B ec73929_4268_1_30) (@OfNat.ofNat.{0} Real (nat_lit 0) (@Zero.toOfNat0.{0} Real Real.instZero)))) :=
  fun (B : Real) ↦ (ec73929_4268_1_0 B ec73929_4268_1_30 (@Eq.refl.{1} Bool Bool.true)).2

omit g [Fact p.Prime] in
theorem ec73929_4268_1_69 :
    ∀ (B : Real), And (@LT.lt.{0} Real Real.instLT (@OfNat.ofNat.{0} Real (nat_lit 0) (@Zero.toOfNat0.{0} Real Real.instZero)) B → @LT.lt.{0} Real Real.instLT (@OfNat.ofNat.{0} Real (nat_lit 0) (@Zero.toOfNat0.{0} Real Real.instZero)) (@HPow.hPow.{0, 0, 0} Real Nat Real (@instHPow.{0, 0} Real Nat (@NPow.toPow.{0} Real (@Monoid.toNPow.{0} Real Real.instMonoid))) B ec73929_4268_1_32)) (And (@Eq.{1} Real (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.true (@HPow.hPow.{0, 0, 0} Real Nat Real (@instHPow.{0, 0} Real Nat (@NPow.toPow.{0} Real (@Monoid.toNPow.{0} Real Real.instMonoid))) B ec73929_4268_1_32)) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale ec73929_4268_1_32 (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.true B))) (@LE.le.{0} Real Real.instLE (@OfNat.ofNat.{0} Real (nat_lit 0) (@Zero.toOfNat0.{0} Real Real.instZero)) B → @LE.le.{0} Real Real.instLE B (@OfNat.ofNat.{0} Real (nat_lit 0) (@Zero.toOfNat0.{0} Real Real.instZero)) → @Eq.{1} Real (@HPow.hPow.{0, 0, 0} Real Nat Real (@instHPow.{0, 0} Real Nat (@NPow.toPow.{0} Real (@Monoid.toNPow.{0} Real Real.instMonoid))) B ec73929_4268_1_32) (@OfNat.ofNat.{0} Real (nat_lit 0) (@Zero.toOfNat0.{0} Real Real.instZero)))) :=
  fun (B : Real) ↦ (ec73929_4268_1_0 B ec73929_4268_1_32 (@Eq.refl.{1} Bool Bool.true)).2

omit g [Fact p.Prime] in
theorem ec73929_4268_1_74 :
    @Eq.{1} Real (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.Scale.K Bool.true (nat_lit 10000000000) (@OfNat.ofNat.{0} Nat (nat_lit 1) (instOfNatNat (nat_lit 1)))) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.add (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale (nat_lit 10) (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.Scale.K Bool.true (nat_lit 2) (@OfNat.ofNat.{0} Nat (nat_lit 1) (instOfNatNat (nat_lit 1))))) (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.Scale.K Bool.true (nat_lit 9765625) (@OfNat.ofNat.{0} Nat (nat_lit 1) (instOfNatNat (nat_lit 1))))) :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Rules.Scale.Kproduct Bool.true (nat_lit 10000000000) (nat_lit 10) (nat_lit 2) (nat_lit 9765625) (@Eq.refl.{1} Bool Bool.true) (@Eq.refl.{1} Bool Bool.true)

omit g [Fact p.Prime] in
theorem ec73929_4268_1_77 :
    ∀ (B : Real), @Eq.{1} Real (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.true (@HPow.hPow.{0, 0, 0} Real Nat Real (@instHPow.{0, 0} Real Nat (@NPow.toPow.{0} Real (@Monoid.toNPow.{0} Real Real.instMonoid))) B ec73929_4268_1_30)) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale ec73929_4268_1_30 (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.true B)) :=
  fun (B : Real) ↦ (ec73929_4268_1_68 B).2.1

omit g [Fact p.Prime] in
theorem ec73929_4268_1_85 :
    ∀ (B K H : Real), OAI.NumberTheory.EffectiveVojta.Jacobian.Gluing.Scale B K H → @LT.lt.{0} Real Real.instLT OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.zero K :=
  fun (B K H : Real) (g : OAI.NumberTheory.EffectiveVojta.Jacobian.Gluing.Scale B K H) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.chainSW OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.zero ec73929_4268_1_35 K OAI.NumberTheory.Transcendence.Arith.Scl.Rules.one_rule (ec73929_4268_1_23 B K H g)

omit g [Fact p.Prime] in
@[reducible] noncomputable def ec73929_4268_1_88 :
    Real → Real :=
  fun (B : Real) ↦ ec73929_4268_1_20 (@instHMul.{0} Real (@MulOne.toMul.{0} Real (@MulOneClass.toMulOne.{0} Real (@Monoid.toMulOneClass.{0} Real Real.instMonoid)))) B B

omit g [Fact p.Prime] in
@[reducible] noncomputable def ec73929_4268_1_105 :
    Real :=
  @OfNat.ofNat.{0} Real (nat_lit 2) (@instOfNatAtLeastTwo.{0} Real (nat_lit 2) Real.instNatCast (@Nat.instAtLeastTwoHAddOfNat (@OfNat.ofNat.{0} Nat (nat_lit 1) (instOfNatNat (nat_lit 1))) (@Nat.instNeZeroSucc (@OfNat.ofNat.{0} Nat (nat_lit 0) (instOfNatNat (nat_lit 0))))))

omit g [Fact p.Prime] in
@[reducible] noncomputable def ec73929_4268_1_108 :
    Real → Real :=
  fun (B : Real) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.true (ec73929_4268_1_98 B)

omit g [Fact p.Prime] in
@[reducible] noncomputable def ec73929_4268_1_109 :
    Real → Real :=
  fun (B : Real) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.true (ec73929_4268_1_97 B)

omit g [Fact p.Prime] in
@[reducible] noncomputable def ec73929_4268_1_111 :
    Real :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.true ec73929_4268_1_105

omit g [Fact p.Prime] in
@[reducible] noncomputable def ec73929_4268_1_117 :
    Real :=
  @Inv.inv.{0} Real Real.instInv ec73929_4268_1_105

omit g [Fact p.Prime] in
@[reducible] noncomputable def ec73929_4268_1_119 :
    Real :=
  OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale (nat_lit 594) ec73929_4268_1_111

omit g [Fact p.Prime] in
@[reducible] noncomputable def ec73929_4268_1_120 :
    Real :=
  OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale (nat_lit 2) ec73929_4268_1_111

omit g [Fact p.Prime] in
@[reducible] noncomputable def ec73929_4268_1_123 :
    Real → Real → Real :=
  fun (B K : Real) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.add (ec73929_4268_1_15 K) (ec73929_4268_1_108 B)

omit g [Fact p.Prime] in
@[reducible] noncomputable def ec73929_4268_1_133 :
    Real → Real → Real :=
  fun (B K : Real) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale (nat_lit 4) (ec73929_4268_1_129 B K)

omit g [Fact p.Prime] in
@[reducible] noncomputable def ec73929_4268_1_134 :
    Real → Real → Real :=
  fun (B K : Real) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.true (ec73929_4268_1_127 B K)

omit g [Fact p.Prime] in
@[reducible] noncomputable def ec73929_4268_1_136 :
    Real → Real → Real :=
  fun (B K : Real) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.true (ec73929_4268_1_129 B K)

omit g [Fact p.Prime] in
theorem ec73929_4268_1_150 :
    @Eq.{1} Real (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.Scale.coeff (@HAdd.hAdd.{0, 0, 0} Nat Nat Nat (@instHAdd.{0} Nat instAddNat) (nat_lit 0) (@OfNat.ofNat.{0} Nat (nat_lit 1) (instOfNatNat (nat_lit 1)))) ec73929_4268_1_111) (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.sgn Bool.false (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.Scale.coeff (nat_lit 1) ec73929_4268_1_35)) :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Rules.Scale.linear ec73929_4268_1_111 ec73929_4268_1_35 Bool.false (nat_lit 1) (nat_lit 0) OAI.NumberTheory.Transcendence.Arith.Scl.Rules.Scale.logTwo

omit g [Fact p.Prime] in
@[reducible] noncomputable def ec73929_4268_1_176 :
    Real :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.true ec73929_4268_1_168

omit g [Fact p.Prime] in
@[reducible] noncomputable def ec73929_4268_1_200 :
    Real → Real :=
  fun (B : Real) ↦ ec73929_4268_1_54 (ec73929_4268_1_97 B) ec73929_4268_1_105

omit g [Fact p.Prime] in
@[reducible] noncomputable def ec73929_4268_1_216 :
    Real → Real → Real :=
  fun (B K : Real) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.add (ec73929_4268_1_136 B K) ec73929_4268_1_120

omit g [Fact p.Prime] in
@[reducible] noncomputable def ec73929_4268_1_221 :
    Real → Real → Real :=
  fun (B K : Real) ↦ ec73929_4268_1_54 (ec73929_4268_1_127 B K) ec73929_4268_1_105

omit g [Fact p.Prime] in
@[reducible] noncomputable def ec73929_4268_1_223 :
    Real → Real → Real :=
  fun (B K : Real) ↦ ec73929_4268_1_45 (ec73929_4268_1_127 B K) ec73929_4268_1_117

omit g [Fact p.Prime] in
@[reducible] noncomputable def ec73929_4268_1_493 :
    Real → Real → Real :=
  fun (B K : Real) ↦ ec73929_4268_1_127 B K

omit g [Fact p.Prime] in
@[reducible] noncomputable def ec73929_4268_1_496 :
    Real → Real → Real :=
  fun (B K : Real) ↦ ec73929_4268_1_223 B K

omit g [Fact p.Prime] in
@[reducible] noncomputable def ec73929_4268_1_497 :
    Real → Real → Real :=
  fun (B K : Real) ↦ ec73929_4268_1_129 B K

omit g [Fact p.Prime] in
@[reducible] noncomputable def ec73929_4268_1_500 :
    Real → Real → Real :=
  fun (B K : Real) ↦ ec73929_4268_1_160 B K

omit g [Fact p.Prime] in
@[reducible] noncomputable def ec73929_4665_1_6 :
    Real → Real :=
  fun (B : Real) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.true B

omit g [Fact p.Prime] in
@[reducible] noncomputable def ec73929_4665_1_9 :
    Real :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Rules.Scale.K Bool.true (nat_lit 2) (nat_lit 1)

omit g [Fact p.Prime] in
@[reducible] noncomputable def ec73929_4665_1_10 :
    Real :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Rules.Scale.K Bool.true (nat_lit 5) (nat_lit 1)

omit g [Fact p.Prime] in
@[reducible] noncomputable def ec73929_4665_1_11 :
    Real :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Rules.Scale.K Bool.true (nat_lit 9765625) (nat_lit 1)

omit g [Fact p.Prime] in
@[reducible] noncomputable def ec73929_4665_1_12 :
    Real :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Rules.Scale.K Bool.true (nat_lit 10000000000) (nat_lit 1)

omit g [Fact p.Prime] in
@[reducible] noncomputable def ec73929_4665_1_13 :
    Real :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Rules.Scale.K Bool.true (nat_lit 1) (nat_lit 2)

omit g [Fact p.Prime] in
theorem ec73929_4665_1_20 :
    ∀ (B K H : Real), OAI.NumberTheory.EffectiveVojta.Jacobian.Gluing.Scale B K H → @LE.le.{0} Real Real.instLE (@HPow.hPow.{0, 0, 0} Real Nat Real (@instHPow.{0, 0} Real Nat (@NPow.toPow.{0} Real (@Monoid.toNPow.{0} Real Real.instMonoid))) (@OfNat.ofNat.{0} Real (nat_lit 10) (@instOfNatAtLeastTwo.{0} Real (nat_lit 10) Real.instNatCast (@Nat.instAtLeastTwoHAddOfNat (@OfNat.ofNat.{0} Nat (nat_lit 9) (instOfNatNat (nat_lit 9))) (@Nat.instNeZeroSucc (@OfNat.ofNat.{0} Nat (nat_lit 8) (instOfNatNat (nat_lit 8))))))) (@OfNat.ofNat.{0} Nat (nat_lit 10) (instOfNatNat (nat_lit 10)))) B :=
  fun (B K H : Real) (g : OAI.NumberTheory.EffectiveVojta.Jacobian.Gluing.Scale B K H) ↦ @OAI.NumberTheory.EffectiveVojta.Jacobian.Gluing.Scale.hB B K H g

omit g [Fact p.Prime] in
@[reducible] noncomputable def ec73929_4665_1_26 :
    Real :=
  OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale (nat_lit 10) ec73929_4665_1_9

omit g [Fact p.Prime] in
theorem ec73929_4665_1_48 :
    ∀ (B : Real), And (@LT.lt.{0} Real Real.instLT (@OfNat.ofNat.{0} Real (nat_lit 0) (@Zero.toOfNat0.{0} Real Real.instZero)) B → @LT.lt.{0} Real Real.instLT (@OfNat.ofNat.{0} Real (nat_lit 0) (@Zero.toOfNat0.{0} Real Real.instZero)) (@HPow.hPow.{0, 0, 0} Real Nat Real (@instHPow.{0, 0} Real Nat (@NPow.toPow.{0} Real (@Monoid.toNPow.{0} Real Real.instMonoid))) B ec73929_4665_1_19)) (And (@Eq.{1} Real (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.true (@HPow.hPow.{0, 0, 0} Real Nat Real (@instHPow.{0, 0} Real Nat (@NPow.toPow.{0} Real (@Monoid.toNPow.{0} Real Real.instMonoid))) B ec73929_4665_1_19)) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale ec73929_4665_1_19 (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.true B))) (@LE.le.{0} Real Real.instLE (@OfNat.ofNat.{0} Real (nat_lit 0) (@Zero.toOfNat0.{0} Real Real.instZero)) B → @LE.le.{0} Real Real.instLE B (@OfNat.ofNat.{0} Real (nat_lit 0) (@Zero.toOfNat0.{0} Real Real.instZero)) → @Eq.{1} Real (@HPow.hPow.{0, 0, 0} Real Nat Real (@instHPow.{0, 0} Real Nat (@NPow.toPow.{0} Real (@Monoid.toNPow.{0} Real Real.instMonoid))) B ec73929_4665_1_19) (@OfNat.ofNat.{0} Real (nat_lit 0) (@Zero.toOfNat0.{0} Real Real.instZero)))) :=
  fun (B : Real) ↦ (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.npowLit Bool.true B ec73929_4665_1_19 (@Eq.refl.{1} Bool Bool.true)).2

omit g [Fact p.Prime] in
@[reducible] noncomputable def ec73929_4665_1_61 :
    Real :=
  @OfNat.ofNat.{0} Real (nat_lit 2) (@instOfNatAtLeastTwo.{0} Real (nat_lit 2) Real.instNatCast (@Nat.instAtLeastTwoHAddOfNat (@OfNat.ofNat.{0} Nat (nat_lit 1) (instOfNatNat (nat_lit 1))) (@Nat.instNeZeroSucc (@OfNat.ofNat.{0} Nat (nat_lit 0) (instOfNatNat (nat_lit 0))))))

omit g [Fact p.Prime] in
@[reducible] noncomputable def ec73929_4665_1_62 :
    Real → Real :=
  fun (B : Real) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.true (ec73929_4665_1_55 B)

omit g [Fact p.Prime] in
@[reducible] noncomputable def ec73929_4665_1_65 :
    Real :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.true ec73929_4665_1_61

omit g [Fact p.Prime] in
@[reducible] noncomputable def ec73929_4665_1_67 :
    Real :=
  @Inv.inv.{0} Real Real.instInv ec73929_4665_1_61

omit g [Fact p.Prime] in
@[reducible] noncomputable def ec73929_4665_1_95 :
    Real :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.true ec73929_4665_1_92

omit g [Fact p.Prime] in
@[reducible] noncomputable def ec73929_4665_1_106 :
    Real → Real :=
  fun (B : Real) ↦ @HDiv.hDiv.{0, 0, 0} Real Real Real (@instHDiv.{0} Real (@DivInvMonoid.toDiv.{0} Real Real.instDivInvMonoid)) (ec73929_4665_1_55 B) ec73929_4665_1_61

omit g [Fact p.Prime] in
@[reducible] noncomputable def ec73929_4665_1_107 :
    Real → Real :=
  fun (B : Real) ↦ ec73929_4665_1_27 (ec73929_4665_1_55 B) ec73929_4665_1_67

omit g [Fact p.Prime] in
@[reducible] noncomputable def ec73929_4665_1_109 :
    Real → Real :=
  fun (B : Real) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.true (ec73929_4665_1_107 B)

end

omit g [Fact p.Prime] in
@[reducible] noncomputable def ec73929_4902_1_9 :
    Real → Real :=
  fun (B : Real) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.false B

omit g [Fact p.Prime] in
@[reducible] noncomputable def ec73929_4902_1_47 :
    Real → Real :=
  fun (K : Real) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.false K

omit g [Fact p.Prime] in
@[reducible] noncomputable def ec73929_4902_1_58 :
    Real :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Rules.Scale.K Bool.false (nat_lit 2) (nat_lit 1)

omit g [Fact p.Prime] in
@[reducible] noncomputable def ec73929_4902_1_61 :
    Real :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Rules.Scale.K Bool.false (nat_lit 9765625) (nat_lit 1)

omit g [Fact p.Prime] in
@[reducible] noncomputable def ec73929_4902_1_63 :
    Real :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Rules.Scale.K Bool.false (nat_lit 10000000000) (nat_lit 1)

omit g [Fact p.Prime] in
@[reducible] noncomputable def ec73929_4902_1_64 :
    Real → Real :=
  fun (B : Real) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.false (Real.exp B)

omit g [Fact p.Prime] in
theorem ec73929_4902_1_65 :
    ∀ (B : Real) (a₂ : Nat) {a₃ b : Real}, @Eq.{1} Real (@Neg.neg.{0} Real (@NegZeroClass.toNeg.{0} Real (@SubNegZeroMonoid.toNegZeroClass.{0} Real (@SubtractionMonoid.toSubNegZeroMonoid.{0} Real (@SubtractionCommMonoid.toSubtractionMonoid.{0} Real (@AddCommGroup.toDivisionAddCommMonoid.{0} Real (@Ring.toAddCommGroup.{0} Real (@CommRing.toRing.{0} Real Real.commRing))))))) a₃) b → @Eq.{1} Real (@Neg.neg.{0} Real (@NegZeroClass.toNeg.{0} Real (@SubNegZeroMonoid.toNegZeroClass.{0} Real (@SubtractionMonoid.toSubNegZeroMonoid.{0} Real (@SubtractionCommMonoid.toSubtractionMonoid.{0} Real (@AddCommGroup.toDivisionAddCommMonoid.{0} Real (@Ring.toAddCommGroup.{0} Real (@CommRing.toRing.{0} Real Real.commRing))))))) (@HMul.hMul.{0, 0, 0} Real Real Real (@instHMul.{0} Real (@Distrib.toMul.{0} Real (@instDistribOfSemiring.{0} Real (@CommSemiring.toSemiring.{0} Real (@CommRing.toCommSemiring.{0} Real Real.commRing))))) (@HPow.hPow.{0, 0, 0} Real Nat Real (@instHPow.{0, 0} Real Nat (@NPow.toPow.{0} Real (@Monoid.toNPow.{0} Real (@Semiring.toMonoid.{0} Real (@CommSemiring.toSemiring.{0} Real (@CommRing.toCommSemiring.{0} Real Real.commRing)))))) B a₂) a₃)) (@HMul.hMul.{0, 0, 0} Real Real Real (@instHMul.{0} Real (@Distrib.toMul.{0} Real (@instDistribOfSemiring.{0} Real (@CommSemiring.toSemiring.{0} Real (@CommRing.toCommSemiring.{0} Real Real.commRing))))) (@HPow.hPow.{0, 0, 0} Real Nat Real (@instHPow.{0, 0} Real Nat (@NPow.toPow.{0} Real (@Monoid.toNPow.{0} Real (@Semiring.toMonoid.{0} Real (@CommSemiring.toSemiring.{0} Real (@CommRing.toCommSemiring.{0} Real Real.commRing)))))) B a₂) b) :=
  fun (B : Real) ↦ ec73929_4902_1_31 B

omit g [Fact p.Prime] in
@[reducible] noncomputable def ec73929_4902_1_66 :
    Real → Real :=
  fun (B : Real) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg (ec73929_4902_1_9 B)

omit g [Fact p.Prime] in
@[reducible] noncomputable def ec73929_4902_1_71 :
    Real → Real → Real :=
  fun (K : Real) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.add (ec73929_4902_1_47 K)

omit g [Fact p.Prime] in
@[reducible] noncomputable def ec73929_4902_1_72 :
    Real :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Rules.Scale.K Bool.false (nat_lit 5) (nat_lit 1)

omit g [Fact p.Prime] in
theorem ec73929_4902_1_78 :
    ∀ (B K H : Real), OAI.NumberTheory.EffectiveVojta.Jacobian.Gluing.Scale B K H → @LE.le.{0} Real Real.instLE (@HPow.hPow.{0, 0, 0} Real Nat Real (@instHPow.{0, 0} Real Nat (@NPow.toPow.{0} Real (@Monoid.toNPow.{0} Real Real.instMonoid))) (@OfNat.ofNat.{0} Real (nat_lit 10) (@instOfNatAtLeastTwo.{0} Real (nat_lit 10) Real.instNatCast (@Nat.instAtLeastTwoHAddOfNat (@OfNat.ofNat.{0} Nat (nat_lit 9) (instOfNatNat (nat_lit 9))) (@Nat.instNeZeroSucc (@OfNat.ofNat.{0} Nat (nat_lit 8) (instOfNatNat (nat_lit 8))))))) (@OfNat.ofNat.{0} Nat (nat_lit 10) (instOfNatNat (nat_lit 10)))) B :=
  fun (B K H : Real) (g : OAI.NumberTheory.EffectiveVojta.Jacobian.Gluing.Scale B K H) ↦ @OAI.NumberTheory.EffectiveVojta.Jacobian.Gluing.Scale.hB B K H g

omit g [Fact p.Prime] in
theorem ec73929_4902_1_89 :
    ∀ (B K H : Real), OAI.NumberTheory.EffectiveVojta.Jacobian.Gluing.Scale B K H → @LE.le.{0} Real Real.instLE (Real.exp B) K :=
  fun (B K H : Real) (g : OAI.NumberTheory.EffectiveVojta.Jacobian.Gluing.Scale B K H) ↦ @OAI.NumberTheory.EffectiveVojta.Jacobian.Gluing.Scale.expB B K H g

omit g [Fact p.Prime] in
@[reducible] noncomputable def ec73929_4902_1_94 :
    Real → Real :=
  fun (B : Real) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale (nat_lit 3) (ec73929_4902_1_9 B)

omit g [Fact p.Prime] in
@[reducible] noncomputable def ec73929_4902_1_96 :
    Real → Real :=
  fun (B : Real) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale (nat_lit 65536) (ec73929_4902_1_9 B)

omit g [Fact p.Prime] in
@[reducible] noncomputable def ec73929_4902_1_98 :
    Real → Real :=
  fun (B : Real) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale (nat_lit 256) (ec73929_4902_1_9 B)

omit g [Fact p.Prime] in
@[reducible] noncomputable def ec73929_4902_1_104 :
    Real :=
  OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale (nat_lit 100) ec73929_4902_1_58

omit g [Fact p.Prime] in
@[reducible] noncomputable def ec73929_4902_1_106 :
    Real :=
  OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale (nat_lit 256) ec73929_4902_1_63

omit g [Fact p.Prime] in
@[reducible] noncomputable def ec73929_4902_1_108 :
    Real :=
  OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale (nat_lit 1280) ec73929_4902_1_61

omit g [Fact p.Prime] in
@[reducible] noncomputable def ec73929_4902_1_109 :
    Real :=
  OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale (nat_lit 12800) ec73929_4902_1_72

omit g [Fact p.Prime] in
@[reducible] noncomputable def ec73929_4902_1_110 :
    Real :=
  OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale (nat_lit 256) ec73929_4902_1_72

omit g [Fact p.Prime] in
@[reducible] noncomputable def ec73929_4902_1_113 :
    Real :=
  OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale (nat_lit 10) ec73929_4902_1_72

omit g [Fact p.Prime] in
@[reducible] noncomputable def ec73929_4902_1_114 :
    Real :=
  OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale (nat_lit 10) ec73929_4902_1_58

omit g [Fact p.Prime] in
@[reducible] noncomputable def ec73929_4902_1_115 :
    Real → Real :=
  fun (B : Real) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.false (ec73929_4902_1_67 B)

omit g [Fact p.Prime] in
@[reducible] noncomputable def ec73929_4902_1_139 :
    Real :=
  OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale (nat_lit 69) ec73929_4902_1_107

omit g [Fact p.Prime] in
@[reducible] noncomputable def ec73929_4902_1_140 :
    Real :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.false ec73929_4902_1_107

omit g [Fact p.Prime] in
@[reducible] noncomputable def ec73929_4902_1_142 :
    Real :=
  OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale (nat_lit 7) ec73929_4902_1_107

omit g [Fact p.Prime] in
@[reducible] noncomputable def ec73929_4902_1_143 :
    Real :=
  OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale (nat_lit 18446744073709551616) ec73929_4902_1_107

omit g [Fact p.Prime] in
@[reducible] noncomputable def ec73929_4902_1_145 :
    Real :=
  OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale (nat_lit 17595) ec73929_4902_1_107

omit g [Fact p.Prime] in
@[reducible] noncomputable def ec73929_4902_1_146 :
    Real :=
  OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale (nat_lit 1048576) ec73929_4902_1_107

omit g [Fact p.Prime] in
@[reducible] noncomputable def ec73929_4902_1_154 :
    Real :=
  OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale (nat_lit 70) ec73929_4902_1_107

omit g [Fact p.Prime] in
@[reducible] noncomputable def ec73929_4902_1_158 :
    Real :=
  OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale (nat_lit 5865) ec73929_4902_1_107

omit g [Fact p.Prime] in
@[reducible] noncomputable def ec73929_4902_1_160 :
    Real :=
  OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale (nat_lit 10000000000) ec73929_4902_1_107

omit g [Fact p.Prime] in
@[reducible] noncomputable def ec73929_4902_1_161 :
    Real :=
  OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale (nat_lit 20493) ec73929_4902_1_107

omit g [Fact p.Prime] in
@[reducible] noncomputable def ec73929_4902_1_200 :
    Real → Real :=
  fun (B : Real) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.add B ec73929_4902_1_146

omit g [Fact p.Prime] in
@[reducible] noncomputable def ec73929_4902_1_201 :
    Real → Real → Real :=
  fun (B K : Real) ↦ ec73929_4902_1_71 K (ec73929_4902_1_115 B)

omit g [Fact p.Prime] in
@[reducible] noncomputable def ec73929_4902_1_236 :
    Real :=
  OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.add ec73929_4902_1_114 ec73929_4902_1_61

omit g [Fact p.Prime] in
theorem ec73929_4902_1_241 :
    ∀ (B : Real), And (@LT.lt.{0} Real Real.instLT (@OfNat.ofNat.{0} Real (nat_lit 0) (@Zero.toOfNat0.{0} Real Real.instZero)) B → @LT.lt.{0} Real Real.instLT (@OfNat.ofNat.{0} Real (nat_lit 0) (@Zero.toOfNat0.{0} Real Real.instZero)) (@HPow.hPow.{0, 0, 0} Real Nat Real (@instHPow.{0, 0} Real Nat (@NPow.toPow.{0} Real (@Monoid.toNPow.{0} Real Real.instMonoid))) B ec73929_4902_1_73)) (And (@Eq.{1} Real (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.false (@HPow.hPow.{0, 0, 0} Real Nat Real (@instHPow.{0, 0} Real Nat (@NPow.toPow.{0} Real (@Monoid.toNPow.{0} Real Real.instMonoid))) B ec73929_4902_1_73)) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale ec73929_4902_1_73 (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.false B))) (@LE.le.{0} Real Real.instLE (@OfNat.ofNat.{0} Real (nat_lit 0) (@Zero.toOfNat0.{0} Real Real.instZero)) B → @LE.le.{0} Real Real.instLE B (@OfNat.ofNat.{0} Real (nat_lit 0) (@Zero.toOfNat0.{0} Real Real.instZero)) → @Eq.{1} Real (@HPow.hPow.{0, 0, 0} Real Nat Real (@instHPow.{0, 0} Real Nat (@NPow.toPow.{0} Real (@Monoid.toNPow.{0} Real Real.instMonoid))) B ec73929_4902_1_73) (@OfNat.ofNat.{0} Real (nat_lit 0) (@Zero.toOfNat0.{0} Real Real.instZero)))) :=
  fun (B : Real) ↦ (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.npowLit Bool.false B ec73929_4902_1_73 (@Eq.refl.{1} Bool Bool.true)).2

omit g [Fact p.Prime] in
@[reducible] noncomputable def ec73929_4902_1_242 :
    Real → Real → Real :=
  fun (B K : Real) ↦ ec73929_4902_1_159 K (ec73929_4902_1_67 B)

omit g [Fact p.Prime] in
theorem ec73929_4902_1_251 :
    @Eq.{1} Real (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.Scale.K Bool.false (nat_lit 10000000000) (@OfNat.ofNat.{0} Nat (nat_lit 1) (instOfNatNat (nat_lit 1)))) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.add (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale (nat_lit 10) (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.Scale.K Bool.false (nat_lit 2) (@OfNat.ofNat.{0} Nat (nat_lit 1) (instOfNatNat (nat_lit 1))))) (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.Scale.K Bool.false (nat_lit 9765625) (@OfNat.ofNat.{0} Nat (nat_lit 1) (instOfNatNat (nat_lit 1))))) :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Rules.Scale.Kproduct Bool.false (nat_lit 10000000000) (nat_lit 10) (nat_lit 2) (nat_lit 9765625) (@Eq.refl.{1} Bool Bool.true) (@Eq.refl.{1} Bool Bool.true)

omit g [Fact p.Prime] in
theorem ec73929_4902_1_253 :
    ∀ (B : Real), @Eq.{1} Real (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.false (@HPow.hPow.{0, 0, 0} Real Nat Real (@instHPow.{0, 0} Real Nat (@NPow.toPow.{0} Real (@Monoid.toNPow.{0} Real Real.instMonoid))) B ec73929_4902_1_73)) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale ec73929_4902_1_73 (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.false B)) :=
  fun (B : Real) ↦ (ec73929_4902_1_241 B).2.1

omit g [Fact p.Prime] in
@[reducible] noncomputable def ec73929_4902_1_290 :
    Real → Real → Real :=
  fun (B K : Real) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.false (ec73929_4902_1_242 B K)

omit g [Fact p.Prime] in
@[reducible] noncomputable def ec73929_4902_1_311 :
    Real :=
  ec73929_4902_1_14 (@Zero.toOfNat0.{0} Real (@NegZeroClass.toZero.{0} Real (@SubNegZeroMonoid.toNegZeroClass.{0} Real (@SubtractionMonoid.toSubNegZeroMonoid.{0} Real (@SubtractionCommMonoid.toSubtractionMonoid.{0} Real (@AddCommGroup.toDivisionAddCommMonoid.{0} Real Real.instAddCommGroup))))))

omit g [Fact p.Prime] in
@[reducible] noncomputable def ec73929_4902_1_339 :
    Real :=
  @OfNat.ofNat.{0} Real (nat_lit 10) (@instOfNatAtLeastTwo.{0} Real (nat_lit 10) Real.instNatCast (@Nat.instAtLeastTwoHAddOfNat (@OfNat.ofNat.{0} Nat (nat_lit 9) (instOfNatNat (nat_lit 9))) (@Nat.instNeZeroSucc (@OfNat.ofNat.{0} Nat (nat_lit 8) (instOfNatNat (nat_lit 8))))))

omit g [Fact p.Prime] in
@[reducible] noncomputable def ec73929_4902_1_344 :
    Real → Real :=
  fun (B : Real) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale (nat_lit 4) (ec73929_4902_1_329 B)

omit g [Fact p.Prime] in
@[reducible] noncomputable def ec73929_4902_1_345 :
    Real → Real :=
  fun (B : Real) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.false (ec73929_4902_1_329 B)

omit g [Fact p.Prime] in
@[reducible] noncomputable def ec73929_4902_1_352 :
    Real :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.false (@OfNat.ofNat.{0} Real (nat_lit 2) (@instOfNatAtLeastTwo.{0} Real (nat_lit 2) Real.instNatCast (@Nat.instAtLeastTwoHAddOfNat ec73929_4902_1_102 (@Nat.instNeZeroSucc ec73929_4902_1_99))))

omit g [Fact p.Prime] in
@[reducible] noncomputable def ec73929_4902_1_355 :
    Real → Real :=
  fun (B : Real) ↦ ec73929_4902_1_39 (ec73929_4902_1_329 B)

omit g [Fact p.Prime] in
@[reducible] noncomputable def ec73929_4902_1_358 :
    Real → Real :=
  fun (B : Real) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale (nat_lit 256) (ec73929_4902_1_345 B)

omit g [Fact p.Prime] in
@[reducible] noncomputable def ec73929_4902_1_362 :
    Real → Real :=
  fun (B : Real) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.false (ec73929_4902_1_355 B)

omit g [Fact p.Prime] in
@[reducible] noncomputable def ec73929_4902_1_363 :
    Real :=
  OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale (nat_lit 10) ec73929_4902_1_352

omit g [Fact p.Prime] in
@[reducible] noncomputable def ec73929_4902_1_365 :
    Real :=
  OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale (nat_lit 2) ec73929_4902_1_352

omit g [Fact p.Prime] in
@[reducible] noncomputable def ec73929_4902_1_366 :
    Real :=
  OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale (nat_lit 100) ec73929_4902_1_352

omit g [Fact p.Prime] in
@[reducible] noncomputable def ec73929_4902_1_367 :
    Real :=
  OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale (nat_lit 64) ec73929_4902_1_352

omit g [Fact p.Prime] in
@[reducible] noncomputable def ec73929_4902_1_369 :
    Real :=
  OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale (nat_lit 594) ec73929_4902_1_352

omit g [Fact p.Prime] in
theorem ec73929_4902_1_382 :
    ∀ (x : Real) (e : Nat), @Mathlib.Meta.NormNum.IsNat.{0} Real (@AddCommMonoidWithOne.toAddMonoidWithOne.{0} Real (@NonAssocSemiring.toAddCommMonoidWithOne.{0} Real (@Semiring.toNonAssocSemiring.{0} Real (@CommSemiring.toSemiring.{0} Real Real.instCommSemiring)))) (@HAdd.hAdd.{0, 0, 0} Real Real Real (@instHAdd.{0} Real (@Distrib.toAdd.{0} Real (@instDistribOfSemiring.{0} Real (@CommSemiring.toSemiring.{0} Real Real.instCommSemiring)))) ec73929_4902_1_245 ec73929_4902_1_195) (nat_lit 0) → @Mathlib.Meta.NormNum.IsNat.{0} Real (@AddCommMonoidWithOne.toAddMonoidWithOne.{0} Real (@NonAssocSemiring.toAddCommMonoidWithOne.{0} Real (@Semiring.toNonAssocSemiring.{0} Real (@CommSemiring.toSemiring.{0} Real Real.instCommSemiring)))) (@HAdd.hAdd.{0, 0, 0} Real Real Real (@instHAdd.{0} Real (@Distrib.toAdd.{0} Real (@instDistribOfSemiring.{0} Real (@CommSemiring.toSemiring.{0} Real Real.instCommSemiring)))) (@HMul.hMul.{0, 0, 0} Real Real Real (@instHMul.{0} Real (@Distrib.toMul.{0} Real (@instDistribOfSemiring.{0} Real (@CommSemiring.toSemiring.{0} Real Real.instCommSemiring)))) (@HPow.hPow.{0, 0, 0} Real Nat Real (@instHPow.{0, 0} Real Nat (@NPow.toPow.{0} Real (@Monoid.toNPow.{0} Real (@Semiring.toMonoid.{0} Real (@CommSemiring.toSemiring.{0} Real Real.instCommSemiring))))) x e) ec73929_4902_1_245) (@HMul.hMul.{0, 0, 0} Real Real Real (@instHMul.{0} Real (@Distrib.toMul.{0} Real (@instDistribOfSemiring.{0} Real (@CommSemiring.toSemiring.{0} Real Real.instCommSemiring)))) (@HPow.hPow.{0, 0, 0} Real Nat Real (@instHPow.{0, 0} Real Nat (@NPow.toPow.{0} Real (@Monoid.toNPow.{0} Real (@Semiring.toMonoid.{0} Real (@CommSemiring.toSemiring.{0} Real Real.instCommSemiring))))) x e) ec73929_4902_1_195)) (nat_lit 0) :=
  @ec73929_4902_1_42 ec73929_4902_1_245 ec73929_4902_1_195

omit g [Fact p.Prime] in
theorem ec73929_4902_1_394 :
    ∀ (B : Real) (e : Nat), @Mathlib.Meta.NormNum.IsNat.{0} Real (@AddCommMonoidWithOne.toAddMonoidWithOne.{0} Real (@NonAssocSemiring.toAddCommMonoidWithOne.{0} Real (@Semiring.toNonAssocSemiring.{0} Real (@CommSemiring.toSemiring.{0} Real Real.instCommSemiring)))) (@HAdd.hAdd.{0, 0, 0} Real Real Real (@instHAdd.{0} Real (@Distrib.toAdd.{0} Real (@instDistribOfSemiring.{0} Real (@CommSemiring.toSemiring.{0} Real Real.instCommSemiring)))) ec73929_4902_1_245 ec73929_4902_1_195) (nat_lit 0) → @Mathlib.Meta.NormNum.IsNat.{0} Real (@AddCommMonoidWithOne.toAddMonoidWithOne.{0} Real (@NonAssocSemiring.toAddCommMonoidWithOne.{0} Real (@Semiring.toNonAssocSemiring.{0} Real (@CommSemiring.toSemiring.{0} Real Real.instCommSemiring)))) (@HAdd.hAdd.{0, 0, 0} Real Real Real (@instHAdd.{0} Real (@Distrib.toAdd.{0} Real (@instDistribOfSemiring.{0} Real (@CommSemiring.toSemiring.{0} Real Real.instCommSemiring)))) (@HMul.hMul.{0, 0, 0} Real Real Real (@instHMul.{0} Real (@Distrib.toMul.{0} Real (@instDistribOfSemiring.{0} Real (@CommSemiring.toSemiring.{0} Real Real.instCommSemiring)))) (@HPow.hPow.{0, 0, 0} Real Nat Real (@instHPow.{0, 0} Real Nat (@NPow.toPow.{0} Real (@Monoid.toNPow.{0} Real (@Semiring.toMonoid.{0} Real (@CommSemiring.toSemiring.{0} Real Real.instCommSemiring))))) B e) ec73929_4902_1_245) (@HMul.hMul.{0, 0, 0} Real Real Real (@instHMul.{0} Real (@Distrib.toMul.{0} Real (@instDistribOfSemiring.{0} Real (@CommSemiring.toSemiring.{0} Real Real.instCommSemiring)))) (@HPow.hPow.{0, 0, 0} Real Nat Real (@instHPow.{0, 0} Real Nat (@NPow.toPow.{0} Real (@Monoid.toNPow.{0} Real (@Semiring.toMonoid.{0} Real (@CommSemiring.toSemiring.{0} Real Real.instCommSemiring))))) B e) ec73929_4902_1_195)) (nat_lit 0) :=
  fun (B : Real) ↦ ec73929_4902_1_382 B

omit g [Fact p.Prime] in
@[reducible] noncomputable def ec73929_4902_1_424 :
    Real → Real → Real :=
  fun (B K : Real) ↦ ec73929_4902_1_159 K (ec73929_4902_1_355 B)

omit g [Fact p.Prime] in
@[reducible] noncomputable def ec73929_4902_1_433 :
    Real → Real → Real :=
  fun (B K : Real) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.false (ec73929_4902_1_424 B K)

omit g [Fact p.Prime] in
@[reducible] noncomputable def ec73929_4902_1_447 :
    Real :=
  OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.add ec73929_4902_1_140 ec73929_4902_1_367

omit g [Fact p.Prime] in
@[reducible] noncomputable def ec73929_4902_1_478 :
    Real :=
  ec73929_4902_1_250 ec73929_4902_1_339 ec73929_4902_1_76

omit g [Fact p.Prime] in
@[reducible] noncomputable def ec73929_4902_1_493 :
    Real :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.false ec73929_4902_1_478

omit g [Fact p.Prime] in
@[reducible] noncomputable def ec73929_4902_1_503 :
    Real :=
  OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale (nat_lit 256) ec73929_4902_1_493

omit g [Fact p.Prime] in
@[reducible] noncomputable def ec73929_4902_1_533 :
    Real → Real :=
  fun (B : Real) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.add (ec73929_4902_1_345 B) ec73929_4902_1_365

omit g [Fact p.Prime] in
theorem ec73929_4902_1_745 :
    ∀ (B : Real), @Eq.{1} Real (@HAdd.hAdd.{0, 0, 0} Real Real Real (@instHAdd.{0} Real (@Distrib.toAdd.{0} Real (@instDistribOfSemiring.{0} Real (@CommSemiring.toSemiring.{0} Real Real.instCommSemiring)))) (ec73929_4902_1_740 B) (@OfNat.ofNat.{0} Real (nat_lit 0) (@Zero.toOfNat0.{0} Real (@MulZeroClass.toZero.{0} Real (@instMulZeroClassOfSemiring.{0} Real (@CommSemiring.toSemiring.{0} Real Real.instCommSemiring)))))) (ec73929_4902_1_740 B) :=
  fun (B : Real) ↦ ec73929_4902_1_23 (ec73929_4902_1_740 B)

omit g [Fact p.Prime] in
theorem ec73929_4902_1_796 :
    ∀ (B K : Real), @Eq.{1} Real (@HAdd.hAdd.{0, 0, 0} Real Real Real (@instHAdd.{0} Real (@Distrib.toAdd.{0} Real (@instDistribOfSemiring.{0} Real (@CommSemiring.toSemiring.{0} Real Real.instCommSemiring)))) (ec73929_4902_1_788 B K) (@OfNat.ofNat.{0} Real (nat_lit 0) (@Zero.toOfNat0.{0} Real (@MulZeroClass.toZero.{0} Real (@instMulZeroClassOfSemiring.{0} Real (@CommSemiring.toSemiring.{0} Real Real.instCommSemiring)))))) (ec73929_4902_1_788 B K) :=
  fun (B K : Real) ↦ ec73929_4902_1_23 (ec73929_4902_1_788 B K)

omit g [Fact p.Prime] in
theorem ec73929_4902_1_810 :
    @Mathlib.Meta.NormNum.IsNat.{0} Real (@AddGroupWithOne.toAddMonoidWithOne.{0} Real (@Ring.toAddGroupWithOne.{0} Real ec73929_4902_1_118)) (ec73929_4902_1_379 ec73929_4902_1_195) (nat_lit 0) :=
  @ec73929_4902_1_157 (ec73929_4902_1_379 ec73929_4902_1_195) (nat_lit 0) (@ec73929_4902_1_351 ec73929_4902_1_245 ec73929_4902_1_195 (Int.ofNat (nat_lit 1)) (Int.negOfNat (nat_lit 1)) (Int.ofNat (nat_lit 0)) ec73929_4902_1_320 ec73929_4902_1_456 ec73929_4902_1_198 ec73929_4902_1_70)

omit g [Fact p.Prime] in
theorem ec73929_4902_1_1052 :
    ∀ (B K : Real), @Eq.{1} Real (@HAdd.hAdd.{0, 0, 0} Real Real Real (@instHAdd.{0} Real (@Distrib.toAdd.{0} Real (@instDistribOfSemiring.{0} Real (@CommSemiring.toSemiring.{0} Real Real.instCommSemiring)))) (ec73929_4902_1_803 B) (ec73929_4902_1_793 B K)) (ec73929_4902_1_871 B K) → @Eq.{1} Real (@HAdd.hAdd.{0, 0, 0} Real Real Real (@instHAdd.{0} Real (@Distrib.toAdd.{0} Real (@instDistribOfSemiring.{0} Real (@CommSemiring.toSemiring.{0} Real Real.instCommSemiring)))) (ec73929_4902_1_392 B) (ec73929_4902_1_415 B K)) (ec73929_4902_1_871 B K) :=
  fun (B K : Real) ↦ @ec73929_4902_1_20 (ec73929_4902_1_392 B) (ec73929_4902_1_803 B) (ec73929_4902_1_415 B K) (ec73929_4902_1_793 B K) (ec73929_4902_1_871 B K) (@ec73929_4902_1_749 B B (ec73929_4902_1_688 B) (ec73929_4902_1_803 B) (ec73929_4902_1_960 B) (ec73929_4902_1_929 B) (@ec73929_4902_1_700 B ec73929_4902_1_243 (ec73929_4902_1_690 B) (ec73929_4902_1_572 B) (ec73929_4902_1_698 B))) (@ec73929_4902_1_706 K (ec73929_4902_1_329 B) (ec73929_4902_1_690 B) (ec73929_4902_1_793 B K) (ec73929_4902_1_930 K) (ec73929_4902_1_960 B) (@ec73929_4902_1_705 K (ec73929_4902_1_690 B) (ec73929_4902_1_740 B) (ec73929_4902_1_793 B K) (ec73929_4902_1_946 B) (@ec73929_4902_1_651 K (ec73929_4902_1_740 B) (ec73929_4902_1_793 B K) ec73929_4902_1_243 (ec73929_4902_1_793 B K) (@ec73929_4902_1_609 K (ec73929_4902_1_660 B) ec73929_4902_1_243 (ec73929_4902_1_764 B K) ec73929_4902_1_243 (ec73929_4902_1_793 B K) (@ec73929_4902_1_297 (ec73929_4902_1_660 B) (ec73929_4902_1_660 B) K ec73929_4902_1_247 (ec73929_4902_1_832 B)) (ec73929_4902_1_604 K) (ec73929_4902_1_800 B K)) (ec73929_4902_1_747 B) (ec73929_4902_1_800 B K))))

omit g [Fact p.Prime] in
theorem ec73929_4902_1_1060 :
    ∀ (B K : Real), @Eq.{1} Real (@HAdd.hAdd.{0, 0, 0} Real Real Real (@instHAdd.{0} Real (@Distrib.toAdd.{0} Real (@instDistribOfSemiring.{0} Real (@CommSemiring.toSemiring.{0} Real Real.instCommSemiring)))) (ec73929_4902_1_392 B) (ec73929_4902_1_415 B K)) (ec73929_4902_1_871 B K) :=
  fun (B K : Real) ↦ ec73929_4902_1_1052 B K (@ec73929_4902_1_32 (ec73929_4902_1_690 B) (ec73929_4902_1_793 B K) (ec73929_4902_1_831 B K) (ec73929_4902_1_572 B) (@ec73929_4902_1_309 (ec73929_4902_1_793 B K) (ec73929_4902_1_793 B K) (ec73929_4902_1_573 B) (ec73929_4902_1_1 (ec73929_4902_1_793 B K))))

omit g [Fact p.Prime] in
@[reducible] noncomputable def ec73929_4902_1_1154 :
    Real → Real → Real :=
  fun (B K : Real) ↦ ec73929_4902_1_242 B K

omit g [Fact p.Prime] in
@[reducible] noncomputable def ec73929_4902_1_1156 :
    Real → Real → Real :=
  fun (B K : Real) ↦ ec73929_4902_1_637 B K

/-! ## Single correction -/

omit g [Fact p.Prime] in
@[reducible] noncomputable def ec73929_5836_1_137 :
    (p : Nat) → Fact (Nat.Prime p) → Monoid.{0} (ZMod p) :=
  fun (p : Nat) (ec_h0 : Fact (Nat.Prime p)) ↦ ec73929_5836_1_9 p (ec73929_5836_1_122 p ec_h0)

omit g [Fact p.Prime] in
theorem ec73929_5836_1_199 :
    ∀ (B K H : Real), OAI.NumberTheory.EffectiveVojta.Jacobian.Gluing.Scale B K H → @LT.lt.{0} Real (@Preorder.toLT.{0} Real (@PartialOrder.toPreorder.{0} Real Real.partialOrder)) (@OfNat.ofNat.{0} Real (nat_lit 0) (@Zero.toOfNat0.{0} Real (@MulZeroClass.toZero.{0} Real (@MulZeroOneClass.toMulZeroClass.{0} Real (@MonoidWithZero.toMulZeroOneClass.{0} Real (@Semiring.toMonoidWithZero.{0} Real Real.semiring)))))) (@HPow.hPow.{0, 0, 0} Real Nat Real (@instHPow.{0, 0} Real Nat (@NPow.toPow.{0} Real (@Monoid.toNPow.{0} Real (@MonoidWithZero.toMonoid.{0} Real (@Semiring.toMonoidWithZero.{0} Real Real.semiring))))) B ec73929_5836_1_73) :=
  fun (B K H : Real) (g : OAI.NumberTheory.EffectiveVojta.Jacobian.Gluing.Scale B K H) ↦ @pow_pos.{0} Real (@Semiring.toMonoidWithZero.{0} Real Real.semiring) Real.partialOrder B ec73929_5836_1_69 (@IsStrictOrderedRing.toZeroLEOneClass.{0} Real Real.semiring Real.partialOrder Real.instIsStrictOrderedRing) (@OAI.NumberTheory.EffectiveVojta.Jacobian.Gluing.Scale.Bpos B K H g) ec73929_5836_1_73

omit g [Fact p.Prime] in
@[reducible] noncomputable def ec73929_5836_1_300 :
    Real → Real → Real :=
  fun (B K : Real) ↦ ec73929_5836_1_157 (ec73929_5836_1_195 B K) ec73929_5836_1_212

omit g [Fact p.Prime] in
@[reducible] noncomputable def ec73929_5836_1_489 :
    Real → Real → Real :=
  fun (B K : Real) ↦ ec73929_5836_1_300 B K

omit g [Fact p.Prime] in
@[reducible] noncomputable def ec73929_5836_1_490 :
    (p : Nat) → Fact (Nat.Prime p) → ZMod p :=
  fun (p : Nat) (ec_h0 : Fact (Nat.Prime p)) ↦ ec73929_5836_1_189 p ec_h0

omit g [Fact p.Prime] in
@[reducible] noncomputable def ec73929_5836_1_491 :
    (p : Nat) → Fact (Nat.Prime p) → MulZeroClass.{0} (ZMod p) :=
  fun (p : Nat) (ec_h0 : Fact (Nat.Prime p)) ↦ ec73929_5836_1_144 p ec_h0

omit g [Fact p.Prime] in
@[reducible] noncomputable def ec73929_5836_1_492 :
    Real → Real → Real :=
  fun (B K : Real) ↦ ec73929_5836_1_260 B K

omit g [Fact p.Prime] in
@[reducible] noncomputable def ec73929_5836_1_494 :
    Real → Real → Real :=
  fun (B K : Real) ↦ ec73929_5836_1_195 B K

omit g [Fact p.Prime] in
@[reducible] noncomputable def ec73929_5836_1_549 :
    (p : Nat) → Fact (Nat.Prime p) → MulZeroClass.{0} (ZMod p) :=
  fun (p : Nat) (ec_h0 : Fact (Nat.Prime p)) ↦ ec73929_5836_1_491 p ec_h0

omit g [Fact p.Prime] in
@[reducible] noncomputable def ec73929_5836_1_551 :
    (p : Nat) → Fact (Nat.Prime p) → ZMod p → ZMod p → ZMod p :=
  fun (p : Nat) (ec_h0 : Fact (Nat.Prime p)) ↦ ec73929_5836_1_493 p ec_h0

omit g [Fact p.Prime] in
@[reducible] noncomputable def ec73929_5836_1_553 :
    Real → Real → Real :=
  fun (B K : Real) ↦ ec73929_5836_1_492 B K

omit g [Fact p.Prime] in
@[reducible] noncomputable def ec73929_5836_1_554 :
    Real → Real → Real :=
  fun (B K : Real) ↦ ec73929_5836_1_494 B K

omit g [Fact p.Prime] in
@[reducible] noncomputable def ec73929_5836_1_555 :
    Real → Real → Real :=
  fun (B K : Real) ↦ ec73929_5836_1_489 B K

omit g [Fact p.Prime] in
@[reducible] noncomputable def ec73929_5836_1_556 :
    (p : Nat) → Fact (Nat.Prime p) → ZMod p :=
  fun (p : Nat) (ec_h0 : Fact (Nat.Prime p)) ↦ ec73929_5836_1_490 p ec_h0

omit g [Fact p.Prime] in
@[reducible] noncomputable def ec73929_5836_1_614 :
    Real → Real → Real :=
  fun (B K : Real) ↦ ec73929_5836_1_555 B K

omit g [Fact p.Prime] in
@[reducible] noncomputable def ec73929_5836_1_617 :
    Real → Real → Real :=
  fun (B K : Real) ↦ ec73929_5836_1_553 B K

omit g [Fact p.Prime] in
@[reducible] noncomputable def ec73929_5836_1_618 :
    (p : Nat) → Fact (Nat.Prime p) → ZMod p :=
  fun (p : Nat) (ec_h0 : Fact (Nat.Prime p)) ↦ ec73929_5836_1_556 p ec_h0

omit g [Fact p.Prime] in
@[reducible] noncomputable def ec73929_5836_1_619 :
    (p : Nat) → Fact (Nat.Prime p) → ZMod p → ZMod p → ZMod p :=
  fun (p : Nat) (ec_h0 : Fact (Nat.Prime p)) ↦ ec73929_5836_1_551 p ec_h0

omit g [Fact p.Prime] in
@[reducible] noncomputable def ec73929_5836_1_620 :
    Real → Real → Real :=
  fun (B K : Real) ↦ ec73929_5836_1_554 B K

omit g [Fact p.Prime] in
@[reducible] noncomputable def ec73929_5836_1_621 :
    (p : Nat) → Fact (Nat.Prime p) → MulZeroClass.{0} (ZMod p) :=
  fun (p : Nat) (ec_h0 : Fact (Nat.Prime p)) ↦ ec73929_5836_1_549 p ec_h0

omit g [Fact p.Prime] in
@[reducible] noncomputable def ec73929_5836_1_675 :
    Real → Real → Real :=
  fun (B K : Real) ↦ ec73929_5836_1_617 B K

omit g [Fact p.Prime] in
@[reducible] noncomputable def ec73929_5836_1_676 :
    (p : Nat) → Fact (Nat.Prime p) → ZMod p :=
  fun (p : Nat) (ec_h0 : Fact (Nat.Prime p)) ↦ ec73929_5836_1_618 p ec_h0

omit g [Fact p.Prime] in
@[reducible] noncomputable def ec73929_5836_1_678 :
    (p : Nat) → Fact (Nat.Prime p) → MulZeroClass.{0} (ZMod p) :=
  fun (p : Nat) (ec_h0 : Fact (Nat.Prime p)) ↦ ec73929_5836_1_621 p ec_h0

omit g [Fact p.Prime] in
@[reducible] noncomputable def ec73929_5836_1_679 :
    Real → Real → Real :=
  fun (B K : Real) ↦ ec73929_5836_1_620 B K

omit g [Fact p.Prime] in
@[reducible] noncomputable def ec73929_5836_1_681 :
    Real → Real → Real :=
  fun (B K : Real) ↦ ec73929_5836_1_614 B K

omit g [Fact p.Prime] in
@[reducible] noncomputable def ec73929_5836_1_682 :
    (p : Nat) → Fact (Nat.Prime p) → ZMod p → ZMod p → ZMod p :=
  fun (p : Nat) (ec_h0 : Fact (Nat.Prime p)) ↦ ec73929_5836_1_619 p ec_h0

omit g [Fact p.Prime] in
@[reducible] noncomputable def ec73929_5836_1_736 :
    Real → Real → Real :=
  fun (B K : Real) ↦ ec73929_5836_1_681 B K

omit g [Fact p.Prime] in
@[reducible] noncomputable def ec73929_5836_1_738 :
    (p : Nat) → Fact (Nat.Prime p) → ZMod p → ZMod p → ZMod p :=
  fun (p : Nat) (ec_h0 : Fact (Nat.Prime p)) ↦ ec73929_5836_1_682 p ec_h0

omit g [Fact p.Prime] in
@[reducible] noncomputable def ec73929_5836_1_739 :
    (p : Nat) → Fact (Nat.Prime p) → ZMod p :=
  fun (p : Nat) (ec_h0 : Fact (Nat.Prime p)) ↦ ec73929_5836_1_676 p ec_h0

omit g [Fact p.Prime] in
@[reducible] noncomputable def ec73929_5836_1_740 :
    (p : Nat) → Fact (Nat.Prime p) → MulZeroClass.{0} (ZMod p) :=
  fun (p : Nat) (ec_h0 : Fact (Nat.Prime p)) ↦ ec73929_5836_1_678 p ec_h0

omit g [Fact p.Prime] in
@[reducible] noncomputable def ec73929_5836_1_741 :
    Real → Real → Real :=
  fun (B K : Real) ↦ ec73929_5836_1_679 B K

omit g [Fact p.Prime] in
@[reducible] noncomputable def ec73929_5836_1_742 :
    Real → Real → Real :=
  fun (B K : Real) ↦ ec73929_5836_1_675 B K

/-! ## Correcting -/

omit g [Fact p.Prime] in
@[reducible] noncomputable def ec73929_6895_1_62 :
    (p : Nat) → Monoid.{0} (ZMod p) :=
  fun (p : Nat) ↦ ec73929_6895_1_1 p (ec73929_6895_1_55 p)

omit g [Fact p.Prime] in
@[reducible] noncomputable def ec73929_6895_1_78 :
    (p : Nat) → Fact (Nat.Prime p) → Monoid.{0} (ZMod p) :=
  fun (p : Nat) (ec_h0 : Fact (Nat.Prime p)) ↦ ec73929_6895_1_1 p (ec73929_6895_1_71 p ec_h0)

omit g [Fact p.Prime] in
@[reducible] noncomputable def ec73929_6895_1_79 :
    (p : Nat) → Fact (Nat.Prime p) → NonAssocSemiring.{0} (ZMod p) :=
  fun (p : Nat) (ec_h0 : Fact (Nat.Prime p)) ↦ @Semiring.toNonAssocSemiring.{0} (ZMod p) (ec73929_6895_1_71 p ec_h0)

omit g [Fact p.Prime] in
@[reducible] noncomputable def ec73929_6895_1_85 :
    (p : Nat) → MulOne.{0} (ZMod p) :=
  fun (p : Nat) ↦ ec73929_6895_1_5 p (ec73929_6895_1_23 p (ec73929_6895_1_62 p))

omit g [Fact p.Prime] in
@[reducible] noncomputable def ec73929_6895_1_88 :
    (p : Nat) → Fact (Nat.Prime p) → NonUnitalNonAssocSemiring.{0} (ZMod p) :=
  fun (p : Nat) (ec_h0 : Fact (Nat.Prime p)) ↦ @NonAssocSemiring.toNonUnitalNonAssocSemiring.{0} (ZMod p) (ec73929_6895_1_79 p ec_h0)

omit g [Fact p.Prime] in
@[reducible] noncomputable def ec73929_6895_1_101 :
    (p : Nat) → @MonoidHom.{0, 0} (ZMod p) (ZMod p) (ec73929_6895_1_85 p) (ec73929_6895_1_85 p) :=
  fun (p : Nat) ↦ ec73929_6895_1_17 p (ec73929_6895_1_85 p)

omit g [Fact p.Prime] in
@[reducible] noncomputable def ec73929_6895_1_107 :
    (p : Nat) → Fact (Nat.Prime p) → MulOne.{0} (ZMod p) :=
  fun (p : Nat) (ec_h0 : Fact (Nat.Prime p)) ↦ ec73929_6895_1_5 p (ec73929_6895_1_23 p (ec73929_6895_1_78 p ec_h0))

omit g [Fact p.Prime] in
@[reducible] noncomputable def ec73929_6895_1_118 :
    (p : Nat) → (ec_h0 : Fact (Nat.Prime p)) → @MonoidHom.{0, 0} (ZMod p) (ZMod p) (ec73929_6895_1_107 p ec_h0) (ec73929_6895_1_107 p ec_h0) :=
  fun (p : Nat) (ec_h0 : Fact (Nat.Prime p)) ↦ ec73929_6895_1_17 p (ec73929_6895_1_107 p ec_h0)

omit g [Fact p.Prime] in
theorem ec73929_6895_1_124 :
    ∀ (B K H : Real), OAI.NumberTheory.EffectiveVojta.Jacobian.Gluing.Scale B K H → @LT.lt.{0} Real (@Preorder.toLT.{0} Real (@PartialOrder.toPreorder.{0} Real Real.partialOrder)) (@OfNat.ofNat.{0} Real (nat_lit 0) (@Zero.toOfNat0.{0} Real (@MulZeroClass.toZero.{0} Real (@MulZeroOneClass.toMulZeroClass.{0} Real (@MonoidWithZero.toMulZeroOneClass.{0} Real (@Semiring.toMonoidWithZero.{0} Real Real.semiring)))))) (@HPow.hPow.{0, 0, 0} Real Nat Real (@instHPow.{0, 0} Real Nat (@NPow.toPow.{0} Real (@Monoid.toNPow.{0} Real (@MonoidWithZero.toMonoid.{0} Real (@Semiring.toMonoidWithZero.{0} Real Real.semiring))))) B ec73929_6895_1_33) :=
  fun (B K H : Real) (g : OAI.NumberTheory.EffectiveVojta.Jacobian.Gluing.Scale B K H) ↦ @pow_pos.{0} Real (@Semiring.toMonoidWithZero.{0} Real Real.semiring) Real.partialOrder B ec73929_6895_1_38 (@IsStrictOrderedRing.toZeroLEOneClass.{0} Real Real.semiring Real.partialOrder Real.instIsStrictOrderedRing) (@OAI.NumberTheory.EffectiveVojta.Jacobian.Gluing.Scale.Bpos B K H g) ec73929_6895_1_33

omit g [Fact p.Prime] in
@[reducible] noncomputable def ec73929_6895_1_139 :
    (p : Nat) → Fact (Nat.Prime p) → ZMod p :=
  fun (p : Nat) (ec_h0 : Fact (Nat.Prime p)) ↦ ec73929_6895_1_29 p (ec73929_6895_1_28 p (@AddZero.toZero.{0} (ZMod p) (@AddZeroClass.toAddZero.{0} (ZMod p) (@AddMonoid.toAddZeroClass.{0} (ZMod p) (ec73929_6895_1_11 p (ec73929_6895_1_76 p ec_h0))))))

omit g [Fact p.Prime] in
@[reducible] noncomputable def ec73929_6895_1_149 :
    Real → Real :=
  fun (B : Real) ↦ ec73929_6895_1_57 (ec73929_6895_1_86 B) ec73929_6895_1_98

omit g [Fact p.Prime] in
theorem ec73929_6895_1_164 :
    ∀ (B K H : Real), OAI.NumberTheory.EffectiveVojta.Jacobian.Gluing.Scale B K H → @LE.le.{0} Real (@Preorder.toLE.{0} Real ec73929_6895_1_24) (@OfNat.ofNat.{0} Real (nat_lit 0) (@Zero.toOfNat0.{0} Real Real.instZero)) (ec73929_6895_1_86 B) :=
  fun (B K H : Real) (g : OAI.NumberTheory.EffectiveVojta.Jacobian.Gluing.Scale B K H) ↦ @ec73929_6895_1_64 (ec73929_6895_1_86 B) (ec73929_6895_1_124 B K H g)

omit g [Fact p.Prime] in
theorem ec73929_6895_1_192 :
    ∀ (B K H : Real), OAI.NumberTheory.EffectiveVojta.Jacobian.Gluing.Scale B K H → @LE.le.{0} Real (@Preorder.toLE.{0} Real (@PartialOrder.toPreorder.{0} Real Real.partialOrder)) (@HDiv.hDiv.{0, 0, 0} Real Real Real (@instHDiv.{0} Real (@DivInvMonoid.toDiv.{0} Real (@GroupWithZero.toDivInvMonoid.{0} Real (@DivisionSemiring.toGroupWithZero.{0} Real (@Semifield.toDivisionSemiring.{0} Real (@Field.toSemifield.{0} Real Real.instField)))))) (ec73929_6895_1_86 B) (@OfNat.ofNat.{0} Real (nat_lit 2) (@instOfNatAtLeastTwo.{0} Real (nat_lit 2) (@AddMonoidWithOne.toNatCast.{0} Real (@AddCommMonoidWithOne.toAddMonoidWithOne.{0} Real (@NonAssocSemiring.toAddCommMonoidWithOne.{0} Real (@Semiring.toNonAssocSemiring.{0} Real (@CommSemiring.toSemiring.{0} Real (@Semifield.toCommSemiring.{0} Real (@Field.toSemifield.{0} Real Real.instField))))))) (@Nat.instAtLeastTwoHAddOfNat (@OfNat.ofNat.{0} Nat (nat_lit 1) (instOfNatNat (nat_lit 1))) (@Nat.instNeZeroSucc (@OfNat.ofNat.{0} Nat (nat_lit 0) (instOfNatNat (nat_lit 0)))))))) (ec73929_6895_1_86 B) :=
  fun (B K H : Real) (g : OAI.NumberTheory.EffectiveVojta.Jacobian.Gluing.Scale B K H) ↦ @ec73929_6895_1_132 (ec73929_6895_1_86 B) Real.instIsStrictOrderedRing (ec73929_6895_1_164 B K H g)

omit g [Fact p.Prime] in
@[reducible] noncomputable def ec73929_6895_1_232 :
    (p : Nat) → (ec_h0 : Fact (Nat.Prime p)) → @MonoidHom.{0, 0} (ZMod p) (ZMod p) (ec73929_6895_1_107 p ec_h0) (ec73929_6895_1_107 p ec_h0) :=
  fun (p : Nat) (ec_h0 : Fact (Nat.Prime p)) ↦ ec73929_6895_1_118 p ec_h0

omit g [Fact p.Prime] in
@[reducible] noncomputable def ec73929_6895_1_233 :
    (p : Nat) → Fact (Nat.Prime p) → ZMod p :=
  fun (p : Nat) (ec_h0 : Fact (Nat.Prime p)) ↦ ec73929_6895_1_139 p ec_h0

omit g [Fact p.Prime] in
@[reducible] noncomputable def ec73929_6895_1_234 :
    (p : Nat) → Fact (Nat.Prime p) → SubtractionMonoid.{0} (ZMod p) :=
  fun (p : Nat) (ec_h0 : Fact (Nat.Prime p)) ↦ ec73929_6895_1_89 p ec_h0

omit g [Fact p.Prime] in
@[reducible] noncomputable def ec73929_6895_1_236 :
    (p : Nat) → Fact (Nat.Prime p) → Monoid.{0} (ZMod p) :=
  fun (p : Nat) (ec_h0 : Fact (Nat.Prime p)) ↦ ec73929_6895_1_78 p ec_h0

omit g [Fact p.Prime] in
@[reducible] noncomputable def ec73929_6895_1_237 :
    (p : Nat) → Fact (Nat.Prime p) → MulOne.{0} (ZMod p) :=
  fun (p : Nat) (ec_h0 : Fact (Nat.Prime p)) ↦ ec73929_6895_1_107 p ec_h0

omit g [Fact p.Prime] in
@[reducible] noncomputable def ec73929_6895_1_239 :
    (p : Nat) → Fact (Nat.Prime p) → (I : Type) → I → ZMod p :=
  fun (p : Nat) (ec_h0 : Fact (Nat.Prime p)) (I : Type) (x : I) ↦ ec73929_6895_1_231 p ec_h0

omit g [Fact p.Prime] in
theorem ec73929_6895_1_248 :
    ∀ (B K H : Real), OAI.NumberTheory.EffectiveVojta.Jacobian.Gluing.Scale B K H → @LE.le.{0} Real (@Preorder.toLE.{0} Real (@PartialOrder.toPreorder.{0} Real Real.partialOrder)) (@HDiv.hDiv.{0, 0, 0} Real Real Real (@instHDiv.{0} Real (@DivInvMonoid.toDiv.{0} Real (@GroupWithZero.toDivInvMonoid.{0} Real (@DivisionSemiring.toGroupWithZero.{0} Real (@Semifield.toDivisionSemiring.{0} Real (@Field.toSemifield.{0} Real Real.instField)))))) (ec73929_6895_1_86 B) (@OfNat.ofNat.{0} Real (nat_lit 2) (@instOfNatAtLeastTwo.{0} Real (nat_lit 2) (@AddMonoidWithOne.toNatCast.{0} Real (@AddCommMonoidWithOne.toAddMonoidWithOne.{0} Real (@NonAssocSemiring.toAddCommMonoidWithOne.{0} Real (@Semiring.toNonAssocSemiring.{0} Real (@CommSemiring.toSemiring.{0} Real (@Semifield.toCommSemiring.{0} Real (@Field.toSemifield.{0} Real Real.instField))))))) (@Nat.instAtLeastTwoHAddOfNat (@OfNat.ofNat.{0} Nat (nat_lit 1) (instOfNatNat (nat_lit 1))) (@Nat.instNeZeroSucc (@OfNat.ofNat.{0} Nat (nat_lit 0) (instOfNatNat (nat_lit 0)))))))) (ec73929_6895_1_86 B) :=
  fun (B K H : Real) (g : OAI.NumberTheory.EffectiveVojta.Jacobian.Gluing.Scale B K H) ↦ ec73929_6895_1_192 B K H g

omit g [Fact p.Prime] in
@[reducible] noncomputable def ec73929_6895_1_324 :
    (p : Nat) → Fact (Nat.Prime p) → Monoid.{0} (ZMod p) :=
  fun (p : Nat) (ec_h0 : Fact (Nat.Prime p)) ↦ ec73929_6895_1_236 p ec_h0

omit g [Fact p.Prime] in
@[reducible] noncomputable def ec73929_6895_1_326 :
    (p : Nat) → Fact (Nat.Prime p) → MulOne.{0} (ZMod p) :=
  fun (p : Nat) (ec_h0 : Fact (Nat.Prime p)) ↦ ec73929_6895_1_237 p ec_h0

omit g [Fact p.Prime] in
@[reducible] noncomputable def ec73929_6895_1_327 :
    (p : Nat) → Fact (Nat.Prime p) → ZMod p :=
  fun (p : Nat) (ec_h0 : Fact (Nat.Prime p)) ↦ ec73929_6895_1_233 p ec_h0

omit g [Fact p.Prime] in
@[reducible] noncomputable def ec73929_6895_1_331 :
    (p : Nat) → (ec_h0 : Fact (Nat.Prime p)) → @MonoidHom.{0, 0} (ZMod p) (ZMod p) (ec73929_6895_1_107 p ec_h0) (ec73929_6895_1_107 p ec_h0) :=
  fun (p : Nat) (ec_h0 : Fact (Nat.Prime p)) ↦ ec73929_6895_1_232 p ec_h0

omit g [Fact p.Prime] in
@[reducible] noncomputable def ec73929_6895_1_334 :
    (p : Nat) → Fact (Nat.Prime p) → SubtractionMonoid.{0} (ZMod p) :=
  fun (p : Nat) (ec_h0 : Fact (Nat.Prime p)) ↦ ec73929_6895_1_234 p ec_h0

omit g [Fact p.Prime] in
@[reducible] noncomputable def ec73929_6895_1_335 :
    (p : Nat) → Fact (Nat.Prime p) → (I : Type) → I → ZMod p :=
  fun (p : Nat) (ec_h0 : Fact (Nat.Prime p)) (I : Type) ↦ ec73929_6895_1_239 p ec_h0 I

omit g [Fact p.Prime] in
theorem ec73929_6895_1_339 :
    ∀ (B K H : Real), OAI.NumberTheory.EffectiveVojta.Jacobian.Gluing.Scale B K H → @LE.le.{0} Real (@Preorder.toLE.{0} Real (@PartialOrder.toPreorder.{0} Real Real.partialOrder)) (@HDiv.hDiv.{0, 0, 0} Real Real Real (@instHDiv.{0} Real (@DivInvMonoid.toDiv.{0} Real (@GroupWithZero.toDivInvMonoid.{0} Real (@DivisionSemiring.toGroupWithZero.{0} Real (@Semifield.toDivisionSemiring.{0} Real (@Field.toSemifield.{0} Real Real.instField)))))) (ec73929_6895_1_86 B) (@OfNat.ofNat.{0} Real (nat_lit 2) (@instOfNatAtLeastTwo.{0} Real (nat_lit 2) (@AddMonoidWithOne.toNatCast.{0} Real (@AddCommMonoidWithOne.toAddMonoidWithOne.{0} Real (@NonAssocSemiring.toAddCommMonoidWithOne.{0} Real (@Semiring.toNonAssocSemiring.{0} Real (@CommSemiring.toSemiring.{0} Real (@Semifield.toCommSemiring.{0} Real (@Field.toSemifield.{0} Real Real.instField))))))) (@Nat.instAtLeastTwoHAddOfNat (@OfNat.ofNat.{0} Nat (nat_lit 1) (instOfNatNat (nat_lit 1))) (@Nat.instNeZeroSucc (@OfNat.ofNat.{0} Nat (nat_lit 0) (instOfNatNat (nat_lit 0)))))))) (ec73929_6895_1_86 B) :=
  fun (B K H : Real) (g : OAI.NumberTheory.EffectiveVojta.Jacobian.Gluing.Scale B K H) ↦ ec73929_6895_1_248 B K H g

omit g [Fact p.Prime] in
@[reducible] noncomputable def ec73929_6895_1_418 :
    (p : Nat) → (ec_h0 : Fact (Nat.Prime p)) → @MonoidHom.{0, 0} (ZMod p) (ZMod p) (ec73929_6895_1_107 p ec_h0) (ec73929_6895_1_107 p ec_h0) :=
  fun (p : Nat) (ec_h0 : Fact (Nat.Prime p)) ↦ ec73929_6895_1_331 p ec_h0

omit g [Fact p.Prime] in
@[reducible] noncomputable def ec73929_6895_1_419 :
    (p : Nat) → Fact (Nat.Prime p) → SubtractionMonoid.{0} (ZMod p) :=
  fun (p : Nat) (ec_h0 : Fact (Nat.Prime p)) ↦ ec73929_6895_1_334 p ec_h0

omit g [Fact p.Prime] in
@[reducible] noncomputable def ec73929_6895_1_421 :
    (p : Nat) → Fact (Nat.Prime p) → MulOne.{0} (ZMod p) :=
  fun (p : Nat) (ec_h0 : Fact (Nat.Prime p)) ↦ ec73929_6895_1_326 p ec_h0

omit g [Fact p.Prime] in
@[reducible] noncomputable def ec73929_6895_1_424 :
    (p : Nat) → Fact (Nat.Prime p) → Monoid.{0} (ZMod p) :=
  fun (p : Nat) (ec_h0 : Fact (Nat.Prime p)) ↦ ec73929_6895_1_324 p ec_h0

omit g [Fact p.Prime] in
@[reducible] noncomputable def ec73929_6895_1_426 :
    (I : Type) → Fintype.{0} I → Finset.{0} I :=
  fun (I : Type) (fin : Fintype.{0} I) ↦ ec73929_6895_1_332 I fin

omit g [Fact p.Prime] in
@[reducible] noncomputable def ec73929_6895_1_427 :
    (p : Nat) → Fact (Nat.Prime p) → ZMod p :=
  fun (p : Nat) (ec_h0 : Fact (Nat.Prime p)) ↦ ec73929_6895_1_327 p ec_h0

omit g [Fact p.Prime] in
@[reducible] noncomputable def ec73929_6895_1_430 :
    (p : Nat) → Fact (Nat.Prime p) → (I : Type) → I → ZMod p :=
  fun (p : Nat) (ec_h0 : Fact (Nat.Prime p)) (I : Type) ↦ ec73929_6895_1_335 p ec_h0 I

omit g [Fact p.Prime] in
theorem ec73929_6895_1_440 :
    ∀ (B K H : Real), OAI.NumberTheory.EffectiveVojta.Jacobian.Gluing.Scale B K H → @LE.le.{0} Real (@Preorder.toLE.{0} Real (@PartialOrder.toPreorder.{0} Real Real.partialOrder)) (@HDiv.hDiv.{0, 0, 0} Real Real Real (@instHDiv.{0} Real (@DivInvMonoid.toDiv.{0} Real (@GroupWithZero.toDivInvMonoid.{0} Real (@DivisionSemiring.toGroupWithZero.{0} Real (@Semifield.toDivisionSemiring.{0} Real (@Field.toSemifield.{0} Real Real.instField)))))) (ec73929_6895_1_86 B) (@OfNat.ofNat.{0} Real (nat_lit 2) (@instOfNatAtLeastTwo.{0} Real (nat_lit 2) (@AddMonoidWithOne.toNatCast.{0} Real (@AddCommMonoidWithOne.toAddMonoidWithOne.{0} Real (@NonAssocSemiring.toAddCommMonoidWithOne.{0} Real (@Semiring.toNonAssocSemiring.{0} Real (@CommSemiring.toSemiring.{0} Real (@Semifield.toCommSemiring.{0} Real (@Field.toSemifield.{0} Real Real.instField))))))) (@Nat.instAtLeastTwoHAddOfNat (@OfNat.ofNat.{0} Nat (nat_lit 1) (instOfNatNat (nat_lit 1))) (@Nat.instNeZeroSucc (@OfNat.ofNat.{0} Nat (nat_lit 0) (instOfNatNat (nat_lit 0)))))))) (ec73929_6895_1_86 B) :=
  fun (B K H : Real) (g : OAI.NumberTheory.EffectiveVojta.Jacobian.Gluing.Scale B K H) ↦ ec73929_6895_1_339 B K H g

omit g [Fact p.Prime] in
@[reducible] noncomputable def ec73929_6895_1_519 :
    (I : Type) → Fintype.{0} I → Finset.{0} I :=
  fun (I : Type) (fin : Fintype.{0} I) ↦ ec73929_6895_1_426 I fin

omit g [Fact p.Prime] in
@[reducible] noncomputable def ec73929_6895_1_520 :
    (p : Nat) → Fact (Nat.Prime p) → SubtractionMonoid.{0} (ZMod p) :=
  fun (p : Nat) (ec_h0 : Fact (Nat.Prime p)) ↦ ec73929_6895_1_419 p ec_h0

omit g [Fact p.Prime] in
@[reducible] noncomputable def ec73929_6895_1_521 :
    (p : Nat) → Fact (Nat.Prime p) → MulOne.{0} (ZMod p) :=
  fun (p : Nat) (ec_h0 : Fact (Nat.Prime p)) ↦ ec73929_6895_1_421 p ec_h0

omit g [Fact p.Prime] in
@[reducible] noncomputable def ec73929_6895_1_524 :
    (p : Nat) → Fact (Nat.Prime p) → ZMod p :=
  fun (p : Nat) (ec_h0 : Fact (Nat.Prime p)) ↦ ec73929_6895_1_427 p ec_h0

omit g [Fact p.Prime] in
@[reducible] noncomputable def ec73929_6895_1_526 :
    (p : Nat) → Fact (Nat.Prime p) → Monoid.{0} (ZMod p) :=
  fun (p : Nat) (ec_h0 : Fact (Nat.Prime p)) ↦ ec73929_6895_1_424 p ec_h0

omit g [Fact p.Prime] in
@[reducible] noncomputable def ec73929_6895_1_527 :
    (p : Nat) → (ec_h0 : Fact (Nat.Prime p)) → @MonoidHom.{0, 0} (ZMod p) (ZMod p) (ec73929_6895_1_107 p ec_h0) (ec73929_6895_1_107 p ec_h0) :=
  fun (p : Nat) (ec_h0 : Fact (Nat.Prime p)) ↦ ec73929_6895_1_418 p ec_h0

omit g [Fact p.Prime] in
@[reducible] noncomputable def ec73929_6895_1_528 :
    (p : Nat) → Fact (Nat.Prime p) → (I : Type) → I → ZMod p :=
  fun (p : Nat) (ec_h0 : Fact (Nat.Prime p)) (I : Type) ↦ ec73929_6895_1_430 p ec_h0 I

omit g [Fact p.Prime] in
theorem ec73929_6895_1_536 :
    ∀ (B K H : Real), OAI.NumberTheory.EffectiveVojta.Jacobian.Gluing.Scale B K H → @LE.le.{0} Real (@Preorder.toLE.{0} Real (@PartialOrder.toPreorder.{0} Real Real.partialOrder)) (@HDiv.hDiv.{0, 0, 0} Real Real Real (@instHDiv.{0} Real (@DivInvMonoid.toDiv.{0} Real (@GroupWithZero.toDivInvMonoid.{0} Real (@DivisionSemiring.toGroupWithZero.{0} Real (@Semifield.toDivisionSemiring.{0} Real (@Field.toSemifield.{0} Real Real.instField)))))) (ec73929_6895_1_86 B) (@OfNat.ofNat.{0} Real (nat_lit 2) (@instOfNatAtLeastTwo.{0} Real (nat_lit 2) (@AddMonoidWithOne.toNatCast.{0} Real (@AddCommMonoidWithOne.toAddMonoidWithOne.{0} Real (@NonAssocSemiring.toAddCommMonoidWithOne.{0} Real (@Semiring.toNonAssocSemiring.{0} Real (@CommSemiring.toSemiring.{0} Real (@Semifield.toCommSemiring.{0} Real (@Field.toSemifield.{0} Real Real.instField))))))) (@Nat.instAtLeastTwoHAddOfNat (@OfNat.ofNat.{0} Nat (nat_lit 1) (instOfNatNat (nat_lit 1))) (@Nat.instNeZeroSucc (@OfNat.ofNat.{0} Nat (nat_lit 0) (instOfNatNat (nat_lit 0)))))))) (ec73929_6895_1_86 B) :=
  fun (B K H : Real) (g : OAI.NumberTheory.EffectiveVojta.Jacobian.Gluing.Scale B K H) ↦ ec73929_6895_1_440 B K H g

omit g [Fact p.Prime] in
@[reducible] noncomputable def ec73929_6895_1_621 :
    (p : Nat) → (ec_h0 : Fact (Nat.Prime p)) → @MonoidHom.{0, 0} (ZMod p) (ZMod p) (ec73929_6895_1_107 p ec_h0) (ec73929_6895_1_107 p ec_h0) :=
  fun (p : Nat) (ec_h0 : Fact (Nat.Prime p)) ↦ ec73929_6895_1_527 p ec_h0

omit g [Fact p.Prime] in
@[reducible] noncomputable def ec73929_6895_1_622 :
    (p : Nat) → Fact (Nat.Prime p) → ZMod p :=
  fun (p : Nat) (ec_h0 : Fact (Nat.Prime p)) ↦ ec73929_6895_1_524 p ec_h0

omit g [Fact p.Prime] in
@[reducible] noncomputable def ec73929_6895_1_623 :
    (I : Type) → Fintype.{0} I → Finset.{0} I :=
  fun (I : Type) (fin : Fintype.{0} I) ↦ ec73929_6895_1_519 I fin

omit g [Fact p.Prime] in
@[reducible] noncomputable def ec73929_6895_1_625 :
    (p : Nat) → Fact (Nat.Prime p) → Monoid.{0} (ZMod p) :=
  fun (p : Nat) (ec_h0 : Fact (Nat.Prime p)) ↦ ec73929_6895_1_526 p ec_h0

omit g [Fact p.Prime] in
@[reducible] noncomputable def ec73929_6895_1_627 :
    (p : Nat) → Fact (Nat.Prime p) → MulOne.{0} (ZMod p) :=
  fun (p : Nat) (ec_h0 : Fact (Nat.Prime p)) ↦ ec73929_6895_1_521 p ec_h0

omit g [Fact p.Prime] in
@[reducible] noncomputable def ec73929_6895_1_628 :
    (p : Nat) → Fact (Nat.Prime p) → SubtractionMonoid.{0} (ZMod p) :=
  fun (p : Nat) (ec_h0 : Fact (Nat.Prime p)) ↦ ec73929_6895_1_520 p ec_h0

omit g [Fact p.Prime] in
@[reducible] noncomputable def ec73929_6895_1_629 :
    (p : Nat) → Fact (Nat.Prime p) → (I : Type) → I → ZMod p :=
  fun (p : Nat) (ec_h0 : Fact (Nat.Prime p)) (I : Type) ↦ ec73929_6895_1_528 p ec_h0 I

omit g [Fact p.Prime] in
theorem ec73929_6895_1_635 :
    ∀ (B K H : Real), OAI.NumberTheory.EffectiveVojta.Jacobian.Gluing.Scale B K H → @LE.le.{0} Real (@Preorder.toLE.{0} Real (@PartialOrder.toPreorder.{0} Real Real.partialOrder)) (@HDiv.hDiv.{0, 0, 0} Real Real Real (@instHDiv.{0} Real (@DivInvMonoid.toDiv.{0} Real (@GroupWithZero.toDivInvMonoid.{0} Real (@DivisionSemiring.toGroupWithZero.{0} Real (@Semifield.toDivisionSemiring.{0} Real (@Field.toSemifield.{0} Real Real.instField)))))) (ec73929_6895_1_86 B) (@OfNat.ofNat.{0} Real (nat_lit 2) (@instOfNatAtLeastTwo.{0} Real (nat_lit 2) (@AddMonoidWithOne.toNatCast.{0} Real (@AddCommMonoidWithOne.toAddMonoidWithOne.{0} Real (@NonAssocSemiring.toAddCommMonoidWithOne.{0} Real (@Semiring.toNonAssocSemiring.{0} Real (@CommSemiring.toSemiring.{0} Real (@Semifield.toCommSemiring.{0} Real (@Field.toSemifield.{0} Real Real.instField))))))) (@Nat.instAtLeastTwoHAddOfNat (@OfNat.ofNat.{0} Nat (nat_lit 1) (instOfNatNat (nat_lit 1))) (@Nat.instNeZeroSucc (@OfNat.ofNat.{0} Nat (nat_lit 0) (instOfNatNat (nat_lit 0)))))))) (ec73929_6895_1_86 B) :=
  fun (B K H : Real) (g : OAI.NumberTheory.EffectiveVojta.Jacobian.Gluing.Scale B K H) ↦ ec73929_6895_1_536 B K H g

omit g [Fact p.Prime] in
@[reducible] noncomputable def ec73929_6895_1_718 :
    (I : Type) → Fintype.{0} I → Finset.{0} I :=
  fun (I : Type) (fin : Fintype.{0} I) ↦ ec73929_6895_1_623 I fin

omit g [Fact p.Prime] in
@[reducible] noncomputable def ec73929_6895_1_720 :
    (p : Nat) → Fact (Nat.Prime p) → Monoid.{0} (ZMod p) :=
  fun (p : Nat) (ec_h0 : Fact (Nat.Prime p)) ↦ ec73929_6895_1_625 p ec_h0

omit g [Fact p.Prime] in
@[reducible] noncomputable def ec73929_6895_1_721 :
    (p : Nat) → (ec_h0 : Fact (Nat.Prime p)) → @MonoidHom.{0, 0} (ZMod p) (ZMod p) (ec73929_6895_1_107 p ec_h0) (ec73929_6895_1_107 p ec_h0) :=
  fun (p : Nat) (ec_h0 : Fact (Nat.Prime p)) ↦ ec73929_6895_1_621 p ec_h0

omit g [Fact p.Prime] in
@[reducible] noncomputable def ec73929_6895_1_723 :
    (p : Nat) → Fact (Nat.Prime p) → SubtractionMonoid.{0} (ZMod p) :=
  fun (p : Nat) (ec_h0 : Fact (Nat.Prime p)) ↦ ec73929_6895_1_628 p ec_h0

omit g [Fact p.Prime] in
@[reducible] noncomputable def ec73929_6895_1_727 :
    (p : Nat) → Fact (Nat.Prime p) → MulOne.{0} (ZMod p) :=
  fun (p : Nat) (ec_h0 : Fact (Nat.Prime p)) ↦ ec73929_6895_1_627 p ec_h0

omit g [Fact p.Prime] in
@[reducible] noncomputable def ec73929_6895_1_728 :
    (p : Nat) → Fact (Nat.Prime p) → ZMod p :=
  fun (p : Nat) (ec_h0 : Fact (Nat.Prime p)) ↦ ec73929_6895_1_622 p ec_h0

omit g [Fact p.Prime] in
@[reducible] noncomputable def ec73929_6895_1_729 :
    (p : Nat) → Fact (Nat.Prime p) → (I : Type) → I → ZMod p :=
  fun (p : Nat) (ec_h0 : Fact (Nat.Prime p)) (I : Type) ↦ ec73929_6895_1_629 p ec_h0 I

omit g [Fact p.Prime] in
theorem ec73929_6895_1_739 :
    ∀ (B K H : Real), OAI.NumberTheory.EffectiveVojta.Jacobian.Gluing.Scale B K H → @LE.le.{0} Real (@Preorder.toLE.{0} Real (@PartialOrder.toPreorder.{0} Real Real.partialOrder)) (@HDiv.hDiv.{0, 0, 0} Real Real Real (@instHDiv.{0} Real (@DivInvMonoid.toDiv.{0} Real (@GroupWithZero.toDivInvMonoid.{0} Real (@DivisionSemiring.toGroupWithZero.{0} Real (@Semifield.toDivisionSemiring.{0} Real (@Field.toSemifield.{0} Real Real.instField)))))) (ec73929_6895_1_86 B) (@OfNat.ofNat.{0} Real (nat_lit 2) (@instOfNatAtLeastTwo.{0} Real (nat_lit 2) (@AddMonoidWithOne.toNatCast.{0} Real (@AddCommMonoidWithOne.toAddMonoidWithOne.{0} Real (@NonAssocSemiring.toAddCommMonoidWithOne.{0} Real (@Semiring.toNonAssocSemiring.{0} Real (@CommSemiring.toSemiring.{0} Real (@Semifield.toCommSemiring.{0} Real (@Field.toSemifield.{0} Real Real.instField))))))) (@Nat.instAtLeastTwoHAddOfNat (@OfNat.ofNat.{0} Nat (nat_lit 1) (instOfNatNat (nat_lit 1))) (@Nat.instNeZeroSucc (@OfNat.ofNat.{0} Nat (nat_lit 0) (instOfNatNat (nat_lit 0)))))))) (ec73929_6895_1_86 B) :=
  fun (B K H : Real) (g : OAI.NumberTheory.EffectiveVojta.Jacobian.Gluing.Scale B K H) ↦ ec73929_6895_1_635 B K H g

omit g [Fact p.Prime] in
@[reducible] noncomputable def ec73929_6895_1_826 :
    (I : Type) → Fintype.{0} I → Finset.{0} I :=
  fun (I : Type) (fin : Fintype.{0} I) ↦ ec73929_6895_1_718 I fin

omit g [Fact p.Prime] in
@[reducible] noncomputable def ec73929_6895_1_827 :
    (p : Nat) → Fact (Nat.Prime p) → MulOne.{0} (ZMod p) :=
  fun (p : Nat) (ec_h0 : Fact (Nat.Prime p)) ↦ ec73929_6895_1_727 p ec_h0

omit g [Fact p.Prime] in
@[reducible] noncomputable def ec73929_6895_1_828 :
    (p : Nat) → Fact (Nat.Prime p) → SubtractionMonoid.{0} (ZMod p) :=
  fun (p : Nat) (ec_h0 : Fact (Nat.Prime p)) ↦ ec73929_6895_1_723 p ec_h0

omit g [Fact p.Prime] in
@[reducible] noncomputable def ec73929_6895_1_831 :
    (p : Nat) → Fact (Nat.Prime p) → Monoid.{0} (ZMod p) :=
  fun (p : Nat) (ec_h0 : Fact (Nat.Prime p)) ↦ ec73929_6895_1_720 p ec_h0

omit g [Fact p.Prime] in
@[reducible] noncomputable def ec73929_6895_1_833 :
    (p : Nat) → Fact (Nat.Prime p) → ZMod p :=
  fun (p : Nat) (ec_h0 : Fact (Nat.Prime p)) ↦ ec73929_6895_1_728 p ec_h0

omit g [Fact p.Prime] in
@[reducible] noncomputable def ec73929_6895_1_834 :
    (p : Nat) → (ec_h0 : Fact (Nat.Prime p)) → @MonoidHom.{0, 0} (ZMod p) (ZMod p) (ec73929_6895_1_107 p ec_h0) (ec73929_6895_1_107 p ec_h0) :=
  fun (p : Nat) (ec_h0 : Fact (Nat.Prime p)) ↦ ec73929_6895_1_721 p ec_h0

omit g [Fact p.Prime] in
@[reducible] noncomputable def ec73929_6895_1_835 :
    (p : Nat) → Fact (Nat.Prime p) → (I : Type) → I → ZMod p :=
  fun (p : Nat) (ec_h0 : Fact (Nat.Prime p)) (I : Type) ↦ ec73929_6895_1_729 p ec_h0 I

omit g [Fact p.Prime] in
theorem ec73929_6895_1_841 :
    ∀ (B K H : Real), OAI.NumberTheory.EffectiveVojta.Jacobian.Gluing.Scale B K H → @LE.le.{0} Real (@Preorder.toLE.{0} Real (@PartialOrder.toPreorder.{0} Real Real.partialOrder)) (@HDiv.hDiv.{0, 0, 0} Real Real Real (@instHDiv.{0} Real (@DivInvMonoid.toDiv.{0} Real (@GroupWithZero.toDivInvMonoid.{0} Real (@DivisionSemiring.toGroupWithZero.{0} Real (@Semifield.toDivisionSemiring.{0} Real (@Field.toSemifield.{0} Real Real.instField)))))) (ec73929_6895_1_86 B) (@OfNat.ofNat.{0} Real (nat_lit 2) (@instOfNatAtLeastTwo.{0} Real (nat_lit 2) (@AddMonoidWithOne.toNatCast.{0} Real (@AddCommMonoidWithOne.toAddMonoidWithOne.{0} Real (@NonAssocSemiring.toAddCommMonoidWithOne.{0} Real (@Semiring.toNonAssocSemiring.{0} Real (@CommSemiring.toSemiring.{0} Real (@Semifield.toCommSemiring.{0} Real (@Field.toSemifield.{0} Real Real.instField))))))) (@Nat.instAtLeastTwoHAddOfNat (@OfNat.ofNat.{0} Nat (nat_lit 1) (instOfNatNat (nat_lit 1))) (@Nat.instNeZeroSucc (@OfNat.ofNat.{0} Nat (nat_lit 0) (instOfNatNat (nat_lit 0)))))))) (ec73929_6895_1_86 B) :=
  fun (B K H : Real) (g : OAI.NumberTheory.EffectiveVojta.Jacobian.Gluing.Scale B K H) ↦ ec73929_6895_1_739 B K H g

omit g [Fact p.Prime] in
@[reducible] noncomputable def ec73929_6895_1_927 :
    (p : Nat) → Fact (Nat.Prime p) → Monoid.{0} (ZMod p) :=
  fun (p : Nat) (ec_h0 : Fact (Nat.Prime p)) ↦ ec73929_6895_1_831 p ec_h0

omit g [Fact p.Prime] in
@[reducible] noncomputable def ec73929_6895_1_928 :
    (p : Nat) → (ec_h0 : Fact (Nat.Prime p)) → @MonoidHom.{0, 0} (ZMod p) (ZMod p) (ec73929_6895_1_107 p ec_h0) (ec73929_6895_1_107 p ec_h0) :=
  fun (p : Nat) (ec_h0 : Fact (Nat.Prime p)) ↦ ec73929_6895_1_834 p ec_h0

omit g [Fact p.Prime] in
@[reducible] noncomputable def ec73929_6895_1_930 :
    (I : Type) → Fintype.{0} I → Finset.{0} I :=
  fun (I : Type) (fin : Fintype.{0} I) ↦ ec73929_6895_1_826 I fin

omit g [Fact p.Prime] in
@[reducible] noncomputable def ec73929_6895_1_933 :
    (p : Nat) → Fact (Nat.Prime p) → MulOne.{0} (ZMod p) :=
  fun (p : Nat) (ec_h0 : Fact (Nat.Prime p)) ↦ ec73929_6895_1_827 p ec_h0

omit g [Fact p.Prime] in
@[reducible] noncomputable def ec73929_6895_1_934 :
    (p : Nat) → Fact (Nat.Prime p) → SubtractionMonoid.{0} (ZMod p) :=
  fun (p : Nat) (ec_h0 : Fact (Nat.Prime p)) ↦ ec73929_6895_1_828 p ec_h0

omit g [Fact p.Prime] in
@[reducible] noncomputable def ec73929_6895_1_936 :
    (p : Nat) → Fact (Nat.Prime p) → ZMod p :=
  fun (p : Nat) (ec_h0 : Fact (Nat.Prime p)) ↦ ec73929_6895_1_833 p ec_h0

omit g [Fact p.Prime] in
@[reducible] noncomputable def ec73929_6895_1_938 :
    (p : Nat) → Fact (Nat.Prime p) → (I : Type) → I → ZMod p :=
  fun (p : Nat) (ec_h0 : Fact (Nat.Prime p)) (I : Type) ↦ ec73929_6895_1_835 p ec_h0 I

omit g [Fact p.Prime] in
theorem ec73929_6895_1_939 :
    ∀ (B K H : Real), OAI.NumberTheory.EffectiveVojta.Jacobian.Gluing.Scale B K H → @LE.le.{0} Real (@Preorder.toLE.{0} Real (@PartialOrder.toPreorder.{0} Real Real.partialOrder)) (@HDiv.hDiv.{0, 0, 0} Real Real Real (@instHDiv.{0} Real (@DivInvMonoid.toDiv.{0} Real (@GroupWithZero.toDivInvMonoid.{0} Real (@DivisionSemiring.toGroupWithZero.{0} Real (@Semifield.toDivisionSemiring.{0} Real (@Field.toSemifield.{0} Real Real.instField)))))) (ec73929_6895_1_86 B) (@OfNat.ofNat.{0} Real (nat_lit 2) (@instOfNatAtLeastTwo.{0} Real (nat_lit 2) (@AddMonoidWithOne.toNatCast.{0} Real (@AddCommMonoidWithOne.toAddMonoidWithOne.{0} Real (@NonAssocSemiring.toAddCommMonoidWithOne.{0} Real (@Semiring.toNonAssocSemiring.{0} Real (@CommSemiring.toSemiring.{0} Real (@Semifield.toCommSemiring.{0} Real (@Field.toSemifield.{0} Real Real.instField))))))) (@Nat.instAtLeastTwoHAddOfNat (@OfNat.ofNat.{0} Nat (nat_lit 1) (instOfNatNat (nat_lit 1))) (@Nat.instNeZeroSucc (@OfNat.ofNat.{0} Nat (nat_lit 0) (instOfNatNat (nat_lit 0)))))))) (ec73929_6895_1_86 B) :=
  fun (B K H : Real) (g : OAI.NumberTheory.EffectiveVojta.Jacobian.Gluing.Scale B K H) ↦ ec73929_6895_1_841 B K H g

omit g [Fact p.Prime] in
@[reducible] noncomputable def ec73929_6895_1_1031 :
    (p : Nat) → Fact (Nat.Prime p) → SubtractionMonoid.{0} (ZMod p) :=
  fun (p : Nat) (ec_h0 : Fact (Nat.Prime p)) ↦ ec73929_6895_1_934 p ec_h0

omit g [Fact p.Prime] in
@[reducible] noncomputable def ec73929_6895_1_1032 :
    (p : Nat) → Fact (Nat.Prime p) → Monoid.{0} (ZMod p) :=
  fun (p : Nat) (ec_h0 : Fact (Nat.Prime p)) ↦ ec73929_6895_1_927 p ec_h0

omit g [Fact p.Prime] in
@[reducible] noncomputable def ec73929_6895_1_1033 :
    (p : Nat) → Fact (Nat.Prime p) → ZMod p :=
  fun (p : Nat) (ec_h0 : Fact (Nat.Prime p)) ↦ ec73929_6895_1_936 p ec_h0

omit g [Fact p.Prime] in
@[reducible] noncomputable def ec73929_6895_1_1035 :
    (p : Nat) → (ec_h0 : Fact (Nat.Prime p)) → @MonoidHom.{0, 0} (ZMod p) (ZMod p) (ec73929_6895_1_107 p ec_h0) (ec73929_6895_1_107 p ec_h0) :=
  fun (p : Nat) (ec_h0 : Fact (Nat.Prime p)) ↦ ec73929_6895_1_928 p ec_h0

omit g [Fact p.Prime] in
@[reducible] noncomputable def ec73929_6895_1_1037 :
    (I : Type) → Fintype.{0} I → Finset.{0} I :=
  fun (I : Type) (fin : Fintype.{0} I) ↦ ec73929_6895_1_930 I fin

omit g [Fact p.Prime] in
@[reducible] noncomputable def ec73929_6895_1_1039 :
    (p : Nat) → Fact (Nat.Prime p) → MulOne.{0} (ZMod p) :=
  fun (p : Nat) (ec_h0 : Fact (Nat.Prime p)) ↦ ec73929_6895_1_933 p ec_h0

omit g [Fact p.Prime] in
@[reducible] noncomputable def ec73929_6895_1_1041 :
    (p : Nat) → Fact (Nat.Prime p) → (I : Type) → I → ZMod p :=
  fun (p : Nat) (ec_h0 : Fact (Nat.Prime p)) (I : Type) ↦ ec73929_6895_1_938 p ec_h0 I

omit g [Fact p.Prime] in
theorem ec73929_6895_1_1045 :
    ∀ (B K H : Real), OAI.NumberTheory.EffectiveVojta.Jacobian.Gluing.Scale B K H → @LE.le.{0} Real (@Preorder.toLE.{0} Real (@PartialOrder.toPreorder.{0} Real Real.partialOrder)) (@HDiv.hDiv.{0, 0, 0} Real Real Real (@instHDiv.{0} Real (@DivInvMonoid.toDiv.{0} Real (@GroupWithZero.toDivInvMonoid.{0} Real (@DivisionSemiring.toGroupWithZero.{0} Real (@Semifield.toDivisionSemiring.{0} Real (@Field.toSemifield.{0} Real Real.instField)))))) (ec73929_6895_1_86 B) (@OfNat.ofNat.{0} Real (nat_lit 2) (@instOfNatAtLeastTwo.{0} Real (nat_lit 2) (@AddMonoidWithOne.toNatCast.{0} Real (@AddCommMonoidWithOne.toAddMonoidWithOne.{0} Real (@NonAssocSemiring.toAddCommMonoidWithOne.{0} Real (@Semiring.toNonAssocSemiring.{0} Real (@CommSemiring.toSemiring.{0} Real (@Semifield.toCommSemiring.{0} Real (@Field.toSemifield.{0} Real Real.instField))))))) (@Nat.instAtLeastTwoHAddOfNat (@OfNat.ofNat.{0} Nat (nat_lit 1) (instOfNatNat (nat_lit 1))) (@Nat.instNeZeroSucc (@OfNat.ofNat.{0} Nat (nat_lit 0) (instOfNatNat (nat_lit 0)))))))) (ec73929_6895_1_86 B) :=
  fun (B K H : Real) (g : OAI.NumberTheory.EffectiveVojta.Jacobian.Gluing.Scale B K H) ↦ ec73929_6895_1_939 B K H g

omit g [Fact p.Prime] in
@[reducible] noncomputable def ec73929_6895_1_1134 :
    (I : Type) → Fintype.{0} I → Finset.{0} I :=
  fun (I : Type) (fin : Fintype.{0} I) ↦ ec73929_6895_1_1037 I fin

omit g [Fact p.Prime] in
@[reducible] noncomputable def ec73929_6895_1_1135 :
    (p : Nat) → Fact (Nat.Prime p) → Monoid.{0} (ZMod p) :=
  fun (p : Nat) (ec_h0 : Fact (Nat.Prime p)) ↦ ec73929_6895_1_1032 p ec_h0

omit g [Fact p.Prime] in
@[reducible] noncomputable def ec73929_6895_1_1136 :
    (p : Nat) → Fact (Nat.Prime p) → MulOne.{0} (ZMod p) :=
  fun (p : Nat) (ec_h0 : Fact (Nat.Prime p)) ↦ ec73929_6895_1_1039 p ec_h0

omit g [Fact p.Prime] in
@[reducible] noncomputable def ec73929_6895_1_1137 :
    (p : Nat) → Fact (Nat.Prime p) → SubtractionMonoid.{0} (ZMod p) :=
  fun (p : Nat) (ec_h0 : Fact (Nat.Prime p)) ↦ ec73929_6895_1_1031 p ec_h0

omit g [Fact p.Prime] in
@[reducible] noncomputable def ec73929_6895_1_1139 :
    (p : Nat) → Fact (Nat.Prime p) → ZMod p :=
  fun (p : Nat) (ec_h0 : Fact (Nat.Prime p)) ↦ ec73929_6895_1_1033 p ec_h0

omit g [Fact p.Prime] in
@[reducible] noncomputable def ec73929_6895_1_1141 :
    (p : Nat) → (ec_h0 : Fact (Nat.Prime p)) → @MonoidHom.{0, 0} (ZMod p) (ZMod p) (ec73929_6895_1_107 p ec_h0) (ec73929_6895_1_107 p ec_h0) :=
  fun (p : Nat) (ec_h0 : Fact (Nat.Prime p)) ↦ ec73929_6895_1_1035 p ec_h0

omit g [Fact p.Prime] in
@[reducible] noncomputable def ec73929_6895_1_1144 :
    (p : Nat) → Fact (Nat.Prime p) → (I : Type) → I → ZMod p :=
  fun (p : Nat) (ec_h0 : Fact (Nat.Prime p)) (I : Type) ↦ ec73929_6895_1_1041 p ec_h0 I

omit g [Fact p.Prime] in
theorem ec73929_6895_1_1150 :
    ∀ (B K H : Real), OAI.NumberTheory.EffectiveVojta.Jacobian.Gluing.Scale B K H → @LE.le.{0} Real (@Preorder.toLE.{0} Real (@PartialOrder.toPreorder.{0} Real Real.partialOrder)) (@HDiv.hDiv.{0, 0, 0} Real Real Real (@instHDiv.{0} Real (@DivInvMonoid.toDiv.{0} Real (@GroupWithZero.toDivInvMonoid.{0} Real (@DivisionSemiring.toGroupWithZero.{0} Real (@Semifield.toDivisionSemiring.{0} Real (@Field.toSemifield.{0} Real Real.instField)))))) (ec73929_6895_1_86 B) (@OfNat.ofNat.{0} Real (nat_lit 2) (@instOfNatAtLeastTwo.{0} Real (nat_lit 2) (@AddMonoidWithOne.toNatCast.{0} Real (@AddCommMonoidWithOne.toAddMonoidWithOne.{0} Real (@NonAssocSemiring.toAddCommMonoidWithOne.{0} Real (@Semiring.toNonAssocSemiring.{0} Real (@CommSemiring.toSemiring.{0} Real (@Semifield.toCommSemiring.{0} Real (@Field.toSemifield.{0} Real Real.instField))))))) (@Nat.instAtLeastTwoHAddOfNat (@OfNat.ofNat.{0} Nat (nat_lit 1) (instOfNatNat (nat_lit 1))) (@Nat.instNeZeroSucc (@OfNat.ofNat.{0} Nat (nat_lit 0) (instOfNatNat (nat_lit 0)))))))) (ec73929_6895_1_86 B) :=
  fun (B K H : Real) (g : OAI.NumberTheory.EffectiveVojta.Jacobian.Gluing.Scale B K H) ↦ ec73929_6895_1_1045 B K H g

omit g [Fact p.Prime] in
@[reducible] noncomputable def ec73929_6895_1_1238 :
    (p : Nat) → Fact (Nat.Prime p) → SubtractionMonoid.{0} (ZMod p) :=
  fun (p : Nat) (ec_h0 : Fact (Nat.Prime p)) ↦ ec73929_6895_1_1137 p ec_h0

omit g [Fact p.Prime] in
@[reducible] noncomputable def ec73929_6895_1_1240 :
    (p : Nat) → Fact (Nat.Prime p) → Monoid.{0} (ZMod p) :=
  fun (p : Nat) (ec_h0 : Fact (Nat.Prime p)) ↦ ec73929_6895_1_1135 p ec_h0

omit g [Fact p.Prime] in
@[reducible] noncomputable def ec73929_6895_1_1241 :
    (p : Nat) → Fact (Nat.Prime p) → ZMod p :=
  fun (p : Nat) (ec_h0 : Fact (Nat.Prime p)) ↦ ec73929_6895_1_1139 p ec_h0

omit g [Fact p.Prime] in
@[reducible] noncomputable def ec73929_6895_1_1242 :
    (I : Type) → Fintype.{0} I → Finset.{0} I :=
  fun (I : Type) (fin : Fintype.{0} I) ↦ ec73929_6895_1_1134 I fin

omit g [Fact p.Prime] in
@[reducible] noncomputable def ec73929_6895_1_1244 :
    (p : Nat) → (ec_h0 : Fact (Nat.Prime p)) → @MonoidHom.{0, 0} (ZMod p) (ZMod p) (ec73929_6895_1_107 p ec_h0) (ec73929_6895_1_107 p ec_h0) :=
  fun (p : Nat) (ec_h0 : Fact (Nat.Prime p)) ↦ ec73929_6895_1_1141 p ec_h0

omit g [Fact p.Prime] in
@[reducible] noncomputable def ec73929_6895_1_1246 :
    (p : Nat) → Fact (Nat.Prime p) → MulOne.{0} (ZMod p) :=
  fun (p : Nat) (ec_h0 : Fact (Nat.Prime p)) ↦ ec73929_6895_1_1136 p ec_h0

omit g [Fact p.Prime] in
@[reducible] noncomputable def ec73929_6895_1_1247 :
    (p : Nat) → Fact (Nat.Prime p) → (I : Type) → I → ZMod p :=
  fun (p : Nat) (ec_h0 : Fact (Nat.Prime p)) (I : Type) ↦ ec73929_6895_1_1144 p ec_h0 I

omit g [Fact p.Prime] in
theorem ec73929_6895_1_1255 :
    ∀ (B K H : Real), OAI.NumberTheory.EffectiveVojta.Jacobian.Gluing.Scale B K H → @LE.le.{0} Real (@Preorder.toLE.{0} Real (@PartialOrder.toPreorder.{0} Real Real.partialOrder)) (@HDiv.hDiv.{0, 0, 0} Real Real Real (@instHDiv.{0} Real (@DivInvMonoid.toDiv.{0} Real (@GroupWithZero.toDivInvMonoid.{0} Real (@DivisionSemiring.toGroupWithZero.{0} Real (@Semifield.toDivisionSemiring.{0} Real (@Field.toSemifield.{0} Real Real.instField)))))) (ec73929_6895_1_86 B) (@OfNat.ofNat.{0} Real (nat_lit 2) (@instOfNatAtLeastTwo.{0} Real (nat_lit 2) (@AddMonoidWithOne.toNatCast.{0} Real (@AddCommMonoidWithOne.toAddMonoidWithOne.{0} Real (@NonAssocSemiring.toAddCommMonoidWithOne.{0} Real (@Semiring.toNonAssocSemiring.{0} Real (@CommSemiring.toSemiring.{0} Real (@Semifield.toCommSemiring.{0} Real (@Field.toSemifield.{0} Real Real.instField))))))) (@Nat.instAtLeastTwoHAddOfNat (@OfNat.ofNat.{0} Nat (nat_lit 1) (instOfNatNat (nat_lit 1))) (@Nat.instNeZeroSucc (@OfNat.ofNat.{0} Nat (nat_lit 0) (instOfNatNat (nat_lit 0)))))))) (ec73929_6895_1_86 B) :=
  fun (B K H : Real) (g : OAI.NumberTheory.EffectiveVojta.Jacobian.Gluing.Scale B K H) ↦ ec73929_6895_1_1150 B K H g

omit g [Fact p.Prime] in
@[reducible] noncomputable def ec73929_6895_1_1339 :
    (p : Nat) → Fact (Nat.Prime p) → ZMod p :=
  fun (p : Nat) (ec_h0 : Fact (Nat.Prime p)) ↦ ec73929_6895_1_1241 p ec_h0

omit g [Fact p.Prime] in
@[reducible] noncomputable def ec73929_6895_1_1341 :
    (p : Nat) → Fact (Nat.Prime p) → MulOne.{0} (ZMod p) :=
  fun (p : Nat) (ec_h0 : Fact (Nat.Prime p)) ↦ ec73929_6895_1_1246 p ec_h0

omit g [Fact p.Prime] in
@[reducible] noncomputable def ec73929_6895_1_1344 :
    (p : Nat) → (ec_h0 : Fact (Nat.Prime p)) → @MonoidHom.{0, 0} (ZMod p) (ZMod p) (ec73929_6895_1_107 p ec_h0) (ec73929_6895_1_107 p ec_h0) :=
  fun (p : Nat) (ec_h0 : Fact (Nat.Prime p)) ↦ ec73929_6895_1_1244 p ec_h0

omit g [Fact p.Prime] in
@[reducible] noncomputable def ec73929_6895_1_1347 :
    (p : Nat) → Fact (Nat.Prime p) → SubtractionMonoid.{0} (ZMod p) :=
  fun (p : Nat) (ec_h0 : Fact (Nat.Prime p)) ↦ ec73929_6895_1_1238 p ec_h0

omit g [Fact p.Prime] in
@[reducible] noncomputable def ec73929_6895_1_1348 :
    (p : Nat) → Fact (Nat.Prime p) → Monoid.{0} (ZMod p) :=
  fun (p : Nat) (ec_h0 : Fact (Nat.Prime p)) ↦ ec73929_6895_1_1240 p ec_h0

omit g [Fact p.Prime] in
@[reducible] noncomputable def ec73929_6895_1_1349 :
    (I : Type) → Fintype.{0} I → Finset.{0} I :=
  fun (I : Type) (fin : Fintype.{0} I) ↦ ec73929_6895_1_1242 I fin

omit g [Fact p.Prime] in
@[reducible] noncomputable def ec73929_6895_1_1350 :
    (p : Nat) → Fact (Nat.Prime p) → (I : Type) → I → ZMod p :=
  fun (p : Nat) (ec_h0 : Fact (Nat.Prime p)) (I : Type) ↦ ec73929_6895_1_1247 p ec_h0 I

omit g [Fact p.Prime] in
theorem ec73929_6895_1_1356 :
    ∀ (B K H : Real), OAI.NumberTheory.EffectiveVojta.Jacobian.Gluing.Scale B K H → @LE.le.{0} Real (@Preorder.toLE.{0} Real (@PartialOrder.toPreorder.{0} Real Real.partialOrder)) (@HDiv.hDiv.{0, 0, 0} Real Real Real (@instHDiv.{0} Real (@DivInvMonoid.toDiv.{0} Real (@GroupWithZero.toDivInvMonoid.{0} Real (@DivisionSemiring.toGroupWithZero.{0} Real (@Semifield.toDivisionSemiring.{0} Real (@Field.toSemifield.{0} Real Real.instField)))))) (ec73929_6895_1_86 B) (@OfNat.ofNat.{0} Real (nat_lit 2) (@instOfNatAtLeastTwo.{0} Real (nat_lit 2) (@AddMonoidWithOne.toNatCast.{0} Real (@AddCommMonoidWithOne.toAddMonoidWithOne.{0} Real (@NonAssocSemiring.toAddCommMonoidWithOne.{0} Real (@Semiring.toNonAssocSemiring.{0} Real (@CommSemiring.toSemiring.{0} Real (@Semifield.toCommSemiring.{0} Real (@Field.toSemifield.{0} Real Real.instField))))))) (@Nat.instAtLeastTwoHAddOfNat (@OfNat.ofNat.{0} Nat (nat_lit 1) (instOfNatNat (nat_lit 1))) (@Nat.instNeZeroSucc (@OfNat.ofNat.{0} Nat (nat_lit 0) (instOfNatNat (nat_lit 0)))))))) (ec73929_6895_1_86 B) :=
  fun (B K H : Real) (g : OAI.NumberTheory.EffectiveVojta.Jacobian.Gluing.Scale B K H) ↦ ec73929_6895_1_1255 B K H g

omit g [Fact p.Prime] in
@[reducible] noncomputable def ec73929_6895_1_1444 :
    (p : Nat) → Fact (Nat.Prime p) → SubtractionMonoid.{0} (ZMod p) :=
  fun (p : Nat) (ec_h0 : Fact (Nat.Prime p)) ↦ ec73929_6895_1_1347 p ec_h0

omit g [Fact p.Prime] in
@[reducible] noncomputable def ec73929_6895_1_1445 :
    (p : Nat) → (ec_h0 : Fact (Nat.Prime p)) → @MonoidHom.{0, 0} (ZMod p) (ZMod p) (ec73929_6895_1_107 p ec_h0) (ec73929_6895_1_107 p ec_h0) :=
  fun (p : Nat) (ec_h0 : Fact (Nat.Prime p)) ↦ ec73929_6895_1_1344 p ec_h0

omit g [Fact p.Prime] in
@[reducible] noncomputable def ec73929_6895_1_1446 :
    (I : Type) → Fintype.{0} I → Finset.{0} I :=
  fun (I : Type) (fin : Fintype.{0} I) ↦ ec73929_6895_1_1349 I fin

omit g [Fact p.Prime] in
@[reducible] noncomputable def ec73929_6895_1_1448 :
    (p : Nat) → Fact (Nat.Prime p) → Monoid.{0} (ZMod p) :=
  fun (p : Nat) (ec_h0 : Fact (Nat.Prime p)) ↦ ec73929_6895_1_1348 p ec_h0

omit g [Fact p.Prime] in
@[reducible] noncomputable def ec73929_6895_1_1449 :
    (p : Nat) → Fact (Nat.Prime p) → MulOne.{0} (ZMod p) :=
  fun (p : Nat) (ec_h0 : Fact (Nat.Prime p)) ↦ ec73929_6895_1_1341 p ec_h0

omit g [Fact p.Prime] in
@[reducible] noncomputable def ec73929_6895_1_1450 :
    (p : Nat) → Fact (Nat.Prime p) → ZMod p :=
  fun (p : Nat) (ec_h0 : Fact (Nat.Prime p)) ↦ ec73929_6895_1_1339 p ec_h0

omit g [Fact p.Prime] in
@[reducible] noncomputable def ec73929_6895_1_1452 :
    (p : Nat) → Fact (Nat.Prime p) → (I : Type) → I → ZMod p :=
  fun (p : Nat) (ec_h0 : Fact (Nat.Prime p)) (I : Type) ↦ ec73929_6895_1_1350 p ec_h0 I

omit g [Fact p.Prime] in
theorem ec73929_6895_1_1456 :
    ∀ (B K H : Real), OAI.NumberTheory.EffectiveVojta.Jacobian.Gluing.Scale B K H → @LE.le.{0} Real (@Preorder.toLE.{0} Real (@PartialOrder.toPreorder.{0} Real Real.partialOrder)) (@HDiv.hDiv.{0, 0, 0} Real Real Real (@instHDiv.{0} Real (@DivInvMonoid.toDiv.{0} Real (@GroupWithZero.toDivInvMonoid.{0} Real (@DivisionSemiring.toGroupWithZero.{0} Real (@Semifield.toDivisionSemiring.{0} Real (@Field.toSemifield.{0} Real Real.instField)))))) (ec73929_6895_1_86 B) (@OfNat.ofNat.{0} Real (nat_lit 2) (@instOfNatAtLeastTwo.{0} Real (nat_lit 2) (@AddMonoidWithOne.toNatCast.{0} Real (@AddCommMonoidWithOne.toAddMonoidWithOne.{0} Real (@NonAssocSemiring.toAddCommMonoidWithOne.{0} Real (@Semiring.toNonAssocSemiring.{0} Real (@CommSemiring.toSemiring.{0} Real (@Semifield.toCommSemiring.{0} Real (@Field.toSemifield.{0} Real Real.instField))))))) (@Nat.instAtLeastTwoHAddOfNat (@OfNat.ofNat.{0} Nat (nat_lit 1) (instOfNatNat (nat_lit 1))) (@Nat.instNeZeroSucc (@OfNat.ofNat.{0} Nat (nat_lit 0) (instOfNatNat (nat_lit 0)))))))) (ec73929_6895_1_86 B) :=
  fun (B K H : Real) (g : OAI.NumberTheory.EffectiveVojta.Jacobian.Gluing.Scale B K H) ↦ ec73929_6895_1_1356 B K H g

omit g [Fact p.Prime] in
@[reducible] noncomputable def ec73929_6895_1_1541 :
    (I : Type) → Fintype.{0} I → Finset.{0} I :=
  fun (I : Type) (fin : Fintype.{0} I) ↦ ec73929_6895_1_1446 I fin

omit g [Fact p.Prime] in
@[reducible] noncomputable def ec73929_6895_1_1546 :
    (p : Nat) → Fact (Nat.Prime p) → ZMod p :=
  fun (p : Nat) (ec_h0 : Fact (Nat.Prime p)) ↦ ec73929_6895_1_1450 p ec_h0

omit g [Fact p.Prime] in
@[reducible] noncomputable def ec73929_6895_1_1547 :
    (p : Nat) → Fact (Nat.Prime p) → MulOne.{0} (ZMod p) :=
  fun (p : Nat) (ec_h0 : Fact (Nat.Prime p)) ↦ ec73929_6895_1_1449 p ec_h0

omit g [Fact p.Prime] in
@[reducible] noncomputable def ec73929_6895_1_1548 :
    (p : Nat) → Fact (Nat.Prime p) → Monoid.{0} (ZMod p) :=
  fun (p : Nat) (ec_h0 : Fact (Nat.Prime p)) ↦ ec73929_6895_1_1448 p ec_h0

omit g [Fact p.Prime] in
@[reducible] noncomputable def ec73929_6895_1_1550 :
    (p : Nat) → (ec_h0 : Fact (Nat.Prime p)) → @MonoidHom.{0, 0} (ZMod p) (ZMod p) (ec73929_6895_1_107 p ec_h0) (ec73929_6895_1_107 p ec_h0) :=
  fun (p : Nat) (ec_h0 : Fact (Nat.Prime p)) ↦ ec73929_6895_1_1445 p ec_h0

omit g [Fact p.Prime] in
@[reducible] noncomputable def ec73929_6895_1_1551 :
    (p : Nat) → Fact (Nat.Prime p) → SubtractionMonoid.{0} (ZMod p) :=
  fun (p : Nat) (ec_h0 : Fact (Nat.Prime p)) ↦ ec73929_6895_1_1444 p ec_h0

omit g [Fact p.Prime] in
@[reducible] noncomputable def ec73929_6895_1_1552 :
    (p : Nat) → Fact (Nat.Prime p) → (I : Type) → I → ZMod p :=
  fun (p : Nat) (ec_h0 : Fact (Nat.Prime p)) (I : Type) ↦ ec73929_6895_1_1452 p ec_h0 I

omit g [Fact p.Prime] in
theorem ec73929_6895_1_1556 :
    ∀ (B K H : Real), OAI.NumberTheory.EffectiveVojta.Jacobian.Gluing.Scale B K H → @LE.le.{0} Real (@Preorder.toLE.{0} Real (@PartialOrder.toPreorder.{0} Real Real.partialOrder)) (@HDiv.hDiv.{0, 0, 0} Real Real Real (@instHDiv.{0} Real (@DivInvMonoid.toDiv.{0} Real (@GroupWithZero.toDivInvMonoid.{0} Real (@DivisionSemiring.toGroupWithZero.{0} Real (@Semifield.toDivisionSemiring.{0} Real (@Field.toSemifield.{0} Real Real.instField)))))) (ec73929_6895_1_86 B) (@OfNat.ofNat.{0} Real (nat_lit 2) (@instOfNatAtLeastTwo.{0} Real (nat_lit 2) (@AddMonoidWithOne.toNatCast.{0} Real (@AddCommMonoidWithOne.toAddMonoidWithOne.{0} Real (@NonAssocSemiring.toAddCommMonoidWithOne.{0} Real (@Semiring.toNonAssocSemiring.{0} Real (@CommSemiring.toSemiring.{0} Real (@Semifield.toCommSemiring.{0} Real (@Field.toSemifield.{0} Real Real.instField))))))) (@Nat.instAtLeastTwoHAddOfNat (@OfNat.ofNat.{0} Nat (nat_lit 1) (instOfNatNat (nat_lit 1))) (@Nat.instNeZeroSucc (@OfNat.ofNat.{0} Nat (nat_lit 0) (instOfNatNat (nat_lit 0)))))))) (ec73929_6895_1_86 B) :=
  fun (B K H : Real) (g : OAI.NumberTheory.EffectiveVojta.Jacobian.Gluing.Scale B K H) ↦ ec73929_6895_1_1456 B K H g

omit g [Fact p.Prime] in
@[reducible] noncomputable def ec73929_6895_1_1689 :
    (p : Nat) → Fact (Nat.Prime p) → MulOne.{0} (ZMod p) :=
  fun (p : Nat) (ec_h0 : Fact (Nat.Prime p)) ↦ ec73929_6895_1_1547 p ec_h0

omit g [Fact p.Prime] in
@[reducible] noncomputable def ec73929_6895_1_1690 :
    (p : Nat) → Fact (Nat.Prime p) → Monoid.{0} (ZMod p) :=
  fun (p : Nat) (ec_h0 : Fact (Nat.Prime p)) ↦ ec73929_6895_1_1548 p ec_h0

omit g [Fact p.Prime] in
@[reducible] noncomputable def ec73929_6895_1_1693 :
    (p : Nat) → Fact (Nat.Prime p) → ZMod p :=
  fun (p : Nat) (ec_h0 : Fact (Nat.Prime p)) ↦ ec73929_6895_1_1549 p ec_h0

omit g [Fact p.Prime] in
@[reducible] noncomputable def ec73929_6895_1_1694 :
    (I : Type) → Fintype.{0} I → Finset.{0} I :=
  fun (I : Type) (fin : Fintype.{0} I) ↦ ec73929_6895_1_1541 I fin

omit g [Fact p.Prime] in
@[reducible] noncomputable def ec73929_6895_1_1695 :
    (p : Nat) → (ec_h0 : Fact (Nat.Prime p)) → @MonoidHom.{0, 0} (ZMod p) (ZMod p) (ec73929_6895_1_107 p ec_h0) (ec73929_6895_1_107 p ec_h0) :=
  fun (p : Nat) (ec_h0 : Fact (Nat.Prime p)) ↦ ec73929_6895_1_1550 p ec_h0

omit g [Fact p.Prime] in
@[reducible] noncomputable def ec73929_6895_1_1761 :
    (p : Nat) → (ec_h0 : Fact (Nat.Prime p)) → @MonoidHom.{0, 0} (ZMod p) (ZMod p) (ec73929_6895_1_107 p ec_h0) (ec73929_6895_1_107 p ec_h0) :=
  fun (p : Nat) (ec_h0 : Fact (Nat.Prime p)) ↦ ec73929_6895_1_1695 p ec_h0

omit g [Fact p.Prime] in
@[reducible] noncomputable def ec73929_6895_1_1762 :
    (I : Type) → Fintype.{0} I → Finset.{0} I :=
  fun (I : Type) (fin : Fintype.{0} I) ↦ ec73929_6895_1_1694 I fin

omit g [Fact p.Prime] in
@[reducible] noncomputable def ec73929_6895_1_1763 :
    (p : Nat) → Fact (Nat.Prime p) → Monoid.{0} (ZMod p) :=
  fun (p : Nat) (ec_h0 : Fact (Nat.Prime p)) ↦ ec73929_6895_1_1690 p ec_h0

omit g [Fact p.Prime] in
@[reducible] noncomputable def ec73929_6895_1_1765 :
    (p : Nat) → Fact (Nat.Prime p) → MulOne.{0} (ZMod p) :=
  fun (p : Nat) (ec_h0 : Fact (Nat.Prime p)) ↦ ec73929_6895_1_1689 p ec_h0

omit g [Fact p.Prime] in
@[reducible] noncomputable def ec73929_6895_1_1829 :
    (p : Nat) → (ec_h0 : Fact (Nat.Prime p)) → @MonoidHom.{0, 0} (ZMod p) (ZMod p) (ec73929_6895_1_107 p ec_h0) (ec73929_6895_1_107 p ec_h0) :=
  fun (p : Nat) (ec_h0 : Fact (Nat.Prime p)) ↦ ec73929_6895_1_1761 p ec_h0

omit g [Fact p.Prime] in
@[reducible] noncomputable def ec73929_6895_1_1830 :
    (p : Nat) → Fact (Nat.Prime p) → Monoid.{0} (ZMod p) :=
  fun (p : Nat) (ec_h0 : Fact (Nat.Prime p)) ↦ ec73929_6895_1_1763 p ec_h0

omit g [Fact p.Prime] in
@[reducible] noncomputable def ec73929_6895_1_1832 :
    (I : Type) → Fintype.{0} I → Finset.{0} I :=
  fun (I : Type) (fin : Fintype.{0} I) ↦ ec73929_6895_1_1762 I fin

omit g [Fact p.Prime] in
@[reducible] noncomputable def ec73929_6895_1_1833 :
    (p : Nat) → Fact (Nat.Prime p) → MulOne.{0} (ZMod p) :=
  fun (p : Nat) (ec_h0 : Fact (Nat.Prime p)) ↦ ec73929_6895_1_1765 p ec_h0

end Augmented

end OAI.NumberTheory.EffectiveVojta.Jacobian.Gluing
end
end

section
-- module Solutions.OAIQ844VE.EffectiveVojta_Jacobian_ShortRows
attribute [-instance] _root_.OAI.NumberTheory.Transcendence.Arith.instCharZeroClosureAt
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

/-! ## Monomial estimates -/

/-! ## Target -/

theorem ec27162_7006_1_645 :
    ∀ {m n : Int}, Iff (@Eq.{1} Real (@Int.cast.{0} Real (@AddGroupWithOne.toIntCast.{0} Real ec27162_7006_1_72) m) (@Int.cast.{0} Real (@AddGroupWithOne.toIntCast.{0} Real ec27162_7006_1_72) n)) (@Eq.{1} Int m n) :=
  @Int.cast_inj.{0} Real ec27162_7006_1_72 (@FloorSemiring.instCharZero.{0} Real ec27162_7006_1_29 Real.partialOrder ec27162_7006_1_106)

theorem ec27162_7006_1_875 :
    ∀ (H K : Real) {b c : Prop}, @Eq.{1} Prop (@Ne.{1} Real (ec27162_7006_1_723 H K) ec27162_7006_1_165) b → @Eq.{1} Prop b c → @Eq.{1} Prop (@Ne.{1} Real (ec27162_7006_1_723 H K) ec27162_7006_1_165) c :=
  fun (H K : Real) ↦ @Eq.trans.{1} Prop (@Ne.{1} Real (ec27162_7006_1_723 H K) ec27162_7006_1_165)

/-! ## Lift -/

end OAI.NumberTheory.EffectiveVojta.Jacobian.Gluing.Preparation
end
end

section
-- module Solutions.OAIQ844VE.Transcendence_MatrixApprox_Basic
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

/-!
# Elementary matrix-approximation lemmas

See `Near.mul` for a product rule that only needs norm bounds on
one side of both approximations, e.g., `A` and `B` but not `A'` or `B'`.
-/

section

noncomputable section

namespace OAI.NumberTheory.Transcendence.MatrixApprox

open Matrix
open Real (exp log)

variable {m n p q ι K : Type*} {r s a b : ℝ} {A A' B B' : Matrix m n K}

section rank

variable [Field K] [Fintype n]

namespace LowRank

theorem transpose [Fintype m] (h : LowRank r A) : LowRank r Aᵀ := by
  simpa only [LowRank, rank_transpose] using h

end LowRank
end rank

end OAI.NumberTheory.Transcendence.MatrixApprox
end
end
end

section
-- module Solutions.OAIQ844VE.EffectiveVojta_Obstruction_ShiftCongruences
attribute [-instance] _root_.OAI.NumberTheory.ABC.Decoder.instFintypeAmbient _root_.OAI.NumberTheory.ABC.Decoder.instFintypeAperture
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

/-!
# Hermite shift matrices modulo a prime power

Taylor expansion compares the shifted jet samples with those at a
congruent shift. Modulo `ℓ^b` the output correction factor only mixes
rows at the same node, except possibly in the last `b` rows at each node.

The integral Hermite matrices include a change of basis local to each
node. The matrix at shift zero is triangular there. This yields a
correction to the identity as well as to any congruent target shift.
-/

namespace OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.Precision

open Polynomial Matrix OAI.NumberTheory.ABC.Transport Hermite

variable {R : Type*} [CommRing R] {m ν b : ℕ}

/-- Node-local except possibly in last orders. -/
@[expose] def Banded (b : ℕ) (A : Matrix (Slot m ν) (Slot m ν) R) : Prop :=
  ∀ i j, i.2.val + b ≤ ν → i.1 ≠ j.1 → A i j = 0

/-- Changing shift amounts to a banded output factor. Indeed on multiplying by
a column of the old inverse, interpret the two products as the two sets of
samples of some polynomial. Apply the vanishing observation off-node. -/
theorem change_shift {t₀ t : R} (hu : (t₀ - t) ^ b = 0)
    {B : Matrix (Slot m ν) (Slot m ν) R} (inv : matrix t * B = 1) :
    Banded b (matrix t₀ * B) := by
  intro i j early off
  let f := ∑ k, B k j • fundamental R k
  have eval (x : R) (k : Slot m ν) :
      sample x f k = (matrix (m := m) (ν := ν) x * B) k j := by
    simp only [f, map_sum, map_smul, Finset.sum_apply, Pi.smul_apply, smul_eq_mul,
      mul_apply, matrix, of_apply]
    exact Finset.sum_congr rfl fun _ _ => mul_comm _ _
  rw [← eval, sample_apply, show t₀ + ↑i.1.val = t₀ - t + (t + ↑i.1.val) by abel,
    ← taylor_taylor]
  refine vanish (fun n hn => ?_) hu early
  change sample t f (i.1, (⟨n, hn⟩ : Fin ν)) = 0
  rw [eval, inv, one_apply_ne]
  intro e
  have e' := congrArg Prod.fst e
  exact off e'

variable {ℓ : ℕ}

theorem red_matrix (d : ℕ) (t : ℤ) :
    red d (matrix (m := m) (ν := ν) t) = matrix (t : ZMod d) :=
  matrix_map t _

end OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.Precision
end

section
-- module Solutions.OAIQ844VE.EffectiveVojta_Obstruction_HighPrecisionTransport
attribute [-instance] _root_.OAI.NumberTheory.ABC.Decoder.instFintypeAmbient _root_.OAI.NumberTheory.ABC.Decoder.instFintypeAperture
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

/-!
# Leakage and height after high precision correction

Lift the correction factor of `ShiftCongruences` entrywise to integers.
Except possibly in the last rows at a node, its support is local to
that node. Counting the exceptional rows bounds the leakage. Choosing
least residues bounds the logarithmic height of the matrix.
-/

namespace OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.Precision

open ABC.Transport Hermite ABC.Decoder Transcendence.MatrixApprox Matrix Real

variable {m ν b : ℕ}

theorem count (m ν b : ℕ) (V : Type) [Fintype V] :
    Fintype.card {i : _root_.OAI.NumberTheory.ABC.Transport.Hermite.Slot m ν × V // ν < i.1.2.val + b} ≤ m * b * Fintype.card V := by
  let f (i : {i : _root_.OAI.NumberTheory.ABC.Transport.Hermite.Slot m ν × V // ν < i.1.2.val + b}) : _root_.OAI.NumberTheory.ABC.Transport.Hermite.Slot m b × V :=
    ((i.val.1.1, ⟨ν - i.val.1.2.val, by have := i.property; omega⟩), i.val.2)
  have hf : Function.Injective f := by
    intro i j e
    simp only [f, Prod.mk.injEq, Fin.mk.injEq] at e
    exact Subtype.ext (Prod.ext (Prod.ext e.1.1 (Fin.ext (by omega))) e.2)
  simpa only [_root_.OAI.NumberTheory.ABC.Transport.Hermite.Slot, Fintype.card_prod, Fintype.card_fin] using Fintype.card_le_of_injective f hf

end OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.Precision
end

section
-- module Solutions.OAIQ844VE.EffectiveVojta_Obstruction_ProbeParameters
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

/-!
# Parameters for the one-target obstruction

`ProbeParameters` specifies the scales, the height `H` and the auxiliary primes
in the arithmetic obstruction `ProbeObstruction`.
-/

section
noncomputable section

namespace OAI.NumberTheory.EffectiveVojta.Obstruction

open Real (exp log)

/-- Fixed-scale parameters for the one-target obstruction. -/
structure ProbeParameters where
  /-- `σ.S`: master scale for radii, savings, Witt length etc.;
  `σ.n`: number of channels; `σ.N`: number of labels. -/
  σ : OAI.NumberTheory.ABC.Scale
  /-- Witt length. -/
  s : ℕ
  s_lo : 10 ^ 6 ≤ s
  s_hi : s ≤ σ.S
  /-- Digit parameter. -/
  K : ℝ
  K_lo : exp (exp (exp σ.S)) ≤ K
  n_lo : exp K ≤ σ.n
  /-- Height. -/
  H : ℝ
  H_lo : exp (exp σ.n) ≤ H
  /-- Target label. Every other label is called a helper. -/
  star : Fin σ.N
  /-- Simulation prime assigned to each helper.
  (Value at the target irrelevant.) -/
  prime : Fin σ.N → ℕ
  prime_prime : ∀ i, i ≠ star → (prime i).Prime
  prime_distinct : ∀ i j, i ≠ star → j ≠ star → i ≠ j → prime i ≠ prime j
  prime_lo : ∀ i, i ≠ star → exp (-400 * (σ.n * σ.B)) * H ≤ log (prime i)
  prime_hi : ∀ i, i ≠ star → log (prime i) ≤ exp (-399 * (σ.n * σ.B)) * H

/-- Governs the helper count and activation length. -/
def ProbeParameters.X (P : ProbeParameters) : ℝ := P.σ.n * P.σ.B

/-- Simulation precision (`prime i`-adic) at degree parameter `T`. -/
def ProbeParameters.prec (P : ProbeParameters) (T : ℕ) : ℕ :=
  ⌊exp (-10 * P.X) * T⌋₊

end OAI.NumberTheory.EffectiveVojta.Obstruction
end
end
end

section
-- module Solutions.OAIQ844VE.EffectiveVojta_Obstruction_TransportNetwork
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

/-!
# Transport networks at the simulation primes

The first integral transport is common to all labels. The second has
a smaller leakage allowance. At each helper its matrix must agree
with the target matrix modulo a power of the simulation prime.

After fixing the parameters, including the height `P.H`, the degree
parameters `T` and `q` grow in bounded proportion. The list length
is polynomial in `q` with an exponent that may depend on `P`.
-/

section
noncomputable section

namespace OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport

open OAI.NumberTheory.ABC Decoder Transport Real Filter

variable (P : ProbeParameters)

theorem s_ne_zero : NeZero P.s :=
  ⟨ne_of_gt (lt_of_lt_of_le (by positivity) P.s_lo)⟩

attribute [local instance] s_ne_zero

/-- Target height scale vs. helper height allowance. -/
def height (T : ℕ) (i : Fin P.σ.N) : ℝ :=
  if i = P.star then T * P.H else exp (-210 * P.X) * (T * P.H)

end OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport
end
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

open OAI.NumberTheory.ABC Decoder Transport Real

variable (P : ProbeParameters)

@[reducible] noncomputable def ec74239_1292_1_4 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 40000000004) (nat_lit 1)

@[reducible] noncomputable def ec74239_1292_1_21 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 40000000004) ec74239_1292_1_4

@[reducible] noncomputable def ec74239_1292_1_28 :
    Nat → Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.neg ec74239_1292_1_21

@[reducible] noncomputable def ec74239_1292_1_33 :
    Nat → Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.pos ec74239_1292_1_21

@[reducible] noncomputable def ec74239_1292_1_37 :
    Nat :=
  ec74239_1292_1_33 (nat_lit 1)

@[reducible] noncomputable def ec74239_1292_1_41 :
    Nat :=
  ec74239_1292_1_28 (nat_lit 1)

@[reducible] noncomputable def ec74239_1292_1_43 :
    Real :=
  OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale (nat_lit 1048576) ec74239_1292_1_31

@[reducible] noncomputable def ec74239_1292_1_46 :
    Real :=
  OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale (nat_lit 7) ec74239_1292_1_31

@[reducible] noncomputable def ec74239_1292_1_47 :
    Real :=
  OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale (nat_lit 10000000000) ec74239_1292_1_31

@[reducible] noncomputable def ec74239_1292_1_48 :
    Real :=
  OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale (nat_lit 18446744073709551616) ec74239_1292_1_31

theorem ec74239_1292_1_50 :
    ∀ (b c : Real), @LE.le.{0} Real Real.instLE ec74239_1292_1_47 b → @LE.le.{0} Real Real.instLE b c → @LE.le.{0} Real Real.instLE ec74239_1292_1_47 c :=
  OAI.NumberTheory.Transcendence.Arith.Scl.chainWW ec74239_1292_1_47

@[reducible] noncomputable def ec74239_1292_1_57 :
    Nat :=
  Nat.mul (nat_lit 10000000000) ec74239_1292_1_41

@[reducible] noncomputable def ec74239_1292_1_58 :
    Nat :=
  Nat.add (nat_lit 0) ec74239_1292_1_37

@[reducible] noncomputable def ec74239_1292_1_59 :
    Nat :=
  ec74239_1292_1_33 ec74239_1292_1_4

@[reducible] noncomputable def ec74239_1292_1_74 :
    Nat :=
  Nat.mul (Nat.succ (nat_lit 9999999999)) ec74239_1292_1_58

@[reducible] noncomputable def ec74239_1292_1_98 :
    Nat :=
  Nat.add ec74239_1292_1_57 ec74239_1292_1_59

@[reducible] noncomputable def ec74239_1364_1_8 :
    Real :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Rules.Scale.K Bool.true (nat_lit 5) (nat_lit 1)

@[reducible] noncomputable def ec74239_1364_1_9 :
    Real :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Rules.Scale.K Bool.true (nat_lit 9765625) (nat_lit 1)

@[reducible] noncomputable def ec74239_1364_1_10 :
    Real :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Rules.Scale.K Bool.true (nat_lit 2) (nat_lit 1)

@[reducible] noncomputable def ec74239_1364_1_11 :
    Real :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Rules.Scale.K Bool.true (nat_lit 10000000000) (nat_lit 1)

@[reducible] noncomputable def ec74239_1364_1_18 :
    Real :=
  OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale (nat_lit 10) ec74239_1364_1_10

@[reducible] noncomputable def ec74239_1364_1_76 :
    Real :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.true ec74239_1364_1_73

theorem ec74239_1451_1_32 :
    ∀ (b c : Real), @LT.lt.{0} Real Real.instLT ec74239_1451_1_24 b → @LE.le.{0} Real Real.instLE b c → @LT.lt.{0} Real Real.instLT ec74239_1451_1_24 c :=
  OAI.NumberTheory.Transcendence.Arith.Scl.chainSW ec74239_1451_1_24

@[reducible] noncomputable def ec74239_1451_1_34 :
    Real :=
  OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale (nat_lit 1048576) ec74239_1451_1_24

@[reducible] noncomputable def ec74239_1451_1_35 :
    Real :=
  OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale (nat_lit 32) ec74239_1451_1_24

@[reducible] noncomputable def ec74239_1451_1_36 :
    Real :=
  OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale (nat_lit 4) ec74239_1451_1_24

@[reducible] noncomputable def ec74239_1451_1_37 :
    Real :=
  OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale (nat_lit 2) ec74239_1451_1_24

@[reducible] noncomputable def ec74239_1451_1_38 :
    Real :=
  OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale (nat_lit 7) ec74239_1451_1_24

@[reducible] noncomputable def ec74239_1451_1_39 :
    Real :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.false ec74239_1451_1_24

@[reducible] noncomputable def ec74239_1451_1_45 :
    Real → Real :=
  OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.add ec74239_1451_1_39

theorem ec74239_1451_1_49 :
    ∀ (b c : Real), @LT.lt.{0} Real Real.instLT ec74239_1451_1_37 b → @LE.le.{0} Real Real.instLE b c → @LT.lt.{0} Real Real.instLT ec74239_1451_1_37 c :=
  OAI.NumberTheory.Transcendence.Arith.Scl.chainSW ec74239_1451_1_37

@[reducible] noncomputable def ec74239_1547_1_29 :
    Real :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Rules.Scale.K Bool.false (nat_lit 2) (nat_lit 1)

@[reducible] noncomputable def ec74239_1547_1_30 :
    Real :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Rules.Scale.K Bool.false (nat_lit 5) (nat_lit 1)

@[reducible] noncomputable def ec74239_1547_1_31 :
    Real :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Rules.Scale.K Bool.false (nat_lit 9765625) (nat_lit 1)

@[reducible] noncomputable def ec74239_1547_1_32 :
    Real :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Rules.Scale.K Bool.false (nat_lit 10000000000) (nat_lit 1)

@[reducible] noncomputable def ec74239_1547_1_56 :
    Real :=
  OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale (nat_lit 1280) ec74239_1547_1_31

@[reducible] noncomputable def ec74239_1547_1_57 :
    Real :=
  OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale (nat_lit 256) ec74239_1547_1_32

@[reducible] noncomputable def ec74239_1547_1_59 :
    Real :=
  OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale (nat_lit 100) ec74239_1547_1_29

@[reducible] noncomputable def ec74239_1547_1_60 :
    Real :=
  OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale (nat_lit 12800) ec74239_1547_1_30

@[reducible] noncomputable def ec74239_1547_1_61 :
    Real :=
  OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale (nat_lit 10) ec74239_1547_1_29

@[reducible] noncomputable def ec74239_1547_1_87 :
    Real :=
  OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale (nat_lit 69) ec74239_1547_1_53

@[reducible] noncomputable def ec74239_1547_1_88 :
    Real :=
  OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale (nat_lit 1048576) ec74239_1547_1_53

@[reducible] noncomputable def ec74239_1547_1_90 :
    Real :=
  OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale (nat_lit 18446744073709551616) ec74239_1547_1_53

@[reducible] noncomputable def ec74239_1547_1_94 :
    Real :=
  OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale (nat_lit 7) ec74239_1547_1_53

@[reducible] noncomputable def ec74239_1547_1_99 :
    Real :=
  OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale (nat_lit 20493) ec74239_1547_1_53

@[reducible] noncomputable def ec74239_1547_1_100 :
    Real :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.false ec74239_1547_1_53

@[reducible] noncomputable def ec74239_1547_1_102 :
    Real :=
  OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale (nat_lit 205275) ec74239_1547_1_53

@[reducible] noncomputable def ec74239_1547_1_103 :
    Real :=
  OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale (nat_lit 5865) ec74239_1547_1_53

@[reducible] noncomputable def ec74239_1547_1_105 :
    Real :=
  OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale (nat_lit 70) ec74239_1547_1_53

@[reducible] noncomputable def ec74239_1547_1_341 :
    Real :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.false ec74239_1547_1_328

@[reducible] noncomputable def ec74239_1547_1_353 :
    Real :=
  OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale (nat_lit 256) ec74239_1547_1_341

@[reducible] noncomputable def ec74239_1830_1_6 :
    Real :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Rules.Scale.K Bool.false (nat_lit 9765625) (nat_lit 1)

@[reducible] noncomputable def ec74239_1830_1_8 :
    Real :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Rules.Scale.K Bool.false (nat_lit 2) (nat_lit 1)

@[reducible] noncomputable def ec74239_1830_1_9 :
    Real :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Rules.Scale.K Bool.false (nat_lit 10000000000) (nat_lit 1)

@[reducible] noncomputable def ec74239_1830_1_10 :
    Real :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Rules.Scale.K Bool.false (nat_lit 5) (nat_lit 1)

@[reducible] noncomputable def ec74239_1830_1_18 :
    Real :=
  OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale (nat_lit 10) ec74239_1830_1_8

@[reducible] noncomputable def ec74239_1830_1_25 :
    Real :=
  OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale (nat_lit 1048576) ec74239_1830_1_21

@[reducible] noncomputable def ec74239_1830_1_75 :
    Real :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.false ec74239_1830_1_71

namespace Setup

variable {P}

@[reducible] noncomputable def ec74239_2671_1_14 :
    Real :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Rules.Scale.K Bool.false (nat_lit 5) (nat_lit 1)

@[reducible] noncomputable def ec74239_2671_1_15 :
    Real :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Rules.Scale.K Bool.false (nat_lit 2) (nat_lit 1)

@[reducible] noncomputable def ec74239_2671_1_16 :
    Real :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Rules.Scale.K Bool.false (nat_lit 15625) (nat_lit 1)

@[reducible] noncomputable def ec74239_2671_1_17 :
    Real :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Rules.Scale.K Bool.false (nat_lit 1000000) (nat_lit 1)

@[reducible] noncomputable def ec74239_2671_1_32 :
    Real :=
  OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale (nat_lit 6) ec74239_2671_1_15

@[reducible] noncomputable def ec74239_2671_1_46 :
    Real :=
  ec74239_2671_1_0 ec74239_2671_1_22

@[reducible] noncomputable def ec74239_2671_1_48 :
    Real :=
  ec74239_2671_1_0 ec74239_2671_1_26

@[reducible] noncomputable def ec74239_2671_1_50 :
    Real :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.false ec74239_2671_1_33

@[reducible] noncomputable def ec74239_2671_1_53 :
    Real :=
  OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale (nat_lit 1048576) ec74239_2671_1_33

@[reducible] noncomputable def ec74239_2671_1_59 :
    Real :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.false ec74239_2671_1_48

@[reducible] noncomputable def ec74239_2671_1_93 :
    Real :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.false (@OfNat.ofNat.{0} Real (nat_lit 2) (@instOfNatAtLeastTwo.{0} Real (nat_lit 2) Real.instNatCast (@Nat.instAtLeastTwoHAddOfNat ec74239_2671_1_26 (@Nat.instNeZeroSucc ec74239_2671_1_22))))

theorem ec74239_2671_1_102 :
    OAI.NumberTheory.Transcendence.Arith.Scl.Rules.Scale (@Nat.cast.{0} Real Real.instNatCast ec74239_2671_1_96) (@OfNat.ofNat.{0} Real (nat_lit 1) (@One.toOfNat1.{0} Real Real.instOne)) Bool.false ec74239_2671_1_96 (@OfNat.ofNat.{0} Nat (nat_lit 1) (instOfNatNat (nat_lit 1))) :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Rules.Scale.nat ec74239_2671_1_96

theorem ec74239_2671_1_104 :
    @Eq.{1} Real (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.Scale.coeff (@HAdd.hAdd.{0, 0, 0} Nat Nat Nat (@instHAdd.{0} Nat instAddNat) (nat_lit 0) (@OfNat.ofNat.{0} Nat (nat_lit 1) (instOfNatNat (nat_lit 1)))) ec74239_2671_1_48) (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.sgn Bool.false (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.Scale.coeff (nat_lit 1) ec74239_2671_1_33)) :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Rules.Scale.linear ec74239_2671_1_48 ec74239_2671_1_33 Bool.false (nat_lit 1) (nat_lit 0) (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.Scale.nat ec74239_2671_1_26)

@[reducible] noncomputable def ec74239_2671_1_107 :
    Real :=
  ec74239_2671_1_0 ec74239_2671_1_96

@[reducible] noncomputable def ec74239_2671_1_110 :
    Real :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.false ec74239_2671_1_107

theorem ec74239_2671_1_154 :
    @LT.lt.{0} Real Real.instLT OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.zero ec74239_2671_1_48 :=
  OAI.NumberTheory.Transcendence.Arith.Scl.chainSW OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.zero ec74239_2671_1_33 ec74239_2671_1_48 OAI.NumberTheory.Transcendence.Arith.Scl.Rules.one_rule (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.eqGe ec74239_2671_1_48 ec74239_2671_1_33 ec74239_2671_1_104)

@[reducible] noncomputable def ec74239_2838_1_15 :
    Real :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Rules.Scale.K Bool.false (nat_lit 2) (nat_lit 1)

@[reducible] noncomputable def ec74239_2838_1_16 :
    Real :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Rules.Scale.K Bool.false (nat_lit 1000000) (nat_lit 1)

@[reducible] noncomputable def ec74239_2838_1_17 :
    Real :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Rules.Scale.K Bool.false (nat_lit 15625) (nat_lit 1)

@[reducible] noncomputable def ec74239_2838_1_19 :
    Real :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Rules.Scale.K Bool.false (nat_lit 5) (nat_lit 1)

@[reducible] noncomputable def ec74239_2838_1_34 :
    Real :=
  OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale (nat_lit 6) ec74239_2838_1_15

@[reducible] noncomputable def ec74239_2838_1_47 :
    Real :=
  OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale (nat_lit 1048576) ec74239_2838_1_33

theorem ec74239_2838_1_90 :
    OAI.NumberTheory.Transcendence.Arith.Scl.Rules.Scale (@Nat.cast.{0} Real Real.instNatCast ec74239_2838_1_85) (@OfNat.ofNat.{0} Real (nat_lit 1) (@One.toOfNat1.{0} Real Real.instOne)) Bool.false ec74239_2838_1_85 (@OfNat.ofNat.{0} Nat (nat_lit 1) (instOfNatNat (nat_lit 1))) :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Rules.Scale.nat ec74239_2838_1_85

@[reducible] noncomputable def ec74239_2838_1_96 :
    Real :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.false ec74239_2838_1_94

@[reducible] noncomputable def ec74239_2993_1_16 :
    Real :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Rules.Scale.K Bool.false (nat_lit 2) (nat_lit 1)

@[reducible] noncomputable def ec74239_2993_1_17 :
    Real :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Rules.Scale.K Bool.false (nat_lit 8) (nat_lit 1)

@[reducible] noncomputable def ec74239_2993_1_52 :
    Real :=
  OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale (nat_lit 10000000000) ec74239_2993_1_33

@[reducible] noncomputable def ec74239_2993_1_54 :
    Real :=
  OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale (nat_lit 1048576) ec74239_2993_1_33

@[reducible] noncomputable def ec74239_2993_1_102 :
    Real :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.false (@OfNat.ofNat.{0} Real (nat_lit 2) (@instOfNatAtLeastTwo.{0} Real (nat_lit 2) Real.instNatCast (@Nat.instAtLeastTwoHAddOfNat ec74239_2993_1_24 (@Nat.instNeZeroSucc (@OfNat.ofNat.{0} Nat (nat_lit 0) (instOfNatNat (nat_lit 0)))))))

@[reducible] noncomputable def ec74239_3176_1_36 :
    Real :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Rules.Scale.K Bool.false (nat_lit 15625) (nat_lit 1)

@[reducible] noncomputable def ec74239_3176_1_39 :
    Real :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Rules.Scale.K Bool.false (nat_lit 1000000) (nat_lit 1)

@[reducible] noncomputable def ec74239_3176_1_43 :
    Real :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Rules.Scale.K Bool.false (nat_lit 5) (nat_lit 1)

@[reducible] noncomputable def ec74239_3176_1_44 :
    Real :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Rules.Scale.K Bool.false (nat_lit 2) (nat_lit 1)

@[reducible] noncomputable def ec74239_3176_1_45 :
    Real :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Rules.Scale.K Bool.false (nat_lit 8) (nat_lit 1)

@[reducible] noncomputable def ec74239_3176_1_70 :
    Real :=
  OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale (nat_lit 6) ec74239_3176_1_44

@[reducible] noncomputable def ec74239_3176_1_75 :
    Real :=
  OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale (nat_lit 100) ec74239_3176_1_44

@[reducible] noncomputable def ec74239_3176_1_76 :
    Real :=
  OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale (nat_lit 6400) ec74239_3176_1_36

@[reducible] noncomputable def ec74239_3176_1_77 :
    Real :=
  OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale (nat_lit 6) ec74239_3176_1_43

@[reducible] noncomputable def ec74239_3176_1_78 :
    Real :=
  OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale (nat_lit 256) ec74239_3176_1_43

@[reducible] noncomputable def ec74239_3176_1_82 :
    Real :=
  OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale (nat_lit 12800) ec74239_3176_1_43

@[reducible] noncomputable def ec74239_3176_1_85 :
    Real :=
  OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale (nat_lit 256) ec74239_3176_1_39

@[reducible] noncomputable def ec74239_3176_1_119 :
    Real :=
  OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale (nat_lit 7) ec74239_3176_1_83

@[reducible] noncomputable def ec74239_3176_1_122 :
    Real :=
  OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale (nat_lit 18446744073709551616) ec74239_3176_1_83

@[reducible] noncomputable def ec74239_3176_1_124 :
    Real :=
  OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale (nat_lit 61479) ec74239_3176_1_83

@[reducible] noncomputable def ec74239_3176_1_126 :
    Real :=
  OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale (nat_lit 20493) ec74239_3176_1_83

@[reducible] noncomputable def ec74239_3176_1_128 :
    Real :=
  OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale (nat_lit 3519) ec74239_3176_1_83

@[reducible] noncomputable def ec74239_3176_1_129 :
    Real :=
  OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale (nat_lit 69) ec74239_3176_1_83

@[reducible] noncomputable def ec74239_3176_1_131 :
    Real :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.false ec74239_3176_1_83

@[reducible] noncomputable def ec74239_3176_1_135 :
    Real :=
  OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale (nat_lit 1048576) ec74239_3176_1_83

@[reducible] noncomputable def ec74239_3176_1_138 :
    Real :=
  OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale (nat_lit 263925) ec74239_3176_1_83

@[reducible] noncomputable def ec74239_3176_1_199 :
    Real :=
  OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.add ec74239_3176_1_70 ec74239_3176_1_36

theorem ec74239_3176_1_227 :
    @Eq.{1} Real (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.Scale.K Bool.false (nat_lit 1000000) (@OfNat.ofNat.{0} Nat (nat_lit 1) (instOfNatNat (nat_lit 1)))) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.add (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale (nat_lit 6) (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.Scale.K Bool.false (nat_lit 2) (@OfNat.ofNat.{0} Nat (nat_lit 1) (instOfNatNat (nat_lit 1))))) (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.Scale.K Bool.false (nat_lit 15625) (@OfNat.ofNat.{0} Nat (nat_lit 1) (instOfNatNat (nat_lit 1))))) :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Rules.Scale.Kproduct Bool.false (nat_lit 1000000) (nat_lit 6) (nat_lit 2) (nat_lit 15625) (@Eq.refl.{1} Bool Bool.true) (@Eq.refl.{1} Bool Bool.true)

@[reducible] noncomputable def ec74239_3176_1_317 :
    Real :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.false (@OfNat.ofNat.{0} Real (nat_lit 2) (@instOfNatAtLeastTwo.{0} Real (nat_lit 2) Real.instNatCast (@Nat.instAtLeastTwoHAddOfNat ec74239_3176_1_66 (@Nat.instNeZeroSucc (@OfNat.ofNat.{0} Nat (nat_lit 0) (instOfNatNat (nat_lit 0)))))))

@[reducible] noncomputable def ec74239_3176_1_326 :
    Real :=
  OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale (nat_lit 10) ec74239_3176_1_317

@[reducible] noncomputable def ec74239_3176_1_329 :
    Real :=
  OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale (nat_lit 594) ec74239_3176_1_317

@[reducible] noncomputable def ec74239_3176_1_330 :
    Real :=
  OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale (nat_lit 64) ec74239_3176_1_317

@[reducible] noncomputable def ec74239_3176_1_331 :
    Real :=
  OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale (nat_lit 100) ec74239_3176_1_317

@[reducible] noncomputable def ec74239_3176_1_335 :
    Real :=
  OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale (nat_lit 7) ec74239_3176_1_317

theorem ec74239_3176_1_336 :
    OAI.NumberTheory.Transcendence.Arith.Scl.Rules.Scale (@Nat.cast.{0} Real Real.instNatCast ec74239_3176_1_323) (@OfNat.ofNat.{0} Real (nat_lit 1) (@One.toOfNat1.{0} Real Real.instOne)) Bool.false ec74239_3176_1_323 (@OfNat.ofNat.{0} Nat (nat_lit 1) (instOfNatNat (nat_lit 1))) :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Rules.Scale.nat ec74239_3176_1_323

@[reducible] noncomputable def ec74239_3176_1_366 :
    Real :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.false ec74239_3176_1_347

@[reducible] noncomputable def ec74239_3176_1_374 :
    Real :=
  OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale (nat_lit 256) ec74239_3176_1_366

@[reducible] noncomputable def ec74239_3176_1_401 :
    Real :=
  OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.add ec74239_3176_1_131 ec74239_3176_1_330

theorem ec74239_3176_1_540 :
    @Eq.{1} Real (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.false ec74239_3176_1_347) (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.Scale.K Bool.false (nat_lit 1000000) (nat_lit 1)) :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Rules.Scale.liftUnit Bool.false ec74239_3176_1_347 Bool.false (nat_lit 1000000) (nat_lit 1) ec74239_3176_1_336

end Setup

variable {P} {ι : Type} [Fintype ι]

variable {R S : Matrix ι ι ℤ}
  {d e : ℝ}

omit [Fintype ι] in
@[reducible] noncomputable def ec74239_5041_1_10 :
    Real → Real :=
  fun (L : Real) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.false L

omit [Fintype ι] in
@[reducible] noncomputable def ec74239_5041_1_25 :
    Real :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Rules.Scale.K Bool.false (nat_lit 2) (nat_lit 1)

omit [Fintype ι] in
@[reducible] noncomputable def ec74239_5041_1_26 :
    Real :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Rules.Scale.K Bool.false (nat_lit 5) (nat_lit 1)

omit [Fintype ι] in
@[reducible] noncomputable def ec74239_5041_1_27 :
    Real :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Rules.Scale.K Bool.false (nat_lit 1000000) (nat_lit 1)

omit [Fintype ι] in
@[reducible] noncomputable def ec74239_5041_1_28 :
    Real :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Rules.Scale.K Bool.false (nat_lit 4) (nat_lit 1)

omit [Fintype ι] in
@[reducible] noncomputable def ec74239_5041_1_29 :
    Real :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Rules.Scale.K Bool.false (nat_lit 15625) (nat_lit 1)

omit [Fintype ι] in
@[reducible] noncomputable def ec74239_5041_1_53 :
    Real :=
  OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale (nat_lit 100) ec74239_5041_1_25

omit [Fintype ι] in
@[reducible] noncomputable def ec74239_5041_1_55 :
    Real :=
  OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale (nat_lit 6) ec74239_5041_1_25

omit [Fintype ι] in
@[reducible] noncomputable def ec74239_5041_1_58 :
    Real :=
  OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale (nat_lit 12800) ec74239_5041_1_26

omit [Fintype ι] in
@[reducible] noncomputable def ec74239_5041_1_59 :
    Real :=
  OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale (nat_lit 256) ec74239_5041_1_27

omit [Fintype ι] in
@[reducible] noncomputable def ec74239_5041_1_61 :
    Real :=
  OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale (nat_lit 6400) ec74239_5041_1_29

omit [Fintype ι] in
@[reducible] noncomputable def ec74239_5041_1_84 :
    Real :=
  OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale (nat_lit 70) ec74239_5041_1_49

omit [Fintype ι] in
@[reducible] noncomputable def ec74239_5041_1_87 :
    Real :=
  OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale (nat_lit 69) ec74239_5041_1_49

omit [Fintype ι] in
@[reducible] noncomputable def ec74239_5041_1_88 :
    Real :=
  OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale (nat_lit 20493) ec74239_5041_1_49

omit [Fintype ι] in
@[reducible] noncomputable def ec74239_5041_1_89 :
    Real :=
  OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale (nat_lit 18446744073709551616) ec74239_5041_1_49

omit [Fintype ι] in
@[reducible] noncomputable def ec74239_5041_1_90 :
    Real :=
  OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale (nat_lit 7) ec74239_5041_1_49

omit [Fintype ι] in
@[reducible] noncomputable def ec74239_5041_1_92 :
    Real :=
  OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale (nat_lit 3519) ec74239_5041_1_49

omit [Fintype ι] in
@[reducible] noncomputable def ec74239_5041_1_93 :
    Real :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.false ec74239_5041_1_49

omit [Fintype ι] in
@[reducible] noncomputable def ec74239_5041_1_94 :
    Real :=
  OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale (nat_lit 61479) ec74239_5041_1_49

omit [Fintype ι] in
@[reducible] noncomputable def ec74239_5041_1_96 :
    Real :=
  OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale (nat_lit 1048576) ec74239_5041_1_49

omit [Fintype ι] in
@[reducible] noncomputable def ec74239_5041_1_98 :
    Real :=
  OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale (nat_lit 263925) ec74239_5041_1_49

omit [Fintype ι] in
theorem ec74239_5041_1_267 :
    OAI.NumberTheory.Transcendence.Arith.Scl.Rules.Scale (@Nat.cast.{0} Real Real.instNatCast ec74239_5041_1_259) (@OfNat.ofNat.{0} Real (nat_lit 1) (@One.toOfNat1.{0} Real Real.instOne)) Bool.false ec74239_5041_1_259 (@OfNat.ofNat.{0} Nat (nat_lit 1) (instOfNatNat (nat_lit 1))) :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Rules.Scale.nat ec74239_5041_1_259

omit [Fintype ι] in
@[reducible] noncomputable def ec74239_5041_1_292 :
    Real :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.false ec74239_5041_1_280

omit [Fintype ι] in
@[reducible] noncomputable def ec74239_5041_1_306 :
    Real :=
  OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale (nat_lit 256) ec74239_5041_1_292

end OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport
end
end
end

section
-- module Solutions.OAIQ844VE.EffectiveVojta_Obstruction_HermiteCost
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

/-!
# Bounds on Hermite transport after congruence correction

At interpolation parameter `f` the jet length is about `f^5 * q`.
The resulting normalized leakage, including the correction, is at
most `f^4`. The target shifts have absolute value at most `exp (f^100 * H)`.
The helpers use smaller shifts, of log size at most `span P 360`.
The row sums of each corrected matrix have log size at most `f^4`
times the rate at its label.

The uncorrected estimate is `ABC.Transport.Hermite.Fits.good`.
-/

noncomputable section

namespace OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport

open OAI.NumberTheory.ABC Decoder Transport Real

open Hermite Filter

variable {P : ProbeParameters}
  {f : ℝ}
  {m ν : ℕ}

@[reducible] noncomputable def ec85815_2805_1_2 :
    Real → Real :=
  fun (f : Real) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.false f

theorem ec85815_2805_1_11 :
    ∀ (f : Real) (n : Nat), @Eq.{1} Bool (Nat.ble (@OfNat.ofNat.{0} Nat (nat_lit 1) (instOfNatNat (nat_lit 1))) n) Bool.true → And (@LE.le.{0} Real Real.instLE (@OfNat.ofNat.{0} Real (nat_lit 0) (@Zero.toOfNat0.{0} Real Real.instZero)) f → @LE.le.{0} Real Real.instLE (@OfNat.ofNat.{0} Real (nat_lit 0) (@Zero.toOfNat0.{0} Real Real.instZero)) (@HPow.hPow.{0, 0, 0} Real Nat Real (@instHPow.{0, 0} Real Nat (@NPow.toPow.{0} Real (@Monoid.toNPow.{0} Real Real.instMonoid))) f n)) (And (@LT.lt.{0} Real Real.instLT (@OfNat.ofNat.{0} Real (nat_lit 0) (@Zero.toOfNat0.{0} Real Real.instZero)) f → @LT.lt.{0} Real Real.instLT (@OfNat.ofNat.{0} Real (nat_lit 0) (@Zero.toOfNat0.{0} Real Real.instZero)) (@HPow.hPow.{0, 0, 0} Real Nat Real (@instHPow.{0, 0} Real Nat (@NPow.toPow.{0} Real (@Monoid.toNPow.{0} Real Real.instMonoid))) f n)) (And (@Eq.{1} Real (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.false (@HPow.hPow.{0, 0, 0} Real Nat Real (@instHPow.{0, 0} Real Nat (@NPow.toPow.{0} Real (@Monoid.toNPow.{0} Real Real.instMonoid))) f n)) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale n (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.false f))) (@LE.le.{0} Real Real.instLE (@OfNat.ofNat.{0} Real (nat_lit 0) (@Zero.toOfNat0.{0} Real Real.instZero)) f → @LE.le.{0} Real Real.instLE f (@OfNat.ofNat.{0} Real (nat_lit 0) (@Zero.toOfNat0.{0} Real Real.instZero)) → @Eq.{1} Real (@HPow.hPow.{0, 0, 0} Real Nat Real (@instHPow.{0, 0} Real Nat (@NPow.toPow.{0} Real (@Monoid.toNPow.{0} Real Real.instMonoid))) f n) (@OfNat.ofNat.{0} Real (nat_lit 0) (@Zero.toOfNat0.{0} Real Real.instZero))))) :=
  fun (f : Real) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Rules.npowLit Bool.false f

@[reducible] noncomputable def ec85815_2805_1_25 :
    Real :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Rules.Scale.K Bool.false (nat_lit 15625) (nat_lit 1)

@[reducible] noncomputable def ec85815_2805_1_26 :
    Real :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Rules.Scale.K Bool.false (nat_lit 5) (nat_lit 1)

@[reducible] noncomputable def ec85815_2805_1_27 :
    Real :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Rules.Scale.K Bool.false (nat_lit 1000000) (nat_lit 1)

@[reducible] noncomputable def ec85815_2805_1_28 :
    Real :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Rules.Scale.K Bool.false (nat_lit 2) (nat_lit 1)

@[reducible] noncomputable def ec85815_2805_1_47 :
    Real :=
  OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale (nat_lit 256) ec85815_2805_1_26

@[reducible] noncomputable def ec85815_2805_1_48 :
    Real :=
  OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale (nat_lit 6) ec85815_2805_1_28

@[reducible] noncomputable def ec85815_2805_1_49 :
    Real :=
  OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale (nat_lit 6) ec85815_2805_1_26

@[reducible] noncomputable def ec85815_2805_1_67 :
    Real :=
  OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale (nat_lit 1048576) ec85815_2805_1_52

@[reducible] noncomputable def ec85815_2805_1_69 :
    Real :=
  OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale (nat_lit 69) ec85815_2805_1_52

@[reducible] noncomputable def ec85815_2805_1_84 :
    Real :=
  OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.add ec85815_2805_1_48 ec85815_2805_1_25

theorem ec85815_2805_1_91 :
    @Eq.{1} Real (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.Scale.K Bool.false (nat_lit 1000000) (@OfNat.ofNat.{0} Nat (nat_lit 1) (instOfNatNat (nat_lit 1)))) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.add (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale (nat_lit 6) (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.Scale.K Bool.false (nat_lit 2) (@OfNat.ofNat.{0} Nat (nat_lit 1) (instOfNatNat (nat_lit 1))))) (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.Scale.K Bool.false (nat_lit 15625) (@OfNat.ofNat.{0} Nat (nat_lit 1) (instOfNatNat (nat_lit 1))))) :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Rules.Scale.Kproduct Bool.false (nat_lit 1000000) (nat_lit 6) (nat_lit 2) (nat_lit 15625) (@Eq.refl.{1} Bool Bool.true) (@Eq.refl.{1} Bool Bool.true)

@[reducible] noncomputable def ec85815_2805_1_117 :
    Real → Real :=
  fun (f : Real) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.false (ec85815_2805_1_102 f)

@[reducible] noncomputable def ec85815_2805_1_120 :
    Real → Real :=
  fun (f : Real) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.false (ec85815_2805_1_103 f)

@[reducible] noncomputable def ec85815_2805_1_133 :
    Real → Real :=
  fun (f : Real) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.false (ec85815_2805_1_124 f)

@[reducible] noncomputable def ec85815_2805_1_137 :
    Real → Real :=
  fun (f : Real) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale (nat_lit 10) (ec85815_2805_1_124 f)

theorem ec85815_2805_1_138 :
    OAI.NumberTheory.Transcendence.Arith.Scl.Rules.Scale (@Nat.cast.{0} Real Real.instNatCast ec85815_2805_1_129) (@OfNat.ofNat.{0} Real (nat_lit 1) (@One.toOfNat1.{0} Real Real.instOne)) Bool.false ec85815_2805_1_129 (@OfNat.ofNat.{0} Nat (nat_lit 1) (instOfNatNat (nat_lit 1))) :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Rules.Scale.nat ec85815_2805_1_129

@[reducible] noncomputable def ec85815_2805_1_151 :
    Real :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.false ec85815_2805_1_144

theorem ec85815_2805_1_222 :
    @Eq.{1} Real (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.false ec85815_2805_1_144) (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.Scale.K Bool.false (nat_lit 1000000) (nat_lit 1)) :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Rules.Scale.liftUnit Bool.false ec85815_2805_1_144 Bool.false (nat_lit 1000000) (nat_lit 1) ec85815_2805_1_138

@[reducible] noncomputable def ec85815_3236_1_7 :
    Real → Real :=
  fun (f : Real) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.false f

@[reducible] noncomputable def ec85815_3236_1_31 :
    Real :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Rules.Scale.K Bool.false (nat_lit 5) (nat_lit 1)

@[reducible] noncomputable def ec85815_3236_1_33 :
    Real :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Rules.Scale.K Bool.false (nat_lit 1000000) (nat_lit 1)

@[reducible] noncomputable def ec85815_3236_1_35 :
    Real :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Rules.Scale.K Bool.false (nat_lit 15625) (nat_lit 1)

@[reducible] noncomputable def ec85815_3236_1_36 :
    Real :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Rules.Scale.K Bool.false (nat_lit 2) (nat_lit 1)

@[reducible] noncomputable def ec85815_3236_1_37 :
    Real :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Rules.Scale.K Bool.false (nat_lit 10) (nat_lit 1)

@[reducible] noncomputable def ec85815_3236_1_39 :
    Real :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Rules.Scale.K Bool.false (nat_lit 1) (nat_lit 2)

@[reducible] noncomputable def ec85815_3236_1_40 :
    Real :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Rules.Scale.K Bool.false (nat_lit 4) (nat_lit 1)

@[reducible] noncomputable def ec85815_3236_1_63 :
    Nat → Real :=
  fun (ν : Nat) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.false (ec85815_3236_1_30 ν)

@[reducible] noncomputable def ec85815_3236_1_75 :
    Nat → Real :=
  fun (m : Nat) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.false (ec85815_3236_1_34 m)

@[reducible] noncomputable def ec85815_3236_1_166 :
    Nat → Nat → Real :=
  fun (m ν : Nat) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.false (ec85815_3236_1_155 m ν)

@[reducible] noncomputable def ec85815_3236_1_187 :
    Real → Real :=
  fun (f : Real) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.false (ec85815_3236_1_168 f)

@[reducible] noncomputable def ec85815_3236_1_195 :
    Real → Real :=
  fun (f : Real) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.false (ec85815_3236_1_169 f)

@[reducible] noncomputable def ec85815_3236_1_218 :
    Real → Real :=
  fun (f : Real) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.false (ec85815_3236_1_200 f)

@[reducible] noncomputable def ec85815_3236_1_240 :
    Real :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.false ec85815_3236_1_232

@[reducible] noncomputable def ec85815_4058_1_14 :
    Real → Real :=
  fun (f : Real) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.false f

@[reducible] noncomputable def ec85815_4058_1_18 :
    Real :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Rules.Scale.K Bool.false (nat_lit 5) (nat_lit 1)

@[reducible] noncomputable def ec85815_4058_1_19 :
    Real :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Rules.Scale.K Bool.false (nat_lit 15625) (nat_lit 1)

@[reducible] noncomputable def ec85815_4058_1_20 :
    Real :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Rules.Scale.K Bool.false (nat_lit 20) (nat_lit 1)

@[reducible] noncomputable def ec85815_4058_1_21 :
    Real :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Rules.Scale.K Bool.false (nat_lit 2) (nat_lit 1)

@[reducible] noncomputable def ec85815_4058_1_23 :
    Real :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Rules.Scale.K Bool.false (nat_lit 1000000) (nat_lit 1)

@[reducible] noncomputable def ec85815_4058_1_53 :
    Nat → Real :=
  fun (m : Nat) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.false (ec85815_4058_1_24 m)

@[reducible] noncomputable def ec85815_4058_1_113 :
    Real → Real :=
  fun (f : Real) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.false (ec85815_4058_1_101 f)

@[reducible] noncomputable def ec85815_4058_1_116 :
    Real :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.false ec85815_4058_1_104

@[reducible] noncomputable def ec85815_4058_1_124 :
    Real → Real :=
  fun (f : Real) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.false (ec85815_4058_1_117 f)

@[reducible] noncomputable def ec85815_4058_1_131 :
    Real :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.false ec85815_4058_1_127

theorem ec85815_4185_1_1 :
    ∀ (m ν : Nat), @Eq.{1} Real (@Nat.cast.{0} Real Real.instNatCast (@HMul.hMul.{0, 0, 0} Nat Nat Nat (@instHMul.{0} Nat instMulNat) m ν)) (@HMul.hMul.{0, 0, 0} Real Real Real (@instHMul.{0} Real Real.instMul) (@Nat.cast.{0} Real Real.instNatCast m) (@Nat.cast.{0} Real Real.instNatCast ν)) :=
  fun (m ν : Nat) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Rules.nat_mul m ν

@[reducible] noncomputable def ec85815_4185_1_6 :
    Real → Real :=
  fun (f : Real) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.false f

theorem ec85815_4185_1_14 :
    ∀ (f : Real) (n : Nat), @Eq.{1} Bool (Nat.ble (@OfNat.ofNat.{0} Nat (nat_lit 1) (instOfNatNat (nat_lit 1))) n) Bool.true → And (@LE.le.{0} Real Real.instLE (@OfNat.ofNat.{0} Real (nat_lit 0) (@Zero.toOfNat0.{0} Real Real.instZero)) f → @LE.le.{0} Real Real.instLE (@OfNat.ofNat.{0} Real (nat_lit 0) (@Zero.toOfNat0.{0} Real Real.instZero)) (@HPow.hPow.{0, 0, 0} Real Nat Real (@instHPow.{0, 0} Real Nat (@NPow.toPow.{0} Real (@Monoid.toNPow.{0} Real Real.instMonoid))) f n)) (And (@LT.lt.{0} Real Real.instLT (@OfNat.ofNat.{0} Real (nat_lit 0) (@Zero.toOfNat0.{0} Real Real.instZero)) f → @LT.lt.{0} Real Real.instLT (@OfNat.ofNat.{0} Real (nat_lit 0) (@Zero.toOfNat0.{0} Real Real.instZero)) (@HPow.hPow.{0, 0, 0} Real Nat Real (@instHPow.{0, 0} Real Nat (@NPow.toPow.{0} Real (@Monoid.toNPow.{0} Real Real.instMonoid))) f n)) (And (@Eq.{1} Real (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.false (@HPow.hPow.{0, 0, 0} Real Nat Real (@instHPow.{0, 0} Real Nat (@NPow.toPow.{0} Real (@Monoid.toNPow.{0} Real Real.instMonoid))) f n)) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale n (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.false f))) (@LE.le.{0} Real Real.instLE (@OfNat.ofNat.{0} Real (nat_lit 0) (@Zero.toOfNat0.{0} Real Real.instZero)) f → @LE.le.{0} Real Real.instLE f (@OfNat.ofNat.{0} Real (nat_lit 0) (@Zero.toOfNat0.{0} Real Real.instZero)) → @Eq.{1} Real (@HPow.hPow.{0, 0, 0} Real Nat Real (@instHPow.{0, 0} Real Nat (@NPow.toPow.{0} Real (@Monoid.toNPow.{0} Real Real.instMonoid))) f n) (@OfNat.ofNat.{0} Real (nat_lit 0) (@Zero.toOfNat0.{0} Real Real.instZero))))) :=
  fun (f : Real) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Rules.npowLit Bool.false f

@[reducible] noncomputable def ec85815_4185_1_17 :
    Real :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Rules.Scale.K Bool.false (nat_lit 1000000) (nat_lit 1)

@[reducible] noncomputable def ec85815_4185_1_18 :
    Real :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Rules.Scale.K Bool.false (nat_lit 20) (nat_lit 1)

@[reducible] noncomputable def ec85815_4185_1_19 :
    Real :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Rules.Scale.K Bool.false (nat_lit 2) (nat_lit 1)

@[reducible] noncomputable def ec85815_4185_1_20 :
    Real :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Rules.Scale.K Bool.false (nat_lit 5) (nat_lit 1)

@[reducible] noncomputable def ec85815_4185_1_24 :
    Real :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Rules.Scale.K Bool.false (nat_lit 15625) (nat_lit 1)

@[reducible] noncomputable def ec85815_4185_1_36 :
    Nat → Real :=
  fun (ν : Nat) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.false (ec85815_4185_1_22 ν)

@[reducible] noncomputable def ec85815_4185_1_39 :
    Nat → Real :=
  fun (m : Nat) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.false (ec85815_4185_1_21 m)

@[reducible] noncomputable def ec85815_4185_1_40 :
    Real :=
  OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale (nat_lit 6) ec85815_4185_1_19

@[reducible] noncomputable def ec85815_4185_1_42 :
    Real :=
  OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale (nat_lit 2) ec85815_4185_1_19

@[reducible] noncomputable def ec85815_4185_1_50 :
    Real :=
  OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale (nat_lit 1048576) ec85815_4185_1_38

theorem ec85815_4185_1_63 :
    ∀ (f : Real), And (@LT.lt.{0} Real Real.instLT (@OfNat.ofNat.{0} Real (nat_lit 0) (@Zero.toOfNat0.{0} Real Real.instZero)) f → @LT.lt.{0} Real Real.instLT (@OfNat.ofNat.{0} Real (nat_lit 0) (@Zero.toOfNat0.{0} Real Real.instZero)) (@HPow.hPow.{0, 0, 0} Real Nat Real (@instHPow.{0, 0} Real Nat (@NPow.toPow.{0} Real (@Monoid.toNPow.{0} Real Real.instMonoid))) f ec85815_4185_1_34)) (And (@Eq.{1} Real (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.false (@HPow.hPow.{0, 0, 0} Real Nat Real (@instHPow.{0, 0} Real Nat (@NPow.toPow.{0} Real (@Monoid.toNPow.{0} Real Real.instMonoid))) f ec85815_4185_1_34)) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale ec85815_4185_1_34 (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.false f))) (@LE.le.{0} Real Real.instLE (@OfNat.ofNat.{0} Real (nat_lit 0) (@Zero.toOfNat0.{0} Real Real.instZero)) f → @LE.le.{0} Real Real.instLE f (@OfNat.ofNat.{0} Real (nat_lit 0) (@Zero.toOfNat0.{0} Real Real.instZero)) → @Eq.{1} Real (@HPow.hPow.{0, 0, 0} Real Nat Real (@instHPow.{0, 0} Real Nat (@NPow.toPow.{0} Real (@Monoid.toNPow.{0} Real Real.instMonoid))) f ec85815_4185_1_34) (@OfNat.ofNat.{0} Real (nat_lit 0) (@Zero.toOfNat0.{0} Real Real.instZero)))) :=
  fun (f : Real) ↦ (ec85815_4185_1_14 f ec85815_4185_1_34 (@Eq.refl.{1} Bool Bool.true)).2

theorem ec85815_4185_1_64 :
    ∀ (f : Real), And (@LT.lt.{0} Real Real.instLT (@OfNat.ofNat.{0} Real (nat_lit 0) (@Zero.toOfNat0.{0} Real Real.instZero)) f → @LT.lt.{0} Real Real.instLT (@OfNat.ofNat.{0} Real (nat_lit 0) (@Zero.toOfNat0.{0} Real Real.instZero)) (@HPow.hPow.{0, 0, 0} Real Nat Real (@instHPow.{0, 0} Real Nat (@NPow.toPow.{0} Real (@Monoid.toNPow.{0} Real Real.instMonoid))) f ec85815_4185_1_32)) (And (@Eq.{1} Real (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.false (@HPow.hPow.{0, 0, 0} Real Nat Real (@instHPow.{0, 0} Real Nat (@NPow.toPow.{0} Real (@Monoid.toNPow.{0} Real Real.instMonoid))) f ec85815_4185_1_32)) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale ec85815_4185_1_32 (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.false f))) (@LE.le.{0} Real Real.instLE (@OfNat.ofNat.{0} Real (nat_lit 0) (@Zero.toOfNat0.{0} Real Real.instZero)) f → @LE.le.{0} Real Real.instLE f (@OfNat.ofNat.{0} Real (nat_lit 0) (@Zero.toOfNat0.{0} Real Real.instZero)) → @Eq.{1} Real (@HPow.hPow.{0, 0, 0} Real Nat Real (@instHPow.{0, 0} Real Nat (@NPow.toPow.{0} Real (@Monoid.toNPow.{0} Real Real.instMonoid))) f ec85815_4185_1_32) (@OfNat.ofNat.{0} Real (nat_lit 0) (@Zero.toOfNat0.{0} Real Real.instZero)))) :=
  fun (f : Real) ↦ (ec85815_4185_1_14 f ec85815_4185_1_32 (@Eq.refl.{1} Bool Bool.true)).2

@[reducible] noncomputable def ec85815_4185_1_73 :
    Nat → Nat → Nat :=
  fun (m ν : Nat) ↦ @Fintype.card.{0} (OAI.NumberTheory.ABC.Transport.Hermite.Slot m ν) (ec85815_4185_1_56 m ν)

@[reducible] noncomputable def ec85815_4185_1_75 :
    Nat → Nat → Real :=
  fun (m ν : Nat) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.false (ec85815_4185_1_67 m ν)

@[reducible] noncomputable def ec85815_4185_1_80 :
    Nat → Nat → Real :=
  fun (m ν : Nat) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.false (ec85815_4185_1_76 m ν)

@[reducible] noncomputable def ec85815_4185_1_90 :
    Real → Real :=
  fun (f : Real) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.false (ec85815_4185_1_83 f)

@[reducible] noncomputable def ec85815_4185_1_97 :
    Real → Real :=
  fun (f : Real) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.false (ec85815_4185_1_82 f)

theorem ec85815_4185_1_107 :
    OAI.NumberTheory.Transcendence.Arith.Scl.Rules.Scale (@Nat.cast.{0} Real Real.instNatCast ec85815_4185_1_103) (@OfNat.ofNat.{0} Real (nat_lit 1) (@One.toOfNat1.{0} Real Real.instOne)) Bool.false ec85815_4185_1_103 (@OfNat.ofNat.{0} Nat (nat_lit 1) (instOfNatNat (nat_lit 1))) :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Rules.Scale.nat ec85815_4185_1_103

@[reducible] noncomputable def ec85815_4185_1_111 :
    Real → Real :=
  fun (f : Real) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.false (ec85815_4185_1_101 f)

@[reducible] noncomputable def ec85815_4185_1_117 :
    Real :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.false ec85815_4185_1_113

@[reducible] noncomputable def ec85815_4452_1_0 :
    Real → Real :=
  fun (f : Real) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.false f

@[reducible] noncomputable def ec85815_4452_1_44 :
    Real → Real :=
  fun (D : Real) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.false D

@[reducible] noncomputable def ec85815_4452_1_50 :
    Real :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Rules.Scale.K Bool.false (nat_lit 15625) (nat_lit 1)

@[reducible] noncomputable def ec85815_4452_1_51 :
    Real :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Rules.Scale.K Bool.false (nat_lit 2) (nat_lit 1)

@[reducible] noncomputable def ec85815_4452_1_52 :
    Real :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Rules.Scale.K Bool.false (nat_lit 1000000) (nat_lit 1)

@[reducible] noncomputable def ec85815_4452_1_54 :
    Real :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Rules.Scale.K Bool.false (nat_lit 10) (nat_lit 1)

@[reducible] noncomputable def ec85815_4452_1_55 :
    Real → Real :=
  fun (D : Real) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.false (Real.exp D)

@[reducible] noncomputable def ec85815_4452_1_56 :
    Real :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Rules.Scale.K Bool.false (nat_lit 125) (nat_lit 1)

@[reducible] noncomputable def ec85815_4452_1_60 :
    Real :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Rules.Scale.K Bool.false (nat_lit 20) (nat_lit 1)

@[reducible] noncomputable def ec85815_4452_1_61 :
    Real :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Rules.Scale.K Bool.false (nat_lit 5) (nat_lit 1)

@[reducible] noncomputable def ec85815_4452_1_62 :
    Real :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Rules.Scale.K Bool.false (nat_lit 1000) (nat_lit 1)

@[reducible] noncomputable def ec85815_4452_1_97 :
    Nat → Real :=
  fun (m : Nat) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.false (ec85815_4452_1_57 m)

@[reducible] noncomputable def ec85815_4452_1_108 :
    Nat → Real :=
  fun (ν : Nat) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.false (ec85815_4452_1_53 ν)

@[reducible] noncomputable def ec85815_4452_1_194 :
    Real :=
  ec85815_4452_1_15 ec85815_4452_1_68

@[reducible] noncomputable def ec85815_4452_1_204 :
    Real :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.false ec85815_4452_1_111

@[reducible] noncomputable def ec85815_4452_1_277 :
    Int → Real :=
  fun (t : Int) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.false (ec85815_4452_1_207 t)

@[reducible] noncomputable def ec85815_4452_1_440 :
    Real → Real :=
  fun (f : Real) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.false (ec85815_4452_1_412 f)

@[reducible] noncomputable def ec85815_4452_1_442 :
    Real → Real :=
  fun (f : Real) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.false (ec85815_4452_1_413 f)

@[reducible] noncomputable def ec85815_4452_1_455 :
    Real :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.false ec85815_4452_1_415

@[reducible] noncomputable def ec85815_4452_1_476 :
    Real → Real :=
  fun (f : Real) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.false (ec85815_4452_1_453 f)

@[reducible] noncomputable def ec85815_4452_1_482 :
    Real → Real :=
  fun (f : Real) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.false (ec85815_4452_1_454 f)

@[reducible] noncomputable def ec85815_4452_1_522 :
    Real :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.false ec85815_4452_1_507

@[reducible] noncomputable def ec85815_4452_1_548 :
    Real → Real :=
  fun (D : Real) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.false (ec85815_4452_1_530 D)

@[reducible] noncomputable def ec85815_4452_1_594 :
    Nat → Real :=
  fun (m : Nat) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.false (ec85815_4452_1_569 m)

@[reducible] noncomputable def ec85815_4452_1_763 :
    Nat → Int → Real :=
  fun (m : Nat) (t : Int) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.false (ec85815_4452_1_734 m t)

@[reducible] noncomputable def ec85815_4452_1_778 :
    Nat → Int → Real :=
  fun (m : Nat) (t : Int) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.false (ec85815_4452_1_763 m t)

@[reducible] noncomputable def ec85815_4452_1_780 :
    Real → Real :=
  fun (f : Real) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.false (ec85815_4452_1_755 f)

@[reducible] noncomputable def ec85815_4825_1_14 :
    Real → Real :=
  fun (f : Real) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.false f

@[reducible] noncomputable def ec85815_4825_1_26 :
    Real :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Rules.Scale.K Bool.false (nat_lit 2) (nat_lit 1)

@[reducible] noncomputable def ec85815_4825_1_27 :
    Real :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Rules.Scale.K Bool.false (nat_lit 1000) (nat_lit 1)

@[reducible] noncomputable def ec85815_4825_1_28 :
    Real :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Rules.Scale.K Bool.false (nat_lit 1000000) (nat_lit 1)

@[reducible] noncomputable def ec85815_4825_1_30 :
    Real :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Rules.Scale.K Bool.false (nat_lit 125) (nat_lit 1)

@[reducible] noncomputable def ec85815_4825_1_31 :
    Real :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Rules.Scale.K Bool.false (nat_lit 15625) (nat_lit 1)

@[reducible] noncomputable def ec85815_4825_1_32 :
    Real :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Rules.Scale.K Bool.false (nat_lit 5) (nat_lit 1)

@[reducible] noncomputable def ec85815_4825_1_137 :
    Real → Real :=
  fun (f : Real) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.false (ec85815_4825_1_125 f)

@[reducible] noncomputable def ec85815_4825_1_138 :
    Real → Real :=
  fun (f : Real) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.false (ec85815_4825_1_126 f)

@[reducible] noncomputable def ec85815_4825_1_139 :
    Real → Real :=
  fun (f : Real) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.false (ec85815_4825_1_124 f)

@[reducible] noncomputable def ec85815_4825_1_161 :
    Real → Real :=
  fun (f : Real) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.false (ec85815_4825_1_145 f)

@[reducible] noncomputable def ec85815_4825_1_181 :
    Real :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.false ec85815_4825_1_177

@[reducible] noncomputable def ec85815_4825_1_261 :
    Real → Real :=
  fun (f : Real) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.false (ec85815_4825_1_250 f)

@[reducible] noncomputable def ec85815_5068_1_5 :
    Real → Real :=
  fun (f : Real) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.false f

theorem ec85815_5068_1_10 :
    ∀ (f : Real) (n : Nat), @Eq.{1} Bool (Nat.ble (@OfNat.ofNat.{0} Nat (nat_lit 1) (instOfNatNat (nat_lit 1))) n) Bool.true → And (@LE.le.{0} Real Real.instLE (@OfNat.ofNat.{0} Real (nat_lit 0) (@Zero.toOfNat0.{0} Real Real.instZero)) f → @LE.le.{0} Real Real.instLE (@OfNat.ofNat.{0} Real (nat_lit 0) (@Zero.toOfNat0.{0} Real Real.instZero)) (@HPow.hPow.{0, 0, 0} Real Nat Real (@instHPow.{0, 0} Real Nat (@NPow.toPow.{0} Real (@Monoid.toNPow.{0} Real Real.instMonoid))) f n)) (And (@LT.lt.{0} Real Real.instLT (@OfNat.ofNat.{0} Real (nat_lit 0) (@Zero.toOfNat0.{0} Real Real.instZero)) f → @LT.lt.{0} Real Real.instLT (@OfNat.ofNat.{0} Real (nat_lit 0) (@Zero.toOfNat0.{0} Real Real.instZero)) (@HPow.hPow.{0, 0, 0} Real Nat Real (@instHPow.{0, 0} Real Nat (@NPow.toPow.{0} Real (@Monoid.toNPow.{0} Real Real.instMonoid))) f n)) (And (@Eq.{1} Real (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.false (@HPow.hPow.{0, 0, 0} Real Nat Real (@instHPow.{0, 0} Real Nat (@NPow.toPow.{0} Real (@Monoid.toNPow.{0} Real Real.instMonoid))) f n)) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale n (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.false f))) (@LE.le.{0} Real Real.instLE (@OfNat.ofNat.{0} Real (nat_lit 0) (@Zero.toOfNat0.{0} Real Real.instZero)) f → @LE.le.{0} Real Real.instLE f (@OfNat.ofNat.{0} Real (nat_lit 0) (@Zero.toOfNat0.{0} Real Real.instZero)) → @Eq.{1} Real (@HPow.hPow.{0, 0, 0} Real Nat Real (@instHPow.{0, 0} Real Nat (@NPow.toPow.{0} Real (@Monoid.toNPow.{0} Real Real.instMonoid))) f n) (@OfNat.ofNat.{0} Real (nat_lit 0) (@Zero.toOfNat0.{0} Real Real.instZero))))) :=
  fun (f : Real) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Rules.npowLit Bool.false f

@[reducible] noncomputable def ec85815_5068_1_12 :
    Real :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Rules.Scale.K Bool.false (nat_lit 1000000) (nat_lit 1)

@[reducible] noncomputable def ec85815_5068_1_13 :
    Real :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Rules.Scale.K Bool.false (nat_lit 2) (nat_lit 1)

@[reducible] noncomputable def ec85815_5068_1_14 :
    Real :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Rules.Scale.K Bool.false (nat_lit 15625) (nat_lit 1)

@[reducible] noncomputable def ec85815_5068_1_15 :
    Real :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Rules.Scale.K Bool.false (nat_lit 10) (nat_lit 1)

@[reducible] noncomputable def ec85815_5068_1_16 :
    Real :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Rules.Scale.K Bool.false (nat_lit 1) (nat_lit 2)

@[reducible] noncomputable def ec85815_5068_1_17 :
    Real :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Rules.Scale.K Bool.false (nat_lit 5) (nat_lit 1)

@[reducible] noncomputable def ec85815_5068_1_30 :
    Real :=
  OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale (nat_lit 1) ec85815_5068_1_13

@[reducible] noncomputable def ec85815_5068_1_35 :
    Real :=
  OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale (nat_lit 6) ec85815_5068_1_13

@[reducible] noncomputable def ec85815_5068_1_48 :
    Real :=
  OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale (nat_lit 1048576) ec85815_5068_1_38

theorem ec85815_5068_1_64 :
    ∀ (f : Real), And (@LT.lt.{0} Real Real.instLT (@OfNat.ofNat.{0} Real (nat_lit 0) (@Zero.toOfNat0.{0} Real Real.instZero)) f → @LT.lt.{0} Real Real.instLT (@OfNat.ofNat.{0} Real (nat_lit 0) (@Zero.toOfNat0.{0} Real Real.instZero)) (@HPow.hPow.{0, 0, 0} Real Nat Real (@instHPow.{0, 0} Real Nat (@NPow.toPow.{0} Real (@Monoid.toNPow.{0} Real Real.instMonoid))) f ec85815_5068_1_20)) (And (@Eq.{1} Real (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.false (@HPow.hPow.{0, 0, 0} Real Nat Real (@instHPow.{0, 0} Real Nat (@NPow.toPow.{0} Real (@Monoid.toNPow.{0} Real Real.instMonoid))) f ec85815_5068_1_20)) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale ec85815_5068_1_20 (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.false f))) (@LE.le.{0} Real Real.instLE (@OfNat.ofNat.{0} Real (nat_lit 0) (@Zero.toOfNat0.{0} Real Real.instZero)) f → @LE.le.{0} Real Real.instLE f (@OfNat.ofNat.{0} Real (nat_lit 0) (@Zero.toOfNat0.{0} Real Real.instZero)) → @Eq.{1} Real (@HPow.hPow.{0, 0, 0} Real Nat Real (@instHPow.{0, 0} Real Nat (@NPow.toPow.{0} Real (@Monoid.toNPow.{0} Real Real.instMonoid))) f ec85815_5068_1_20) (@OfNat.ofNat.{0} Real (nat_lit 0) (@Zero.toOfNat0.{0} Real Real.instZero)))) :=
  fun (f : Real) ↦ (ec85815_5068_1_10 f ec85815_5068_1_20 (@Eq.refl.{1} Bool Bool.true)).2

theorem ec85815_5068_1_65 :
    ∀ (f : Real), And (@LT.lt.{0} Real Real.instLT (@OfNat.ofNat.{0} Real (nat_lit 0) (@Zero.toOfNat0.{0} Real Real.instZero)) f → @LT.lt.{0} Real Real.instLT (@OfNat.ofNat.{0} Real (nat_lit 0) (@Zero.toOfNat0.{0} Real Real.instZero)) (@HPow.hPow.{0, 0, 0} Real Nat Real (@instHPow.{0, 0} Real Nat (@NPow.toPow.{0} Real (@Monoid.toNPow.{0} Real Real.instMonoid))) f ec85815_5068_1_27)) (And (@Eq.{1} Real (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.false (@HPow.hPow.{0, 0, 0} Real Nat Real (@instHPow.{0, 0} Real Nat (@NPow.toPow.{0} Real (@Monoid.toNPow.{0} Real Real.instMonoid))) f ec85815_5068_1_27)) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale ec85815_5068_1_27 (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.false f))) (@LE.le.{0} Real Real.instLE (@OfNat.ofNat.{0} Real (nat_lit 0) (@Zero.toOfNat0.{0} Real Real.instZero)) f → @LE.le.{0} Real Real.instLE f (@OfNat.ofNat.{0} Real (nat_lit 0) (@Zero.toOfNat0.{0} Real Real.instZero)) → @Eq.{1} Real (@HPow.hPow.{0, 0, 0} Real Nat Real (@instHPow.{0, 0} Real Nat (@NPow.toPow.{0} Real (@Monoid.toNPow.{0} Real Real.instMonoid))) f ec85815_5068_1_27) (@OfNat.ofNat.{0} Real (nat_lit 0) (@Zero.toOfNat0.{0} Real Real.instZero)))) :=
  fun (f : Real) ↦ (ec85815_5068_1_10 f ec85815_5068_1_27 (@Eq.refl.{1} Bool Bool.true)).2

theorem ec85815_5068_1_77 :
    ∀ (f : Real), @Eq.{1} Real (ec85815_5068_1_76 f) (@HMul.hMul.{0, 0, 0} Real Real Real (@instHMul.{0} Real Real.instMul) (ec85815_5068_1_76 f) (@OfNat.ofNat.{0} Real (nat_lit 1) (@One.toOfNat1.{0} Real Real.instOne))) :=
  fun (f : Real) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Monomial.Proof.single (ec85815_5068_1_76 f)

@[reducible] noncomputable def ec85815_5068_1_85 :
    Real → Real :=
  fun (f : Real) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.false (ec85815_5068_1_76 f)

@[reducible] noncomputable def ec85815_5068_1_87 :
    Real → Real :=
  fun (f : Real) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.false (ec85815_5068_1_75 f)

theorem ec85815_5068_1_96 :
    OAI.NumberTheory.Transcendence.Arith.Scl.Rules.Scale (@Nat.cast.{0} Real Real.instNatCast ec85815_5068_1_93) (@OfNat.ofNat.{0} Real (nat_lit 1) (@One.toOfNat1.{0} Real Real.instOne)) Bool.false ec85815_5068_1_93 (@OfNat.ofNat.{0} Nat (nat_lit 1) (instOfNatNat (nat_lit 1))) :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Rules.Scale.nat ec85815_5068_1_93

@[reducible] noncomputable def ec85815_5068_1_109 :
    Real :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.false ec85815_5068_1_106

@[reducible] noncomputable def ec85815_5235_1_11 :
    Real :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Rules.Scale.K Bool.false (nat_lit 5) (nat_lit 1)

@[reducible] noncomputable def ec85815_5235_1_14 :
    Real :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Rules.Scale.K Bool.false (nat_lit 2) (nat_lit 1)

@[reducible] noncomputable def ec85815_5235_1_15 :
    Real :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Rules.Scale.K Bool.false (nat_lit 15625) (nat_lit 1)

@[reducible] noncomputable def ec85815_5235_1_17 :
    Real :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Rules.Scale.K Bool.false (nat_lit 1000000) (nat_lit 1)

@[reducible] noncomputable def ec85815_5235_1_25 :
    Nat → Real :=
  fun (m : Nat) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.false (ec85815_5235_1_12 m)

@[reducible] noncomputable def ec85815_5235_1_56 :
    Real :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.false (@OfNat.ofNat.{0} Real (nat_lit 2) (@instOfNatAtLeastTwo.{0} Real (nat_lit 2) Real.instNatCast (@Nat.instAtLeastTwoHAddOfNat ec85815_5235_1_20 (@Nat.instNeZeroSucc ec85815_5235_1_21))))

@[reducible] noncomputable def ec85815_5235_1_65 :
    Real :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.false ec85815_5235_1_64

@[reducible] noncomputable def ec85815_5526_1_50 :
    Real → Real :=
  fun (f : Real) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.false f

theorem ec85815_5526_1_54 :
    ∀ (f : Real) (n : Nat), @Eq.{1} Bool (Nat.ble (@OfNat.ofNat.{0} Nat (nat_lit 1) (instOfNatNat (nat_lit 1))) n) Bool.true → And (@LE.le.{0} Real Real.instLE (@OfNat.ofNat.{0} Real (nat_lit 0) (@Zero.toOfNat0.{0} Real Real.instZero)) f → @LE.le.{0} Real Real.instLE (@OfNat.ofNat.{0} Real (nat_lit 0) (@Zero.toOfNat0.{0} Real Real.instZero)) (@HPow.hPow.{0, 0, 0} Real Nat Real (@instHPow.{0, 0} Real Nat (@NPow.toPow.{0} Real (@Monoid.toNPow.{0} Real Real.instMonoid))) f n)) (And (@LT.lt.{0} Real Real.instLT (@OfNat.ofNat.{0} Real (nat_lit 0) (@Zero.toOfNat0.{0} Real Real.instZero)) f → @LT.lt.{0} Real Real.instLT (@OfNat.ofNat.{0} Real (nat_lit 0) (@Zero.toOfNat0.{0} Real Real.instZero)) (@HPow.hPow.{0, 0, 0} Real Nat Real (@instHPow.{0, 0} Real Nat (@NPow.toPow.{0} Real (@Monoid.toNPow.{0} Real Real.instMonoid))) f n)) (And (@Eq.{1} Real (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.false (@HPow.hPow.{0, 0, 0} Real Nat Real (@instHPow.{0, 0} Real Nat (@NPow.toPow.{0} Real (@Monoid.toNPow.{0} Real Real.instMonoid))) f n)) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale n (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.false f))) (@LE.le.{0} Real Real.instLE (@OfNat.ofNat.{0} Real (nat_lit 0) (@Zero.toOfNat0.{0} Real Real.instZero)) f → @LE.le.{0} Real Real.instLE f (@OfNat.ofNat.{0} Real (nat_lit 0) (@Zero.toOfNat0.{0} Real Real.instZero)) → @Eq.{1} Real (@HPow.hPow.{0, 0, 0} Real Nat Real (@instHPow.{0, 0} Real Nat (@NPow.toPow.{0} Real (@Monoid.toNPow.{0} Real Real.instMonoid))) f n) (@OfNat.ofNat.{0} Real (nat_lit 0) (@Zero.toOfNat0.{0} Real Real.instZero))))) :=
  fun (f : Real) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Rules.npowLit Bool.false f

@[reducible] noncomputable def ec85815_5526_1_65 :
    Real :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Rules.Scale.K Bool.false (nat_lit 1000000) (nat_lit 1)

@[reducible] noncomputable def ec85815_5526_1_66 :
    Real :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Rules.Scale.K Bool.false (nat_lit 5) (nat_lit 1)

@[reducible] noncomputable def ec85815_5526_1_69 :
    Real :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Rules.Scale.K Bool.false (nat_lit 1000) (nat_lit 1)

@[reducible] noncomputable def ec85815_5526_1_70 :
    Real :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Rules.Scale.K Bool.false (nat_lit 15625) (nat_lit 1)

@[reducible] noncomputable def ec85815_5526_1_71 :
    Real :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Rules.Scale.K Bool.false (nat_lit 2) (nat_lit 1)

@[reducible] noncomputable def ec85815_5526_1_76 :
    Real :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Rules.Scale.K Bool.false (nat_lit 125) (nat_lit 1)

@[reducible] noncomputable def ec85815_5526_1_79 :
    Real :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Rules.Scale.K Bool.false (nat_lit 1) (nat_lit 5)

@[reducible] noncomputable def ec85815_5526_1_113 :
    Real :=
  OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg ec85815_5526_1_66

@[reducible] noncomputable def ec85815_5526_1_125 :
    Real :=
  OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale (nat_lit 256) ec85815_5526_1_66

@[reducible] noncomputable def ec85815_5526_1_126 :
    Real :=
  OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale (nat_lit 512) ec85815_5526_1_66

@[reducible] noncomputable def ec85815_5526_1_129 :
    Nat → Real :=
  fun (m : Nat) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.false (ec85815_5526_1_67 m)

@[reducible] noncomputable def ec85815_5526_1_133 :
    Nat → Real :=
  fun (ν : Nat) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.false (ec85815_5526_1_63 ν)

@[reducible] noncomputable def ec85815_5526_1_135 :
    Real :=
  OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale (nat_lit 512) ec85815_5526_1_79

@[reducible] noncomputable def ec85815_5526_1_147 :
    Real :=
  OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale (nat_lit 256) ec85815_5526_1_65

@[reducible] noncomputable def ec85815_5526_1_195 :
    Real :=
  OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale (nat_lit 7) ec85815_5526_1_134

@[reducible] noncomputable def ec85815_5526_1_196 :
    Real :=
  OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale (nat_lit 70) ec85815_5526_1_134

@[reducible] noncomputable def ec85815_5526_1_200 :
    Real :=
  OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale (nat_lit 18446744073709551616) ec85815_5526_1_134

@[reducible] noncomputable def ec85815_5526_1_204 :
    Real :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.false ec85815_5526_1_134

@[reducible] noncomputable def ec85815_5526_1_205 :
    Real :=
  OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale (nat_lit 2110567) ec85815_5526_1_134

@[reducible] noncomputable def ec85815_5526_1_206 :
    Real :=
  OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale (nat_lit 3519) ec85815_5526_1_134

@[reducible] noncomputable def ec85815_5526_1_208 :
    Real :=
  OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale (nat_lit 833) ec85815_5526_1_134

@[reducible] noncomputable def ec85815_5526_1_220 :
    Real :=
  OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale (nat_lit 1048576) ec85815_5526_1_134

@[reducible] noncomputable def ec85815_5526_1_222 :
    Real :=
  OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale (nat_lit 263925) ec85815_5526_1_134

@[reducible] noncomputable def ec85815_5526_1_224 :
    Real :=
  OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale (nat_lit 269104000) ec85815_5526_1_134

@[reducible] noncomputable def ec85815_5526_1_260 :
    Real :=
  OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg ec85815_5526_1_208

@[reducible] noncomputable def ec85815_5526_1_280 :
    Real :=
  OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg ec85815_5526_1_224

theorem ec85815_5526_1_297 :
    ∀ (c : Real), @LE.le.{0} Real Real.instLE OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.zero ec85815_5526_1_215 → @LT.lt.{0} Real Real.instLT ec85815_5526_1_215 c → @LT.lt.{0} Real Real.instLT OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.zero c :=
  OAI.NumberTheory.Transcendence.Arith.Scl.chainWS OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.zero ec85815_5526_1_215

theorem ec85815_5526_1_367 :
    ∀ (f : Real), And (@LT.lt.{0} Real Real.instLT (@OfNat.ofNat.{0} Real (nat_lit 0) (@Zero.toOfNat0.{0} Real Real.instZero)) f → @LT.lt.{0} Real Real.instLT (@OfNat.ofNat.{0} Real (nat_lit 0) (@Zero.toOfNat0.{0} Real Real.instZero)) (@HPow.hPow.{0, 0, 0} Real Nat Real (@instHPow.{0, 0} Real Nat (@NPow.toPow.{0} Real (@Monoid.toNPow.{0} Real Real.instMonoid))) f ec85815_5526_1_82)) (And (@Eq.{1} Real (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.false (@HPow.hPow.{0, 0, 0} Real Nat Real (@instHPow.{0, 0} Real Nat (@NPow.toPow.{0} Real (@Monoid.toNPow.{0} Real Real.instMonoid))) f ec85815_5526_1_82)) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale ec85815_5526_1_82 (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.false f))) (@LE.le.{0} Real Real.instLE (@OfNat.ofNat.{0} Real (nat_lit 0) (@Zero.toOfNat0.{0} Real Real.instZero)) f → @LE.le.{0} Real Real.instLE f (@OfNat.ofNat.{0} Real (nat_lit 0) (@Zero.toOfNat0.{0} Real Real.instZero)) → @Eq.{1} Real (@HPow.hPow.{0, 0, 0} Real Nat Real (@instHPow.{0, 0} Real Nat (@NPow.toPow.{0} Real (@Monoid.toNPow.{0} Real Real.instMonoid))) f ec85815_5526_1_82) (@OfNat.ofNat.{0} Real (nat_lit 0) (@Zero.toOfNat0.{0} Real Real.instZero)))) :=
  fun (f : Real) ↦ (ec85815_5526_1_54 f ec85815_5526_1_82 (@Eq.refl.{1} Bool Bool.true)).2

@[reducible] noncomputable def ec85815_5526_1_430 :
    Nat → Nat → Real :=
  fun (m ν : Nat) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.false (ec85815_5526_1_375 m ν)

@[reducible] noncomputable def ec85815_5526_1_472 :
    Nat → Nat → Real :=
  fun (m ν : Nat) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.false (ec85815_5526_1_448 m ν)

@[reducible] noncomputable def ec85815_5526_1_509 :
    Real → Real :=
  fun (f : Real) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.false (ec85815_5526_1_479 f)

@[reducible] noncomputable def ec85815_5526_1_515 :
    Real → Real :=
  fun (f : Real) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.false (ec85815_5526_1_481 f)

theorem ec85815_5526_1_540 :
    OAI.NumberTheory.Transcendence.Arith.Scl.Rules.Scale (@Nat.cast.{0} Real Real.instNatCast ec85815_5526_1_535) (@OfNat.ofNat.{0} Real (nat_lit 1) (@One.toOfNat1.{0} Real Real.instOne)) Bool.false ec85815_5526_1_535 (@OfNat.ofNat.{0} Nat (nat_lit 1) (instOfNatNat (nat_lit 1))) :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Rules.Scale.nat ec85815_5526_1_535

@[reducible] noncomputable def ec85815_5526_1_550 :
    Real → Real :=
  fun (f : Real) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.false (ec85815_5526_1_526 f)

@[reducible] noncomputable def ec85815_5526_1_594 :
    Real :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.false ec85815_5526_1_581

@[reducible] noncomputable def ec85815_5526_1_861 :
    Real → Real :=
  fun (f : Real) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.false (ec85815_5526_1_849 f)

@[reducible] noncomputable def ec85815_6426_1_4 :
    Real → Real :=
  fun (f : Real) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.false f

@[reducible] noncomputable def ec85815_6426_1_10 :
    Nat → Real :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Rules.Scale.K Bool.false (nat_lit 1)

theorem ec85815_6426_1_20 :
    ∀ (f : Real) (n : Nat), @Eq.{1} Bool (Nat.ble (@OfNat.ofNat.{0} Nat (nat_lit 1) (instOfNatNat (nat_lit 1))) n) Bool.true → And (@LE.le.{0} Real Real.instLE (@OfNat.ofNat.{0} Real (nat_lit 0) (@Zero.toOfNat0.{0} Real Real.instZero)) f → @LE.le.{0} Real Real.instLE (@OfNat.ofNat.{0} Real (nat_lit 0) (@Zero.toOfNat0.{0} Real Real.instZero)) (@HPow.hPow.{0, 0, 0} Real Nat Real (@instHPow.{0, 0} Real Nat (@NPow.toPow.{0} Real (@Monoid.toNPow.{0} Real Real.instMonoid))) f n)) (And (@LT.lt.{0} Real Real.instLT (@OfNat.ofNat.{0} Real (nat_lit 0) (@Zero.toOfNat0.{0} Real Real.instZero)) f → @LT.lt.{0} Real Real.instLT (@OfNat.ofNat.{0} Real (nat_lit 0) (@Zero.toOfNat0.{0} Real Real.instZero)) (@HPow.hPow.{0, 0, 0} Real Nat Real (@instHPow.{0, 0} Real Nat (@NPow.toPow.{0} Real (@Monoid.toNPow.{0} Real Real.instMonoid))) f n)) (And (@Eq.{1} Real (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.false (@HPow.hPow.{0, 0, 0} Real Nat Real (@instHPow.{0, 0} Real Nat (@NPow.toPow.{0} Real (@Monoid.toNPow.{0} Real Real.instMonoid))) f n)) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale n (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.false f))) (@LE.le.{0} Real Real.instLE (@OfNat.ofNat.{0} Real (nat_lit 0) (@Zero.toOfNat0.{0} Real Real.instZero)) f → @LE.le.{0} Real Real.instLE f (@OfNat.ofNat.{0} Real (nat_lit 0) (@Zero.toOfNat0.{0} Real Real.instZero)) → @Eq.{1} Real (@HPow.hPow.{0, 0, 0} Real Nat Real (@instHPow.{0, 0} Real Nat (@NPow.toPow.{0} Real (@Monoid.toNPow.{0} Real Real.instMonoid))) f n) (@OfNat.ofNat.{0} Real (nat_lit 0) (@Zero.toOfNat0.{0} Real Real.instZero))))) :=
  fun (f : Real) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Rules.npowLit Bool.false f

@[reducible] noncomputable def ec85815_6426_1_37 :
    Real :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Rules.Scale.K Bool.false (nat_lit 15625) (nat_lit 1)

@[reducible] noncomputable def ec85815_6426_1_39 :
    Real :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Rules.Scale.K Bool.false (nat_lit 2) (nat_lit 1)

@[reducible] noncomputable def ec85815_6426_1_41 :
    Real :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Rules.Scale.K Bool.false (nat_lit 1000000) (nat_lit 1)

@[reducible] noncomputable def ec85815_6426_1_42 :
    Real :=
  ec85815_6426_1_10 (nat_lit 5)

@[reducible] noncomputable def ec85815_6426_1_43 :
    Real :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Rules.Scale.K Bool.false (nat_lit 5) (nat_lit 1)

@[reducible] noncomputable def ec85815_6426_1_45 :
    Real :=
  ec85815_6426_1_10 (nat_lit 2)

@[reducible] noncomputable def ec85815_6426_1_49 :
    Real :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Rules.Scale.K Bool.false (nat_lit 8) (nat_lit 1)

@[reducible] noncomputable def ec85815_6426_1_78 :
    Real :=
  OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale (nat_lit 6) ec85815_6426_1_39

@[reducible] noncomputable def ec85815_6426_1_85 :
    Nat → Real :=
  fun (ν : Nat) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.false (ec85815_6426_1_46 ν)

@[reducible] noncomputable def ec85815_6426_1_86 :
    Real :=
  OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale (nat_lit 6) ec85815_6426_1_43

@[reducible] noncomputable def ec85815_6426_1_91 :
    Real :=
  OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale (nat_lit 256) ec85815_6426_1_43

@[reducible] noncomputable def ec85815_6426_1_134 :
    Real :=
  OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale (nat_lit 69) ec85815_6426_1_94

@[reducible] noncomputable def ec85815_6426_1_136 :
    Real :=
  OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale (nat_lit 1048576) ec85815_6426_1_94

@[reducible] noncomputable def ec85815_6426_1_147 :
    Nat → Real :=
  fun (ν : Nat) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.false (ec85815_6426_1_98 ν)

@[reducible] noncomputable def ec85815_6426_1_171 :
    Real :=
  OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.add ec85815_6426_1_78 ec85815_6426_1_37

theorem ec85815_6426_1_174 :
    ∀ (f : Real), And (@LT.lt.{0} Real Real.instLT (@OfNat.ofNat.{0} Real (nat_lit 0) (@Zero.toOfNat0.{0} Real Real.instZero)) f → @LT.lt.{0} Real Real.instLT (@OfNat.ofNat.{0} Real (nat_lit 0) (@Zero.toOfNat0.{0} Real Real.instZero)) (@HPow.hPow.{0, 0, 0} Real Nat Real (@instHPow.{0, 0} Real Nat (@NPow.toPow.{0} Real (@Monoid.toNPow.{0} Real Real.instMonoid))) f ec85815_6426_1_66)) (And (@Eq.{1} Real (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.false (@HPow.hPow.{0, 0, 0} Real Nat Real (@instHPow.{0, 0} Real Nat (@NPow.toPow.{0} Real (@Monoid.toNPow.{0} Real Real.instMonoid))) f ec85815_6426_1_66)) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale ec85815_6426_1_66 (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.false f))) (@LE.le.{0} Real Real.instLE (@OfNat.ofNat.{0} Real (nat_lit 0) (@Zero.toOfNat0.{0} Real Real.instZero)) f → @LE.le.{0} Real Real.instLE f (@OfNat.ofNat.{0} Real (nat_lit 0) (@Zero.toOfNat0.{0} Real Real.instZero)) → @Eq.{1} Real (@HPow.hPow.{0, 0, 0} Real Nat Real (@instHPow.{0, 0} Real Nat (@NPow.toPow.{0} Real (@Monoid.toNPow.{0} Real Real.instMonoid))) f ec85815_6426_1_66) (@OfNat.ofNat.{0} Real (nat_lit 0) (@Zero.toOfNat0.{0} Real Real.instZero)))) :=
  fun (f : Real) ↦ (ec85815_6426_1_20 f ec85815_6426_1_66 (@Eq.refl.{1} Bool Bool.true)).2

theorem ec85815_6426_1_175 :
    ∀ (f : Real), And (@LT.lt.{0} Real Real.instLT (@OfNat.ofNat.{0} Real (nat_lit 0) (@Zero.toOfNat0.{0} Real Real.instZero)) f → @LT.lt.{0} Real Real.instLT (@OfNat.ofNat.{0} Real (nat_lit 0) (@Zero.toOfNat0.{0} Real Real.instZero)) (@HPow.hPow.{0, 0, 0} Real Nat Real (@instHPow.{0, 0} Real Nat (@NPow.toPow.{0} Real (@Monoid.toNPow.{0} Real Real.instMonoid))) f ec85815_6426_1_70)) (And (@Eq.{1} Real (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.false (@HPow.hPow.{0, 0, 0} Real Nat Real (@instHPow.{0, 0} Real Nat (@NPow.toPow.{0} Real (@Monoid.toNPow.{0} Real Real.instMonoid))) f ec85815_6426_1_70)) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale ec85815_6426_1_70 (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.false f))) (@LE.le.{0} Real Real.instLE (@OfNat.ofNat.{0} Real (nat_lit 0) (@Zero.toOfNat0.{0} Real Real.instZero)) f → @LE.le.{0} Real Real.instLE f (@OfNat.ofNat.{0} Real (nat_lit 0) (@Zero.toOfNat0.{0} Real Real.instZero)) → @Eq.{1} Real (@HPow.hPow.{0, 0, 0} Real Nat Real (@instHPow.{0, 0} Real Nat (@NPow.toPow.{0} Real (@Monoid.toNPow.{0} Real Real.instMonoid))) f ec85815_6426_1_70) (@OfNat.ofNat.{0} Real (nat_lit 0) (@Zero.toOfNat0.{0} Real Real.instZero)))) :=
  fun (f : Real) ↦ (ec85815_6426_1_20 f ec85815_6426_1_70 (@Eq.refl.{1} Bool Bool.true)).2

theorem ec85815_6426_1_177 :
    @Eq.{1} Real (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.Scale.K Bool.false (nat_lit 1000000) (@OfNat.ofNat.{0} Nat (nat_lit 1) (instOfNatNat (nat_lit 1)))) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.add (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale (nat_lit 6) (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.Scale.K Bool.false (nat_lit 2) (@OfNat.ofNat.{0} Nat (nat_lit 1) (instOfNatNat (nat_lit 1))))) (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.Scale.K Bool.false (nat_lit 15625) (@OfNat.ofNat.{0} Nat (nat_lit 1) (instOfNatNat (nat_lit 1))))) :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Rules.Scale.Kproduct Bool.false (nat_lit 1000000) (nat_lit 6) (nat_lit 2) (nat_lit 15625) (@Eq.refl.{1} Bool Bool.true) (@Eq.refl.{1} Bool Bool.true)

@[reducible] noncomputable def ec85815_6426_1_223 :
    Real → Real :=
  fun (f : Real) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.false (ec85815_6426_1_207 f)

@[reducible] noncomputable def ec85815_6426_1_224 :
    Real → Real :=
  fun (f : Real) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.false (ec85815_6426_1_206 f)

@[reducible] noncomputable def ec85815_6426_1_227 :
    Real :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.false ec85815_6426_1_215

theorem ec85815_6426_1_238 :
    OAI.NumberTheory.Transcendence.Arith.Scl.Rules.Scale (@Nat.cast.{0} Real Real.instNatCast ec85815_6426_1_234) (@OfNat.ofNat.{0} Real (nat_lit 1) (@One.toOfNat1.{0} Real Real.instOne)) Bool.false ec85815_6426_1_234 (@OfNat.ofNat.{0} Nat (nat_lit 1) (instOfNatNat (nat_lit 1))) :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Rules.Scale.nat ec85815_6426_1_234

@[reducible] noncomputable def ec85815_6426_1_242 :
    Real :=
  OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale (nat_lit 594) ec85815_6426_1_227

@[reducible] noncomputable def ec85815_6426_1_244 :
    Real :=
  OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale (nat_lit 100) ec85815_6426_1_227

@[reducible] noncomputable def ec85815_6426_1_261 :
    Real :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.false ec85815_6426_1_255

@[reducible] noncomputable def ec85815_6426_1_340 :
    Real → Real :=
  fun (f : Real) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.false (ec85815_6426_1_326 f)

theorem ec85815_6426_1_356 :
    @Eq.{1} Real (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.false ec85815_6426_1_255) (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.Scale.K Bool.false (nat_lit 1000000) (nat_lit 1)) :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Rules.Scale.liftUnit Bool.false ec85815_6426_1_255 Bool.false (nat_lit 1000000) (nat_lit 1) ec85815_6426_1_238

end OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport
end
end

section
-- module Solutions.OAIQ844VE.EffectiveVojta_Obstruction_SmallMasks
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

/-!
# Small representatives of integral masks

At a helper the least residues modulo `ℓ^s` and the entries of
masks in the initial box are bounded by `exp (span P 385)`.
-/

section

namespace OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport

open OAI.NumberTheory.ABC Decoder Transport
open Real (exp log)

variable (P : ProbeParameters)

@[reducible] noncomputable def ec98142_758_1_14 :
    Real :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Rules.Scale.K Bool.false (nat_lit 15625) (nat_lit 1)

@[reducible] noncomputable def ec98142_758_1_18 :
    Real :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Rules.Scale.K Bool.false (nat_lit 5) (nat_lit 1)

@[reducible] noncomputable def ec98142_758_1_19 :
    Real :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Rules.Scale.K Bool.false (nat_lit 2) (nat_lit 1)

@[reducible] noncomputable def ec98142_758_1_56 :
    Real :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.false (@OfNat.ofNat.{0} Real (nat_lit 2) (@instOfNatAtLeastTwo.{0} Real (nat_lit 2) Real.instNatCast (@Nat.instAtLeastTwoHAddOfNat (@OfNat.ofNat.{0} Nat (nat_lit 1) (instOfNatNat (nat_lit 1))) (@Nat.instNeZeroSucc (@OfNat.ofNat.{0} Nat (nat_lit 0) (instOfNatNat (nat_lit 0)))))))

@[reducible] noncomputable def ec98142_758_1_58 :
    Real :=
  ec98142_758_1_13 ec98142_758_1_49

@[reducible] noncomputable def ec98142_758_1_59 :
    Real :=
  ec98142_758_1_13 ec98142_758_1_50

@[reducible] noncomputable def ec98142_1129_1_23 :
    Real :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Rules.Scale.K Bool.false (nat_lit 15625) (nat_lit 1)

@[reducible] noncomputable def ec98142_1129_1_26 :
    Real :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Rules.Scale.K Bool.false (nat_lit 2) (nat_lit 1)

@[reducible] noncomputable def ec98142_1129_1_28 :
    Real :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Rules.Scale.K Bool.false (nat_lit 5) (nat_lit 1)

@[reducible] noncomputable def ec98142_1129_1_29 :
    Real :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Rules.Scale.K Bool.false (nat_lit 1000000) (nat_lit 1)

@[reducible] noncomputable def ec98142_1129_1_37 :
    Int :=
  ec98142_1129_1_18 (@instOfNat (nat_lit 0))

@[reducible] noncomputable def ec98142_1129_1_52 :
    Real :=
  OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale (nat_lit 6400) ec98142_1129_1_23

@[reducible] noncomputable def ec98142_1129_1_53 :
    Real :=
  OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale (nat_lit 100) ec98142_1129_1_26

@[reducible] noncomputable def ec98142_1129_1_54 :
    Real :=
  OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale (nat_lit 6) ec98142_1129_1_26

@[reducible] noncomputable def ec98142_1129_1_59 :
    Real :=
  OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale (nat_lit 12800) ec98142_1129_1_28

@[reducible] noncomputable def ec98142_1129_1_60 :
    Real :=
  OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale (nat_lit 256) ec98142_1129_1_29

@[reducible] noncomputable def ec98142_1129_1_81 :
    Real :=
  OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale (nat_lit 18446744073709551616) ec98142_1129_1_56

@[reducible] noncomputable def ec98142_1129_1_83 :
    Real :=
  OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale (nat_lit 20493) ec98142_1129_1_56

@[reducible] noncomputable def ec98142_1129_1_88 :
    Real :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.false ec98142_1129_1_56

@[reducible] noncomputable def ec98142_1129_1_93 :
    Real :=
  OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale (nat_lit 69) ec98142_1129_1_56

@[reducible] noncomputable def ec98142_1129_1_101 :
    Real :=
  OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale (nat_lit 61479) ec98142_1129_1_56

@[reducible] noncomputable def ec98142_1129_1_248 :
    Real :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.false (@OfNat.ofNat.{0} Real (nat_lit 2) (@instOfNatAtLeastTwo.{0} Real (nat_lit 2) Real.instNatCast (@Nat.instAtLeastTwoHAddOfNat (@OfNat.ofNat.{0} Nat (nat_lit 1) (instOfNatNat (nat_lit 1))) (@Nat.instNeZeroSucc ec98142_1129_1_31))))

@[reducible] noncomputable def ec98142_1129_1_258 :
    Real :=
  OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale (nat_lit 100) ec98142_1129_1_248

theorem ec98142_1129_1_261 :
    OAI.NumberTheory.Transcendence.Arith.Scl.Rules.Scale (@Nat.cast.{0} Real Real.instNatCast ec98142_1129_1_251) (@OfNat.ofNat.{0} Real (nat_lit 1) (@One.toOfNat1.{0} Real Real.instOne)) Bool.false ec98142_1129_1_251 (@OfNat.ofNat.{0} Nat (nat_lit 1) (instOfNatNat (nat_lit 1))) :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Rules.Scale.nat ec98142_1129_1_251

@[reducible] noncomputable def ec98142_1129_1_263 :
    Real :=
  OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale (nat_lit 64) ec98142_1129_1_248

@[reducible] noncomputable def ec98142_1129_1_265 :
    Real :=
  OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale (nat_lit 10) ec98142_1129_1_248

@[reducible] noncomputable def ec98142_1129_1_279 :
    Real :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.false ec98142_1129_1_273

@[reducible] noncomputable def ec98142_1129_1_298 :
    Real :=
  OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale (nat_lit 256) ec98142_1129_1_279

@[reducible] noncomputable def ec98142_1129_1_324 :
    Real :=
  OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.add ec98142_1129_1_88 ec98142_1129_1_263

end OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport
end
end

section
-- module Solutions.OAIQ844VE.EffectiveVojta_Obstruction_CongruenceCorrection
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

/-!
# Congruence correction on a padded list

For small masks `x` and `y` congruent modulo `ℓ^s`, we transport each
`g * x` to `g * y` as `g` ranges over the repeated box. The matrix reduces
to the identity modulo `ℓ^b`.

Write `x⁻¹ * y` as a bounded word in elementary shifts divisible by `ℓ`,
using `ABC.Effective.Fold.Tiny.word`. Correct each shift by Hermite
interpolation and conjugate the correction by the permutation matching
the node offsets. Conjugation preserves the identity reduction. Applying
it again when composing the corrections avoids bounding prefixes of the word.
-/

noncomputable section

namespace OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport

open OAI.NumberTheory.ABC Decoder Transport
open scoped Pointwise
open Real (exp)
open BoxAux

attribute [local instance] s_ne_zero

variable {P : ProbeParameters}

/-! ## Batching and composition -/

/-! ## The padded list -/

section

variable {L : ℝ}

@[reducible] noncomputable def ec47247_3649_1_0 :
    Real → Real :=
  fun (L : Real) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.false L

@[reducible] noncomputable def ec47247_3649_1_10 :
    Real :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Rules.Scale.K Bool.false (nat_lit 2) (nat_lit 1)

@[reducible] noncomputable def ec47247_3649_1_11 :
    Real :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Rules.Scale.K Bool.false (nat_lit 15625) (nat_lit 1)

@[reducible] noncomputable def ec47247_3649_1_12 :
    Real :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Rules.Scale.K Bool.false (nat_lit 5) (nat_lit 1)

@[reducible] noncomputable def ec47247_3649_1_15 :
    Real :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Rules.Scale.K Bool.false (nat_lit 1000000) (nat_lit 1)

@[reducible] noncomputable def ec47247_3649_1_24 :
    Real :=
  OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale (nat_lit 6) ec47247_3649_1_10

@[reducible] noncomputable def ec47247_3649_1_31 :
    Real :=
  OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale (nat_lit 1048576) ec47247_3649_1_22

@[reducible] noncomputable def ec47247_3649_1_51 :
    Real :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.false (@OfNat.ofNat.{0} Real (nat_lit 2) (@instOfNatAtLeastTwo.{0} Real (nat_lit 2) Real.instNatCast (@Nat.instAtLeastTwoHAddOfNat (@OfNat.ofNat.{0} Nat (nat_lit 1) (instOfNatNat (nat_lit 1))) (@Nat.instNeZeroSucc (@OfNat.ofNat.{0} Nat (nat_lit 0) (instOfNatNat (nat_lit 0)))))))

theorem ec47247_3649_1_56 :
    OAI.NumberTheory.Transcendence.Arith.Scl.Rules.Scale (@Nat.cast.{0} Real Real.instNatCast ec47247_3649_1_54) (@OfNat.ofNat.{0} Real (nat_lit 1) (@One.toOfNat1.{0} Real Real.instOne)) Bool.false ec47247_3649_1_54 (@OfNat.ofNat.{0} Nat (nat_lit 1) (instOfNatNat (nat_lit 1))) :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Rules.Scale.nat ec47247_3649_1_54

@[reducible] noncomputable def ec47247_3649_1_61 :
    Real :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.false ec47247_3649_1_59

@[reducible] noncomputable def ec47247_3900_1_21 :
    Real → Real :=
  fun (L : Real) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.false L

@[reducible] noncomputable def ec47247_3900_1_39 :
    Real :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Rules.Scale.K Bool.false (nat_lit 15625) (nat_lit 1)

@[reducible] noncomputable def ec47247_3900_1_40 :
    Real :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Rules.Scale.K Bool.false (nat_lit 5) (nat_lit 1)

@[reducible] noncomputable def ec47247_3900_1_43 :
    Real :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Rules.Scale.K Bool.false (nat_lit 1) (nat_lit 5)

@[reducible] noncomputable def ec47247_3900_1_44 :
    Real :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Rules.Scale.K Bool.false (nat_lit 2) (nat_lit 1)

@[reducible] noncomputable def ec47247_3900_1_45 :
    Real :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Rules.Scale.K Bool.false (nat_lit 1000000) (nat_lit 1)

@[reducible] noncomputable def ec47247_3900_1_49 :
    Real :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Rules.Scale.K Bool.false (nat_lit 8) (nat_lit 1)

@[reducible] noncomputable def ec47247_3900_1_76 :
    Real :=
  OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale (nat_lit 12800) ec47247_3900_1_40

@[reducible] noncomputable def ec47247_3900_1_77 :
    Real :=
  OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale (nat_lit 6) ec47247_3900_1_40

@[reducible] noncomputable def ec47247_3900_1_81 :
    Real :=
  OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale (nat_lit 6400) ec47247_3900_1_39

@[reducible] noncomputable def ec47247_3900_1_86 :
    Real :=
  OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale (nat_lit 100) ec47247_3900_1_44

@[reducible] noncomputable def ec47247_3900_1_87 :
    Real :=
  OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale (nat_lit 3) ec47247_3900_1_44

@[reducible] noncomputable def ec47247_3900_1_91 :
    Real :=
  OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale (nat_lit 6) ec47247_3900_1_44

@[reducible] noncomputable def ec47247_3900_1_92 :
    Real :=
  OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale (nat_lit 256) ec47247_3900_1_45

@[reducible] noncomputable def ec47247_3900_1_95 :
    Real :=
  OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale (nat_lit 256) ec47247_3900_1_40

@[reducible] noncomputable def ec47247_3900_1_127 :
    Real :=
  OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale (nat_lit 69) ec47247_3900_1_83

@[reducible] noncomputable def ec47247_3900_1_129 :
    Real :=
  OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale (nat_lit 18446744073709551616) ec47247_3900_1_83

@[reducible] noncomputable def ec47247_3900_1_135 :
    Real :=
  OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale (nat_lit 1048576) ec47247_3900_1_83

@[reducible] noncomputable def ec47247_3900_1_136 :
    Real :=
  OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale (nat_lit 263925) ec47247_3900_1_83

@[reducible] noncomputable def ec47247_3900_1_137 :
    Real :=
  OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale (nat_lit 70) ec47247_3900_1_83

@[reducible] noncomputable def ec47247_3900_1_138 :
    Real :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.false ec47247_3900_1_83

@[reducible] noncomputable def ec47247_3900_1_139 :
    Real :=
  OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale (nat_lit 3519) ec47247_3900_1_83

@[reducible] noncomputable def ec47247_3900_1_140 :
    Real :=
  OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale (nat_lit 61479) ec47247_3900_1_83

@[reducible] noncomputable def ec47247_3900_1_143 :
    Real :=
  OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale (nat_lit 7) ec47247_3900_1_83

@[reducible] noncomputable def ec47247_3900_1_145 :
    Real :=
  OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale (nat_lit 20493) ec47247_3900_1_83

@[reducible] noncomputable def ec47247_3900_1_190 :
    Real :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.false ec47247_3900_1_130

@[reducible] noncomputable def ec47247_3900_1_200 :
    Real :=
  OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.add ec47247_3900_1_91 ec47247_3900_1_39

theorem ec47247_3900_1_232 :
    @Eq.{1} Real (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.Scale.K Bool.false (nat_lit 1000000) (@OfNat.ofNat.{0} Nat (nat_lit 1) (instOfNatNat (nat_lit 1)))) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.add (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale (nat_lit 6) (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.Scale.K Bool.false (nat_lit 2) (@OfNat.ofNat.{0} Nat (nat_lit 1) (instOfNatNat (nat_lit 1))))) (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.Scale.K Bool.false (nat_lit 15625) (@OfNat.ofNat.{0} Nat (nat_lit 1) (instOfNatNat (nat_lit 1))))) :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Rules.Scale.Kproduct Bool.false (nat_lit 1000000) (nat_lit 6) (nat_lit 2) (nat_lit 15625) (@Eq.refl.{1} Bool Bool.true) (@Eq.refl.{1} Bool Bool.true)

@[reducible] noncomputable def ec47247_3900_1_329 :
    Real :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.false ec47247_3900_1_305

theorem ec47247_3900_1_340 :
    OAI.NumberTheory.Transcendence.Arith.Scl.Rules.Scale (@Nat.cast.{0} Real Real.instNatCast ec47247_3900_1_339) (@OfNat.ofNat.{0} Real (nat_lit 1) (@One.toOfNat1.{0} Real Real.instOne)) Bool.false ec47247_3900_1_339 (@OfNat.ofNat.{0} Nat (nat_lit 1) (instOfNatNat (nat_lit 1))) :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Rules.Scale.nat ec47247_3900_1_339

@[reducible] noncomputable def ec47247_3900_1_341 :
    Real :=
  OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale (nat_lit 64) ec47247_3900_1_329

@[reducible] noncomputable def ec47247_3900_1_344 :
    Real :=
  OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale (nat_lit 10) ec47247_3900_1_329

@[reducible] noncomputable def ec47247_3900_1_345 :
    Real :=
  OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale (nat_lit 1) ec47247_3900_1_329

@[reducible] noncomputable def ec47247_3900_1_347 :
    Real :=
  OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale (nat_lit 100) ec47247_3900_1_329

@[reducible] noncomputable def ec47247_3900_1_348 :
    Real :=
  OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale (nat_lit 594) ec47247_3900_1_329

theorem ec47247_3900_1_352 :
    @Eq.{1} Real (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.Scale.coeff (@HAdd.hAdd.{0, 0, 0} Nat Nat Nat (@instHAdd.{0} Nat instAddNat) (nat_lit 0) (@OfNat.ofNat.{0} Nat (nat_lit 1) (instOfNatNat (nat_lit 1)))) ec47247_3900_1_130) (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.sgn Bool.false (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.Scale.coeff (nat_lit 1) ec47247_3900_1_83)) :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Rules.Scale.linear ec47247_3900_1_130 ec47247_3900_1_83 Bool.false (nat_lit 1) (nat_lit 0) (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.Scale.nat ec47247_3900_1_72)

@[reducible] noncomputable def ec47247_3900_1_373 :
    Real :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.false ec47247_3900_1_363

@[reducible] noncomputable def ec47247_3900_1_386 :
    Real :=
  OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale (nat_lit 256) ec47247_3900_1_373

@[reducible] noncomputable def ec47247_3900_1_408 :
    Real :=
  OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.add ec47247_3900_1_138 ec47247_3900_1_341

theorem ec47247_3900_1_574 :
    @Eq.{1} Real (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.false ec47247_3900_1_363) (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.Scale.K Bool.false (nat_lit 1000000) (nat_lit 1)) :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Rules.Scale.liftUnit Bool.false ec47247_3900_1_363 Bool.false (nat_lit 1000000) (nat_lit 1) ec47247_3900_1_340

theorem ec47247_3900_1_596 :
    @LT.lt.{0} Real Real.instLT OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.zero ec47247_3900_1_130 :=
  OAI.NumberTheory.Transcendence.Arith.Scl.chainSW OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.zero ec47247_3900_1_83 ec47247_3900_1_130 OAI.NumberTheory.Transcendence.Arith.Scl.Rules.one_rule (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.eqGe ec47247_3900_1_130 ec47247_3900_1_83 ec47247_3900_1_352)

@[reducible] noncomputable def ec47247_4351_1_8 :
    Real :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Rules.Scale.K Bool.false (nat_lit 2) (nat_lit 1)

@[reducible] noncomputable def ec47247_4351_1_9 :
    Real :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Rules.Scale.K Bool.false (nat_lit 1000000) (nat_lit 1)

@[reducible] noncomputable def ec47247_4351_1_10 :
    Real :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Rules.Scale.K Bool.false (nat_lit 15625) (nat_lit 1)

@[reducible] noncomputable def ec47247_4351_1_13 :
    Real :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Rules.Scale.K Bool.false (nat_lit 5) (nat_lit 1)

@[reducible] noncomputable def ec47247_4351_1_20 :
    Real :=
  OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale (nat_lit 6) ec47247_4351_1_8

@[reducible] noncomputable def ec47247_4351_1_28 :
    Real :=
  OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale (nat_lit 1048576) ec47247_4351_1_21

@[reducible] noncomputable def ec47247_4351_1_46 :
    Real :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.false (@OfNat.ofNat.{0} Real (nat_lit 2) (@instOfNatAtLeastTwo.{0} Real (nat_lit 2) Real.instNatCast (@Nat.instAtLeastTwoHAddOfNat (@OfNat.ofNat.{0} Nat (nat_lit 1) (instOfNatNat (nat_lit 1))) (@Nat.instNeZeroSucc (@OfNat.ofNat.{0} Nat (nat_lit 0) (instOfNatNat (nat_lit 0)))))))

theorem ec47247_4351_1_52 :
    OAI.NumberTheory.Transcendence.Arith.Scl.Rules.Scale (@Nat.cast.{0} Real Real.instNatCast ec47247_4351_1_48) (@OfNat.ofNat.{0} Real (nat_lit 1) (@One.toOfNat1.{0} Real Real.instOne)) Bool.false ec47247_4351_1_48 (@OfNat.ofNat.{0} Nat (nat_lit 1) (instOfNatNat (nat_lit 1))) :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Rules.Scale.nat ec47247_4351_1_48

@[reducible] noncomputable def ec47247_4351_1_56 :
    Real :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.false ec47247_4351_1_54

@[reducible] noncomputable def ec47247_4868_1_20 :
    Real :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Rules.Scale.K Bool.false (nat_lit 15625) (nat_lit 1)

@[reducible] noncomputable def ec47247_4868_1_21 :
    Real :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Rules.Scale.K Bool.false (nat_lit 1000000) (nat_lit 1)

@[reducible] noncomputable def ec47247_4868_1_22 :
    Real :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Rules.Scale.K Bool.false (nat_lit 2) (nat_lit 1)

@[reducible] noncomputable def ec47247_4868_1_29 :
    Real :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Rules.Scale.K Bool.false (nat_lit 5) (nat_lit 1)

@[reducible] noncomputable def ec47247_4868_1_41 :
    Real :=
  OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale (nat_lit 6) ec47247_4868_1_22

@[reducible] noncomputable def ec47247_4868_1_54 :
    Real :=
  OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale (nat_lit 1048576) ec47247_4868_1_44

@[reducible] noncomputable def ec47247_4868_1_82 :
    Real :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.false ec47247_4868_1_74

theorem ec47247_4868_1_89 :
    OAI.NumberTheory.Transcendence.Arith.Scl.Rules.Scale (@Nat.cast.{0} Real Real.instNatCast ec47247_4868_1_86) (@OfNat.ofNat.{0} Real (nat_lit 1) (@One.toOfNat1.{0} Real Real.instOne)) Bool.false ec47247_4868_1_86 (@OfNat.ofNat.{0} Nat (nat_lit 1) (instOfNatNat (nat_lit 1))) :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Rules.Scale.nat ec47247_4868_1_86

@[reducible] noncomputable def ec47247_4868_1_93 :
    Real :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.false ec47247_4868_1_90

@[reducible] noncomputable def ec47247_6126_1_91 :
    Real :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Rules.Scale.K Bool.false (nat_lit 15625) (nat_lit 1)

@[reducible] noncomputable def ec47247_6126_1_97 :
    Real :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Rules.Scale.K Bool.false (nat_lit 1) (nat_lit 5)

@[reducible] noncomputable def ec47247_6126_1_100 :
    Real :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Rules.Scale.K Bool.false (nat_lit 2) (nat_lit 1)

@[reducible] noncomputable def ec47247_6126_1_101 :
    Real :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Rules.Scale.K Bool.false (nat_lit 1000000) (nat_lit 1)

@[reducible] noncomputable def ec47247_6126_1_103 :
    Real :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Rules.Scale.K Bool.false (nat_lit 5) (nat_lit 1)

@[reducible] noncomputable def ec47247_6126_1_117 :
    Real :=
  OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg ec47247_6126_1_103

@[reducible] noncomputable def ec47247_6126_1_160 :
    Real :=
  OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale (nat_lit 6) ec47247_6126_1_100

@[reducible] noncomputable def ec47247_6126_1_163 :
    Real :=
  OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale (nat_lit 512) ec47247_6126_1_97

@[reducible] noncomputable def ec47247_6126_1_167 :
    Real :=
  OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale (nat_lit 100) ec47247_6126_1_100

@[reducible] noncomputable def ec47247_6126_1_171 :
    Real :=
  OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale (nat_lit 12800) ec47247_6126_1_103

@[reducible] noncomputable def ec47247_6126_1_174 :
    Real :=
  OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale (nat_lit 256) ec47247_6126_1_103

@[reducible] noncomputable def ec47247_6126_1_184 :
    Real :=
  OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale (nat_lit 6400) ec47247_6126_1_91

@[reducible] noncomputable def ec47247_6126_1_187 :
    Real :=
  OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale (nat_lit 6) ec47247_6126_1_103

@[reducible] noncomputable def ec47247_6126_1_188 :
    Real :=
  OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale (nat_lit 256) ec47247_6126_1_101

@[reducible] noncomputable def ec47247_6126_1_192 :
    Real :=
  OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale (nat_lit 512) ec47247_6126_1_103

@[reducible] noncomputable def ec47247_6126_1_254 :
    Real :=
  OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale (nat_lit 833) ec47247_6126_1_177

@[reducible] noncomputable def ec47247_6126_1_256 :
    Real :=
  OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale (nat_lit 20493) ec47247_6126_1_177

@[reducible] noncomputable def ec47247_6126_1_258 :
    Real :=
  OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale (nat_lit 61479) ec47247_6126_1_177

@[reducible] noncomputable def ec47247_6126_1_266 :
    Real :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.false ec47247_6126_1_177

@[reducible] noncomputable def ec47247_6126_1_267 :
    Real :=
  OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale (nat_lit 70) ec47247_6126_1_177

@[reducible] noncomputable def ec47247_6126_1_268 :
    Real :=
  OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale (nat_lit 1048576) ec47247_6126_1_177

@[reducible] noncomputable def ec47247_6126_1_269 :
    Real :=
  OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale (nat_lit 269104000) ec47247_6126_1_177

@[reducible] noncomputable def ec47247_6126_1_271 :
    Real :=
  OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale (nat_lit 18446744073709551616) ec47247_6126_1_177

@[reducible] noncomputable def ec47247_6126_1_276 :
    Real :=
  OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale (nat_lit 69) ec47247_6126_1_177

@[reducible] noncomputable def ec47247_6126_1_285 :
    Real :=
  OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale (nat_lit 2110567) ec47247_6126_1_177

@[reducible] noncomputable def ec47247_6126_1_286 :
    Real :=
  OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale (nat_lit 3519) ec47247_6126_1_177

@[reducible] noncomputable def ec47247_6126_1_291 :
    Real :=
  OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale (nat_lit 263925) ec47247_6126_1_177

@[reducible] noncomputable def ec47247_6126_1_292 :
    Real :=
  OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale (nat_lit 7) ec47247_6126_1_177

@[reducible] noncomputable def ec47247_6126_1_319 :
    Real → Real :=
  OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.add ec47247_6126_1_266

@[reducible] noncomputable def ec47247_6126_1_338 :
    Real :=
  OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg ec47247_6126_1_269

@[reducible] noncomputable def ec47247_6126_1_372 :
    Real :=
  OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg ec47247_6126_1_254

@[reducible] noncomputable def ec47247_6126_1_416 :
    Real :=
  OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.add ec47247_6126_1_160 ec47247_6126_1_91

theorem ec47247_6126_1_514 :
    @Eq.{1} Real (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.Scale.K Bool.false (nat_lit 1000000) (@OfNat.ofNat.{0} Nat (nat_lit 1) (instOfNatNat (nat_lit 1)))) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.add (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale (nat_lit 6) (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.Scale.K Bool.false (nat_lit 2) (@OfNat.ofNat.{0} Nat (nat_lit 1) (instOfNatNat (nat_lit 1))))) (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.Scale.K Bool.false (nat_lit 15625) (@OfNat.ofNat.{0} Nat (nat_lit 1) (instOfNatNat (nat_lit 1))))) :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Rules.Scale.Kproduct Bool.false (nat_lit 1000000) (nat_lit 6) (nat_lit 2) (nat_lit 15625) (@Eq.refl.{1} Bool Bool.true) (@Eq.refl.{1} Bool Bool.true)

@[reducible] noncomputable def ec47247_6126_1_739 :
    Real :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.false ec47247_6126_1_715

@[reducible] noncomputable def ec47247_6126_1_778 :
    Real :=
  OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale (nat_lit 100) ec47247_6126_1_739

@[reducible] noncomputable def ec47247_6126_1_780 :
    Real :=
  OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale (nat_lit 594) ec47247_6126_1_739

theorem ec47247_6126_1_786 :
    OAI.NumberTheory.Transcendence.Arith.Scl.Rules.Scale (@Nat.cast.{0} Real Real.instNatCast ec47247_6126_1_769) (@OfNat.ofNat.{0} Real (nat_lit 1) (@One.toOfNat1.{0} Real Real.instOne)) Bool.false ec47247_6126_1_769 (@OfNat.ofNat.{0} Nat (nat_lit 1) (instOfNatNat (nat_lit 1))) :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Rules.Scale.nat ec47247_6126_1_769

@[reducible] noncomputable def ec47247_6126_1_790 :
    Real :=
  OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale (nat_lit 3) ec47247_6126_1_739

@[reducible] noncomputable def ec47247_6126_1_792 :
    Real :=
  OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale (nat_lit 1) ec47247_6126_1_739

@[reducible] noncomputable def ec47247_6126_1_796 :
    Real :=
  OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale (nat_lit 595) ec47247_6126_1_739

@[reducible] noncomputable def ec47247_6126_1_800 :
    Real :=
  OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale (nat_lit 2) ec47247_6126_1_739

@[reducible] noncomputable def ec47247_6126_1_801 :
    Real :=
  OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale (nat_lit 64) ec47247_6126_1_739

@[reducible] noncomputable def ec47247_6126_1_802 :
    Real :=
  OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale (nat_lit 10) ec47247_6126_1_739

@[reducible] noncomputable def ec47247_6126_1_803 :
    Real :=
  OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale (nat_lit 20) ec47247_6126_1_739

@[reducible] noncomputable def ec47247_6126_1_869 :
    Real :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.false ec47247_6126_1_824

@[reducible] noncomputable def ec47247_6126_1_902 :
    Real :=
  OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale (nat_lit 256) ec47247_6126_1_869

@[reducible] noncomputable def ec47247_6126_1_995 :
    Real :=
  ec47247_6126_1_319 ec47247_6126_1_801

theorem ec47247_6126_1_1441 :
    @Eq.{1} Real (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.false ec47247_6126_1_824) (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.Scale.K Bool.false (nat_lit 1000000) (nat_lit 1)) :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Rules.Scale.liftUnit Bool.false ec47247_6126_1_824 Bool.false (nat_lit 1000000) (nat_lit 1) ec47247_6126_1_786

end

@[reducible] noncomputable def ec47247_6950_1_41 :
    Real :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Rules.Scale.K Bool.false (nat_lit 15625) (nat_lit 1)

@[reducible] noncomputable def ec47247_6950_1_43 :
    Real :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Rules.Scale.K Bool.false (nat_lit 1) (nat_lit 5)

@[reducible] noncomputable def ec47247_6950_1_45 :
    Real :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Rules.Scale.K Bool.false (nat_lit 2) (nat_lit 1)

@[reducible] noncomputable def ec47247_6950_1_47 :
    Real :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Rules.Scale.K Bool.false (nat_lit 5) (nat_lit 1)

@[reducible] noncomputable def ec47247_6950_1_48 :
    Real :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Rules.Scale.K Bool.false (nat_lit 1000000) (nat_lit 1)

@[reducible] noncomputable def ec47247_6950_1_143 :
    Real :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.false ec47247_6950_1_102

@[reducible] noncomputable def ec47247_6950_1_414 :
    Real :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.false (@ec47247_6950_1_4 (@ec47247_6950_1_49 (@Nat.instAtLeastTwoHAddOfNat ec47247_6950_1_81 (@Nat.instNeZeroSucc (@OfNat.ofNat.{0} Nat (nat_lit 0) (instOfNatNat (nat_lit 0)))))))

@[reducible] noncomputable def ec47247_6950_1_480 :
    Real :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.false ec47247_6950_1_457

end OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport
end
end

section
-- module Solutions.OAIQ844VE.EffectiveVojta_Obstruction_Padding
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

/-!
# Encoding masks by padded lists

At the target, multiply every mask on the left by the elements of the
padding list. At a helper, first take a small representative modulo
`ℓ^s`. This encoding preserves approximate matches. For a product of
masks the chosen representative may differ from the product of the two
representatives. The padding list supplies a transport between congruent
small representatives in both directions.
-/

section

noncomputable section

namespace OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport

open OAI.NumberTheory.ABC.Transport OAI.NumberTheory.ABC.Decoder

variable {P : ProbeParameters}
  {L : ℝ}

@[reducible] noncomputable def ec69537_1574_1_13 :
    Real :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Rules.Scale.K Bool.false (nat_lit 5) (nat_lit 1)

@[reducible] noncomputable def ec69537_1574_1_18 :
    Real :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Rules.Scale.K Bool.false (nat_lit 15625) (nat_lit 1)

@[reducible] noncomputable def ec69537_1574_1_38 :
    Real :=
  OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale (nat_lit 1048576) ec69537_1574_1_31

theorem ec69537_1574_1_65 :
    OAI.NumberTheory.Transcendence.Arith.Scl.Rules.Scale (@Nat.cast.{0} Real Real.instNatCast ec69537_1574_1_63) (@OfNat.ofNat.{0} Real (nat_lit 1) (@One.toOfNat1.{0} Real Real.instOne)) Bool.false ec69537_1574_1_63 (@OfNat.ofNat.{0} Nat (nat_lit 1) (instOfNatNat (nat_lit 1))) :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Rules.Scale.nat ec69537_1574_1_63

@[reducible] noncomputable def ec69537_1574_1_70 :
    Real :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.false ec69537_1574_1_69

end OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport
end
end
end

section
-- module Solutions.OAIQ844VE.EffectiveVojta_Obstruction_ElementaryTransport
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

/-!
# Elementary transport on padded encodings

A corrected Hermite move yields transports in both directions on
the padded lists, with congruence at every helper.
-/

noncomputable section

namespace OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.Pad

open OAI.NumberTheory.ABC.Transport OAI.NumberTheory.ABC.Decoder Real

variable {P : ProbeParameters}
  {L f : ℝ}

attribute [local instance] s_ne_zero

@[reducible] noncomputable def ec82752_1634_1_66 :
    Real :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Rules.Scale.K Bool.false (nat_lit 1000000) (nat_lit 1)

@[reducible] noncomputable def ec82752_1634_1_69 :
    Real :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Rules.Scale.K Bool.false (nat_lit 2) (nat_lit 1)

@[reducible] noncomputable def ec82752_1634_1_72 :
    Real :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Rules.Scale.K Bool.false (nat_lit 5) (nat_lit 1)

@[reducible] noncomputable def ec82752_1634_1_77 :
    Real :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Rules.Scale.K Bool.false (nat_lit 15625) (nat_lit 1)

@[reducible] noncomputable def ec82752_1634_1_175 :
    Real :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.false ec82752_1634_1_124

@[reducible] noncomputable def ec82752_1634_1_181 :
    Real :=
  OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale (nat_lit 1048576) ec82752_1634_1_124

@[reducible] noncomputable def ec82752_1634_1_456 :
    Real :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.false (@OfNat.ofNat.{0} Real (nat_lit 2) (@instOfNatAtLeastTwo.{0} Real (nat_lit 2) Real.instNatCast (@Nat.instAtLeastTwoHAddOfNat ec82752_1634_1_105 (@Nat.instNeZeroSucc (@OfNat.ofNat.{0} Nat (nat_lit 0) (instOfNatNat (nat_lit 0)))))))

@[reducible] noncomputable def ec82752_1634_1_481 :
    Real :=
  OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale (nat_lit 2) ec82752_1634_1_456

@[reducible] noncomputable def ec82752_1634_1_491 :
    Real :=
  OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale (nat_lit 1) ec82752_1634_1_456

@[reducible] noncomputable def ec82752_1634_1_524 :
    Real :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.false ec82752_1634_1_503

@[reducible] noncomputable def ec82752_2503_1_28 :
    Real :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Rules.Scale.K Bool.false (nat_lit 15625) (nat_lit 1)

@[reducible] noncomputable def ec82752_2503_1_29 :
    Real :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Rules.Scale.K Bool.false (nat_lit 5) (nat_lit 1)

@[reducible] noncomputable def ec82752_2503_1_31 :
    Real :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Rules.Scale.K Bool.false (nat_lit 1000000) (nat_lit 1)

@[reducible] noncomputable def ec82752_2503_1_33 :
    Real :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Rules.Scale.K Bool.false (nat_lit 2) (nat_lit 1)

@[reducible] noncomputable def ec82752_2503_1_98 :
    Real :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.false ec82752_2503_1_62

@[reducible] noncomputable def ec82752_2503_1_252 :
    Real :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.false (@OfNat.ofNat.{0} Real (nat_lit 2) (@instOfNatAtLeastTwo.{0} Real (nat_lit 2) Real.instNatCast (@Nat.instAtLeastTwoHAddOfNat ec82752_2503_1_51 (@Nat.instNeZeroSucc (@OfNat.ofNat.{0} Nat (nat_lit 0) (instOfNatNat (nat_lit 0)))))))

@[reducible] noncomputable def ec82752_2503_1_288 :
    Real :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.false ec82752_2503_1_272

end OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.Pad
end
end

section
-- module Solutions.OAIQ844VE.EffectiveVojta_Obstruction_PaddedPath
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

/-!
# From encoded lists to padded lists

At the initial scale match each block of the padding list to its right
translate by the corresponding small mask. Correct the translated list
modulo `ℓ^s` to obtain its encoding. At the final scale, centrality of the
translation allows us to use the same matching permutation at every label.
-/

section
noncomputable section

namespace OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport

open OAI.NumberTheory.ABC Decoder Transport Real

variable {P : ProbeParameters}
  {L : ℝ}

attribute [local instance] s_ne_zero

@[reducible] noncomputable def ec27420_2864_1_31 :
    Real :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Rules.Scale.K Bool.false (nat_lit 2) (nat_lit 1)

@[reducible] noncomputable def ec27420_2864_1_33 :
    Real :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Rules.Scale.K Bool.false (nat_lit 1000000) (nat_lit 1)

@[reducible] noncomputable def ec27420_2864_1_36 :
    Real :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Rules.Scale.K Bool.false (nat_lit 15625) (nat_lit 1)

@[reducible] noncomputable def ec27420_2864_1_38 :
    Real :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Rules.Scale.K Bool.false (nat_lit 5) (nat_lit 1)

@[reducible] noncomputable def ec27420_2864_1_97 :
    Real :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.false ec27420_2864_1_62

@[reducible] noncomputable def ec27420_2864_1_277 :
    Real :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.false (@OfNat.ofNat.{0} Real (nat_lit 2) (@instOfNatAtLeastTwo.{0} Real (nat_lit 2) Real.instNatCast (@Nat.instAtLeastTwoHAddOfNat ec27420_2864_1_58 (@Nat.instNeZeroSucc (@OfNat.ofNat.{0} Nat (nat_lit 0) (instOfNatNat (nat_lit 0)))))))

@[reducible] noncomputable def ec27420_2864_1_290 :
    Real :=
  OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale (nat_lit 2) ec27420_2864_1_277

@[reducible] noncomputable def ec27420_2864_1_324 :
    Real :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.false ec27420_2864_1_310

@[reducible] noncomputable def ec27420_3653_1_8 :
    Real :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Rules.Scale.K Bool.false (nat_lit 1000000) (nat_lit 1)

@[reducible] noncomputable def ec27420_3653_1_10 :
    Real :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Rules.Scale.K Bool.false (nat_lit 5) (nat_lit 1)

@[reducible] noncomputable def ec27420_3653_1_11 :
    Real :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Rules.Scale.K Bool.false (nat_lit 2) (nat_lit 1)

@[reducible] noncomputable def ec27420_3653_1_12 :
    Real :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Rules.Scale.K Bool.false (nat_lit 15625) (nat_lit 1)

@[reducible] noncomputable def ec27420_3653_1_58 :
    Real :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.false (@OfNat.ofNat.{0} Real (nat_lit 2) (@instOfNatAtLeastTwo.{0} Real (nat_lit 2) Real.instNatCast (@Nat.instAtLeastTwoHAddOfNat ec27420_3653_1_15 (@Nat.instNeZeroSucc (@OfNat.ofNat.{0} Nat (nat_lit 0) (instOfNatNat (nat_lit 0)))))))

@[reducible] noncomputable def ec27420_3653_1_71 :
    Real :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.false ec27420_3653_1_69

end OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport
end
end
end

section
-- module Solutions.OAIQ844VE.EffectiveVojta_Obstruction_TransportSchedule
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

/-!
# Bounds along the geometric sequence of box scales

At scale `u` the allowance `costBound` is `(u/H)^(1/10000)`. On the interval
from `span P 387` to `20 * H / K` it is small enough for Hermite
interpolation and large enough for congruence correction. Its increase
in a single expansion step covers the square of its current value.
This bounds the sum of all previous transport costs.
-/

section
noncomputable section

namespace OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport

open OAI.NumberTheory.ABC.Transport Expansion Real

variable (P : ProbeParameters)

@[reducible] noncomputable def ec91734_1105_1_25 :
    Real :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Rules.Scale.K Bool.true (nat_lit 2) (nat_lit 1)

@[reducible] noncomputable def ec91734_1105_1_27 :
    Real :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Rules.Scale.K Bool.true (nat_lit 1000000) (nat_lit 1)

@[reducible] noncomputable def ec91734_1105_1_28 :
    Real :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Rules.Scale.K Bool.true (nat_lit 15625) (nat_lit 1)

@[reducible] noncomputable def ec91734_1105_1_31 :
    Real :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Rules.Scale.K Bool.true (nat_lit 5) (nat_lit 1)

@[reducible] noncomputable def ec91734_1105_1_32 :
    Real :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Rules.Scale.K Bool.true (nat_lit 8) (nat_lit 1)

@[reducible] noncomputable def ec91734_1105_1_113 :
    Real :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.true ec91734_1105_1_56

@[reducible] noncomputable def ec91734_1105_1_258 :
    Real :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.true ec91734_1105_1_250

@[reducible] noncomputable def ec91734_1105_1_288 :
    Real :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.true ec91734_1105_1_280

namespace Range

variable {P}
  {u : ℝ}

@[reducible] noncomputable def ec91734_1896_1_2 :
    Real → Real :=
  fun (u : Real) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.false u

@[reducible] noncomputable def ec91734_1896_1_10 :
    Real :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Rules.Scale.K Bool.false (nat_lit 1000000) (nat_lit 1)

@[reducible] noncomputable def ec91734_1896_1_12 :
    Real :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Rules.Scale.K Bool.false (nat_lit 5) (nat_lit 1)

@[reducible] noncomputable def ec91734_1896_1_13 :
    Real :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Rules.Scale.K Bool.false (nat_lit 2) (nat_lit 1)

@[reducible] noncomputable def ec91734_1896_1_14 :
    Real :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Rules.Scale.K Bool.false (nat_lit 15625) (nat_lit 1)

@[reducible] noncomputable def ec91734_1896_1_50 :
    Real :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.false (@OfNat.ofNat.{0} Real (nat_lit 2) (@instOfNatAtLeastTwo.{0} Real (nat_lit 2) Real.instNatCast (@Nat.instAtLeastTwoHAddOfNat (@OfNat.ofNat.{0} Nat (nat_lit 1) (instOfNatNat (nat_lit 1))) (@Nat.instNeZeroSucc (@OfNat.ofNat.{0} Nat (nat_lit 0) (instOfNatNat (nat_lit 0)))))))

@[reducible] noncomputable def ec91734_1896_1_62 :
    Real :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.false ec91734_1896_1_60

@[reducible] noncomputable def ec91734_1974_1_2 :
    Real → Real :=
  fun (u : Real) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.false u

@[reducible] noncomputable def ec91734_1974_1_8 :
    Real :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Rules.Scale.K Bool.false (nat_lit 5) (nat_lit 1)

@[reducible] noncomputable def ec91734_1974_1_10 :
    Real :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Rules.Scale.K Bool.false (nat_lit 2) (nat_lit 1)

@[reducible] noncomputable def ec91734_1974_1_12 :
    Real :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Rules.Scale.K Bool.false (nat_lit 1000000) (nat_lit 1)

@[reducible] noncomputable def ec91734_1974_1_13 :
    Real :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Rules.Scale.K Bool.false (nat_lit 15625) (nat_lit 1)

@[reducible] noncomputable def ec91734_1974_1_15 :
    Real :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Rules.Scale.K Bool.false (nat_lit 20) (nat_lit 1)

@[reducible] noncomputable def ec91734_1974_1_61 :
    Real :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.false (@OfNat.ofNat.{0} Real (nat_lit 2) (@instOfNatAtLeastTwo.{0} Real (nat_lit 2) Real.instNatCast (@Nat.instAtLeastTwoHAddOfNat (@OfNat.ofNat.{0} Nat (nat_lit 1) (instOfNatNat (nat_lit 1))) (@Nat.instNeZeroSucc (@OfNat.ofNat.{0} Nat (nat_lit 0) (instOfNatNat (nat_lit 0)))))))

@[reducible] noncomputable def ec91734_1974_1_72 :
    Real :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.false ec91734_1974_1_70

@[reducible] noncomputable def ec91734_2081_1_10 :
    Real :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Rules.Scale.K Bool.false (nat_lit 1000000) (nat_lit 1)

@[reducible] noncomputable def ec91734_2081_1_11 :
    Real :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Rules.Scale.K Bool.false (nat_lit 5) (nat_lit 1)

@[reducible] noncomputable def ec91734_2081_1_12 :
    Real :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Rules.Scale.K Bool.false (nat_lit 15625) (nat_lit 1)

@[reducible] noncomputable def ec91734_2081_1_15 :
    Real :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Rules.Scale.K Bool.false (nat_lit 2) (nat_lit 1)

@[reducible] noncomputable def ec91734_2081_1_52 :
    Real :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.false (@OfNat.ofNat.{0} Real (nat_lit 2) (@instOfNatAtLeastTwo.{0} Real (nat_lit 2) Real.instNatCast (@Nat.instAtLeastTwoHAddOfNat ec91734_2081_1_17 (@Nat.instNeZeroSucc (@OfNat.ofNat.{0} Nat (nat_lit 0) (instOfNatNat (nat_lit 0)))))))

@[reducible] noncomputable def ec91734_2081_1_62 :
    Real :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.false ec91734_2081_1_60

@[reducible] noncomputable def ec91734_2081_1_80 :
    Real → Real :=
  fun (u : Real) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.false (ec91734_2081_1_74 u)

@[reducible] noncomputable def ec91734_2190_1_3 :
    Real → Real :=
  fun (u : Real) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.false u

@[reducible] noncomputable def ec91734_2190_1_19 :
    Real :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Rules.Scale.K Bool.false (nat_lit 1) (nat_lit 20)

@[reducible] noncomputable def ec91734_2190_1_20 :
    Real :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Rules.Scale.K Bool.false (nat_lit 5) (nat_lit 1)

@[reducible] noncomputable def ec91734_2190_1_23 :
    Real :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Rules.Scale.K Bool.false (nat_lit 1000000) (nat_lit 1)

@[reducible] noncomputable def ec91734_2190_1_25 :
    Real :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Rules.Scale.K Bool.false (nat_lit 20) (nat_lit 1)

@[reducible] noncomputable def ec91734_2190_1_26 :
    Real :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Rules.Scale.K Bool.false (nat_lit 2) (nat_lit 1)

@[reducible] noncomputable def ec91734_2190_1_28 :
    Real :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Rules.Scale.K Bool.false (nat_lit 15625) (nat_lit 1)

@[reducible] noncomputable def ec91734_2190_1_91 :
    Real :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.false (@OfNat.ofNat.{0} Real (nat_lit 2) (@instOfNatAtLeastTwo.{0} Real (nat_lit 2) Real.instNatCast (@Nat.instAtLeastTwoHAddOfNat (@OfNat.ofNat.{0} Nat (nat_lit 1) (instOfNatNat (nat_lit 1))) (@Nat.instNeZeroSucc (@OfNat.ofNat.{0} Nat (nat_lit 0) (instOfNatNat (nat_lit 0)))))))

@[reducible] noncomputable def ec91734_2190_1_107 :
    Real :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.false ec91734_2190_1_105

@[reducible] noncomputable def ec91734_2311_1_22 :
    Real → Real :=
  fun (u : Real) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.false u

@[reducible] noncomputable def ec91734_2311_1_37 :
    Real :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Rules.Scale.K Bool.false (nat_lit 5) (nat_lit 1)

@[reducible] noncomputable def ec91734_2311_1_39 :
    Real :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Rules.Scale.K Bool.false (nat_lit 20) (nat_lit 1)

@[reducible] noncomputable def ec91734_2311_1_43 :
    Real :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Rules.Scale.K Bool.false (nat_lit 1000000) (nat_lit 1)

@[reducible] noncomputable def ec91734_2311_1_44 :
    Real :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Rules.Scale.K Bool.false (nat_lit 15625) (nat_lit 1)

@[reducible] noncomputable def ec91734_2311_1_45 :
    Real :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Rules.Scale.K Bool.false (nat_lit 2) (nat_lit 1)

@[reducible] noncomputable def ec91734_2311_1_137 :
    Real :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.false ec91734_2311_1_77

@[reducible] noncomputable def ec91734_2311_1_330 :
    Real :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.false (@OfNat.ofNat.{0} Real (nat_lit 2) (@instOfNatAtLeastTwo.{0} Real (nat_lit 2) Real.instNatCast (@Nat.instAtLeastTwoHAddOfNat (@OfNat.ofNat.{0} Nat (nat_lit 1) (instOfNatNat (nat_lit 1))) (@Nat.instNeZeroSucc (@OfNat.ofNat.{0} Nat (nat_lit 0) (instOfNatNat (nat_lit 0)))))))

@[reducible] noncomputable def ec91734_2311_1_385 :
    Real :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.false ec91734_2311_1_368

@[reducible] noncomputable def ec91734_2524_1_2 :
    Real → Real :=
  fun (u : Real) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.false u

@[reducible] noncomputable def ec91734_2524_1_27 :
    Real :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Rules.Scale.K Bool.false (nat_lit 2) (nat_lit 1)

@[reducible] noncomputable def ec91734_2524_1_28 :
    Real :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Rules.Scale.K Bool.false (nat_lit 5) (nat_lit 1)

@[reducible] noncomputable def ec91734_2524_1_29 :
    Real :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Rules.Scale.K Bool.false (nat_lit 15625) (nat_lit 1)

@[reducible] noncomputable def ec91734_2524_1_31 :
    Real :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Rules.Scale.K Bool.false (nat_lit 1000000) (nat_lit 1)

@[reducible] noncomputable def ec91734_2524_1_99 :
    Real :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.false ec91734_2524_1_59

@[reducible] noncomputable def ec91734_2524_1_283 :
    Real :=
  @OfNat.ofNat.{0} Real (nat_lit 2) (@instOfNatAtLeastTwo.{0} Real (nat_lit 2) Real.instNatCast (@Nat.instAtLeastTwoHAddOfNat (@OfNat.ofNat.{0} Nat (nat_lit 1) (instOfNatNat (nat_lit 1))) (@Nat.instNeZeroSucc (@OfNat.ofNat.{0} Nat (nat_lit 0) (instOfNatNat (nat_lit 0))))))

@[reducible] noncomputable def ec91734_2524_1_289 :
    Real :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.false ec91734_2524_1_283

@[reducible] noncomputable def ec91734_2524_1_332 :
    Real :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.false ec91734_2524_1_311

@[reducible] noncomputable def ec91734_2524_1_336 :
    Real → Real :=
  fun (u : Real) ↦ ec91734_2524_1_71 ec91734_2524_1_283 u

@[reducible] noncomputable def ec91734_2524_1_344 :
    Real → Real :=
  fun (u : Real) ↦ Real.exp (ec91734_2524_1_336 u)

@[reducible] noncomputable def ec91734_2524_1_358 :
    Real → Real :=
  fun (u : Real) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.false (ec91734_2524_1_344 u)

@[reducible] noncomputable def ec91734_2642_1_13 :
    Real → Real :=
  fun (u : Real) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.false u

@[reducible] noncomputable def ec91734_2642_1_22 :
    Real :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Rules.Scale.K Bool.false (nat_lit 15625) (nat_lit 1)

@[reducible] noncomputable def ec91734_2642_1_23 :
    Real :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Rules.Scale.K Bool.false (nat_lit 1000000) (nat_lit 1)

@[reducible] noncomputable def ec91734_2642_1_24 :
    Real :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Rules.Scale.K Bool.false (nat_lit 2) (nat_lit 1)

@[reducible] noncomputable def ec91734_2642_1_27 :
    Real :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Rules.Scale.K Bool.false (nat_lit 5) (nat_lit 1)

@[reducible] noncomputable def ec91734_2642_1_28 :
    Real :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Rules.Scale.K Bool.false (nat_lit 16) (nat_lit 1)

@[reducible] noncomputable def ec91734_2642_1_31 :
    Real :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Rules.Scale.K Bool.false (nat_lit 1) (nat_lit 2)

@[reducible] noncomputable def ec91734_2642_1_87 :
    Real :=
  ec91734_2642_1_4 (ec91734_2642_1_30 ((by have ec_h := (show Nat.AtLeastTwo (@HAdd.hAdd.{0, 0, 0} Nat Nat Nat (@instHAdd.{0} Nat instAddNat) (@OfNat.ofNat.{0} Nat (nat_lit 1) (instOfNatNat (nat_lit 1))) (@OfNat.ofNat.{0} Nat (nat_lit 1) (instOfNatNat (nat_lit 1)))) from inferInstance); (try unfold HAdd.hAdd instHAdd instAddNat OfNat.ofNat instOfNatNat at ec_h); exact ec_h)))

@[reducible] noncomputable def ec91734_2642_1_92 :
    Real :=
  ec91734_2642_1_12 ec91734_2642_1_87

@[reducible] noncomputable def ec91734_2642_1_105 :
    Real :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.false (ec91734_2642_1_4 (ec91734_2642_1_30 (@Nat.instAtLeastTwoHAddOfNat (@OfNat.ofNat.{0} Nat (nat_lit 1) (instOfNatNat (nat_lit 1))) (@Nat.instNeZeroSucc (@OfNat.ofNat.{0} Nat (nat_lit 0) (instOfNatNat (nat_lit 0)))))))

@[reducible] noncomputable def ec91734_2642_1_125 :
    Real :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.false ec91734_2642_1_117

@[reducible] noncomputable def ec91734_2864_1_62 :
    Real :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Rules.Scale.K Bool.false (nat_lit 15625) (nat_lit 1)

@[reducible] noncomputable def ec91734_2864_1_64 :
    Real :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Rules.Scale.K Bool.false (nat_lit 20) (nat_lit 1)

@[reducible] noncomputable def ec91734_2864_1_68 :
    Real :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Rules.Scale.K Bool.false (nat_lit 1) (nat_lit 20)

@[reducible] noncomputable def ec91734_2864_1_70 :
    Real :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Rules.Scale.K Bool.false (nat_lit 1000000) (nat_lit 1)

@[reducible] noncomputable def ec91734_2864_1_71 :
    Real :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Rules.Scale.K Bool.false (nat_lit 2) (nat_lit 1)

@[reducible] noncomputable def ec91734_2864_1_73 :
    Real :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Rules.Scale.K Bool.false (nat_lit 5) (nat_lit 1)

@[reducible] noncomputable def ec91734_2864_1_249 :
    Real :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.false ec91734_2864_1_134

@[reducible] noncomputable def ec91734_2864_1_462 :
    Real :=
  ec91734_2864_1_3 (ec91734_2864_1_69 ((by have ec_h := (show Nat.AtLeastTwo (@HAdd.hAdd.{0, 0, 0} Nat Nat Nat (@instHAdd.{0} Nat instAddNat) (@OfNat.ofNat.{0} Nat (nat_lit 1) (instOfNatNat (nat_lit 1))) (@OfNat.ofNat.{0} Nat (nat_lit 1) (instOfNatNat (nat_lit 1)))) from inferInstance); (try unfold HAdd.hAdd instHAdd instAddNat OfNat.ofNat instOfNatNat at ec_h); exact ec_h)))

@[reducible] noncomputable def ec91734_2864_1_590 :
    Real :=
  ec91734_2864_1_18 ec91734_2864_1_462

@[reducible] noncomputable def ec91734_2864_1_667 :
    Real :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.false (ec91734_2864_1_3 (ec91734_2864_1_69 (@Nat.instAtLeastTwoHAddOfNat (@OfNat.ofNat.{0} Nat (nat_lit 1) (instOfNatNat (nat_lit 1))) (@Nat.instNeZeroSucc (@OfNat.ofNat.{0} Nat (nat_lit 0) (instOfNatNat (nat_lit 0)))))))

@[reducible] noncomputable def ec91734_2864_1_706 :
    Real :=
  OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale (nat_lit 3) ec91734_2864_1_667

@[reducible] noncomputable def ec91734_2864_1_712 :
    Real :=
  OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale (nat_lit 2) ec91734_2864_1_667

@[reducible] noncomputable def ec91734_2864_1_792 :
    Real :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.false ec91734_2864_1_754

@[reducible] noncomputable def ec91734_3117_1_63 :
    Real :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Rules.Scale.K Bool.false (nat_lit 15625) (nat_lit 1)

@[reducible] noncomputable def ec91734_3117_1_64 :
    Real :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Rules.Scale.K Bool.false (nat_lit 10000) (nat_lit 1)

@[reducible] noncomputable def ec91734_3117_1_66 :
    Real :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Rules.Scale.K Bool.false (nat_lit 1000000) (nat_lit 1)

@[reducible] noncomputable def ec91734_3117_1_72 :
    Real :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Rules.Scale.K Bool.false (nat_lit 625) (nat_lit 1)

@[reducible] noncomputable def ec91734_3117_1_73 :
    Real :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Rules.Scale.K Bool.false (nat_lit 2) (nat_lit 1)

@[reducible] noncomputable def ec91734_3117_1_74 :
    Real :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Rules.Scale.K Bool.false (nat_lit 1) (nat_lit 10000)

@[reducible] noncomputable def ec91734_3117_1_76 :
    Real :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Rules.Scale.K Bool.false (nat_lit 5) (nat_lit 1)

@[reducible] noncomputable def ec91734_3117_1_78 :
    Real :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Rules.Scale.K Bool.false (nat_lit 8) (nat_lit 1)

@[reducible] noncomputable def ec91734_3117_1_123 :
    Nat → Bool :=
  Nat.ble ec91734_3117_1_110

@[reducible] noncomputable def ec91734_3117_1_175 :
    Real :=
  OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale (nat_lit 1048576) ec91734_3117_1_113

@[reducible] noncomputable def ec91734_3117_1_190 :
    Real :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.false ec91734_3117_1_113

@[reducible] noncomputable def ec91734_3117_1_430 :
    Real :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.false (@OfNat.ofNat.{0} Real (nat_lit 2) (@instOfNatAtLeastTwo.{0} Real (nat_lit 2) Real.instNatCast (@Nat.instAtLeastTwoHAddOfNat ec91734_3117_1_110 ec91734_3117_1_127)))

@[reducible] noncomputable def ec91734_3117_1_439 :
    Real :=
  OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale (nat_lit 64) ec91734_3117_1_430

@[reducible] noncomputable def ec91734_3117_1_471 :
    Real :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.false ec91734_3117_1_466

end Range

end OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport
end
end
end

section
-- module Solutions.OAIQ844VE.EffectiveVojta_Obstruction_TranslationPath
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

/-!
# Central translation of the padding list

Expand from a small box to a scale where the target translation can
be realized by matching. Return along the translated boxes. The
connections to the padding list then give simultaneous central
translations respecting the helper congruences. All channels use
the same list, independent of the values to be translated.
-/

noncomputable section

namespace OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport

open OAI.NumberTheory.ABC.Transport Expansion OAI.NumberTheory.ABC.Decoder Real

attribute [local instance] s_ne_zero

variable {P : ProbeParameters}

@[reducible] noncomputable def ec86419_1889_1_32 :
    Real :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Rules.Scale.K Bool.false (nat_lit 15625) (nat_lit 1)

@[reducible] noncomputable def ec86419_1889_1_34 :
    Real :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Rules.Scale.K Bool.false (nat_lit 2) (nat_lit 1)

@[reducible] noncomputable def ec86419_1889_1_35 :
    Real :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Rules.Scale.K Bool.false (nat_lit 5) (nat_lit 1)

@[reducible] noncomputable def ec86419_1889_1_38 :
    Real :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Rules.Scale.K Bool.false (nat_lit 1000000) (nat_lit 1)

@[reducible] noncomputable def ec86419_1889_1_41 :
    Real :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Rules.Scale.K Bool.false (nat_lit 10) (nat_lit 1)

@[reducible] noncomputable def ec86419_1889_1_71 :
    Real :=
  ec86419_1889_1_30 (ec86419_1889_1_5 Real.instNatCast OAI.EcAux.ecaux_dafd3102bb)

@[reducible] noncomputable def ec86419_1889_1_122 :
    Real :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.false ec86419_1889_1_116

@[reducible] noncomputable def ec86419_1889_1_138 :
    Real :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.false ec86419_1889_1_133

variable {L v : ℝ}
  {e : ℕ}

@[reducible] noncomputable def ec86419_2359_1_52 :
    Real :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Rules.Scale.K Bool.false (nat_lit 5) (nat_lit 1)

@[reducible] noncomputable def ec86419_2359_1_53 :
    Real :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Rules.Scale.K Bool.false (nat_lit 2) (nat_lit 1)

@[reducible] noncomputable def ec86419_2359_1_54 :
    Real :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Rules.Scale.K Bool.false (nat_lit 15625) (nat_lit 1)

@[reducible] noncomputable def ec86419_2359_1_58 :
    Real :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Rules.Scale.K Bool.false (nat_lit 1000000) (nat_lit 1)

@[reducible] noncomputable def ec86419_2359_1_60 :
    Real :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Rules.Scale.K Bool.false (nat_lit 1) (nat_lit 2)

@[reducible] noncomputable def ec86419_2359_1_216 :
    Real :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.false ec86419_2359_1_114

@[reducible] noncomputable def ec86419_2359_1_577 :
    Real :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.false (ec86419_2359_1_3 (ec86419_2359_1_57 (@Nat.instAtLeastTwoHAddOfNat (@OfNat.ofNat.{0} Nat (nat_lit 1) (instOfNatNat (nat_lit 1))) (@Nat.instNeZeroSucc (@OfNat.ofNat.{0} Nat (nat_lit 0) (instOfNatNat (nat_lit 0)))))))

@[reducible] noncomputable def ec86419_2359_1_600 :
    Real :=
  OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale (nat_lit 4) ec86419_2359_1_577

@[reducible] noncomputable def ec86419_2359_1_612 :
    Real :=
  OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale (nat_lit 8) ec86419_2359_1_577

@[reducible] noncomputable def ec86419_2359_1_692 :
    Real :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.false ec86419_2359_1_656

end OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport
end
end

section
-- module Solutions.OAIQ844VE.EffectiveVojta_Obstruction_NetworkExistence
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

/-!
# Existence of simultaneous transports at the simulation primes

Ordinary box expansion gives a common transport from the initial box
to an intermediate box. From there, expand to the scale of the padding
list, realize the central translation, and return along the translated
expansion. At each helper the second transport agrees with the target
modulo a prime power. Both transports use integer matrices.
-/

noncomputable section

namespace OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport

open OAI.NumberTheory.ABC Decoder Transport Real Filter

attribute [local instance] s_ne_zero

/-! ## Three scales besides those internal to `CentralTransport` -/

variable (P : ProbeParameters)

@[reducible] noncomputable def ec53021_1634_1_18 :
    Real :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Rules.Scale.K Bool.true (nat_lit 125) (nat_lit 1)

@[reducible] noncomputable def ec53021_1634_1_19 :
    Real :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Rules.Scale.K Bool.true (nat_lit 5) (nat_lit 1)

@[reducible] noncomputable def ec53021_1634_1_20 :
    Real :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Rules.Scale.K Bool.false (nat_lit 2) (nat_lit 1)

@[reducible] noncomputable def ec53021_1634_1_21 :
    Real :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Rules.Scale.K Bool.true (nat_lit 9765625) (nat_lit 1)

@[reducible] noncomputable def ec53021_1634_1_22 :
    Real :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Rules.Scale.K Bool.true (nat_lit 2) (nat_lit 1)

@[reducible] noncomputable def ec53021_1634_1_23 :
    Real :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Rules.Scale.K Bool.true (nat_lit 1000) (nat_lit 1)

@[reducible] noncomputable def ec53021_1634_1_24 :
    Real :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Rules.Scale.K Bool.false (nat_lit 1000000) (nat_lit 1)

@[reducible] noncomputable def ec53021_1634_1_25 :
    Real :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Rules.Scale.K Bool.false (nat_lit 5) (nat_lit 1)

@[reducible] noncomputable def ec53021_1634_1_26 :
    Real :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Rules.Scale.K Bool.true (nat_lit 10000000000) (nat_lit 1)

@[reducible] noncomputable def ec53021_1634_1_30 :
    Real :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Rules.Scale.K Bool.false (nat_lit 15625) (nat_lit 1)

@[reducible] noncomputable def ec53021_1634_1_134 :
    Real :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.true ec53021_1634_1_119

@[reducible] noncomputable def ec53021_1634_1_136 :
    Real :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.false ec53021_1634_1_119

@[reducible] noncomputable def ec53021_1634_1_160 :
    Real :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.false ec53021_1634_1_151

@[reducible] noncomputable def ec53021_1634_1_202 :
    Real :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.true ec53021_1634_1_194

@[reducible] noncomputable def ec53021_1634_1_547 :
    Real → Real :=
  fun (hub : Real) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.false hub

@[reducible] noncomputable def ec53021_2221_1_12 :
    Real :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Rules.Scale.K Bool.false (nat_lit 15625) (nat_lit 1)

@[reducible] noncomputable def ec53021_2221_1_13 :
    Real :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Rules.Scale.K Bool.false (nat_lit 2) (nat_lit 1)

@[reducible] noncomputable def ec53021_2221_1_14 :
    Real :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Rules.Scale.K Bool.false (nat_lit 1000000) (nat_lit 1)

@[reducible] noncomputable def ec53021_2221_1_15 :
    Real :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Rules.Scale.K Bool.false (nat_lit 5) (nat_lit 1)

@[reducible] noncomputable def ec53021_2221_1_16 :
    Real :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Rules.Scale.K Bool.false (nat_lit 64) (nat_lit 1)

@[reducible] noncomputable def ec53021_2221_1_88 :
    Real :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.false (@OfNat.ofNat.{0} Real (nat_lit 2) (@instOfNatAtLeastTwo.{0} Real (nat_lit 2) Real.instNatCast (@Nat.instAtLeastTwoHAddOfNat (@OfNat.ofNat.{0} Nat (nat_lit 1) (instOfNatNat (nat_lit 1))) (@Nat.instNeZeroSucc (@OfNat.ofNat.{0} Nat (nat_lit 0) (instOfNatNat (nat_lit 0)))))))

@[reducible] noncomputable def ec53021_2221_1_107 :
    Real :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.false ec53021_2221_1_103

@[reducible] noncomputable def ec53021_2381_1_11 :
    Real :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Rules.Scale.K Bool.true (nat_lit 5) (nat_lit 1)

@[reducible] noncomputable def ec53021_2381_1_12 :
    Real :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Rules.Scale.K Bool.true (nat_lit 1000) (nat_lit 1)

@[reducible] noncomputable def ec53021_2381_1_13 :
    Real :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Rules.Scale.K Bool.true (nat_lit 9765625) (nat_lit 1)

@[reducible] noncomputable def ec53021_2381_1_14 :
    Real :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Rules.Scale.K Bool.true (nat_lit 2) (nat_lit 1)

@[reducible] noncomputable def ec53021_2381_1_15 :
    Real :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Rules.Scale.K Bool.true (nat_lit 4) (nat_lit 1)

@[reducible] noncomputable def ec53021_2381_1_16 :
    Real :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Rules.Scale.K Bool.true (nat_lit 125) (nat_lit 1)

@[reducible] noncomputable def ec53021_2381_1_17 :
    Real :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Rules.Scale.K Bool.true (nat_lit 10000000000) (nat_lit 1)

@[reducible] noncomputable def ec53021_2381_1_104 :
    Real :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.true (@OfNat.ofNat.{0} Real (nat_lit 2) (@instOfNatAtLeastTwo.{0} Real (nat_lit 2) Real.instNatCast (@Nat.instAtLeastTwoHAddOfNat (@OfNat.ofNat.{0} Nat (nat_lit 1) (instOfNatNat (nat_lit 1))) (@Nat.instNeZeroSucc (@OfNat.ofNat.{0} Nat (nat_lit 0) (instOfNatNat (nat_lit 0)))))))

@[reducible] noncomputable def ec53021_2381_1_147 :
    Real :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.true ec53021_2381_1_140

@[reducible] noncomputable def ec53021_2566_1_8 :
    Real :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Rules.Scale.K Bool.true (nat_lit 125) (nat_lit 1)

@[reducible] noncomputable def ec53021_2566_1_9 :
    Real :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Rules.Scale.K Bool.true (nat_lit 5) (nat_lit 1)

@[reducible] noncomputable def ec53021_2566_1_10 :
    Real :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Rules.Scale.K Bool.true (nat_lit 10000000000) (nat_lit 1)

@[reducible] noncomputable def ec53021_2566_1_11 :
    Real :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Rules.Scale.K Bool.true (nat_lit 2) (nat_lit 1)

@[reducible] noncomputable def ec53021_2566_1_12 :
    Real :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Rules.Scale.K Bool.true (nat_lit 1000) (nat_lit 1)

@[reducible] noncomputable def ec53021_2566_1_13 :
    Real :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Rules.Scale.K Bool.true (nat_lit 9765625) (nat_lit 1)

@[reducible] noncomputable def ec53021_2566_1_59 :
    Real :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.true (@OfNat.ofNat.{0} Real (nat_lit 2) (@instOfNatAtLeastTwo.{0} Real (nat_lit 2) Real.instNatCast (@Nat.instAtLeastTwoHAddOfNat (@OfNat.ofNat.{0} Nat (nat_lit 1) (instOfNatNat (nat_lit 1))) (@Nat.instNeZeroSucc (@OfNat.ofNat.{0} Nat (nat_lit 0) (instOfNatNat (nat_lit 0)))))))

@[reducible] noncomputable def ec53021_2566_1_84 :
    Real :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.true ec53021_2566_1_79

variable {P}

namespace Plan

@[reducible] noncomputable def ec53021_2689_1_9 :
    Real :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Rules.Scale.K Bool.false (nat_lit 1000000) (nat_lit 1)

@[reducible] noncomputable def ec53021_2689_1_10 :
    Real :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Rules.Scale.K Bool.false (nat_lit 2) (nat_lit 1)

@[reducible] noncomputable def ec53021_2689_1_12 :
    Real :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Rules.Scale.K Bool.false (nat_lit 15625) (nat_lit 1)

@[reducible] noncomputable def ec53021_2689_1_13 :
    Real :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Rules.Scale.K Bool.false (nat_lit 5) (nat_lit 1)

@[reducible] noncomputable def ec53021_2689_1_47 :
    Real :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.false ec53021_2689_1_41

@[reducible] noncomputable def ec53021_2689_1_56 :
    Real :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.false ec53021_2689_1_55

@[reducible] noncomputable def ec53021_2797_1_9 :
    Real :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Rules.Scale.K Bool.true (nat_lit 2) (nat_lit 1)

@[reducible] noncomputable def ec53021_2797_1_10 :
    Real :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Rules.Scale.K Bool.true (nat_lit 9765625) (nat_lit 1)

@[reducible] noncomputable def ec53021_2797_1_11 :
    Real :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Rules.Scale.K Bool.true (nat_lit 10000000000) (nat_lit 1)

@[reducible] noncomputable def ec53021_2797_1_12 :
    Real :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Rules.Scale.K Bool.true (nat_lit 5) (nat_lit 1)

@[reducible] noncomputable def ec53021_2797_1_48 :
    Real :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.true (@OfNat.ofNat.{0} Real (nat_lit 2) (@instOfNatAtLeastTwo.{0} Real (nat_lit 2) Real.instNatCast (@Nat.instAtLeastTwoHAddOfNat (@OfNat.ofNat.{0} Nat (nat_lit 1) (instOfNatNat (nat_lit 1))) (@Nat.instNeZeroSucc (@OfNat.ofNat.{0} Nat (nat_lit 0) (instOfNatNat (nat_lit 0)))))))

@[reducible] noncomputable def ec53021_2797_1_77 :
    Real :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.true ec53021_2797_1_71

@[reducible] noncomputable def ec53021_2924_1_14 :
    Real :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Rules.Scale.K Bool.true (nat_lit 2) (nat_lit 1)

@[reducible] noncomputable def ec53021_2924_1_15 :
    Real :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Rules.Scale.K Bool.true (nat_lit 5) (nat_lit 1)

@[reducible] noncomputable def ec53021_2924_1_16 :
    Real :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Rules.Scale.K Bool.true (nat_lit 4) (nat_lit 1)

@[reducible] noncomputable def ec53021_2924_1_17 :
    Real :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Rules.Scale.K Bool.true (nat_lit 1000000) (nat_lit 1)

@[reducible] noncomputable def ec53021_2924_1_19 :
    Real :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Rules.Scale.K Bool.true (nat_lit 15625) (nat_lit 1)

@[reducible] noncomputable def ec53021_2924_1_98 :
    Real :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.true ec53021_2924_1_86

@[reducible] noncomputable def ec53021_2924_1_120 :
    Real :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.true ec53021_2924_1_111

@[reducible] noncomputable def ec53021_3195_1_53 :
    Real :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Rules.Scale.K Bool.false (nat_lit 15625) (nat_lit 1)

@[reducible] noncomputable def ec53021_3195_1_54 :
    Real :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Rules.Scale.K Bool.false (nat_lit 1000000) (nat_lit 1)

@[reducible] noncomputable def ec53021_3195_1_55 :
    Real :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Rules.Scale.K Bool.false (nat_lit 2) (nat_lit 1)

@[reducible] noncomputable def ec53021_3195_1_56 :
    Real :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Rules.Scale.K Bool.false (nat_lit 5) (nat_lit 1)

@[reducible] noncomputable def ec53021_3195_1_57 :
    Real :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Rules.Scale.K Bool.false (nat_lit 64) (nat_lit 1)

@[reducible] noncomputable def ec53021_3195_1_208 :
    Real :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.false ec53021_3195_1_113

@[reducible] noncomputable def ec53021_3195_1_549 :
    Real :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.false (@OfNat.ofNat.{0} Real (nat_lit 2) (@instOfNatAtLeastTwo.{0} Real (nat_lit 2) Real.instNatCast (@Nat.instAtLeastTwoHAddOfNat (@OfNat.ofNat.{0} Nat (nat_lit 1) (instOfNatNat (nat_lit 1))) (@Nat.instNeZeroSucc (@OfNat.ofNat.{0} Nat (nat_lit 0) (instOfNatNat (nat_lit 0)))))))

@[reducible] noncomputable def ec53021_3195_1_580 :
    Real :=
  OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale (nat_lit 8) ec53021_3195_1_549

@[reducible] noncomputable def ec53021_3195_1_582 :
    Real :=
  OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale (nat_lit 1) ec53021_3195_1_549

@[reducible] noncomputable def ec53021_3195_1_657 :
    Real :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.false ec53021_3195_1_631

@[reducible] noncomputable def ec53021_3397_1_24 :
    Real :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Rules.Scale.K Bool.false (nat_lit 2) (nat_lit 1)

@[reducible] noncomputable def ec53021_3397_1_28 :
    Real :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Rules.Scale.K Bool.false (nat_lit 5) (nat_lit 1)

@[reducible] noncomputable def ec53021_3397_1_31 :
    Real :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Rules.Scale.K Bool.false (nat_lit 15625) (nat_lit 1)

@[reducible] noncomputable def ec53021_3397_1_33 :
    Real :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Rules.Scale.K Bool.false (nat_lit 1000000) (nat_lit 1)

@[reducible] noncomputable def ec53021_3397_1_108 :
    Real :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.false ec53021_3397_1_57

@[reducible] noncomputable def ec53021_3397_1_257 :
    Real :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.false ec53021_3397_1_244

@[reducible] noncomputable def ec53021_3397_1_288 :
    Real :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.false ec53021_3397_1_279

@[reducible] noncomputable def ec53021_3611_1_33 :
    Real :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Rules.Scale.K Bool.false (nat_lit 64) (nat_lit 1)

@[reducible] noncomputable def ec53021_3611_1_37 :
    Real :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Rules.Scale.K Bool.false (nat_lit 1000000) (nat_lit 1)

@[reducible] noncomputable def ec53021_3611_1_39 :
    Real :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Rules.Scale.K Bool.false (nat_lit 5) (nat_lit 1)

@[reducible] noncomputable def ec53021_3611_1_42 :
    Real :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Rules.Scale.K Bool.false (nat_lit 15625) (nat_lit 1)

@[reducible] noncomputable def ec53021_3611_1_43 :
    Real :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Rules.Scale.K Bool.false (nat_lit 2) (nat_lit 1)

@[reducible] noncomputable def ec53021_3611_1_108 :
    Real :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.false ec53021_3611_1_69

@[reducible] noncomputable def ec53021_3611_1_292 :
    Real :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.false ec53021_3611_1_274

@[reducible] noncomputable def ec53021_3611_1_308 :
    Real :=
  OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale (nat_lit 4) ec53021_3611_1_292

@[reducible] noncomputable def ec53021_3611_1_334 :
    Real :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.false ec53021_3611_1_314

end Plan

/-! ## Assembling on common lists -/

/-! ## Invoking the construction at sufficiently large q -/

@[reducible] noncomputable def ec53021_7088_1_26 :
    Real :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Rules.Scale.K Bool.true (nat_lit 5) (nat_lit 1)

@[reducible] noncomputable def ec53021_7088_1_28 :
    Real :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Rules.Scale.K Bool.true (nat_lit 4) (nat_lit 1)

@[reducible] noncomputable def ec53021_7088_1_29 :
    Real :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Rules.Scale.K Bool.true (nat_lit 10000000000) (nat_lit 1)

@[reducible] noncomputable def ec53021_7088_1_31 :
    Real :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Rules.Scale.K Bool.true (nat_lit 1) (nat_lit 4)

@[reducible] noncomputable def ec53021_7088_1_32 :
    Real :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Rules.Scale.K Bool.true (nat_lit 9765625) (nat_lit 1)

@[reducible] noncomputable def ec53021_7088_1_34 :
    Real :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Rules.Scale.K Bool.true (nat_lit 2) (nat_lit 1)

@[reducible] noncomputable def ec53021_7088_1_269 :
    Real :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.true (ec53021_7088_1_1 (ec53021_7088_1_33 (@Nat.instAtLeastTwoHAddOfNat ec53021_7088_1_57 (@Nat.instNeZeroSucc (@OfNat.ofNat.{0} Nat (nat_lit 0) (instOfNatNat (nat_lit 0)))))))

@[reducible] noncomputable def ec53021_7088_1_375 :
    Real :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.true ec53021_7088_1_363

end OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport
end
end


