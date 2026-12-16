-- Prove2me | Definitions.hex_9a.hex_85.Def_OAIQ844VE037
-- name    : OAIQ844VE037
-- status  : Definition
-- author  : @dbenbenn
-- created : 2026-12-16T16:53:02.47145+00:00
-- url     : https://prove2.me/theorems/9a850279-4182-5a7a-9ef4-af97ee2502e2
-- title:
--   Definitions bundle OAIQ844VE037 of the split of OpenAI, Vojta's conjecture and strong Bombieri-Lang
-- statement:
--   A definitions bundle of the split of OpenAI's proof of `OAI.NumberTheory.EffectiveVojta.Solvers.solve_correct`, `OAI.NumberTheory.EffectiveVojta.Solvers.prescribed_correct` and `OAI.NumberTheory.EffectiveVojta.Solvers.coverage`, carved from OpenAI's openai/math development (OpenAI, *Vojta's conjecture and strong Bombieri-Lang*, OpenAI Math Release, December 11, 2026, result family 383, [github.com/openai/math](https://github.com/openai/math) at commit 0a7d702, Apache License 2.0) and ported to Lean 4.33.1 and Mathlib 0df444a. The declarations and their proofs are OpenAI's.
--
--   **Contents.** It holds 191 declarations of OpenAI's Lean: 145 definitions and 46 theorems. The definitions and types are `OAI.NumberTheory.EffectiveVojta.Jacobian.Gluing.Augmented.ec73929_3569_1_126`, `OAI.NumberTheory.EffectiveVojta.Jacobian.Gluing.Augmented.ec73929_3569_1_131`, `OAI.NumberTheory.EffectiveVojta.Jacobian.Gluing.Augmented.ec73929_3569_1_16`, `OAI.NumberTheory.EffectiveVojta.Jacobian.Gluing.Augmented.ec73929_3569_1_166`, `OAI.NumberTheory.EffectiveVojta.Jacobian.Gluing.Augmented.ec73929_3569_1_171`, `OAI.NumberTheory.EffectiveVojta.Jacobian.Gluing.Augmented.ec73929_3569_1_185`, `OAI.NumberTheory.EffectiveVojta.Jacobian.Gluing.Augmented.ec73929_3569_1_189`, `OAI.NumberTheory.EffectiveVojta.Jacobian.Gluing.Augmented.ec73929_3569_1_8`, `OAI.NumberTheory.EffectiveVojta.Jacobian.Gluing.Augmented.ec73929_3569_1_95`, `OAI.NumberTheory.EffectiveVojta.Jacobian.Gluing.Augmented.ec73929_3569_1_97`, `OAI.NumberTheory.EffectiveVojta.Jacobian.Gluing.Preparation.ec27162_7006_1_1003`, `OAI.NumberTheory.EffectiveVojta.Jacobian.Gluing.Preparation.ec27162_7006_1_1009`, `OAI.NumberTheory.EffectiveVojta.Jacobian.Gluing.Preparation.ec27162_7006_1_1122`, `OAI.NumberTheory.EffectiveVojta.Jacobian.Gluing.Preparation.ec27162_7006_1_1181`, `OAI.NumberTheory.EffectiveVojta.Jacobian.Gluing.Preparation.ec27162_7006_1_206`, `OAI.NumberTheory.EffectiveVojta.Jacobian.Gluing.Preparation.ec27162_7006_1_258`, `OAI.NumberTheory.EffectiveVojta.Jacobian.Gluing.Preparation.ec27162_7006_1_260`, `OAI.NumberTheory.EffectiveVojta.Jacobian.Gluing.Preparation.ec27162_7006_1_264`, `OAI.NumberTheory.EffectiveVojta.Jacobian.Gluing.Preparation.ec27162_7006_1_265`, `OAI.NumberTheory.EffectiveVojta.Jacobian.Gluing.Preparation.ec27162_7006_1_267`, `OAI.NumberTheory.EffectiveVojta.Jacobian.Gluing.Preparation.ec27162_7006_1_268`, `OAI.NumberTheory.EffectiveVojta.Jacobian.Gluing.Preparation.ec27162_7006_1_269`, `OAI.NumberTheory.EffectiveVojta.Jacobian.Gluing.Preparation.ec27162_7006_1_270`, `OAI.NumberTheory.EffectiveVojta.Jacobian.Gluing.Preparation.ec27162_7006_1_275`, `OAI.NumberTheory.EffectiveVojta.Jacobian.Gluing.Preparation.ec27162_7006_1_277`, `OAI.NumberTheory.EffectiveVojta.Jacobian.Gluing.Preparation.ec27162_7006_1_278`, `OAI.NumberTheory.EffectiveVojta.Jacobian.Gluing.Preparation.ec27162_7006_1_283`, `OAI.NumberTheory.EffectiveVojta.Jacobian.Gluing.Preparation.ec27162_7006_1_286`, `OAI.NumberTheory.EffectiveVojta.Jacobian.Gluing.Preparation.ec27162_7006_1_2861`, `OAI.NumberTheory.EffectiveVojta.Jacobian.Gluing.Preparation.ec27162_7006_1_2862`, `OAI.NumberTheory.EffectiveVojta.Jacobian.Gluing.Preparation.ec27162_7006_1_290`, `OAI.NumberTheory.EffectiveVojta.Jacobian.Gluing.Preparation.ec27162_7006_1_2945`, `OAI.NumberTheory.EffectiveVojta.Jacobian.Gluing.Preparation.ec27162_7006_1_2946`, `OAI.NumberTheory.EffectiveVojta.Jacobian.Gluing.Preparation.ec27162_7006_1_295`, `OAI.NumberTheory.EffectiveVojta.Jacobian.Gluing.Preparation.ec27162_7006_1_2955`, `OAI.NumberTheory.EffectiveVojta.Jacobian.Gluing.Preparation.ec27162_7006_1_2957`, `OAI.NumberTheory.EffectiveVojta.Jacobian.Gluing.Preparation.ec27162_7006_1_2967`, `OAI.NumberTheory.EffectiveVojta.Jacobian.Gluing.Preparation.ec27162_7006_1_2968`, `OAI.NumberTheory.EffectiveVojta.Jacobian.Gluing.Preparation.ec27162_7006_1_3082`, `OAI.NumberTheory.EffectiveVojta.Jacobian.Gluing.Preparation.ec27162_7006_1_3085` and 105 more.
--
--   **Sources.** They come from these modules of lean/OAI/NumberTheory, in whole or in part: [`EffectiveVojta_Jacobian_GluingCorrection`](https://github.com/openai/math/blob/0a7d702ba75db81ba09de7600adeefcd637588c1/lean/OAI/NumberTheory/EffectiveVojta/Jacobian/GluingCorrection.lean), [`EffectiveVojta_Jacobian_ShortRows`](https://github.com/openai/math/blob/0a7d702ba75db81ba09de7600adeefcd637588c1/lean/OAI/NumberTheory/EffectiveVojta/Jacobian/ShortRows.lean), [`EffectiveVojta_Jacobian_SingleTargetGluing`](https://github.com/openai/math/blob/0a7d702ba75db81ba09de7600adeefcd637588c1/lean/OAI/NumberTheory/EffectiveVojta/Jacobian/SingleTargetGluing.lean).
--
--   **Imports.** It imports the bundles `OAIQ844VE007`, `OAIQ844VE008`, `OAIQ844VE009`, `OAIQ844VE011`, `OAIQ844VE012` and `OAIQ844VE013` of this split.
--
--   **Imported by** (directly, in this split): the bundles `OAIQ844VE063`, `OAIQ844VE066`, `OAIQ844VE067`, `OAIQ844VE069` and `OAIQ844VE070`.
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
import Definitions.hex_fb.hex_1c.Def_OAIQ844VE007
import Definitions.hex_23.hex_da.Def_OAIQ844VE008
import Definitions.hex_fc.hex_0e.Def_OAIQ844VE009
import Definitions.hex_70.hex_6c.Def_OAIQ844VE011
import Definitions.hex_07.hex_bf.Def_OAIQ844VE012
import Definitions.hex_b3.hex_c1.Def_OAIQ844VE013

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
@[reducible] noncomputable def ec73929_3569_1_8 :
    Real → Real :=
  fun (B : Real) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.true B

omit [Fact p.Prime] in
@[reducible] noncomputable def ec73929_3569_1_16 :
    Real :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Rules.Scale.K Bool.true (nat_lit 1) (nat_lit 2)

omit [Fact p.Prime] in
@[reducible] noncomputable def ec73929_3569_1_95 :
    (p : Nat) → (ec_h0 : Fact (Nat.Prime p)) → @Algebra.{0, 0} (ZMod p) (ZMod p) (ec73929_3569_1_71 p ec_h0) (@CommSemiring.toSemiring.{0} (ZMod p) (ec73929_3569_1_71 p ec_h0)) :=
  fun (p : Nat) (ec_h0 : Fact (Nat.Prime p)) ↦ @Algebra.id.{0} (ZMod p) (ec73929_3569_1_71 p ec_h0)

omit [Fact p.Prime] in
@[reducible] noncomputable def ec73929_3569_1_97 :
    (p : Nat) → Fact (Nat.Prime p) → Semiring.{0} (ZMod p) :=
  fun (p : Nat) (ec_h0 : Fact (Nat.Prime p)) ↦ @CommSemiring.toSemiring.{0} (ZMod p) (ec73929_3569_1_71 p ec_h0)

omit [Fact p.Prime] in
@[reducible] noncomputable def ec73929_3569_1_126 :
    Real → Real :=
  fun (B : Real) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.true (ec73929_3569_1_117 B)

omit [Fact p.Prime] in
@[reducible] noncomputable def ec73929_3569_1_131 :
    Real :=
  @Inv.inv.{0} Real Real.instInv ec73929_3569_1_124

omit [Fact p.Prime] in
@[reducible] noncomputable def ec73929_3569_1_166 :
    Real :=
  ec73929_3569_1_94 ec73929_3569_1_125 ec73929_3569_1_29

omit [Fact p.Prime] in
@[reducible] noncomputable def ec73929_3569_1_171 :
    Real :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.true ec73929_3569_1_166

omit [Fact p.Prime] in
@[reducible] noncomputable def ec73929_3569_1_185 :
    Real → Real :=
  fun (B : Real) ↦ @HDiv.hDiv.{0, 0, 0} Real Real Real (@instHDiv.{0} Real (@DivInvMonoid.toDiv.{0} Real Real.instDivInvMonoid)) (ec73929_3569_1_117 B) ec73929_3569_1_124

omit [Fact p.Prime] in
@[reducible] noncomputable def ec73929_3569_1_189 :
    Real → Real :=
  fun (B : Real) ↦ ec73929_3569_1_54 (ec73929_3569_1_117 B) ec73929_3569_1_131

end

/-! ## Single correction -/

/-! ## Correcting -/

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
open OAI.NumberTheory.Transcendence.PolyAction

/-! ## Setting -/

variable {A D κ H c B K : ℝ}

/-! ## Monomial estimates -/

/-! ## Target -/

@[reducible] noncomputable def ec27162_7006_1_206 :
    Real :=
  OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg ec27162_7006_1_157

@[reducible] noncomputable def ec27162_7006_1_258 :
    Real :=
  OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale (nat_lit 5957) ec27162_7006_1_157

@[reducible] noncomputable def ec27162_7006_1_260 :
    Real :=
  OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale (nat_lit 7) ec27162_7006_1_157

@[reducible] noncomputable def ec27162_7006_1_264 :
    Real :=
  OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale (nat_lit 20493) ec27162_7006_1_157

@[reducible] noncomputable def ec27162_7006_1_265 :
    Real :=
  ec27162_7006_1_25 ec27162_7006_1_111

@[reducible] noncomputable def ec27162_7006_1_267 :
    Int :=
  @Nat.cast.{0} Int instNatCastInt ec27162_7006_1_111

@[reducible] noncomputable def ec27162_7006_1_268 :
    Real :=
  OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale (nat_lit 1501824) ec27162_7006_1_157

@[reducible] noncomputable def ec27162_7006_1_269 :
    Real :=
  OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale (nat_lit 28429) ec27162_7006_1_157

@[reducible] noncomputable def ec27162_7006_1_270 :
    Real :=
  OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale (nat_lit 69) ec27162_7006_1_157

@[reducible] noncomputable def ec27162_7006_1_275 :
    Real :=
  OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale (nat_lit 4294967296) ec27162_7006_1_157

@[reducible] noncomputable def ec27162_7006_1_277 :
    Real :=
  OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale (nat_lit 1048576) ec27162_7006_1_157

@[reducible] noncomputable def ec27162_7006_1_278 :
    Real :=
  OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale (nat_lit 70) ec27162_7006_1_157

@[reducible] noncomputable def ec27162_7006_1_283 :
    Real :=
  OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale (nat_lit 2) ec27162_7006_1_157

@[reducible] noncomputable def ec27162_7006_1_286 :
    Real :=
  OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale (nat_lit 52693) ec27162_7006_1_157

@[reducible] noncomputable def ec27162_7006_1_290 :
    Real :=
  OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale (nat_lit 833) ec27162_7006_1_157

@[reducible] noncomputable def ec27162_7006_1_295 :
    Real :=
  OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale (nat_lit 5865) ec27162_7006_1_157

@[reducible] noncomputable def ec27162_7006_1_309 :
    Real :=
  OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg ec27162_7006_1_258

@[reducible] noncomputable def ec27162_7006_1_332 :
    Zero.{0} Int :=
  @MulZeroClass.toZero.{0} Int (@MulZeroOneClass.toMulZeroClass.{0} Int (@MonoidWithZero.toMulZeroOneClass.{0} Int ec27162_7006_1_38))

theorem ec27162_7006_1_376 :
    ∀ {b : Real}, @LT.lt.{0} Real (@Preorder.toLT.{0} Real Real.instPreorder) ec27162_7006_1_165 b → @LE.le.{0} Real (@Preorder.toLE.{0} Real Real.instPreorder) ec27162_7006_1_165 b :=
  @LT.lt.le.{0} Real Real.instPreorder ec27162_7006_1_165

@[reducible] noncomputable def ec27162_7006_1_432 :
    Real → Real → Real :=
  fun (A H : Real) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale (nat_lit 2) (ec27162_7006_1_315 A H)

@[reducible] noncomputable def ec27162_7006_1_442 :
    Real :=
  ec27162_7006_1_73 ec27162_7006_1_267

theorem ec27162_7006_1_503 :
    @Eq.{1} Real (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.Scale.K Bool.false (nat_lit 10) (@OfNat.ofNat.{0} Nat (nat_lit 1) (instOfNatNat (nat_lit 1)))) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.add (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale (nat_lit 1) (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.Scale.K Bool.false (nat_lit 2) (@OfNat.ofNat.{0} Nat (nat_lit 1) (instOfNatNat (nat_lit 1))))) (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.Scale.K Bool.false (nat_lit 5) (@OfNat.ofNat.{0} Nat (nat_lit 1) (instOfNatNat (nat_lit 1))))) :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Rules.Scale.Kproduct Bool.false (nat_lit 10) (nat_lit 1) (nat_lit 2) (nat_lit 5) (@Eq.refl.{1} Bool Bool.true) (@Eq.refl.{1} Bool Bool.true)

@[reducible] noncomputable def ec27162_7006_1_505 :
    Real :=
  ec27162_7006_1_57 (@One.toOfNat1.{0} Real (@AddMonoidWithOne.toOne.{0} Real ec27162_7006_1_137))

@[reducible] noncomputable def ec27162_7006_1_599 :
    Real :=
  @Nat.cast.{0} Real (@AddMonoidWithOne.toNatCast.{0} Real ec27162_7006_1_137) ec27162_7006_1_111

@[reducible] noncomputable def ec27162_7006_1_600 :
    Int :=
  ec27162_7006_1_31 (@Zero.toOfNat0.{0} Int ec27162_7006_1_332)

@[reducible] noncomputable def ec27162_7006_1_616 :
    Real :=
  ec27162_7006_1_190 ec27162_7006_1_267

theorem ec27162_7006_1_673 :
    ∀ (H K : Real), @LE.le.{0} Real (@Preorder.toLE.{0} Real (@PartialOrder.toPreorder.{0} Real (@SemilatticeInf.toPartialOrder.{0} Real (@Lattice.toSemilatticeInf.{0} Real (@DistribLattice.toLattice.{0} Real (@instDistribLatticeOfLinearOrder.{0} Real Real.linearOrder)))))) (ec27162_7006_1_512 H K) (@Int.cast.{0} Real (@AddGroupWithOne.toIntCast.{0} Real (@Ring.toAddGroupWithOne.{0} Real Real.instRing)) (@Int.ceil.{0} Real Real.instRing Real.linearOrder Real.instFloorRing (ec27162_7006_1_512 H K))) :=
  fun (H K : Real) ↦ @Int.le_ceil.{0} Real Real.instRing Real.linearOrder Real.instFloorRing (ec27162_7006_1_512 H K)

@[reducible] noncomputable def ec27162_7006_1_685 :
    Int :=
  ec27162_7006_1_31 (@Zero.toOfNat0.{0} Int (@AddZero.toZero.{0} Int (@AddZeroClass.toAddZero.{0} Int (@AddMonoid.toAddZeroClass.{0} Int (@AddMonoidWithOne.toAddMonoid.{0} Int ec27162_7006_1_115)))))

@[reducible] noncomputable def ec27162_7006_1_688 :
    Real :=
  ec27162_7006_1_7 (@Zero.toOfNat0.{0} Real (@AddZero.toZero.{0} Real (@AddZeroClass.toAddZero.{0} Real (@AddMonoid.toAddZeroClass.{0} Real (@AddMonoidWithOne.toAddMonoid.{0} Real ec27162_7006_1_137)))))

@[reducible] noncomputable def ec27162_7006_1_689 :
    Real :=
  ec27162_7006_1_7 (@Zero.toOfNat0.{0} Real (@NegZeroClass.toZero.{0} Real (@SubNegZeroMonoid.toNegZeroClass.{0} Real (@SubtractionMonoid.toSubNegZeroMonoid.{0} Real (@AddGroup.toSubtractionMonoid.{0} Real (@AddGroupWithOne.toAddGroup.{0} Real ec27162_7006_1_72))))))

@[reducible] noncomputable def ec27162_7006_1_780 :
    Real → Real → Real :=
  fun (H K : Real) ↦ ec27162_7006_1_190 (ec27162_7006_1_672 H K)

theorem ec27162_7006_1_848 :
    ∀ (f : Int → Prop), @Eq.{1} Int ec27162_7006_1_267 ec27162_7006_1_685 → @Eq.{1} Prop (f ec27162_7006_1_267) (f ec27162_7006_1_685) :=
  @ec27162_7006_1_67 ec27162_7006_1_267 ec27162_7006_1_685

@[reducible] noncomputable def ec27162_7006_1_868 :
    Real → Real :=
  fun (B : Real) ↦ ec27162_7006_1_305 B ec27162_7006_1_693

@[reducible] noncomputable def ec27162_7006_1_964 :
    Real → Real → Real :=
  fun (H K : Real) ↦ ec27162_7006_1_84 (@instHAdd.{0} Real ec27162_7006_1_195) (ec27162_7006_1_512 H K) ec27162_7006_1_505

@[reducible] noncomputable def ec27162_7006_1_994 :
    Real → Real → Real :=
  fun (H K : Real) ↦ ec27162_7006_1_84 (@instHAdd.{0} Real (@Distrib.toAdd.{0} Real ec27162_7006_1_205)) (ec27162_7006_1_512 H K) (ec27162_7006_1_512 H K)

@[reducible] noncomputable def ec27162_7006_1_1003 :
    Real → Real → Real :=
  fun (B K : Real) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale (nat_lit 10) (ec27162_7006_1_979 B K)

@[reducible] noncomputable def ec27162_7006_1_1009 :
    Real → Real → Real :=
  fun (B K : Real) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale (nat_lit 5) (ec27162_7006_1_979 B K)

theorem ec27162_7006_1_1012 :
    ∀ (B K : Real), @LT.lt.{0} Real Real.instLT OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.zero (ec27162_7006_1_979 B K) → @LE.le.{0} Real Real.instLE OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.zero (ec27162_7006_1_979 B K) :=
  fun (B K : Real) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.weaken OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.zero (ec27162_7006_1_979 B K)

theorem ec27162_7006_1_1031 :
    @Eq.{1} Real ec27162_7006_1_688 ec27162_7006_1_599 :=
  @Eq.symm.{1} Real ec27162_7006_1_599 ec27162_7006_1_688 ec27162_7006_1_196

theorem ec27162_7006_1_1037 :
    @Eq.{1} Int ec27162_7006_1_685 (@Nat.cast.{0} Int (@AddMonoidWithOne.toNatCast.{0} Int ec27162_7006_1_115) ec27162_7006_1_111) :=
  @Eq.symm.{1} Int (@Nat.cast.{0} Int (@AddMonoidWithOne.toNatCast.{0} Int ec27162_7006_1_115) ec27162_7006_1_111) ec27162_7006_1_685 ec27162_7006_1_225

theorem ec27162_7006_1_1066 :
    ∀ (B K : Real), And (@LE.le.{0} Real Real.instLE (ec27162_7006_1_967 B K) (@Max.max.{0} Real Real.instMax (ec27162_7006_1_967 B K) ec27162_7006_1_165)) (And (@LE.le.{0} Real Real.instLE ec27162_7006_1_165 (@Max.max.{0} Real Real.instMax (ec27162_7006_1_967 B K) ec27162_7006_1_165)) (And (@LE.le.{0} Real Real.instLE (ec27162_7006_1_967 B K) ec27162_7006_1_165 → @Eq.{1} Real (@Max.max.{0} Real Real.instMax (ec27162_7006_1_967 B K) ec27162_7006_1_165) ec27162_7006_1_165) (@LE.le.{0} Real Real.instLE ec27162_7006_1_165 (ec27162_7006_1_967 B K) → @Eq.{1} Real (@Max.max.{0} Real Real.instMax (ec27162_7006_1_967 B K) ec27162_7006_1_165) (ec27162_7006_1_967 B K)))) :=
  fun (B K : Real) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Rules.max_rules (ec27162_7006_1_967 B K) ec27162_7006_1_165

theorem ec27162_7006_1_1089 :
    ∀ (B K : Real), @LE.le.{0} Real Real.instLE ec27162_7006_1_165 (ec27162_7006_1_967 B K) → @Eq.{1} Real (@Max.max.{0} Real Real.instMax (ec27162_7006_1_967 B K) ec27162_7006_1_165) (ec27162_7006_1_967 B K) :=
  fun (B K : Real) ↦ (ec27162_7006_1_1066 B K).2.2.2

theorem ec27162_7006_1_1094 :
    ∀ (B K : Real), And (@LE.le.{0} Real Real.instLE (@OfNat.ofNat.{0} Real (nat_lit 0) (@Zero.toOfNat0.{0} Real Real.instZero)) (@Nat.cast.{0} Real Real.instNatCast (ec27162_7006_1_1092 B K))) (@LT.lt.{0} Real Real.instLT (@OfNat.ofNat.{0} Real (nat_lit 0) (@Zero.toOfNat0.{0} Real Real.instZero)) (@Nat.cast.{0} Real Real.instNatCast (ec27162_7006_1_1092 B K)) → @LE.le.{0} Real Real.instLE (@OfNat.ofNat.{0} Real (nat_lit 1) (@One.toOfNat1.{0} Real Real.instOne)) (@Nat.cast.{0} Real Real.instNatCast (ec27162_7006_1_1092 B K))) :=
  fun (B K : Real) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Rules.nat_rules (ec27162_7006_1_1092 B K)

theorem ec27162_7006_1_1113 :
    ∀ (B K : Real), @LE.le.{0} Real Real.instLE (@OfNat.ofNat.{0} Real (nat_lit 0) (@Zero.toOfNat0.{0} Real Real.instZero)) (@Nat.cast.{0} Real Real.instNatCast (ec27162_7006_1_1092 B K)) :=
  fun (B K : Real) ↦ (ec27162_7006_1_1094 B K).1

@[reducible] noncomputable def ec27162_7006_1_1122 :
    Real → Real → Real :=
  fun (B K : Real) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale (nat_lit 5) (ec27162_7006_1_1093 B K)

@[reducible] noncomputable def ec27162_7006_1_1181 :
    Real → Real → Real :=
  fun (B K : Real) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.add (ec27162_7006_1_1093 B K) ec27162_7006_1_157

theorem ec27162_7006_1_1344 :
    ∀ (H B K : Real), @Eq.{1} Real (@Int.cast.{0} Real Real.instIntCast (@HPow.hPow.{0, 0, 0} Int Nat Int (@instHPow.{0, 0} Int Nat (@NPow.toPow.{0} Int (@Monoid.toNPow.{0} Int Int.instMonoid))) (ec27162_7006_1_672 H K) (ec27162_7006_1_1092 B K))) (@HPow.hPow.{0, 0, 0} Real Nat Real (@instHPow.{0, 0} Real Nat (@NPow.toPow.{0} Real (@Monoid.toNPow.{0} Real Real.instMonoid))) (@Int.cast.{0} Real Real.instIntCast (ec27162_7006_1_672 H K)) (ec27162_7006_1_1092 B K)) :=
  fun (H B K : Real) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Rules.int_pow (ec27162_7006_1_672 H K) (ec27162_7006_1_1092 B K)

theorem ec27162_7006_1_1377 :
    ∀ (H K : Real), @LT.lt.{0} Real (@Preorder.toLT.{0} Real Real.instPreorder) ec27162_7006_1_165 (ec27162_7006_1_723 H K) :=
  fun (H K : Real) ↦ @LT.lt.trans_le.{0} Real Real.instPreorder ec27162_7006_1_165 (ec27162_7006_1_512 H K) (ec27162_7006_1_723 H K) (Real.exp_pos (ec27162_7006_1_486 H K)) (ec27162_7006_1_673 H K)

theorem ec27162_7006_1_1438 :
    ∀ (H B K : Real), @Eq.{1} Real (ec27162_7006_1_1437 H B K) (@HMul.hMul.{0, 0, 0} Real Real Real (@instHMul.{0} Real Real.instMul) (ec27162_7006_1_1437 H B K) (@OfNat.ofNat.{0} Real (nat_lit 1) (@One.toOfNat1.{0} Real Real.instOne))) :=
  fun (H B K : Real) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Monomial.Proof.single (ec27162_7006_1_1437 H B K)

theorem ec27162_7006_1_1478 :
    ∀ (B K : Real), @LT.lt.{0} Real Real.instLT OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.zero (ec27162_7006_1_979 B K) → @LE.le.{0} Real Real.instLE (ec27162_7006_1_979 B K) (ec27162_7006_1_1129 B K) → @LT.lt.{0} Real Real.instLT OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.zero (ec27162_7006_1_1129 B K) :=
  fun (B K : Real) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.chainSW OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.zero (ec27162_7006_1_979 B K) (ec27162_7006_1_1129 B K)

theorem ec27162_7006_1_1636 :
    ∀ (H K : Real), @Eq.{1} Prop (Not (@Eq.{1} Int (ec27162_7006_1_672 H K) ec27162_7006_1_267)) (Not (@Eq.{1} Int (ec27162_7006_1_672 H K) ec27162_7006_1_685)) :=
  fun (H K : Real) ↦ @ec27162_7006_1_64 (@Eq.{1} Int (ec27162_7006_1_672 H K) ec27162_7006_1_267) (@Eq.{1} Int (ec27162_7006_1_672 H K) ec27162_7006_1_685) Not (ec27162_7006_1_848 (@Eq.{1} Int (ec27162_7006_1_672 H K)) ec27162_7006_1_225)

theorem ec27162_7006_1_1726 :
    ∀ (H B K : Real), @LT.lt.{0} Real Real.instLT OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.zero (ec27162_7006_1_1436 H B K) → @LE.le.{0} Real Real.instLE (ec27162_7006_1_1436 H B K) (ec27162_7006_1_1437 H B K) → @LT.lt.{0} Real Real.instLT OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.zero (ec27162_7006_1_1437 H B K) :=
  fun (H B K : Real) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.chainSW OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.zero (ec27162_7006_1_1436 H B K) (ec27162_7006_1_1437 H B K)

theorem ec27162_7006_1_1767 :
    @Eq.{1} Real ec27162_7006_1_599 ec27162_7006_1_442 :=
  @Eq.trans.{1} Real ec27162_7006_1_599 ec27162_7006_1_688 ec27162_7006_1_442 ec27162_7006_1_196 (@Eq.symm.{1} Real ec27162_7006_1_442 ec27162_7006_1_689 (@Eq.trans.{1} Real ec27162_7006_1_442 (ec27162_7006_1_73 ec27162_7006_1_685) ec27162_7006_1_689 (@congrArg.{1, 1} Int Real ec27162_7006_1_267 ec27162_7006_1_685 ec27162_7006_1_73 ec27162_7006_1_225) (@Int.cast_zero.{0} Real ec27162_7006_1_72)))

theorem ec27162_7006_1_1826 :
    ∀ (H B K : Real), @LE.le.{0} Real Real.instLE (ec27162_7006_1_1436 H B K) (ec27162_7006_1_1437 H B K) :=
  fun (H B K : Real) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.eqGe (ec27162_7006_1_1437 H B K) (ec27162_7006_1_1436 H B K) (ec27162_7006_1_1344 H B K)

@[reducible] noncomputable def ec27162_7006_1_2861 :
    Real → Real → Real :=
  fun (B K : Real) ↦ ec27162_7006_1_1129 B K

@[reducible] noncomputable def ec27162_7006_1_2862 :
    Real → Real → Real :=
  fun (B K : Real) ↦ ec27162_7006_1_313 B K

theorem ec27162_7006_1_2864 :
    ∀ (B K : Real), Not (@LE.le.{0} Real Real.instLE (ec27162_7006_1_1129 B K) (ec27162_7006_1_313 B K)) → @LT.lt.{0} Real Real.instLT (ec27162_7006_1_2862 B K) (ec27162_7006_1_2861 B K) :=
  fun (B K : Real) (h : Not (@LE.le.{0} Real Real.instLE (ec27162_7006_1_1129 B K) (ec27162_7006_1_313 B K))) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Asym.realNLe (ec27162_7006_1_2861 B K) (ec27162_7006_1_2862 B K) h

@[reducible] noncomputable def ec27162_7006_1_2945 :
    Real → Real → Real :=
  fun (H K : Real) ↦ ec27162_7006_1_512 H K

@[reducible] noncomputable def ec27162_7006_1_2946 :
    Real → Real → Real :=
  fun (A H : Real) ↦ ec27162_7006_1_315 A H

theorem ec27162_7006_1_2949 :
    ∀ (B K : Real), @LE.le.{0} Real Real.instLE (@OfNat.ofNat.{0} Real (nat_lit 0) (@Zero.toOfNat0.{0} Real Real.instZero)) (@Nat.cast.{0} Real Real.instNatCast (ec27162_7006_1_1092 B K)) :=
  fun (B K : Real) ↦ ec27162_7006_1_1113 B K

@[reducible] noncomputable def ec27162_7006_1_2955 :
    Real → Real → Real :=
  fun (A H : Real) ↦ ec27162_7006_1_432 A H

@[reducible] noncomputable def ec27162_7006_1_2957 :
    Real → Real → Real :=
  fun (H K : Real) ↦ ec27162_7006_1_515 H K

theorem ec27162_7006_1_2966 :
    ∀ (H K : Real), @LT.lt.{0} Real (@Preorder.toLT.{0} Real Real.instPreorder) ec27162_7006_1_165 (ec27162_7006_1_723 H K) :=
  fun (H K : Real) ↦ ec27162_7006_1_1377 H K

@[reducible] noncomputable def ec27162_7006_1_2967 :
    Real → Real → Real :=
  fun (H K : Real) ↦ ec27162_7006_1_723 H K

@[reducible] noncomputable def ec27162_7006_1_2968 :
    Real → Real → Real :=
  fun (H K : Real) ↦ ec27162_7006_1_978 H K

@[reducible] noncomputable def ec27162_7006_1_3082 :
    Real → Real → Real :=
  fun (H K : Real) ↦ ec27162_7006_1_2945 H K

theorem ec27162_7006_1_3083 :
    ∀ (H K : Real), @LT.lt.{0} Real (@Preorder.toLT.{0} Real Real.instPreorder) ec27162_7006_1_165 (ec27162_7006_1_723 H K) :=
  fun (H K : Real) ↦ ec27162_7006_1_2966 H K

@[reducible] noncomputable def ec27162_7006_1_3085 :
    Real → Real → Real :=
  fun (H K : Real) ↦ ec27162_7006_1_2967 H K

@[reducible] noncomputable def ec27162_7006_1_3092 :
    Real → Real → Real :=
  fun (H K : Real) ↦ ec27162_7006_1_2968 H K

theorem ec27162_7006_1_3094 :
    ∀ (B K : Real), @LE.le.{0} Real Real.instLE (@OfNat.ofNat.{0} Real (nat_lit 0) (@Zero.toOfNat0.{0} Real Real.instZero)) (@Nat.cast.{0} Real Real.instNatCast (ec27162_7006_1_1092 B K)) :=
  fun (B K : Real) ↦ ec27162_7006_1_2949 B K

@[reducible] noncomputable def ec27162_7006_1_3096 :
    Real → Real → Real :=
  fun (H K : Real) ↦ ec27162_7006_1_2957 H K

@[reducible] noncomputable def ec27162_7006_1_3098 :
    Real → Real → Real :=
  fun (A H : Real) ↦ ec27162_7006_1_2955 A H

@[reducible] noncomputable def ec27162_7006_1_3099 :
    Real → Real → Real :=
  fun (A H : Real) ↦ ec27162_7006_1_2946 A H

@[reducible] noncomputable def ec27162_7006_1_3144 :
    Real → Real → Real :=
  fun (A H : Real) ↦ ec27162_7006_1_3099 A H

@[reducible] noncomputable def ec27162_7006_1_3167 :
    Real → Real → Real :=
  fun (H K : Real) ↦ ec27162_7006_1_3082 H K

@[reducible] noncomputable def ec27162_7006_1_3168 :
    Real → Real → Real :=
  fun (H K : Real) ↦ ec27162_7006_1_3092 H K

theorem ec27162_7006_1_3169 :
    ∀ (B K : Real), @LE.le.{0} Real Real.instLE (@OfNat.ofNat.{0} Real (nat_lit 0) (@Zero.toOfNat0.{0} Real Real.instZero)) (@Nat.cast.{0} Real Real.instNatCast (ec27162_7006_1_1092 B K)) :=
  fun (B K : Real) ↦ ec27162_7006_1_3094 B K

@[reducible] noncomputable def ec27162_7006_1_3173 :
    Real → Real → Real :=
  fun (H K : Real) ↦ ec27162_7006_1_3096 H K

@[reducible] noncomputable def ec27162_7006_1_3175 :
    Real → Real → Real :=
  fun (H K : Real) ↦ ec27162_7006_1_3085 H K

theorem ec27162_7006_1_3177 :
    ∀ (H K : Real), @LT.lt.{0} Real (@Preorder.toLT.{0} Real Real.instPreorder) ec27162_7006_1_165 (ec27162_7006_1_723 H K) :=
  fun (H K : Real) ↦ ec27162_7006_1_3083 H K

theorem ec27162_8072_1_397 :
    ∀ {a : Real} {n : Nat}, @Mathlib.Meta.NormNum.IsInt.{0} Real ec27162_8072_1_248 a (Int.ofNat n) → @Mathlib.Meta.NormNum.IsNat.{0} Real (@AddGroupWithOne.toAddMonoidWithOne.{0} Real (@Ring.toAddGroupWithOne.{0} Real ec27162_8072_1_248)) a n :=
  @Mathlib.Meta.NormNum.IsInt.to_isNat.{0} Real ec27162_8072_1_248

theorem ec27162_8072_1_415 :
    ∀ {a : Real} {n : Nat}, @Mathlib.Meta.NormNum.IsNat.{0} Real (@AddGroupWithOne.toAddMonoidWithOne.{0} Real (@Ring.toAddGroupWithOne.{0} Real ec27162_8072_1_248)) a n → @Mathlib.Meta.NormNum.IsInt.{0} Real ec27162_8072_1_248 a (Int.ofNat n) :=
  @Mathlib.Meta.NormNum.IsNat.to_isInt.{0} Real ec27162_8072_1_248

theorem ec27162_8072_1_422 :
    ∀ (n : Int), @Mathlib.Meta.NormNum.IsInt.{0} Real ec27162_8072_1_248 (@Int.rawCast.{0} Real ec27162_8072_1_248 n) n :=
  @Mathlib.Meta.NormNum.IsInt.of_raw.{0} Real ec27162_8072_1_248

theorem ec27162_8072_1_550 :
    ∀ {b : Real}, Not (@LT.lt.{0} Real (@Preorder.toLT.{0} Real (@PartialOrder.toPreorder.{0} Real (@LinearOrder.toPartialOrder.{0} Real Real.linearOrder))) b ec27162_8072_1_276) → @LE.le.{0} Real (@Preorder.toLE.{0} Real (@PartialOrder.toPreorder.{0} Real (@LinearOrder.toPartialOrder.{0} Real Real.linearOrder))) ec27162_8072_1_276 b :=
  @le_of_not_gt.{0} Real Real.linearOrder ec27162_8072_1_276

theorem ec27162_8072_1_558 :
    @Mathlib.Meta.NormNum.IsInt.{0} Real ec27162_8072_1_248 (@Int.rawCast.{0} Real ec27162_8072_1_248 (Int.negOfNat (nat_lit 1))) (Int.negOfNat (nat_lit 1)) :=
  ec27162_8072_1_422 (Int.negOfNat (nat_lit 1))

@[reducible] noncomputable def ec27162_8072_1_573 :
    Real :=
  ec27162_8072_1_420 (Int.negOfNat (nat_lit 10000000000))

theorem ec27162_8072_1_581 :
    @Mathlib.Meta.NormNum.IsInt.{0} Real ec27162_8072_1_248 (@Int.rawCast.{0} Real ec27162_8072_1_248 (Int.negOfNat (nat_lit 10))) (Int.negOfNat (nat_lit 10)) :=
  ec27162_8072_1_422 (Int.negOfNat (nat_lit 10))

theorem ec27162_8072_1_614 :
    ∀ (n : Nat), @Mathlib.Meta.NormNum.IsNat.{0} Real ec27162_8072_1_523 (@Nat.rawCast.{0} Real ec27162_8072_1_523 n) n :=
  @Mathlib.Meta.NormNum.IsNat.of_raw.{0} Real ec27162_8072_1_523

theorem ec27162_8072_1_760 :
    @Mathlib.Meta.NormNum.IsNat.{0} Real ec27162_8072_1_523 (@Nat.rawCast.{0} Real ec27162_8072_1_523 (nat_lit 10)) (nat_lit 10) :=
  ec27162_8072_1_614 (nat_lit 10)

@[reducible] noncomputable def ec27162_8072_1_761 :
    Real :=
  ec27162_8072_1_635 (nat_lit 9999999990)

theorem ec27162_8072_1_775 :
    @Mathlib.Meta.NormNum.IsNat.{0} Real ec27162_8072_1_523 (@Nat.rawCast.{0} Real ec27162_8072_1_523 (nat_lit 1)) (nat_lit 1) :=
  ec27162_8072_1_614 (nat_lit 1)

theorem ec27162_8072_1_781 :
    @Mathlib.Meta.NormNum.IsNat.{0} Real ec27162_8072_1_523 (@Nat.rawCast.{0} Real ec27162_8072_1_523 (nat_lit 10000000000)) (nat_lit 10000000000) :=
  ec27162_8072_1_614 (nat_lit 10000000000)

@[reducible] noncomputable def ec27162_8072_1_783 :
    Real :=
  @Int.cast.{0} Real (@AddGroupWithOne.toIntCast.{0} Real ec27162_8072_1_71) ec27162_8072_1_196

@[reducible] noncomputable def ec27162_8072_1_792 :
    Real :=
  ec27162_8072_1_635 (nat_lit 10000000000)

theorem ec27162_8072_1_913 :
    ∀ {a₂ b₁ b₂ c : Real}, @Mathlib.Meta.NormNum.IsNat.{0} Real (@AddCommMonoidWithOne.toAddMonoidWithOne.{0} Real (@NonAssocSemiring.toAddCommMonoidWithOne.{0} Real (@Semiring.toNonAssocSemiring.{0} Real (@CommSemiring.toSemiring.{0} Real Real.instCommSemiring)))) (@HAdd.hAdd.{0, 0, 0} Real Real Real (@instHAdd.{0} Real (@Distrib.toAdd.{0} Real (@instDistribOfSemiring.{0} Real (@CommSemiring.toSemiring.{0} Real Real.instCommSemiring)))) ec27162_8072_1_573 b₁) (nat_lit 0) → @Eq.{1} Real (@HAdd.hAdd.{0, 0, 0} Real Real Real (@instHAdd.{0} Real (@Distrib.toAdd.{0} Real (@instDistribOfSemiring.{0} Real (@CommSemiring.toSemiring.{0} Real Real.instCommSemiring)))) a₂ b₂) c → @Eq.{1} Real (@HAdd.hAdd.{0, 0, 0} Real Real Real (@instHAdd.{0} Real (@Distrib.toAdd.{0} Real (@instDistribOfSemiring.{0} Real (@CommSemiring.toSemiring.{0} Real Real.instCommSemiring)))) (@HAdd.hAdd.{0, 0, 0} Real Real Real (@instHAdd.{0} Real (@Distrib.toAdd.{0} Real (@instDistribOfSemiring.{0} Real (@CommSemiring.toSemiring.{0} Real Real.instCommSemiring)))) ec27162_8072_1_573 a₂) (@HAdd.hAdd.{0, 0, 0} Real Real Real (@instHAdd.{0} Real (@Distrib.toAdd.{0} Real (@instDistribOfSemiring.{0} Real (@CommSemiring.toSemiring.{0} Real Real.instCommSemiring)))) b₁ b₂)) c :=
  @ec27162_8072_1_38 ec27162_8072_1_573

@[reducible] noncomputable def ec27162_8072_1_937 :
    Real → Real → Real :=
  fun (H K : Real) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale (nat_lit 10) (ec27162_8072_1_769 H K)

theorem ec27162_8072_1_948 :
    @Eq.{1} Real (@HMul.hMul.{0, 0, 0} Real Real Real (@instHMul.{0} Real (@Distrib.toMul.{0} Real (@instDistribOfSemiring.{0} Real (@CommSemiring.toSemiring.{0} Real Real.instCommSemiring)))) ec27162_8072_1_780 (@OfNat.ofNat.{0} Real (nat_lit 0) (@Zero.toOfNat0.{0} Real (@MulZeroClass.toZero.{0} Real (@instMulZeroClassOfSemiring.{0} Real (@CommSemiring.toSemiring.{0} Real Real.instCommSemiring)))))) (@OfNat.ofNat.{0} Real (nat_lit 0) (@Zero.toOfNat0.{0} Real (@MulZeroClass.toZero.{0} Real (@instMulZeroClassOfSemiring.{0} Real (@CommSemiring.toSemiring.{0} Real Real.instCommSemiring))))) :=
  ec27162_8072_1_39 ec27162_8072_1_780

theorem ec27162_8072_1_966 :
    ∀ {b c : Real} (a₁ : Real), @Eq.{1} Real (@HAdd.hAdd.{0, 0, 0} Real Real Real (@instHAdd.{0} Real (@Distrib.toAdd.{0} Real (@instDistribOfSemiring.{0} Real (@CommSemiring.toSemiring.{0} Real Real.instCommSemiring)))) ec27162_8072_1_790 b) c → @Eq.{1} Real (@HAdd.hAdd.{0, 0, 0} Real Real Real (@instHAdd.{0} Real (@Distrib.toAdd.{0} Real (@instDistribOfSemiring.{0} Real (@CommSemiring.toSemiring.{0} Real Real.instCommSemiring)))) (@HAdd.hAdd.{0, 0, 0} Real Real Real (@instHAdd.{0} Real (@Distrib.toAdd.{0} Real (@instDistribOfSemiring.{0} Real (@CommSemiring.toSemiring.{0} Real Real.instCommSemiring)))) a₁ ec27162_8072_1_790) b) (@HAdd.hAdd.{0, 0, 0} Real Real Real (@instHAdd.{0} Real (@Distrib.toAdd.{0} Real (@instDistribOfSemiring.{0} Real (@CommSemiring.toSemiring.{0} Real Real.instCommSemiring)))) a₁ c) :=
  @Mathlib.Tactic.Ring.Common.add_pf_add_lt.{0} Real Real.instCommSemiring ec27162_8072_1_790

@[reducible] noncomputable def ec27162_8072_1_1024 :
    Real → Nat → Real :=
  ec27162_8072_1_128 (ec27162_8072_1_89 (@NPow.toPow.{0} Real (@Monoid.toNPow.{0} Real (@Semiring.toMonoid.{0} Real ec27162_8072_1_8))))

@[reducible] noncomputable def ec27162_8072_1_1101 :
    Real → Real → Real :=
  ec27162_8072_1_150 (@instHMul.{0} Real (@Distrib.toMul.{0} Real (@instDistribOfSemiring.{0} Real (@Ring.toSemiring.{0} Real ec27162_8072_1_248))))

@[reducible] noncomputable def ec27162_8072_1_1160 :
    Real → Real :=
  @Neg.neg.{0} Real (@NegZeroClass.toNeg.{0} Real (@SubNegZeroMonoid.toNegZeroClass.{0} Real (@SubtractionMonoid.toSubNegZeroMonoid.{0} Real (@SubtractionCommMonoid.toSubtractionMonoid.{0} Real (@AddCommGroup.toDivisionAddCommMonoid.{0} Real (@Ring.toAddCommGroup.{0} Real ec27162_8072_1_248))))))

theorem ec27162_8072_1_1184 :
    @Eq.{1} (Real → Real → Real) ec27162_8072_1_1101 ec27162_8072_1_1101 :=
  ec27162_8072_1_129 ec27162_8072_1_1101

theorem ec27162_8072_1_1222 :
    @Eq.{1} (Real → Real) ec27162_8072_1_1160 ec27162_8072_1_1160 :=
  @Eq.refl.{1} (Real → Real) ec27162_8072_1_1160

theorem ec27162_8072_1_1275 :
    ∀ {a b : Real} {a' b' c : Int}, @Eq.{1} (Real → Real → Real) ec27162_8072_1_1101 (@HMul.hMul.{0, 0, 0} Real Real Real (@instHMul.{0} Real (@Distrib.toMul.{0} Real (@instDistribOfSemiring.{0} Real (@Ring.toSemiring.{0} Real ec27162_8072_1_248))))) → @Mathlib.Meta.NormNum.IsInt.{0} Real ec27162_8072_1_248 a a' → @Mathlib.Meta.NormNum.IsInt.{0} Real ec27162_8072_1_248 b b' → @Eq.{1} Int (Int.mul a' b') c → @Mathlib.Meta.NormNum.IsInt.{0} Real ec27162_8072_1_248 (@HMul.hMul.{0, 0, 0} Real Real Real (@instHMul.{0} Real (@Distrib.toMul.{0} Real (@instDistribOfSemiring.{0} Real (@Ring.toSemiring.{0} Real ec27162_8072_1_248)))) a b) c :=
  @Mathlib.Meta.NormNum.isInt_mul.{0} Real ec27162_8072_1_248 ec27162_8072_1_1101

theorem ec27162_8072_1_1304 :
    ∀ {a : Real} {a' b : Int}, @Eq.{1} (Real → Real) ec27162_8072_1_1160 (@Neg.neg.{0} Real (@NegZeroClass.toNeg.{0} Real (@SubNegZeroMonoid.toNegZeroClass.{0} Real (@SubtractionMonoid.toSubNegZeroMonoid.{0} Real (@SubtractionCommMonoid.toSubtractionMonoid.{0} Real (@AddCommGroup.toDivisionAddCommMonoid.{0} Real (@Ring.toAddCommGroup.{0} Real ec27162_8072_1_248))))))) → @Mathlib.Meta.NormNum.IsInt.{0} Real ec27162_8072_1_248 a a' → @Eq.{1} Int (Int.neg a') b → @Mathlib.Meta.NormNum.IsInt.{0} Real ec27162_8072_1_248 (@Neg.neg.{0} Real (@NegZeroClass.toNeg.{0} Real (@SubNegZeroMonoid.toNegZeroClass.{0} Real (@SubtractionMonoid.toSubNegZeroMonoid.{0} Real (@SubtractionCommMonoid.toSubtractionMonoid.{0} Real (@AddCommGroup.toDivisionAddCommMonoid.{0} Real (@Ring.toAddCommGroup.{0} Real ec27162_8072_1_248)))))) a) b :=
  @Mathlib.Meta.NormNum.isInt_neg.{0} Real ec27162_8072_1_248 ec27162_8072_1_1160

theorem ec27162_8072_1_1429 :
    @Mathlib.Meta.NormNum.IsInt.{0} Real ec27162_8072_1_248 ec27162_8072_1_780 (Int.ofNat (nat_lit 10)) :=
  @ec27162_8072_1_415 ec27162_8072_1_780 (nat_lit 10) ec27162_8072_1_760

theorem ec27162_8072_1_2557 :
    @Eq.{1} Real (ec27162_8072_1_1160 ec27162_8072_1_780) (@Int.rawCast.{0} Real ec27162_8072_1_248 (Int.negOfNat (nat_lit 10))) :=
  @Mathlib.Meta.NormNum.IsInt.to_raw_eq.{0} Real (ec27162_8072_1_1160 ec27162_8072_1_780) (Int.negOfNat (nat_lit 10)) ec27162_8072_1_248 (@ec27162_8072_1_1304 ec27162_8072_1_780 (Int.ofNat (nat_lit 10)) (Int.negOfNat (nat_lit 10)) ec27162_8072_1_1222 ec27162_8072_1_1429 ec27162_8072_1_156)

@[reducible] noncomputable def ec27162_8072_1_3526 :
    Real → Real → Real :=
  fun (H K : Real) ↦ ec27162_8072_1_937 H K

@[reducible] noncomputable def ec27162_8072_1_3543 :
    Real → Real → Real :=
  fun (H B : Real) ↦ ec27162_8072_1_551 H B

@[reducible] noncomputable def ec27162_8072_1_3624 :
    Real → Real → Real :=
  fun (H B : Real) ↦ ec27162_8072_1_569 H B

@[reducible] noncomputable def ec27162_8072_1_3765 :
    Real → Real → Real :=
  fun (H K : Real) ↦ ec27162_8072_1_3604 H K

@[reducible] noncomputable def ec27162_8072_1_3779 :
    Real → Real → Real :=
  fun (H K : Real) ↦ ec27162_8072_1_3526 H K

@[reducible] noncomputable def ec27162_8072_1_3814 :
    Real → Real → Real :=
  fun (H B : Real) ↦ ec27162_8072_1_3624 H B

@[reducible] noncomputable def ec27162_8072_1_3856 :
    Real → Real → Real :=
  fun (H B : Real) ↦ ec27162_8072_1_3543 H B

@[reducible] noncomputable def ec27162_8072_1_4043 :
    Real → Real → Real :=
  fun (H K : Real) ↦ ec27162_8072_1_3779 H K

@[reducible] noncomputable def ec27162_8072_1_4045 :
    Real → Real → Real :=
  fun (H B : Real) ↦ ec27162_8072_1_3814 H B

@[reducible] noncomputable def ec27162_8072_1_4052 :
    Real → Real → Real :=
  fun (H K : Real) ↦ ec27162_8072_1_3765 H K

@[reducible] noncomputable def ec27162_8072_1_4068 :
    Real → Real → Real :=
  fun (H B : Real) ↦ ec27162_8072_1_3856 H B

@[reducible] noncomputable def ec27162_8072_1_4401 :
    Real → Real → Real :=
  fun (H K : Real) ↦ ec27162_8072_1_4052 H K

@[reducible] noncomputable def ec27162_8072_1_4418 :
    Real → Real → Real :=
  fun (H B : Real) ↦ ec27162_8072_1_4068 H B

@[reducible] noncomputable def ec27162_8072_1_4456 :
    Real → Real → Real :=
  fun (H K : Real) ↦ ec27162_8072_1_4043 H K

@[reducible] noncomputable def ec27162_8072_1_4472 :
    Real → Real → Real :=
  fun (H B : Real) ↦ ec27162_8072_1_4045 H B

@[reducible] noncomputable def ec27162_8072_1_4695 :
    Real → Real → Real :=
  fun (H K : Real) ↦ ec27162_8072_1_4401 H K

@[reducible] noncomputable def ec27162_8072_1_4742 :
    Real → Real → Real :=
  fun (H K : Real) ↦ ec27162_8072_1_4456 H K

@[reducible] noncomputable def ec27162_8072_1_4780 :
    Real → Real → Real :=
  fun (H B : Real) ↦ ec27162_8072_1_4472 H B

@[reducible] noncomputable def ec27162_8072_1_4785 :
    Real → Real → Real :=
  fun (H B : Real) ↦ ec27162_8072_1_4418 H B

@[reducible] noncomputable def ec27162_8072_1_5004 :
    Real → Real → Real :=
  fun (H K : Real) ↦ ec27162_8072_1_4695 H K

@[reducible] noncomputable def ec27162_8072_1_5135 :
    Real → Real → Real :=
  fun (H K : Real) ↦ ec27162_8072_1_4742 H K

@[reducible] noncomputable def ec27162_8072_1_5152 :
    Real → Real → Real :=
  fun (H B : Real) ↦ ec27162_8072_1_4785 H B

@[reducible] noncomputable def ec27162_8072_1_5155 :
    Real → Real → Real :=
  fun (H B : Real) ↦ ec27162_8072_1_4780 H B

@[reducible] noncomputable def ec27162_8072_1_5310 :
    Real → Real → Real :=
  fun (H B : Real) ↦ ec27162_8072_1_5155 H B

@[reducible] noncomputable def ec27162_8072_1_5338 :
    Real → Real → Real :=
  fun (H K : Real) ↦ ec27162_8072_1_5004 H K

@[reducible] noncomputable def ec27162_8072_1_5370 :
    Real → Real → Real :=
  fun (H K : Real) ↦ ec27162_8072_1_5135 H K

@[reducible] noncomputable def ec27162_8072_1_5391 :
    Real → Real → Real :=
  fun (H B : Real) ↦ ec27162_8072_1_5152 H B

@[reducible] noncomputable def ec27162_8072_1_5670 :
    Real → Real → Real :=
  fun (H K : Real) ↦ ec27162_8072_1_5338 H K

@[reducible] noncomputable def ec27162_8072_1_5704 :
    Real → Real → Real :=
  fun (H K : Real) ↦ ec27162_8072_1_5370 H K

@[reducible] noncomputable def ec27162_8072_1_5765 :
    Real → Real → Real :=
  fun (H B : Real) ↦ ec27162_8072_1_5310 H B

@[reducible] noncomputable def ec27162_8072_1_5774 :
    Real → Real → Real :=
  fun (H B : Real) ↦ ec27162_8072_1_5391 H B

@[reducible] noncomputable def ec27162_8072_1_6032 :
    Real → Real → Real :=
  fun (H B : Real) ↦ ec27162_8072_1_5765 H B

@[reducible] noncomputable def ec27162_8072_1_6033 :
    Real → Real → Real :=
  fun (H K : Real) ↦ ec27162_8072_1_5670 H K

@[reducible] noncomputable def ec27162_8072_1_6114 :
    Real → Real → Real :=
  fun (H B : Real) ↦ ec27162_8072_1_5774 H B

@[reducible] noncomputable def ec27162_8072_1_6123 :
    Real → Real → Real :=
  fun (H K : Real) ↦ ec27162_8072_1_5704 H K

@[reducible] noncomputable def ec27162_8072_1_6275 :
    Real → Real → Real :=
  fun (H K : Real) ↦ ec27162_8072_1_6033 H K

@[reducible] noncomputable def ec27162_8072_1_6285 :
    Real → Real → Real :=
  fun (H B : Real) ↦ ec27162_8072_1_6032 H B

@[reducible] noncomputable def ec27162_8072_1_6303 :
    Real → Real → Real :=
  fun (H K : Real) ↦ ec27162_8072_1_6123 H K

@[reducible] noncomputable def ec27162_8072_1_6326 :
    Real → Real → Real :=
  fun (H B : Real) ↦ ec27162_8072_1_6114 H B

@[reducible] noncomputable def ec27162_8072_1_6407 :
    Real → Real → Real :=
  fun (H B : Real) ↦ ec27162_8072_1_6326 H B

@[reducible] noncomputable def ec27162_8072_1_6409 :
    Real → Real → Real :=
  fun (H K : Real) ↦ ec27162_8072_1_6275 H K

@[reducible] noncomputable def ec27162_8072_1_6432 :
    Real → Real → Real :=
  fun (H K : Real) ↦ ec27162_8072_1_6303 H K

@[reducible] noncomputable def ec27162_8072_1_6524 :
    Real → Real → Real :=
  fun (H B : Real) ↦ ec27162_8072_1_6285 H B

@[reducible] noncomputable def ec27162_8072_1_6591 :
    Real → Real → Real :=
  fun (H K : Real) ↦ ec27162_8072_1_6432 H K

@[reducible] noncomputable def ec27162_8072_1_6622 :
    Real → Real → Real :=
  fun (H B : Real) ↦ ec27162_8072_1_6524 H B

@[reducible] noncomputable def ec27162_8072_1_6630 :
    Real → Real → Real :=
  fun (H B : Real) ↦ ec27162_8072_1_6407 H B

@[reducible] noncomputable def ec27162_8072_1_6688 :
    Real → Real → Real :=
  fun (H K : Real) ↦ ec27162_8072_1_6409 H K

@[reducible] noncomputable def ec27162_8072_1_6778 :
    Real → Real → Real :=
  fun (H K : Real) ↦ ec27162_8072_1_6591 H K

@[reducible] noncomputable def ec27162_8072_1_6783 :
    Real → Real → Real :=
  fun (H B : Real) ↦ ec27162_8072_1_6622 H B

@[reducible] noncomputable def ec27162_8072_1_6792 :
    Real → Real → Real :=
  fun (H B : Real) ↦ ec27162_8072_1_6630 H B

@[reducible] noncomputable def ec27162_8072_1_6901 :
    Real → Real → Real :=
  fun (H K : Real) ↦ ec27162_8072_1_6688 H K

@[reducible] noncomputable def ec27162_8072_1_7018 :
    Real → Real → Real :=
  fun (H B : Real) ↦ ec27162_8072_1_6783 H B

@[reducible] noncomputable def ec27162_8072_1_7035 :
    Real → Real → Real :=
  fun (H K : Real) ↦ ec27162_8072_1_6778 H K

@[reducible] noncomputable def ec27162_8072_1_7057 :
    Real → Real → Real :=
  fun (H B : Real) ↦ ec27162_8072_1_6792 H B

@[reducible] noncomputable def ec27162_8072_1_7092 :
    Real → Real → Real :=
  fun (H K : Real) ↦ ec27162_8072_1_6901 H K

@[reducible] noncomputable def ec27162_8072_1_7221 :
    Real → Real → Real :=
  fun (H K : Real) ↦ ec27162_8072_1_7092 H K

@[reducible] noncomputable def ec27162_8072_1_7230 :
    Real → Real → Real :=
  fun (H K : Real) ↦ ec27162_8072_1_7035 H K

@[reducible] noncomputable def ec27162_8072_1_7248 :
    Real → Real → Real :=
  fun (H B : Real) ↦ ec27162_8072_1_7018 H B

@[reducible] noncomputable def ec27162_8072_1_7264 :
    Real → Real → Real :=
  fun (H B : Real) ↦ ec27162_8072_1_7057 H B

@[reducible] noncomputable def ec27162_8072_1_7397 :
    Real → Real → Real :=
  fun (H K : Real) ↦ ec27162_8072_1_7230 H K

@[reducible] noncomputable def ec27162_8072_1_7423 :
    Real → Real → Real :=
  fun (H B : Real) ↦ ec27162_8072_1_7248 H B

@[reducible] noncomputable def ec27162_8072_1_7425 :
    Real → Real → Real :=
  fun (H B : Real) ↦ ec27162_8072_1_7264 H B

@[reducible] noncomputable def ec27162_8072_1_7463 :
    Real → Real → Real :=
  fun (H K : Real) ↦ ec27162_8072_1_7221 H K

@[reducible] noncomputable def ec27162_8072_1_7550 :
    Real → Real → Real :=
  fun (H K : Real) ↦ ec27162_8072_1_7397 H K

@[reducible] noncomputable def ec27162_8072_1_7598 :
    Real → Real → Real :=
  fun (H B : Real) ↦ ec27162_8072_1_7425 H B

@[reducible] noncomputable def ec27162_8072_1_7600 :
    Real → Real → Real :=
  fun (H K : Real) ↦ ec27162_8072_1_7463 H K

@[reducible] noncomputable def ec27162_8072_1_7712 :
    Real → Real → Real :=
  fun (H B : Real) ↦ ec27162_8072_1_7423 H B

@[reducible] noncomputable def ec27162_8072_1_7719 :
    Real → Real → Real :=
  fun (H B : Real) ↦ ec27162_8072_1_7712 H B

@[reducible] noncomputable def ec27162_8072_1_7732 :
    Real → Real → Real :=
  fun (H B : Real) ↦ ec27162_8072_1_7719 H B

@[reducible] noncomputable def ec27162_8072_1_7738 :
    Real → Real → Real :=
  fun (H B : Real) ↦ ec27162_8072_1_7732 H B

@[reducible] noncomputable def ec27162_8072_1_7741 :
    Real → Real → Real :=
  fun (H B : Real) ↦ ec27162_8072_1_7732 H B

/-! ## Lift -/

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

@[reducible] noncomputable def ec30303_784_1_98 :
    Real :=
  ec30303_784_1_11 (ec30303_784_1_13 (@Nat.instAtLeastTwoHAddOfNat ec30303_784_1_22 (@Nat.instNeZeroSucc (@OfNat.ofNat.{0} Nat (nat_lit 8) (instOfNatNat (nat_lit 8))))))

@[reducible] noncomputable def ec30303_784_1_153 :
    Real :=
  ec30303_784_1_69 ec30303_784_1_98 ec30303_784_1_17

theorem ec30303_784_1_161 :
    ∀ (c : Real), @LT.lt.{0} Real Real.instLT OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.zero ec30303_784_1_153 → @LE.le.{0} Real Real.instLE ec30303_784_1_153 c → @LT.lt.{0} Real Real.instLT OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.zero c :=
  OAI.NumberTheory.Transcendence.Arith.Scl.chainSW OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.zero ec30303_784_1_153

end OAI.NumberTheory.EffectiveVojta.Jacobian
end


