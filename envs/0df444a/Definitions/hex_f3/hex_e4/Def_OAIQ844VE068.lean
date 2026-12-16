-- Prove2me | Definitions.hex_f3.hex_e4.Def_OAIQ844VE068
-- name    : OAIQ844VE068
-- status  : Definition
-- author  : @dbenbenn
-- created : 2026-12-16T17:12:06.000428+00:00
-- url     : https://prove2.me/theorems/f3e4fed7-3b8c-5522-be68-9301bcc8f2c4
-- title:
--   Definitions bundle OAIQ844VE068 of the split of OpenAI, Vojta's conjecture and strong Bombieri-Lang
-- statement:
--   A definitions bundle of the split of OpenAI's proof of `OAI.NumberTheory.EffectiveVojta.Solvers.solve_correct`, `OAI.NumberTheory.EffectiveVojta.Solvers.prescribed_correct` and `OAI.NumberTheory.EffectiveVojta.Solvers.coverage`, carved from OpenAI's openai/math development (OpenAI, *Vojta's conjecture and strong Bombieri-Lang*, OpenAI Math Release, December 11, 2026, result family 383, [github.com/openai/math](https://github.com/openai/math) at commit 0a7d702, Apache License 2.0) and ported to Lean 4.33.1 and Mathlib 0df444a. The declarations and their proofs are OpenAI's.
--
--   **Contents.** It holds 217 declarations of OpenAI's Lean: 175 definitions and 42 theorems. The definitions and types are `OAI.NumberTheory.EffectiveVojta.Jacobian.Gluing.Preparation.ec27162_8072_1_1020`, `OAI.NumberTheory.EffectiveVojta.Jacobian.Gluing.Preparation.ec27162_8072_1_1021`, `OAI.NumberTheory.EffectiveVojta.Jacobian.Gluing.Preparation.ec27162_8072_1_1029`, `OAI.NumberTheory.EffectiveVojta.Jacobian.Gluing.Preparation.ec27162_8072_1_1139`, `OAI.NumberTheory.EffectiveVojta.Jacobian.Gluing.Preparation.ec27162_8072_1_1189`, `OAI.NumberTheory.EffectiveVojta.Jacobian.Gluing.Preparation.ec27162_8072_1_3517`, `OAI.NumberTheory.EffectiveVojta.Jacobian.Gluing.Preparation.ec27162_8072_1_3528`, `OAI.NumberTheory.EffectiveVojta.Jacobian.Gluing.Preparation.ec27162_8072_1_3554`, `OAI.NumberTheory.EffectiveVojta.Jacobian.Gluing.Preparation.ec27162_8072_1_3590`, `OAI.NumberTheory.EffectiveVojta.Jacobian.Gluing.Preparation.ec27162_8072_1_3603`, `OAI.NumberTheory.EffectiveVojta.Jacobian.Gluing.Preparation.ec27162_8072_1_3611`, `OAI.NumberTheory.EffectiveVojta.Jacobian.Gluing.Preparation.ec27162_8072_1_3618`, `OAI.NumberTheory.EffectiveVojta.Jacobian.Gluing.Preparation.ec27162_8072_1_3623`, `OAI.NumberTheory.EffectiveVojta.Jacobian.Gluing.Preparation.ec27162_8072_1_3728`, `OAI.NumberTheory.EffectiveVojta.Jacobian.Gluing.Preparation.ec27162_8072_1_3739`, `OAI.NumberTheory.EffectiveVojta.Jacobian.Gluing.Preparation.ec27162_8072_1_3747`, `OAI.NumberTheory.EffectiveVojta.Jacobian.Gluing.Preparation.ec27162_8072_1_3766`, `OAI.NumberTheory.EffectiveVojta.Jacobian.Gluing.Preparation.ec27162_8072_1_3791`, `OAI.NumberTheory.EffectiveVojta.Jacobian.Gluing.Preparation.ec27162_8072_1_3800`, `OAI.NumberTheory.EffectiveVojta.Jacobian.Gluing.Preparation.ec27162_8072_1_3834`, `OAI.NumberTheory.EffectiveVojta.Jacobian.Gluing.Preparation.ec27162_8072_1_3844`, `OAI.NumberTheory.EffectiveVojta.Jacobian.Gluing.Preparation.ec27162_8072_1_3864`, `OAI.NumberTheory.EffectiveVojta.Jacobian.Gluing.Preparation.ec27162_8072_1_3880`, `OAI.NumberTheory.EffectiveVojta.Jacobian.Gluing.Preparation.ec27162_8072_1_3975`, `OAI.NumberTheory.EffectiveVojta.Jacobian.Gluing.Preparation.ec27162_8072_1_3977`, `OAI.NumberTheory.EffectiveVojta.Jacobian.Gluing.Preparation.ec27162_8072_1_4006`, `OAI.NumberTheory.EffectiveVojta.Jacobian.Gluing.Preparation.ec27162_8072_1_4054`, `OAI.NumberTheory.EffectiveVojta.Jacobian.Gluing.Preparation.ec27162_8072_1_4059`, `OAI.NumberTheory.EffectiveVojta.Jacobian.Gluing.Preparation.ec27162_8072_1_4065`, `OAI.NumberTheory.EffectiveVojta.Jacobian.Gluing.Preparation.ec27162_8072_1_4115`, `OAI.NumberTheory.EffectiveVojta.Jacobian.Gluing.Preparation.ec27162_8072_1_4117`, `OAI.NumberTheory.EffectiveVojta.Jacobian.Gluing.Preparation.ec27162_8072_1_4122`, `OAI.NumberTheory.EffectiveVojta.Jacobian.Gluing.Preparation.ec27162_8072_1_4124`, `OAI.NumberTheory.EffectiveVojta.Jacobian.Gluing.Preparation.ec27162_8072_1_4395`, `OAI.NumberTheory.EffectiveVojta.Jacobian.Gluing.Preparation.ec27162_8072_1_4403`, `OAI.NumberTheory.EffectiveVojta.Jacobian.Gluing.Preparation.ec27162_8072_1_4416`, `OAI.NumberTheory.EffectiveVojta.Jacobian.Gluing.Preparation.ec27162_8072_1_4426`, `OAI.NumberTheory.EffectiveVojta.Jacobian.Gluing.Preparation.ec27162_8072_1_4478`, `OAI.NumberTheory.EffectiveVojta.Jacobian.Gluing.Preparation.ec27162_8072_1_4481`, `OAI.NumberTheory.EffectiveVojta.Jacobian.Gluing.Preparation.ec27162_8072_1_4487` and 135 more.
--
--   **Sources.** They come from these modules of lean/OAI/NumberTheory, in whole or in part: [`EffectiveVojta_Jacobian_GluingCorrection`](https://github.com/openai/math/blob/0a7d702ba75db81ba09de7600adeefcd637588c1/lean/OAI/NumberTheory/EffectiveVojta/Jacobian/GluingCorrection.lean), [`EffectiveVojta_Jacobian_ShortRows`](https://github.com/openai/math/blob/0a7d702ba75db81ba09de7600adeefcd637588c1/lean/OAI/NumberTheory/EffectiveVojta/Jacobian/ShortRows.lean), [`EffectiveVojta_Obstruction_SimulationPrimes`](https://github.com/openai/math/blob/0a7d702ba75db81ba09de7600adeefcd637588c1/lean/OAI/NumberTheory/EffectiveVojta/Obstruction/SimulationPrimes.lean), [`EffectiveVojta_Obstruction_TransportParameters`](https://github.com/openai/math/blob/0a7d702ba75db81ba09de7600adeefcd637588c1/lean/OAI/NumberTheory/EffectiveVojta/Obstruction/TransportParameters.lean).
--
--   **Imports.** It imports the bundles `OAIQ844VE029`, `OAIQ844VE030`, `OAIQ844VE031`, `OAIQ844VE034`, `OAIQ844VE035`, `OAIQ844VE036` and `OAIQ844VE039` of this split.
--
--   **Imported by** (directly, in this split): the bundles `OAIQ844VE092`, `OAIQ844VE094` and `OAIQ844VE097`.
-- source:
--   OpenAI, Vojta's conjecture and strong Bombieri-Lang, OpenAI Math Release, December 11, 2026, https://github.com/openai/math (result family 383; paper: https://github.com/openai/math/blob/0a7d702ba75db81ba09de7600adeefcd637588c1/preprints/Vojtas-conjecture-and-strong-Bombieri-Lang-December-11-2026/paper.pdf; Apache License 2.0); definitions carved from lean/OAI/NumberTheory at commit 0a7d702

import Lean
import Mathlib.Algebra.BigOperators.Expect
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
import Mathlib.Algebra.Order.BigOperators.Expect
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
import Mathlib.Analysis.MeanInequalities
import Mathlib.Analysis.Normed.Algebra.Spectrum
import Mathlib.Analysis.Normed.Ring.Basic
import Mathlib.Analysis.Normed.Unbundled.RingSeminorm
import Mathlib.Analysis.RCLike.Extend
import Mathlib.Analysis.SpecialFunctions.Log.Base
import Mathlib.Analysis.SpecialFunctions.Log.Basic
import Mathlib.Analysis.SpecialFunctions.Pow.Real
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
import Mathlib.Data.Set.Card
import Mathlib.Data.Sym.Card
import Mathlib.Data.ZMod.Basic
import Mathlib.FieldTheory.Perfect
import Mathlib.Geometry.Manifold.IsManifold.Basic
import Mathlib.GroupTheory.FreeGroup.Basic
import Mathlib.GroupTheory.OrderOfElement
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
import Mathlib.NumberTheory.Chebyshev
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
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import Mathlib.Topology.Algebra.LinearMapCompletion
import Definitions.hex_70.hex_1f.Def_OAIQ844VE029
import Definitions.hex_7e.hex_c1.Def_OAIQ844VE030
import Definitions.hex_17.hex_d9.Def_OAIQ844VE031
import Definitions.hex_72.hex_a2.Def_OAIQ844VE034
import Definitions.hex_24.hex_21.Def_OAIQ844VE035
import Definitions.hex_3d.hex_1f.Def_OAIQ844VE036
import Definitions.hex_1d.hex_8d.Def_OAIQ844VE039

section
-- module Solutions.OAIQ844VE.EffectiveVojta_Jacobian_GluingCorrection
attribute [-instance] _root_.AlgebraicGeometry.AffineSpace.instSmoothOverSchemeInferInstanceOverClass_solutions _root_.AlgebraicGeometry.flat_fromSpecStalk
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

omit g [Fact p.Prime] in
theorem ec73929_4902_1_3 :
    ∀ (B : Real), And (@Eq.{1} Real (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.false (@Inv.inv.{0} Real Real.instInv B)) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.false B))) (And (@LT.lt.{0} Real Real.instLT (@OfNat.ofNat.{0} Real (nat_lit 0) (@Zero.toOfNat0.{0} Real Real.instZero)) B → @LT.lt.{0} Real Real.instLT (@OfNat.ofNat.{0} Real (nat_lit 0) (@Zero.toOfNat0.{0} Real Real.instZero)) (@Inv.inv.{0} Real Real.instInv B)) (And (@LT.lt.{0} Real Real.instLT B (@OfNat.ofNat.{0} Real (nat_lit 0) (@Zero.toOfNat0.{0} Real Real.instZero)) → @LT.lt.{0} Real Real.instLT (@Inv.inv.{0} Real Real.instInv B) (@OfNat.ofNat.{0} Real (nat_lit 0) (@Zero.toOfNat0.{0} Real Real.instZero))) (And (@LE.le.{0} Real Real.instLE (@OfNat.ofNat.{0} Real (nat_lit 0) (@Zero.toOfNat0.{0} Real Real.instZero)) B → @LE.le.{0} Real Real.instLE (@OfNat.ofNat.{0} Real (nat_lit 0) (@Zero.toOfNat0.{0} Real Real.instZero)) (@Inv.inv.{0} Real Real.instInv B)) (@LE.le.{0} Real Real.instLE B (@OfNat.ofNat.{0} Real (nat_lit 0) (@Zero.toOfNat0.{0} Real Real.instZero)) → @LE.le.{0} Real Real.instLE (@Inv.inv.{0} Real Real.instInv B) (@OfNat.ofNat.{0} Real (nat_lit 0) (@Zero.toOfNat0.{0} Real Real.instZero)))))) :=
  fun (B : Real) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Rules.inv_rules Bool.false B

omit g [Fact p.Prime] in
theorem ec73929_4902_1_56 :
    ∀ (B : Real), @Eq.{1} Real (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.false (@Inv.inv.{0} Real Real.instInv B)) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.false B)) :=
  fun (B : Real) ↦ (ec73929_4902_1_3 B).1

/-! ## Single correction -/

/-! ## Correcting -/

end Augmented

end OAI.NumberTheory.EffectiveVojta.Jacobian.Gluing
end
end

section
-- module Solutions.OAIQ844VE.EffectiveVojta_Jacobian_ShortRows
attribute [-instance] _root_.AlgebraicGeometry.AffineSpace.instSmoothOverSchemeInferInstanceOverClass_solutions _root_.AlgebraicGeometry.flat_fromSpecStalk _root_.OAI.NumberTheory.EffectiveVojta.ManySortedModel.instCommSemiringN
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

theorem ec27162_8072_1_777 :
    ∀ (H K : Real), And (@LT.lt.{0} Real Real.instLT (@OfNat.ofNat.{0} Real (nat_lit 0) (@Zero.toOfNat0.{0} Real Real.instZero)) (Real.exp (ec27162_8072_1_622 H K))) (@Eq.{1} Real (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.false (Real.exp (ec27162_8072_1_622 H K))) (ec27162_8072_1_622 H K)) :=
  fun (H K : Real) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Rules.exp_false (ec27162_8072_1_622 H K)

theorem ec27162_8072_1_796 :
    ∀ (H K : Real), @LT.lt.{0} Real Real.instLT (@OfNat.ofNat.{0} Real (nat_lit 0) (@Zero.toOfNat0.{0} Real Real.instZero)) (Real.exp (ec27162_8072_1_622 H K)) :=
  fun (H K : Real) ↦ (ec27162_8072_1_777 H K).1

theorem ec27162_8072_1_801 :
    ∀ (H K : Real), @Eq.{1} Real (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.false (Real.exp (ec27162_8072_1_622 H K))) (ec27162_8072_1_622 H K) :=
  fun (H K : Real) ↦ (ec27162_8072_1_777 H K).2

@[reducible] noncomputable def ec27162_8072_1_848 :
    Real → Real → Real :=
  fun (H B : Real) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale (nat_lit 6400) (ec27162_8072_1_706 H B)

@[reducible] noncomputable def ec27162_8072_1_1020 :
    Real → Real → Real :=
  fun (H K : Real) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale (nat_lit 10) (ec27162_8072_1_943 H K)

@[reducible] noncomputable def ec27162_8072_1_1021 :
    Real → Real → Real :=
  fun (H K : Real) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale (nat_lit 100) (ec27162_8072_1_928 H K)

@[reducible] noncomputable def ec27162_8072_1_1029 :
    Real → Real → Real :=
  fun (H K : Real) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale (nat_lit 50) (ec27162_8072_1_928 H K)

@[reducible] noncomputable def ec27162_8072_1_1139 :
    Real → Real → Real :=
  fun (H K : Real) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.add (ec27162_8072_1_943 H K) ec27162_8072_1_137

@[reducible] noncomputable def ec27162_8072_1_1189 :
    Real → Real → Real :=
  fun (H B : Real) ↦ ec27162_8072_1_398 H (ec27162_8072_1_944 B)

theorem ec27162_8072_1_1568 :
    ∀ (b₁ : Real) (b₂ : Nat), @Eq.{1} Real (@HMul.hMul.{0, 0, 0} Real Real Real (@instHMul.{0} Real (@Distrib.toMul.{0} Real (@instDistribOfSemiring.{0} Real (@CommSemiring.toSemiring.{0} Real Real.instCommSemiring)))) ec27162_8072_1_780 ec27162_8072_1_779) ec27162_8072_1_780 → @Eq.{1} Real (@HMul.hMul.{0, 0, 0} Real Real Real (@instHMul.{0} Real (@Distrib.toMul.{0} Real (@instDistribOfSemiring.{0} Real (@CommSemiring.toSemiring.{0} Real Real.instCommSemiring)))) ec27162_8072_1_780 (@HMul.hMul.{0, 0, 0} Real Real Real (@instHMul.{0} Real (@Distrib.toMul.{0} Real (@instDistribOfSemiring.{0} Real (@CommSemiring.toSemiring.{0} Real Real.instCommSemiring)))) (@HPow.hPow.{0, 0, 0} Real Nat Real (@instHPow.{0, 0} Real Nat (@NPow.toPow.{0} Real (@Monoid.toNPow.{0} Real (@Semiring.toMonoid.{0} Real (@CommSemiring.toSemiring.{0} Real Real.instCommSemiring))))) b₁ b₂) ec27162_8072_1_779)) (@HMul.hMul.{0, 0, 0} Real Real Real (@instHMul.{0} Real (@Distrib.toMul.{0} Real (@instDistribOfSemiring.{0} Real (@CommSemiring.toSemiring.{0} Real Real.instCommSemiring)))) (@HPow.hPow.{0, 0, 0} Real Nat Real (@instHPow.{0, 0} Real Nat (@NPow.toPow.{0} Real (@Monoid.toNPow.{0} Real (@Semiring.toMonoid.{0} Real (@CommSemiring.toSemiring.{0} Real Real.instCommSemiring))))) b₁ b₂) ec27162_8072_1_780) :=
  @ec27162_8072_1_34 ec27162_8072_1_780 ec27162_8072_1_779 ec27162_8072_1_780

theorem ec27162_8072_1_2400 :
    ∀ (H K : Real), @Eq.{1} Real (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.false (ec27162_8072_1_1544 H K)) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.add (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.false (ec27162_8072_1_788 H K)) (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.Scale.K Bool.false (nat_lit 2) (nat_lit 1))) :=
  fun (H K : Real) ↦ (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.Scale.lift Bool.false (ec27162_8072_1_1544 H K) (ec27162_8072_1_788 H K) Bool.false (nat_lit 2) (nat_lit 1) (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.Scale.left ec27162_8072_1_1124 (ec27162_8072_1_788 H K) Bool.false (nat_lit 2) (nat_lit 1) (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.Scale.nat (nat_lit 2))) (@Eq.refl.{1} Bool Bool.true)).1 (ec27162_8072_1_796 H K)

theorem ec27162_8072_1_3496 :
    ∀ (H K : Real), @Eq.{1} Real (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.false (Real.exp (ec27162_8072_1_622 H K))) (ec27162_8072_1_622 H K) :=
  fun (H K : Real) ↦ ec27162_8072_1_801 H K

@[reducible] noncomputable def ec27162_8072_1_3517 :
    Real → Real → Real :=
  fun (H B : Real) ↦ ec27162_8072_1_1189 H B

@[reducible] noncomputable def ec27162_8072_1_3528 :
    Real → Real → Real :=
  fun (H B : Real) ↦ ec27162_8072_1_706 H B

@[reducible] noncomputable def ec27162_8072_1_3554 :
    Real → Real → Real :=
  fun (H K : Real) ↦ ec27162_8072_1_1029 H K

@[reducible] noncomputable def ec27162_8072_1_3590 :
    Real → Real → Real :=
  fun (H K : Real) ↦ ec27162_8072_1_1020 H K

@[reducible] noncomputable def ec27162_8072_1_3603 :
    Real → Real → Real :=
  fun (H B : Real) ↦ ec27162_8072_1_848 H B

theorem ec27162_8072_1_3610 :
    ∀ (H K : Real), @Eq.{1} Real (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.false (ec27162_8072_1_1544 H K)) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.add (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.false (ec27162_8072_1_788 H K)) (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.Scale.K Bool.false (nat_lit 2) (nat_lit 1))) :=
  fun (H K : Real) ↦ ec27162_8072_1_2400 H K

@[reducible] noncomputable def ec27162_8072_1_3611 :
    Real → Real → Real :=
  fun (H K : Real) ↦ ec27162_8072_1_1021 H K

@[reducible] noncomputable def ec27162_8072_1_3618 :
    Real → Real → Real :=
  fun (H K : Real) ↦ ec27162_8072_1_928 H K

@[reducible] noncomputable def ec27162_8072_1_3623 :
    Real → Real → Real :=
  fun (H K : Real) ↦ ec27162_8072_1_1139 H K

@[reducible] noncomputable def ec27162_8072_1_3728 :
    Real → Real → Real :=
  fun (H K : Real) ↦ ec27162_8072_1_3623 H K

@[reducible] noncomputable def ec27162_8072_1_3739 :
    Real → Real → Real :=
  fun (H B : Real) ↦ ec27162_8072_1_3528 H B

@[reducible] noncomputable def ec27162_8072_1_3747 :
    Real → Real → Real :=
  fun (H K : Real) ↦ ec27162_8072_1_3618 H K

theorem ec27162_8072_1_3748 :
    ∀ (H K : Real), @Eq.{1} Real (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.false (Real.exp (ec27162_8072_1_622 H K))) (ec27162_8072_1_622 H K) :=
  fun (H K : Real) ↦ ec27162_8072_1_3496 H K

@[reducible] noncomputable def ec27162_8072_1_3766 :
    Real → Real → Real :=
  fun (H K : Real) ↦ ec27162_8072_1_3590 H K

theorem ec27162_8072_1_3778 :
    ∀ (H K : Real), @Eq.{1} Real (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.false (ec27162_8072_1_1544 H K)) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.add (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.false (ec27162_8072_1_788 H K)) (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.Scale.K Bool.false (nat_lit 2) (nat_lit 1))) :=
  fun (H K : Real) ↦ ec27162_8072_1_3610 H K

@[reducible] noncomputable def ec27162_8072_1_3791 :
    Real → Real → Real :=
  fun (H K : Real) ↦ ec27162_8072_1_3497 H K

@[reducible] noncomputable def ec27162_8072_1_3800 :
    Real → Real → Real :=
  fun (H B : Real) ↦ ec27162_8072_1_3603 H B

@[reducible] noncomputable def ec27162_8072_1_3834 :
    Real → Real → Real :=
  fun (H B : Real) ↦ ec27162_8072_1_3517 H B

@[reducible] noncomputable def ec27162_8072_1_3844 :
    Real → Real → Real :=
  fun (H K : Real) ↦ ec27162_8072_1_3554 H K

@[reducible] noncomputable def ec27162_8072_1_3864 :
    Real → Real → Real :=
  fun (H K : Real) ↦ ec27162_8072_1_3611 H K

@[reducible] noncomputable def ec27162_8072_1_3880 :
    Real → Real → Real :=
  fun (H B : Real) ↦ ec27162_8072_1_3468 H B

@[reducible] noncomputable def ec27162_8072_1_3975 :
    Real → Real → Real :=
  fun (H B : Real) ↦ ec27162_8072_1_3739 H B

@[reducible] noncomputable def ec27162_8072_1_3977 :
    Real → Real → Real :=
  fun (H K : Real) ↦ ec27162_8072_1_3747 H K

@[reducible] noncomputable def ec27162_8072_1_4006 :
    Real → Real → Real :=
  fun (H B : Real) ↦ ec27162_8072_1_3834 H B

theorem ec27162_8072_1_4010 :
    ∀ (H K : Real), @Eq.{1} Real (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.false (ec27162_8072_1_1544 H K)) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.add (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.false (ec27162_8072_1_788 H K)) (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.Scale.K Bool.false (nat_lit 2) (nat_lit 1))) :=
  fun (H K : Real) ↦ ec27162_8072_1_3778 H K

theorem ec27162_8072_1_4011 :
    ∀ (H K : Real), @Eq.{1} Real (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.false (Real.exp (ec27162_8072_1_622 H K))) (ec27162_8072_1_622 H K) :=
  fun (H K : Real) ↦ ec27162_8072_1_3748 H K

@[reducible] noncomputable def ec27162_8072_1_4054 :
    Real → Real → Real :=
  fun (H K : Real) ↦ ec27162_8072_1_3844 H K

@[reducible] noncomputable def ec27162_8072_1_4059 :
    Real → Real → Real :=
  fun (H B : Real) ↦ ec27162_8072_1_3800 H B

@[reducible] noncomputable def ec27162_8072_1_4065 :
    Real → Real → Real :=
  fun (H K : Real) ↦ ec27162_8072_1_3766 H K

@[reducible] noncomputable def ec27162_8072_1_4115 :
    Real → Real → Real :=
  fun (H K : Real) ↦ ec27162_8072_1_3791 H K

@[reducible] noncomputable def ec27162_8072_1_4117 :
    Real → Real → Real :=
  fun (H B : Real) ↦ ec27162_8072_1_3880 H B

@[reducible] noncomputable def ec27162_8072_1_4122 :
    Real → Real → Real :=
  fun (H K : Real) ↦ ec27162_8072_1_3728 H K

@[reducible] noncomputable def ec27162_8072_1_4124 :
    Real → Real → Real :=
  fun (H K : Real) ↦ ec27162_8072_1_3864 H K

@[reducible] noncomputable def ec27162_8072_1_4395 :
    Real → Real → Real :=
  fun (H K : Real) ↦ ec27162_8072_1_3977 H K

@[reducible] noncomputable def ec27162_8072_1_4403 :
    Real → Real → Real :=
  fun (H B : Real) ↦ ec27162_8072_1_4059 H B

@[reducible] noncomputable def ec27162_8072_1_4416 :
    Real → Real → Real :=
  fun (H K : Real) ↦ ec27162_8072_1_4115 H K

@[reducible] noncomputable def ec27162_8072_1_4426 :
    Real → Real → Real :=
  fun (H K : Real) ↦ ec27162_8072_1_4122 H K

theorem ec27162_8072_1_4452 :
    ∀ (H K : Real), @Eq.{1} Real (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.false (ec27162_8072_1_1544 H K)) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.add (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.false (ec27162_8072_1_788 H K)) (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.Scale.K Bool.false (nat_lit 2) (nat_lit 1))) :=
  fun (H K : Real) ↦ ec27162_8072_1_4010 H K

@[reducible] noncomputable def ec27162_8072_1_4478 :
    Real → Real → Real :=
  fun (H B : Real) ↦ ec27162_8072_1_3975 H B

@[reducible] noncomputable def ec27162_8072_1_4481 :
    Real → Real → Real :=
  fun (H B : Real) ↦ ec27162_8072_1_4006 H B

@[reducible] noncomputable def ec27162_8072_1_4487 :
    Real → Real → Real :=
  fun (H K : Real) ↦ ec27162_8072_1_4065 H K

@[reducible] noncomputable def ec27162_8072_1_4506 :
    Real → Real → Real :=
  fun (H K : Real) ↦ ec27162_8072_1_4054 H K

theorem ec27162_8072_1_4535 :
    ∀ (H K : Real), @Eq.{1} Real (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.false (Real.exp (ec27162_8072_1_622 H K))) (ec27162_8072_1_622 H K) :=
  fun (H K : Real) ↦ ec27162_8072_1_4011 H K

@[reducible] noncomputable def ec27162_8072_1_4543 :
    Real → Real → Real :=
  fun (H B : Real) ↦ ec27162_8072_1_4117 H B

@[reducible] noncomputable def ec27162_8072_1_4545 :
    Real → Real → Real :=
  fun (H K : Real) ↦ ec27162_8072_1_4124 H K

@[reducible] noncomputable def ec27162_8072_1_4725 :
    Real → Real → Real :=
  fun (H B : Real) ↦ ec27162_8072_1_4481 H B

@[reducible] noncomputable def ec27162_8072_1_4737 :
    Real → Real → Real :=
  fun (H K : Real) ↦ ec27162_8072_1_4487 H K

theorem ec27162_8072_1_4740 :
    ∀ (H K : Real), @Eq.{1} Real (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.false (ec27162_8072_1_1544 H K)) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.add (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.false (ec27162_8072_1_788 H K)) (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.Scale.K Bool.false (nat_lit 2) (nat_lit 1))) :=
  fun (H K : Real) ↦ ec27162_8072_1_4452 H K

@[reducible] noncomputable def ec27162_8072_1_4744 :
    Real → Real → Real :=
  fun (H K : Real) ↦ ec27162_8072_1_4545 H K

@[reducible] noncomputable def ec27162_8072_1_4779 :
    Real → Real → Real :=
  fun (H B : Real) ↦ ec27162_8072_1_4403 H B

@[reducible] noncomputable def ec27162_8072_1_4793 :
    Real → Real → Real :=
  fun (H K : Real) ↦ ec27162_8072_1_4506 H K

@[reducible] noncomputable def ec27162_8072_1_4815 :
    Real → Real → Real :=
  fun (H K : Real) ↦ ec27162_8072_1_4426 H K

@[reducible] noncomputable def ec27162_8072_1_4822 :
    Real → Real → Real :=
  fun (H B : Real) ↦ ec27162_8072_1_4478 H B

@[reducible] noncomputable def ec27162_8072_1_4828 :
    Real → Real → Real :=
  fun (H K : Real) ↦ ec27162_8072_1_4416 H K

theorem ec27162_8072_1_4856 :
    ∀ (H K : Real), @Eq.{1} Real (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.false (Real.exp (ec27162_8072_1_622 H K))) (ec27162_8072_1_622 H K) :=
  fun (H K : Real) ↦ ec27162_8072_1_4535 H K

@[reducible] noncomputable def ec27162_8072_1_4861 :
    Real → Real → Real :=
  fun (H K : Real) ↦ ec27162_8072_1_4395 H K

@[reducible] noncomputable def ec27162_8072_1_4868 :
    Real → Real → Real :=
  fun (H B : Real) ↦ ec27162_8072_1_4543 H B

@[reducible] noncomputable def ec27162_8072_1_5002 :
    Real → Real → Real :=
  fun (H K : Real) ↦ ec27162_8072_1_4744 H K

@[reducible] noncomputable def ec27162_8072_1_5003 :
    Real → Real → Real :=
  fun (H B : Real) ↦ ec27162_8072_1_4822 H B

@[reducible] noncomputable def ec27162_8072_1_5014 :
    Real → Real → Real :=
  fun (H B : Real) ↦ ec27162_8072_1_4725 H B

@[reducible] noncomputable def ec27162_8072_1_5019 :
    Real → Real → Real :=
  fun (H B : Real) ↦ ec27162_8072_1_4779 H B

@[reducible] noncomputable def ec27162_8072_1_5037 :
    Real → Real → Real :=
  fun (H K : Real) ↦ ec27162_8072_1_4861 H K

theorem ec27162_8072_1_5081 :
    ∀ (H K : Real), @Eq.{1} Real (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.false (Real.exp (ec27162_8072_1_622 H K))) (ec27162_8072_1_622 H K) :=
  fun (H K : Real) ↦ ec27162_8072_1_4856 H K

theorem ec27162_8072_1_5082 :
    ∀ (H K : Real), @Eq.{1} Real (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.false (ec27162_8072_1_1544 H K)) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.add (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.false (ec27162_8072_1_788 H K)) (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.Scale.K Bool.false (nat_lit 2) (nat_lit 1))) :=
  fun (H K : Real) ↦ ec27162_8072_1_4740 H K

@[reducible] noncomputable def ec27162_8072_1_5099 :
    Real → Real → Real :=
  fun (H B : Real) ↦ ec27162_8072_1_4868 H B

@[reducible] noncomputable def ec27162_8072_1_5120 :
    Real → Real → Real :=
  fun (H K : Real) ↦ ec27162_8072_1_4793 H K

@[reducible] noncomputable def ec27162_8072_1_5129 :
    Real → Real → Real :=
  fun (H K : Real) ↦ ec27162_8072_1_4737 H K

@[reducible] noncomputable def ec27162_8072_1_5132 :
    Real → Real → Real :=
  fun (H K : Real) ↦ ec27162_8072_1_4828 H K

@[reducible] noncomputable def ec27162_8072_1_5139 :
    Real → Real → Real :=
  fun (H K : Real) ↦ ec27162_8072_1_4815 H K

@[reducible] noncomputable def ec27162_8072_1_5301 :
    Real → Real → Real :=
  fun (H K : Real) ↦ ec27162_8072_1_5037 H K

@[reducible] noncomputable def ec27162_8072_1_5314 :
    Real → Real → Real :=
  fun (H K : Real) ↦ ec27162_8072_1_5139 H K

@[reducible] noncomputable def ec27162_8072_1_5315 :
    Real → Real → Real :=
  fun (H K : Real) ↦ ec27162_8072_1_5132 H K

@[reducible] noncomputable def ec27162_8072_1_5316 :
    Real → Real → Real :=
  fun (H B : Real) ↦ ec27162_8072_1_5099 H B

@[reducible] noncomputable def ec27162_8072_1_5351 :
    Real → Real → Real :=
  fun (H K : Real) ↦ ec27162_8072_1_5129 H K

@[reducible] noncomputable def ec27162_8072_1_5400 :
    Real → Real → Real :=
  fun (H B : Real) ↦ ec27162_8072_1_5019 H B

theorem ec27162_8072_1_5410 :
    ∀ (H K : Real), @Eq.{1} Real (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.false (ec27162_8072_1_1544 H K)) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.add (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.false (ec27162_8072_1_788 H K)) (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.Scale.K Bool.false (nat_lit 2) (nat_lit 1))) :=
  fun (H K : Real) ↦ ec27162_8072_1_5082 H K

@[reducible] noncomputable def ec27162_8072_1_5424 :
    Real → Real → Real :=
  fun (H B : Real) ↦ ec27162_8072_1_5003 H B

@[reducible] noncomputable def ec27162_8072_1_5427 :
    Real → Real → Real :=
  fun (H K : Real) ↦ ec27162_8072_1_5002 H K

theorem ec27162_8072_1_5433 :
    ∀ (H K : Real), @Eq.{1} Real (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.false (Real.exp (ec27162_8072_1_622 H K))) (ec27162_8072_1_622 H K) :=
  fun (H K : Real) ↦ ec27162_8072_1_5081 H K

@[reducible] noncomputable def ec27162_8072_1_5438 :
    Real → Real → Real :=
  fun (H B : Real) ↦ ec27162_8072_1_5014 H B

@[reducible] noncomputable def ec27162_8072_1_5470 :
    Real → Real → Real :=
  fun (H K : Real) ↦ ec27162_8072_1_5120 H K

@[reducible] noncomputable def ec27162_8072_1_5626 :
    Real → Real → Real :=
  fun (H B : Real) ↦ ec27162_8072_1_5438 H B

@[reducible] noncomputable def ec27162_8072_1_5630 :
    Real → Real → Real :=
  fun (H K : Real) ↦ ec27162_8072_1_5470 H K

@[reducible] noncomputable def ec27162_8072_1_5632 :
    Real → Real → Real :=
  fun (H K : Real) ↦ ec27162_8072_1_5301 H K

@[reducible] noncomputable def ec27162_8072_1_5636 :
    Real → Real → Real :=
  fun (H B : Real) ↦ ec27162_8072_1_5400 H B

@[reducible] noncomputable def ec27162_8072_1_5671 :
    Real → Real → Real :=
  fun (H K : Real) ↦ ec27162_8072_1_5315 H K

@[reducible] noncomputable def ec27162_8072_1_5690 :
    Real → Real → Real :=
  fun (H K : Real) ↦ ec27162_8072_1_5351 H K

@[reducible] noncomputable def ec27162_8072_1_5697 :
    Real → Real → Real :=
  fun (H K : Real) ↦ ec27162_8072_1_5427 H K

theorem ec27162_8072_1_5705 :
    ∀ (H K : Real), @Eq.{1} Real (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.false (ec27162_8072_1_1544 H K)) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.add (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.false (ec27162_8072_1_788 H K)) (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.Scale.K Bool.false (nat_lit 2) (nat_lit 1))) :=
  fun (H K : Real) ↦ ec27162_8072_1_5410 H K

@[reducible] noncomputable def ec27162_8072_1_5714 :
    Real → Real → Real :=
  fun (H K : Real) ↦ ec27162_8072_1_5314 H K

@[reducible] noncomputable def ec27162_8072_1_5725 :
    Real → Real → Real :=
  fun (H B : Real) ↦ ec27162_8072_1_5424 H B

theorem ec27162_8072_1_5754 :
    ∀ (H K : Real), @Eq.{1} Real (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.false (Real.exp (ec27162_8072_1_622 H K))) (ec27162_8072_1_622 H K) :=
  fun (H K : Real) ↦ ec27162_8072_1_5433 H K

@[reducible] noncomputable def ec27162_8072_1_5768 :
    Real → Real → Real :=
  fun (H B : Real) ↦ ec27162_8072_1_5316 H B

@[reducible] noncomputable def ec27162_8072_1_6028 :
    Real → Real → Real :=
  fun (H K : Real) ↦ ec27162_8072_1_5690 H K

@[reducible] noncomputable def ec27162_8072_1_6040 :
    Real → Real → Real :=
  fun (H B : Real) ↦ ec27162_8072_1_5768 H B

@[reducible] noncomputable def ec27162_8072_1_6051 :
    Real → Real → Real :=
  fun (H B : Real) ↦ ec27162_8072_1_5636 H B

@[reducible] noncomputable def ec27162_8072_1_6070 :
    Real → Real → Real :=
  fun (H B : Real) ↦ ec27162_8072_1_5626 H B

@[reducible] noncomputable def ec27162_8072_1_6079 :
    Real → Real → Real :=
  fun (H K : Real) ↦ ec27162_8072_1_5630 H K

theorem ec27162_8072_1_6105 :
    ∀ (H K : Real), @Eq.{1} Real (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.false (ec27162_8072_1_1544 H K)) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.add (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.false (ec27162_8072_1_788 H K)) (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.Scale.K Bool.false (nat_lit 2) (nat_lit 1))) :=
  fun (H K : Real) ↦ ec27162_8072_1_5705 H K

@[reducible] noncomputable def ec27162_8072_1_6108 :
    Real → Real → Real :=
  fun (H K : Real) ↦ ec27162_8072_1_5714 H K

@[reducible] noncomputable def ec27162_8072_1_6116 :
    Real → Real → Real :=
  fun (H K : Real) ↦ ec27162_8072_1_5632 H K

@[reducible] noncomputable def ec27162_8072_1_6118 :
    Real → Real → Real :=
  fun (H K : Real) ↦ ec27162_8072_1_5671 H K

@[reducible] noncomputable def ec27162_8072_1_6120 :
    Real → Real → Real :=
  fun (H B : Real) ↦ ec27162_8072_1_5725 H B

theorem ec27162_8072_1_6129 :
    ∀ (H K : Real), @Eq.{1} Real (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.false (Real.exp (ec27162_8072_1_622 H K))) (ec27162_8072_1_622 H K) :=
  fun (H K : Real) ↦ ec27162_8072_1_5754 H K

@[reducible] noncomputable def ec27162_8072_1_6142 :
    Real → Real → Real :=
  fun (H K : Real) ↦ ec27162_8072_1_5697 H K

@[reducible] noncomputable def ec27162_8072_1_6192 :
    Real → Real → Real :=
  fun (H K : Real) ↦ ec27162_8072_1_6116 H K

@[reducible] noncomputable def ec27162_8072_1_6194 :
    Real → Real → Real :=
  fun (H B : Real) ↦ ec27162_8072_1_6051 H B

theorem ec27162_8072_1_6203 :
    ∀ (H K : Real), @Eq.{1} Real (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.false (ec27162_8072_1_1544 H K)) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.add (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.false (ec27162_8072_1_788 H K)) (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.Scale.K Bool.false (nat_lit 2) (nat_lit 1))) :=
  fun (H K : Real) ↦ ec27162_8072_1_6105 H K

@[reducible] noncomputable def ec27162_8072_1_6207 :
    Real → Real → Real :=
  fun (H K : Real) ↦ ec27162_8072_1_6079 H K

@[reducible] noncomputable def ec27162_8072_1_6239 :
    Real → Real → Real :=
  fun (H K : Real) ↦ ec27162_8072_1_6118 H K

@[reducible] noncomputable def ec27162_8072_1_6254 :
    Real → Real → Real :=
  fun (H B : Real) ↦ ec27162_8072_1_6120 H B

@[reducible] noncomputable def ec27162_8072_1_6268 :
    Real → Real → Real :=
  fun (H K : Real) ↦ ec27162_8072_1_6028 H K

theorem ec27162_8072_1_6273 :
    ∀ (H K : Real), @Eq.{1} Real (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.false (Real.exp (ec27162_8072_1_622 H K))) (ec27162_8072_1_622 H K) :=
  fun (H K : Real) ↦ ec27162_8072_1_6129 H K

@[reducible] noncomputable def ec27162_8072_1_6298 :
    Real → Real → Real :=
  fun (H K : Real) ↦ ec27162_8072_1_6142 H K

@[reducible] noncomputable def ec27162_8072_1_6306 :
    Real → Real → Real :=
  fun (H K : Real) ↦ ec27162_8072_1_6108 H K

@[reducible] noncomputable def ec27162_8072_1_6322 :
    Real → Real → Real :=
  fun (H B : Real) ↦ ec27162_8072_1_6040 H B

@[reducible] noncomputable def ec27162_8072_1_6329 :
    Real → Real → Real :=
  fun (H B : Real) ↦ ec27162_8072_1_6070 H B

@[reducible] noncomputable def ec27162_8072_1_6400 :
    Real → Real → Real :=
  fun (H K : Real) ↦ ec27162_8072_1_6239 H K

theorem ec27162_8072_1_6408 :
    ∀ (H K : Real), @Eq.{1} Real (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.false (Real.exp (ec27162_8072_1_622 H K))) (ec27162_8072_1_622 H K) :=
  fun (H K : Real) ↦ ec27162_8072_1_6273 H K

theorem ec27162_8072_1_6428 :
    ∀ (H K : Real), @Eq.{1} Real (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.false (ec27162_8072_1_1544 H K)) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.add (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.false (ec27162_8072_1_788 H K)) (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.Scale.K Bool.false (nat_lit 2) (nat_lit 1))) :=
  fun (H K : Real) ↦ ec27162_8072_1_6203 H K

@[reducible] noncomputable def ec27162_8072_1_6434 :
    Real → Real → Real :=
  fun (H B : Real) ↦ ec27162_8072_1_6254 H B

@[reducible] noncomputable def ec27162_8072_1_6435 :
    Real → Real → Real :=
  fun (H K : Real) ↦ ec27162_8072_1_6207 H K

@[reducible] noncomputable def ec27162_8072_1_6438 :
    Real → Real → Real :=
  fun (H K : Real) ↦ ec27162_8072_1_6268 H K

@[reducible] noncomputable def ec27162_8072_1_6445 :
    Real → Real → Real :=
  fun (H K : Real) ↦ ec27162_8072_1_6298 H K

@[reducible] noncomputable def ec27162_8072_1_6446 :
    Real → Real → Real :=
  fun (H B : Real) ↦ ec27162_8072_1_6194 H B

@[reducible] noncomputable def ec27162_8072_1_6459 :
    Real → Real → Real :=
  fun (H B : Real) ↦ ec27162_8072_1_6322 H B

@[reducible] noncomputable def ec27162_8072_1_6472 :
    Real → Real → Real :=
  fun (H K : Real) ↦ ec27162_8072_1_6192 H K

@[reducible] noncomputable def ec27162_8072_1_6476 :
    Real → Real → Real :=
  fun (H B : Real) ↦ ec27162_8072_1_6329 H B

@[reducible] noncomputable def ec27162_8072_1_6519 :
    Real → Real → Real :=
  fun (H K : Real) ↦ ec27162_8072_1_6306 H K

@[reducible] noncomputable def ec27162_8072_1_6579 :
    Real → Real → Real :=
  fun (H K : Real) ↦ ec27162_8072_1_6519 H K

@[reducible] noncomputable def ec27162_8072_1_6587 :
    Real → Real → Real :=
  fun (H K : Real) ↦ ec27162_8072_1_6438 H K

theorem ec27162_8072_1_6613 :
    ∀ (H K : Real), @Eq.{1} Real (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.false (Real.exp (ec27162_8072_1_622 H K))) (ec27162_8072_1_622 H K) :=
  fun (H K : Real) ↦ ec27162_8072_1_6408 H K

@[reducible] noncomputable def ec27162_8072_1_6629 :
    Real → Real → Real :=
  fun (H K : Real) ↦ ec27162_8072_1_6445 H K

theorem ec27162_8072_1_6649 :
    ∀ (H K : Real), @Eq.{1} Real (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.false (ec27162_8072_1_1544 H K)) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.add (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.false (ec27162_8072_1_788 H K)) (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.Scale.K Bool.false (nat_lit 2) (nat_lit 1))) :=
  fun (H K : Real) ↦ ec27162_8072_1_6428 H K

@[reducible] noncomputable def ec27162_8072_1_6653 :
    Real → Real → Real :=
  fun (H B : Real) ↦ ec27162_8072_1_6446 H B

@[reducible] noncomputable def ec27162_8072_1_6661 :
    Real → Real → Real :=
  fun (H K : Real) ↦ ec27162_8072_1_6435 H K

@[reducible] noncomputable def ec27162_8072_1_6676 :
    Real → Real → Real :=
  fun (H B : Real) ↦ ec27162_8072_1_6476 H B

@[reducible] noncomputable def ec27162_8072_1_6683 :
    Real → Real → Real :=
  fun (H B : Real) ↦ ec27162_8072_1_6434 H B

@[reducible] noncomputable def ec27162_8072_1_6687 :
    Real → Real → Real :=
  fun (H B : Real) ↦ ec27162_8072_1_6459 H B

@[reducible] noncomputable def ec27162_8072_1_6715 :
    Real → Real → Real :=
  fun (H K : Real) ↦ ec27162_8072_1_6400 H K

@[reducible] noncomputable def ec27162_8072_1_6722 :
    Real → Real → Real :=
  fun (H K : Real) ↦ ec27162_8072_1_6472 H K

theorem ec27162_8072_1_6799 :
    ∀ (H K : Real), @Eq.{1} Real (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.false (Real.exp (ec27162_8072_1_622 H K))) (ec27162_8072_1_622 H K) :=
  fun (H K : Real) ↦ ec27162_8072_1_6613 H K

@[reducible] noncomputable def ec27162_8072_1_6817 :
    Real → Real → Real :=
  fun (H B : Real) ↦ ec27162_8072_1_6687 H B

@[reducible] noncomputable def ec27162_8072_1_6824 :
    Real → Real → Real :=
  fun (H B : Real) ↦ ec27162_8072_1_6676 H B

@[reducible] noncomputable def ec27162_8072_1_6829 :
    Real → Real → Real :=
  fun (H B : Real) ↦ ec27162_8072_1_6683 H B

@[reducible] noncomputable def ec27162_8072_1_6831 :
    Real → Real → Real :=
  fun (H K : Real) ↦ ec27162_8072_1_6579 H K

@[reducible] noncomputable def ec27162_8072_1_6878 :
    Real → Real → Real :=
  fun (H K : Real) ↦ ec27162_8072_1_6587 H K

@[reducible] noncomputable def ec27162_8072_1_6890 :
    Real → Real → Real :=
  fun (H K : Real) ↦ ec27162_8072_1_6629 H K

@[reducible] noncomputable def ec27162_8072_1_6895 :
    Real → Real → Real :=
  fun (H K : Real) ↦ ec27162_8072_1_6715 H K

@[reducible] noncomputable def ec27162_8072_1_6897 :
    Real → Real → Real :=
  fun (H K : Real) ↦ ec27162_8072_1_6661 H K

theorem ec27162_8072_1_6912 :
    ∀ (H K : Real), @Eq.{1} Real (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.false (ec27162_8072_1_1544 H K)) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.add (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.false (ec27162_8072_1_788 H K)) (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.Scale.K Bool.false (nat_lit 2) (nat_lit 1))) :=
  fun (H K : Real) ↦ ec27162_8072_1_6649 H K

@[reducible] noncomputable def ec27162_8072_1_6914 :
    Real → Real → Real :=
  fun (H K : Real) ↦ ec27162_8072_1_6722 H K

@[reducible] noncomputable def ec27162_8072_1_6918 :
    Real → Real → Real :=
  fun (H B : Real) ↦ ec27162_8072_1_6653 H B

@[reducible] noncomputable def ec27162_8072_1_6967 :
    Real → Real → Real :=
  fun (H B : Real) ↦ ec27162_8072_1_6829 H B

@[reducible] noncomputable def ec27162_8072_1_6980 :
    Real → Real → Real :=
  fun (H K : Real) ↦ ec27162_8072_1_6914 H K

@[reducible] noncomputable def ec27162_8072_1_6982 :
    Real → Real → Real :=
  fun (H B : Real) ↦ ec27162_8072_1_6817 H B

@[reducible] noncomputable def ec27162_8072_1_6997 :
    Real → Real → Real :=
  fun (H K : Real) ↦ ec27162_8072_1_6878 H K

@[reducible] noncomputable def ec27162_8072_1_7005 :
    Real → Real → Real :=
  fun (H K : Real) ↦ ec27162_8072_1_6890 H K

theorem ec27162_8072_1_7032 :
    ∀ (H K : Real), @Eq.{1} Real (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.false (Real.exp (ec27162_8072_1_622 H K))) (ec27162_8072_1_622 H K) :=
  fun (H K : Real) ↦ ec27162_8072_1_6799 H K

theorem ec27162_8072_1_7034 :
    ∀ (H K : Real), @Eq.{1} Real (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.false (ec27162_8072_1_1544 H K)) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.add (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.false (ec27162_8072_1_788 H K)) (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.Scale.K Bool.false (nat_lit 2) (nat_lit 1))) :=
  fun (H K : Real) ↦ ec27162_8072_1_6912 H K

@[reducible] noncomputable def ec27162_8072_1_7056 :
    Real → Real → Real :=
  fun (H K : Real) ↦ ec27162_8072_1_6831 H K

@[reducible] noncomputable def ec27162_8072_1_7065 :
    Real → Real → Real :=
  fun (H B : Real) ↦ ec27162_8072_1_6918 H B

@[reducible] noncomputable def ec27162_8072_1_7067 :
    Real → Real → Real :=
  fun (H B : Real) ↦ ec27162_8072_1_6824 H B

@[reducible] noncomputable def ec27162_8072_1_7068 :
    Real → Real → Real :=
  fun (H K : Real) ↦ ec27162_8072_1_6897 H K

@[reducible] noncomputable def ec27162_8072_1_7074 :
    Real → Real → Real :=
  fun (H K : Real) ↦ ec27162_8072_1_6895 H K

@[reducible] noncomputable def ec27162_8072_1_7184 :
    Real → Real → Real :=
  fun (H K : Real) ↦ ec27162_8072_1_7074 H K

@[reducible] noncomputable def ec27162_8072_1_7211 :
    Real → Real → Real :=
  fun (H K : Real) ↦ ec27162_8072_1_6980 H K

@[reducible] noncomputable def ec27162_8072_1_7214 :
    Real → Real → Real :=
  fun (H B : Real) ↦ ec27162_8072_1_7065 H B

theorem ec27162_8072_1_7237 :
    ∀ (H K : Real), @Eq.{1} Real (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.false (Real.exp (ec27162_8072_1_622 H K))) (ec27162_8072_1_622 H K) :=
  fun (H K : Real) ↦ ec27162_8072_1_7032 H K

@[reducible] noncomputable def ec27162_8072_1_7239 :
    Real → Real → Real :=
  fun (H B : Real) ↦ ec27162_8072_1_6967 H B

@[reducible] noncomputable def ec27162_8072_1_7241 :
    Real → Real → Real :=
  fun (H K : Real) ↦ ec27162_8072_1_7068 H K

@[reducible] noncomputable def ec27162_8072_1_7247 :
    Real → Real → Real :=
  fun (H K : Real) ↦ ec27162_8072_1_7005 H K

@[reducible] noncomputable def ec27162_8072_1_7249 :
    Real → Real → Real :=
  fun (H B : Real) ↦ ec27162_8072_1_7067 H B

@[reducible] noncomputable def ec27162_8072_1_7253 :
    Real → Real → Real :=
  fun (H K : Real) ↦ ec27162_8072_1_7056 H K

theorem ec27162_8072_1_7261 :
    ∀ (H K : Real), @Eq.{1} Real (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.false (ec27162_8072_1_1544 H K)) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.add (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.false (ec27162_8072_1_788 H K)) (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.Scale.K Bool.false (nat_lit 2) (nat_lit 1))) :=
  fun (H K : Real) ↦ ec27162_8072_1_7034 H K

@[reducible] noncomputable def ec27162_8072_1_7284 :
    Real → Real → Real :=
  fun (H B : Real) ↦ ec27162_8072_1_6982 H B

@[reducible] noncomputable def ec27162_8072_1_7299 :
    Real → Real → Real :=
  fun (H K : Real) ↦ ec27162_8072_1_6997 H K

@[reducible] noncomputable def ec27162_8072_1_7345 :
    Real → Real → Real :=
  fun (H B : Real) ↦ ec27162_8072_1_7239 H B

theorem ec27162_8072_1_7347 :
    ∀ (H K : Real), @Eq.{1} Real (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.false (ec27162_8072_1_1544 H K)) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.add (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.false (ec27162_8072_1_788 H K)) (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.Scale.K Bool.false (nat_lit 2) (nat_lit 1))) :=
  fun (H K : Real) ↦ ec27162_8072_1_7261 H K

@[reducible] noncomputable def ec27162_8072_1_7352 :
    Real → Real → Real :=
  fun (H B : Real) ↦ ec27162_8072_1_7249 H B

@[reducible] noncomputable def ec27162_8072_1_7369 :
    Real → Real → Real :=
  fun (H B : Real) ↦ ec27162_8072_1_7284 H B

@[reducible] noncomputable def ec27162_8072_1_7379 :
    Real → Real → Real :=
  fun (H K : Real) ↦ ec27162_8072_1_7299 H K

@[reducible] noncomputable def ec27162_8072_1_7380 :
    Real → Real → Real :=
  fun (H K : Real) ↦ ec27162_8072_1_7211 H K

@[reducible] noncomputable def ec27162_8072_1_7382 :
    Real → Real → Real :=
  fun (H B : Real) ↦ ec27162_8072_1_7214 H B

theorem ec27162_8072_1_7402 :
    ∀ (H K : Real), @Eq.{1} Real (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.false (Real.exp (ec27162_8072_1_622 H K))) (ec27162_8072_1_622 H K) :=
  fun (H K : Real) ↦ ec27162_8072_1_7237 H K

@[reducible] noncomputable def ec27162_8072_1_7449 :
    Real → Real → Real :=
  fun (H K : Real) ↦ ec27162_8072_1_7253 H K

@[reducible] noncomputable def ec27162_8072_1_7462 :
    Real → Real → Real :=
  fun (H K : Real) ↦ ec27162_8072_1_7241 H K

@[reducible] noncomputable def ec27162_8072_1_7469 :
    Real → Real → Real :=
  fun (H K : Real) ↦ ec27162_8072_1_7184 H K

@[reducible] noncomputable def ec27162_8072_1_7530 :
    Real → Real → Real :=
  fun (H B : Real) ↦ ec27162_8072_1_7352 H B

@[reducible] noncomputable def ec27162_8072_1_7539 :
    Real → Real → Real :=
  fun (H K : Real) ↦ ec27162_8072_1_7380 H K

@[reducible] noncomputable def ec27162_8072_1_7548 :
    Real → Real → Real :=
  fun (H K : Real) ↦ ec27162_8072_1_7469 H K

@[reducible] noncomputable def ec27162_8072_1_7556 :
    Real → Real → Real :=
  fun (H B : Real) ↦ ec27162_8072_1_7382 H B

@[reducible] noncomputable def ec27162_8072_1_7573 :
    Real → Real → Real :=
  fun (H K : Real) ↦ ec27162_8072_1_7462 H K

@[reducible] noncomputable def ec27162_8072_1_7578 :
    Real → Real → Real :=
  fun (H B : Real) ↦ ec27162_8072_1_7369 H B

@[reducible] noncomputable def ec27162_8072_1_7596 :
    Real → Real → Real :=
  fun (H B : Real) ↦ ec27162_8072_1_7345 H B

@[reducible] noncomputable def ec27162_8072_1_7605 :
    Real → Real → Real :=
  fun (H K : Real) ↦ ec27162_8072_1_7379 H K

theorem ec27162_8072_1_7608 :
    ∀ (H K : Real), @Eq.{1} Real (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.false (Real.exp (ec27162_8072_1_622 H K))) (ec27162_8072_1_622 H K) :=
  fun (H K : Real) ↦ ec27162_8072_1_7402 H K

@[reducible] noncomputable def ec27162_8072_1_7617 :
    Real → Real → Real :=
  fun (H K : Real) ↦ ec27162_8072_1_7449 H K

theorem ec27162_8072_1_7654 :
    ∀ (H K : Real), @Eq.{1} Real (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.false (ec27162_8072_1_1544 H K)) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.add (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.false (ec27162_8072_1_788 H K)) (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.Scale.K Bool.false (nat_lit 2) (nat_lit 1))) :=
  fun (H K : Real) ↦ ec27162_8072_1_7347 H K

/-! ## Lift -/

end OAI.NumberTheory.EffectiveVojta.Jacobian.Gluing.Preparation
end
end

section
-- module Solutions.OAIQ844VE.EffectiveVojta_Obstruction_SimulationPrimes
attribute [-instance] _root_.AlgebraicGeometry.AffineSpace.instSmoothOverSchemeInferInstanceOverClass_solutions _root_.AlgebraicGeometry.flat_fromSpecStalk
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

/-!
# Choosing simulation primes

The Chebyshev estimate in `OAI.NumberTheory.Transcendence.MumfordTate.D.Collision`
gives enough primes in the prescribed logarithmic interval even after removing
the prime factors of the exceptional integer.
-/

namespace OAI.NumberTheory.EffectiveVojta.Obstruction.Probe

open Real Finset Function

theorem ec99356_1262_1_422 :
    @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 34068) ec99356_1262_1_86 ec99356_1262_1_389 ec99356_1262_1_86 ec99356_1262_1_389 :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.full (nat_lit 34068) ec99356_1262_1_86 ec99356_1262_1_389

end OAI.NumberTheory.EffectiveVojta.Obstruction.Probe
end

section
-- module Solutions.OAIQ844VE.EffectiveVojta_Obstruction_TransportParameters
attribute [-instance] _root_.AlgebraicGeometry.AffineSpace.instSmoothOverSchemeInferInstanceOverClass_solutions _root_.AlgebraicGeometry.flat_fromSpecStalk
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

@[reducible] noncomputable def ec74239_1547_1_248 :
    Real :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.false (@OfNat.ofNat.{0} Real (nat_lit 2) (@instOfNatAtLeastTwo.{0} Real (nat_lit 2) Real.instNatCast (@Nat.instAtLeastTwoHAddOfNat (@OfNat.ofNat.{0} Nat (nat_lit 1) (instOfNatNat (nat_lit 1))) (@Nat.instNeZeroSucc (@OfNat.ofNat.{0} Nat (nat_lit 0) (instOfNatNat (nat_lit 0)))))))

@[reducible] noncomputable def ec74239_1830_1_46 :
    Real :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.false (@OfNat.ofNat.{0} Real (nat_lit 2) (@instOfNatAtLeastTwo.{0} Real (nat_lit 2) Real.instNatCast (@Nat.instAtLeastTwoHAddOfNat (@OfNat.ofNat.{0} Nat (nat_lit 1) (instOfNatNat (nat_lit 1))) (@Nat.instNeZeroSucc (@OfNat.ofNat.{0} Nat (nat_lit 0) (instOfNatNat (nat_lit 0)))))))

variable {P} {ι : Type} [Fintype ι]

variable {R S : Matrix ι ι ℤ}
  {d e : ℝ}

omit [Fintype ι] in
@[reducible] noncomputable def ec74239_5041_1_256 :
    Real :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.false (@OfNat.ofNat.{0} Real (nat_lit 2) (@instOfNatAtLeastTwo.{0} Real (nat_lit 2) Real.instNatCast (@Nat.instAtLeastTwoHAddOfNat (@OfNat.ofNat.{0} Nat (nat_lit 1) (instOfNatNat (nat_lit 1))) (@Nat.instNeZeroSucc (@OfNat.ofNat.{0} Nat (nat_lit 0) (instOfNatNat (nat_lit 0)))))))

end OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport
end
end
end


