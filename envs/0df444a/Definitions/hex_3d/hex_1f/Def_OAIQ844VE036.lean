-- Prove2me | Definitions.hex_3d.hex_1f.Def_OAIQ844VE036
-- name    : OAIQ844VE036
-- status  : Definition
-- author  : @dbenbenn
-- created : 2026-12-16T16:52:57.931724+00:00
-- url     : https://prove2.me/theorems/3d1f0410-62ad-57d9-a8bf-a0415649d7fd
-- title:
--   Definitions bundle OAIQ844VE036 of the split of OpenAI, Vojta's conjecture and strong Bombieri-Lang
-- statement:
--   A definitions bundle of the split of OpenAI's proof of `OAI.NumberTheory.EffectiveVojta.Solvers.solve_correct`, `OAI.NumberTheory.EffectiveVojta.Solvers.prescribed_correct` and `OAI.NumberTheory.EffectiveVojta.Solvers.coverage`, carved from OpenAI's openai/math development (OpenAI, *Vojta's conjecture and strong Bombieri-Lang*, OpenAI Math Release, December 11, 2026, result family 383, [github.com/openai/math](https://github.com/openai/math) at commit 0a7d702, Apache License 2.0) and ported to Lean 4.33.1 and Mathlib 0df444a. The declarations and their proofs are OpenAI's.
--
--   **Contents.** It holds 226 declarations of OpenAI's Lean: 195 definitions and 31 theorems. The definitions and types are `OAI.NumberTheory.EffectiveVojta.Jacobian.Gluing.Preparation.ec27162_8072_1_1043`, `OAI.NumberTheory.EffectiveVojta.Jacobian.Gluing.Preparation.ec27162_8072_1_1117`, `OAI.NumberTheory.EffectiveVojta.Jacobian.Gluing.Preparation.ec27162_8072_1_1158`, `OAI.NumberTheory.EffectiveVojta.Jacobian.Gluing.Preparation.ec27162_8072_1_1183`, `OAI.NumberTheory.EffectiveVojta.Jacobian.Gluing.Preparation.ec27162_8072_1_1203`, `OAI.NumberTheory.EffectiveVojta.Jacobian.Gluing.Preparation.ec27162_8072_1_1272`, `OAI.NumberTheory.EffectiveVojta.Jacobian.Gluing.Preparation.ec27162_8072_1_1279`, `OAI.NumberTheory.EffectiveVojta.Jacobian.Gluing.Preparation.ec27162_8072_1_1403`, `OAI.NumberTheory.EffectiveVojta.Jacobian.Gluing.Preparation.ec27162_8072_1_1460`, `OAI.NumberTheory.EffectiveVojta.Jacobian.Gluing.Preparation.ec27162_8072_1_1487`, `OAI.NumberTheory.EffectiveVojta.Jacobian.Gluing.Preparation.ec27162_8072_1_1501`, `OAI.NumberTheory.EffectiveVojta.Jacobian.Gluing.Preparation.ec27162_8072_1_1514`, `OAI.NumberTheory.EffectiveVojta.Jacobian.Gluing.Preparation.ec27162_8072_1_1528`, `OAI.NumberTheory.EffectiveVojta.Jacobian.Gluing.Preparation.ec27162_8072_1_1532`, `OAI.NumberTheory.EffectiveVojta.Jacobian.Gluing.Preparation.ec27162_8072_1_1560`, `OAI.NumberTheory.EffectiveVojta.Jacobian.Gluing.Preparation.ec27162_8072_1_1563`, `OAI.NumberTheory.EffectiveVojta.Jacobian.Gluing.Preparation.ec27162_8072_1_1577`, `OAI.NumberTheory.EffectiveVojta.Jacobian.Gluing.Preparation.ec27162_8072_1_1635`, `OAI.NumberTheory.EffectiveVojta.Jacobian.Gluing.Preparation.ec27162_8072_1_1638`, `OAI.NumberTheory.EffectiveVojta.Jacobian.Gluing.Preparation.ec27162_8072_1_1639`, `OAI.NumberTheory.EffectiveVojta.Jacobian.Gluing.Preparation.ec27162_8072_1_1795`, `OAI.NumberTheory.EffectiveVojta.Jacobian.Gluing.Preparation.ec27162_8072_1_1834`, `OAI.NumberTheory.EffectiveVojta.Jacobian.Gluing.Preparation.ec27162_8072_1_1838`, `OAI.NumberTheory.EffectiveVojta.Jacobian.Gluing.Preparation.ec27162_8072_1_1900`, `OAI.NumberTheory.EffectiveVojta.Jacobian.Gluing.Preparation.ec27162_8072_1_1970`, `OAI.NumberTheory.EffectiveVojta.Jacobian.Gluing.Preparation.ec27162_8072_1_2099`, `OAI.NumberTheory.EffectiveVojta.Jacobian.Gluing.Preparation.ec27162_8072_1_2211`, `OAI.NumberTheory.EffectiveVojta.Jacobian.Gluing.Preparation.ec27162_8072_1_2308`, `OAI.NumberTheory.EffectiveVojta.Jacobian.Gluing.Preparation.ec27162_8072_1_3471`, `OAI.NumberTheory.EffectiveVojta.Jacobian.Gluing.Preparation.ec27162_8072_1_3505`, `OAI.NumberTheory.EffectiveVojta.Jacobian.Gluing.Preparation.ec27162_8072_1_3536`, `OAI.NumberTheory.EffectiveVojta.Jacobian.Gluing.Preparation.ec27162_8072_1_3571`, `OAI.NumberTheory.EffectiveVojta.Jacobian.Gluing.Preparation.ec27162_8072_1_3574`, `OAI.NumberTheory.EffectiveVojta.Jacobian.Gluing.Preparation.ec27162_8072_1_3578`, `OAI.NumberTheory.EffectiveVojta.Jacobian.Gluing.Preparation.ec27162_8072_1_3620`, `OAI.NumberTheory.EffectiveVojta.Jacobian.Gluing.Preparation.ec27162_8072_1_3632`, `OAI.NumberTheory.EffectiveVojta.Jacobian.Gluing.Preparation.ec27162_8072_1_3732`, `OAI.NumberTheory.EffectiveVojta.Jacobian.Gluing.Preparation.ec27162_8072_1_375`, `OAI.NumberTheory.EffectiveVojta.Jacobian.Gluing.Preparation.ec27162_8072_1_3760`, `OAI.NumberTheory.EffectiveVojta.Jacobian.Gluing.Preparation.ec27162_8072_1_3773` and 155 more.
--
--   **Sources.** They come from these modules of lean/OAI/NumberTheory, in whole or in part: [`EffectiveVojta_Jacobian_ShortRows`](https://github.com/openai/math/blob/0a7d702ba75db81ba09de7600adeefcd637588c1/lean/OAI/NumberTheory/EffectiveVojta/Jacobian/ShortRows.lean), [`EffectiveVojta_Jacobian_SingleTargetGluing`](https://github.com/openai/math/blob/0a7d702ba75db81ba09de7600adeefcd637588c1/lean/OAI/NumberTheory/EffectiveVojta/Jacobian/SingleTargetGluing.lean), [`EffectiveVojta_Obstruction_Padding`](https://github.com/openai/math/blob/0a7d702ba75db81ba09de7600adeefcd637588c1/lean/OAI/NumberTheory/EffectiveVojta/Obstruction/Padding.lean), [`EffectiveVojta_Obstruction_TransportParameters`](https://github.com/openai/math/blob/0a7d702ba75db81ba09de7600adeefcd637588c1/lean/OAI/NumberTheory/EffectiveVojta/Obstruction/TransportParameters.lean), [`Transcendence_Arith_Scl_Rules`](https://github.com/openai/math/blob/0a7d702ba75db81ba09de7600adeefcd637588c1/lean/OAI/NumberTheory/Transcendence/Arith/Scl/Rules.lean).
--
--   **Imports.** It imports the bundles `OAIQ844VE007`, `OAIQ844VE008`, `OAIQ844VE011`, `OAIQ844VE012`, `OAIQ844VE013` and `OAIQ844VE014` of this split.
--
--   **Imported by** (directly, in this split): the bundles `OAIQ844VE061`, `OAIQ844VE065`, `OAIQ844VE066`, `OAIQ844VE067`, `OAIQ844VE068`, `OAIQ844VE069`, `OAIQ844VE070`, `OAIQ844VE071` and `OAIQ844VE072`.
-- source:
--   OpenAI, Vojta's conjecture and strong Bombieri-Lang, OpenAI Math Release, December 11, 2026, https://github.com/openai/math (result family 383; paper: https://github.com/openai/math/blob/0a7d702ba75db81ba09de7600adeefcd637588c1/preprints/Vojtas-conjecture-and-strong-Bombieri-Lang-December-11-2026/paper.pdf; Apache License 2.0); definitions carved from lean/OAI/NumberTheory at commit 0a7d702

import Lean
import Mathlib.Algebra.BigOperators.Fin
import Mathlib.Algebra.CharP.Defs
import Mathlib.Algebra.Field.ZMod
import Mathlib.Algebra.Group.ForwardDiff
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
import Mathlib.Algebra.MvPolynomial.PDeriv
import Mathlib.Algebra.Order.Archimedean.Real.Basic
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Algebra.Order.BigOperators.Ring.Finset
import Mathlib.Algebra.Polynomial.Roots
import Mathlib.Algebra.Polynomial.Taylor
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
import Mathlib.Data.Nat.Choose.Dvd
import Mathlib.Data.Nat.Squarefree
import Mathlib.Data.Real.Basic
import Mathlib.Data.Sym.Card
import Mathlib.Data.ZMod.Basic
import Mathlib.FieldTheory.Perfect
import Mathlib.Geometry.Manifold.IsManifold.Basic
import Mathlib.GroupTheory.FreeGroup.Basic
import Mathlib.LinearAlgebra.Dimension.Finrank
import Mathlib.LinearAlgebra.Matrix.Adjugate
import Mathlib.LinearAlgebra.Matrix.Block
import Mathlib.LinearAlgebra.Matrix.Determinant.Basic
import Mathlib.LinearAlgebra.Matrix.GeneralLinearGroup.Defs
import Mathlib.LinearAlgebra.Matrix.Gershgorin
import Mathlib.LinearAlgebra.Matrix.Kronecker
import Mathlib.LinearAlgebra.Matrix.Nondegenerate
import Mathlib.LinearAlgebra.Matrix.Rank
import Mathlib.LinearAlgebra.Matrix.ToLin
import Mathlib.LinearAlgebra.Matrix.ToLinearEquiv
import Mathlib.LinearAlgebra.Matrix.Trace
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
import Mathlib.Tactic.GCongr
import Mathlib.Topology.Algebra.LinearMapCompletion
import Definitions.hex_fb.hex_1c.Def_OAIQ844VE007
import Definitions.hex_23.hex_da.Def_OAIQ844VE008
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

local infixl:65 " +ₗ " => RealTerm.add

-- The shape of the following lemmas is used by a light-weight rule parser.
section

/-! ## Rational scaling
A compact path for literals and multiplications/divisions by them.
We do not aim to normalize arbitrary numerical expressions.
-/

namespace Scale

theorem int (n : Nat) : Scale ((n : ℤ):ℝ) 1 false n 1 := by simp [Scale, sgn]

theorem zeroLinear (z x : ℝ) (s : Bool) (d : Nat) (h : Scale z x s 0 d) : z = 0 := by
  unfold Scale at h
  rw [h]; cases s <;> simp [sgn]

end Scale

section Integer
variable (m n : ℤ)

theorem int_rules : (0 < (m : ℝ) → 1 ≤ (m : ℝ)) ∧ ((m : ℝ) < 0 → (m : ℝ) +ₗ 1 ≤ 0) := by
  constructor
  · exact_mod_cast (show 0 < m → 1 ≤ m by omega)
  · unfold RealTerm.add
    exact_mod_cast (show m < 0 → m + 1 ≤ 0 by omega)

end Integer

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

noncomputable section
section
namespace OAI.NumberTheory.Transcendence.Arith.Scl.Asym
open Filter Asymptotics

universe u v w

variable (b : Bool) (t : ℝ) (n : ℕ)

theorem intLt (a b : ℤ) (h : a < b) : (a : ℝ) < b ∧ RealTerm.add a 1 ≤ b := by
  refine ⟨by exact_mod_cast h, ?_⟩
  rw [RealTerm.add]
  exact_mod_cast (show a + 1 ≤ b by omega)

end OAI.NumberTheory.Transcendence.Arith.Scl.Asym
end
end

/-!
# Proof-producing linear solver interface

Compiles simplex oracle certificates into Lean proofs using Pack.
-/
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

@[reducible] noncomputable def ec27162_8072_1_375 :
    Real :=
  OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale (nat_lit 11258999068426233) ec27162_8072_1_276

@[reducible] noncomputable def ec27162_8072_1_379 :
    Real :=
  OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale (nat_lit 621) ec27162_8072_1_276

@[reducible] noncomputable def ec27162_8072_1_384 :
    Real :=
  OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale (nat_lit 1125899906842624) ec27162_8072_1_276

@[reducible] noncomputable def ec27162_8072_1_405 :
    Real :=
  OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale (nat_lit 226113) ec27162_8072_1_276

@[reducible] noncomputable def ec27162_8072_1_423 :
    Real :=
  OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale (nat_lit 1000000000) ec27162_8072_1_276

@[reducible] noncomputable def ec27162_8072_1_429 :
    Real :=
  OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale (nat_lit 281474976710656) ec27162_8072_1_276

@[reducible] noncomputable def ec27162_8072_1_439 :
    Real :=
  OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale (nat_lit 3381) ec27162_8072_1_276

@[reducible] noncomputable def ec27162_8072_1_441 :
    Real :=
  OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale (nat_lit 4528633) ec27162_8072_1_276

theorem ec27162_8072_1_463 :
    ∀ (b c : Real), @LT.lt.{0} Real Real.instLT ec27162_8072_1_384 b → @LE.le.{0} Real Real.instLE b c → @LT.lt.{0} Real Real.instLT ec27162_8072_1_384 c :=
  OAI.NumberTheory.Transcendence.Arith.Scl.chainSW ec27162_8072_1_384

@[reducible] noncomputable def ec27162_8072_1_595 :
    Real :=
  ec27162_8072_1_420 (Int.negOfNat (nat_lit 9999999990))

@[reducible] noncomputable def ec27162_8072_1_679 :
    Real → Real → Real :=
  ec27162_8072_1_150 (@instHMul.{0} Real (@Distrib.toMul.{0} Real ec27162_8072_1_43))

@[reducible] noncomputable def ec27162_8072_1_711 :
    Real → Real → Real :=
  ec27162_8072_1_140 (@instHAdd.{0} Real (@AddSemigroup.toAdd.{0} Real (@AddMonoid.toAddSemigroup.{0} Real Real.instAddMonoid)))

@[reducible] noncomputable def ec27162_8072_1_728 :
    Real → Real → Real :=
  ec27162_8072_1_140 (@instHAdd.{0} Real (@Distrib.toAdd.{0} Real ec27162_8072_1_43))

theorem ec27162_8072_1_774 :
    ∀ (H c : Real), @LT.lt.{0} Real Real.instLT (@OfNat.ofNat.{0} Real (nat_lit 0) (@Zero.toOfNat0.{0} Real Real.instZero)) (Real.exp (ec27162_8072_1_660 H c)) :=
  fun (H c : Real) ↦ Real.exp_pos (ec27162_8072_1_660 H c)

@[reducible] noncomputable def ec27162_8072_1_779 :
    Real :=
  ec27162_8072_1_635 (nat_lit 1)

@[reducible] noncomputable def ec27162_8072_1_837 :
    Real → Real → Real :=
  ec27162_8072_1_140 (@instHAdd.{0} Real (@Distrib.toAdd.{0} Real ec27162_8072_1_184))

@[reducible] noncomputable def ec27162_8072_1_900 :
    Real → Real → Real :=
  ec27162_8072_1_150 (@instHMul.{0} Real (@Distrib.toMul.{0} Real ec27162_8072_1_184))

@[reducible] noncomputable def ec27162_8072_1_904 :
    Real → Real → Real :=
  ec27162_8072_1_150 (@instHMul.{0} Real (@Distrib.toMul.{0} Real (@instDistribOfSemiring.{0} Real ec27162_8072_1_107)))

@[reducible] noncomputable def ec27162_8072_1_938 :
    Real → Real → Real :=
  fun (H c : Real) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale (nat_lit 4) (ec27162_8072_1_789 H c)

@[reducible] noncomputable def ec27162_8072_1_941 :
    Real :=
  ec27162_8072_1_112 (@One.toOfNat1.{0} Real (@AddMonoidWithOne.toOne.{0} Real ec27162_8072_1_300))

theorem ec27162_8072_1_988 :
    @Eq.{1} (Real → Real → Real) ec27162_8072_1_679 ec27162_8072_1_679 :=
  ec27162_8072_1_129 ec27162_8072_1_679

@[reducible] noncomputable def ec27162_8072_1_1043 :
    Real → Real → Real :=
  ec27162_8072_1_150 (@instHMul.{0} Real ec27162_8072_1_647)

theorem ec27162_8072_1_1078 :
    @Eq.{1} Real (ec27162_8072_1_106 (ec27162_8072_1_123 ec27162_8072_1_354 (Mathlib.Meta.NormNum.instAtLeastTwo (nat_lit 8)))) (ec27162_8072_1_106 (ec27162_8072_1_123 ec27162_8072_1_354 (Mathlib.Meta.NormNum.instAtLeastTwo (nat_lit 8)))) :=
  @Eq.refl.{1} Real (ec27162_8072_1_106 (ec27162_8072_1_123 ec27162_8072_1_354 (Mathlib.Meta.NormNum.instAtLeastTwo (nat_lit 8))))

@[reducible] noncomputable def ec27162_8072_1_1117 :
    Real :=
  ec27162_8072_1_112 (@One.toOfNat1.{0} Real (@AddMonoidWithOne.toOne.{0} Real ec27162_8072_1_770))

@[reducible] noncomputable def ec27162_8072_1_1158 :
    Real → Real → Real :=
  ec27162_8072_1_150 (@instHMul.{0} Real (@inferInstance.{1} (Mul.{0} Real) ec27162_8072_1_647))

@[reducible] noncomputable def ec27162_8072_1_1183 :
    Real :=
  ec27162_8072_1_106 (ec27162_8072_1_123 (@AddMonoidWithOne.toNatCast.{0} Real ec27162_8072_1_770) (Mathlib.Meta.NormNum.instAtLeastTwo (nat_lit 8)))

@[reducible] noncomputable def ec27162_8072_1_1203 :
    Real → Real :=
  ec27162_8072_1_837 ec27162_8072_1_568

@[reducible] noncomputable def ec27162_8072_1_1272 :
    Real → Real :=
  ec27162_8072_1_837 ec27162_8072_1_780

@[reducible] noncomputable def ec27162_8072_1_1279 :
    Real :=
  @Neg.neg.{0} Real (@NegZeroClass.toNeg.{0} Real (@SubNegZeroMonoid.toNegZeroClass.{0} Real (@SubtractionMonoid.toSubNegZeroMonoid.{0} Real (@SubtractionCommMonoid.toSubtractionMonoid.{0} Real (@AddCommGroup.toDivisionAddCommMonoid.{0} Real Real.instAddCommGroup))))) ec27162_8072_1_941

theorem ec27162_8072_1_1390 :
    @Eq.{1} Real ec27162_8072_1_276 (@HAdd.hAdd.{0, 0, 0} Real Real Real (@instHAdd.{0} Real (@Distrib.toAdd.{0} Real (@instDistribOfSemiring.{0} Real (@CommSemiring.toSemiring.{0} Real Real.instCommSemiring)))) (@Nat.rawCast.{0} Real (@AddCommMonoidWithOne.toAddMonoidWithOne.{0} Real (@NonAssocSemiring.toAddCommMonoidWithOne.{0} Real (@Semiring.toNonAssocSemiring.{0} Real (@CommSemiring.toSemiring.{0} Real Real.instCommSemiring)))) (nat_lit 1)) (@OfNat.ofNat.{0} Real (nat_lit 0) (@Zero.toOfNat0.{0} Real (@MulZeroClass.toZero.{0} Real (@instMulZeroClassOfSemiring.{0} Real (@CommSemiring.toSemiring.{0} Real Real.instCommSemiring)))))) :=
  @ec27162_8072_1_22 ec27162_8072_1_276 (nat_lit 1) (@ec27162_8072_1_315 ec27162_8072_1_276 (nat_lit 1) ec27162_8072_1_341)

@[reducible] noncomputable def ec27162_8072_1_1403 :
    Real → Real :=
  ec27162_8072_1_904 ec27162_8072_1_1125

theorem ec27162_8072_1_1443 :
    @Mathlib.Meta.NormNum.IsNat.{0} Real ec27162_8072_1_229 ec27162_8072_1_1117 (nat_lit 1) :=
  @ec27162_8072_1_315 ec27162_8072_1_1117 (nat_lit 1) ec27162_8072_1_341

@[reducible] noncomputable def ec27162_8072_1_1460 :
    Real :=
  ec27162_8072_1_1203 ec27162_8072_1_790

theorem ec27162_8072_1_1480 :
    ∀ {b₂ c₁ c₂ : Real}, @Eq.{1} Real (@HAdd.hAdd.{0, 0, 0} Real Real Real (@instHAdd.{0} Real (@Distrib.toAdd.{0} Real (@instDistribOfSemiring.{0} Real (@CommSemiring.toSemiring.{0} Real Real.instCommSemiring)))) ec27162_8072_1_595 ec27162_8072_1_563) c₁ → @Eq.{1} Real (@HAdd.hAdd.{0, 0, 0} Real Real Real (@instHAdd.{0} Real (@Distrib.toAdd.{0} Real (@instDistribOfSemiring.{0} Real (@CommSemiring.toSemiring.{0} Real Real.instCommSemiring)))) ec27162_8072_1_790 b₂) c₂ → @Eq.{1} Real (@HAdd.hAdd.{0, 0, 0} Real Real Real (@instHAdd.{0} Real (@Distrib.toAdd.{0} Real (@instDistribOfSemiring.{0} Real (@CommSemiring.toSemiring.{0} Real Real.instCommSemiring)))) (@HAdd.hAdd.{0, 0, 0} Real Real Real (@instHAdd.{0} Real (@Distrib.toAdd.{0} Real (@instDistribOfSemiring.{0} Real (@CommSemiring.toSemiring.{0} Real Real.instCommSemiring)))) ec27162_8072_1_595 ec27162_8072_1_790) (@HAdd.hAdd.{0, 0, 0} Real Real Real (@instHAdd.{0} Real (@Distrib.toAdd.{0} Real (@instDistribOfSemiring.{0} Real (@CommSemiring.toSemiring.{0} Real Real.instCommSemiring)))) ec27162_8072_1_563 b₂)) (@HAdd.hAdd.{0, 0, 0} Real Real Real (@instHAdd.{0} Real (@Distrib.toAdd.{0} Real (@instDistribOfSemiring.{0} Real (@CommSemiring.toSemiring.{0} Real Real.instCommSemiring)))) c₁ c₂) :=
  @Mathlib.Tactic.Ring.Common.add_pf_add_overlap.{0} Real Real.instCommSemiring ec27162_8072_1_595 ec27162_8072_1_790 ec27162_8072_1_563

@[reducible] noncomputable def ec27162_8072_1_1487 :
    Real → Real :=
  ec27162_8072_1_1043 ec27162_8072_1_1117

@[reducible] noncomputable def ec27162_8072_1_1501 :
    Real :=
  @Inv.inv.{0} Real (@InvOneClass.toInv.{0} Real ec27162_8072_1_888) ec27162_8072_1_1125

@[reducible] noncomputable def ec27162_8072_1_1514 :
    Real :=
  ec27162_8072_1_1272 ec27162_8072_1_790

@[reducible] noncomputable def ec27162_8072_1_1528 :
    Real :=
  ec27162_8072_1_837 ec27162_8072_1_779 ec27162_8072_1_790

@[reducible] noncomputable def ec27162_8072_1_1532 :
    Real → Real :=
  fun (B : Real) ↦ ec27162_8072_1_1487 B

@[reducible] noncomputable def ec27162_8072_1_1560 :
    Real → Real → Real :=
  fun (H B : Real) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale (nat_lit 10) (ec27162_8072_1_1526 H B)

@[reducible] noncomputable def ec27162_8072_1_1563 :
    Real → Real :=
  ec27162_8072_1_1043 ec27162_8072_1_1183

@[reducible] noncomputable def ec27162_8072_1_1577 :
    Real → Real :=
  ec27162_8072_1_150 (@instHMul.{0} Real (@Distrib.toMul.{0} Real (@instDistribOfSemiring.{0} Real (@Ring.toSemiring.{0} Real ec27162_8072_1_158)))) ec27162_8072_1_1183

@[reducible] noncomputable def ec27162_8072_1_1635 :
    Real :=
  ec27162_8072_1_48 (ec27162_8072_1_67 ec27162_8072_1_453 (@Nat.instAtLeastTwoHAddOfNat (ec27162_8072_1_285 (nat_lit 9999999988) ec27162_8072_1_230) (@instNeZeroNatHAdd_1 (nat_lit 9999999988) ec27162_8072_1_230 ec27162_8072_1_271)))

@[reducible] noncomputable def ec27162_8072_1_1638 :
    Real :=
  ec27162_8072_1_106 (ec27162_8072_1_123 ec27162_8072_1_453 (@Nat.instAtLeastTwoHAddOfNat (ec27162_8072_1_285 (nat_lit 8) ec27162_8072_1_230) (@instNeZeroNatHAdd_1 (nat_lit 8) ec27162_8072_1_230 ec27162_8072_1_271)))

@[reducible] noncomputable def ec27162_8072_1_1639 :
    Real → Real :=
  ec27162_8072_1_1158 ec27162_8072_1_1183

theorem ec27162_8072_1_1655 :
    @Mathlib.Meta.NormNum.IsNat.{0} Real ec27162_8072_1_229 ec27162_8072_1_1125 (nat_lit 10) :=
  @ec27162_8072_1_315 ec27162_8072_1_1125 (nat_lit 10) ec27162_8072_1_1078

theorem ec27162_8072_1_1700 :
    @Mathlib.Meta.NormNum.IsNat.{0} Real ec27162_8072_1_229 ec27162_8072_1_1183 (nat_lit 10) :=
  @ec27162_8072_1_315 ec27162_8072_1_1183 (nat_lit 10) ec27162_8072_1_1078

@[reducible] noncomputable def ec27162_8072_1_1795 :
    Real → Real :=
  fun (B : Real) ↦ ec27162_8072_1_987 ec27162_8072_1_1493 B

@[reducible] noncomputable def ec27162_8072_1_1834 :
    Real → Real :=
  ec27162_8072_1_679 ec27162_8072_1_1638

@[reducible] noncomputable def ec27162_8072_1_1838 :
    Real :=
  ec27162_8072_1_145 (@instHDiv.{0} Real (@DivInvMonoid.toDiv.{0} Real (@DivisionRing.toDivInvMonoid.{0} Real ec27162_8072_1_60))) ec27162_8072_1_1183 ec27162_8072_1_1125

@[reducible] noncomputable def ec27162_8072_1_1900 :
    Real → Real → Real :=
  fun (B : Real) ↦ ec27162_8072_1_1113 (ec27162_8072_1_1532 B)

@[reducible] noncomputable def ec27162_8072_1_1970 :
    Real :=
  ec27162_8072_1_904 ec27162_8072_1_1128 ec27162_8072_1_1279

theorem ec27162_8072_1_2015 :
    ∀ {b b' c : Real}, @Eq.{1} Real ec27162_8072_1_1183 ec27162_8072_1_1514 → @Eq.{1} Real b b' → @Eq.{1} Real (@HMul.hMul.{0, 0, 0} Real Real Real (@instHMul.{0} Real (@Distrib.toMul.{0} Real (@instDistribOfSemiring.{0} Real (@CommSemiring.toSemiring.{0} Real Real.instCommSemiring)))) ec27162_8072_1_1514 b') c → @Eq.{1} Real (@HMul.hMul.{0, 0, 0} Real Real Real (@instHMul.{0} Real (@Distrib.toMul.{0} Real (@instDistribOfSemiring.{0} Real (@CommSemiring.toSemiring.{0} Real Real.instCommSemiring)))) ec27162_8072_1_1183 b) c :=
  @ec27162_8072_1_95 ec27162_8072_1_1183 ec27162_8072_1_1514

theorem ec27162_8072_1_2035 :
    ∀ {b : Real}, @LT.lt.{0} Real (@Preorder.toLT.{0} Real (@PartialOrder.toPreorder.{0} Real Real.partialOrder)) ec27162_8072_1_1970 (@OfNat.ofNat.{0} Real (nat_lit 0) (@Zero.toOfNat0.{0} Real (@MulZeroClass.toZero.{0} Real (@instMulZeroClassOfSemiring.{0} Real Real.semiring)))) → @LT.lt.{0} Real (@Preorder.toLT.{0} Real (@PartialOrder.toPreorder.{0} Real Real.partialOrder)) b (@OfNat.ofNat.{0} Real (nat_lit 0) (@Zero.toOfNat0.{0} Real (@MulZeroClass.toZero.{0} Real (@instMulZeroClassOfSemiring.{0} Real Real.semiring)))) → @LT.lt.{0} Real (@Preorder.toLT.{0} Real (@PartialOrder.toPreorder.{0} Real Real.partialOrder)) (@HAdd.hAdd.{0, 0, 0} Real Real Real (@instHAdd.{0} Real (@Distrib.toAdd.{0} Real (@instDistribOfSemiring.{0} Real Real.semiring))) ec27162_8072_1_1970 b) (@OfNat.ofNat.{0} Real (nat_lit 0) (@Zero.toOfNat0.{0} Real (@MulZeroClass.toZero.{0} Real (@instMulZeroClassOfSemiring.{0} Real Real.semiring)))) :=
  @Mathlib.Tactic.Linarith.add_neg.{0} Real Real.semiring Real.partialOrder Real.instIsStrictOrderedRing ec27162_8072_1_1970

@[reducible] noncomputable def ec27162_8072_1_2099 :
    Real → Real :=
  ec27162_8072_1_728 ec27162_8072_1_1970

@[reducible] noncomputable def ec27162_8072_1_2211 :
    Real :=
  ec27162_8072_1_679 ec27162_8072_1_1635 ec27162_8072_1_1279

@[reducible] noncomputable def ec27162_8072_1_2308 :
    Real → Real :=
  ec27162_8072_1_711 ec27162_8072_1_2211

theorem ec27162_8072_1_2932 :
    ∀ (B : Real), @Eq.{1} Real (@HMul.hMul.{0, 0, 0} Real Real Real (@instHMul.{0} Real (@Distrib.toMul.{0} Real (@instDistribOfSemiring.{0} Real (@CommSemiring.toSemiring.{0} Real (@Semifield.toCommSemiring.{0} Real (@Field.toSemifield.{0} Real Real.instField)))))) ec27162_8072_1_1183 (@HDiv.hDiv.{0, 0, 0} Real Real Real (@instHDiv.{0} Real (@DivInvMonoid.toDiv.{0} Real (@DivisionRing.toDivInvMonoid.{0} Real (@Field.toDivisionRing.{0} Real Real.instField)))) B ec27162_8072_1_1125)) (ec27162_8072_1_1532 B) :=
  fun (B : Real) ↦ @Mathlib.Tactic.CancelDenoms.div_subst.{0} Real Real.instField ec27162_8072_1_1117 ec27162_8072_1_1183 ec27162_8072_1_1183 B ec27162_8072_1_1125 (ec27162_8072_1_1532 B) (@rfl.{1} Real (ec27162_8072_1_1158 ec27162_8072_1_1117 B)) (@Mathlib.Meta.NormNum.isNat_eq_true.{0} Real (@Mathlib.Meta.NormNum.instAddMonoidWithOne'.{0} Real ec27162_8072_1_282) ec27162_8072_1_1838 ec27162_8072_1_1117 (nat_lit 1) (@ec27162_8072_1_456 ec27162_8072_1_1838 (nat_lit 1) (@Mathlib.Meta.NormNum.isNNRat_div.{0} Real ec27162_8072_1_163 ec27162_8072_1_1183 ec27162_8072_1_1125 (nat_lit 1) (nat_lit 1) (@ec27162_8072_1_506 (ec27162_8072_1_150 (@instHMul.{0} Real (@Distrib.toMul.{0} Real (@instDistribOfSemiring.{0} Real ec27162_8072_1_282))) ec27162_8072_1_1183 ec27162_8072_1_1501) (nat_lit 1) (@ec27162_8072_1_456 (ec27162_8072_1_679 ec27162_8072_1_1183 ec27162_8072_1_1501) (nat_lit 1) (@Mathlib.Meta.NormNum.isNNRat_mul.{0} Real ec27162_8072_1_282 ec27162_8072_1_679 ec27162_8072_1_1183 ec27162_8072_1_1501 (nat_lit 10) (nat_lit 1) (nat_lit 1) (nat_lit 1) (nat_lit 10) (nat_lit 1) (nat_lit 10) ec27162_8072_1_988 (@ec27162_8072_1_506 ec27162_8072_1_1183 (nat_lit 10) ec27162_8072_1_1700) (@Mathlib.Meta.NormNum.isNNRat_inv_pos.{0} Real ec27162_8072_1_163 (@FloorSemiring.instCharZero.{0} Real Real.semiring Real.partialOrder ec27162_8072_1_181) ec27162_8072_1_1125 (nat_lit 9) (nat_lit 1) (@ec27162_8072_1_506 ec27162_8072_1_1125 (nat_lit 10) ec27162_8072_1_1655)) (@Eq.refl.{1} Nat (Nat.mul (nat_lit 10) (nat_lit 1))) ec27162_8072_1_125))))) ec27162_8072_1_1443) (@Mathlib.Meta.NormNum.isNat_eq_true.{0} Real ec27162_8072_1_229 (ec27162_8072_1_1487 ec27162_8072_1_1183) ec27162_8072_1_1183 (nat_lit 10) (@Mathlib.Meta.NormNum.isNat_mul.{0} Real Real.semiring ec27162_8072_1_679 ec27162_8072_1_1117 ec27162_8072_1_1183 (nat_lit 1) (nat_lit 10) (nat_lit 10) ec27162_8072_1_988 ec27162_8072_1_1443 ec27162_8072_1_1700 ec27162_8072_1_125) ec27162_8072_1_1700)

@[reducible] noncomputable def ec27162_8072_1_3471 :
    Real → Real → Real :=
  fun (H B : Real) ↦ ec27162_8072_1_1486 H B

@[reducible] noncomputable def ec27162_8072_1_3505 :
    Real → Real → Real :=
  fun (H B : Real) ↦ ec27162_8072_1_1527 H B

@[reducible] noncomputable def ec27162_8072_1_3536 :
    Real → Real → Real :=
  fun (H B : Real) ↦ ec27162_8072_1_1560 H B

@[reducible] noncomputable def ec27162_8072_1_3571 :
    Real → Real → Real :=
  fun (H c : Real) ↦ ec27162_8072_1_938 H c

@[reducible] noncomputable def ec27162_8072_1_3574 :
    Real → Real → Real :=
  fun (H B : Real) ↦ ec27162_8072_1_2068 H B

@[reducible] noncomputable def ec27162_8072_1_3578 :
    Real → Real → Real :=
  fun (H B : Real) ↦ ec27162_8072_1_1535 H B

theorem ec27162_8072_1_3612 :
    ∀ (H c : Real), @LT.lt.{0} Real Real.instLT (@OfNat.ofNat.{0} Real (nat_lit 0) (@Zero.toOfNat0.{0} Real Real.instZero)) (Real.exp (ec27162_8072_1_660 H c)) :=
  fun (H c : Real) ↦ ec27162_8072_1_774 H c

@[reducible] noncomputable def ec27162_8072_1_3620 :
    Real → Real → Real :=
  fun (H c : Real) ↦ ec27162_8072_1_793 H c

@[reducible] noncomputable def ec27162_8072_1_3632 :
    Real → Real → Real :=
  fun (H B : Real) ↦ ec27162_8072_1_1786 H B

@[reducible] noncomputable def ec27162_8072_1_3732 :
    Real → Real → Real :=
  fun (H B : Real) ↦ ec27162_8072_1_3536 H B

@[reducible] noncomputable def ec27162_8072_1_3760 :
    Real → Real → Real :=
  fun (H B : Real) ↦ ec27162_8072_1_3574 H B

@[reducible] noncomputable def ec27162_8072_1_3773 :
    Real → Real → Real :=
  fun (H c : Real) ↦ ec27162_8072_1_3571 H c

@[reducible] noncomputable def ec27162_8072_1_3786 :
    Real → Real → Real :=
  fun (H B : Real) ↦ ec27162_8072_1_3471 H B

@[reducible] noncomputable def ec27162_8072_1_3809 :
    Real → Real → Real :=
  fun (H B : Real) ↦ ec27162_8072_1_3578 H B

@[reducible] noncomputable def ec27162_8072_1_3850 :
    Real → Real → Real :=
  fun (H c : Real) ↦ ec27162_8072_1_3620 H c

@[reducible] noncomputable def ec27162_8072_1_3862 :
    Real → Real → Real :=
  fun (H B : Real) ↦ ec27162_8072_1_3632 H B

@[reducible] noncomputable def ec27162_8072_1_3881 :
    Real → Real → Real :=
  fun (H B : Real) ↦ ec27162_8072_1_3505 H B

theorem ec27162_8072_1_3882 :
    ∀ (H c : Real), @LT.lt.{0} Real Real.instLT (@OfNat.ofNat.{0} Real (nat_lit 0) (@Zero.toOfNat0.{0} Real Real.instZero)) (Real.exp (ec27162_8072_1_660 H c)) :=
  fun (H c : Real) ↦ ec27162_8072_1_3612 H c

@[reducible] noncomputable def ec27162_8072_1_3960 :
    Real → Real → Real :=
  fun (H B : Real) ↦ ec27162_8072_1_3786 H B

@[reducible] noncomputable def ec27162_8072_1_3967 :
    Real → Real → Real :=
  fun (H c : Real) ↦ ec27162_8072_1_3773 H c

@[reducible] noncomputable def ec27162_8072_1_3976 :
    Real → Real → Real :=
  fun (H B : Real) ↦ ec27162_8072_1_3732 H B

@[reducible] noncomputable def ec27162_8072_1_3996 :
    Real → Real :=
  fun (T : Real) ↦ ec27162_8072_1_987 T ec27162_8072_1_276

@[reducible] noncomputable def ec27162_8072_1_4038 :
    Real → Real → Real :=
  fun (H B : Real) ↦ ec27162_8072_1_3760 H B

@[reducible] noncomputable def ec27162_8072_1_4048 :
    Real → Real → Real :=
  fun (H B : Real) ↦ ec27162_8072_1_3809 H B

@[reducible] noncomputable def ec27162_8072_1_4056 :
    Real → Real :=
  fun (T : Real) ↦ ec27162_8072_1_342 T ec27162_8072_1_276

@[reducible] noncomputable def ec27162_8072_1_4058 :
    Real → Real → Real :=
  fun (H B : Real) ↦ ec27162_8072_1_3881 H B

@[reducible] noncomputable def ec27162_8072_1_4074 :
    Real → Real → Real :=
  fun (H c : Real) ↦ ec27162_8072_1_3850 H c

@[reducible] noncomputable def ec27162_8072_1_4094 :
    Real → Real → Real :=
  fun (H B : Real) ↦ ec27162_8072_1_3862 H B

theorem ec27162_8072_1_4106 :
    ∀ (H c : Real), @LT.lt.{0} Real Real.instLT (@OfNat.ofNat.{0} Real (nat_lit 0) (@Zero.toOfNat0.{0} Real Real.instZero)) (Real.exp (ec27162_8072_1_660 H c)) :=
  fun (H c : Real) ↦ ec27162_8072_1_3882 H c

@[reducible] noncomputable def ec27162_8072_1_4130 :
    Real → Real :=
  fun (T : Real) ↦ ec27162_8072_1_1834 (ec27162_8072_1_3996 T)

@[reducible] noncomputable def ec27162_8072_1_4133 :
    Real → Real → Real :=
  fun (B T : Real) ↦ ec27162_8072_1_291 T (ec27162_8072_1_1030 B)

theorem ec27162_8072_1_4137 :
    ∀ (H T : Real), @LT.lt.{0} Real Real.instLT (@OfNat.ofNat.{0} Real (nat_lit 0) (@Zero.toOfNat0.{0} Real Real.instZero)) (Real.exp (ec27162_8072_1_4053 H T)) :=
  fun (H T : Real) ↦ Real.exp_pos (ec27162_8072_1_4053 H T)

@[reducible] noncomputable def ec27162_8072_1_4145 :
    Real → Real → Real :=
  fun (B T : Real) ↦ ec27162_8072_1_1900 B (ec27162_8072_1_1563 T)

@[reducible] noncomputable def ec27162_8072_1_4153 :
    Real → Real :=
  fun (T : Real) ↦ ec27162_8072_1_1403 (ec27162_8072_1_3996 T)

@[reducible] noncomputable def ec27162_8072_1_4158 :
    Real → Real :=
  fun (T : Real) ↦ ec27162_8072_1_2099 (ec27162_8072_1_4153 T)

@[reducible] noncomputable def ec27162_8072_1_4184 :
    Real → Real → Real → Real :=
  fun (H T : Real) ↦ ec27162_8072_1_342 (ec27162_8072_1_4134 H T)

@[reducible] noncomputable def ec27162_8072_1_4186 :
    Real → Real :=
  fun (T : Real) ↦ ec27162_8072_1_2308 (ec27162_8072_1_4130 T)

@[reducible] noncomputable def ec27162_8072_1_4193 :
    Real → Real → Real → Real :=
  fun (H B T : Real) ↦ ec27162_8072_1_342 (ec27162_8072_1_4133 B T) H

@[reducible] noncomputable def ec27162_8072_1_4204 :
    Real → Real → Real → Real :=
  fun (H B T : Real) ↦ Real.exp (ec27162_8072_1_4193 H B T)

@[reducible] noncomputable def ec27162_8072_1_4218 :
    Real → Real → Real :=
  fun (B T : Real) ↦ ec27162_8072_1_711 (ec27162_8072_1_4186 T) (ec27162_8072_1_1795 B)

@[reducible] noncomputable def ec27162_8072_1_4238 :
    Real → Real → Real → Real :=
  fun (H B T : Real) ↦ ec27162_8072_1_449 (ec27162_8072_1_4204 H B T) ec27162_8072_1_1124

@[reducible] noncomputable def ec27162_8072_1_4252 :
    Real → Real → Real :=
  fun (B T : Real) ↦ ec27162_8072_1_711 (ec27162_8072_1_4218 B T) (ec27162_8072_1_4145 B T)

@[reducible] noncomputable def ec27162_8072_1_4383 :
    Real → Real → Real :=
  fun (B T : Real) ↦ ec27162_8072_1_4133 B T

@[reducible] noncomputable def ec27162_8072_1_4387 :
    Real → Real → Real :=
  fun (H T : Real) ↦ ec27162_8072_1_4053 H T

@[reducible] noncomputable def ec27162_8072_1_4391 :
    Real → Real → Real :=
  fun (H B : Real) ↦ ec27162_8072_1_3976 H B

@[reducible] noncomputable def ec27162_8072_1_4412 :
    Real → Real → Real :=
  fun (H B : Real) ↦ ec27162_8072_1_4073 H B

theorem ec27162_8072_1_4414 :
    ∀ (H T : Real), @LT.lt.{0} Real Real.instLT (@OfNat.ofNat.{0} Real (nat_lit 0) (@Zero.toOfNat0.{0} Real Real.instZero)) (Real.exp (ec27162_8072_1_4053 H T)) :=
  fun (H T : Real) ↦ ec27162_8072_1_4137 H T

@[reducible] noncomputable def ec27162_8072_1_4436 :
    Real → Real → Real :=
  fun (H c : Real) ↦ ec27162_8072_1_4074 H c

@[reducible] noncomputable def ec27162_8072_1_4442 :
    Real → Real → Real → Real :=
  fun (H T : Real) ↦ ec27162_8072_1_4184 H T

@[reducible] noncomputable def ec27162_8072_1_4447 :
    Real → Real → Real :=
  fun (H c : Real) ↦ ec27162_8072_1_3957 H c

theorem ec27162_8072_1_4459 :
    ∀ (H c : Real), @LT.lt.{0} Real Real.instLT (@OfNat.ofNat.{0} Real (nat_lit 0) (@Zero.toOfNat0.{0} Real Real.instZero)) (Real.exp (ec27162_8072_1_660 H c)) :=
  fun (H c : Real) ↦ ec27162_8072_1_4106 H c

@[reducible] noncomputable def ec27162_8072_1_4483 :
    Real → Real → Real :=
  fun (H B : Real) ↦ ec27162_8072_1_3960 H B

@[reducible] noncomputable def ec27162_8072_1_4492 :
    Real → Real → Real :=
  fun (H B : Real) ↦ ec27162_8072_1_4094 H B

@[reducible] noncomputable def ec27162_8072_1_4522 :
    Real → Real → Real :=
  fun (H B : Real) ↦ ec27162_8072_1_4038 H B

@[reducible] noncomputable def ec27162_8072_1_4531 :
    Real → Real → Real :=
  fun (H B : Real) ↦ ec27162_8072_1_4058 H B

@[reducible] noncomputable def ec27162_8072_1_4536 :
    Real → Real → Real :=
  fun (H B : Real) ↦ ec27162_8072_1_4048 H B

@[reducible] noncomputable def ec27162_8072_1_4552 :
    Real → Real → Real :=
  fun (H c : Real) ↦ ec27162_8072_1_3967 H c

@[reducible] noncomputable def ec27162_8072_1_4567 :
    Real → Real → Real → Real :=
  fun (H B T : Real) ↦ ec27162_8072_1_4204 H B T

@[reducible] noncomputable def ec27162_8072_1_4570 :
    Real → Real → Real → Real :=
  fun (H B T : Real) ↦ ec27162_8072_1_4238 H B T

@[reducible] noncomputable def ec27162_8072_1_4726 :
    Real → Real → Real → Real :=
  fun (H T : Real) ↦ ec27162_8072_1_4442 H T

@[reducible] noncomputable def ec27162_8072_1_4728 :
    Real → Real → Real :=
  fun (H B : Real) ↦ ec27162_8072_1_4412 H B

@[reducible] noncomputable def ec27162_8072_1_4739 :
    Real → Real → Real :=
  fun (H B : Real) ↦ ec27162_8072_1_4522 H B

@[reducible] noncomputable def ec27162_8072_1_4752 :
    Real → Real → Real :=
  fun (H B : Real) ↦ ec27162_8072_1_4483 H B

@[reducible] noncomputable def ec27162_8072_1_4753 :
    Real → Real → Real :=
  fun (H B : Real) ↦ ec27162_8072_1_4536 H B

theorem ec27162_8072_1_4759 :
    ∀ (H c : Real), @LT.lt.{0} Real Real.instLT (@OfNat.ofNat.{0} Real (nat_lit 0) (@Zero.toOfNat0.{0} Real Real.instZero)) (Real.exp (ec27162_8072_1_660 H c)) :=
  fun (H c : Real) ↦ ec27162_8072_1_4459 H c

@[reducible] noncomputable def ec27162_8072_1_4768 :
    Real → Real → Real :=
  fun (H c : Real) ↦ ec27162_8072_1_4447 H c

@[reducible] noncomputable def ec27162_8072_1_4770 :
    Real → Real → Real :=
  fun (H B : Real) ↦ ec27162_8072_1_4391 H B

theorem ec27162_8072_1_4771 :
    ∀ (H T : Real), @LT.lt.{0} Real Real.instLT (@OfNat.ofNat.{0} Real (nat_lit 0) (@Zero.toOfNat0.{0} Real Real.instZero)) (Real.exp (ec27162_8072_1_4053 H T)) :=
  fun (H T : Real) ↦ ec27162_8072_1_4414 H T

@[reducible] noncomputable def ec27162_8072_1_4790 :
    Real → Real → Real :=
  fun (H B : Real) ↦ ec27162_8072_1_4531 H B

@[reducible] noncomputable def ec27162_8072_1_4837 :
    Real → Real → Real :=
  fun (H c : Real) ↦ ec27162_8072_1_4552 H c

@[reducible] noncomputable def ec27162_8072_1_4841 :
    Real → Real → Real :=
  fun (H B : Real) ↦ ec27162_8072_1_4492 H B

@[reducible] noncomputable def ec27162_8072_1_4845 :
    Real → Real → Real :=
  fun (H c : Real) ↦ ec27162_8072_1_4436 H c

@[reducible] noncomputable def ec27162_8072_1_4850 :
    Real → Real → Real :=
  fun (H T : Real) ↦ ec27162_8072_1_4387 H T

@[reducible] noncomputable def ec27162_8072_1_4852 :
    Real → Real → Real :=
  fun (B T : Real) ↦ ec27162_8072_1_4383 B T

@[reducible] noncomputable def ec27162_8072_1_4877 :
    Real → Real → Real → Real :=
  fun (H B T : Real) ↦ ec27162_8072_1_4567 H B T

@[reducible] noncomputable def ec27162_8072_1_4881 :
    Real → Real → Real → Real :=
  fun (H B T : Real) ↦ ec27162_8072_1_4570 H B T

@[reducible] noncomputable def ec27162_8072_1_4999 :
    Real → Real → Real :=
  fun (H B : Real) ↦ ec27162_8072_1_4752 H B

@[reducible] noncomputable def ec27162_8072_1_5006 :
    Real → Real → Real :=
  fun (H B : Real) ↦ ec27162_8072_1_4770 H B

@[reducible] noncomputable def ec27162_8072_1_5012 :
    Real → Real → Real :=
  fun (H B : Real) ↦ ec27162_8072_1_4728 H B

theorem ec27162_8072_1_5017 :
    ∀ (H c : Real), @LT.lt.{0} Real Real.instLT (@OfNat.ofNat.{0} Real (nat_lit 0) (@Zero.toOfNat0.{0} Real Real.instZero)) (Real.exp (ec27162_8072_1_660 H c)) :=
  fun (H c : Real) ↦ ec27162_8072_1_4759 H c

theorem ec27162_8072_1_5026 :
    ∀ (H T : Real), @LT.lt.{0} Real Real.instLT (@OfNat.ofNat.{0} Real (nat_lit 0) (@Zero.toOfNat0.{0} Real Real.instZero)) (Real.exp (ec27162_8072_1_4053 H T)) :=
  fun (H T : Real) ↦ ec27162_8072_1_4771 H T

@[reducible] noncomputable def ec27162_8072_1_5030 :
    Real → Real → Real :=
  fun (H B : Real) ↦ ec27162_8072_1_4739 H B

@[reducible] noncomputable def ec27162_8072_1_5041 :
    Real → Real → Real :=
  fun (H B : Real) ↦ ec27162_8072_1_4753 H B

@[reducible] noncomputable def ec27162_8072_1_5047 :
    Real → Real → Real :=
  fun (H B : Real) ↦ ec27162_8072_1_4841 H B

@[reducible] noncomputable def ec27162_8072_1_5070 :
    Real → Real → Real :=
  fun (H B : Real) ↦ ec27162_8072_1_4790 H B

@[reducible] noncomputable def ec27162_8072_1_5072 :
    Real → Real → Real :=
  fun (H c : Real) ↦ ec27162_8072_1_4768 H c

@[reducible] noncomputable def ec27162_8072_1_5085 :
    Real → Real → Real → Real :=
  fun (H T : Real) ↦ ec27162_8072_1_4726 H T

@[reducible] noncomputable def ec27162_8072_1_5087 :
    Real → Real → Real :=
  fun (H T : Real) ↦ ec27162_8072_1_4850 H T

@[reducible] noncomputable def ec27162_8072_1_5112 :
    Real → Real → Real :=
  fun (H c : Real) ↦ ec27162_8072_1_4837 H c

@[reducible] noncomputable def ec27162_8072_1_5117 :
    Real → Real → Real :=
  fun (H c : Real) ↦ ec27162_8072_1_4845 H c

@[reducible] noncomputable def ec27162_8072_1_5123 :
    Real → Real → Real :=
  fun (B T : Real) ↦ ec27162_8072_1_4852 B T

@[reducible] noncomputable def ec27162_8072_1_5176 :
    Real → Real → Real → Real :=
  fun (H B T : Real) ↦ ec27162_8072_1_4877 H B T

@[reducible] noncomputable def ec27162_8072_1_5179 :
    Real → Real → Real → Real :=
  fun (H B T : Real) ↦ ec27162_8072_1_4881 H B T

@[reducible] noncomputable def ec27162_8072_1_5307 :
    Real → Real → Real :=
  fun (H B : Real) ↦ ec27162_8072_1_5006 H B

@[reducible] noncomputable def ec27162_8072_1_5308 :
    Real → Real → Real :=
  fun (H B : Real) ↦ ec27162_8072_1_5012 H B

@[reducible] noncomputable def ec27162_8072_1_5319 :
    Real → Real → Real :=
  fun (H T : Real) ↦ ec27162_8072_1_5087 H T

@[reducible] noncomputable def ec27162_8072_1_5326 :
    Real → Real → Real :=
  fun (H B : Real) ↦ ec27162_8072_1_4999 H B

@[reducible] noncomputable def ec27162_8072_1_5327 :
    Real → Real → Real :=
  fun (H c : Real) ↦ ec27162_8072_1_5117 H c

@[reducible] noncomputable def ec27162_8072_1_5328 :
    Real → Real → Real → Real :=
  fun (H T : Real) ↦ ec27162_8072_1_5085 H T

theorem ec27162_8072_1_5361 :
    ∀ (H c : Real), @LT.lt.{0} Real Real.instLT (@OfNat.ofNat.{0} Real (nat_lit 0) (@Zero.toOfNat0.{0} Real Real.instZero)) (Real.exp (ec27162_8072_1_660 H c)) :=
  fun (H c : Real) ↦ ec27162_8072_1_5017 H c

@[reducible] noncomputable def ec27162_8072_1_5366 :
    Real → Real → Real :=
  fun (H B : Real) ↦ ec27162_8072_1_5070 H B

@[reducible] noncomputable def ec27162_8072_1_5368 :
    Real → Real → Real :=
  fun (H B : Real) ↦ ec27162_8072_1_5030 H B

@[reducible] noncomputable def ec27162_8072_1_5373 :
    Real → Real → Real :=
  fun (H B : Real) ↦ ec27162_8072_1_5047 H B

@[reducible] noncomputable def ec27162_8072_1_5402 :
    Real → Real → Real :=
  fun (H c : Real) ↦ ec27162_8072_1_5112 H c

@[reducible] noncomputable def ec27162_8072_1_5406 :
    Real → Real → Real :=
  fun (H c : Real) ↦ ec27162_8072_1_5072 H c

@[reducible] noncomputable def ec27162_8072_1_5421 :
    Real → Real → Real :=
  fun (B T : Real) ↦ ec27162_8072_1_5123 B T

theorem ec27162_8072_1_5447 :
    ∀ (H T : Real), @LT.lt.{0} Real Real.instLT (@OfNat.ofNat.{0} Real (nat_lit 0) (@Zero.toOfNat0.{0} Real Real.instZero)) (Real.exp (ec27162_8072_1_4053 H T)) :=
  fun (H T : Real) ↦ ec27162_8072_1_5026 H T

@[reducible] noncomputable def ec27162_8072_1_5450 :
    Real → Real → Real :=
  fun (H B : Real) ↦ ec27162_8072_1_5041 H B

@[reducible] noncomputable def ec27162_8072_1_5487 :
    Real → Real → Real → Real :=
  fun (H B T : Real) ↦ ec27162_8072_1_5176 H B T

@[reducible] noncomputable def ec27162_8072_1_5490 :
    Real → Real → Real → Real :=
  fun (H B T : Real) ↦ ec27162_8072_1_5179 H B T

@[reducible] noncomputable def ec27162_8072_1_5611 :
    Real → Real → Real :=
  fun (H c : Real) ↦ ec27162_8072_1_5327 H c

@[reducible] noncomputable def ec27162_8072_1_5612 :
    Real → Real → Real → Real :=
  fun (H T : Real) ↦ ec27162_8072_1_5328 H T

@[reducible] noncomputable def ec27162_8072_1_5615 :
    Real → Real → Real :=
  fun (H B : Real) ↦ ec27162_8072_1_5368 H B

@[reducible] noncomputable def ec27162_8072_1_5642 :
    Real → Real → Real :=
  fun (B T : Real) ↦ ec27162_8072_1_5421 B T

@[reducible] noncomputable def ec27162_8072_1_5644 :
    Real → Real → Real :=
  fun (H B : Real) ↦ ec27162_8072_1_5366 H B

@[reducible] noncomputable def ec27162_8072_1_5657 :
    Real → Real → Real :=
  fun (H c : Real) ↦ ec27162_8072_1_5402 H c

@[reducible] noncomputable def ec27162_8072_1_5660 :
    Real → Real → Real :=
  fun (H B : Real) ↦ ec27162_8072_1_5373 H B

@[reducible] noncomputable def ec27162_8072_1_5668 :
    Real → Real → Real :=
  fun (H T : Real) ↦ ec27162_8072_1_5319 H T

@[reducible] noncomputable def ec27162_8072_1_5679 :
    Real → Real → Real :=
  fun (H B : Real) ↦ ec27162_8072_1_5307 H B

theorem ec27162_8072_1_5680 :
    ∀ (H T : Real), @LT.lt.{0} Real Real.instLT (@OfNat.ofNat.{0} Real (nat_lit 0) (@Zero.toOfNat0.{0} Real Real.instZero)) (Real.exp (ec27162_8072_1_4053 H T)) :=
  fun (H T : Real) ↦ ec27162_8072_1_5447 H T

@[reducible] noncomputable def ec27162_8072_1_5696 :
    Real → Real → Real :=
  fun (H c : Real) ↦ ec27162_8072_1_5406 H c

theorem ec27162_8072_1_5730 :
    ∀ (H c : Real), @LT.lt.{0} Real Real.instLT (@OfNat.ofNat.{0} Real (nat_lit 0) (@Zero.toOfNat0.{0} Real Real.instZero)) (Real.exp (ec27162_8072_1_660 H c)) :=
  fun (H c : Real) ↦ ec27162_8072_1_5361 H c

@[reducible] noncomputable def ec27162_8072_1_5733 :
    Real → Real → Real :=
  fun (H B : Real) ↦ ec27162_8072_1_5450 H B

@[reducible] noncomputable def ec27162_8072_1_5767 :
    Real → Real → Real :=
  fun (H B : Real) ↦ ec27162_8072_1_5308 H B

@[reducible] noncomputable def ec27162_8072_1_5783 :
    Real → Real → Real :=
  fun (H B : Real) ↦ ec27162_8072_1_5326 H B

@[reducible] noncomputable def ec27162_8072_1_5794 :
    Real → Real → Real → Real :=
  fun (H B T : Real) ↦ ec27162_8072_1_5487 H B T

@[reducible] noncomputable def ec27162_8072_1_5796 :
    Real → Real → Real → Real :=
  fun (H B T : Real) ↦ ec27162_8072_1_5490 H B T

@[reducible] noncomputable def ec27162_8072_1_5910 :
    Real → Real → Real :=
  fun (H B : Real) ↦ ec27162_8072_1_5767 H B

@[reducible] noncomputable def ec27162_8072_1_5917 :
    Real → Real → Real :=
  fun (H T : Real) ↦ ec27162_8072_1_5668 H T

@[reducible] noncomputable def ec27162_8072_1_5923 :
    Real → Real → Real :=
  fun (H B : Real) ↦ ec27162_8072_1_5733 H B

@[reducible] noncomputable def ec27162_8072_1_5924 :
    Real → Real → Real :=
  fun (H c : Real) ↦ ec27162_8072_1_5657 H c

@[reducible] noncomputable def ec27162_8072_1_5925 :
    Real → Real → Real :=
  fun (H B : Real) ↦ ec27162_8072_1_5679 H B

@[reducible] noncomputable def ec27162_8072_1_5928 :
    Real → Real → Real :=
  fun (H c : Real) ↦ ec27162_8072_1_5611 H c

@[reducible] noncomputable def ec27162_8072_1_5934 :
    Real → Real → Real :=
  fun (H c : Real) ↦ ec27162_8072_1_5696 H c

@[reducible] noncomputable def ec27162_8072_1_6010 :
    Real → Real → Real :=
  fun (B T : Real) ↦ ec27162_8072_1_5642 B T

@[reducible] noncomputable def ec27162_8072_1_6109 :
    Real → Real → Real :=
  fun (H B : Real) ↦ ec27162_8072_1_5660 H B

@[reducible] noncomputable def ec27162_8072_1_6146 :
    Real → Real → Real → Real :=
  fun (H B T : Real) ↦ ec27162_8072_1_5794 H B T

@[reducible] noncomputable def ec27162_8072_1_6258 :
    Real → Real → Real :=
  fun (H B : Real) ↦ ec27162_8072_1_6109 H B

@[reducible] noncomputable def ec27162_8072_1_6308 :
    Real → Real → Real :=
  fun (B T : Real) ↦ ec27162_8072_1_6010 B T

@[reducible] noncomputable def ec27162_8072_1_6343 :
    Real → Real → Real → Real :=
  fun (H B T : Real) ↦ ec27162_8072_1_6146 H B T

@[reducible] noncomputable def ec27162_8072_1_6492 :
    Real → Real → Real :=
  fun (B T : Real) ↦ ec27162_8072_1_6308 B T

@[reducible] noncomputable def ec27162_8072_1_6525 :
    Real → Real → Real :=
  fun (H B : Real) ↦ ec27162_8072_1_6258 H B

@[reducible] noncomputable def ec27162_8072_1_6537 :
    Real → Real → Real → Real :=
  fun (H B T : Real) ↦ ec27162_8072_1_6343 H B T

@[reducible] noncomputable def ec27162_8072_1_6596 :
    Real → Real → Real :=
  fun (B T : Real) ↦ ec27162_8072_1_6492 B T

@[reducible] noncomputable def ec27162_8072_1_6644 :
    Real → Real → Real :=
  fun (H B : Real) ↦ ec27162_8072_1_6525 H B

@[reducible] noncomputable def ec27162_8072_1_6728 :
    Real → Real → Real → Real :=
  fun (H B T : Real) ↦ ec27162_8072_1_6537 H B T

@[reducible] noncomputable def ec27162_8072_1_6798 :
    Real → Real → Real :=
  fun (H B : Real) ↦ ec27162_8072_1_6644 H B

@[reducible] noncomputable def ec27162_8072_1_6887 :
    Real → Real → Real :=
  fun (B T : Real) ↦ ec27162_8072_1_6596 B T

@[reducible] noncomputable def ec27162_8072_1_6920 :
    Real → Real → Real → Real :=
  fun (H B T : Real) ↦ ec27162_8072_1_6728 H B T

@[reducible] noncomputable def ec27162_8072_1_7030 :
    Real → Real → Real :=
  fun (H B : Real) ↦ ec27162_8072_1_6798 H B

@[reducible] noncomputable def ec27162_8072_1_7094 :
    Real → Real → Real :=
  fun (B T : Real) ↦ ec27162_8072_1_6887 B T

@[reducible] noncomputable def ec27162_8072_1_7169 :
    Real → Real → Real :=
  fun (B T : Real) ↦ ec27162_8072_1_7094 B T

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

@[reducible] noncomputable def ec30303_784_1_42 :
    Real → Real :=
  ec30303_784_1_8 ec30303_784_1_24

@[reducible] noncomputable def ec30303_784_1_44 :
    Real :=
  OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale (nat_lit 1048576) ec30303_784_1_27

@[reducible] noncomputable def ec30303_784_1_49 :
    Real → Real :=
  ec30303_784_1_8 ec30303_784_1_26

theorem ec30303_784_1_58 :
    @Monotone.{0, 0} Real Real Real.instPreorder Real.instPreorder (@Nat.iterate.{1} Real Real.exp ec30303_784_1_24) :=
  ec30303_784_1_18 ec30303_784_1_24

@[reducible] noncomputable def ec30303_784_1_84 :
    Real → Real :=
  ec30303_784_1_50 ec30303_784_1_27

@[reducible] noncomputable def ec30303_784_1_315 :
    Real → Real → Real :=
  fun (A c : Real) ↦ ec30303_784_1_222 A c

@[reducible] noncomputable def ec30303_784_1_328 :
    Real → Real → Real :=
  fun (A c : Real) ↦ ec30303_784_1_217 A c

@[reducible] noncomputable def ec30303_784_1_346 :
    Real → Real → Real :=
  fun (A c : Real) ↦ ec30303_784_1_222 A c

end OAI.NumberTheory.EffectiveVojta.Jacobian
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

@[reducible] noncomputable def ec74239_1292_1_5 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 39614078674587999085190971392) (nat_lit 1)

end OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport
end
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

variable {L : ℝ}

@[reducible] noncomputable def ec69537_1574_1_15 :
    Real :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Rules.Scale.K Bool.false (nat_lit 1000000) (nat_lit 1)

@[reducible] noncomputable def ec69537_1574_1_16 :
    Real :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Rules.Scale.K Bool.false (nat_lit 2) (nat_lit 1)

@[reducible] noncomputable def ec69537_1574_1_60 :
    Real :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.false (@OfNat.ofNat.{0} Real (nat_lit 2) (@instOfNatAtLeastTwo.{0} Real (nat_lit 2) Real.instNatCast (@Nat.instAtLeastTwoHAddOfNat ec69537_1574_1_22 (@Nat.instNeZeroSucc (@OfNat.ofNat.{0} Nat (nat_lit 0) (instOfNatNat (nat_lit 0)))))))

end OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport
end
end
end


