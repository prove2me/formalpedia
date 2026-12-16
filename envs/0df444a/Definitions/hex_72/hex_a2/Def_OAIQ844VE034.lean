-- Prove2me | Definitions.hex_72.hex_a2.Def_OAIQ844VE034
-- name    : OAIQ844VE034
-- status  : Definition
-- author  : @dbenbenn
-- created : 2026-12-16T16:52:34.185219+00:00
-- url     : https://prove2.me/theorems/72a2baf3-31d0-5bb3-80f5-315e64592a08
-- title:
--   Definitions bundle OAIQ844VE034 of the split of OpenAI, Vojta's conjecture and strong Bombieri-Lang
-- statement:
--   A definitions bundle of the split of OpenAI's proof of `OAI.NumberTheory.EffectiveVojta.Solvers.solve_correct`, `OAI.NumberTheory.EffectiveVojta.Solvers.prescribed_correct` and `OAI.NumberTheory.EffectiveVojta.Solvers.coverage`, carved from OpenAI's openai/math development (OpenAI, *Vojta's conjecture and strong Bombieri-Lang*, OpenAI Math Release, December 11, 2026, result family 383, [github.com/openai/math](https://github.com/openai/math) at commit 0a7d702, Apache License 2.0) and ported to Lean 4.33.1 and Mathlib 0df444a. The declarations and their proofs are OpenAI's.
--
--   **Contents.** It holds 206 declarations of OpenAI's Lean: 192 definitions and 14 theorems. The definitions and types are `OAI.NumberTheory.EffectiveVojta.Jacobian.Gluing.Augmented.ec73929_3569_1_115`, `OAI.NumberTheory.EffectiveVojta.Jacobian.Gluing.Augmented.ec73929_3569_1_129`, `OAI.NumberTheory.EffectiveVojta.Jacobian.Gluing.Augmented.ec73929_3569_1_56`, `OAI.NumberTheory.EffectiveVojta.Jacobian.Gluing.Augmented.ec73929_3569_1_72`, `OAI.NumberTheory.EffectiveVojta.Jacobian.Gluing.Preparation.Setup.ec27162_3608_1_40`, `OAI.NumberTheory.EffectiveVojta.Jacobian.Gluing.Preparation.Setup.ec27162_3608_1_42`, `OAI.NumberTheory.EffectiveVojta.Jacobian.Gluing.Preparation.Setup.ec27162_3608_1_54`, `OAI.NumberTheory.EffectiveVojta.Jacobian.Gluing.Preparation.Setup.ec27162_4222_1_107`, `OAI.NumberTheory.EffectiveVojta.Jacobian.Gluing.Preparation.Setup.ec27162_4222_1_112`, `OAI.NumberTheory.EffectiveVojta.Jacobian.Gluing.Preparation.Setup.ec27162_4222_1_115`, `OAI.NumberTheory.EffectiveVojta.Jacobian.Gluing.Preparation.Setup.ec27162_4222_1_124`, `OAI.NumberTheory.EffectiveVojta.Jacobian.Gluing.Preparation.Setup.ec27162_4222_1_141`, `OAI.NumberTheory.EffectiveVojta.Jacobian.Gluing.Preparation.Setup.ec27162_4222_1_166`, `OAI.NumberTheory.EffectiveVojta.Jacobian.Gluing.Preparation.Setup.ec27162_4222_1_168`, `OAI.NumberTheory.EffectiveVojta.Jacobian.Gluing.Preparation.Setup.ec27162_4222_1_170`, `OAI.NumberTheory.EffectiveVojta.Jacobian.Gluing.Preparation.Setup.ec27162_4222_1_172`, `OAI.NumberTheory.EffectiveVojta.Jacobian.Gluing.Preparation.Setup.ec27162_4222_1_174`, `OAI.NumberTheory.EffectiveVojta.Jacobian.Gluing.Preparation.Setup.ec27162_4222_1_175`, `OAI.NumberTheory.EffectiveVojta.Jacobian.Gluing.Preparation.Setup.ec27162_4222_1_176`, `OAI.NumberTheory.EffectiveVojta.Jacobian.Gluing.Preparation.Setup.ec27162_4222_1_179`, `OAI.NumberTheory.EffectiveVojta.Jacobian.Gluing.Preparation.Setup.ec27162_4222_1_180`, `OAI.NumberTheory.EffectiveVojta.Jacobian.Gluing.Preparation.Setup.ec27162_4222_1_184`, `OAI.NumberTheory.EffectiveVojta.Jacobian.Gluing.Preparation.Setup.ec27162_4222_1_190`, `OAI.NumberTheory.EffectiveVojta.Jacobian.Gluing.Preparation.Setup.ec27162_4222_1_193`, `OAI.NumberTheory.EffectiveVojta.Jacobian.Gluing.Preparation.Setup.ec27162_4222_1_227`, `OAI.NumberTheory.EffectiveVojta.Jacobian.Gluing.Preparation.Setup.ec27162_4222_1_335`, `OAI.NumberTheory.EffectiveVojta.Jacobian.Gluing.Preparation.Setup.ec27162_4222_1_435`, `OAI.NumberTheory.EffectiveVojta.Jacobian.Gluing.Preparation.Setup.ec27162_4222_1_446`, `OAI.NumberTheory.EffectiveVojta.Jacobian.Gluing.Preparation.Setup.ec27162_4222_1_451`, `OAI.NumberTheory.EffectiveVojta.Jacobian.Gluing.Preparation.Setup.ec27162_4222_1_460`, `OAI.NumberTheory.EffectiveVojta.Jacobian.Gluing.Preparation.Setup.ec27162_4222_1_471`, `OAI.NumberTheory.EffectiveVojta.Jacobian.Gluing.Preparation.Setup.ec27162_4222_1_515`, `OAI.NumberTheory.EffectiveVojta.Jacobian.Gluing.Preparation.Setup.ec27162_4222_1_538`, `OAI.NumberTheory.EffectiveVojta.Jacobian.Gluing.Preparation.Setup.ec27162_4222_1_57`, `OAI.NumberTheory.EffectiveVojta.Jacobian.Gluing.Preparation.Setup.ec27162_4222_1_59`, `OAI.NumberTheory.EffectiveVojta.Jacobian.Gluing.Preparation.Setup.ec27162_4222_1_703`, `OAI.NumberTheory.EffectiveVojta.Jacobian.Gluing.Preparation.Setup.ec27162_4222_1_739`, `OAI.NumberTheory.EffectiveVojta.Jacobian.Gluing.Preparation.Setup.ec27162_4222_1_77`, `OAI.NumberTheory.EffectiveVojta.Jacobian.Gluing.Preparation.ec27162_10641_1_100`, `OAI.NumberTheory.EffectiveVojta.Jacobian.Gluing.Preparation.ec27162_10641_1_111` and 152 more.
--
--   **Sources.** They come from these modules of lean/OAI/NumberTheory, in whole or in part: [`EffectiveVojta_Jacobian_GluingCorrection`](https://github.com/openai/math/blob/0a7d702ba75db81ba09de7600adeefcd637588c1/lean/OAI/NumberTheory/EffectiveVojta/Jacobian/GluingCorrection.lean), [`EffectiveVojta_Jacobian_ShortRows`](https://github.com/openai/math/blob/0a7d702ba75db81ba09de7600adeefcd637588c1/lean/OAI/NumberTheory/EffectiveVojta/Jacobian/ShortRows.lean), [`EffectiveVojta_Obstruction_SmallMasks`](https://github.com/openai/math/blob/0a7d702ba75db81ba09de7600adeefcd637588c1/lean/OAI/NumberTheory/EffectiveVojta/Obstruction/SmallMasks.lean), [`EffectiveVojta_Obstruction_TransportParameters`](https://github.com/openai/math/blob/0a7d702ba75db81ba09de7600adeefcd637588c1/lean/OAI/NumberTheory/EffectiveVojta/Obstruction/TransportParameters.lean).
--
--   **Imports.** It imports the bundles `OAIQ844VE007`, `OAIQ844VE008`, `OAIQ844VE010`, `OAIQ844VE011`, `OAIQ844VE012` and `OAIQ844VE014` of this split.
--
--   **Imported by** (directly, in this split): the bundles `OAIQ844VE061`, `OAIQ844VE062`, `OAIQ844VE063`, `OAIQ844VE064`, `OAIQ844VE065`, `OAIQ844VE066`, `OAIQ844VE067`, `OAIQ844VE068`, `OAIQ844VE069` and `OAIQ844VE070`.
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
import Definitions.hex_fb.hex_1c.Def_OAIQ844VE007
import Definitions.hex_23.hex_da.Def_OAIQ844VE008
import Definitions.hex_69.hex_ad.Def_OAIQ844VE010
import Definitions.hex_70.hex_6c.Def_OAIQ844VE011
import Definitions.hex_07.hex_bf.Def_OAIQ844VE012
import Definitions.hex_5d.hex_dd.Def_OAIQ844VE014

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

variable (g : Scale B K H)
include g

section

omit g [Fact p.Prime] in
@[reducible] noncomputable def ec73929_3569_1_56 :
    Real → Real → Real :=
  fun (K : Real) ↦ ec73929_3569_1_54 K

omit g [Fact p.Prime] in
@[reducible] noncomputable def ec73929_3569_1_72 :
    Real → Real → Real :=
  fun (K r : Real) ↦ ec73929_3569_1_56 K r

omit g [Fact p.Prime] in
@[reducible] noncomputable def ec73929_3569_1_115 :
    Real → Real → Real → Real :=
  fun (B K r : Real) ↦ ec73929_3569_1_44 (ec73929_3569_1_72 K r) B

omit g [Fact p.Prime] in
@[reducible] noncomputable def ec73929_3569_1_129 :
    Real :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.true ec73929_3569_1_124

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

namespace Setup

@[reducible] noncomputable def ec27162_3608_1_40 :
    Real :=
  OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale (nat_lit 1048576) ec27162_3608_1_28

@[reducible] noncomputable def ec27162_3608_1_42 :
    Real :=
  OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale (nat_lit 10000000000) ec27162_3608_1_28

@[reducible] noncomputable def ec27162_3608_1_54 :
    Real → Real :=
  fun (A : Real) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.add ec27162_3608_1_28 (OAI.NumberTheory.EffectiveVojta.Jacobian.Gluing.Preparation.cut A)

theorem ec27162_3608_1_432 :
    ∀ (A B : Real), Not (@LE.le.{0} Real Real.instLE (ec27162_3608_1_84 A) (ec27162_3608_1_89 B)) → @LT.lt.{0} Real Real.instLT (ec27162_3608_1_89 B) (ec27162_3608_1_84 A) :=
  fun (A B : Real) (h : Not (@LE.le.{0} Real Real.instLE (ec27162_3608_1_84 A) (ec27162_3608_1_89 B))) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Asym.realNLe (ec27162_3608_1_84 A) (ec27162_3608_1_89 B) h

@[reducible] noncomputable def ec27162_4222_1_57 :
    Real :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Rules.Scale.K Bool.false (nat_lit 5) (nat_lit 1)

@[reducible] noncomputable def ec27162_4222_1_59 :
    Real :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Rules.Scale.K Bool.false (nat_lit 2) (nat_lit 1)

@[reducible] noncomputable def ec27162_4222_1_77 :
    Real → Real :=
  fun (A : Real) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.false (ec27162_4222_1_11 A)

@[reducible] noncomputable def ec27162_4222_1_107 :
    Real :=
  OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale (nat_lit 100) ec27162_4222_1_59

@[reducible] noncomputable def ec27162_4222_1_112 :
    Real :=
  OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale (nat_lit 12800) ec27162_4222_1_57

@[reducible] noncomputable def ec27162_4222_1_115 :
    Real :=
  OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale (nat_lit 10) ec27162_4222_1_59

@[reducible] noncomputable def ec27162_4222_1_124 :
    Real :=
  OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg ec27162_4222_1_102

@[reducible] noncomputable def ec27162_4222_1_141 :
    Real → Real :=
  fun (A : Real) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale (nat_lit 65536) (ec27162_4222_1_77 A)

@[reducible] noncomputable def ec27162_4222_1_166 :
    Real :=
  OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale (nat_lit 70) ec27162_4222_1_102

@[reducible] noncomputable def ec27162_4222_1_168 :
    Real :=
  OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale (nat_lit 20493) ec27162_4222_1_102

@[reducible] noncomputable def ec27162_4222_1_170 :
    Real :=
  OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale (nat_lit 1048576) ec27162_4222_1_102

@[reducible] noncomputable def ec27162_4222_1_172 :
    Real :=
  OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale (nat_lit 184467440737095516139) ec27162_4222_1_102

@[reducible] noncomputable def ec27162_4222_1_174 :
    Real :=
  OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale (nat_lit 69) ec27162_4222_1_102

@[reducible] noncomputable def ec27162_4222_1_175 :
    Real :=
  OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale (nat_lit 7) ec27162_4222_1_102

@[reducible] noncomputable def ec27162_4222_1_176 :
    Real :=
  OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale (nat_lit 302231454903657293414400) ec27162_4222_1_102

@[reducible] noncomputable def ec27162_4222_1_179 :
    Real :=
  OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale (nat_lit 18446744073709551616) ec27162_4222_1_102

@[reducible] noncomputable def ec27162_4222_1_180 :
    Real :=
  OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale (nat_lit 5865) ec27162_4222_1_102

@[reducible] noncomputable def ec27162_4222_1_184 :
    Real :=
  OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale (nat_lit 1208925819614629173657600) ec27162_4222_1_102

@[reducible] noncomputable def ec27162_4222_1_190 :
    Real :=
  OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale (nat_lit 10000000001) ec27162_4222_1_102

@[reducible] noncomputable def ec27162_4222_1_193 :
    Real :=
  OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale (nat_lit 10000000000) ec27162_4222_1_102

theorem ec27162_4222_1_221 :
    ∀ (b c : Real), @LE.le.{0} Real Real.instLE ec27162_4222_1_193 b → @LE.le.{0} Real Real.instLE b c → @LE.le.{0} Real Real.instLE ec27162_4222_1_193 c :=
  OAI.NumberTheory.Transcendence.Arith.Scl.chainWW ec27162_4222_1_193

@[reducible] noncomputable def ec27162_4222_1_227 :
    Real → Real :=
  fun (A : Real) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.add (OAI.NumberTheory.EffectiveVojta.Jacobian.Gluing.Preparation.cut A) ec27162_4222_1_102

theorem ec27162_4222_1_234 :
    ∀ (b c : Real), @LT.lt.{0} Real Real.instLT ec27162_4222_1_179 b → @LE.le.{0} Real Real.instLE b c → @LT.lt.{0} Real Real.instLT ec27162_4222_1_179 c :=
  OAI.NumberTheory.Transcendence.Arith.Scl.chainSW ec27162_4222_1_179

theorem ec27162_4222_1_241 :
    @LE.le.{0} Real Real.instLE OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.zero ec27162_4222_1_102 :=
  OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.weaken OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.zero ec27162_4222_1_102 OAI.NumberTheory.Transcendence.Arith.Scl.Rules.one_rule

@[reducible] noncomputable def ec27162_4222_1_335 :
    Real → Real :=
  fun (A : Real) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.add (ec27162_4222_1_11 A) ec27162_4222_1_170

@[reducible] noncomputable def ec27162_4222_1_435 :
    Real → Real :=
  fun (A : Real) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.false (ec27162_4222_1_409 A)

@[reducible] noncomputable def ec27162_4222_1_446 :
    Real → Real :=
  fun (A : Real) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.false (ec27162_4222_1_435 A)

@[reducible] noncomputable def ec27162_4222_1_451 :
    Real → Real :=
  fun (A : Real) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale (nat_lit 65536) (ec27162_4222_1_435 A)

@[reducible] noncomputable def ec27162_4222_1_460 :
    Real → Real :=
  fun (A : Real) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale (nat_lit 256) (ec27162_4222_1_435 A)

@[reducible] noncomputable def ec27162_4222_1_471 :
    Real → Real :=
  fun (A : Real) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale (nat_lit 65536) (ec27162_4222_1_446 A)

@[reducible] noncomputable def ec27162_4222_1_515 :
    Real → Real :=
  fun (A : Real) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.add (ec27162_4222_1_409 A) ec27162_4222_1_170

@[reducible] noncomputable def ec27162_4222_1_538 :
    Real → Real :=
  fun (A : Real) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.add (ec27162_4222_1_435 A) ec27162_4222_1_170

@[reducible] noncomputable def ec27162_4222_1_703 :
    Real :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.false ec27162_4222_1_672

@[reducible] noncomputable def ec27162_4222_1_739 :
    Real :=
  OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale (nat_lit 256) ec27162_4222_1_703

end Setup

/-! ## Target -/

@[reducible] noncomputable def ec27162_7006_1_1 :
    Nat → Real :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Rules.Scale.K Bool.false (nat_lit 1)

@[reducible] noncomputable def ec27162_7006_1_6 :
    Real → Real :=
  fun (K : Real) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.true K

@[reducible] noncomputable def ec27162_7006_1_36 :
    Real → Real :=
  fun (B : Real) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.true B

@[reducible] noncomputable def ec27162_7006_1_47 :
    Real → Real :=
  fun (K : Real) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.false K

@[reducible] noncomputable def ec27162_7006_1_54 :
    Real → Real :=
  fun (B : Real) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.false B

@[reducible] noncomputable def ec27162_7006_1_56 :
    Real → Real :=
  fun (H : Real) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.false H

@[reducible] noncomputable def ec27162_7006_1_59 :
    Real → Real :=
  fun (A : Real) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.false A

@[reducible] noncomputable def ec27162_7006_1_77 :
    Real :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Rules.Scale.K Bool.false (nat_lit 25) (nat_lit 1)

@[reducible] noncomputable def ec27162_7006_1_85 :
    Real :=
  ec27162_7006_1_1 (nat_lit 10)

@[reducible] noncomputable def ec27162_7006_1_86 :
    Real :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Rules.Scale.K Bool.false (nat_lit 10) (nat_lit 1)

@[reducible] noncomputable def ec27162_7006_1_89 :
    Real :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Rules.Scale.K Bool.false (nat_lit 2) (nat_lit 1)

@[reducible] noncomputable def ec27162_7006_1_90 :
    Real :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Rules.Scale.K Bool.true (nat_lit 9765625) (nat_lit 1)

@[reducible] noncomputable def ec27162_7006_1_92 :
    Real :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Rules.Scale.K Bool.true (nat_lit 5) (nat_lit 1)

@[reducible] noncomputable def ec27162_7006_1_94 :
    Real :=
  ec27162_7006_1_1 (nat_lit 100)

@[reducible] noncomputable def ec27162_7006_1_95 :
    Real :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Rules.Scale.K Bool.true (nat_lit 2) (nat_lit 1)

@[reducible] noncomputable def ec27162_7006_1_96 :
    Real :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Rules.Scale.K Bool.false (nat_lit 100) (nat_lit 1)

@[reducible] noncomputable def ec27162_7006_1_97 :
    Real :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Rules.Scale.K Bool.false (nat_lit 5) (nat_lit 1)

@[reducible] noncomputable def ec27162_7006_1_98 :
    Real :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Rules.Scale.K Bool.false (nat_lit 9765625) (nat_lit 1)

@[reducible] noncomputable def ec27162_7006_1_101 :
    Real :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Rules.Scale.K Bool.true (nat_lit 10000000000) (nat_lit 1)

@[reducible] noncomputable def ec27162_7006_1_103 :
    Real :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Rules.Scale.K Bool.false (nat_lit 10000000000) (nat_lit 1)

@[reducible] noncomputable def ec27162_7006_1_151 :
    Real → Real :=
  fun (H : Real) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.false (ec27162_7006_1_102 H)

@[reducible] noncomputable def ec27162_7006_1_175 :
    Real → Real :=
  fun (K : Real) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.false (ec27162_7006_1_88 K)

@[reducible] noncomputable def ec27162_7006_1_287 :
    Real :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.false ec27162_7006_1_157

@[reducible] noncomputable def ec27162_7006_1_297 :
    Real :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.true ec27162_7006_1_157

@[reducible] noncomputable def ec27162_7006_1_451 :
    Real → Real → Real :=
  fun (A H : Real) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.false (ec27162_7006_1_315 A H)

@[reducible] noncomputable def ec27162_7006_1_474 :
    Real → Real → Real :=
  fun (B K : Real) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.true (ec27162_7006_1_313 B K)

@[reducible] noncomputable def ec27162_7006_1_497 :
    Real → Real → Real :=
  fun (B K : Real) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.false (ec27162_7006_1_313 B K)

@[reducible] noncomputable def ec27162_7006_1_504 :
    Real → Real → Real :=
  fun (A H : Real) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.false (ec27162_7006_1_386 A H)

@[reducible] noncomputable def ec27162_7006_1_594 :
    Real → Real → Real :=
  fun (H K : Real) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.false (ec27162_7006_1_512 H K)

@[reducible] noncomputable def ec27162_7006_1_596 :
    Real → Real → Real :=
  fun (H K : Real) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.false (ec27162_7006_1_515 H K)

@[reducible] noncomputable def ec27162_7006_1_740 :
    Real :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.false ec27162_7006_1_695

@[reducible] noncomputable def ec27162_7006_1_741 :
    Real :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.true ec27162_7006_1_695

@[reducible] noncomputable def ec27162_7006_1_753 :
    Real → Real → Real :=
  fun (H K : Real) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.false (ec27162_7006_1_723 H K)

@[reducible] noncomputable def ec27162_7006_1_782 :
    Real → Real → Real :=
  fun (H K : Real) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.false (ec27162_7006_1_753 H K)

@[reducible] noncomputable def ec27162_7006_1_895 :
    Real → Real :=
  fun (B : Real) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.false (ec27162_7006_1_874 B)

@[reducible] noncomputable def ec27162_7006_1_906 :
    Real → Real :=
  fun (B : Real) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.false (ec27162_7006_1_871 B)

@[reducible] noncomputable def ec27162_7006_1_975 :
    Real :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.true ec27162_7006_1_951

@[reducible] noncomputable def ec27162_7006_1_980 :
    Real :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.false ec27162_7006_1_951

@[reducible] noncomputable def ec27162_7006_1_1008 :
    Real → Real → Real :=
  fun (H K : Real) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.false (ec27162_7006_1_978 H K)

@[reducible] noncomputable def ec27162_7006_1_1017 :
    Real → Real → Real :=
  fun (B K : Real) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.false (ec27162_7006_1_979 B K)

@[reducible] noncomputable def ec27162_7006_1_1125 :
    Real → Real → Real :=
  fun (B K : Real) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.false (ec27162_7006_1_1093 B K)

@[reducible] noncomputable def ec27162_7006_1_1151 :
    Real → Real → Real :=
  fun (B K : Real) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.false (ec27162_7006_1_1129 B K)

@[reducible] noncomputable def ec27162_7006_1_1153 :
    Real → Real → Real :=
  fun (B K : Real) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.true (ec27162_7006_1_1129 B K)

@[reducible] noncomputable def ec27162_7006_1_1434 :
    Real → Real → Real → Real :=
  fun (H B K : Real) ↦ ec27162_7006_1_241 (ec27162_7006_1_1129 B K) (ec27162_7006_1_753 H K)

@[reducible] noncomputable def ec27162_7006_1_1445 :
    Real → Real → Real → Real :=
  fun (H B K : Real) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.false (ec27162_7006_1_1434 H B K)

@[reducible] noncomputable def ec27162_7006_1_1446 :
    Real → Real → Real → Real :=
  fun (H B K : Real) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.false (ec27162_7006_1_1436 H B K)

@[reducible] noncomputable def ec27162_7006_1_1449 :
    Real → Real → Real → Real :=
  fun (H B K : Real) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.false (ec27162_7006_1_1437 H B K)

@[reducible] noncomputable def ec27162_8072_1_7 :
    Real → Real :=
  fun (c : Real) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.false c

@[reducible] noncomputable def ec27162_8072_1_98 :
    Nat → Real :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Rules.Scale.K Bool.false (nat_lit 1)

@[reducible] noncomputable def ec27162_8072_1_108 :
    Real → Real :=
  fun (H : Real) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.false H

@[reducible] noncomputable def ec27162_8072_1_109 :
    Real → Real :=
  fun (B : Real) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.false B

@[reducible] noncomputable def ec27162_8072_1_111 :
    Real → Real :=
  fun (K : Real) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.false K

@[reducible] noncomputable def ec27162_8072_1_131 :
    Real :=
  ec27162_8072_1_98 (nat_lit 10)

@[reducible] noncomputable def ec27162_8072_1_135 :
    Real :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Rules.Scale.K Bool.false (nat_lit 100) (nat_lit 1)

@[reducible] noncomputable def ec27162_8072_1_137 :
    Real :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Rules.Scale.K Bool.false (nat_lit 2) (nat_lit 1)

@[reducible] noncomputable def ec27162_8072_1_141 :
    Real :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Rules.Scale.K Bool.false (nat_lit 9765625) (nat_lit 1)

@[reducible] noncomputable def ec27162_8072_1_142 :
    Real :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Rules.Scale.K Bool.false (nat_lit 10) (nat_lit 1)

@[reducible] noncomputable def ec27162_8072_1_144 :
    Real :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Rules.Scale.K Bool.false (nat_lit 25) (nat_lit 1)

@[reducible] noncomputable def ec27162_8072_1_147 :
    Real :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Rules.Scale.K Bool.false (nat_lit 5) (nat_lit 1)

@[reducible] noncomputable def ec27162_8072_1_148 :
    Real :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Rules.Scale.K Bool.false (nat_lit 10000000000) (nat_lit 1)

@[reducible] noncomputable def ec27162_8072_1_151 :
    Real :=
  ec27162_8072_1_98 (nat_lit 100)

@[reducible] noncomputable def ec27162_8072_1_153 :
    Real → Real :=
  fun (B : Real) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.false (Real.exp B)

@[reducible] noncomputable def ec27162_8072_1_253 :
    Real → Real :=
  fun (c : Real) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.false (ec27162_8072_1_134 c)

@[reducible] noncomputable def ec27162_8072_1_263 :
    Real → Real :=
  fun (B : Real) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.false (ec27162_8072_1_130 B)

@[reducible] noncomputable def ec27162_8072_1_266 :
    Real → Real :=
  fun (K : Real) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.false (ec27162_8072_1_143 K)

@[reducible] noncomputable def ec27162_8072_1_416 :
    Real :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.false ec27162_8072_1_276

@[reducible] noncomputable def ec27162_8072_1_706 :
    Real → Real → Real :=
  fun (H B : Real) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.false (ec27162_8072_1_551 H B)

@[reducible] noncomputable def ec27162_8072_1_785 :
    Real → Real → Real :=
  fun (H B : Real) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.false (ec27162_8072_1_569 H B)

@[reducible] noncomputable def ec27162_8072_1_928 :
    Real → Real → Real :=
  fun (H K : Real) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.false (ec27162_8072_1_769 H K)

@[reducible] noncomputable def ec27162_8072_1_933 :
    Real → Real → Real :=
  fun (H B : Real) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.false (ec27162_8072_1_765 H B)

@[reducible] noncomputable def ec27162_8072_1_943 :
    Real → Real → Real :=
  fun (H K : Real) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.false (ec27162_8072_1_788 H K)

@[reducible] noncomputable def ec27162_8072_1_945 :
    Real → Real → Real :=
  fun (H c : Real) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.false (ec27162_8072_1_793 H c)

@[reducible] noncomputable def ec27162_8072_1_946 :
    Real → Real → Real :=
  fun (H c : Real) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.false (ec27162_8072_1_789 H c)

@[reducible] noncomputable def ec27162_8072_1_1179 :
    Real :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.false ec27162_8072_1_1124

@[reducible] noncomputable def ec27162_8072_1_1409 :
    Real → Real :=
  fun (B : Real) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.false (ec27162_8072_1_1349 B)

@[reducible] noncomputable def ec27162_8072_1_1410 :
    Real → Real :=
  fun (B : Real) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.false (ec27162_8072_1_1343 B)

@[reducible] noncomputable def ec27162_8072_1_1536 :
    Real :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.false ec27162_8072_1_1493

@[reducible] noncomputable def ec27162_8072_1_1537 :
    Real → Real → Real :=
  fun (H B : Real) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.false (ec27162_8072_1_1486 H B)

@[reducible] noncomputable def ec27162_8072_1_1556 :
    Real → Real → Real :=
  fun (H B : Real) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.false (ec27162_8072_1_1527 H B)

@[reducible] noncomputable def ec27162_8072_1_1564 :
    Real → Real → Real :=
  fun (H B : Real) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.false (ec27162_8072_1_1526 H B)

@[reducible] noncomputable def ec27162_8072_1_1587 :
    Real → Real → Real :=
  fun (H B : Real) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.false (ec27162_8072_1_1535 H B)

@[reducible] noncomputable def ec27162_8072_1_1601 :
    Real → Real → Real :=
  fun (H K : Real) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.false (ec27162_8072_1_1544 H K)

@[reducible] noncomputable def ec27162_8072_1_1815 :
    Real → Real → Real :=
  fun (H B : Real) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.false (ec27162_8072_1_1786 H B)

@[reducible] noncomputable def ec27162_8072_1_2096 :
    Real → Real → Real :=
  fun (H B : Real) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.false (ec27162_8072_1_2068 H B)

@[reducible] noncomputable def ec27162_8072_1_3468 :
    Real → Real → Real :=
  fun (H B : Real) ↦ ec27162_8072_1_785 H B

@[reducible] noncomputable def ec27162_8072_1_3497 :
    Real → Real → Real :=
  fun (H K : Real) ↦ ec27162_8072_1_1601 H K

@[reducible] noncomputable def ec27162_8072_1_3569 :
    Real → Real → Real :=
  fun (H c : Real) ↦ ec27162_8072_1_945 H c

@[reducible] noncomputable def ec27162_8072_1_3577 :
    Real → Real → Real :=
  fun (H B : Real) ↦ ec27162_8072_1_1587 H B

@[reducible] noncomputable def ec27162_8072_1_3595 :
    Real → Real → Real :=
  fun (H K : Real) ↦ ec27162_8072_1_943 H K

@[reducible] noncomputable def ec27162_8072_1_3645 :
    Int → Real :=
  fun (θ : Int) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.false (ec27162_8072_1_74 θ)

@[reducible] noncomputable def ec27162_8072_1_3646 :
    Int → Real :=
  fun (θ : Int) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.false (ec27162_8072_1_3606 θ)

@[reducible] noncomputable def ec27162_8072_1_3720 :
    Real → Real → Real :=
  fun (H B : Real) ↦ ec27162_8072_1_3577 H B

@[reducible] noncomputable def ec27162_8072_1_3831 :
    Real → Real → Real :=
  fun (H c : Real) ↦ ec27162_8072_1_3569 H c

@[reducible] noncomputable def ec27162_8072_1_4012 :
    Real → Real :=
  fun (T : Real) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.false T

@[reducible] noncomputable def ec27162_8072_1_4063 :
    Real → Real → Real :=
  fun (H c : Real) ↦ ec27162_8072_1_3831 H c

@[reducible] noncomputable def ec27162_8072_1_4108 :
    Real → Real → Real :=
  fun (H B : Real) ↦ ec27162_8072_1_3720 H B

@[reducible] noncomputable def ec27162_8072_1_4180 :
    Real → Real → Real :=
  fun (H T : Real) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.false (ec27162_8072_1_4053 H T)

@[reducible] noncomputable def ec27162_8072_1_4190 :
    Real → Real → Real :=
  fun (H T : Real) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.false (ec27162_8072_1_4134 H T)

/-! ## Lift -/

@[reducible] noncomputable def ec27162_10641_1_7 :
    Real → Real :=
  fun (J : Real) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.false J

@[reducible] noncomputable def ec27162_10641_1_12 :
    Real → Real :=
  fun (B : Real) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.false B

@[reducible] noncomputable def ec27162_10641_1_38 :
    Real → Real :=
  fun (K : Real) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.false K

@[reducible] noncomputable def ec27162_10641_1_39 :
    Real :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Rules.Scale.K Bool.false (nat_lit 2) (nat_lit 1)

@[reducible] noncomputable def ec27162_10641_1_41 :
    Real :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Rules.Scale.K Bool.false (nat_lit 10000000000) (nat_lit 1)

@[reducible] noncomputable def ec27162_10641_1_42 :
    Real → Real :=
  fun (B : Real) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.false (Real.exp B)

@[reducible] noncomputable def ec27162_10641_1_46 :
    Real :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Rules.Scale.K Bool.false (nat_lit 5) (nat_lit 1)

@[reducible] noncomputable def ec27162_10641_1_48 :
    Real :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Rules.Scale.K Bool.false (nat_lit 9765625) (nat_lit 1)

theorem ec27162_10641_1_67 :
    ∀ (H B K : Real), OAI.NumberTheory.EffectiveVojta.Jacobian.Gluing.Scale B K H → @LE.le.{0} Real Real.instLE (Real.exp B) K :=
  fun (H B K : Real) (h : OAI.NumberTheory.EffectiveVojta.Jacobian.Gluing.Scale B K H) ↦ @OAI.NumberTheory.EffectiveVojta.Jacobian.Gluing.Scale.expB B K H h

@[reducible] noncomputable def ec27162_10641_1_70 :
    Real → Real :=
  fun (K : Real) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale (nat_lit 2) (ec27162_10641_1_38 K)

@[reducible] noncomputable def ec27162_10641_1_71 :
    Real → Real :=
  fun (B : Real) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale (nat_lit 65536) (ec27162_10641_1_12 B)

theorem ec27162_10641_1_76 :
    ∀ (H B K : Real), OAI.NumberTheory.EffectiveVojta.Jacobian.Gluing.Scale B K H → @LE.le.{0} Real Real.instLE (@HPow.hPow.{0, 0, 0} Real Nat Real (@instHPow.{0, 0} Real Nat (@NPow.toPow.{0} Real (@Monoid.toNPow.{0} Real Real.instMonoid))) (@OfNat.ofNat.{0} Real (nat_lit 10) (@instOfNatAtLeastTwo.{0} Real (nat_lit 10) Real.instNatCast (@Nat.instAtLeastTwoHAddOfNat (@OfNat.ofNat.{0} Nat (nat_lit 9) (instOfNatNat (nat_lit 9))) (@Nat.instNeZeroSucc (@OfNat.ofNat.{0} Nat (nat_lit 8) (instOfNatNat (nat_lit 8))))))) (@OfNat.ofNat.{0} Nat (nat_lit 10) (instOfNatNat (nat_lit 10)))) B :=
  fun (H B K : Real) (h : OAI.NumberTheory.EffectiveVojta.Jacobian.Gluing.Scale B K H) ↦ @OAI.NumberTheory.EffectiveVojta.Jacobian.Gluing.Scale.hB B K H h

@[reducible] noncomputable def ec27162_10641_1_89 :
    Nat → Real :=
  fun (L : Nat) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.false (ec27162_10641_1_49 L)

@[reducible] noncomputable def ec27162_10641_1_91 :
    Real :=
  OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale (nat_lit 10) ec27162_10641_1_39

@[reducible] noncomputable def ec27162_10641_1_100 :
    Real → Real → Real :=
  fun (B K : Real) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.add (ec27162_10641_1_38 K) (ec27162_10641_1_12 B)

@[reducible] noncomputable def ec27162_10641_1_111 :
    Real → Real → Real :=
  fun (B J : Real) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.add (ec27162_10641_1_12 B) (ec27162_10641_1_7 J)

@[reducible] noncomputable def ec27162_10641_1_129 :
    Real :=
  OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale (nat_lit 18446744073709551616) ec27162_10641_1_81

@[reducible] noncomputable def ec27162_10641_1_130 :
    Real :=
  OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale (nat_lit 70) ec27162_10641_1_81

@[reducible] noncomputable def ec27162_10641_1_135 :
    Real :=
  OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale (nat_lit 1048576) ec27162_10641_1_81

@[reducible] noncomputable def ec27162_10641_1_136 :
    Real :=
  OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale (nat_lit 7) ec27162_10641_1_81

@[reducible] noncomputable def ec27162_10641_1_137 :
    Real :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.false ec27162_10641_1_81

@[reducible] noncomputable def ec27162_10641_1_140 :
    Real :=
  OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale (nat_lit 20000000000) ec27162_10641_1_81

@[reducible] noncomputable def ec27162_10641_1_141 :
    Real :=
  OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale (nat_lit 10000000000) ec27162_10641_1_81

theorem ec27162_10641_1_176 :
    ∀ (b c : Real), @LE.le.{0} Real Real.instLE ec27162_10641_1_141 b → @LE.le.{0} Real Real.instLE b c → @LE.le.{0} Real Real.instLE ec27162_10641_1_141 c :=
  OAI.NumberTheory.Transcendence.Arith.Scl.chainWW ec27162_10641_1_141

@[reducible] noncomputable def ec27162_10641_1_186 :
    Real → Real :=
  fun (B : Real) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.add B ec27162_10641_1_135

@[reducible] noncomputable def ec27162_10641_1_196 :
    Real → Real → Real :=
  fun (B J : Real) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale (nat_lit 8) (ec27162_10641_1_149 B J)

theorem ec27162_10641_1_198 :
    ∀ (J : Real), @LE.le.{0} Real Real.instLE (@OfNat.ofNat.{0} Real (nat_lit 1) (@One.toOfNat1.{0} Real Real.instOne)) J → @LT.lt.{0} Real Real.instLT OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.zero J :=
  fun (J : Real) (hJ : @LE.le.{0} Real Real.instLE (@OfNat.ofNat.{0} Real (nat_lit 1) (@One.toOfNat1.{0} Real Real.instOne)) J) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.chainSW OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.zero ec27162_10641_1_81 J OAI.NumberTheory.Transcendence.Arith.Scl.Rules.one_rule hJ

theorem ec27162_10641_1_210 :
    ∀ (B J a b c : Real), @Eq.{1} Real (@HMul.hMul.{0, 0, 0} Real Real Real (@instHMul.{0} Real Real.instMul) a b) c → @Eq.{1} Real (@HMul.hMul.{0, 0, 0} Real Real Real (@instHMul.{0} Real Real.instMul) (@HMul.hMul.{0, 0, 0} Real Real Real (@instHMul.{0} Real Real.instMul) (ec27162_10641_1_178 B J) a) b) (@HMul.hMul.{0, 0, 0} Real Real Real (@instHMul.{0} Real Real.instMul) (ec27162_10641_1_178 B J) c) :=
  fun (B J : Real) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Monomial.Proof.takeL (ec27162_10641_1_178 B J)

@[reducible] noncomputable def ec27162_10641_1_218 :
    Real → Real → Real :=
  fun (B J : Real) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.false (ec27162_10641_1_149 B J)

@[reducible] noncomputable def ec27162_10641_1_229 :
    Real → Real → Real :=
  fun (B K : Real) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.false (ec27162_10641_1_151 B K)

theorem ec27162_10641_1_232 :
    ∀ (K : Real), And (@LT.lt.{0} Real Real.instLT (@OfNat.ofNat.{0} Real (nat_lit 0) (@Zero.toOfNat0.{0} Real Real.instZero)) K → @LT.lt.{0} Real Real.instLT (@OfNat.ofNat.{0} Real (nat_lit 0) (@Zero.toOfNat0.{0} Real Real.instZero)) (@HPow.hPow.{0, 0, 0} Real Nat Real (@instHPow.{0, 0} Real Nat (@NPow.toPow.{0} Real (@Monoid.toNPow.{0} Real Real.instMonoid))) K ec27162_10641_1_59)) (And (@Eq.{1} Real (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.false (@HPow.hPow.{0, 0, 0} Real Nat Real (@instHPow.{0, 0} Real Nat (@NPow.toPow.{0} Real (@Monoid.toNPow.{0} Real Real.instMonoid))) K ec27162_10641_1_59)) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale ec27162_10641_1_59 (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.false K))) (@LE.le.{0} Real Real.instLE (@OfNat.ofNat.{0} Real (nat_lit 0) (@Zero.toOfNat0.{0} Real Real.instZero)) K → @LE.le.{0} Real Real.instLE K (@OfNat.ofNat.{0} Real (nat_lit 0) (@Zero.toOfNat0.{0} Real Real.instZero)) → @Eq.{1} Real (@HPow.hPow.{0, 0, 0} Real Nat Real (@instHPow.{0, 0} Real Nat (@NPow.toPow.{0} Real (@Monoid.toNPow.{0} Real Real.instMonoid))) K ec27162_10641_1_59) (@OfNat.ofNat.{0} Real (nat_lit 0) (@Zero.toOfNat0.{0} Real Real.instZero)))) :=
  fun (K : Real) ↦ (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.npowLit Bool.false K ec27162_10641_1_59 (@Eq.refl.{1} Bool Bool.true)).2

@[reducible] noncomputable def ec27162_10641_1_234 :
    Real → Real → Real :=
  fun (B J : Real) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.false (ec27162_10641_1_178 B J)

@[reducible] noncomputable def ec27162_10641_1_239 :
    Real → Real → Real → Real :=
  fun (B J : Real) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.add (ec27162_10641_1_218 B J)

theorem ec27162_10641_1_240 :
    ∀ (K : Real), @Eq.{1} Real (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.false (@HPow.hPow.{0, 0, 0} Real Nat Real (@instHPow.{0, 0} Real Nat (@NPow.toPow.{0} Real (@Monoid.toNPow.{0} Real Real.instMonoid))) K ec27162_10641_1_59)) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale ec27162_10641_1_59 (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.false K)) :=
  fun (K : Real) ↦ (ec27162_10641_1_232 K).2.1

@[reducible] noncomputable def ec27162_10641_1_274 :
    Real → Real → Real :=
  fun (B J : Real) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.false (ec27162_10641_1_234 B J)

@[reducible] noncomputable def ec27162_10641_1_344 :
    Real → Real :=
  fun (K : Real) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.false (ec27162_10641_1_324 K)

@[reducible] noncomputable def ec27162_10641_1_368 :
    Real → Real → Real :=
  fun (B J : Real) ↦ ec27162_10641_1_314 B J ec27162_10641_1_81

@[reducible] noncomputable def ec27162_10641_1_372 :
    Real → Real → Nat → Real :=
  fun (B J : Real) (L : Nat) ↦ ec27162_10641_1_110 (ec27162_10641_1_49 L) (ec27162_10641_1_234 B J)

@[reducible] noncomputable def ec27162_10641_1_379 :
    Real → Real → Real :=
  fun (K J : Real) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.add (ec27162_10641_1_344 K) (ec27162_10641_1_7 J)

@[reducible] noncomputable def ec27162_10641_1_385 :
    Real → Real → Nat → Real :=
  fun (B J : Real) (L : Nat) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.false (ec27162_10641_1_372 B J L)

@[reducible] noncomputable def ec27162_10641_1_397 :
    Real → Real → Nat → Real :=
  fun (B J : Real) (L : Nat) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.false (ec27162_10641_1_366 B J L)

theorem ec27162_10641_1_415 :
    ∀ (K J b : Real), (@LE.le.{0} Real Real.instLE (ec27162_10641_1_407 K J) b → False) → @LT.lt.{0} Real Real.instLT b (ec27162_10641_1_407 K J) :=
  fun (K J : Real) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.notLe (ec27162_10641_1_407 K J)

@[reducible] noncomputable def ec27162_10641_1_436 :
    Real → Real → Real :=
  fun (K J : Real) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.false (ec27162_10641_1_407 K J)

@[reducible] noncomputable def ec27162_10641_1_443 :
    Real → Real → Real :=
  fun (B J : Real) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale (nat_lit 2) (ec27162_10641_1_432 B J)

@[reducible] noncomputable def ec27162_10641_1_460 :
    Real → Real → Real :=
  fun (B J : Real) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.false (ec27162_10641_1_432 B J)

@[reducible] noncomputable def ec27162_10641_1_461 :
    Real → Real → Real :=
  fun (K J : Real) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.false (ec27162_10641_1_413 K J)

@[reducible] noncomputable def ec27162_10641_1_546 :
    Real :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.false ec27162_10641_1_522

@[reducible] noncomputable def ec27162_10641_1_578 :
    Real → Real → Nat → Real :=
  fun (B J : Real) (L : Nat) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.false (ec27162_10641_1_561 B J L)

@[reducible] noncomputable def ec27162_10641_1_669 :
    Real → Real → Nat → Real :=
  fun (B J : Real) (L : Nat) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.false (ec27162_10641_1_665 B J L)

@[reducible] noncomputable def ec27162_10641_1_768 :
    Real → Real → Nat → Real :=
  fun (B J : Real) (L : Nat) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.false (ec27162_10641_1_762 B J L)

@[reducible] noncomputable def ec27162_10641_1_1282 :
    Real → Real → Real :=
  fun (K J : Real) ↦ ec27162_10641_1_436 K J

@[reducible] noncomputable def ec27162_10641_1_1284 :
    Real → Real → Real :=
  fun (B J : Real) ↦ ec27162_10641_1_149 B J

@[reducible] noncomputable def ec27162_10641_1_1285 :
    Real → Real → Real :=
  fun (K J : Real) ↦ ec27162_10641_1_461 K J

@[reducible] noncomputable def ec27162_10641_1_1286 :
    Real → Real → Real :=
  fun (B J : Real) ↦ ec27162_10641_1_234 B J

@[reducible] noncomputable def ec27162_10641_1_1287 :
    Real → Real → Real :=
  fun (B J : Real) ↦ ec27162_10641_1_460 B J

@[reducible] noncomputable def ec27162_10641_1_1303 :
    Real → Real → Real :=
  fun (B J : Real) ↦ ec27162_10641_1_368 B J

theorem ec27162_10641_1_1305 :
    ∀ (B J a b c : Real), @Eq.{1} Real (@HMul.hMul.{0, 0, 0} Real Real Real (@instHMul.{0} Real Real.instMul) a b) c → @Eq.{1} Real (@HMul.hMul.{0, 0, 0} Real Real Real (@instHMul.{0} Real Real.instMul) (@HMul.hMul.{0, 0, 0} Real Real Real (@instHMul.{0} Real Real.instMul) (ec27162_10641_1_178 B J) a) b) (@HMul.hMul.{0, 0, 0} Real Real Real (@instHMul.{0} Real Real.instMul) (ec27162_10641_1_178 B J) c) :=
  fun (B J : Real) ↦ ec27162_10641_1_210 B J

@[reducible] noncomputable def ec27162_10641_1_1310 :
    Real → Real → Real :=
  fun (B J : Real) ↦ ec27162_10641_1_443 B J

@[reducible] noncomputable def ec27162_10641_1_1312 :
    Real → Real → Real :=
  fun (B J : Real) ↦ ec27162_10641_1_178 B J

@[reducible] noncomputable def ec27162_10641_1_1315 :
    Real → Real → Real :=
  fun (K J : Real) ↦ ec27162_10641_1_413 K J

theorem ec27162_10641_1_1355 :
    ∀ (B J a b c : Real), @Eq.{1} Real (@HMul.hMul.{0, 0, 0} Real Real Real (@instHMul.{0} Real Real.instMul) a b) c → @Eq.{1} Real (@HMul.hMul.{0, 0, 0} Real Real Real (@instHMul.{0} Real Real.instMul) (@HMul.hMul.{0, 0, 0} Real Real Real (@instHMul.{0} Real Real.instMul) (ec27162_10641_1_178 B J) a) b) (@HMul.hMul.{0, 0, 0} Real Real Real (@instHMul.{0} Real Real.instMul) (ec27162_10641_1_178 B J) c) :=
  fun (B J : Real) ↦ ec27162_10641_1_1305 B J

@[reducible] noncomputable def ec27162_10641_1_1356 :
    Real → Real → Real :=
  fun (B J : Real) ↦ ec27162_10641_1_1312 B J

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

@[reducible] noncomputable def ec74239_1292_1_1 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 680) (nat_lit 1)

@[reducible] noncomputable def ec74239_1292_1_44 :
    Real :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.false ec74239_1292_1_31

@[reducible] noncomputable def ec74239_1292_1_116 :
    Real :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.false (@OfNat.ofNat.{0} Real (nat_lit 2) (@instOfNatAtLeastTwo.{0} Real (nat_lit 2) Real.instNatCast (@Nat.instAtLeastTwoHAddOfNat (@OfNat.ofNat.{0} Nat (nat_lit 1) (instOfNatNat (nat_lit 1))) (@Nat.instNeZeroSucc (@OfNat.ofNat.{0} Nat (nat_lit 0) (instOfNatNat (nat_lit 0)))))))

end OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport
end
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

open Real (exp log)

@[reducible] noncomputable def ec98142_758_1_17 :
    Real :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Rules.Scale.K Bool.false (nat_lit 1000000) (nat_lit 1)

end OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport
end
end


