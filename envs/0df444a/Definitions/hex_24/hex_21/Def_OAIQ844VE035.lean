-- Prove2me | Definitions.hex_24.hex_21.Def_OAIQ844VE035
-- name    : OAIQ844VE035
-- status  : Definition
-- author  : @dbenbenn
-- created : 2026-12-16T16:51:56.425571+00:00
-- url     : https://prove2.me/theorems/24213962-31e4-5a6b-8af2-d417282690b0
-- title:
--   Definitions bundle OAIQ844VE035 of the split of OpenAI, Vojta's conjecture and strong Bombieri-Lang
-- statement:
--   A definitions bundle of the split of OpenAI's proof of `OAI.NumberTheory.EffectiveVojta.Solvers.solve_correct`, `OAI.NumberTheory.EffectiveVojta.Solvers.prescribed_correct` and `OAI.NumberTheory.EffectiveVojta.Solvers.coverage`, carved from OpenAI's openai/math development (OpenAI, *Vojta's conjecture and strong Bombieri-Lang*, OpenAI Math Release, December 11, 2026, result family 383, [github.com/openai/math](https://github.com/openai/math) at commit 0a7d702, Apache License 2.0) and ported to Lean 4.33.1 and Mathlib 0df444a. The declarations and their proofs are OpenAI's.
--
--   **Contents.** It holds 191 declarations of OpenAI's Lean: 147 definitions and 44 theorems. The definitions and types are `OAI.NumberTheory.EffectiveVojta.Jacobian.Gluing.Preparation.ec27162_10641_1_1311`, `OAI.NumberTheory.EffectiveVojta.Jacobian.Gluing.Preparation.ec27162_10641_1_1314`, `OAI.NumberTheory.EffectiveVojta.Jacobian.Gluing.Preparation.ec27162_10641_1_1317`, `OAI.NumberTheory.EffectiveVojta.Jacobian.Gluing.Preparation.ec27162_10641_1_1318`, `OAI.NumberTheory.EffectiveVojta.Jacobian.Gluing.Preparation.ec27162_10641_1_1319`, `OAI.NumberTheory.EffectiveVojta.Jacobian.Gluing.Preparation.ec27162_10641_1_1320`, `OAI.NumberTheory.EffectiveVojta.Jacobian.Gluing.Preparation.ec27162_10641_1_1322`, `OAI.NumberTheory.EffectiveVojta.Jacobian.Gluing.Preparation.ec27162_10641_1_1325`, `OAI.NumberTheory.EffectiveVojta.Jacobian.Gluing.Preparation.ec27162_10641_1_1326`, `OAI.NumberTheory.EffectiveVojta.Jacobian.Gluing.Preparation.ec27162_10641_1_1330`, `OAI.NumberTheory.EffectiveVojta.Jacobian.Gluing.Preparation.ec27162_10641_1_1360`, `OAI.NumberTheory.EffectiveVojta.Jacobian.Gluing.Preparation.ec27162_10641_1_1365`, `OAI.NumberTheory.EffectiveVojta.Jacobian.Gluing.Preparation.ec27162_10641_1_1368`, `OAI.NumberTheory.EffectiveVojta.Jacobian.Gluing.Preparation.ec27162_10641_1_1372`, `OAI.NumberTheory.EffectiveVojta.Jacobian.Gluing.Preparation.ec27162_10641_1_1375`, `OAI.NumberTheory.EffectiveVojta.Jacobian.Gluing.Preparation.ec27162_10641_1_1377`, `OAI.NumberTheory.EffectiveVojta.Jacobian.Gluing.Preparation.ec27162_10641_1_1380`, `OAI.NumberTheory.EffectiveVojta.Jacobian.Gluing.Preparation.ec27162_10641_1_1381`, `OAI.NumberTheory.EffectiveVojta.Jacobian.Gluing.Preparation.ec27162_10641_1_1382`, `OAI.NumberTheory.EffectiveVojta.Jacobian.Gluing.Preparation.ec27162_10641_1_1383`, `OAI.NumberTheory.EffectiveVojta.Jacobian.Gluing.Preparation.ec27162_10641_1_237`, `OAI.NumberTheory.EffectiveVojta.Jacobian.Gluing.Preparation.ec27162_10641_1_265`, `OAI.NumberTheory.EffectiveVojta.Jacobian.Gluing.Preparation.ec27162_10641_1_270`, `OAI.NumberTheory.EffectiveVojta.Jacobian.Gluing.Preparation.ec27162_10641_1_273`, `OAI.NumberTheory.EffectiveVojta.Jacobian.Gluing.Preparation.ec27162_10641_1_275`, `OAI.NumberTheory.EffectiveVojta.Jacobian.Gluing.Preparation.ec27162_10641_1_277`, `OAI.NumberTheory.EffectiveVojta.Jacobian.Gluing.Preparation.ec27162_10641_1_278`, `OAI.NumberTheory.EffectiveVojta.Jacobian.Gluing.Preparation.ec27162_10641_1_298`, `OAI.NumberTheory.EffectiveVojta.Jacobian.Gluing.Preparation.ec27162_10641_1_301`, `OAI.NumberTheory.EffectiveVojta.Jacobian.Gluing.Preparation.ec27162_10641_1_320`, `OAI.NumberTheory.EffectiveVojta.Jacobian.Gluing.Preparation.ec27162_10641_1_336`, `OAI.NumberTheory.EffectiveVojta.Jacobian.Gluing.Preparation.ec27162_10641_1_337`, `OAI.NumberTheory.EffectiveVojta.Jacobian.Gluing.Preparation.ec27162_10641_1_345`, `OAI.NumberTheory.EffectiveVojta.Jacobian.Gluing.Preparation.ec27162_10641_1_386`, `OAI.NumberTheory.EffectiveVojta.Jacobian.Gluing.Preparation.ec27162_10641_1_406`, `OAI.NumberTheory.EffectiveVojta.Jacobian.Gluing.Preparation.ec27162_10641_1_409`, `OAI.NumberTheory.EffectiveVojta.Jacobian.Gluing.Preparation.ec27162_10641_1_410`, `OAI.NumberTheory.EffectiveVojta.Jacobian.Gluing.Preparation.ec27162_10641_1_411`, `OAI.NumberTheory.EffectiveVojta.Jacobian.Gluing.Preparation.ec27162_10641_1_412`, `OAI.NumberTheory.EffectiveVojta.Jacobian.Gluing.Preparation.ec27162_10641_1_485` and 107 more.
--
--   **Sources.** They come from these modules of lean/OAI/NumberTheory, in whole or in part: [`EffectiveVojta_Jacobian_ShortRows`](https://github.com/openai/math/blob/0a7d702ba75db81ba09de7600adeefcd637588c1/lean/OAI/NumberTheory/EffectiveVojta/Jacobian/ShortRows.lean), [`EffectiveVojta_Jacobian_SingleTargetGluing`](https://github.com/openai/math/blob/0a7d702ba75db81ba09de7600adeefcd637588c1/lean/OAI/NumberTheory/EffectiveVojta/Jacobian/SingleTargetGluing.lean).
--
--   **Imports.** It imports the bundles `OAIQ844VE007`, `OAIQ844VE008`, `OAIQ844VE010`, `OAIQ844VE011` and `OAIQ844VE012` of this split.
--
--   **Imported by** (directly, in this split): the bundles `OAIQ844VE064`, `OAIQ844VE065`, `OAIQ844VE066`, `OAIQ844VE067`, `OAIQ844VE068` and `OAIQ844VE069`.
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
import Definitions.hex_69.hex_ad.Def_OAIQ844VE010
import Definitions.hex_70.hex_6c.Def_OAIQ844VE011
import Definitions.hex_07.hex_bf.Def_OAIQ844VE012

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

@[reducible] noncomputable def ec27162_8072_1_0 :
    Real → Real :=
  fun (H : Real) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale (nat_lit 10000000000) H

@[reducible] noncomputable def ec27162_8072_1_110 :
    Real → Real :=
  fun (H : Real) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale (nat_lit 1000000000) H

theorem ec27162_8072_1_146 :
    ∀ (H K : Real), @LT.lt.{0} Real Real.instLT OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.zero K → @LE.le.{0} Real Real.instLE K H → @LT.lt.{0} Real Real.instLT OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.zero H :=
  fun (H K : Real) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.chainSW OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.zero K H

@[reducible] noncomputable def ec27162_8072_1_166 :
    Zero.{0} Real :=
  @MulZeroClass.toZero.{0} Real ec27162_8072_1_32

@[reducible] noncomputable def ec27162_8072_1_376 :
    Real :=
  OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale (nat_lit 1048576) ec27162_8072_1_276

@[reducible] noncomputable def ec27162_8072_1_383 :
    Real :=
  OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale (nat_lit 833) ec27162_8072_1_276

@[reducible] noncomputable def ec27162_8072_1_386 :
    Real :=
  OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale (nat_lit 5865) ec27162_8072_1_276

@[reducible] noncomputable def ec27162_8072_1_388 :
    Real :=
  OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale (nat_lit 10000000000) ec27162_8072_1_276

@[reducible] noncomputable def ec27162_8072_1_389 :
    Real :=
  OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale (nat_lit 8246528) ec27162_8072_1_276

@[reducible] noncomputable def ec27162_8072_1_391 :
    Real :=
  OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale (nat_lit 5957) ec27162_8072_1_276

@[reducible] noncomputable def ec27162_8072_1_392 :
    Real :=
  OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale (nat_lit 10808888131583) ec27162_8072_1_276

@[reducible] noncomputable def ec27162_8072_1_402 :
    Real :=
  OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale (nat_lit 452864) ec27162_8072_1_276

theorem ec27162_8072_1_407 :
    ∀ (H b c : Real), @Eq.{1} Real (@HMul.hMul.{0, 0, 0} Real Real Real (@instHMul.{0} Real Real.instMul) ec27162_8072_1_276 b) c → @Eq.{1} Real (@HMul.hMul.{0, 0, 0} Real Real Real (@instHMul.{0} Real Real.instMul) (@HMul.hMul.{0, 0, 0} Real Real Real (@instHMul.{0} Real Real.instMul) H ec27162_8072_1_276) b) (@HMul.hMul.{0, 0, 0} Real Real Real (@instHMul.{0} Real Real.instMul) H c) :=
  fun (H : Real) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Monomial.Proof.takeL H ec27162_8072_1_276

@[reducible] noncomputable def ec27162_8072_1_417 :
    Real :=
  OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale (nat_lit 7) ec27162_8072_1_276

@[reducible] noncomputable def ec27162_8072_1_419 :
    Real :=
  OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale (nat_lit 288230376151711744) ec27162_8072_1_276

@[reducible] noncomputable def ec27162_8072_1_421 :
    Real :=
  OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale (nat_lit 10808888131584) ec27162_8072_1_276

@[reducible] noncomputable def ec27162_8072_1_425 :
    Real :=
  OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale (nat_lit 69) ec27162_8072_1_276

@[reducible] noncomputable def ec27162_8072_1_427 :
    Real :=
  OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale (nat_lit 70) ec27162_8072_1_276

@[reducible] noncomputable def ec27162_8072_1_430 :
    Real :=
  OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale (nat_lit 2921) ec27162_8072_1_276

@[reducible] noncomputable def ec27162_8072_1_434 :
    Real :=
  OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale (nat_lit 164930560) ec27162_8072_1_276

@[reducible] noncomputable def ec27162_8072_1_435 :
    Real :=
  OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale (nat_lit 52693) ec27162_8072_1_276

@[reducible] noncomputable def ec27162_8072_1_436 :
    Real :=
  OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale (nat_lit 20493) ec27162_8072_1_276

theorem ec27162_8072_1_443 :
    ∀ (c : Real), @LT.lt.{0} Real Real.instLT OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.zero ec27162_8072_1_276 → @LE.le.{0} Real Real.instLE ec27162_8072_1_276 c → @LT.lt.{0} Real Real.instLT OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.zero c :=
  OAI.NumberTheory.Transcendence.Arith.Scl.chainSW OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.zero ec27162_8072_1_276

theorem ec27162_8072_1_464 :
    ∀ (b c : Real), @LT.lt.{0} Real Real.instLT ec27162_8072_1_402 b → @LE.le.{0} Real Real.instLE b c → @LT.lt.{0} Real Real.instLT ec27162_8072_1_402 c :=
  OAI.NumberTheory.Transcendence.Arith.Scl.chainSW ec27162_8072_1_402

@[reducible] noncomputable def ec27162_8072_1_472 :
    Real :=
  OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg ec27162_8072_1_391

theorem ec27162_8072_1_494 :
    ∀ (b c : Real), @LT.lt.{0} Real Real.instLT ec27162_8072_1_434 b → @LE.le.{0} Real Real.instLE b c → @LT.lt.{0} Real Real.instLT ec27162_8072_1_434 c :=
  OAI.NumberTheory.Transcendence.Arith.Scl.chainSW ec27162_8072_1_434

@[reducible] noncomputable def ec27162_8072_1_549 :
    Real → Real → Real :=
  fun (B K : Real) ↦ ec27162_8072_1_342 K B

theorem ec27162_8072_1_782 :
    @Eq.{1} Real (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.Scale.K Bool.false (nat_lit 10000000000) (@OfNat.ofNat.{0} Nat (nat_lit 1) (instOfNatNat (nat_lit 1)))) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.add (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale (nat_lit 10) (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.Scale.K Bool.false (nat_lit 2) (@OfNat.ofNat.{0} Nat (nat_lit 1) (instOfNatNat (nat_lit 1))))) (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.Scale.K Bool.false (nat_lit 9765625) (@OfNat.ofNat.{0} Nat (nat_lit 1) (instOfNatNat (nat_lit 1))))) :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Rules.Scale.Kproduct Bool.false (nat_lit 10000000000) (nat_lit 10) (nat_lit 2) (nat_lit 9765625) (@Eq.refl.{1} Bool Bool.true) (@Eq.refl.{1} Bool Bool.true)

theorem ec27162_8072_1_786 :
    @Eq.{1} Real (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.Scale.K Bool.false (nat_lit 100) (@OfNat.ofNat.{0} Nat (nat_lit 1) (instOfNatNat (nat_lit 1)))) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.add (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale (nat_lit 2) (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.Scale.K Bool.false (nat_lit 2) (@OfNat.ofNat.{0} Nat (nat_lit 1) (instOfNatNat (nat_lit 1))))) (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.Scale.K Bool.false (nat_lit 25) (@OfNat.ofNat.{0} Nat (nat_lit 1) (instOfNatNat (nat_lit 1))))) :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Rules.Scale.Kproduct Bool.false (nat_lit 100) (nat_lit 2) (nat_lit 2) (nat_lit 25) (@Eq.refl.{1} Bool Bool.true) (@Eq.refl.{1} Bool Bool.true)

@[reducible] noncomputable def ec27162_8072_1_939 :
    Real → Real :=
  fun (H : Real) ↦ ec27162_8072_1_398 H ec27162_8072_1_276

@[reducible] noncomputable def ec27162_8072_1_944 :
    Real → Real :=
  fun (B : Real) ↦ ec27162_8072_1_409 B ec27162_8072_1_276

theorem ec27162_8072_1_962 :
    ∀ (H : Real), @Eq.{1} Real (@HMul.hMul.{0, 0, 0} Real Real Real (@instHMul.{0} Real Real.instMul) (@OfNat.ofNat.{0} Real (nat_lit 1) (@One.toOfNat1.{0} Real Real.instOne)) (ec27162_8072_1_939 H)) (ec27162_8072_1_939 H) :=
  fun (H : Real) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Monomial.Proof.left (ec27162_8072_1_939 H)

theorem ec27162_8072_1_1018 :
    ∀ (H : Real), @Eq.{1} Real (@HMul.hMul.{0, 0, 0} Real Real Real (@instHMul.{0} Real Real.instMul) (ec27162_8072_1_939 H) (@OfNat.ofNat.{0} Real (nat_lit 1) (@One.toOfNat1.{0} Real Real.instOne))) (ec27162_8072_1_939 H) :=
  fun (H : Real) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Monomial.Proof.right (ec27162_8072_1_939 H)

@[reducible] noncomputable def ec27162_8072_1_1057 :
    Real → Real → Real :=
  ec27162_8072_1_145 (@instHDiv.{0} Real (@DivInvMonoid.toDiv.{0} Real (@GroupWithZero.toDivInvMonoid.{0} Real ec27162_8072_1_340)))

@[reducible] noncomputable def ec27162_8072_1_1064 :
    Real → Real → Real :=
  ec27162_8072_1_145 (@instHDiv.{0} Real (@DivInvMonoid.toDiv.{0} Real (@GroupWithZero.toDivInvMonoid.{0} Real ec27162_8072_1_333)))

@[reducible] noncomputable def ec27162_8072_1_1079 :
    Real → Real :=
  fun (B : Real) ↦ ec27162_8072_1_342 ec27162_8072_1_276 (ec27162_8072_1_130 B)

@[reducible] noncomputable def ec27162_8072_1_1106 :
    Real :=
  ec27162_8072_1_132 ec27162_8072_1_936

theorem ec27162_8072_1_1107 :
    ∀ (B : Real), @Eq.{1} Real (ec27162_8072_1_1079 B) (@HMul.hMul.{0, 0, 0} Real Real Real (@instHMul.{0} Real Real.instMul) (ec27162_8072_1_1079 B) (@OfNat.ofNat.{0} Real (nat_lit 1) (@One.toOfNat1.{0} Real Real.instOne))) :=
  fun (B : Real) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Monomial.Proof.single (ec27162_8072_1_1079 B)

@[reducible] noncomputable def ec27162_8072_1_1133 :
    Real → Real → Real :=
  ec27162_8072_1_145 (@instHDiv.{0} Real (@DivInvMonoid.toDiv.{0} Real ec27162_8072_1_616))

theorem ec27162_8072_1_1142 :
    ∀ (H B z : Real), @Eq.{1} Real (ec27162_8072_1_398 H B) z → @Eq.{1} Real (ec27162_8072_1_551 H B) z → @Eq.{1} Real (ec27162_8072_1_398 H B) (ec27162_8072_1_551 H B) :=
  fun (H B : Real) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Monomial.Proof.join (ec27162_8072_1_398 H B) (ec27162_8072_1_551 H B)

@[reducible] noncomputable def ec27162_8072_1_1157 :
    Real :=
  ec27162_8072_1_112 (@One.toOfNat1.{0} Real (@InvOneClass.toOne.{0} Real ec27162_8072_1_888))

@[reducible] noncomputable def ec27162_8072_1_1169 :
    Real → Real → Real :=
  ec27162_8072_1_152 (@instHSub.{0} Real (@SubNegMonoid.toSub.{0} Real (@AddGroup.toSubNegMonoid.{0} Real (@AddCommGroup.toAddGroup.{0} Real (@NonUnitalNonAssocRing.toAddCommGroup.{0} Real ec27162_8072_1_351)))))

@[reducible] noncomputable def ec27162_8072_1_1181 :
    Real → Real → Real :=
  ec27162_8072_1_150 (@instHMul.{0} Real (@MulZeroClass.toMul.{0} Real (@MulZeroOneClass.toMulZeroClass.{0} Real (@MonoidWithZero.toMulZeroOneClass.{0} Real (@GroupWithZero.toMonoidWithZero.{0} Real ec27162_8072_1_333)))))

theorem ec27162_8072_1_1182 :
    ∀ {b : Real} {a' b' : Nat}, @Mathlib.Meta.NormNum.IsNat.{0} Real (@AddCommMonoidWithOne.toAddMonoidWithOne.{0} Real (@NonAssocSemiring.toAddCommMonoidWithOne.{0} Real (@Semiring.toNonAssocSemiring.{0} Real Real.semiring))) ec27162_8072_1_279 a' → @Mathlib.Meta.NormNum.IsNat.{0} Real (@AddCommMonoidWithOne.toAddMonoidWithOne.{0} Real (@NonAssocSemiring.toAddCommMonoidWithOne.{0} Real (@Semiring.toNonAssocSemiring.{0} Real Real.semiring))) b b' → @Eq.{1} Bool (Nat.ble b' a') Bool.false → @LT.lt.{0} Real (@Preorder.toLT.{0} Real (@PartialOrder.toPreorder.{0} Real Real.partialOrder)) ec27162_8072_1_279 b :=
  @Mathlib.Meta.NormNum.isNat_lt_true.{0} Real Real.semiring Real.partialOrder Real.instIsOrderedRing (@FloorSemiring.instCharZero.{0} Real ec27162_8072_1_107 Real.partialOrder ec27162_8072_1_181) ec27162_8072_1_279

@[reducible] noncomputable def ec27162_8072_1_1187 :
    Real → Real → Real :=
  fun (H B : Real) ↦ ec27162_8072_1_409 B (ec27162_8072_1_939 H)

theorem ec27162_8072_1_1233 :
    @PosMulReflectLT.{0} Real (@MulZeroClass.toMul.{0} Real ec27162_8072_1_32) (@MulZeroClass.toZero.{0} Real ec27162_8072_1_32) (@PartialOrder.toPreorder.{0} Real Real.partialOrder) :=
  @PosMulReflectLE.toPosMulReflectLT.{0} Real ec27162_8072_1_32 Real.partialOrder (@PosMulStrictMono.toPosMulReflectLE.{0} Real ec27162_8072_1_171 ec27162_8072_1_166 Real.linearOrder ec27162_8072_1_208)

@[reducible] noncomputable def ec27162_8072_1_1322 :
    Real → Real :=
  fun (B : Real) ↦ ec27162_8072_1_559 B ec27162_8072_1_1125

@[reducible] noncomputable def ec27162_8072_1_1356 :
    Real → Real :=
  fun (B : Real) ↦ ec27162_8072_1_342 (ec27162_8072_1_1079 B) ec27162_8072_1_276

theorem ec27162_8072_1_1363 :
    ∀ (H B c : Real), @Eq.{1} Real B (ec27162_8072_1_944 B) → @Eq.{1} Real H (ec27162_8072_1_939 H) → @Eq.{1} Real (@HMul.hMul.{0, 0, 0} Real Real Real (@instHMul.{0} Real Real.instMul) (ec27162_8072_1_944 B) (ec27162_8072_1_939 H)) c → @Eq.{1} Real (@HMul.hMul.{0, 0, 0} Real Real Real (@instHMul.{0} Real Real.instMul) B H) c :=
  fun (H B : Real) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Monomial.Proof.merge B H (ec27162_8072_1_944 B) (ec27162_8072_1_939 H)

theorem ec27162_8072_1_1372 :
    ∀ (H B c : Real), @Eq.{1} Real H (ec27162_8072_1_939 H) → @Eq.{1} Real B (ec27162_8072_1_944 B) → @Eq.{1} Real (@HMul.hMul.{0, 0, 0} Real Real Real (@instHMul.{0} Real Real.instMul) (ec27162_8072_1_939 H) (ec27162_8072_1_944 B)) c → @Eq.{1} Real (@HMul.hMul.{0, 0, 0} Real Real Real (@instHMul.{0} Real Real.instMul) H B) c :=
  fun (H B : Real) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Monomial.Proof.merge H B (ec27162_8072_1_939 H) (ec27162_8072_1_944 B)

theorem ec27162_8072_1_1388 :
    ∀ (B : Real), @Eq.{1} Real (ec27162_8072_1_1343 B) (@HMul.hMul.{0, 0, 0} Real Real Real (@instHMul.{0} Real Real.instMul) (ec27162_8072_1_1343 B) (@OfNat.ofNat.{0} Real (nat_lit 1) (@One.toOfNat1.{0} Real Real.instOne))) :=
  fun (B : Real) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Monomial.Proof.single (ec27162_8072_1_1343 B)

@[reducible] noncomputable def ec27162_8072_1_1395 :
    Real → Real :=
  fun (B : Real) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale (nat_lit 10) (ec27162_8072_1_1343 B)

@[reducible] noncomputable def ec27162_8072_1_1400 :
    Real → Real :=
  fun (B : Real) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale (nat_lit 100) (ec27162_8072_1_1343 B)

@[reducible] noncomputable def ec27162_8072_1_1407 :
    Real → Real :=
  fun (B : Real) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale (nat_lit 10) (ec27162_8072_1_1349 B)

@[reducible] noncomputable def ec27162_8072_1_1542 :
    Real → Real → Real :=
  fun (H B : Real) ↦ ec27162_8072_1_398 H (ec27162_8072_1_1356 B)

@[reducible] noncomputable def ec27162_8072_1_1562 :
    Real → Real → Real :=
  fun (H B : Real) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale (nat_lit 100) (ec27162_8072_1_1526 H B)

@[reducible] noncomputable def ec27162_8072_1_1576 :
    Real → Real → Real :=
  fun (H B : Real) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale (nat_lit 5) (ec27162_8072_1_1526 H B)

@[reducible] noncomputable def ec27162_8072_1_1650 :
    Real → Real :=
  fun (B : Real) ↦ ec27162_8072_1_342 (ec27162_8072_1_1343 B) ec27162_8072_1_276

@[reducible] noncomputable def ec27162_8072_1_1680 :
    Real → Real → Real :=
  fun (H B : Real) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.add ec27162_8072_1_276 (ec27162_8072_1_1535 H B)

@[reducible] noncomputable def ec27162_8072_1_1773 :
    Real → Real → Real :=
  fun (H B : Real) ↦ ec27162_8072_1_398 H (ec27162_8072_1_1650 B)

theorem ec27162_8072_1_2335 :
    ∀ (H : Real), @Eq.{1} Real (ec27162_8072_1_939 H) H :=
  fun (H : Real) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Monomial.Proof.join (ec27162_8072_1_939 H) H (ec27162_8072_1_939 H) (OAI.NumberTheory.Transcendence.Arith.Scl.Monomial.Proof.merge H ec27162_8072_1_276 (ec27162_8072_1_939 H) ec27162_8072_1_276 (ec27162_8072_1_939 H) (OAI.NumberTheory.Transcendence.Arith.Scl.Monomial.Proof.single H) (OAI.NumberTheory.Transcendence.Arith.Scl.Monomial.Proof.rfl' ec27162_8072_1_276) (ec27162_8072_1_1018 H)) (OAI.NumberTheory.Transcendence.Arith.Scl.Monomial.Proof.single H)

theorem ec27162_8072_1_2899 :
    ∀ (H B : Real), @Eq.{1} Real (ec27162_8072_1_398 H (ec27162_8072_1_1343 B)) (ec27162_8072_1_1526 H B) :=
  fun (H B : Real) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Monomial.Proof.join (ec27162_8072_1_398 H (ec27162_8072_1_1343 B)) (ec27162_8072_1_1526 H B) (ec27162_8072_1_1773 H B) (OAI.NumberTheory.Transcendence.Arith.Scl.Monomial.Proof.merge H (ec27162_8072_1_1343 B) (ec27162_8072_1_939 H) (ec27162_8072_1_1650 B) (ec27162_8072_1_1773 H B) (OAI.NumberTheory.Transcendence.Arith.Scl.Monomial.Proof.single H) (ec27162_8072_1_1388 B) (ec27162_8072_1_407 H (ec27162_8072_1_1650 B) (ec27162_8072_1_1650 B) (OAI.NumberTheory.Transcendence.Arith.Scl.Monomial.Proof.left (ec27162_8072_1_1650 B)))) (OAI.NumberTheory.Transcendence.Arith.Scl.Monomial.Proof.merge (ec27162_8072_1_1343 B) H (ec27162_8072_1_1650 B) (ec27162_8072_1_939 H) (ec27162_8072_1_1773 H B) (ec27162_8072_1_1388 B) (OAI.NumberTheory.Transcendence.Arith.Scl.Monomial.Proof.single H) (OAI.NumberTheory.Transcendence.Arith.Scl.Monomial.Proof.takeR H (ec27162_8072_1_1650 B) ec27162_8072_1_276 (ec27162_8072_1_1650 B) (OAI.NumberTheory.Transcendence.Arith.Scl.Monomial.Proof.right (ec27162_8072_1_1650 B))))

@[reducible] noncomputable def ec27162_8072_1_3396 :
    Real → Real → Real :=
  fun (H B : Real) ↦ ec27162_8072_1_1535 H B

@[reducible] noncomputable def ec27162_8072_1_3400 :
    Real → Real → Real :=
  fun (H B : Real) ↦ ec27162_8072_1_1680 H B

@[reducible] noncomputable def ec27162_8072_1_3411 :
    Real → Real → Real :=
  fun (H B : Real) ↦ ec27162_8072_1_569 H B

@[reducible] noncomputable def ec27162_8072_1_3414 :
    Real → Real → Real :=
  fun (H B : Real) ↦ ec27162_8072_1_551 H B

@[reducible] noncomputable def ec27162_8072_1_3438 :
    Real → Real → Real :=
  fun (H B : Real) ↦ ec27162_8072_1_1786 H B

theorem ec27162_8072_1_3448 :
    ∀ (H B : Real), Not (@LE.le.{0} Real (@Preorder.toLE.{0} Real Real.instPreorder) (ec27162_8072_1_1786 H B) (ec27162_8072_1_569 H B)) → @LT.lt.{0} Real Real.instLT (ec27162_8072_1_3411 H B) (ec27162_8072_1_3438 H B) :=
  fun (H B : Real) (h : Not (@LE.le.{0} Real (@Preorder.toLE.{0} Real Real.instPreorder) (ec27162_8072_1_1786 H B) (ec27162_8072_1_569 H B))) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Asym.realNLe (ec27162_8072_1_3438 H B) (ec27162_8072_1_3411 H B) h

@[reducible] noncomputable def ec27162_8072_1_3458 :
    Real → Real → Real :=
  fun (H c : Real) ↦ ec27162_8072_1_793 H c

@[reducible] noncomputable def ec27162_8072_1_3482 :
    Real → Real → Real :=
  fun (H K : Real) ↦ ec27162_8072_1_1544 H K

@[reducible] noncomputable def ec27162_8072_1_3575 :
    Real → Real → Real :=
  fun (H K : Real) ↦ ec27162_8072_1_788 H K

@[reducible] noncomputable def ec27162_8072_1_3621 :
    Real → Real → Real :=
  fun (B K : Real) ↦ ec27162_8072_1_549 B K

@[reducible] noncomputable def ec27162_8072_1_3726 :
    Real → Real → Real :=
  fun (H K : Real) ↦ ec27162_8072_1_3575 H K

@[reducible] noncomputable def ec27162_8072_1_3788 :
    Real → Real → Real :=
  fun (H K : Real) ↦ ec27162_8072_1_3482 H K

@[reducible] noncomputable def ec27162_8072_1_3972 :
    Real → Real → Real :=
  fun (H K : Real) ↦ ec27162_8072_1_3788 H K

@[reducible] noncomputable def ec27162_8072_1_3984 :
    Real → Real → Real :=
  fun (H K : Real) ↦ ec27162_8072_1_3726 H K

@[reducible] noncomputable def ec27162_8072_1_4079 :
    Real → Real → Real :=
  fun (H T : Real) ↦ ec27162_8072_1_1145 T H

@[reducible] noncomputable def ec27162_8072_1_4458 :
    Real → Real → Real :=
  fun (H T : Real) ↦ ec27162_8072_1_4134 H T

@[reducible] noncomputable def ec27162_8072_1_4847 :
    Real → Real → Real :=
  fun (H T : Real) ↦ ec27162_8072_1_4458 H T

@[reducible] noncomputable def ec27162_8072_1_5110 :
    Real → Real → Real :=
  fun (H T : Real) ↦ ec27162_8072_1_4847 H T

@[reducible] noncomputable def ec27162_8072_1_5408 :
    Real → Real → Real :=
  fun (H T : Real) ↦ ec27162_8072_1_5110 H T

/-! ## Lift -/

@[reducible] noncomputable def ec27162_10641_1_99 :
    Mul.{0} Real :=
  @Distrib.toMul.{0} Real (@instDistribOfSemiring.{0} Real ec27162_10641_1_0)

theorem ec27162_10641_1_182 :
    ∀ (B J : Real), @LT.lt.{0} Real Real.instLT (@OfNat.ofNat.{0} Real (nat_lit 0) (@Zero.toOfNat0.{0} Real Real.instZero)) (Real.exp (ec27162_10641_1_149 B J)) :=
  fun (B J : Real) ↦ Real.exp_pos (ec27162_10641_1_149 B J)

theorem ec27162_10641_1_204 :
    ∀ (B J : Real), @Eq.{1} Real (ec27162_10641_1_178 B J) (@HMul.hMul.{0, 0, 0} Real Real Real (@instHMul.{0} Real Real.instMul) (ec27162_10641_1_178 B J) (@OfNat.ofNat.{0} Real (nat_lit 1) (@One.toOfNat1.{0} Real Real.instOne))) :=
  fun (B J : Real) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Monomial.Proof.single (ec27162_10641_1_178 B J)

theorem ec27162_10641_1_205 :
    ∀ {a b c d : Real}, @PosMulMono.{0} Real ec27162_10641_1_99 Real.instZero Real.instPreorder → @MulPosMono.{0} Real ec27162_10641_1_99 Real.instZero Real.instPreorder → @LE.le.{0} Real (@Preorder.toLE.{0} Real Real.instPreorder) a b → @LE.le.{0} Real (@Preorder.toLE.{0} Real Real.instPreorder) c d → @LE.le.{0} Real (@Preorder.toLE.{0} Real Real.instPreorder) (@OfNat.ofNat.{0} Real (nat_lit 0) (@Zero.toOfNat0.{0} Real Real.instZero)) c → @LE.le.{0} Real (@Preorder.toLE.{0} Real Real.instPreorder) (@OfNat.ofNat.{0} Real (nat_lit 0) (@Zero.toOfNat0.{0} Real Real.instZero)) b → @LE.le.{0} Real (@Preorder.toLE.{0} Real Real.instPreorder) (@HMul.hMul.{0, 0, 0} Real Real Real (@instHMul.{0} Real ec27162_10641_1_99) a c) (@HMul.hMul.{0, 0, 0} Real Real Real (@instHMul.{0} Real ec27162_10641_1_99) b d) :=
  @mul_le_mul.{0} Real ec27162_10641_1_99 Real.instZero Real.instPreorder

@[reducible] noncomputable def ec27162_10641_1_237 :
    Real → Real :=
  @abs.{0} Real (@DistribLattice.toLattice.{0} Real (@instDistribLatticeOfLinearOrder.{0} Real Real.linearOrder)) (@AddGroupWithOne.toAddGroup.{0} Real ec27162_10641_1_36)

@[reducible] noncomputable def ec27162_10641_1_265 :
    Real → Real → Real :=
  ec27162_10641_1_51 (@instHMul.{0} Real ec27162_10641_1_99)

@[reducible] noncomputable def ec27162_10641_1_270 :
    Int → Real :=
  @Int.cast.{0} Real (@AddGroupWithOne.toIntCast.{0} Real (@AddCommGroupWithOne.toAddGroupWithOne.{0} Real (@NonAssocRing.toAddCommGroupWithOne.{0} Real ec27162_10641_1_53)))

@[reducible] noncomputable def ec27162_10641_1_273 :
    Int → Real :=
  fun (a : Int) ↦ ec27162_10641_1_270 a

@[reducible] noncomputable def ec27162_10641_1_275 :
    Int → Real :=
  fun (w : Int) ↦ ec27162_10641_1_270 w

@[reducible] noncomputable def ec27162_10641_1_277 :
    Int → Real :=
  fun (d : Int) ↦ ec27162_10641_1_270 d

@[reducible] noncomputable def ec27162_10641_1_278 :
    Int → Real :=
  fun (u : Int) ↦ ec27162_10641_1_270 u

@[reducible] noncomputable def ec27162_10641_1_298 :
    Real → Nat → Real :=
  ec27162_10641_1_45 (ec27162_10641_1_34 (@NPow.toPow.{0} Real (@Monoid.toNPow.{0} Real (@Semiring.toMonoid.{0} Real ec27162_10641_1_0))))

@[reducible] noncomputable def ec27162_10641_1_301 :
    Int → Int → Real :=
  fun (u a : Int) ↦ ec27162_10641_1_125 (ec27162_10641_1_177 u a)

@[reducible] noncomputable def ec27162_10641_1_320 :
    Real → Real → Real :=
  ec27162_10641_1_47 (@instHAdd.{0} Real (@AddSemigroup.toAdd.{0} Real (@AddMonoid.toAddSemigroup.{0} Real (@AddMonoidWithOne.toAddMonoid.{0} Real (@AddGroupWithOne.toAddMonoidWithOne.{0} Real ec27162_10641_1_36)))))

@[reducible] noncomputable def ec27162_10641_1_336 :
    Real → Real → Real :=
  ec27162_10641_1_47 (@instHAdd.{0} Real ec27162_10641_1_249)

@[reducible] noncomputable def ec27162_10641_1_337 :
    Real → Real → Real :=
  ec27162_10641_1_51 (@instHMul.{0} Real (@Distrib.toMul.{0} Real (@NonUnitalNonAssocSemiring.toDistrib.{0} Real (@NonUnitalNonAssocRing.toNonUnitalNonAssocSemiring.{0} Real (@NonAssocRing.toNonUnitalNonAssocRing.{0} Real ec27162_10641_1_53)))))

@[reducible] noncomputable def ec27162_10641_1_345 :
    Int → Real :=
  fun (θ : Int) ↦ ec27162_10641_1_237 (ec27162_10641_1_132 θ)

theorem ec27162_10641_1_382 :
    ∀ (B J : Real) (L : Nat), @Eq.{1} Real (ec27162_10641_1_366 B J L) (@HMul.hMul.{0, 0, 0} Real Real Real (@instHMul.{0} Real Real.instMul) (ec27162_10641_1_366 B J L) (@OfNat.ofNat.{0} Real (nat_lit 1) (@One.toOfNat1.{0} Real Real.instOne))) :=
  fun (B J : Real) (L : Nat) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Monomial.Proof.single (ec27162_10641_1_366 B J L)

@[reducible] noncomputable def ec27162_10641_1_386 :
    Nat → Int → Real :=
  fun (L : Nat) (θ : Int) ↦ ec27162_10641_1_298 (ec27162_10641_1_132 θ) L

@[reducible] noncomputable def ec27162_10641_1_406 :
    Int → Real :=
  fun (d : Int) ↦ ec27162_10641_1_237 (ec27162_10641_1_277 d)

@[reducible] noncomputable def ec27162_10641_1_409 :
    Int → Real :=
  fun (w : Int) ↦ ec27162_10641_1_237 (ec27162_10641_1_275 w)

@[reducible] noncomputable def ec27162_10641_1_410 :
    Int → Real :=
  fun (u : Int) ↦ ec27162_10641_1_237 (ec27162_10641_1_278 u)

@[reducible] noncomputable def ec27162_10641_1_411 :
    Int → Real :=
  fun (a : Int) ↦ ec27162_10641_1_237 (ec27162_10641_1_273 a)

@[reducible] noncomputable def ec27162_10641_1_412 :
    Nat → Int → Real :=
  fun (L : Nat) (θ : Int) ↦ ec27162_10641_1_270 (ec27162_10641_1_280 L θ)

theorem ec27162_10641_1_438 :
    ∀ (B J y a b c : Real), @Eq.{1} Real (ec27162_10641_1_432 B J) a → @Eq.{1} Real y b → @Eq.{1} Real (@HMul.hMul.{0, 0, 0} Real Real Real (@instHMul.{0} Real Real.instMul) a b) c → @Eq.{1} Real (@HMul.hMul.{0, 0, 0} Real Real Real (@instHMul.{0} Real Real.instMul) (ec27162_10641_1_432 B J) y) c :=
  fun (B J : Real) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Monomial.Proof.merge (ec27162_10641_1_432 B J)

@[reducible] noncomputable def ec27162_10641_1_485 :
    Int → Int → Real → Real :=
  fun (u a : Int) ↦ ec27162_10641_1_320 (ec27162_10641_1_301 u a)

@[reducible] noncomputable def ec27162_10641_1_501 :
    Real → Real → Real → Real :=
  fun (B J : Real) ↦ ec27162_10641_1_110 (ec27162_10641_1_432 B J)

@[reducible] noncomputable def ec27162_10641_1_519 :
    Nat → Int → Int → Real :=
  fun (L : Nat) (θ d : Int) ↦ ec27162_10641_1_270 (ec27162_10641_1_358 L θ d)

@[reducible] noncomputable def ec27162_10641_1_523 :
    Real → Real → Nat → Real :=
  fun (B J : Real) (L : Nat) ↦ ec27162_10641_1_465 B J L ec27162_10641_1_81

theorem ec27162_10641_1_524 :
    ∀ (B J : Real) (L : Nat), @LT.lt.{0} Real (@Preorder.toLT.{0} Real (@PartialOrder.toPreorder.{0} Real Real.partialOrder)) (@OfNat.ofNat.{0} Real (nat_lit 0) (@Zero.toOfNat0.{0} Real (@MulZeroClass.toZero.{0} Real (@MulZeroOneClass.toMulZeroClass.{0} Real (@MonoidWithZero.toMulZeroOneClass.{0} Real (@Semiring.toMonoidWithZero.{0} Real Real.semiring)))))) (@HPow.hPow.{0, 0, 0} Real Nat Real (@instHPow.{0, 0} Real Nat (@NPow.toPow.{0} Real (@Monoid.toNPow.{0} Real (@MonoidWithZero.toMonoid.{0} Real (@Semiring.toMonoidWithZero.{0} Real Real.semiring))))) (ec27162_10641_1_178 B J) L) :=
  fun (B J : Real) (L : Nat) ↦ @pow_pos.{0} Real (@Semiring.toMonoidWithZero.{0} Real Real.semiring) Real.partialOrder (ec27162_10641_1_178 B J) ec27162_10641_1_65 (@IsStrictOrderedRing.toZeroLEOneClass.{0} Real Real.semiring Real.partialOrder Real.instIsStrictOrderedRing) (ec27162_10641_1_182 B J) L

@[reducible] noncomputable def ec27162_10641_1_525 :
    Nat → Int → Real :=
  fun (L : Nat) (θ : Int) ↦ ec27162_10641_1_237 (ec27162_10641_1_386 L θ)

@[reducible] noncomputable def ec27162_10641_1_537 :
    Nat → Int → Int → Int → Real :=
  fun (L : Nat) (θ d w : Int) ↦ ec27162_10641_1_125 (ec27162_10641_1_466 L θ d w)

@[reducible] noncomputable def ec27162_10641_1_541 :
    Nat → Int → Real :=
  fun (L : Nat) (θ : Int) ↦ ec27162_10641_1_298 (ec27162_10641_1_345 θ) L

@[reducible] noncomputable def ec27162_10641_1_608 :
    Nat → Int → Real → Real :=
  fun (L : Nat) (θ : Int) ↦ ec27162_10641_1_337 (ec27162_10641_1_386 L θ)

@[reducible] noncomputable def ec27162_10641_1_621 :
    Nat → Int → Real → Real :=
  fun (L : Nat) (θ : Int) ↦ ec27162_10641_1_337 (ec27162_10641_1_412 L θ)

@[reducible] noncomputable def ec27162_10641_1_626 :
    Int → Int → Real :=
  fun (u a : Int) ↦ ec27162_10641_1_337 (ec27162_10641_1_278 u) (ec27162_10641_1_273 a)

@[reducible] noncomputable def ec27162_10641_1_645 :
    Real → Real → Nat → Real :=
  fun (B J : Real) (L : Nat) ↦ ec27162_10641_1_314 B J (ec27162_10641_1_523 B J L)

@[reducible] noncomputable def ec27162_10641_1_649 :
    Nat → Int → Int → Real → Real :=
  fun (L : Nat) (θ d : Int) ↦ ec27162_10641_1_337 (ec27162_10641_1_519 L θ d)

@[reducible] noncomputable def ec27162_10641_1_667 :
    Nat → Int → Int → Real :=
  fun (L : Nat) (θ d : Int) ↦ ec27162_10641_1_608 L θ (ec27162_10641_1_277 d)

@[reducible] noncomputable def ec27162_10641_1_688 :
    Int → Int → Real → Real :=
  fun (u a : Int) ↦ ec27162_10641_1_320 (ec27162_10641_1_626 u a)

@[reducible] noncomputable def ec27162_10641_1_691 :
    Int → Int → Real :=
  fun (u a : Int) ↦ ec27162_10641_1_265 (ec27162_10641_1_410 u) (ec27162_10641_1_411 a)

@[reducible] noncomputable def ec27162_10641_1_708 :
    Real → Real → Nat → Real :=
  fun (B J : Real) (L : Nat) ↦ ec27162_10641_1_314 B J (ec27162_10641_1_645 B J L)

@[reducible] noncomputable def ec27162_10641_1_719 :
    Nat → Int → Int → Real :=
  fun (L : Nat) (θ d : Int) ↦ ec27162_10641_1_265 (ec27162_10641_1_541 L θ) (ec27162_10641_1_406 d)

@[reducible] noncomputable def ec27162_10641_1_721 :
    Nat → Int → Int → Real :=
  fun (L : Nat) (θ d : Int) ↦ ec27162_10641_1_265 (ec27162_10641_1_525 L θ) (ec27162_10641_1_406 d)

@[reducible] noncomputable def ec27162_10641_1_723 :
    Nat → Int → Int → Real → Real :=
  fun (L : Nat) (θ d : Int) ↦ ec27162_10641_1_337 (ec27162_10641_1_667 L θ d)

@[reducible] noncomputable def ec27162_10641_1_744 :
    Int → Int → Real → Real :=
  fun (u a : Int) ↦ ec27162_10641_1_336 (ec27162_10641_1_691 u a)

@[reducible] noncomputable def ec27162_10641_1_748 :
    Real → Real → Nat → Real :=
  fun (B J : Real) (L : Nat) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.add (ec27162_10641_1_432 B J) (ec27162_10641_1_665 B J L)

@[reducible] noncomputable def ec27162_10641_1_764 :
    Nat → Int → Int → Int → Real :=
  fun (L : Nat) (θ d w : Int) ↦ ec27162_10641_1_723 L θ d (ec27162_10641_1_275 w)

@[reducible] noncomputable def ec27162_10641_1_786 :
    Nat → Int → Int → Int → Real :=
  fun (L : Nat) (θ d w : Int) ↦ ec27162_10641_1_85 (ec27162_10641_1_764 L θ d w)

@[reducible] noncomputable def ec27162_10641_1_810 :
    Nat → Int → Int → Int → Real :=
  fun (L : Nat) (θ d w : Int) ↦ ec27162_10641_1_265 (ec27162_10641_1_237 (ec27162_10641_1_667 L θ d)) (ec27162_10641_1_409 w)

@[reducible] noncomputable def ec27162_10641_1_818 :
    Nat → Int → Int → Int → Real :=
  fun (L : Nat) (θ d w : Int) ↦ ec27162_10641_1_265 (ec27162_10641_1_719 L θ d) (ec27162_10641_1_409 w)

theorem ec27162_10641_1_836 :
    ∀ (B J : Real) (L : Nat), @Eq.{1} Real (@HMul.hMul.{0, 0, 0} Real Real Real (@instHMul.{0} Real Real.instMul) (ec27162_10641_1_523 B J L) (@HMul.hMul.{0, 0, 0} Real Real Real (@instHMul.{0} Real Real.instMul) (ec27162_10641_1_178 B J) ec27162_10641_1_81)) (@HMul.hMul.{0, 0, 0} Real Real Real (@instHMul.{0} Real Real.instMul) (ec27162_10641_1_178 B J) (ec27162_10641_1_523 B J L)) :=
  fun (B J : Real) (L : Nat) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Monomial.Proof.takeR (ec27162_10641_1_178 B J) (ec27162_10641_1_523 B J L) ec27162_10641_1_81 (ec27162_10641_1_523 B J L) (OAI.NumberTheory.Transcendence.Arith.Scl.Monomial.Proof.right (ec27162_10641_1_523 B J L))

@[reducible] noncomputable def ec27162_10641_1_858 :
    Nat → Int → Int → Int → Int → Int → Real :=
  fun (L : Nat) (θ d u a w : Int) ↦ ec27162_10641_1_688 u a (ec27162_10641_1_764 L θ d w)

@[reducible] noncomputable def ec27162_10641_1_861 :
    Nat → Int → Int → Int → Int → Int → Real :=
  fun (L : Nat) (θ d u a w : Int) ↦ ec27162_10641_1_43 (ec27162_10641_1_858 L θ d u a w)

@[reducible] noncomputable def ec27162_10641_1_865 :
    Nat → Int → Int → Int → Int → Int → Real :=
  fun (L : Nat) (θ d u a w : Int) ↦ ec27162_10641_1_336 (ec27162_10641_1_85 (ec27162_10641_1_626 u a)) (ec27162_10641_1_786 L θ d w)

@[reducible] noncomputable def ec27162_10641_1_879 :
    Nat → Int → Int → Int → Int → Int → Real :=
  fun (L : Nat) (θ d u a w : Int) ↦ ec27162_10641_1_744 u a (ec27162_10641_1_818 L θ d w)

theorem ec27162_10641_1_1306 :
    ∀ (B J : Real), @Eq.{1} Real (ec27162_10641_1_178 B J) (@HMul.hMul.{0, 0, 0} Real Real Real (@instHMul.{0} Real Real.instMul) (ec27162_10641_1_178 B J) (@OfNat.ofNat.{0} Real (nat_lit 1) (@One.toOfNat1.{0} Real Real.instOne))) :=
  fun (B J : Real) ↦ ec27162_10641_1_204 B J

@[reducible] noncomputable def ec27162_10641_1_1311 :
    Real → Real → Real :=
  fun (B J : Real) ↦ ec27162_10641_1_149 B J

@[reducible] noncomputable def ec27162_10641_1_1314 :
    Real → Real → Real → Real :=
  fun (B J : Real) ↦ ec27162_10641_1_501 B J

theorem ec27162_10641_1_1316 :
    ∀ (B J y a b c : Real), @Eq.{1} Real (ec27162_10641_1_432 B J) a → @Eq.{1} Real y b → @Eq.{1} Real (@HMul.hMul.{0, 0, 0} Real Real Real (@instHMul.{0} Real Real.instMul) a b) c → @Eq.{1} Real (@HMul.hMul.{0, 0, 0} Real Real Real (@instHMul.{0} Real Real.instMul) (ec27162_10641_1_432 B J) y) c :=
  fun (B J : Real) ↦ ec27162_10641_1_438 B J

@[reducible] noncomputable def ec27162_10641_1_1317 :
    Real → Real → Real :=
  fun (B J : Real) ↦ ec27162_10641_1_432 B J

@[reducible] noncomputable def ec27162_10641_1_1318 :
    Real → Real → Nat → Real :=
  fun (B J : Real) (L : Nat) ↦ ec27162_10641_1_762 B J L

@[reducible] noncomputable def ec27162_10641_1_1319 :
    Real → Real → Nat → Real :=
  fun (B J : Real) (L : Nat) ↦ ec27162_10641_1_523 B J L

@[reducible] noncomputable def ec27162_10641_1_1320 :
    Real → Real → Nat → Real :=
  fun (B J : Real) (L : Nat) ↦ ec27162_10641_1_748 B J L

theorem ec27162_10641_1_1321 :
    ∀ (B J : Real) (L : Nat), @Eq.{1} Real (ec27162_10641_1_366 B J L) (@HMul.hMul.{0, 0, 0} Real Real Real (@instHMul.{0} Real Real.instMul) (ec27162_10641_1_366 B J L) (@OfNat.ofNat.{0} Real (nat_lit 1) (@One.toOfNat1.{0} Real Real.instOne))) :=
  fun (B J : Real) (L : Nat) ↦ ec27162_10641_1_382 B J L

@[reducible] noncomputable def ec27162_10641_1_1322 :
    Real → Real → Nat → Real :=
  fun (B J : Real) (L : Nat) ↦ ec27162_10641_1_366 B J L

@[reducible] noncomputable def ec27162_10641_1_1325 :
    Real → Real → Nat → Real :=
  fun (B J : Real) (L : Nat) ↦ ec27162_10641_1_645 B J L

@[reducible] noncomputable def ec27162_10641_1_1326 :
    Real → Real → Nat → Real :=
  fun (B J : Real) (L : Nat) ↦ ec27162_10641_1_708 B J L

theorem ec27162_10641_1_1327 :
    ∀ (B J : Real) (L : Nat), @Eq.{1} Real (@HMul.hMul.{0, 0, 0} Real Real Real (@instHMul.{0} Real Real.instMul) (ec27162_10641_1_523 B J L) (@HMul.hMul.{0, 0, 0} Real Real Real (@instHMul.{0} Real Real.instMul) (ec27162_10641_1_178 B J) ec27162_10641_1_81)) (@HMul.hMul.{0, 0, 0} Real Real Real (@instHMul.{0} Real Real.instMul) (ec27162_10641_1_178 B J) (ec27162_10641_1_523 B J L)) :=
  fun (B J : Real) (L : Nat) ↦ ec27162_10641_1_836 B J L

@[reducible] noncomputable def ec27162_10641_1_1330 :
    Real → Real → Nat → Real :=
  fun (B J : Real) (L : Nat) ↦ ec27162_10641_1_665 B J L

theorem ec27162_10641_1_1359 :
    ∀ (B J y a b c : Real), @Eq.{1} Real (ec27162_10641_1_432 B J) a → @Eq.{1} Real y b → @Eq.{1} Real (@HMul.hMul.{0, 0, 0} Real Real Real (@instHMul.{0} Real Real.instMul) a b) c → @Eq.{1} Real (@HMul.hMul.{0, 0, 0} Real Real Real (@instHMul.{0} Real Real.instMul) (ec27162_10641_1_432 B J) y) c :=
  fun (B J : Real) ↦ ec27162_10641_1_1316 B J

@[reducible] noncomputable def ec27162_10641_1_1360 :
    Real → Real → Real :=
  fun (B J : Real) ↦ ec27162_10641_1_1317 B J

@[reducible] noncomputable def ec27162_10641_1_1365 :
    Real → Real → Real :=
  fun (B J : Real) ↦ ec27162_10641_1_1311 B J

theorem ec27162_10641_1_1367 :
    ∀ (B J : Real), @Eq.{1} Real (ec27162_10641_1_178 B J) (@HMul.hMul.{0, 0, 0} Real Real Real (@instHMul.{0} Real Real.instMul) (ec27162_10641_1_178 B J) (@OfNat.ofNat.{0} Real (nat_lit 1) (@One.toOfNat1.{0} Real Real.instOne))) :=
  fun (B J : Real) ↦ ec27162_10641_1_1306 B J

@[reducible] noncomputable def ec27162_10641_1_1368 :
    Real → Real → Real → Real :=
  fun (B J : Real) ↦ ec27162_10641_1_1314 B J

@[reducible] noncomputable def ec27162_10641_1_1372 :
    Real → Real → Nat → Real :=
  fun (B J : Real) (L : Nat) ↦ ec27162_10641_1_1325 B J L

@[reducible] noncomputable def ec27162_10641_1_1375 :
    Real → Real → Nat → Real :=
  fun (B J : Real) (L : Nat) ↦ ec27162_10641_1_1319 B J L

theorem ec27162_10641_1_1376 :
    ∀ (B J : Real) (L : Nat), @Eq.{1} Real (ec27162_10641_1_366 B J L) (@HMul.hMul.{0, 0, 0} Real Real Real (@instHMul.{0} Real Real.instMul) (ec27162_10641_1_366 B J L) (@OfNat.ofNat.{0} Real (nat_lit 1) (@One.toOfNat1.{0} Real Real.instOne))) :=
  fun (B J : Real) (L : Nat) ↦ ec27162_10641_1_1321 B J L

@[reducible] noncomputable def ec27162_10641_1_1377 :
    Real → Real → Nat → Real :=
  fun (B J : Real) (L : Nat) ↦ ec27162_10641_1_1318 B J L

theorem ec27162_10641_1_1378 :
    ∀ (B J : Real) (L : Nat), @Eq.{1} Real (@HMul.hMul.{0, 0, 0} Real Real Real (@instHMul.{0} Real Real.instMul) (ec27162_10641_1_523 B J L) (@HMul.hMul.{0, 0, 0} Real Real Real (@instHMul.{0} Real Real.instMul) (ec27162_10641_1_178 B J) ec27162_10641_1_81)) (@HMul.hMul.{0, 0, 0} Real Real Real (@instHMul.{0} Real Real.instMul) (ec27162_10641_1_178 B J) (ec27162_10641_1_523 B J L)) :=
  fun (B J : Real) (L : Nat) ↦ ec27162_10641_1_1327 B J L

@[reducible] noncomputable def ec27162_10641_1_1380 :
    Real → Real → Nat → Real :=
  fun (B J : Real) (L : Nat) ↦ ec27162_10641_1_1326 B J L

@[reducible] noncomputable def ec27162_10641_1_1381 :
    Real → Real → Nat → Real :=
  fun (B J : Real) (L : Nat) ↦ ec27162_10641_1_1322 B J L

@[reducible] noncomputable def ec27162_10641_1_1382 :
    Real → Real → Nat → Real :=
  fun (B J : Real) (L : Nat) ↦ ec27162_10641_1_1320 B J L

@[reducible] noncomputable def ec27162_10641_1_1383 :
    Real → Real → Nat → Real :=
  fun (B J : Real) (L : Nat) ↦ ec27162_10641_1_1330 B J L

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

@[reducible] noncomputable def ec30303_784_1_47 :
    Real :=
  OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale (nat_lit 10000000000) ec30303_784_1_27

theorem ec30303_784_1_75 :
    ∀ (x : Real), @Eq.{1} Real (@Nat.iterate.{1} Real Real.exp (@HAdd.hAdd.{0, 0, 0} Nat Nat Nat (@instHAdd.{0} Nat instAddNat) ec30303_784_1_16 ec30303_784_1_22) x) (@Nat.iterate.{1} Real Real.exp ec30303_784_1_16 (@Nat.iterate.{1} Real Real.exp ec30303_784_1_22 x)) :=
  ec30303_784_1_4 ec30303_784_1_16 ec30303_784_1_22

@[reducible] noncomputable def ec30303_784_1_96 :
    Nat :=
  ec30303_784_1_37 ec30303_784_1_16 ec30303_784_1_22

@[reducible] noncomputable def ec30303_784_1_106 :
    Real → Real :=
  ec30303_784_1_8 ec30303_784_1_96

theorem ec30303_784_1_119 :
    ∀ {c : Real}, @LE.le.{0} Real (@Preorder.toLE.{0} Real Real.instPreorder) (ec30303_784_1_0 (@Zero.toOfNat0.{0} Real ec30303_784_1_36)) ec30303_784_1_27 → @LE.le.{0} Real (@Preorder.toLE.{0} Real Real.instPreorder) ec30303_784_1_27 c → @LE.le.{0} Real (@Preorder.toLE.{0} Real Real.instPreorder) (ec30303_784_1_0 (@Zero.toOfNat0.{0} Real ec30303_784_1_36)) c :=
  @ec30303_784_1_2 (ec30303_784_1_0 (@Zero.toOfNat0.{0} Real ec30303_784_1_36)) ec30303_784_1_27

theorem ec30303_784_1_129 :
    ∀ (x : Real), @Eq.{1} Real (@Nat.iterate.{1} Real Real.exp (@HAdd.hAdd.{0, 0, 0} Nat Nat Nat (@instHAdd.{0} Nat instAddNat) ec30303_784_1_25 ec30303_784_1_96) x) (@Nat.iterate.{1} Real Real.exp ec30303_784_1_25 (@Nat.iterate.{1} Real Real.exp ec30303_784_1_96 x)) :=
  ec30303_784_1_4 ec30303_784_1_25 ec30303_784_1_96

theorem ec30303_784_1_140 :
    ∀ {b c : Real}, @LE.le.{0} Real (@Preorder.toLE.{0} Real Real.instPreorder) ec30303_784_1_134 b → @LE.le.{0} Real (@Preorder.toLE.{0} Real Real.instPreorder) b c → @LE.le.{0} Real (@Preorder.toLE.{0} Real Real.instPreorder) ec30303_784_1_134 c :=
  @ec30303_784_1_2 ec30303_784_1_134

@[reducible] noncomputable def ec30303_784_1_142 :
    Nat :=
  ec30303_784_1_37 ec30303_784_1_25 ec30303_784_1_96

@[reducible] noncomputable def ec30303_784_1_146 :
    Real → Real :=
  ec30303_784_1_8 ec30303_784_1_142

theorem ec30303_784_1_158 :
    ∀ (f : Nat → Prop), @Eq.{1} Nat ec30303_784_1_21 ec30303_784_1_142 → @Eq.{1} Prop (f ec30303_784_1_21) (f ec30303_784_1_142) :=
  @congrArg.{1, 1} Nat Prop ec30303_784_1_21 ec30303_784_1_142

theorem ec30303_784_1_192 :
    ∀ (x : Real), @LE.le.{0} Real Real.instLE (@Nat.iterate.{1} Real Real.exp ec30303_784_1_24 x) (@Nat.iterate.{1} Real Real.exp ec30303_784_1_22 x) :=
  @OAI.NumberTheory.EffectiveVojta.Jacobian.Gluing.tower ec30303_784_1_24 ec30303_784_1_22 (@of_decide_eq_true (@LE.le.{0} Nat instLENat ec30303_784_1_24 ec30303_784_1_22) ec30303_784_1_64 ((by (try delta Decidable.decide LE.le instLENat OfNat.ofNat instOfNatNat Nat.decLe); exact (@Eq.refl.{1} Bool Bool.true))))

theorem ec30303_784_1_193 :
    ∀ (x : Real), @LE.le.{0} Real Real.instLE (@Nat.iterate.{1} Real Real.exp ec30303_784_1_19 x) (@Nat.iterate.{1} Real Real.exp ec30303_784_1_22 x) :=
  @OAI.NumberTheory.EffectiveVojta.Jacobian.Gluing.tower ec30303_784_1_19 ec30303_784_1_22 (@of_decide_eq_true (@LE.le.{0} Nat instLENat ec30303_784_1_19 ec30303_784_1_22) ec30303_784_1_65 ((by (try delta Decidable.decide LE.le instLENat OfNat.ofNat instOfNatNat Nat.decLe); exact (@Eq.refl.{1} Bool Bool.true))))

@[reducible] noncomputable def ec30303_784_1_218 :
    Real → Real → Real :=
  fun (A c : Real) ↦ ec30303_784_1_146 (ec30303_784_1_217 A c)

theorem ec30303_784_1_219 :
    ∀ (A c : Real), @LE.le.{0} Real Real.instLE (@Nat.iterate.{1} Real Real.exp ec30303_784_1_19 (ec30303_784_1_217 A c)) (@Nat.iterate.{1} Real Real.exp ec30303_784_1_22 (ec30303_784_1_217 A c)) :=
  fun (A c : Real) ↦ ec30303_784_1_193 (ec30303_784_1_217 A c)

@[reducible] noncomputable def ec30303_784_1_221 :
    Real → Real → Real :=
  fun (A c : Real) ↦ Real.exp (ec30303_784_1_217 A c)

@[reducible] noncomputable def ec30303_784_1_224 :
    Real → Real → Real :=
  fun (A c : Real) ↦ ec30303_784_1_106 (ec30303_784_1_217 A c)

@[reducible] noncomputable def ec30303_784_1_229 :
    Real → Real → Real :=
  fun (A c : Real) ↦ Real.exp (ec30303_784_1_222 A c)

@[reducible] noncomputable def ec30303_784_1_231 :
    Real → Real → Real :=
  fun (A c : Real) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.false (ec30303_784_1_222 A c)

@[reducible] noncomputable def ec30303_784_1_232 :
    Real → Real → Real :=
  fun (A c : Real) ↦ ec30303_784_1_69 (ec30303_784_1_222 A c) ec30303_784_1_26

@[reducible] noncomputable def ec30303_784_1_233 :
    Real → Real → Real :=
  fun (A c : Real) ↦ ec30303_784_1_40 (ec30303_784_1_222 A c) ec30303_784_1_120

@[reducible] noncomputable def ec30303_784_1_235 :
    Real → Real → Real :=
  fun (A c : Real) ↦ ec30303_784_1_50 (ec30303_784_1_222 A c) ec30303_784_1_99

@[reducible] noncomputable def ec30303_784_1_236 :
    Real → Real → Real :=
  fun (A c : Real) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.false (ec30303_784_1_221 A c)

@[reducible] noncomputable def ec30303_784_1_237 :
    Real → Real → Real :=
  fun (A c : Real) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.false (ec30303_784_1_229 A c)

@[reducible] noncomputable def ec30303_784_1_238 :
    Real → Real → Real :=
  fun (A c : Real) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.false (ec30303_784_1_232 A c)

theorem ec30303_784_1_240 :
    ∀ (A c : Real), @LE.le.{0} Real Real.instLE ec30303_784_1_27 c → @LE.le.{0} Real Real.instLE A (@HAdd.hAdd.{0, 0, 0} Real Real Real (@instHAdd.{0} Real (@AddZero.toAdd.{0} Real (@AddZeroClass.toAddZero.{0} Real ec30303_784_1_6))) A c) :=
  fun (A c : Real) (hc : @LE.le.{0} Real Real.instLE ec30303_784_1_27 c) ↦ @le_add_of_nonneg_right.{0} Real ec30303_784_1_6 Real.instLE ec30303_784_1_14 A c (@ec30303_784_1_119 c ec30303_784_1_78 hc)

theorem ec30303_784_1_272 :
    ∀ (A c : Real), @LE.le.{0} Real Real.instLE ec30303_784_1_134 A → @LE.le.{0} Real Real.instLE ec30303_784_1_27 c → @LE.le.{0} Real (@Preorder.toLE.{0} Real Real.instPreorder) ec30303_784_1_134 (ec30303_784_1_222 A c) :=
  fun (A c : Real) (hA : @LE.le.{0} Real Real.instLE ec30303_784_1_134 A) (hc : @LE.le.{0} Real Real.instLE ec30303_784_1_27 c) ↦ @ec30303_784_1_140 (ec30303_784_1_221 A c) (ec30303_784_1_222 A c) (@ec30303_784_1_140 (ec30303_784_1_217 A c) (ec30303_784_1_221 A c) (@ec30303_784_1_140 A (ec30303_784_1_217 A c) hA (ec30303_784_1_240 A c hc)) (OAI.NumberTheory.EffectiveVojta.Jacobian.Gluing.le_exp (ec30303_784_1_217 A c))) (ec30303_784_1_219 A c)

end OAI.NumberTheory.EffectiveVojta.Jacobian
end


