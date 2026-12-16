-- Prove2me | Definitions.hex_33.hex_76.Def_OAIQ844VE198
-- name    : OAIQ844VE198
-- status  : Definition
-- author  : @dbenbenn
-- created : 2026-12-16T18:12:51.759494+00:00
-- url     : https://prove2.me/theorems/33766010-a3de-5c98-9211-56d0d5686f53
-- title:
--   Definitions bundle OAIQ844VE198 of the split of OpenAI, Vojta's conjecture and strong Bombieri-Lang
-- statement:
--   A definitions bundle of the split of OpenAI's proof of `OAI.NumberTheory.EffectiveVojta.Solvers.solve_correct`, `OAI.NumberTheory.EffectiveVojta.Solvers.prescribed_correct` and `OAI.NumberTheory.EffectiveVojta.Solvers.coverage`, carved from OpenAI's openai/math development (OpenAI, *Vojta's conjecture and strong Bombieri-Lang*, OpenAI Math Release, December 11, 2026, result family 383, [github.com/openai/math](https://github.com/openai/math) at commit 0a7d702, Apache License 2.0) and ported to Lean 4.33.1 and Mathlib 0df444a. The declarations and their proofs are OpenAI's.
--
--   **Contents.** It holds 662 declarations of OpenAI's Lean: 301 definitions and 361 theorems. The definitions and types are `OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement.ec56481_1645_1_100`, `OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement.ec56481_1645_1_107`, `OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement.ec56481_1645_1_112`, `OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement.ec56481_1645_1_130`, `OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement.ec56481_1645_1_180`, `OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement.ec56481_1645_1_181`, `OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement.ec56481_1645_1_191`, `OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement.ec56481_1645_1_193`, `OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement.ec56481_1645_1_201`, `OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement.ec56481_1645_1_202`, `OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement.ec56481_1645_1_204`, `OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement.ec56481_1645_1_205`, `OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement.ec56481_1645_1_208`, `OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement.ec56481_1645_1_209`, `OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement.ec56481_1645_1_216`, `OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement.ec56481_1645_1_217`, `OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement.ec56481_1645_1_219`, `OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement.ec56481_1645_1_220`, `OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement.ec56481_1645_1_223`, `OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement.ec56481_1645_1_224`, `OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement.ec56481_1645_1_226`, `OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement.ec56481_1645_1_230`, `OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement.ec56481_1645_1_236`, `OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement.ec56481_1645_1_237`, `OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement.ec56481_1645_1_238`, `OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement.ec56481_1645_1_241`, `OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement.ec56481_1645_1_245`, `OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement.ec56481_1645_1_248`, `OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement.ec56481_1645_1_253`, `OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement.ec56481_1645_1_256`, `OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement.ec56481_1645_1_257`, `OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement.ec56481_1645_1_259`, `OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement.ec56481_1645_1_260`, `OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement.ec56481_1645_1_262`, `OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement.ec56481_1645_1_263`, `OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement.ec56481_1645_1_264`, `OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement.ec56481_1645_1_265`, `OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement.ec56481_1645_1_266`, `OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement.ec56481_1645_1_267`, `OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement.ec56481_1645_1_274` and 261 more.
--
--   **Sources.** They come from these modules of lean/OAI/NumberTheory, in whole or in part: [`EffectiveVojta_Obstruction_CongruentLabels`](https://github.com/openai/math/blob/0a7d702ba75db81ba09de7600adeefcd637588c1/lean/OAI/NumberTheory/EffectiveVojta/Obstruction/CongruentLabels.lean).
--
--   **Imports.** It imports the bundle `OAIQ844VE179` of this split.
--
--   **Imported by** (directly, in this split): the bundle `OAIQ844VE212`.
-- source:
--   OpenAI, Vojta's conjecture and strong Bombieri-Lang, OpenAI Math Release, December 11, 2026, https://github.com/openai/math (result family 383; paper: https://github.com/openai/math/blob/0a7d702ba75db81ba09de7600adeefcd637588c1/preprints/Vojtas-conjecture-and-strong-Bombieri-Lang-December-11-2026/paper.pdf; Apache License 2.0); definitions carved from lean/OAI/NumberTheory at commit 0a7d702

import Lean
import Mathlib.Algebra.BigOperators.Expect
import Mathlib.Algebra.MvPolynomial.Basic
import Mathlib.Algebra.MvPolynomial.CommRing
import Mathlib.Algebra.MvPolynomial.Equiv
import Mathlib.Algebra.MvPolynomial.Eval
import Mathlib.Algebra.MvPolynomial.Monad
import Mathlib.Algebra.Order.Archimedean.Real.Basic
import Mathlib.Algebra.Order.BigOperators.Expect
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Algebra.Order.BigOperators.Ring.Finset
import Mathlib.Algebra.Ring.TransferInstance
import Mathlib.Analysis.CStarAlgebra.ContinuousFunctionalCalculus.Order
import Mathlib.Analysis.CStarAlgebra.ContinuousFunctionalCalculus.Range
import Mathlib.Analysis.CStarAlgebra.GelfandNaimarkSegal
import Mathlib.Analysis.CStarAlgebra.Hom
import Mathlib.Analysis.Complex.Circle
import Mathlib.Analysis.Complex.ExponentialBounds
import Mathlib.Analysis.Distribution.SchwartzSpace.Basic
import Mathlib.Analysis.InnerProductSpace.Positive
import Mathlib.Analysis.InnerProductSpace.StarOrder
import Mathlib.Analysis.Matrix.Order
import Mathlib.Analysis.MeanInequalities
import Mathlib.Analysis.Normed.Algebra.Spectrum
import Mathlib.Analysis.Normed.Unbundled.RingSeminorm
import Mathlib.Analysis.SpecialFunctions.Log.Base
import Mathlib.Analysis.SpecialFunctions.Log.Basic
import Mathlib.Analysis.SpecialFunctions.Pow.Real
import Mathlib.Analysis.VonNeumannAlgebra.Basic
import Mathlib.Combinatorics.SimpleGraph.Paths
import Mathlib.Combinatorics.Young.YoungDiagram
import Mathlib.Data.Finsupp.Weight
import Mathlib.Data.List.Nodup
import Mathlib.Data.Matrix.Mul
import Mathlib.Data.Nat.Squarefree
import Mathlib.Data.Real.Basic
import Mathlib.Data.Set.Card
import Mathlib.Geometry.Manifold.IsManifold.Basic
import Mathlib.GroupTheory.FreeGroup.Basic
import Mathlib.GroupTheory.OrderOfElement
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
import Mathlib.NumberTheory.Chebyshev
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
import Mathlib.RingTheory.WittVector.Teichmuller
import Mathlib.RingTheory.WittVector.Truncated
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import Mathlib.Topology.Algebra.LinearMapCompletion
import Definitions.hex_9a.hex_1d.Def_OAIQ844VE179

section
-- module Solutions.OAIQ844VE.EffectiveVojta_Obstruction_CongruentLabels
attribute [-instance] _root_.AlgebraicGeometry.AffineSpace.instSmoothOverSchemeInferInstanceOverClass_solutions _root_.AlgebraicGeometry.IsSchemeTheoreticallyDominant.instToImage_solutions _root_.AlgebraicGeometry.Scheme.IdealSheafData.instIsIntegralSubschemeVanishingIdealClosureCarrierCarrierCommRingCatSingletonSet_solutions _root_.AlgebraicGeometry.Scheme.IdealSheafData.instIsReducedSubschemeVanishingIdeal_solutions _root_.AlgebraicGeometry.flat_fromSpecStalk _root_.DualNumber.localRing _root_.OAI.NumberTheory.Transcendence.Deep.instPreservesLimitsOfShapeArrowLeftFunc_solutions _root_.OAI.NumberTheory.Transcendence.Deep.instPreservesLimitsOfShapeArrowRightFunc_solutions _root_.OAI.NumberTheory.Transcendence.GA.Piece.instMulDeg0 _root_.OAI.NumberTheory.Transcendence.GA.Piece.instNatCastDeg0 _root_.OAI.NumberTheory.Transcendence.GA.Piece.instOneDeg0
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

/-!
# Choosing helpers

Construction of the fixed inputs for the obstruction. The helpers are chosen only once:
there is no dependence here on the probe degree parameter or on the auxiliary Witt prime.
-/

noncomputable section

namespace OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement

open Real (exp log)

variable (g : JetAgreement)

@[reducible] noncomputable def ec56481_1645_1_42 :
    Nat → Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.pos ec56481_1645_1_35

@[reducible] noncomputable def ec56481_1645_1_45 :
    Nat → Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.neg ec56481_1645_1_35

@[reducible] noncomputable def ec56481_1645_1_49 :
    Nat :=
  ec56481_1645_1_42 (nat_lit 1)

theorem ec56481_1645_1_50 :
    ∀ (s : OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 40000000004) ec56481_1645_1_35) (d : Nat) (x : Real) (t : OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 40000000004) d), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 40000000004) ec56481_1645_1_35 s (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 40000000004) d) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 40000000004) d x t) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 40000000004) ec56481_1645_1_35 s) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg x) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.neg ec56481_1645_1_35 d) :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.atomM (nat_lit 40000000004) ec56481_1645_1_35

theorem ec56481_1645_1_52 :
    ∀ (s : OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 40000000004) ec56481_1645_1_35), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 40000000004) ec56481_1645_1_35 s ec56481_1645_1_35 s :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.full (nat_lit 40000000004) ec56481_1645_1_35

@[reducible] noncomputable def ec56481_1645_1_53 :
    Nat :=
  ec56481_1645_1_45 (nat_lit 1)

theorem ec56481_1645_1_58 :
    ∀ (s : OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 40000000004) ec56481_1645_1_35) (d : Nat) (x : Real) (t : OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 40000000004) d), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 40000000004) ec56481_1645_1_35 s (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 40000000004) d) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 40000000004) d x t) → @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 40000000004) ec56481_1645_1_35 s d t :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.tail (nat_lit 40000000004) ec56481_1645_1_35

theorem ec56481_1645_1_59 :
    ∀ (s : OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 40000000004) ec56481_1645_1_35) (d : Nat) (x : Real) (t : OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 40000000004) d), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 40000000004) ec56481_1645_1_35 s (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 40000000004) d) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 40000000004) d x t) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 40000000004) ec56481_1645_1_35 s) x (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.pos ec56481_1645_1_35 d) :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.atomP (nat_lit 40000000004) ec56481_1645_1_35

@[reducible] noncomputable def ec56481_1645_1_61 :
    Nat → Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.pos ec56481_1645_1_55

@[reducible] noncomputable def ec56481_1645_1_69 :
    Nat :=
  ec56481_1645_1_45 ec56481_1645_1_4

@[reducible] noncomputable def ec56481_1645_1_71 :
    Nat :=
  ec56481_1645_1_42 ec56481_1645_1_4

@[reducible] noncomputable def ec56481_1645_1_74 :
    Nat :=
  Nat.add (nat_lit 0) ec56481_1645_1_49

@[reducible] noncomputable def ec56481_1645_1_75 :
    Nat :=
  Nat.mul (nat_lit 10000000000) ec56481_1645_1_53

@[reducible] noncomputable def ec56481_1645_1_80 :
    Nat → Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.pos ec56481_1645_1_68

@[reducible] noncomputable def ec56481_1645_1_81 :
    Nat → Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.neg ec56481_1645_1_68

theorem ec56481_1645_1_97 :
    ∀ (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement), And (@Eq.{1} Real (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.false (@Inv.inv.{0} Real Real.instInv (ec56481_1645_1_82 g))) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.false (ec56481_1645_1_82 g)))) (And (@LT.lt.{0} Real Real.instLT (@OfNat.ofNat.{0} Real (nat_lit 0) (@Zero.toOfNat0.{0} Real Real.instZero)) (ec56481_1645_1_82 g) → @LT.lt.{0} Real Real.instLT (@OfNat.ofNat.{0} Real (nat_lit 0) (@Zero.toOfNat0.{0} Real Real.instZero)) (@Inv.inv.{0} Real Real.instInv (ec56481_1645_1_82 g))) (And (@LT.lt.{0} Real Real.instLT (ec56481_1645_1_82 g) (@OfNat.ofNat.{0} Real (nat_lit 0) (@Zero.toOfNat0.{0} Real Real.instZero)) → @LT.lt.{0} Real Real.instLT (@Inv.inv.{0} Real Real.instInv (ec56481_1645_1_82 g)) (@OfNat.ofNat.{0} Real (nat_lit 0) (@Zero.toOfNat0.{0} Real Real.instZero))) (And (@LE.le.{0} Real Real.instLE (@OfNat.ofNat.{0} Real (nat_lit 0) (@Zero.toOfNat0.{0} Real Real.instZero)) (ec56481_1645_1_82 g) → @LE.le.{0} Real Real.instLE (@OfNat.ofNat.{0} Real (nat_lit 0) (@Zero.toOfNat0.{0} Real Real.instZero)) (@Inv.inv.{0} Real Real.instInv (ec56481_1645_1_82 g))) (@LE.le.{0} Real Real.instLE (ec56481_1645_1_82 g) (@OfNat.ofNat.{0} Real (nat_lit 0) (@Zero.toOfNat0.{0} Real Real.instZero)) → @LE.le.{0} Real Real.instLE (@Inv.inv.{0} Real Real.instInv (ec56481_1645_1_82 g)) (@OfNat.ofNat.{0} Real (nat_lit 0) (@Zero.toOfNat0.{0} Real Real.instZero)))))) :=
  fun (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Rules.inv_rules Bool.false (ec56481_1645_1_82 g)

@[reducible] noncomputable def ec56481_1645_1_99 :
    Nat :=
  Nat.mul (Nat.succ (nat_lit 9999999999)) ec56481_1645_1_74

@[reducible] noncomputable def ec56481_1645_1_100 :
    Nat :=
  Nat.mul (Nat.succ (nat_lit 9999999998)) ec56481_1645_1_74

theorem ec56481_1645_1_101 :
    ∀ (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement), @Eq.{1} Real (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.false (@Inv.inv.{0} Real Real.instInv (ec56481_1645_1_82 g))) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.false (ec56481_1645_1_82 g))) :=
  fun (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) ↦ (ec56481_1645_1_97 g).1

@[reducible] noncomputable def ec56481_1645_1_107 :
    Nat :=
  ec56481_1645_1_61 ec56481_1645_1_30

@[reducible] noncomputable def ec56481_1645_1_112 :
    Nat :=
  ec56481_1645_1_81 ec56481_1645_1_34

theorem ec56481_1645_1_119 :
    ∀ (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement), And (@LT.lt.{0} Real Real.instLT (@OfNat.ofNat.{0} Real (nat_lit 0) (@Zero.toOfNat0.{0} Real Real.instZero)) (OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement.H g) → @LT.lt.{0} Real Real.instLT (@OfNat.ofNat.{0} Real (nat_lit 0) (@Zero.toOfNat0.{0} Real Real.instZero)) (ec56481_1645_1_104 g) → @LT.lt.{0} Real Real.instLT (@OfNat.ofNat.{0} Real (nat_lit 0) (@Zero.toOfNat0.{0} Real Real.instZero)) (@HMul.hMul.{0, 0, 0} Real Real Real (@instHMul.{0} Real Real.instMul) (OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement.H g) (ec56481_1645_1_104 g))) (And (@LT.lt.{0} Real Real.instLT (@OfNat.ofNat.{0} Real (nat_lit 0) (@Zero.toOfNat0.{0} Real Real.instZero)) (OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement.H g) → @LT.lt.{0} Real Real.instLT (ec56481_1645_1_104 g) (@OfNat.ofNat.{0} Real (nat_lit 0) (@Zero.toOfNat0.{0} Real Real.instZero)) → @LT.lt.{0} Real Real.instLT (@HMul.hMul.{0, 0, 0} Real Real Real (@instHMul.{0} Real Real.instMul) (OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement.H g) (ec56481_1645_1_104 g)) (@OfNat.ofNat.{0} Real (nat_lit 0) (@Zero.toOfNat0.{0} Real Real.instZero))) (And (@LT.lt.{0} Real Real.instLT (OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement.H g) (@OfNat.ofNat.{0} Real (nat_lit 0) (@Zero.toOfNat0.{0} Real Real.instZero)) → @LT.lt.{0} Real Real.instLT (@OfNat.ofNat.{0} Real (nat_lit 0) (@Zero.toOfNat0.{0} Real Real.instZero)) (ec56481_1645_1_104 g) → @LT.lt.{0} Real Real.instLT (@HMul.hMul.{0, 0, 0} Real Real Real (@instHMul.{0} Real Real.instMul) (OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement.H g) (ec56481_1645_1_104 g)) (@OfNat.ofNat.{0} Real (nat_lit 0) (@Zero.toOfNat0.{0} Real Real.instZero))) (And (@LT.lt.{0} Real Real.instLT (OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement.H g) (@OfNat.ofNat.{0} Real (nat_lit 0) (@Zero.toOfNat0.{0} Real Real.instZero)) → @LT.lt.{0} Real Real.instLT (ec56481_1645_1_104 g) (@OfNat.ofNat.{0} Real (nat_lit 0) (@Zero.toOfNat0.{0} Real Real.instZero)) → @LT.lt.{0} Real Real.instLT (@OfNat.ofNat.{0} Real (nat_lit 0) (@Zero.toOfNat0.{0} Real Real.instZero)) (@HMul.hMul.{0, 0, 0} Real Real Real (@instHMul.{0} Real Real.instMul) (OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement.H g) (ec56481_1645_1_104 g))) (And (@LE.le.{0} Real Real.instLE (@OfNat.ofNat.{0} Real (nat_lit 0) (@Zero.toOfNat0.{0} Real Real.instZero)) (OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement.H g) → @LE.le.{0} Real Real.instLE (@OfNat.ofNat.{0} Real (nat_lit 0) (@Zero.toOfNat0.{0} Real Real.instZero)) (ec56481_1645_1_104 g) → @LE.le.{0} Real Real.instLE (@OfNat.ofNat.{0} Real (nat_lit 0) (@Zero.toOfNat0.{0} Real Real.instZero)) (@HMul.hMul.{0, 0, 0} Real Real Real (@instHMul.{0} Real Real.instMul) (OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement.H g) (ec56481_1645_1_104 g))) (And (@LE.le.{0} Real Real.instLE (@OfNat.ofNat.{0} Real (nat_lit 0) (@Zero.toOfNat0.{0} Real Real.instZero)) (OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement.H g) → @LE.le.{0} Real Real.instLE (ec56481_1645_1_104 g) (@OfNat.ofNat.{0} Real (nat_lit 0) (@Zero.toOfNat0.{0} Real Real.instZero)) → @LE.le.{0} Real Real.instLE (@HMul.hMul.{0, 0, 0} Real Real Real (@instHMul.{0} Real Real.instMul) (OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement.H g) (ec56481_1645_1_104 g)) (@OfNat.ofNat.{0} Real (nat_lit 0) (@Zero.toOfNat0.{0} Real Real.instZero))) (And (@LE.le.{0} Real Real.instLE (OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement.H g) (@OfNat.ofNat.{0} Real (nat_lit 0) (@Zero.toOfNat0.{0} Real Real.instZero)) → @LE.le.{0} Real Real.instLE (@OfNat.ofNat.{0} Real (nat_lit 0) (@Zero.toOfNat0.{0} Real Real.instZero)) (ec56481_1645_1_104 g) → @LE.le.{0} Real Real.instLE (@HMul.hMul.{0, 0, 0} Real Real Real (@instHMul.{0} Real Real.instMul) (OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement.H g) (ec56481_1645_1_104 g)) (@OfNat.ofNat.{0} Real (nat_lit 0) (@Zero.toOfNat0.{0} Real Real.instZero))) (And (@LE.le.{0} Real Real.instLE (OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement.H g) (@OfNat.ofNat.{0} Real (nat_lit 0) (@Zero.toOfNat0.{0} Real Real.instZero)) → @LE.le.{0} Real Real.instLE (ec56481_1645_1_104 g) (@OfNat.ofNat.{0} Real (nat_lit 0) (@Zero.toOfNat0.{0} Real Real.instZero)) → @LE.le.{0} Real Real.instLE (@OfNat.ofNat.{0} Real (nat_lit 0) (@Zero.toOfNat0.{0} Real Real.instZero)) (@HMul.hMul.{0, 0, 0} Real Real Real (@instHMul.{0} Real Real.instMul) (OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement.H g) (ec56481_1645_1_104 g))) (And (@LE.le.{0} Real Real.instLE (@OfNat.ofNat.{0} Real (nat_lit 0) (@Zero.toOfNat0.{0} Real Real.instZero)) (OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement.H g) → @LE.le.{0} Real Real.instLE (OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement.H g) (@OfNat.ofNat.{0} Real (nat_lit 0) (@Zero.toOfNat0.{0} Real Real.instZero)) → @Eq.{1} Real (@HMul.hMul.{0, 0, 0} Real Real Real (@instHMul.{0} Real Real.instMul) (OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement.H g) (ec56481_1645_1_104 g)) (@OfNat.ofNat.{0} Real (nat_lit 0) (@Zero.toOfNat0.{0} Real Real.instZero))) (And (@LE.le.{0} Real Real.instLE (@OfNat.ofNat.{0} Real (nat_lit 0) (@Zero.toOfNat0.{0} Real Real.instZero)) (ec56481_1645_1_104 g) → @LE.le.{0} Real Real.instLE (ec56481_1645_1_104 g) (@OfNat.ofNat.{0} Real (nat_lit 0) (@Zero.toOfNat0.{0} Real Real.instZero)) → @Eq.{1} Real (@HMul.hMul.{0, 0, 0} Real Real Real (@instHMul.{0} Real Real.instMul) (OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement.H g) (ec56481_1645_1_104 g)) (@OfNat.ofNat.{0} Real (nat_lit 0) (@Zero.toOfNat0.{0} Real Real.instZero))) (And (@LT.lt.{0} Real Real.instLT (@OfNat.ofNat.{0} Real (nat_lit 0) (@Zero.toOfNat0.{0} Real Real.instZero)) (@HMul.hMul.{0, 0, 0} Real Real Real (@instHMul.{0} Real Real.instMul) (OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement.H g) (ec56481_1645_1_104 g)) → @Eq.{1} Real (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.false (@HMul.hMul.{0, 0, 0} Real Real Real (@instHMul.{0} Real Real.instMul) (OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement.H g) (ec56481_1645_1_104 g))) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.add (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.false (OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement.H g)) (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.false (ec56481_1645_1_104 g)))) (@LT.lt.{0} Real Real.instLT (@HMul.hMul.{0, 0, 0} Real Real Real (@instHMul.{0} Real Real.instMul) (OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement.H g) (ec56481_1645_1_104 g)) (@OfNat.ofNat.{0} Real (nat_lit 0) (@Zero.toOfNat0.{0} Real Real.instZero)) → @Eq.{1} Real (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.false (@HMul.hMul.{0, 0, 0} Real Real Real (@instHMul.{0} Real Real.instMul) (OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement.H g) (ec56481_1645_1_104 g))) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.add (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.false (OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement.H g)) (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.false (ec56481_1645_1_104 g)))))))))))))) :=
  fun (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Rules.mul_rules Bool.false (OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement.H g) (ec56481_1645_1_104 g)

@[reducible] noncomputable def ec56481_1645_1_130 :
    Nat :=
  Nat.add ec56481_1645_1_75 ec56481_1645_1_71

theorem ec56481_1645_1_154 :
    ∀ (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) (d : Nat) (x : Real) (t : OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 40000000004) d), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 40000000004) ec56481_1645_1_35 (ec56481_1645_1_125 g) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 40000000004) d) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 40000000004) d x t) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 40000000004) ec56481_1645_1_35 (ec56481_1645_1_125 g)) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg x) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.neg ec56481_1645_1_35 d) :=
  fun (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) ↦ ec56481_1645_1_50 (ec56481_1645_1_125 g)

theorem ec56481_1645_1_155 :
    ∀ (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) (d : Nat) (x : Real) (t : OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 40000000004) d), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 40000000004) ec56481_1645_1_35 (ec56481_1645_1_125 g) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 40000000004) d) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 40000000004) d x t) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 40000000004) ec56481_1645_1_35 (ec56481_1645_1_125 g)) x (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.pos ec56481_1645_1_35 d) :=
  fun (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) ↦ ec56481_1645_1_59 (ec56481_1645_1_125 g)

theorem ec56481_1645_1_160 :
    ∀ (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 40000000004) ec56481_1645_1_35 (ec56481_1645_1_125 g) ec56481_1645_1_35 (ec56481_1645_1_125 g) :=
  fun (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) ↦ ec56481_1645_1_52 (ec56481_1645_1_125 g)

@[reducible] noncomputable def ec56481_1645_1_180 :
    Nat → Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.neg ec56481_1645_1_179

@[reducible] noncomputable def ec56481_1645_1_181 :
    Nat → Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.pos ec56481_1645_1_179

theorem ec56481_1645_1_182 :
    ∀ (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement), And (@LT.lt.{0} Real Real.instLT (@OfNat.ofNat.{0} Real (nat_lit 0) (@Zero.toOfNat0.{0} Real Real.instZero)) (Real.exp (ec56481_1645_1_175 g))) (@Eq.{1} Real (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.false (Real.exp (ec56481_1645_1_175 g))) (ec56481_1645_1_175 g)) :=
  fun (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Rules.exp_false (ec56481_1645_1_175 g)

theorem ec56481_1645_1_185 :
    ∀ (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement), And (@LT.lt.{0} Real Real.instLT (@OfNat.ofNat.{0} Real (nat_lit 0) (@Zero.toOfNat0.{0} Real Real.instZero)) (Real.exp (ec56481_1645_1_174 g))) (@Eq.{1} Real (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.false (Real.exp (ec56481_1645_1_174 g))) (ec56481_1645_1_174 g)) :=
  fun (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Rules.exp_false (ec56481_1645_1_174 g)

theorem ec56481_1645_1_186 :
    ∀ (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement), @Eq.{1} Real (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.false (Real.exp (ec56481_1645_1_175 g))) (ec56481_1645_1_175 g) :=
  fun (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) ↦ (ec56481_1645_1_182 g).2

@[reducible] noncomputable def ec56481_1645_1_191 :
    Nat :=
  ec56481_1645_1_181 (nat_lit 1)

@[reducible] noncomputable def ec56481_1645_1_193 :
    Nat :=
  ec56481_1645_1_180 (nat_lit 1)

@[reducible] noncomputable def ec56481_1645_1_201 :
    Nat :=
  Nat.mul (nat_lit 70) ec56481_1645_1_191

@[reducible] noncomputable def ec56481_1645_1_202 :
    Nat :=
  ec56481_1645_1_180 ec56481_1645_1_16

@[reducible] noncomputable def ec56481_1645_1_204 :
    Nat :=
  Nat.add (nat_lit 0) ec56481_1645_1_191

@[reducible] noncomputable def ec56481_1645_1_205 :
    Nat :=
  Nat.mul (nat_lit 1048576) ec56481_1645_1_191

@[reducible] noncomputable def ec56481_1645_1_208 :
    Nat :=
  Nat.mul (nat_lit 10000000000) ec56481_1645_1_193

@[reducible] noncomputable def ec56481_1645_1_209 :
    Nat :=
  ec56481_1645_1_181 ec56481_1645_1_16

theorem ec56481_1645_1_212 :
    ∀ (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement), And (@LT.lt.{0} Real Real.instLT (@OfNat.ofNat.{0} Real (nat_lit 0) (@Zero.toOfNat0.{0} Real Real.instZero)) (ec56481_1645_1_183 g) → @LT.lt.{0} Real Real.instLT (@OfNat.ofNat.{0} Real (nat_lit 0) (@Zero.toOfNat0.{0} Real Real.instZero)) (OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement.height g) → @LT.lt.{0} Real Real.instLT (@OfNat.ofNat.{0} Real (nat_lit 0) (@Zero.toOfNat0.{0} Real Real.instZero)) (@HMul.hMul.{0, 0, 0} Real Real Real (@instHMul.{0} Real Real.instMul) (ec56481_1645_1_183 g) (OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement.height g))) (And (@LT.lt.{0} Real Real.instLT (@OfNat.ofNat.{0} Real (nat_lit 0) (@Zero.toOfNat0.{0} Real Real.instZero)) (ec56481_1645_1_183 g) → @LT.lt.{0} Real Real.instLT (OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement.height g) (@OfNat.ofNat.{0} Real (nat_lit 0) (@Zero.toOfNat0.{0} Real Real.instZero)) → @LT.lt.{0} Real Real.instLT (@HMul.hMul.{0, 0, 0} Real Real Real (@instHMul.{0} Real Real.instMul) (ec56481_1645_1_183 g) (OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement.height g)) (@OfNat.ofNat.{0} Real (nat_lit 0) (@Zero.toOfNat0.{0} Real Real.instZero))) (And (@LT.lt.{0} Real Real.instLT (ec56481_1645_1_183 g) (@OfNat.ofNat.{0} Real (nat_lit 0) (@Zero.toOfNat0.{0} Real Real.instZero)) → @LT.lt.{0} Real Real.instLT (@OfNat.ofNat.{0} Real (nat_lit 0) (@Zero.toOfNat0.{0} Real Real.instZero)) (OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement.height g) → @LT.lt.{0} Real Real.instLT (@HMul.hMul.{0, 0, 0} Real Real Real (@instHMul.{0} Real Real.instMul) (ec56481_1645_1_183 g) (OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement.height g)) (@OfNat.ofNat.{0} Real (nat_lit 0) (@Zero.toOfNat0.{0} Real Real.instZero))) (And (@LT.lt.{0} Real Real.instLT (ec56481_1645_1_183 g) (@OfNat.ofNat.{0} Real (nat_lit 0) (@Zero.toOfNat0.{0} Real Real.instZero)) → @LT.lt.{0} Real Real.instLT (OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement.height g) (@OfNat.ofNat.{0} Real (nat_lit 0) (@Zero.toOfNat0.{0} Real Real.instZero)) → @LT.lt.{0} Real Real.instLT (@OfNat.ofNat.{0} Real (nat_lit 0) (@Zero.toOfNat0.{0} Real Real.instZero)) (@HMul.hMul.{0, 0, 0} Real Real Real (@instHMul.{0} Real Real.instMul) (ec56481_1645_1_183 g) (OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement.height g))) (And (@LE.le.{0} Real Real.instLE (@OfNat.ofNat.{0} Real (nat_lit 0) (@Zero.toOfNat0.{0} Real Real.instZero)) (ec56481_1645_1_183 g) → @LE.le.{0} Real Real.instLE (@OfNat.ofNat.{0} Real (nat_lit 0) (@Zero.toOfNat0.{0} Real Real.instZero)) (OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement.height g) → @LE.le.{0} Real Real.instLE (@OfNat.ofNat.{0} Real (nat_lit 0) (@Zero.toOfNat0.{0} Real Real.instZero)) (@HMul.hMul.{0, 0, 0} Real Real Real (@instHMul.{0} Real Real.instMul) (ec56481_1645_1_183 g) (OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement.height g))) (And (@LE.le.{0} Real Real.instLE (@OfNat.ofNat.{0} Real (nat_lit 0) (@Zero.toOfNat0.{0} Real Real.instZero)) (ec56481_1645_1_183 g) → @LE.le.{0} Real Real.instLE (OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement.height g) (@OfNat.ofNat.{0} Real (nat_lit 0) (@Zero.toOfNat0.{0} Real Real.instZero)) → @LE.le.{0} Real Real.instLE (@HMul.hMul.{0, 0, 0} Real Real Real (@instHMul.{0} Real Real.instMul) (ec56481_1645_1_183 g) (OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement.height g)) (@OfNat.ofNat.{0} Real (nat_lit 0) (@Zero.toOfNat0.{0} Real Real.instZero))) (And (@LE.le.{0} Real Real.instLE (ec56481_1645_1_183 g) (@OfNat.ofNat.{0} Real (nat_lit 0) (@Zero.toOfNat0.{0} Real Real.instZero)) → @LE.le.{0} Real Real.instLE (@OfNat.ofNat.{0} Real (nat_lit 0) (@Zero.toOfNat0.{0} Real Real.instZero)) (OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement.height g) → @LE.le.{0} Real Real.instLE (@HMul.hMul.{0, 0, 0} Real Real Real (@instHMul.{0} Real Real.instMul) (ec56481_1645_1_183 g) (OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement.height g)) (@OfNat.ofNat.{0} Real (nat_lit 0) (@Zero.toOfNat0.{0} Real Real.instZero))) (And (@LE.le.{0} Real Real.instLE (ec56481_1645_1_183 g) (@OfNat.ofNat.{0} Real (nat_lit 0) (@Zero.toOfNat0.{0} Real Real.instZero)) → @LE.le.{0} Real Real.instLE (OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement.height g) (@OfNat.ofNat.{0} Real (nat_lit 0) (@Zero.toOfNat0.{0} Real Real.instZero)) → @LE.le.{0} Real Real.instLE (@OfNat.ofNat.{0} Real (nat_lit 0) (@Zero.toOfNat0.{0} Real Real.instZero)) (@HMul.hMul.{0, 0, 0} Real Real Real (@instHMul.{0} Real Real.instMul) (ec56481_1645_1_183 g) (OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement.height g))) (And (@LE.le.{0} Real Real.instLE (@OfNat.ofNat.{0} Real (nat_lit 0) (@Zero.toOfNat0.{0} Real Real.instZero)) (ec56481_1645_1_183 g) → @LE.le.{0} Real Real.instLE (ec56481_1645_1_183 g) (@OfNat.ofNat.{0} Real (nat_lit 0) (@Zero.toOfNat0.{0} Real Real.instZero)) → @Eq.{1} Real (@HMul.hMul.{0, 0, 0} Real Real Real (@instHMul.{0} Real Real.instMul) (ec56481_1645_1_183 g) (OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement.height g)) (@OfNat.ofNat.{0} Real (nat_lit 0) (@Zero.toOfNat0.{0} Real Real.instZero))) (And (@LE.le.{0} Real Real.instLE (@OfNat.ofNat.{0} Real (nat_lit 0) (@Zero.toOfNat0.{0} Real Real.instZero)) (OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement.height g) → @LE.le.{0} Real Real.instLE (OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement.height g) (@OfNat.ofNat.{0} Real (nat_lit 0) (@Zero.toOfNat0.{0} Real Real.instZero)) → @Eq.{1} Real (@HMul.hMul.{0, 0, 0} Real Real Real (@instHMul.{0} Real Real.instMul) (ec56481_1645_1_183 g) (OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement.height g)) (@OfNat.ofNat.{0} Real (nat_lit 0) (@Zero.toOfNat0.{0} Real Real.instZero))) (And (@LT.lt.{0} Real Real.instLT (@OfNat.ofNat.{0} Real (nat_lit 0) (@Zero.toOfNat0.{0} Real Real.instZero)) (@HMul.hMul.{0, 0, 0} Real Real Real (@instHMul.{0} Real Real.instMul) (ec56481_1645_1_183 g) (OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement.height g)) → @Eq.{1} Real (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.false (@HMul.hMul.{0, 0, 0} Real Real Real (@instHMul.{0} Real Real.instMul) (ec56481_1645_1_183 g) (OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement.height g))) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.add (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.false (ec56481_1645_1_183 g)) (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.false (OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement.height g)))) (@LT.lt.{0} Real Real.instLT (@HMul.hMul.{0, 0, 0} Real Real Real (@instHMul.{0} Real Real.instMul) (ec56481_1645_1_183 g) (OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement.height g)) (@OfNat.ofNat.{0} Real (nat_lit 0) (@Zero.toOfNat0.{0} Real Real.instZero)) → @Eq.{1} Real (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.false (@HMul.hMul.{0, 0, 0} Real Real Real (@instHMul.{0} Real Real.instMul) (ec56481_1645_1_183 g) (OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement.height g))) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.add (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.false (ec56481_1645_1_183 g)) (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.false (OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement.height g)))))))))))))) :=
  fun (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Rules.mul_rules Bool.false (ec56481_1645_1_183 g) (OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement.height g)

theorem ec56481_1645_1_213 :
    ∀ (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement), And (@LT.lt.{0} Real Real.instLT (@OfNat.ofNat.{0} Real (nat_lit 0) (@Zero.toOfNat0.{0} Real Real.instZero)) (ec56481_1645_1_184 g) → @LT.lt.{0} Real Real.instLT (@OfNat.ofNat.{0} Real (nat_lit 0) (@Zero.toOfNat0.{0} Real Real.instZero)) (OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement.height g) → @LT.lt.{0} Real Real.instLT (@OfNat.ofNat.{0} Real (nat_lit 0) (@Zero.toOfNat0.{0} Real Real.instZero)) (@HMul.hMul.{0, 0, 0} Real Real Real (@instHMul.{0} Real Real.instMul) (ec56481_1645_1_184 g) (OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement.height g))) (And (@LT.lt.{0} Real Real.instLT (@OfNat.ofNat.{0} Real (nat_lit 0) (@Zero.toOfNat0.{0} Real Real.instZero)) (ec56481_1645_1_184 g) → @LT.lt.{0} Real Real.instLT (OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement.height g) (@OfNat.ofNat.{0} Real (nat_lit 0) (@Zero.toOfNat0.{0} Real Real.instZero)) → @LT.lt.{0} Real Real.instLT (@HMul.hMul.{0, 0, 0} Real Real Real (@instHMul.{0} Real Real.instMul) (ec56481_1645_1_184 g) (OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement.height g)) (@OfNat.ofNat.{0} Real (nat_lit 0) (@Zero.toOfNat0.{0} Real Real.instZero))) (And (@LT.lt.{0} Real Real.instLT (ec56481_1645_1_184 g) (@OfNat.ofNat.{0} Real (nat_lit 0) (@Zero.toOfNat0.{0} Real Real.instZero)) → @LT.lt.{0} Real Real.instLT (@OfNat.ofNat.{0} Real (nat_lit 0) (@Zero.toOfNat0.{0} Real Real.instZero)) (OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement.height g) → @LT.lt.{0} Real Real.instLT (@HMul.hMul.{0, 0, 0} Real Real Real (@instHMul.{0} Real Real.instMul) (ec56481_1645_1_184 g) (OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement.height g)) (@OfNat.ofNat.{0} Real (nat_lit 0) (@Zero.toOfNat0.{0} Real Real.instZero))) (And (@LT.lt.{0} Real Real.instLT (ec56481_1645_1_184 g) (@OfNat.ofNat.{0} Real (nat_lit 0) (@Zero.toOfNat0.{0} Real Real.instZero)) → @LT.lt.{0} Real Real.instLT (OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement.height g) (@OfNat.ofNat.{0} Real (nat_lit 0) (@Zero.toOfNat0.{0} Real Real.instZero)) → @LT.lt.{0} Real Real.instLT (@OfNat.ofNat.{0} Real (nat_lit 0) (@Zero.toOfNat0.{0} Real Real.instZero)) (@HMul.hMul.{0, 0, 0} Real Real Real (@instHMul.{0} Real Real.instMul) (ec56481_1645_1_184 g) (OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement.height g))) (And (@LE.le.{0} Real Real.instLE (@OfNat.ofNat.{0} Real (nat_lit 0) (@Zero.toOfNat0.{0} Real Real.instZero)) (ec56481_1645_1_184 g) → @LE.le.{0} Real Real.instLE (@OfNat.ofNat.{0} Real (nat_lit 0) (@Zero.toOfNat0.{0} Real Real.instZero)) (OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement.height g) → @LE.le.{0} Real Real.instLE (@OfNat.ofNat.{0} Real (nat_lit 0) (@Zero.toOfNat0.{0} Real Real.instZero)) (@HMul.hMul.{0, 0, 0} Real Real Real (@instHMul.{0} Real Real.instMul) (ec56481_1645_1_184 g) (OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement.height g))) (And (@LE.le.{0} Real Real.instLE (@OfNat.ofNat.{0} Real (nat_lit 0) (@Zero.toOfNat0.{0} Real Real.instZero)) (ec56481_1645_1_184 g) → @LE.le.{0} Real Real.instLE (OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement.height g) (@OfNat.ofNat.{0} Real (nat_lit 0) (@Zero.toOfNat0.{0} Real Real.instZero)) → @LE.le.{0} Real Real.instLE (@HMul.hMul.{0, 0, 0} Real Real Real (@instHMul.{0} Real Real.instMul) (ec56481_1645_1_184 g) (OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement.height g)) (@OfNat.ofNat.{0} Real (nat_lit 0) (@Zero.toOfNat0.{0} Real Real.instZero))) (And (@LE.le.{0} Real Real.instLE (ec56481_1645_1_184 g) (@OfNat.ofNat.{0} Real (nat_lit 0) (@Zero.toOfNat0.{0} Real Real.instZero)) → @LE.le.{0} Real Real.instLE (@OfNat.ofNat.{0} Real (nat_lit 0) (@Zero.toOfNat0.{0} Real Real.instZero)) (OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement.height g) → @LE.le.{0} Real Real.instLE (@HMul.hMul.{0, 0, 0} Real Real Real (@instHMul.{0} Real Real.instMul) (ec56481_1645_1_184 g) (OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement.height g)) (@OfNat.ofNat.{0} Real (nat_lit 0) (@Zero.toOfNat0.{0} Real Real.instZero))) (And (@LE.le.{0} Real Real.instLE (ec56481_1645_1_184 g) (@OfNat.ofNat.{0} Real (nat_lit 0) (@Zero.toOfNat0.{0} Real Real.instZero)) → @LE.le.{0} Real Real.instLE (OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement.height g) (@OfNat.ofNat.{0} Real (nat_lit 0) (@Zero.toOfNat0.{0} Real Real.instZero)) → @LE.le.{0} Real Real.instLE (@OfNat.ofNat.{0} Real (nat_lit 0) (@Zero.toOfNat0.{0} Real Real.instZero)) (@HMul.hMul.{0, 0, 0} Real Real Real (@instHMul.{0} Real Real.instMul) (ec56481_1645_1_184 g) (OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement.height g))) (And (@LE.le.{0} Real Real.instLE (@OfNat.ofNat.{0} Real (nat_lit 0) (@Zero.toOfNat0.{0} Real Real.instZero)) (ec56481_1645_1_184 g) → @LE.le.{0} Real Real.instLE (ec56481_1645_1_184 g) (@OfNat.ofNat.{0} Real (nat_lit 0) (@Zero.toOfNat0.{0} Real Real.instZero)) → @Eq.{1} Real (@HMul.hMul.{0, 0, 0} Real Real Real (@instHMul.{0} Real Real.instMul) (ec56481_1645_1_184 g) (OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement.height g)) (@OfNat.ofNat.{0} Real (nat_lit 0) (@Zero.toOfNat0.{0} Real Real.instZero))) (And (@LE.le.{0} Real Real.instLE (@OfNat.ofNat.{0} Real (nat_lit 0) (@Zero.toOfNat0.{0} Real Real.instZero)) (OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement.height g) → @LE.le.{0} Real Real.instLE (OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement.height g) (@OfNat.ofNat.{0} Real (nat_lit 0) (@Zero.toOfNat0.{0} Real Real.instZero)) → @Eq.{1} Real (@HMul.hMul.{0, 0, 0} Real Real Real (@instHMul.{0} Real Real.instMul) (ec56481_1645_1_184 g) (OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement.height g)) (@OfNat.ofNat.{0} Real (nat_lit 0) (@Zero.toOfNat0.{0} Real Real.instZero))) (And (@LT.lt.{0} Real Real.instLT (@OfNat.ofNat.{0} Real (nat_lit 0) (@Zero.toOfNat0.{0} Real Real.instZero)) (@HMul.hMul.{0, 0, 0} Real Real Real (@instHMul.{0} Real Real.instMul) (ec56481_1645_1_184 g) (OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement.height g)) → @Eq.{1} Real (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.false (@HMul.hMul.{0, 0, 0} Real Real Real (@instHMul.{0} Real Real.instMul) (ec56481_1645_1_184 g) (OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement.height g))) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.add (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.false (ec56481_1645_1_184 g)) (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.false (OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement.height g)))) (@LT.lt.{0} Real Real.instLT (@HMul.hMul.{0, 0, 0} Real Real Real (@instHMul.{0} Real Real.instMul) (ec56481_1645_1_184 g) (OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement.height g)) (@OfNat.ofNat.{0} Real (nat_lit 0) (@Zero.toOfNat0.{0} Real Real.instZero)) → @Eq.{1} Real (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.false (@HMul.hMul.{0, 0, 0} Real Real Real (@instHMul.{0} Real Real.instMul) (ec56481_1645_1_184 g) (OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement.height g))) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.add (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.false (ec56481_1645_1_184 g)) (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.false (OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement.height g)))))))))))))) :=
  fun (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Rules.mul_rules Bool.false (ec56481_1645_1_184 g) (OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement.height g)

@[reducible] noncomputable def ec56481_1645_1_216 :
    Nat :=
  ec56481_1645_1_180 ec56481_1645_1_29

@[reducible] noncomputable def ec56481_1645_1_217 :
    Nat :=
  ec56481_1645_1_181 ec56481_1645_1_29

@[reducible] noncomputable def ec56481_1645_1_219 :
    Nat :=
  Nat.mul (Nat.succ (nat_lit 147455749972638719)) ec56481_1645_1_204

@[reducible] noncomputable def ec56481_1645_1_220 :
    Nat :=
  Nat.mul (nat_lit 100) ec56481_1645_1_216

@[reducible] noncomputable def ec56481_1645_1_223 :
    Nat :=
  ec56481_1645_1_180 ec56481_1645_1_57

@[reducible] noncomputable def ec56481_1645_1_224 :
    Nat :=
  ec56481_1645_1_181 ec56481_1645_1_57

@[reducible] noncomputable def ec56481_1645_1_226 :
    Nat :=
  Nat.mul (nat_lit 1) ec56481_1645_1_217

@[reducible] noncomputable def ec56481_1645_1_230 :
    Nat :=
  ec56481_1645_1_181 ec56481_1645_1_73

@[reducible] noncomputable def ec56481_1645_1_236 :
    Nat :=
  ec56481_1645_1_180 ec56481_1645_1_73

@[reducible] noncomputable def ec56481_1645_1_237 :
    Nat → Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.neg ec56481_1645_1_235

@[reducible] noncomputable def ec56481_1645_1_238 :
    Nat → Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.pos ec56481_1645_1_235

@[reducible] noncomputable def ec56481_1645_1_241 :
    Nat :=
  ec56481_1645_1_180 ec56481_1645_1_86

@[reducible] noncomputable def ec56481_1645_1_245 :
    Nat :=
  ec56481_1645_1_237 (nat_lit 1)

@[reducible] noncomputable def ec56481_1645_1_248 :
    Nat :=
  ec56481_1645_1_181 ec56481_1645_1_86

@[reducible] noncomputable def ec56481_1645_1_253 :
    Nat :=
  ec56481_1645_1_238 (nat_lit 1)

@[reducible] noncomputable def ec56481_1645_1_256 :
    Nat :=
  Nat.mul (nat_lit 10000000000) ec56481_1645_1_245

@[reducible] noncomputable def ec56481_1645_1_257 :
    Nat :=
  ec56481_1645_1_180 ec56481_1645_1_105

@[reducible] noncomputable def ec56481_1645_1_259 :
    Nat :=
  ec56481_1645_1_238 ec56481_1645_1_12

@[reducible] noncomputable def ec56481_1645_1_260 :
    Nat :=
  Nat.mul (nat_lit 390) ec56481_1645_1_248

@[reducible] noncomputable def ec56481_1645_1_262 :
    Nat :=
  ec56481_1645_1_181 ec56481_1645_1_105

@[reducible] noncomputable def ec56481_1645_1_263 :
    Nat :=
  Nat.mul (nat_lit 399) ec56481_1645_1_241

@[reducible] noncomputable def ec56481_1645_1_264 :
    Nat :=
  ec56481_1645_1_237 ec56481_1645_1_12

@[reducible] noncomputable def ec56481_1645_1_265 :
    Nat :=
  Nat.mul (nat_lit 1048576) ec56481_1645_1_253

@[reducible] noncomputable def ec56481_1645_1_266 :
    Nat :=
  Nat.add (nat_lit 0) ec56481_1645_1_253

@[reducible] noncomputable def ec56481_1645_1_267 :
    Nat :=
  Nat.mul (nat_lit 70) ec56481_1645_1_253

theorem ec56481_1645_1_268 :
    ∀ (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement), And (@LT.lt.{0} Real Real.instLT (@OfNat.ofNat.{0} Real (nat_lit 0) (@Zero.toOfNat0.{0} Real Real.instZero)) (Real.exp (ec56481_1645_1_255 g))) (@Eq.{1} Real (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.false (Real.exp (ec56481_1645_1_255 g))) (ec56481_1645_1_255 g)) :=
  fun (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Rules.exp_false (ec56481_1645_1_255 g)

theorem ec56481_1645_1_272 :
    ∀ (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement), @Eq.{1} Real (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.false (Real.exp (ec56481_1645_1_255 g))) (ec56481_1645_1_255 g) :=
  fun (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) ↦ (ec56481_1645_1_268 g).2

@[reducible] noncomputable def ec56481_1645_1_274 :
    Nat :=
  ec56481_1645_1_237 ec56481_1645_1_28

@[reducible] noncomputable def ec56481_1645_1_275 :
    Nat :=
  ec56481_1645_1_180 ec56481_1645_1_111

theorem ec56481_1645_1_278 :
    ∀ (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement), And (@LT.lt.{0} Real Real.instLT (@OfNat.ofNat.{0} Real (nat_lit 0) (@Zero.toOfNat0.{0} Real Real.instZero)) (Real.exp (ec56481_1645_1_270 g))) (@Eq.{1} Real (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.false (Real.exp (ec56481_1645_1_270 g))) (ec56481_1645_1_270 g)) :=
  fun (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Rules.exp_false (ec56481_1645_1_270 g)

@[reducible] noncomputable def ec56481_1645_1_281 :
    Nat :=
  ec56481_1645_1_181 ec56481_1645_1_111

@[reducible] noncomputable def ec56481_1645_1_283 :
    Nat :=
  ec56481_1645_1_238 ec56481_1645_1_28

theorem ec56481_1645_1_286 :
    ∀ (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement), @Eq.{1} Real (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.false (Real.exp (ec56481_1645_1_270 g))) (ec56481_1645_1_270 g) :=
  fun (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) ↦ (ec56481_1645_1_278 g).2

theorem ec56481_1645_1_287 :
    ∀ (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement), @LT.lt.{0} Real Real.instLT (@OfNat.ofNat.{0} Real (nat_lit 0) (@Zero.toOfNat0.{0} Real Real.instZero)) (Real.exp (ec56481_1645_1_270 g)) :=
  fun (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) ↦ (ec56481_1645_1_278 g).1

@[reducible] noncomputable def ec56481_1645_1_289 :
    Nat :=
  ec56481_1645_1_17 ec56481_1645_1_266

@[reducible] noncomputable def ec56481_1645_1_293 :
    Nat :=
  ec56481_1645_1_181 ec56481_1645_1_123

@[reducible] noncomputable def ec56481_1645_1_296 :
    Nat :=
  ec56481_1645_1_180 ec56481_1645_1_123

@[reducible] noncomputable def ec56481_1645_1_297 :
    Nat :=
  ec56481_1645_1_238 ec56481_1645_1_48

@[reducible] noncomputable def ec56481_1645_1_299 :
    Nat :=
  ec56481_1645_1_237 ec56481_1645_1_48

@[reducible] noncomputable def ec56481_1645_1_302 :
    Nat :=
  Nat.mul (nat_lit 100) ec56481_1645_1_299

@[reducible] noncomputable def ec56481_1645_1_303 :
    Nat :=
  ec56481_1645_1_180 ec56481_1645_1_132

@[reducible] noncomputable def ec56481_1645_1_304 :
    Nat :=
  Nat.mul (nat_lit 1) ec56481_1645_1_297

@[reducible] noncomputable def ec56481_1645_1_308 :
    Nat :=
  ec56481_1645_1_238 ec56481_1645_1_72

@[reducible] noncomputable def ec56481_1645_1_309 :
    Nat :=
  ec56481_1645_1_237 ec56481_1645_1_72

@[reducible] noncomputable def ec56481_1645_1_310 :
    Nat :=
  ec56481_1645_1_181 ec56481_1645_1_132

@[reducible] noncomputable def ec56481_1645_1_313 :
    Nat :=
  ec56481_1645_1_237 ec56481_1645_1_90

@[reducible] noncomputable def ec56481_1645_1_314 :
    Nat :=
  ec56481_1645_1_181 ec56481_1645_1_139

@[reducible] noncomputable def ec56481_1645_1_315 :
    Nat :=
  ec56481_1645_1_238 ec56481_1645_1_90

@[reducible] noncomputable def ec56481_1645_1_316 :
    Nat :=
  ec56481_1645_1_180 ec56481_1645_1_139

@[reducible] noncomputable def ec56481_1645_1_318 :
    Nat :=
  ec56481_1645_1_237 ec56481_1645_1_108

@[reducible] noncomputable def ec56481_1645_1_320 :
    Nat :=
  ec56481_1645_1_180 ec56481_1645_1_145

@[reducible] noncomputable def ec56481_1645_1_322 :
    Nat :=
  ec56481_1645_1_238 ec56481_1645_1_108

@[reducible] noncomputable def ec56481_1645_1_323 :
    Nat :=
  ec56481_1645_1_181 ec56481_1645_1_145

@[reducible] noncomputable def ec56481_1645_1_326 :
    Nat :=
  ec56481_1645_1_181 ec56481_1645_1_156

@[reducible] noncomputable def ec56481_1645_1_329 :
    Nat :=
  ec56481_1645_1_238 ec56481_1645_1_116

@[reducible] noncomputable def ec56481_1645_1_330 :
    Nat :=
  ec56481_1645_1_237 ec56481_1645_1_116

@[reducible] noncomputable def ec56481_1645_1_331 :
    Nat :=
  ec56481_1645_1_180 ec56481_1645_1_156

theorem ec56481_1645_1_335 :
    ∀ (d : Nat) (x : Real) (t : OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 40000000004) d), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 40000000004) ec56481_1645_1_35 ec56481_1645_1_311 (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 40000000004) d) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 40000000004) d x t) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 40000000004) ec56481_1645_1_35 ec56481_1645_1_311) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg x) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.neg ec56481_1645_1_35 d) :=
  ec56481_1645_1_50 ec56481_1645_1_311

@[reducible] noncomputable def ec56481_1645_1_336 :
    Nat :=
  ec56481_1645_1_238 ec56481_1645_1_120

@[reducible] noncomputable def ec56481_1645_1_337 :
    Nat :=
  ec56481_1645_1_237 ec56481_1645_1_120

theorem ec56481_1645_1_338 :
    @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 40000000004) ec56481_1645_1_35 ec56481_1645_1_311 ec56481_1645_1_35 ec56481_1645_1_311 :=
  ec56481_1645_1_52 ec56481_1645_1_311

theorem ec56481_1645_1_339 :
    ∀ (d : Nat) (x : Real) (t : OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 40000000004) d), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 40000000004) ec56481_1645_1_35 ec56481_1645_1_311 (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 40000000004) d) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 40000000004) d x t) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 40000000004) ec56481_1645_1_35 ec56481_1645_1_311) x (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.pos ec56481_1645_1_35 d) :=
  ec56481_1645_1_59 ec56481_1645_1_311

@[reducible] noncomputable def ec56481_1645_1_341 :
    Nat :=
  ec56481_1645_1_181 ec56481_1645_1_167

@[reducible] noncomputable def ec56481_1645_1_343 :
    Nat :=
  ec56481_1645_1_180 ec56481_1645_1_167

@[reducible] noncomputable def ec56481_1645_1_346 :
    Nat :=
  Nat.mul (nat_lit 100000) ec56481_1645_1_337

@[reducible] noncomputable def ec56481_1645_1_348 :
    Nat :=
  ec56481_1645_1_238 ec56481_1645_1_126

@[reducible] noncomputable def ec56481_1645_1_349 :
    Nat :=
  ec56481_1645_1_181 ec56481_1645_1_168

@[reducible] noncomputable def ec56481_1645_1_350 :
    Nat :=
  ec56481_1645_1_180 ec56481_1645_1_168

@[reducible] noncomputable def ec56481_1645_1_351 :
    Nat :=
  Nat.mul (nat_lit 390) ec56481_1645_1_336

@[reducible] noncomputable def ec56481_1645_1_352 :
    Nat :=
  Nat.mul (nat_lit 65536) ec56481_1645_1_343

@[reducible] noncomputable def ec56481_1645_1_353 :
    Nat :=
  ec56481_1645_1_237 ec56481_1645_1_126

@[reducible] noncomputable def ec56481_1645_1_354 :
    Nat :=
  ec56481_1645_1_238 ec56481_1645_1_136

@[reducible] noncomputable def ec56481_1645_1_357 :
    Nat :=
  ec56481_1645_1_237 ec56481_1645_1_136

@[reducible] noncomputable def ec56481_1645_1_358 :
    Nat :=
  ec56481_1645_1_237 ec56481_1645_1_146

@[reducible] noncomputable def ec56481_1645_1_360 :
    Nat :=
  ec56481_1645_1_238 ec56481_1645_1_146

theorem ec56481_1645_1_363 :
    ∀ (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 40000000004) ec56481_1645_1_35 (ec56481_1645_1_125 g) ec56481_1645_1_4 ec56481_1645_1_94 :=
  fun (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) ↦ ec56481_1645_1_58 (ec56481_1645_1_125 g) ec56481_1645_1_4 (OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement.R g) ec56481_1645_1_94 (ec56481_1645_1_160 g)

@[reducible] noncomputable def ec56481_1645_1_364 :
    Nat :=
  ec56481_1645_1_237 ec56481_1645_1_159

@[reducible] noncomputable def ec56481_1645_1_366 :
    Nat :=
  ec56481_1645_1_238 ec56481_1645_1_159

@[reducible] noncomputable def ec56481_1645_1_368 :
    Nat :=
  ec56481_1645_1_237 ec56481_1645_1_166

@[reducible] noncomputable def ec56481_1645_1_369 :
    Nat :=
  ec56481_1645_1_238 ec56481_1645_1_166

@[reducible] noncomputable def ec56481_1645_1_371 :
    Nat :=
  ec56481_1645_1_238 ec56481_1645_1_170

@[reducible] noncomputable def ec56481_1645_1_373 :
    Nat :=
  ec56481_1645_1_237 ec56481_1645_1_170

@[reducible] noncomputable def ec56481_1645_1_375 :
    Nat :=
  ec56481_1645_1_237 ec56481_1645_1_177

@[reducible] noncomputable def ec56481_1645_1_378 :
    Nat :=
  ec56481_1645_1_238 ec56481_1645_1_177

@[reducible] noncomputable def ec56481_1645_1_381 :
    Nat :=
  ec56481_1645_1_238 ec56481_1645_1_189

@[reducible] noncomputable def ec56481_1645_1_382 :
    Nat :=
  Nat.add ec56481_1645_1_220 ec56481_1645_1_201

@[reducible] noncomputable def ec56481_1645_1_383 :
    Nat :=
  Nat.add ec56481_1645_1_208 ec56481_1645_1_224

@[reducible] noncomputable def ec56481_1645_1_386 :
    Nat :=
  ec56481_1645_1_237 ec56481_1645_1_189

@[reducible] noncomputable def ec56481_1645_1_390 :
    Nat :=
  Nat.mul (nat_lit 65536) ec56481_1645_1_386

@[reducible] noncomputable def ec56481_1645_1_391 :
    Nat :=
  ec56481_1645_1_238 ec56481_1645_1_207

@[reducible] noncomputable def ec56481_1645_1_393 :
    Nat :=
  Nat.add ec56481_1645_1_230 ec56481_1645_1_205

@[reducible] noncomputable def ec56481_1645_1_397 :
    Nat :=
  ec56481_1645_1_6 ec56481_1645_1_382

@[reducible] noncomputable def ec56481_1645_1_399 :
    Nat :=
  ec56481_1645_1_14 ec56481_1645_1_383

@[reducible] noncomputable def ec56481_1645_1_401 :
    Nat :=
  ec56481_1645_1_238 ec56481_1645_1_218

@[reducible] noncomputable def ec56481_1645_1_402 :
    Nat :=
  ec56481_1645_1_237 ec56481_1645_1_218

@[reducible] noncomputable def ec56481_1645_1_403 :
    Nat :=
  Nat.mul (nat_lit 65536) ec56481_1645_1_402

@[reducible] noncomputable def ec56481_1645_1_404 :
    Nat :=
  Nat.add ec56481_1645_1_260 ec56481_1645_1_209

@[reducible] noncomputable def ec56481_1645_1_405 :
    Nat :=
  Nat.add ec56481_1645_1_223 ec56481_1645_1_230

@[reducible] noncomputable def ec56481_1645_1_406 :
    Nat :=
  ec56481_1645_1_237 ec56481_1645_1_221

@[reducible] noncomputable def ec56481_1645_1_407 :
    Nat :=
  ec56481_1645_1_238 ec56481_1645_1_221

@[reducible] noncomputable def ec56481_1645_1_408 :
    Nat :=
  ec56481_1645_1_14 ec56481_1645_1_405

@[reducible] noncomputable def ec56481_1645_1_409 :
    Nat :=
  ec56481_1645_1_0 ec56481_1645_1_404

@[reducible] noncomputable def ec56481_1645_1_410 :
    Nat :=
  Nat.add ec56481_1645_1_262 ec56481_1645_1_226

@[reducible] noncomputable def ec56481_1645_1_411 :
    Nat :=
  Nat.add ec56481_1645_1_236 ec56481_1645_1_248

@[reducible] noncomputable def ec56481_1645_1_419 :
    Nat :=
  Nat.mul (Nat.succ (nat_lit 14745599)) ec56481_1645_1_411

theorem ec56481_1645_1_420 :
    ∀ (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement), @Eq.{1} Real (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.Scale.coeff (@HAdd.hAdd.{0, 0, 0} Nat Nat Nat (@instHAdd.{0} Nat instAddNat) (nat_lit 0) (@OfNat.ofNat.{0} Nat (nat_lit 1) (instOfNatNat (nat_lit 1)))) (ec56481_1645_1_175 g)) (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.sgn Bool.true (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.Scale.coeff (nat_lit 390) (OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement.size g))) :=
  fun (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Rules.Scale.linear (ec56481_1645_1_175 g) (OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement.size g) Bool.true (nat_lit 390) (nat_lit 0) (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.Scale.left ec56481_1645_1_143 (OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement.size g) Bool.true (nat_lit 390) (nat_lit 1) (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.Scale.negate ec56481_1645_1_128 Bool.false (nat_lit 390) (nat_lit 1) (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.Scale.nat (nat_lit 390))))

@[reducible] noncomputable def ec56481_1645_1_421 :
    Nat :=
  Nat.add ec56481_1645_1_202 ec56481_1645_1_326

@[reducible] noncomputable def ec56481_1645_1_424 :
    Nat :=
  ec56481_1645_1_0 ec56481_1645_1_421

@[reducible] noncomputable def ec56481_1645_1_426 :
    Nat :=
  Nat.add ec56481_1645_1_302 ec56481_1645_1_267

@[reducible] noncomputable def ec56481_1645_1_427 :
    Nat :=
  Nat.add ec56481_1645_1_275 ec56481_1645_1_293

@[reducible] noncomputable def ec56481_1645_1_429 :
    Nat :=
  Nat.add ec56481_1645_1_256 ec56481_1645_1_315

@[reducible] noncomputable def ec56481_1645_1_432 :
    Nat :=
  ec56481_1645_1_0 ec56481_1645_1_427

theorem ec56481_1645_1_433 :
    ∀ (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 40000000004) ec56481_1645_1_35 (ec56481_1645_1_125 g)) ec56481_1645_1_41 (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.pos ec56481_1645_1_35 (nat_lit 1)) :=
  fun (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) ↦ ec56481_1645_1_155 g (nat_lit 1) ec56481_1645_1_41 (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.nil (nat_lit 40000000004)) (ec56481_1645_1_363 g)

@[reducible] noncomputable def ec56481_1645_1_434 :
    Nat :=
  ec56481_1645_1_6 ec56481_1645_1_426

@[reducible] noncomputable def ec56481_1645_1_435 :
    Nat :=
  ec56481_1645_1_10 ec56481_1645_1_429

@[reducible] noncomputable def ec56481_1645_1_437 :
    Nat :=
  Nat.add ec56481_1645_1_329 ec56481_1645_1_265

@[reducible] noncomputable def ec56481_1645_1_440 :
    Nat :=
  Nat.add ec56481_1645_1_310 ec56481_1645_1_314

@[reducible] noncomputable def ec56481_1645_1_442 :
    Nat :=
  Nat.add ec56481_1645_1_341 ec56481_1645_1_281

@[reducible] noncomputable def ec56481_1645_1_443 :
    Nat :=
  Nat.add ec56481_1645_1_351 ec56481_1645_1_259

@[reducible] noncomputable def ec56481_1645_1_444 :
    Nat :=
  Nat.add ec56481_1645_1_308 ec56481_1645_1_322

@[reducible] noncomputable def ec56481_1645_1_445 :
    Nat :=
  Nat.add ec56481_1645_1_350 ec56481_1645_1_263

@[reducible] noncomputable def ec56481_1645_1_453 :
    Nat :=
  ec56481_1645_1_0 ec56481_1645_1_443

@[reducible] noncomputable def ec56481_1645_1_454 :
    Nat :=
  ec56481_1645_1_0 ec56481_1645_1_445

@[reducible] noncomputable def ec56481_1645_1_455 :
    Nat :=
  Nat.add ec56481_1645_1_331 ec56481_1645_1_316

@[reducible] noncomputable def ec56481_1645_1_456 :
    Nat :=
  Nat.add ec56481_1645_1_313 ec56481_1645_1_329

@[reducible] noncomputable def ec56481_1645_1_457 :
    Nat :=
  Nat.add ec56481_1645_1_360 ec56481_1645_1_265

@[reducible] noncomputable def ec56481_1645_1_458 :
    Nat :=
  Nat.add ec56481_1645_1_303 ec56481_1645_1_349

@[reducible] noncomputable def ec56481_1645_1_461 :
    Nat :=
  ec56481_1645_1_10 ec56481_1645_1_456

@[reducible] noncomputable def ec56481_1645_1_465 :
    Nat :=
  ec56481_1645_1_0 ec56481_1645_1_458

@[reducible] noncomputable def ec56481_1645_1_466 :
    Nat :=
  Nat.add ec56481_1645_1_264 ec56481_1645_1_371

@[reducible] noncomputable def ec56481_1645_1_467 :
    Nat :=
  Nat.add ec56481_1645_1_330 ec56481_1645_1_336

@[reducible] noncomputable def ec56481_1645_1_468 :
    Nat :=
  Nat.add ec56481_1645_1_318 ec56481_1645_1_353

@[reducible] noncomputable def ec56481_1645_1_470 :
    Nat :=
  Nat.add ec56481_1645_1_219 ec56481_1645_1_397

@[reducible] noncomputable def ec56481_1645_1_473 :
    Nat :=
  Nat.add ec56481_1645_1_309 ec56481_1645_1_366

@[reducible] noncomputable def ec56481_1645_1_474 :
    Nat :=
  ec56481_1645_1_2 ec56481_1645_1_467

@[reducible] noncomputable def ec56481_1645_1_476 :
    Nat :=
  ec56481_1645_1_0 ec56481_1645_1_468

@[reducible] noncomputable def ec56481_1645_1_478 :
    Nat :=
  ec56481_1645_1_0 ec56481_1645_1_466

theorem ec56481_1645_1_480 :
    ∀ (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement), @Eq.{1} Real (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.Scale.coeff (@HAdd.hAdd.{0, 0, 0} Nat Nat Nat (@instHAdd.{0} Nat instAddNat) (nat_lit 0) (@OfNat.ofNat.{0} Nat (nat_lit 1) (instOfNatNat (nat_lit 1)))) (ec56481_1645_1_255 g)) (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.sgn Bool.false (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.Scale.coeff (nat_lit 100000) (OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement.size g))) :=
  fun (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Rules.Scale.linear (ec56481_1645_1_255 g) (OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement.size g) Bool.false (nat_lit 100000) (nat_lit 0) (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.Scale.left ec56481_1645_1_210 (OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement.size g) Bool.false (nat_lit 100000) (nat_lit 1) (ec56481_1645_1_134 ec56481_1645_1_39 (nat_lit 10) (nat_lit 1) (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.Scale.nat (nat_lit 10))))

@[reducible] noncomputable def ec56481_1645_1_481 :
    Nat :=
  ec56481_1645_1_0 ec56481_1645_1_473

@[reducible] noncomputable def ec56481_1645_1_485 :
    Nat :=
  Nat.add ec56481_1645_1_357 ec56481_1645_1_348

@[reducible] noncomputable def ec56481_1645_1_487 :
    Nat :=
  ec56481_1645_1_0 ec56481_1645_1_485

@[reducible] noncomputable def ec56481_1645_1_489 :
    Nat :=
  Nat.add ec56481_1645_1_358 ec56481_1645_1_354

@[reducible] noncomputable def ec56481_1645_1_490 :
    Nat :=
  ec56481_1645_1_0 ec56481_1645_1_489

@[reducible] noncomputable def ec56481_1645_1_495 :
    Nat :=
  Nat.add ec56481_1645_1_352 ec56481_1645_1_393

@[reducible] noncomputable def ec56481_1645_1_496 :
    Nat :=
  Nat.add ec56481_1645_1_373 ec56481_1645_1_364

@[reducible] noncomputable def ec56481_1645_1_499 :
    Nat :=
  Nat.add ec56481_1645_1_320 ec56481_1645_1_410

@[reducible] noncomputable def ec56481_1645_1_500 :
    Nat :=
  ec56481_1645_1_13 ec56481_1645_1_495

@[reducible] noncomputable def ec56481_1645_1_501 :
    Nat :=
  Nat.add ec56481_1645_1_346 ec56481_1645_1_407

@[reducible] noncomputable def ec56481_1645_1_502 :
    Nat :=
  Nat.add ec56481_1645_1_368 ec56481_1645_1_378

theorem ec56481_1645_1_503 :
    ∀ (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement), @LT.lt.{0} Real Real.instLT (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale (@OfNat.ofNat.{0} Nat (nat_lit 65536) (instOfNatNat (nat_lit 65536))) (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.false (ec56481_1645_1_270 g))) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.add (ec56481_1645_1_270 g) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale (@OfNat.ofNat.{0} Nat (nat_lit 1048576) (instOfNatNat (nat_lit 1048576))) (@OfNat.ofNat.{0} Real (nat_lit 1) (@One.toOfNat1.{0} Real Real.instOne)))) :=
  fun (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) ↦ (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.log_rules Bool.false (ec56481_1645_1_270 g)).2.1 (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.weaken OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.zero (ec56481_1645_1_270 g) (ec56481_1645_1_268 g).1)

@[reducible] noncomputable def ec56481_1645_1_504 :
    Nat :=
  ec56481_1645_1_0 ec56481_1645_1_499

@[reducible] noncomputable def ec56481_1645_1_505 :
    Nat :=
  ec56481_1645_1_15 ec56481_1645_1_501

@[reducible] noncomputable def ec56481_1645_1_506 :
    Nat :=
  ec56481_1645_1_0 ec56481_1645_1_502

@[reducible] noncomputable def ec56481_1645_1_510 :
    Nat :=
  Nat.add ec56481_1645_1_381 ec56481_1645_1_391

@[reducible] noncomputable def ec56481_1645_1_511 :
    Nat :=
  Nat.add ec56481_1645_1_257 ec56481_1645_1_442

@[reducible] noncomputable def ec56481_1645_1_513 :
    Nat :=
  Nat.add ec56481_1645_1_296 ec56481_1645_1_440

@[reducible] noncomputable def ec56481_1645_1_515 :
    Nat :=
  Nat.add ec56481_1645_1_274 ec56481_1645_1_444

@[reducible] noncomputable def ec56481_1645_1_516 :
    Nat :=
  ec56481_1645_1_0 ec56481_1645_1_511

@[reducible] noncomputable def ec56481_1645_1_518 :
    Nat :=
  ec56481_1645_1_0 ec56481_1645_1_513

@[reducible] noncomputable def ec56481_1645_1_519 :
    Nat :=
  ec56481_1645_1_0 ec56481_1645_1_515

@[reducible] noncomputable def ec56481_1645_1_520 :
    Nat :=
  Nat.add ec56481_1645_1_406 ec56481_1645_1_401

@[reducible] noncomputable def ec56481_1645_1_522 :
    Nat :=
  ec56481_1645_1_15 ec56481_1645_1_520

@[reducible] noncomputable def ec56481_1645_1_530 :
    Nat :=
  Nat.add ec56481_1645_1_455 ec56481_1645_1_323

theorem ec56481_1645_1_533 :
    @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 40000000004) ec56481_1645_1_35 ec56481_1645_1_311 ec56481_1645_1_4 ec56481_1645_1_94 :=
  ec56481_1645_1_58 ec56481_1645_1_311 ec56481_1645_1_4 ec56481_1645_1_214 ec56481_1645_1_94 ec56481_1645_1_338

@[reducible] noncomputable def ec56481_1645_1_534 :
    Nat :=
  ec56481_1645_1_0 ec56481_1645_1_530

@[reducible] noncomputable def ec56481_1645_1_537 :
    Nat :=
  Nat.add ec56481_1645_1_408 ec56481_1645_1_419

@[reducible] noncomputable def ec56481_1645_1_542 :
    Nat :=
  Nat.add ec56481_1645_1_390 ec56481_1645_1_437

@[reducible] noncomputable def ec56481_1645_1_543 :
    Nat :=
  ec56481_1645_1_13 ec56481_1645_1_542

@[reducible] noncomputable def ec56481_1645_1_547 :
    Nat :=
  Nat.add ec56481_1645_1_403 ec56481_1645_1_457

@[reducible] noncomputable def ec56481_1645_1_548 :
    Nat :=
  Nat.add ec56481_1645_1_399 ec56481_1645_1_465

@[reducible] noncomputable def ec56481_1645_1_549 :
    Nat :=
  ec56481_1645_1_0 ec56481_1645_1_547

@[reducible] noncomputable def ec56481_1645_1_554 :
    Nat :=
  Nat.add ec56481_1645_1_424 ec56481_1645_1_454

@[reducible] noncomputable def ec56481_1645_1_556 :
    Nat :=
  Nat.add ec56481_1645_1_496 ec56481_1645_1_369

@[reducible] noncomputable def ec56481_1645_1_557 :
    Nat :=
  ec56481_1645_1_0 ec56481_1645_1_556

@[reducible] noncomputable def ec56481_1645_1_559 :
    Nat :=
  Nat.add ec56481_1645_1_434 ec56481_1645_1_461

@[reducible] noncomputable def ec56481_1645_1_563 :
    Nat :=
  Nat.add ec56481_1645_1_474 ec56481_1645_1_435

@[reducible] noncomputable def ec56481_1645_1_565 :
    Nat :=
  Nat.add ec56481_1645_1_375 ec56481_1645_1_510

@[reducible] noncomputable def ec56481_1645_1_566 :
    Nat :=
  ec56481_1645_1_0 ec56481_1645_1_565

@[reducible] noncomputable def ec56481_1645_1_567 :
    Nat :=
  Nat.add ec56481_1645_1_543 ec56481_1645_1_289

@[reducible] noncomputable def ec56481_1645_1_570 :
    Nat :=
  Nat.add ec56481_1645_1_409 ec56481_1645_1_518

@[reducible] noncomputable def ec56481_1645_1_572 :
    Nat :=
  Nat.add ec56481_1645_1_432 ec56481_1645_1_504

@[reducible] noncomputable def ec56481_1645_1_575 :
    Nat :=
  Nat.add ec56481_1645_1_487 ec56481_1645_1_481

@[reducible] noncomputable def ec56481_1645_1_576 :
    Nat :=
  Nat.add ec56481_1645_1_505 ec56481_1645_1_453

@[reducible] noncomputable def ec56481_1645_1_577 :
    Nat :=
  Nat.add ec56481_1645_1_500 ec56481_1645_1_470

@[reducible] noncomputable def ec56481_1645_1_582 :
    Nat :=
  Nat.add ec56481_1645_1_522 ec56481_1645_1_478

@[reducible] noncomputable def ec56481_1645_1_585 :
    Nat :=
  Nat.add ec56481_1645_1_534 ec56481_1645_1_516

@[reducible] noncomputable def ec56481_1645_1_588 :
    Nat :=
  Nat.add ec56481_1645_1_549 ec56481_1645_1_506

@[reducible] noncomputable def ec56481_1645_1_591 :
    Nat :=
  Nat.add ec56481_1645_1_537 ec56481_1645_1_548

@[reducible] noncomputable def ec56481_1645_1_592 :
    Nat :=
  Nat.add ec56481_1645_1_476 ec56481_1645_1_575

@[reducible] noncomputable def ec56481_1645_1_593 :
    Nat :=
  Nat.add ec56481_1645_1_519 ec56481_1645_1_566

@[reducible] noncomputable def ec56481_1645_1_599 :
    Nat :=
  Nat.add ec56481_1645_1_490 ec56481_1645_1_582

@[reducible] noncomputable def ec56481_1645_1_601 :
    Nat :=
  Nat.add ec56481_1645_1_567 ec56481_1645_1_559

@[reducible] noncomputable def ec56481_1645_1_603 :
    Nat :=
  Nat.add ec56481_1645_1_554 ec56481_1645_1_570

@[reducible] noncomputable def ec56481_1645_1_614 :
    Nat :=
  Nat.add ec56481_1645_1_585 ec56481_1645_1_572

@[reducible] noncomputable def ec56481_1645_1_617 :
    Nat :=
  Nat.add ec56481_1645_1_557 ec56481_1645_1_593

theorem ec56481_1645_1_618 :
    ∀ (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) (ℓ d : Nat) (x : Real) (t : OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 589823002804940700) d), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 589823002804940700) ec56481_1645_1_179 (ec56481_1645_1_613 g ℓ) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 589823002804940700) d) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 589823002804940700) d x t) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 589823002804940700) ec56481_1645_1_179 (ec56481_1645_1_613 g ℓ)) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg x) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.neg ec56481_1645_1_179 d) :=
  fun (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) (ℓ : Nat) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.atomM (nat_lit 589823002804940700) ec56481_1645_1_179 (ec56481_1645_1_613 g ℓ)

theorem ec56481_1645_1_619 :
    ∀ (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) (ℓ : Nat), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 589823002804940700) ec56481_1645_1_179 (ec56481_1645_1_613 g ℓ) ec56481_1645_1_179 (ec56481_1645_1_613 g ℓ) :=
  fun (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) (ℓ : Nat) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.full (nat_lit 589823002804940700) ec56481_1645_1_179 (ec56481_1645_1_613 g ℓ)

theorem ec56481_1645_1_620 :
    ∀ (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) (ℓ d : Nat) (x : Real) (t : OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 589823002804940700) d), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 589823002804940700) ec56481_1645_1_179 (ec56481_1645_1_613 g ℓ) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 589823002804940700) d) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 589823002804940700) d x t) → @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 589823002804940700) ec56481_1645_1_179 (ec56481_1645_1_613 g ℓ) d t :=
  fun (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) (ℓ : Nat) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.tail (nat_lit 589823002804940700) ec56481_1645_1_179 (ec56481_1645_1_613 g ℓ)

theorem ec56481_1645_1_622 :
    ∀ (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) (ℓ d : Nat) (x : Real) (t : OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 589823002804940700) d), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 589823002804940700) ec56481_1645_1_179 (ec56481_1645_1_613 g ℓ) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 589823002804940700) d) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 589823002804940700) d x t) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 589823002804940700) ec56481_1645_1_179 (ec56481_1645_1_613 g ℓ)) x (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.pos ec56481_1645_1_179 d) :=
  fun (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) (ℓ : Nat) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.atomP (nat_lit 589823002804940700) ec56481_1645_1_179 (ec56481_1645_1_613 g ℓ)

theorem ec56481_1645_1_623 :
    ∀ (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) (ℓ : Nat) (x : Real) (k n : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec56481_1645_1_621 g ℓ) x k → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec56481_1645_1_621 g ℓ) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale n x) (Nat.mul n k) :=
  fun (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) (ℓ : Nat) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.scaleP (ec56481_1645_1_621 g ℓ)

theorem ec56481_1645_1_624 :
    ∀ (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) (ℓ : Nat) (x y : Real) (k l : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec56481_1645_1_621 g ℓ) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg x) k → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec56481_1645_1_621 g ℓ) y l → @LT.lt.{0} Real Real.instLT x y → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec56481_1645_1_621 g ℓ) (Nat.add k l) Bool.true :=
  fun (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) (ℓ : Nat) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.ofLT (ec56481_1645_1_621 g ℓ)

theorem ec56481_1645_1_625 :
    ∀ (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) (ℓ k : Nat) (s : Bool) (n : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec56481_1645_1_621 g ℓ) k s → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec56481_1645_1_621 g ℓ) (Nat.mul (Nat.succ n) k) s :=
  fun (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) (ℓ : Nat) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.mul (ec56481_1645_1_621 g ℓ)

theorem ec56481_1645_1_626 :
    ∀ (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) (ℓ k l : Nat) (s t : Bool), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec56481_1645_1_621 g ℓ) k s → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec56481_1645_1_621 g ℓ) l t → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec56481_1645_1_621 g ℓ) (Nat.add k l) (Bool.or s t) :=
  fun (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) (ℓ : Nat) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.sum (ec56481_1645_1_621 g ℓ)

theorem ec56481_1645_1_627 :
    ∀ (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) (ℓ : Nat) (x y : Real) (k l : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec56481_1645_1_621 g ℓ) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg x) k → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec56481_1645_1_621 g ℓ) y l → @LE.le.{0} Real Real.instLE x y → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec56481_1645_1_621 g ℓ) (Nat.add k l) Bool.false :=
  fun (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) (ℓ : Nat) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.ofLE (ec56481_1645_1_621 g ℓ)

theorem ec56481_1645_1_628 :
    ∀ (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) (ℓ : Nat) (x : Real) (k n : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec56481_1645_1_621 g ℓ) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg x) k → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec56481_1645_1_621 g ℓ) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale n x)) (Nat.mul n k) :=
  fun (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) (ℓ : Nat) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.scaleM (ec56481_1645_1_621 g ℓ)

theorem ec56481_1645_1_629 :
    ∀ (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) (ℓ : Nat) (x y : Real) (k l : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec56481_1645_1_621 g ℓ) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg x) k → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec56481_1645_1_621 g ℓ) y l → @Eq.{1} Real x y → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec56481_1645_1_621 g ℓ) (Nat.add k l) Bool.false :=
  fun (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) (ℓ : Nat) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.ofEq (ec56481_1645_1_621 g ℓ)

theorem ec56481_1645_1_630 :
    ∀ (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) (ℓ : Nat) (x y : Real) (k l : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec56481_1645_1_621 g ℓ) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg x) k → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec56481_1645_1_621 g ℓ) y l → @Eq.{1} Real y x → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec56481_1645_1_621 g ℓ) (Nat.add k l) Bool.false :=
  fun (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) (ℓ : Nat) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.ofEqRev (ec56481_1645_1_621 g ℓ)

theorem ec56481_1645_1_631 :
    ∀ (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) (ℓ : Nat) (x y : Real) (k l : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec56481_1645_1_621 g ℓ) x k → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec56481_1645_1_621 g ℓ) y l → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec56481_1645_1_621 g ℓ) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.add x y) (Nat.add k l) :=
  fun (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) (ℓ : Nat) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.addP (ec56481_1645_1_621 g ℓ)

@[reducible] noncomputable def ec56481_1645_1_633 :
    Nat :=
  Nat.add ec56481_1645_1_577 ec56481_1645_1_591

@[reducible] noncomputable def ec56481_1645_1_634 :
    Nat :=
  Nat.add ec56481_1645_1_576 ec56481_1645_1_592

@[reducible] noncomputable def ec56481_1645_1_635 :
    Nat :=
  Nat.add ec56481_1645_1_563 ec56481_1645_1_599

theorem ec56481_1645_1_636 :
    ∀ (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) (ℓ n : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec56481_1645_1_621 g ℓ) ec56481_1645_1_41 ec56481_1645_1_191 → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec56481_1645_1_621 g ℓ) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale n ec56481_1645_1_41) (Nat.mul n ec56481_1645_1_191) :=
  fun (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) (ℓ : Nat) ↦ ec56481_1645_1_623 g ℓ ec56481_1645_1_41 ec56481_1645_1_191

@[reducible] noncomputable def ec56481_1645_1_662 :
    Nat :=
  Nat.add ec56481_1645_1_588 ec56481_1645_1_617

theorem ec56481_1645_1_666 :
    ∀ (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) (ℓ d : Nat) (x : Real) (t : OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 429496704169808872853401500) d), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 429496704169808872853401500) ec56481_1645_1_235 (ec56481_1645_1_663 g ℓ) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 429496704169808872853401500) d) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 429496704169808872853401500) d x t) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 429496704169808872853401500) ec56481_1645_1_235 (ec56481_1645_1_663 g ℓ)) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg x) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.neg ec56481_1645_1_235 d) :=
  fun (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) (ℓ : Nat) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.atomM (nat_lit 429496704169808872853401500) ec56481_1645_1_235 (ec56481_1645_1_663 g ℓ)

theorem ec56481_1645_1_667 :
    ∀ (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) (ℓ d : Nat) (x : Real) (t : OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 429496704169808872853401500) d), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 429496704169808872853401500) ec56481_1645_1_235 (ec56481_1645_1_663 g ℓ) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 429496704169808872853401500) d) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 429496704169808872853401500) d x t) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 429496704169808872853401500) ec56481_1645_1_235 (ec56481_1645_1_663 g ℓ)) x (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.pos ec56481_1645_1_235 d) :=
  fun (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) (ℓ : Nat) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.atomP (nat_lit 429496704169808872853401500) ec56481_1645_1_235 (ec56481_1645_1_663 g ℓ)

theorem ec56481_1645_1_668 :
    ∀ (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) (ℓ d : Nat) (x : Real) (t : OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 429496704169808872853401500) d), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 429496704169808872853401500) ec56481_1645_1_235 (ec56481_1645_1_663 g ℓ) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 429496704169808872853401500) d) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 429496704169808872853401500) d x t) → @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 429496704169808872853401500) ec56481_1645_1_235 (ec56481_1645_1_663 g ℓ) d t :=
  fun (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) (ℓ : Nat) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.tail (nat_lit 429496704169808872853401500) ec56481_1645_1_235 (ec56481_1645_1_663 g ℓ)

theorem ec56481_1645_1_670 :
    ∀ (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) (ℓ : Nat), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 429496704169808872853401500) ec56481_1645_1_235 (ec56481_1645_1_663 g ℓ) ec56481_1645_1_235 (ec56481_1645_1_663 g ℓ) :=
  fun (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) (ℓ : Nat) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.full (nat_lit 429496704169808872853401500) ec56481_1645_1_235 (ec56481_1645_1_663 g ℓ)

theorem ec56481_1645_1_671 :
    ∀ (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) (ℓ k l : Nat) (s t : Bool), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec56481_1645_1_669 g ℓ) k s → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec56481_1645_1_669 g ℓ) l t → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec56481_1645_1_669 g ℓ) (Nat.add k l) (Bool.or s t) :=
  fun (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) (ℓ : Nat) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.sum (ec56481_1645_1_669 g ℓ)

theorem ec56481_1645_1_672 :
    ∀ (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) (ℓ : Nat) (x y : Real) (k l : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec56481_1645_1_669 g ℓ) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg x) k → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec56481_1645_1_669 g ℓ) y l → @LT.lt.{0} Real Real.instLT x y → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec56481_1645_1_669 g ℓ) (Nat.add k l) Bool.true :=
  fun (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) (ℓ : Nat) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.ofLT (ec56481_1645_1_669 g ℓ)

theorem ec56481_1645_1_673 :
    ∀ (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) (ℓ : Nat) (x : Real) (k n : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec56481_1645_1_669 g ℓ) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg x) k → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec56481_1645_1_669 g ℓ) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale n x)) (Nat.mul n k) :=
  fun (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) (ℓ : Nat) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.scaleM (ec56481_1645_1_669 g ℓ)

theorem ec56481_1645_1_674 :
    ∀ (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) (ℓ : Nat) (x y : Real) (k l : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec56481_1645_1_669 g ℓ) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg x) k → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec56481_1645_1_669 g ℓ) y l → @LE.le.{0} Real Real.instLE x y → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec56481_1645_1_669 g ℓ) (Nat.add k l) Bool.false :=
  fun (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) (ℓ : Nat) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.ofLE (ec56481_1645_1_669 g ℓ)

theorem ec56481_1645_1_675 :
    ∀ (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) (ℓ : Nat) (x y : Real) (k l : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec56481_1645_1_669 g ℓ) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg x) k → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec56481_1645_1_669 g ℓ) y l → @Eq.{1} Real y x → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec56481_1645_1_669 g ℓ) (Nat.add k l) Bool.false :=
  fun (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) (ℓ : Nat) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.ofEqRev (ec56481_1645_1_669 g ℓ)

theorem ec56481_1645_1_676 :
    ∀ (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) (ℓ : Nat) (x y : Real) (k l : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec56481_1645_1_669 g ℓ) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg x) k → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec56481_1645_1_669 g ℓ) y l → @Eq.{1} Real x y → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec56481_1645_1_669 g ℓ) (Nat.add k l) Bool.false :=
  fun (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) (ℓ : Nat) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.ofEq (ec56481_1645_1_669 g ℓ)

theorem ec56481_1645_1_677 :
    ∀ (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) (ℓ k : Nat) (s : Bool) (n : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec56481_1645_1_669 g ℓ) k s → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec56481_1645_1_669 g ℓ) (Nat.mul (Nat.succ n) k) s :=
  fun (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) (ℓ : Nat) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.mul (ec56481_1645_1_669 g ℓ)

theorem ec56481_1645_1_678 :
    ∀ (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) (ℓ : Nat) (x y : Real) (k l : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec56481_1645_1_669 g ℓ) x k → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec56481_1645_1_669 g ℓ) y l → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec56481_1645_1_669 g ℓ) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.add x y) (Nat.add k l) :=
  fun (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) (ℓ : Nat) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.addP (ec56481_1645_1_669 g ℓ)

theorem ec56481_1645_1_679 :
    ∀ (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) (ℓ : Nat) (x : Real) (k n : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec56481_1645_1_669 g ℓ) x k → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec56481_1645_1_669 g ℓ) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale n x) (Nat.mul n k) :=
  fun (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) (ℓ : Nat) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.scaleP (ec56481_1645_1_669 g ℓ)

@[reducible] noncomputable def ec56481_1645_1_680 :
    Nat :=
  Nat.add ec56481_1645_1_603 ec56481_1645_1_614

theorem ec56481_1645_1_681 :
    ∀ (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) (ℓ n : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec56481_1645_1_669 g ℓ) ec56481_1645_1_41 ec56481_1645_1_253 → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec56481_1645_1_669 g ℓ) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale n ec56481_1645_1_41) (Nat.mul n ec56481_1645_1_253) :=
  fun (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) (ℓ : Nat) ↦ ec56481_1645_1_679 g ℓ ec56481_1645_1_41 ec56481_1645_1_253

@[reducible] noncomputable def ec56481_1645_1_683 :
    Nat :=
  Nat.add ec56481_1645_1_601 ec56481_1645_1_635

@[reducible] noncomputable def ec56481_1645_1_685 :
    Nat :=
  Nat.add ec56481_1645_1_634 ec56481_1645_1_662

theorem ec56481_1645_1_689 :
    ∀ (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) (ℓ : Nat), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 589823002804940700) ec56481_1645_1_179 (ec56481_1645_1_613 g ℓ) ec56481_1645_1_168 (ec56481_1645_1_609 g ℓ) :=
  fun (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) (ℓ : Nat) ↦ ec56481_1645_1_620 g ℓ ec56481_1645_1_168 (ec56481_1645_1_174 g) (ec56481_1645_1_609 g ℓ) (ec56481_1645_1_619 g ℓ)

theorem ec56481_1645_1_691 :
    ∀ (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) (ℓ : Nat), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 589823002804940700) ec56481_1645_1_179 (ec56481_1645_1_613 g ℓ) ec56481_1645_1_167 (ec56481_1645_1_604 g ℓ) :=
  fun (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) (ℓ : Nat) ↦ ec56481_1645_1_620 g ℓ ec56481_1645_1_167 (ec56481_1645_1_22 g) (ec56481_1645_1_604 g ℓ) (ec56481_1645_1_689 g ℓ)

theorem ec56481_1645_1_692 :
    ∀ (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) (ℓ : Nat), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 429496704169808872853401500) ec56481_1645_1_235 (ec56481_1645_1_663 g ℓ) ec56481_1645_1_221 (ec56481_1645_1_646 g ℓ) :=
  fun (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) (ℓ : Nat) ↦ ec56481_1645_1_668 g ℓ ec56481_1645_1_221 (ec56481_1645_1_255 g) (ec56481_1645_1_646 g ℓ) (ec56481_1645_1_670 g ℓ)

theorem ec56481_1645_1_693 :
    ∀ (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) (ℓ : Nat), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 589823002804940700) ec56481_1645_1_179 (ec56481_1645_1_613 g ℓ) ec56481_1645_1_156 (ec56481_1645_1_597 g ℓ) :=
  fun (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) (ℓ : Nat) ↦ ec56481_1645_1_620 g ℓ ec56481_1645_1_156 (ec56481_1645_1_196 g) (ec56481_1645_1_597 g ℓ) (ec56481_1645_1_691 g ℓ)

theorem ec56481_1645_1_695 :
    ∀ (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) (ℓ : Nat), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 429496704169808872853401500) ec56481_1645_1_235 (ec56481_1645_1_663 g ℓ) ec56481_1645_1_218 (ec56481_1645_1_643 g ℓ) :=
  fun (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) (ℓ : Nat) ↦ ec56481_1645_1_668 g ℓ ec56481_1645_1_218 (ec56481_1645_1_288 g) (ec56481_1645_1_643 g ℓ) (ec56481_1645_1_692 g ℓ)

theorem ec56481_1645_1_696 :
    ∀ (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) (ℓ : Nat), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 589823002804940700) ec56481_1645_1_179 (ec56481_1645_1_613 g ℓ) ec56481_1645_1_145 (ec56481_1645_1_590 g ℓ) :=
  fun (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) (ℓ : Nat) ↦ ec56481_1645_1_620 g ℓ ec56481_1645_1_145 (ec56481_1645_1_247 g) (ec56481_1645_1_590 g ℓ) (ec56481_1645_1_693 g ℓ)

theorem ec56481_1645_1_698 :
    ∀ (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) (ℓ : Nat), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 589823002804940700) ec56481_1645_1_179 (ec56481_1645_1_613 g ℓ) ec56481_1645_1_139 (ec56481_1645_1_584 g ℓ) :=
  fun (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) (ℓ : Nat) ↦ ec56481_1645_1_620 g ℓ ec56481_1645_1_139 (ec56481_1645_1_20 g) (ec56481_1645_1_584 g ℓ) (ec56481_1645_1_696 g ℓ)

theorem ec56481_1645_1_699 :
    ∀ (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) (ℓ : Nat), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 429496704169808872853401500) ec56481_1645_1_235 (ec56481_1645_1_663 g ℓ) ec56481_1645_1_207 (ec56481_1645_1_640 g ℓ) :=
  fun (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) (ℓ : Nat) ↦ ec56481_1645_1_668 g ℓ ec56481_1645_1_207 (ec56481_1645_1_199 g ℓ) (ec56481_1645_1_640 g ℓ) (ec56481_1645_1_695 g ℓ)

theorem ec56481_1645_1_700 :
    ∀ (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) (ℓ : Nat), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 589823002804940700) ec56481_1645_1_179 (ec56481_1645_1_613 g ℓ) ec56481_1645_1_132 (ec56481_1645_1_578 g ℓ) :=
  fun (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) (ℓ : Nat) ↦ ec56481_1645_1_620 g ℓ ec56481_1645_1_132 (ec56481_1645_1_197 g) (ec56481_1645_1_578 g ℓ) (ec56481_1645_1_698 g ℓ)

theorem ec56481_1645_1_702 :
    ∀ (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) (ℓ : Nat), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 589823002804940700) ec56481_1645_1_179 (ec56481_1645_1_613 g ℓ) ec56481_1645_1_123 (ec56481_1645_1_552 g ℓ) :=
  fun (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) (ℓ : Nat) ↦ ec56481_1645_1_620 g ℓ ec56481_1645_1_123 (ec56481_1645_1_244 g) (ec56481_1645_1_552 g ℓ) (ec56481_1645_1_700 g ℓ)

theorem ec56481_1645_1_703 :
    ∀ (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) (ℓ : Nat), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 429496704169808872853401500) ec56481_1645_1_235 (ec56481_1645_1_663 g ℓ) ec56481_1645_1_189 (ec56481_1645_1_638 g ℓ) :=
  fun (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) (ℓ : Nat) ↦ ec56481_1645_1_668 g ℓ ec56481_1645_1_189 (ec56481_1645_1_22 g) (ec56481_1645_1_638 g ℓ) (ec56481_1645_1_699 g ℓ)

theorem ec56481_1645_1_704 :
    ∀ (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) (ℓ : Nat), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 589823002804940700) ec56481_1645_1_179 (ec56481_1645_1_613 g ℓ) ec56481_1645_1_111 (ec56481_1645_1_540 g ℓ) :=
  fun (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) (ℓ : Nat) ↦ ec56481_1645_1_620 g ℓ ec56481_1645_1_111 (ec56481_1645_1_64 ℓ) (ec56481_1645_1_540 g ℓ) (ec56481_1645_1_702 g ℓ)

theorem ec56481_1645_1_706 :
    ∀ (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) (ℓ : Nat), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 589823002804940700) ec56481_1645_1_179 (ec56481_1645_1_613 g ℓ) ec56481_1645_1_105 (ec56481_1645_1_507 g) :=
  fun (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) (ℓ : Nat) ↦ ec56481_1645_1_620 g ℓ ec56481_1645_1_105 (ec56481_1645_1_122 g ℓ) (ec56481_1645_1_507 g) (ec56481_1645_1_704 g ℓ)

theorem ec56481_1645_1_707 :
    ∀ (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) (ℓ : Nat), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 429496704169808872853401500) ec56481_1645_1_235 (ec56481_1645_1_663 g ℓ) ec56481_1645_1_177 (ec56481_1645_1_616 g) :=
  fun (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) (ℓ : Nat) ↦ ec56481_1645_1_668 g ℓ ec56481_1645_1_177 (ec56481_1645_1_254 g ℓ) (ec56481_1645_1_616 g) (ec56481_1645_1_703 g ℓ)

theorem ec56481_1645_1_709 :
    ∀ (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) (ℓ : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 589823002804940700) ec56481_1645_1_179 (ec56481_1645_1_613 g ℓ)) (OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement.size g) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.pos ec56481_1645_1_179 ec56481_1645_1_86) :=
  fun (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) (ℓ : Nat) ↦ ec56481_1645_1_622 g ℓ ec56481_1645_1_86 (OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement.size g) (ec56481_1645_1_492 g) (ec56481_1645_1_706 g ℓ)

theorem ec56481_1645_1_710 :
    ∀ (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) (ℓ : Nat), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 589823002804940700) ec56481_1645_1_179 (ec56481_1645_1_613 g ℓ) ec56481_1645_1_86 (ec56481_1645_1_492 g) :=
  fun (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) (ℓ : Nat) ↦ ec56481_1645_1_620 g ℓ ec56481_1645_1_86 (OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement.size g) (ec56481_1645_1_492 g) (ec56481_1645_1_706 g ℓ)

theorem ec56481_1645_1_711 :
    ∀ (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) (ℓ : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 589823002804940700) ec56481_1645_1_179 (ec56481_1645_1_613 g ℓ)) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg (OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement.size g)) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.neg ec56481_1645_1_179 ec56481_1645_1_86) :=
  fun (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) (ℓ : Nat) ↦ ec56481_1645_1_618 g ℓ ec56481_1645_1_86 (OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement.size g) (ec56481_1645_1_492 g) (ec56481_1645_1_706 g ℓ)

theorem ec56481_1645_1_712 :
    ∀ (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) (ℓ : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec56481_1645_1_621 g ℓ) (ec56481_1645_1_38 g (ec56481_1645_1_64 ℓ)) ec56481_1645_1_442 → @LE.le.{0} Real Real.instLE (ec56481_1645_1_122 g ℓ) (ec56481_1645_1_38 g (ec56481_1645_1_64 ℓ)) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec56481_1645_1_621 g ℓ) (Nat.add ec56481_1645_1_257 ec56481_1645_1_442) Bool.false :=
  fun (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) (ℓ : Nat) ↦ ec56481_1645_1_627 g ℓ (ec56481_1645_1_122 g ℓ) (ec56481_1645_1_38 g (ec56481_1645_1_64 ℓ)) ec56481_1645_1_257 ec56481_1645_1_442 (ec56481_1645_1_618 g ℓ ec56481_1645_1_105 (ec56481_1645_1_122 g ℓ) (ec56481_1645_1_507 g) (ec56481_1645_1_704 g ℓ))

theorem ec56481_1645_1_713 :
    ∀ (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) (ℓ : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec56481_1645_1_669 g ℓ) (Nat.mul (Nat.succ (nat_lit 107374182399)) ec56481_1645_1_520) Bool.false :=
  fun (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) (ℓ : Nat) ↦ ec56481_1645_1_677 g ℓ ec56481_1645_1_520 Bool.false (nat_lit 107374182399) (ec56481_1645_1_675 g ℓ (ec56481_1645_1_255 g) (ec56481_1645_1_288 g) ec56481_1645_1_406 ec56481_1645_1_401 (ec56481_1645_1_666 g ℓ ec56481_1645_1_221 (ec56481_1645_1_255 g) (ec56481_1645_1_646 g ℓ) (ec56481_1645_1_670 g ℓ)) (ec56481_1645_1_667 g ℓ ec56481_1645_1_218 (ec56481_1645_1_288 g) (ec56481_1645_1_643 g ℓ) (ec56481_1645_1_692 g ℓ)) (ec56481_1645_1_272 g))

theorem ec56481_1645_1_714 :
    ∀ (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) (ℓ : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec56481_1645_1_621 g ℓ) (Nat.mul (Nat.succ (nat_lit 1638399)) ec56481_1645_1_458) Bool.false :=
  fun (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) (ℓ : Nat) ↦ ec56481_1645_1_625 g ℓ ec56481_1645_1_458 Bool.false (nat_lit 1638399) (ec56481_1645_1_629 g ℓ (ec56481_1645_1_197 g) (ec56481_1645_1_174 g) ec56481_1645_1_303 ec56481_1645_1_349 (ec56481_1645_1_618 g ℓ ec56481_1645_1_132 (ec56481_1645_1_197 g) (ec56481_1645_1_578 g ℓ) (ec56481_1645_1_698 g ℓ)) (ec56481_1645_1_622 g ℓ ec56481_1645_1_168 (ec56481_1645_1_174 g) (ec56481_1645_1_609 g ℓ) (ec56481_1645_1_619 g ℓ)) (ec56481_1645_1_185 g).2)

theorem ec56481_1645_1_719 :
    ∀ (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) (ℓ : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec56481_1645_1_669 g ℓ) (ec56481_1645_1_85 g) ec56481_1645_1_437 → @LT.lt.{0} Real Real.instLT (ec56481_1645_1_43 g) (ec56481_1645_1_85 g) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec56481_1645_1_669 g ℓ) (Nat.add ec56481_1645_1_390 ec56481_1645_1_437) Bool.true :=
  fun (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) (ℓ : Nat) ↦ ec56481_1645_1_672 g ℓ (ec56481_1645_1_43 g) (ec56481_1645_1_85 g) ec56481_1645_1_390 ec56481_1645_1_437 (ec56481_1645_1_673 g ℓ (ec56481_1645_1_22 g) ec56481_1645_1_386 (nat_lit 65536) (ec56481_1645_1_666 g ℓ ec56481_1645_1_189 (ec56481_1645_1_22 g) (ec56481_1645_1_638 g ℓ) (ec56481_1645_1_699 g ℓ)))

theorem ec56481_1645_1_720 :
    ∀ (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) (ℓ : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec56481_1645_1_621 g ℓ) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.add (ec56481_1645_1_196 g) (ec56481_1645_1_20 g))) (Nat.add ec56481_1645_1_331 ec56481_1645_1_316) :=
  fun (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) (ℓ : Nat) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.addM (ec56481_1645_1_621 g ℓ) (ec56481_1645_1_196 g) (ec56481_1645_1_20 g) ec56481_1645_1_331 ec56481_1645_1_316 (ec56481_1645_1_618 g ℓ ec56481_1645_1_156 (ec56481_1645_1_196 g) (ec56481_1645_1_597 g ℓ) (ec56481_1645_1_691 g ℓ)) (ec56481_1645_1_618 g ℓ ec56481_1645_1_139 (ec56481_1645_1_20 g) (ec56481_1645_1_584 g ℓ) (ec56481_1645_1_696 g ℓ))

theorem ec56481_1645_1_721 :
    ∀ (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) (ℓ : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec56481_1645_1_621 g ℓ) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale (nat_lit 399) (OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement.size g))) (Nat.mul (nat_lit 399) ec56481_1645_1_241) :=
  fun (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) (ℓ : Nat) ↦ ec56481_1645_1_628 g ℓ (OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement.size g) ec56481_1645_1_241 (nat_lit 399) (ec56481_1645_1_711 g ℓ)

theorem ec56481_1645_1_722 :
    ∀ (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) (ℓ : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec56481_1645_1_621 g ℓ) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale (nat_lit 390) (OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement.size g)) (Nat.mul (nat_lit 390) ec56481_1645_1_248) :=
  fun (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) (ℓ : Nat) ↦ ec56481_1645_1_623 g ℓ (OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement.size g) ec56481_1645_1_248 (nat_lit 390) (ec56481_1645_1_709 g ℓ)

theorem ec56481_1645_1_723 :
    ∀ (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) (ℓ : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 589823002804940700) ec56481_1645_1_179 (ec56481_1645_1_613 g ℓ)) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg (OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement.R g)) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.neg ec56481_1645_1_179 ec56481_1645_1_73) :=
  fun (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) (ℓ : Nat) ↦ ec56481_1645_1_618 g ℓ ec56481_1645_1_73 (OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement.R g) (ec56481_1645_1_475 g) (ec56481_1645_1_710 g ℓ)

theorem ec56481_1645_1_724 :
    ∀ (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) (ℓ : Nat), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 589823002804940700) ec56481_1645_1_179 (ec56481_1645_1_613 g ℓ) ec56481_1645_1_73 (ec56481_1645_1_475 g) :=
  fun (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) (ℓ : Nat) ↦ ec56481_1645_1_620 g ℓ ec56481_1645_1_73 (OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement.R g) (ec56481_1645_1_475 g) (ec56481_1645_1_710 g ℓ)

theorem ec56481_1645_1_725 :
    ∀ (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) (ℓ : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 589823002804940700) ec56481_1645_1_179 (ec56481_1645_1_613 g ℓ)) (OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement.R g) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.pos ec56481_1645_1_179 ec56481_1645_1_73) :=
  fun (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) (ℓ : Nat) ↦ ec56481_1645_1_622 g ℓ ec56481_1645_1_73 (OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement.R g) (ec56481_1645_1_475 g) (ec56481_1645_1_710 g ℓ)

theorem ec56481_1645_1_727 :
    ∀ (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) (ℓ : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec56481_1645_1_621 g ℓ) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg (ec56481_1645_1_19 g))) ec56481_1645_1_260 :=
  fun (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) (ℓ : Nat) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.negM (ec56481_1645_1_621 g ℓ) (ec56481_1645_1_19 g) ec56481_1645_1_260 (ec56481_1645_1_722 g ℓ)

theorem ec56481_1645_1_728 :
    ∀ (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) (ℓ : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec56481_1645_1_669 g ℓ) ec56481_1645_1_478 Bool.false → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec56481_1645_1_669 g ℓ) (Nat.add ec56481_1645_1_522 ec56481_1645_1_478) (Bool.or Bool.false Bool.false) :=
  fun (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) (ℓ : Nat) ↦ ec56481_1645_1_671 g ℓ ec56481_1645_1_522 ec56481_1645_1_478 Bool.false Bool.false (ec56481_1645_1_713 g ℓ)

theorem ec56481_1645_1_729 :
    ∀ (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) (ℓ : Nat), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 429496704169808872853401500) ec56481_1645_1_235 (ec56481_1645_1_663 g ℓ) ec56481_1645_1_170 (ec56481_1645_1_611 g) :=
  fun (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) (ℓ : Nat) ↦ ec56481_1645_1_668 g ℓ ec56481_1645_1_170 (ec56481_1645_1_196 g) (ec56481_1645_1_611 g) (ec56481_1645_1_707 g ℓ)

theorem ec56481_1645_1_730 :
    ∀ (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) (ℓ : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 429496704169808872853401500) ec56481_1645_1_235 (ec56481_1645_1_663 g ℓ)) (ec56481_1645_1_196 g) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.pos ec56481_1645_1_235 ec56481_1645_1_170) :=
  fun (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) (ℓ : Nat) ↦ ec56481_1645_1_667 g ℓ ec56481_1645_1_170 (ec56481_1645_1_196 g) (ec56481_1645_1_611 g) (ec56481_1645_1_707 g ℓ)

theorem ec56481_1645_1_731 :
    ∀ (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) (ℓ : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 429496704169808872853401500) ec56481_1645_1_235 (ec56481_1645_1_663 g ℓ)) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg (ec56481_1645_1_196 g)) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.neg ec56481_1645_1_235 ec56481_1645_1_170) :=
  fun (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) (ℓ : Nat) ↦ ec56481_1645_1_666 g ℓ ec56481_1645_1_170 (ec56481_1645_1_196 g) (ec56481_1645_1_611 g) (ec56481_1645_1_707 g ℓ)

theorem ec56481_1645_1_732 :
    ∀ (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) (ℓ : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec56481_1645_1_621 g ℓ) ec56481_1645_1_62 ec56481_1645_1_205 → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec56481_1645_1_621 g ℓ) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.add (OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement.R g) ec56481_1645_1_62) (Nat.add ec56481_1645_1_230 ec56481_1645_1_205) :=
  fun (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) (ℓ : Nat) ↦ ec56481_1645_1_631 g ℓ (OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement.R g) ec56481_1645_1_62 ec56481_1645_1_230 ec56481_1645_1_205 (ec56481_1645_1_725 g ℓ)

theorem ec56481_1645_1_733 :
    ∀ (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) (ℓ : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec56481_1645_1_621 g ℓ) (OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement.size g) ec56481_1645_1_248 → @LE.le.{0} Real Real.instLE (OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement.R g) (OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement.size g) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec56481_1645_1_621 g ℓ) (Nat.add ec56481_1645_1_236 ec56481_1645_1_248) Bool.false :=
  fun (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) (ℓ : Nat) ↦ ec56481_1645_1_627 g ℓ (OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement.R g) (OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement.size g) ec56481_1645_1_236 ec56481_1645_1_248 (ec56481_1645_1_723 g ℓ)

theorem ec56481_1645_1_734 :
    ∀ (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) (ℓ : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec56481_1645_1_621 g ℓ) (ec56481_1645_1_247 g) ec56481_1645_1_323 → @Eq.{1} Real (ec56481_1645_1_247 g) (ec56481_1645_1_222 g) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec56481_1645_1_621 g ℓ) (Nat.add ec56481_1645_1_455 ec56481_1645_1_323) Bool.false :=
  fun (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) (ℓ : Nat) ↦ ec56481_1645_1_630 g ℓ (ec56481_1645_1_222 g) (ec56481_1645_1_247 g) ec56481_1645_1_455 ec56481_1645_1_323 (ec56481_1645_1_720 g ℓ)

theorem ec56481_1645_1_735 :
    ∀ (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) (ℓ : Nat), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 589823002804940700) ec56481_1645_1_179 (ec56481_1645_1_613 g ℓ) ec56481_1645_1_57 (ec56481_1645_1_385 g) :=
  fun (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) (ℓ : Nat) ↦ ec56481_1645_1_620 g ℓ ec56481_1645_1_57 ec56481_1645_1_214 (ec56481_1645_1_385 g) (ec56481_1645_1_724 g ℓ)

theorem ec56481_1645_1_736 :
    ∀ (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) (ℓ : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 589823002804940700) ec56481_1645_1_179 (ec56481_1645_1_613 g ℓ)) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg ec56481_1645_1_214) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.neg ec56481_1645_1_179 ec56481_1645_1_57) :=
  fun (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) (ℓ : Nat) ↦ ec56481_1645_1_618 g ℓ ec56481_1645_1_57 ec56481_1645_1_214 (ec56481_1645_1_385 g) (ec56481_1645_1_724 g ℓ)

theorem ec56481_1645_1_737 :
    ∀ (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) (ℓ : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 589823002804940700) ec56481_1645_1_179 (ec56481_1645_1_613 g ℓ)) ec56481_1645_1_214 (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.pos ec56481_1645_1_179 ec56481_1645_1_57) :=
  fun (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) (ℓ : Nat) ↦ ec56481_1645_1_622 g ℓ ec56481_1645_1_57 ec56481_1645_1_214 (ec56481_1645_1_385 g) (ec56481_1645_1_724 g ℓ)

theorem ec56481_1645_1_741 :
    ∀ (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) (ℓ : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec56481_1645_1_621 g ℓ) (ec56481_1645_1_175 g) ec56481_1645_1_209 → @Eq.{1} Real (ec56481_1645_1_175 g) (ec56481_1645_1_40 g) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec56481_1645_1_621 g ℓ) (Nat.add ec56481_1645_1_260 ec56481_1645_1_209) Bool.false :=
  fun (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) (ℓ : Nat) ↦ ec56481_1645_1_630 g ℓ (ec56481_1645_1_40 g) (ec56481_1645_1_175 g) ec56481_1645_1_260 ec56481_1645_1_209 (ec56481_1645_1_727 g ℓ)

theorem ec56481_1645_1_742 :
    ∀ (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) (ℓ : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec56481_1645_1_621 g ℓ) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.add (ec56481_1645_1_22 g) (ec56481_1645_1_64 ℓ)) (Nat.add ec56481_1645_1_341 ec56481_1645_1_281) :=
  fun (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) (ℓ : Nat) ↦ ec56481_1645_1_631 g ℓ (ec56481_1645_1_22 g) (ec56481_1645_1_64 ℓ) ec56481_1645_1_341 ec56481_1645_1_281 (ec56481_1645_1_622 g ℓ ec56481_1645_1_167 (ec56481_1645_1_22 g) (ec56481_1645_1_604 g ℓ) (ec56481_1645_1_689 g ℓ)) (ec56481_1645_1_622 g ℓ ec56481_1645_1_111 (ec56481_1645_1_64 ℓ) (ec56481_1645_1_540 g ℓ) (ec56481_1645_1_702 g ℓ))

theorem ec56481_1645_1_743 :
    ∀ (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) (ℓ : Nat), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 589823002804940700) ec56481_1645_1_179 (ec56481_1645_1_613 g ℓ) ec56481_1645_1_29 (ec56481_1645_1_276 g) :=
  fun (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) (ℓ : Nat) ↦ ec56481_1645_1_620 g ℓ ec56481_1645_1_29 ec56481_1645_1_137 (ec56481_1645_1_276 g) (ec56481_1645_1_735 g ℓ)

theorem ec56481_1645_1_744 :
    ∀ (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) (ℓ : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 589823002804940700) ec56481_1645_1_179 (ec56481_1645_1_613 g ℓ)) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg ec56481_1645_1_137) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.neg ec56481_1645_1_179 ec56481_1645_1_29) :=
  fun (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) (ℓ : Nat) ↦ ec56481_1645_1_618 g ℓ ec56481_1645_1_29 ec56481_1645_1_137 (ec56481_1645_1_276 g) (ec56481_1645_1_735 g ℓ)

theorem ec56481_1645_1_746 :
    ∀ (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) (ℓ : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec56481_1645_1_621 g ℓ) (OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement.R g) ec56481_1645_1_230 → @LE.le.{0} Real Real.instLE ec56481_1645_1_214 (OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement.R g) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec56481_1645_1_621 g ℓ) (Nat.add ec56481_1645_1_223 ec56481_1645_1_230) Bool.false :=
  fun (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) (ℓ : Nat) ↦ ec56481_1645_1_627 g ℓ ec56481_1645_1_214 (OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement.R g) ec56481_1645_1_223 ec56481_1645_1_230 (ec56481_1645_1_736 g ℓ)

theorem ec56481_1645_1_747 :
    ∀ (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) (ℓ : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec56481_1645_1_669 g ℓ) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg (ec56481_1645_1_20 g)) ec56481_1645_1_364 → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec56481_1645_1_669 g ℓ) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.add (ec56481_1645_1_196 g) (ec56481_1645_1_20 g))) (Nat.add ec56481_1645_1_373 ec56481_1645_1_364) :=
  fun (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) (ℓ : Nat) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.addM (ec56481_1645_1_669 g ℓ) (ec56481_1645_1_196 g) (ec56481_1645_1_20 g) ec56481_1645_1_373 ec56481_1645_1_364 (ec56481_1645_1_731 g ℓ)

theorem ec56481_1645_1_750 :
    ∀ (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) (ℓ : Nat), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 589823002804940700) ec56481_1645_1_179 (ec56481_1645_1_613 g ℓ) ec56481_1645_1_16 ec56481_1645_1_91 :=
  fun (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) (ℓ : Nat) ↦ ec56481_1645_1_620 g ℓ ec56481_1645_1_16 (ec56481_1645_1_175 g) ec56481_1645_1_91 (ec56481_1645_1_743 g ℓ)

theorem ec56481_1645_1_751 :
    ∀ (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) (ℓ : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 589823002804940700) ec56481_1645_1_179 (ec56481_1645_1_613 g ℓ)) (ec56481_1645_1_175 g) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.pos ec56481_1645_1_179 ec56481_1645_1_16) :=
  fun (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) (ℓ : Nat) ↦ ec56481_1645_1_622 g ℓ ec56481_1645_1_16 (ec56481_1645_1_175 g) ec56481_1645_1_91 (ec56481_1645_1_743 g ℓ)

theorem ec56481_1645_1_752 :
    ∀ (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) (ℓ : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 589823002804940700) ec56481_1645_1_179 (ec56481_1645_1_613 g ℓ)) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg (ec56481_1645_1_175 g)) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.neg ec56481_1645_1_179 ec56481_1645_1_16) :=
  fun (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) (ℓ : Nat) ↦ ec56481_1645_1_618 g ℓ ec56481_1645_1_16 (ec56481_1645_1_175 g) ec56481_1645_1_91 (ec56481_1645_1_743 g ℓ)

theorem ec56481_1645_1_753 :
    ∀ (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) (ℓ : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec56481_1645_1_621 g ℓ) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale (nat_lit 100) ec56481_1645_1_137)) (Nat.mul (nat_lit 100) ec56481_1645_1_216) :=
  fun (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) (ℓ : Nat) ↦ ec56481_1645_1_628 g ℓ ec56481_1645_1_137 ec56481_1645_1_216 (nat_lit 100) (ec56481_1645_1_744 g ℓ)

theorem ec56481_1645_1_755 :
    ∀ (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) (ℓ : Nat), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 429496704169808872853401500) ec56481_1645_1_235 (ec56481_1645_1_663 g ℓ) ec56481_1645_1_166 (ec56481_1645_1_602 g) :=
  fun (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) (ℓ : Nat) ↦ ec56481_1645_1_668 g ℓ ec56481_1645_1_166 (ec56481_1645_1_247 g) (ec56481_1645_1_602 g) (ec56481_1645_1_729 g ℓ)

theorem ec56481_1645_1_756 :
    ∀ (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) (ℓ : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 429496704169808872853401500) ec56481_1645_1_235 (ec56481_1645_1_663 g ℓ)) (ec56481_1645_1_247 g) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.pos ec56481_1645_1_235 ec56481_1645_1_166) :=
  fun (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) (ℓ : Nat) ↦ ec56481_1645_1_667 g ℓ ec56481_1645_1_166 (ec56481_1645_1_247 g) (ec56481_1645_1_602 g) (ec56481_1645_1_729 g ℓ)

theorem ec56481_1645_1_761 :
    ∀ (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) (ℓ : Nat), @Eq.{1} Real (ec56481_1645_1_174 g) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale (nat_lit 399) (OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement.size g))) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec56481_1645_1_621 g ℓ) (Nat.add ec56481_1645_1_350 ec56481_1645_1_263) Bool.false :=
  fun (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) (ℓ : Nat) ↦ ec56481_1645_1_629 g ℓ (ec56481_1645_1_174 g) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale (nat_lit 399) (OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement.size g))) ec56481_1645_1_350 ec56481_1645_1_263 (ec56481_1645_1_618 g ℓ ec56481_1645_1_168 (ec56481_1645_1_174 g) (ec56481_1645_1_609 g ℓ) (ec56481_1645_1_619 g ℓ)) (ec56481_1645_1_721 g ℓ)

theorem ec56481_1645_1_762 :
    ∀ (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) (ℓ : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec56481_1645_1_621 g ℓ) (Nat.add ec56481_1645_1_350 ec56481_1645_1_263) Bool.false :=
  fun (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) (ℓ : Nat) ↦ ec56481_1645_1_761 g ℓ (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.Scale.linear (ec56481_1645_1_174 g) (OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement.size g) Bool.true (nat_lit 399) (nat_lit 0) (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.Scale.left ec56481_1645_1_142 (OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement.size g) Bool.true (nat_lit 399) (nat_lit 1) (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.Scale.negate ec56481_1645_1_129 Bool.false (nat_lit 399) (nat_lit 1) (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.Scale.nat (nat_lit 399)))))

theorem ec56481_1645_1_763 :
    ∀ (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) (ℓ : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 589823002804940700) ec56481_1645_1_179 (ec56481_1645_1_613 g ℓ)) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg ec56481_1645_1_41) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.neg ec56481_1645_1_179 (nat_lit 1)) :=
  fun (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) (ℓ : Nat) ↦ ec56481_1645_1_618 g ℓ (nat_lit 1) ec56481_1645_1_41 (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.nil (nat_lit 589823002804940700)) (ec56481_1645_1_750 g ℓ)

theorem ec56481_1645_1_764 :
    ∀ (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) (ℓ : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 589823002804940700) ec56481_1645_1_179 (ec56481_1645_1_613 g ℓ)) ec56481_1645_1_41 (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.pos ec56481_1645_1_179 (nat_lit 1)) :=
  fun (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) (ℓ : Nat) ↦ ec56481_1645_1_622 g ℓ (nat_lit 1) ec56481_1645_1_41 (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.nil (nat_lit 589823002804940700)) (ec56481_1645_1_750 g ℓ)

theorem ec56481_1645_1_765 :
    ∀ (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) (ℓ : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec56481_1645_1_621 g ℓ) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.add (ec56481_1645_1_197 g) (ec56481_1645_1_20 g)) (Nat.add ec56481_1645_1_310 ec56481_1645_1_314) :=
  fun (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) (ℓ : Nat) ↦ ec56481_1645_1_631 g ℓ (ec56481_1645_1_197 g) (ec56481_1645_1_20 g) ec56481_1645_1_310 ec56481_1645_1_314 (ec56481_1645_1_622 g ℓ ec56481_1645_1_132 (ec56481_1645_1_197 g) (ec56481_1645_1_578 g ℓ) (ec56481_1645_1_698 g ℓ)) (ec56481_1645_1_622 g ℓ ec56481_1645_1_139 (ec56481_1645_1_20 g) (ec56481_1645_1_584 g ℓ) (ec56481_1645_1_696 g ℓ))

theorem ec56481_1645_1_766 :
    ∀ (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) (ℓ : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec56481_1645_1_621 g ℓ) ec56481_1645_1_63 ec56481_1645_1_201 → @LT.lt.{0} Real Real.instLT ec56481_1645_1_150 ec56481_1645_1_63 → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec56481_1645_1_621 g ℓ) (Nat.add ec56481_1645_1_220 ec56481_1645_1_201) Bool.true :=
  fun (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) (ℓ : Nat) ↦ ec56481_1645_1_624 g ℓ ec56481_1645_1_150 ec56481_1645_1_63 ec56481_1645_1_220 ec56481_1645_1_201 (ec56481_1645_1_753 g ℓ)

theorem ec56481_1645_1_767 :
    ∀ (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) (ℓ : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec56481_1645_1_621 g ℓ) (ec56481_1645_1_196 g) ec56481_1645_1_326 → @Eq.{1} Real (ec56481_1645_1_196 g) (ec56481_1645_1_175 g) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec56481_1645_1_621 g ℓ) (Nat.add ec56481_1645_1_202 ec56481_1645_1_326) Bool.false :=
  fun (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) (ℓ : Nat) ↦ ec56481_1645_1_630 g ℓ (ec56481_1645_1_175 g) (ec56481_1645_1_196 g) ec56481_1645_1_202 ec56481_1645_1_326 (ec56481_1645_1_752 g ℓ)

theorem ec56481_1645_1_768 :
    ∀ (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) (ℓ : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec56481_1645_1_621 g ℓ) (Nat.mul (Nat.succ (nat_lit 1638399)) ec56481_1645_1_445) Bool.false :=
  fun (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) (ℓ : Nat) ↦ ec56481_1645_1_625 g ℓ ec56481_1645_1_445 Bool.false (nat_lit 1638399) (ec56481_1645_1_762 g ℓ)

theorem ec56481_1645_1_770 :
    ∀ (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) (ℓ : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec56481_1645_1_621 g ℓ) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale (nat_lit 1048576) ec56481_1645_1_41) (Nat.mul (nat_lit 1048576) ec56481_1645_1_191) :=
  fun (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) (ℓ : Nat) ↦ ec56481_1645_1_636 g ℓ (nat_lit 1048576) (ec56481_1645_1_764 g ℓ)

theorem ec56481_1645_1_771 :
    ∀ (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) (ℓ : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec56481_1645_1_621 g ℓ) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale (nat_lit 70) ec56481_1645_1_41) (Nat.mul (nat_lit 70) ec56481_1645_1_191) :=
  fun (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) (ℓ : Nat) ↦ ec56481_1645_1_636 g ℓ (nat_lit 70) (ec56481_1645_1_764 g ℓ)

theorem ec56481_1645_1_772 :
    ∀ (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) (ℓ : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec56481_1645_1_621 g ℓ) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale (nat_lit 10000000000) ec56481_1645_1_41)) (Nat.mul (nat_lit 10000000000) ec56481_1645_1_193) :=
  fun (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) (ℓ : Nat) ↦ ec56481_1645_1_628 g ℓ ec56481_1645_1_41 ec56481_1645_1_193 (nat_lit 10000000000) (ec56481_1645_1_763 g ℓ)

theorem ec56481_1645_1_777 :
    ∀ (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) (ℓ : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 429496704169808872853401500) ec56481_1645_1_235 (ec56481_1645_1_663 g ℓ)) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg (ec56481_1645_1_20 g)) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.neg ec56481_1645_1_235 ec56481_1645_1_159) :=
  fun (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) (ℓ : Nat) ↦ ec56481_1645_1_666 g ℓ ec56481_1645_1_159 (ec56481_1645_1_20 g) (ec56481_1645_1_598 g) (ec56481_1645_1_755 g ℓ)

theorem ec56481_1645_1_778 :
    ∀ (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) (ℓ : Nat), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 429496704169808872853401500) ec56481_1645_1_235 (ec56481_1645_1_663 g ℓ) ec56481_1645_1_159 (ec56481_1645_1_598 g) :=
  fun (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) (ℓ : Nat) ↦ ec56481_1645_1_668 g ℓ ec56481_1645_1_159 (ec56481_1645_1_20 g) (ec56481_1645_1_598 g) (ec56481_1645_1_755 g ℓ)

theorem ec56481_1645_1_779 :
    ∀ (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) (ℓ : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 429496704169808872853401500) ec56481_1645_1_235 (ec56481_1645_1_663 g ℓ)) (ec56481_1645_1_20 g) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.pos ec56481_1645_1_235 ec56481_1645_1_159) :=
  fun (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) (ℓ : Nat) ↦ ec56481_1645_1_667 g ℓ ec56481_1645_1_159 (ec56481_1645_1_20 g) (ec56481_1645_1_598 g) (ec56481_1645_1_755 g ℓ)

theorem ec56481_1645_1_780 :
    ∀ (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) (ℓ : Nat), @LT.lt.{0} Real Real.instLT OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.zero ec56481_1645_1_41 → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec56481_1645_1_621 g ℓ) (Nat.add (nat_lit 0) ec56481_1645_1_191) Bool.true :=
  fun (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) (ℓ : Nat) ↦ ec56481_1645_1_624 g ℓ OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.zero ec56481_1645_1_41 (nat_lit 0) ec56481_1645_1_191 (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.zeroM (ec56481_1645_1_621 g ℓ)) (ec56481_1645_1_764 g ℓ)

theorem ec56481_1645_1_781 :
    ∀ (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) (ℓ : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec56481_1645_1_621 g ℓ) (Nat.add (nat_lit 0) ec56481_1645_1_191) Bool.true :=
  fun (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) (ℓ : Nat) ↦ ec56481_1645_1_780 g ℓ OAI.NumberTheory.Transcendence.Arith.Scl.Rules.one_rule

theorem ec56481_1645_1_782 :
    ∀ (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) (ℓ : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec56481_1645_1_621 g ℓ) ec56481_1645_1_214 ec56481_1645_1_224 → @Eq.{1} Real ec56481_1645_1_214 ec56481_1645_1_65 → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec56481_1645_1_621 g ℓ) (Nat.add ec56481_1645_1_208 ec56481_1645_1_224) Bool.false :=
  fun (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) (ℓ : Nat) ↦ ec56481_1645_1_630 g ℓ ec56481_1645_1_65 ec56481_1645_1_214 ec56481_1645_1_208 ec56481_1645_1_224 (ec56481_1645_1_772 g ℓ)

theorem ec56481_1645_1_784 :
    ∀ (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) (ℓ : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec56481_1645_1_621 g ℓ) (Nat.mul (Nat.succ (nat_lit 147455749972638719)) ec56481_1645_1_204) Bool.true :=
  fun (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) (ℓ : Nat) ↦ ec56481_1645_1_625 g ℓ ec56481_1645_1_204 Bool.true (nat_lit 147455749972638719) (ec56481_1645_1_781 g ℓ)

theorem ec56481_1645_1_789 :
    ∀ (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) (ℓ : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 429496704169808872853401500) ec56481_1645_1_235 (ec56481_1645_1_663 g ℓ)) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg (ec56481_1645_1_270 g)) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.neg ec56481_1645_1_235 ec56481_1645_1_146) :=
  fun (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) (ℓ : Nat) ↦ ec56481_1645_1_666 g ℓ ec56481_1645_1_146 (ec56481_1645_1_270 g) (ec56481_1645_1_589 g) (ec56481_1645_1_778 g ℓ)

theorem ec56481_1645_1_790 :
    ∀ (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) (ℓ : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 429496704169808872853401500) ec56481_1645_1_235 (ec56481_1645_1_663 g ℓ)) (ec56481_1645_1_270 g) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.pos ec56481_1645_1_235 ec56481_1645_1_146) :=
  fun (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) (ℓ : Nat) ↦ ec56481_1645_1_667 g ℓ ec56481_1645_1_146 (ec56481_1645_1_270 g) (ec56481_1645_1_589 g) (ec56481_1645_1_778 g ℓ)

theorem ec56481_1645_1_791 :
    ∀ (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) (ℓ : Nat), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 429496704169808872853401500) ec56481_1645_1_235 (ec56481_1645_1_663 g ℓ) ec56481_1645_1_146 (ec56481_1645_1_589 g) :=
  fun (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) (ℓ : Nat) ↦ ec56481_1645_1_668 g ℓ ec56481_1645_1_146 (ec56481_1645_1_270 g) (ec56481_1645_1_589 g) (ec56481_1645_1_778 g ℓ)

theorem ec56481_1645_1_793 :
    ∀ (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) (ℓ : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec56481_1645_1_621 g ℓ) ec56481_1645_1_397 Bool.true → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec56481_1645_1_621 g ℓ) (Nat.add ec56481_1645_1_219 ec56481_1645_1_397) (Bool.or Bool.true Bool.true) :=
  fun (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) (ℓ : Nat) ↦ ec56481_1645_1_626 g ℓ ec56481_1645_1_219 ec56481_1645_1_397 Bool.true Bool.true (ec56481_1645_1_784 g ℓ)

theorem ec56481_1645_1_794 :
    ∀ (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) (ℓ : Nat), @Eq.{1} Real (ec56481_1645_1_247 g) (ec56481_1645_1_222 g) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec56481_1645_1_621 g ℓ) (Nat.add ec56481_1645_1_455 ec56481_1645_1_323) Bool.false :=
  fun (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) (ℓ : Nat) ↦ ec56481_1645_1_734 g ℓ (ec56481_1645_1_622 g ℓ ec56481_1645_1_145 (ec56481_1645_1_247 g) (ec56481_1645_1_590 g ℓ) (ec56481_1645_1_693 g ℓ))

theorem ec56481_1645_1_799 :
    ∀ (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) (ℓ : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec56481_1645_1_669 g ℓ) ec56481_1645_1_62 ec56481_1645_1_265 → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec56481_1645_1_669 g ℓ) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.add (ec56481_1645_1_270 g) ec56481_1645_1_62) (Nat.add ec56481_1645_1_360 ec56481_1645_1_265) :=
  fun (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) (ℓ : Nat) ↦ ec56481_1645_1_678 g ℓ (ec56481_1645_1_270 g) ec56481_1645_1_62 ec56481_1645_1_360 ec56481_1645_1_265 (ec56481_1645_1_790 g ℓ)

theorem ec56481_1645_1_800 :
    ∀ (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) (ℓ : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec56481_1645_1_669 g ℓ) (ec56481_1645_1_294 g) ec56481_1645_1_354 → @Eq.{1} Real (ec56481_1645_1_294 g) (ec56481_1645_1_270 g) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec56481_1645_1_669 g ℓ) (Nat.add ec56481_1645_1_358 ec56481_1645_1_354) Bool.false :=
  fun (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) (ℓ : Nat) ↦ ec56481_1645_1_675 g ℓ (ec56481_1645_1_270 g) (ec56481_1645_1_294 g) ec56481_1645_1_358 ec56481_1645_1_354 (ec56481_1645_1_789 g ℓ)

theorem ec56481_1645_1_802 :
    ∀ (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) (ℓ : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 429496704169808872853401500) ec56481_1645_1_235 (ec56481_1645_1_663 g ℓ)) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg (ec56481_1645_1_294 g)) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.neg ec56481_1645_1_235 ec56481_1645_1_136) :=
  fun (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) (ℓ : Nat) ↦ ec56481_1645_1_666 g ℓ ec56481_1645_1_136 (ec56481_1645_1_294 g) (ec56481_1645_1_579 g) (ec56481_1645_1_791 g ℓ)

theorem ec56481_1645_1_803 :
    ∀ (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) (ℓ : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 429496704169808872853401500) ec56481_1645_1_235 (ec56481_1645_1_663 g ℓ)) (ec56481_1645_1_294 g) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.pos ec56481_1645_1_235 ec56481_1645_1_136) :=
  fun (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) (ℓ : Nat) ↦ ec56481_1645_1_667 g ℓ ec56481_1645_1_136 (ec56481_1645_1_294 g) (ec56481_1645_1_579 g) (ec56481_1645_1_791 g ℓ)

theorem ec56481_1645_1_804 :
    ∀ (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) (ℓ : Nat), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 429496704169808872853401500) ec56481_1645_1_235 (ec56481_1645_1_663 g ℓ) ec56481_1645_1_136 (ec56481_1645_1_579 g) :=
  fun (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) (ℓ : Nat) ↦ ec56481_1645_1_668 g ℓ ec56481_1645_1_136 (ec56481_1645_1_294 g) (ec56481_1645_1_579 g) (ec56481_1645_1_791 g ℓ)

theorem ec56481_1645_1_808 :
    ∀ (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) (ℓ : Nat), @Eq.{1} Real (ec56481_1645_1_196 g) (ec56481_1645_1_175 g) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec56481_1645_1_621 g ℓ) (Nat.add ec56481_1645_1_202 ec56481_1645_1_326) Bool.false :=
  fun (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) (ℓ : Nat) ↦ ec56481_1645_1_767 g ℓ (ec56481_1645_1_622 g ℓ ec56481_1645_1_156 (ec56481_1645_1_196 g) (ec56481_1645_1_597 g ℓ) (ec56481_1645_1_691 g ℓ))

theorem ec56481_1645_1_809 :
    ∀ (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) (ℓ : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec56481_1645_1_621 g ℓ) (Nat.add ec56481_1645_1_202 ec56481_1645_1_326) Bool.false :=
  fun (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) (ℓ : Nat) ↦ ec56481_1645_1_808 g ℓ (ec56481_1645_1_186 g)

theorem ec56481_1645_1_813 :
    ∀ (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) (ℓ : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec56481_1645_1_669 g ℓ) (ec56481_1645_1_98 g) ec56481_1645_1_348 → @LE.le.{0} Real Real.instLE (ec56481_1645_1_294 g) (ec56481_1645_1_98 g) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec56481_1645_1_669 g ℓ) (Nat.add ec56481_1645_1_357 ec56481_1645_1_348) Bool.false :=
  fun (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) (ℓ : Nat) ↦ ec56481_1645_1_674 g ℓ (ec56481_1645_1_294 g) (ec56481_1645_1_98 g) ec56481_1645_1_357 ec56481_1645_1_348 (ec56481_1645_1_802 g ℓ)

theorem ec56481_1645_1_814 :
    ∀ (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) (ℓ : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec56481_1645_1_621 g ℓ) (Nat.mul (Nat.succ (nat_lit 1638399)) ec56481_1645_1_421) Bool.false :=
  fun (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) (ℓ : Nat) ↦ ec56481_1645_1_625 g ℓ ec56481_1645_1_421 Bool.false (nat_lit 1638399) (ec56481_1645_1_809 g ℓ)

theorem ec56481_1645_1_816 :
    ∀ (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) (ℓ : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 429496704169808872853401500) ec56481_1645_1_235 (ec56481_1645_1_663 g ℓ)) (ec56481_1645_1_98 g) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.pos ec56481_1645_1_235 ec56481_1645_1_126) :=
  fun (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) (ℓ : Nat) ↦ ec56481_1645_1_667 g ℓ ec56481_1645_1_126 (ec56481_1645_1_98 g) (ec56481_1645_1_569 g) (ec56481_1645_1_804 g ℓ)

theorem ec56481_1645_1_817 :
    ∀ (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) (ℓ : Nat), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 429496704169808872853401500) ec56481_1645_1_235 (ec56481_1645_1_663 g ℓ) ec56481_1645_1_126 (ec56481_1645_1_569 g) :=
  fun (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) (ℓ : Nat) ↦ ec56481_1645_1_668 g ℓ ec56481_1645_1_126 (ec56481_1645_1_98 g) (ec56481_1645_1_569 g) (ec56481_1645_1_804 g ℓ)

theorem ec56481_1645_1_818 :
    ∀ (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) (ℓ : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 429496704169808872853401500) ec56481_1645_1_235 (ec56481_1645_1_663 g ℓ)) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg (ec56481_1645_1_98 g)) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.neg ec56481_1645_1_235 ec56481_1645_1_126) :=
  fun (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) (ℓ : Nat) ↦ ec56481_1645_1_666 g ℓ ec56481_1645_1_126 (ec56481_1645_1_98 g) (ec56481_1645_1_569 g) (ec56481_1645_1_804 g ℓ)

theorem ec56481_1645_1_827 :
    ∀ (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) (ℓ : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec56481_1645_1_621 g ℓ) ec56481_1645_1_454 Bool.false → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec56481_1645_1_621 g ℓ) (Nat.add ec56481_1645_1_424 ec56481_1645_1_454) (Bool.or Bool.false Bool.false) :=
  fun (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) (ℓ : Nat) ↦ ec56481_1645_1_626 g ℓ ec56481_1645_1_424 ec56481_1645_1_454 Bool.false Bool.false (ec56481_1645_1_814 g ℓ)

theorem ec56481_1645_1_829 :
    ∀ (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) (ℓ : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 429496704169808872853401500) ec56481_1645_1_235 (ec56481_1645_1_663 g ℓ)) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg (OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement.size g)) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.neg ec56481_1645_1_235 ec56481_1645_1_120) :=
  fun (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) (ℓ : Nat) ↦ ec56481_1645_1_666 g ℓ ec56481_1645_1_120 (OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement.size g) (ec56481_1645_1_561 g) (ec56481_1645_1_817 g ℓ)

theorem ec56481_1645_1_830 :
    ∀ (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) (ℓ : Nat), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 429496704169808872853401500) ec56481_1645_1_235 (ec56481_1645_1_663 g ℓ) ec56481_1645_1_120 (ec56481_1645_1_561 g) :=
  fun (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) (ℓ : Nat) ↦ ec56481_1645_1_668 g ℓ ec56481_1645_1_120 (OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement.size g) (ec56481_1645_1_561 g) (ec56481_1645_1_817 g ℓ)

theorem ec56481_1645_1_831 :
    ∀ (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) (ℓ : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 429496704169808872853401500) ec56481_1645_1_235 (ec56481_1645_1_663 g ℓ)) (OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement.size g) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.pos ec56481_1645_1_235 ec56481_1645_1_120) :=
  fun (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) (ℓ : Nat) ↦ ec56481_1645_1_667 g ℓ ec56481_1645_1_120 (OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement.size g) (ec56481_1645_1_561 g) (ec56481_1645_1_817 g ℓ)

theorem ec56481_1645_1_837 :
    ∀ (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) (ℓ : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec56481_1645_1_669 g ℓ) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale (nat_lit 390) (OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement.size g)) (Nat.mul (nat_lit 390) ec56481_1645_1_336) :=
  fun (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) (ℓ : Nat) ↦ ec56481_1645_1_679 g ℓ (OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement.size g) ec56481_1645_1_336 (nat_lit 390) (ec56481_1645_1_831 g ℓ)

theorem ec56481_1645_1_838 :
    ∀ (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) (ℓ : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec56481_1645_1_669 g ℓ) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale (nat_lit 100000) (OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement.size g))) (Nat.mul (nat_lit 100000) ec56481_1645_1_337) :=
  fun (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) (ℓ : Nat) ↦ ec56481_1645_1_673 g ℓ (OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement.size g) ec56481_1645_1_337 (nat_lit 100000) (ec56481_1645_1_829 g ℓ)

theorem ec56481_1645_1_839 :
    ∀ (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) (ℓ : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 429496704169808872853401500) ec56481_1645_1_235 (ec56481_1645_1_663 g ℓ)) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg (OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement.R g)) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.neg ec56481_1645_1_235 ec56481_1645_1_116) :=
  fun (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) (ℓ : Nat) ↦ ec56481_1645_1_666 g ℓ ec56481_1645_1_116 (OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement.R g) (ec56481_1645_1_550 g) (ec56481_1645_1_830 g ℓ)

theorem ec56481_1645_1_840 :
    ∀ (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) (ℓ : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 429496704169808872853401500) ec56481_1645_1_235 (ec56481_1645_1_663 g ℓ)) (OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement.R g) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.pos ec56481_1645_1_235 ec56481_1645_1_116) :=
  fun (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) (ℓ : Nat) ↦ ec56481_1645_1_667 g ℓ ec56481_1645_1_116 (OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement.R g) (ec56481_1645_1_550 g) (ec56481_1645_1_830 g ℓ)

theorem ec56481_1645_1_841 :
    ∀ (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) (ℓ : Nat), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 429496704169808872853401500) ec56481_1645_1_235 (ec56481_1645_1_663 g ℓ) ec56481_1645_1_116 (ec56481_1645_1_550 g) :=
  fun (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) (ℓ : Nat) ↦ ec56481_1645_1_668 g ℓ ec56481_1645_1_116 (OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement.R g) (ec56481_1645_1_550 g) (ec56481_1645_1_830 g ℓ)

theorem ec56481_1645_1_848 :
    ∀ (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) (ℓ : Nat), @LE.le.{0} Real Real.instLE (OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement.R g) (OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement.size g) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec56481_1645_1_621 g ℓ) (Nat.add ec56481_1645_1_236 ec56481_1645_1_248) Bool.false :=
  fun (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) (ℓ : Nat) ↦ ec56481_1645_1_733 g ℓ (ec56481_1645_1_709 g ℓ)

theorem ec56481_1645_1_850 :
    ∀ (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) (ℓ : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec56481_1645_1_669 g ℓ) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg (ec56481_1645_1_19 g))) ec56481_1645_1_351 :=
  fun (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) (ℓ : Nat) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.negM (ec56481_1645_1_669 g ℓ) (ec56481_1645_1_19 g) ec56481_1645_1_351 (ec56481_1645_1_837 g ℓ)

theorem ec56481_1645_1_851 :
    ∀ (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) (ℓ : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec56481_1645_1_669 g ℓ) (ec56481_1645_1_255 g) ec56481_1645_1_407 → @Eq.{1} Real (ec56481_1645_1_255 g) (ec56481_1645_1_26 g) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec56481_1645_1_669 g ℓ) (Nat.add ec56481_1645_1_346 ec56481_1645_1_407) Bool.false :=
  fun (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) (ℓ : Nat) ↦ ec56481_1645_1_675 g ℓ (ec56481_1645_1_26 g) (ec56481_1645_1_255 g) ec56481_1645_1_346 ec56481_1645_1_407 (ec56481_1645_1_838 g ℓ)

theorem ec56481_1645_1_857 :
    ∀ (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) (ℓ : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec56481_1645_1_669 g ℓ) ec56481_1645_1_62 ec56481_1645_1_265 → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec56481_1645_1_669 g ℓ) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.add (OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement.R g) ec56481_1645_1_62) (Nat.add ec56481_1645_1_329 ec56481_1645_1_265) :=
  fun (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) (ℓ : Nat) ↦ ec56481_1645_1_678 g ℓ (OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement.R g) ec56481_1645_1_62 ec56481_1645_1_329 ec56481_1645_1_265 (ec56481_1645_1_840 g ℓ)

theorem ec56481_1645_1_858 :
    ∀ (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) (ℓ : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec56481_1645_1_669 g ℓ) (OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement.size g) ec56481_1645_1_336 → @LE.le.{0} Real Real.instLE (OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement.R g) (OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement.size g) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec56481_1645_1_669 g ℓ) (Nat.add ec56481_1645_1_330 ec56481_1645_1_336) Bool.false :=
  fun (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) (ℓ : Nat) ↦ ec56481_1645_1_674 g ℓ (OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement.R g) (OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement.size g) ec56481_1645_1_330 ec56481_1645_1_336 (ec56481_1645_1_839 g ℓ)

theorem ec56481_1645_1_859 :
    ∀ (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) (ℓ : Nat), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 429496704169808872853401500) ec56481_1645_1_235 (ec56481_1645_1_663 g ℓ) ec56481_1645_1_108 (ec56481_1645_1_536 g) :=
  fun (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) (ℓ : Nat) ↦ ec56481_1645_1_668 g ℓ ec56481_1645_1_108 (ec56481_1645_1_115 g) (ec56481_1645_1_536 g) (ec56481_1645_1_841 g ℓ)

theorem ec56481_1645_1_860 :
    ∀ (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) (ℓ : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 429496704169808872853401500) ec56481_1645_1_235 (ec56481_1645_1_663 g ℓ)) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg (ec56481_1645_1_115 g)) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.neg ec56481_1645_1_235 ec56481_1645_1_108) :=
  fun (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) (ℓ : Nat) ↦ ec56481_1645_1_666 g ℓ ec56481_1645_1_108 (ec56481_1645_1_115 g) (ec56481_1645_1_536 g) (ec56481_1645_1_841 g ℓ)

theorem ec56481_1645_1_861 :
    ∀ (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) (ℓ : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 429496704169808872853401500) ec56481_1645_1_235 (ec56481_1645_1_663 g ℓ)) (ec56481_1645_1_115 g) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.pos ec56481_1645_1_235 ec56481_1645_1_108) :=
  fun (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) (ℓ : Nat) ↦ ec56481_1645_1_667 g ℓ ec56481_1645_1_108 (ec56481_1645_1_115 g) (ec56481_1645_1_536 g) (ec56481_1645_1_841 g ℓ)

theorem ec56481_1645_1_862 :
    ∀ (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) (ℓ : Nat), @Eq.{1} Real (ec56481_1645_1_244 g) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.add (ec56481_1645_1_197 g) (ec56481_1645_1_20 g)) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec56481_1645_1_621 g ℓ) (Nat.add ec56481_1645_1_296 ec56481_1645_1_440) Bool.false :=
  fun (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) (ℓ : Nat) ↦ ec56481_1645_1_629 g ℓ (ec56481_1645_1_244 g) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.add (ec56481_1645_1_197 g) (ec56481_1645_1_20 g)) ec56481_1645_1_296 ec56481_1645_1_440 (ec56481_1645_1_618 g ℓ ec56481_1645_1_123 (ec56481_1645_1_244 g) (ec56481_1645_1_552 g ℓ) (ec56481_1645_1_700 g ℓ)) (ec56481_1645_1_765 g ℓ)

theorem ec56481_1645_1_864 :
    ∀ (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) (ℓ : Nat), @LE.le.{0} Real Real.instLE (ec56481_1645_1_122 g ℓ) (ec56481_1645_1_38 g (ec56481_1645_1_64 ℓ)) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec56481_1645_1_621 g ℓ) (Nat.add ec56481_1645_1_257 ec56481_1645_1_442) Bool.false :=
  fun (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) (ℓ : Nat) ↦ ec56481_1645_1_712 g ℓ (ec56481_1645_1_742 g ℓ)

theorem ec56481_1645_1_867 :
    ∀ (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) (ℓ : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec56481_1645_1_669 g ℓ) (ec56481_1645_1_175 g) ec56481_1645_1_259 → @Eq.{1} Real (ec56481_1645_1_175 g) (ec56481_1645_1_40 g) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec56481_1645_1_669 g ℓ) (Nat.add ec56481_1645_1_351 ec56481_1645_1_259) Bool.false :=
  fun (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) (ℓ : Nat) ↦ ec56481_1645_1_675 g ℓ (ec56481_1645_1_40 g) (ec56481_1645_1_175 g) ec56481_1645_1_351 ec56481_1645_1_259 (ec56481_1645_1_850 g ℓ)

theorem ec56481_1645_1_875 :
    ∀ (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) (ℓ : Nat), @LE.le.{0} Real Real.instLE ec56481_1645_1_214 (OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement.R g) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec56481_1645_1_621 g ℓ) (Nat.add ec56481_1645_1_223 ec56481_1645_1_230) Bool.false :=
  fun (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) (ℓ : Nat) ↦ ec56481_1645_1_746 g ℓ (ec56481_1645_1_725 g ℓ)

theorem ec56481_1645_1_877 :
    ∀ (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) (ℓ : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec56481_1645_1_669 g ℓ) (ec56481_1645_1_103 g) ec56481_1645_1_353 → @Eq.{1} Real (ec56481_1645_1_115 g) (ec56481_1645_1_103 g) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec56481_1645_1_669 g ℓ) (Nat.add ec56481_1645_1_318 ec56481_1645_1_353) Bool.false :=
  fun (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) (ℓ : Nat) ↦ ec56481_1645_1_676 g ℓ (ec56481_1645_1_115 g) (ec56481_1645_1_103 g) ec56481_1645_1_318 ec56481_1645_1_353 (ec56481_1645_1_860 g ℓ)

theorem ec56481_1645_1_878 :
    ∀ (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) (ℓ : Nat), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 429496704169808872853401500) ec56481_1645_1_235 (ec56481_1645_1_663 g ℓ) ec56481_1645_1_90 (ec56481_1645_1_484 g) :=
  fun (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) (ℓ : Nat) ↦ ec56481_1645_1_668 g ℓ ec56481_1645_1_90 ec56481_1645_1_214 (ec56481_1645_1_484 g) (ec56481_1645_1_859 g ℓ)

theorem ec56481_1645_1_879 :
    ∀ (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) (ℓ : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 429496704169808872853401500) ec56481_1645_1_235 (ec56481_1645_1_663 g ℓ)) ec56481_1645_1_214 (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.pos ec56481_1645_1_235 ec56481_1645_1_90) :=
  fun (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) (ℓ : Nat) ↦ ec56481_1645_1_667 g ℓ ec56481_1645_1_90 ec56481_1645_1_214 (ec56481_1645_1_484 g) (ec56481_1645_1_859 g ℓ)

theorem ec56481_1645_1_891 :
    ∀ (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) (ℓ : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 429496704169808872853401500) ec56481_1645_1_235 (ec56481_1645_1_663 g ℓ)) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg (ec56481_1645_1_23 g)) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.neg ec56481_1645_1_235 ec56481_1645_1_72) :=
  fun (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) (ℓ : Nat) ↦ ec56481_1645_1_666 g ℓ ec56481_1645_1_72 (ec56481_1645_1_23 g) (ec56481_1645_1_447 g) (ec56481_1645_1_878 g ℓ)

theorem ec56481_1645_1_892 :
    ∀ (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) (ℓ : Nat), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 429496704169808872853401500) ec56481_1645_1_235 (ec56481_1645_1_663 g ℓ) ec56481_1645_1_72 (ec56481_1645_1_447 g) :=
  fun (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) (ℓ : Nat) ↦ ec56481_1645_1_668 g ℓ ec56481_1645_1_72 (ec56481_1645_1_23 g) (ec56481_1645_1_447 g) (ec56481_1645_1_878 g ℓ)

theorem ec56481_1645_1_893 :
    ∀ (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) (ℓ : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 429496704169808872853401500) ec56481_1645_1_235 (ec56481_1645_1_663 g ℓ)) (ec56481_1645_1_23 g) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.pos ec56481_1645_1_235 ec56481_1645_1_72) :=
  fun (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) (ℓ : Nat) ↦ ec56481_1645_1_667 g ℓ ec56481_1645_1_72 (ec56481_1645_1_23 g) (ec56481_1645_1_447 g) (ec56481_1645_1_878 g ℓ)

theorem ec56481_1645_1_898 :
    ∀ (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) (ℓ : Nat), @Eq.{1} Real (ec56481_1645_1_255 g) (ec56481_1645_1_26 g) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec56481_1645_1_669 g ℓ) (Nat.add ec56481_1645_1_346 ec56481_1645_1_407) Bool.false :=
  fun (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) (ℓ : Nat) ↦ ec56481_1645_1_851 g ℓ (ec56481_1645_1_667 g ℓ ec56481_1645_1_221 (ec56481_1645_1_255 g) (ec56481_1645_1_646 g ℓ) (ec56481_1645_1_670 g ℓ))

theorem ec56481_1645_1_899 :
    ∀ (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) (ℓ : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec56481_1645_1_669 g ℓ) (Nat.add ec56481_1645_1_346 ec56481_1645_1_407) Bool.false :=
  fun (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) (ℓ : Nat) ↦ ec56481_1645_1_898 g ℓ (ec56481_1645_1_480 g)

theorem ec56481_1645_1_901 :
    ∀ (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) (ℓ : Nat), @Eq.{1} Real (ec56481_1645_1_175 g) (ec56481_1645_1_40 g) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec56481_1645_1_621 g ℓ) (Nat.add ec56481_1645_1_260 ec56481_1645_1_209) Bool.false :=
  fun (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) (ℓ : Nat) ↦ ec56481_1645_1_741 g ℓ (ec56481_1645_1_751 g ℓ)

theorem ec56481_1645_1_902 :
    ∀ (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) (ℓ : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec56481_1645_1_621 g ℓ) (Nat.add ec56481_1645_1_260 ec56481_1645_1_209) Bool.false :=
  fun (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) (ℓ : Nat) ↦ ec56481_1645_1_901 g ℓ (ec56481_1645_1_420 g)

theorem ec56481_1645_1_903 :
    ∀ (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) (ℓ : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 429496704169808872853401500) ec56481_1645_1_235 (ec56481_1645_1_663 g ℓ)) ec56481_1645_1_137 (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.pos ec56481_1645_1_235 ec56481_1645_1_48) :=
  fun (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) (ℓ : Nat) ↦ ec56481_1645_1_667 g ℓ ec56481_1645_1_48 ec56481_1645_1_137 (ec56481_1645_1_396 g) (ec56481_1645_1_892 g ℓ)

theorem ec56481_1645_1_904 :
    ∀ (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) (ℓ : Nat), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 429496704169808872853401500) ec56481_1645_1_235 (ec56481_1645_1_663 g ℓ) ec56481_1645_1_48 (ec56481_1645_1_396 g) :=
  fun (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) (ℓ : Nat) ↦ ec56481_1645_1_668 g ℓ ec56481_1645_1_48 ec56481_1645_1_137 (ec56481_1645_1_396 g) (ec56481_1645_1_892 g ℓ)

theorem ec56481_1645_1_906 :
    ∀ (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) (ℓ : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec56481_1645_1_669 g ℓ) (ec56481_1645_1_115 g) ec56481_1645_1_322 → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec56481_1645_1_669 g ℓ) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.add (ec56481_1645_1_23 g) (ec56481_1645_1_115 g)) (Nat.add ec56481_1645_1_308 ec56481_1645_1_322) :=
  fun (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) (ℓ : Nat) ↦ ec56481_1645_1_678 g ℓ (ec56481_1645_1_23 g) (ec56481_1645_1_115 g) ec56481_1645_1_308 ec56481_1645_1_322 (ec56481_1645_1_893 g ℓ)

theorem ec56481_1645_1_907 :
    ∀ (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) (ℓ : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec56481_1645_1_669 g ℓ) (ec56481_1645_1_20 g) ec56481_1645_1_366 → @LE.le.{0} Real Real.instLE (ec56481_1645_1_23 g) (ec56481_1645_1_20 g) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec56481_1645_1_669 g ℓ) (Nat.add ec56481_1645_1_309 ec56481_1645_1_366) Bool.false :=
  fun (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) (ℓ : Nat) ↦ ec56481_1645_1_674 g ℓ (ec56481_1645_1_23 g) (ec56481_1645_1_20 g) ec56481_1645_1_309 ec56481_1645_1_366 (ec56481_1645_1_891 g ℓ)

theorem ec56481_1645_1_908 :
    ∀ (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) (ℓ : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec56481_1645_1_621 g ℓ) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.add (OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement.R g) ec56481_1645_1_62) (Nat.add ec56481_1645_1_230 ec56481_1645_1_205) :=
  fun (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) (ℓ : Nat) ↦ ec56481_1645_1_732 g ℓ (ec56481_1645_1_770 g ℓ)

theorem ec56481_1645_1_912 :
    ∀ (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) (ℓ : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec56481_1645_1_621 g ℓ) (Nat.mul (Nat.succ (nat_lit 1638399)) ec56481_1645_1_404) Bool.false :=
  fun (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) (ℓ : Nat) ↦ ec56481_1645_1_625 g ℓ ec56481_1645_1_404 Bool.false (nat_lit 1638399) (ec56481_1645_1_902 g ℓ)

theorem ec56481_1645_1_915 :
    ∀ (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) (ℓ : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec56481_1645_1_669 g ℓ) (Nat.mul (Nat.succ (nat_lit 107374182399)) ec56481_1645_1_501) Bool.false :=
  fun (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) (ℓ : Nat) ↦ ec56481_1645_1_677 g ℓ ec56481_1645_1_501 Bool.false (nat_lit 107374182399) (ec56481_1645_1_899 g ℓ)

theorem ec56481_1645_1_916 :
    ∀ (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) (ℓ : Nat), @Eq.{1} Real ec56481_1645_1_214 ec56481_1645_1_65 → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec56481_1645_1_621 g ℓ) (Nat.add ec56481_1645_1_208 ec56481_1645_1_224) Bool.false :=
  fun (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) (ℓ : Nat) ↦ ec56481_1645_1_782 g ℓ (ec56481_1645_1_737 g ℓ)

theorem ec56481_1645_1_918 :
    ∀ (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) (ℓ : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec56481_1645_1_669 g ℓ) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale (nat_lit 1) ec56481_1645_1_137) (Nat.mul (nat_lit 1) ec56481_1645_1_297) :=
  fun (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) (ℓ : Nat) ↦ ec56481_1645_1_679 g ℓ ec56481_1645_1_137 ec56481_1645_1_297 (nat_lit 1) (ec56481_1645_1_903 g ℓ)

theorem ec56481_1645_1_919 :
    ∀ (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) (ℓ : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 429496704169808872853401500) ec56481_1645_1_235 (ec56481_1645_1_663 g ℓ)) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg (ec56481_1645_1_152 g)) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.neg ec56481_1645_1_235 ec56481_1645_1_28) :=
  fun (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) (ℓ : Nat) ↦ ec56481_1645_1_666 g ℓ ec56481_1645_1_28 (ec56481_1645_1_152 g) (ec56481_1645_1_280 g) (ec56481_1645_1_904 g ℓ)

theorem ec56481_1645_1_920 :
    ∀ (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) (ℓ : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 429496704169808872853401500) ec56481_1645_1_235 (ec56481_1645_1_663 g ℓ)) (ec56481_1645_1_152 g) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.pos ec56481_1645_1_235 ec56481_1645_1_28) :=
  fun (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) (ℓ : Nat) ↦ ec56481_1645_1_667 g ℓ ec56481_1645_1_28 (ec56481_1645_1_152 g) (ec56481_1645_1_280 g) (ec56481_1645_1_904 g ℓ)

theorem ec56481_1645_1_921 :
    ∀ (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) (ℓ : Nat), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 429496704169808872853401500) ec56481_1645_1_235 (ec56481_1645_1_663 g ℓ) ec56481_1645_1_28 (ec56481_1645_1_280 g) :=
  fun (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) (ℓ : Nat) ↦ ec56481_1645_1_668 g ℓ ec56481_1645_1_28 (ec56481_1645_1_152 g) (ec56481_1645_1_280 g) (ec56481_1645_1_904 g ℓ)

theorem ec56481_1645_1_922 :
    ∀ (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) (ℓ : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec56481_1645_1_621 g ℓ) (Nat.add ec56481_1645_1_208 ec56481_1645_1_224) Bool.false :=
  fun (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) (ℓ : Nat) ↦ ec56481_1645_1_916 g ℓ ec56481_1645_1_384

theorem ec56481_1645_1_925 :
    ∀ (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) (ℓ : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec56481_1645_1_621 g ℓ) ec56481_1645_1_518 Bool.false → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec56481_1645_1_621 g ℓ) (Nat.add ec56481_1645_1_409 ec56481_1645_1_518) (Bool.or Bool.false Bool.false) :=
  fun (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) (ℓ : Nat) ↦ ec56481_1645_1_626 g ℓ ec56481_1645_1_409 ec56481_1645_1_518 Bool.false Bool.false (ec56481_1645_1_912 g ℓ)

theorem ec56481_1645_1_928 :
    ∀ (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) (ℓ : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec56481_1645_1_669 g ℓ) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.add (ec56481_1645_1_196 g) (ec56481_1645_1_20 g))) (Nat.add ec56481_1645_1_373 ec56481_1645_1_364) :=
  fun (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) (ℓ : Nat) ↦ ec56481_1645_1_747 g ℓ (ec56481_1645_1_777 g ℓ)

theorem ec56481_1645_1_930 :
    ∀ (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) (ℓ : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec56481_1645_1_621 g ℓ) (Nat.mul (Nat.succ (nat_lit 14745574)) ec56481_1645_1_383) Bool.false :=
  fun (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) (ℓ : Nat) ↦ ec56481_1645_1_625 g ℓ ec56481_1645_1_383 Bool.false (nat_lit 14745574) (ec56481_1645_1_922 g ℓ)

theorem ec56481_1645_1_931 :
    ∀ (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) (ℓ : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec56481_1645_1_669 g ℓ) ec56481_1645_1_453 Bool.false → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec56481_1645_1_669 g ℓ) (Nat.add ec56481_1645_1_505 ec56481_1645_1_453) (Bool.or Bool.false Bool.false) :=
  fun (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) (ℓ : Nat) ↦ ec56481_1645_1_671 g ℓ ec56481_1645_1_505 ec56481_1645_1_453 Bool.false Bool.false (ec56481_1645_1_915 g ℓ)

theorem ec56481_1645_1_932 :
    ∀ (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) (ℓ : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 429496704169808872853401500) ec56481_1645_1_235 (ec56481_1645_1_663 g ℓ)) (ec56481_1645_1_175 g) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.pos ec56481_1645_1_235 ec56481_1645_1_12) :=
  fun (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) (ℓ : Nat) ↦ ec56481_1645_1_667 g ℓ ec56481_1645_1_12 (ec56481_1645_1_175 g) ec56481_1645_1_88 (ec56481_1645_1_921 g ℓ)

theorem ec56481_1645_1_933 :
    ∀ (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) (ℓ : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 429496704169808872853401500) ec56481_1645_1_235 (ec56481_1645_1_663 g ℓ)) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg (ec56481_1645_1_175 g)) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.neg ec56481_1645_1_235 ec56481_1645_1_12) :=
  fun (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) (ℓ : Nat) ↦ ec56481_1645_1_666 g ℓ ec56481_1645_1_12 (ec56481_1645_1_175 g) ec56481_1645_1_88 (ec56481_1645_1_921 g ℓ)

theorem ec56481_1645_1_934 :
    ∀ (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) (ℓ : Nat), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 429496704169808872853401500) ec56481_1645_1_235 (ec56481_1645_1_663 g ℓ) ec56481_1645_1_12 ec56481_1645_1_88 :=
  fun (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) (ℓ : Nat) ↦ ec56481_1645_1_668 g ℓ ec56481_1645_1_12 (ec56481_1645_1_175 g) ec56481_1645_1_88 (ec56481_1645_1_921 g ℓ)

theorem ec56481_1645_1_937 :
    ∀ (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) (ℓ : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec56481_1645_1_669 g ℓ) ec56481_1645_1_149 ec56481_1645_1_304 → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec56481_1645_1_669 g ℓ) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.add (ec56481_1645_1_152 g) ec56481_1645_1_149) (Nat.add ec56481_1645_1_283 ec56481_1645_1_304) :=
  fun (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) (ℓ : Nat) ↦ ec56481_1645_1_678 g ℓ (ec56481_1645_1_152 g) ec56481_1645_1_149 ec56481_1645_1_283 ec56481_1645_1_304 (ec56481_1645_1_920 g ℓ)

theorem ec56481_1645_1_938 :
    ∀ (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) (ℓ : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec56481_1645_1_669 g ℓ) (ec56481_1645_1_133 g) ec56481_1645_1_444 → @Eq.{1} Real (ec56481_1645_1_152 g) (ec56481_1645_1_133 g) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec56481_1645_1_669 g ℓ) (Nat.add ec56481_1645_1_274 ec56481_1645_1_444) Bool.false :=
  fun (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) (ℓ : Nat) ↦ ec56481_1645_1_676 g ℓ (ec56481_1645_1_152 g) (ec56481_1645_1_133 g) ec56481_1645_1_274 ec56481_1645_1_444 (ec56481_1645_1_919 g ℓ)

theorem ec56481_1645_1_939 :
    ∀ (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) (ℓ : Nat), @LT.lt.{0} Real Real.instLT ec56481_1645_1_150 ec56481_1645_1_63 → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec56481_1645_1_621 g ℓ) (Nat.add ec56481_1645_1_220 ec56481_1645_1_201) Bool.true :=
  fun (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) (ℓ : Nat) ↦ ec56481_1645_1_766 g ℓ (ec56481_1645_1_771 g ℓ)

theorem ec56481_1645_1_940 :
    ∀ (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) (ℓ : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec56481_1645_1_621 g ℓ) (Nat.add ec56481_1645_1_220 ec56481_1645_1_201) Bool.true :=
  fun (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) (ℓ : Nat) ↦ ec56481_1645_1_939 g ℓ OAI.NumberTheory.Transcendence.Arith.Scl.Rules.log_two_false.2

theorem ec56481_1645_1_941 :
    ∀ (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) (ℓ : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec56481_1645_1_621 g ℓ) ec56481_1645_1_465 Bool.false → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec56481_1645_1_621 g ℓ) (Nat.add ec56481_1645_1_399 ec56481_1645_1_465) (Bool.or Bool.false Bool.false) :=
  fun (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) (ℓ : Nat) ↦ ec56481_1645_1_626 g ℓ ec56481_1645_1_399 ec56481_1645_1_465 Bool.false Bool.false (ec56481_1645_1_930 g ℓ)

theorem ec56481_1645_1_942 :
    ∀ (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) (ℓ : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec56481_1645_1_669 g ℓ) (ec56481_1645_1_247 g) ec56481_1645_1_369 → @Eq.{1} Real (ec56481_1645_1_247 g) (ec56481_1645_1_222 g) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec56481_1645_1_669 g ℓ) (Nat.add ec56481_1645_1_496 ec56481_1645_1_369) Bool.false :=
  fun (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) (ℓ : Nat) ↦ ec56481_1645_1_675 g ℓ (ec56481_1645_1_222 g) (ec56481_1645_1_247 g) ec56481_1645_1_496 ec56481_1645_1_369 (ec56481_1645_1_928 g ℓ)

theorem ec56481_1645_1_944 :
    ∀ (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) (ℓ : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec56481_1645_1_621 g ℓ) (Nat.mul (Nat.succ (nat_lit 16383)) ec56481_1645_1_382) Bool.true :=
  fun (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) (ℓ : Nat) ↦ ec56481_1645_1_625 g ℓ ec56481_1645_1_382 Bool.true (nat_lit 16383) (ec56481_1645_1_940 g ℓ)

theorem ec56481_1645_1_945 :
    ∀ (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) (ℓ : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 429496704169808872853401500) ec56481_1645_1_235 (ec56481_1645_1_663 g ℓ)) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg ec56481_1645_1_41) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.neg ec56481_1645_1_235 (nat_lit 1)) :=
  fun (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) (ℓ : Nat) ↦ ec56481_1645_1_666 g ℓ (nat_lit 1) ec56481_1645_1_41 (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.nil (nat_lit 429496704169808872853401500)) (ec56481_1645_1_934 g ℓ)

theorem ec56481_1645_1_946 :
    ∀ (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) (ℓ : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 429496704169808872853401500) ec56481_1645_1_235 (ec56481_1645_1_663 g ℓ)) ec56481_1645_1_41 (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.pos ec56481_1645_1_235 (nat_lit 1)) :=
  fun (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) (ℓ : Nat) ↦ ec56481_1645_1_667 g ℓ (nat_lit 1) ec56481_1645_1_41 (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.nil (nat_lit 429496704169808872853401500)) (ec56481_1645_1_934 g ℓ)

theorem ec56481_1645_1_947 :
    ∀ (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) (ℓ : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec56481_1645_1_669 g ℓ) (ec56481_1645_1_196 g) ec56481_1645_1_371 → @Eq.{1} Real (ec56481_1645_1_196 g) (ec56481_1645_1_175 g) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec56481_1645_1_669 g ℓ) (Nat.add ec56481_1645_1_264 ec56481_1645_1_371) Bool.false :=
  fun (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) (ℓ : Nat) ↦ ec56481_1645_1_675 g ℓ (ec56481_1645_1_175 g) (ec56481_1645_1_196 g) ec56481_1645_1_264 ec56481_1645_1_371 (ec56481_1645_1_933 g ℓ)

theorem ec56481_1645_1_951 :
    ∀ (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) (ℓ : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec56481_1645_1_669 g ℓ) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale (nat_lit 10000000000) ec56481_1645_1_41)) (Nat.mul (nat_lit 10000000000) ec56481_1645_1_245) :=
  fun (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) (ℓ : Nat) ↦ ec56481_1645_1_673 g ℓ ec56481_1645_1_41 ec56481_1645_1_245 (nat_lit 10000000000) (ec56481_1645_1_945 g ℓ)

theorem ec56481_1645_1_953 :
    ∀ (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) (ℓ : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec56481_1645_1_669 g ℓ) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale (nat_lit 1048576) ec56481_1645_1_41) (Nat.mul (nat_lit 1048576) ec56481_1645_1_253) :=
  fun (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) (ℓ : Nat) ↦ ec56481_1645_1_681 g ℓ (nat_lit 1048576) (ec56481_1645_1_946 g ℓ)

theorem ec56481_1645_1_957 :
    ∀ (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) (ℓ : Nat), @LT.lt.{0} Real Real.instLT (ec56481_1645_1_43 g) (ec56481_1645_1_85 g) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec56481_1645_1_621 g ℓ) (Nat.add ec56481_1645_1_352 ec56481_1645_1_393) Bool.true :=
  fun (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) (ℓ : Nat) ↦ ec56481_1645_1_624 g ℓ (ec56481_1645_1_43 g) (ec56481_1645_1_85 g) ec56481_1645_1_352 ec56481_1645_1_393 (ec56481_1645_1_628 g ℓ (ec56481_1645_1_22 g) ec56481_1645_1_343 (nat_lit 65536) (ec56481_1645_1_618 g ℓ ec56481_1645_1_167 (ec56481_1645_1_22 g) (ec56481_1645_1_604 g ℓ) (ec56481_1645_1_689 g ℓ))) (ec56481_1645_1_908 g ℓ)

theorem ec56481_1645_1_961 :
    ∀ (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) (ℓ : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec56481_1645_1_669 g ℓ) ec56481_1645_1_214 ec56481_1645_1_315 → @Eq.{1} Real ec56481_1645_1_214 ec56481_1645_1_65 → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec56481_1645_1_669 g ℓ) (Nat.add ec56481_1645_1_256 ec56481_1645_1_315) Bool.false :=
  fun (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) (ℓ : Nat) ↦ ec56481_1645_1_675 g ℓ ec56481_1645_1_65 ec56481_1645_1_214 ec56481_1645_1_256 ec56481_1645_1_315 (ec56481_1645_1_951 g ℓ)

theorem ec56481_1645_1_972 :
    ∀ (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) (ℓ : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec56481_1645_1_621 g ℓ) (Nat.add ec56481_1645_1_424 ec56481_1645_1_454) (Bool.or Bool.false Bool.false) :=
  fun (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) (ℓ : Nat) ↦ ec56481_1645_1_827 g ℓ (ec56481_1645_1_768 g ℓ)

theorem ec56481_1645_1_975 :
    ∀ (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) (ℓ : Nat), @Eq.{1} Real (ec56481_1645_1_294 g) (ec56481_1645_1_270 g) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec56481_1645_1_669 g ℓ) (Nat.add ec56481_1645_1_358 ec56481_1645_1_354) Bool.false :=
  fun (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) (ℓ : Nat) ↦ ec56481_1645_1_800 g ℓ (ec56481_1645_1_803 g ℓ)

theorem ec56481_1645_1_976 :
    ∀ (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) (ℓ : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec56481_1645_1_669 g ℓ) (Nat.add ec56481_1645_1_358 ec56481_1645_1_354) Bool.false :=
  fun (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) (ℓ : Nat) ↦ ec56481_1645_1_975 g ℓ (ec56481_1645_1_286 g)

theorem ec56481_1645_1_977 :
    ∀ (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) (ℓ : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec56481_1645_1_621 g ℓ) ec56481_1645_1_570 Bool.false → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec56481_1645_1_621 g ℓ) (Nat.add ec56481_1645_1_554 ec56481_1645_1_570) (Bool.or Bool.false Bool.false) :=
  fun (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) (ℓ : Nat) ↦ ec56481_1645_1_626 g ℓ ec56481_1645_1_554 ec56481_1645_1_570 Bool.false Bool.false (ec56481_1645_1_972 g ℓ)

theorem ec56481_1645_1_980 :
    ∀ (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) (ℓ : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec56481_1645_1_669 g ℓ) (Nat.mul (Nat.succ (nat_lit 1638399)) ec56481_1645_1_489) Bool.false :=
  fun (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) (ℓ : Nat) ↦ ec56481_1645_1_677 g ℓ ec56481_1645_1_489 Bool.false (nat_lit 1638399) (ec56481_1645_1_976 g ℓ)

theorem ec56481_1645_1_986 :
    ∀ (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) (ℓ : Nat), @LE.le.{0} Real Real.instLE (ec56481_1645_1_294 g) (ec56481_1645_1_98 g) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec56481_1645_1_669 g ℓ) (Nat.add ec56481_1645_1_357 ec56481_1645_1_348) Bool.false :=
  fun (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) (ℓ : Nat) ↦ ec56481_1645_1_813 g ℓ (ec56481_1645_1_816 g ℓ)

theorem ec56481_1645_1_987 :
    ∀ (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) (ℓ : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec56481_1645_1_669 g ℓ) ec56481_1645_1_582 Bool.false → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec56481_1645_1_669 g ℓ) (Nat.add ec56481_1645_1_490 ec56481_1645_1_582) (Bool.or Bool.false Bool.false) :=
  fun (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) (ℓ : Nat) ↦ ec56481_1645_1_671 g ℓ ec56481_1645_1_490 ec56481_1645_1_582 Bool.false Bool.false (ec56481_1645_1_980 g ℓ)

theorem ec56481_1645_1_992 :
    ∀ (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) (ℓ : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec56481_1645_1_621 g ℓ) (Nat.add ec56481_1645_1_399 ec56481_1645_1_465) (Bool.or Bool.false Bool.false) :=
  fun (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) (ℓ : Nat) ↦ ec56481_1645_1_941 g ℓ (ec56481_1645_1_714 g ℓ)

theorem ec56481_1645_1_999 :
    ∀ (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) (ℓ : Nat), @LE.le.{0} Real Real.instLE (ec56481_1645_1_23 g) (ec56481_1645_1_20 g) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec56481_1645_1_669 g ℓ) (Nat.add ec56481_1645_1_309 ec56481_1645_1_366) Bool.false :=
  fun (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) (ℓ : Nat) ↦ ec56481_1645_1_907 g ℓ (ec56481_1645_1_779 g ℓ)

theorem ec56481_1645_1_1001 :
    ∀ (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) (ℓ : Nat), @Eq.{1} Real (ec56481_1645_1_196 g) (ec56481_1645_1_175 g) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec56481_1645_1_669 g ℓ) (Nat.add ec56481_1645_1_264 ec56481_1645_1_371) Bool.false :=
  fun (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) (ℓ : Nat) ↦ ec56481_1645_1_947 g ℓ (ec56481_1645_1_730 g ℓ)

theorem ec56481_1645_1_1002 :
    ∀ (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) (ℓ : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec56481_1645_1_669 g ℓ) (Nat.add ec56481_1645_1_264 ec56481_1645_1_371) Bool.false :=
  fun (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) (ℓ : Nat) ↦ ec56481_1645_1_1001 g ℓ (ec56481_1645_1_186 g)

theorem ec56481_1645_1_1005 :
    ∀ (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) (ℓ : Nat), @Eq.{1} Real (ec56481_1645_1_247 g) (ec56481_1645_1_222 g) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec56481_1645_1_669 g ℓ) (Nat.add ec56481_1645_1_496 ec56481_1645_1_369) Bool.false :=
  fun (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) (ℓ : Nat) ↦ ec56481_1645_1_942 g ℓ (ec56481_1645_1_756 g ℓ)

theorem ec56481_1645_1_1006 :
    ∀ (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) (ℓ : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec56481_1645_1_669 g ℓ) (Nat.mul (Nat.succ (nat_lit 1638399)) ec56481_1645_1_466) Bool.false :=
  fun (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) (ℓ : Nat) ↦ ec56481_1645_1_677 g ℓ ec56481_1645_1_466 Bool.false (nat_lit 1638399) (ec56481_1645_1_1002 g ℓ)

theorem ec56481_1645_1_1008 :
    ∀ (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) (ℓ : Nat), @Eq.{1} Real (ec56481_1645_1_115 g) (ec56481_1645_1_103 g) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec56481_1645_1_669 g ℓ) (Nat.add ec56481_1645_1_318 ec56481_1645_1_353) Bool.false :=
  fun (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) (ℓ : Nat) ↦ ec56481_1645_1_877 g ℓ (ec56481_1645_1_818 g ℓ)

theorem ec56481_1645_1_1009 :
    ∀ (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) (ℓ : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec56481_1645_1_669 g ℓ) (Nat.add ec56481_1645_1_318 ec56481_1645_1_353) Bool.false :=
  fun (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) (ℓ : Nat) ↦ ec56481_1645_1_1008 g ℓ (ec56481_1645_1_101 g)

theorem ec56481_1645_1_1010 :
    ∀ (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) (ℓ : Nat), @LE.le.{0} Real Real.instLE (OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement.R g) (OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement.size g) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec56481_1645_1_669 g ℓ) (Nat.add ec56481_1645_1_330 ec56481_1645_1_336) Bool.false :=
  fun (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) (ℓ : Nat) ↦ ec56481_1645_1_858 g ℓ (ec56481_1645_1_831 g ℓ)

theorem ec56481_1645_1_1015 :
    ∀ (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) (ℓ : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec56481_1645_1_669 g ℓ) (Nat.mul (Nat.succ (nat_lit 1638399)) ec56481_1645_1_468) Bool.false :=
  fun (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) (ℓ : Nat) ↦ ec56481_1645_1_677 g ℓ ec56481_1645_1_468 Bool.false (nat_lit 1638399) (ec56481_1645_1_1009 g ℓ)

theorem ec56481_1645_1_1022 :
    ∀ (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) (ℓ : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec56481_1645_1_669 g ℓ) ec56481_1645_1_575 Bool.false → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec56481_1645_1_669 g ℓ) (Nat.add ec56481_1645_1_476 ec56481_1645_1_575) (Bool.or Bool.false Bool.false) :=
  fun (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) (ℓ : Nat) ↦ ec56481_1645_1_671 g ℓ ec56481_1645_1_476 ec56481_1645_1_575 Bool.false Bool.false (ec56481_1645_1_1015 g ℓ)

theorem ec56481_1645_1_1026 :
    ∀ (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) (ℓ : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec56481_1645_1_621 g ℓ) (Nat.add ec56481_1645_1_219 ec56481_1645_1_397) (Bool.or Bool.true Bool.true) :=
  fun (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) (ℓ : Nat) ↦ ec56481_1645_1_793 g ℓ (ec56481_1645_1_944 g ℓ)

theorem ec56481_1645_1_1034 :
    ∀ (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) (ℓ : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec56481_1645_1_669 g ℓ) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.add (ec56481_1645_1_270 g) ec56481_1645_1_62) (Nat.add ec56481_1645_1_360 ec56481_1645_1_265) :=
  fun (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) (ℓ : Nat) ↦ ec56481_1645_1_799 g ℓ (ec56481_1645_1_953 g ℓ)

theorem ec56481_1645_1_1039 :
    ∀ (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) (ℓ : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec56481_1645_1_669 g ℓ) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.add (ec56481_1645_1_23 g) (ec56481_1645_1_115 g)) (Nat.add ec56481_1645_1_308 ec56481_1645_1_322) :=
  fun (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) (ℓ : Nat) ↦ ec56481_1645_1_906 g ℓ (ec56481_1645_1_861 g ℓ)

theorem ec56481_1645_1_1046 :
    ∀ (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) (ℓ : Nat), @Eq.{1} Real (ec56481_1645_1_175 g) (ec56481_1645_1_40 g) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec56481_1645_1_669 g ℓ) (Nat.add ec56481_1645_1_351 ec56481_1645_1_259) Bool.false :=
  fun (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) (ℓ : Nat) ↦ ec56481_1645_1_867 g ℓ (ec56481_1645_1_932 g ℓ)

theorem ec56481_1645_1_1047 :
    ∀ (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) (ℓ : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec56481_1645_1_669 g ℓ) (Nat.add ec56481_1645_1_351 ec56481_1645_1_259) Bool.false :=
  fun (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) (ℓ : Nat) ↦ ec56481_1645_1_1046 g ℓ (ec56481_1645_1_420 g)

theorem ec56481_1645_1_1052 :
    ∀ (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) (ℓ : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec56481_1645_1_669 g ℓ) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.add (OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement.R g) ec56481_1645_1_62) (Nat.add ec56481_1645_1_329 ec56481_1645_1_265) :=
  fun (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) (ℓ : Nat) ↦ ec56481_1645_1_857 g ℓ (ec56481_1645_1_953 g ℓ)

theorem ec56481_1645_1_1053 :
    ∀ (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) (ℓ : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec56481_1645_1_669 g ℓ) (Nat.mul (Nat.succ (nat_lit 1638399)) ec56481_1645_1_443) Bool.false :=
  fun (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) (ℓ : Nat) ↦ ec56481_1645_1_677 g ℓ ec56481_1645_1_443 Bool.false (nat_lit 1638399) (ec56481_1645_1_1047 g ℓ)

theorem ec56481_1645_1_1056 :
    ∀ (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) (ℓ : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec56481_1645_1_669 g ℓ) (Nat.add ec56481_1645_1_522 ec56481_1645_1_478) (Bool.or Bool.false Bool.false) :=
  fun (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) (ℓ : Nat) ↦ ec56481_1645_1_728 g ℓ (ec56481_1645_1_1006 g ℓ)

theorem ec56481_1645_1_1057 :
    ∀ (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) (ℓ : Nat), @LT.lt.{0} Real Real.instLT (ec56481_1645_1_300 g) (ec56481_1645_1_321 g) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec56481_1645_1_669 g ℓ) (Nat.add ec56481_1645_1_403 ec56481_1645_1_457) Bool.true :=
  fun (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) (ℓ : Nat) ↦ ec56481_1645_1_672 g ℓ (ec56481_1645_1_300 g) (ec56481_1645_1_321 g) ec56481_1645_1_403 ec56481_1645_1_457 (ec56481_1645_1_673 g ℓ (ec56481_1645_1_288 g) ec56481_1645_1_402 (nat_lit 65536) (ec56481_1645_1_666 g ℓ ec56481_1645_1_218 (ec56481_1645_1_288 g) (ec56481_1645_1_643 g ℓ) (ec56481_1645_1_692 g ℓ))) (ec56481_1645_1_1034 g ℓ)

theorem ec56481_1645_1_1058 :
    ∀ (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) (ℓ : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec56481_1645_1_669 g ℓ) (Nat.add ec56481_1645_1_403 ec56481_1645_1_457) Bool.true :=
  fun (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) (ℓ : Nat) ↦ ec56481_1645_1_1057 g ℓ (ec56481_1645_1_503 g)

theorem ec56481_1645_1_1059 :
    ∀ (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) (ℓ : Nat), @Eq.{1} Real ec56481_1645_1_214 ec56481_1645_1_65 → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec56481_1645_1_669 g ℓ) (Nat.add ec56481_1645_1_256 ec56481_1645_1_315) Bool.false :=
  fun (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) (ℓ : Nat) ↦ ec56481_1645_1_961 g ℓ (ec56481_1645_1_879 g ℓ)

theorem ec56481_1645_1_1060 :
    ∀ (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) (ℓ : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec56481_1645_1_669 g ℓ) (Nat.add ec56481_1645_1_256 ec56481_1645_1_315) Bool.false :=
  fun (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) (ℓ : Nat) ↦ ec56481_1645_1_1059 g ℓ ec56481_1645_1_384

theorem ec56481_1645_1_1062 :
    ∀ (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) (ℓ : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec56481_1645_1_669 g ℓ) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.add (ec56481_1645_1_152 g) ec56481_1645_1_149) (Nat.add ec56481_1645_1_283 ec56481_1645_1_304) :=
  fun (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) (ℓ : Nat) ↦ ec56481_1645_1_937 g ℓ (ec56481_1645_1_918 g ℓ)

theorem ec56481_1645_1_1063 :
    ∀ (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) (ℓ : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec56481_1645_1_669 g ℓ) (Nat.mul (Nat.succ (nat_lit 1638399)) ec56481_1645_1_547) Bool.true :=
  fun (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) (ℓ : Nat) ↦ ec56481_1645_1_677 g ℓ ec56481_1645_1_547 Bool.true (nat_lit 1638399) (ec56481_1645_1_1058 g ℓ)

theorem ec56481_1645_1_1064 :
    ∀ (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) (ℓ : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec56481_1645_1_669 g ℓ) (Nat.mul (Nat.succ (nat_lit 10737417601023974)) ec56481_1645_1_429) Bool.false :=
  fun (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) (ℓ : Nat) ↦ ec56481_1645_1_677 g ℓ ec56481_1645_1_429 Bool.false (nat_lit 10737417601023974) (ec56481_1645_1_1060 g ℓ)

theorem ec56481_1645_1_1067 :
    ∀ (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) (ℓ : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec56481_1645_1_669 g ℓ) ec56481_1645_1_506 Bool.true → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec56481_1645_1_669 g ℓ) (Nat.add ec56481_1645_1_549 ec56481_1645_1_506) (Bool.or Bool.true Bool.true) :=
  fun (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) (ℓ : Nat) ↦ ec56481_1645_1_671 g ℓ ec56481_1645_1_549 ec56481_1645_1_506 Bool.true Bool.true (ec56481_1645_1_1063 g ℓ)

theorem ec56481_1645_1_1070 :
    ∀ (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) (ℓ : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 429496704169808872853401500) ec56481_1645_1_235 (ec56481_1645_1_663 g ℓ)) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg (ec56481_1645_1_199 g ℓ)) (ec56481_1645_1_237 ec56481_1645_1_207) → ∀ (n : Nat), @Eq.{1} Bool (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.check (nat_lit 429496704169808872853401500) ec56481_1645_1_235 (Nat.add (Nat.add ec56481_1645_1_683 ec56481_1645_1_685) (Nat.mul (Nat.succ n) (Nat.add (ec56481_1645_1_237 ec56481_1645_1_207) (Nat.add ec56481_1645_1_283 ec56481_1645_1_304))))) Bool.true → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 429496704169808872853401500) ec56481_1645_1_235 (ec56481_1645_1_663 g ℓ)) (Nat.add ec56481_1645_1_683 ec56481_1645_1_685) Bool.true → @LT.lt.{0} Real Real.instLT (ec56481_1645_1_290 g) (ec56481_1645_1_199 g ℓ) :=
  fun (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) (ℓ : Nat) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.concludeLT (nat_lit 429496704169808872853401500) ec56481_1645_1_235 (ec56481_1645_1_663 g ℓ) (Nat.add ec56481_1645_1_683 ec56481_1645_1_685) (ec56481_1645_1_290 g) (ec56481_1645_1_199 g ℓ) (Nat.add ec56481_1645_1_283 ec56481_1645_1_304) (ec56481_1645_1_237 ec56481_1645_1_207) (ec56481_1645_1_1062 g ℓ)

theorem ec56481_1645_1_1073 :
    ∀ (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) (ℓ : Nat), @LT.lt.{0} Real Real.instLT (ec56481_1645_1_43 g) (ec56481_1645_1_85 g) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec56481_1645_1_669 g ℓ) (Nat.add ec56481_1645_1_390 ec56481_1645_1_437) Bool.true :=
  fun (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) (ℓ : Nat) ↦ ec56481_1645_1_719 g ℓ (ec56481_1645_1_1052 g ℓ)

theorem ec56481_1645_1_1075 :
    ∀ (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) (ℓ n : Nat), @Eq.{1} Bool (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.check (nat_lit 429496704169808872853401500) ec56481_1645_1_235 (Nat.add (Nat.add ec56481_1645_1_683 ec56481_1645_1_685) (Nat.mul (Nat.succ n) (Nat.add (ec56481_1645_1_237 ec56481_1645_1_207) (Nat.add ec56481_1645_1_283 ec56481_1645_1_304))))) Bool.true → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 429496704169808872853401500) ec56481_1645_1_235 (ec56481_1645_1_663 g ℓ)) (Nat.add ec56481_1645_1_683 ec56481_1645_1_685) Bool.true → @LT.lt.{0} Real Real.instLT (ec56481_1645_1_290 g) (ec56481_1645_1_199 g ℓ) :=
  fun (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) (ℓ : Nat) ↦ ec56481_1645_1_1070 g ℓ (ec56481_1645_1_666 g ℓ ec56481_1645_1_207 (ec56481_1645_1_199 g ℓ) (ec56481_1645_1_640 g ℓ) (ec56481_1645_1_695 g ℓ))

theorem ec56481_1645_1_1076 :
    ∀ (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) (ℓ : Nat), @Eq.{1} Bool (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.check (nat_lit 429496704169808872853401500) ec56481_1645_1_235 (Nat.add (Nat.add ec56481_1645_1_683 ec56481_1645_1_685) (Nat.mul (Nat.succ (nat_lit 1638399)) (Nat.add (ec56481_1645_1_237 ec56481_1645_1_207) (Nat.add ec56481_1645_1_283 ec56481_1645_1_304))))) Bool.true → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 429496704169808872853401500) ec56481_1645_1_235 (ec56481_1645_1_663 g ℓ)) (Nat.add ec56481_1645_1_683 ec56481_1645_1_685) Bool.true → @LT.lt.{0} Real Real.instLT (ec56481_1645_1_290 g) (ec56481_1645_1_199 g ℓ) :=
  fun (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) (ℓ : Nat) ↦ ec56481_1645_1_1075 g ℓ (nat_lit 1638399)

theorem ec56481_1645_1_1077 :
    ∀ (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) (ℓ : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 429496704169808872853401500) ec56481_1645_1_235 (ec56481_1645_1_663 g ℓ)) (Nat.add ec56481_1645_1_683 ec56481_1645_1_685) Bool.true → @LT.lt.{0} Real Real.instLT (ec56481_1645_1_290 g) (ec56481_1645_1_199 g ℓ) :=
  fun (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) (ℓ : Nat) ↦ ec56481_1645_1_1076 g ℓ (@Eq.refl.{1} Bool Bool.true)

theorem ec56481_1645_1_1088 :
    ∀ (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) (ℓ : Nat), @Eq.{1} Real (ec56481_1645_1_152 g) (ec56481_1645_1_133 g) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec56481_1645_1_669 g ℓ) (Nat.add ec56481_1645_1_274 ec56481_1645_1_444) Bool.false :=
  fun (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) (ℓ : Nat) ↦ ec56481_1645_1_938 g ℓ (ec56481_1645_1_1039 g ℓ)

theorem ec56481_1645_1_1093 :
    ∀ (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) (ℓ : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec56481_1645_1_669 g ℓ) (Nat.add ec56481_1645_1_505 ec56481_1645_1_453) (Bool.or Bool.false Bool.false) :=
  fun (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) (ℓ : Nat) ↦ ec56481_1645_1_931 g ℓ (ec56481_1645_1_1053 g ℓ)

theorem ec56481_1645_1_1096 :
    ∀ (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) (ℓ : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec56481_1645_1_669 g ℓ) ec56481_1645_1_592 Bool.false → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec56481_1645_1_669 g ℓ) (Nat.add ec56481_1645_1_576 ec56481_1645_1_592) (Bool.or Bool.false Bool.false) :=
  fun (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) (ℓ : Nat) ↦ ec56481_1645_1_671 g ℓ ec56481_1645_1_576 ec56481_1645_1_592 Bool.false Bool.false (ec56481_1645_1_1093 g ℓ)

theorem ec56481_1645_1_1106 :
    ∀ (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) (ℓ : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec56481_1645_1_669 g ℓ) (Nat.add ec56481_1645_1_490 ec56481_1645_1_582) (Bool.or Bool.false Bool.false) :=
  fun (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) (ℓ : Nat) ↦ ec56481_1645_1_987 g ℓ (ec56481_1645_1_1056 g ℓ)

theorem ec56481_2270_1_89 :
    ∀ (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement), And (@LT.lt.{0} Real Real.instLT (@OfNat.ofNat.{0} Real (nat_lit 0) (@Zero.toOfNat0.{0} Real Real.instZero)) (Real.exp (ec56481_2270_1_88 g))) (@Eq.{1} Real (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.false (Real.exp (ec56481_2270_1_88 g))) (ec56481_2270_1_88 g)) :=
  fun (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Rules.exp_false (ec56481_2270_1_88 g)

@[reducible] noncomputable def ec56481_2270_1_91 :
    Nat → Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.pos ec56481_2270_1_86

@[reducible] noncomputable def ec56481_2270_1_92 :
    Nat → Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.neg ec56481_2270_1_86

@[reducible] noncomputable def ec56481_2270_1_99 :
    Nat :=
  ec56481_2270_1_91 (nat_lit 1)

@[reducible] noncomputable def ec56481_2270_1_101 :
    Nat :=
  ec56481_2270_1_92 (nat_lit 1)

@[reducible] noncomputable def ec56481_2270_1_108 :
    Nat :=
  Nat.mul (nat_lit 10000000000) ec56481_2270_1_101

@[reducible] noncomputable def ec56481_2270_1_110 :
    Nat :=
  Nat.add (nat_lit 0) ec56481_2270_1_99

@[reducible] noncomputable def ec56481_2270_1_111 :
    Nat :=
  ec56481_2270_1_91 ec56481_2270_1_9

@[reducible] noncomputable def ec56481_2270_1_112 :
    Nat :=
  Nat.mul (nat_lit 70) ec56481_2270_1_99

@[reducible] noncomputable def ec56481_2270_1_113 :
    Nat :=
  ec56481_2270_1_92 ec56481_2270_1_9

theorem ec56481_2270_1_117 :
    ∀ (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement), And (@LT.lt.{0} Real Real.instLT (@OfNat.ofNat.{0} Real (nat_lit 0) (@Zero.toOfNat0.{0} Real Real.instZero)) (ec56481_2270_1_93 g) → @LT.lt.{0} Real Real.instLT (@OfNat.ofNat.{0} Real (nat_lit 0) (@Zero.toOfNat0.{0} Real Real.instZero)) (OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement.height g) → @LT.lt.{0} Real Real.instLT (@OfNat.ofNat.{0} Real (nat_lit 0) (@Zero.toOfNat0.{0} Real Real.instZero)) (@HMul.hMul.{0, 0, 0} Real Real Real (@instHMul.{0} Real Real.instMul) (ec56481_2270_1_93 g) (OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement.height g))) (And (@LT.lt.{0} Real Real.instLT (@OfNat.ofNat.{0} Real (nat_lit 0) (@Zero.toOfNat0.{0} Real Real.instZero)) (ec56481_2270_1_93 g) → @LT.lt.{0} Real Real.instLT (OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement.height g) (@OfNat.ofNat.{0} Real (nat_lit 0) (@Zero.toOfNat0.{0} Real Real.instZero)) → @LT.lt.{0} Real Real.instLT (@HMul.hMul.{0, 0, 0} Real Real Real (@instHMul.{0} Real Real.instMul) (ec56481_2270_1_93 g) (OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement.height g)) (@OfNat.ofNat.{0} Real (nat_lit 0) (@Zero.toOfNat0.{0} Real Real.instZero))) (And (@LT.lt.{0} Real Real.instLT (ec56481_2270_1_93 g) (@OfNat.ofNat.{0} Real (nat_lit 0) (@Zero.toOfNat0.{0} Real Real.instZero)) → @LT.lt.{0} Real Real.instLT (@OfNat.ofNat.{0} Real (nat_lit 0) (@Zero.toOfNat0.{0} Real Real.instZero)) (OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement.height g) → @LT.lt.{0} Real Real.instLT (@HMul.hMul.{0, 0, 0} Real Real Real (@instHMul.{0} Real Real.instMul) (ec56481_2270_1_93 g) (OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement.height g)) (@OfNat.ofNat.{0} Real (nat_lit 0) (@Zero.toOfNat0.{0} Real Real.instZero))) (And (@LT.lt.{0} Real Real.instLT (ec56481_2270_1_93 g) (@OfNat.ofNat.{0} Real (nat_lit 0) (@Zero.toOfNat0.{0} Real Real.instZero)) → @LT.lt.{0} Real Real.instLT (OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement.height g) (@OfNat.ofNat.{0} Real (nat_lit 0) (@Zero.toOfNat0.{0} Real Real.instZero)) → @LT.lt.{0} Real Real.instLT (@OfNat.ofNat.{0} Real (nat_lit 0) (@Zero.toOfNat0.{0} Real Real.instZero)) (@HMul.hMul.{0, 0, 0} Real Real Real (@instHMul.{0} Real Real.instMul) (ec56481_2270_1_93 g) (OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement.height g))) (And (@LE.le.{0} Real Real.instLE (@OfNat.ofNat.{0} Real (nat_lit 0) (@Zero.toOfNat0.{0} Real Real.instZero)) (ec56481_2270_1_93 g) → @LE.le.{0} Real Real.instLE (@OfNat.ofNat.{0} Real (nat_lit 0) (@Zero.toOfNat0.{0} Real Real.instZero)) (OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement.height g) → @LE.le.{0} Real Real.instLE (@OfNat.ofNat.{0} Real (nat_lit 0) (@Zero.toOfNat0.{0} Real Real.instZero)) (@HMul.hMul.{0, 0, 0} Real Real Real (@instHMul.{0} Real Real.instMul) (ec56481_2270_1_93 g) (OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement.height g))) (And (@LE.le.{0} Real Real.instLE (@OfNat.ofNat.{0} Real (nat_lit 0) (@Zero.toOfNat0.{0} Real Real.instZero)) (ec56481_2270_1_93 g) → @LE.le.{0} Real Real.instLE (OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement.height g) (@OfNat.ofNat.{0} Real (nat_lit 0) (@Zero.toOfNat0.{0} Real Real.instZero)) → @LE.le.{0} Real Real.instLE (@HMul.hMul.{0, 0, 0} Real Real Real (@instHMul.{0} Real Real.instMul) (ec56481_2270_1_93 g) (OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement.height g)) (@OfNat.ofNat.{0} Real (nat_lit 0) (@Zero.toOfNat0.{0} Real Real.instZero))) (And (@LE.le.{0} Real Real.instLE (ec56481_2270_1_93 g) (@OfNat.ofNat.{0} Real (nat_lit 0) (@Zero.toOfNat0.{0} Real Real.instZero)) → @LE.le.{0} Real Real.instLE (@OfNat.ofNat.{0} Real (nat_lit 0) (@Zero.toOfNat0.{0} Real Real.instZero)) (OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement.height g) → @LE.le.{0} Real Real.instLE (@HMul.hMul.{0, 0, 0} Real Real Real (@instHMul.{0} Real Real.instMul) (ec56481_2270_1_93 g) (OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement.height g)) (@OfNat.ofNat.{0} Real (nat_lit 0) (@Zero.toOfNat0.{0} Real Real.instZero))) (And (@LE.le.{0} Real Real.instLE (ec56481_2270_1_93 g) (@OfNat.ofNat.{0} Real (nat_lit 0) (@Zero.toOfNat0.{0} Real Real.instZero)) → @LE.le.{0} Real Real.instLE (OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement.height g) (@OfNat.ofNat.{0} Real (nat_lit 0) (@Zero.toOfNat0.{0} Real Real.instZero)) → @LE.le.{0} Real Real.instLE (@OfNat.ofNat.{0} Real (nat_lit 0) (@Zero.toOfNat0.{0} Real Real.instZero)) (@HMul.hMul.{0, 0, 0} Real Real Real (@instHMul.{0} Real Real.instMul) (ec56481_2270_1_93 g) (OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement.height g))) (And (@LE.le.{0} Real Real.instLE (@OfNat.ofNat.{0} Real (nat_lit 0) (@Zero.toOfNat0.{0} Real Real.instZero)) (ec56481_2270_1_93 g) → @LE.le.{0} Real Real.instLE (ec56481_2270_1_93 g) (@OfNat.ofNat.{0} Real (nat_lit 0) (@Zero.toOfNat0.{0} Real Real.instZero)) → @Eq.{1} Real (@HMul.hMul.{0, 0, 0} Real Real Real (@instHMul.{0} Real Real.instMul) (ec56481_2270_1_93 g) (OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement.height g)) (@OfNat.ofNat.{0} Real (nat_lit 0) (@Zero.toOfNat0.{0} Real Real.instZero))) (And (@LE.le.{0} Real Real.instLE (@OfNat.ofNat.{0} Real (nat_lit 0) (@Zero.toOfNat0.{0} Real Real.instZero)) (OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement.height g) → @LE.le.{0} Real Real.instLE (OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement.height g) (@OfNat.ofNat.{0} Real (nat_lit 0) (@Zero.toOfNat0.{0} Real Real.instZero)) → @Eq.{1} Real (@HMul.hMul.{0, 0, 0} Real Real Real (@instHMul.{0} Real Real.instMul) (ec56481_2270_1_93 g) (OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement.height g)) (@OfNat.ofNat.{0} Real (nat_lit 0) (@Zero.toOfNat0.{0} Real Real.instZero))) (And (@LT.lt.{0} Real Real.instLT (@OfNat.ofNat.{0} Real (nat_lit 0) (@Zero.toOfNat0.{0} Real Real.instZero)) (@HMul.hMul.{0, 0, 0} Real Real Real (@instHMul.{0} Real Real.instMul) (ec56481_2270_1_93 g) (OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement.height g)) → @Eq.{1} Real (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.false (@HMul.hMul.{0, 0, 0} Real Real Real (@instHMul.{0} Real Real.instMul) (ec56481_2270_1_93 g) (OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement.height g))) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.add (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.false (ec56481_2270_1_93 g)) (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.false (OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement.height g)))) (@LT.lt.{0} Real Real.instLT (@HMul.hMul.{0, 0, 0} Real Real Real (@instHMul.{0} Real Real.instMul) (ec56481_2270_1_93 g) (OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement.height g)) (@OfNat.ofNat.{0} Real (nat_lit 0) (@Zero.toOfNat0.{0} Real Real.instZero)) → @Eq.{1} Real (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.false (@HMul.hMul.{0, 0, 0} Real Real Real (@instHMul.{0} Real Real.instMul) (ec56481_2270_1_93 g) (OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement.height g))) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.add (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.false (ec56481_2270_1_93 g)) (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.false (OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement.height g)))))))))))))) :=
  fun (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Rules.mul_rules Bool.false (ec56481_2270_1_93 g) (OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement.height g)

@[reducible] noncomputable def ec56481_2270_1_119 :
    Nat :=
  ec56481_2270_1_92 ec56481_2270_1_30

@[reducible] noncomputable def ec56481_2270_1_120 :
    Nat :=
  Nat.mul (nat_lit 406) ec56481_2270_1_111

@[reducible] noncomputable def ec56481_2270_1_121 :
    Nat :=
  Nat.mul (nat_lit 100) ec56481_2270_1_113

@[reducible] noncomputable def ec56481_2270_1_122 :
    Nat :=
  ec56481_2270_1_91 ec56481_2270_1_30

@[reducible] noncomputable def ec56481_2270_1_127 :
    Nat :=
  Nat.mul (Nat.succ (nat_lit 127999999976829)) ec56481_2270_1_110

@[reducible] noncomputable def ec56481_2270_1_128 :
    Nat :=
  ec56481_2270_1_92 ec56481_2270_1_38

@[reducible] noncomputable def ec56481_2270_1_130 :
    Nat :=
  ec56481_2270_1_91 ec56481_2270_1_38

@[reducible] noncomputable def ec56481_2270_1_138 :
    Nat :=
  ec56481_2270_1_92 ec56481_2270_1_44

@[reducible] noncomputable def ec56481_2270_1_140 :
    Nat :=
  Nat.mul (nat_lit 399) ec56481_2270_1_130

@[reducible] noncomputable def ec56481_2270_1_141 :
    Nat :=
  ec56481_2270_1_91 ec56481_2270_1_44

@[reducible] noncomputable def ec56481_2270_1_142 :
    Nat :=
  Nat.mul (nat_lit 400) ec56481_2270_1_128

@[reducible] noncomputable def ec56481_2270_1_146 :
    Nat :=
  ec56481_2270_1_91 ec56481_2270_1_48

@[reducible] noncomputable def ec56481_2270_1_149 :
    Nat :=
  ec56481_2270_1_92 ec56481_2270_1_48

@[reducible] noncomputable def ec56481_2270_1_152 :
    Nat :=
  ec56481_2270_1_91 ec56481_2270_1_52

@[reducible] noncomputable def ec56481_2270_1_154 :
    Nat :=
  ec56481_2270_1_92 ec56481_2270_1_52

@[reducible] noncomputable def ec56481_2270_1_160 :
    Nat :=
  ec56481_2270_1_92 ec56481_2270_1_54

@[reducible] noncomputable def ec56481_2270_1_161 :
    Nat :=
  ec56481_2270_1_91 ec56481_2270_1_54

@[reducible] noncomputable def ec56481_2270_1_166 :
    Nat :=
  ec56481_2270_1_91 ec56481_2270_1_57

@[reducible] noncomputable def ec56481_2270_1_168 :
    Nat :=
  ec56481_2270_1_92 ec56481_2270_1_57

@[reducible] noncomputable def ec56481_2270_1_170 :
    Nat :=
  ec56481_2270_1_91 ec56481_2270_1_59

@[reducible] noncomputable def ec56481_2270_1_171 :
    Nat :=
  ec56481_2270_1_92 ec56481_2270_1_59

@[reducible] noncomputable def ec56481_2270_1_173 :
    Nat :=
  ec56481_2270_1_92 ec56481_2270_1_68

@[reducible] noncomputable def ec56481_2270_1_175 :
    Nat :=
  ec56481_2270_1_91 ec56481_2270_1_68

@[reducible] noncomputable def ec56481_2270_1_177 :
    Nat :=
  ec56481_2270_1_92 ec56481_2270_1_72

@[reducible] noncomputable def ec56481_2270_1_179 :
    Nat :=
  ec56481_2270_1_91 ec56481_2270_1_72

@[reducible] noncomputable def ec56481_2270_1_181 :
    Nat :=
  ec56481_2270_1_91 ec56481_2270_1_74

@[reducible] noncomputable def ec56481_2270_1_184 :
    Nat :=
  ec56481_2270_1_92 ec56481_2270_1_74

@[reducible] noncomputable def ec56481_2270_1_186 :
    Nat :=
  ec56481_2270_1_91 ec56481_2270_1_76

@[reducible] noncomputable def ec56481_2270_1_187 :
    Nat :=
  ec56481_2270_1_92 ec56481_2270_1_76

@[reducible] noncomputable def ec56481_2270_1_189 :
    Nat :=
  ec56481_2270_1_91 ec56481_2270_1_79

@[reducible] noncomputable def ec56481_2270_1_190 :
    Nat :=
  Nat.mul (nat_lit 1) ec56481_2270_1_186

@[reducible] noncomputable def ec56481_2270_1_191 :
    Nat :=
  ec56481_2270_1_92 ec56481_2270_1_79

@[reducible] noncomputable def ec56481_2270_1_192 :
    Nat :=
  Nat.mul (nat_lit 256) ec56481_2270_1_191

@[reducible] noncomputable def ec56481_2270_1_202 :
    Nat :=
  Nat.add ec56481_2270_1_121 ec56481_2270_1_112

@[reducible] noncomputable def ec56481_2270_1_203 :
    Nat :=
  Nat.add ec56481_2270_1_108 ec56481_2270_1_122

@[reducible] noncomputable def ec56481_2270_1_206 :
    Nat :=
  ec56481_2270_1_7 ec56481_2270_1_203

@[reducible] noncomputable def ec56481_2270_1_208 :
    Nat :=
  Nat.mul (Nat.succ (nat_lit 330)) ec56481_2270_1_202

@[reducible] noncomputable def ec56481_2270_1_209 :
    Nat :=
  Nat.add ec56481_2270_1_119 ec56481_2270_1_130

@[reducible] noncomputable def ec56481_2270_1_212 :
    Nat :=
  ec56481_2270_1_7 ec56481_2270_1_209

@[reducible] noncomputable def ec56481_2270_1_219 :
    Nat :=
  Nat.add ec56481_2270_1_140 ec56481_2270_1_161

@[reducible] noncomputable def ec56481_2270_1_220 :
    Nat :=
  Nat.add ec56481_2270_1_149 ec56481_2270_1_154

theorem ec56481_2270_1_223 :
    ∀ (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement), @Eq.{1} Real (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.Scale.coeff (@HAdd.hAdd.{0, 0, 0} Nat Nat Nat (@instHAdd.{0} Nat instAddNat) (nat_lit 0) (@OfNat.ofNat.{0} Nat (nat_lit 1) (instOfNatNat (nat_lit 1)))) (ec56481_2270_1_83 g)) (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.sgn Bool.true (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.Scale.coeff (nat_lit 400) (OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement.size g))) :=
  fun (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Rules.Scale.linear (ec56481_2270_1_83 g) (OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement.size g) Bool.true (nat_lit 400) (nat_lit 0) (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.Scale.left ec56481_2270_1_69 (OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement.size g) Bool.true (nat_lit 400) (nat_lit 1) (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.Scale.negate ec56481_2270_1_62 Bool.false (nat_lit 400) (nat_lit 1) (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.Scale.nat (nat_lit 400))))

@[reducible] noncomputable def ec56481_2270_1_224 :
    Nat :=
  Nat.add ec56481_2270_1_160 ec56481_2270_1_146

@[reducible] noncomputable def ec56481_2270_1_227 :
    Nat :=
  ec56481_2270_1_7 ec56481_2270_1_219

@[reducible] noncomputable def ec56481_2270_1_231 :
    Nat :=
  ec56481_2270_1_7 ec56481_2270_1_224

@[reducible] noncomputable def ec56481_2270_1_233 :
    Nat :=
  Nat.add ec56481_2270_1_173 ec56481_2270_1_142

@[reducible] noncomputable def ec56481_2270_1_237 :
    Nat :=
  Nat.add ec56481_2270_1_187 ec56481_2270_1_111

@[reducible] noncomputable def ec56481_2270_1_238 :
    Nat :=
  Nat.add ec56481_2270_1_138 ec56481_2270_1_179

@[reducible] noncomputable def ec56481_2270_1_239 :
    Nat :=
  Nat.add ec56481_2270_1_170 ec56481_2270_1_152

@[reducible] noncomputable def ec56481_2270_1_242 :
    Nat :=
  ec56481_2270_1_7 ec56481_2270_1_237

@[reducible] noncomputable def ec56481_2270_1_243 :
    Nat :=
  ec56481_2270_1_7 ec56481_2270_1_233

@[reducible] noncomputable def ec56481_2270_1_245 :
    Nat :=
  ec56481_2270_1_7 ec56481_2270_1_238

@[reducible] noncomputable def ec56481_2270_1_246 :
    Nat :=
  Nat.add ec56481_2270_1_192 ec56481_2270_1_120

@[reducible] noncomputable def ec56481_2270_1_247 :
    Nat :=
  Nat.mul (Nat.succ (nat_lit 49)) ec56481_2270_1_246

@[reducible] noncomputable def ec56481_2270_1_248 :
    Nat :=
  Nat.add ec56481_2270_1_171 ec56481_2270_1_175

@[reducible] noncomputable def ec56481_2270_1_250 :
    Nat :=
  Nat.add ec56481_2270_1_166 ec56481_2270_1_181

@[reducible] noncomputable def ec56481_2270_1_252 :
    Nat :=
  ec56481_2270_1_7 ec56481_2270_1_248

@[reducible] noncomputable def ec56481_2270_1_255 :
    Nat :=
  Nat.add ec56481_2270_1_127 ec56481_2270_1_208

@[reducible] noncomputable def ec56481_2270_1_256 :
    Nat :=
  Nat.add ec56481_2270_1_190 ec56481_2270_1_189

@[reducible] noncomputable def ec56481_2270_1_257 :
    Nat :=
  Nat.add ec56481_2270_1_220 ec56481_2270_1_141

@[reducible] noncomputable def ec56481_2270_1_258 :
    Nat :=
  ec56481_2270_1_7 ec56481_2270_1_257

@[reducible] noncomputable def ec56481_2270_1_262 :
    Nat :=
  Nat.add ec56481_2270_1_168 ec56481_2270_1_239

@[reducible] noncomputable def ec56481_2270_1_264 :
    Nat :=
  ec56481_2270_1_7 ec56481_2270_1_262

@[reducible] noncomputable def ec56481_2270_1_266 :
    Nat :=
  Nat.add ec56481_2270_1_212 ec56481_2270_1_206

@[reducible] noncomputable def ec56481_2270_1_268 :
    Nat :=
  Nat.add ec56481_2270_1_177 ec56481_2270_1_250

@[reducible] noncomputable def ec56481_2270_1_269 :
    Nat :=
  ec56481_2270_1_7 ec56481_2270_1_268

@[reducible] noncomputable def ec56481_2270_1_274 :
    Nat :=
  Nat.add ec56481_2270_1_184 ec56481_2270_1_256

@[reducible] noncomputable def ec56481_2270_1_276 :
    Nat :=
  ec56481_2270_1_7 ec56481_2270_1_274

@[reducible] noncomputable def ec56481_2270_1_277 :
    Nat :=
  Nat.add ec56481_2270_1_231 ec56481_2270_1_227

@[reducible] noncomputable def ec56481_2270_1_280 :
    Nat :=
  Nat.add ec56481_2270_1_252 ec56481_2270_1_243

@[reducible] noncomputable def ec56481_2270_1_284 :
    Nat :=
  Nat.add ec56481_2270_1_247 ec56481_2270_1_255

@[reducible] noncomputable def ec56481_2270_1_285 :
    Nat :=
  Nat.add ec56481_2270_1_245 ec56481_2270_1_258

@[reducible] noncomputable def ec56481_2270_1_290 :
    Nat :=
  Nat.add ec56481_2270_1_276 ec56481_2270_1_242

@[reducible] noncomputable def ec56481_2270_1_292 :
    Nat :=
  Nat.add ec56481_2270_1_264 ec56481_2270_1_269

@[reducible] noncomputable def ec56481_2270_1_296 :
    Nat :=
  Nat.add ec56481_2270_1_266 ec56481_2270_1_277

@[reducible] noncomputable def ec56481_2270_1_304 :
    Nat :=
  Nat.add ec56481_2270_1_280 ec56481_2270_1_290

@[reducible] noncomputable def ec56481_2270_1_309 :
    Nat :=
  Nat.add ec56481_2270_1_285 ec56481_2270_1_292

theorem ec56481_2270_1_318 :
    ∀ (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) (x y : Real) (k l : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec56481_2270_1_313 g) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg x) k → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec56481_2270_1_313 g) y l → @Eq.{1} Real x y → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec56481_2270_1_313 g) (Nat.add k l) Bool.false :=
  fun (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.ofEq (ec56481_2270_1_313 g)

theorem ec56481_2270_1_320 :
    ∀ (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) (x y : Real) (k l : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec56481_2270_1_313 g) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg x) k → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec56481_2270_1_313 g) y l → @Eq.{1} Real y x → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec56481_2270_1_313 g) (Nat.add k l) Bool.false :=
  fun (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.ofEqRev (ec56481_2270_1_313 g)

theorem ec56481_2270_1_321 :
    ∀ (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) (x : Real) (k n : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec56481_2270_1_313 g) x k → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec56481_2270_1_313 g) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale n x) (Nat.mul n k) :=
  fun (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.scaleP (ec56481_2270_1_313 g)

theorem ec56481_2270_1_322 :
    ∀ (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) (x : Real) (k n : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec56481_2270_1_313 g) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg x) k → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec56481_2270_1_313 g) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale n x)) (Nat.mul n k) :=
  fun (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.scaleM (ec56481_2270_1_313 g)

theorem ec56481_2270_1_323 :
    ∀ (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) (x y : Real) (k l : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec56481_2270_1_313 g) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg x) k → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec56481_2270_1_313 g) y l → @LE.le.{0} Real Real.instLE x y → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec56481_2270_1_313 g) (Nat.add k l) Bool.false :=
  fun (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.ofLE (ec56481_2270_1_313 g)

@[reducible] noncomputable def ec56481_2270_1_324 :
    Nat :=
  Nat.add ec56481_2270_1_284 ec56481_2270_1_296

theorem ec56481_2270_1_327 :
    ∀ (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) (d : Nat) (x : Real) (t : OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 512000021226800) d), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 512000021226800) ec56481_2270_1_86 (ec56481_2270_1_326 g) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 512000021226800) d) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 512000021226800) d x t) → @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 512000021226800) ec56481_2270_1_86 (ec56481_2270_1_326 g) d t :=
  fun (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.tail (nat_lit 512000021226800) ec56481_2270_1_86 (ec56481_2270_1_326 g)

theorem ec56481_2270_1_328 :
    ∀ (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 512000021226800) ec56481_2270_1_86 (ec56481_2270_1_326 g) ec56481_2270_1_86 (ec56481_2270_1_326 g) :=
  fun (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.full (nat_lit 512000021226800) ec56481_2270_1_86 (ec56481_2270_1_326 g)

theorem ec56481_2270_1_329 :
    ∀ (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) (d : Nat) (x : Real) (t : OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 512000021226800) d), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 512000021226800) ec56481_2270_1_86 (ec56481_2270_1_326 g) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 512000021226800) d) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 512000021226800) d x t) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 512000021226800) ec56481_2270_1_86 (ec56481_2270_1_326 g)) x (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.pos ec56481_2270_1_86 d) :=
  fun (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.atomP (nat_lit 512000021226800) ec56481_2270_1_86 (ec56481_2270_1_326 g)

theorem ec56481_2270_1_330 :
    ∀ (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) (d : Nat) (x : Real) (t : OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 512000021226800) d), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 512000021226800) ec56481_2270_1_86 (ec56481_2270_1_326 g) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 512000021226800) d) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 512000021226800) d x t) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 512000021226800) ec56481_2270_1_86 (ec56481_2270_1_326 g)) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg x) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.neg ec56481_2270_1_86 d) :=
  fun (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.atomM (nat_lit 512000021226800) ec56481_2270_1_86 (ec56481_2270_1_326 g)

theorem ec56481_2270_1_332 :
    ∀ (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) (x y : Real) (k l : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec56481_2270_1_331 g) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg x) k → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec56481_2270_1_331 g) y l → @Eq.{1} Real x y → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec56481_2270_1_331 g) (Nat.add k l) Bool.false :=
  fun (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.ofEq (ec56481_2270_1_331 g)

theorem ec56481_2270_1_333 :
    ∀ (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) (x y : Real) (k l : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec56481_2270_1_331 g) x k → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec56481_2270_1_331 g) y l → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec56481_2270_1_331 g) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.add x y) (Nat.add k l) :=
  fun (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.addP (ec56481_2270_1_331 g)

theorem ec56481_2270_1_334 :
    ∀ (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) (x y : Real) (k l : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec56481_2270_1_331 g) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg x) k → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec56481_2270_1_331 g) y l → @LT.lt.{0} Real Real.instLT x y → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec56481_2270_1_331 g) (Nat.add k l) Bool.true :=
  fun (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.ofLT (ec56481_2270_1_331 g)

theorem ec56481_2270_1_335 :
    ∀ (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) (x y : Real) (k l : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec56481_2270_1_331 g) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg x) k → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec56481_2270_1_331 g) y l → @Eq.{1} Real y x → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec56481_2270_1_331 g) (Nat.add k l) Bool.false :=
  fun (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.ofEqRev (ec56481_2270_1_331 g)

theorem ec56481_2270_1_336 :
    ∀ (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) (x y : Real) (k l : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec56481_2270_1_331 g) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg x) k → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec56481_2270_1_331 g) y l → @LE.le.{0} Real Real.instLE x y → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec56481_2270_1_331 g) (Nat.add k l) Bool.false :=
  fun (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.ofLE (ec56481_2270_1_331 g)

theorem ec56481_2270_1_337 :
    ∀ (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) (x : Real) (k n : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec56481_2270_1_331 g) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg x) k → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec56481_2270_1_331 g) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale n x)) (Nat.mul n k) :=
  fun (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.scaleM (ec56481_2270_1_331 g)

theorem ec56481_2270_1_338 :
    ∀ (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) (k l : Nat) (s t : Bool), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec56481_2270_1_331 g) k s → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec56481_2270_1_331 g) l t → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec56481_2270_1_331 g) (Nat.add k l) (Bool.or s t) :=
  fun (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.sum (ec56481_2270_1_331 g)

theorem ec56481_2270_1_339 :
    ∀ (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) (x : Real) (k n : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec56481_2270_1_331 g) x k → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec56481_2270_1_331 g) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale n x) (Nat.mul n k) :=
  fun (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.scaleP (ec56481_2270_1_331 g)

theorem ec56481_2270_1_340 :
    ∀ (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) (k : Nat) (s : Bool) (n : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec56481_2270_1_331 g) k s → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec56481_2270_1_331 g) (Nat.mul (Nat.succ n) k) s :=
  fun (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.mul (ec56481_2270_1_331 g)

@[reducible] noncomputable def ec56481_2270_1_342 :
    Nat :=
  Nat.add ec56481_2270_1_304 ec56481_2270_1_309

theorem ec56481_2270_1_344 :
    ∀ (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 512000021226800) ec56481_2270_1_86 (ec56481_2270_1_326 g) ec56481_2270_1_79 (ec56481_2270_1_325 g) :=
  fun (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) ↦ ec56481_2270_1_327 g ec56481_2270_1_79 ec56481_2270_1_20 (ec56481_2270_1_325 g) (ec56481_2270_1_328 g)

theorem ec56481_2270_1_346 :
    ∀ (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 512000021226800) ec56481_2270_1_86 (ec56481_2270_1_326 g) ec56481_2270_1_76 (ec56481_2270_1_310 g) :=
  fun (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) ↦ ec56481_2270_1_327 g ec56481_2270_1_76 ec56481_2270_1_23 (ec56481_2270_1_310 g) (ec56481_2270_1_344 g)

theorem ec56481_2270_1_348 :
    ∀ (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 512000021226800) ec56481_2270_1_86 (ec56481_2270_1_326 g) ec56481_2270_1_74 (ec56481_2270_1_306 g) :=
  fun (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) ↦ ec56481_2270_1_327 g ec56481_2270_1_74 ec56481_2270_1_18 (ec56481_2270_1_306 g) (ec56481_2270_1_346 g)

theorem ec56481_2270_1_350 :
    ∀ (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 512000021226800) ec56481_2270_1_86 (ec56481_2270_1_326 g) ec56481_2270_1_72 (ec56481_2270_1_300 g) :=
  fun (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) ↦ ec56481_2270_1_327 g ec56481_2270_1_72 (ec56481_2270_1_194 g) (ec56481_2270_1_300 g) (ec56481_2270_1_348 g)

theorem ec56481_2270_1_353 :
    ∀ (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 512000021226800) ec56481_2270_1_86 (ec56481_2270_1_326 g) ec56481_2270_1_68 (ec56481_2270_1_297 g) :=
  fun (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) ↦ ec56481_2270_1_327 g ec56481_2270_1_68 (ec56481_2270_1_83 g) (ec56481_2270_1_297 g) (ec56481_2270_1_350 g)

theorem ec56481_2270_1_355 :
    ∀ (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 512000021226800) ec56481_2270_1_86 (ec56481_2270_1_326 g) ec56481_2270_1_59 (ec56481_2270_1_294 g) :=
  fun (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) ↦ ec56481_2270_1_327 g ec56481_2270_1_59 (ec56481_2270_1_104 g) (ec56481_2270_1_294 g) (ec56481_2270_1_353 g)

theorem ec56481_2270_1_357 :
    ∀ (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 512000021226800) ec56481_2270_1_86 (ec56481_2270_1_326 g) ec56481_2270_1_57 (ec56481_2270_1_287 g) :=
  fun (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) ↦ ec56481_2270_1_327 g ec56481_2270_1_57 (ec56481_2270_1_145 g) (ec56481_2270_1_287 g) (ec56481_2270_1_355 g)

theorem ec56481_2270_1_359 :
    ∀ (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 512000021226800) ec56481_2270_1_86 (ec56481_2270_1_326 g) ec56481_2270_1_54 (ec56481_2270_1_283 g) :=
  fun (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) ↦ ec56481_2270_1_327 g ec56481_2270_1_54 (ec56481_2270_1_88 g) (ec56481_2270_1_283 g) (ec56481_2270_1_357 g)

theorem ec56481_2270_1_363 :
    ∀ (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec56481_2270_1_331 g) (ec56481_2270_1_103 g) ec56481_2270_1_146 → @Eq.{1} Real (ec56481_2270_1_103 g) (ec56481_2270_1_88 g) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec56481_2270_1_331 g) (Nat.add ec56481_2270_1_160 ec56481_2270_1_146) Bool.false :=
  fun (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) ↦ ec56481_2270_1_335 g (ec56481_2270_1_88 g) (ec56481_2270_1_103 g) ec56481_2270_1_160 ec56481_2270_1_146 (ec56481_2270_1_330 g ec56481_2270_1_54 (ec56481_2270_1_88 g) (ec56481_2270_1_283 g) (ec56481_2270_1_357 g))

theorem ec56481_2270_1_367 :
    ∀ (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 512000021226800) ec56481_2270_1_86 (ec56481_2270_1_326 g)) (ec56481_2270_1_14 g) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.pos ec56481_2270_1_86 ec56481_2270_1_52) :=
  fun (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) ↦ ec56481_2270_1_329 g ec56481_2270_1_52 (ec56481_2270_1_14 g) (ec56481_2270_1_279 g) (ec56481_2270_1_359 g)

theorem ec56481_2270_1_368 :
    ∀ (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 512000021226800) ec56481_2270_1_86 (ec56481_2270_1_326 g) ec56481_2270_1_52 (ec56481_2270_1_279 g) :=
  fun (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) ↦ ec56481_2270_1_327 g ec56481_2270_1_52 (ec56481_2270_1_14 g) (ec56481_2270_1_279 g) (ec56481_2270_1_359 g)

theorem ec56481_2270_1_369 :
    ∀ (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 512000021226800) ec56481_2270_1_86 (ec56481_2270_1_326 g)) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg (ec56481_2270_1_14 g)) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.neg ec56481_2270_1_86 ec56481_2270_1_52) :=
  fun (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) ↦ ec56481_2270_1_330 g ec56481_2270_1_52 (ec56481_2270_1_14 g) (ec56481_2270_1_279 g) (ec56481_2270_1_359 g)

theorem ec56481_2270_1_378 :
    ∀ (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 512000021226800) ec56481_2270_1_86 (ec56481_2270_1_326 g)) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg (ec56481_2270_1_103 g)) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.neg ec56481_2270_1_86 ec56481_2270_1_48) :=
  fun (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) ↦ ec56481_2270_1_330 g ec56481_2270_1_48 (ec56481_2270_1_103 g) (ec56481_2270_1_261 g) (ec56481_2270_1_368 g)

theorem ec56481_2270_1_379 :
    ∀ (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 512000021226800) ec56481_2270_1_86 (ec56481_2270_1_326 g)) (ec56481_2270_1_103 g) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.pos ec56481_2270_1_86 ec56481_2270_1_48) :=
  fun (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) ↦ ec56481_2270_1_329 g ec56481_2270_1_48 (ec56481_2270_1_103 g) (ec56481_2270_1_261 g) (ec56481_2270_1_368 g)

theorem ec56481_2270_1_380 :
    ∀ (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 512000021226800) ec56481_2270_1_86 (ec56481_2270_1_326 g) ec56481_2270_1_48 (ec56481_2270_1_261 g) :=
  fun (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) ↦ ec56481_2270_1_327 g ec56481_2270_1_48 (ec56481_2270_1_103 g) (ec56481_2270_1_261 g) (ec56481_2270_1_368 g)

theorem ec56481_2270_1_387 :
    ∀ (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement), @Eq.{1} Real ec56481_2270_1_18 (ec56481_2270_1_39 ec56481_2270_1_20) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec56481_2270_1_331 g) (Nat.add ec56481_2270_1_184 ec56481_2270_1_256) Bool.false :=
  fun (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) ↦ ec56481_2270_1_332 g ec56481_2270_1_18 (ec56481_2270_1_39 ec56481_2270_1_20) ec56481_2270_1_184 ec56481_2270_1_256 (ec56481_2270_1_330 g ec56481_2270_1_74 ec56481_2270_1_18 (ec56481_2270_1_306 g) (ec56481_2270_1_346 g)) (ec56481_2270_1_333 g ec56481_2270_1_36 ec56481_2270_1_20 ec56481_2270_1_190 ec56481_2270_1_189 (ec56481_2270_1_339 g ec56481_2270_1_23 ec56481_2270_1_186 (nat_lit 1) (ec56481_2270_1_329 g ec56481_2270_1_76 ec56481_2270_1_23 (ec56481_2270_1_310 g) (ec56481_2270_1_344 g))) (ec56481_2270_1_329 g ec56481_2270_1_79 ec56481_2270_1_20 (ec56481_2270_1_325 g) (ec56481_2270_1_328 g)))

theorem ec56481_2270_1_388 :
    ∀ (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec56481_2270_1_331 g) (Nat.add ec56481_2270_1_184 ec56481_2270_1_256) Bool.false :=
  fun (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) ↦ ec56481_2270_1_387 g (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.Scale.Kproduct Bool.false (nat_lit 6) (nat_lit 1) (nat_lit 2) (nat_lit 3) (@Eq.refl.{1} Bool Bool.true) (@Eq.refl.{1} Bool Bool.true))

theorem ec56481_2270_1_389 :
    ∀ (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec56481_2270_1_331 g) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg (ec56481_2270_1_14 g)) ec56481_2270_1_154 → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec56481_2270_1_331 g) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.add (ec56481_2270_1_103 g) (ec56481_2270_1_14 g))) (Nat.add ec56481_2270_1_149 ec56481_2270_1_154) :=
  fun (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.addM (ec56481_2270_1_331 g) (ec56481_2270_1_103 g) (ec56481_2270_1_14 g) ec56481_2270_1_149 ec56481_2270_1_154 (ec56481_2270_1_378 g)

theorem ec56481_2270_1_390 :
    ∀ (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 512000021226800) ec56481_2270_1_86 (ec56481_2270_1_326 g) ec56481_2270_1_44 (ec56481_2270_1_225 g) :=
  fun (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) ↦ ec56481_2270_1_327 g ec56481_2270_1_44 (ec56481_2270_1_148 g) (ec56481_2270_1_225 g) (ec56481_2270_1_380 g)

theorem ec56481_2270_1_391 :
    ∀ (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 512000021226800) ec56481_2270_1_86 (ec56481_2270_1_326 g)) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg (ec56481_2270_1_148 g)) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.neg ec56481_2270_1_86 ec56481_2270_1_44) :=
  fun (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) ↦ ec56481_2270_1_330 g ec56481_2270_1_44 (ec56481_2270_1_148 g) (ec56481_2270_1_225 g) (ec56481_2270_1_380 g)

theorem ec56481_2270_1_392 :
    ∀ (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 512000021226800) ec56481_2270_1_86 (ec56481_2270_1_326 g)) (ec56481_2270_1_148 g) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.pos ec56481_2270_1_86 ec56481_2270_1_44) :=
  fun (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) ↦ ec56481_2270_1_329 g ec56481_2270_1_44 (ec56481_2270_1_148 g) (ec56481_2270_1_225 g) (ec56481_2270_1_380 g)

theorem ec56481_2270_1_398 :
    ∀ (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec56481_2270_1_331 g) (Nat.mul (Nat.succ (nat_lit 12799)) ec56481_2270_1_274) Bool.false :=
  fun (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) ↦ ec56481_2270_1_340 g ec56481_2270_1_274 Bool.false (nat_lit 12799) (ec56481_2270_1_388 g)

theorem ec56481_2270_1_401 :
    ∀ (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 512000021226800) ec56481_2270_1_86 (ec56481_2270_1_326 g)) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg (OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement.size g)) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.neg ec56481_2270_1_86 ec56481_2270_1_38) :=
  fun (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) ↦ ec56481_2270_1_330 g ec56481_2270_1_38 (OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement.size g) ec56481_2270_1_210 (ec56481_2270_1_390 g)

theorem ec56481_2270_1_402 :
    ∀ (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 512000021226800) ec56481_2270_1_86 (ec56481_2270_1_326 g) ec56481_2270_1_38 ec56481_2270_1_210 :=
  fun (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) ↦ ec56481_2270_1_327 g ec56481_2270_1_38 (OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement.size g) ec56481_2270_1_210 (ec56481_2270_1_390 g)

theorem ec56481_2270_1_403 :
    ∀ (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 512000021226800) ec56481_2270_1_86 (ec56481_2270_1_326 g)) (OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement.size g) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.pos ec56481_2270_1_86 ec56481_2270_1_38) :=
  fun (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) ↦ ec56481_2270_1_329 g ec56481_2270_1_38 (OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement.size g) ec56481_2270_1_210 (ec56481_2270_1_390 g)

theorem ec56481_2270_1_405 :
    ∀ (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec56481_2270_1_331 g) (ec56481_2270_1_194 g) ec56481_2270_1_179 → @LT.lt.{0} Real Real.instLT (ec56481_2270_1_148 g) (ec56481_2270_1_194 g) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec56481_2270_1_331 g) (Nat.add ec56481_2270_1_138 ec56481_2270_1_179) Bool.true :=
  fun (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) ↦ ec56481_2270_1_334 g (ec56481_2270_1_148 g) (ec56481_2270_1_194 g) ec56481_2270_1_138 ec56481_2270_1_179 (ec56481_2270_1_391 g)

theorem ec56481_2270_1_409 :
    ∀ (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec56481_2270_1_331 g) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale (nat_lit 399) (OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement.size g)) (Nat.mul (nat_lit 399) ec56481_2270_1_130) :=
  fun (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) ↦ ec56481_2270_1_339 g (OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement.size g) ec56481_2270_1_130 (nat_lit 399) (ec56481_2270_1_403 g)

theorem ec56481_2270_1_410 :
    ∀ (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec56481_2270_1_331 g) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale (nat_lit 400) (OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement.size g))) (Nat.mul (nat_lit 400) ec56481_2270_1_128) :=
  fun (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) ↦ ec56481_2270_1_337 g (OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement.size g) ec56481_2270_1_128 (nat_lit 400) (ec56481_2270_1_401 g)

theorem ec56481_2270_1_411 :
    ∀ (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 512000021226800) ec56481_2270_1_86 (ec56481_2270_1_326 g)) ec56481_2270_1_115 (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.pos ec56481_2270_1_86 ec56481_2270_1_30) :=
  fun (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) ↦ ec56481_2270_1_329 g ec56481_2270_1_30 ec56481_2270_1_115 ec56481_2270_1_126 (ec56481_2270_1_402 g)

theorem ec56481_2270_1_412 :
    ∀ (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 512000021226800) ec56481_2270_1_86 (ec56481_2270_1_326 g) ec56481_2270_1_30 ec56481_2270_1_126 :=
  fun (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) ↦ ec56481_2270_1_327 g ec56481_2270_1_30 ec56481_2270_1_115 ec56481_2270_1_126 (ec56481_2270_1_402 g)

theorem ec56481_2270_1_413 :
    ∀ (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 512000021226800) ec56481_2270_1_86 (ec56481_2270_1_326 g)) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg ec56481_2270_1_115) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.neg ec56481_2270_1_86 ec56481_2270_1_30) :=
  fun (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) ↦ ec56481_2270_1_330 g ec56481_2270_1_30 ec56481_2270_1_115 ec56481_2270_1_126 (ec56481_2270_1_402 g)

theorem ec56481_2270_1_414 :
    ∀ (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec56481_2270_1_331 g) ec56481_2270_1_242 Bool.false → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec56481_2270_1_331 g) (Nat.add ec56481_2270_1_276 ec56481_2270_1_242) (Bool.or Bool.false Bool.false) :=
  fun (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) ↦ ec56481_2270_1_338 g ec56481_2270_1_276 ec56481_2270_1_242 Bool.false Bool.false (ec56481_2270_1_398 g)

theorem ec56481_2270_1_417 :
    ∀ (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec56481_2270_1_331 g) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.add (ec56481_2270_1_145 g) ec56481_2270_1_18) (Nat.add ec56481_2270_1_166 ec56481_2270_1_181) :=
  fun (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) ↦ ec56481_2270_1_333 g (ec56481_2270_1_145 g) ec56481_2270_1_18 ec56481_2270_1_166 ec56481_2270_1_181 (ec56481_2270_1_329 g ec56481_2270_1_57 (ec56481_2270_1_145 g) (ec56481_2270_1_287 g) (ec56481_2270_1_355 g)) (ec56481_2270_1_329 g ec56481_2270_1_74 ec56481_2270_1_18 (ec56481_2270_1_306 g) (ec56481_2270_1_346 g))

theorem ec56481_2270_1_420 :
    ∀ (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec56481_2270_1_331 g) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg (ec56481_2270_1_21 g))) ec56481_2270_1_140 :=
  fun (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.negM (ec56481_2270_1_331 g) (ec56481_2270_1_21 g) ec56481_2270_1_140 (ec56481_2270_1_409 g)

theorem ec56481_2270_1_421 :
    ∀ (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 512000021226800) ec56481_2270_1_86 (ec56481_2270_1_326 g) ec56481_2270_1_9 ec56481_2270_1_49 :=
  fun (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) ↦ ec56481_2270_1_327 g ec56481_2270_1_9 ec56481_2270_1_65 ec56481_2270_1_49 (ec56481_2270_1_412 g)

theorem ec56481_2270_1_422 :
    ∀ (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 512000021226800) ec56481_2270_1_86 (ec56481_2270_1_326 g)) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg ec56481_2270_1_65) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.neg ec56481_2270_1_86 ec56481_2270_1_9) :=
  fun (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) ↦ ec56481_2270_1_330 g ec56481_2270_1_9 ec56481_2270_1_65 ec56481_2270_1_49 (ec56481_2270_1_412 g)

theorem ec56481_2270_1_423 :
    ∀ (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 512000021226800) ec56481_2270_1_86 (ec56481_2270_1_326 g)) ec56481_2270_1_65 (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.pos ec56481_2270_1_86 ec56481_2270_1_9) :=
  fun (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) ↦ ec56481_2270_1_329 g ec56481_2270_1_9 ec56481_2270_1_65 ec56481_2270_1_49 (ec56481_2270_1_412 g)

theorem ec56481_2270_1_424 :
    ∀ (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec56481_2270_1_331 g) (OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement.size g) ec56481_2270_1_130 → @LE.le.{0} Real Real.instLE ec56481_2270_1_115 (OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement.size g) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec56481_2270_1_331 g) (Nat.add ec56481_2270_1_119 ec56481_2270_1_130) Bool.false :=
  fun (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) ↦ ec56481_2270_1_336 g ec56481_2270_1_115 (OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement.size g) ec56481_2270_1_119 ec56481_2270_1_130 (ec56481_2270_1_413 g)

theorem ec56481_2270_1_428 :
    ∀ (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 512000021226800) ec56481_2270_1_86 (ec56481_2270_1_326 g)) ec56481_2270_1_35 (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.pos ec56481_2270_1_86 (nat_lit 1)) :=
  fun (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) ↦ ec56481_2270_1_329 g (nat_lit 1) ec56481_2270_1_35 (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.nil (nat_lit 512000021226800)) (ec56481_2270_1_421 g)

theorem ec56481_2270_1_429 :
    ∀ (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 512000021226800) ec56481_2270_1_86 (ec56481_2270_1_326 g)) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg ec56481_2270_1_35) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.neg ec56481_2270_1_86 (nat_lit 1)) :=
  fun (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) ↦ ec56481_2270_1_330 g (nat_lit 1) ec56481_2270_1_35 (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.nil (nat_lit 512000021226800)) (ec56481_2270_1_421 g)

theorem ec56481_2270_1_430 :
    ∀ (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec56481_2270_1_331 g) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale (nat_lit 406) ec56481_2270_1_65) (Nat.mul (nat_lit 406) ec56481_2270_1_111) :=
  fun (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) ↦ ec56481_2270_1_339 g ec56481_2270_1_65 ec56481_2270_1_111 (nat_lit 406) (ec56481_2270_1_423 g)

theorem ec56481_2270_1_431 :
    ∀ (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec56481_2270_1_331 g) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale (nat_lit 100) ec56481_2270_1_65)) (Nat.mul (nat_lit 100) ec56481_2270_1_113) :=
  fun (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) ↦ ec56481_2270_1_337 g ec56481_2270_1_65 ec56481_2270_1_113 (nat_lit 100) (ec56481_2270_1_422 g)

theorem ec56481_2270_1_434 :
    ∀ (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec56481_2270_1_331 g) (ec56481_2270_1_88 g) ec56481_2270_1_161 → @Eq.{1} Real (ec56481_2270_1_88 g) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg (ec56481_2270_1_21 g)) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec56481_2270_1_331 g) (Nat.add ec56481_2270_1_140 ec56481_2270_1_161) Bool.false :=
  fun (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) ↦ ec56481_2270_1_335 g (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg (ec56481_2270_1_21 g)) (ec56481_2270_1_88 g) ec56481_2270_1_140 ec56481_2270_1_161 (ec56481_2270_1_420 g)

theorem ec56481_2270_1_435 :
    ∀ (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement), @Eq.{1} Real (ec56481_2270_1_104 g) (ec56481_2270_1_83 g) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec56481_2270_1_331 g) (Nat.add ec56481_2270_1_171 ec56481_2270_1_175) Bool.false :=
  fun (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) ↦ ec56481_2270_1_332 g (ec56481_2270_1_104 g) (ec56481_2270_1_83 g) ec56481_2270_1_171 ec56481_2270_1_175 (ec56481_2270_1_330 g ec56481_2270_1_59 (ec56481_2270_1_104 g) (ec56481_2270_1_294 g) (ec56481_2270_1_353 g)) (ec56481_2270_1_329 g ec56481_2270_1_68 (ec56481_2270_1_83 g) (ec56481_2270_1_297 g) (ec56481_2270_1_350 g))

theorem ec56481_2270_1_441 :
    ∀ (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec56481_2270_1_331 g) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale (nat_lit 70) ec56481_2270_1_35) (Nat.mul (nat_lit 70) ec56481_2270_1_99) :=
  fun (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) ↦ ec56481_2270_1_339 g ec56481_2270_1_35 ec56481_2270_1_99 (nat_lit 70) (ec56481_2270_1_428 g)

theorem ec56481_2270_1_442 :
    ∀ (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec56481_2270_1_331 g) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale (nat_lit 10000000000) ec56481_2270_1_35)) (Nat.mul (nat_lit 10000000000) ec56481_2270_1_101) :=
  fun (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) ↦ ec56481_2270_1_337 g ec56481_2270_1_35 ec56481_2270_1_101 (nat_lit 10000000000) (ec56481_2270_1_429 g)

theorem ec56481_2270_1_444 :
    ∀ (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec56481_2270_1_331 g) ec56481_2270_1_42 ec56481_2270_1_112 → @LT.lt.{0} Real Real.instLT ec56481_2270_1_71 ec56481_2270_1_42 → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec56481_2270_1_331 g) (Nat.add ec56481_2270_1_121 ec56481_2270_1_112) Bool.true :=
  fun (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) ↦ ec56481_2270_1_334 g ec56481_2270_1_71 ec56481_2270_1_42 ec56481_2270_1_121 ec56481_2270_1_112 (ec56481_2270_1_431 g)

theorem ec56481_2270_1_447 :
    ∀ (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement), @LT.lt.{0} Real Real.instLT OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.zero ec56481_2270_1_35 → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec56481_2270_1_331 g) (Nat.add (nat_lit 0) ec56481_2270_1_99) Bool.true :=
  fun (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) ↦ ec56481_2270_1_334 g OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.zero ec56481_2270_1_35 (nat_lit 0) ec56481_2270_1_99 (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.zeroM (ec56481_2270_1_331 g)) (ec56481_2270_1_428 g)

theorem ec56481_2270_1_448 :
    ∀ (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec56481_2270_1_331 g) (Nat.add (nat_lit 0) ec56481_2270_1_99) Bool.true :=
  fun (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) ↦ ec56481_2270_1_447 g OAI.NumberTheory.Transcendence.Arith.Scl.Rules.one_rule

theorem ec56481_2270_1_449 :
    ∀ (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec56481_2270_1_331 g) ec56481_2270_1_115 ec56481_2270_1_122 → @Eq.{1} Real ec56481_2270_1_115 ec56481_2270_1_43 → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec56481_2270_1_331 g) (Nat.add ec56481_2270_1_108 ec56481_2270_1_122) Bool.false :=
  fun (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) ↦ ec56481_2270_1_335 g ec56481_2270_1_43 ec56481_2270_1_115 ec56481_2270_1_108 ec56481_2270_1_122 (ec56481_2270_1_442 g)

theorem ec56481_2270_1_453 :
    ∀ (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec56481_2270_1_331 g) (Nat.mul (Nat.succ (nat_lit 127999999976829)) ec56481_2270_1_110) Bool.true :=
  fun (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) ↦ ec56481_2270_1_340 g ec56481_2270_1_110 Bool.true (nat_lit 127999999976829) (ec56481_2270_1_448 g)

theorem ec56481_2270_1_456 :
    ∀ (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec56481_2270_1_331 g) ec56481_2270_1_208 Bool.true → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec56481_2270_1_331 g) (Nat.add ec56481_2270_1_127 ec56481_2270_1_208) (Bool.or Bool.true Bool.true) :=
  fun (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) ↦ ec56481_2270_1_338 g ec56481_2270_1_127 ec56481_2270_1_208 Bool.true Bool.true (ec56481_2270_1_453 g)

theorem ec56481_2270_1_460 :
    ∀ (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement), @Eq.{1} Real ec56481_2270_1_23 ec56481_2270_1_65 → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec56481_2270_1_331 g) (Nat.add ec56481_2270_1_187 ec56481_2270_1_111) Bool.false :=
  fun (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) ↦ ec56481_2270_1_332 g ec56481_2270_1_23 ec56481_2270_1_65 ec56481_2270_1_187 ec56481_2270_1_111 (ec56481_2270_1_330 g ec56481_2270_1_76 ec56481_2270_1_23 (ec56481_2270_1_310 g) (ec56481_2270_1_344 g)) (ec56481_2270_1_423 g)

theorem ec56481_2270_1_461 :
    ∀ (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec56481_2270_1_331 g) (Nat.add ec56481_2270_1_187 ec56481_2270_1_111) Bool.false :=
  fun (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) ↦ ec56481_2270_1_460 g (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.Scale.K2 Bool.false)

theorem ec56481_2270_1_462 :
    ∀ (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement), @LE.le.{0} Real Real.instLE (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale (nat_lit 256) ec56481_2270_1_20) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale (nat_lit 406) ec56481_2270_1_65) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec56481_2270_1_331 g) (Nat.add ec56481_2270_1_192 ec56481_2270_1_120) Bool.false :=
  fun (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) ↦ ec56481_2270_1_336 g (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale (nat_lit 256) ec56481_2270_1_20) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale (nat_lit 406) ec56481_2270_1_65) ec56481_2270_1_192 ec56481_2270_1_120 (ec56481_2270_1_337 g ec56481_2270_1_20 ec56481_2270_1_191 (nat_lit 256) (ec56481_2270_1_330 g ec56481_2270_1_79 ec56481_2270_1_20 (ec56481_2270_1_325 g) (ec56481_2270_1_328 g))) (ec56481_2270_1_430 g)

theorem ec56481_2270_1_463 :
    ∀ (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec56481_2270_1_331 g) (Nat.add ec56481_2270_1_192 ec56481_2270_1_120) Bool.false :=
  fun (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) ↦ ec56481_2270_1_462 g (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.Scale.enclose Bool.false (nat_lit 3) (nat_lit 256) (nat_lit 405) (nat_lit 406) (@Eq.refl.{1} Bool Bool.true) (@Eq.refl.{1} Bool Bool.true)).2

theorem ec56481_2270_1_464 :
    ∀ (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement), @LT.lt.{0} Real Real.instLT (ec56481_2270_1_148 g) (ec56481_2270_1_194 g) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec56481_2270_1_331 g) (Nat.add ec56481_2270_1_138 ec56481_2270_1_179) Bool.true :=
  fun (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) ↦ ec56481_2270_1_405 g (ec56481_2270_1_329 g ec56481_2270_1_72 (ec56481_2270_1_194 g) (ec56481_2270_1_300 g) (ec56481_2270_1_348 g))

theorem ec56481_2270_1_466 :
    ∀ (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec56481_2270_1_331 g) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.add (ec56481_2270_1_104 g) (ec56481_2270_1_14 g)) (Nat.add ec56481_2270_1_170 ec56481_2270_1_152) :=
  fun (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) ↦ ec56481_2270_1_333 g (ec56481_2270_1_104 g) (ec56481_2270_1_14 g) ec56481_2270_1_170 ec56481_2270_1_152 (ec56481_2270_1_329 g ec56481_2270_1_59 (ec56481_2270_1_104 g) (ec56481_2270_1_294 g) (ec56481_2270_1_353 g)) (ec56481_2270_1_367 g)

theorem ec56481_2270_1_467 :
    ∀ (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec56481_2270_1_331 g) (Nat.mul (Nat.succ (nat_lit 12799)) ec56481_2270_1_237) Bool.false :=
  fun (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) ↦ ec56481_2270_1_340 g ec56481_2270_1_237 Bool.false (nat_lit 12799) (ec56481_2270_1_461 g)

theorem ec56481_2270_1_468 :
    ∀ (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec56481_2270_1_331 g) (Nat.mul (Nat.succ (nat_lit 49)) ec56481_2270_1_246) Bool.false :=
  fun (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) ↦ ec56481_2270_1_340 g ec56481_2270_1_246 Bool.false (nat_lit 49) (ec56481_2270_1_463 g)

theorem ec56481_2270_1_471 :
    ∀ (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec56481_2270_1_331 g) ec56481_2270_1_255 Bool.true → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec56481_2270_1_331 g) (Nat.add ec56481_2270_1_247 ec56481_2270_1_255) (Bool.or Bool.false Bool.true) :=
  fun (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) ↦ ec56481_2270_1_338 g ec56481_2270_1_247 ec56481_2270_1_255 Bool.false Bool.true (ec56481_2270_1_468 g)

theorem ec56481_2270_1_473 :
    ∀ (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement), @Eq.{1} Real (ec56481_2270_1_194 g) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.add (ec56481_2270_1_145 g) ec56481_2270_1_18) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec56481_2270_1_331 g) (Nat.add ec56481_2270_1_177 ec56481_2270_1_250) Bool.false :=
  fun (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) ↦ ec56481_2270_1_332 g (ec56481_2270_1_194 g) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.add (ec56481_2270_1_145 g) ec56481_2270_1_18) ec56481_2270_1_177 ec56481_2270_1_250 (ec56481_2270_1_330 g ec56481_2270_1_72 (ec56481_2270_1_194 g) (ec56481_2270_1_300 g) (ec56481_2270_1_348 g)) (ec56481_2270_1_417 g)

theorem ec56481_2270_1_478 :
    ∀ (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement), @Eq.{1} Real (ec56481_2270_1_83 g) (ec56481_2270_1_33 g) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec56481_2270_1_331 g) (Nat.add ec56481_2270_1_173 ec56481_2270_1_142) Bool.false :=
  fun (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) ↦ ec56481_2270_1_332 g (ec56481_2270_1_83 g) (ec56481_2270_1_33 g) ec56481_2270_1_173 ec56481_2270_1_142 (ec56481_2270_1_330 g ec56481_2270_1_68 (ec56481_2270_1_83 g) (ec56481_2270_1_297 g) (ec56481_2270_1_350 g)) (ec56481_2270_1_410 g)

theorem ec56481_2270_1_479 :
    ∀ (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec56481_2270_1_331 g) (Nat.add ec56481_2270_1_173 ec56481_2270_1_142) Bool.false :=
  fun (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) ↦ ec56481_2270_1_478 g (ec56481_2270_1_223 g)

theorem ec56481_2270_1_483 :
    ∀ (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement), @Eq.{1} Real (ec56481_2270_1_103 g) (ec56481_2270_1_88 g) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec56481_2270_1_331 g) (Nat.add ec56481_2270_1_160 ec56481_2270_1_146) Bool.false :=
  fun (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) ↦ ec56481_2270_1_363 g (ec56481_2270_1_379 g)

theorem ec56481_2270_1_484 :
    ∀ (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec56481_2270_1_331 g) (Nat.add ec56481_2270_1_160 ec56481_2270_1_146) Bool.false :=
  fun (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) ↦ ec56481_2270_1_483 g (ec56481_2270_1_89 g).2

theorem ec56481_2270_1_485 :
    ∀ (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec56481_2270_1_331 g) (Nat.mul (Nat.succ (nat_lit 12799)) ec56481_2270_1_233) Bool.false :=
  fun (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) ↦ ec56481_2270_1_340 g ec56481_2270_1_233 Bool.false (nat_lit 12799) (ec56481_2270_1_479 g)

theorem ec56481_2270_1_488 :
    ∀ (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec56481_2270_1_331 g) (Nat.mul (Nat.succ (nat_lit 12799)) ec56481_2270_1_224) Bool.false :=
  fun (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) ↦ ec56481_2270_1_340 g ec56481_2270_1_224 Bool.false (nat_lit 12799) (ec56481_2270_1_484 g)

theorem ec56481_2270_1_489 :
    ∀ (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec56481_2270_1_331 g) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.add (ec56481_2270_1_103 g) (ec56481_2270_1_14 g))) (Nat.add ec56481_2270_1_149 ec56481_2270_1_154) :=
  fun (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) ↦ ec56481_2270_1_389 g (ec56481_2270_1_369 g)

theorem ec56481_2270_1_491 :
    ∀ (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec56481_2270_1_331 g) ec56481_2270_1_227 Bool.false → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec56481_2270_1_331 g) (Nat.add ec56481_2270_1_231 ec56481_2270_1_227) (Bool.or Bool.false Bool.false) :=
  fun (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) ↦ ec56481_2270_1_338 g ec56481_2270_1_231 ec56481_2270_1_227 Bool.false Bool.false (ec56481_2270_1_488 g)

theorem ec56481_2270_1_492 :
    ∀ (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec56481_2270_1_331 g) (ec56481_2270_1_148 g) ec56481_2270_1_141 → @Eq.{1} Real (ec56481_2270_1_148 g) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.add (ec56481_2270_1_103 g) (ec56481_2270_1_14 g)) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec56481_2270_1_331 g) (Nat.add ec56481_2270_1_220 ec56481_2270_1_141) Bool.false :=
  fun (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) ↦ ec56481_2270_1_335 g (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.add (ec56481_2270_1_103 g) (ec56481_2270_1_14 g)) (ec56481_2270_1_148 g) ec56481_2270_1_220 ec56481_2270_1_141 (ec56481_2270_1_489 g)

theorem ec56481_2270_1_498 :
    ∀ (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement), @Eq.{1} Real (ec56481_2270_1_88 g) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg (ec56481_2270_1_21 g)) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec56481_2270_1_331 g) (Nat.add ec56481_2270_1_140 ec56481_2270_1_161) Bool.false :=
  fun (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) ↦ ec56481_2270_1_434 g (ec56481_2270_1_329 g ec56481_2270_1_54 (ec56481_2270_1_88 g) (ec56481_2270_1_283 g) (ec56481_2270_1_357 g))

theorem ec56481_2270_1_500 :
    ∀ (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec56481_2270_1_331 g) (Nat.add ec56481_2270_1_140 ec56481_2270_1_161) Bool.false :=
  fun (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) ↦ ec56481_2270_1_498 g (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.Scale.linear (ec56481_2270_1_88 g) (OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement.size g) Bool.true (nat_lit 399) (nat_lit 0) (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.Scale.left ec56481_2270_1_70 (OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement.size g) Bool.true (nat_lit 399) (nat_lit 1) (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.Scale.negate ec56481_2270_1_60 Bool.false (nat_lit 399) (nat_lit 1) (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.Scale.nat (nat_lit 399)))))

theorem ec56481_2270_1_502 :
    ∀ (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec56481_2270_1_331 g) (Nat.mul (Nat.succ (nat_lit 12799)) ec56481_2270_1_219) Bool.false :=
  fun (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) ↦ ec56481_2270_1_340 g ec56481_2270_1_219 Bool.false (nat_lit 12799) (ec56481_2270_1_500 g)

theorem ec56481_2270_1_506 :
    ∀ (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement), @LE.le.{0} Real Real.instLE ec56481_2270_1_115 (OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement.size g) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec56481_2270_1_331 g) (Nat.add ec56481_2270_1_119 ec56481_2270_1_130) Bool.false :=
  fun (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) ↦ ec56481_2270_1_424 g (ec56481_2270_1_403 g)

theorem ec56481_2270_1_509 :
    ∀ (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement), @Eq.{1} Real (ec56481_2270_1_145 g) (ec56481_2270_1_129 g) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec56481_2270_1_331 g) (Nat.add ec56481_2270_1_168 ec56481_2270_1_239) Bool.false :=
  fun (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) ↦ ec56481_2270_1_332 g (ec56481_2270_1_145 g) (ec56481_2270_1_129 g) ec56481_2270_1_168 ec56481_2270_1_239 (ec56481_2270_1_330 g ec56481_2270_1_57 (ec56481_2270_1_145 g) (ec56481_2270_1_287 g) (ec56481_2270_1_355 g)) (ec56481_2270_1_466 g)

theorem ec56481_2270_1_513 :
    ∀ (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement), @Eq.{1} Real ec56481_2270_1_115 ec56481_2270_1_43 → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec56481_2270_1_331 g) (Nat.add ec56481_2270_1_108 ec56481_2270_1_122) Bool.false :=
  fun (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) ↦ ec56481_2270_1_449 g (ec56481_2270_1_411 g)

theorem ec56481_2270_1_514 :
    ∀ (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec56481_2270_1_331 g) (Nat.add ec56481_2270_1_108 ec56481_2270_1_122) Bool.false :=
  fun (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) ↦ ec56481_2270_1_513 g ec56481_2270_1_205

theorem ec56481_2270_1_516 :
    ∀ (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec56481_2270_1_331 g) (Nat.mul (Nat.succ (nat_lit 12799)) ec56481_2270_1_203) Bool.false :=
  fun (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) ↦ ec56481_2270_1_340 g ec56481_2270_1_203 Bool.false (nat_lit 12799) (ec56481_2270_1_514 g)

theorem ec56481_2270_1_517 :
    ∀ (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement), @LT.lt.{0} Real Real.instLT ec56481_2270_1_71 ec56481_2270_1_42 → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec56481_2270_1_331 g) (Nat.add ec56481_2270_1_121 ec56481_2270_1_112) Bool.true :=
  fun (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) ↦ ec56481_2270_1_444 g (ec56481_2270_1_441 g)

theorem ec56481_2270_1_518 :
    ∀ (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec56481_2270_1_331 g) (Nat.add ec56481_2270_1_121 ec56481_2270_1_112) Bool.true :=
  fun (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) ↦ ec56481_2270_1_517 g OAI.NumberTheory.Transcendence.Arith.Scl.Rules.log_two_false.2

theorem ec56481_2270_1_519 :
    ∀ (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec56481_2270_1_331 g) (Nat.mul (Nat.succ (nat_lit 330)) ec56481_2270_1_202) Bool.true :=
  fun (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) ↦ ec56481_2270_1_340 g ec56481_2270_1_202 Bool.true (nat_lit 330) (ec56481_2270_1_518 g)

theorem ec56481_2270_1_520 :
    ∀ (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec56481_2270_1_331 g) (Nat.add ec56481_2270_1_276 ec56481_2270_1_242) (Bool.or Bool.false Bool.false) :=
  fun (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) ↦ ec56481_2270_1_414 g (ec56481_2270_1_467 g)

theorem ec56481_2270_1_525 :
    ∀ (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement), @Eq.{1} Real (ec56481_2270_1_148 g) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.add (ec56481_2270_1_103 g) (ec56481_2270_1_14 g)) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec56481_2270_1_331 g) (Nat.add ec56481_2270_1_220 ec56481_2270_1_141) Bool.false :=
  fun (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) ↦ ec56481_2270_1_492 g (ec56481_2270_1_392 g)

theorem ec56481_2270_1_533 :
    ∀ (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec56481_2270_1_331 g) (Nat.add ec56481_2270_1_231 ec56481_2270_1_227) (Bool.or Bool.false Bool.false) :=
  fun (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) ↦ ec56481_2270_1_491 g (ec56481_2270_1_502 g)

theorem ec56481_2270_1_535 :
    ∀ (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec56481_2270_1_331 g) (Nat.add ec56481_2270_1_127 ec56481_2270_1_208) (Bool.or Bool.true Bool.true) :=
  fun (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) ↦ ec56481_2270_1_456 g (ec56481_2270_1_519 g)

theorem ec56481_2270_1_543 :
    ∀ (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec56481_2270_1_331 g) (Nat.add ec56481_2270_1_247 ec56481_2270_1_255) (Bool.or Bool.false Bool.true) :=
  fun (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) ↦ ec56481_2270_1_471 g (ec56481_2270_1_535 g)

theorem ec56481_2270_1_544 :
    ∀ (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec56481_2270_1_331 g) ec56481_2270_1_296 Bool.false → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec56481_2270_1_331 g) (Nat.add ec56481_2270_1_284 ec56481_2270_1_296) (Bool.or Bool.true Bool.false) :=
  fun (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) ↦ ec56481_2270_1_338 g ec56481_2270_1_284 ec56481_2270_1_296 Bool.true Bool.false (ec56481_2270_1_543 g)

theorem ec56481_2270_1_567 :
    ∀ (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) (z : Fin (ec56481_2270_1_6 g) → OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement.σ g → Int) (i : Fin (ec56481_2270_1_6 g)) {β : Prop}, @Eq.{1} Prop (OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement.label g (ec56481_2270_1_566 g z i)) β → β → OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement.label g (ec56481_2270_1_566 g z i) :=
  fun (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) (z : Fin (ec56481_2270_1_6 g) → OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement.σ g → Int) (i : Fin (ec56481_2270_1_6 g)) ↦ @Eq.mpr.{0} (OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement.label g (ec56481_2270_1_566 g z i))

theorem ec56481_2270_1_569 :
    ∀ (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) (z : Fin (ec56481_2270_1_6 g) → OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement.σ g → Int) (i : Fin (ec56481_2270_1_6 g)) {a₂ : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement.σ g → Int} (f : (OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement.σ g → Int) → Prop), @Eq.{1} (OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement.σ g → Int) (ec56481_2270_1_566 g z i) a₂ → @Eq.{1} Prop (f (ec56481_2270_1_566 g z i)) (f a₂) :=
  fun (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) (z : Fin (ec56481_2270_1_6 g) → OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement.σ g → Int) (i : Fin (ec56481_2270_1_6 g)) ↦ @congrArg.{1, 1} (OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement.σ g → Int) Prop (ec56481_2270_1_566 g z i)

end OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement
end
end


