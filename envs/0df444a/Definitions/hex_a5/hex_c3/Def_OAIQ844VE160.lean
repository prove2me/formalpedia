-- Prove2me | Definitions.hex_a5.hex_c3.Def_OAIQ844VE160
-- name    : OAIQ844VE160
-- status  : Definition
-- author  : @dbenbenn
-- created : 2026-12-16T17:50:21.07611+00:00
-- url     : https://prove2.me/theorems/a5c37de4-6fb5-5cb7-a752-de20cefca78a
-- title:
--   Definitions bundle OAIQ844VE160 of the split of OpenAI, Vojta's conjecture and strong Bombieri-Lang
-- statement:
--   A definitions bundle of the split of OpenAI's proof of `OAI.NumberTheory.EffectiveVojta.Solvers.solve_correct`, `OAI.NumberTheory.EffectiveVojta.Solvers.prescribed_correct` and `OAI.NumberTheory.EffectiveVojta.Solvers.coverage`, carved from OpenAI's openai/math development (OpenAI, *Vojta's conjecture and strong Bombieri-Lang*, OpenAI Math Release, December 11, 2026, result family 383, [github.com/openai/math](https://github.com/openai/math) at commit 0a7d702, Apache License 2.0) and ported to Lean 4.33.1 and Mathlib 0df444a. The declarations and their proofs are OpenAI's.
--
--   **Contents.** It holds 834 declarations of OpenAI's Lean: 495 definitions and 339 theorems. The definitions and types are `OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement.ec26791_2035_1_100`, `OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement.ec26791_2035_1_101`, `OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement.ec26791_2035_1_104`, `OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement.ec26791_2035_1_106`, `OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement.ec26791_2035_1_107`, `OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement.ec26791_2035_1_109`, `OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement.ec26791_2035_1_110`, `OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement.ec26791_2035_1_111`, `OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement.ec26791_2035_1_112`, `OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement.ec26791_2035_1_114`, `OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement.ec26791_2035_1_115`, `OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement.ec26791_2035_1_116`, `OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement.ec26791_2035_1_117`, `OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement.ec26791_2035_1_118`, `OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement.ec26791_2035_1_119`, `OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement.ec26791_2035_1_120`, `OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement.ec26791_2035_1_121`, `OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement.ec26791_2035_1_123`, `OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement.ec26791_2035_1_124`, `OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement.ec26791_2035_1_125`, `OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement.ec26791_2035_1_126`, `OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement.ec26791_2035_1_127`, `OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement.ec26791_2035_1_128`, `OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement.ec26791_2035_1_130`, `OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement.ec26791_2035_1_132`, `OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement.ec26791_2035_1_134`, `OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement.ec26791_2035_1_136`, `OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement.ec26791_2035_1_137`, `OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement.ec26791_2035_1_140`, `OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement.ec26791_2035_1_141`, `OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement.ec26791_2035_1_143`, `OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement.ec26791_2035_1_144`, `OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement.ec26791_2035_1_145`, `OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement.ec26791_2035_1_146`, `OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement.ec26791_2035_1_150`, `OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement.ec26791_2035_1_151`, `OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement.ec26791_2035_1_152`, `OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement.ec26791_2035_1_153`, `OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement.ec26791_2035_1_155`, `OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement.ec26791_2035_1_156` and 455 more.
--
--   **Sources.** They come from these modules of lean/OAI/NumberTheory, in whole or in part: [`EffectiveVojta_Obstruction_ProbeScales`](https://github.com/openai/math/blob/0a7d702ba75db81ba09de7600adeefcd637588c1/lean/OAI/NumberTheory/EffectiveVojta/Obstruction/ProbeScales.lean).
--
--   **Imports.** It imports the bundle `OAIQ844VE138` of this split.
--
--   **Imported by** (directly, in this split): the bundles `OAIQ844VE178`, `OAIQ844VE179` and `OAIQ844VE181`.
-- source:
--   OpenAI, Vojta's conjecture and strong Bombieri-Lang, OpenAI Math Release, December 11, 2026, https://github.com/openai/math (result family 383; paper: https://github.com/openai/math/blob/0a7d702ba75db81ba09de7600adeefcd637588c1/preprints/Vojtas-conjecture-and-strong-Bombieri-Lang-December-11-2026/paper.pdf; Apache License 2.0); definitions carved from lean/OAI/NumberTheory at commit 0a7d702

import Lean
import Mathlib.Algebra.MvPolynomial.Basic
import Mathlib.Algebra.MvPolynomial.CommRing
import Mathlib.Algebra.MvPolynomial.Equiv
import Mathlib.Algebra.MvPolynomial.Eval
import Mathlib.Algebra.MvPolynomial.Monad
import Mathlib.Algebra.Order.Archimedean.Real.Basic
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
import Mathlib.Analysis.Normed.Algebra.Spectrum
import Mathlib.Analysis.Normed.Unbundled.RingSeminorm
import Mathlib.Analysis.SpecialFunctions.Log.Base
import Mathlib.Analysis.SpecialFunctions.Log.Basic
import Mathlib.Analysis.VonNeumannAlgebra.Basic
import Mathlib.Combinatorics.SimpleGraph.Paths
import Mathlib.Combinatorics.Young.YoungDiagram
import Mathlib.Data.Finsupp.Weight
import Mathlib.Data.List.Nodup
import Mathlib.Data.Nat.Squarefree
import Mathlib.Data.Real.Basic
import Mathlib.Geometry.Manifold.IsManifold.Basic
import Mathlib.GroupTheory.FreeGroup.Basic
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
import Mathlib.RingTheory.MvPolynomial.Basic
import Mathlib.RingTheory.WittVector.Teichmuller
import Mathlib.RingTheory.WittVector.Truncated
import Mathlib.Topology.Algebra.LinearMapCompletion
import Definitions.hex_32.hex_8f.Def_OAIQ844VE138

section
-- module Solutions.OAIQ844VE.EffectiveVojta_Obstruction_ProbeScales
attribute [-instance] _root_.AlgebraicGeometry.AffineSpace.instSmoothOverSchemeInferInstanceOverClass_solutions _root_.AlgebraicGeometry.IsSchemeTheoreticallyDominant.instToImage_solutions _root_.AlgebraicGeometry.Scheme.IdealSheafData.instIsIntegralSubschemeVanishingIdealClosureCarrierCarrierCommRingCatSingletonSet_solutions _root_.AlgebraicGeometry.Scheme.IdealSheafData.instIsReducedSubschemeVanishingIdeal_solutions _root_.AlgebraicGeometry.flat_fromSpecStalk _root_.DualNumber.localRing _root_.OAI.NumberTheory.ABC.Scale.instNeZeroNatMstar _root_.OAI.NumberTheory.ABC.Scale.instNeZeroNatN _root_.OAI.NumberTheory.ABC.Scale.instNeZeroNatN_1 _root_.OAI.NumberTheory.EffectiveVojta.ManySortedModel.instLinearOrderN _root_.OAI.NumberTheory.EffectiveVojta.ManySortedModel.instLinearOrderQ _root_.OAI.NumberTheory.EffectiveVojta.ManySortedModel.instLinearOrderR _root_.OAI.NumberTheory.EffectiveVojta.ManySortedModel.instLinearOrderZ _root_.OAI.NumberTheory.Transcendence.Arith.instCharZeroClosureAt _root_.OAI.NumberTheory.Transcendence.Deep.instPreservesLimitsOfShapeArrowLeftFunc_solutions _root_.OAI.NumberTheory.Transcendence.Deep.instPreservesLimitsOfShapeArrowRightFunc_solutions _root_.OAI.NumberTheory.Transcendence.GA.Piece.instNatCastDeg0 _root_.OAI.NumberTheory.Transcendence.GA.Piece.instOneDeg0 _root_.OAI.NumberTheory.Transcendence.GA.Piece.instPowDeg0Nat _root_.OAI.NumberTheory.Transcendence.PrelogSh.instPowOverNat
attribute [-simp] _root_.AlgebraicGeometry.Scheme.IdealSheafData.comap_mul _root_.AlgebraicGeometry.Scheme.IdealSheafData.comap_pow _root_.AlgebraicGeometry.Scheme.IdealSheafData.comap_prod _root_.DualNumber.fst_self_algebraMap _root_.DualNumber.snd_self_algebraMap _root_.Finsupp.degree_sumElim _root_.OAI.NumberTheory.Transcendence.Cx.Semi.len_mk
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

/-!
# Parameter choices

From glued data at height `H` with digit width `H/K`, we set up the scale of the
obstruction at a slightly larger height `height = 4 C H`.

We interpose `R = exp exp K` (controls dimension and log norms), and use a very large
power of two `Q` and channel count `n = Q²`. The resulting hierarchy is roughly

`C ≪ K ≪ R ≪ n ≤ size ≪ H`.

In particular there is room for all the simulation primes, with log sizes on a very
small but controlled scale relative to `height`.
-/

section
noncomputable section

namespace OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement

open Real (exp)

variable (g : JetAgreement)

theorem ec26791_1964_1_5 :
    ∀ (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement), And (@LT.lt.{0} Real Real.instLT (@OfNat.ofNat.{0} Real (nat_lit 0) (@Zero.toOfNat0.{0} Real Real.instZero)) (Real.exp (OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement.K g))) (@Eq.{1} Real (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.false (Real.exp (OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement.K g))) (OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement.K g)) :=
  fun (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Rules.exp_false (OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement.K g)

theorem ec26791_1964_1_8 :
    ∀ (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement), And (@LT.lt.{0} Real Real.instLT (@OfNat.ofNat.{0} Real (nat_lit 0) (@Zero.toOfNat0.{0} Real Real.instZero)) (Real.exp (ec26791_1964_1_2 g))) (@Eq.{1} Real (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.false (Real.exp (ec26791_1964_1_2 g))) (ec26791_1964_1_2 g)) :=
  fun (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Rules.exp_false (ec26791_1964_1_2 g)

theorem ec26791_1964_1_79 :
    ∀ (d : Nat) (x : Real) (t : OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 40000000004) d), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 40000000004) ec26791_1964_1_13 ec26791_1964_1_71 (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 40000000004) d) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 40000000004) d x t) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 40000000004) ec26791_1964_1_13 ec26791_1964_1_71) x (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.pos ec26791_1964_1_13 d) :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.atomP (nat_lit 40000000004) ec26791_1964_1_13 ec26791_1964_1_71

theorem ec26791_1964_1_80 :
    ∀ (d : Nat) (x : Real) (t : OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 40000000004) d), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 40000000004) ec26791_1964_1_13 ec26791_1964_1_71 (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 40000000004) d) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 40000000004) d x t) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 40000000004) ec26791_1964_1_13 ec26791_1964_1_71) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg x) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.neg ec26791_1964_1_13 d) :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.atomM (nat_lit 40000000004) ec26791_1964_1_13 ec26791_1964_1_71

@[reducible] noncomputable def ec26791_2035_1_39 :
    Nat → Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.neg ec26791_2035_1_21

@[reducible] noncomputable def ec26791_2035_1_44 :
    Nat → Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.pos ec26791_2035_1_21

@[reducible] noncomputable def ec26791_2035_1_56 :
    Nat :=
  ec26791_2035_1_44 (nat_lit 1)

@[reducible] noncomputable def ec26791_2035_1_57 :
    Nat :=
  ec26791_2035_1_39 (nat_lit 1)

@[reducible] noncomputable def ec26791_2035_1_61 :
    Nat → Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.neg ec26791_2035_1_55

@[reducible] noncomputable def ec26791_2035_1_62 :
    Nat → Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.neg ec26791_2035_1_54

@[reducible] noncomputable def ec26791_2035_1_63 :
    Nat → Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.neg ec26791_2035_1_58

@[reducible] noncomputable def ec26791_2035_1_66 :
    Nat → Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.pos ec26791_2035_1_58

@[reducible] noncomputable def ec26791_2035_1_67 :
    Nat → Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.pos ec26791_2035_1_51

@[reducible] noncomputable def ec26791_2035_1_70 :
    Nat → Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.pos ec26791_2035_1_48

@[reducible] noncomputable def ec26791_2035_1_71 :
    Nat → Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.pos ec26791_2035_1_49

@[reducible] noncomputable def ec26791_2035_1_72 :
    Nat → Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.neg ec26791_2035_1_48

@[reducible] noncomputable def ec26791_2035_1_73 :
    Nat → Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.pos ec26791_2035_1_54

@[reducible] noncomputable def ec26791_2035_1_74 :
    Nat → Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.neg ec26791_2035_1_50

@[reducible] noncomputable def ec26791_2035_1_76 :
    Nat → Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.neg ec26791_2035_1_53

@[reducible] noncomputable def ec26791_2035_1_78 :
    Nat → Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.pos ec26791_2035_1_53

@[reducible] noncomputable def ec26791_2035_1_79 :
    Nat → Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.pos ec26791_2035_1_50

@[reducible] noncomputable def ec26791_2035_1_82 :
    Nat → Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.neg ec26791_2035_1_51

@[reducible] noncomputable def ec26791_2035_1_83 :
    Nat → Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.pos ec26791_2035_1_55

@[reducible] noncomputable def ec26791_2035_1_84 :
    Nat → Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.neg ec26791_2035_1_49

theorem ec26791_2035_1_85 :
    ∀ (s : OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 9012) ec26791_2035_1_58) (d : Nat) (x : Real) (t : OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 9012) d), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 9012) ec26791_2035_1_58 s (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 9012) d) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 9012) d x t) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 9012) ec26791_2035_1_58 s) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg x) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.neg ec26791_2035_1_58 d) :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.atomM (nat_lit 9012) ec26791_2035_1_58

@[reducible] noncomputable def ec26791_2035_1_86 :
    Nat :=
  ec26791_2035_1_62 (nat_lit 1)

theorem ec26791_2035_1_87 :
    ∀ (s : OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 18044) ec26791_2035_1_48) (d : Nat) (x : Real) (t : OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 18044) d), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 18044) ec26791_2035_1_48 s (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 18044) d) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 18044) d x t) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 18044) ec26791_2035_1_48 s) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg x) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.neg ec26791_2035_1_48 d) :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.atomM (nat_lit 18044) ec26791_2035_1_48

theorem ec26791_2035_1_89 :
    ∀ (s : OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 18044) ec26791_2035_1_48) (d : Nat) (x : Real) (t : OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 18044) d), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 18044) ec26791_2035_1_48 s (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 18044) d) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 18044) d x t) → @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 18044) ec26791_2035_1_48 s d t :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.tail (nat_lit 18044) ec26791_2035_1_48

@[reducible] noncomputable def ec26791_2035_1_90 :
    Nat :=
  Nat.mul (nat_lit 10000000000) ec26791_2035_1_57

@[reducible] noncomputable def ec26791_2035_1_91 :
    Nat :=
  Nat.add (nat_lit 0) ec26791_2035_1_56

theorem ec26791_2035_1_92 :
    ∀ (s : OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 18044) ec26791_2035_1_48) (d : Nat) (x : Real) (t : OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 18044) d), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 18044) ec26791_2035_1_48 s (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 18044) d) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 18044) d x t) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 18044) ec26791_2035_1_48 s) x (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.pos ec26791_2035_1_48 d) :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.atomP (nat_lit 18044) ec26791_2035_1_48

@[reducible] noncomputable def ec26791_2035_1_94 :
    Nat :=
  ec26791_2035_1_76 (nat_lit 1)

@[reducible] noncomputable def ec26791_2035_1_95 :
    Nat :=
  ec26791_2035_1_66 (nat_lit 1)

theorem ec26791_2035_1_96 :
    ∀ (s : OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 9012) ec26791_2035_1_58) (d : Nat) (x : Real) (t : OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 9012) d), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 9012) ec26791_2035_1_58 s (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 9012) d) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 9012) d x t) → @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 9012) ec26791_2035_1_58 s d t :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.tail (nat_lit 9012) ec26791_2035_1_58

@[reducible] noncomputable def ec26791_2035_1_97 :
    Nat :=
  ec26791_2035_1_44 ec26791_2035_1_3

@[reducible] noncomputable def ec26791_2035_1_98 :
    Nat :=
  ec26791_2035_1_63 (nat_lit 1)

theorem ec26791_2035_1_99 :
    ∀ (s : OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 18044) ec26791_2035_1_48), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 18044) ec26791_2035_1_48 s ec26791_2035_1_48 s :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.full (nat_lit 18044) ec26791_2035_1_48

@[reducible] noncomputable def ec26791_2035_1_100 :
    Nat :=
  ec26791_2035_1_71 (nat_lit 1)

@[reducible] noncomputable def ec26791_2035_1_101 :
    Nat :=
  ec26791_2035_1_67 (nat_lit 1)

theorem ec26791_2035_1_103 :
    ∀ (s : OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 9012) ec26791_2035_1_58) (d : Nat) (x : Real) (t : OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 9012) d), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 9012) ec26791_2035_1_58 s (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 9012) d) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 9012) d x t) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 9012) ec26791_2035_1_58 s) x (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.pos ec26791_2035_1_58 d) :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.atomP (nat_lit 9012) ec26791_2035_1_58

@[reducible] noncomputable def ec26791_2035_1_104 :
    Nat :=
  ec26791_2035_1_83 (nat_lit 1)

@[reducible] noncomputable def ec26791_2035_1_106 :
    Nat :=
  ec26791_2035_1_84 (nat_lit 1)

@[reducible] noncomputable def ec26791_2035_1_107 :
    Nat :=
  ec26791_2035_1_78 (nat_lit 1)

theorem ec26791_2035_1_108 :
    ∀ (slots : OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 9012) ec26791_2035_1_58) (k : Nat) (x y : Real) (kx ky : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 9012) ec26791_2035_1_58 slots) x kx → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 9012) ec26791_2035_1_58 slots) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg y) ky → ∀ (n : Nat), @Eq.{1} Bool (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.check (nat_lit 9012) ec26791_2035_1_58 (Nat.add k (Nat.mul (Nat.succ n) (Nat.add ky kx)))) Bool.true → ∀ (s : Bool), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 9012) ec26791_2035_1_58 slots) k s → @LE.le.{0} Real Real.instLE x y :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.concludeLE (nat_lit 9012) ec26791_2035_1_58

@[reducible] noncomputable def ec26791_2035_1_109 :
    Nat :=
  ec26791_2035_1_70 (nat_lit 1)

@[reducible] noncomputable def ec26791_2035_1_110 :
    Nat :=
  ec26791_2035_1_74 (nat_lit 1)

@[reducible] noncomputable def ec26791_2035_1_111 :
    Nat :=
  ec26791_2035_1_72 (nat_lit 1)

@[reducible] noncomputable def ec26791_2035_1_112 :
    Nat :=
  ec26791_2035_1_79 (nat_lit 1)

theorem ec26791_2035_1_113 :
    ∀ (s : OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 9012) ec26791_2035_1_58), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 9012) ec26791_2035_1_58 s ec26791_2035_1_58 s :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.full (nat_lit 9012) ec26791_2035_1_58

@[reducible] noncomputable def ec26791_2035_1_114 :
    Nat :=
  ec26791_2035_1_82 (nat_lit 1)

@[reducible] noncomputable def ec26791_2035_1_115 :
    Nat :=
  ec26791_2035_1_73 (nat_lit 1)

@[reducible] noncomputable def ec26791_2035_1_116 :
    Nat :=
  ec26791_2035_1_61 (nat_lit 1)

@[reducible] noncomputable def ec26791_2035_1_117 :
    Nat → Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.pos ec26791_2035_1_102

@[reducible] noncomputable def ec26791_2035_1_118 :
    Nat → Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.neg ec26791_2035_1_102

@[reducible] noncomputable def ec26791_2035_1_119 :
    Nat → Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.neg ec26791_2035_1_88

@[reducible] noncomputable def ec26791_2035_1_120 :
    Nat → Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.pos ec26791_2035_1_88

@[reducible] noncomputable def ec26791_2035_1_121 :
    Nat :=
  ec26791_2035_1_66 ec26791_2035_1_11

@[reducible] noncomputable def ec26791_2035_1_123 :
    Nat :=
  Nat.mul (nat_lit 53125) ec26791_2035_1_86

@[reducible] noncomputable def ec26791_2035_1_124 :
    Nat :=
  ec26791_2035_1_70 ec26791_2035_1_4

@[reducible] noncomputable def ec26791_2035_1_125 :
    Nat :=
  ec26791_2035_1_117 (nat_lit 1)

@[reducible] noncomputable def ec26791_2035_1_126 :
    Nat :=
  Nat.mul (nat_lit 595) ec26791_2035_1_101

@[reducible] noncomputable def ec26791_2035_1_127 :
    Nat :=
  ec26791_2035_1_83 ec26791_2035_1_0

@[reducible] noncomputable def ec26791_2035_1_128 :
    Nat :=
  Nat.mul (nat_lit 2125) ec26791_2035_1_116

@[reducible] noncomputable def ec26791_2035_1_130 :
    Nat :=
  ec26791_2035_1_118 (nat_lit 1)

@[reducible] noncomputable def ec26791_2035_1_132 :
    Nat :=
  ec26791_2035_1_119 (nat_lit 1)

@[reducible] noncomputable def ec26791_2035_1_134 :
    Nat :=
  Nat.mul (nat_lit 4255) ec26791_2035_1_115

@[reducible] noncomputable def ec26791_2035_1_136 :
    Nat :=
  ec26791_2035_1_72 ec26791_2035_1_4

@[reducible] noncomputable def ec26791_2035_1_137 :
    Nat :=
  ec26791_2035_1_71 ec26791_2035_1_2

@[reducible] noncomputable def ec26791_2035_1_140 :
    Nat :=
  ec26791_2035_1_63 ec26791_2035_1_11

@[reducible] noncomputable def ec26791_2035_1_141 :
    Nat :=
  Nat.add (nat_lit 0) ec26791_2035_1_115

@[reducible] noncomputable def ec26791_2035_1_143 :
    Nat :=
  Nat.mul (nat_lit 2125) ec26791_2035_1_95

@[reducible] noncomputable def ec26791_2035_1_144 :
    Nat :=
  Nat.mul (nat_lit 4255) ec26791_2035_1_111

@[reducible] noncomputable def ec26791_2035_1_145 :
    Nat :=
  ec26791_2035_1_73 ec26791_2035_1_5

@[reducible] noncomputable def ec26791_2035_1_146 :
    Nat :=
  ec26791_2035_1_79 ec26791_2035_1_13

@[reducible] noncomputable def ec26791_2035_1_150 :
    Nat :=
  ec26791_2035_1_82 ec26791_2035_1_9

@[reducible] noncomputable def ec26791_2035_1_151 :
    Nat :=
  ec26791_2035_1_78 ec26791_2035_1_6

@[reducible] noncomputable def ec26791_2035_1_152 :
    Nat :=
  ec26791_2035_1_61 ec26791_2035_1_0

@[reducible] noncomputable def ec26791_2035_1_153 :
    Nat :=
  ec26791_2035_1_74 ec26791_2035_1_13

@[reducible] noncomputable def ec26791_2035_1_155 :
    Nat :=
  ec26791_2035_1_76 ec26791_2035_1_6

@[reducible] noncomputable def ec26791_2035_1_156 :
    Nat :=
  Nat.mul (nat_lit 4255) ec26791_2035_1_109

@[reducible] noncomputable def ec26791_2035_1_157 :
    Nat :=
  Nat.mul (nat_lit 297) ec26791_2035_1_106

@[reducible] noncomputable def ec26791_2035_1_158 :
    Nat :=
  ec26791_2035_1_120 (nat_lit 1)

@[reducible] noncomputable def ec26791_2035_1_159 :
    Nat :=
  ec26791_2035_1_84 ec26791_2035_1_2

@[reducible] noncomputable def ec26791_2035_1_160 :
    Nat :=
  ec26791_2035_1_67 ec26791_2035_1_9

@[reducible] noncomputable def ec26791_2035_1_161 :
    Nat :=
  Nat.mul (nat_lit 2125) ec26791_2035_1_98

@[reducible] noncomputable def ec26791_2035_1_162 :
    Nat :=
  ec26791_2035_1_62 ec26791_2035_1_5

@[reducible] noncomputable def ec26791_2035_1_166 :
    Nat :=
  Nat.mul (Nat.succ (nat_lit 9999999999)) ec26791_2035_1_91

theorem ec26791_2035_1_167 :
    ∀ (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement), And (@LT.lt.{0} Real Real.instLT (@OfNat.ofNat.{0} Real (nat_lit 0) (@Zero.toOfNat0.{0} Real Real.instZero)) (OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement.K g) → @LT.lt.{0} Real Real.instLT (@OfNat.ofNat.{0} Real (nat_lit 0) (@Zero.toOfNat0.{0} Real Real.instZero)) (@HPow.hPow.{0, 0, 0} Real Nat Real (@instHPow.{0, 0} Real Nat (@NPow.toPow.{0} Real (@Monoid.toNPow.{0} Real Real.instMonoid))) (OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement.K g) ec26791_2035_1_30)) (And (@Eq.{1} Real (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.true (@HPow.hPow.{0, 0, 0} Real Nat Real (@instHPow.{0, 0} Real Nat (@NPow.toPow.{0} Real (@Monoid.toNPow.{0} Real Real.instMonoid))) (OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement.K g) ec26791_2035_1_30)) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale ec26791_2035_1_30 (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.true (OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement.K g)))) (@LE.le.{0} Real Real.instLE (@OfNat.ofNat.{0} Real (nat_lit 0) (@Zero.toOfNat0.{0} Real Real.instZero)) (OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement.K g) → @LE.le.{0} Real Real.instLE (OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement.K g) (@OfNat.ofNat.{0} Real (nat_lit 0) (@Zero.toOfNat0.{0} Real Real.instZero)) → @Eq.{1} Real (@HPow.hPow.{0, 0, 0} Real Nat Real (@instHPow.{0, 0} Real Nat (@NPow.toPow.{0} Real (@Monoid.toNPow.{0} Real Real.instMonoid))) (OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement.K g) ec26791_2035_1_30) (@OfNat.ofNat.{0} Real (nat_lit 0) (@Zero.toOfNat0.{0} Real Real.instZero)))) :=
  fun (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) ↦ (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.npowLit Bool.true (OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement.K g) ec26791_2035_1_30 (@Eq.refl.{1} Bool Bool.true)).2

@[reducible] noncomputable def ec26791_2035_1_168 :
    Nat :=
  ec26791_2035_1_61 ec26791_2035_1_25

@[reducible] noncomputable def ec26791_2035_1_169 :
    Nat :=
  ec26791_2035_1_84 ec26791_2035_1_20

@[reducible] noncomputable def ec26791_2035_1_170 :
    Nat :=
  Nat.mul (nat_lit 594) ec26791_2035_1_153

@[reducible] noncomputable def ec26791_2035_1_171 :
    Nat :=
  ec26791_2035_1_63 ec26791_2035_1_31

@[reducible] noncomputable def ec26791_2035_1_172 :
    Nat :=
  ec26791_2035_1_74 ec26791_2035_1_24

@[reducible] noncomputable def ec26791_2035_1_173 :
    Nat :=
  ec26791_2035_1_71 ec26791_2035_1_20

@[reducible] noncomputable def ec26791_2035_1_174 :
    Nat :=
  ec26791_2035_1_62 ec26791_2035_1_29

@[reducible] noncomputable def ec26791_2035_1_175 :
    Nat :=
  ec26791_2035_1_66 ec26791_2035_1_31

@[reducible] noncomputable def ec26791_2035_1_176 :
    Nat :=
  ec26791_2035_1_82 ec26791_2035_1_28

@[reducible] noncomputable def ec26791_2035_1_177 :
    Nat :=
  Nat.mul (nat_lit 16) ec26791_2035_1_145

@[reducible] noncomputable def ec26791_2035_1_178 :
    Nat :=
  ec26791_2035_1_73 ec26791_2035_1_29

@[reducible] noncomputable def ec26791_2035_1_179 :
    Nat :=
  Nat.mul (nat_lit 1485) ec26791_2035_1_130

@[reducible] noncomputable def ec26791_2035_1_180 :
    Nat :=
  ec26791_2035_1_79 ec26791_2035_1_24

@[reducible] noncomputable def ec26791_2035_1_181 :
    Nat :=
  ec26791_2035_1_78 ec26791_2035_1_33

@[reducible] noncomputable def ec26791_2035_1_182 :
    Nat :=
  Nat.mul (nat_lit 595) ec26791_2035_1_151

@[reducible] noncomputable def ec26791_2035_1_183 :
    Nat :=
  ec26791_2035_1_67 ec26791_2035_1_28

@[reducible] noncomputable def ec26791_2035_1_184 :
    Nat :=
  ec26791_2035_1_72 ec26791_2035_1_23

@[reducible] noncomputable def ec26791_2035_1_185 :
    Nat :=
  ec26791_2035_1_83 ec26791_2035_1_25

@[reducible] noncomputable def ec26791_2035_1_186 :
    Nat :=
  Nat.mul (nat_lit 2975) ec26791_2035_1_158

@[reducible] noncomputable def ec26791_2035_1_187 :
    Nat :=
  ec26791_2035_1_76 ec26791_2035_1_33

@[reducible] noncomputable def ec26791_2035_1_188 :
    Nat :=
  ec26791_2035_1_118 ec26791_2035_1_12

@[reducible] noncomputable def ec26791_2035_1_189 :
    Nat :=
  Nat.mul (nat_lit 64) ec26791_2035_1_140

@[reducible] noncomputable def ec26791_2035_1_190 :
    Nat :=
  Nat.mul (nat_lit 128) ec26791_2035_1_136

@[reducible] noncomputable def ec26791_2035_1_191 :
    Nat :=
  ec26791_2035_1_119 ec26791_2035_1_7

@[reducible] noncomputable def ec26791_2035_1_192 :
    Nat :=
  ec26791_2035_1_120 ec26791_2035_1_7

@[reducible] noncomputable def ec26791_2035_1_193 :
    Nat :=
  ec26791_2035_1_70 ec26791_2035_1_23

@[reducible] noncomputable def ec26791_2035_1_194 :
    Nat :=
  ec26791_2035_1_117 ec26791_2035_1_12

@[reducible] noncomputable def ec26791_2035_1_195 :
    Nat :=
  Nat.mul (Nat.succ (nat_lit 6731919)) ec26791_2035_1_141

@[reducible] noncomputable def ec26791_2035_1_196 :
    Nat :=
  Nat.mul (nat_lit 100) ec26791_2035_1_168

@[reducible] noncomputable def ec26791_2035_1_197 :
    Nat :=
  ec26791_2035_1_120 ec26791_2035_1_32

@[reducible] noncomputable def ec26791_2035_1_198 :
    Nat :=
  ec26791_2035_1_118 ec26791_2035_1_27

@[reducible] noncomputable def ec26791_2035_1_199 :
    Nat :=
  Nat.mul (nat_lit 128) ec26791_2035_1_173

@[reducible] noncomputable def ec26791_2035_1_200 :
    Nat :=
  Nat.mul (nat_lit 256) ec26791_2035_1_176

@[reducible] noncomputable def ec26791_2035_1_201 :
    Nat :=
  Nat.mul (nat_lit 256) ec26791_2035_1_187

@[reducible] noncomputable def ec26791_2035_1_202 :
    Nat :=
  Nat.mul (nat_lit 10) ec26791_2035_1_169

@[reducible] noncomputable def ec26791_2035_1_203 :
    Nat :=
  Nat.mul (nat_lit 64) ec26791_2035_1_175

@[reducible] noncomputable def ec26791_2035_1_204 :
    Nat :=
  ec26791_2035_1_119 ec26791_2035_1_32

@[reducible] noncomputable def ec26791_2035_1_205 :
    Nat :=
  Nat.mul (nat_lit 10) ec26791_2035_1_183

@[reducible] noncomputable def ec26791_2035_1_206 :
    Nat :=
  ec26791_2035_1_117 ec26791_2035_1_27

@[reducible] noncomputable def ec26791_2035_1_207 :
    Nat :=
  Nat.mul (nat_lit 128) ec26791_2035_1_184

@[reducible] noncomputable def ec26791_2035_1_208 :
    Nat :=
  Nat.mul (nat_lit 256) ec26791_2035_1_180

@[reducible] noncomputable def ec26791_2035_1_209 :
    Nat :=
  Nat.mul (nat_lit 64) ec26791_2035_1_185

@[reducible] noncomputable def ec26791_2035_1_210 :
    Nat :=
  Nat.mul (nat_lit 128) ec26791_2035_1_174

@[reducible] noncomputable def ec26791_2035_1_211 :
    Nat :=
  ec26791_2035_1_118 ec26791_2035_1_52

@[reducible] noncomputable def ec26791_2035_1_212 :
    Nat :=
  Nat.mul (nat_lit 10) ec26791_2035_1_198

@[reducible] noncomputable def ec26791_2035_1_213 :
    Nat :=
  Nat.mul (nat_lit 10) ec26791_2035_1_197

@[reducible] noncomputable def ec26791_2035_1_214 :
    Nat :=
  ec26791_2035_1_117 ec26791_2035_1_52

@[reducible] noncomputable def ec26791_2035_1_215 :
    Nat :=
  ec26791_2035_1_120 ec26791_2035_1_60

@[reducible] noncomputable def ec26791_2035_1_216 :
    Nat :=
  ec26791_2035_1_119 ec26791_2035_1_60

@[reducible] noncomputable def ec26791_2035_1_217 :
    Nat :=
  Nat.mul (nat_lit 64) ec26791_2035_1_214

@[reducible] noncomputable def ec26791_2035_1_218 :
    Nat :=
  Nat.mul (nat_lit 128) ec26791_2035_1_216

@[reducible] noncomputable def ec26791_2035_1_221 :
    Nat :=
  Nat.add ec26791_2035_1_90 ec26791_2035_1_97

@[reducible] noncomputable def ec26791_2035_1_227 :
    Nat :=
  Nat.add ec26791_2035_1_155 ec26791_2035_1_107

@[reducible] noncomputable def ec26791_2035_1_230 :
    Nat :=
  Nat.add ec26791_2035_1_110 ec26791_2035_1_146

@[reducible] noncomputable def ec26791_2035_1_232 :
    Nat :=
  Nat.mul (Nat.succ (nat_lit 594)) ec26791_2035_1_227

@[reducible] noncomputable def ec26791_2035_1_233 :
    Nat :=
  Nat.mul (Nat.succ (nat_lit 593)) ec26791_2035_1_230

@[reducible] noncomputable def ec26791_2035_1_234 :
    Nat :=
  Nat.add ec26791_2035_1_136 ec26791_2035_1_193

@[reducible] noncomputable def ec26791_2035_1_235 :
    Nat :=
  Nat.add ec26791_2035_1_162 ec26791_2035_1_178

@[reducible] noncomputable def ec26791_2035_1_236 :
    Nat :=
  Nat.add ec26791_2035_1_190 ec26791_2035_1_156

@[reducible] noncomputable def ec26791_2035_1_237 :
    Nat :=
  Nat.add ec26791_2035_1_123 ec26791_2035_1_177

@[reducible] noncomputable def ec26791_2035_1_238 :
    Nat :=
  Nat.add ec26791_2035_1_184 ec26791_2035_1_124

@[reducible] noncomputable def ec26791_2035_1_239 :
    Nat :=
  Nat.add ec26791_2035_1_171 ec26791_2035_1_121

@[reducible] noncomputable def ec26791_2035_1_240 :
    Nat :=
  Nat.add ec26791_2035_1_161 ec26791_2035_1_203

@[reducible] noncomputable def ec26791_2035_1_241 :
    Nat :=
  Nat.add ec26791_2035_1_207 ec26791_2035_1_156

@[reducible] noncomputable def ec26791_2035_1_242 :
    Nat :=
  Nat.add ec26791_2035_1_204 ec26791_2035_1_158

@[reducible] noncomputable def ec26791_2035_1_243 :
    Nat :=
  Nat.add ec26791_2035_1_196 ec26791_2035_1_127

@[reducible] noncomputable def ec26791_2035_1_244 :
    Nat :=
  Nat.add ec26791_2035_1_128 ec26791_2035_1_209

@[reducible] noncomputable def ec26791_2035_1_245 :
    Nat :=
  Nat.add ec26791_2035_1_157 ec26791_2035_1_199

@[reducible] noncomputable def ec26791_2035_1_246 :
    Nat :=
  Nat.add ec26791_2035_1_200 ec26791_2035_1_126

@[reducible] noncomputable def ec26791_2035_1_247 :
    Nat :=
  Nat.add ec26791_2035_1_130 ec26791_2035_1_206

@[reducible] noncomputable def ec26791_2035_1_248 :
    Nat :=
  Nat.add ec26791_2035_1_150 ec26791_2035_1_205

@[reducible] noncomputable def ec26791_2035_1_249 :
    Nat :=
  Nat.add ec26791_2035_1_202 ec26791_2035_1_137

@[reducible] noncomputable def ec26791_2035_1_250 :
    Nat :=
  Nat.add ec26791_2035_1_210 ec26791_2035_1_134

@[reducible] noncomputable def ec26791_2035_1_251 :
    Nat :=
  ec26791_2035_1_1 ec26791_2035_1_234

@[reducible] noncomputable def ec26791_2035_1_252 :
    Nat :=
  ec26791_2035_1_10 ec26791_2035_1_239

@[reducible] noncomputable def ec26791_2035_1_253 :
    Nat :=
  ec26791_2035_1_1 ec26791_2035_1_237

@[reducible] noncomputable def ec26791_2035_1_254 :
    Nat :=
  ec26791_2035_1_1 ec26791_2035_1_238

@[reducible] noncomputable def ec26791_2035_1_255 :
    Nat :=
  Nat.mul (Nat.succ (nat_lit 2047)) ec26791_2035_1_235

@[reducible] noncomputable def ec26791_2035_1_256 :
    Nat :=
  Nat.add ec26791_2035_1_170 ec26791_2035_1_208

@[reducible] noncomputable def ec26791_2035_1_258 :
    Nat :=
  Nat.add ec26791_2035_1_201 ec26791_2035_1_182

@[reducible] noncomputable def ec26791_2035_1_259 :
    Nat :=
  Nat.mul (Nat.succ (nat_lit 99)) ec26791_2035_1_244

@[reducible] noncomputable def ec26791_2035_1_260 :
    Nat :=
  ec26791_2035_1_10 ec26791_2035_1_243

@[reducible] noncomputable def ec26791_2035_1_261 :
    Nat :=
  ec26791_2035_1_8 ec26791_2035_1_245

@[reducible] noncomputable def ec26791_2035_1_262 :
    Nat :=
  ec26791_2035_1_1 ec26791_2035_1_249

@[reducible] noncomputable def ec26791_2035_1_263 :
    Nat :=
  Nat.mul (Nat.succ (nat_lit 15)) ec26791_2035_1_250

@[reducible] noncomputable def ec26791_2035_1_264 :
    Nat :=
  ec26791_2035_1_8 ec26791_2035_1_246

@[reducible] noncomputable def ec26791_2035_1_265 :
    Nat :=
  Nat.mul (Nat.succ (nat_lit 255)) ec26791_2035_1_248

@[reducible] noncomputable def ec26791_2035_1_266 :
    Nat :=
  Nat.mul (Nat.succ (nat_lit 639)) ec26791_2035_1_247

@[reducible] noncomputable def ec26791_2035_1_267 :
    Nat :=
  Nat.mul (Nat.succ (nat_lit 1279)) ec26791_2035_1_242

@[reducible] noncomputable def ec26791_2035_1_273 :
    Nat :=
  Nat.add ec26791_2035_1_179 ec26791_2035_1_217

@[reducible] noncomputable def ec26791_2035_1_274 :
    Nat :=
  Nat.add ec26791_2035_1_218 ec26791_2035_1_186

@[reducible] noncomputable def ec26791_2035_1_275 :
    Nat :=
  Nat.add ec26791_2035_1_212 ec26791_2035_1_211

@[reducible] noncomputable def ec26791_2035_1_276 :
    Nat :=
  Nat.add ec26791_2035_1_213 ec26791_2035_1_215

theorem ec26791_2035_1_284 :
    ∀ (d : Nat) (x : Real) (t : OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 35064) d), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 35064) ec26791_2035_1_51 ec26791_2035_1_269 (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 35064) d) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 35064) d x t) → @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 35064) ec26791_2035_1_51 ec26791_2035_1_269 d t :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.tail (nat_lit 35064) ec26791_2035_1_51 ec26791_2035_1_269

theorem ec26791_2035_1_285 :
    ∀ (d : Nat) (x : Real) (t : OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 35064) d), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 35064) ec26791_2035_1_51 ec26791_2035_1_269 (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 35064) d) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 35064) d x t) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 35064) ec26791_2035_1_51 ec26791_2035_1_269) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg x) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.neg ec26791_2035_1_51 d) :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.atomM (nat_lit 35064) ec26791_2035_1_51 ec26791_2035_1_269

theorem ec26791_2035_1_287 :
    ∀ (d : Nat) (x : Real) (t : OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 35064) d), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 35064) ec26791_2035_1_51 ec26791_2035_1_269 (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 35064) d) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 35064) d x t) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 35064) ec26791_2035_1_51 ec26791_2035_1_269) x (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.pos ec26791_2035_1_51 d) :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.atomP (nat_lit 35064) ec26791_2035_1_51 ec26791_2035_1_269

theorem ec26791_2035_1_288 :
    ∀ (d : Nat) (x : Real) (t : OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 17512) d), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 17512) ec26791_2035_1_49 ec26791_2035_1_268 (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 17512) d) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 17512) d x t) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 17512) ec26791_2035_1_49 ec26791_2035_1_268) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg x) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.neg ec26791_2035_1_49 d) :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.atomM (nat_lit 17512) ec26791_2035_1_49 ec26791_2035_1_268

theorem ec26791_2035_1_289 :
    @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 17512) ec26791_2035_1_49 ec26791_2035_1_268 ec26791_2035_1_49 ec26791_2035_1_268 :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.full (nat_lit 17512) ec26791_2035_1_49 ec26791_2035_1_268

theorem ec26791_2035_1_290 :
    ∀ (d : Nat) (x : Real) (t : OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 17512) d), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 17512) ec26791_2035_1_49 ec26791_2035_1_268 (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 17512) d) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 17512) d x t) → @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 17512) ec26791_2035_1_49 ec26791_2035_1_268 d t :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.tail (nat_lit 17512) ec26791_2035_1_49 ec26791_2035_1_268

theorem ec26791_2035_1_292 :
    ∀ (d : Nat) (x : Real) (t : OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 17512) d), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 17512) ec26791_2035_1_49 ec26791_2035_1_268 (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 17512) d) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 17512) d x t) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 17512) ec26791_2035_1_49 ec26791_2035_1_268) x (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.pos ec26791_2035_1_49 d) :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.atomP (nat_lit 17512) ec26791_2035_1_49 ec26791_2035_1_268

theorem ec26791_2035_1_293 :
    @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 35064) ec26791_2035_1_51 ec26791_2035_1_269 ec26791_2035_1_51 ec26791_2035_1_269 :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.full (nat_lit 35064) ec26791_2035_1_51 ec26791_2035_1_269

theorem ec26791_2035_1_295 :
    ∀ (x : Real) (k n : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word ec26791_2035_1_283 x k → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word ec26791_2035_1_283 (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale n x) (Nat.mul n k) :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.scaleP ec26791_2035_1_283

theorem ec26791_2035_1_296 :
    ∀ (x : Real) (k n : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word ec26791_2035_1_286 (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg x) k → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word ec26791_2035_1_286 (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale n x)) (Nat.mul n k) :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.scaleM ec26791_2035_1_286

theorem ec26791_2035_1_297 :
    ∀ (k : Nat) (s : Bool) (n : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass ec26791_2035_1_286 k s → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass ec26791_2035_1_286 (Nat.mul (Nat.succ n) k) s :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.mul ec26791_2035_1_286

theorem ec26791_2035_1_298 :
    ∀ (x : Real) (k n : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word ec26791_2035_1_286 x k → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word ec26791_2035_1_286 (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale n x) (Nat.mul n k) :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.scaleP ec26791_2035_1_286

theorem ec26791_2035_1_299 :
    ∀ (x : Real) (k n : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word ec26791_2035_1_283 (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg x) k → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word ec26791_2035_1_283 (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale n x)) (Nat.mul n k) :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.scaleM ec26791_2035_1_283

theorem ec26791_2035_1_300 :
    ∀ (k : Nat) (s : Bool) (n : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass ec26791_2035_1_283 k s → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass ec26791_2035_1_283 (Nat.mul (Nat.succ n) k) s :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.mul ec26791_2035_1_283

@[reducible] noncomputable def ec26791_2035_1_301 :
    Nat :=
  Nat.add ec26791_2035_1_195 ec26791_2035_1_255

@[reducible] noncomputable def ec26791_2035_1_308 :
    Nat :=
  Nat.add ec26791_2035_1_275 ec26791_2035_1_194

@[reducible] noncomputable def ec26791_2035_1_309 :
    Nat :=
  Nat.add ec26791_2035_1_191 ec26791_2035_1_276

@[reducible] noncomputable def ec26791_2035_1_310 :
    Nat :=
  ec26791_2035_1_1 ec26791_2035_1_309

@[reducible] noncomputable def ec26791_2035_1_311 :
    Nat :=
  ec26791_2035_1_10 ec26791_2035_1_308

theorem ec26791_2035_1_315 :
    ∀ (d : Nat) (x : Real) (t : OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 11572) d), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 11572) ec26791_2035_1_102 ec26791_2035_1_302 (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 11572) d) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 11572) d x t) → @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 11572) ec26791_2035_1_102 ec26791_2035_1_302 d t :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.tail (nat_lit 11572) ec26791_2035_1_102 ec26791_2035_1_302

theorem ec26791_2035_1_316 :
    @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 23164) ec26791_2035_1_88 ec26791_2035_1_303 ec26791_2035_1_88 ec26791_2035_1_303 :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.full (nat_lit 23164) ec26791_2035_1_88 ec26791_2035_1_303

theorem ec26791_2035_1_317 :
    ∀ (d : Nat) (x : Real) (t : OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 11572) d), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 11572) ec26791_2035_1_102 ec26791_2035_1_302 (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 11572) d) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 11572) d x t) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 11572) ec26791_2035_1_102 ec26791_2035_1_302) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg x) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.neg ec26791_2035_1_102 d) :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.atomM (nat_lit 11572) ec26791_2035_1_102 ec26791_2035_1_302

theorem ec26791_2035_1_319 :
    ∀ (d : Nat) (x : Real) (t : OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 23164) d), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 23164) ec26791_2035_1_88 ec26791_2035_1_303 (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 23164) d) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 23164) d x t) → @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 23164) ec26791_2035_1_88 ec26791_2035_1_303 d t :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.tail (nat_lit 23164) ec26791_2035_1_88 ec26791_2035_1_303

theorem ec26791_2035_1_321 :
    @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 11572) ec26791_2035_1_102 ec26791_2035_1_302 ec26791_2035_1_102 ec26791_2035_1_302 :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.full (nat_lit 11572) ec26791_2035_1_102 ec26791_2035_1_302

theorem ec26791_2035_1_322 :
    ∀ (d : Nat) (x : Real) (t : OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 23164) d), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 23164) ec26791_2035_1_88 ec26791_2035_1_303 (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 23164) d) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 23164) d x t) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 23164) ec26791_2035_1_88 ec26791_2035_1_303) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg x) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.neg ec26791_2035_1_88 d) :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.atomM (nat_lit 23164) ec26791_2035_1_88 ec26791_2035_1_303

theorem ec26791_2035_1_323 :
    ∀ (d : Nat) (x : Real) (t : OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 23164) d), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 23164) ec26791_2035_1_88 ec26791_2035_1_303 (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 23164) d) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 23164) d x t) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 23164) ec26791_2035_1_88 ec26791_2035_1_303) x (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.pos ec26791_2035_1_88 d) :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.atomP (nat_lit 23164) ec26791_2035_1_88 ec26791_2035_1_303

theorem ec26791_2035_1_324 :
    ∀ (d : Nat) (x : Real) (t : OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 11572) d), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 11572) ec26791_2035_1_102 ec26791_2035_1_302 (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 11572) d) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 11572) d x t) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 11572) ec26791_2035_1_102 ec26791_2035_1_302) x (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.pos ec26791_2035_1_102 d) :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.atomP (nat_lit 11572) ec26791_2035_1_102 ec26791_2035_1_302

theorem ec26791_2035_1_325 :
    ∀ (x : Real) (k n : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word ec26791_2035_1_318 (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg x) k → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word ec26791_2035_1_318 (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale n x)) (Nat.mul n k) :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.scaleM ec26791_2035_1_318

theorem ec26791_2035_1_326 :
    ∀ (x : Real) (k n : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word ec26791_2035_1_320 x k → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word ec26791_2035_1_320 (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale n x) (Nat.mul n k) :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.scaleP ec26791_2035_1_320

theorem ec26791_2035_1_327 :
    ∀ (k l : Nat) (s t : Bool), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass ec26791_2035_1_320 k s → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass ec26791_2035_1_320 l t → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass ec26791_2035_1_320 (Nat.add k l) (Bool.or s t) :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.sum ec26791_2035_1_320

theorem ec26791_2035_1_328 :
    ∀ (k : Nat) (s : Bool) (n : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass ec26791_2035_1_320 k s → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass ec26791_2035_1_320 (Nat.mul (Nat.succ n) k) s :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.mul ec26791_2035_1_320

theorem ec26791_2035_1_329 :
    ∀ (k : Nat) (s : Bool) (n : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass ec26791_2035_1_318 k s → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass ec26791_2035_1_318 (Nat.mul (Nat.succ n) k) s :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.mul ec26791_2035_1_318

@[reducible] noncomputable def ec26791_2035_1_330 :
    Nat :=
  Nat.add ec26791_2035_1_240 ec26791_2035_1_252

theorem ec26791_2035_1_331 :
    ∀ (x : Real) (k n : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word ec26791_2035_1_320 (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg x) k → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word ec26791_2035_1_320 (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale n x)) (Nat.mul n k) :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.scaleM ec26791_2035_1_320

theorem ec26791_2035_1_332 :
    ∀ (k l : Nat) (s t : Bool), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass ec26791_2035_1_318 k s → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass ec26791_2035_1_318 l t → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass ec26791_2035_1_318 (Nat.add k l) (Bool.or s t) :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.sum ec26791_2035_1_318

theorem ec26791_2035_1_333 :
    ∀ (x y : Real) (k l : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word ec26791_2035_1_320 (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg x) k → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word ec26791_2035_1_320 y l → @LE.le.{0} Real Real.instLE x y → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass ec26791_2035_1_320 (Nat.add k l) Bool.false :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.ofLE ec26791_2035_1_320

theorem ec26791_2035_1_334 :
    ∀ (x y : Real) (k l : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word ec26791_2035_1_318 (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg x) k → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word ec26791_2035_1_318 y l → @LE.le.{0} Real Real.instLE x y → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass ec26791_2035_1_318 (Nat.add k l) Bool.false :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.ofLE ec26791_2035_1_318

theorem ec26791_2035_1_335 :
    ∀ (x : Real) (k n : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word ec26791_2035_1_318 x k → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word ec26791_2035_1_318 (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale n x) (Nat.mul n k) :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.scaleP ec26791_2035_1_318

theorem ec26791_2035_1_336 :
    ∀ (d : Nat) (x : Real) (t : OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 5776) d), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 5776) ec26791_2035_1_50 ec26791_2035_1_305 (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 5776) d) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 5776) d x t) → @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 5776) ec26791_2035_1_50 ec26791_2035_1_305 d t :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.tail (nat_lit 5776) ec26791_2035_1_50 ec26791_2035_1_305

theorem ec26791_2035_1_338 :
    @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 5784) ec26791_2035_1_53 ec26791_2035_1_307 ec26791_2035_1_53 ec26791_2035_1_307 :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.full (nat_lit 5784) ec26791_2035_1_53 ec26791_2035_1_307

theorem ec26791_2035_1_339 :
    ∀ (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) (d : Nat) (x : Real) (t : OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 875856) d), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 875856) ec26791_2035_1_55 (ec26791_2035_1_304 g) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 875856) d) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 875856) d x t) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 875856) ec26791_2035_1_55 (ec26791_2035_1_304 g)) x (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.pos ec26791_2035_1_55 d) :=
  fun (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.atomP (nat_lit 875856) ec26791_2035_1_55 (ec26791_2035_1_304 g)

theorem ec26791_2035_1_340 :
    @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 5776) ec26791_2035_1_50 ec26791_2035_1_305 ec26791_2035_1_50 ec26791_2035_1_305 :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.full (nat_lit 5776) ec26791_2035_1_50 ec26791_2035_1_305

theorem ec26791_2035_1_341 :
    ∀ (d : Nat) (x : Real) (t : OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 5784) d), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 5784) ec26791_2035_1_53 ec26791_2035_1_307 (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 5784) d) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 5784) d x t) → @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 5784) ec26791_2035_1_53 ec26791_2035_1_307 d t :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.tail (nat_lit 5784) ec26791_2035_1_53 ec26791_2035_1_307

theorem ec26791_2035_1_342 :
    ∀ (d : Nat) (x : Real) (t : OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 5784) d), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 5784) ec26791_2035_1_53 ec26791_2035_1_307 (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 5784) d) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 5784) d x t) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 5784) ec26791_2035_1_53 ec26791_2035_1_307) x (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.pos ec26791_2035_1_53 d) :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.atomP (nat_lit 5784) ec26791_2035_1_53 ec26791_2035_1_307

theorem ec26791_2035_1_343 :
    ∀ (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) (d : Nat) (x : Real) (t : OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 27216384) d), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 27216384) ec26791_2035_1_54 (ec26791_2035_1_306 g) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 27216384) d) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 27216384) d x t) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 27216384) ec26791_2035_1_54 (ec26791_2035_1_306 g)) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg x) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.neg ec26791_2035_1_54 d) :=
  fun (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.atomM (nat_lit 27216384) ec26791_2035_1_54 (ec26791_2035_1_306 g)

theorem ec26791_2035_1_344 :
    ∀ (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 875856) ec26791_2035_1_55 (ec26791_2035_1_304 g) ec26791_2035_1_55 (ec26791_2035_1_304 g) :=
  fun (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.full (nat_lit 875856) ec26791_2035_1_55 (ec26791_2035_1_304 g)

theorem ec26791_2035_1_345 :
    ∀ (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) (d : Nat) (x : Real) (t : OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 875856) d), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 875856) ec26791_2035_1_55 (ec26791_2035_1_304 g) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 875856) d) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 875856) d x t) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 875856) ec26791_2035_1_55 (ec26791_2035_1_304 g)) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg x) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.neg ec26791_2035_1_55 d) :=
  fun (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.atomM (nat_lit 875856) ec26791_2035_1_55 (ec26791_2035_1_304 g)

theorem ec26791_2035_1_346 :
    ∀ (d : Nat) (x : Real) (t : OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 5784) d), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 5784) ec26791_2035_1_53 ec26791_2035_1_307 (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 5784) d) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 5784) d x t) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 5784) ec26791_2035_1_53 ec26791_2035_1_307) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg x) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.neg ec26791_2035_1_53 d) :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.atomM (nat_lit 5784) ec26791_2035_1_53 ec26791_2035_1_307

theorem ec26791_2035_1_347 :
    ∀ (d : Nat) (x : Real) (t : OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 5776) d), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 5776) ec26791_2035_1_50 ec26791_2035_1_305 (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 5776) d) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 5776) d x t) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 5776) ec26791_2035_1_50 ec26791_2035_1_305) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg x) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.neg ec26791_2035_1_50 d) :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.atomM (nat_lit 5776) ec26791_2035_1_50 ec26791_2035_1_305

theorem ec26791_2035_1_348 :
    ∀ (d : Nat) (x : Real) (t : OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 5776) d), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 5776) ec26791_2035_1_50 ec26791_2035_1_305 (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 5776) d) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 5776) d x t) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 5776) ec26791_2035_1_50 ec26791_2035_1_305) x (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.pos ec26791_2035_1_50 d) :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.atomP (nat_lit 5776) ec26791_2035_1_50 ec26791_2035_1_305

theorem ec26791_2035_1_349 :
    ∀ (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) (d : Nat) (x : Real) (t : OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 27216384) d), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 27216384) ec26791_2035_1_54 (ec26791_2035_1_306 g) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 27216384) d) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 27216384) d x t) → @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 27216384) ec26791_2035_1_54 (ec26791_2035_1_306 g) d t :=
  fun (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.tail (nat_lit 27216384) ec26791_2035_1_54 (ec26791_2035_1_306 g)

theorem ec26791_2035_1_350 :
    ∀ (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 27216384) ec26791_2035_1_54 (ec26791_2035_1_306 g) ec26791_2035_1_54 (ec26791_2035_1_306 g) :=
  fun (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.full (nat_lit 27216384) ec26791_2035_1_54 (ec26791_2035_1_306 g)

theorem ec26791_2035_1_351 :
    ∀ (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) (d : Nat) (x : Real) (t : OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 27216384) d), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 27216384) ec26791_2035_1_54 (ec26791_2035_1_306 g) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 27216384) d) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 27216384) d x t) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 27216384) ec26791_2035_1_54 (ec26791_2035_1_306 g)) x (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.pos ec26791_2035_1_54 d) :=
  fun (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.atomP (nat_lit 27216384) ec26791_2035_1_54 (ec26791_2035_1_306 g)

theorem ec26791_2035_1_352 :
    ∀ (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) (d : Nat) (x : Real) (t : OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 875856) d), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 875856) ec26791_2035_1_55 (ec26791_2035_1_304 g) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 875856) d) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 875856) d x t) → @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 875856) ec26791_2035_1_55 (ec26791_2035_1_304 g) d t :=
  fun (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.tail (nat_lit 875856) ec26791_2035_1_55 (ec26791_2035_1_304 g)

theorem ec26791_2035_1_356 :
    ∀ (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) (x : Real) (k n : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec26791_2035_1_354 g) x k → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec26791_2035_1_354 g) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale n x) (Nat.mul n k) :=
  fun (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.scaleP (ec26791_2035_1_354 g)

theorem ec26791_2035_1_357 :
    ∀ (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) (x y : Real) (k l : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec26791_2035_1_354 g) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg x) k → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec26791_2035_1_354 g) y l → @LE.le.{0} Real Real.instLE x y → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec26791_2035_1_354 g) (Nat.add k l) Bool.false :=
  fun (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.ofLE (ec26791_2035_1_354 g)

theorem ec26791_2035_1_358 :
    ∀ (x : Real) (k n : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word ec26791_2035_1_355 (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg x) k → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word ec26791_2035_1_355 (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale n x)) (Nat.mul n k) :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.scaleM ec26791_2035_1_355

theorem ec26791_2035_1_359 :
    ∀ (x y : Real) (k l : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word ec26791_2035_1_355 (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg x) k → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word ec26791_2035_1_355 y l → @LE.le.{0} Real Real.instLE x y → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass ec26791_2035_1_355 (Nat.add k l) Bool.false :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.ofLE ec26791_2035_1_355

theorem ec26791_2035_1_360 :
    ∀ (x : Real) (k n : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word ec26791_2035_1_353 x k → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word ec26791_2035_1_353 (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale n x) (Nat.mul n k) :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.scaleP ec26791_2035_1_353

theorem ec26791_2035_1_361 :
    ∀ (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) (x : Real) (k n : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec26791_2035_1_337 g) x k → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec26791_2035_1_337 g) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale n x) (Nat.mul n k) :=
  fun (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.scaleP (ec26791_2035_1_337 g)

theorem ec26791_2035_1_362 :
    ∀ (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) (k l : Nat) (s t : Bool), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec26791_2035_1_354 g) k s → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec26791_2035_1_354 g) l t → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec26791_2035_1_354 g) (Nat.add k l) (Bool.or s t) :=
  fun (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.sum (ec26791_2035_1_354 g)

theorem ec26791_2035_1_363 :
    ∀ (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) (k : Nat) (s : Bool) (n : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec26791_2035_1_354 g) k s → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec26791_2035_1_354 g) (Nat.mul (Nat.succ n) k) s :=
  fun (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.mul (ec26791_2035_1_354 g)

theorem ec26791_2035_1_364 :
    ∀ (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) (k : Nat) (s : Bool) (n : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec26791_2035_1_337 g) k s → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec26791_2035_1_337 g) (Nat.mul (Nat.succ n) k) s :=
  fun (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.mul (ec26791_2035_1_337 g)

theorem ec26791_2035_1_365 :
    ∀ (x : Real) (k n : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word ec26791_2035_1_355 x k → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word ec26791_2035_1_355 (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale n x) (Nat.mul n k) :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.scaleP ec26791_2035_1_355

theorem ec26791_2035_1_366 :
    ∀ (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) (x : Real) (k n : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec26791_2035_1_337 g) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg x) k → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec26791_2035_1_337 g) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale n x)) (Nat.mul n k) :=
  fun (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.scaleM (ec26791_2035_1_337 g)

theorem ec26791_2035_1_367 :
    ∀ (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) (x : Real) (k n : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec26791_2035_1_354 g) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg x) k → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec26791_2035_1_354 g) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale n x)) (Nat.mul n k) :=
  fun (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.scaleM (ec26791_2035_1_354 g)

theorem ec26791_2035_1_368 :
    ∀ (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) (x y : Real) (k l : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec26791_2035_1_354 g) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg x) k → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec26791_2035_1_354 g) y l → @LT.lt.{0} Real Real.instLT x y → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec26791_2035_1_354 g) (Nat.add k l) Bool.true :=
  fun (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.ofLT (ec26791_2035_1_354 g)

theorem ec26791_2035_1_369 :
    ∀ (x : Real) (k n : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word ec26791_2035_1_353 (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg x) k → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word ec26791_2035_1_353 (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale n x)) (Nat.mul n k) :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.scaleM ec26791_2035_1_353

theorem ec26791_2035_1_370 :
    ∀ (x y : Real) (k l : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word ec26791_2035_1_353 (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg x) k → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word ec26791_2035_1_353 y l → @LE.le.{0} Real Real.instLE x y → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass ec26791_2035_1_353 (Nat.add k l) Bool.false :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.ofLE ec26791_2035_1_353

theorem ec26791_2035_1_371 :
    ∀ (d : Nat) (x : Real) (t : OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 40000000004) d), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 40000000004) ec26791_2035_1_21 ec26791_2035_1_312 (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 40000000004) d) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 40000000004) d x t) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 40000000004) ec26791_2035_1_21 ec26791_2035_1_312) x (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.pos ec26791_2035_1_21 d) :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.atomP (nat_lit 40000000004) ec26791_2035_1_21 ec26791_2035_1_312

@[reducible] noncomputable def ec26791_2035_1_372 :
    Nat :=
  Nat.add ec26791_2035_1_263 ec26791_2035_1_253

theorem ec26791_2035_1_373 :
    ∀ (d : Nat) (x : Real) (t : OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 40000000004) d), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 40000000004) ec26791_2035_1_21 ec26791_2035_1_312 (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 40000000004) d) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 40000000004) d x t) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 40000000004) ec26791_2035_1_21 ec26791_2035_1_312) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg x) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.neg ec26791_2035_1_21 d) :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.atomM (nat_lit 40000000004) ec26791_2035_1_21 ec26791_2035_1_312

theorem ec26791_2035_1_374 :
    @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 40000000004) ec26791_2035_1_21 ec26791_2035_1_312 ec26791_2035_1_21 ec26791_2035_1_312 :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.full (nat_lit 40000000004) ec26791_2035_1_21 ec26791_2035_1_312

theorem ec26791_2035_1_383 :
    ∀ (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) (d : Nat) (x : Real) (t : OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 9012) d), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 9012) ec26791_2035_1_58 (ec26791_2035_1_381 g) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 9012) d) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 9012) d x t) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 9012) ec26791_2035_1_58 (ec26791_2035_1_381 g)) x (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.pos ec26791_2035_1_58 d) :=
  fun (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) ↦ ec26791_2035_1_103 (ec26791_2035_1_381 g)

theorem ec26791_2035_1_384 :
    ∀ (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) (d : Nat) (x : Real) (t : OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 18044) d), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 18044) ec26791_2035_1_48 (ec26791_2035_1_378 g) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 18044) d) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 18044) d x t) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 18044) ec26791_2035_1_48 (ec26791_2035_1_378 g)) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg x) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.neg ec26791_2035_1_48 d) :=
  fun (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) ↦ ec26791_2035_1_87 (ec26791_2035_1_378 g)

theorem ec26791_2035_1_386 :
    ∀ (d : Nat) (x : Real) (t : OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 9012) d), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 9012) ec26791_2035_1_58 ec26791_2035_1_379 (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 9012) d) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 9012) d x t) → @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 9012) ec26791_2035_1_58 ec26791_2035_1_379 d t :=
  ec26791_2035_1_96 ec26791_2035_1_379

theorem ec26791_2035_1_387 :
    ∀ (d : Nat) (x : Real) (t : OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 18044) d), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 18044) ec26791_2035_1_48 ec26791_2035_1_380 (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 18044) d) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 18044) d x t) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 18044) ec26791_2035_1_48 ec26791_2035_1_380) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg x) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.neg ec26791_2035_1_48 d) :=
  ec26791_2035_1_87 ec26791_2035_1_380

theorem ec26791_2035_1_389 :
    ∀ (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) (d : Nat) (x : Real) (t : OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 9012) d), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 9012) ec26791_2035_1_58 (ec26791_2035_1_381 g) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 9012) d) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 9012) d x t) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 9012) ec26791_2035_1_58 (ec26791_2035_1_381 g)) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg x) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.neg ec26791_2035_1_58 d) :=
  fun (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) ↦ ec26791_2035_1_85 (ec26791_2035_1_381 g)

theorem ec26791_2035_1_390 :
    ∀ (d : Nat) (x : Real) (t : OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 9012) d), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 9012) ec26791_2035_1_58 ec26791_2035_1_379 (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 9012) d) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 9012) d x t) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 9012) ec26791_2035_1_58 ec26791_2035_1_379) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg x) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.neg ec26791_2035_1_58 d) :=
  ec26791_2035_1_85 ec26791_2035_1_379

theorem ec26791_2035_1_391 :
    ∀ (d : Nat) (x : Real) (t : OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 9012) d), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 9012) ec26791_2035_1_58 ec26791_2035_1_379 (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 9012) d) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 9012) d x t) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 9012) ec26791_2035_1_58 ec26791_2035_1_379) x (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.pos ec26791_2035_1_58 d) :=
  ec26791_2035_1_103 ec26791_2035_1_379

theorem ec26791_2035_1_392 :
    @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 18044) ec26791_2035_1_48 ec26791_2035_1_380 ec26791_2035_1_48 ec26791_2035_1_380 :=
  ec26791_2035_1_99 ec26791_2035_1_380

theorem ec26791_2035_1_393 :
    ∀ (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 18044) ec26791_2035_1_48 (ec26791_2035_1_378 g) ec26791_2035_1_48 (ec26791_2035_1_378 g) :=
  fun (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) ↦ ec26791_2035_1_99 (ec26791_2035_1_378 g)

theorem ec26791_2035_1_395 :
    @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 9012) ec26791_2035_1_58 ec26791_2035_1_379 ec26791_2035_1_58 ec26791_2035_1_379 :=
  ec26791_2035_1_113 ec26791_2035_1_379

theorem ec26791_2035_1_396 :
    ∀ (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) (d : Nat) (x : Real) (t : OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 18044) d), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 18044) ec26791_2035_1_48 (ec26791_2035_1_378 g) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 18044) d) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 18044) d x t) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 18044) ec26791_2035_1_48 (ec26791_2035_1_378 g)) x (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.pos ec26791_2035_1_48 d) :=
  fun (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) ↦ ec26791_2035_1_92 (ec26791_2035_1_378 g)

theorem ec26791_2035_1_397 :
    ∀ (d : Nat) (x : Real) (t : OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 18044) d), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 18044) ec26791_2035_1_48 ec26791_2035_1_380 (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 18044) d) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 18044) d x t) → @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 18044) ec26791_2035_1_48 ec26791_2035_1_380 d t :=
  ec26791_2035_1_89 ec26791_2035_1_380

theorem ec26791_2035_1_398 :
    ∀ (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 9012) ec26791_2035_1_58 (ec26791_2035_1_381 g) ec26791_2035_1_58 (ec26791_2035_1_381 g) :=
  fun (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) ↦ ec26791_2035_1_113 (ec26791_2035_1_381 g)

theorem ec26791_2035_1_399 :
    ∀ (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) (d : Nat) (x : Real) (t : OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 9012) d), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 9012) ec26791_2035_1_58 (ec26791_2035_1_381 g) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 9012) d) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 9012) d x t) → @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 9012) ec26791_2035_1_58 (ec26791_2035_1_381 g) d t :=
  fun (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) ↦ ec26791_2035_1_96 (ec26791_2035_1_381 g)

theorem ec26791_2035_1_400 :
    ∀ (d : Nat) (x : Real) (t : OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 18044) d), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 18044) ec26791_2035_1_48 ec26791_2035_1_380 (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 18044) d) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 18044) d x t) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 18044) ec26791_2035_1_48 ec26791_2035_1_380) x (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.pos ec26791_2035_1_48 d) :=
  ec26791_2035_1_92 ec26791_2035_1_380

theorem ec26791_2035_1_401 :
    ∀ (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) (d : Nat) (x : Real) (t : OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 18044) d), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 18044) ec26791_2035_1_48 (ec26791_2035_1_378 g) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 18044) d) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 18044) d x t) → @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 18044) ec26791_2035_1_48 (ec26791_2035_1_378 g) d t :=
  fun (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) ↦ ec26791_2035_1_89 (ec26791_2035_1_378 g)

theorem ec26791_2035_1_403 :
    ∀ (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) (x : Real) (k n : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec26791_2035_1_388 g) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg x) k → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec26791_2035_1_388 g) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale n x)) (Nat.mul n k) :=
  fun (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.scaleM (ec26791_2035_1_388 g)

theorem ec26791_2035_1_404 :
    ∀ (x : Real) (k n : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word ec26791_2035_1_385 x k → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word ec26791_2035_1_385 (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale n x) (Nat.mul n k) :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.scaleP ec26791_2035_1_385

theorem ec26791_2035_1_405 :
    ∀ (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) (x : Real) (k n : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec26791_2035_1_388 g) x k → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec26791_2035_1_388 g) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale n x) (Nat.mul n k) :=
  fun (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.scaleP (ec26791_2035_1_388 g)

theorem ec26791_2035_1_406 :
    ∀ (x : Real) (k n : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word ec26791_2035_1_402 (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg x) k → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word ec26791_2035_1_402 (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale n x)) (Nat.mul n k) :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.scaleM ec26791_2035_1_402

theorem ec26791_2035_1_407 :
    ∀ (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) (x : Real) (k n : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec26791_2035_1_394 g) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg x) k → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec26791_2035_1_394 g) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale n x)) (Nat.mul n k) :=
  fun (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.scaleM (ec26791_2035_1_394 g)

theorem ec26791_2035_1_408 :
    ∀ (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) (x : Real) (k n : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec26791_2035_1_394 g) x k → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec26791_2035_1_394 g) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale n x) (Nat.mul n k) :=
  fun (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.scaleP (ec26791_2035_1_394 g)

theorem ec26791_2035_1_409 :
    ∀ (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) (x y : Real) (k l : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec26791_2035_1_394 g) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg x) k → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec26791_2035_1_394 g) y l → @LE.le.{0} Real Real.instLE x y → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec26791_2035_1_394 g) (Nat.add k l) Bool.false :=
  fun (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.ofLE (ec26791_2035_1_394 g)

theorem ec26791_2035_1_410 :
    ∀ (x : Real) (k n : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word ec26791_2035_1_385 (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg x) k → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word ec26791_2035_1_385 (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale n x)) (Nat.mul n k) :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.scaleM ec26791_2035_1_385

theorem ec26791_2035_1_411 :
    ∀ (x : Real) (k n : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word ec26791_2035_1_402 x k → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word ec26791_2035_1_402 (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale n x) (Nat.mul n k) :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.scaleP ec26791_2035_1_402

@[reducible] noncomputable def ec26791_2035_1_412 :
    Nat :=
  Nat.add ec26791_2035_1_273 ec26791_2035_1_311

@[reducible] noncomputable def ec26791_2035_1_413 :
    Nat :=
  Nat.add ec26791_2035_1_274 ec26791_2035_1_310

theorem ec26791_2035_1_414 :
    @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 17512) ec26791_2035_1_49 ec26791_2035_1_268 ec26791_2035_1_20 ec26791_2035_1_226 :=
  ec26791_2035_1_290 ec26791_2035_1_20 ec26791_2035_1_17 ec26791_2035_1_226 ec26791_2035_1_289

theorem ec26791_2035_1_415 :
    @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 35064) ec26791_2035_1_51 ec26791_2035_1_269 ec26791_2035_1_28 ec26791_2035_1_222 :=
  ec26791_2035_1_284 ec26791_2035_1_28 ec26791_2035_1_17 ec26791_2035_1_222 ec26791_2035_1_293

theorem ec26791_2035_1_416 :
    @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 23164) ec26791_2035_1_88 ec26791_2035_1_303 ec26791_2035_1_60 ec26791_2035_1_270 :=
  ec26791_2035_1_319 ec26791_2035_1_60 ec26791_2035_1_14 ec26791_2035_1_270 ec26791_2035_1_316

theorem ec26791_2035_1_417 :
    @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 11572) ec26791_2035_1_102 ec26791_2035_1_302 ec26791_2035_1_52 ec26791_2035_1_271 :=
  ec26791_2035_1_315 ec26791_2035_1_52 ec26791_2035_1_14 ec26791_2035_1_271 ec26791_2035_1_321

theorem ec26791_2035_1_418 :
    @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 5784) ec26791_2035_1_53 ec26791_2035_1_307 ec26791_2035_1_33 ec26791_2035_1_281 :=
  ec26791_2035_1_341 ec26791_2035_1_33 ec26791_2035_1_17 ec26791_2035_1_281 ec26791_2035_1_338

theorem ec26791_2035_1_419 :
    ∀ (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 875856) ec26791_2035_1_55 (ec26791_2035_1_304 g) ec26791_2035_1_25 (ec26791_2035_1_279 g) :=
  fun (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) ↦ ec26791_2035_1_352 g ec26791_2035_1_25 (ec26791_2035_1_18 g) (ec26791_2035_1_279 g) (ec26791_2035_1_344 g)

theorem ec26791_2035_1_420 :
    ∀ (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 27216384) ec26791_2035_1_54 (ec26791_2035_1_306 g) ec26791_2035_1_29 (ec26791_2035_1_280 g) :=
  fun (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) ↦ ec26791_2035_1_349 g ec26791_2035_1_29 (ec26791_2035_1_16 g) (ec26791_2035_1_280 g) (ec26791_2035_1_350 g)

theorem ec26791_2035_1_421 :
    @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 5776) ec26791_2035_1_50 ec26791_2035_1_305 ec26791_2035_1_24 ec26791_2035_1_278 :=
  ec26791_2035_1_336 ec26791_2035_1_24 ec26791_2035_1_17 ec26791_2035_1_278 ec26791_2035_1_340

theorem ec26791_2035_1_422 :
    @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 35064) ec26791_2035_1_51 ec26791_2035_1_269 ec26791_2035_1_9 ec26791_2035_1_142 :=
  ec26791_2035_1_284 ec26791_2035_1_9 ec26791_2035_1_14 ec26791_2035_1_142 ec26791_2035_1_415

theorem ec26791_2035_1_423 :
    @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 17512) ec26791_2035_1_49 ec26791_2035_1_268 ec26791_2035_1_2 ec26791_2035_1_149 :=
  ec26791_2035_1_290 ec26791_2035_1_2 ec26791_2035_1_14 ec26791_2035_1_149 ec26791_2035_1_414

theorem ec26791_2035_1_424 :
    @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 40000000004) ec26791_2035_1_21 ec26791_2035_1_312 ec26791_2035_1_3 ec26791_2035_1_133 :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.tail (nat_lit 40000000004) ec26791_2035_1_21 ec26791_2035_1_312 ec26791_2035_1_3 ec26791_2035_1_277 ec26791_2035_1_133 ec26791_2035_1_374

theorem ec26791_2035_1_425 :
    ∀ (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 18044) ec26791_2035_1_48 (ec26791_2035_1_378 g) ec26791_2035_1_23 ec26791_2035_1_313 :=
  fun (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) ↦ ec26791_2035_1_401 g ec26791_2035_1_23 (ec26791_2035_1_16 g) ec26791_2035_1_313 (ec26791_2035_1_393 g)

theorem ec26791_2035_1_426 :
    @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 18044) ec26791_2035_1_48 ec26791_2035_1_380 ec26791_2035_1_23 ec26791_2035_1_313 :=
  ec26791_2035_1_397 ec26791_2035_1_23 ec26791_2035_1_19 ec26791_2035_1_313 ec26791_2035_1_392

theorem ec26791_2035_1_427 :
    ∀ (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 9012) ec26791_2035_1_58 (ec26791_2035_1_381 g) ec26791_2035_1_31 (ec26791_2035_1_225 g) :=
  fun (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) ↦ ec26791_2035_1_399 g ec26791_2035_1_31 ec26791_2035_1_282 (ec26791_2035_1_225 g) (ec26791_2035_1_398 g)

theorem ec26791_2035_1_428 :
    @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 9012) ec26791_2035_1_58 ec26791_2035_1_379 ec26791_2035_1_31 ec26791_2035_1_314 :=
  ec26791_2035_1_386 ec26791_2035_1_31 ec26791_2035_1_19 ec26791_2035_1_314 ec26791_2035_1_395

theorem ec26791_2035_1_429 :
    @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 23164) ec26791_2035_1_88 ec26791_2035_1_303 ec26791_2035_1_32 ec26791_2035_1_224 :=
  ec26791_2035_1_319 ec26791_2035_1_32 ec26791_2035_1_15 ec26791_2035_1_224 ec26791_2035_1_416

theorem ec26791_2035_1_430 :
    @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 11572) ec26791_2035_1_102 ec26791_2035_1_302 ec26791_2035_1_27 ec26791_2035_1_223 :=
  ec26791_2035_1_315 ec26791_2035_1_27 ec26791_2035_1_15 ec26791_2035_1_223 ec26791_2035_1_417

theorem ec26791_2035_1_431 :
    ∀ (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 875856) ec26791_2035_1_55 (ec26791_2035_1_304 g) ec26791_2035_1_0 ec26791_2035_1_139 :=
  fun (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) ↦ ec26791_2035_1_352 g ec26791_2035_1_0 (ec26791_2035_1_229 g) ec26791_2035_1_139 (ec26791_2035_1_419 g)

theorem ec26791_2035_1_432 :
    ∀ (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 27216384) ec26791_2035_1_54 (ec26791_2035_1_306 g) ec26791_2035_1_5 ec26791_2035_1_135 :=
  fun (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) ↦ ec26791_2035_1_349 g ec26791_2035_1_5 (ec26791_2035_1_229 g) ec26791_2035_1_135 (ec26791_2035_1_420 g)

theorem ec26791_2035_1_433 :
    @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 5784) ec26791_2035_1_53 ec26791_2035_1_307 ec26791_2035_1_6 ec26791_2035_1_131 :=
  ec26791_2035_1_341 ec26791_2035_1_6 ec26791_2035_1_228 ec26791_2035_1_131 ec26791_2035_1_418

theorem ec26791_2035_1_434 :
    @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 5776) ec26791_2035_1_50 ec26791_2035_1_305 ec26791_2035_1_13 ec26791_2035_1_129 :=
  ec26791_2035_1_336 ec26791_2035_1_13 ec26791_2035_1_228 ec26791_2035_1_129 ec26791_2035_1_421

theorem ec26791_2035_1_435 :
    ∀ (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 9012) ec26791_2035_1_58 (ec26791_2035_1_381 g) ec26791_2035_1_11 ec26791_2035_1_122 :=
  fun (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) ↦ ec26791_2035_1_399 g ec26791_2035_1_11 (ec26791_2035_1_18 g) ec26791_2035_1_122 (ec26791_2035_1_427 g)

theorem ec26791_2035_1_436 :
    @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 11572) ec26791_2035_1_102 ec26791_2035_1_302 ec26791_2035_1_12 ec26791_2035_1_148 :=
  ec26791_2035_1_315 ec26791_2035_1_12 ec26791_2035_1_19 ec26791_2035_1_148 ec26791_2035_1_430

theorem ec26791_2035_1_437 :
    @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 23164) ec26791_2035_1_88 ec26791_2035_1_303 ec26791_2035_1_7 ec26791_2035_1_138 :=
  ec26791_2035_1_319 ec26791_2035_1_7 ec26791_2035_1_19 ec26791_2035_1_138 ec26791_2035_1_429

theorem ec26791_2035_1_438 :
    ∀ (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 27216384) ec26791_2035_1_54 (ec26791_2035_1_306 g)) ec26791_2035_1_40 (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.pos ec26791_2035_1_54 (nat_lit 1)) :=
  fun (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) ↦ ec26791_2035_1_351 g (nat_lit 1) ec26791_2035_1_40 (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.nil (nat_lit 27216384)) (ec26791_2035_1_432 g)

theorem ec26791_2035_1_439 :
    ∀ (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 18044) ec26791_2035_1_48 (ec26791_2035_1_378 g) ec26791_2035_1_4 ec26791_2035_1_147 :=
  fun (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) ↦ ec26791_2035_1_401 g ec26791_2035_1_4 ec26791_2035_1_282 ec26791_2035_1_147 (ec26791_2035_1_425 g)

theorem ec26791_2035_1_440 :
    @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 18044) ec26791_2035_1_48 ec26791_2035_1_380 ec26791_2035_1_4 ec26791_2035_1_147 :=
  ec26791_2035_1_397 ec26791_2035_1_4 ec26791_2035_1_282 ec26791_2035_1_147 ec26791_2035_1_426

theorem ec26791_2035_1_441 :
    @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 9012) ec26791_2035_1_58 ec26791_2035_1_379 ec26791_2035_1_11 ec26791_2035_1_122 :=
  ec26791_2035_1_386 ec26791_2035_1_11 ec26791_2035_1_282 ec26791_2035_1_122 ec26791_2035_1_428

theorem ec26791_2035_1_442 :
    OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 23164) ec26791_2035_1_88 ec26791_2035_1_303) ec26791_2035_1_40 (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.pos ec26791_2035_1_88 (nat_lit 1)) :=
  ec26791_2035_1_323 (nat_lit 1) ec26791_2035_1_40 (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.nil (nat_lit 23164)) ec26791_2035_1_437

theorem ec26791_2035_1_443 :
    OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 11572) ec26791_2035_1_102 ec26791_2035_1_302) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg ec26791_2035_1_40) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.neg ec26791_2035_1_102 (nat_lit 1)) :=
  ec26791_2035_1_317 (nat_lit 1) ec26791_2035_1_40 (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.nil (nat_lit 11572)) ec26791_2035_1_436

theorem ec26791_2035_1_444 :
    @LT.lt.{0} Real Real.instLT OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.zero ec26791_2035_1_277 :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.concludeLT (nat_lit 40000000004) ec26791_2035_1_21 ec26791_2035_1_312 (Nat.add ec26791_2035_1_166 ec26791_2035_1_221) OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.zero ec26791_2035_1_277 (nat_lit 0) (ec26791_2035_1_39 ec26791_2035_1_3) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.zeroP ec26791_2035_1_375) (ec26791_2035_1_373 ec26791_2035_1_3 ec26791_2035_1_277 ec26791_2035_1_133 ec26791_2035_1_374) (nat_lit 0) (@Eq.refl.{1} Bool Bool.true) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.sum ec26791_2035_1_375 ec26791_2035_1_166 ec26791_2035_1_221 Bool.true Bool.false (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.mul ec26791_2035_1_375 ec26791_2035_1_91 Bool.true (nat_lit 9999999999) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.ofLT ec26791_2035_1_375 OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.zero ec26791_2035_1_40 (nat_lit 0) ec26791_2035_1_56 (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.zeroM ec26791_2035_1_375) (ec26791_2035_1_371 (nat_lit 1) ec26791_2035_1_40 (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.nil (nat_lit 40000000004)) ec26791_2035_1_424) OAI.NumberTheory.Transcendence.Arith.Scl.Rules.one_rule)) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.ofEqRev ec26791_2035_1_375 (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale (nat_lit 10000000000) ec26791_2035_1_40) ec26791_2035_1_277 ec26791_2035_1_90 ec26791_2035_1_97 (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.scaleM ec26791_2035_1_375 ec26791_2035_1_40 ec26791_2035_1_57 (nat_lit 10000000000) (ec26791_2035_1_373 (nat_lit 1) ec26791_2035_1_40 (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.nil (nat_lit 40000000004)) ec26791_2035_1_424)) (ec26791_2035_1_371 ec26791_2035_1_3 ec26791_2035_1_277 ec26791_2035_1_133 ec26791_2035_1_374) (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.Scale.linear ec26791_2035_1_277 ec26791_2035_1_40 Bool.false (nat_lit 10000000000) (nat_lit 0) ec26791_2035_1_257)))

theorem ec26791_2035_1_446 :
    OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass ec26791_2035_1_402 (Nat.add ec26791_2035_1_240 ec26791_2035_1_252) (Bool.or Bool.false Bool.false) :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.sum ec26791_2035_1_402 ec26791_2035_1_240 ec26791_2035_1_252 Bool.false Bool.false (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.ofLE ec26791_2035_1_402 ec26791_2035_1_64 ec26791_2035_1_38 ec26791_2035_1_161 ec26791_2035_1_203 (ec26791_2035_1_406 ec26791_2035_1_40 ec26791_2035_1_98 (nat_lit 2125) (ec26791_2035_1_390 (nat_lit 1) ec26791_2035_1_40 (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.nil (nat_lit 9012)) ec26791_2035_1_441)) (ec26791_2035_1_411 ec26791_2035_1_19 ec26791_2035_1_175 (nat_lit 64) (ec26791_2035_1_391 ec26791_2035_1_31 ec26791_2035_1_19 ec26791_2035_1_314 ec26791_2035_1_395)) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.concludeLE (nat_lit 11572) ec26791_2035_1_102 ec26791_2035_1_302 (Nat.add ec26791_2035_1_266 ec26791_2035_1_412) ec26791_2035_1_64 ec26791_2035_1_38 (Nat.mul (nat_lit 2125) ec26791_2035_1_125) (Nat.mul (nat_lit 64) ec26791_2035_1_188) (ec26791_2035_1_335 ec26791_2035_1_40 ec26791_2035_1_125 (nat_lit 2125) (ec26791_2035_1_324 (nat_lit 1) ec26791_2035_1_40 (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.nil (nat_lit 11572)) ec26791_2035_1_436)) (ec26791_2035_1_325 ec26791_2035_1_19 ec26791_2035_1_188 (nat_lit 64) (ec26791_2035_1_317 ec26791_2035_1_12 ec26791_2035_1_19 ec26791_2035_1_148 ec26791_2035_1_430)) (nat_lit 0) (@Eq.refl.{1} Bool Bool.true) Bool.false (ec26791_2035_1_332 ec26791_2035_1_266 ec26791_2035_1_412 Bool.false Bool.false (ec26791_2035_1_329 ec26791_2035_1_247 Bool.false (nat_lit 639) (ec26791_2035_1_334 ec26791_2035_1_40 ec26791_2035_1_15 ec26791_2035_1_130 ec26791_2035_1_206 ec26791_2035_1_443 (ec26791_2035_1_324 ec26791_2035_1_27 ec26791_2035_1_15 ec26791_2035_1_223 ec26791_2035_1_417) (OAI.NumberTheory.Transcendence.Arith.Scl.chainWW ec26791_2035_1_40 ec26791_2035_1_228 ec26791_2035_1_15 ec26791_2035_1_376 (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.eqGe ec26791_2035_1_15 ec26791_2035_1_228 (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.Scale.K2 Bool.true))))) (ec26791_2035_1_332 ec26791_2035_1_273 ec26791_2035_1_311 Bool.false Bool.false (ec26791_2035_1_334 ec26791_2035_1_68 ec26791_2035_1_36 ec26791_2035_1_179 ec26791_2035_1_217 (ec26791_2035_1_325 ec26791_2035_1_40 ec26791_2035_1_130 (nat_lit 1485) ec26791_2035_1_443) (ec26791_2035_1_335 ec26791_2035_1_14 ec26791_2035_1_214 (nat_lit 64) (ec26791_2035_1_324 ec26791_2035_1_52 ec26791_2035_1_14 ec26791_2035_1_271 ec26791_2035_1_321)) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.concludeLE (nat_lit 17512) ec26791_2035_1_49 ec26791_2035_1_268 (Nat.add ec26791_2035_1_261 ec26791_2035_1_262) ec26791_2035_1_68 ec26791_2035_1_36 (Nat.mul (nat_lit 1485) ec26791_2035_1_100) (Nat.mul (nat_lit 64) ec26791_2035_1_159) (ec26791_2035_1_295 ec26791_2035_1_40 ec26791_2035_1_100 (nat_lit 1485) (ec26791_2035_1_292 (nat_lit 1) ec26791_2035_1_40 (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.nil (nat_lit 17512)) ec26791_2035_1_423)) (ec26791_2035_1_299 ec26791_2035_1_14 ec26791_2035_1_159 (nat_lit 64) (ec26791_2035_1_288 ec26791_2035_1_2 ec26791_2035_1_14 ec26791_2035_1_149 ec26791_2035_1_414)) (nat_lit 1) (@Eq.refl.{1} Bool Bool.true) Bool.false (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.sum ec26791_2035_1_283 ec26791_2035_1_261 ec26791_2035_1_262 Bool.false Bool.false (ec26791_2035_1_300 ec26791_2035_1_245 Bool.false (nat_lit 9) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.ofLE ec26791_2035_1_283 ec26791_2035_1_75 ec26791_2035_1_42 ec26791_2035_1_157 ec26791_2035_1_199 (ec26791_2035_1_299 ec26791_2035_1_40 ec26791_2035_1_106 (nat_lit 297) (ec26791_2035_1_288 (nat_lit 1) ec26791_2035_1_40 (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.nil (nat_lit 17512)) ec26791_2035_1_423)) (ec26791_2035_1_295 ec26791_2035_1_17 ec26791_2035_1_173 (nat_lit 128) (ec26791_2035_1_292 ec26791_2035_1_20 ec26791_2035_1_17 ec26791_2035_1_226 ec26791_2035_1_289)) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.concludeLE (nat_lit 5776) ec26791_2035_1_50 ec26791_2035_1_305 (Nat.add ec26791_2035_1_233 ec26791_2035_1_256) ec26791_2035_1_75 ec26791_2035_1_42 (Nat.mul (nat_lit 297) ec26791_2035_1_112) (Nat.mul (nat_lit 128) ec26791_2035_1_172) (ec26791_2035_1_365 ec26791_2035_1_40 ec26791_2035_1_112 (nat_lit 297) (ec26791_2035_1_348 (nat_lit 1) ec26791_2035_1_40 (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.nil (nat_lit 5776)) ec26791_2035_1_434)) (ec26791_2035_1_358 ec26791_2035_1_17 ec26791_2035_1_172 (nat_lit 128) (ec26791_2035_1_347 ec26791_2035_1_24 ec26791_2035_1_17 ec26791_2035_1_278 ec26791_2035_1_340)) (nat_lit 1) (@Eq.refl.{1} Bool Bool.true) Bool.false (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.sum ec26791_2035_1_355 ec26791_2035_1_233 ec26791_2035_1_256 Bool.false Bool.false (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.mul ec26791_2035_1_355 ec26791_2035_1_230 Bool.false (nat_lit 593) (ec26791_2035_1_359 ec26791_2035_1_40 ec26791_2035_1_228 ec26791_2035_1_110 ec26791_2035_1_146 (ec26791_2035_1_347 (nat_lit 1) ec26791_2035_1_40 (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.nil (nat_lit 5776)) ec26791_2035_1_434) (ec26791_2035_1_348 ec26791_2035_1_13 ec26791_2035_1_228 ec26791_2035_1_129 ec26791_2035_1_421) ec26791_2035_1_376)) (ec26791_2035_1_359 (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale (nat_lit 594) ec26791_2035_1_228) ec26791_2035_1_37 ec26791_2035_1_170 ec26791_2035_1_208 (ec26791_2035_1_358 ec26791_2035_1_228 ec26791_2035_1_153 (nat_lit 594) (ec26791_2035_1_347 ec26791_2035_1_13 ec26791_2035_1_228 ec26791_2035_1_129 ec26791_2035_1_421)) (ec26791_2035_1_365 ec26791_2035_1_17 ec26791_2035_1_180 (nat_lit 256) (ec26791_2035_1_348 ec26791_2035_1_24 ec26791_2035_1_17 ec26791_2035_1_278 ec26791_2035_1_340)) ec26791_2035_1_164.1))))) (ec26791_2035_1_300 ec26791_2035_1_249 Bool.false (nat_lit 127) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.ofEqRev ec26791_2035_1_283 ec26791_2035_1_45 ec26791_2035_1_14 ec26791_2035_1_202 ec26791_2035_1_137 (ec26791_2035_1_299 ec26791_2035_1_17 ec26791_2035_1_169 (nat_lit 10) (ec26791_2035_1_288 ec26791_2035_1_20 ec26791_2035_1_17 ec26791_2035_1_226 ec26791_2035_1_289)) (ec26791_2035_1_292 ec26791_2035_1_2 ec26791_2035_1_14 ec26791_2035_1_149 ec26791_2035_1_414) ec26791_2035_1_77))))) (ec26791_2035_1_329 ec26791_2035_1_308 Bool.false (nat_lit 63) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.ofEqRev ec26791_2035_1_318 ec26791_2035_1_154 ec26791_2035_1_19 ec26791_2035_1_275 ec26791_2035_1_194 (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.addM ec26791_2035_1_318 ec26791_2035_1_43 ec26791_2035_1_14 ec26791_2035_1_212 ec26791_2035_1_211 (ec26791_2035_1_325 ec26791_2035_1_15 ec26791_2035_1_198 (nat_lit 10) (ec26791_2035_1_317 ec26791_2035_1_27 ec26791_2035_1_15 ec26791_2035_1_223 ec26791_2035_1_417)) (ec26791_2035_1_317 ec26791_2035_1_52 ec26791_2035_1_14 ec26791_2035_1_271 ec26791_2035_1_321)) (ec26791_2035_1_324 ec26791_2035_1_12 ec26791_2035_1_19 ec26791_2035_1_148 ec26791_2035_1_430) ec26791_2035_1_165)))))) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.mul ec26791_2035_1_402 ec26791_2035_1_239 Bool.false (nat_lit 63) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.ofEqRev ec26791_2035_1_402 ec26791_2035_1_19 ec26791_2035_1_282 ec26791_2035_1_171 ec26791_2035_1_121 (ec26791_2035_1_390 ec26791_2035_1_31 ec26791_2035_1_19 ec26791_2035_1_314 ec26791_2035_1_395) (ec26791_2035_1_391 ec26791_2035_1_11 ec26791_2035_1_282 ec26791_2035_1_122 ec26791_2035_1_428) ec26791_2035_1_382))

theorem ec26791_2035_1_447 :
    OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass ec26791_2035_1_385 (Nat.add ec26791_2035_1_241 ec26791_2035_1_251) (Bool.or Bool.false Bool.false) :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.sum ec26791_2035_1_385 ec26791_2035_1_241 ec26791_2035_1_251 Bool.false Bool.false (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.ofLE ec26791_2035_1_385 ec26791_2035_1_34 ec26791_2035_1_65 ec26791_2035_1_207 ec26791_2035_1_156 (ec26791_2035_1_410 ec26791_2035_1_19 ec26791_2035_1_184 (nat_lit 128) (ec26791_2035_1_387 ec26791_2035_1_23 ec26791_2035_1_19 ec26791_2035_1_313 ec26791_2035_1_392)) (ec26791_2035_1_404 ec26791_2035_1_40 ec26791_2035_1_109 (nat_lit 4255) (ec26791_2035_1_400 (nat_lit 1) ec26791_2035_1_40 (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.nil (nat_lit 18044)) ec26791_2035_1_440)) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.concludeLE (nat_lit 23164) ec26791_2035_1_88 ec26791_2035_1_303 (Nat.add ec26791_2035_1_267 ec26791_2035_1_413) ec26791_2035_1_34 ec26791_2035_1_65 (Nat.mul (nat_lit 128) ec26791_2035_1_192) (Nat.mul (nat_lit 4255) ec26791_2035_1_132) (ec26791_2035_1_326 ec26791_2035_1_19 ec26791_2035_1_192 (nat_lit 128) (ec26791_2035_1_323 ec26791_2035_1_7 ec26791_2035_1_19 ec26791_2035_1_138 ec26791_2035_1_429)) (ec26791_2035_1_331 ec26791_2035_1_40 ec26791_2035_1_132 (nat_lit 4255) (ec26791_2035_1_322 (nat_lit 1) ec26791_2035_1_40 (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.nil (nat_lit 23164)) ec26791_2035_1_437)) (nat_lit 0) (@Eq.refl.{1} Bool Bool.true) Bool.false (ec26791_2035_1_327 ec26791_2035_1_267 ec26791_2035_1_413 Bool.false Bool.false (ec26791_2035_1_328 ec26791_2035_1_242 Bool.false (nat_lit 1279) (ec26791_2035_1_333 ec26791_2035_1_15 ec26791_2035_1_40 ec26791_2035_1_204 ec26791_2035_1_158 (ec26791_2035_1_322 ec26791_2035_1_32 ec26791_2035_1_15 ec26791_2035_1_224 ec26791_2035_1_416) ec26791_2035_1_442 (OAI.NumberTheory.Transcendence.Arith.Scl.chainWW ec26791_2035_1_15 ec26791_2035_1_228 ec26791_2035_1_40 (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.eqLe ec26791_2035_1_15 ec26791_2035_1_228 (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.Scale.K2 Bool.true)) ec26791_2035_1_377))) (ec26791_2035_1_327 ec26791_2035_1_274 ec26791_2035_1_310 Bool.false Bool.false (ec26791_2035_1_333 ec26791_2035_1_46 ec26791_2035_1_69 ec26791_2035_1_218 ec26791_2035_1_186 (ec26791_2035_1_331 ec26791_2035_1_14 ec26791_2035_1_216 (nat_lit 128) (ec26791_2035_1_322 ec26791_2035_1_60 ec26791_2035_1_14 ec26791_2035_1_270 ec26791_2035_1_316)) (ec26791_2035_1_326 ec26791_2035_1_40 ec26791_2035_1_158 (nat_lit 2975) ec26791_2035_1_442) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.concludeLE (nat_lit 35064) ec26791_2035_1_51 ec26791_2035_1_269 (Nat.add ec26791_2035_1_264 ec26791_2035_1_265) ec26791_2035_1_46 ec26791_2035_1_69 (Nat.mul (nat_lit 128) ec26791_2035_1_160) (Nat.mul (nat_lit 2975) ec26791_2035_1_114) (ec26791_2035_1_298 ec26791_2035_1_14 ec26791_2035_1_160 (nat_lit 128) (ec26791_2035_1_287 ec26791_2035_1_9 ec26791_2035_1_14 ec26791_2035_1_142 ec26791_2035_1_415)) (ec26791_2035_1_296 ec26791_2035_1_40 ec26791_2035_1_114 (nat_lit 2975) (ec26791_2035_1_285 (nat_lit 1) ec26791_2035_1_40 (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.nil (nat_lit 35064)) ec26791_2035_1_422)) (nat_lit 1) (@Eq.refl.{1} Bool Bool.true) Bool.false (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.sum ec26791_2035_1_286 ec26791_2035_1_264 ec26791_2035_1_265 Bool.false Bool.false (ec26791_2035_1_297 ec26791_2035_1_246 Bool.false (nat_lit 9) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.ofLE ec26791_2035_1_286 ec26791_2035_1_37 ec26791_2035_1_81 ec26791_2035_1_200 ec26791_2035_1_126 (ec26791_2035_1_296 ec26791_2035_1_17 ec26791_2035_1_176 (nat_lit 256) (ec26791_2035_1_285 ec26791_2035_1_28 ec26791_2035_1_17 ec26791_2035_1_222 ec26791_2035_1_293)) (ec26791_2035_1_298 ec26791_2035_1_40 ec26791_2035_1_101 (nat_lit 595) (ec26791_2035_1_287 (nat_lit 1) ec26791_2035_1_40 (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.nil (nat_lit 35064)) ec26791_2035_1_422)) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.concludeLE (nat_lit 5784) ec26791_2035_1_53 ec26791_2035_1_307 (Nat.add ec26791_2035_1_232 ec26791_2035_1_258) ec26791_2035_1_37 ec26791_2035_1_81 (Nat.mul (nat_lit 256) ec26791_2035_1_181) (Nat.mul (nat_lit 595) ec26791_2035_1_94) (ec26791_2035_1_360 ec26791_2035_1_17 ec26791_2035_1_181 (nat_lit 256) (ec26791_2035_1_342 ec26791_2035_1_33 ec26791_2035_1_17 ec26791_2035_1_281 ec26791_2035_1_338)) (ec26791_2035_1_369 ec26791_2035_1_40 ec26791_2035_1_94 (nat_lit 595) (ec26791_2035_1_346 (nat_lit 1) ec26791_2035_1_40 (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.nil (nat_lit 5784)) ec26791_2035_1_433)) (nat_lit 0) (@Eq.refl.{1} Bool Bool.true) Bool.false (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.sum ec26791_2035_1_353 ec26791_2035_1_232 ec26791_2035_1_258 Bool.false Bool.false (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.mul ec26791_2035_1_353 ec26791_2035_1_227 Bool.false (nat_lit 594) (ec26791_2035_1_370 ec26791_2035_1_228 ec26791_2035_1_40 ec26791_2035_1_155 ec26791_2035_1_107 (ec26791_2035_1_346 ec26791_2035_1_6 ec26791_2035_1_228 ec26791_2035_1_131 ec26791_2035_1_418) (ec26791_2035_1_342 (nat_lit 1) ec26791_2035_1_40 (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.nil (nat_lit 5784)) ec26791_2035_1_433) ec26791_2035_1_377)) (ec26791_2035_1_370 ec26791_2035_1_37 (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale (nat_lit 595) ec26791_2035_1_228) ec26791_2035_1_201 ec26791_2035_1_182 (ec26791_2035_1_369 ec26791_2035_1_17 ec26791_2035_1_187 (nat_lit 256) (ec26791_2035_1_346 ec26791_2035_1_33 ec26791_2035_1_17 ec26791_2035_1_281 ec26791_2035_1_338)) (ec26791_2035_1_360 ec26791_2035_1_228 ec26791_2035_1_151 (nat_lit 595) (ec26791_2035_1_342 ec26791_2035_1_6 ec26791_2035_1_228 ec26791_2035_1_131 ec26791_2035_1_418)) ec26791_2035_1_164.2))))) (ec26791_2035_1_297 ec26791_2035_1_248 Bool.false (nat_lit 255) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.ofEq ec26791_2035_1_286 ec26791_2035_1_14 ec26791_2035_1_45 ec26791_2035_1_150 ec26791_2035_1_205 (ec26791_2035_1_285 ec26791_2035_1_9 ec26791_2035_1_14 ec26791_2035_1_142 ec26791_2035_1_415) (ec26791_2035_1_298 ec26791_2035_1_17 ec26791_2035_1_183 (nat_lit 10) (ec26791_2035_1_287 ec26791_2035_1_28 ec26791_2035_1_17 ec26791_2035_1_222 ec26791_2035_1_293)) ec26791_2035_1_77))))) (ec26791_2035_1_328 ec26791_2035_1_309 Bool.false (nat_lit 127) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.ofEq ec26791_2035_1_320 ec26791_2035_1_19 ec26791_2035_1_154 ec26791_2035_1_191 ec26791_2035_1_276 (ec26791_2035_1_322 ec26791_2035_1_7 ec26791_2035_1_19 ec26791_2035_1_138 ec26791_2035_1_429) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.addP ec26791_2035_1_320 ec26791_2035_1_43 ec26791_2035_1_14 ec26791_2035_1_213 ec26791_2035_1_215 (ec26791_2035_1_326 ec26791_2035_1_15 ec26791_2035_1_197 (nat_lit 10) (ec26791_2035_1_323 ec26791_2035_1_32 ec26791_2035_1_15 ec26791_2035_1_224 ec26791_2035_1_416)) (ec26791_2035_1_323 ec26791_2035_1_60 ec26791_2035_1_14 ec26791_2035_1_270 ec26791_2035_1_316)) ec26791_2035_1_165)))))) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.mul ec26791_2035_1_385 ec26791_2035_1_234 Bool.false (nat_lit 127) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.ofEq ec26791_2035_1_385 ec26791_2035_1_282 ec26791_2035_1_19 ec26791_2035_1_136 ec26791_2035_1_193 (ec26791_2035_1_387 ec26791_2035_1_4 ec26791_2035_1_282 ec26791_2035_1_147 ec26791_2035_1_426) (ec26791_2035_1_400 ec26791_2035_1_23 ec26791_2035_1_19 ec26791_2035_1_313 ec26791_2035_1_392) ec26791_2035_1_382))

theorem ec26791_2035_1_448 :
    @LE.le.{0} Real Real.instLE ec26791_2035_1_64 ec26791_2035_1_291 :=
  ec26791_2035_1_108 ec26791_2035_1_379 ec26791_2035_1_330 ec26791_2035_1_64 ec26791_2035_1_291 ec26791_2035_1_143 ec26791_2035_1_189 (ec26791_2035_1_411 ec26791_2035_1_40 ec26791_2035_1_95 (nat_lit 2125) (ec26791_2035_1_391 (nat_lit 1) ec26791_2035_1_40 (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.nil (nat_lit 9012)) ec26791_2035_1_441)) (ec26791_2035_1_406 ec26791_2035_1_282 ec26791_2035_1_140 (nat_lit 64) (ec26791_2035_1_390 ec26791_2035_1_11 ec26791_2035_1_282 ec26791_2035_1_122 ec26791_2035_1_428)) (nat_lit 0) (@Eq.refl.{1} Bool Bool.true) Bool.false ec26791_2035_1_446

theorem ec26791_2035_1_449 :
    @LE.le.{0} Real Real.instLE ec26791_2035_1_294 ec26791_2035_1_65 :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.concludeLE (nat_lit 18044) ec26791_2035_1_48 ec26791_2035_1_380 (Nat.add ec26791_2035_1_241 ec26791_2035_1_251) ec26791_2035_1_294 ec26791_2035_1_65 (Nat.mul (nat_lit 128) ec26791_2035_1_124) ec26791_2035_1_144 (ec26791_2035_1_404 ec26791_2035_1_282 ec26791_2035_1_124 (nat_lit 128) (ec26791_2035_1_400 ec26791_2035_1_4 ec26791_2035_1_282 ec26791_2035_1_147 ec26791_2035_1_426)) (ec26791_2035_1_410 ec26791_2035_1_40 ec26791_2035_1_111 (nat_lit 4255) (ec26791_2035_1_387 (nat_lit 1) ec26791_2035_1_40 (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.nil (nat_lit 18044)) ec26791_2035_1_440)) (nat_lit 0) (@Eq.refl.{1} Bool Bool.true) Bool.false ec26791_2035_1_447

theorem ec26791_2035_1_450 :
    ∀ (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec26791_2035_1_394 g) (Nat.add ec26791_2035_1_161 ec26791_2035_1_203) Bool.false :=
  fun (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) ↦ ec26791_2035_1_409 g ec26791_2035_1_64 ec26791_2035_1_291 ec26791_2035_1_161 ec26791_2035_1_203 (ec26791_2035_1_407 g ec26791_2035_1_40 ec26791_2035_1_98 (nat_lit 2125) (ec26791_2035_1_389 g (nat_lit 1) ec26791_2035_1_40 (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.nil (nat_lit 9012)) (ec26791_2035_1_435 g))) (ec26791_2035_1_408 g ec26791_2035_1_282 ec26791_2035_1_175 (nat_lit 64) (ec26791_2035_1_383 g ec26791_2035_1_31 ec26791_2035_1_282 (ec26791_2035_1_225 g) (ec26791_2035_1_398 g))) ec26791_2035_1_448

theorem ec26791_2035_1_451 :
    ∀ (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec26791_2035_1_394 g) ec26791_2035_1_252 Bool.false → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec26791_2035_1_394 g) (Nat.add ec26791_2035_1_240 ec26791_2035_1_252) (Bool.or Bool.false Bool.false) :=
  fun (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.sum (ec26791_2035_1_394 g) ec26791_2035_1_240 ec26791_2035_1_252 Bool.false Bool.false (ec26791_2035_1_450 g)

theorem ec26791_2035_1_452 :
    ∀ (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec26791_2035_1_388 g) (Nat.add ec26791_2035_1_190 ec26791_2035_1_156) Bool.false :=
  fun (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.ofLE (ec26791_2035_1_388 g) ec26791_2035_1_294 ec26791_2035_1_65 ec26791_2035_1_190 ec26791_2035_1_156 (ec26791_2035_1_403 g ec26791_2035_1_282 ec26791_2035_1_136 (nat_lit 128) (ec26791_2035_1_384 g ec26791_2035_1_4 ec26791_2035_1_282 ec26791_2035_1_147 (ec26791_2035_1_425 g))) (ec26791_2035_1_405 g ec26791_2035_1_40 ec26791_2035_1_109 (nat_lit 4255) (ec26791_2035_1_396 g (nat_lit 1) ec26791_2035_1_40 (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.nil (nat_lit 18044)) (ec26791_2035_1_439 g))) ec26791_2035_1_449

theorem ec26791_2035_1_453 :
    ∀ (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec26791_2035_1_388 g) ec26791_2035_1_254 Bool.true → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec26791_2035_1_388 g) (Nat.add ec26791_2035_1_236 ec26791_2035_1_254) (Bool.or Bool.false Bool.true) :=
  fun (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.sum (ec26791_2035_1_388 g) ec26791_2035_1_236 ec26791_2035_1_254 Bool.false Bool.true (ec26791_2035_1_452 g)

@[reducible] noncomputable def ec26791_2104_1_11 :
    Nat → Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.pos ec26791_2104_1_10

@[reducible] noncomputable def ec26791_2104_1_12 :
    Nat → Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.neg ec26791_2104_1_10

@[reducible] noncomputable def ec26791_2104_1_14 :
    Nat :=
  ec26791_2104_1_11 (nat_lit 1)

@[reducible] noncomputable def ec26791_2104_1_15 :
    Nat :=
  ec26791_2104_1_12 (nat_lit 1)

@[reducible] noncomputable def ec26791_2104_1_20 :
    Nat :=
  Nat.add (nat_lit 0) ec26791_2104_1_14

@[reducible] noncomputable def ec26791_2104_1_21 :
    Nat :=
  ec26791_2104_1_11 ec26791_2104_1_2

@[reducible] noncomputable def ec26791_2104_1_22 :
    Nat :=
  Nat.mul (nat_lit 10000000000) ec26791_2104_1_15

@[reducible] noncomputable def ec26791_2104_1_28 :
    Nat :=
  Nat.mul (Nat.succ (nat_lit 9999999999)) ec26791_2104_1_20

theorem ec26791_2104_1_33 :
    ∀ (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement), @Eq.{1} Real (@Nat.cast.{0} Real Real.instNatCast (@HPow.hPow.{0, 0, 0} Nat Nat Nat (@instHPow.{0, 0} Nat Nat (@NPow.toPow.{0} Nat (@Monoid.toNPow.{0} Nat Nat.instMonoid))) ec26791_2104_1_6 (ec26791_2104_1_25 g))) (@HPow.hPow.{0, 0, 0} Real Nat Real (@instHPow.{0, 0} Real Nat (@NPow.toPow.{0} Real (@Monoid.toNPow.{0} Real Real.instMonoid))) (@Nat.cast.{0} Real Real.instNatCast ec26791_2104_1_6) (ec26791_2104_1_25 g)) :=
  fun (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Rules.nat_pow ec26791_2104_1_6 (ec26791_2104_1_25 g)

@[reducible] noncomputable def ec26791_2104_1_35 :
    Nat → Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.pos ec26791_2104_1_34

@[reducible] noncomputable def ec26791_2104_1_36 :
    Nat → Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.neg ec26791_2104_1_34

@[reducible] noncomputable def ec26791_2104_1_38 :
    Nat :=
  ec26791_2104_1_35 (nat_lit 1)

@[reducible] noncomputable def ec26791_2104_1_39 :
    Nat :=
  Nat.add ec26791_2104_1_22 ec26791_2104_1_21

@[reducible] noncomputable def ec26791_2104_1_41 :
    Nat :=
  ec26791_2104_1_36 (nat_lit 1)

@[reducible] noncomputable def ec26791_2104_1_42 :
    Nat :=
  ec26791_2104_1_35 ec26791_2104_1_1

@[reducible] noncomputable def ec26791_2104_1_43 :
    Nat :=
  Nat.mul (nat_lit 10000000000) ec26791_2104_1_41

@[reducible] noncomputable def ec26791_2104_1_44 :
    Nat :=
  Nat.add (nat_lit 0) ec26791_2104_1_38

@[reducible] noncomputable def ec26791_2104_1_45 :
    Nat :=
  ec26791_2104_1_36 ec26791_2104_1_1

@[reducible] noncomputable def ec26791_2104_1_47 :
    Nat :=
  Nat.mul (nat_lit 1048576) ec26791_2104_1_38

@[reducible] noncomputable def ec26791_2104_1_48 :
    Nat :=
  ec26791_2104_1_35 ec26791_2104_1_9

@[reducible] noncomputable def ec26791_2104_1_49 :
    Nat :=
  ec26791_2104_1_36 ec26791_2104_1_9

@[reducible] noncomputable def ec26791_2104_1_50 :
    Nat :=
  Nat.mul (Nat.succ (nat_lit 163589973785599)) ec26791_2104_1_44

@[reducible] noncomputable def ec26791_2104_1_51 :
    Nat :=
  ec26791_2104_1_35 ec26791_2104_1_16

@[reducible] noncomputable def ec26791_2104_1_52 :
    Nat :=
  ec26791_2104_1_36 ec26791_2104_1_16

@[reducible] noncomputable def ec26791_2104_1_53 :
    Nat :=
  ec26791_2104_1_35 ec26791_2104_1_23

@[reducible] noncomputable def ec26791_2104_1_54 :
    Nat :=
  ec26791_2104_1_36 ec26791_2104_1_23

@[reducible] noncomputable def ec26791_2104_1_55 :
    Nat :=
  ec26791_2104_1_35 ec26791_2104_1_26

@[reducible] noncomputable def ec26791_2104_1_56 :
    Nat :=
  Nat.mul (nat_lit 65536) ec26791_2104_1_54

@[reducible] noncomputable def ec26791_2104_1_57 :
    Nat :=
  ec26791_2104_1_36 ec26791_2104_1_26

@[reducible] noncomputable def ec26791_2104_1_58 :
    Nat :=
  Nat.mul (nat_lit 100) ec26791_2104_1_53

theorem ec26791_2104_1_59 :
    ∀ (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement), And (@LT.lt.{0} Real Real.instLT (@OfNat.ofNat.{0} Real (nat_lit 0) (@Zero.toOfNat0.{0} Real Real.instZero)) (@HPow.hPow.{0, 0, 0} Real Nat Real (@instHPow.{0, 0} Real Nat (@NPow.toPow.{0} Real (@Monoid.toNPow.{0} Real Real.instMonoid))) ec26791_2104_1_17 (ec26791_2104_1_25 g))) (@Eq.{1} Real (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.true (@HPow.hPow.{0, 0, 0} Real Nat Real (@instHPow.{0, 0} Real Nat (@NPow.toPow.{0} Real (@Monoid.toNPow.{0} Real Real.instMonoid))) ec26791_2104_1_17 (ec26791_2104_1_25 g))) (@Nat.cast.{0} Real Real.instNatCast (ec26791_2104_1_25 g))) :=
  fun (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Rules.npowTwo ec26791_2104_1_17 (ec26791_2104_1_25 g) (@Eq.refl.{1} Real ec26791_2104_1_17)

@[reducible] noncomputable def ec26791_2104_1_61 :
    Nat :=
  ec26791_2104_1_36 ec26791_2104_1_30

@[reducible] noncomputable def ec26791_2104_1_62 :
    Nat :=
  ec26791_2104_1_35 ec26791_2104_1_30

@[reducible] noncomputable def ec26791_2104_1_64 :
    Nat :=
  ec26791_2104_1_35 ec26791_2104_1_32

@[reducible] noncomputable def ec26791_2104_1_65 :
    Nat :=
  ec26791_2104_1_36 ec26791_2104_1_32

@[reducible] noncomputable def ec26791_2104_1_69 :
    Nat :=
  Nat.add ec26791_2104_1_43 ec26791_2104_1_42

@[reducible] noncomputable def ec26791_2104_1_70 :
    Nat :=
  Nat.add ec26791_2104_1_48 ec26791_2104_1_47

@[reducible] noncomputable def ec26791_2104_1_71 :
    Nat :=
  Nat.add ec26791_2104_1_45 ec26791_2104_1_48

@[reducible] noncomputable def ec26791_2104_1_72 :
    Nat :=
  ec26791_2104_1_0 ec26791_2104_1_69

@[reducible] noncomputable def ec26791_2104_1_73 :
    Nat :=
  ec26791_2104_1_0 ec26791_2104_1_71

@[reducible] noncomputable def ec26791_2104_1_76 :
    Nat :=
  Nat.add ec26791_2104_1_49 ec26791_2104_1_62

@[reducible] noncomputable def ec26791_2104_1_77 :
    Nat :=
  Nat.add ec26791_2104_1_52 ec26791_2104_1_58

@[reducible] noncomputable def ec26791_2104_1_78 :
    Nat :=
  ec26791_2104_1_4 ec26791_2104_1_77

@[reducible] noncomputable def ec26791_2104_1_79 :
    Nat :=
  ec26791_2104_1_4 ec26791_2104_1_76

theorem ec26791_2104_1_80 :
    ∀ (d : Nat) (x : Real) (t : OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 40000000004) d), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 40000000004) ec26791_2104_1_10 ec26791_2104_1_75 (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 40000000004) d) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 40000000004) d x t) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 40000000004) ec26791_2104_1_10 ec26791_2104_1_75) x (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.pos ec26791_2104_1_10 d) :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.atomP (nat_lit 40000000004) ec26791_2104_1_10 ec26791_2104_1_75

@[reducible] noncomputable def ec26791_2104_1_81 :
    Nat :=
  Nat.add ec26791_2104_1_65 ec26791_2104_1_51

theorem ec26791_2104_1_82 :
    @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 40000000004) ec26791_2104_1_10 ec26791_2104_1_75 ec26791_2104_1_10 ec26791_2104_1_75 :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.full (nat_lit 40000000004) ec26791_2104_1_10 ec26791_2104_1_75

theorem ec26791_2104_1_83 :
    ∀ (d : Nat) (x : Real) (t : OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 40000000004) d), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 40000000004) ec26791_2104_1_10 ec26791_2104_1_75 (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 40000000004) d) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 40000000004) d x t) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 40000000004) ec26791_2104_1_10 ec26791_2104_1_75) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg x) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.neg ec26791_2104_1_10 d) :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.atomM (nat_lit 40000000004) ec26791_2104_1_10 ec26791_2104_1_75

@[reducible] noncomputable def ec26791_2104_1_86 :
    Nat :=
  Nat.add ec26791_2104_1_61 ec26791_2104_1_55

@[reducible] noncomputable def ec26791_2104_1_87 :
    Nat :=
  ec26791_2104_1_4 ec26791_2104_1_81

@[reducible] noncomputable def ec26791_2104_1_88 :
    Nat :=
  Nat.add ec26791_2104_1_57 ec26791_2104_1_64

@[reducible] noncomputable def ec26791_2104_1_89 :
    Nat :=
  ec26791_2104_1_4 ec26791_2104_1_86

@[reducible] noncomputable def ec26791_2104_1_90 :
    Nat :=
  ec26791_2104_1_4 ec26791_2104_1_88

@[reducible] noncomputable def ec26791_2104_1_91 :
    Nat :=
  Nat.add ec26791_2104_1_56 ec26791_2104_1_70

@[reducible] noncomputable def ec26791_2104_1_93 :
    Nat :=
  Nat.mul (Nat.succ (nat_lit 24)) ec26791_2104_1_91

@[reducible] noncomputable def ec26791_2104_1_95 :
    Nat :=
  Nat.add ec26791_2104_1_73 ec26791_2104_1_72

@[reducible] noncomputable def ec26791_2104_1_96 :
    Nat :=
  Nat.add ec26791_2104_1_93 ec26791_2104_1_50

@[reducible] noncomputable def ec26791_2104_1_98 :
    Nat :=
  Nat.add ec26791_2104_1_79 ec26791_2104_1_87

@[reducible] noncomputable def ec26791_2104_1_99 :
    Nat :=
  Nat.add ec26791_2104_1_90 ec26791_2104_1_78

theorem ec26791_2104_1_101 :
    @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 40000000004) ec26791_2104_1_10 ec26791_2104_1_75 ec26791_2104_1_2 ec26791_2104_1_27 :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.tail (nat_lit 40000000004) ec26791_2104_1_10 ec26791_2104_1_75 ec26791_2104_1_2 ec26791_2104_1_68 ec26791_2104_1_27 ec26791_2104_1_82

@[reducible] noncomputable def ec26791_2104_1_103 :
    Nat :=
  Nat.add ec26791_2104_1_89 ec26791_2104_1_98

@[reducible] noncomputable def ec26791_2104_1_104 :
    Nat :=
  Nat.add ec26791_2104_1_96 ec26791_2104_1_95

theorem ec26791_2104_1_106 :
    ∀ (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) (d : Nat) (x : Real) (t : OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 654360006946716) d), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 654360006946716) ec26791_2104_1_34 (ec26791_2104_1_105 g) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 654360006946716) d) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 654360006946716) d x t) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 654360006946716) ec26791_2104_1_34 (ec26791_2104_1_105 g)) x (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.pos ec26791_2104_1_34 d) :=
  fun (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.atomP (nat_lit 654360006946716) ec26791_2104_1_34 (ec26791_2104_1_105 g)

theorem ec26791_2104_1_107 :
    ∀ (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) (d : Nat) (x : Real) (t : OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 654360006946716) d), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 654360006946716) ec26791_2104_1_34 (ec26791_2104_1_105 g) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 654360006946716) d) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 654360006946716) d x t) → @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 654360006946716) ec26791_2104_1_34 (ec26791_2104_1_105 g) d t :=
  fun (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.tail (nat_lit 654360006946716) ec26791_2104_1_34 (ec26791_2104_1_105 g)

theorem ec26791_2104_1_108 :
    ∀ (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) (d : Nat) (x : Real) (t : OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 654360006946716) d), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 654360006946716) ec26791_2104_1_34 (ec26791_2104_1_105 g) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 654360006946716) d) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 654360006946716) d x t) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 654360006946716) ec26791_2104_1_34 (ec26791_2104_1_105 g)) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg x) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.neg ec26791_2104_1_34 d) :=
  fun (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.atomM (nat_lit 654360006946716) ec26791_2104_1_34 (ec26791_2104_1_105 g)

theorem ec26791_2104_1_110 :
    ∀ (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 654360006946716) ec26791_2104_1_34 (ec26791_2104_1_105 g) ec26791_2104_1_34 (ec26791_2104_1_105 g) :=
  fun (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.full (nat_lit 654360006946716) ec26791_2104_1_34 (ec26791_2104_1_105 g)

theorem ec26791_2104_1_111 :
    ∀ (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) (x y : Real) (k l : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec26791_2104_1_109 g) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg x) k → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec26791_2104_1_109 g) y l → @LE.le.{0} Real Real.instLE x y → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec26791_2104_1_109 g) (Nat.add k l) Bool.false :=
  fun (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.ofLE (ec26791_2104_1_109 g)

theorem ec26791_2104_1_112 :
    ∀ (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) (x y : Real) (k l : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec26791_2104_1_109 g) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg x) k → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec26791_2104_1_109 g) y l → @Eq.{1} Real y x → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec26791_2104_1_109 g) (Nat.add k l) Bool.false :=
  fun (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.ofEqRev (ec26791_2104_1_109 g)

theorem ec26791_2104_1_113 :
    ∀ (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) (x y : Real) (k l : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec26791_2104_1_109 g) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg x) k → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec26791_2104_1_109 g) y l → @LT.lt.{0} Real Real.instLT x y → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec26791_2104_1_109 g) (Nat.add k l) Bool.true :=
  fun (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.ofLT (ec26791_2104_1_109 g)

theorem ec26791_2104_1_114 :
    ∀ (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) (x : Real) (k n : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec26791_2104_1_109 g) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg x) k → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec26791_2104_1_109 g) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale n x)) (Nat.mul n k) :=
  fun (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.scaleM (ec26791_2104_1_109 g)

theorem ec26791_2104_1_115 :
    ∀ (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) (k : Nat) (s : Bool) (n : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec26791_2104_1_109 g) k s → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec26791_2104_1_109 g) (Nat.mul (Nat.succ n) k) s :=
  fun (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.mul (ec26791_2104_1_109 g)

theorem ec26791_2104_1_116 :
    ∀ (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) (x : Real) (k n : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec26791_2104_1_109 g) x k → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec26791_2104_1_109 g) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale n x) (Nat.mul n k) :=
  fun (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.scaleP (ec26791_2104_1_109 g)

theorem ec26791_2104_1_117 :
    ∀ (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) (k l : Nat) (s t : Bool), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec26791_2104_1_109 g) k s → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec26791_2104_1_109 g) l t → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec26791_2104_1_109 g) (Nat.add k l) (Bool.or s t) :=
  fun (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.sum (ec26791_2104_1_109 g)

@[reducible] noncomputable def ec26791_2104_1_118 :
    Nat :=
  Nat.add ec26791_2104_1_99 ec26791_2104_1_103

theorem ec26791_2104_1_119 :
    ∀ (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 654360006946716) ec26791_2104_1_34 (ec26791_2104_1_105 g) ec26791_2104_1_32 (ec26791_2104_1_102 g) :=
  fun (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) ↦ ec26791_2104_1_107 g ec26791_2104_1_32 (ec26791_2104_1_66 g) (ec26791_2104_1_102 g) (ec26791_2104_1_110 g)

theorem ec26791_2104_1_120 :
    ∀ (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 654360006946716) ec26791_2104_1_34 (ec26791_2104_1_105 g) ec26791_2104_1_30 (ec26791_2104_1_100 g) :=
  fun (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) ↦ ec26791_2104_1_107 g ec26791_2104_1_30 (ec26791_2104_1_31 g) (ec26791_2104_1_100 g) (ec26791_2104_1_119 g)

theorem ec26791_2104_1_121 :
    ∀ (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 654360006946716) ec26791_2104_1_34 (ec26791_2104_1_105 g) ec26791_2104_1_26 (ec26791_2104_1_97 g) :=
  fun (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) ↦ ec26791_2104_1_107 g ec26791_2104_1_26 (ec26791_2104_1_67 g) (ec26791_2104_1_97 g) (ec26791_2104_1_120 g)

theorem ec26791_2104_1_122 :
    ∀ (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 654360006946716) ec26791_2104_1_34 (ec26791_2104_1_105 g) ec26791_2104_1_23 (ec26791_2104_1_94 g) :=
  fun (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) ↦ ec26791_2104_1_107 g ec26791_2104_1_23 (ec26791_2104_1_5 g) (ec26791_2104_1_94 g) (ec26791_2104_1_121 g)

theorem ec26791_2104_1_123 :
    ∀ (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 654360006946716) ec26791_2104_1_34 (ec26791_2104_1_105 g) ec26791_2104_1_16 (ec26791_2104_1_85 g) :=
  fun (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) ↦ ec26791_2104_1_107 g ec26791_2104_1_16 (ec26791_2104_1_46 g) (ec26791_2104_1_85 g) (ec26791_2104_1_122 g)

theorem ec26791_2104_1_124 :
    ∀ (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 654360006946716) ec26791_2104_1_34 (ec26791_2104_1_105 g) ec26791_2104_1_9 ec26791_2104_1_74 :=
  fun (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) ↦ ec26791_2104_1_107 g ec26791_2104_1_9 (OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement.R g) ec26791_2104_1_74 (ec26791_2104_1_123 g)

theorem ec26791_2104_1_125 :
    ∀ (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 654360006946716) ec26791_2104_1_34 (ec26791_2104_1_105 g)) (OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement.R g) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.pos ec26791_2104_1_34 ec26791_2104_1_9) :=
  fun (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) ↦ ec26791_2104_1_106 g ec26791_2104_1_9 (OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement.R g) ec26791_2104_1_74 (ec26791_2104_1_123 g)

theorem ec26791_2104_1_126 :
    ∀ (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 654360006946716) ec26791_2104_1_34 (ec26791_2104_1_105 g) ec26791_2104_1_1 ec26791_2104_1_24 :=
  fun (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) ↦ ec26791_2104_1_107 g ec26791_2104_1_1 ec26791_2104_1_68 ec26791_2104_1_24 (ec26791_2104_1_124 g)

theorem ec26791_2104_1_127 :
    ∀ (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 654360006946716) ec26791_2104_1_34 (ec26791_2104_1_105 g)) ec26791_2104_1_13 (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.pos ec26791_2104_1_34 (nat_lit 1)) :=
  fun (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) ↦ ec26791_2104_1_106 g (nat_lit 1) ec26791_2104_1_13 (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.nil (nat_lit 654360006946716)) (ec26791_2104_1_126 g)

lemma n_le : (g.scale.n : ℝ) ≤ g.size := by
  unfold size
  apply le_mul_of_one_le_right (by positivity)
  exact one_le_pow₀ ((by norm_num : (1 : ℝ) ≤ 10 ^ 10).trans g.scale.hS)

@[reducible] noncomputable def ec26791_2686_1_35 :
    Nat → Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.pos ec26791_2686_1_23

@[reducible] noncomputable def ec26791_2686_1_44 :
    Nat → Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.neg ec26791_2686_1_23

@[reducible] noncomputable def ec26791_2686_1_55 :
    Nat :=
  ec26791_2686_1_44 (nat_lit 1)

@[reducible] noncomputable def ec26791_2686_1_59 :
    Nat :=
  ec26791_2686_1_35 (nat_lit 1)

@[reducible] noncomputable def ec26791_2686_1_62 :
    Nat → Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.neg ec26791_2686_1_50

@[reducible] noncomputable def ec26791_2686_1_63 :
    Nat → Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.pos ec26791_2686_1_50

@[reducible] noncomputable def ec26791_2686_1_64 :
    Nat → Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.pos ec26791_2686_1_49

@[reducible] noncomputable def ec26791_2686_1_66 :
    Nat → Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.neg ec26791_2686_1_51

@[reducible] noncomputable def ec26791_2686_1_67 :
    Nat → Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.neg ec26791_2686_1_60

@[reducible] noncomputable def ec26791_2686_1_68 :
    Nat → Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.pos ec26791_2686_1_54

@[reducible] noncomputable def ec26791_2686_1_69 :
    Nat → Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.neg ec26791_2686_1_61

@[reducible] noncomputable def ec26791_2686_1_72 :
    Nat → Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.pos ec26791_2686_1_60

@[reducible] noncomputable def ec26791_2686_1_74 :
    Nat → Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.pos ec26791_2686_1_61

@[reducible] noncomputable def ec26791_2686_1_75 :
    Nat → Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.neg ec26791_2686_1_54

@[reducible] noncomputable def ec26791_2686_1_76 :
    Nat → Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.pos ec26791_2686_1_52

@[reducible] noncomputable def ec26791_2686_1_77 :
    Nat → Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.pos ec26791_2686_1_51

@[reducible] noncomputable def ec26791_2686_1_79 :
    Nat → Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.neg ec26791_2686_1_58

@[reducible] noncomputable def ec26791_2686_1_81 :
    Nat → Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.pos ec26791_2686_1_58

@[reducible] noncomputable def ec26791_2686_1_83 :
    Nat → Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.neg ec26791_2686_1_52

@[reducible] noncomputable def ec26791_2686_1_85 :
    Nat → Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.neg ec26791_2686_1_49

theorem ec26791_2686_1_86 :
    ∀ (s : OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 9012) ec26791_2686_1_58) (d : Nat) (x : Real) (t : OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 9012) d), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 9012) ec26791_2686_1_58 s (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 9012) d) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 9012) d x t) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 9012) ec26791_2686_1_58 s) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg x) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.neg ec26791_2686_1_58 d) :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.atomM (nat_lit 9012) ec26791_2686_1_58

theorem ec26791_2686_1_87 :
    ∀ (s : OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 18044) ec26791_2686_1_50) (d : Nat) (x : Real) (t : OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 18044) d), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 18044) ec26791_2686_1_50 s (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 18044) d) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 18044) d x t) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 18044) ec26791_2686_1_50 s) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg x) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.neg ec26791_2686_1_50 d) :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.atomM (nat_lit 18044) ec26791_2686_1_50

@[reducible] noncomputable def ec26791_2686_1_88 :
    Nat :=
  ec26791_2686_1_69 (nat_lit 1)

theorem ec26791_2686_1_90 :
    ∀ (s : OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 18044) ec26791_2686_1_50) (d : Nat) (x : Real) (t : OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 18044) d), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 18044) ec26791_2686_1_50 s (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 18044) d) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 18044) d x t) → @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 18044) ec26791_2686_1_50 s d t :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.tail (nat_lit 18044) ec26791_2686_1_50

@[reducible] noncomputable def ec26791_2686_1_91 :
    Nat :=
  Nat.mul (nat_lit 10000000000) ec26791_2686_1_55

@[reducible] noncomputable def ec26791_2686_1_92 :
    Nat :=
  Nat.add (nat_lit 0) ec26791_2686_1_59

theorem ec26791_2686_1_93 :
    ∀ (s : OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 18044) ec26791_2686_1_50) (d : Nat) (x : Real) (t : OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 18044) d), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 18044) ec26791_2686_1_50 s (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 18044) d) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 18044) d x t) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 18044) ec26791_2686_1_50 s) x (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.pos ec26791_2686_1_50 d) :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.atomP (nat_lit 18044) ec26791_2686_1_50

@[reducible] noncomputable def ec26791_2686_1_95 :
    Nat :=
  ec26791_2686_1_66 (nat_lit 1)

@[reducible] noncomputable def ec26791_2686_1_96 :
    Nat :=
  ec26791_2686_1_81 (nat_lit 1)

theorem ec26791_2686_1_97 :
    ∀ (s : OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 9012) ec26791_2686_1_58) (d : Nat) (x : Real) (t : OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 9012) d), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 9012) ec26791_2686_1_58 s (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 9012) d) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 9012) d x t) → @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 9012) ec26791_2686_1_58 s d t :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.tail (nat_lit 9012) ec26791_2686_1_58

@[reducible] noncomputable def ec26791_2686_1_98 :
    Nat :=
  ec26791_2686_1_35 ec26791_2686_1_3

@[reducible] noncomputable def ec26791_2686_1_99 :
    Nat :=
  ec26791_2686_1_79 (nat_lit 1)

theorem ec26791_2686_1_100 :
    ∀ (s : OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 18044) ec26791_2686_1_50), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 18044) ec26791_2686_1_50 s ec26791_2686_1_50 s :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.full (nat_lit 18044) ec26791_2686_1_50

@[reducible] noncomputable def ec26791_2686_1_101 :
    Nat :=
  ec26791_2686_1_64 (nat_lit 1)

theorem ec26791_2686_1_102 :
    ∀ (s : OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 9012) ec26791_2686_1_58) (d : Nat) (x : Real) (t : OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 9012) d), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 9012) ec26791_2686_1_58 s (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 9012) d) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 9012) d x t) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 9012) ec26791_2686_1_58 s) x (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.pos ec26791_2686_1_58 d) :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.atomP (nat_lit 9012) ec26791_2686_1_58

@[reducible] noncomputable def ec26791_2686_1_103 :
    Nat :=
  ec26791_2686_1_68 (nat_lit 1)

@[reducible] noncomputable def ec26791_2686_1_105 :
    Nat :=
  ec26791_2686_1_72 (nat_lit 1)

@[reducible] noncomputable def ec26791_2686_1_107 :
    Nat :=
  ec26791_2686_1_85 (nat_lit 1)

@[reducible] noncomputable def ec26791_2686_1_108 :
    Nat :=
  ec26791_2686_1_77 (nat_lit 1)

theorem ec26791_2686_1_109 :
    ∀ (slots : OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 9012) ec26791_2686_1_58) (k : Nat) (x y : Real) (kx ky : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 9012) ec26791_2686_1_58 slots) x kx → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 9012) ec26791_2686_1_58 slots) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg y) ky → ∀ (n : Nat), @Eq.{1} Bool (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.check (nat_lit 9012) ec26791_2686_1_58 (Nat.add k (Nat.mul (Nat.succ n) (Nat.add ky kx)))) Bool.true → ∀ (s : Bool), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 9012) ec26791_2686_1_58 slots) k s → @LE.le.{0} Real Real.instLE x y :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.concludeLE (nat_lit 9012) ec26791_2686_1_58

@[reducible] noncomputable def ec26791_2686_1_110 :
    Nat :=
  ec26791_2686_1_63 (nat_lit 1)

@[reducible] noncomputable def ec26791_2686_1_111 :
    Nat :=
  ec26791_2686_1_83 (nat_lit 1)

theorem ec26791_2686_1_112 :
    ∀ (s : OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 9012) ec26791_2686_1_58), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 9012) ec26791_2686_1_58 s ec26791_2686_1_58 s :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.full (nat_lit 9012) ec26791_2686_1_58

@[reducible] noncomputable def ec26791_2686_1_113 :
    Nat :=
  ec26791_2686_1_76 (nat_lit 1)

@[reducible] noncomputable def ec26791_2686_1_114 :
    Nat :=
  ec26791_2686_1_62 (nat_lit 1)

@[reducible] noncomputable def ec26791_2686_1_115 :
    Nat :=
  ec26791_2686_1_75 (nat_lit 1)

@[reducible] noncomputable def ec26791_2686_1_116 :
    Nat :=
  ec26791_2686_1_74 (nat_lit 1)

@[reducible] noncomputable def ec26791_2686_1_117 :
    Nat :=
  ec26791_2686_1_67 (nat_lit 1)

@[reducible] noncomputable def ec26791_2686_1_118 :
    Nat → Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.pos ec26791_2686_1_104

@[reducible] noncomputable def ec26791_2686_1_119 :
    Nat → Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.neg ec26791_2686_1_104

@[reducible] noncomputable def ec26791_2686_1_120 :
    Nat → Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.neg ec26791_2686_1_89

@[reducible] noncomputable def ec26791_2686_1_121 :
    Nat → Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.pos ec26791_2686_1_89

@[reducible] noncomputable def ec26791_2686_1_122 :
    Nat :=
  Nat.mul (nat_lit 53125) ec26791_2686_1_88

@[reducible] noncomputable def ec26791_2686_1_124 :
    Nat :=
  ec26791_2686_1_118 (nat_lit 1)

@[reducible] noncomputable def ec26791_2686_1_125 :
    Nat :=
  Nat.mul (nat_lit 595) ec26791_2686_1_103

@[reducible] noncomputable def ec26791_2686_1_126 :
    Nat :=
  ec26791_2686_1_62 ec26791_2686_1_4

@[reducible] noncomputable def ec26791_2686_1_128 :
    Nat :=
  Nat.mul (nat_lit 2125) ec26791_2686_1_117

@[reducible] noncomputable def ec26791_2686_1_129 :
    Nat :=
  ec26791_2686_1_67 ec26791_2686_1_1

@[reducible] noncomputable def ec26791_2686_1_133 :
    Nat :=
  ec26791_2686_1_120 (nat_lit 1)

@[reducible] noncomputable def ec26791_2686_1_135 :
    Nat :=
  Nat.mul (nat_lit 4255) ec26791_2686_1_116

@[reducible] noncomputable def ec26791_2686_1_138 :
    Nat :=
  ec26791_2686_1_64 ec26791_2686_1_2

@[reducible] noncomputable def ec26791_2686_1_139 :
    Nat :=
  ec26791_2686_1_79 ec26791_2686_1_11

@[reducible] noncomputable def ec26791_2686_1_140 :
    Nat :=
  ec26791_2686_1_119 (nat_lit 1)

@[reducible] noncomputable def ec26791_2686_1_141 :
    Nat :=
  ec26791_2686_1_77 ec26791_2686_1_6

@[reducible] noncomputable def ec26791_2686_1_142 :
    Nat :=
  Nat.add (nat_lit 0) ec26791_2686_1_116

@[reducible] noncomputable def ec26791_2686_1_144 :
    Nat :=
  Nat.mul (nat_lit 2125) ec26791_2686_1_96

@[reducible] noncomputable def ec26791_2686_1_145 :
    Nat :=
  ec26791_2686_1_63 ec26791_2686_1_4

@[reducible] noncomputable def ec26791_2686_1_146 :
    Nat :=
  ec26791_2686_1_81 ec26791_2686_1_11

@[reducible] noncomputable def ec26791_2686_1_147 :
    Nat :=
  Nat.mul (nat_lit 297) ec26791_2686_1_107

@[reducible] noncomputable def ec26791_2686_1_150 :
    Nat :=
  ec26791_2686_1_75 ec26791_2686_1_9

@[reducible] noncomputable def ec26791_2686_1_151 :
    Nat :=
  ec26791_2686_1_85 ec26791_2686_1_2

@[reducible] noncomputable def ec26791_2686_1_152 :
    Nat :=
  ec26791_2686_1_83 ec26791_2686_1_13

@[reducible] noncomputable def ec26791_2686_1_153 :
    Nat :=
  Nat.mul (nat_lit 4255) ec26791_2686_1_114

@[reducible] noncomputable def ec26791_2686_1_154 :
    Nat :=
  ec26791_2686_1_76 ec26791_2686_1_13

@[reducible] noncomputable def ec26791_2686_1_155 :
    Nat :=
  ec26791_2686_1_66 ec26791_2686_1_6

@[reducible] noncomputable def ec26791_2686_1_156 :
    Nat :=
  ec26791_2686_1_74 ec26791_2686_1_5

@[reducible] noncomputable def ec26791_2686_1_157 :
    Nat :=
  ec26791_2686_1_121 (nat_lit 1)

@[reducible] noncomputable def ec26791_2686_1_158 :
    Nat :=
  Nat.mul (nat_lit 2125) ec26791_2686_1_99

@[reducible] noncomputable def ec26791_2686_1_159 :
    Nat :=
  Nat.mul (nat_lit 4255) ec26791_2686_1_110

@[reducible] noncomputable def ec26791_2686_1_161 :
    Nat :=
  ec26791_2686_1_69 ec26791_2686_1_5

@[reducible] noncomputable def ec26791_2686_1_162 :
    Nat :=
  ec26791_2686_1_68 ec26791_2686_1_9

@[reducible] noncomputable def ec26791_2686_1_163 :
    Nat :=
  ec26791_2686_1_72 ec26791_2686_1_1

@[reducible] noncomputable def ec26791_2686_1_164 :
    Nat :=
  Nat.mul (Nat.succ (nat_lit 9999999999)) ec26791_2686_1_92

theorem ec26791_2686_1_168 :
    ∀ (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement), And (@LT.lt.{0} Real Real.instLT (@OfNat.ofNat.{0} Real (nat_lit 0) (@Zero.toOfNat0.{0} Real Real.instZero)) (OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement.R g) → @LT.lt.{0} Real Real.instLT (@OfNat.ofNat.{0} Real (nat_lit 0) (@Zero.toOfNat0.{0} Real Real.instZero)) (@HPow.hPow.{0, 0, 0} Real Nat Real (@instHPow.{0, 0} Real Nat (@NPow.toPow.{0} Real (@Monoid.toNPow.{0} Real Real.instMonoid))) (OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement.R g) ec26791_2686_1_25)) (And (@Eq.{1} Real (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.true (@HPow.hPow.{0, 0, 0} Real Nat Real (@instHPow.{0, 0} Real Nat (@NPow.toPow.{0} Real (@Monoid.toNPow.{0} Real Real.instMonoid))) (OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement.R g) ec26791_2686_1_25)) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale ec26791_2686_1_25 (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.true (OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement.R g)))) (@LE.le.{0} Real Real.instLE (@OfNat.ofNat.{0} Real (nat_lit 0) (@Zero.toOfNat0.{0} Real Real.instZero)) (OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement.R g) → @LE.le.{0} Real Real.instLE (OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement.R g) (@OfNat.ofNat.{0} Real (nat_lit 0) (@Zero.toOfNat0.{0} Real Real.instZero)) → @Eq.{1} Real (@HPow.hPow.{0, 0, 0} Real Nat Real (@instHPow.{0, 0} Real Nat (@NPow.toPow.{0} Real (@Monoid.toNPow.{0} Real Real.instMonoid))) (OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement.R g) ec26791_2686_1_25) (@OfNat.ofNat.{0} Real (nat_lit 0) (@Zero.toOfNat0.{0} Real Real.instZero)))) :=
  fun (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) ↦ (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.npowLit Bool.true (OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement.R g) ec26791_2686_1_25 (@Eq.refl.{1} Bool Bool.true)).2

@[reducible] noncomputable def ec26791_2686_1_169 :
    Nat :=
  Nat.mul (nat_lit 16) ec26791_2686_1_156

@[reducible] noncomputable def ec26791_2686_1_170 :
    Nat :=
  ec26791_2686_1_72 ec26791_2686_1_27

@[reducible] noncomputable def ec26791_2686_1_171 :
    Nat :=
  ec26791_2686_1_66 ec26791_2686_1_28

@[reducible] noncomputable def ec26791_2686_1_172 :
    Nat :=
  Nat.mul (nat_lit 595) ec26791_2686_1_141

@[reducible] noncomputable def ec26791_2686_1_173 :
    Nat :=
  Nat.mul (nat_lit 128) ec26791_2686_1_145

@[reducible] noncomputable def ec26791_2686_1_174 :
    Nat :=
  ec26791_2686_1_76 ec26791_2686_1_26

@[reducible] noncomputable def ec26791_2686_1_175 :
    Nat :=
  ec26791_2686_1_121 ec26791_2686_1_7

@[reducible] noncomputable def ec26791_2686_1_176 :
    Nat :=
  ec26791_2686_1_62 ec26791_2686_1_20

@[reducible] noncomputable def ec26791_2686_1_177 :
    Nat :=
  ec26791_2686_1_79 ec26791_2686_1_29

@[reducible] noncomputable def ec26791_2686_1_178 :
    Nat :=
  ec26791_2686_1_68 ec26791_2686_1_30

@[reducible] noncomputable def ec26791_2686_1_179 :
    Nat :=
  Nat.mul (nat_lit 2975) ec26791_2686_1_157

@[reducible] noncomputable def ec26791_2686_1_180 :
    Nat :=
  Nat.mul (nat_lit 594) ec26791_2686_1_152

@[reducible] noncomputable def ec26791_2686_1_181 :
    Nat :=
  ec26791_2686_1_118 ec26791_2686_1_12

@[reducible] noncomputable def ec26791_2686_1_182 :
    Nat :=
  ec26791_2686_1_69 ec26791_2686_1_33

@[reducible] noncomputable def ec26791_2686_1_183 :
    Nat :=
  ec26791_2686_1_83 ec26791_2686_1_26

@[reducible] noncomputable def ec26791_2686_1_184 :
    Nat :=
  ec26791_2686_1_67 ec26791_2686_1_27

@[reducible] noncomputable def ec26791_2686_1_185 :
    Nat :=
  ec26791_2686_1_81 ec26791_2686_1_29

@[reducible] noncomputable def ec26791_2686_1_186 :
    Nat :=
  ec26791_2686_1_77 ec26791_2686_1_28

@[reducible] noncomputable def ec26791_2686_1_187 :
    Nat :=
  ec26791_2686_1_119 ec26791_2686_1_12

@[reducible] noncomputable def ec26791_2686_1_188 :
    Nat :=
  ec26791_2686_1_64 ec26791_2686_1_21

@[reducible] noncomputable def ec26791_2686_1_189 :
    Nat :=
  ec26791_2686_1_75 ec26791_2686_1_30

@[reducible] noncomputable def ec26791_2686_1_190 :
    Nat :=
  Nat.mul (nat_lit 64) ec26791_2686_1_139

@[reducible] noncomputable def ec26791_2686_1_191 :
    Nat :=
  ec26791_2686_1_120 ec26791_2686_1_7

@[reducible] noncomputable def ec26791_2686_1_192 :
    Nat :=
  ec26791_2686_1_85 ec26791_2686_1_21

@[reducible] noncomputable def ec26791_2686_1_193 :
    Nat :=
  ec26791_2686_1_74 ec26791_2686_1_33

@[reducible] noncomputable def ec26791_2686_1_194 :
    Nat :=
  ec26791_2686_1_63 ec26791_2686_1_20

@[reducible] noncomputable def ec26791_2686_1_195 :
    Nat :=
  Nat.mul (nat_lit 1485) ec26791_2686_1_140

@[reducible] noncomputable def ec26791_2686_1_196 :
    Nat :=
  Nat.mul (Nat.succ (nat_lit 6731919)) ec26791_2686_1_142

@[reducible] noncomputable def ec26791_2686_1_197 :
    Nat :=
  Nat.mul (nat_lit 64) ec26791_2686_1_185

@[reducible] noncomputable def ec26791_2686_1_198 :
    Nat :=
  Nat.mul (nat_lit 256) ec26791_2686_1_189

@[reducible] noncomputable def ec26791_2686_1_199 :
    Nat :=
  Nat.mul (nat_lit 128) ec26791_2686_1_182

@[reducible] noncomputable def ec26791_2686_1_200 :
    Nat :=
  Nat.mul (nat_lit 128) ec26791_2686_1_188

@[reducible] noncomputable def ec26791_2686_1_201 :
    Nat :=
  Nat.mul (nat_lit 10) ec26791_2686_1_178

@[reducible] noncomputable def ec26791_2686_1_202 :
    Nat :=
  Nat.mul (nat_lit 256) ec26791_2686_1_174

@[reducible] noncomputable def ec26791_2686_1_203 :
    Nat :=
  Nat.mul (nat_lit 10) ec26791_2686_1_192

@[reducible] noncomputable def ec26791_2686_1_204 :
    Nat :=
  ec26791_2686_1_121 ec26791_2686_1_32

@[reducible] noncomputable def ec26791_2686_1_205 :
    Nat :=
  Nat.mul (nat_lit 128) ec26791_2686_1_176

@[reducible] noncomputable def ec26791_2686_1_206 :
    Nat :=
  Nat.mul (nat_lit 64) ec26791_2686_1_170

@[reducible] noncomputable def ec26791_2686_1_207 :
    Nat :=
  Nat.mul (nat_lit 256) ec26791_2686_1_171

@[reducible] noncomputable def ec26791_2686_1_208 :
    Nat :=
  ec26791_2686_1_118 ec26791_2686_1_34

@[reducible] noncomputable def ec26791_2686_1_209 :
    Nat :=
  ec26791_2686_1_120 ec26791_2686_1_32

@[reducible] noncomputable def ec26791_2686_1_210 :
    Nat :=
  Nat.mul (nat_lit 100) ec26791_2686_1_184

@[reducible] noncomputable def ec26791_2686_1_211 :
    Nat :=
  ec26791_2686_1_119 ec26791_2686_1_34

@[reducible] noncomputable def ec26791_2686_1_212 :
    Nat :=
  Nat.mul (nat_lit 10) ec26791_2686_1_211

@[reducible] noncomputable def ec26791_2686_1_213 :
    Nat :=
  ec26791_2686_1_119 ec26791_2686_1_57

@[reducible] noncomputable def ec26791_2686_1_214 :
    Nat :=
  ec26791_2686_1_121 ec26791_2686_1_48

@[reducible] noncomputable def ec26791_2686_1_215 :
    Nat :=
  Nat.mul (nat_lit 10) ec26791_2686_1_204

@[reducible] noncomputable def ec26791_2686_1_216 :
    Nat :=
  ec26791_2686_1_120 ec26791_2686_1_48

@[reducible] noncomputable def ec26791_2686_1_217 :
    Nat :=
  ec26791_2686_1_118 ec26791_2686_1_57

@[reducible] noncomputable def ec26791_2686_1_219 :
    Nat :=
  Nat.mul (nat_lit 128) ec26791_2686_1_216

@[reducible] noncomputable def ec26791_2686_1_220 :
    Nat :=
  Nat.add ec26791_2686_1_91 ec26791_2686_1_98

@[reducible] noncomputable def ec26791_2686_1_222 :
    Nat :=
  Nat.mul (nat_lit 64) ec26791_2686_1_217

@[reducible] noncomputable def ec26791_2686_1_230 :
    Nat :=
  Nat.add ec26791_2686_1_111 ec26791_2686_1_154

@[reducible] noncomputable def ec26791_2686_1_231 :
    Nat :=
  Nat.add ec26791_2686_1_155 ec26791_2686_1_108

@[reducible] noncomputable def ec26791_2686_1_234 :
    Nat :=
  Nat.mul (Nat.succ (nat_lit 594)) ec26791_2686_1_231

@[reducible] noncomputable def ec26791_2686_1_236 :
    Nat :=
  Nat.add ec26791_2686_1_122 ec26791_2686_1_169

@[reducible] noncomputable def ec26791_2686_1_237 :
    Nat :=
  Nat.add ec26791_2686_1_177 ec26791_2686_1_146

@[reducible] noncomputable def ec26791_2686_1_238 :
    Nat :=
  Nat.add ec26791_2686_1_126 ec26791_2686_1_194

@[reducible] noncomputable def ec26791_2686_1_239 :
    Nat :=
  Nat.add ec26791_2686_1_161 ec26791_2686_1_193

@[reducible] noncomputable def ec26791_2686_1_241 :
    Nat :=
  Nat.add ec26791_2686_1_210 ec26791_2686_1_163

@[reducible] noncomputable def ec26791_2686_1_242 :
    Nat :=
  Nat.add ec26791_2686_1_128 ec26791_2686_1_206

@[reducible] noncomputable def ec26791_2686_1_243 :
    Nat :=
  Nat.add ec26791_2686_1_158 ec26791_2686_1_197

@[reducible] noncomputable def ec26791_2686_1_245 :
    Nat :=
  Nat.add ec26791_2686_1_209 ec26791_2686_1_157

@[reducible] noncomputable def ec26791_2686_1_247 :
    Nat :=
  Nat.add ec26791_2686_1_205 ec26791_2686_1_159

@[reducible] noncomputable def ec26791_2686_1_248 :
    Nat :=
  Nat.add ec26791_2686_1_198 ec26791_2686_1_125

@[reducible] noncomputable def ec26791_2686_1_249 :
    Nat :=
  Nat.add ec26791_2686_1_150 ec26791_2686_1_201

@[reducible] noncomputable def ec26791_2686_1_250 :
    Nat :=
  Nat.add ec26791_2686_1_199 ec26791_2686_1_135

@[reducible] noncomputable def ec26791_2686_1_251 :
    Nat :=
  ec26791_2686_1_0 ec26791_2686_1_238

@[reducible] noncomputable def ec26791_2686_1_252 :
    Nat :=
  ec26791_2686_1_0 ec26791_2686_1_236

@[reducible] noncomputable def ec26791_2686_1_253 :
    Nat :=
  ec26791_2686_1_10 ec26791_2686_1_237

@[reducible] noncomputable def ec26791_2686_1_254 :
    Nat :=
  Nat.mul (Nat.succ (nat_lit 2047)) ec26791_2686_1_239

@[reducible] noncomputable def ec26791_2686_1_255 :
    Nat :=
  Nat.add ec26791_2686_1_207 ec26791_2686_1_172

@[reducible] noncomputable def ec26791_2686_1_258 :
    Nat :=
  ec26791_2686_1_8 ec26791_2686_1_248

@[reducible] noncomputable def ec26791_2686_1_262 :
    Nat :=
  ec26791_2686_1_10 ec26791_2686_1_241

@[reducible] noncomputable def ec26791_2686_1_263 :
    Nat :=
  Nat.mul (Nat.succ (nat_lit 1279)) ec26791_2686_1_245

@[reducible] noncomputable def ec26791_2686_1_264 :
    Nat :=
  Nat.mul (Nat.succ (nat_lit 15)) ec26791_2686_1_250

@[reducible] noncomputable def ec26791_2686_1_265 :
    Nat :=
  Nat.mul (Nat.succ (nat_lit 255)) ec26791_2686_1_249

@[reducible] noncomputable def ec26791_2686_1_266 :
    Nat :=
  Nat.mul (Nat.succ (nat_lit 99)) ec26791_2686_1_242

@[reducible] noncomputable def ec26791_2686_1_273 :
    Nat :=
  Nat.add ec26791_2686_1_219 ec26791_2686_1_179

@[reducible] noncomputable def ec26791_2686_1_275 :
    Nat :=
  Nat.add ec26791_2686_1_215 ec26791_2686_1_214

theorem ec26791_2686_1_282 :
    @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 35064) ec26791_2686_1_54 ec26791_2686_1_270 ec26791_2686_1_54 ec26791_2686_1_270 :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.full (nat_lit 35064) ec26791_2686_1_54 ec26791_2686_1_270

theorem ec26791_2686_1_284 :
    ∀ (d : Nat) (x : Real) (t : OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 35064) d), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 35064) ec26791_2686_1_54 ec26791_2686_1_270 (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 35064) d) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 35064) d x t) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 35064) ec26791_2686_1_54 ec26791_2686_1_270) x (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.pos ec26791_2686_1_54 d) :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.atomP (nat_lit 35064) ec26791_2686_1_54 ec26791_2686_1_270

theorem ec26791_2686_1_285 :
    ∀ (d : Nat) (x : Real) (t : OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 35064) d), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 35064) ec26791_2686_1_54 ec26791_2686_1_270 (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 35064) d) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 35064) d x t) → @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 35064) ec26791_2686_1_54 ec26791_2686_1_270 d t :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.tail (nat_lit 35064) ec26791_2686_1_54 ec26791_2686_1_270

theorem ec26791_2686_1_290 :
    ∀ (d : Nat) (x : Real) (t : OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 35064) d), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 35064) ec26791_2686_1_54 ec26791_2686_1_270 (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 35064) d) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 35064) d x t) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 35064) ec26791_2686_1_54 ec26791_2686_1_270) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg x) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.neg ec26791_2686_1_54 d) :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.atomM (nat_lit 35064) ec26791_2686_1_54 ec26791_2686_1_270

theorem ec26791_2686_1_294 :
    ∀ (x : Real) (k n : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word ec26791_2686_1_293 (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg x) k → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word ec26791_2686_1_293 (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale n x)) (Nat.mul n k) :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.scaleM ec26791_2686_1_293

theorem ec26791_2686_1_296 :
    ∀ (k : Nat) (s : Bool) (n : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass ec26791_2686_1_293 k s → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass ec26791_2686_1_293 (Nat.mul (Nat.succ n) k) s :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.mul ec26791_2686_1_293

theorem ec26791_2686_1_298 :
    ∀ (x : Real) (k n : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word ec26791_2686_1_293 x k → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word ec26791_2686_1_293 (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale n x) (Nat.mul n k) :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.scaleP ec26791_2686_1_293

@[reducible] noncomputable def ec26791_2686_1_300 :
    Nat :=
  Nat.add ec26791_2686_1_196 ec26791_2686_1_254

@[reducible] noncomputable def ec26791_2686_1_308 :
    Nat :=
  Nat.add ec26791_2686_1_191 ec26791_2686_1_275

@[reducible] noncomputable def ec26791_2686_1_310 :
    Nat :=
  ec26791_2686_1_0 ec26791_2686_1_308

theorem ec26791_2686_1_315 :
    @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 23164) ec26791_2686_1_89 ec26791_2686_1_301 ec26791_2686_1_89 ec26791_2686_1_301 :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.full (nat_lit 23164) ec26791_2686_1_89 ec26791_2686_1_301

theorem ec26791_2686_1_317 :
    ∀ (d : Nat) (x : Real) (t : OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 23164) d), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 23164) ec26791_2686_1_89 ec26791_2686_1_301 (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 23164) d) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 23164) d x t) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 23164) ec26791_2686_1_89 ec26791_2686_1_301) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg x) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.neg ec26791_2686_1_89 d) :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.atomM (nat_lit 23164) ec26791_2686_1_89 ec26791_2686_1_301

theorem ec26791_2686_1_319 :
    ∀ (d : Nat) (x : Real) (t : OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 23164) d), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 23164) ec26791_2686_1_89 ec26791_2686_1_301 (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 23164) d) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 23164) d x t) → @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 23164) ec26791_2686_1_89 ec26791_2686_1_301 d t :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.tail (nat_lit 23164) ec26791_2686_1_89 ec26791_2686_1_301

theorem ec26791_2686_1_320 :
    ∀ (d : Nat) (x : Real) (t : OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 23164) d), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 23164) ec26791_2686_1_89 ec26791_2686_1_301 (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 23164) d) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 23164) d x t) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 23164) ec26791_2686_1_89 ec26791_2686_1_301) x (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.pos ec26791_2686_1_89 d) :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.atomP (nat_lit 23164) ec26791_2686_1_89 ec26791_2686_1_301

theorem ec26791_2686_1_324 :
    ∀ (x : Real) (k n : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word ec26791_2686_1_322 (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg x) k → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word ec26791_2686_1_322 (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale n x)) (Nat.mul n k) :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.scaleM ec26791_2686_1_322

theorem ec26791_2686_1_325 :
    ∀ (x : Real) (k n : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word ec26791_2686_1_322 x k → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word ec26791_2686_1_322 (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale n x) (Nat.mul n k) :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.scaleP ec26791_2686_1_322

theorem ec26791_2686_1_326 :
    ∀ (k : Nat) (s : Bool) (n : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass ec26791_2686_1_322 k s → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass ec26791_2686_1_322 (Nat.mul (Nat.succ n) k) s :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.mul ec26791_2686_1_322

@[reducible] noncomputable def ec26791_2686_1_327 :
    Nat :=
  Nat.add ec26791_2686_1_247 ec26791_2686_1_251

theorem ec26791_2686_1_331 :
    ∀ (k l : Nat) (s t : Bool), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass ec26791_2686_1_322 k s → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass ec26791_2686_1_322 l t → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass ec26791_2686_1_322 (Nat.add k l) (Bool.or s t) :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.sum ec26791_2686_1_322

@[reducible] noncomputable def ec26791_2686_1_334 :
    Nat :=
  Nat.add ec26791_2686_1_243 ec26791_2686_1_253

theorem ec26791_2686_1_335 :
    ∀ (x y : Real) (k l : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word ec26791_2686_1_322 (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg x) k → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word ec26791_2686_1_322 y l → @LE.le.{0} Real Real.instLE x y → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass ec26791_2686_1_322 (Nat.add k l) Bool.false :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.ofLE ec26791_2686_1_322

theorem ec26791_2686_1_336 :
    ∀ (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) (d : Nat) (x : Real) (t : OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 875856) d), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 875856) ec26791_2686_1_60 (ec26791_2686_1_306 g) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 875856) d) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 875856) d x t) → @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 875856) ec26791_2686_1_60 (ec26791_2686_1_306 g) d t :=
  fun (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.tail (nat_lit 875856) ec26791_2686_1_60 (ec26791_2686_1_306 g)

theorem ec26791_2686_1_337 :
    ∀ (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) (d : Nat) (x : Real) (t : OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 875856) d), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 875856) ec26791_2686_1_60 (ec26791_2686_1_306 g) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 875856) d) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 875856) d x t) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 875856) ec26791_2686_1_60 (ec26791_2686_1_306 g)) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg x) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.neg ec26791_2686_1_60 d) :=
  fun (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.atomM (nat_lit 875856) ec26791_2686_1_60 (ec26791_2686_1_306 g)

theorem ec26791_2686_1_338 :
    ∀ (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 875856) ec26791_2686_1_60 (ec26791_2686_1_306 g) ec26791_2686_1_60 (ec26791_2686_1_306 g) :=
  fun (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.full (nat_lit 875856) ec26791_2686_1_60 (ec26791_2686_1_306 g)

theorem ec26791_2686_1_340 :
    ∀ (d : Nat) (x : Real) (t : OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 5784) d), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 5784) ec26791_2686_1_51 ec26791_2686_1_305 (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 5784) d) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 5784) d x t) → @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 5784) ec26791_2686_1_51 ec26791_2686_1_305 d t :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.tail (nat_lit 5784) ec26791_2686_1_51 ec26791_2686_1_305

theorem ec26791_2686_1_341 :
    ∀ (d : Nat) (x : Real) (t : OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 5784) d), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 5784) ec26791_2686_1_51 ec26791_2686_1_305 (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 5784) d) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 5784) d x t) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 5784) ec26791_2686_1_51 ec26791_2686_1_305) x (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.pos ec26791_2686_1_51 d) :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.atomP (nat_lit 5784) ec26791_2686_1_51 ec26791_2686_1_305

theorem ec26791_2686_1_342 :
    ∀ (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) (d : Nat) (x : Real) (t : OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 27216384) d), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 27216384) ec26791_2686_1_61 (ec26791_2686_1_303 g) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 27216384) d) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 27216384) d x t) → @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 27216384) ec26791_2686_1_61 (ec26791_2686_1_303 g) d t :=
  fun (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.tail (nat_lit 27216384) ec26791_2686_1_61 (ec26791_2686_1_303 g)

theorem ec26791_2686_1_343 :
    ∀ (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) (d : Nat) (x : Real) (t : OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 27216384) d), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 27216384) ec26791_2686_1_61 (ec26791_2686_1_303 g) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 27216384) d) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 27216384) d x t) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 27216384) ec26791_2686_1_61 (ec26791_2686_1_303 g)) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg x) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.neg ec26791_2686_1_61 d) :=
  fun (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.atomM (nat_lit 27216384) ec26791_2686_1_61 (ec26791_2686_1_303 g)

theorem ec26791_2686_1_344 :
    ∀ (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) (d : Nat) (x : Real) (t : OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 875856) d), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 875856) ec26791_2686_1_60 (ec26791_2686_1_306 g) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 875856) d) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 875856) d x t) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 875856) ec26791_2686_1_60 (ec26791_2686_1_306 g)) x (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.pos ec26791_2686_1_60 d) :=
  fun (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.atomP (nat_lit 875856) ec26791_2686_1_60 (ec26791_2686_1_306 g)

theorem ec26791_2686_1_345 :
    ∀ (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 27216384) ec26791_2686_1_61 (ec26791_2686_1_303 g) ec26791_2686_1_61 (ec26791_2686_1_303 g) :=
  fun (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.full (nat_lit 27216384) ec26791_2686_1_61 (ec26791_2686_1_303 g)

theorem ec26791_2686_1_347 :
    @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 5784) ec26791_2686_1_51 ec26791_2686_1_305 ec26791_2686_1_51 ec26791_2686_1_305 :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.full (nat_lit 5784) ec26791_2686_1_51 ec26791_2686_1_305

theorem ec26791_2686_1_349 :
    ∀ (d : Nat) (x : Real) (t : OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 5784) d), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 5784) ec26791_2686_1_51 ec26791_2686_1_305 (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 5784) d) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 5784) d x t) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 5784) ec26791_2686_1_51 ec26791_2686_1_305) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg x) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.neg ec26791_2686_1_51 d) :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.atomM (nat_lit 5784) ec26791_2686_1_51 ec26791_2686_1_305

theorem ec26791_2686_1_350 :
    ∀ (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) (d : Nat) (x : Real) (t : OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 27216384) d), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 27216384) ec26791_2686_1_61 (ec26791_2686_1_303 g) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 27216384) d) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 27216384) d x t) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 27216384) ec26791_2686_1_61 (ec26791_2686_1_303 g)) x (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.pos ec26791_2686_1_61 d) :=
  fun (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.atomP (nat_lit 27216384) ec26791_2686_1_61 (ec26791_2686_1_303 g)

theorem ec26791_2686_1_356 :
    ∀ (x : Real) (k n : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word ec26791_2686_1_353 (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg x) k → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word ec26791_2686_1_353 (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale n x)) (Nat.mul n k) :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.scaleM ec26791_2686_1_353

theorem ec26791_2686_1_357 :
    ∀ (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) (x y : Real) (k l : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec26791_2686_1_346 g) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg x) k → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec26791_2686_1_346 g) y l → @LE.le.{0} Real Real.instLE x y → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec26791_2686_1_346 g) (Nat.add k l) Bool.false :=
  fun (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.ofLE (ec26791_2686_1_346 g)

theorem ec26791_2686_1_358 :
    ∀ (x y : Real) (k l : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word ec26791_2686_1_353 (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg x) k → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word ec26791_2686_1_353 y l → @LE.le.{0} Real Real.instLE x y → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass ec26791_2686_1_353 (Nat.add k l) Bool.false :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.ofLE ec26791_2686_1_353

theorem ec26791_2686_1_359 :
    ∀ (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) (x : Real) (k n : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec26791_2686_1_346 g) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg x) k → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec26791_2686_1_346 g) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale n x)) (Nat.mul n k) :=
  fun (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.scaleM (ec26791_2686_1_346 g)

theorem ec26791_2686_1_362 :
    ∀ (x : Real) (k n : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word ec26791_2686_1_353 x k → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word ec26791_2686_1_353 (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale n x) (Nat.mul n k) :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.scaleP ec26791_2686_1_353

theorem ec26791_2686_1_363 :
    ∀ (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) (x : Real) (k n : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec26791_2686_1_346 g) x k → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec26791_2686_1_346 g) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale n x) (Nat.mul n k) :=
  fun (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.scaleP (ec26791_2686_1_346 g)

theorem ec26791_2686_1_364 :
    ∀ (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) (k : Nat) (s : Bool) (n : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec26791_2686_1_346 g) k s → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec26791_2686_1_346 g) (Nat.mul (Nat.succ n) k) s :=
  fun (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.mul (ec26791_2686_1_346 g)

theorem ec26791_2686_1_365 :
    ∀ (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) (x : Real) (k n : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec26791_2686_1_339 g) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg x) k → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec26791_2686_1_339 g) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale n x)) (Nat.mul n k) :=
  fun (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.scaleM (ec26791_2686_1_339 g)

theorem ec26791_2686_1_366 :
    ∀ (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) (x : Real) (k n : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec26791_2686_1_339 g) x k → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec26791_2686_1_339 g) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale n x) (Nat.mul n k) :=
  fun (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.scaleP (ec26791_2686_1_339 g)

theorem ec26791_2686_1_367 :
    ∀ (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) (k : Nat) (s : Bool) (n : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec26791_2686_1_339 g) k s → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec26791_2686_1_339 g) (Nat.mul (Nat.succ n) k) s :=
  fun (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.mul (ec26791_2686_1_339 g)

theorem ec26791_2686_1_368 :
    ∀ (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) (k l : Nat) (s t : Bool), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec26791_2686_1_346 g) k s → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec26791_2686_1_346 g) l t → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec26791_2686_1_346 g) (Nat.add k l) (Bool.or s t) :=
  fun (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.sum (ec26791_2686_1_346 g)

theorem ec26791_2686_1_370 :
    ∀ (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) (x y : Real) (k l : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec26791_2686_1_346 g) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg x) k → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec26791_2686_1_346 g) y l → @LT.lt.{0} Real Real.instLT x y → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec26791_2686_1_346 g) (Nat.add k l) Bool.true :=
  fun (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.ofLT (ec26791_2686_1_346 g)

theorem ec26791_2686_1_371 :
    @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 40000000004) ec26791_2686_1_23 ec26791_2686_1_309 ec26791_2686_1_23 ec26791_2686_1_309 :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.full (nat_lit 40000000004) ec26791_2686_1_23 ec26791_2686_1_309

@[reducible] noncomputable def ec26791_2686_1_372 :
    Nat :=
  Nat.add ec26791_2686_1_264 ec26791_2686_1_252

theorem ec26791_2686_1_373 :
    ∀ (d : Nat) (x : Real) (t : OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 40000000004) d), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 40000000004) ec26791_2686_1_23 ec26791_2686_1_309 (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 40000000004) d) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 40000000004) d x t) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 40000000004) ec26791_2686_1_23 ec26791_2686_1_309) x (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.pos ec26791_2686_1_23 d) :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.atomP (nat_lit 40000000004) ec26791_2686_1_23 ec26791_2686_1_309

theorem ec26791_2686_1_374 :
    ∀ (d : Nat) (x : Real) (t : OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 40000000004) d), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 40000000004) ec26791_2686_1_23 ec26791_2686_1_309 (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 40000000004) d) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 40000000004) d x t) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 40000000004) ec26791_2686_1_23 ec26791_2686_1_309) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg x) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.neg ec26791_2686_1_23 d) :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.atomM (nat_lit 40000000004) ec26791_2686_1_23 ec26791_2686_1_309

theorem ec26791_2686_1_383 :
    @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 18044) ec26791_2686_1_50 ec26791_2686_1_380 ec26791_2686_1_50 ec26791_2686_1_380 :=
  ec26791_2686_1_100 ec26791_2686_1_380

theorem ec26791_2686_1_385 :
    ∀ (d : Nat) (x : Real) (t : OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 9012) d), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 9012) ec26791_2686_1_58 ec26791_2686_1_378 (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 9012) d) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 9012) d x t) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 9012) ec26791_2686_1_58 ec26791_2686_1_378) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg x) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.neg ec26791_2686_1_58 d) :=
  ec26791_2686_1_86 ec26791_2686_1_378

theorem ec26791_2686_1_386 :
    ∀ (d : Nat) (x : Real) (t : OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 9012) d), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 9012) ec26791_2686_1_58 ec26791_2686_1_378 (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 9012) d) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 9012) d x t) → @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 9012) ec26791_2686_1_58 ec26791_2686_1_378 d t :=
  ec26791_2686_1_97 ec26791_2686_1_378

theorem ec26791_2686_1_387 :
    ∀ (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) (d : Nat) (x : Real) (t : OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 9012) d), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 9012) ec26791_2686_1_58 (ec26791_2686_1_379 g) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 9012) d) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 9012) d x t) → @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 9012) ec26791_2686_1_58 (ec26791_2686_1_379 g) d t :=
  fun (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) ↦ ec26791_2686_1_97 (ec26791_2686_1_379 g)

theorem ec26791_2686_1_388 :
    ∀ (d : Nat) (x : Real) (t : OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 18044) d), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 18044) ec26791_2686_1_50 ec26791_2686_1_380 (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 18044) d) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 18044) d x t) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 18044) ec26791_2686_1_50 ec26791_2686_1_380) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg x) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.neg ec26791_2686_1_50 d) :=
  ec26791_2686_1_87 ec26791_2686_1_380

theorem ec26791_2686_1_389 :
    @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 9012) ec26791_2686_1_58 ec26791_2686_1_378 ec26791_2686_1_58 ec26791_2686_1_378 :=
  ec26791_2686_1_112 ec26791_2686_1_378

theorem ec26791_2686_1_390 :
    ∀ (d : Nat) (x : Real) (t : OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 9012) d), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 9012) ec26791_2686_1_58 ec26791_2686_1_378 (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 9012) d) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 9012) d x t) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 9012) ec26791_2686_1_58 ec26791_2686_1_378) x (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.pos ec26791_2686_1_58 d) :=
  ec26791_2686_1_102 ec26791_2686_1_378

theorem ec26791_2686_1_391 :
    ∀ (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 18044) ec26791_2686_1_50 (ec26791_2686_1_381 g) ec26791_2686_1_50 (ec26791_2686_1_381 g) :=
  fun (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) ↦ ec26791_2686_1_100 (ec26791_2686_1_381 g)

theorem ec26791_2686_1_392 :
    ∀ (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) (d : Nat) (x : Real) (t : OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 9012) d), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 9012) ec26791_2686_1_58 (ec26791_2686_1_379 g) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 9012) d) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 9012) d x t) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 9012) ec26791_2686_1_58 (ec26791_2686_1_379 g)) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg x) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.neg ec26791_2686_1_58 d) :=
  fun (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) ↦ ec26791_2686_1_86 (ec26791_2686_1_379 g)

theorem ec26791_2686_1_394 :
    ∀ (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) (d : Nat) (x : Real) (t : OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 18044) d), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 18044) ec26791_2686_1_50 (ec26791_2686_1_381 g) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 18044) d) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 18044) d x t) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 18044) ec26791_2686_1_50 (ec26791_2686_1_381 g)) x (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.pos ec26791_2686_1_50 d) :=
  fun (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) ↦ ec26791_2686_1_93 (ec26791_2686_1_381 g)

theorem ec26791_2686_1_395 :
    ∀ (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) (d : Nat) (x : Real) (t : OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 18044) d), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 18044) ec26791_2686_1_50 (ec26791_2686_1_381 g) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 18044) d) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 18044) d x t) → @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 18044) ec26791_2686_1_50 (ec26791_2686_1_381 g) d t :=
  fun (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) ↦ ec26791_2686_1_90 (ec26791_2686_1_381 g)

theorem ec26791_2686_1_396 :
    ∀ (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) (d : Nat) (x : Real) (t : OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 18044) d), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 18044) ec26791_2686_1_50 (ec26791_2686_1_381 g) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 18044) d) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 18044) d x t) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 18044) ec26791_2686_1_50 (ec26791_2686_1_381 g)) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg x) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.neg ec26791_2686_1_50 d) :=
  fun (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) ↦ ec26791_2686_1_87 (ec26791_2686_1_381 g)

theorem ec26791_2686_1_397 :
    ∀ (d : Nat) (x : Real) (t : OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 18044) d), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 18044) ec26791_2686_1_50 ec26791_2686_1_380 (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 18044) d) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 18044) d x t) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 18044) ec26791_2686_1_50 ec26791_2686_1_380) x (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.pos ec26791_2686_1_50 d) :=
  ec26791_2686_1_93 ec26791_2686_1_380

theorem ec26791_2686_1_400 :
    ∀ (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) (d : Nat) (x : Real) (t : OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 9012) d), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 9012) ec26791_2686_1_58 (ec26791_2686_1_379 g) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 9012) d) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 9012) d x t) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 9012) ec26791_2686_1_58 (ec26791_2686_1_379 g)) x (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.pos ec26791_2686_1_58 d) :=
  fun (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) ↦ ec26791_2686_1_102 (ec26791_2686_1_379 g)

theorem ec26791_2686_1_401 :
    ∀ (d : Nat) (x : Real) (t : OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 18044) d), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 18044) ec26791_2686_1_50 ec26791_2686_1_380 (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 18044) d) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 18044) d x t) → @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 18044) ec26791_2686_1_50 ec26791_2686_1_380 d t :=
  ec26791_2686_1_90 ec26791_2686_1_380

theorem ec26791_2686_1_402 :
    ∀ (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 9012) ec26791_2686_1_58 (ec26791_2686_1_379 g) ec26791_2686_1_58 (ec26791_2686_1_379 g) :=
  fun (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) ↦ ec26791_2686_1_112 (ec26791_2686_1_379 g)

theorem ec26791_2686_1_403 :
    ∀ (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) (x : Real) (k n : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec26791_2686_1_393 g) x k → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec26791_2686_1_393 g) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale n x) (Nat.mul n k) :=
  fun (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.scaleP (ec26791_2686_1_393 g)

theorem ec26791_2686_1_404 :
    ∀ (x : Real) (k n : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word ec26791_2686_1_399 x k → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word ec26791_2686_1_399 (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale n x) (Nat.mul n k) :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.scaleP ec26791_2686_1_399

theorem ec26791_2686_1_405 :
    ∀ (x : Real) (k n : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word ec26791_2686_1_398 x k → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word ec26791_2686_1_398 (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale n x) (Nat.mul n k) :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.scaleP ec26791_2686_1_398

theorem ec26791_2686_1_406 :
    ∀ (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) (x y : Real) (k l : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec26791_2686_1_393 g) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg x) k → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec26791_2686_1_393 g) y l → @LE.le.{0} Real Real.instLE x y → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec26791_2686_1_393 g) (Nat.add k l) Bool.false :=
  fun (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.ofLE (ec26791_2686_1_393 g)

theorem ec26791_2686_1_407 :
    ∀ (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) (x : Real) (k n : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec26791_2686_1_384 g) x k → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec26791_2686_1_384 g) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale n x) (Nat.mul n k) :=
  fun (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.scaleP (ec26791_2686_1_384 g)

theorem ec26791_2686_1_408 :
    ∀ (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) (x : Real) (k n : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec26791_2686_1_393 g) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg x) k → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec26791_2686_1_393 g) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale n x)) (Nat.mul n k) :=
  fun (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.scaleM (ec26791_2686_1_393 g)

theorem ec26791_2686_1_409 :
    ∀ (x : Real) (k n : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word ec26791_2686_1_398 (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg x) k → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word ec26791_2686_1_398 (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale n x)) (Nat.mul n k) :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.scaleM ec26791_2686_1_398

theorem ec26791_2686_1_410 :
    ∀ (x : Real) (k n : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word ec26791_2686_1_399 (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg x) k → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word ec26791_2686_1_399 (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale n x)) (Nat.mul n k) :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.scaleM ec26791_2686_1_399

theorem ec26791_2686_1_411 :
    ∀ (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) (x : Real) (k n : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec26791_2686_1_384 g) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg x) k → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec26791_2686_1_384 g) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale n x)) (Nat.mul n k) :=
  fun (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.scaleM (ec26791_2686_1_384 g)

@[reducible] noncomputable def ec26791_2686_1_413 :
    Nat :=
  Nat.add ec26791_2686_1_273 ec26791_2686_1_310

theorem ec26791_2686_1_415 :
    @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 35064) ec26791_2686_1_54 ec26791_2686_1_270 ec26791_2686_1_30 ec26791_2686_1_228 :=
  ec26791_2686_1_285 ec26791_2686_1_30 ec26791_2686_1_19 ec26791_2686_1_228 ec26791_2686_1_282

theorem ec26791_2686_1_417 :
    @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 23164) ec26791_2686_1_89 ec26791_2686_1_301 ec26791_2686_1_48 ec26791_2686_1_268 :=
  ec26791_2686_1_319 ec26791_2686_1_48 ec26791_2686_1_14 ec26791_2686_1_268 ec26791_2686_1_315

theorem ec26791_2686_1_419 :
    ∀ (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 875856) ec26791_2686_1_60 (ec26791_2686_1_306 g) ec26791_2686_1_27 (ec26791_2686_1_277 g) :=
  fun (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) ↦ ec26791_2686_1_336 g ec26791_2686_1_27 (ec26791_2686_1_18 g) (ec26791_2686_1_277 g) (ec26791_2686_1_338 g)

theorem ec26791_2686_1_420 :
    ∀ (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 27216384) ec26791_2686_1_61 (ec26791_2686_1_303 g) ec26791_2686_1_33 (ec26791_2686_1_280 g) :=
  fun (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) ↦ ec26791_2686_1_342 g ec26791_2686_1_33 (ec26791_2686_1_16 g) (ec26791_2686_1_280 g) (ec26791_2686_1_345 g)

theorem ec26791_2686_1_421 :
    @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 5784) ec26791_2686_1_51 ec26791_2686_1_305 ec26791_2686_1_28 ec26791_2686_1_278 :=
  ec26791_2686_1_340 ec26791_2686_1_28 ec26791_2686_1_19 ec26791_2686_1_278 ec26791_2686_1_347

theorem ec26791_2686_1_423 :
    @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 35064) ec26791_2686_1_54 ec26791_2686_1_270 ec26791_2686_1_9 ec26791_2686_1_143 :=
  ec26791_2686_1_285 ec26791_2686_1_9 ec26791_2686_1_14 ec26791_2686_1_143 ec26791_2686_1_415

theorem ec26791_2686_1_424 :
    @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 40000000004) ec26791_2686_1_23 ec26791_2686_1_309 ec26791_2686_1_3 ec26791_2686_1_134 :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.tail (nat_lit 40000000004) ec26791_2686_1_23 ec26791_2686_1_309 ec26791_2686_1_3 ec26791_2686_1_276 ec26791_2686_1_134 ec26791_2686_1_371

theorem ec26791_2686_1_425 :
    ∀ (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 9012) ec26791_2686_1_58 (ec26791_2686_1_379 g) ec26791_2686_1_29 (ec26791_2686_1_227 g) :=
  fun (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) ↦ ec26791_2686_1_387 g ec26791_2686_1_29 ec26791_2686_1_281 (ec26791_2686_1_227 g) (ec26791_2686_1_402 g)

theorem ec26791_2686_1_426 :
    ∀ (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 18044) ec26791_2686_1_50 (ec26791_2686_1_381 g) ec26791_2686_1_20 (ec26791_2686_1_225 g) :=
  fun (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) ↦ ec26791_2686_1_395 g ec26791_2686_1_20 ec26791_2686_1_281 (ec26791_2686_1_225 g) (ec26791_2686_1_391 g)

theorem ec26791_2686_1_427 :
    @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 9012) ec26791_2686_1_58 ec26791_2686_1_378 ec26791_2686_1_29 ec26791_2686_1_312 :=
  ec26791_2686_1_386 ec26791_2686_1_29 ec26791_2686_1_15 ec26791_2686_1_312 ec26791_2686_1_389

theorem ec26791_2686_1_428 :
    @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 18044) ec26791_2686_1_50 ec26791_2686_1_380 ec26791_2686_1_20 ec26791_2686_1_313 :=
  ec26791_2686_1_401 ec26791_2686_1_20 ec26791_2686_1_15 ec26791_2686_1_313 ec26791_2686_1_383

theorem ec26791_2686_1_429 :
    @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 23164) ec26791_2686_1_89 ec26791_2686_1_301 ec26791_2686_1_32 ec26791_2686_1_226 :=
  ec26791_2686_1_319 ec26791_2686_1_32 ec26791_2686_1_17 ec26791_2686_1_226 ec26791_2686_1_417

theorem ec26791_2686_1_432 :
    ∀ (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 875856) ec26791_2686_1_60 (ec26791_2686_1_306 g) ec26791_2686_1_1 ec26791_2686_1_136 :=
  fun (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) ↦ ec26791_2686_1_336 g ec26791_2686_1_1 (ec26791_2686_1_232 g) ec26791_2686_1_136 (ec26791_2686_1_419 g)

theorem ec26791_2686_1_433 :
    ∀ (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 27216384) ec26791_2686_1_61 (ec26791_2686_1_303 g) ec26791_2686_1_5 ec26791_2686_1_137 :=
  fun (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) ↦ ec26791_2686_1_342 g ec26791_2686_1_5 (ec26791_2686_1_232 g) ec26791_2686_1_137 (ec26791_2686_1_420 g)

theorem ec26791_2686_1_434 :
    @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 5784) ec26791_2686_1_51 ec26791_2686_1_305 ec26791_2686_1_6 ec26791_2686_1_123 :=
  ec26791_2686_1_340 ec26791_2686_1_6 ec26791_2686_1_229 ec26791_2686_1_123 ec26791_2686_1_421

theorem ec26791_2686_1_435 :
    ∀ (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 18044) ec26791_2686_1_50 (ec26791_2686_1_381 g) ec26791_2686_1_4 ec26791_2686_1_149 :=
  fun (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) ↦ ec26791_2686_1_395 g ec26791_2686_1_4 (ec26791_2686_1_16 g) ec26791_2686_1_149 (ec26791_2686_1_426 g)

theorem ec26791_2686_1_436 :
    ∀ (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 9012) ec26791_2686_1_58 (ec26791_2686_1_379 g) ec26791_2686_1_11 ec26791_2686_1_148 :=
  fun (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) ↦ ec26791_2686_1_387 g ec26791_2686_1_11 (ec26791_2686_1_18 g) ec26791_2686_1_148 (ec26791_2686_1_425 g)

theorem ec26791_2686_1_437 :
    @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 23164) ec26791_2686_1_89 ec26791_2686_1_301 ec26791_2686_1_7 ec26791_2686_1_131 :=
  ec26791_2686_1_319 ec26791_2686_1_7 ec26791_2686_1_15 ec26791_2686_1_131 ec26791_2686_1_429

theorem ec26791_2686_1_439 :
    ∀ (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 27216384) ec26791_2686_1_61 (ec26791_2686_1_303 g)) ec26791_2686_1_42 (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.pos ec26791_2686_1_61 (nat_lit 1)) :=
  fun (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) ↦ ec26791_2686_1_350 g (nat_lit 1) ec26791_2686_1_42 (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.nil (nat_lit 27216384)) (ec26791_2686_1_433 g)

theorem ec26791_2686_1_440 :
    @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 18044) ec26791_2686_1_50 ec26791_2686_1_380 ec26791_2686_1_4 ec26791_2686_1_149 :=
  ec26791_2686_1_401 ec26791_2686_1_4 ec26791_2686_1_281 ec26791_2686_1_149 ec26791_2686_1_428

theorem ec26791_2686_1_441 :
    @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 9012) ec26791_2686_1_58 ec26791_2686_1_378 ec26791_2686_1_11 ec26791_2686_1_148 :=
  ec26791_2686_1_386 ec26791_2686_1_11 ec26791_2686_1_281 ec26791_2686_1_148 ec26791_2686_1_427

theorem ec26791_2686_1_443 :
    OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 23164) ec26791_2686_1_89 ec26791_2686_1_301) ec26791_2686_1_42 (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.pos ec26791_2686_1_89 (nat_lit 1)) :=
  ec26791_2686_1_320 (nat_lit 1) ec26791_2686_1_42 (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.nil (nat_lit 23164)) ec26791_2686_1_437

theorem ec26791_2686_1_444 :
    @LT.lt.{0} Real Real.instLT OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.zero ec26791_2686_1_276 :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.concludeLT (nat_lit 40000000004) ec26791_2686_1_23 ec26791_2686_1_309 (Nat.add ec26791_2686_1_164 ec26791_2686_1_220) OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.zero ec26791_2686_1_276 (nat_lit 0) (ec26791_2686_1_44 ec26791_2686_1_3) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.zeroP ec26791_2686_1_375) (ec26791_2686_1_374 ec26791_2686_1_3 ec26791_2686_1_276 ec26791_2686_1_134 ec26791_2686_1_371) (nat_lit 0) (@Eq.refl.{1} Bool Bool.true) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.sum ec26791_2686_1_375 ec26791_2686_1_164 ec26791_2686_1_220 Bool.true Bool.false (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.mul ec26791_2686_1_375 ec26791_2686_1_92 Bool.true (nat_lit 9999999999) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.ofLT ec26791_2686_1_375 OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.zero ec26791_2686_1_42 (nat_lit 0) ec26791_2686_1_59 (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.zeroM ec26791_2686_1_375) (ec26791_2686_1_373 (nat_lit 1) ec26791_2686_1_42 (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.nil (nat_lit 40000000004)) ec26791_2686_1_424) OAI.NumberTheory.Transcendence.Arith.Scl.Rules.one_rule)) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.ofEqRev ec26791_2686_1_375 (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale (nat_lit 10000000000) ec26791_2686_1_42) ec26791_2686_1_276 ec26791_2686_1_91 ec26791_2686_1_98 (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.scaleM ec26791_2686_1_375 ec26791_2686_1_42 ec26791_2686_1_55 (nat_lit 10000000000) (ec26791_2686_1_374 (nat_lit 1) ec26791_2686_1_42 (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.nil (nat_lit 40000000004)) ec26791_2686_1_424)) (ec26791_2686_1_373 ec26791_2686_1_3 ec26791_2686_1_276 ec26791_2686_1_134 ec26791_2686_1_371) (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.Scale.linear ec26791_2686_1_276 ec26791_2686_1_42 Bool.false (nat_lit 10000000000) (nat_lit 0) ec26791_2686_1_257)))

theorem ec26791_2686_1_447 :
    OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass ec26791_2686_1_399 (Nat.add ec26791_2686_1_247 ec26791_2686_1_251) (Bool.or Bool.false Bool.false) :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.sum ec26791_2686_1_399 ec26791_2686_1_247 ec26791_2686_1_251 Bool.false Bool.false (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.ofLE ec26791_2686_1_399 ec26791_2686_1_39 ec26791_2686_1_84 ec26791_2686_1_205 ec26791_2686_1_159 (ec26791_2686_1_410 ec26791_2686_1_15 ec26791_2686_1_176 (nat_lit 128) (ec26791_2686_1_388 ec26791_2686_1_20 ec26791_2686_1_15 ec26791_2686_1_313 ec26791_2686_1_383)) (ec26791_2686_1_404 ec26791_2686_1_42 ec26791_2686_1_110 (nat_lit 4255) (ec26791_2686_1_397 (nat_lit 1) ec26791_2686_1_42 (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.nil (nat_lit 18044)) ec26791_2686_1_440)) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.concludeLE (nat_lit 23164) ec26791_2686_1_89 ec26791_2686_1_301 (Nat.add ec26791_2686_1_263 ec26791_2686_1_413) ec26791_2686_1_39 ec26791_2686_1_84 (Nat.mul (nat_lit 128) ec26791_2686_1_175) (Nat.mul (nat_lit 4255) ec26791_2686_1_133) (ec26791_2686_1_325 ec26791_2686_1_15 ec26791_2686_1_175 (nat_lit 128) (ec26791_2686_1_320 ec26791_2686_1_7 ec26791_2686_1_15 ec26791_2686_1_131 ec26791_2686_1_429)) (ec26791_2686_1_324 ec26791_2686_1_42 ec26791_2686_1_133 (nat_lit 4255) (ec26791_2686_1_317 (nat_lit 1) ec26791_2686_1_42 (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.nil (nat_lit 23164)) ec26791_2686_1_437)) (nat_lit 0) (@Eq.refl.{1} Bool Bool.true) Bool.false (ec26791_2686_1_331 ec26791_2686_1_263 ec26791_2686_1_413 Bool.false Bool.false (ec26791_2686_1_326 ec26791_2686_1_245 Bool.false (nat_lit 1279) (ec26791_2686_1_335 ec26791_2686_1_17 ec26791_2686_1_42 ec26791_2686_1_209 ec26791_2686_1_157 (ec26791_2686_1_317 ec26791_2686_1_32 ec26791_2686_1_17 ec26791_2686_1_226 ec26791_2686_1_417) ec26791_2686_1_443 (OAI.NumberTheory.Transcendence.Arith.Scl.chainWW ec26791_2686_1_17 ec26791_2686_1_229 ec26791_2686_1_42 (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.eqLe ec26791_2686_1_17 ec26791_2686_1_229 (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.Scale.K2 Bool.true)) ec26791_2686_1_376))) (ec26791_2686_1_331 ec26791_2686_1_273 ec26791_2686_1_310 Bool.false Bool.false (ec26791_2686_1_335 ec26791_2686_1_47 ec26791_2686_1_73 ec26791_2686_1_219 ec26791_2686_1_179 (ec26791_2686_1_324 ec26791_2686_1_14 ec26791_2686_1_216 (nat_lit 128) (ec26791_2686_1_317 ec26791_2686_1_48 ec26791_2686_1_14 ec26791_2686_1_268 ec26791_2686_1_315)) (ec26791_2686_1_325 ec26791_2686_1_42 ec26791_2686_1_157 (nat_lit 2975) ec26791_2686_1_443) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.concludeLE (nat_lit 35064) ec26791_2686_1_54 ec26791_2686_1_270 (Nat.add ec26791_2686_1_258 ec26791_2686_1_265) ec26791_2686_1_47 ec26791_2686_1_73 (Nat.mul (nat_lit 128) ec26791_2686_1_162) (Nat.mul (nat_lit 2975) ec26791_2686_1_115) (ec26791_2686_1_298 ec26791_2686_1_14 ec26791_2686_1_162 (nat_lit 128) (ec26791_2686_1_284 ec26791_2686_1_9 ec26791_2686_1_14 ec26791_2686_1_143 ec26791_2686_1_415)) (ec26791_2686_1_294 ec26791_2686_1_42 ec26791_2686_1_115 (nat_lit 2975) (ec26791_2686_1_290 (nat_lit 1) ec26791_2686_1_42 (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.nil (nat_lit 35064)) ec26791_2686_1_423)) (nat_lit 1) (@Eq.refl.{1} Bool Bool.true) Bool.false (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.sum ec26791_2686_1_293 ec26791_2686_1_258 ec26791_2686_1_265 Bool.false Bool.false (ec26791_2686_1_296 ec26791_2686_1_248 Bool.false (nat_lit 9) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.ofLE ec26791_2686_1_293 ec26791_2686_1_36 ec26791_2686_1_82 ec26791_2686_1_198 ec26791_2686_1_125 (ec26791_2686_1_294 ec26791_2686_1_19 ec26791_2686_1_189 (nat_lit 256) (ec26791_2686_1_290 ec26791_2686_1_30 ec26791_2686_1_19 ec26791_2686_1_228 ec26791_2686_1_282)) (ec26791_2686_1_298 ec26791_2686_1_42 ec26791_2686_1_103 (nat_lit 595) (ec26791_2686_1_284 (nat_lit 1) ec26791_2686_1_42 (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.nil (nat_lit 35064)) ec26791_2686_1_423)) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.concludeLE (nat_lit 5784) ec26791_2686_1_51 ec26791_2686_1_305 (Nat.add ec26791_2686_1_234 ec26791_2686_1_255) ec26791_2686_1_36 ec26791_2686_1_82 (Nat.mul (nat_lit 256) ec26791_2686_1_186) (Nat.mul (nat_lit 595) ec26791_2686_1_95) (ec26791_2686_1_362 ec26791_2686_1_19 ec26791_2686_1_186 (nat_lit 256) (ec26791_2686_1_341 ec26791_2686_1_28 ec26791_2686_1_19 ec26791_2686_1_278 ec26791_2686_1_347)) (ec26791_2686_1_356 ec26791_2686_1_42 ec26791_2686_1_95 (nat_lit 595) (ec26791_2686_1_349 (nat_lit 1) ec26791_2686_1_42 (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.nil (nat_lit 5784)) ec26791_2686_1_434)) (nat_lit 0) (@Eq.refl.{1} Bool Bool.true) Bool.false (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.sum ec26791_2686_1_353 ec26791_2686_1_234 ec26791_2686_1_255 Bool.false Bool.false (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.mul ec26791_2686_1_353 ec26791_2686_1_231 Bool.false (nat_lit 594) (ec26791_2686_1_358 ec26791_2686_1_229 ec26791_2686_1_42 ec26791_2686_1_155 ec26791_2686_1_108 (ec26791_2686_1_349 ec26791_2686_1_6 ec26791_2686_1_229 ec26791_2686_1_123 ec26791_2686_1_421) (ec26791_2686_1_341 (nat_lit 1) ec26791_2686_1_42 (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.nil (nat_lit 5784)) ec26791_2686_1_434) ec26791_2686_1_376)) (ec26791_2686_1_358 ec26791_2686_1_36 (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale (nat_lit 595) ec26791_2686_1_229) ec26791_2686_1_207 ec26791_2686_1_172 (ec26791_2686_1_356 ec26791_2686_1_19 ec26791_2686_1_171 (nat_lit 256) (ec26791_2686_1_349 ec26791_2686_1_28 ec26791_2686_1_19 ec26791_2686_1_278 ec26791_2686_1_347)) (ec26791_2686_1_362 ec26791_2686_1_229 ec26791_2686_1_141 (nat_lit 595) (ec26791_2686_1_341 ec26791_2686_1_6 ec26791_2686_1_229 ec26791_2686_1_123 ec26791_2686_1_421)) ec26791_2686_1_165.2))))) (ec26791_2686_1_296 ec26791_2686_1_249 Bool.false (nat_lit 255) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.ofEq ec26791_2686_1_293 ec26791_2686_1_14 ec26791_2686_1_38 ec26791_2686_1_150 ec26791_2686_1_201 (ec26791_2686_1_290 ec26791_2686_1_9 ec26791_2686_1_14 ec26791_2686_1_143 ec26791_2686_1_415) (ec26791_2686_1_298 ec26791_2686_1_19 ec26791_2686_1_178 (nat_lit 10) (ec26791_2686_1_284 ec26791_2686_1_30 ec26791_2686_1_19 ec26791_2686_1_228 ec26791_2686_1_282)) ec26791_2686_1_78))))) (ec26791_2686_1_326 ec26791_2686_1_308 Bool.false (nat_lit 127) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.ofEq ec26791_2686_1_322 ec26791_2686_1_15 ec26791_2686_1_127 ec26791_2686_1_191 ec26791_2686_1_275 (ec26791_2686_1_317 ec26791_2686_1_7 ec26791_2686_1_15 ec26791_2686_1_131 ec26791_2686_1_429) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.addP ec26791_2686_1_322 ec26791_2686_1_43 ec26791_2686_1_14 ec26791_2686_1_215 ec26791_2686_1_214 (ec26791_2686_1_325 ec26791_2686_1_17 ec26791_2686_1_204 (nat_lit 10) (ec26791_2686_1_320 ec26791_2686_1_32 ec26791_2686_1_17 ec26791_2686_1_226 ec26791_2686_1_417)) (ec26791_2686_1_320 ec26791_2686_1_48 ec26791_2686_1_14 ec26791_2686_1_268 ec26791_2686_1_315)) ec26791_2686_1_167)))))) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.mul ec26791_2686_1_399 ec26791_2686_1_238 Bool.false (nat_lit 127) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.ofEq ec26791_2686_1_399 ec26791_2686_1_281 ec26791_2686_1_15 ec26791_2686_1_126 ec26791_2686_1_194 (ec26791_2686_1_388 ec26791_2686_1_4 ec26791_2686_1_281 ec26791_2686_1_149 ec26791_2686_1_428) (ec26791_2686_1_397 ec26791_2686_1_20 ec26791_2686_1_15 ec26791_2686_1_313 ec26791_2686_1_383) ec26791_2686_1_382))

theorem ec26791_2686_1_449 :
    @LE.le.{0} Real Real.instLE ec26791_2686_1_283 ec26791_2686_1_84 :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.concludeLE (nat_lit 18044) ec26791_2686_1_50 ec26791_2686_1_380 ec26791_2686_1_327 ec26791_2686_1_283 ec26791_2686_1_84 ec26791_2686_1_173 ec26791_2686_1_153 (ec26791_2686_1_404 ec26791_2686_1_281 ec26791_2686_1_145 (nat_lit 128) (ec26791_2686_1_397 ec26791_2686_1_4 ec26791_2686_1_281 ec26791_2686_1_149 ec26791_2686_1_428)) (ec26791_2686_1_410 ec26791_2686_1_42 ec26791_2686_1_114 (nat_lit 4255) (ec26791_2686_1_388 (nat_lit 1) ec26791_2686_1_42 (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.nil (nat_lit 18044)) ec26791_2686_1_440)) (nat_lit 0) (@Eq.refl.{1} Bool Bool.true) Bool.false ec26791_2686_1_447

theorem ec26791_2686_1_451 :
    ∀ (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec26791_2686_1_384 g) (Nat.add ec26791_2686_1_205 ec26791_2686_1_159) Bool.false :=
  fun (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.ofLE (ec26791_2686_1_384 g) ec26791_2686_1_283 ec26791_2686_1_84 ec26791_2686_1_205 ec26791_2686_1_159 (ec26791_2686_1_411 g ec26791_2686_1_281 ec26791_2686_1_176 (nat_lit 128) (ec26791_2686_1_396 g ec26791_2686_1_20 ec26791_2686_1_281 (ec26791_2686_1_225 g) (ec26791_2686_1_391 g))) (ec26791_2686_1_407 g ec26791_2686_1_42 ec26791_2686_1_110 (nat_lit 4255) (ec26791_2686_1_394 g (nat_lit 1) ec26791_2686_1_42 (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.nil (nat_lit 18044)) (ec26791_2686_1_435 g))) ec26791_2686_1_449

theorem ec26791_2686_1_452 :
    ∀ (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec26791_2686_1_384 g) ec26791_2686_1_251 Bool.true → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec26791_2686_1_384 g) (Nat.add ec26791_2686_1_247 ec26791_2686_1_251) (Bool.or Bool.false Bool.true) :=
  fun (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.sum (ec26791_2686_1_384 g) ec26791_2686_1_247 ec26791_2686_1_251 Bool.false Bool.true (ec26791_2686_1_451 g)

@[reducible] noncomputable def ec26791_2786_1_52 :
    Nat → Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.pos ec26791_2786_1_45

@[reducible] noncomputable def ec26791_2786_1_61 :
    Nat → Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.neg ec26791_2786_1_45

@[reducible] noncomputable def ec26791_2786_1_63 :
    Nat :=
  ec26791_2786_1_52 (nat_lit 1)

@[reducible] noncomputable def ec26791_2786_1_64 :
    Nat :=
  ec26791_2786_1_61 (nat_lit 1)

@[reducible] noncomputable def ec26791_2786_1_85 :
    Nat :=
  Nat.add (nat_lit 0) ec26791_2786_1_63

@[reducible] noncomputable def ec26791_2786_1_91 :
    Nat :=
  ec26791_2786_1_52 ec26791_2786_1_20

@[reducible] noncomputable def ec26791_2786_1_92 :
    Nat → Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.neg ec26791_2786_1_84

@[reducible] noncomputable def ec26791_2786_1_93 :
    Nat → Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.pos ec26791_2786_1_84

@[reducible] noncomputable def ec26791_2786_1_94 :
    Nat :=
  ec26791_2786_1_92 (nat_lit 1)

@[reducible] noncomputable def ec26791_2786_1_97 :
    Nat :=
  Nat.mul (nat_lit 100000) ec26791_2786_1_91

@[reducible] noncomputable def ec26791_2786_1_100 :
    Nat :=
  ec26791_2786_1_93 (nat_lit 1)

theorem ec26791_2786_1_108 :
    ∀ (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement), And (@LT.lt.{0} Real Real.instLT (@OfNat.ofNat.{0} Real (nat_lit 0) (@Zero.toOfNat0.{0} Real Real.instZero)) (OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement.K g) → @LT.lt.{0} Real Real.instLT (@OfNat.ofNat.{0} Real (nat_lit 0) (@Zero.toOfNat0.{0} Real Real.instZero)) (@HPow.hPow.{0, 0, 0} Real Nat Real (@instHPow.{0, 0} Real Nat (@NPow.toPow.{0} Real (@Monoid.toNPow.{0} Real Real.instMonoid))) (OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement.K g) ec26791_2786_1_41)) (And (@Eq.{1} Real (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.true (@HPow.hPow.{0, 0, 0} Real Nat Real (@instHPow.{0, 0} Real Nat (@NPow.toPow.{0} Real (@Monoid.toNPow.{0} Real Real.instMonoid))) (OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement.K g) ec26791_2786_1_41)) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale ec26791_2786_1_41 (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.true (OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement.K g)))) (@LE.le.{0} Real Real.instLE (@OfNat.ofNat.{0} Real (nat_lit 0) (@Zero.toOfNat0.{0} Real Real.instZero)) (OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement.K g) → @LE.le.{0} Real Real.instLE (OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement.K g) (@OfNat.ofNat.{0} Real (nat_lit 0) (@Zero.toOfNat0.{0} Real Real.instZero)) → @Eq.{1} Real (@HPow.hPow.{0, 0, 0} Real Nat Real (@instHPow.{0, 0} Real Nat (@NPow.toPow.{0} Real (@Monoid.toNPow.{0} Real Real.instMonoid))) (OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement.K g) ec26791_2786_1_41) (@OfNat.ofNat.{0} Real (nat_lit 0) (@Zero.toOfNat0.{0} Real Real.instZero)))) :=
  fun (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) ↦ (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.npowLit Bool.true (OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement.K g) ec26791_2786_1_41 (@Eq.refl.{1} Bool Bool.true)).2

theorem ec26791_2786_1_109 :
    ∀ (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement), And (@LT.lt.{0} Real Real.instLT (@OfNat.ofNat.{0} Real (nat_lit 0) (@Zero.toOfNat0.{0} Real Real.instZero)) (OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement.C g) → @LT.lt.{0} Real Real.instLT (@OfNat.ofNat.{0} Real (nat_lit 0) (@Zero.toOfNat0.{0} Real Real.instZero)) (@HPow.hPow.{0, 0, 0} Real Nat Real (@instHPow.{0, 0} Real Nat (@NPow.toPow.{0} Real (@Monoid.toNPow.{0} Real Real.instMonoid))) (OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement.C g) ec26791_2786_1_41)) (And (@Eq.{1} Real (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.true (@HPow.hPow.{0, 0, 0} Real Nat Real (@instHPow.{0, 0} Real Nat (@NPow.toPow.{0} Real (@Monoid.toNPow.{0} Real Real.instMonoid))) (OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement.C g) ec26791_2786_1_41)) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale ec26791_2786_1_41 (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.true (OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement.C g)))) (@LE.le.{0} Real Real.instLE (@OfNat.ofNat.{0} Real (nat_lit 0) (@Zero.toOfNat0.{0} Real Real.instZero)) (OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement.C g) → @LE.le.{0} Real Real.instLE (OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement.C g) (@OfNat.ofNat.{0} Real (nat_lit 0) (@Zero.toOfNat0.{0} Real Real.instZero)) → @Eq.{1} Real (@HPow.hPow.{0, 0, 0} Real Nat Real (@instHPow.{0, 0} Real Nat (@NPow.toPow.{0} Real (@Monoid.toNPow.{0} Real Real.instMonoid))) (OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement.C g) ec26791_2786_1_41) (@OfNat.ofNat.{0} Real (nat_lit 0) (@Zero.toOfNat0.{0} Real Real.instZero)))) :=
  fun (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) ↦ (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.npowLit Bool.true (OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement.C g) ec26791_2786_1_41 (@Eq.refl.{1} Bool Bool.true)).2

@[reducible] noncomputable def ec26791_2786_1_110 :
    Nat :=
  ec26791_2786_1_92 ec26791_2786_1_10

@[reducible] noncomputable def ec26791_2786_1_112 :
    Nat :=
  Nat.add (nat_lit 0) ec26791_2786_1_100

@[reducible] noncomputable def ec26791_2786_1_113 :
    Nat :=
  ec26791_2786_1_93 ec26791_2786_1_10

@[reducible] noncomputable def ec26791_2786_1_114 :
    Nat :=
  Nat.mul (nat_lit 7) ec26791_2786_1_100

@[reducible] noncomputable def ec26791_2786_1_117 :
    Nat :=
  Nat.mul (nat_lit 10000000000) ec26791_2786_1_94

@[reducible] noncomputable def ec26791_2786_1_121 :
    Nat :=
  ec26791_2786_1_93 ec26791_2786_1_42

@[reducible] noncomputable def ec26791_2786_1_122 :
    Nat :=
  ec26791_2786_1_92 ec26791_2786_1_42

@[reducible] noncomputable def ec26791_2786_1_124 :
    Nat :=
  Nat.add ec26791_2786_1_110 (nat_lit 0)

@[reducible] noncomputable def ec26791_2786_1_129 :
    Nat :=
  Nat.mul (Nat.succ (nat_lit 99999999551)) ec26791_2786_1_112

@[reducible] noncomputable def ec26791_2786_1_131 :
    Nat :=
  Nat.mul (nat_lit 10) ec26791_2786_1_122

@[reducible] noncomputable def ec26791_2786_1_132 :
    Nat :=
  Nat.mul (nat_lit 64) ec26791_2786_1_121

@[reducible] noncomputable def ec26791_2786_1_135 :
    Nat :=
  ec26791_2786_1_93 ec26791_2786_1_71

@[reducible] noncomputable def ec26791_2786_1_136 :
    Nat :=
  ec26791_2786_1_0 ec26791_2786_1_124

@[reducible] noncomputable def ec26791_2786_1_141 :
    Nat :=
  Nat.add ec26791_2786_1_64 ec26791_2786_1_97

@[reducible] noncomputable def ec26791_2786_1_165 :
    Nat → Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.neg ec26791_2786_1_163

@[reducible] noncomputable def ec26791_2786_1_166 :
    Nat → Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.pos ec26791_2786_1_163

@[reducible] noncomputable def ec26791_2786_1_168 :
    Nat :=
  ec26791_2786_1_166 (nat_lit 1)

@[reducible] noncomputable def ec26791_2786_1_171 :
    Nat :=
  ec26791_2786_1_165 (nat_lit 1)

@[reducible] noncomputable def ec26791_2786_1_175 :
    Nat :=
  ec26791_2786_1_165 ec26791_2786_1_11

@[reducible] noncomputable def ec26791_2786_1_178 :
    Nat :=
  ec26791_2786_1_166 ec26791_2786_1_11

@[reducible] noncomputable def ec26791_2786_1_181 :
    Nat :=
  Nat.add (nat_lit 0) ec26791_2786_1_178

@[reducible] noncomputable def ec26791_2786_1_185 :
    Nat :=
  ec26791_2786_1_165 ec26791_2786_1_49

@[reducible] noncomputable def ec26791_2786_1_186 :
    Nat :=
  ec26791_2786_1_166 ec26791_2786_1_49

@[reducible] noncomputable def ec26791_2786_1_188 :
    Nat :=
  Nat.add ec26791_2786_1_131 ec26791_2786_1_114

@[reducible] noncomputable def ec26791_2786_1_189 :
    Nat :=
  Nat.add ec26791_2786_1_117 ec26791_2786_1_135

@[reducible] noncomputable def ec26791_2786_1_192 :
    Nat :=
  Nat.mul (nat_lit 10) ec26791_2786_1_185

@[reducible] noncomputable def ec26791_2786_1_193 :
    Nat :=
  ec26791_2786_1_165 ec26791_2786_1_70

@[reducible] noncomputable def ec26791_2786_1_196 :
    Nat :=
  ec26791_2786_1_166 ec26791_2786_1_70

@[reducible] noncomputable def ec26791_2786_1_198 :
    Nat :=
  Nat.mul (Nat.succ (nat_lit 63)) ec26791_2786_1_188

@[reducible] noncomputable def ec26791_2786_1_199 :
    Nat :=
  ec26791_2786_1_15 ec26791_2786_1_181

@[reducible] noncomputable def ec26791_2786_1_200 :
    Nat :=
  ec26791_2786_1_0 ec26791_2786_1_189

@[reducible] noncomputable def ec26791_2786_1_201 :
    Nat :=
  ec26791_2786_1_166 ec26791_2786_1_80

@[reducible] noncomputable def ec26791_2786_1_203 :
    Nat :=
  ec26791_2786_1_165 ec26791_2786_1_80

@[reducible] noncomputable def ec26791_2786_1_207 :
    Nat :=
  ec26791_2786_1_166 ec26791_2786_1_96

@[reducible] noncomputable def ec26791_2786_1_208 :
    Nat :=
  ec26791_2786_1_165 ec26791_2786_1_96

@[reducible] noncomputable def ec26791_2786_1_210 :
    Nat :=
  Nat.mul (nat_lit 10) ec26791_2786_1_203

@[reducible] noncomputable def ec26791_2786_1_212 :
    Nat :=
  Nat.mul (nat_lit 256) ec26791_2786_1_201

@[reducible] noncomputable def ec26791_2786_1_215 :
    Nat :=
  Nat.mul (nat_lit 594) ec26791_2786_1_208

@[reducible] noncomputable def ec26791_2786_1_216 :
    Nat :=
  ec26791_2786_1_165 ec26791_2786_1_111

@[reducible] noncomputable def ec26791_2786_1_218 :
    Nat :=
  ec26791_2786_1_166 ec26791_2786_1_111

@[reducible] noncomputable def ec26791_2786_1_220 :
    Nat :=
  ec26791_2786_1_165 ec26791_2786_1_120

@[reducible] noncomputable def ec26791_2786_1_221 :
    Nat :=
  ec26791_2786_1_166 ec26791_2786_1_120

@[reducible] noncomputable def ec26791_2786_1_222 :
    Nat :=
  ec26791_2786_1_165 ec26791_2786_1_134

@[reducible] noncomputable def ec26791_2786_1_224 :
    Nat :=
  Nat.mul (nat_lit 100) ec26791_2786_1_220

@[reducible] noncomputable def ec26791_2786_1_226 :
    Nat :=
  ec26791_2786_1_166 ec26791_2786_1_134

@[reducible] noncomputable def ec26791_2786_1_233 :
    Nat :=
  ec26791_2786_1_165 ec26791_2786_1_145

@[reducible] noncomputable def ec26791_2786_1_236 :
    Nat :=
  ec26791_2786_1_166 ec26791_2786_1_145

@[reducible] noncomputable def ec26791_2786_1_238 :
    Nat :=
  Nat.mul (nat_lit 100) ec26791_2786_1_233

@[reducible] noncomputable def ec26791_2786_1_239 :
    Nat :=
  ec26791_2786_1_166 ec26791_2786_1_151

@[reducible] noncomputable def ec26791_2786_1_240 :
    Nat :=
  ec26791_2786_1_165 ec26791_2786_1_151

@[reducible] noncomputable def ec26791_2786_1_246 :
    Nat :=
  ec26791_2786_1_166 ec26791_2786_1_160

@[reducible] noncomputable def ec26791_2786_1_248 :
    Nat :=
  ec26791_2786_1_165 ec26791_2786_1_160

@[reducible] noncomputable def ec26791_2786_1_253 :
    Nat :=
  Nat.add ec26791_2786_1_200 ec26791_2786_1_129

@[reducible] noncomputable def ec26791_2786_1_262 :
    Nat :=
  Nat.add ec26791_2786_1_136 ec26791_2786_1_198

@[reducible] noncomputable def ec26791_2786_1_287 :
    Nat :=
  Nat.add ec26791_2786_1_192 ec26791_2786_1_193

@[reducible] noncomputable def ec26791_2786_1_290 :
    Nat :=
  Nat.add ec26791_2786_1_175 ec26791_2786_1_207

@[reducible] noncomputable def ec26791_2786_1_291 :
    Nat :=
  Nat.add ec26791_2786_1_208 ec26791_2786_1_186

@[reducible] noncomputable def ec26791_2786_1_294 :
    Nat :=
  ec26791_2786_1_15 ec26791_2786_1_290

@[reducible] noncomputable def ec26791_2786_1_295 :
    Nat :=
  Nat.add ec26791_2786_1_210 ec26791_2786_1_196

@[reducible] noncomputable def ec26791_2786_1_298 :
    Nat :=
  Nat.mul (Nat.succ (nat_lit 12798719)) ec26791_2786_1_291

@[reducible] noncomputable def ec26791_2786_1_303 :
    Nat :=
  ec26791_2786_1_16 ec26791_2786_1_295

@[reducible] noncomputable def ec26791_2786_1_306 :
    Nat :=
  Nat.add ec26791_2786_1_171 ec26791_2786_1_239

theorem ec26791_2786_1_311 :
    ∀ (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) (d : Nat) (x : Real) (t : OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 400000002640) d), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 400000002640) ec26791_2786_1_84 (ec26791_2786_1_286 g) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 400000002640) d) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 400000002640) d x t) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 400000002640) ec26791_2786_1_84 (ec26791_2786_1_286 g)) x (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.pos ec26791_2786_1_84 d) :=
  fun (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.atomP (nat_lit 400000002640) ec26791_2786_1_84 (ec26791_2786_1_286 g)

theorem ec26791_2786_1_312 :
    ∀ (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) (d : Nat) (x : Real) (t : OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 400000002640) d), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 400000002640) ec26791_2786_1_84 (ec26791_2786_1_286 g) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 400000002640) d) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 400000002640) d x t) → @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 400000002640) ec26791_2786_1_84 (ec26791_2786_1_286 g) d t :=
  fun (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.tail (nat_lit 400000002640) ec26791_2786_1_84 (ec26791_2786_1_286 g)

theorem ec26791_2786_1_313 :
    ∀ (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 400000002640) ec26791_2786_1_84 (ec26791_2786_1_286 g) ec26791_2786_1_84 (ec26791_2786_1_286 g) :=
  fun (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.full (nat_lit 400000002640) ec26791_2786_1_84 (ec26791_2786_1_286 g)

@[reducible] noncomputable def ec26791_2786_1_315 :
    Nat :=
  Nat.add ec26791_2786_1_215 ec26791_2786_1_212

theorem ec26791_2786_1_316 :
    ∀ (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) (d : Nat) (x : Real) (t : OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 400000002640) d), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 400000002640) ec26791_2786_1_84 (ec26791_2786_1_286 g) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 400000002640) d) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 400000002640) d x t) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 400000002640) ec26791_2786_1_84 (ec26791_2786_1_286 g)) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg x) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.neg ec26791_2786_1_84 d) :=
  fun (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.atomM (nat_lit 400000002640) ec26791_2786_1_84 (ec26791_2786_1_286 g)

theorem ec26791_2786_1_317 :
    ∀ (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) (x y : Real) (k l : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec26791_2786_1_314 g) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg x) k → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec26791_2786_1_314 g) y l → @LT.lt.{0} Real Real.instLT x y → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec26791_2786_1_314 g) (Nat.add k l) Bool.true :=
  fun (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.ofLT (ec26791_2786_1_314 g)

@[reducible] noncomputable def ec26791_2786_1_318 :
    Nat :=
  ec26791_2786_1_16 ec26791_2786_1_306

theorem ec26791_2786_1_319 :
    ∀ (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) (x : Real) (k n : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec26791_2786_1_314 g) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg x) k → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec26791_2786_1_314 g) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale n x)) (Nat.mul n k) :=
  fun (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.scaleM (ec26791_2786_1_314 g)

theorem ec26791_2786_1_320 :
    ∀ (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) (x y : Real) (k l : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec26791_2786_1_314 g) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg x) k → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec26791_2786_1_314 g) y l → @LE.le.{0} Real Real.instLE x y → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec26791_2786_1_314 g) (Nat.add k l) Bool.false :=
  fun (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.ofLE (ec26791_2786_1_314 g)

theorem ec26791_2786_1_321 :
    ∀ (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) (k l : Nat) (s t : Bool), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec26791_2786_1_314 g) k s → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec26791_2786_1_314 g) l t → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec26791_2786_1_314 g) (Nat.add k l) (Bool.or s t) :=
  fun (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.sum (ec26791_2786_1_314 g)

theorem ec26791_2786_1_322 :
    ∀ (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) (k : Nat) (s : Bool) (n : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec26791_2786_1_314 g) k s → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec26791_2786_1_314 g) (Nat.mul (Nat.succ n) k) s :=
  fun (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.mul (ec26791_2786_1_314 g)

theorem ec26791_2786_1_323 :
    ∀ (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) (x : Real) (k n : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec26791_2786_1_314 g) x k → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec26791_2786_1_314 g) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale n x) (Nat.mul n k) :=
  fun (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.scaleP (ec26791_2786_1_314 g)

@[reducible] noncomputable def ec26791_2786_1_326 :
    Nat :=
  Nat.mul (Nat.succ (nat_lit 49994)) ec26791_2786_1_315

@[reducible] noncomputable def ec26791_2786_1_332 :
    Nat :=
  Nat.add ec26791_2786_1_224 ec26791_2786_1_218

@[reducible] noncomputable def ec26791_2786_1_335 :
    Nat :=
  Nat.add ec26791_2786_1_216 ec26791_2786_1_236

@[reducible] noncomputable def ec26791_2786_1_336 :
    Nat :=
  ec26791_2786_1_9 ec26791_2786_1_332

@[reducible] noncomputable def ec26791_2786_1_340 :
    Nat :=
  ec26791_2786_1_9 ec26791_2786_1_335

@[reducible] noncomputable def ec26791_2786_1_342 :
    Nat :=
  Nat.add ec26791_2786_1_240 ec26791_2786_1_221

@[reducible] noncomputable def ec26791_2786_1_348 :
    Nat :=
  Nat.add ec26791_2786_1_248 ec26791_2786_1_221

@[reducible] noncomputable def ec26791_2786_1_350 :
    Nat :=
  Nat.add ec26791_2786_1_238 ec26791_2786_1_226

@[reducible] noncomputable def ec26791_2786_1_351 :
    Nat :=
  ec26791_2786_1_16 ec26791_2786_1_342

@[reducible] noncomputable def ec26791_2786_1_356 :
    Nat :=
  Nat.add ec26791_2786_1_222 ec26791_2786_1_246

@[reducible] noncomputable def ec26791_2786_1_358 :
    Nat :=
  ec26791_2786_1_5 ec26791_2786_1_350

@[reducible] noncomputable def ec26791_2786_1_359 :
    Nat :=
  ec26791_2786_1_5 ec26791_2786_1_348

@[reducible] noncomputable def ec26791_2786_1_361 :
    Nat :=
  Nat.add ec26791_2786_1_287 ec26791_2786_1_168

@[reducible] noncomputable def ec26791_2786_1_362 :
    Nat :=
  ec26791_2786_1_5 ec26791_2786_1_356

@[reducible] noncomputable def ec26791_2786_1_363 :
    Nat :=
  ec26791_2786_1_16 ec26791_2786_1_361

@[reducible] noncomputable def ec26791_2786_1_365 :
    Nat :=
  Nat.add ec26791_2786_1_199 ec26791_2786_1_294

@[reducible] noncomputable def ec26791_2786_1_395 :
    Nat :=
  Nat.add ec26791_2786_1_298 ec26791_2786_1_303

@[reducible] noncomputable def ec26791_2786_1_407 :
    Nat :=
  Nat.add ec26791_2786_1_358 ec26791_2786_1_318

@[reducible] noncomputable def ec26791_2786_1_408 :
    Nat :=
  Nat.add ec26791_2786_1_326 ec26791_2786_1_351

@[reducible] noncomputable def ec26791_2786_1_415 :
    Nat :=
  Nat.add ec26791_2786_1_340 ec26791_2786_1_362

@[reducible] noncomputable def ec26791_2786_1_425 :
    Nat :=
  Nat.add ec26791_2786_1_359 ec26791_2786_1_365

theorem ec26791_2786_1_433 :
    ∀ (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 400000002640) ec26791_2786_1_84 (ec26791_2786_1_286 g) ec26791_2786_1_71 ec26791_2786_1_255 :=
  fun (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) ↦ ec26791_2786_1_312 g ec26791_2786_1_71 (ec26791_2786_1_48 g) ec26791_2786_1_255 (ec26791_2786_1_313 g)

theorem ec26791_2786_1_438 :
    ∀ (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) (d : Nat) (x : Real) (t : OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 400004) d), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 400004) ec26791_2786_1_45 (ec26791_2786_1_436 g) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 400004) d) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 400004) d x t) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 400004) ec26791_2786_1_45 (ec26791_2786_1_436 g)) x (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.pos ec26791_2786_1_45 d) :=
  fun (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.atomP (nat_lit 400004) ec26791_2786_1_45 (ec26791_2786_1_436 g)

theorem ec26791_2786_1_440 :
    ∀ (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) (d : Nat) (x : Real) (t : OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 400004) d), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 400004) ec26791_2786_1_45 (ec26791_2786_1_436 g) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 400004) d) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 400004) d x t) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 400004) ec26791_2786_1_45 (ec26791_2786_1_436 g)) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg x) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.neg ec26791_2786_1_45 d) :=
  fun (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.atomM (nat_lit 400004) ec26791_2786_1_45 (ec26791_2786_1_436 g)

theorem ec26791_2786_1_441 :
    ∀ (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 400004) ec26791_2786_1_45 (ec26791_2786_1_436 g) ec26791_2786_1_45 (ec26791_2786_1_436 g) :=
  fun (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.full (nat_lit 400004) ec26791_2786_1_45 (ec26791_2786_1_436 g)

@[reducible] noncomputable def ec26791_2786_1_442 :
    Nat :=
  Nat.add ec26791_2786_1_363 ec26791_2786_1_395

@[reducible] noncomputable def ec26791_2786_1_445 :
    Nat :=
  Nat.add ec26791_2786_1_336 ec26791_2786_1_407

theorem ec26791_2786_1_457 :
    ∀ (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) (d : Nat) (x : Real) (t : OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 462937648) d), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 462937648) ec26791_2786_1_163 (ec26791_2786_1_452 g) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 462937648) d) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 462937648) d x t) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 462937648) ec26791_2786_1_163 (ec26791_2786_1_452 g)) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg x) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.neg ec26791_2786_1_163 d) :=
  fun (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.atomM (nat_lit 462937648) ec26791_2786_1_163 (ec26791_2786_1_452 g)

theorem ec26791_2786_1_458 :
    ∀ (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 462937648) ec26791_2786_1_163 (ec26791_2786_1_452 g) ec26791_2786_1_163 (ec26791_2786_1_452 g) :=
  fun (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.full (nat_lit 462937648) ec26791_2786_1_163 (ec26791_2786_1_452 g)

theorem ec26791_2786_1_459 :
    ∀ (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) (d : Nat) (x : Real) (t : OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 462937648) d), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 462937648) ec26791_2786_1_163 (ec26791_2786_1_452 g) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 462937648) d) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 462937648) d x t) → @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 462937648) ec26791_2786_1_163 (ec26791_2786_1_452 g) d t :=
  fun (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.tail (nat_lit 462937648) ec26791_2786_1_163 (ec26791_2786_1_452 g)

theorem ec26791_2786_1_460 :
    ∀ (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) (d : Nat) (x : Real) (t : OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 462937648) d), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 462937648) ec26791_2786_1_163 (ec26791_2786_1_452 g) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 462937648) d) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 462937648) d x t) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 462937648) ec26791_2786_1_163 (ec26791_2786_1_452 g)) x (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.pos ec26791_2786_1_163 d) :=
  fun (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.atomP (nat_lit 462937648) ec26791_2786_1_163 (ec26791_2786_1_452 g)

theorem ec26791_2786_1_461 :
    ∀ (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) (k : Nat) (s : Bool) (n : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec26791_2786_1_456 g) k s → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec26791_2786_1_456 g) (Nat.mul (Nat.succ n) k) s :=
  fun (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.mul (ec26791_2786_1_456 g)

theorem ec26791_2786_1_462 :
    ∀ (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) (x y : Real) (k l : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec26791_2786_1_456 g) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg x) k → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec26791_2786_1_456 g) y l → @Eq.{1} Real y x → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec26791_2786_1_456 g) (Nat.add k l) Bool.false :=
  fun (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.ofEqRev (ec26791_2786_1_456 g)

theorem ec26791_2786_1_463 :
    ∀ (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) (x y : Real) (k l : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec26791_2786_1_456 g) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg x) k → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec26791_2786_1_456 g) y l → @LT.lt.{0} Real Real.instLT x y → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec26791_2786_1_456 g) (Nat.add k l) Bool.true :=
  fun (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.ofLT (ec26791_2786_1_456 g)

theorem ec26791_2786_1_464 :
    ∀ (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) (x y : Real) (k l : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec26791_2786_1_456 g) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg x) k → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec26791_2786_1_456 g) y l → @LE.le.{0} Real Real.instLE x y → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec26791_2786_1_456 g) (Nat.add k l) Bool.false :=
  fun (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.ofLE (ec26791_2786_1_456 g)

theorem ec26791_2786_1_465 :
    ∀ (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) (k l : Nat) (s t : Bool), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec26791_2786_1_456 g) k s → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec26791_2786_1_456 g) l t → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec26791_2786_1_456 g) (Nat.add k l) (Bool.or s t) :=
  fun (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.sum (ec26791_2786_1_456 g)

theorem ec26791_2786_1_466 :
    ∀ (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) (x : Real) (k n : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec26791_2786_1_456 g) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg x) k → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec26791_2786_1_456 g) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale n x)) (Nat.mul n k) :=
  fun (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.scaleM (ec26791_2786_1_456 g)

theorem ec26791_2786_1_469 :
    ∀ (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 400000002640) ec26791_2786_1_84 (ec26791_2786_1_286 g) ec26791_2786_1_42 ec26791_2786_1_162 :=
  fun (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) ↦ ec26791_2786_1_312 g ec26791_2786_1_42 ec26791_2786_1_149 ec26791_2786_1_162 (ec26791_2786_1_433 g)

@[reducible] noncomputable def ec26791_2786_1_470 :
    Nat :=
  Nat.add ec26791_2786_1_408 ec26791_2786_1_415

theorem ec26791_2786_1_477 :
    ∀ (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 400000002640) ec26791_2786_1_84 (ec26791_2786_1_286 g) ec26791_2786_1_10 ec26791_2786_1_95 :=
  fun (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) ↦ ec26791_2786_1_312 g ec26791_2786_1_10 ec26791_2786_1_77 ec26791_2786_1_95 (ec26791_2786_1_469 g)

@[reducible] noncomputable def ec26791_2786_1_478 :
    Nat :=
  Nat.add ec26791_2786_1_425 ec26791_2786_1_445

theorem ec26791_2786_1_483 :
    ∀ (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 400000002640) ec26791_2786_1_84 (ec26791_2786_1_286 g)) ec26791_2786_1_55 (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.pos ec26791_2786_1_84 (nat_lit 1)) :=
  fun (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) ↦ ec26791_2786_1_311 g (nat_lit 1) ec26791_2786_1_55 (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.nil (nat_lit 400000002640)) (ec26791_2786_1_477 g)

@[reducible] noncomputable def ec26791_2786_1_485 :
    Nat :=
  Nat.add ec26791_2786_1_442 ec26791_2786_1_470

theorem ec26791_2786_1_490 :
    ∀ (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 400004) ec26791_2786_1_45 (ec26791_2786_1_436 g) ec26791_2786_1_20 (ec26791_2786_1_392 g) :=
  fun (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.tail (nat_lit 400004) ec26791_2786_1_45 (ec26791_2786_1_436 g) ec26791_2786_1_20 (ec26791_2786_1_349 g) (ec26791_2786_1_392 g) (ec26791_2786_1_441 g)

theorem ec26791_2786_1_496 :
    ∀ (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 462937648) ec26791_2786_1_163 (ec26791_2786_1_452 g) ec26791_2786_1_160 (ec26791_2786_1_448 g) :=
  fun (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) ↦ ec26791_2786_1_459 g ec26791_2786_1_160 (ec26791_2786_1_32 g) (ec26791_2786_1_448 g) (ec26791_2786_1_458 g)

theorem ec26791_2786_1_513 :
    ∀ (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) (x y : Real) (k l : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec26791_2786_1_503 g) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg x) k → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec26791_2786_1_503 g) y l → @Eq.{1} Real y x → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec26791_2786_1_503 g) (Nat.add k l) Bool.false :=
  fun (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.ofEqRev (ec26791_2786_1_503 g)

theorem ec26791_2786_1_518 :
    ∀ (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 462937648) ec26791_2786_1_163 (ec26791_2786_1_452 g) ec26791_2786_1_151 (ec26791_2786_1_432 g) :=
  fun (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) ↦ ec26791_2786_1_459 g ec26791_2786_1_151 ec26791_2786_1_214 (ec26791_2786_1_432 g) (ec26791_2786_1_496 g)

theorem ec26791_2786_1_525 :
    ∀ (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 462937648) ec26791_2786_1_163 (ec26791_2786_1_452 g) ec26791_2786_1_145 (ec26791_2786_1_417 g) :=
  fun (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) ↦ ec26791_2786_1_459 g ec26791_2786_1_145 (ec26791_2786_1_25 g) (ec26791_2786_1_417 g) (ec26791_2786_1_518 g)

theorem ec26791_2786_1_526 :
    ∀ (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 462937648) ec26791_2786_1_163 (ec26791_2786_1_452 g) ec26791_2786_1_134 (ec26791_2786_1_396 g) :=
  fun (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) ↦ ec26791_2786_1_459 g ec26791_2786_1_134 (ec26791_2786_1_154 g) (ec26791_2786_1_396 g) (ec26791_2786_1_525 g)

theorem ec26791_2786_1_527 :
    ∀ (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 462937648) ec26791_2786_1_163 (ec26791_2786_1_452 g)) (ec26791_2786_1_29 g) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.pos ec26791_2786_1_163 ec26791_2786_1_120) :=
  fun (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) ↦ ec26791_2786_1_460 g ec26791_2786_1_120 (ec26791_2786_1_29 g) (ec26791_2786_1_381 g) (ec26791_2786_1_526 g)

theorem ec26791_2786_1_528 :
    ∀ (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 462937648) ec26791_2786_1_163 (ec26791_2786_1_452 g) ec26791_2786_1_120 (ec26791_2786_1_381 g) :=
  fun (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) ↦ ec26791_2786_1_459 g ec26791_2786_1_120 (ec26791_2786_1_29 g) (ec26791_2786_1_381 g) (ec26791_2786_1_526 g)

theorem ec26791_2786_1_530 :
    ∀ (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 462937648) ec26791_2786_1_163 (ec26791_2786_1_452 g) ec26791_2786_1_111 ec26791_2786_1_355 :=
  fun (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) ↦ ec26791_2786_1_459 g ec26791_2786_1_111 (ec26791_2786_1_156 g) ec26791_2786_1_355 (ec26791_2786_1_528 g)

theorem ec26791_2786_1_531 :
    ∀ (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 462937648) ec26791_2786_1_163 (ec26791_2786_1_452 g)) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg ec26791_2786_1_155) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.neg ec26791_2786_1_163 ec26791_2786_1_96) :=
  fun (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) ↦ ec26791_2786_1_457 g ec26791_2786_1_96 ec26791_2786_1_155 ec26791_2786_1_276 (ec26791_2786_1_530 g)

theorem ec26791_2786_1_532 :
    ∀ (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 462937648) ec26791_2786_1_163 (ec26791_2786_1_452 g) ec26791_2786_1_96 ec26791_2786_1_276 :=
  fun (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) ↦ ec26791_2786_1_459 g ec26791_2786_1_96 ec26791_2786_1_155 ec26791_2786_1_276 (ec26791_2786_1_530 g)

theorem ec26791_2786_1_533 :
    ∀ (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 462937648) ec26791_2786_1_163 (ec26791_2786_1_452 g) ec26791_2786_1_80 ec26791_2786_1_230 :=
  fun (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) ↦ ec26791_2786_1_459 g ec26791_2786_1_80 ec26791_2786_1_27 ec26791_2786_1_230 (ec26791_2786_1_532 g)

theorem ec26791_2786_1_534 :
    ∀ (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 462937648) ec26791_2786_1_163 (ec26791_2786_1_452 g) ec26791_2786_1_70 ec26791_2786_1_179 :=
  fun (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) ↦ ec26791_2786_1_459 g ec26791_2786_1_70 ec26791_2786_1_23 ec26791_2786_1_179 (ec26791_2786_1_533 g)

theorem ec26791_2786_1_535 :
    ∀ (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 462937648) ec26791_2786_1_163 (ec26791_2786_1_452 g) ec26791_2786_1_49 ec26791_2786_1_148 :=
  fun (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) ↦ ec26791_2786_1_459 g ec26791_2786_1_49 ec26791_2786_1_24 ec26791_2786_1_148 (ec26791_2786_1_534 g)

theorem ec26791_2786_1_536 :
    ∀ (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 462937648) ec26791_2786_1_163 (ec26791_2786_1_452 g) ec26791_2786_1_11 ec26791_2786_1_86 :=
  fun (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) ↦ ec26791_2786_1_459 g ec26791_2786_1_11 ec26791_2786_1_55 ec26791_2786_1_86 (ec26791_2786_1_535 g)

theorem ec26791_2786_1_539 :
    ∀ (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec26791_2786_1_456 g) (Nat.mul (Nat.succ (nat_lit 49994)) ec26791_2786_1_315) Bool.false :=
  fun (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) ↦ ec26791_2786_1_461 g ec26791_2786_1_315 Bool.false (nat_lit 49994) (ec26791_2786_1_464 g (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale (nat_lit 594) ec26791_2786_1_155) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale (nat_lit 256) ec26791_2786_1_27) ec26791_2786_1_215 ec26791_2786_1_212 (ec26791_2786_1_466 g ec26791_2786_1_155 ec26791_2786_1_208 (nat_lit 594) (ec26791_2786_1_531 g)) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.scaleP (ec26791_2786_1_456 g) ec26791_2786_1_27 ec26791_2786_1_201 (nat_lit 256) (ec26791_2786_1_460 g ec26791_2786_1_80 ec26791_2786_1_27 ec26791_2786_1_230 (ec26791_2786_1_532 g))) (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.Scale.enclose Bool.true (nat_lit 5) (nat_lit 256) (nat_lit 594) (nat_lit 595) (@Eq.refl.{1} Bool Bool.true) (@Eq.refl.{1} Bool Bool.true)).1)

theorem ec26791_2786_1_543 :
    ∀ (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec26791_2786_1_456 g) (Nat.mul (Nat.succ (nat_lit 42495749)) ec26791_2786_1_290) Bool.false :=
  fun (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) ↦ ec26791_2786_1_461 g ec26791_2786_1_290 Bool.false (nat_lit 42495749) (ec26791_2786_1_462 g ec26791_2786_1_55 ec26791_2786_1_155 ec26791_2786_1_175 ec26791_2786_1_207 (ec26791_2786_1_457 g ec26791_2786_1_11 ec26791_2786_1_55 ec26791_2786_1_86 (ec26791_2786_1_535 g)) (ec26791_2786_1_460 g ec26791_2786_1_96 ec26791_2786_1_155 ec26791_2786_1_276 (ec26791_2786_1_530 g)) (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.Scale.linear ec26791_2786_1_155 ec26791_2786_1_55 Bool.false (nat_lit 1) (nat_lit 0) OAI.NumberTheory.Transcendence.Arith.Scl.Rules.Scale.logTwo))

theorem ec26791_2786_1_544 :
    ∀ (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec26791_2786_1_456 g) (Nat.mul (Nat.succ (nat_lit 1279871)) ec26791_2786_1_295) Bool.false :=
  fun (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) ↦ ec26791_2786_1_461 g ec26791_2786_1_295 Bool.false (nat_lit 1279871) (ec26791_2786_1_462 g (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale (nat_lit 10) ec26791_2786_1_27) ec26791_2786_1_23 ec26791_2786_1_210 ec26791_2786_1_196 (ec26791_2786_1_466 g ec26791_2786_1_27 ec26791_2786_1_203 (nat_lit 10) (ec26791_2786_1_457 g ec26791_2786_1_80 ec26791_2786_1_27 ec26791_2786_1_230 (ec26791_2786_1_532 g))) (ec26791_2786_1_460 g ec26791_2786_1_70 ec26791_2786_1_23 ec26791_2786_1_179 (ec26791_2786_1_533 g)) (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.Scale.Kpower Bool.true (nat_lit 9765625) (nat_lit 10) (nat_lit 5) (@Eq.refl.{1} Bool Bool.true)))

theorem ec26791_2786_1_545 :
    ∀ (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec26791_2786_1_456 g) ec26791_2786_1_303 Bool.false → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec26791_2786_1_456 g) (Nat.add ec26791_2786_1_298 ec26791_2786_1_303) (Bool.or Bool.false Bool.false) :=
  fun (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) ↦ ec26791_2786_1_465 g ec26791_2786_1_298 ec26791_2786_1_303 Bool.false Bool.false (ec26791_2786_1_461 g ec26791_2786_1_291 Bool.false (nat_lit 12798719) (ec26791_2786_1_462 g ec26791_2786_1_155 ec26791_2786_1_24 ec26791_2786_1_208 ec26791_2786_1_186 (ec26791_2786_1_531 g) (ec26791_2786_1_460 g ec26791_2786_1_49 ec26791_2786_1_24 ec26791_2786_1_148 (ec26791_2786_1_534 g)) (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.Scale.K2 Bool.true)))

theorem ec26791_2786_1_546 :
    ∀ (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec26791_2786_1_456 g) ec26791_2786_1_351 Bool.false → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec26791_2786_1_456 g) (Nat.add ec26791_2786_1_326 ec26791_2786_1_351) (Bool.or Bool.false Bool.false) :=
  fun (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) ↦ ec26791_2786_1_465 g ec26791_2786_1_326 ec26791_2786_1_351 Bool.false Bool.false (ec26791_2786_1_539 g)

theorem ec26791_2786_1_547 :
    ∀ (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec26791_2786_1_456 g) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.add ec26791_2786_1_59 ec26791_2786_1_23)) (Nat.add ec26791_2786_1_192 ec26791_2786_1_193) :=
  fun (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.addM (ec26791_2786_1_456 g) ec26791_2786_1_59 ec26791_2786_1_23 ec26791_2786_1_192 ec26791_2786_1_193 (ec26791_2786_1_466 g ec26791_2786_1_24 ec26791_2786_1_185 (nat_lit 10) (ec26791_2786_1_457 g ec26791_2786_1_49 ec26791_2786_1_24 ec26791_2786_1_148 (ec26791_2786_1_534 g))) (ec26791_2786_1_457 g ec26791_2786_1_70 ec26791_2786_1_23 ec26791_2786_1_179 (ec26791_2786_1_533 g))

theorem ec26791_2786_1_548 :
    ∀ (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec26791_2786_1_456 g) ec26791_2786_1_34 ec26791_2786_1_168 → @Eq.{1} Real ec26791_2786_1_34 (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.add ec26791_2786_1_59 ec26791_2786_1_23) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec26791_2786_1_456 g) (Nat.add ec26791_2786_1_287 ec26791_2786_1_168) Bool.false :=
  fun (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) ↦ ec26791_2786_1_462 g (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.add ec26791_2786_1_59 ec26791_2786_1_23) ec26791_2786_1_34 ec26791_2786_1_287 ec26791_2786_1_168 (ec26791_2786_1_547 g)

theorem ec26791_2786_1_561 :
    ∀ (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec26791_2786_1_456 g) (Nat.add ec26791_2786_1_358 ec26791_2786_1_318) (Bool.or Bool.false Bool.false) :=
  fun (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) ↦ ec26791_2786_1_465 g ec26791_2786_1_358 ec26791_2786_1_318 Bool.false Bool.false (ec26791_2786_1_461 g ec26791_2786_1_350 Bool.false (nat_lit 127) (ec26791_2786_1_462 g (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale (nat_lit 100) (ec26791_2786_1_25 g)) (ec26791_2786_1_154 g) ec26791_2786_1_238 ec26791_2786_1_226 (ec26791_2786_1_466 g (ec26791_2786_1_25 g) ec26791_2786_1_233 (nat_lit 100) (ec26791_2786_1_457 g ec26791_2786_1_145 (ec26791_2786_1_25 g) (ec26791_2786_1_417 g) (ec26791_2786_1_518 g))) (ec26791_2786_1_460 g ec26791_2786_1_134 (ec26791_2786_1_154 g) (ec26791_2786_1_396 g) (ec26791_2786_1_525 g)) (ec26791_2786_1_108 g).2.1)) (ec26791_2786_1_461 g ec26791_2786_1_306 Bool.false (nat_lit 1279871) (ec26791_2786_1_462 g ec26791_2786_1_34 ec26791_2786_1_214 ec26791_2786_1_171 ec26791_2786_1_239 (ec26791_2786_1_457 g (nat_lit 1) ec26791_2786_1_34 (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.nil (nat_lit 462937648)) (ec26791_2786_1_536 g)) (ec26791_2786_1_460 g ec26791_2786_1_151 ec26791_2786_1_214 (ec26791_2786_1_432 g) (ec26791_2786_1_496 g)) (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.Scale.liftUnit Bool.true ec26791_2786_1_205 Bool.false (nat_lit 10000000000) (nat_lit 1) ec26791_2786_1_176)))

theorem ec26791_2786_1_570 :
    ∀ (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement), @Eq.{1} Real ec26791_2786_1_34 (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.add ec26791_2786_1_59 ec26791_2786_1_23) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec26791_2786_1_456 g) (Nat.add ec26791_2786_1_287 ec26791_2786_1_168) Bool.false :=
  fun (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) ↦ ec26791_2786_1_548 g (ec26791_2786_1_460 g (nat_lit 1) ec26791_2786_1_34 (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.nil (nat_lit 462937648)) (ec26791_2786_1_536 g))

theorem ec26791_2786_1_571 :
    ∀ (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec26791_2786_1_456 g) (Nat.add ec26791_2786_1_287 ec26791_2786_1_168) Bool.false :=
  fun (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) ↦ ec26791_2786_1_570 g (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.Scale.Kproduct Bool.true (nat_lit 10000000000) (nat_lit 10) (nat_lit 2) (nat_lit 9765625) (@Eq.refl.{1} Bool Bool.true) (@Eq.refl.{1} Bool Bool.true))

theorem ec26791_2786_1_572 :
    ∀ (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec26791_2786_1_456 g) (Nat.add ec26791_2786_1_199 ec26791_2786_1_294) (Bool.or Bool.true Bool.false) :=
  fun (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) ↦ ec26791_2786_1_465 g ec26791_2786_1_199 ec26791_2786_1_294 Bool.true Bool.false (ec26791_2786_1_461 g ec26791_2786_1_181 Bool.true (nat_lit 42495749) (ec26791_2786_1_463 g OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.zero ec26791_2786_1_55 (nat_lit 0) ec26791_2786_1_178 (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.zeroM (ec26791_2786_1_456 g)) (ec26791_2786_1_460 g ec26791_2786_1_11 ec26791_2786_1_55 ec26791_2786_1_86 (ec26791_2786_1_535 g)) OAI.NumberTheory.Transcendence.Arith.Scl.Rules.one_rule)) (ec26791_2786_1_543 g)

theorem ec26791_2786_1_573 :
    ∀ (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec26791_2786_1_456 g) (Nat.mul (Nat.succ (nat_lit 1279871)) ec26791_2786_1_361) Bool.false :=
  fun (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) ↦ ec26791_2786_1_461 g ec26791_2786_1_361 Bool.false (nat_lit 1279871) (ec26791_2786_1_571 g)

theorem ec26791_2786_1_577 :
    ∀ (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec26791_2786_1_456 g) ec26791_2786_1_395 Bool.false → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec26791_2786_1_456 g) (Nat.add ec26791_2786_1_363 ec26791_2786_1_395) (Bool.or Bool.false Bool.false) :=
  fun (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) ↦ ec26791_2786_1_465 g ec26791_2786_1_363 ec26791_2786_1_395 Bool.false Bool.false (ec26791_2786_1_573 g)

theorem ec26791_2786_1_586 :
    ∀ (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec26791_2786_1_456 g) (Nat.add ec26791_2786_1_298 ec26791_2786_1_303) (Bool.or Bool.false Bool.false) :=
  fun (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) ↦ ec26791_2786_1_545 g (ec26791_2786_1_544 g)

theorem ec26791_2786_1_600 :
    ∀ (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec26791_2786_1_456 g) (Nat.add ec26791_2786_1_336 ec26791_2786_1_407) (Bool.or Bool.false Bool.false) :=
  fun (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) ↦ ec26791_2786_1_465 g ec26791_2786_1_336 ec26791_2786_1_407 Bool.false Bool.false (ec26791_2786_1_461 g ec26791_2786_1_332 Bool.false (nat_lit 12799) (ec26791_2786_1_462 g (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale (nat_lit 100) (ec26791_2786_1_29 g)) (ec26791_2786_1_156 g) ec26791_2786_1_224 ec26791_2786_1_218 (ec26791_2786_1_466 g (ec26791_2786_1_29 g) ec26791_2786_1_220 (nat_lit 100) (ec26791_2786_1_457 g ec26791_2786_1_120 (ec26791_2786_1_29 g) (ec26791_2786_1_381 g) (ec26791_2786_1_526 g))) (ec26791_2786_1_460 g ec26791_2786_1_111 (ec26791_2786_1_156 g) ec26791_2786_1_355 (ec26791_2786_1_528 g)) (ec26791_2786_1_109 g).2.1)) (ec26791_2786_1_561 g)

theorem ec26791_2786_1_663 :
    ∀ (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec26791_2786_1_456 g) (Nat.add ec26791_2786_1_363 ec26791_2786_1_395) (Bool.or Bool.false Bool.false) :=
  fun (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) ↦ ec26791_2786_1_577 g (ec26791_2786_1_586 g)

theorem ec26791_2786_1_671 :
    ∀ (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec26791_2786_1_456 g) ec26791_2786_1_470 Bool.false → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec26791_2786_1_456 g) (Nat.add ec26791_2786_1_442 ec26791_2786_1_470) (Bool.or Bool.false Bool.false) :=
  fun (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) ↦ ec26791_2786_1_465 g ec26791_2786_1_442 ec26791_2786_1_470 Bool.false Bool.false (ec26791_2786_1_663 g)

theorem ec26791_2786_1_785 :
    ∀ (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement), Not (@LE.le.{0} Real Real.instLE (ec26791_2786_1_386 g) (ec26791_2786_1_26 g)) → @LT.lt.{0} Real Real.instLT (ec26791_2786_1_26 g) (ec26791_2786_1_386 g) :=
  fun (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) (h : Not (@LE.le.{0} Real Real.instLE (ec26791_2786_1_386 g) (ec26791_2786_1_26 g))) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Asym.realNLe (ec26791_2786_1_386 g) (ec26791_2786_1_26 g) h

lemma C_pos : 0 < g.C := lt_of_lt_of_le (by norm_num) g.hC

end OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement
end
end
end


