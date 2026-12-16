-- Prove2me | Definitions.hex_99.hex_2e.Def_OAIQ844VE413
-- name    : OAIQ844VE413
-- status  : Definition
-- author  : @dbenbenn
-- created : 2026-12-16T22:29:14.946566+00:00
-- url     : https://prove2.me/theorems/992e7dbb-e400-50e6-aefa-c45eb530d5da
-- title:
--   Definitions bundle OAIQ844VE413 of the split of OpenAI, Vojta's conjecture and strong Bombieri-Lang
-- statement:
--   A definitions bundle of the split of OpenAI's proof of `OAI.NumberTheory.EffectiveVojta.Solvers.solve_correct`, `OAI.NumberTheory.EffectiveVojta.Solvers.prescribed_correct` and `OAI.NumberTheory.EffectiveVojta.Solvers.coverage`, carved from OpenAI's openai/math development (OpenAI, *Vojta's conjecture and strong Bombieri-Lang*, OpenAI Math Release, December 11, 2026, result family 383, [github.com/openai/math](https://github.com/openai/math) at commit 0a7d702, Apache License 2.0) and ported to Lean 4.33.1 and Mathlib 0df444a. The declarations and their proofs are OpenAI's.
--
--   **Contents.** It holds 120 declarations of OpenAI's Lean: 42 definitions and 78 theorems. The definitions and types are `OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.ec98142_758_1_100`, `OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.ec98142_758_1_104`, `OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.ec98142_758_1_112`, `OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.ec98142_758_1_113`, `OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.ec98142_758_1_115`, `OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.ec98142_758_1_117`, `OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.ec98142_758_1_119`, `OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.ec98142_758_1_120`, `OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.ec98142_758_1_123`, `OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.ec98142_758_1_125`, `OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.ec98142_758_1_127`, `OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.ec98142_758_1_128`, `OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.ec98142_758_1_129`, `OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.ec98142_758_1_132`, `OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.ec98142_758_1_134`, `OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.ec98142_758_1_136`, `OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.ec98142_758_1_137`, `OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.ec98142_758_1_139`, `OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.ec98142_758_1_141`, `OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.ec98142_758_1_143`, `OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.ec98142_758_1_145`, `OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.ec98142_758_1_147`, `OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.ec98142_758_1_150`, `OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.ec98142_758_1_153`, `OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.ec98142_758_1_155`, `OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.ec98142_758_1_157`, `OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.ec98142_758_1_159`, `OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.ec98142_758_1_170`, `OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.ec98142_758_1_184`, `OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.ec98142_758_1_186`, `OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.ec98142_758_1_188`, `OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.ec98142_758_1_29`, `OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.ec98142_758_1_30`, `OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.ec98142_758_1_32`, `OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.ec98142_758_1_34`, `OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.ec98142_758_1_38`, `OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.ec98142_758_1_39`, `OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.ec98142_758_1_40`, `OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.ec98142_758_1_45`, `OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.ec98142_758_1_52` and 2 more.
--
--   **Sources.** They come from these modules of lean/OAI/NumberTheory, in whole or in part: [`EffectiveVojta_Obstruction_PaddedPath`](https://github.com/openai/math/blob/0a7d702ba75db81ba09de7600adeefcd637588c1/lean/OAI/NumberTheory/EffectiveVojta/Obstruction/PaddedPath.lean), [`EffectiveVojta_Obstruction_Padding`](https://github.com/openai/math/blob/0a7d702ba75db81ba09de7600adeefcd637588c1/lean/OAI/NumberTheory/EffectiveVojta/Obstruction/Padding.lean), [`EffectiveVojta_Obstruction_SmallMasks`](https://github.com/openai/math/blob/0a7d702ba75db81ba09de7600adeefcd637588c1/lean/OAI/NumberTheory/EffectiveVojta/Obstruction/SmallMasks.lean).
--
--   **Imports.** It imports the bundles `OAIQ844VE403` and `OAIQ844VE406` of this split.
--
--   **Imported by** (directly, in this split): the bundles `OAIQ844VE418` and `OAIQ844VE420`.
-- source:
--   OpenAI, Vojta's conjecture and strong Bombieri-Lang, OpenAI Math Release, December 11, 2026, https://github.com/openai/math (result family 383; paper: https://github.com/openai/math/blob/0a7d702ba75db81ba09de7600adeefcd637588c1/preprints/Vojtas-conjecture-and-strong-Bombieri-Lang-December-11-2026/paper.pdf; Apache License 2.0); definitions carved from lean/OAI/NumberTheory at commit 0a7d702

import Lean
import Mathlib.Algebra.BigOperators.Fin
import Mathlib.Algebra.Field.ZMod
import Mathlib.Algebra.Group.Pointwise.Set.Basic
import Mathlib.Algebra.Group.Pointwise.Set.ListOfFn
import Mathlib.Algebra.MvPolynomial.Basic
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Algebra.Order.BigOperators.Ring.Finset
import Mathlib.Algebra.Polynomial.Taylor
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
import Mathlib.Analysis.Normed.Ring.Basic
import Mathlib.Analysis.SpecialFunctions.Log.Base
import Mathlib.Analysis.SpecialFunctions.Log.Basic
import Mathlib.Analysis.VonNeumannAlgebra.Basic
import Mathlib.Combinatorics.SimpleGraph.Paths
import Mathlib.Combinatorics.Young.YoungDiagram
import Mathlib.Data.List.Nodup
import Mathlib.Data.Matrix.Basic
import Mathlib.Data.Matrix.ColumnRowPartitioned
import Mathlib.Data.Nat.Squarefree
import Mathlib.Data.Real.Basic
import Mathlib.Data.ZMod.Basic
import Mathlib.Geometry.Manifold.IsManifold.Basic
import Mathlib.GroupTheory.FreeGroup.Basic
import Mathlib.LinearAlgebra.Dimension.Finrank
import Mathlib.LinearAlgebra.Matrix.Block
import Mathlib.LinearAlgebra.Matrix.GeneralLinearGroup.Defs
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
import Mathlib.RingTheory.Nilpotent.Basic
import Mathlib.Tactic.DeriveFintype
import Mathlib.Tactic.GCongr
import Mathlib.Topology.Algebra.LinearMapCompletion
import Definitions.hex_ab.hex_ba.Def_OAIQ844VE403
import Definitions.hex_2d.hex_a1.Def_OAIQ844VE406

section
-- module Solutions.OAIQ844VE.EffectiveVojta_Obstruction_SmallMasks
attribute [-instance] _root_.AlgebraicGeometry.AffineSpace.instSmoothOverSchemeInferInstanceOverClass_solutions _root_.AlgebraicGeometry.IsSchemeTheoreticallyDominant.instToImage_solutions _root_.AlgebraicGeometry.Scheme.IdealSheafData.instIsIntegralSubschemeVanishingIdealClosureCarrierCarrierCommRingCatSingletonSet_solutions _root_.AlgebraicGeometry.Scheme.IdealSheafData.instIsReducedSubschemeVanishingIdeal_solutions _root_.AlgebraicGeometry.flat_fromSpecStalk _root_.DualNumber.localRing _root_.OAI.NumberTheory.Transcendence.Deep.instPreservesLimitsOfShapeArrowLeftFunc_solutions _root_.OAI.NumberTheory.Transcendence.Deep.instPreservesLimitsOfShapeArrowRightFunc_solutions _root_.OAI.NumberTheory.Transcendence.GA.Piece.instMulDeg0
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

open ABC.Effective.Fold (Tiny reduce)
open OAI.NumberTheory.ABC Decoder Transport
open Real (exp log)

variable (P : ProbeParameters)

@[reducible] noncomputable def ec98142_758_1_29 :
    Nat → Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.neg ec98142_758_1_21

@[reducible] noncomputable def ec98142_758_1_30 :
    Nat → Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.pos ec98142_758_1_21

@[reducible] noncomputable def ec98142_758_1_32 :
    Nat :=
  ec98142_758_1_30 (nat_lit 1)

@[reducible] noncomputable def ec98142_758_1_34 :
    Nat :=
  ec98142_758_1_29 (nat_lit 1)

@[reducible] noncomputable def ec98142_758_1_38 :
    Nat :=
  Nat.add (nat_lit 0) ec98142_758_1_32

@[reducible] noncomputable def ec98142_758_1_39 :
    Nat :=
  Nat.mul (nat_lit 1000000) ec98142_758_1_34

@[reducible] noncomputable def ec98142_758_1_40 :
    Nat :=
  ec98142_758_1_30 ec98142_758_1_6

@[reducible] noncomputable def ec98142_758_1_45 :
    Nat :=
  Nat.mul (Nat.succ (nat_lit 999999)) ec98142_758_1_38

@[reducible] noncomputable def ec98142_758_1_52 :
    Nat :=
  Nat.add ec98142_758_1_39 ec98142_758_1_40

@[reducible] noncomputable def ec98142_758_1_96 :
    Nat → Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.neg ec98142_758_1_93

@[reducible] noncomputable def ec98142_758_1_98 :
    Nat :=
  ec98142_758_1_96 (nat_lit 1)

@[reducible] noncomputable def ec98142_758_1_100 :
    Nat :=
  ec98142_758_1_96 ec98142_758_1_5

@[reducible] noncomputable def ec98142_758_1_104 :
    Nat :=
  Nat.mul (nat_lit 69) ec98142_758_1_98

theorem ec98142_758_1_105 :
    @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 4000004) ec98142_758_1_21 ec98142_758_1_91 ec98142_758_1_21 ec98142_758_1_91 :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.full (nat_lit 4000004) ec98142_758_1_21 ec98142_758_1_91

theorem ec98142_758_1_107 :
    ∀ (d : Nat) (x : Real) (t : OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 4000004) d), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 4000004) ec98142_758_1_21 ec98142_758_1_91 (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 4000004) d) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 4000004) d x t) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 4000004) ec98142_758_1_21 ec98142_758_1_91) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg x) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.neg ec98142_758_1_21 d) :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.atomM (nat_lit 4000004) ec98142_758_1_21 ec98142_758_1_91

theorem ec98142_758_1_108 :
    ∀ (d : Nat) (x : Real) (t : OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 4000004) d), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 4000004) ec98142_758_1_21 ec98142_758_1_91 (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 4000004) d) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 4000004) d x t) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 4000004) ec98142_758_1_21 ec98142_758_1_91) x (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.pos ec98142_758_1_21 d) :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.atomP (nat_lit 4000004) ec98142_758_1_21 ec98142_758_1_91

@[reducible] noncomputable def ec98142_758_1_112 :
    Nat :=
  ec98142_758_1_96 ec98142_758_1_26

@[reducible] noncomputable def ec98142_758_1_113 :
    Nat :=
  Nat.mul (nat_lit 594) ec98142_758_1_100

@[reducible] noncomputable def ec98142_758_1_115 :
    Nat :=
  ec98142_758_1_96 ec98142_758_1_33

@[reducible] noncomputable def ec98142_758_1_117 :
    Nat :=
  ec98142_758_1_96 ec98142_758_1_41

@[reducible] noncomputable def ec98142_758_1_119 :
    Nat :=
  Nat.mul (nat_lit 6) ec98142_758_1_117

@[reducible] noncomputable def ec98142_758_1_120 :
    Nat :=
  ec98142_758_1_96 ec98142_758_1_44

@[reducible] noncomputable def ec98142_758_1_123 :
    Nat :=
  ec98142_758_1_96 ec98142_758_1_46

@[reducible] noncomputable def ec98142_758_1_125 :
    Nat :=
  Nat.mul (nat_lit 387) ec98142_758_1_120

@[reducible] noncomputable def ec98142_758_1_127 :
    Nat :=
  ec98142_758_1_96 ec98142_758_1_47

@[reducible] noncomputable def ec98142_758_1_128 :
    Nat :=
  Nat.mul (nat_lit 6) ec98142_758_1_127

@[reducible] noncomputable def ec98142_758_1_129 :
    Nat :=
  ec98142_758_1_96 ec98142_758_1_48

@[reducible] noncomputable def ec98142_758_1_132 :
    Nat :=
  ec98142_758_1_96 ec98142_758_1_51

@[reducible] noncomputable def ec98142_758_1_134 :
    Nat :=
  Nat.mul (nat_lit 65536) ec98142_758_1_129

@[reducible] noncomputable def ec98142_758_1_136 :
    Nat :=
  ec98142_758_1_96 ec98142_758_1_57

@[reducible] noncomputable def ec98142_758_1_137 :
    Nat :=
  Nat.mul (nat_lit 300) ec98142_758_1_132

@[reducible] noncomputable def ec98142_758_1_139 :
    Nat :=
  ec98142_758_1_96 ec98142_758_1_64

@[reducible] noncomputable def ec98142_758_1_141 :
    Nat :=
  ec98142_758_1_96 ec98142_758_1_65

@[reducible] noncomputable def ec98142_758_1_143 :
    Nat :=
  ec98142_758_1_96 ec98142_758_1_69

@[reducible] noncomputable def ec98142_758_1_145 :
    Nat :=
  ec98142_758_1_96 ec98142_758_1_72

@[reducible] noncomputable def ec98142_758_1_147 :
    Nat :=
  ec98142_758_1_96 ec98142_758_1_73

@[reducible] noncomputable def ec98142_758_1_150 :
    Nat :=
  ec98142_758_1_96 ec98142_758_1_80

@[reducible] noncomputable def ec98142_758_1_153 :
    Nat :=
  ec98142_758_1_96 ec98142_758_1_83

@[reducible] noncomputable def ec98142_758_1_155 :
    Nat :=
  ec98142_758_1_96 ec98142_758_1_87

@[reducible] noncomputable def ec98142_758_1_157 :
    Nat :=
  ec98142_758_1_96 ec98142_758_1_88

@[reducible] noncomputable def ec98142_758_1_159 :
    Nat :=
  ec98142_758_1_96 ec98142_758_1_92

@[reducible] noncomputable def ec98142_758_1_170 :
    Nat :=
  Nat.add ec98142_758_1_119 ec98142_758_1_123

theorem ec98142_758_1_180 :
    @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 4000004) ec98142_758_1_21 ec98142_758_1_91 ec98142_758_1_6 ec98142_758_1_42 :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.tail (nat_lit 4000004) ec98142_758_1_21 ec98142_758_1_91 ec98142_758_1_6 ec98142_758_1_66 ec98142_758_1_42 ec98142_758_1_105

@[reducible] noncomputable def ec98142_758_1_184 :
    Nat :=
  Nat.add ec98142_758_1_139 ec98142_758_1_141

@[reducible] noncomputable def ec98142_758_1_186 :
    Nat :=
  Nat.add ec98142_758_1_155 ec98142_758_1_125

@[reducible] noncomputable def ec98142_758_1_188 :
    Nat :=
  ec98142_758_1_3 ec98142_758_1_186

theorem ec98142_758_1_235 :
    @LT.lt.{0} Real Real.instLT OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.zero ec98142_758_1_66 :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.concludeLT (nat_lit 4000004) ec98142_758_1_21 ec98142_758_1_91 (Nat.add ec98142_758_1_45 ec98142_758_1_52) OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.zero ec98142_758_1_66 (nat_lit 0) (ec98142_758_1_29 ec98142_758_1_6) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.zeroP ec98142_758_1_106) (ec98142_758_1_107 ec98142_758_1_6 ec98142_758_1_66 ec98142_758_1_42 ec98142_758_1_105) (nat_lit 0) (@Eq.refl.{1} Bool Bool.true) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.sum ec98142_758_1_106 ec98142_758_1_45 ec98142_758_1_52 Bool.true Bool.false (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.mul ec98142_758_1_106 ec98142_758_1_38 Bool.true (nat_lit 999999) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.ofLT ec98142_758_1_106 OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.zero ec98142_758_1_28 (nat_lit 0) ec98142_758_1_32 (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.zeroM ec98142_758_1_106) (ec98142_758_1_108 (nat_lit 1) ec98142_758_1_28 (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.nil (nat_lit 4000004)) ec98142_758_1_180) OAI.NumberTheory.Transcendence.Arith.Scl.Rules.one_rule)) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.ofEqRev ec98142_758_1_106 (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale (nat_lit 1000000) ec98142_758_1_28) ec98142_758_1_66 ec98142_758_1_39 ec98142_758_1_40 (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.scaleM ec98142_758_1_106 ec98142_758_1_28 ec98142_758_1_34 (nat_lit 1000000) (ec98142_758_1_107 (nat_lit 1) ec98142_758_1_28 (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.nil (nat_lit 4000004)) ec98142_758_1_180)) (ec98142_758_1_108 ec98142_758_1_6 ec98142_758_1_66 ec98142_758_1_42 ec98142_758_1_105) (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.Scale.linear ec98142_758_1_66 ec98142_758_1_28 Bool.false (nat_lit 1000000) (nat_lit 0) ec98142_758_1_63)))

theorem ec98142_758_1_260 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (r : OAI.NumberTheory.ABC.Decoder.Root (OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters.s P)) (d : Nat) (x : Real) (t : OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 2040296469844) d), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 2040296469844) ec98142_758_1_93 (ec98142_758_1_259 P r) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 2040296469844) d) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 2040296469844) d x t) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 2040296469844) ec98142_758_1_93 (ec98142_758_1_259 P r)) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg x) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.neg ec98142_758_1_93 d) :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (r : OAI.NumberTheory.ABC.Decoder.Root (OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters.s P)) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.atomM (nat_lit 2040296469844) ec98142_758_1_93 (ec98142_758_1_259 P r)

theorem ec98142_758_1_262 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (r : OAI.NumberTheory.ABC.Decoder.Root (OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters.s P)), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 2040296469844) ec98142_758_1_93 (ec98142_758_1_259 P r) ec98142_758_1_93 (ec98142_758_1_259 P r) :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (r : OAI.NumberTheory.ABC.Decoder.Root (OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters.s P)) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.full (nat_lit 2040296469844) ec98142_758_1_93 (ec98142_758_1_259 P r)

theorem ec98142_758_1_263 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (r : OAI.NumberTheory.ABC.Decoder.Root (OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters.s P)) (d : Nat) (x : Real) (t : OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 2040296469844) d), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 2040296469844) ec98142_758_1_93 (ec98142_758_1_259 P r) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 2040296469844) d) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 2040296469844) d x t) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 2040296469844) ec98142_758_1_93 (ec98142_758_1_259 P r)) x (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.pos ec98142_758_1_93 d) :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (r : OAI.NumberTheory.ABC.Decoder.Root (OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters.s P)) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.atomP (nat_lit 2040296469844) ec98142_758_1_93 (ec98142_758_1_259 P r)

theorem ec98142_758_1_264 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (r : OAI.NumberTheory.ABC.Decoder.Root (OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters.s P)) (d : Nat) (x : Real) (t : OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 2040296469844) d), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 2040296469844) ec98142_758_1_93 (ec98142_758_1_259 P r) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 2040296469844) d) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 2040296469844) d x t) → @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 2040296469844) ec98142_758_1_93 (ec98142_758_1_259 P r) d t :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (r : OAI.NumberTheory.ABC.Decoder.Root (OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters.s P)) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.tail (nat_lit 2040296469844) ec98142_758_1_93 (ec98142_758_1_259 P r)

theorem ec98142_758_1_265 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (r : OAI.NumberTheory.ABC.Decoder.Root (OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters.s P)) (x y : Real) (k l : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec98142_758_1_261 P r) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg x) k → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec98142_758_1_261 P r) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg y) l → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec98142_758_1_261 P r) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.add x y)) (Nat.add k l) :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (r : OAI.NumberTheory.ABC.Decoder.Root (OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters.s P)) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.addM (ec98142_758_1_261 P r)

theorem ec98142_758_1_266 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (r : OAI.NumberTheory.ABC.Decoder.Root (OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters.s P)) (x : Real) (k n : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec98142_758_1_261 P r) x k → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec98142_758_1_261 P r) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale n x) (Nat.mul n k) :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (r : OAI.NumberTheory.ABC.Decoder.Root (OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters.s P)) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.scaleP (ec98142_758_1_261 P r)

theorem ec98142_758_1_267 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (r : OAI.NumberTheory.ABC.Decoder.Root (OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters.s P)) (k l : Nat) (s t : Bool), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec98142_758_1_261 P r) k s → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec98142_758_1_261 P r) l t → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec98142_758_1_261 P r) (Nat.add k l) (Bool.or s t) :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (r : OAI.NumberTheory.ABC.Decoder.Root (OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters.s P)) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.sum (ec98142_758_1_261 P r)

theorem ec98142_758_1_268 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (r : OAI.NumberTheory.ABC.Decoder.Root (OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters.s P)) (x y : Real) (k l : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec98142_758_1_261 P r) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg x) k → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec98142_758_1_261 P r) y l → @LE.le.{0} Real Real.instLE x y → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec98142_758_1_261 P r) (Nat.add k l) Bool.false :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (r : OAI.NumberTheory.ABC.Decoder.Root (OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters.s P)) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.ofLE (ec98142_758_1_261 P r)

theorem ec98142_758_1_269 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (r : OAI.NumberTheory.ABC.Decoder.Root (OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters.s P)) (x y : Real) (k l : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec98142_758_1_261 P r) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg x) k → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec98142_758_1_261 P r) y l → @Eq.{1} Real x y → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec98142_758_1_261 P r) (Nat.add k l) Bool.false :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (r : OAI.NumberTheory.ABC.Decoder.Root (OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters.s P)) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.ofEq (ec98142_758_1_261 P r)

theorem ec98142_758_1_270 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (r : OAI.NumberTheory.ABC.Decoder.Root (OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters.s P)) (x y : Real) (k l : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec98142_758_1_261 P r) x k → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec98142_758_1_261 P r) y l → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec98142_758_1_261 P r) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.add x y) (Nat.add k l) :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (r : OAI.NumberTheory.ABC.Decoder.Root (OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters.s P)) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.addP (ec98142_758_1_261 P r)

theorem ec98142_758_1_271 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (r : OAI.NumberTheory.ABC.Decoder.Root (OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters.s P)) (x y : Real) (k l : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec98142_758_1_261 P r) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg x) k → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec98142_758_1_261 P r) y l → @LT.lt.{0} Real Real.instLT x y → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec98142_758_1_261 P r) (Nat.add k l) Bool.true :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (r : OAI.NumberTheory.ABC.Decoder.Root (OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters.s P)) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.ofLT (ec98142_758_1_261 P r)

theorem ec98142_758_1_272 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (r : OAI.NumberTheory.ABC.Decoder.Root (OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters.s P)) (x y : Real) (k l : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec98142_758_1_261 P r) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg x) k → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec98142_758_1_261 P r) y l → @Eq.{1} Real y x → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec98142_758_1_261 P r) (Nat.add k l) Bool.false :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (r : OAI.NumberTheory.ABC.Decoder.Root (OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters.s P)) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.ofEqRev (ec98142_758_1_261 P r)

theorem ec98142_758_1_273 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (r : OAI.NumberTheory.ABC.Decoder.Root (OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters.s P)) (x : Real) (k n : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec98142_758_1_261 P r) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg x) k → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec98142_758_1_261 P r) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale n x)) (Nat.mul n k) :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (r : OAI.NumberTheory.ABC.Decoder.Root (OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters.s P)) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.scaleM (ec98142_758_1_261 P r)

theorem ec98142_758_1_274 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (r : OAI.NumberTheory.ABC.Decoder.Root (OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters.s P)) (k : Nat) (s : Bool) (n : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec98142_758_1_261 P r) k s → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec98142_758_1_261 P r) (Nat.mul (Nat.succ n) k) s :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (r : OAI.NumberTheory.ABC.Decoder.Root (OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters.s P)) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.mul (ec98142_758_1_261 P r)

theorem ec98142_758_1_275 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (r : OAI.NumberTheory.ABC.Decoder.Root (OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters.s P)), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 2040296469844) ec98142_758_1_93 (ec98142_758_1_259 P r) ec98142_758_1_92 (ec98142_758_1_258 P r) :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (r : OAI.NumberTheory.ABC.Decoder.Root (OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters.s P)) ↦ ec98142_758_1_264 P r ec98142_758_1_92 (ec98142_758_1_36 P) (ec98142_758_1_258 P r) (ec98142_758_1_262 P r)

theorem ec98142_758_1_276 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (r : OAI.NumberTheory.ABC.Decoder.Root (OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters.s P)), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 2040296469844) ec98142_758_1_93 (ec98142_758_1_259 P r)) (ec98142_758_1_36 P) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.pos ec98142_758_1_93 ec98142_758_1_92) :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (r : OAI.NumberTheory.ABC.Decoder.Root (OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters.s P)) ↦ ec98142_758_1_263 P r ec98142_758_1_92 (ec98142_758_1_36 P) (ec98142_758_1_258 P r) (ec98142_758_1_262 P r)

theorem ec98142_758_1_277 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (r : OAI.NumberTheory.ABC.Decoder.Root (OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters.s P)), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 2040296469844) ec98142_758_1_93 (ec98142_758_1_259 P r) ec98142_758_1_88 (ec98142_758_1_257 P r) :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (r : OAI.NumberTheory.ABC.Decoder.Root (OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters.s P)) ↦ ec98142_758_1_264 P r ec98142_758_1_88 ec98142_758_1_68 (ec98142_758_1_257 P r) (ec98142_758_1_275 P r)

theorem ec98142_758_1_278 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (r : OAI.NumberTheory.ABC.Decoder.Root (OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters.s P)), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 2040296469844) ec98142_758_1_93 (ec98142_758_1_259 P r) ec98142_758_1_87 (ec98142_758_1_256 P r) :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (r : OAI.NumberTheory.ABC.Decoder.Root (OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters.s P)) ↦ ec98142_758_1_264 P r ec98142_758_1_87 (ec98142_758_1_75 P) (ec98142_758_1_256 P r) (ec98142_758_1_277 P r)

theorem ec98142_758_1_279 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (r : OAI.NumberTheory.ABC.Decoder.Root (OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters.s P)), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 2040296469844) ec98142_758_1_93 (ec98142_758_1_259 P r) ec98142_758_1_83 (ec98142_758_1_255 P r) :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (r : OAI.NumberTheory.ABC.Decoder.Root (OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters.s P)) ↦ ec98142_758_1_264 P r ec98142_758_1_83 (ec98142_758_1_81 P) (ec98142_758_1_255 P r) (ec98142_758_1_278 P r)

theorem ec98142_758_1_280 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (r : OAI.NumberTheory.ABC.Decoder.Root (OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters.s P)), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 2040296469844) ec98142_758_1_93 (ec98142_758_1_259 P r) ec98142_758_1_80 (ec98142_758_1_254 P r) :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (r : OAI.NumberTheory.ABC.Decoder.Root (OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters.s P)) ↦ ec98142_758_1_264 P r ec98142_758_1_80 (ec98142_758_1_74 P) (ec98142_758_1_254 P r) (ec98142_758_1_279 P r)

theorem ec98142_758_1_281 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (r : OAI.NumberTheory.ABC.Decoder.Root (OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters.s P)), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 2040296469844) ec98142_758_1_93 (ec98142_758_1_259 P r) ec98142_758_1_73 (ec98142_758_1_253 P r) :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (r : OAI.NumberTheory.ABC.Decoder.Root (OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters.s P)) ↦ ec98142_758_1_264 P r ec98142_758_1_73 (ec98142_758_1_95 P) (ec98142_758_1_253 P r) (ec98142_758_1_280 P r)

theorem ec98142_758_1_282 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (r : OAI.NumberTheory.ABC.Decoder.Root (OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters.s P)), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 2040296469844) ec98142_758_1_93 (ec98142_758_1_259 P r) ec98142_758_1_72 (ec98142_758_1_248 P r) :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (r : OAI.NumberTheory.ABC.Decoder.Root (OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters.s P)) ↦ ec98142_758_1_264 P r ec98142_758_1_72 (ec98142_758_1_240 P r) (ec98142_758_1_248 P r) (ec98142_758_1_281 P r)

theorem ec98142_758_1_283 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (r : OAI.NumberTheory.ABC.Decoder.Root (OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters.s P)), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 2040296469844) ec98142_758_1_93 (ec98142_758_1_259 P r) ec98142_758_1_69 (ec98142_758_1_224 P) :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (r : OAI.NumberTheory.ABC.Decoder.Root (OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters.s P)) ↦ ec98142_758_1_264 P r ec98142_758_1_69 (ec98142_758_1_245 P r) (ec98142_758_1_224 P) (ec98142_758_1_282 P r)

theorem ec98142_758_1_284 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (r : OAI.NumberTheory.ABC.Decoder.Root (OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters.s P)), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 2040296469844) ec98142_758_1_93 (ec98142_758_1_259 P r) ec98142_758_1_65 (ec98142_758_1_222 P) :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (r : OAI.NumberTheory.ABC.Decoder.Root (OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters.s P)) ↦ ec98142_758_1_264 P r ec98142_758_1_65 (ec98142_758_1_20 P) (ec98142_758_1_222 P) (ec98142_758_1_283 P r)

theorem ec98142_758_1_285 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (r : OAI.NumberTheory.ABC.Decoder.Root (OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters.s P)), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 2040296469844) ec98142_758_1_93 (ec98142_758_1_259 P r) ec98142_758_1_64 (ec98142_758_1_218 P) :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (r : OAI.NumberTheory.ABC.Decoder.Root (OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters.s P)) ↦ ec98142_758_1_264 P r ec98142_758_1_64 (ec98142_758_1_82 P) (ec98142_758_1_218 P) (ec98142_758_1_284 P r)

theorem ec98142_758_1_286 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (r : OAI.NumberTheory.ABC.Decoder.Root (OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters.s P)), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 2040296469844) ec98142_758_1_93 (ec98142_758_1_259 P r) ec98142_758_1_57 (ec98142_758_1_210 P) :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (r : OAI.NumberTheory.ABC.Decoder.Root (OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters.s P)) ↦ ec98142_758_1_264 P r ec98142_758_1_57 (ec98142_758_1_94 P) (ec98142_758_1_210 P) (ec98142_758_1_285 P r)

theorem ec98142_758_1_287 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (r : OAI.NumberTheory.ABC.Decoder.Root (OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters.s P)), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 2040296469844) ec98142_758_1_93 (ec98142_758_1_259 P r) ec98142_758_1_51 (ec98142_758_1_206 P) :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (r : OAI.NumberTheory.ABC.Decoder.Root (OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters.s P)) ↦ ec98142_758_1_264 P r ec98142_758_1_51 (ec98142_758_1_25 P) (ec98142_758_1_206 P) (ec98142_758_1_286 P r)

theorem ec98142_758_1_288 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (r : OAI.NumberTheory.ABC.Decoder.Root (OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters.s P)), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 2040296469844) ec98142_758_1_93 (ec98142_758_1_259 P r) ec98142_758_1_48 (ec98142_758_1_190 P) :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (r : OAI.NumberTheory.ABC.Decoder.Root (OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters.s P)) ↦ ec98142_758_1_264 P r ec98142_758_1_48 (ec98142_758_1_62 P) (ec98142_758_1_190 P) (ec98142_758_1_287 P r)

theorem ec98142_758_1_289 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (r : OAI.NumberTheory.ABC.Decoder.Root (OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters.s P)), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 2040296469844) ec98142_758_1_93 (ec98142_758_1_259 P r) ec98142_758_1_47 (ec98142_758_1_174 P) :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (r : OAI.NumberTheory.ABC.Decoder.Root (OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters.s P)) ↦ ec98142_758_1_264 P r ec98142_758_1_47 ec98142_758_1_18 (ec98142_758_1_174 P) (ec98142_758_1_288 P r)

theorem ec98142_758_1_290 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (r : OAI.NumberTheory.ABC.Decoder.Root (OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters.s P)), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 2040296469844) ec98142_758_1_93 (ec98142_758_1_259 P r) ec98142_758_1_46 (ec98142_758_1_166 P) :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (r : OAI.NumberTheory.ABC.Decoder.Root (OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters.s P)) ↦ ec98142_758_1_264 P r ec98142_758_1_46 ec98142_758_1_14 (ec98142_758_1_166 P) (ec98142_758_1_289 P r)

theorem ec98142_758_1_291 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (r : OAI.NumberTheory.ABC.Decoder.Root (OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters.s P)), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 2040296469844) ec98142_758_1_93 (ec98142_758_1_259 P r) ec98142_758_1_44 (ec98142_758_1_160 P) :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (r : OAI.NumberTheory.ABC.Decoder.Root (OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters.s P)) ↦ ec98142_758_1_264 P r ec98142_758_1_44 (OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters.X P) (ec98142_758_1_160 P) (ec98142_758_1_290 P r)

theorem ec98142_758_1_292 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (r : OAI.NumberTheory.ABC.Decoder.Root (OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters.s P)), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 2040296469844) ec98142_758_1_93 (ec98142_758_1_259 P r)) (OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters.X P) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.pos ec98142_758_1_93 ec98142_758_1_44) :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (r : OAI.NumberTheory.ABC.Decoder.Root (OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters.s P)) ↦ ec98142_758_1_263 P r ec98142_758_1_44 (OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters.X P) (ec98142_758_1_160 P) (ec98142_758_1_290 P r)

theorem ec98142_758_1_293 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (r : OAI.NumberTheory.ABC.Decoder.Root (OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters.s P)), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 2040296469844) ec98142_758_1_93 (ec98142_758_1_259 P r) ec98142_758_1_41 (ec98142_758_1_149 P) :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (r : OAI.NumberTheory.ABC.Decoder.Root (OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters.s P)) ↦ ec98142_758_1_264 P r ec98142_758_1_41 ec98142_758_1_19 (ec98142_758_1_149 P) (ec98142_758_1_291 P r)

theorem ec98142_758_1_294 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (r : OAI.NumberTheory.ABC.Decoder.Root (OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters.s P)), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 2040296469844) ec98142_758_1_93 (ec98142_758_1_259 P r) ec98142_758_1_33 ec98142_758_1_109 :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (r : OAI.NumberTheory.ABC.Decoder.Root (OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters.s P)) ↦ ec98142_758_1_264 P r ec98142_758_1_33 (ec98142_758_1_53 P) ec98142_758_1_109 (ec98142_758_1_293 P r)

theorem ec98142_758_1_295 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (r : OAI.NumberTheory.ABC.Decoder.Root (OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters.s P)), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 2040296469844) ec98142_758_1_93 (ec98142_758_1_259 P r) ec98142_758_1_26 ec98142_758_1_86 :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (r : OAI.NumberTheory.ABC.Decoder.Root (OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters.s P)) ↦ ec98142_758_1_264 P r ec98142_758_1_26 ec98142_758_1_17 ec98142_758_1_86 (ec98142_758_1_294 P r)

theorem ec98142_758_1_296 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (r : OAI.NumberTheory.ABC.Decoder.Root (OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters.s P)), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 2040296469844) ec98142_758_1_93 (ec98142_758_1_259 P r)) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg ec98142_758_1_56) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.neg ec98142_758_1_93 ec98142_758_1_5) :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (r : OAI.NumberTheory.ABC.Decoder.Root (OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters.s P)) ↦ ec98142_758_1_260 P r ec98142_758_1_5 ec98142_758_1_56 ec98142_758_1_43 (ec98142_758_1_295 P r)

theorem ec98142_758_1_297 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (r : OAI.NumberTheory.ABC.Decoder.Root (OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters.s P)), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 2040296469844) ec98142_758_1_93 (ec98142_758_1_259 P r) ec98142_758_1_5 ec98142_758_1_43 :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (r : OAI.NumberTheory.ABC.Decoder.Root (OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters.s P)) ↦ ec98142_758_1_264 P r ec98142_758_1_5 ec98142_758_1_56 ec98142_758_1_43 (ec98142_758_1_295 P r)

theorem ec98142_758_1_298 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (r : OAI.NumberTheory.ABC.Decoder.Root (OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters.s P)), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 2040296469844) ec98142_758_1_93 (ec98142_758_1_259 P r)) ec98142_758_1_28 (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.pos ec98142_758_1_93 (nat_lit 1)) :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (r : OAI.NumberTheory.ABC.Decoder.Root (OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters.s P)) ↦ ec98142_758_1_263 P r (nat_lit 1) ec98142_758_1_28 (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.nil (nat_lit 2040296469844)) (ec98142_758_1_297 P r)

theorem ec98142_758_1_302 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (r : OAI.NumberTheory.ABC.Decoder.Root (OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters.s P)), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 2040296469844) ec98142_758_1_93 (ec98142_758_1_259 P r) ec98142_758_1_88 (ec98142_758_1_257 P r) :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (r : OAI.NumberTheory.ABC.Decoder.Root (OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters.s P)) ↦ ec98142_758_1_277 P r

theorem ec98142_758_1_303 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (r : OAI.NumberTheory.ABC.Decoder.Root (OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters.s P)), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 2040296469844) ec98142_758_1_93 (ec98142_758_1_259 P r) ec98142_758_1_73 (ec98142_758_1_253 P r) :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (r : OAI.NumberTheory.ABC.Decoder.Root (OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters.s P)) ↦ ec98142_758_1_281 P r

theorem ec98142_758_1_304 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (r : OAI.NumberTheory.ABC.Decoder.Root (OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters.s P)) (k : Nat) (s : Bool) (n : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec98142_758_1_261 P r) k s → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec98142_758_1_261 P r) (Nat.mul (Nat.succ n) k) s :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (r : OAI.NumberTheory.ABC.Decoder.Root (OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters.s P)) ↦ ec98142_758_1_274 P r

theorem ec98142_758_1_306 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (r : OAI.NumberTheory.ABC.Decoder.Root (OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters.s P)), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 2040296469844) ec98142_758_1_93 (ec98142_758_1_259 P r) ec98142_758_1_83 (ec98142_758_1_255 P r) :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (r : OAI.NumberTheory.ABC.Decoder.Root (OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters.s P)) ↦ ec98142_758_1_279 P r

theorem ec98142_758_1_307 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (r : OAI.NumberTheory.ABC.Decoder.Root (OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters.s P)) (x y : Real) (k l : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec98142_758_1_261 P r) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg x) k → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec98142_758_1_261 P r) y l → @Eq.{1} Real y x → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec98142_758_1_261 P r) (Nat.add k l) Bool.false :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (r : OAI.NumberTheory.ABC.Decoder.Root (OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters.s P)) ↦ ec98142_758_1_272 P r

theorem ec98142_758_1_308 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (r : OAI.NumberTheory.ABC.Decoder.Root (OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters.s P)) (x : Real) (k n : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec98142_758_1_261 P r) x k → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec98142_758_1_261 P r) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale n x) (Nat.mul n k) :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (r : OAI.NumberTheory.ABC.Decoder.Root (OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters.s P)) ↦ ec98142_758_1_266 P r

theorem ec98142_758_1_309 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (r : OAI.NumberTheory.ABC.Decoder.Root (OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters.s P)) (d : Nat) (x : Real) (t : OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 2040296469844) d), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 2040296469844) ec98142_758_1_93 (ec98142_758_1_259 P r) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 2040296469844) d) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 2040296469844) d x t) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 2040296469844) ec98142_758_1_93 (ec98142_758_1_259 P r)) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg x) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.neg ec98142_758_1_93 d) :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (r : OAI.NumberTheory.ABC.Decoder.Root (OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters.s P)) ↦ ec98142_758_1_260 P r

theorem ec98142_758_1_310 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (r : OAI.NumberTheory.ABC.Decoder.Root (OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters.s P)) (x y : Real) (k l : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec98142_758_1_261 P r) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg x) k → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec98142_758_1_261 P r) y l → @LT.lt.{0} Real Real.instLT x y → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec98142_758_1_261 P r) (Nat.add k l) Bool.true :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (r : OAI.NumberTheory.ABC.Decoder.Root (OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters.s P)) ↦ ec98142_758_1_271 P r

theorem ec98142_758_1_311 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (r : OAI.NumberTheory.ABC.Decoder.Root (OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters.s P)) (x : Real) (k n : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec98142_758_1_261 P r) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg x) k → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec98142_758_1_261 P r) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale n x)) (Nat.mul n k) :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (r : OAI.NumberTheory.ABC.Decoder.Root (OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters.s P)) ↦ ec98142_758_1_273 P r

theorem ec98142_758_1_312 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (r : OAI.NumberTheory.ABC.Decoder.Root (OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters.s P)), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 2040296469844) ec98142_758_1_93 (ec98142_758_1_259 P r) ec98142_758_1_57 (ec98142_758_1_210 P) :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (r : OAI.NumberTheory.ABC.Decoder.Root (OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters.s P)) ↦ ec98142_758_1_286 P r

theorem ec98142_758_1_313 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (r : OAI.NumberTheory.ABC.Decoder.Root (OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters.s P)), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 2040296469844) ec98142_758_1_93 (ec98142_758_1_259 P r)) ec98142_758_1_28 (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.pos ec98142_758_1_93 (nat_lit 1)) :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (r : OAI.NumberTheory.ABC.Decoder.Root (OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters.s P)) ↦ ec98142_758_1_298 P r

theorem ec98142_758_1_315 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (r : OAI.NumberTheory.ABC.Decoder.Root (OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters.s P)) (x y : Real) (k l : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec98142_758_1_261 P r) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg x) k → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec98142_758_1_261 P r) y l → @Eq.{1} Real x y → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec98142_758_1_261 P r) (Nat.add k l) Bool.false :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (r : OAI.NumberTheory.ABC.Decoder.Root (OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters.s P)) ↦ ec98142_758_1_269 P r

theorem ec98142_758_1_316 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (r : OAI.NumberTheory.ABC.Decoder.Root (OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters.s P)), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 2040296469844) ec98142_758_1_93 (ec98142_758_1_259 P r) ec98142_758_1_65 (ec98142_758_1_222 P) :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (r : OAI.NumberTheory.ABC.Decoder.Root (OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters.s P)) ↦ ec98142_758_1_284 P r

theorem ec98142_758_1_317 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (r : OAI.NumberTheory.ABC.Decoder.Root (OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters.s P)), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 2040296469844) ec98142_758_1_93 (ec98142_758_1_259 P r) ec98142_758_1_41 (ec98142_758_1_149 P) :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (r : OAI.NumberTheory.ABC.Decoder.Root (OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters.s P)) ↦ ec98142_758_1_293 P r

theorem ec98142_758_1_318 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (r : OAI.NumberTheory.ABC.Decoder.Root (OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters.s P)), And (@LE.le.{0} Real Real.instLE (ec98142_758_1_238 P r) (@OfNat.ofNat.{0} Real (nat_lit 0) (@Zero.toOfNat0.{0} Real Real.instZero)) → @LE.le.{0} Real Real.instLE (@OfNat.ofNat.{0} Real (nat_lit 0) (@Zero.toOfNat0.{0} Real Real.instZero)) (ec98142_758_1_89 P) → @LE.le.{0} Real Real.instLE (@HMul.hMul.{0, 0, 0} Real Real Real (@instHMul.{0} Real Real.instMul) (ec98142_758_1_238 P r) (ec98142_758_1_89 P)) (@OfNat.ofNat.{0} Real (nat_lit 0) (@Zero.toOfNat0.{0} Real Real.instZero))) (And (@LE.le.{0} Real Real.instLE (ec98142_758_1_238 P r) (@OfNat.ofNat.{0} Real (nat_lit 0) (@Zero.toOfNat0.{0} Real Real.instZero)) → @LE.le.{0} Real Real.instLE (ec98142_758_1_89 P) (@OfNat.ofNat.{0} Real (nat_lit 0) (@Zero.toOfNat0.{0} Real Real.instZero)) → @LE.le.{0} Real Real.instLE (@OfNat.ofNat.{0} Real (nat_lit 0) (@Zero.toOfNat0.{0} Real Real.instZero)) (@HMul.hMul.{0, 0, 0} Real Real Real (@instHMul.{0} Real Real.instMul) (ec98142_758_1_238 P r) (ec98142_758_1_89 P))) (And (@LE.le.{0} Real Real.instLE (@OfNat.ofNat.{0} Real (nat_lit 0) (@Zero.toOfNat0.{0} Real Real.instZero)) (ec98142_758_1_238 P r) → @LE.le.{0} Real Real.instLE (ec98142_758_1_238 P r) (@OfNat.ofNat.{0} Real (nat_lit 0) (@Zero.toOfNat0.{0} Real Real.instZero)) → @Eq.{1} Real (@HMul.hMul.{0, 0, 0} Real Real Real (@instHMul.{0} Real Real.instMul) (ec98142_758_1_238 P r) (ec98142_758_1_89 P)) (@OfNat.ofNat.{0} Real (nat_lit 0) (@Zero.toOfNat0.{0} Real Real.instZero))) (And (@LE.le.{0} Real Real.instLE (@OfNat.ofNat.{0} Real (nat_lit 0) (@Zero.toOfNat0.{0} Real Real.instZero)) (ec98142_758_1_89 P) → @LE.le.{0} Real Real.instLE (ec98142_758_1_89 P) (@OfNat.ofNat.{0} Real (nat_lit 0) (@Zero.toOfNat0.{0} Real Real.instZero)) → @Eq.{1} Real (@HMul.hMul.{0, 0, 0} Real Real Real (@instHMul.{0} Real Real.instMul) (ec98142_758_1_238 P r) (ec98142_758_1_89 P)) (@OfNat.ofNat.{0} Real (nat_lit 0) (@Zero.toOfNat0.{0} Real Real.instZero))) (And (@LT.lt.{0} Real Real.instLT (@OfNat.ofNat.{0} Real (nat_lit 0) (@Zero.toOfNat0.{0} Real Real.instZero)) (@HMul.hMul.{0, 0, 0} Real Real Real (@instHMul.{0} Real Real.instMul) (ec98142_758_1_238 P r) (ec98142_758_1_89 P)) → @Eq.{1} Real (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.false (@HMul.hMul.{0, 0, 0} Real Real Real (@instHMul.{0} Real Real.instMul) (ec98142_758_1_238 P r) (ec98142_758_1_89 P))) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.add (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.false (ec98142_758_1_238 P r)) (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.false (ec98142_758_1_89 P)))) (@LT.lt.{0} Real Real.instLT (@HMul.hMul.{0, 0, 0} Real Real Real (@instHMul.{0} Real Real.instMul) (ec98142_758_1_238 P r) (ec98142_758_1_89 P)) (@OfNat.ofNat.{0} Real (nat_lit 0) (@Zero.toOfNat0.{0} Real Real.instZero)) → @Eq.{1} Real (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.false (@HMul.hMul.{0, 0, 0} Real Real Real (@instHMul.{0} Real Real.instMul) (ec98142_758_1_238 P r) (ec98142_758_1_89 P))) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.add (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.false (ec98142_758_1_238 P r)) (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.false (ec98142_758_1_89 P)))))))) :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (r : OAI.NumberTheory.ABC.Decoder.Root (OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters.s P)) ↦ ec98142_758_1_246 P r

theorem ec98142_758_1_319 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (r : OAI.NumberTheory.ABC.Decoder.Root (OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters.s P)), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 2040296469844) ec98142_758_1_93 (ec98142_758_1_259 P r) ec98142_758_1_72 (ec98142_758_1_248 P r) :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (r : OAI.NumberTheory.ABC.Decoder.Root (OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters.s P)) ↦ ec98142_758_1_282 P r

theorem ec98142_758_1_320 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (r : OAI.NumberTheory.ABC.Decoder.Root (OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters.s P)), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 2040296469844) ec98142_758_1_93 (ec98142_758_1_259 P r) ec98142_758_1_51 (ec98142_758_1_206 P) :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (r : OAI.NumberTheory.ABC.Decoder.Root (OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters.s P)) ↦ ec98142_758_1_287 P r

theorem ec98142_758_1_321 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (r : OAI.NumberTheory.ABC.Decoder.Root (OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters.s P)), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 2040296469844) ec98142_758_1_93 (ec98142_758_1_259 P r)) (OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters.X P) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.pos ec98142_758_1_93 ec98142_758_1_44) :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (r : OAI.NumberTheory.ABC.Decoder.Root (OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters.s P)) ↦ ec98142_758_1_292 P r

theorem ec98142_758_1_322 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (r : OAI.NumberTheory.ABC.Decoder.Root (OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters.s P)) (x y : Real) (k l : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec98142_758_1_261 P r) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg x) k → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec98142_758_1_261 P r) y l → @LE.le.{0} Real Real.instLE x y → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec98142_758_1_261 P r) (Nat.add k l) Bool.false :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (r : OAI.NumberTheory.ABC.Decoder.Root (OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters.s P)) ↦ ec98142_758_1_268 P r

theorem ec98142_758_1_323 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (r : OAI.NumberTheory.ABC.Decoder.Root (OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters.s P)), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 2040296469844) ec98142_758_1_93 (ec98142_758_1_259 P r) ec98142_758_1_69 (ec98142_758_1_224 P) :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (r : OAI.NumberTheory.ABC.Decoder.Root (OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters.s P)) ↦ ec98142_758_1_283 P r

theorem ec98142_758_1_326 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (r : OAI.NumberTheory.ABC.Decoder.Root (OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters.s P)) (k l : Nat) (s t : Bool), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec98142_758_1_261 P r) k s → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec98142_758_1_261 P r) l t → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec98142_758_1_261 P r) (Nat.add k l) (Bool.or s t) :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (r : OAI.NumberTheory.ABC.Decoder.Root (OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters.s P)) ↦ ec98142_758_1_267 P r

theorem ec98142_758_1_328 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (r : OAI.NumberTheory.ABC.Decoder.Root (OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters.s P)) (x y : Real) (k l : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec98142_758_1_261 P r) x k → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec98142_758_1_261 P r) y l → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec98142_758_1_261 P r) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.add x y) (Nat.add k l) :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (r : OAI.NumberTheory.ABC.Decoder.Root (OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters.s P)) ↦ ec98142_758_1_270 P r

theorem ec98142_758_1_329 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (r : OAI.NumberTheory.ABC.Decoder.Root (OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters.s P)), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 2040296469844) ec98142_758_1_93 (ec98142_758_1_259 P r) ec98142_758_1_87 (ec98142_758_1_256 P r) :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (r : OAI.NumberTheory.ABC.Decoder.Root (OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters.s P)) ↦ ec98142_758_1_278 P r

theorem ec98142_758_1_333 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (r : OAI.NumberTheory.ABC.Decoder.Root (OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters.s P)), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 2040296469844) ec98142_758_1_93 (ec98142_758_1_259 P r) ec98142_758_1_64 (ec98142_758_1_218 P) :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (r : OAI.NumberTheory.ABC.Decoder.Root (OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters.s P)) ↦ ec98142_758_1_285 P r

theorem ec98142_758_1_334 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (r : OAI.NumberTheory.ABC.Decoder.Root (OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters.s P)) (d : Nat) (x : Real) (t : OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 2040296469844) d), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 2040296469844) ec98142_758_1_93 (ec98142_758_1_259 P r) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 2040296469844) d) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 2040296469844) d x t) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 2040296469844) ec98142_758_1_93 (ec98142_758_1_259 P r)) x (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.pos ec98142_758_1_93 d) :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (r : OAI.NumberTheory.ABC.Decoder.Root (OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters.s P)) ↦ ec98142_758_1_263 P r

theorem ec98142_758_1_335 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (r : OAI.NumberTheory.ABC.Decoder.Root (OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters.s P)), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 2040296469844) ec98142_758_1_93 (ec98142_758_1_259 P r) ec98142_758_1_80 (ec98142_758_1_254 P r) :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (r : OAI.NumberTheory.ABC.Decoder.Root (OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters.s P)) ↦ ec98142_758_1_280 P r

theorem ec98142_758_1_337 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (r : OAI.NumberTheory.ABC.Decoder.Root (OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters.s P)), Not (@LE.le.{0} Real Real.instLE (ec98142_758_1_242 P r) (ec98142_758_1_90 P)) → @LT.lt.{0} Real Real.instLT (ec98142_758_1_90 P) (ec98142_758_1_332 P r) :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (r : OAI.NumberTheory.ABC.Decoder.Root (OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters.s P)) (h : Not (@LE.le.{0} Real Real.instLE (ec98142_758_1_242 P r) (ec98142_758_1_90 P))) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Asym.realNLe (ec98142_758_1_332 P r) (ec98142_758_1_90 P) h

theorem ec98142_758_1_338 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (r : OAI.NumberTheory.ABC.Decoder.Root (OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters.s P)), Not (@LE.le.{0} Real Real.instLE (ec98142_758_1_242 P r) (ec98142_758_1_90 P)) → @LT.lt.{0} Real Real.instLT OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.zero (ec98142_758_1_332 P r) :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (r : OAI.NumberTheory.ABC.Decoder.Root (OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters.s P)) (h : Not (@LE.le.{0} Real Real.instLE (ec98142_758_1_242 P r) (ec98142_758_1_90 P))) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.chainWS OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.zero (ec98142_758_1_90 P) (ec98142_758_1_332 P r) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.weaken OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.zero (ec98142_758_1_90 P) (ec98142_758_1_178 P)) (ec98142_758_1_337 P r h)

end OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport
end
end

section
-- module Solutions.OAIQ844VE.EffectiveVojta_Obstruction_Padding
attribute [-instance] _root_.AlgebraicGeometry.AffineSpace.instSmoothOverSchemeInferInstanceOverClass_solutions _root_.AlgebraicGeometry.IsSchemeTheoreticallyDominant.instToImage_solutions _root_.AlgebraicGeometry.Scheme.IdealSheafData.instIsIntegralSubschemeVanishingIdealClosureCarrierCarrierCommRingCatSingletonSet_solutions _root_.AlgebraicGeometry.Scheme.IdealSheafData.instIsReducedSubschemeVanishingIdeal_solutions _root_.AlgebraicGeometry.flat_fromSpecStalk _root_.DualNumber.localRing _root_.OAI.NumberTheory.Transcendence.Deep.instPreservesLimitsOfShapeArrowLeftFunc_solutions _root_.OAI.NumberTheory.Transcendence.Deep.instPreservesLimitsOfShapeArrowRightFunc_solutions _root_.OAI.NumberTheory.Transcendence.GA.Piece.instMulDeg0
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

open ABC.Effective.Fold (Tiny reduceHom reduce reduceHom_reduce)
open OAI.NumberTheory.ABC.Transport OAI.NumberTheory.ABC.Decoder

variable {P : ProbeParameters} {C : Setup P} {L : ℝ}

theorem ec69537_1574_1_79 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters), And (@LT.lt.{0} Real Real.instLT (@OfNat.ofNat.{0} Real (nat_lit 0) (@Zero.toOfNat0.{0} Real Real.instZero)) (Real.exp (ec69537_1574_1_78 P))) (@Eq.{1} Real (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.false (Real.exp (ec69537_1574_1_78 P))) (ec69537_1574_1_78 P)) :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Rules.exp_false (ec69537_1574_1_78 P)

theorem ec69537_1574_1_88 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters), And (@LT.lt.{0} Real Real.instLT (@OfNat.ofNat.{0} Real (nat_lit 0) (@Zero.toOfNat0.{0} Real Real.instZero)) (ec69537_1574_1_80 P) → @LT.lt.{0} Real Real.instLT (@OfNat.ofNat.{0} Real (nat_lit 0) (@Zero.toOfNat0.{0} Real Real.instZero)) (OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters.H P) → @LT.lt.{0} Real Real.instLT (@OfNat.ofNat.{0} Real (nat_lit 0) (@Zero.toOfNat0.{0} Real Real.instZero)) (@HMul.hMul.{0, 0, 0} Real Real Real (@instHMul.{0} Real Real.instMul) (ec69537_1574_1_80 P) (OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters.H P))) (And (@LT.lt.{0} Real Real.instLT (@OfNat.ofNat.{0} Real (nat_lit 0) (@Zero.toOfNat0.{0} Real Real.instZero)) (ec69537_1574_1_80 P) → @LT.lt.{0} Real Real.instLT (OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters.H P) (@OfNat.ofNat.{0} Real (nat_lit 0) (@Zero.toOfNat0.{0} Real Real.instZero)) → @LT.lt.{0} Real Real.instLT (@HMul.hMul.{0, 0, 0} Real Real Real (@instHMul.{0} Real Real.instMul) (ec69537_1574_1_80 P) (OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters.H P)) (@OfNat.ofNat.{0} Real (nat_lit 0) (@Zero.toOfNat0.{0} Real Real.instZero))) (And (@LT.lt.{0} Real Real.instLT (ec69537_1574_1_80 P) (@OfNat.ofNat.{0} Real (nat_lit 0) (@Zero.toOfNat0.{0} Real Real.instZero)) → @LT.lt.{0} Real Real.instLT (@OfNat.ofNat.{0} Real (nat_lit 0) (@Zero.toOfNat0.{0} Real Real.instZero)) (OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters.H P) → @LT.lt.{0} Real Real.instLT (@HMul.hMul.{0, 0, 0} Real Real Real (@instHMul.{0} Real Real.instMul) (ec69537_1574_1_80 P) (OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters.H P)) (@OfNat.ofNat.{0} Real (nat_lit 0) (@Zero.toOfNat0.{0} Real Real.instZero))) (And (@LT.lt.{0} Real Real.instLT (ec69537_1574_1_80 P) (@OfNat.ofNat.{0} Real (nat_lit 0) (@Zero.toOfNat0.{0} Real Real.instZero)) → @LT.lt.{0} Real Real.instLT (OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters.H P) (@OfNat.ofNat.{0} Real (nat_lit 0) (@Zero.toOfNat0.{0} Real Real.instZero)) → @LT.lt.{0} Real Real.instLT (@OfNat.ofNat.{0} Real (nat_lit 0) (@Zero.toOfNat0.{0} Real Real.instZero)) (@HMul.hMul.{0, 0, 0} Real Real Real (@instHMul.{0} Real Real.instMul) (ec69537_1574_1_80 P) (OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters.H P))) (And (@LE.le.{0} Real Real.instLE (@OfNat.ofNat.{0} Real (nat_lit 0) (@Zero.toOfNat0.{0} Real Real.instZero)) (ec69537_1574_1_80 P) → @LE.le.{0} Real Real.instLE (@OfNat.ofNat.{0} Real (nat_lit 0) (@Zero.toOfNat0.{0} Real Real.instZero)) (OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters.H P) → @LE.le.{0} Real Real.instLE (@OfNat.ofNat.{0} Real (nat_lit 0) (@Zero.toOfNat0.{0} Real Real.instZero)) (@HMul.hMul.{0, 0, 0} Real Real Real (@instHMul.{0} Real Real.instMul) (ec69537_1574_1_80 P) (OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters.H P))) (And (@LE.le.{0} Real Real.instLE (@OfNat.ofNat.{0} Real (nat_lit 0) (@Zero.toOfNat0.{0} Real Real.instZero)) (ec69537_1574_1_80 P) → @LE.le.{0} Real Real.instLE (OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters.H P) (@OfNat.ofNat.{0} Real (nat_lit 0) (@Zero.toOfNat0.{0} Real Real.instZero)) → @LE.le.{0} Real Real.instLE (@HMul.hMul.{0, 0, 0} Real Real Real (@instHMul.{0} Real Real.instMul) (ec69537_1574_1_80 P) (OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters.H P)) (@OfNat.ofNat.{0} Real (nat_lit 0) (@Zero.toOfNat0.{0} Real Real.instZero))) (And (@LE.le.{0} Real Real.instLE (ec69537_1574_1_80 P) (@OfNat.ofNat.{0} Real (nat_lit 0) (@Zero.toOfNat0.{0} Real Real.instZero)) → @LE.le.{0} Real Real.instLE (@OfNat.ofNat.{0} Real (nat_lit 0) (@Zero.toOfNat0.{0} Real Real.instZero)) (OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters.H P) → @LE.le.{0} Real Real.instLE (@HMul.hMul.{0, 0, 0} Real Real Real (@instHMul.{0} Real Real.instMul) (ec69537_1574_1_80 P) (OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters.H P)) (@OfNat.ofNat.{0} Real (nat_lit 0) (@Zero.toOfNat0.{0} Real Real.instZero))) (And (@LE.le.{0} Real Real.instLE (ec69537_1574_1_80 P) (@OfNat.ofNat.{0} Real (nat_lit 0) (@Zero.toOfNat0.{0} Real Real.instZero)) → @LE.le.{0} Real Real.instLE (OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters.H P) (@OfNat.ofNat.{0} Real (nat_lit 0) (@Zero.toOfNat0.{0} Real Real.instZero)) → @LE.le.{0} Real Real.instLE (@OfNat.ofNat.{0} Real (nat_lit 0) (@Zero.toOfNat0.{0} Real Real.instZero)) (@HMul.hMul.{0, 0, 0} Real Real Real (@instHMul.{0} Real Real.instMul) (ec69537_1574_1_80 P) (OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters.H P))) (And (@LE.le.{0} Real Real.instLE (@OfNat.ofNat.{0} Real (nat_lit 0) (@Zero.toOfNat0.{0} Real Real.instZero)) (ec69537_1574_1_80 P) → @LE.le.{0} Real Real.instLE (ec69537_1574_1_80 P) (@OfNat.ofNat.{0} Real (nat_lit 0) (@Zero.toOfNat0.{0} Real Real.instZero)) → @Eq.{1} Real (@HMul.hMul.{0, 0, 0} Real Real Real (@instHMul.{0} Real Real.instMul) (ec69537_1574_1_80 P) (OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters.H P)) (@OfNat.ofNat.{0} Real (nat_lit 0) (@Zero.toOfNat0.{0} Real Real.instZero))) (And (@LE.le.{0} Real Real.instLE (@OfNat.ofNat.{0} Real (nat_lit 0) (@Zero.toOfNat0.{0} Real Real.instZero)) (OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters.H P) → @LE.le.{0} Real Real.instLE (OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters.H P) (@OfNat.ofNat.{0} Real (nat_lit 0) (@Zero.toOfNat0.{0} Real Real.instZero)) → @Eq.{1} Real (@HMul.hMul.{0, 0, 0} Real Real Real (@instHMul.{0} Real Real.instMul) (ec69537_1574_1_80 P) (OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters.H P)) (@OfNat.ofNat.{0} Real (nat_lit 0) (@Zero.toOfNat0.{0} Real Real.instZero))) (And (@LT.lt.{0} Real Real.instLT (@OfNat.ofNat.{0} Real (nat_lit 0) (@Zero.toOfNat0.{0} Real Real.instZero)) (@HMul.hMul.{0, 0, 0} Real Real Real (@instHMul.{0} Real Real.instMul) (ec69537_1574_1_80 P) (OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters.H P)) → @Eq.{1} Real (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.false (@HMul.hMul.{0, 0, 0} Real Real Real (@instHMul.{0} Real Real.instMul) (ec69537_1574_1_80 P) (OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters.H P))) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.add (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.false (ec69537_1574_1_80 P)) (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.false (OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters.H P)))) (@LT.lt.{0} Real Real.instLT (@HMul.hMul.{0, 0, 0} Real Real Real (@instHMul.{0} Real Real.instMul) (ec69537_1574_1_80 P) (OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters.H P)) (@OfNat.ofNat.{0} Real (nat_lit 0) (@Zero.toOfNat0.{0} Real Real.instZero)) → @Eq.{1} Real (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.false (@HMul.hMul.{0, 0, 0} Real Real Real (@instHMul.{0} Real Real.instMul) (ec69537_1574_1_80 P) (OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters.H P))) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.add (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.false (ec69537_1574_1_80 P)) (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.false (OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters.H P)))))))))))))) :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Rules.mul_rules Bool.false (ec69537_1574_1_80 P) (OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters.H P)

theorem ec69537_1574_1_228 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (x y : Real) (k l : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec69537_1574_1_224 P) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg x) k → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec69537_1574_1_224 P) y l → @Eq.{1} Real x y → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec69537_1574_1_224 P) (Nat.add k l) Bool.false :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.ofEq (ec69537_1574_1_224 P)

end OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport
end
end
end

section
-- module Solutions.OAIQ844VE.EffectiveVojta_Obstruction_PaddedPath
attribute [-instance] _root_.AlgebraicGeometry.AffineSpace.instSmoothOverSchemeInferInstanceOverClass_solutions _root_.AlgebraicGeometry.IsSchemeTheoreticallyDominant.instToImage_solutions _root_.AlgebraicGeometry.Scheme.IdealSheafData.instIsIntegralSubschemeVanishingIdealClosureCarrierCarrierCommRingCatSingletonSet_solutions _root_.AlgebraicGeometry.Scheme.IdealSheafData.instIsReducedSubschemeVanishingIdeal_solutions _root_.AlgebraicGeometry.flat_fromSpecStalk _root_.DualNumber.localRing _root_.OAI.NumberTheory.ABC.Scale.instNeZeroNatMstar _root_.OAI.NumberTheory.ABC.Scale.instNeZeroNatN _root_.OAI.NumberTheory.ABC.Scale.instNeZeroNatN_1 _root_.OAI.NumberTheory.Transcendence.Deep.instPreservesLimitsOfShapeArrowLeftFunc_solutions _root_.OAI.NumberTheory.Transcendence.Deep.instPreservesLimitsOfShapeArrowRightFunc_solutions _root_.OAI.NumberTheory.Transcendence.GA.Piece.instMulDeg0 _root_.OAI.NumberTheory.Transcendence.GA.Piece.instNatCastDeg0 _root_.OAI.NumberTheory.Transcendence.GA.Piece.instPowDeg0Nat _root_.OAI.NumberTheory.Transcendence.PrelogSh.instPowOverNat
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

open ABC.Effective.Fold (Tiny reduceHom_central)
open OAI.NumberTheory.ABC Decoder Transport Real

variable {P : ProbeParameters} {C : Setup P} {L : ℝ}
    (b : Pad C L)

attribute [local instance] s_ne_zero

variable (y : Label P → ℤ)

variable (hy : Admissible P y)
include hy

omit hy in
theorem ec27420_2864_1_2 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters), @LE.le.{0} Real Real.instLE (@Nat.cast.{0} Real Real.instNatCast (OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters.s P)) (OAI.NumberTheory.ABC.Scale.S (OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters.σ P)) :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) ↦ (OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.scale_bounds P).2.1

omit hy in
theorem ec27420_2864_1_9 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters), And (@LE.le.{0} Real Real.instLE (@HPow.hPow.{0, 0, 0} Real Nat Real (@instHPow.{0, 0} Real Nat (@NPow.toPow.{0} Real (@Monoid.toNPow.{0} Real Real.instMonoid))) (OAI.NumberTheory.ABC.Scale.S (OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters.σ P)) (@OfNat.ofNat.{0} Nat (nat_lit 300) (instOfNatNat (nat_lit 300)))) (OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters.X P)) (@LE.le.{0} Real Real.instLE (Real.exp (@HMul.hMul.{0, 0, 0} Real Real Real (@instHMul.{0} Real Real.instMul) (@OfNat.ofNat.{0} Real (nat_lit 10000) (@instOfNatAtLeastTwo.{0} Real (nat_lit 10000) Real.instNatCast (@Nat.instAtLeastTwoHAddOfNat (@OfNat.ofNat.{0} Nat (nat_lit 9999) (instOfNatNat (nat_lit 9999))) (@Nat.instNeZeroSucc (@OfNat.ofNat.{0} Nat (nat_lit 9998) (instOfNatNat (nat_lit 9998))))))) (OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters.X P))) (OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters.H P)) :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) ↦ (OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.scale_bounds P).2.2

omit hy in
theorem ec27420_2864_1_29 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters), @LE.le.{0} Real Real.instLE (@HPow.hPow.{0, 0, 0} Real Nat Real (@instHPow.{0, 0} Real Nat (@NPow.toPow.{0} Real (@Monoid.toNPow.{0} Real Real.instMonoid))) (OAI.NumberTheory.ABC.Scale.S (OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters.σ P)) (@OfNat.ofNat.{0} Nat (nat_lit 300) (instOfNatNat (nat_lit 300)))) (OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters.X P) :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) ↦ (ec27420_2864_1_9 P).1

omit hy in
theorem ec27420_2864_1_30 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters), @LE.le.{0} Real Real.instLE (Real.exp (@HMul.hMul.{0, 0, 0} Real Real Real (@instHMul.{0} Real Real.instMul) (@OfNat.ofNat.{0} Real (nat_lit 10000) (@instOfNatAtLeastTwo.{0} Real (nat_lit 10000) Real.instNatCast (@Nat.instAtLeastTwoHAddOfNat (@OfNat.ofNat.{0} Nat (nat_lit 9999) (instOfNatNat (nat_lit 9999))) (@Nat.instNeZeroSucc (@OfNat.ofNat.{0} Nat (nat_lit 9998) (instOfNatNat (nat_lit 9998))))))) (OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters.X P))) (OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters.H P) :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) ↦ (ec27420_2864_1_9 P).2

end OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport
end
end
end


