-- Prove2me | Definitions.hex_42.hex_0b.Def_OAIQ844VE573
-- name    : OAIQ844VE573
-- status  : Definition
-- author  : @dbenbenn
-- created : 2026-12-17T07:39:11.233828+00:00
-- url     : https://prove2.me/theorems/420b6577-92cc-5e64-9464-5a6cfed67157
-- title:
--   Definitions bundle OAIQ844VE573 of the split of OpenAI, Vojta's conjecture and strong Bombieri-Lang
-- statement:
--   A definitions bundle of the split of OpenAI's proof of `OAI.NumberTheory.EffectiveVojta.Solvers.solve_correct`, `OAI.NumberTheory.EffectiveVojta.Solvers.prescribed_correct` and `OAI.NumberTheory.EffectiveVojta.Solvers.coverage`, carved from OpenAI's openai/math development (OpenAI, *Vojta's conjecture and strong Bombieri-Lang*, OpenAI Math Release, December 11, 2026, result family 383, [github.com/openai/math](https://github.com/openai/math) at commit 0a7d702, Apache License 2.0) and ported to Lean 4.33.1 and Mathlib 0df444a. The declarations and their proofs are OpenAI's.
--
--   **Contents.** It holds 806 declarations of OpenAI's Lean: 439 definitions and 367 theorems. The definitions and types are `OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.Range.ec91734_3117_1_1001`, `OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.Range.ec91734_3117_1_1002`, `OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.Range.ec91734_3117_1_1004`, `OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.Range.ec91734_3117_1_1007`, `OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.Range.ec91734_3117_1_1008`, `OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.Range.ec91734_3117_1_1009`, `OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.Range.ec91734_3117_1_1012`, `OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.Range.ec91734_3117_1_1014`, `OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.Range.ec91734_3117_1_1020`, `OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.Range.ec91734_3117_1_1021`, `OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.Range.ec91734_3117_1_1028`, `OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.Range.ec91734_3117_1_1034`, `OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.Range.ec91734_3117_1_1035`, `OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.Range.ec91734_3117_1_1037`, `OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.Range.ec91734_3117_1_1040`, `OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.Range.ec91734_3117_1_1044`, `OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.Range.ec91734_3117_1_1074`, `OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.Range.ec91734_3117_1_1078`, `OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.Range.ec91734_3117_1_661`, `OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.Range.ec91734_3117_1_665`, `OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.Range.ec91734_3117_1_671`, `OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.Range.ec91734_3117_1_672`, `OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.Range.ec91734_3117_1_673`, `OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.Range.ec91734_3117_1_674`, `OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.Range.ec91734_3117_1_677`, `OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.Range.ec91734_3117_1_684`, `OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.Range.ec91734_3117_1_685`, `OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.Range.ec91734_3117_1_686`, `OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.Range.ec91734_3117_1_689`, `OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.Range.ec91734_3117_1_695`, `OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.Range.ec91734_3117_1_696`, `OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.Range.ec91734_3117_1_698`, `OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.Range.ec91734_3117_1_700`, `OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.Range.ec91734_3117_1_711`, `OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.Range.ec91734_3117_1_714`, `OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.Range.ec91734_3117_1_715`, `OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.Range.ec91734_3117_1_717`, `OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.Range.ec91734_3117_1_718`, `OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.Range.ec91734_3117_1_721`, `OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.Range.ec91734_3117_1_722` and 399 more.
--
--   **Sources.** They come from these modules of lean/OAI/NumberTheory, in whole or in part: [`EffectiveVojta_Obstruction_CongruenceCorrection`](https://github.com/openai/math/blob/0a7d702ba75db81ba09de7600adeefcd637588c1/lean/OAI/NumberTheory/EffectiveVojta/Obstruction/CongruenceCorrection.lean), [`EffectiveVojta_Obstruction_TransportSchedule`](https://github.com/openai/math/blob/0a7d702ba75db81ba09de7600adeefcd637588c1/lean/OAI/NumberTheory/EffectiveVojta/Obstruction/TransportSchedule.lean).
--
--   **Imports.** It imports the bundles `OAIQ844VE563`, `OAIQ844VE565` and `OAIQ844VE566` of this split.
--
--   **Imported by** (directly, in this split): the bundle `OAIQ844VE578`.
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
import Mathlib.Algebra.Polynomial.FieldDivision
import Mathlib.Algebra.Polynomial.Roots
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
import Mathlib.Data.ZMod.Units
import Mathlib.Geometry.Manifold.IsManifold.Basic
import Mathlib.GroupTheory.FreeGroup.Basic
import Mathlib.LinearAlgebra.Dimension.Finrank
import Mathlib.LinearAlgebra.FiniteDimensional.Lemmas
import Mathlib.LinearAlgebra.Matrix.Block
import Mathlib.LinearAlgebra.Matrix.GeneralLinearGroup.Defs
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
import Mathlib.RingTheory.Polynomial.Basic
import Mathlib.Tactic.DeriveFintype
import Mathlib.Tactic.GCongr
import Mathlib.Topology.Algebra.LinearMapCompletion
import Definitions.hex_b4.hex_c8.Def_OAIQ844VE563
import Definitions.hex_f2.hex_87.Def_OAIQ844VE565
import Definitions.hex_8a.hex_60.Def_OAIQ844VE566

section
-- module Solutions.OAIQ844VE.EffectiveVojta_Obstruction_CongruenceCorrection
attribute [-instance] _root_.AlgebraicGeometry.AffineSpace.instSmoothOverSchemeInferInstanceOverClass_solutions _root_.AlgebraicGeometry.IsSchemeTheoreticallyDominant.instToImage_solutions _root_.AlgebraicGeometry.Scheme.IdealSheafData.instIsIntegralSubschemeVanishingIdealClosureCarrierCarrierCommRingCatSingletonSet_solutions _root_.AlgebraicGeometry.Scheme.IdealSheafData.instIsReducedSubschemeVanishingIdeal_solutions _root_.AlgebraicGeometry.flat_fromSpecStalk _root_.DualNumber.localRing _root_.OAI.NumberTheory.ABC.Scale.instNeZeroNatMstar _root_.OAI.NumberTheory.ABC.Scale.instNeZeroNatN _root_.OAI.NumberTheory.ABC.Scale.instNeZeroNatN_1 _root_.OAI.NumberTheory.Transcendence.Deep.instPreservesLimitsOfShapeArrowLeftFunc_solutions _root_.OAI.NumberTheory.Transcendence.Deep.instPreservesLimitsOfShapeArrowRightFunc_solutions _root_.OAI.NumberTheory.Transcendence.GA.Piece.instMulDeg0 _root_.OAI.NumberTheory.Transcendence.GA.Piece.instNatCastDeg0 _root_.OAI.NumberTheory.Transcendence.GA.Piece.instOneDeg0 _root_.OAI.NumberTheory.Transcendence.GA.Piece.instPowDeg0Nat _root_.OAI.NumberTheory.Transcendence.PrelogSh.instPowOverNat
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

open ABC.Effective.Fold (Tiny reduceHom alphabet)
open OAI.NumberTheory.ABC Decoder Transport
open scoped Pointwise
open Real (exp)
open BoxAux

attribute [local instance] s_ne_zero

variable {P : ProbeParameters} {C : Setup P}

/-! ## Batching and composition -/

/-! ## The padded list -/

theorem ec47247_6950_1_12 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters), @LE.le.{0} Real Real.instLE (@Nat.cast.{0} Real Real.instNatCast (OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters.s P)) (OAI.NumberTheory.ABC.Scale.S (OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters.σ P)) :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) ↦ (OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.scale_bounds P).2.1

theorem ec47247_6950_1_78 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (n : Nat), @Eq.{1} Bool (Nat.ble (@OfNat.ofNat.{0} Nat (nat_lit 1) (instOfNatNat (nat_lit 1))) n) Bool.true → And (@LE.le.{0} Real Real.instLE (@OfNat.ofNat.{0} Real (nat_lit 0) (@Zero.toOfNat0.{0} Real Real.instZero)) (ec47247_6950_1_10 P) → @LE.le.{0} Real Real.instLE (@OfNat.ofNat.{0} Real (nat_lit 0) (@Zero.toOfNat0.{0} Real Real.instZero)) (@HPow.hPow.{0, 0, 0} Real Nat Real (@instHPow.{0, 0} Real Nat (@NPow.toPow.{0} Real (@Monoid.toNPow.{0} Real Real.instMonoid))) (ec47247_6950_1_10 P) n)) (And (@LT.lt.{0} Real Real.instLT (@OfNat.ofNat.{0} Real (nat_lit 0) (@Zero.toOfNat0.{0} Real Real.instZero)) (ec47247_6950_1_10 P) → @LT.lt.{0} Real Real.instLT (@OfNat.ofNat.{0} Real (nat_lit 0) (@Zero.toOfNat0.{0} Real Real.instZero)) (@HPow.hPow.{0, 0, 0} Real Nat Real (@instHPow.{0, 0} Real Nat (@NPow.toPow.{0} Real (@Monoid.toNPow.{0} Real Real.instMonoid))) (ec47247_6950_1_10 P) n)) (And (@Eq.{1} Real (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.false (@HPow.hPow.{0, 0, 0} Real Nat Real (@instHPow.{0, 0} Real Nat (@NPow.toPow.{0} Real (@Monoid.toNPow.{0} Real Real.instMonoid))) (ec47247_6950_1_10 P) n)) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale n (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.false (ec47247_6950_1_10 P)))) (@LE.le.{0} Real Real.instLE (@OfNat.ofNat.{0} Real (nat_lit 0) (@Zero.toOfNat0.{0} Real Real.instZero)) (ec47247_6950_1_10 P) → @LE.le.{0} Real Real.instLE (ec47247_6950_1_10 P) (@OfNat.ofNat.{0} Real (nat_lit 0) (@Zero.toOfNat0.{0} Real Real.instZero)) → @Eq.{1} Real (@HPow.hPow.{0, 0, 0} Real Nat Real (@instHPow.{0, 0} Real Nat (@NPow.toPow.{0} Real (@Monoid.toNPow.{0} Real Real.instMonoid))) (ec47247_6950_1_10 P) n) (@OfNat.ofNat.{0} Real (nat_lit 0) (@Zero.toOfNat0.{0} Real Real.instZero))))) :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Rules.npowLit Bool.false (ec47247_6950_1_10 P)

@[reducible] noncomputable def ec47247_6950_1_84 :
    Nat → Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.neg ec47247_6950_1_64

@[reducible] noncomputable def ec47247_6950_1_87 :
    Nat → Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.neg ec47247_6950_1_52

@[reducible] noncomputable def ec47247_6950_1_89 :
    Nat → Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.pos ec47247_6950_1_77

@[reducible] noncomputable def ec47247_6950_1_91 :
    Nat → Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.pos ec47247_6950_1_52

@[reducible] noncomputable def ec47247_6950_1_92 :
    Nat → Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.pos ec47247_6950_1_67

@[reducible] noncomputable def ec47247_6950_1_96 :
    Nat → Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.neg ec47247_6950_1_77

@[reducible] noncomputable def ec47247_6950_1_97 :
    Nat → Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.pos ec47247_6950_1_64

@[reducible] noncomputable def ec47247_6950_1_99 :
    Nat → Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.neg ec47247_6950_1_67

@[reducible] noncomputable def ec47247_6950_1_100 :
    Nat → Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.neg ec47247_6950_1_55

@[reducible] noncomputable def ec47247_6950_1_103 :
    Nat → Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.pos ec47247_6950_1_55

@[reducible] noncomputable def ec47247_6950_1_105 :
    Nat :=
  ec47247_6950_1_91 (nat_lit 1)

@[reducible] noncomputable def ec47247_6950_1_109 :
    Nat :=
  ec47247_6950_1_89 (nat_lit 1)

@[reducible] noncomputable def ec47247_6950_1_111 :
    Nat :=
  ec47247_6950_1_92 (nat_lit 1)

@[reducible] noncomputable def ec47247_6950_1_114 :
    Nat :=
  ec47247_6950_1_96 (nat_lit 1)

@[reducible] noncomputable def ec47247_6950_1_120 :
    Nat :=
  ec47247_6950_1_99 (nat_lit 1)

@[reducible] noncomputable def ec47247_6950_1_122 :
    Nat :=
  ec47247_6950_1_87 (nat_lit 1)

@[reducible] noncomputable def ec47247_6950_1_125 :
    Nat :=
  ec47247_6950_1_84 (nat_lit 1)

@[reducible] noncomputable def ec47247_6950_1_126 :
    Nat :=
  ec47247_6950_1_103 (nat_lit 1)

@[reducible] noncomputable def ec47247_6950_1_129 :
    Nat :=
  ec47247_6950_1_100 (nat_lit 1)

@[reducible] noncomputable def ec47247_6950_1_135 :
    Nat → Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.neg ec47247_6950_1_123

@[reducible] noncomputable def ec47247_6950_1_137 :
    Nat → Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.pos ec47247_6950_1_128

@[reducible] noncomputable def ec47247_6950_1_141 :
    Nat → Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.neg ec47247_6950_1_127

@[reducible] noncomputable def ec47247_6950_1_144 :
    Nat → Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.neg ec47247_6950_1_116

@[reducible] noncomputable def ec47247_6950_1_145 :
    Nat → Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.pos ec47247_6950_1_108

@[reducible] noncomputable def ec47247_6950_1_146 :
    Nat → Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.neg ec47247_6950_1_134

@[reducible] noncomputable def ec47247_6950_1_148 :
    Nat → Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.neg ec47247_6950_1_121

@[reducible] noncomputable def ec47247_6950_1_150 :
    Nat → Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.pos ec47247_6950_1_127

@[reducible] noncomputable def ec47247_6950_1_151 :
    Nat → Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.neg ec47247_6950_1_128

@[reducible] noncomputable def ec47247_6950_1_152 :
    Nat → Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.neg ec47247_6950_1_110

@[reducible] noncomputable def ec47247_6950_1_154 :
    Nat → Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.pos ec47247_6950_1_121

@[reducible] noncomputable def ec47247_6950_1_155 :
    Nat → Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.pos ec47247_6950_1_134

@[reducible] noncomputable def ec47247_6950_1_157 :
    Nat → Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.neg ec47247_6950_1_118

@[reducible] noncomputable def ec47247_6950_1_158 :
    Nat → Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.pos ec47247_6950_1_118

@[reducible] noncomputable def ec47247_6950_1_159 :
    Nat → Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.pos ec47247_6950_1_110

@[reducible] noncomputable def ec47247_6950_1_161 :
    Nat → Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.pos ec47247_6950_1_116

@[reducible] noncomputable def ec47247_6950_1_163 :
    Nat → Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.pos ec47247_6950_1_123

@[reducible] noncomputable def ec47247_6950_1_164 :
    Nat → Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.neg ec47247_6950_1_108

@[reducible] noncomputable def ec47247_6950_1_167 :
    Nat :=
  ec47247_6950_1_159 (nat_lit 1)

@[reducible] noncomputable def ec47247_6950_1_168 :
    Nat :=
  ec47247_6950_1_87 ec47247_6950_1_34

@[reducible] noncomputable def ec47247_6950_1_169 :
    Nat :=
  Nat.add (nat_lit 0) ec47247_6950_1_126

@[reducible] noncomputable def ec47247_6950_1_170 :
    Nat :=
  Nat.mul (nat_lit 1000000) ec47247_6950_1_129

theorem ec47247_6950_1_172 :
    ∀ (slots : OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 1056212) ec47247_6950_1_127) (k : Nat) (x y : Real) (kx ky : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 1056212) ec47247_6950_1_127 slots) x kx → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 1056212) ec47247_6950_1_127 slots) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg y) ky → ∀ (n : Nat), @Eq.{1} Bool (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.check (nat_lit 1056212) ec47247_6950_1_127 (Nat.add k (Nat.mul (Nat.succ n) (Nat.add ky kx)))) Bool.true → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 1056212) ec47247_6950_1_127 slots) k Bool.true → @LT.lt.{0} Real Real.instLT x y :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.concludeLT (nat_lit 1056212) ec47247_6950_1_127

@[reducible] noncomputable def ec47247_6950_1_174 :
    Nat :=
  ec47247_6950_1_84 ec47247_6950_1_26

theorem ec47247_6950_1_175 :
    ∀ (s : OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 16124) ec47247_6950_1_134) (d : Nat) (x : Real) (t : OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 16124) d), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 16124) ec47247_6950_1_134 s (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 16124) d) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 16124) d x t) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 16124) ec47247_6950_1_134 s) x (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.pos ec47247_6950_1_134 d) :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.atomP (nat_lit 16124) ec47247_6950_1_134

theorem ec47247_6950_1_176 :
    ∀ (s : OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 1056212) ec47247_6950_1_127) (d : Nat) (x : Real) (t : OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 1056212) d), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 1056212) ec47247_6950_1_127 s (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 1056212) d) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 1056212) d x t) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 1056212) ec47247_6950_1_127 s) x (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.pos ec47247_6950_1_127 d) :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.atomP (nat_lit 1056212) ec47247_6950_1_127

@[reducible] noncomputable def ec47247_6950_1_178 :
    Nat :=
  ec47247_6950_1_163 (nat_lit 1)

theorem ec47247_6950_1_179 :
    ∀ (s : OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 1056212) ec47247_6950_1_127) (d : Nat) (x : Real) (t : OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 1056212) d), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 1056212) ec47247_6950_1_127 s (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 1056212) d) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 1056212) d x t) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 1056212) ec47247_6950_1_127 s) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg x) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.neg ec47247_6950_1_127 d) :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.atomM (nat_lit 1056212) ec47247_6950_1_127

@[reducible] noncomputable def ec47247_6950_1_180 :
    Nat :=
  ec47247_6950_1_146 (nat_lit 1)

@[reducible] noncomputable def ec47247_6950_1_182 :
    Nat :=
  ec47247_6950_1_157 (nat_lit 1)

theorem ec47247_6950_1_183 :
    ∀ (s : OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 16124) ec47247_6950_1_134), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 16124) ec47247_6950_1_134 s ec47247_6950_1_134 s :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.full (nat_lit 16124) ec47247_6950_1_134

@[reducible] noncomputable def ec47247_6950_1_185 :
    Nat :=
  ec47247_6950_1_92 ec47247_6950_1_15

theorem ec47247_6950_1_186 :
    ∀ (s : OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 1056212) ec47247_6950_1_127) (d : Nat) (x : Real) (t : OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 1056212) d), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 1056212) ec47247_6950_1_127 s (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 1056212) d) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 1056212) d x t) → @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 1056212) ec47247_6950_1_127 s d t :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.tail (nat_lit 1056212) ec47247_6950_1_127

@[reducible] noncomputable def ec47247_6950_1_187 :
    Nat :=
  ec47247_6950_1_137 (nat_lit 1)

theorem ec47247_6950_1_188 :
    ∀ (s : OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 1056212) ec47247_6950_1_127), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 1056212) ec47247_6950_1_127 s ec47247_6950_1_127 s :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.full (nat_lit 1056212) ec47247_6950_1_127

theorem ec47247_6950_1_190 :
    ∀ (slots : OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 16124) ec47247_6950_1_134) (k : Nat) (x y : Real) (kx ky : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 16124) ec47247_6950_1_134 slots) x kx → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 16124) ec47247_6950_1_134 slots) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg y) ky → ∀ (n : Nat), @Eq.{1} Bool (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.check (nat_lit 16124) ec47247_6950_1_134 (Nat.add k (Nat.mul (Nat.succ n) (Nat.add ky kx)))) Bool.true → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 16124) ec47247_6950_1_134 slots) k Bool.true → @LT.lt.{0} Real Real.instLT x y :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.concludeLT (nat_lit 16124) ec47247_6950_1_134

@[reducible] noncomputable def ec47247_6950_1_192 :
    Nat :=
  Nat.add (nat_lit 0) ec47247_6950_1_105

@[reducible] noncomputable def ec47247_6950_1_193 :
    Nat :=
  ec47247_6950_1_151 (nat_lit 1)

theorem ec47247_6950_1_194 :
    ∀ (s : OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 16124) ec47247_6950_1_134) (d : Nat) (x : Real) (t : OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 16124) d), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 16124) ec47247_6950_1_134 s (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 16124) d) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 16124) d x t) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 16124) ec47247_6950_1_134 s) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg x) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.neg ec47247_6950_1_134 d) :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.atomM (nat_lit 16124) ec47247_6950_1_134

@[reducible] noncomputable def ec47247_6950_1_195 :
    Nat :=
  ec47247_6950_1_145 (nat_lit 1)

@[reducible] noncomputable def ec47247_6950_1_196 :
    Nat :=
  ec47247_6950_1_164 (nat_lit 1)

@[reducible] noncomputable def ec47247_6950_1_197 :
    Nat :=
  ec47247_6950_1_141 (nat_lit 1)

@[reducible] noncomputable def ec47247_6950_1_198 :
    Nat :=
  ec47247_6950_1_161 (nat_lit 1)

@[reducible] noncomputable def ec47247_6950_1_200 :
    Nat :=
  ec47247_6950_1_158 (nat_lit 1)

@[reducible] noncomputable def ec47247_6950_1_202 :
    Nat :=
  Nat.mul (nat_lit 269104000) ec47247_6950_1_122

@[reducible] noncomputable def ec47247_6950_1_203 :
    Nat :=
  ec47247_6950_1_135 (nat_lit 1)

@[reducible] noncomputable def ec47247_6950_1_204 :
    Nat :=
  Nat.mul (nat_lit 70) ec47247_6950_1_109

@[reducible] noncomputable def ec47247_6950_1_206 :
    Nat :=
  ec47247_6950_1_154 (nat_lit 1)

@[reducible] noncomputable def ec47247_6950_1_207 :
    Nat :=
  ec47247_6950_1_144 (nat_lit 1)

@[reducible] noncomputable def ec47247_6950_1_208 :
    Nat :=
  ec47247_6950_1_152 (nat_lit 1)

theorem ec47247_6950_1_209 :
    ∀ (s : OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 16124) ec47247_6950_1_134) (d : Nat) (x : Real) (t : OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 16124) d), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 16124) ec47247_6950_1_134 s (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 16124) d) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 16124) d x t) → @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 16124) ec47247_6950_1_134 s d t :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.tail (nat_lit 16124) ec47247_6950_1_134

@[reducible] noncomputable def ec47247_6950_1_211 :
    Nat :=
  ec47247_6950_1_97 ec47247_6950_1_26

@[reducible] noncomputable def ec47247_6950_1_213 :
    Nat :=
  ec47247_6950_1_148 (nat_lit 1)

@[reducible] noncomputable def ec47247_6950_1_214 :
    Nat :=
  ec47247_6950_1_155 (nat_lit 1)

@[reducible] noncomputable def ec47247_6950_1_215 :
    Nat :=
  Nat.mul (nat_lit 5) ec47247_6950_1_125

@[reducible] noncomputable def ec47247_6950_1_218 :
    Nat :=
  ec47247_6950_1_89 ec47247_6950_1_36

@[reducible] noncomputable def ec47247_6950_1_219 :
    Nat :=
  ec47247_6950_1_150 (nat_lit 1)

@[reducible] noncomputable def ec47247_6950_1_220 :
    Nat :=
  ec47247_6950_1_99 ec47247_6950_1_15

@[reducible] noncomputable def ec47247_6950_1_221 :
    Nat :=
  ec47247_6950_1_103 ec47247_6950_1_8

@[reducible] noncomputable def ec47247_6950_1_222 :
    Nat :=
  ec47247_6950_1_96 ec47247_6950_1_36

@[reducible] noncomputable def ec47247_6950_1_223 :
    Nat :=
  ec47247_6950_1_91 ec47247_6950_1_34

@[reducible] noncomputable def ec47247_6950_1_224 :
    Nat → Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.pos ec47247_6950_1_199

@[reducible] noncomputable def ec47247_6950_1_225 :
    Nat → Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.neg ec47247_6950_1_210

@[reducible] noncomputable def ec47247_6950_1_227 :
    Nat → Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.neg ec47247_6950_1_199

@[reducible] noncomputable def ec47247_6950_1_228 :
    Nat → Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.pos ec47247_6950_1_184

@[reducible] noncomputable def ec47247_6950_1_229 :
    Nat → Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.pos ec47247_6950_1_210

@[reducible] noncomputable def ec47247_6950_1_230 :
    Nat → Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.neg ec47247_6950_1_184

@[reducible] noncomputable def ec47247_6950_1_232 :
    Nat :=
  ec47247_6950_1_150 ec47247_6950_1_0

@[reducible] noncomputable def ec47247_6950_1_233 :
    Nat :=
  Nat.mul (nat_lit 3519) ec47247_6950_1_196

@[reducible] noncomputable def ec47247_6950_1_235 :
    Nat :=
  Nat.mul (nat_lit 20493) ec47247_6950_1_207

@[reducible] noncomputable def ec47247_6950_1_236 :
    Nat :=
  Nat.mul (nat_lit 833) ec47247_6950_1_178

@[reducible] noncomputable def ec47247_6950_1_237 :
    Nat :=
  Nat.mul (nat_lit 3519) ec47247_6950_1_214

@[reducible] noncomputable def ec47247_6950_1_240 :
    Nat :=
  ec47247_6950_1_228 (nat_lit 1)

@[reducible] noncomputable def ec47247_6950_1_242 :
    Nat :=
  ec47247_6950_1_141 ec47247_6950_1_0

@[reducible] noncomputable def ec47247_6950_1_244 :
    Nat :=
  ec47247_6950_1_154 ec47247_6950_1_23

@[reducible] noncomputable def ec47247_6950_1_246 :
    Nat :=
  ec47247_6950_1_225 (nat_lit 1)

@[reducible] noncomputable def ec47247_6950_1_249 :
    Nat :=
  ec47247_6950_1_151 ec47247_6950_1_19

@[reducible] noncomputable def ec47247_6950_1_250 :
    Nat :=
  Nat.mul (nat_lit 100) ec47247_6950_1_222

@[reducible] noncomputable def ec47247_6950_1_251 :
    Nat :=
  ec47247_6950_1_135 ec47247_6950_1_3

@[reducible] noncomputable def ec47247_6950_1_252 :
    Nat :=
  Nat.mul (nat_lit 69) ec47247_6950_1_193

@[reducible] noncomputable def ec47247_6950_1_253 :
    Nat :=
  Nat.mul (nat_lit 69) ec47247_6950_1_213

@[reducible] noncomputable def ec47247_6950_1_258 :
    Nat :=
  ec47247_6950_1_229 (nat_lit 1)

@[reducible] noncomputable def ec47247_6950_1_259 :
    Nat :=
  ec47247_6950_1_157 ec47247_6950_1_14

@[reducible] noncomputable def ec47247_6950_1_260 :
    Nat :=
  Nat.mul (nat_lit 263925) ec47247_6950_1_219

@[reducible] noncomputable def ec47247_6950_1_261 :
    Nat :=
  ec47247_6950_1_155 ec47247_6950_1_28

@[reducible] noncomputable def ec47247_6950_1_262 :
    Nat :=
  Nat.mul (nat_lit 269104000) ec47247_6950_1_167

@[reducible] noncomputable def ec47247_6950_1_263 :
    Nat :=
  ec47247_6950_1_161 ec47247_6950_1_25

@[reducible] noncomputable def ec47247_6950_1_264 :
    Nat :=
  ec47247_6950_1_230 (nat_lit 1)

@[reducible] noncomputable def ec47247_6950_1_265 :
    Nat :=
  ec47247_6950_1_158 ec47247_6950_1_14

@[reducible] noncomputable def ec47247_6950_1_266 :
    Nat :=
  Nat.mul (nat_lit 263925) ec47247_6950_1_197

@[reducible] noncomputable def ec47247_6950_1_267 :
    Nat :=
  Nat.add ec47247_6950_1_174 (nat_lit 0)

@[reducible] noncomputable def ec47247_6950_1_268 :
    Nat :=
  ec47247_6950_1_227 (nat_lit 1)

@[reducible] noncomputable def ec47247_6950_1_269 :
    Nat :=
  Nat.mul (nat_lit 1048576) ec47247_6950_1_167

@[reducible] noncomputable def ec47247_6950_1_272 :
    Nat :=
  ec47247_6950_1_144 ec47247_6950_1_25

@[reducible] noncomputable def ec47247_6950_1_273 :
    Nat :=
  Nat.add (nat_lit 0) ec47247_6950_1_185

@[reducible] noncomputable def ec47247_6950_1_274 :
    Nat :=
  Nat.mul (nat_lit 2110567) ec47247_6950_1_208

@[reducible] noncomputable def ec47247_6950_1_275 :
    Nat :=
  ec47247_6950_1_145 ec47247_6950_1_39

@[reducible] noncomputable def ec47247_6950_1_277 :
    Nat :=
  ec47247_6950_1_163 ec47247_6950_1_3

@[reducible] noncomputable def ec47247_6950_1_280 :
    Nat :=
  ec47247_6950_1_152 ec47247_6950_1_11

@[reducible] noncomputable def ec47247_6950_1_281 :
    Nat :=
  ec47247_6950_1_137 ec47247_6950_1_19

@[reducible] noncomputable def ec47247_6950_1_282 :
    Nat :=
  ec47247_6950_1_164 ec47247_6950_1_39

@[reducible] noncomputable def ec47247_6950_1_283 :
    Nat :=
  ec47247_6950_1_148 ec47247_6950_1_23

@[reducible] noncomputable def ec47247_6950_1_284 :
    Nat :=
  ec47247_6950_1_146 ec47247_6950_1_28

@[reducible] noncomputable def ec47247_6950_1_286 :
    Nat :=
  Nat.mul (nat_lit 7) ec47247_6950_1_200

@[reducible] noncomputable def ec47247_6950_1_287 :
    Nat :=
  Nat.mul (nat_lit 3519) ec47247_6950_1_180

@[reducible] noncomputable def ec47247_6950_1_289 :
    Nat :=
  ec47247_6950_1_224 (nat_lit 1)

@[reducible] noncomputable def ec47247_6950_1_291 :
    Nat :=
  Nat.mul (Nat.succ (nat_lit 999999)) ec47247_6950_1_169

@[reducible] noncomputable def ec47247_6950_1_296 :
    Nat :=
  Nat.mul (Nat.succ (nat_lit 269103999)) ec47247_6950_1_192

@[reducible] noncomputable def ec47247_6950_1_298 :
    Nat :=
  ec47247_6950_1_152 ec47247_6950_1_66

@[reducible] noncomputable def ec47247_6950_1_300 :
    Nat :=
  ec47247_6950_1_230 ec47247_6950_1_37

@[reducible] noncomputable def ec47247_6950_1_301 :
    Nat :=
  ec47247_6950_1_154 ec47247_6950_1_73

@[reducible] noncomputable def ec47247_6950_1_302 :
    Nat :=
  Nat.mul (nat_lit 263925) ec47247_6950_1_246

@[reducible] noncomputable def ec47247_6950_1_303 :
    Nat :=
  ec47247_6950_1_158 ec47247_6950_1_61

@[reducible] noncomputable def ec47247_6950_1_304 :
    Nat :=
  ec47247_6950_1_151 ec47247_6950_1_69

@[reducible] noncomputable def ec47247_6950_1_305 :
    Nat :=
  ec47247_6950_1_228 ec47247_6950_1_37

@[reducible] noncomputable def ec47247_6950_1_306 :
    Nat :=
  ec47247_6950_1_163 ec47247_6950_1_60

@[reducible] noncomputable def ec47247_6950_1_307 :
    Nat :=
  ec47247_6950_1_224 ec47247_6950_1_33

@[reducible] noncomputable def ec47247_6950_1_308 :
    Nat :=
  ec47247_6950_1_135 ec47247_6950_1_60

@[reducible] noncomputable def ec47247_6950_1_309 :
    Nat :=
  ec47247_6950_1_148 ec47247_6950_1_73

@[reducible] noncomputable def ec47247_6950_1_310 :
    Nat :=
  Nat.mul (nat_lit 64) ec47247_6950_1_242

@[reducible] noncomputable def ec47247_6950_1_311 :
    Nat :=
  ec47247_6950_1_227 ec47247_6950_1_33

@[reducible] noncomputable def ec47247_6950_1_312 :
    Nat :=
  ec47247_6950_1_225 ec47247_6950_1_27

@[reducible] noncomputable def ec47247_6950_1_313 :
    Nat :=
  ec47247_6950_1_164 ec47247_6950_1_54

@[reducible] noncomputable def ec47247_6950_1_314 :
    Nat :=
  Nat.mul (nat_lit 595) ec47247_6950_1_265

@[reducible] noncomputable def ec47247_6950_1_315 :
    Nat :=
  ec47247_6950_1_146 ec47247_6950_1_71

@[reducible] noncomputable def ec47247_6950_1_316 :
    Nat :=
  Nat.mul (nat_lit 594) ec47247_6950_1_283

@[reducible] noncomputable def ec47247_6950_1_317 :
    Nat :=
  ec47247_6950_1_144 ec47247_6950_1_56

@[reducible] noncomputable def ec47247_6950_1_318 :
    Nat :=
  ec47247_6950_1_229 ec47247_6950_1_27

@[reducible] noncomputable def ec47247_6950_1_319 :
    Nat :=
  Nat.add (nat_lit 0) ec47247_6950_1_240

@[reducible] noncomputable def ec47247_6950_1_320 :
    Nat :=
  ec47247_6950_1_150 ec47247_6950_1_58

@[reducible] noncomputable def ec47247_6950_1_322 :
    Nat :=
  Nat.mul (nat_lit 7) ec47247_6950_1_240

@[reducible] noncomputable def ec47247_6950_1_323 :
    Nat :=
  ec47247_6950_1_159 ec47247_6950_1_66

@[reducible] noncomputable def ec47247_6950_1_324 :
    Nat :=
  Nat.mul (nat_lit 2110567) ec47247_6950_1_264

@[reducible] noncomputable def ec47247_6950_1_325 :
    Nat :=
  ec47247_6950_1_157 ec47247_6950_1_61

@[reducible] noncomputable def ec47247_6950_1_326 :
    Nat :=
  ec47247_6950_1_161 ec47247_6950_1_56

@[reducible] noncomputable def ec47247_6950_1_327 :
    Nat :=
  ec47247_6950_1_137 ec47247_6950_1_69

@[reducible] noncomputable def ec47247_6950_1_328 :
    Nat :=
  Nat.mul (nat_lit 256) ec47247_6950_1_261

@[reducible] noncomputable def ec47247_6950_1_330 :
    Nat :=
  Nat.mul (nat_lit 10) ec47247_6950_1_259

@[reducible] noncomputable def ec47247_6950_1_331 :
    Nat :=
  Nat.mul (nat_lit 833) ec47247_6950_1_258

@[reducible] noncomputable def ec47247_6950_1_332 :
    Nat :=
  ec47247_6950_1_145 ec47247_6950_1_54

@[reducible] noncomputable def ec47247_6950_1_333 :
    Nat :=
  Nat.mul (nat_lit 100) ec47247_6950_1_244

@[reducible] noncomputable def ec47247_6950_1_334 :
    Nat :=
  ec47247_6950_1_155 ec47247_6950_1_71

@[reducible] noncomputable def ec47247_6950_1_335 :
    Nat :=
  ec47247_6950_1_141 ec47247_6950_1_58

theorem ec47247_6950_1_336 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters), And (@LT.lt.{0} Real Real.instLT (@OfNat.ofNat.{0} Real (nat_lit 0) (@Zero.toOfNat0.{0} Real Real.instZero)) (ec47247_6950_1_10 P) → @LT.lt.{0} Real Real.instLT (@OfNat.ofNat.{0} Real (nat_lit 0) (@Zero.toOfNat0.{0} Real Real.instZero)) (@HPow.hPow.{0, 0, 0} Real Nat Real (@instHPow.{0, 0} Real Nat (@NPow.toPow.{0} Real (@Monoid.toNPow.{0} Real Real.instMonoid))) (ec47247_6950_1_10 P) ec47247_6950_1_53)) (And (@Eq.{1} Real (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.false (@HPow.hPow.{0, 0, 0} Real Nat Real (@instHPow.{0, 0} Real Nat (@NPow.toPow.{0} Real (@Monoid.toNPow.{0} Real Real.instMonoid))) (ec47247_6950_1_10 P) ec47247_6950_1_53)) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale ec47247_6950_1_53 (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.false (ec47247_6950_1_10 P)))) (@LE.le.{0} Real Real.instLE (@OfNat.ofNat.{0} Real (nat_lit 0) (@Zero.toOfNat0.{0} Real Real.instZero)) (ec47247_6950_1_10 P) → @LE.le.{0} Real Real.instLE (ec47247_6950_1_10 P) (@OfNat.ofNat.{0} Real (nat_lit 0) (@Zero.toOfNat0.{0} Real Real.instZero)) → @Eq.{1} Real (@HPow.hPow.{0, 0, 0} Real Nat Real (@instHPow.{0, 0} Real Nat (@NPow.toPow.{0} Real (@Monoid.toNPow.{0} Real Real.instMonoid))) (ec47247_6950_1_10 P) ec47247_6950_1_53) (@OfNat.ofNat.{0} Real (nat_lit 0) (@Zero.toOfNat0.{0} Real Real.instZero)))) :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) ↦ (ec47247_6950_1_78 P ec47247_6950_1_53 (@Eq.refl.{1} Bool Bool.true)).2

theorem ec47247_6950_1_338 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters), @Eq.{1} Real (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.false (@HPow.hPow.{0, 0, 0} Real Nat Real (@instHPow.{0, 0} Real Nat (@NPow.toPow.{0} Real (@Monoid.toNPow.{0} Real Real.instMonoid))) (ec47247_6950_1_10 P) ec47247_6950_1_53)) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale ec47247_6950_1_53 (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.false (ec47247_6950_1_10 P))) :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) ↦ (ec47247_6950_1_336 P).2.1

@[reducible] noncomputable def ec47247_6950_1_339 :
    Nat :=
  ec47247_6950_1_228 ec47247_6950_1_80

@[reducible] noncomputable def ec47247_6950_1_340 :
    Nat :=
  ec47247_6950_1_229 ec47247_6950_1_62

@[reducible] noncomputable def ec47247_6950_1_341 :
    Nat :=
  Nat.mul (nat_lit 512) ec47247_6950_1_308

@[reducible] noncomputable def ec47247_6950_1_342 :
    Nat :=
  ec47247_6950_1_224 ec47247_6950_1_74

@[reducible] noncomputable def ec47247_6950_1_344 :
    Nat :=
  ec47247_6950_1_225 ec47247_6950_1_62

@[reducible] noncomputable def ec47247_6950_1_345 :
    Nat :=
  Nat.mul (nat_lit 6) ec47247_6950_1_317

@[reducible] noncomputable def ec47247_6950_1_346 :
    Nat :=
  ec47247_6950_1_230 ec47247_6950_1_80

@[reducible] noncomputable def ec47247_6950_1_347 :
    Nat :=
  Nat.mul (nat_lit 12800) ec47247_6950_1_326

@[reducible] noncomputable def ec47247_6950_1_348 :
    Nat :=
  Nat.mul (nat_lit 64) ec47247_6950_1_320

@[reducible] noncomputable def ec47247_6950_1_349 :
    Nat :=
  ec47247_6950_1_227 ec47247_6950_1_74

@[reducible] noncomputable def ec47247_6950_1_351 :
    Nat :=
  Nat.mul (nat_lit 300) ec47247_6950_1_313

@[reducible] noncomputable def ec47247_6950_1_352 :
    Nat :=
  Nat.mul (nat_lit 256) ec47247_6950_1_325

@[reducible] noncomputable def ec47247_6950_1_353 :
    Nat :=
  Nat.mul (nat_lit 256) ec47247_6950_1_315

@[reducible] noncomputable def ec47247_6950_1_355 :
    Nat :=
  Nat.add ec47247_6950_1_300 (nat_lit 0)

@[reducible] noncomputable def ec47247_6950_1_356 :
    Nat :=
  Nat.mul (nat_lit 512) ec47247_6950_1_323

@[reducible] noncomputable def ec47247_6950_1_357 :
    Nat :=
  Nat.mul (nat_lit 256) ec47247_6950_1_301

@[reducible] noncomputable def ec47247_6950_1_359 :
    Nat :=
  Nat.mul (nat_lit 512) ec47247_6950_1_318

@[reducible] noncomputable def ec47247_6950_1_360 :
    Nat :=
  Nat.mul (nat_lit 256) ec47247_6950_1_332

@[reducible] noncomputable def ec47247_6950_1_361 :
    Nat :=
  Nat.mul (nat_lit 65536) ec47247_6950_1_298

@[reducible] noncomputable def ec47247_6950_1_362 :
    Nat :=
  Nat.mul (nat_lit 61479) ec47247_6950_1_311

@[reducible] noncomputable def ec47247_6950_1_363 :
    Nat :=
  Nat.mul (nat_lit 100) ec47247_6950_1_327

@[reducible] noncomputable def ec47247_6950_1_364 :
    Nat :=
  Nat.mul (nat_lit 69) ec47247_6950_1_311

@[reducible] noncomputable def ec47247_6950_1_365 :
    Nat :=
  Nat.mul (Nat.succ (nat_lit 20876293)) ec47247_6950_1_319

@[reducible] noncomputable def ec47247_6950_1_366 :
    Nat :=
  Nat.mul (nat_lit 64) ec47247_6950_1_339

@[reducible] noncomputable def ec47247_6950_1_367 :
    Nat :=
  Nat.mul (nat_lit 64) ec47247_6950_1_340

@[reducible] noncomputable def ec47247_6950_1_368 :
    Nat :=
  ec47247_6950_1_225 ec47247_6950_1_131

@[reducible] noncomputable def ec47247_6950_1_369 :
    Nat :=
  Nat.mul (nat_lit 100) ec47247_6950_1_342

@[reducible] noncomputable def ec47247_6950_1_370 :
    Nat :=
  ec47247_6950_1_224 ec47247_6950_1_124

@[reducible] noncomputable def ec47247_6950_1_373 :
    Nat :=
  Nat.mul (nat_lit 10) ec47247_6950_1_346

@[reducible] noncomputable def ec47247_6950_1_374 :
    Nat :=
  ec47247_6950_1_228 ec47247_6950_1_112

@[reducible] noncomputable def ec47247_6950_1_375 :
    Nat :=
  ec47247_6950_1_227 ec47247_6950_1_124

@[reducible] noncomputable def ec47247_6950_1_376 :
    Nat :=
  Nat.mul (nat_lit 6) ec47247_6950_1_349

@[reducible] noncomputable def ec47247_6950_1_379 :
    Nat :=
  Nat.add ec47247_6950_1_120 ec47247_6950_1_220

@[reducible] noncomputable def ec47247_6950_1_380 :
    Nat :=
  ec47247_6950_1_229 ec47247_6950_1_131

@[reducible] noncomputable def ec47247_6950_1_383 :
    Nat :=
  Nat.mul (Nat.succ (nat_lit 5119)) ec47247_6950_1_355

@[reducible] noncomputable def ec47247_6950_1_384 :
    Nat → Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.pos ec47247_6950_1_378

@[reducible] noncomputable def ec47247_6950_1_385 :
    Nat → Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.neg ec47247_6950_1_378

@[reducible] noncomputable def ec47247_6950_1_386 :
    Nat :=
  ec47247_6950_1_384 (nat_lit 1)

@[reducible] noncomputable def ec47247_6950_1_388 :
    Nat :=
  ec47247_6950_1_385 (nat_lit 1)

@[reducible] noncomputable def ec47247_6950_1_389 :
    Nat :=
  Nat.mul (nat_lit 512) ec47247_6950_1_374

@[reducible] noncomputable def ec47247_6950_1_390 :
    Nat :=
  Nat.add ec47247_6950_1_170 ec47247_6950_1_221

@[reducible] noncomputable def ec47247_6950_1_391 :
    Nat :=
  Nat.add ec47247_6950_1_168 ec47247_6950_1_202

@[reducible] noncomputable def ec47247_6950_1_393 :
    Nat :=
  Nat.mul (nat_lit 6400) ec47247_6950_1_370

@[reducible] noncomputable def ec47247_6950_1_394 :
    Nat :=
  Nat.add ec47247_6950_1_215 ec47247_6950_1_211

@[reducible] noncomputable def ec47247_6950_1_409 :
    Nat :=
  ec47247_6950_1_384 ec47247_6950_1_7

@[reducible] noncomputable def ec47247_6950_1_411 :
    Nat :=
  Nat.add (nat_lit 0) ec47247_6950_1_386

@[reducible] noncomputable def ec47247_6950_1_412 :
    Nat :=
  ec47247_6950_1_385 ec47247_6950_1_7

@[reducible] noncomputable def ec47247_6950_1_413 :
    Nat :=
  Nat.mul (nat_lit 18446744073709551616) ec47247_6950_1_388

@[reducible] noncomputable def ec47247_6950_1_428 :
    Nat :=
  Nat.add ec47247_6950_1_280 ec47247_6950_1_269

@[reducible] noncomputable def ec47247_6950_1_430 :
    Nat :=
  ec47247_6950_1_385 ec47247_6950_1_59

@[reducible] noncomputable def ec47247_6950_1_437 :
    Nat :=
  ec47247_6950_1_384 ec47247_6950_1_59

theorem ec47247_6950_1_442 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (d : Nat) (x : Real) (t : OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 8) d), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 8) ec47247_6950_1_67 (ec47247_6950_1_377 P) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 8) d) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 8) d x t) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 8) ec47247_6950_1_67 (ec47247_6950_1_377 P)) x (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.pos ec47247_6950_1_67 d) :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.atomP (nat_lit 8) ec47247_6950_1_67 (ec47247_6950_1_377 P)

theorem ec47247_6950_1_444 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters), And (@LT.lt.{0} Real Real.instLT (@OfNat.ofNat.{0} Real (nat_lit 0) (@Zero.toOfNat0.{0} Real Real.instZero)) (Real.exp (ec47247_6950_1_425 P))) (@Eq.{1} Real (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.false (Real.exp (ec47247_6950_1_425 P))) (ec47247_6950_1_425 P)) :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Rules.exp_false (ec47247_6950_1_425 P)

theorem ec47247_6950_1_445 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (d : Nat) (x : Real) (t : OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 8) d), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 8) ec47247_6950_1_67 (ec47247_6950_1_377 P) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 8) d) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 8) d x t) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 8) ec47247_6950_1_67 (ec47247_6950_1_377 P)) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg x) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.neg ec47247_6950_1_67 d) :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.atomM (nat_lit 8) ec47247_6950_1_67 (ec47247_6950_1_377 P)

theorem ec47247_6950_1_446 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 8) ec47247_6950_1_67 (ec47247_6950_1_377 P) ec47247_6950_1_67 (ec47247_6950_1_377 P) :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.full (nat_lit 8) ec47247_6950_1_67 (ec47247_6950_1_377 P)

@[reducible] noncomputable def ec47247_6950_1_447 :
    Nat :=
  Nat.mul (Nat.succ (nat_lit 55340232221128654847)) ec47247_6950_1_411

@[reducible] noncomputable def ec47247_6950_1_449 :
    Nat :=
  Nat.add ec47247_6950_1_330 ec47247_6950_1_286

@[reducible] noncomputable def ec47247_6950_1_451 :
    Nat :=
  Nat.add ec47247_6950_1_287 ec47247_6950_1_328

theorem ec47247_6950_1_452 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec47247_6950_1_448 P) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.zero) (@OfNat.ofNat.{0} Nat (nat_lit 0) (instOfNatNat (nat_lit 0))) :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.zeroM (ec47247_6950_1_448 P)

@[reducible] noncomputable def ec47247_6950_1_455 :
    Nat :=
  Nat.add ec47247_6950_1_335 ec47247_6950_1_232

@[reducible] noncomputable def ec47247_6950_1_456 :
    Nat :=
  ec47247_6950_1_385 ec47247_6950_1_107

@[reducible] noncomputable def ec47247_6950_1_458 :
    Nat :=
  Nat.add ec47247_6950_1_304 ec47247_6950_1_281

@[reducible] noncomputable def ec47247_6950_1_460 :
    Nat :=
  ec47247_6950_1_384 ec47247_6950_1_107

@[reducible] noncomputable def ec47247_6950_1_461 :
    Nat :=
  Nat.add ec47247_6950_1_306 ec47247_6950_1_277

@[reducible] noncomputable def ec47247_6950_1_462 :
    Nat :=
  Nat.add ec47247_6950_1_253 ec47247_6950_1_333

@[reducible] noncomputable def ec47247_6950_1_463 :
    Nat :=
  Nat.add ec47247_6950_1_284 ec47247_6950_1_334

@[reducible] noncomputable def ec47247_6950_1_469 :
    Nat :=
  Nat.add ec47247_6950_1_274 ec47247_6950_1_356

@[reducible] noncomputable def ec47247_6950_1_470 :
    Nat :=
  Nat.add ec47247_6950_1_266 ec47247_6950_1_348

@[reducible] noncomputable def ec47247_6950_1_471 :
    Nat :=
  Nat.add ec47247_6950_1_345 ec47247_6950_1_263

@[reducible] noncomputable def ec47247_6950_1_472 :
    Nat :=
  Nat.add ec47247_6950_1_252 ec47247_6950_1_363

@[reducible] noncomputable def ec47247_6950_1_473 :
    Nat :=
  ec47247_6950_1_385 ec47247_6950_1_189

@[reducible] noncomputable def ec47247_6950_1_474 :
    Nat :=
  Nat.add ec47247_6950_1_341 ec47247_6950_1_236

@[reducible] noncomputable def ec47247_6950_1_476 :
    Nat :=
  Nat.add ec47247_6950_1_233 ec47247_6950_1_360

@[reducible] noncomputable def ec47247_6950_1_478 :
    Nat :=
  ec47247_6950_1_384 ec47247_6950_1_189

@[reducible] noncomputable def ec47247_6950_1_479 :
    Nat :=
  Nat.add ec47247_6950_1_235 ec47247_6950_1_347

@[reducible] noncomputable def ec47247_6950_1_482 :
    Nat :=
  Nat.add ec47247_6950_1_351 ec47247_6950_1_275

theorem ec47247_6950_1_483 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters), @LE.le.{0} Real Real.instLE (@Nat.cast.{0} Real Real.instNatCast ec47247_6950_1_418) (@Nat.cast.{0} Real Real.instNatCast (OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters.s P)) :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Asym.natLe ec47247_6950_1_418 (OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters.s P) (OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.scale_bounds P).1

@[reducible] noncomputable def ec47247_6950_1_484 :
    Nat :=
  ec47247_6950_1_1 ec47247_6950_1_461

@[reducible] noncomputable def ec47247_6950_1_485 :
    Nat :=
  Nat.mul (Nat.succ (nat_lit 594)) ec47247_6950_1_449

@[reducible] noncomputable def ec47247_6950_1_486 :
    Nat :=
  Nat.mul (Nat.succ (nat_lit 593)) ec47247_6950_1_462

@[reducible] noncomputable def ec47247_6950_1_487 :
    Nat :=
  ec47247_6950_1_16 ec47247_6950_1_458

@[reducible] noncomputable def ec47247_6950_1_489 :
    Nat :=
  ec47247_6950_1_32 ec47247_6950_1_455

@[reducible] noncomputable def ec47247_6950_1_490 :
    Nat :=
  ec47247_6950_1_35 ec47247_6950_1_463

@[reducible] noncomputable def ec47247_6950_1_491 :
    Nat :=
  Nat.add ec47247_6950_1_352 ec47247_6950_1_314

@[reducible] noncomputable def ec47247_6950_1_492 :
    Nat :=
  Nat.add ec47247_6950_1_331 ec47247_6950_1_359

@[reducible] noncomputable def ec47247_6950_1_494 :
    Nat :=
  ec47247_6950_1_384 ec47247_6950_1_279

@[reducible] noncomputable def ec47247_6950_1_495 :
    Nat :=
  ec47247_6950_1_385 ec47247_6950_1_279

@[reducible] noncomputable def ec47247_6950_1_496 :
    Nat :=
  Nat.add ec47247_6950_1_344 ec47247_6950_1_312

@[reducible] noncomputable def ec47247_6950_1_497 :
    Nat :=
  Nat.mul (nat_lit 5) ec47247_6950_1_473

@[reducible] noncomputable def ec47247_6950_1_501 :
    Nat :=
  Nat.add ec47247_6950_1_316 ec47247_6950_1_357

@[reducible] noncomputable def ec47247_6950_1_503 :
    Nat :=
  Nat.add ec47247_6950_1_273 ec47247_6950_1_379

@[reducible] noncomputable def ec47247_6950_1_504 :
    Nat :=
  ec47247_6950_1_35 ec47247_6950_1_482

@[reducible] noncomputable def ec47247_6950_1_506 :
    Nat :=
  Nat.mul (Nat.succ (nat_lit 299)) ec47247_6950_1_476

@[reducible] noncomputable def ec47247_6950_1_507 :
    Nat :=
  Nat.mul (Nat.succ (nat_lit 12799)) ec47247_6950_1_471

@[reducible] noncomputable def ec47247_6950_1_508 :
    Nat :=
  Nat.mul (Nat.succ (nat_lit 65535)) ec47247_6950_1_469

@[reducible] noncomputable def ec47247_6950_1_509 :
    Nat :=
  Nat.mul (Nat.succ (nat_lit 5)) ec47247_6950_1_479

@[reducible] noncomputable def ec47247_6950_1_520 :
    Nat :=
  ec47247_6950_1_385 ec47247_6950_1_321

@[reducible] noncomputable def ec47247_6950_1_521 :
    Nat :=
  Nat.add ec47247_6950_1_302 ec47247_6950_1_367

@[reducible] noncomputable def ec47247_6950_1_523 :
    Nat :=
  Nat.add ec47247_6950_1_373 ec47247_6950_1_322

@[reducible] noncomputable def ec47247_6950_1_524 :
    Nat :=
  ec47247_6950_1_20 ec47247_6950_1_491

@[reducible] noncomputable def ec47247_6950_1_525 :
    Nat :=
  ec47247_6950_1_32 ec47247_6950_1_492

@[reducible] noncomputable def ec47247_6950_1_526 :
    Nat :=
  ec47247_6950_1_16 ec47247_6950_1_501

@[reducible] noncomputable def ec47247_6950_1_529 :
    Nat :=
  ec47247_6950_1_385 ec47247_6950_1_354

@[reducible] noncomputable def ec47247_6950_1_531 :
    Nat :=
  Nat.add ec47247_6950_1_324 ec47247_6950_1_389

@[reducible] noncomputable def ec47247_6950_1_535 :
    Nat :=
  ec47247_6950_1_384 ec47247_6950_1_354

@[reducible] noncomputable def ec47247_6950_1_538 :
    Nat :=
  Nat.add ec47247_6950_1_364 ec47247_6950_1_369

@[reducible] noncomputable def ec47247_6950_1_539 :
    Nat :=
  ec47247_6950_1_21 ec47247_6950_1_523

@[reducible] noncomputable def ec47247_6950_1_542 :
    Nat :=
  ec47247_6950_1_1 ec47247_6950_1_521

@[reducible] noncomputable def ec47247_6950_1_553 :
    Nat :=
  Nat.add ec47247_6950_1_376 ec47247_6950_1_375

@[reducible] noncomputable def ec47247_6950_1_555 :
    Nat :=
  Nat.add ec47247_6950_1_362 ec47247_6950_1_393

@[reducible] noncomputable def ec47247_6950_1_556 :
    Nat :=
  ec47247_6950_1_20 ec47247_6950_1_531

@[reducible] noncomputable def ec47247_6950_1_558 :
    Nat :=
  Nat.mul (Nat.succ (nat_lit 38399)) ec47247_6950_1_538

@[reducible] noncomputable def ec47247_6950_1_570 :
    Nat :=
  ec47247_6950_1_16 ec47247_6950_1_555

@[reducible] noncomputable def ec47247_6950_1_573 :
    Nat :=
  Nat.add ec47247_6950_1_361 ec47247_6950_1_428

theorem ec47247_6950_1_579 :
    ∀ (d : Nat) (x : Real) (t : OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 7428) d), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 7428) ec47247_6950_1_123 ec47247_6950_1_514 (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 7428) d) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 7428) d x t) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 7428) ec47247_6950_1_123 ec47247_6950_1_514) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg x) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.neg ec47247_6950_1_123 d) :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.atomM (nat_lit 7428) ec47247_6950_1_123 ec47247_6950_1_514

theorem ec47247_6950_1_580 :
    ∀ (d : Nat) (x : Real) (t : OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 7428) d), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 7428) ec47247_6950_1_123 ec47247_6950_1_514 (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 7428) d) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 7428) d x t) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 7428) ec47247_6950_1_123 ec47247_6950_1_514) x (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.pos ec47247_6950_1_123 d) :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.atomP (nat_lit 7428) ec47247_6950_1_123 ec47247_6950_1_514

theorem ec47247_6950_1_581 :
    ∀ (d : Nat) (x : Real) (t : OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 7428) d), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 7428) ec47247_6950_1_123 ec47247_6950_1_514 (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 7428) d) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 7428) d x t) → @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 7428) ec47247_6950_1_123 ec47247_6950_1_514 d t :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.tail (nat_lit 7428) ec47247_6950_1_123 ec47247_6950_1_514

theorem ec47247_6950_1_582 :
    ∀ (d : Nat) (x : Real) (t : OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 850232) d), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 850232) ec47247_6950_1_116 ec47247_6950_1_511 (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 850232) d) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 850232) d x t) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 850232) ec47247_6950_1_116 ec47247_6950_1_511) x (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.pos ec47247_6950_1_116 d) :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.atomP (nat_lit 850232) ec47247_6950_1_116 ec47247_6950_1_511

theorem ec47247_6950_1_583 :
    @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 7428) ec47247_6950_1_123 ec47247_6950_1_514 ec47247_6950_1_123 ec47247_6950_1_514 :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.full (nat_lit 7428) ec47247_6950_1_123 ec47247_6950_1_514

theorem ec47247_6950_1_585 :
    ∀ (d : Nat) (x : Real) (t : OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 850232) d), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 850232) ec47247_6950_1_116 ec47247_6950_1_511 (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 850232) d) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 850232) d x t) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 850232) ec47247_6950_1_116 ec47247_6950_1_511) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg x) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.neg ec47247_6950_1_116 d) :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.atomM (nat_lit 850232) ec47247_6950_1_116 ec47247_6950_1_511

theorem ec47247_6950_1_586 :
    ∀ (d : Nat) (x : Real) (t : OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 850232) d), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 850232) ec47247_6950_1_116 ec47247_6950_1_511 (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 850232) d) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 850232) d x t) → @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 850232) ec47247_6950_1_116 ec47247_6950_1_511 d t :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.tail (nat_lit 850232) ec47247_6950_1_116 ec47247_6950_1_511

theorem ec47247_6950_1_587 :
    @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 850232) ec47247_6950_1_116 ec47247_6950_1_511 ec47247_6950_1_116 ec47247_6950_1_511 :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.full (nat_lit 850232) ec47247_6950_1_116 ec47247_6950_1_511

theorem ec47247_6950_1_590 :
    ∀ (x : Real) (k n : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word ec47247_6950_1_578 (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg x) k → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word ec47247_6950_1_578 (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale n x)) (Nat.mul n k) :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.scaleM ec47247_6950_1_578

theorem ec47247_6950_1_591 :
    ∀ (k : Nat) (s : Bool) (n : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass ec47247_6950_1_584 k s → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass ec47247_6950_1_584 (Nat.mul (Nat.succ n) k) s :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.mul ec47247_6950_1_584

theorem ec47247_6950_1_592 :
    ∀ (x : Real) (k n : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word ec47247_6950_1_584 (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg x) k → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word ec47247_6950_1_584 (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale n x)) (Nat.mul n k) :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.scaleM ec47247_6950_1_584

theorem ec47247_6950_1_593 :
    ∀ (x : Real) (k n : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word ec47247_6950_1_584 x k → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word ec47247_6950_1_584 (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale n x) (Nat.mul n k) :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.scaleP ec47247_6950_1_584

@[reducible] noncomputable def ec47247_6950_1_597 :
    Nat :=
  ec47247_6950_1_1 ec47247_6950_1_573

theorem ec47247_6950_1_600 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (d : Nat) (x : Real) (t : OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 1056212) d), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 1056212) ec47247_6950_1_127 (ec47247_6950_1_545 P) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 1056212) d) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 1056212) d x t) → @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 1056212) ec47247_6950_1_127 (ec47247_6950_1_545 P) d t :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) ↦ ec47247_6950_1_186 (ec47247_6950_1_545 P)

theorem ec47247_6950_1_603 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (d : Nat) (x : Real) (t : OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 1056212) d), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 1056212) ec47247_6950_1_127 (ec47247_6950_1_545 P) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 1056212) d) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 1056212) d x t) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 1056212) ec47247_6950_1_127 (ec47247_6950_1_545 P)) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg x) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.neg ec47247_6950_1_127 d) :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) ↦ ec47247_6950_1_179 (ec47247_6950_1_545 P)

theorem ec47247_6950_1_604 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (d : Nat) (x : Real) (t : OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 1056212) d), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 1056212) ec47247_6950_1_127 (ec47247_6950_1_545 P) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 1056212) d) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 1056212) d x t) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 1056212) ec47247_6950_1_127 (ec47247_6950_1_545 P)) x (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.pos ec47247_6950_1_127 d) :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) ↦ ec47247_6950_1_176 (ec47247_6950_1_545 P)

theorem ec47247_6950_1_605 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 1056212) ec47247_6950_1_127 (ec47247_6950_1_545 P) ec47247_6950_1_127 (ec47247_6950_1_545 P) :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) ↦ ec47247_6950_1_188 (ec47247_6950_1_545 P)

theorem ec47247_6950_1_607 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (d : Nat) (x : Real) (t : OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 16124) d), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 16124) ec47247_6950_1_134 (ec47247_6950_1_551 P) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 16124) d) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 16124) d x t) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 16124) ec47247_6950_1_134 (ec47247_6950_1_551 P)) x (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.pos ec47247_6950_1_134 d) :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) ↦ ec47247_6950_1_175 (ec47247_6950_1_551 P)

theorem ec47247_6950_1_608 :
    @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 680) ec47247_6950_1_77 ec47247_6950_1_562 ec47247_6950_1_77 ec47247_6950_1_562 :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.full (nat_lit 680) ec47247_6950_1_77 ec47247_6950_1_562

theorem ec47247_6950_1_610 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (d : Nat) (x : Real) (t : OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 16124) d), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 16124) ec47247_6950_1_134 (ec47247_6950_1_551 P) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 16124) d) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 16124) d x t) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 16124) ec47247_6950_1_134 (ec47247_6950_1_551 P)) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg x) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.neg ec47247_6950_1_134 d) :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) ↦ ec47247_6950_1_194 (ec47247_6950_1_551 P)

theorem ec47247_6950_1_612 :
    ∀ (d : Nat) (x : Real) (t : OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 680) d), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 680) ec47247_6950_1_77 ec47247_6950_1_562 (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 680) d) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 680) d x t) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 680) ec47247_6950_1_77 ec47247_6950_1_562) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg x) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.neg ec47247_6950_1_77 d) :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.atomM (nat_lit 680) ec47247_6950_1_77 ec47247_6950_1_562

theorem ec47247_6950_1_615 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (d : Nat) (x : Real) (t : OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 16124) d), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 16124) ec47247_6950_1_134 (ec47247_6950_1_551 P) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 16124) d) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 16124) d x t) → @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 16124) ec47247_6950_1_134 (ec47247_6950_1_551 P) d t :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) ↦ ec47247_6950_1_209 (ec47247_6950_1_551 P)

theorem ec47247_6950_1_616 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 16124) ec47247_6950_1_134 (ec47247_6950_1_551 P) ec47247_6950_1_134 (ec47247_6950_1_551 P) :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) ↦ ec47247_6950_1_183 (ec47247_6950_1_551 P)

theorem ec47247_6950_1_617 :
    ∀ (d : Nat) (x : Real) (t : OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 680) d), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 680) ec47247_6950_1_77 ec47247_6950_1_562 (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 680) d) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 680) d x t) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 680) ec47247_6950_1_77 ec47247_6950_1_562) x (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.pos ec47247_6950_1_77 d) :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.atomP (nat_lit 680) ec47247_6950_1_77 ec47247_6950_1_562

theorem ec47247_6950_1_618 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (x : Real) (k n : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec47247_6950_1_601 P) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg x) k → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec47247_6950_1_601 P) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale n x)) (Nat.mul n k) :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.scaleM (ec47247_6950_1_601 P)

theorem ec47247_6950_1_619 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (x : Real) (k n : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec47247_6950_1_601 P) x k → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec47247_6950_1_601 P) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale n x) (Nat.mul n k) :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.scaleP (ec47247_6950_1_601 P)

theorem ec47247_6950_1_620 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (x : Real) (k n : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec47247_6950_1_614 P) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg x) k → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec47247_6950_1_614 P) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale n x)) (Nat.mul n k) :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.scaleM (ec47247_6950_1_614 P)

theorem ec47247_6950_1_621 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (x : Real) (k n : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec47247_6950_1_614 P) x k → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec47247_6950_1_614 P) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale n x) (Nat.mul n k) :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.scaleP (ec47247_6950_1_614 P)

@[reducible] noncomputable def ec47247_6950_1_623 :
    Nat :=
  Nat.add ec47247_6950_1_430 ec47247_6950_1_409

theorem ec47247_6950_1_624 :
    ∀ (x : Real) (k n : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word ec47247_6950_1_613 (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg x) k → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word ec47247_6950_1_613 (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale n x)) (Nat.mul n k) :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.scaleM ec47247_6950_1_613

theorem ec47247_6950_1_625 :
    ∀ (x : Real) (k n : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word ec47247_6950_1_613 x k → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word ec47247_6950_1_613 (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale n x) (Nat.mul n k) :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.scaleP ec47247_6950_1_613

@[reducible] noncomputable def ec47247_6950_1_628 :
    Nat :=
  Nat.add ec47247_6950_1_553 ec47247_6950_1_289

@[reducible] noncomputable def ec47247_6950_1_629 :
    Nat :=
  Nat.add ec47247_6950_1_412 ec47247_6950_1_460

@[reducible] noncomputable def ec47247_6950_1_630 :
    Nat :=
  Nat.add ec47247_6950_1_496 ec47247_6950_1_380

theorem ec47247_6950_1_635 :
    ∀ (d : Nat) (x : Real) (t : OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 4000004) d), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 4000004) ec47247_6950_1_55 ec47247_6950_1_594 (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 4000004) d) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 4000004) d x t) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 4000004) ec47247_6950_1_55 ec47247_6950_1_594) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg x) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.neg ec47247_6950_1_55 d) :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.atomM (nat_lit 4000004) ec47247_6950_1_55 ec47247_6950_1_594

@[reducible] noncomputable def ec47247_6950_1_636 :
    Nat :=
  ec47247_6950_1_9 ec47247_6950_1_623

theorem ec47247_6950_1_637 :
    @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 4000004) ec47247_6950_1_55 ec47247_6950_1_594 ec47247_6950_1_55 ec47247_6950_1_594 :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.full (nat_lit 4000004) ec47247_6950_1_55 ec47247_6950_1_594

theorem ec47247_6950_1_638 :
    ∀ (d : Nat) (x : Real) (t : OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 4000004) d), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 4000004) ec47247_6950_1_55 ec47247_6950_1_594 (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 4000004) d) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 4000004) d x t) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 4000004) ec47247_6950_1_55 ec47247_6950_1_594) x (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.pos ec47247_6950_1_55 d) :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.atomP (nat_lit 4000004) ec47247_6950_1_55 ec47247_6950_1_594

@[reducible] noncomputable def ec47247_6950_1_641 :
    Nat :=
  Nat.add ec47247_6950_1_413 ec47247_6950_1_473

@[reducible] noncomputable def ec47247_6950_1_647 :
    Nat :=
  ec47247_6950_1_21 ec47247_6950_1_630

@[reducible] noncomputable def ec47247_6950_1_648 :
    Nat :=
  Nat.mul (Nat.succ (nat_lit 639999)) ec47247_6950_1_628

@[reducible] noncomputable def ec47247_6950_1_650 :
    Nat :=
  ec47247_6950_1_9 ec47247_6950_1_629

@[reducible] noncomputable def ec47247_6950_1_657 :
    Nat :=
  ec47247_6950_1_17 ec47247_6950_1_641

@[reducible] noncomputable def ec47247_6950_1_659 :
    Nat :=
  Nat.add ec47247_6950_1_494 ec47247_6950_1_437

@[reducible] noncomputable def ec47247_6950_1_660 :
    Nat :=
  Nat.add ec47247_6950_1_383 ec47247_6950_1_539

@[reducible] noncomputable def ec47247_6950_1_661 :
    Nat :=
  Nat.add ec47247_6950_1_556 ec47247_6950_1_365

@[reducible] noncomputable def ec47247_6950_1_662 :
    Nat :=
  Nat.add ec47247_6950_1_456 ec47247_6950_1_478

theorem ec47247_6950_1_665 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (s t : Bool), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec47247_6950_1_448 P) ec47247_6950_1_273 s → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec47247_6950_1_448 P) ec47247_6950_1_379 t → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec47247_6950_1_448 P) (Nat.add ec47247_6950_1_273 ec47247_6950_1_379) (Bool.or s t) :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.sum (ec47247_6950_1_448 P) ec47247_6950_1_273 ec47247_6950_1_379

@[reducible] noncomputable def ec47247_6950_1_668 :
    Nat :=
  Nat.add ec47247_6950_1_451 ec47247_6950_1_490

theorem ec47247_6950_1_670 :
    ∀ (d : Nat) (x : Real) (t : OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 55670000) d), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 55670000) ec47247_6950_1_199 ec47247_6950_1_609 (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 55670000) d) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 55670000) d x t) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 55670000) ec47247_6950_1_199 ec47247_6950_1_609) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg x) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.neg ec47247_6950_1_199 d) :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.atomM (nat_lit 55670000) ec47247_6950_1_199 ec47247_6950_1_609

theorem ec47247_6950_1_671 :
    ∀ (d : Nat) (x : Real) (t : OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 55670000) d), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 55670000) ec47247_6950_1_199 ec47247_6950_1_609 (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 55670000) d) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 55670000) d x t) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 55670000) ec47247_6950_1_199 ec47247_6950_1_609) x (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.pos ec47247_6950_1_199 d) :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.atomP (nat_lit 55670000) ec47247_6950_1_199 ec47247_6950_1_609

theorem ec47247_6950_1_672 :
    @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 55670000) ec47247_6950_1_199 ec47247_6950_1_609 ec47247_6950_1_199 ec47247_6950_1_609 :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.full (nat_lit 55670000) ec47247_6950_1_199 ec47247_6950_1_609

theorem ec47247_6950_1_675 :
    ∀ (d : Nat) (x : Real) (t : OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 55670000) d), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 55670000) ec47247_6950_1_199 ec47247_6950_1_609 (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 55670000) d) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 55670000) d x t) → @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 55670000) ec47247_6950_1_199 ec47247_6950_1_609 d t :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.tail (nat_lit 55670000) ec47247_6950_1_199 ec47247_6950_1_609

theorem ec47247_6950_1_676 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (d : Nat) (x : Real) (t : OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 24) d), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 24) ec47247_6950_1_64 (ec47247_6950_1_645 P) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 24) d) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 24) d x t) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 24) ec47247_6950_1_64 (ec47247_6950_1_645 P)) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg x) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.neg ec47247_6950_1_64 d) :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.atomM (nat_lit 24) ec47247_6950_1_64 (ec47247_6950_1_645 P)

@[reducible] noncomputable def ec47247_6950_1_677 :
    Nat :=
  Nat.add ec47247_6950_1_470 ec47247_6950_1_489

theorem ec47247_6950_1_679 :
    ∀ (x y : Real) (k l : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word ec47247_6950_1_674 (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg x) k → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word ec47247_6950_1_674 y l → @LT.lt.{0} Real Real.instLT x y → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass ec47247_6950_1_674 (Nat.add k l) Bool.true :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.ofLT ec47247_6950_1_674

theorem ec47247_6950_1_680 :
    ∀ (k : Nat) (s : Bool) (n : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass ec47247_6950_1_674 k s → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass ec47247_6950_1_674 (Nat.mul (Nat.succ n) k) s :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.mul ec47247_6950_1_674

@[reducible] noncomputable def ec47247_6950_1_682 :
    Nat :=
  ec47247_6950_1_9 ec47247_6950_1_659

theorem ec47247_6950_1_683 :
    ∀ (k l : Nat) (s t : Bool), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass ec47247_6950_1_674 k s → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass ec47247_6950_1_674 l t → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass ec47247_6950_1_674 (Nat.add k l) (Bool.or s t) :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.sum ec47247_6950_1_674

theorem ec47247_6950_1_684 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (d : Nat) (x : Real) (t : OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 24) d), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 24) ec47247_6950_1_64 (ec47247_6950_1_645 P) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 24) d) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 24) d x t) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 24) ec47247_6950_1_64 (ec47247_6950_1_645 P)) x (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.pos ec47247_6950_1_64 d) :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.atomP (nat_lit 24) ec47247_6950_1_64 (ec47247_6950_1_645 P)

theorem ec47247_6950_1_685 :
    ∀ (x : Real) (k n : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word ec47247_6950_1_674 (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg x) k → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word ec47247_6950_1_674 (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale n x)) (Nat.mul n k) :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.scaleM ec47247_6950_1_674

theorem ec47247_6950_1_686 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 24) ec47247_6950_1_64 (ec47247_6950_1_645 P) ec47247_6950_1_64 (ec47247_6950_1_645 P) :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.full (nat_lit 24) ec47247_6950_1_64 (ec47247_6950_1_645 P)

@[reducible] noncomputable def ec47247_6950_1_687 :
    Nat :=
  ec47247_6950_1_9 ec47247_6950_1_662

theorem ec47247_6950_1_688 :
    ∀ (x : Real) (k n : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word ec47247_6950_1_674 x k → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word ec47247_6950_1_674 (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale n x) (Nat.mul n k) :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.scaleP ec47247_6950_1_674

theorem ec47247_6950_1_689 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (d : Nat) (x : Real) (t : OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 1076416004) d), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 1076416004) ec47247_6950_1_52 (ec47247_6950_1_651 P) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 1076416004) d) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 1076416004) d x t) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 1076416004) ec47247_6950_1_52 (ec47247_6950_1_651 P)) x (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.pos ec47247_6950_1_52 d) :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.atomP (nat_lit 1076416004) ec47247_6950_1_52 (ec47247_6950_1_651 P)

theorem ec47247_6950_1_692 :
    @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 50700) ec47247_6950_1_118 ec47247_6950_1_640 ec47247_6950_1_118 ec47247_6950_1_640 :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.full (nat_lit 50700) ec47247_6950_1_118 ec47247_6950_1_640

theorem ec47247_6950_1_693 :
    ∀ (d : Nat) (x : Real) (t : OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 1076) d), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 1076) ec47247_6950_1_128 ec47247_6950_1_639 (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 1076) d) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 1076) d x t) → @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 1076) ec47247_6950_1_128 ec47247_6950_1_639 d t :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.tail (nat_lit 1076) ec47247_6950_1_128 ec47247_6950_1_639

theorem ec47247_6950_1_695 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 1076416004) ec47247_6950_1_52 (ec47247_6950_1_651 P) ec47247_6950_1_52 (ec47247_6950_1_651 P) :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.full (nat_lit 1076416004) ec47247_6950_1_52 (ec47247_6950_1_651 P)

theorem ec47247_6950_1_696 :
    ∀ (d : Nat) (x : Real) (t : OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 50700) d), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 50700) ec47247_6950_1_118 ec47247_6950_1_640 (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 50700) d) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 50700) d x t) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 50700) ec47247_6950_1_118 ec47247_6950_1_640) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg x) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.neg ec47247_6950_1_118 d) :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.atomM (nat_lit 50700) ec47247_6950_1_118 ec47247_6950_1_640

theorem ec47247_6950_1_697 :
    @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 503944) ec47247_6950_1_121 ec47247_6950_1_633 ec47247_6950_1_121 ec47247_6950_1_633 :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.full (nat_lit 503944) ec47247_6950_1_121 ec47247_6950_1_633

theorem ec47247_6950_1_698 :
    ∀ (d : Nat) (x : Real) (t : OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 1076) d), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 1076) ec47247_6950_1_128 ec47247_6950_1_639 (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 1076) d) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 1076) d x t) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 1076) ec47247_6950_1_128 ec47247_6950_1_639) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg x) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.neg ec47247_6950_1_128 d) :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.atomM (nat_lit 1076) ec47247_6950_1_128 ec47247_6950_1_639

theorem ec47247_6950_1_699 :
    ∀ (d : Nat) (x : Real) (t : OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 503944) d), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 503944) ec47247_6950_1_121 ec47247_6950_1_633 (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 503944) d) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 503944) d x t) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 503944) ec47247_6950_1_121 ec47247_6950_1_633) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg x) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.neg ec47247_6950_1_121 d) :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.atomM (nat_lit 503944) ec47247_6950_1_121 ec47247_6950_1_633

theorem ec47247_6950_1_702 :
    ∀ (d : Nat) (x : Real) (t : OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 50700) d), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 50700) ec47247_6950_1_118 ec47247_6950_1_640 (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 50700) d) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 50700) d x t) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 50700) ec47247_6950_1_118 ec47247_6950_1_640) x (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.pos ec47247_6950_1_118 d) :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.atomP (nat_lit 50700) ec47247_6950_1_118 ec47247_6950_1_640

theorem ec47247_6950_1_703 :
    ∀ (d : Nat) (x : Real) (t : OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 50700) d), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 50700) ec47247_6950_1_118 ec47247_6950_1_640 (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 50700) d) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 50700) d x t) → @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 50700) ec47247_6950_1_118 ec47247_6950_1_640 d t :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.tail (nat_lit 50700) ec47247_6950_1_118 ec47247_6950_1_640

theorem ec47247_6950_1_704 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (d : Nat) (x : Real) (t : OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 1076416004) d), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 1076416004) ec47247_6950_1_52 (ec47247_6950_1_651 P) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 1076416004) d) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 1076416004) d x t) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 1076416004) ec47247_6950_1_52 (ec47247_6950_1_651 P)) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg x) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.neg ec47247_6950_1_52 d) :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.atomM (nat_lit 1076416004) ec47247_6950_1_52 (ec47247_6950_1_651 P)

theorem ec47247_6950_1_705 :
    ∀ (d : Nat) (x : Real) (t : OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 503944) d), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 503944) ec47247_6950_1_121 ec47247_6950_1_633 (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 503944) d) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 503944) d x t) → @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 503944) ec47247_6950_1_121 ec47247_6950_1_633 d t :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.tail (nat_lit 503944) ec47247_6950_1_121 ec47247_6950_1_633

theorem ec47247_6950_1_706 :
    ∀ (d : Nat) (x : Real) (t : OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 1076) d), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 1076) ec47247_6950_1_128 ec47247_6950_1_639 (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 1076) d) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 1076) d x t) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 1076) ec47247_6950_1_128 ec47247_6950_1_639) x (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.pos ec47247_6950_1_128 d) :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.atomP (nat_lit 1076) ec47247_6950_1_128 ec47247_6950_1_639

theorem ec47247_6950_1_707 :
    ∀ (d : Nat) (x : Real) (t : OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 503944) d), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 503944) ec47247_6950_1_121 ec47247_6950_1_633 (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 503944) d) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 503944) d x t) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 503944) ec47247_6950_1_121 ec47247_6950_1_633) x (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.pos ec47247_6950_1_121 d) :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.atomP (nat_lit 503944) ec47247_6950_1_121 ec47247_6950_1_633

theorem ec47247_6950_1_708 :
    @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 1076) ec47247_6950_1_128 ec47247_6950_1_639 ec47247_6950_1_128 ec47247_6950_1_639 :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.full (nat_lit 1076) ec47247_6950_1_128 ec47247_6950_1_639

theorem ec47247_6950_1_709 :
    ∀ (x : Real) (k n : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word ec47247_6950_1_700 (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg x) k → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word ec47247_6950_1_700 (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale n x)) (Nat.mul n k) :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.scaleM ec47247_6950_1_700

theorem ec47247_6950_1_711 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (d : Nat) (x : Real) (t : OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 1056212) d), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 1056212) ec47247_6950_1_127 (ec47247_6950_1_643 P) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 1056212) d) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 1056212) d x t) → @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 1056212) ec47247_6950_1_127 (ec47247_6950_1_643 P) d t :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) ↦ ec47247_6950_1_186 (ec47247_6950_1_643 P)

theorem ec47247_6950_1_712 :
    ∀ (x : Real) (k n : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word ec47247_6950_1_701 x k → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word ec47247_6950_1_701 (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale n x) (Nat.mul n k) :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.scaleP ec47247_6950_1_701

theorem ec47247_6950_1_713 :
    ∀ (x : Real) (k n : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word ec47247_6950_1_700 x k → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word ec47247_6950_1_700 (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale n x) (Nat.mul n k) :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.scaleP ec47247_6950_1_700

theorem ec47247_6950_1_714 :
    ∀ (k : Nat) (s : Bool) (n : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass ec47247_6950_1_690 k s → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass ec47247_6950_1_690 (Nat.mul (Nat.succ n) k) s :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.mul ec47247_6950_1_690

theorem ec47247_6950_1_715 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (d : Nat) (x : Real) (t : OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 1056212) d), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 1056212) ec47247_6950_1_127 (ec47247_6950_1_643 P) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 1056212) d) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 1056212) d x t) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 1056212) ec47247_6950_1_127 (ec47247_6950_1_643 P)) x (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.pos ec47247_6950_1_127 d) :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) ↦ ec47247_6950_1_176 (ec47247_6950_1_643 P)

theorem ec47247_6950_1_716 :
    ∀ (x : Real) (k n : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word ec47247_6950_1_690 x k → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word ec47247_6950_1_690 (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale n x) (Nat.mul n k) :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.scaleP ec47247_6950_1_690

theorem ec47247_6950_1_718 :
    ∀ (x : Real) (k n : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word ec47247_6950_1_701 (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg x) k → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word ec47247_6950_1_701 (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale n x)) (Nat.mul n k) :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.scaleM ec47247_6950_1_701

theorem ec47247_6950_1_719 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (x y : Real) (k l : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec47247_6950_1_691 P) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg x) k → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec47247_6950_1_691 P) y l → @LT.lt.{0} Real Real.instLT x y → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec47247_6950_1_691 P) (Nat.add k l) Bool.true :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.ofLT (ec47247_6950_1_691 P)

theorem ec47247_6950_1_720 :
    ∀ (x : Real) (k n : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word ec47247_6950_1_690 (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg x) k → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word ec47247_6950_1_690 (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale n x)) (Nat.mul n k) :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.scaleM ec47247_6950_1_690

theorem ec47247_6950_1_721 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 1056212) ec47247_6950_1_127 (ec47247_6950_1_643 P) ec47247_6950_1_127 (ec47247_6950_1_643 P) :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) ↦ ec47247_6950_1_188 (ec47247_6950_1_643 P)

theorem ec47247_6950_1_723 :
    ∀ (k : Nat) (s : Bool) (n : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass ec47247_6950_1_700 k s → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass ec47247_6950_1_700 (Nat.mul (Nat.succ n) k) s :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.mul ec47247_6950_1_700

theorem ec47247_6950_1_724 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (d : Nat) (x : Real) (t : OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 1056212) d), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 1056212) ec47247_6950_1_127 (ec47247_6950_1_643 P) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 1056212) d) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 1056212) d x t) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 1056212) ec47247_6950_1_127 (ec47247_6950_1_643 P)) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg x) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.neg ec47247_6950_1_127 d) :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) ↦ ec47247_6950_1_179 (ec47247_6950_1_643 P)

theorem ec47247_6950_1_725 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (x : Real) (k n : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec47247_6950_1_717 P) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg x) k → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec47247_6950_1_717 P) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale n x)) (Nat.mul n k) :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.scaleM (ec47247_6950_1_717 P)

theorem ec47247_6950_1_727 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 4531024) ec47247_6950_1_108 (ec47247_6950_1_646 P) ec47247_6950_1_108 (ec47247_6950_1_646 P) :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.full (nat_lit 4531024) ec47247_6950_1_108 (ec47247_6950_1_646 P)

theorem ec47247_6950_1_729 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (d : Nat) (x : Real) (t : OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 4531024) d), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 4531024) ec47247_6950_1_108 (ec47247_6950_1_646 P) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 4531024) d) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 4531024) d x t) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 4531024) ec47247_6950_1_108 (ec47247_6950_1_646 P)) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg x) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.neg ec47247_6950_1_108 d) :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.atomM (nat_lit 4531024) ec47247_6950_1_108 (ec47247_6950_1_646 P)

theorem ec47247_6950_1_730 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (d : Nat) (x : Real) (t : OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 4531024) d), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 4531024) ec47247_6950_1_108 (ec47247_6950_1_646 P) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 4531024) d) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 4531024) d x t) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 4531024) ec47247_6950_1_108 (ec47247_6950_1_646 P)) x (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.pos ec47247_6950_1_108 d) :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.atomP (nat_lit 4531024) ec47247_6950_1_108 (ec47247_6950_1_646 P)

theorem ec47247_6950_1_731 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (d : Nat) (x : Real) (t : OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 4531024) d), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 4531024) ec47247_6950_1_108 (ec47247_6950_1_646 P) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 4531024) d) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 4531024) d x t) → @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 4531024) ec47247_6950_1_108 (ec47247_6950_1_646 P) d t :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.tail (nat_lit 4531024) ec47247_6950_1_108 (ec47247_6950_1_646 P)

theorem ec47247_6950_1_732 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (x : Real) (k n : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec47247_6950_1_717 P) x k → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec47247_6950_1_717 P) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale n x) (Nat.mul n k) :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.scaleP (ec47247_6950_1_717 P)

theorem ec47247_6950_1_733 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (x : Real) (k n : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec47247_6950_1_728 P) x k → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec47247_6950_1_728 P) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale n x) (Nat.mul n k) :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.scaleP (ec47247_6950_1_728 P)

theorem ec47247_6950_1_734 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (k : Nat) (s : Bool) (n : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec47247_6950_1_728 P) k s → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec47247_6950_1_728 P) (Nat.mul (Nat.succ n) k) s :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.mul (ec47247_6950_1_728 P)

theorem ec47247_6950_1_735 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (x : Real) (k n : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec47247_6950_1_728 P) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg x) k → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec47247_6950_1_728 P) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale n x)) (Nat.mul n k) :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.scaleM (ec47247_6950_1_728 P)

theorem ec47247_6950_1_739 :
    ∀ (d : Nat) (x : Real) (t : OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 16124) d), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 16124) ec47247_6950_1_134 ec47247_6950_1_666 (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 16124) d) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 16124) d x t) → @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 16124) ec47247_6950_1_134 ec47247_6950_1_666 d t :=
  ec47247_6950_1_209 ec47247_6950_1_666

theorem ec47247_6950_1_740 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 8) ec47247_6950_1_67 (ec47247_6950_1_377 P)) (OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters.X P) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.pos ec47247_6950_1_67 ec47247_6950_1_15) :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) ↦ ec47247_6950_1_442 P ec47247_6950_1_15 (OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters.X P) (ec47247_6950_1_226 P) (ec47247_6950_1_446 P)

theorem ec47247_6950_1_741 :
    ∀ (d : Nat) (x : Real) (t : OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 16124) d), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 16124) ec47247_6950_1_134 ec47247_6950_1_666 (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 16124) d) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 16124) d x t) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 16124) ec47247_6950_1_134 ec47247_6950_1_666) x (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.pos ec47247_6950_1_134 d) :=
  ec47247_6950_1_175 ec47247_6950_1_666

theorem ec47247_6950_1_742 :
    ∀ (d : Nat) (x : Real) (t : OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 16124) d), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 16124) ec47247_6950_1_134 ec47247_6950_1_666 (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 16124) d) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 16124) d x t) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 16124) ec47247_6950_1_134 ec47247_6950_1_666) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg x) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.neg ec47247_6950_1_134 d) :=
  ec47247_6950_1_194 ec47247_6950_1_666

@[reducible] noncomputable def ec47247_6950_1_743 :
    Nat :=
  Nat.add ec47247_6950_1_497 ec47247_6950_1_535

theorem ec47247_6950_1_745 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 8) ec47247_6950_1_67 (ec47247_6950_1_377 P) ec47247_6950_1_15 (ec47247_6950_1_226 P) :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.tail (nat_lit 8) ec47247_6950_1_67 (ec47247_6950_1_377 P) ec47247_6950_1_15 (OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters.X P) (ec47247_6950_1_226 P) (ec47247_6950_1_446 P)

theorem ec47247_6950_1_746 :
    @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 16124) ec47247_6950_1_134 ec47247_6950_1_666 ec47247_6950_1_134 ec47247_6950_1_666 :=
  ec47247_6950_1_183 ec47247_6950_1_666

theorem ec47247_6950_1_747 :
    ∀ (x : Real) (k n : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word ec47247_6950_1_744 (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg x) k → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word ec47247_6950_1_744 (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale n x)) (Nat.mul n k) :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.scaleM ec47247_6950_1_744

theorem ec47247_6950_1_749 :
    ∀ (x : Real) (k n : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word ec47247_6950_1_744 x k → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word ec47247_6950_1_744 (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale n x) (Nat.mul n k) :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.scaleP ec47247_6950_1_744

@[reducible] noncomputable def ec47247_6950_1_751 :
    Nat :=
  Nat.add ec47247_6950_1_529 ec47247_6950_1_520

theorem ec47247_6950_1_753 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (d : Nat) (x : Real) (t : OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 16124) d), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 16124) ec47247_6950_1_134 (ec47247_6950_1_694 P) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 16124) d) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 16124) d x t) → @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 16124) ec47247_6950_1_134 (ec47247_6950_1_694 P) d t :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) ↦ ec47247_6950_1_209 (ec47247_6950_1_694 P)

theorem ec47247_6950_1_754 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (d : Nat) (x : Real) (t : OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 16124) d), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 16124) ec47247_6950_1_134 (ec47247_6950_1_694 P) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 16124) d) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 16124) d x t) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 16124) ec47247_6950_1_134 (ec47247_6950_1_694 P)) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg x) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.neg ec47247_6950_1_134 d) :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) ↦ ec47247_6950_1_194 (ec47247_6950_1_694 P)

theorem ec47247_6950_1_756 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (d : Nat) (x : Real) (t : OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 16124) d), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 16124) ec47247_6950_1_134 (ec47247_6950_1_694 P) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 16124) d) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 16124) d x t) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 16124) ec47247_6950_1_134 (ec47247_6950_1_694 P)) x (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.pos ec47247_6950_1_134 d) :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) ↦ ec47247_6950_1_175 (ec47247_6950_1_694 P)

theorem ec47247_6950_1_757 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 16124) ec47247_6950_1_134 (ec47247_6950_1_694 P) ec47247_6950_1_134 (ec47247_6950_1_694 P) :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) ↦ ec47247_6950_1_183 (ec47247_6950_1_694 P)

theorem ec47247_6950_1_758 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (x : Real) (k n : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec47247_6950_1_755 P) x k → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec47247_6950_1_755 P) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale n x) (Nat.mul n k) :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.scaleP (ec47247_6950_1_755 P)

theorem ec47247_6950_1_760 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (x : Real) (k n : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec47247_6950_1_755 P) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg x) k → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec47247_6950_1_755 P) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale n x)) (Nat.mul n k) :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.scaleM (ec47247_6950_1_755 P)

@[reducible] noncomputable def ec47247_6950_1_767 :
    Nat :=
  Nat.add ec47247_6950_1_447 ec47247_6950_1_636

theorem ec47247_6950_1_771 :
    ∀ (n : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word ec47247_6950_1_674 (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg ec47247_6950_1_102) ec47247_6950_1_311 → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word ec47247_6950_1_674 (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale n ec47247_6950_1_102)) (Nat.mul n ec47247_6950_1_311) :=
  ec47247_6950_1_685 ec47247_6950_1_102 ec47247_6950_1_311

@[reducible] noncomputable def ec47247_6950_1_777 :
    Nat :=
  Nat.add ec47247_6950_1_525 ec47247_6950_1_647

@[reducible] noncomputable def ec47247_6950_1_779 :
    Nat :=
  Nat.add ec47247_6950_1_570 ec47247_6950_1_648

theorem ec47247_6950_1_781 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (d : Nat) (x : Real) (t : OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 540911616) d), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 540911616) ec47247_6950_1_210 (ec47247_6950_1_776 P) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 540911616) d) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 540911616) d x t) → @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 540911616) ec47247_6950_1_210 (ec47247_6950_1_776 P) d t :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.tail (nat_lit 540911616) ec47247_6950_1_210 (ec47247_6950_1_776 P)

theorem ec47247_6950_1_783 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (d : Nat) (x : Real) (t : OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 540911616) d), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 540911616) ec47247_6950_1_210 (ec47247_6950_1_776 P) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 540911616) d) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 540911616) d x t) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 540911616) ec47247_6950_1_210 (ec47247_6950_1_776 P)) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg x) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.neg ec47247_6950_1_210 d) :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.atomM (nat_lit 540911616) ec47247_6950_1_210 (ec47247_6950_1_776 P)

theorem ec47247_6950_1_784 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 540911616) ec47247_6950_1_210 (ec47247_6950_1_776 P) ec47247_6950_1_210 (ec47247_6950_1_776 P) :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.full (nat_lit 540911616) ec47247_6950_1_210 (ec47247_6950_1_776 P)

theorem ec47247_6950_1_785 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (d : Nat) (x : Real) (t : OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 540911616) d), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 540911616) ec47247_6950_1_210 (ec47247_6950_1_776 P) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 540911616) d) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 540911616) d x t) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 540911616) ec47247_6950_1_210 (ec47247_6950_1_776 P)) x (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.pos ec47247_6950_1_210 d) :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.atomP (nat_lit 540911616) ec47247_6950_1_210 (ec47247_6950_1_776 P)

theorem ec47247_6950_1_786 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (x y : Real) (k l : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec47247_6950_1_782 P) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg x) k → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec47247_6950_1_782 P) y l → @LT.lt.{0} Real Real.instLT x y → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec47247_6950_1_782 P) (Nat.add k l) Bool.true :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.ofLT (ec47247_6950_1_782 P)

theorem ec47247_6950_1_787 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (x : Real) (k n : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec47247_6950_1_782 P) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg x) k → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec47247_6950_1_782 P) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale n x)) (Nat.mul n k) :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.scaleM (ec47247_6950_1_782 P)

theorem ec47247_6950_1_789 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (x : Real) (k n : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec47247_6950_1_782 P) x k → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec47247_6950_1_782 P) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale n x) (Nat.mul n k) :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.scaleP (ec47247_6950_1_782 P)

theorem ec47247_6950_1_790 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (k l : Nat) (s t : Bool), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec47247_6950_1_782 P) k s → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec47247_6950_1_782 P) l t → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec47247_6950_1_782 P) (Nat.add k l) (Bool.or s t) :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.sum (ec47247_6950_1_782 P)

theorem ec47247_6950_1_791 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (k : Nat) (s : Bool) (n : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec47247_6950_1_782 P) k s → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec47247_6950_1_782 P) (Nat.mul (Nat.succ n) k) s :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.mul (ec47247_6950_1_782 P)

theorem ec47247_6950_1_797 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 8) ec47247_6950_1_67 (ec47247_6950_1_377 P)) (ec47247_6950_1_63 P) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.pos ec47247_6950_1_67 (nat_lit 1)) :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) ↦ ec47247_6950_1_442 P (nat_lit 1) (ec47247_6950_1_63 P) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.nil (nat_lit 8)) (ec47247_6950_1_745 P)

theorem ec47247_6950_1_807 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (d : Nat) (x : Real) (t : OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 553406695424) d), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 553406695424) ec47247_6950_1_110 (ec47247_6950_1_794 P) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 553406695424) d) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 553406695424) d x t) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 553406695424) ec47247_6950_1_110 (ec47247_6950_1_794 P)) x (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.pos ec47247_6950_1_110 d) :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.atomP (nat_lit 553406695424) ec47247_6950_1_110 (ec47247_6950_1_794 P)

theorem ec47247_6950_1_808 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (d : Nat) (x : Real) (t : OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 553406695424) d), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 553406695424) ec47247_6950_1_110 (ec47247_6950_1_794 P) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 553406695424) d) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 553406695424) d x t) → @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 553406695424) ec47247_6950_1_110 (ec47247_6950_1_794 P) d t :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.tail (nat_lit 553406695424) ec47247_6950_1_110 (ec47247_6950_1_794 P)

theorem ec47247_6950_1_809 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 553406695424) ec47247_6950_1_110 (ec47247_6950_1_794 P) ec47247_6950_1_110 (ec47247_6950_1_794 P) :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.full (nat_lit 553406695424) ec47247_6950_1_110 (ec47247_6950_1_794 P)

theorem ec47247_6950_1_811 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (d : Nat) (x : Real) (t : OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 553406695424) d), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 553406695424) ec47247_6950_1_110 (ec47247_6950_1_794 P) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 553406695424) d) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 553406695424) d x t) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 553406695424) ec47247_6950_1_110 (ec47247_6950_1_794 P)) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg x) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.neg ec47247_6950_1_110 d) :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.atomM (nat_lit 553406695424) ec47247_6950_1_110 (ec47247_6950_1_794 P)

theorem ec47247_6950_1_812 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (x y : Real) (k l : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec47247_6950_1_806 P) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg x) k → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec47247_6950_1_806 P) y l → @LT.lt.{0} Real Real.instLT x y → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec47247_6950_1_806 P) (Nat.add k l) Bool.true :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.ofLT (ec47247_6950_1_806 P)

theorem ec47247_6950_1_813 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (x : Real) (k n : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec47247_6950_1_806 P) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg x) k → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec47247_6950_1_806 P) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale n x)) (Nat.mul n k) :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.scaleM (ec47247_6950_1_806 P)

theorem ec47247_6950_1_814 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (k : Nat) (s : Bool) (n : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec47247_6950_1_806 P) k s → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec47247_6950_1_806 P) (Nat.mul (Nat.succ n) k) s :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.mul (ec47247_6950_1_806 P)

theorem ec47247_6950_1_815 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (x : Real) (k n : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec47247_6950_1_806 P) x k → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec47247_6950_1_806 P) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale n x) (Nat.mul n k) :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.scaleP (ec47247_6950_1_806 P)

@[reducible] noncomputable def ec47247_6950_1_816 :
    Nat :=
  Nat.add ec47247_6950_1_650 ec47247_6950_1_657

theorem ec47247_6950_1_818 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (n : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec47247_6950_1_782 P) ec47247_6950_1_102 ec47247_6950_1_258 → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec47247_6950_1_782 P) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale n ec47247_6950_1_102) (Nat.mul n ec47247_6950_1_258) :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) ↦ ec47247_6950_1_789 P ec47247_6950_1_102 ec47247_6950_1_258

theorem ec47247_6950_1_819 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (d : Nat) (x : Real) (t : OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 85774360) d), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 85774360) ec47247_6950_1_184 (ec47247_6950_1_800 P) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 85774360) d) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 85774360) d x t) → @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 85774360) ec47247_6950_1_184 (ec47247_6950_1_800 P) d t :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.tail (nat_lit 85774360) ec47247_6950_1_184 (ec47247_6950_1_800 P)

theorem ec47247_6950_1_820 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (d : Nat) (x : Real) (t : OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 85774360) d), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 85774360) ec47247_6950_1_184 (ec47247_6950_1_800 P) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 85774360) d) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 85774360) d x t) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 85774360) ec47247_6950_1_184 (ec47247_6950_1_800 P)) x (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.pos ec47247_6950_1_184 d) :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.atomP (nat_lit 85774360) ec47247_6950_1_184 (ec47247_6950_1_800 P)

theorem ec47247_6950_1_821 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 85774360) ec47247_6950_1_184 (ec47247_6950_1_800 P) ec47247_6950_1_184 (ec47247_6950_1_800 P) :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.full (nat_lit 85774360) ec47247_6950_1_184 (ec47247_6950_1_800 P)

theorem ec47247_6950_1_823 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (d : Nat) (x : Real) (t : OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 85774360) d), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 85774360) ec47247_6950_1_184 (ec47247_6950_1_800 P) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 85774360) d) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 85774360) d x t) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 85774360) ec47247_6950_1_184 (ec47247_6950_1_800 P)) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg x) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.neg ec47247_6950_1_184 d) :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.atomM (nat_lit 85774360) ec47247_6950_1_184 (ec47247_6950_1_800 P)

theorem ec47247_6950_1_824 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (k : Nat) (s : Bool) (n : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec47247_6950_1_822 P) k s → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec47247_6950_1_822 P) (Nat.mul (Nat.succ n) k) s :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.mul (ec47247_6950_1_822 P)

theorem ec47247_6950_1_825 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (x : Real) (k n : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec47247_6950_1_822 P) x k → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec47247_6950_1_822 P) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale n x) (Nat.mul n k) :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.scaleP (ec47247_6950_1_822 P)

theorem ec47247_6950_1_826 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (x y : Real) (k l : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec47247_6950_1_822 P) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg x) k → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec47247_6950_1_822 P) y l → @LT.lt.{0} Real Real.instLT x y → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec47247_6950_1_822 P) (Nat.add k l) Bool.true :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.ofLT (ec47247_6950_1_822 P)

theorem ec47247_6950_1_827 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (x : Real) (k n : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec47247_6950_1_822 P) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg x) k → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec47247_6950_1_822 P) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale n x)) (Nat.mul n k) :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.scaleM (ec47247_6950_1_822 P)

theorem ec47247_6950_1_828 :
    @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 7428) ec47247_6950_1_123 ec47247_6950_1_514 ec47247_6950_1_60 ec47247_6950_1_402 :=
  ec47247_6950_1_581 ec47247_6950_1_60 ec47247_6950_1_47 ec47247_6950_1_402 ec47247_6950_1_583

theorem ec47247_6950_1_830 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (k l : Nat) (s t : Bool), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec47247_6950_1_822 P) k s → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec47247_6950_1_822 P) l t → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec47247_6950_1_822 P) (Nat.add k l) (Bool.or s t) :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.sum (ec47247_6950_1_822 P)

theorem ec47247_6950_1_831 :
    @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 850232) ec47247_6950_1_116 ec47247_6950_1_511 ec47247_6950_1_56 ec47247_6950_1_399 :=
  ec47247_6950_1_586 ec47247_6950_1_56 ec47247_6950_1_47 ec47247_6950_1_399 ec47247_6950_1_587

@[reducible] noncomputable def ec47247_6950_1_832 :
    Nat :=
  Nat.add ec47247_6950_1_687 ec47247_6950_1_682

theorem ec47247_6950_1_837 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (n : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec47247_6950_1_806 P) ec47247_6950_1_102 ec47247_6950_1_167 → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec47247_6950_1_806 P) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale n ec47247_6950_1_102) (Nat.mul n ec47247_6950_1_167) :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) ↦ ec47247_6950_1_815 P ec47247_6950_1_102 ec47247_6950_1_167

theorem ec47247_6950_1_838 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 1056212) ec47247_6950_1_127 (ec47247_6950_1_545 P) ec47247_6950_1_58 (ec47247_6950_1_422 P) :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) ↦ ec47247_6950_1_600 P ec47247_6950_1_58 (ec47247_6950_1_46 P) (ec47247_6950_1_422 P) (ec47247_6950_1_605 P)

theorem ec47247_6950_1_840 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 16124) ec47247_6950_1_134 (ec47247_6950_1_551 P) ec47247_6950_1_71 (ec47247_6950_1_439 P) :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) ↦ ec47247_6950_1_615 P ec47247_6950_1_71 (ec47247_6950_1_75 P) (ec47247_6950_1_439 P) (ec47247_6950_1_616 P)

theorem ec47247_6950_1_841 :
    @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 680) ec47247_6950_1_77 ec47247_6950_1_562 ec47247_6950_1_36 ec47247_6950_1_256 :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.tail (nat_lit 680) ec47247_6950_1_77 ec47247_6950_1_562 ec47247_6950_1_36 ec47247_6950_1_414 ec47247_6950_1_256 ec47247_6950_1_608

@[reducible] noncomputable def ec47247_6950_1_842 :
    Nat :=
  Nat.add ec47247_6950_1_743 ec47247_6950_1_751

theorem ec47247_6950_1_844 :
    @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 4000004) ec47247_6950_1_55 ec47247_6950_1_594 ec47247_6950_1_8 ec47247_6950_1_254 :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.tail (nat_lit 4000004) ec47247_6950_1_55 ec47247_6950_1_594 ec47247_6950_1_8 ec47247_6950_1_457 ec47247_6950_1_254 ec47247_6950_1_637

theorem ec47247_6950_1_847 :
    @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 55670000) ec47247_6950_1_199 ec47247_6950_1_609 ec47247_6950_1_124 ec47247_6950_1_516 :=
  ec47247_6950_1_675 ec47247_6950_1_124 ec47247_6950_1_41 ec47247_6950_1_516 ec47247_6950_1_672

theorem ec47247_6950_1_849 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 24) ec47247_6950_1_64 (ec47247_6950_1_645 P) ec47247_6950_1_26 (ec47247_6950_1_574 P) :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.tail (nat_lit 24) ec47247_6950_1_64 (ec47247_6950_1_645 P) ec47247_6950_1_26 (ec47247_6950_1_63 P) (ec47247_6950_1_574 P) (ec47247_6950_1_686 P)

theorem ec47247_6950_1_850 :
    @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 503944) ec47247_6950_1_121 ec47247_6950_1_633 ec47247_6950_1_73 ec47247_6950_1_568 :=
  ec47247_6950_1_705 ec47247_6950_1_73 ec47247_6950_1_47 ec47247_6950_1_568 ec47247_6950_1_697

theorem ec47247_6950_1_851 :
    @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 1076) ec47247_6950_1_128 ec47247_6950_1_639 ec47247_6950_1_69 ec47247_6950_1_398 :=
  ec47247_6950_1_693 ec47247_6950_1_69 ec47247_6950_1_414 ec47247_6950_1_398 ec47247_6950_1_708

theorem ec47247_6950_1_852 :
    @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 50700) ec47247_6950_1_118 ec47247_6950_1_640 ec47247_6950_1_61 ec47247_6950_1_567 :=
  ec47247_6950_1_703 ec47247_6950_1_61 ec47247_6950_1_47 ec47247_6950_1_567 ec47247_6950_1_692

theorem ec47247_6950_1_854 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 1076416004) ec47247_6950_1_52 (ec47247_6950_1_651 P) ec47247_6950_1_34 ec47247_6950_1_288 :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.tail (nat_lit 1076416004) ec47247_6950_1_52 (ec47247_6950_1_651 P) ec47247_6950_1_34 (ec47247_6950_1_544 P) ec47247_6950_1_288 (ec47247_6950_1_695 P)

theorem ec47247_6950_1_856 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 1056212) ec47247_6950_1_127 (ec47247_6950_1_643 P) ec47247_6950_1_58 (ec47247_6950_1_401 P) :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) ↦ ec47247_6950_1_711 P ec47247_6950_1_58 (ec47247_6950_1_417 P) (ec47247_6950_1_401 P) (ec47247_6950_1_721 P)

theorem ec47247_6950_1_857 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 4531024) ec47247_6950_1_108 (ec47247_6950_1_646 P) ec47247_6950_1_54 (ec47247_6950_1_571 P) :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) ↦ ec47247_6950_1_731 P ec47247_6950_1_54 (ec47247_6950_1_75 P) (ec47247_6950_1_571 P) (ec47247_6950_1_727 P)

theorem ec47247_6950_1_858 :
    @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 7428) ec47247_6950_1_123 ec47247_6950_1_514 ec47247_6950_1_3 ec47247_6950_1_276 :=
  ec47247_6950_1_581 ec47247_6950_1_3 ec47247_6950_1_43 ec47247_6950_1_276 ec47247_6950_1_828

theorem ec47247_6950_1_859 :
    @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 850232) ec47247_6950_1_116 ec47247_6950_1_511 ec47247_6950_1_25 ec47247_6950_1_255 :=
  ec47247_6950_1_586 ec47247_6950_1_25 ec47247_6950_1_41 ec47247_6950_1_255 ec47247_6950_1_831

theorem ec47247_6950_1_862 :
    @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 16124) ec47247_6950_1_134 ec47247_6950_1_666 ec47247_6950_1_71 ec47247_6950_1_397 :=
  ec47247_6950_1_739 ec47247_6950_1_71 ec47247_6950_1_480 ec47247_6950_1_397 ec47247_6950_1_746

theorem ec47247_6950_1_864 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 1056212) ec47247_6950_1_127 (ec47247_6950_1_545 P) ec47247_6950_1_0 ec47247_6950_1_271 :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) ↦ ec47247_6950_1_600 P ec47247_6950_1_0 (ec47247_6950_1_133 P) ec47247_6950_1_271 (ec47247_6950_1_838 P)

theorem ec47247_6950_1_865 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 16124) ec47247_6950_1_134 (ec47247_6950_1_551 P) ec47247_6950_1_28 ec47247_6950_1_243 :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) ↦ ec47247_6950_1_615 P ec47247_6950_1_28 (ec47247_6950_1_132 P) ec47247_6950_1_243 (ec47247_6950_1_840 P)

@[reducible] noncomputable def ec47247_6950_1_866 :
    Nat :=
  Nat.add ec47247_6950_1_767 ec47247_6950_1_832

theorem ec47247_6950_1_867 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 16124) ec47247_6950_1_134 (ec47247_6950_1_694 P) ec47247_6950_1_71 ec47247_6950_1_598 :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) ↦ ec47247_6950_1_753 P ec47247_6950_1_71 (ec47247_6950_1_132 P) ec47247_6950_1_598 (ec47247_6950_1_757 P)

@[reducible] noncomputable def ec47247_6950_1_879 :
    Nat :=
  Nat.add ec47247_6950_1_842 ec47247_6950_1_816

theorem ec47247_6950_1_881 :
    @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 1076) ec47247_6950_1_128 ec47247_6950_1_639 ec47247_6950_1_19 ec47247_6950_1_238 :=
  ec47247_6950_1_693 ec47247_6950_1_19 ec47247_6950_1_45 ec47247_6950_1_238 ec47247_6950_1_851

theorem ec47247_6950_1_882 :
    @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 55670000) ec47247_6950_1_199 ec47247_6950_1_609 ec47247_6950_1_74 ec47247_6950_1_403 :=
  ec47247_6950_1_675 ec47247_6950_1_74 ec47247_6950_1_45 ec47247_6950_1_403 ec47247_6950_1_847

theorem ec47247_6950_1_883 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 1056212) ec47247_6950_1_127 (ec47247_6950_1_643 P) ec47247_6950_1_0 ec47247_6950_1_271 :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) ↦ ec47247_6950_1_711 P ec47247_6950_1_0 (ec47247_6950_1_46 P) ec47247_6950_1_271 (ec47247_6950_1_856 P)

theorem ec47247_6950_1_884 :
    @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 503944) ec47247_6950_1_121 ec47247_6950_1_633 ec47247_6950_1_23 ec47247_6950_1_257 :=
  ec47247_6950_1_705 ec47247_6950_1_23 ec47247_6950_1_414 ec47247_6950_1_257 ec47247_6950_1_850

theorem ec47247_6950_1_885 :
    @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 50700) ec47247_6950_1_118 ec47247_6950_1_640 ec47247_6950_1_14 ec47247_6950_1_247 :=
  ec47247_6950_1_703 ec47247_6950_1_14 ec47247_6950_1_414 ec47247_6950_1_247 ec47247_6950_1_852

theorem ec47247_6950_1_887 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 221360928884514619560) ec47247_6950_1_378 (ec47247_6950_1_880 P) ec47247_6950_1_378 (ec47247_6950_1_880 P) :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.full (nat_lit 221360928884514619560) ec47247_6950_1_378 (ec47247_6950_1_880 P)

theorem ec47247_6950_1_888 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (d : Nat) (x : Real) (t : OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 221360928884514619560) d), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 221360928884514619560) ec47247_6950_1_378 (ec47247_6950_1_880 P) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 221360928884514619560) d) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 221360928884514619560) d x t) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 221360928884514619560) ec47247_6950_1_378 (ec47247_6950_1_880 P)) x (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.pos ec47247_6950_1_378 d) :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.atomP (nat_lit 221360928884514619560) ec47247_6950_1_378 (ec47247_6950_1_880 P)

theorem ec47247_6950_1_889 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (d : Nat) (x : Real) (t : OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 221360928884514619560) d), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 221360928884514619560) ec47247_6950_1_378 (ec47247_6950_1_880 P) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 221360928884514619560) d) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 221360928884514619560) d x t) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 221360928884514619560) ec47247_6950_1_378 (ec47247_6950_1_880 P)) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg x) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.neg ec47247_6950_1_378 d) :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.atomM (nat_lit 221360928884514619560) ec47247_6950_1_378 (ec47247_6950_1_880 P)

theorem ec47247_6950_1_890 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (d : Nat) (x : Real) (t : OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 221360928884514619560) d), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 221360928884514619560) ec47247_6950_1_378 (ec47247_6950_1_880 P) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 221360928884514619560) d) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 221360928884514619560) d x t) → @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 221360928884514619560) ec47247_6950_1_378 (ec47247_6950_1_880 P) d t :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.tail (nat_lit 221360928884514619560) ec47247_6950_1_378 (ec47247_6950_1_880 P)

theorem ec47247_6950_1_891 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (x y : Real) (k l : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec47247_6950_1_886 P) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg x) k → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec47247_6950_1_886 P) y l → @LT.lt.{0} Real Real.instLT x y → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec47247_6950_1_886 P) (Nat.add k l) Bool.true :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.ofLT (ec47247_6950_1_886 P)

theorem ec47247_6950_1_892 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (k : Nat) (s : Bool) (n : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec47247_6950_1_886 P) k s → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec47247_6950_1_886 P) (Nat.mul (Nat.succ n) k) s :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.mul (ec47247_6950_1_886 P)

theorem ec47247_6950_1_893 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (x : Real) (k n : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec47247_6950_1_886 P) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg x) k → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec47247_6950_1_886 P) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale n x)) (Nat.mul n k) :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.scaleM (ec47247_6950_1_886 P)

theorem ec47247_6950_1_894 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (k l : Nat) (s t : Bool), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec47247_6950_1_886 P) k s → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec47247_6950_1_886 P) l t → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec47247_6950_1_886 P) (Nat.add k l) (Bool.or s t) :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.sum (ec47247_6950_1_886 P)

theorem ec47247_6950_1_895 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (x y : Real) (k l : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec47247_6950_1_886 P) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg x) k → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec47247_6950_1_886 P) y l → @Eq.{1} Real y x → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec47247_6950_1_886 P) (Nat.add k l) Bool.false :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.ofEqRev (ec47247_6950_1_886 P)

theorem ec47247_6950_1_896 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (x y : Real) (k l : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec47247_6950_1_886 P) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg x) k → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec47247_6950_1_886 P) y l → @Eq.{1} Real x y → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec47247_6950_1_886 P) (Nat.add k l) Bool.false :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.ofEq (ec47247_6950_1_886 P)

theorem ec47247_6950_1_897 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 540911616) ec47247_6950_1_210 (ec47247_6950_1_776 P) ec47247_6950_1_131 (ec47247_6950_1_540 P) :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) ↦ ec47247_6950_1_781 P ec47247_6950_1_131 (ec47247_6950_1_559 P) (ec47247_6950_1_540 P) (ec47247_6950_1_784 P)

theorem ec47247_6950_1_898 :
    @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 16124) ec47247_6950_1_134 ec47247_6950_1_666 ec47247_6950_1_28 ec47247_6950_1_243 :=
  ec47247_6950_1_739 ec47247_6950_1_28 ec47247_6950_1_48 ec47247_6950_1_243 ec47247_6950_1_862

theorem ec47247_6950_1_900 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 4531024) ec47247_6950_1_108 (ec47247_6950_1_646 P) ec47247_6950_1_39 ec47247_6950_1_231 :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) ↦ ec47247_6950_1_731 P ec47247_6950_1_39 (ec47247_6950_1_417 P) ec47247_6950_1_231 (ec47247_6950_1_857 P)

theorem ec47247_6950_1_905 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 16124) ec47247_6950_1_134 (ec47247_6950_1_694 P) ec47247_6950_1_28 ec47247_6950_1_243 :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) ↦ ec47247_6950_1_753 P ec47247_6950_1_28 ec47247_6950_1_480 ec47247_6950_1_243 (ec47247_6950_1_867 P)

theorem ec47247_6950_1_906 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 553406695424) ec47247_6950_1_110 (ec47247_6950_1_794 P) ec47247_6950_1_66 (ec47247_6950_1_649 P) :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) ↦ ec47247_6950_1_808 P ec47247_6950_1_66 (ec47247_6950_1_559 P) (ec47247_6950_1_649 P) (ec47247_6950_1_809 P)

theorem ec47247_6950_1_919 :
    @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 55670000) ec47247_6950_1_199 ec47247_6950_1_609 ec47247_6950_1_33 ec47247_6950_1_205 :=
  ec47247_6950_1_675 ec47247_6950_1_33 ec47247_6950_1_102 ec47247_6950_1_205 ec47247_6950_1_882

theorem ec47247_6950_1_920 :
    OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 55670000) ec47247_6950_1_199 ec47247_6950_1_609) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg ec47247_6950_1_102) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.neg ec47247_6950_1_199 ec47247_6950_1_33) :=
  ec47247_6950_1_670 ec47247_6950_1_33 ec47247_6950_1_102 ec47247_6950_1_205 ec47247_6950_1_882

theorem ec47247_6950_1_921 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 85774360) ec47247_6950_1_184 (ec47247_6950_1_800 P) ec47247_6950_1_112 ec47247_6950_1_658 :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) ↦ ec47247_6950_1_819 P ec47247_6950_1_112 (ec47247_6950_1_559 P) ec47247_6950_1_658 (ec47247_6950_1_821 P)

theorem ec47247_6950_1_922 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 48354404) ec47247_6950_1_459 (ec47247_6950_1_913 P) ec47247_6950_1_459 (ec47247_6950_1_913 P) :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.full (nat_lit 48354404) ec47247_6950_1_459 (ec47247_6950_1_913 P)

theorem ec47247_6950_1_923 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (d : Nat) (x : Real) (t : OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 48354404) d), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 48354404) ec47247_6950_1_459 (ec47247_6950_1_913 P) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 48354404) d) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 48354404) d x t) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 48354404) ec47247_6950_1_459 (ec47247_6950_1_913 P)) x (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.pos ec47247_6950_1_459 d) :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.atomP (nat_lit 48354404) ec47247_6950_1_459 (ec47247_6950_1_913 P)

theorem ec47247_6950_1_925 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (d : Nat) (x : Real) (t : OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 48354404) d), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 48354404) ec47247_6950_1_459 (ec47247_6950_1_913 P) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 48354404) d) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 48354404) d x t) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 48354404) ec47247_6950_1_459 (ec47247_6950_1_913 P)) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg x) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.neg ec47247_6950_1_459 d) :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.atomM (nat_lit 48354404) ec47247_6950_1_459 (ec47247_6950_1_913 P)

theorem ec47247_6950_1_926 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (d : Nat) (x : Real) (t : OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 48354404) d), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 48354404) ec47247_6950_1_459 (ec47247_6950_1_913 P) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 48354404) d) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 48354404) d x t) → @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 48354404) ec47247_6950_1_459 (ec47247_6950_1_913 P) d t :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.tail (nat_lit 48354404) ec47247_6950_1_459 (ec47247_6950_1_913 P)

theorem ec47247_6950_1_927 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (k : Nat) (s : Bool) (n : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec47247_6950_1_924 P) k s → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec47247_6950_1_924 P) (Nat.mul (Nat.succ n) k) s :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.mul (ec47247_6950_1_924 P)

theorem ec47247_6950_1_928 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (x y : Real) (k l : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec47247_6950_1_924 P) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg x) k → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec47247_6950_1_924 P) y l → @LE.le.{0} Real Real.instLE x y → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec47247_6950_1_924 P) (Nat.add k l) Bool.false :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.ofLE (ec47247_6950_1_924 P)

theorem ec47247_6950_1_929 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (x y : Real) (k l : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec47247_6950_1_924 P) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg x) k → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec47247_6950_1_924 P) y l → @Eq.{1} Real y x → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec47247_6950_1_924 P) (Nat.add k l) Bool.false :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.ofEqRev (ec47247_6950_1_924 P)

theorem ec47247_6950_1_930 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (k l : Nat) (s t : Bool), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec47247_6950_1_924 P) k s → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec47247_6950_1_924 P) l t → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec47247_6950_1_924 P) (Nat.add k l) (Bool.or s t) :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.sum (ec47247_6950_1_924 P)

theorem ec47247_6950_1_931 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (x : Real) (k n : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec47247_6950_1_924 P) x k → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec47247_6950_1_924 P) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale n x) (Nat.mul n k) :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.scaleP (ec47247_6950_1_924 P)

theorem ec47247_6950_1_932 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (x : Real) (k n : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec47247_6950_1_924 P) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg x) k → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec47247_6950_1_924 P) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale n x)) (Nat.mul n k) :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.scaleM (ec47247_6950_1_924 P)

theorem ec47247_6950_1_933 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (x y : Real) (k l : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec47247_6950_1_924 P) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg x) k → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec47247_6950_1_924 P) y l → @LT.lt.{0} Real Real.instLT x y → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec47247_6950_1_924 P) (Nat.add k l) Bool.true :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.ofLT (ec47247_6950_1_924 P)

theorem ec47247_6950_1_934 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 540911616) ec47247_6950_1_210 (ec47247_6950_1_776 P) ec47247_6950_1_62 ec47247_6950_1_400 :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) ↦ ec47247_6950_1_781 P ec47247_6950_1_62 (ec47247_6950_1_133 P) ec47247_6950_1_400 (ec47247_6950_1_897 P)

theorem ec47247_6950_1_937 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 553406695424) ec47247_6950_1_110 (ec47247_6950_1_794 P) ec47247_6950_1_11 ec47247_6950_1_248 :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) ↦ ec47247_6950_1_808 P ec47247_6950_1_11 (ec47247_6950_1_544 P) ec47247_6950_1_248 (ec47247_6950_1_906 P)

theorem ec47247_6950_1_938 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 85774360) ec47247_6950_1_184 (ec47247_6950_1_800 P) ec47247_6950_1_80 ec47247_6950_1_440 :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) ↦ ec47247_6950_1_819 P ec47247_6950_1_80 ec47247_6950_1_414 ec47247_6950_1_440 (ec47247_6950_1_921 P)

theorem ec47247_6950_1_940 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 540911616) ec47247_6950_1_210 (ec47247_6950_1_776 P) ec47247_6950_1_27 ec47247_6950_1_278 :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) ↦ ec47247_6950_1_781 P ec47247_6950_1_27 ec47247_6950_1_43 ec47247_6950_1_278 (ec47247_6950_1_934 P)

theorem ec47247_6950_1_941 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 553406695424) ec47247_6950_1_110 (ec47247_6950_1_794 P)) ec47247_6950_1_102 (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.pos ec47247_6950_1_110 (nat_lit 1)) :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) ↦ ec47247_6950_1_807 P (nat_lit 1) ec47247_6950_1_102 (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.nil (nat_lit 553406695424)) (ec47247_6950_1_937 P)

theorem ec47247_6950_1_942 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 540911616) ec47247_6950_1_210 (ec47247_6950_1_776 P)) ec47247_6950_1_102 (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.pos ec47247_6950_1_210 (nat_lit 1)) :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) ↦ ec47247_6950_1_785 P (nat_lit 1) ec47247_6950_1_102 (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.nil (nat_lit 540911616)) (ec47247_6950_1_940 P)

theorem ec47247_6950_1_943 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 85774360) ec47247_6950_1_184 (ec47247_6950_1_800 P) ec47247_6950_1_37 ec47247_6950_1_245 :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) ↦ ec47247_6950_1_819 P ec47247_6950_1_37 ec47247_6950_1_143 ec47247_6950_1_245 (ec47247_6950_1_938 P)

theorem ec47247_6950_1_945 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 85774360) ec47247_6950_1_184 (ec47247_6950_1_800 P)) ec47247_6950_1_102 (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.pos ec47247_6950_1_184 (nat_lit 1)) :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) ↦ ec47247_6950_1_820 P (nat_lit 1) ec47247_6950_1_102 (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.nil (nat_lit 85774360)) (ec47247_6950_1_943 P)

theorem ec47247_6950_1_946 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 221360928884514619560) ec47247_6950_1_378 (ec47247_6950_1_880 P) ec47247_6950_1_354 (ec47247_6950_1_874 P) :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) ↦ ec47247_6950_1_890 P ec47247_6950_1_354 (ec47247_6950_1_63 P) (ec47247_6950_1_874 P) (ec47247_6950_1_887 P)

theorem ec47247_6950_1_948 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 48354404) ec47247_6950_1_459 (ec47247_6950_1_913 P) ec47247_6950_1_423 (ec47247_6950_1_901 P) :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) ↦ ec47247_6950_1_926 P ec47247_6950_1_423 (ec47247_6950_1_75 P) (ec47247_6950_1_901 P) (ec47247_6950_1_922 P)

theorem ec47247_6950_1_949 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 48354404) ec47247_6950_1_459 (ec47247_6950_1_913 P)) (ec47247_6950_1_75 P) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.pos ec47247_6950_1_459 ec47247_6950_1_423) :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) ↦ ec47247_6950_1_923 P ec47247_6950_1_423 (ec47247_6950_1_75 P) (ec47247_6950_1_901 P) (ec47247_6950_1_922 P)

theorem ec47247_6950_1_950 :
    @LT.lt.{0} Real Real.instLT ec47247_6950_1_431 ec47247_6950_1_140 :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.concludeLT (nat_lit 680) ec47247_6950_1_77 ec47247_6950_1_562 (Nat.add ec47247_6950_1_250 ec47247_6950_1_204) ec47247_6950_1_431 ec47247_6950_1_140 (Nat.mul (nat_lit 10) ec47247_6950_1_218) (Nat.mul (nat_lit 7) ec47247_6950_1_114) (ec47247_6950_1_625 ec47247_6950_1_414 ec47247_6950_1_218 (nat_lit 10) (ec47247_6950_1_617 ec47247_6950_1_36 ec47247_6950_1_414 ec47247_6950_1_256 ec47247_6950_1_608)) (ec47247_6950_1_624 ec47247_6950_1_102 ec47247_6950_1_114 (nat_lit 7) (ec47247_6950_1_612 (nat_lit 1) ec47247_6950_1_102 (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.nil (nat_lit 680)) ec47247_6950_1_841)) (nat_lit 9) (@Eq.refl.{1} Bool Bool.true) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.ofLT ec47247_6950_1_613 ec47247_6950_1_427 (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale (nat_lit 70) ec47247_6950_1_102) ec47247_6950_1_250 ec47247_6950_1_204 (ec47247_6950_1_624 ec47247_6950_1_414 ec47247_6950_1_222 (nat_lit 100) (ec47247_6950_1_612 ec47247_6950_1_36 ec47247_6950_1_414 ec47247_6950_1_256 ec47247_6950_1_608)) (ec47247_6950_1_625 ec47247_6950_1_102 ec47247_6950_1_109 (nat_lit 70) (ec47247_6950_1_617 (nat_lit 1) ec47247_6950_1_102 (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.nil (nat_lit 680)) ec47247_6950_1_841)) OAI.NumberTheory.Transcendence.Arith.Scl.Rules.log_two_false.2)

theorem ec47247_6950_1_951 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 221360928884514619560) ec47247_6950_1_378 (ec47247_6950_1_880 P) ec47247_6950_1_321 (ec47247_6950_1_869 P) :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) ↦ ec47247_6950_1_890 P ec47247_6950_1_321 (OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters.X P) (ec47247_6950_1_869 P) (ec47247_6950_1_946 P)

theorem ec47247_6950_1_952 :
    @LT.lt.{0} Real Real.instLT OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.zero ec47247_6950_1_457 :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.concludeLT (nat_lit 4000004) ec47247_6950_1_55 ec47247_6950_1_594 (Nat.add ec47247_6950_1_291 ec47247_6950_1_390) OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.zero ec47247_6950_1_457 (nat_lit 0) (ec47247_6950_1_100 ec47247_6950_1_8) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.zeroP ec47247_6950_1_634) (ec47247_6950_1_635 ec47247_6950_1_8 ec47247_6950_1_457 ec47247_6950_1_254 ec47247_6950_1_637) (nat_lit 0) (@Eq.refl.{1} Bool Bool.true) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.sum ec47247_6950_1_634 ec47247_6950_1_291 ec47247_6950_1_390 Bool.true Bool.false (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.mul ec47247_6950_1_634 ec47247_6950_1_169 Bool.true (nat_lit 999999) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.ofLT ec47247_6950_1_634 OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.zero ec47247_6950_1_102 (nat_lit 0) ec47247_6950_1_126 (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.zeroM ec47247_6950_1_634) (ec47247_6950_1_638 (nat_lit 1) ec47247_6950_1_102 (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.nil (nat_lit 4000004)) ec47247_6950_1_844) OAI.NumberTheory.Transcendence.Arith.Scl.Rules.one_rule)) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.ofEqRev ec47247_6950_1_634 (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale (nat_lit 1000000) ec47247_6950_1_102) ec47247_6950_1_457 ec47247_6950_1_170 ec47247_6950_1_221 (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.scaleM ec47247_6950_1_634 ec47247_6950_1_102 ec47247_6950_1_129 (nat_lit 1000000) (ec47247_6950_1_635 (nat_lit 1) ec47247_6950_1_102 (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.nil (nat_lit 4000004)) ec47247_6950_1_844)) (ec47247_6950_1_638 ec47247_6950_1_8 ec47247_6950_1_457 ec47247_6950_1_254 ec47247_6950_1_637) (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.Scale.linear ec47247_6950_1_457 ec47247_6950_1_102 Bool.false (nat_lit 1000000) (nat_lit 0) ec47247_6950_1_436)))

theorem ec47247_6950_1_953 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters), @LE.le.{0} Real Real.instLE (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.false ec47247_6950_1_457) (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.false (ec47247_6950_1_57 P)) :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.liftLe Bool.false ec47247_6950_1_457 (ec47247_6950_1_57 P) (ec47247_6950_1_483 P) ec47247_6950_1_952

theorem ec47247_6950_1_954 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters), @LT.lt.{0} Real Real.instLT OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.zero (ec47247_6950_1_57 P) :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.chainSW OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.zero ec47247_6950_1_457 (ec47247_6950_1_57 P) ec47247_6950_1_952 (ec47247_6950_1_483 P)

theorem ec47247_6950_1_955 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters), @LE.le.{0} Real Real.instLE (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.false (ec47247_6950_1_57 P)) (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.false (ec47247_6950_1_10 P)) :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.liftLe Bool.false (ec47247_6950_1_57 P) (ec47247_6950_1_10 P) (ec47247_6950_1_12 P) (ec47247_6950_1_954 P)

theorem ec47247_6950_1_956 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters), @LT.lt.{0} Real Real.instLT (@OfNat.ofNat.{0} Real (nat_lit 0) (@Zero.toOfNat0.{0} Real Real.instZero)) (@HPow.hPow.{0, 0, 0} Real Nat Real (@instHPow.{0, 0} Real Nat (@NPow.toPow.{0} Real (@Monoid.toNPow.{0} Real Real.instMonoid))) (ec47247_6950_1_10 P) ec47247_6950_1_53) :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) ↦ (ec47247_6950_1_336 P).1 (OAI.NumberTheory.Transcendence.Arith.Scl.chainSW OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.zero (ec47247_6950_1_57 P) (ec47247_6950_1_10 P) (ec47247_6950_1_954 P) (ec47247_6950_1_12 P))

theorem ec47247_6950_1_960 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 48354404) ec47247_6950_1_459 (ec47247_6950_1_913 P) ec47247_6950_1_410 (ec47247_6950_1_876 P) :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) ↦ ec47247_6950_1_926 P ec47247_6950_1_410 (ec47247_6950_1_417 P) (ec47247_6950_1_876 P) (ec47247_6950_1_948 P)

theorem ec47247_6950_1_961 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 221360928884514619560) ec47247_6950_1_378 (ec47247_6950_1_880 P) ec47247_6950_1_279 (ec47247_6950_1_853 P) :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) ↦ ec47247_6950_1_890 P ec47247_6950_1_279 (ec47247_6950_1_406 P) (ec47247_6950_1_853 P) (ec47247_6950_1_951 P)

theorem ec47247_6950_1_963 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 221360928884514619560) ec47247_6950_1_378 (ec47247_6950_1_880 P)) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg (ec47247_6950_1_544 P)) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.neg ec47247_6950_1_378 ec47247_6950_1_189) :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) ↦ ec47247_6950_1_889 P ec47247_6950_1_189 (ec47247_6950_1_544 P) (ec47247_6950_1_835 P) (ec47247_6950_1_961 P)

theorem ec47247_6950_1_964 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 221360928884514619560) ec47247_6950_1_378 (ec47247_6950_1_880 P) ec47247_6950_1_189 (ec47247_6950_1_835 P) :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) ↦ ec47247_6950_1_890 P ec47247_6950_1_189 (ec47247_6950_1_544 P) (ec47247_6950_1_835 P) (ec47247_6950_1_961 P)

theorem ec47247_6950_1_965 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 48354404) ec47247_6950_1_459 (ec47247_6950_1_913 P) ec47247_6950_1_395 (ec47247_6950_1_870 P) :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) ↦ ec47247_6950_1_926 P ec47247_6950_1_395 (ec47247_6950_1_132 P) (ec47247_6950_1_870 P) (ec47247_6950_1_960 P)

theorem ec47247_6950_1_966 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 221360928884514619560) ec47247_6950_1_378 (ec47247_6950_1_880 P) ec47247_6950_1_107 (ec47247_6950_1_766 P) :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) ↦ ec47247_6950_1_890 P ec47247_6950_1_107 (ec47247_6950_1_560 P) (ec47247_6950_1_766 P) (ec47247_6950_1_964 P)

theorem ec47247_6950_1_969 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 48354404) ec47247_6950_1_459 (ec47247_6950_1_913 P) ec47247_6950_1_371 (ec47247_6950_1_846 P) :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) ↦ ec47247_6950_1_926 P ec47247_6950_1_371 ec47247_6950_1_480 (ec47247_6950_1_846 P) (ec47247_6950_1_965 P)

theorem ec47247_6950_1_970 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 221360928884514619560) ec47247_6950_1_378 (ec47247_6950_1_880 P) ec47247_6950_1_59 (ec47247_6950_1_596 P) :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) ↦ ec47247_6950_1_890 P ec47247_6950_1_59 (ec47247_6950_1_425 P) (ec47247_6950_1_596 P) (ec47247_6950_1_966 P)

theorem ec47247_6950_1_972 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 221360928884514619560) ec47247_6950_1_378 (ec47247_6950_1_880 P) ec47247_6950_1_7 ec47247_6950_1_285 :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) ↦ ec47247_6950_1_890 P ec47247_6950_1_7 (ec47247_6950_1_465 P) ec47247_6950_1_285 (ec47247_6950_1_970 P)

theorem ec47247_6950_1_973 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 48354404) ec47247_6950_1_459 (ec47247_6950_1_913 P) ec47247_6950_1_343 (ec47247_6950_1_843 P) :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) ↦ ec47247_6950_1_926 P ec47247_6950_1_343 (ec47247_6950_1_46 P) (ec47247_6950_1_843 P) (ec47247_6950_1_969 P)

theorem ec47247_6950_1_975 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 48354404) ec47247_6950_1_459 (ec47247_6950_1_913 P) ec47247_6950_1_299 ec47247_6950_1_795 :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) ↦ ec47247_6950_1_926 P ec47247_6950_1_299 (ec47247_6950_1_416 P) ec47247_6950_1_795 (ec47247_6950_1_973 P)

theorem ec47247_6950_1_977 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 48354404) ec47247_6950_1_459 (ec47247_6950_1_913 P) ec47247_6950_1_241 ec47247_6950_1_773 :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) ↦ ec47247_6950_1_926 P ec47247_6950_1_241 ec47247_6950_1_47 ec47247_6950_1_773 (ec47247_6950_1_975 P)

theorem ec47247_6950_1_978 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 48354404) ec47247_6950_1_459 (ec47247_6950_1_913 P) ec47247_6950_1_191 ec47247_6950_1_736 :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) ↦ ec47247_6950_1_926 P ec47247_6950_1_191 ec47247_6950_1_41 ec47247_6950_1_736 (ec47247_6950_1_977 P)

theorem ec47247_6950_1_979 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 48354404) ec47247_6950_1_459 (ec47247_6950_1_913 P)) ec47247_6950_1_414 (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.pos ec47247_6950_1_459 ec47247_6950_1_119) :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) ↦ ec47247_6950_1_923 P ec47247_6950_1_119 ec47247_6950_1_414 ec47247_6950_1_519 (ec47247_6950_1_978 P)

theorem ec47247_6950_1_980 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 48354404) ec47247_6950_1_459 (ec47247_6950_1_913 P) ec47247_6950_1_119 ec47247_6950_1_519 :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) ↦ ec47247_6950_1_926 P ec47247_6950_1_119 ec47247_6950_1_414 ec47247_6950_1_519 (ec47247_6950_1_978 P)

theorem ec47247_6950_1_981 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 48354404) ec47247_6950_1_459 (ec47247_6950_1_913 P)) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg ec47247_6950_1_414) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.neg ec47247_6950_1_459 ec47247_6950_1_119) :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) ↦ ec47247_6950_1_925 P ec47247_6950_1_119 ec47247_6950_1_414 ec47247_6950_1_519 (ec47247_6950_1_978 P)

theorem ec47247_6950_1_982 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 48354404) ec47247_6950_1_459 (ec47247_6950_1_913 P) ec47247_6950_1_68 ec47247_6950_1_405 :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) ↦ ec47247_6950_1_926 P ec47247_6950_1_68 ec47247_6950_1_45 ec47247_6950_1_405 (ec47247_6950_1_980 P)

theorem ec47247_6950_1_983 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 48354404) ec47247_6950_1_459 (ec47247_6950_1_913 P) ec47247_6950_1_38 ec47247_6950_1_201 :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) ↦ ec47247_6950_1_926 P ec47247_6950_1_38 ec47247_6950_1_102 ec47247_6950_1_201 (ec47247_6950_1_982 P)

theorem ec47247_6950_1_992 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec47247_6950_1_886 P) (Nat.add ec47247_6950_1_447 ec47247_6950_1_636) (Bool.or Bool.true Bool.false) :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) ↦ ec47247_6950_1_894 P ec47247_6950_1_447 ec47247_6950_1_636 Bool.true Bool.false (ec47247_6950_1_892 P ec47247_6950_1_411 Bool.true (nat_lit 55340232221128654847) (ec47247_6950_1_891 P OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.zero ec47247_6950_1_102 (nat_lit 0) ec47247_6950_1_386 (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.zeroM (ec47247_6950_1_886 P)) (ec47247_6950_1_888 P (nat_lit 1) ec47247_6950_1_102 (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.nil (nat_lit 221360928884514619560)) (ec47247_6950_1_972 P)) OAI.NumberTheory.Transcendence.Arith.Scl.Rules.one_rule)) (ec47247_6950_1_892 P ec47247_6950_1_623 Bool.false (nat_lit 7) (ec47247_6950_1_895 P (ec47247_6950_1_425 P) (ec47247_6950_1_465 P) ec47247_6950_1_430 ec47247_6950_1_409 (ec47247_6950_1_889 P ec47247_6950_1_59 (ec47247_6950_1_425 P) (ec47247_6950_1_596 P) (ec47247_6950_1_966 P)) (ec47247_6950_1_888 P ec47247_6950_1_7 (ec47247_6950_1_465 P) ec47247_6950_1_285 (ec47247_6950_1_970 P)) (ec47247_6950_1_444 P).2))

theorem ec47247_6950_1_995 :
    @LT.lt.{0} Real Real.instLT ec47247_6950_1_162 ec47247_6950_1_101 :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.concludeLT (nat_lit 55670000) ec47247_6950_1_199 ec47247_6950_1_609 (Nat.add ec47247_6950_1_558 ec47247_6950_1_779) ec47247_6950_1_162 ec47247_6950_1_101 (Nat.mul (nat_lit 3519) ec47247_6950_1_307) (Nat.mul (nat_lit 256) ec47247_6950_1_268) (ec47247_6950_1_688 ec47247_6950_1_102 ec47247_6950_1_307 (nat_lit 3519) (ec47247_6950_1_671 ec47247_6950_1_33 ec47247_6950_1_102 ec47247_6950_1_205 ec47247_6950_1_882)) (ec47247_6950_1_685 ec47247_6950_1_48 ec47247_6950_1_268 (nat_lit 256) (ec47247_6950_1_670 (nat_lit 1) ec47247_6950_1_48 (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.nil (nat_lit 55670000)) ec47247_6950_1_919)) (nat_lit 2499) (@Eq.refl.{1} Bool Bool.true) (ec47247_6950_1_683 ec47247_6950_1_558 ec47247_6950_1_779 Bool.true Bool.true (ec47247_6950_1_680 ec47247_6950_1_538 Bool.true (nat_lit 38399) (ec47247_6950_1_679 ec47247_6950_1_160 ec47247_6950_1_85 ec47247_6950_1_364 ec47247_6950_1_369 (ec47247_6950_1_771 (nat_lit 69) ec47247_6950_1_920) (ec47247_6950_1_688 ec47247_6950_1_45 ec47247_6950_1_342 (nat_lit 100) (ec47247_6950_1_671 ec47247_6950_1_74 ec47247_6950_1_45 ec47247_6950_1_403 ec47247_6950_1_847)) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.concludeLT (nat_lit 1076) ec47247_6950_1_128 ec47247_6950_1_639 (Nat.add ec47247_6950_1_472 ec47247_6950_1_487) ec47247_6950_1_160 ec47247_6950_1_85 (Nat.mul (nat_lit 69) ec47247_6950_1_187) (Nat.mul (nat_lit 100) ec47247_6950_1_249) (ec47247_6950_1_712 ec47247_6950_1_102 ec47247_6950_1_187 (nat_lit 69) (ec47247_6950_1_706 (nat_lit 1) ec47247_6950_1_102 (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.nil (nat_lit 1076)) ec47247_6950_1_881)) (ec47247_6950_1_718 ec47247_6950_1_45 ec47247_6950_1_249 (nat_lit 100) (ec47247_6950_1_698 ec47247_6950_1_19 ec47247_6950_1_45 ec47247_6950_1_238 ec47247_6950_1_851)) (nat_lit 0) (@Eq.refl.{1} Bool Bool.true) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.sum ec47247_6950_1_701 ec47247_6950_1_472 ec47247_6950_1_487 Bool.true Bool.false (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.ofLT ec47247_6950_1_701 ec47247_6950_1_160 ec47247_6950_1_427 ec47247_6950_1_252 ec47247_6950_1_363 (ec47247_6950_1_718 ec47247_6950_1_102 ec47247_6950_1_193 (nat_lit 69) (ec47247_6950_1_698 (nat_lit 1) ec47247_6950_1_102 (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.nil (nat_lit 1076)) ec47247_6950_1_881)) (ec47247_6950_1_712 ec47247_6950_1_414 ec47247_6950_1_327 (nat_lit 100) (ec47247_6950_1_706 ec47247_6950_1_69 ec47247_6950_1_414 ec47247_6950_1_398 ec47247_6950_1_708)) OAI.NumberTheory.Transcendence.Arith.Scl.Rules.log_two_false.1) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.mul ec47247_6950_1_701 ec47247_6950_1_458 Bool.false (nat_lit 99) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.ofEqRev ec47247_6950_1_701 ec47247_6950_1_414 ec47247_6950_1_45 ec47247_6950_1_304 ec47247_6950_1_281 (ec47247_6950_1_698 ec47247_6950_1_69 ec47247_6950_1_414 ec47247_6950_1_398 ec47247_6950_1_708) (ec47247_6950_1_706 ec47247_6950_1_19 ec47247_6950_1_45 ec47247_6950_1_238 ec47247_6950_1_851) (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.Scale.K2 Bool.false))))))) (ec47247_6950_1_683 ec47247_6950_1_570 ec47247_6950_1_648 Bool.true Bool.false (ec47247_6950_1_680 ec47247_6950_1_555 Bool.true (nat_lit 99) (ec47247_6950_1_679 ec47247_6950_1_156 ec47247_6950_1_93 ec47247_6950_1_362 ec47247_6950_1_393 (ec47247_6950_1_771 (nat_lit 61479) ec47247_6950_1_920) (ec47247_6950_1_688 ec47247_6950_1_41 ec47247_6950_1_370 (nat_lit 6400) (ec47247_6950_1_671 ec47247_6950_1_124 ec47247_6950_1_41 ec47247_6950_1_516 ec47247_6950_1_672)) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.concludeLT (nat_lit 850232) ec47247_6950_1_116 ec47247_6950_1_511 (Nat.add ec47247_6950_1_509 ec47247_6950_1_507) ec47247_6950_1_156 ec47247_6950_1_93 (Nat.mul (nat_lit 61479) ec47247_6950_1_198) (Nat.mul (nat_lit 6400) ec47247_6950_1_272) (ec47247_6950_1_593 ec47247_6950_1_102 ec47247_6950_1_198 (nat_lit 61479) (ec47247_6950_1_582 (nat_lit 1) ec47247_6950_1_102 (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.nil (nat_lit 850232)) ec47247_6950_1_859)) (ec47247_6950_1_592 ec47247_6950_1_41 ec47247_6950_1_272 (nat_lit 6400) (ec47247_6950_1_585 ec47247_6950_1_25 ec47247_6950_1_41 ec47247_6950_1_255 ec47247_6950_1_831)) (nat_lit 1) (@Eq.refl.{1} Bool Bool.true) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.sum ec47247_6950_1_584 ec47247_6950_1_509 ec47247_6950_1_507 Bool.true Bool.false (ec47247_6950_1_591 ec47247_6950_1_479 Bool.true (nat_lit 5) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.ofLT ec47247_6950_1_584 ec47247_6950_1_136 ec47247_6950_1_98 ec47247_6950_1_235 ec47247_6950_1_347 (ec47247_6950_1_592 ec47247_6950_1_102 ec47247_6950_1_207 (nat_lit 20493) (ec47247_6950_1_585 (nat_lit 1) ec47247_6950_1_102 (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.nil (nat_lit 850232)) ec47247_6950_1_859)) (ec47247_6950_1_593 ec47247_6950_1_47 ec47247_6950_1_326 (nat_lit 12800) (ec47247_6950_1_582 ec47247_6950_1_56 ec47247_6950_1_47 ec47247_6950_1_399 ec47247_6950_1_587)) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.concludeLT (nat_lit 503944) ec47247_6950_1_121 ec47247_6950_1_633 (Nat.add ec47247_6950_1_486 ec47247_6950_1_526) ec47247_6950_1_136 ec47247_6950_1_98 (Nat.mul (nat_lit 20493) ec47247_6950_1_206) (Nat.mul (nat_lit 12800) ec47247_6950_1_309) (ec47247_6950_1_716 ec47247_6950_1_102 ec47247_6950_1_206 (nat_lit 20493) (ec47247_6950_1_707 (nat_lit 1) ec47247_6950_1_102 (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.nil (nat_lit 503944)) ec47247_6950_1_884)) (ec47247_6950_1_720 ec47247_6950_1_47 ec47247_6950_1_309 (nat_lit 12800) (ec47247_6950_1_699 ec47247_6950_1_73 ec47247_6950_1_47 ec47247_6950_1_568 ec47247_6950_1_697)) (nat_lit 1) (@Eq.refl.{1} Bool Bool.true) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.sum ec47247_6950_1_690 ec47247_6950_1_486 ec47247_6950_1_526 Bool.true Bool.false (ec47247_6950_1_714 ec47247_6950_1_462 Bool.true (nat_lit 593) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.ofLT ec47247_6950_1_690 ec47247_6950_1_160 ec47247_6950_1_427 ec47247_6950_1_253 ec47247_6950_1_333 (ec47247_6950_1_720 ec47247_6950_1_102 ec47247_6950_1_213 (nat_lit 69) (ec47247_6950_1_699 (nat_lit 1) ec47247_6950_1_102 (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.nil (nat_lit 503944)) ec47247_6950_1_884)) (ec47247_6950_1_716 ec47247_6950_1_414 ec47247_6950_1_244 (nat_lit 100) (ec47247_6950_1_707 ec47247_6950_1_23 ec47247_6950_1_414 ec47247_6950_1_257 ec47247_6950_1_850)) OAI.NumberTheory.Transcendence.Arith.Scl.Rules.log_two_false.1)) (ec47247_6950_1_714 ec47247_6950_1_501 Bool.false (nat_lit 99) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.ofLE ec47247_6950_1_690 ec47247_6950_1_429 ec47247_6950_1_83 ec47247_6950_1_316 ec47247_6950_1_357 (ec47247_6950_1_720 ec47247_6950_1_414 ec47247_6950_1_283 (nat_lit 594) (ec47247_6950_1_699 ec47247_6950_1_23 ec47247_6950_1_414 ec47247_6950_1_257 ec47247_6950_1_850)) (ec47247_6950_1_716 ec47247_6950_1_47 ec47247_6950_1_301 (nat_lit 256) (ec47247_6950_1_707 ec47247_6950_1_73 ec47247_6950_1_47 ec47247_6950_1_568 ec47247_6950_1_697)) ec47247_6950_1_297)))))) (ec47247_6950_1_591 ec47247_6950_1_471 Bool.false (nat_lit 12799) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.ofEqRev ec47247_6950_1_584 ec47247_6950_1_88 ec47247_6950_1_41 ec47247_6950_1_345 ec47247_6950_1_263 (ec47247_6950_1_592 ec47247_6950_1_47 ec47247_6950_1_317 (nat_lit 6) (ec47247_6950_1_585 ec47247_6950_1_56 ec47247_6950_1_47 ec47247_6950_1_399 ec47247_6950_1_587)) (ec47247_6950_1_582 ec47247_6950_1_25 ec47247_6950_1_41 ec47247_6950_1_255 ec47247_6950_1_831) ec47247_6950_1_166)))))) (ec47247_6950_1_680 ec47247_6950_1_628 Bool.false (nat_lit 639999) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.ofEqRev ec47247_6950_1_674 ec47247_6950_1_239 ec47247_6950_1_48 ec47247_6950_1_553 ec47247_6950_1_289 (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.addM ec47247_6950_1_674 ec47247_6950_1_104 ec47247_6950_1_41 ec47247_6950_1_376 ec47247_6950_1_375 (ec47247_6950_1_685 ec47247_6950_1_45 ec47247_6950_1_349 (nat_lit 6) (ec47247_6950_1_670 ec47247_6950_1_74 ec47247_6950_1_45 ec47247_6950_1_403 ec47247_6950_1_847)) (ec47247_6950_1_670 ec47247_6950_1_124 ec47247_6950_1_41 ec47247_6950_1_516 ec47247_6950_1_672)) (ec47247_6950_1_671 (nat_lit 1) ec47247_6950_1_48 (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.nil (nat_lit 55670000)) ec47247_6950_1_919) ec47247_6950_1_292))))

theorem ec47247_6950_1_997 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec47247_6950_1_886 P) ec47247_6950_1_832 Bool.false → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec47247_6950_1_886 P) (Nat.add ec47247_6950_1_767 ec47247_6950_1_832) (Bool.or Bool.true Bool.false) :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) ↦ ec47247_6950_1_894 P ec47247_6950_1_767 ec47247_6950_1_832 Bool.true Bool.false (ec47247_6950_1_992 P)

theorem ec47247_6950_1_1001 :
    OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass ec47247_6950_1_744 (Nat.add ec47247_6950_1_287 ec47247_6950_1_328) Bool.true :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.ofLT ec47247_6950_1_744 ec47247_6950_1_162 ec47247_6950_1_101 ec47247_6950_1_287 ec47247_6950_1_328 (ec47247_6950_1_747 ec47247_6950_1_102 ec47247_6950_1_180 (nat_lit 3519) (ec47247_6950_1_742 (nat_lit 1) ec47247_6950_1_102 (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.nil (nat_lit 16124)) ec47247_6950_1_898)) (ec47247_6950_1_749 ec47247_6950_1_48 ec47247_6950_1_261 (nat_lit 256) (ec47247_6950_1_741 ec47247_6950_1_28 ec47247_6950_1_48 ec47247_6950_1_243 ec47247_6950_1_862)) ec47247_6950_1_995

theorem ec47247_6950_1_1002 :
    OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass ec47247_6950_1_744 ec47247_6950_1_490 Bool.false → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass ec47247_6950_1_744 (Nat.add ec47247_6950_1_451 ec47247_6950_1_490) (Bool.or Bool.true Bool.false) :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.sum ec47247_6950_1_744 ec47247_6950_1_451 ec47247_6950_1_490 Bool.true Bool.false ec47247_6950_1_1001

theorem ec47247_6950_1_1004 :
    OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass ec47247_6950_1_744 (Nat.add ec47247_6950_1_451 ec47247_6950_1_490) (Bool.or Bool.true Bool.false) :=
  ec47247_6950_1_1002 (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.mul ec47247_6950_1_744 ec47247_6950_1_463 Bool.false (nat_lit 255) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.ofEqRev ec47247_6950_1_744 ec47247_6950_1_48 ec47247_6950_1_480 ec47247_6950_1_284 ec47247_6950_1_334 (ec47247_6950_1_742 ec47247_6950_1_28 ec47247_6950_1_48 ec47247_6950_1_243 ec47247_6950_1_862) (ec47247_6950_1_741 ec47247_6950_1_71 ec47247_6950_1_480 ec47247_6950_1_397 ec47247_6950_1_746) ec47247_6950_1_663))

theorem ec47247_6950_1_1009 :
    @LT.lt.{0} Real Real.instLT ec47247_6950_1_162 ec47247_6950_1_500 :=
  ec47247_6950_1_190 ec47247_6950_1_666 ec47247_6950_1_668 ec47247_6950_1_162 ec47247_6950_1_500 ec47247_6950_1_237 ec47247_6950_1_353 (ec47247_6950_1_749 ec47247_6950_1_102 ec47247_6950_1_214 (nat_lit 3519) (ec47247_6950_1_741 (nat_lit 1) ec47247_6950_1_102 (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.nil (nat_lit 16124)) ec47247_6950_1_898)) (ec47247_6950_1_747 ec47247_6950_1_480 ec47247_6950_1_315 (nat_lit 256) (ec47247_6950_1_742 ec47247_6950_1_71 ec47247_6950_1_480 ec47247_6950_1_397 ec47247_6950_1_746)) (nat_lit 0) (@Eq.refl.{1} Bool Bool.true) ec47247_6950_1_1004

theorem ec47247_6950_1_1011 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec47247_6950_1_755 P) (Nat.add ec47247_6950_1_287 ec47247_6950_1_328) Bool.true :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.ofLT (ec47247_6950_1_755 P) ec47247_6950_1_162 ec47247_6950_1_500 ec47247_6950_1_287 ec47247_6950_1_328 (ec47247_6950_1_760 P ec47247_6950_1_102 ec47247_6950_1_180 (nat_lit 3519) (ec47247_6950_1_754 P (nat_lit 1) ec47247_6950_1_102 (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.nil (nat_lit 16124)) (ec47247_6950_1_905 P))) (ec47247_6950_1_758 P ec47247_6950_1_480 ec47247_6950_1_261 (nat_lit 256) (ec47247_6950_1_756 P ec47247_6950_1_28 ec47247_6950_1_480 ec47247_6950_1_243 (ec47247_6950_1_867 P))) ec47247_6950_1_1009

theorem ec47247_6950_1_1012 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec47247_6950_1_755 P) ec47247_6950_1_490 Bool.false → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec47247_6950_1_755 P) (Nat.add ec47247_6950_1_451 ec47247_6950_1_490) (Bool.or Bool.true Bool.false) :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.sum (ec47247_6950_1_755 P) ec47247_6950_1_451 ec47247_6950_1_490 Bool.true Bool.false (ec47247_6950_1_1011 P)

theorem ec47247_6950_1_1016 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec47247_6950_1_755 P) (Nat.add ec47247_6950_1_451 ec47247_6950_1_490) (Bool.or Bool.true Bool.false) :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) ↦ ec47247_6950_1_1012 P (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.mul (ec47247_6950_1_755 P) ec47247_6950_1_463 Bool.false (nat_lit 255) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.ofLE (ec47247_6950_1_755 P) ec47247_6950_1_480 (ec47247_6950_1_132 P) ec47247_6950_1_284 ec47247_6950_1_334 (ec47247_6950_1_754 P ec47247_6950_1_28 ec47247_6950_1_480 ec47247_6950_1_243 (ec47247_6950_1_867 P)) (ec47247_6950_1_756 P ec47247_6950_1_71 (ec47247_6950_1_132 P) ec47247_6950_1_598 (ec47247_6950_1_757 P)) (ec47247_6950_1_953 P)))

theorem ec47247_6950_1_1018 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters), @LT.lt.{0} Real Real.instLT ec47247_6950_1_162 (ec47247_6950_1_216 P) :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) ↦ ec47247_6950_1_190 (ec47247_6950_1_694 P) ec47247_6950_1_668 ec47247_6950_1_162 (ec47247_6950_1_216 P) ec47247_6950_1_237 ec47247_6950_1_353 (ec47247_6950_1_758 P ec47247_6950_1_102 ec47247_6950_1_214 (nat_lit 3519) (ec47247_6950_1_756 P (nat_lit 1) ec47247_6950_1_102 (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.nil (nat_lit 16124)) (ec47247_6950_1_905 P))) (ec47247_6950_1_760 P (ec47247_6950_1_132 P) ec47247_6950_1_315 (nat_lit 256) (ec47247_6950_1_754 P ec47247_6950_1_71 (ec47247_6950_1_132 P) ec47247_6950_1_598 (ec47247_6950_1_757 P))) (nat_lit 0) (@Eq.refl.{1} Bool Bool.true) (ec47247_6950_1_1016 P)

theorem ec47247_6950_1_1019 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec47247_6950_1_614 P) (Nat.add ec47247_6950_1_287 ec47247_6950_1_328) Bool.true :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.ofLT (ec47247_6950_1_614 P) ec47247_6950_1_162 (ec47247_6950_1_216 P) ec47247_6950_1_287 ec47247_6950_1_328 (ec47247_6950_1_620 P ec47247_6950_1_102 ec47247_6950_1_180 (nat_lit 3519) (ec47247_6950_1_610 P (nat_lit 1) ec47247_6950_1_102 (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.nil (nat_lit 16124)) (ec47247_6950_1_865 P))) (ec47247_6950_1_621 P (ec47247_6950_1_132 P) ec47247_6950_1_261 (nat_lit 256) (ec47247_6950_1_607 P ec47247_6950_1_28 (ec47247_6950_1_132 P) ec47247_6950_1_243 (ec47247_6950_1_840 P))) (ec47247_6950_1_1018 P)

theorem ec47247_6950_1_1020 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec47247_6950_1_614 P) ec47247_6950_1_490 Bool.false → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec47247_6950_1_614 P) (Nat.add ec47247_6950_1_451 ec47247_6950_1_490) (Bool.or Bool.true Bool.false) :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.sum (ec47247_6950_1_614 P) ec47247_6950_1_451 ec47247_6950_1_490 Bool.true Bool.false (ec47247_6950_1_1019 P)

theorem ec47247_6950_1_1021 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec47247_6950_1_614 P) (Nat.add ec47247_6950_1_451 ec47247_6950_1_490) (Bool.or Bool.true Bool.false) :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) ↦ ec47247_6950_1_1020 P (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.mul (ec47247_6950_1_614 P) ec47247_6950_1_463 Bool.false (nat_lit 255) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.ofLE (ec47247_6950_1_614 P) (ec47247_6950_1_132 P) (ec47247_6950_1_75 P) ec47247_6950_1_284 ec47247_6950_1_334 (ec47247_6950_1_610 P ec47247_6950_1_28 (ec47247_6950_1_132 P) ec47247_6950_1_243 (ec47247_6950_1_840 P)) (ec47247_6950_1_607 P ec47247_6950_1_71 (ec47247_6950_1_75 P) (ec47247_6950_1_439 P) (ec47247_6950_1_616 P)) (ec47247_6950_1_955 P)))

theorem ec47247_6950_1_1023 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters), @LT.lt.{0} Real Real.instLT ec47247_6950_1_162 (ec47247_6950_1_115 P) :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) ↦ ec47247_6950_1_190 (ec47247_6950_1_551 P) ec47247_6950_1_668 ec47247_6950_1_162 (ec47247_6950_1_115 P) ec47247_6950_1_237 ec47247_6950_1_353 (ec47247_6950_1_621 P ec47247_6950_1_102 ec47247_6950_1_214 (nat_lit 3519) (ec47247_6950_1_607 P (nat_lit 1) ec47247_6950_1_102 (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.nil (nat_lit 16124)) (ec47247_6950_1_865 P))) (ec47247_6950_1_620 P (ec47247_6950_1_75 P) ec47247_6950_1_315 (nat_lit 256) (ec47247_6950_1_610 P ec47247_6950_1_71 (ec47247_6950_1_75 P) (ec47247_6950_1_439 P) (ec47247_6950_1_616 P))) (nat_lit 0) (@Eq.refl.{1} Bool Bool.true) (ec47247_6950_1_1021 P)

theorem ec47247_6950_1_1024 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec47247_6950_1_728 P) (Nat.add ec47247_6950_1_233 ec47247_6950_1_360) Bool.true :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.ofLT (ec47247_6950_1_728 P) ec47247_6950_1_162 (ec47247_6950_1_115 P) ec47247_6950_1_233 ec47247_6950_1_360 (ec47247_6950_1_735 P ec47247_6950_1_102 ec47247_6950_1_196 (nat_lit 3519) (ec47247_6950_1_729 P (nat_lit 1) ec47247_6950_1_102 (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.nil (nat_lit 4531024)) (ec47247_6950_1_900 P))) (ec47247_6950_1_733 P (ec47247_6950_1_75 P) ec47247_6950_1_332 (nat_lit 256) (ec47247_6950_1_730 P ec47247_6950_1_54 (ec47247_6950_1_75 P) (ec47247_6950_1_571 P) (ec47247_6950_1_727 P))) (ec47247_6950_1_1023 P)

theorem ec47247_6950_1_1025 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec47247_6950_1_728 P) (Nat.mul (Nat.succ (nat_lit 299)) ec47247_6950_1_476) Bool.true :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) ↦ ec47247_6950_1_734 P ec47247_6950_1_476 Bool.true (nat_lit 299) (ec47247_6950_1_1024 P)

theorem ec47247_6950_1_1026 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec47247_6950_1_728 P) ec47247_6950_1_504 Bool.false → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec47247_6950_1_728 P) (Nat.add ec47247_6950_1_506 ec47247_6950_1_504) (Bool.or Bool.true Bool.false) :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.sum (ec47247_6950_1_728 P) ec47247_6950_1_506 ec47247_6950_1_504 Bool.true Bool.false (ec47247_6950_1_1025 P)

theorem ec47247_6950_1_1028 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec47247_6950_1_728 P) (Nat.add ec47247_6950_1_506 ec47247_6950_1_504) (Bool.or Bool.true Bool.false) :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) ↦ ec47247_6950_1_1026 P (ec47247_6950_1_734 P ec47247_6950_1_482 Bool.false (nat_lit 255) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.ofEqRev (ec47247_6950_1_728 P) (ec47247_6950_1_130 P) (ec47247_6950_1_417 P) ec47247_6950_1_351 ec47247_6950_1_275 (ec47247_6950_1_735 P (ec47247_6950_1_75 P) ec47247_6950_1_313 (nat_lit 300) (ec47247_6950_1_729 P ec47247_6950_1_54 (ec47247_6950_1_75 P) (ec47247_6950_1_571 P) (ec47247_6950_1_727 P))) (ec47247_6950_1_730 P ec47247_6950_1_39 (ec47247_6950_1_417 P) ec47247_6950_1_231 (ec47247_6950_1_857 P)) (ec47247_6950_1_338 P)))

theorem ec47247_6950_1_1033 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters), @LT.lt.{0} Real Real.instLT ec47247_6950_1_165 (ec47247_6950_1_443 P) :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.concludeLT (nat_lit 4531024) ec47247_6950_1_108 (ec47247_6950_1_646 P) (Nat.add ec47247_6950_1_506 ec47247_6950_1_504) ec47247_6950_1_165 (ec47247_6950_1_443 P) (Nat.mul (nat_lit 263925) ec47247_6950_1_195) (Nat.mul (nat_lit 64) ec47247_6950_1_282) (ec47247_6950_1_733 P ec47247_6950_1_102 ec47247_6950_1_195 (nat_lit 263925) (ec47247_6950_1_730 P (nat_lit 1) ec47247_6950_1_102 (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.nil (nat_lit 4531024)) (ec47247_6950_1_900 P))) (ec47247_6950_1_735 P (ec47247_6950_1_417 P) ec47247_6950_1_282 (nat_lit 64) (ec47247_6950_1_729 P ec47247_6950_1_39 (ec47247_6950_1_417 P) ec47247_6950_1_231 (ec47247_6950_1_857 P))) (nat_lit 3) (@Eq.refl.{1} Bool Bool.true) (ec47247_6950_1_1028 P)

theorem ec47247_6950_1_1035 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec47247_6950_1_717 P) (Nat.add ec47247_6950_1_266 ec47247_6950_1_348) Bool.true :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.ofLT (ec47247_6950_1_717 P) ec47247_6950_1_165 (ec47247_6950_1_443 P) ec47247_6950_1_266 ec47247_6950_1_348 (ec47247_6950_1_725 P ec47247_6950_1_102 ec47247_6950_1_197 (nat_lit 263925) (ec47247_6950_1_724 P (nat_lit 1) ec47247_6950_1_102 (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.nil (nat_lit 1056212)) (ec47247_6950_1_883 P))) (ec47247_6950_1_732 P (ec47247_6950_1_417 P) ec47247_6950_1_320 (nat_lit 64) (ec47247_6950_1_715 P ec47247_6950_1_58 (ec47247_6950_1_417 P) (ec47247_6950_1_401 P) (ec47247_6950_1_721 P))) (ec47247_6950_1_1033 P)

theorem ec47247_6950_1_1036 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec47247_6950_1_717 P) ec47247_6950_1_489 Bool.false → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec47247_6950_1_717 P) (Nat.add ec47247_6950_1_470 ec47247_6950_1_489) (Bool.or Bool.true Bool.false) :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.sum (ec47247_6950_1_717 P) ec47247_6950_1_470 ec47247_6950_1_489 Bool.true Bool.false (ec47247_6950_1_1035 P)

end OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport
end
end

section
-- module Solutions.OAIQ844VE.EffectiveVojta_Obstruction_TransportSchedule
attribute [-instance] _root_.AlgebraicGeometry.AffineSpace.instSmoothOverSchemeInferInstanceOverClass_solutions _root_.AlgebraicGeometry.IsSchemeTheoreticallyDominant.instToImage_solutions _root_.AlgebraicGeometry.Scheme.IdealSheafData.instIsIntegralSubschemeVanishingIdealClosureCarrierCarrierCommRingCatSingletonSet_solutions _root_.AlgebraicGeometry.Scheme.IdealSheafData.instIsReducedSubschemeVanishingIdeal_solutions _root_.AlgebraicGeometry.flat_fromSpecStalk _root_.DualNumber.localRing _root_.OAI.NumberTheory.Transcendence.Deep.instPreservesLimitsOfShapeArrowLeftFunc_solutions _root_.OAI.NumberTheory.Transcendence.Deep.instPreservesLimitsOfShapeArrowRightFunc_solutions _root_.OAI.NumberTheory.Transcendence.GA.Piece.instNatCastDeg0 _root_.OAI.NumberTheory.Transcendence.GA.Piece.instOneDeg0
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

namespace Range

variable {P} {u : ℝ} (h : Range P u)
include h

omit h in
@[reducible] noncomputable def ec91734_3117_1_661 :
    Nat :=
  ec91734_3117_1_654 (nat_lit 1)

omit h in
@[reducible] noncomputable def ec91734_3117_1_665 :
    Nat :=
  ec91734_3117_1_653 (nat_lit 1)

omit h in
@[reducible] noncomputable def ec91734_3117_1_671 :
    Nat :=
  ec91734_3117_1_653 ec91734_3117_1_7

omit h in
@[reducible] noncomputable def ec91734_3117_1_672 :
    Nat :=
  Nat.mul (nat_lit 1048576) ec91734_3117_1_665

omit h in
@[reducible] noncomputable def ec91734_3117_1_673 :
    Nat :=
  Nat.add (nat_lit 0) ec91734_3117_1_665

omit h in
@[reducible] noncomputable def ec91734_3117_1_674 :
    Nat :=
  Nat.mul (nat_lit 69) ec91734_3117_1_661

omit h in
@[reducible] noncomputable def ec91734_3117_1_677 :
    Nat :=
  ec91734_3117_1_654 ec91734_3117_1_7

omit h in
@[reducible] noncomputable def ec91734_3117_1_684 :
    Nat :=
  Nat.mul (nat_lit 100) ec91734_3117_1_671

omit h in
@[reducible] noncomputable def ec91734_3117_1_685 :
    Nat :=
  Nat.mul (nat_lit 594) ec91734_3117_1_677

omit h in
@[reducible] noncomputable def ec91734_3117_1_686 :
    Nat :=
  ec91734_3117_1_653 ec91734_3117_1_112

omit h in
@[reducible] noncomputable def ec91734_3117_1_689 :
    Nat :=
  ec91734_3117_1_654 ec91734_3117_1_112

omit h in
@[reducible] noncomputable def ec91734_3117_1_695 :
    Nat :=
  Nat.mul (Nat.succ (nat_lit 5941872634880970960605790966)) ec91734_3117_1_673

omit h in
@[reducible] noncomputable def ec91734_3117_1_696 :
    Nat :=
  ec91734_3117_1_653 ec91734_3117_1_160

omit h in
@[reducible] noncomputable def ec91734_3117_1_698 :
    Nat :=
  Nat.mul (nat_lit 18446744073709551616) ec91734_3117_1_689

omit h in
@[reducible] noncomputable def ec91734_3117_1_700 :
    Nat :=
  ec91734_3117_1_654 ec91734_3117_1_160

omit h in
@[reducible] noncomputable def ec91734_3117_1_711 :
    Nat :=
  ec91734_3117_1_653 ec91734_3117_1_232

omit h in
@[reducible] noncomputable def ec91734_3117_1_714 :
    Nat :=
  ec91734_3117_1_654 ec91734_3117_1_232

omit h in
@[reducible] noncomputable def ec91734_3117_1_715 :
    Nat :=
  ec91734_3117_1_654 ec91734_3117_1_284

omit h in
@[reducible] noncomputable def ec91734_3117_1_717 :
    Nat :=
  Nat.mul (nat_lit 10000) ec91734_3117_1_711

omit h in
@[reducible] noncomputable def ec91734_3117_1_718 :
    Nat :=
  ec91734_3117_1_653 ec91734_3117_1_284

omit h in
@[reducible] noncomputable def ec91734_3117_1_721 :
    Nat :=
  ec91734_3117_1_654 ec91734_3117_1_331

omit h in
@[reducible] noncomputable def ec91734_3117_1_722 :
    Nat :=
  ec91734_3117_1_653 ec91734_3117_1_331

omit h in
@[reducible] noncomputable def ec91734_3117_1_723 :
    Nat :=
  Nat.mul (nat_lit 230) ec91734_3117_1_715

omit h in
@[reducible] noncomputable def ec91734_3117_1_727 :
    Nat :=
  ec91734_3117_1_654 ec91734_3117_1_370

omit h in
@[reducible] noncomputable def ec91734_3117_1_728 :
    Nat :=
  ec91734_3117_1_653 ec91734_3117_1_370

omit h in
@[reducible] noncomputable def ec91734_3117_1_737 :
    Nat :=
  ec91734_3117_1_654 ec91734_3117_1_395

omit h in
@[reducible] noncomputable def ec91734_3117_1_739 :
    Nat :=
  ec91734_3117_1_653 ec91734_3117_1_395

omit h in
@[reducible] noncomputable def ec91734_3117_1_753 :
    Nat :=
  ec91734_3117_1_654 ec91734_3117_1_410

omit h in
@[reducible] noncomputable def ec91734_3117_1_754 :
    Nat :=
  ec91734_3117_1_653 ec91734_3117_1_410

omit h in
@[reducible] noncomputable def ec91734_3117_1_762 :
    Nat :=
  ec91734_3117_1_653 ec91734_3117_1_431

omit h in
@[reducible] noncomputable def ec91734_3117_1_763 :
    Nat :=
  ec91734_3117_1_654 ec91734_3117_1_431

omit h in
@[reducible] noncomputable def ec91734_3117_1_767 :
    Nat :=
  ec91734_3117_1_654 ec91734_3117_1_440

omit h in
@[reducible] noncomputable def ec91734_3117_1_768 :
    Nat :=
  ec91734_3117_1_653 ec91734_3117_1_440

omit h in
@[reducible] noncomputable def ec91734_3117_1_769 :
    Nat :=
  ec91734_3117_1_654 ec91734_3117_1_464

omit h in
@[reducible] noncomputable def ec91734_3117_1_770 :
    Nat :=
  ec91734_3117_1_653 ec91734_3117_1_464

omit h in
@[reducible] noncomputable def ec91734_3117_1_774 :
    Nat :=
  Nat.mul (nat_lit 65536) ec91734_3117_1_769

omit h in
@[reducible] noncomputable def ec91734_3117_1_775 :
    Nat :=
  ec91734_3117_1_654 ec91734_3117_1_470

omit h in
@[reducible] noncomputable def ec91734_3117_1_776 :
    Nat :=
  ec91734_3117_1_653 ec91734_3117_1_470

omit h in
@[reducible] noncomputable def ec91734_3117_1_779 :
    Nat :=
  ec91734_3117_1_653 ec91734_3117_1_489

omit h in
@[reducible] noncomputable def ec91734_3117_1_780 :
    Nat :=
  ec91734_3117_1_654 ec91734_3117_1_489

omit h in
@[reducible] noncomputable def ec91734_3117_1_784 :
    Nat :=
  ec91734_3117_1_654 ec91734_3117_1_504

omit h in
@[reducible] noncomputable def ec91734_3117_1_787 :
    Nat :=
  ec91734_3117_1_653 ec91734_3117_1_504

omit h in
@[reducible] noncomputable def ec91734_3117_1_790 :
    Nat :=
  ec91734_3117_1_653 ec91734_3117_1_510

omit h in
@[reducible] noncomputable def ec91734_3117_1_791 :
    Nat :=
  ec91734_3117_1_654 ec91734_3117_1_510

omit h in
@[reducible] noncomputable def ec91734_3117_1_793 :
    Nat :=
  ec91734_3117_1_654 ec91734_3117_1_522

omit h in
@[reducible] noncomputable def ec91734_3117_1_794 :
    Nat :=
  ec91734_3117_1_653 ec91734_3117_1_522

omit h in
@[reducible] noncomputable def ec91734_3117_1_796 :
    Nat :=
  ec91734_3117_1_654 ec91734_3117_1_535

omit h in
@[reducible] noncomputable def ec91734_3117_1_797 :
    Nat :=
  Nat.mul (nat_lit 4) ec91734_3117_1_794

omit h in
@[reducible] noncomputable def ec91734_3117_1_798 :
    Nat :=
  ec91734_3117_1_653 ec91734_3117_1_535

omit h in
@[reducible] noncomputable def ec91734_3117_1_799 :
    Nat :=
  Nat.mul (nat_lit 3) ec91734_3117_1_794

omit h in
@[reducible] noncomputable def ec91734_3117_1_800 :
    Nat :=
  Nat.mul (nat_lit 6) ec91734_3117_1_793

omit h in
@[reducible] noncomputable def ec91734_3117_1_805 :
    Nat :=
  ec91734_3117_1_654 ec91734_3117_1_542

omit h in
@[reducible] noncomputable def ec91734_3117_1_806 :
    Nat :=
  ec91734_3117_1_654 ec91734_3117_1_563

omit h in
@[reducible] noncomputable def ec91734_3117_1_807 :
    Nat :=
  ec91734_3117_1_653 ec91734_3117_1_563

omit h in
@[reducible] noncomputable def ec91734_3117_1_813 :
    Nat :=
  ec91734_3117_1_653 ec91734_3117_1_588

omit h in
@[reducible] noncomputable def ec91734_3117_1_814 :
    Nat :=
  ec91734_3117_1_654 ec91734_3117_1_588

omit h in
@[reducible] noncomputable def ec91734_3117_1_815 :
    Nat :=
  ec91734_3117_1_654 ec91734_3117_1_592

omit h in
@[reducible] noncomputable def ec91734_3117_1_816 :
    Nat :=
  ec91734_3117_1_653 ec91734_3117_1_592

omit h in
@[reducible] noncomputable def ec91734_3117_1_819 :
    Nat :=
  ec91734_3117_1_653 ec91734_3117_1_603

omit h in
@[reducible] noncomputable def ec91734_3117_1_820 :
    Nat :=
  ec91734_3117_1_654 ec91734_3117_1_603

omit h in
@[reducible] noncomputable def ec91734_3117_1_822 :
    Nat :=
  ec91734_3117_1_653 ec91734_3117_1_608

omit h in
@[reducible] noncomputable def ec91734_3117_1_824 :
    Nat :=
  ec91734_3117_1_654 ec91734_3117_1_608

omit h in
@[reducible] noncomputable def ec91734_3117_1_827 :
    Nat :=
  ec91734_3117_1_654 ec91734_3117_1_613

omit h in
@[reducible] noncomputable def ec91734_3117_1_830 :
    Nat :=
  ec91734_3117_1_653 ec91734_3117_1_613

omit h in
@[reducible] noncomputable def ec91734_3117_1_831 :
    Nat :=
  ec91734_3117_1_654 ec91734_3117_1_623

omit h in
@[reducible] noncomputable def ec91734_3117_1_833 :
    Nat :=
  ec91734_3117_1_653 ec91734_3117_1_623

omit h in
@[reducible] noncomputable def ec91734_3117_1_834 :
    Nat :=
  Nat.mul (nat_lit 256) ec91734_3117_1_833

omit h in
@[reducible] noncomputable def ec91734_3117_1_835 :
    Nat :=
  Nat.mul (nat_lit 6) ec91734_3117_1_831

omit h in
@[reducible] noncomputable def ec91734_3117_1_836 :
    Nat :=
  Nat.mul (nat_lit 4) ec91734_3117_1_833

omit h in
@[reducible] noncomputable def ec91734_3117_1_843 :
    Nat :=
  Nat.add ec91734_3117_1_698 ec91734_3117_1_665

omit h in
@[reducible] noncomputable def ec91734_3117_1_844 :
    Nat :=
  Nat.add ec91734_3117_1_674 ec91734_3117_1_684

omit h in
@[reducible] noncomputable def ec91734_3117_1_845 :
    Nat :=
  Nat.mul (Nat.succ (nat_lit 86552112759004879564832767)) ec91734_3117_1_844

omit h in
@[reducible] noncomputable def ec91734_3117_1_846 :
    Nat :=
  Nat.mul (Nat.succ (nat_lit 15624)) ec91734_3117_1_843

omit h in
@[reducible] noncomputable def ec91734_3117_1_851 :
    Nat :=
  Nat.add ec91734_3117_1_714 ec91734_3117_1_686

omit h in
@[reducible] noncomputable def ec91734_3117_1_853 :
    Nat :=
  Nat.mul (Nat.succ (nat_lit 288230376151711743999999)) ec91734_3117_1_851

omit h in
@[reducible] noncomputable def ec91734_3117_1_854 :
    Nat :=
  Nat.add ec91734_3117_1_700 ec91734_3117_1_717

omit h in
@[reducible] noncomputable def ec91734_3117_1_859 :
    Nat :=
  ec91734_3117_1_16 ec91734_3117_1_854

omit h in
@[reducible] noncomputable def ec91734_3117_1_872 :
    Nat :=
  Nat.add ec91734_3117_1_768 ec91734_3117_1_672

omit h in
@[reducible] noncomputable def ec91734_3117_1_873 :
    Nat :=
  Nat.add ec91734_3117_1_696 ec91734_3117_1_762

omit h in
@[reducible] noncomputable def ec91734_3117_1_874 :
    Nat :=
  Nat.add ec91734_3117_1_721 ec91734_3117_1_728

omit h in
@[reducible] noncomputable def ec91734_3117_1_876 :
    Nat :=
  ec91734_3117_1_16 ec91734_3117_1_873

omit h in
@[reducible] noncomputable def ec91734_3117_1_877 :
    Nat :=
  ec91734_3117_1_16 ec91734_3117_1_874

omit h in
@[reducible] noncomputable def ec91734_3117_1_884 :
    Nat :=
  Nat.add ec91734_3117_1_727 ec91734_3117_1_767

omit h in
@[reducible] noncomputable def ec91734_3117_1_885 :
    Nat :=
  Nat.add ec91734_3117_1_677 ec91734_3117_1_794

omit h in
@[reducible] noncomputable def ec91734_3117_1_886 :
    Nat :=
  Nat.add ec91734_3117_1_723 ec91734_3117_1_770

omit h in
@[reducible] noncomputable def ec91734_3117_1_890 :
    Nat :=
  Nat.add ec91734_3117_1_753 ec91734_3117_1_763

omit h in
@[reducible] noncomputable def ec91734_3117_1_893 :
    Nat :=
  ec91734_3117_1_16 ec91734_3117_1_884

omit h in
@[reducible] noncomputable def ec91734_3117_1_894 :
    Nat :=
  Nat.mul (Nat.succ (nat_lit 2606745923844555160734924799)) ec91734_3117_1_885

omit h in
@[reducible] noncomputable def ec91734_3117_1_895 :
    Nat :=
  Nat.mul (Nat.succ (nat_lit 1888946593147858085478399)) ec91734_3117_1_886

omit h in
@[reducible] noncomputable def ec91734_3117_1_896 :
    Nat :=
  Nat.add ec91734_3117_1_784 ec91734_3117_1_718

omit h in
@[reducible] noncomputable def ec91734_3117_1_901 :
    Nat :=
  Nat.mul (Nat.succ (nat_lit 434457716424007359660031999)) ec91734_3117_1_896

omit h in
@[reducible] noncomputable def ec91734_3117_1_903 :
    Nat :=
  Nat.add ec91734_3117_1_775 ec91734_3117_1_754

omit h in
@[reducible] noncomputable def ec91734_3117_1_906 :
    Nat :=
  ec91734_3117_1_16 ec91734_3117_1_903

omit h in
@[reducible] noncomputable def ec91734_3117_1_915 :
    Nat :=
  Nat.add ec91734_3117_1_805 ec91734_3117_1_722

omit h in
@[reducible] noncomputable def ec91734_3117_1_920 :
    Nat :=
  ec91734_3117_1_16 ec91734_3117_1_915

omit h in
@[reducible] noncomputable def ec91734_3117_1_921 :
    Nat :=
  Nat.add ec91734_3117_1_779 ec91734_3117_1_776

omit h in
@[reducible] noncomputable def ec91734_3117_1_922 :
    Nat :=
  Nat.add ec91734_3117_1_737 ec91734_3117_1_807

omit h in
@[reducible] noncomputable def ec91734_3117_1_923 :
    Nat :=
  ec91734_3117_1_16 ec91734_3117_1_921

omit h in
@[reducible] noncomputable def ec91734_3117_1_925 :
    Nat :=
  ec91734_3117_1_16 ec91734_3117_1_922

omit h in
@[reducible] noncomputable def ec91734_3117_1_926 :
    Nat :=
  Nat.add ec91734_3117_1_685 ec91734_3117_1_834

omit h in
@[reducible] noncomputable def ec91734_3117_1_927 :
    Nat :=
  Nat.add ec91734_3117_1_787 ec91734_3117_1_790

omit h in
@[reducible] noncomputable def ec91734_3117_1_928 :
    Nat :=
  Nat.mul (Nat.succ (nat_lit 10182601602787765649407999)) ec91734_3117_1_926

omit h in
@[reducible] noncomputable def ec91734_3117_1_930 :
    Nat :=
  Nat.add ec91734_3117_1_796 ec91734_3117_1_787

omit h in
@[reducible] noncomputable def ec91734_3117_1_931 :
    Nat :=
  Nat.add ec91734_3117_1_791 ec91734_3117_1_799

omit h in
@[reducible] noncomputable def ec91734_3117_1_933 :
    Nat :=
  ec91734_3117_1_0 ec91734_3117_1_930

omit h in
@[reducible] noncomputable def ec91734_3117_1_934 :
    Nat :=
  ec91734_3117_1_16 ec91734_3117_1_931

omit h in
@[reducible] noncomputable def ec91734_3117_1_935 :
    Nat :=
  Nat.add ec91734_3117_1_695 ec91734_3117_1_845

omit h in
@[reducible] noncomputable def ec91734_3117_1_936 :
    Nat :=
  Nat.add ec91734_3117_1_814 ec91734_3117_1_798

omit h in
@[reducible] noncomputable def ec91734_3117_1_939 :
    Nat :=
  ec91734_3117_1_0 ec91734_3117_1_936

omit h in
@[reducible] noncomputable def ec91734_3117_1_941 :
    Nat :=
  Nat.add ec91734_3117_1_800 ec91734_3117_1_824

omit h in
@[reducible] noncomputable def ec91734_3117_1_942 :
    Nat :=
  Nat.add ec91734_3117_1_806 ec91734_3117_1_815

omit h in
@[reducible] noncomputable def ec91734_3117_1_944 :
    Nat :=
  Nat.add ec91734_3117_1_797 ec91734_3117_1_830

omit h in
@[reducible] noncomputable def ec91734_3117_1_947 :
    Nat :=
  Nat.add ec91734_3117_1_819 ec91734_3117_1_816

omit h in
@[reducible] noncomputable def ec91734_3117_1_949 :
    Nat :=
  ec91734_3117_1_16 ec91734_3117_1_947

omit h in
@[reducible] noncomputable def ec91734_3117_1_953 :
    Nat :=
  Nat.add ec91734_3117_1_835 ec91734_3117_1_822

omit h in
@[reducible] noncomputable def ec91734_3117_1_954 :
    Nat :=
  Nat.add ec91734_3117_1_827 ec91734_3117_1_836

omit h in
@[reducible] noncomputable def ec91734_3117_1_955 :
    Nat :=
  ec91734_3117_1_0 ec91734_3117_1_953

omit h in
@[reducible] noncomputable def ec91734_3117_1_956 :
    Nat :=
  Nat.add ec91734_3117_1_774 ec91734_3117_1_872

omit h in
@[reducible] noncomputable def ec91734_3117_1_957 :
    Nat :=
  ec91734_3117_1_16 ec91734_3117_1_954

omit h in
@[reducible] noncomputable def ec91734_3117_1_958 :
    Nat :=
  ec91734_3117_1_16 ec91734_3117_1_956

omit h in
@[reducible] noncomputable def ec91734_3117_1_959 :
    Nat :=
  Nat.add ec91734_3117_1_890 ec91734_3117_1_739

omit h in
@[reducible] noncomputable def ec91734_3117_1_964 :
    Nat :=
  ec91734_3117_1_16 ec91734_3117_1_959

omit h in
@[reducible] noncomputable def ec91734_3117_1_975 :
    Nat :=
  Nat.add ec91734_3117_1_780 ec91734_3117_1_927

omit h in
@[reducible] noncomputable def ec91734_3117_1_976 :
    Nat :=
  ec91734_3117_1_16 ec91734_3117_1_975

omit h in
@[reducible] noncomputable def ec91734_3117_1_981 :
    Nat :=
  Nat.add ec91734_3117_1_853 ec91734_3117_1_877

omit h in
@[reducible] noncomputable def ec91734_3117_1_984 :
    Nat :=
  Nat.add ec91734_3117_1_859 ec91734_3117_1_893

omit h in
@[reducible] noncomputable def ec91734_3117_1_985 :
    Nat :=
  Nat.add ec91734_3117_1_920 ec91734_3117_1_846

omit h in
@[reducible] noncomputable def ec91734_3117_1_989 :
    Nat :=
  Nat.add ec91734_3117_1_876 ec91734_3117_1_895

omit h in
@[reducible] noncomputable def ec91734_3117_1_991 :
    Nat :=
  Nat.add ec91734_3117_1_941 ec91734_3117_1_813

omit h in
@[reducible] noncomputable def ec91734_3117_1_993 :
    Nat :=
  ec91734_3117_1_0 ec91734_3117_1_991

omit h in
@[reducible] noncomputable def ec91734_3117_1_994 :
    Nat :=
  Nat.add ec91734_3117_1_820 ec91734_3117_1_944

omit h in
@[reducible] noncomputable def ec91734_3117_1_997 :
    Nat :=
  ec91734_3117_1_16 ec91734_3117_1_994

omit h in
@[reducible] noncomputable def ec91734_3117_1_1001 :
    Nat :=
  Nat.add ec91734_3117_1_894 ec91734_3117_1_939

omit h in
@[reducible] noncomputable def ec91734_3117_1_1002 :
    Nat :=
  Nat.add ec91734_3117_1_923 ec91734_3117_1_934

omit h in
@[reducible] noncomputable def ec91734_3117_1_1004 :
    Nat :=
  Nat.add ec91734_3117_1_928 ec91734_3117_1_935

omit h in
@[reducible] noncomputable def ec91734_3117_1_1007 :
    Nat :=
  Nat.add ec91734_3117_1_925 ec91734_3117_1_964

omit h in
@[reducible] noncomputable def ec91734_3117_1_1008 :
    Nat :=
  Nat.add ec91734_3117_1_933 ec91734_3117_1_958

omit h in
@[reducible] noncomputable def ec91734_3117_1_1009 :
    Nat :=
  Nat.add ec91734_3117_1_901 ec91734_3117_1_976

omit h in
@[reducible] noncomputable def ec91734_3117_1_1012 :
    Nat :=
  Nat.add ec91734_3117_1_955 ec91734_3117_1_957

omit h in
@[reducible] noncomputable def ec91734_3117_1_1014 :
    Nat :=
  Nat.add ec91734_3117_1_906 ec91734_3117_1_989

omit h in
@[reducible] noncomputable def ec91734_3117_1_1020 :
    Nat :=
  Nat.add ec91734_3117_1_949 ec91734_3117_1_997

omit h in
@[reducible] noncomputable def ec91734_3117_1_1021 :
    Nat :=
  Nat.add ec91734_3117_1_981 ec91734_3117_1_984

omit h in
@[reducible] noncomputable def ec91734_3117_1_1028 :
    Nat :=
  Nat.add ec91734_3117_1_1002 ec91734_3117_1_1001

omit h in
@[reducible] noncomputable def ec91734_3117_1_1034 :
    Nat :=
  Nat.add ec91734_3117_1_993 ec91734_3117_1_1020

omit h in
@[reducible] noncomputable def ec91734_3117_1_1035 :
    Nat :=
  Nat.add ec91734_3117_1_1009 ec91734_3117_1_1007

omit h in
@[reducible] noncomputable def ec91734_3117_1_1037 :
    Nat :=
  Nat.add ec91734_3117_1_1012 ec91734_3117_1_1008

omit h in
@[reducible] noncomputable def ec91734_3117_1_1040 :
    Nat :=
  Nat.add ec91734_3117_1_1004 ec91734_3117_1_1021

omit h in
@[reducible] noncomputable def ec91734_3117_1_1044 :
    Nat :=
  Nat.add ec91734_3117_1_1014 ec91734_3117_1_1028

omit h in
@[reducible] noncomputable def ec91734_3117_1_1074 :
    Nat :=
  Nat.add ec91734_3117_1_1034 ec91734_3117_1_1037

omit h in
theorem ec91734_3117_1_1075 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (u : Real) (n : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec91734_3117_1_1059 P u) ec91734_3117_1_73 ec91734_3117_1_794 → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec91734_3117_1_1059 P u) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale n ec91734_3117_1_73) (Nat.mul n ec91734_3117_1_794) :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (u : Real) ↦ ec91734_3117_1_1068 P u ec91734_3117_1_73 ec91734_3117_1_794

omit h in
theorem ec91734_3117_1_1076 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (u : Real) (n : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec91734_3117_1_1059 P u) ec91734_3117_1_76 ec91734_3117_1_833 → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec91734_3117_1_1059 P u) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale n ec91734_3117_1_76) (Nat.mul n ec91734_3117_1_833) :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (u : Real) ↦ ec91734_3117_1_1068 P u ec91734_3117_1_76 ec91734_3117_1_833

omit h in
@[reducible] noncomputable def ec91734_3117_1_1078 :
    Nat :=
  Nat.add ec91734_3117_1_1040 ec91734_3117_1_1044

omit h in
theorem ec91734_3117_1_1086 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (u : Real), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec91734_3117_1_1059 P u) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale (nat_lit 4) ec91734_3117_1_76) ec91734_3117_1_836 → @Eq.{1} Real ec91734_3117_1_72 (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale (nat_lit 4) ec91734_3117_1_76) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec91734_3117_1_1059 P u) (Nat.add ec91734_3117_1_827 ec91734_3117_1_836) Bool.false :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (u : Real) ↦ ec91734_3117_1_1072 P u ec91734_3117_1_72 (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale (nat_lit 4) ec91734_3117_1_76) ec91734_3117_1_827 ec91734_3117_1_836 (ec91734_3117_1_1062 P u ec91734_3117_1_613 ec91734_3117_1_72 (ec91734_3117_1_1054 P u) (ec91734_3117_1_1081 P u))

omit h in
theorem ec91734_3117_1_1108 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (u : Real), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec91734_3117_1_1059 P u) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg ec91734_3117_1_64)) ec91734_3117_1_819 :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (u : Real) ↦ ec91734_3117_1_1069 P u ec91734_3117_1_64 ec91734_3117_1_819 (ec91734_3117_1_1104 P u)

omit h in
theorem ec91734_3117_1_1110 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (u : Real), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec91734_3117_1_1059 P u) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.add ec91734_3117_1_118 ec91734_3117_1_72) ec91734_3117_1_944 → @Eq.{1} Real ec91734_3117_1_64 (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.add ec91734_3117_1_118 ec91734_3117_1_72) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec91734_3117_1_1059 P u) (Nat.add ec91734_3117_1_820 ec91734_3117_1_944) Bool.false :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (u : Real) ↦ ec91734_3117_1_1072 P u ec91734_3117_1_64 (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.add ec91734_3117_1_118 ec91734_3117_1_72) ec91734_3117_1_820 ec91734_3117_1_944 (ec91734_3117_1_1106 P u)

omit h in
theorem ec91734_3117_1_1113 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (u : Real), @Eq.{1} Real ec91734_3117_1_72 (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale (nat_lit 4) ec91734_3117_1_76) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec91734_3117_1_1059 P u) (Nat.add ec91734_3117_1_827 ec91734_3117_1_836) Bool.false :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (u : Real) ↦ ec91734_3117_1_1086 P u (ec91734_3117_1_1076 P u (nat_lit 4) (ec91734_3117_1_1082 P u))

omit h in
theorem ec91734_3117_1_1114 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (u : Real), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec91734_3117_1_1059 P u) (Nat.add ec91734_3117_1_827 ec91734_3117_1_836) Bool.false :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (u : Real) ↦ ec91734_3117_1_1113 P u (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.Scale.Kpower Bool.false (nat_lit 625) (nat_lit 4) (nat_lit 5) (@Eq.refl.{1} Bool Bool.true))

omit h in
theorem ec91734_3117_1_1125 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (u : Real), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec91734_3117_1_1059 P u) ec91734_3117_1_74 ec91734_3117_1_816 → @Eq.{1} Real ec91734_3117_1_74 (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg ec91734_3117_1_64) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec91734_3117_1_1059 P u) (Nat.add ec91734_3117_1_819 ec91734_3117_1_816) Bool.false :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (u : Real) ↦ ec91734_3117_1_1070 P u (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg ec91734_3117_1_64) ec91734_3117_1_74 ec91734_3117_1_819 ec91734_3117_1_816 (ec91734_3117_1_1108 P u)

omit h in
theorem ec91734_3117_1_1126 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (u : Real), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec91734_3117_1_1059 P u) (Nat.mul (Nat.succ (nat_lit 28823037615171174399)) ec91734_3117_1_954) Bool.false :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (u : Real) ↦ ec91734_3117_1_1063 P u ec91734_3117_1_954 Bool.false (nat_lit 28823037615171174399) (ec91734_3117_1_1114 P u)

omit h in
theorem ec91734_3117_1_1129 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (u : Real), @Eq.{1} Real ec91734_3117_1_63 ec91734_3117_1_125 → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec91734_3117_1_1059 P u) (Nat.add ec91734_3117_1_835 ec91734_3117_1_822) Bool.false :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (u : Real) ↦ ec91734_3117_1_1070 P u ec91734_3117_1_125 ec91734_3117_1_63 ec91734_3117_1_835 ec91734_3117_1_822 (ec91734_3117_1_1067 P u ec91734_3117_1_76 ec91734_3117_1_831 (nat_lit 6) (ec91734_3117_1_1062 P u ec91734_3117_1_623 ec91734_3117_1_76 (ec91734_3117_1_1055 P u) (ec91734_3117_1_1060 P u))) (ec91734_3117_1_1094 P u)

omit h in
theorem ec91734_3117_1_1130 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (u : Real), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec91734_3117_1_1059 P u) (Nat.add ec91734_3117_1_835 ec91734_3117_1_822) Bool.false :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (u : Real) ↦ ec91734_3117_1_1129 P u ec91734_3117_1_193

omit h in
theorem ec91734_3117_1_1141 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (u : Real), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec91734_3117_1_1059 P u) (Nat.mul (Nat.succ (nat_lit 434457687600969744488857599)) ec91734_3117_1_953) Bool.false :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (u : Real) ↦ ec91734_3117_1_1063 P u ec91734_3117_1_953 Bool.false (nat_lit 434457687600969744488857599) (ec91734_3117_1_1130 P u)

omit h in
theorem ec91734_3117_1_1143 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (u : Real), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec91734_3117_1_1059 P u) ec91734_3117_1_471 ec91734_3117_1_798 → @Eq.{1} Real ec91734_3117_1_471 ec91734_3117_1_66 → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec91734_3117_1_1059 P u) (Nat.add ec91734_3117_1_814 ec91734_3117_1_798) Bool.false :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (u : Real) ↦ ec91734_3117_1_1070 P u ec91734_3117_1_66 ec91734_3117_1_471 ec91734_3117_1_814 ec91734_3117_1_798 (ec91734_3117_1_1133 P u)

omit h in
theorem ec91734_3117_1_1149 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (u : Real), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec91734_3117_1_1059 P u) ec91734_3117_1_957 Bool.false → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec91734_3117_1_1059 P u) (Nat.add ec91734_3117_1_955 ec91734_3117_1_957) (Bool.or Bool.false Bool.false) :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (u : Real) ↦ ec91734_3117_1_1064 P u ec91734_3117_1_955 ec91734_3117_1_957 Bool.false Bool.false (ec91734_3117_1_1141 P u)

omit h in
theorem ec91734_3117_1_1160 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (u : Real), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec91734_3117_1_1059 P u) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg ec91734_3117_1_74) ec91734_3117_1_815 → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec91734_3117_1_1059 P u) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.add (ec91734_3117_1_680 P) ec91734_3117_1_74)) (Nat.add ec91734_3117_1_806 ec91734_3117_1_815) :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (u : Real) ↦ ec91734_3117_1_1065 P u (ec91734_3117_1_680 P) ec91734_3117_1_74 ec91734_3117_1_806 ec91734_3117_1_815 (ec91734_3117_1_1155 P u)

omit h in
theorem ec91734_3117_1_1168 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (u : Real), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec91734_3117_1_1059 P u) (ec91734_3117_1_469 P) ec91734_3117_1_722 → @LE.le.{0} Real Real.instLE (ec91734_3117_1_94 P u) (ec91734_3117_1_469 P) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec91734_3117_1_1059 P u) (Nat.add ec91734_3117_1_805 ec91734_3117_1_722) Bool.false :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (u : Real) ↦ ec91734_3117_1_1073 P u (ec91734_3117_1_94 P u) (ec91734_3117_1_469 P) ec91734_3117_1_805 ec91734_3117_1_722 (ec91734_3117_1_1163 P u)

omit h in
theorem ec91734_3117_1_1173 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (u : Real), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec91734_3117_1_1059 P u) (ec91734_3117_1_136 P) ec91734_3117_1_787 → @LE.le.{0} Real Real.instLE ec91734_3117_1_471 (ec91734_3117_1_136 P) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec91734_3117_1_1059 P u) (Nat.add ec91734_3117_1_796 ec91734_3117_1_787) Bool.false :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (u : Real) ↦ ec91734_3117_1_1073 P u ec91734_3117_1_471 (ec91734_3117_1_136 P) ec91734_3117_1_796 ec91734_3117_1_787 (ec91734_3117_1_1170 P u)

omit h in
theorem ec91734_3117_1_1178 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (u : Real), @Eq.{1} Real ec91734_3117_1_74 (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg ec91734_3117_1_64) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec91734_3117_1_1059 P u) (Nat.add ec91734_3117_1_819 ec91734_3117_1_816) Bool.false :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (u : Real) ↦ ec91734_3117_1_1125 P u (ec91734_3117_1_1118 P u)

omit h in
theorem ec91734_3117_1_1179 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (u : Real), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec91734_3117_1_1059 P u) (Nat.add ec91734_3117_1_819 ec91734_3117_1_816) Bool.false :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (u : Real) ↦ ec91734_3117_1_1178 P u (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.Scale.Kinv Bool.false (nat_lit 10000))

omit h in
theorem ec91734_3117_1_1180 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (u : Real), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec91734_3117_1_1059 P u) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale (nat_lit 4) ec91734_3117_1_73) (Nat.mul (nat_lit 4) ec91734_3117_1_794) :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (u : Real) ↦ ec91734_3117_1_1075 P u (nat_lit 4) (ec91734_3117_1_1175 P u)

omit h in
theorem ec91734_3117_1_1181 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (u : Real), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec91734_3117_1_1059 P u) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale (nat_lit 6) ec91734_3117_1_73)) (Nat.mul (nat_lit 6) ec91734_3117_1_793) :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (u : Real) ↦ ec91734_3117_1_1067 P u ec91734_3117_1_73 ec91734_3117_1_793 (nat_lit 6) (ec91734_3117_1_1177 P u)

omit h in
theorem ec91734_3117_1_1186 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (u : Real), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec91734_3117_1_1059 P u) (Nat.mul (Nat.succ (nat_lit 28823037615171174399)) ec91734_3117_1_947) Bool.false :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (u : Real) ↦ ec91734_3117_1_1063 P u ec91734_3117_1_947 Bool.false (nat_lit 28823037615171174399) (ec91734_3117_1_1179 P u)

omit h in
theorem ec91734_3117_1_1187 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (u : Real), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec91734_3117_1_1059 P u) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg ec91734_3117_1_63) ec91734_3117_1_824 → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec91734_3117_1_1059 P u) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.add ec91734_3117_1_117 ec91734_3117_1_63)) (Nat.add ec91734_3117_1_800 ec91734_3117_1_824) :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (u : Real) ↦ ec91734_3117_1_1065 P u ec91734_3117_1_117 ec91734_3117_1_63 ec91734_3117_1_800 ec91734_3117_1_824 (ec91734_3117_1_1181 P u)

omit h in
theorem ec91734_3117_1_1188 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (u : Real), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec91734_3117_1_1059 P u) ec91734_3117_1_72 ec91734_3117_1_830 → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec91734_3117_1_1059 P u) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.add ec91734_3117_1_118 ec91734_3117_1_72) (Nat.add ec91734_3117_1_797 ec91734_3117_1_830) :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (u : Real) ↦ ec91734_3117_1_1071 P u ec91734_3117_1_118 ec91734_3117_1_72 ec91734_3117_1_797 ec91734_3117_1_830 (ec91734_3117_1_1180 P u)

omit h in
theorem ec91734_3117_1_1193 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (u : Real), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec91734_3117_1_1059 P u) ec91734_3117_1_997 Bool.false → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec91734_3117_1_1059 P u) (Nat.add ec91734_3117_1_949 ec91734_3117_1_997) (Bool.or Bool.false Bool.false) :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (u : Real) ↦ ec91734_3117_1_1064 P u ec91734_3117_1_949 ec91734_3117_1_997 Bool.false Bool.false (ec91734_3117_1_1186 P u)

omit h in
theorem ec91734_3117_1_1194 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (u : Real), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec91734_3117_1_1059 P u) (ec91734_3117_1_107 P) ec91734_3117_1_718 → @LE.le.{0} Real Real.instLE (ec91734_3117_1_136 P) (ec91734_3117_1_107 P) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec91734_3117_1_1059 P u) (Nat.add ec91734_3117_1_784 ec91734_3117_1_718) Bool.false :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (u : Real) ↦ ec91734_3117_1_1073 P u (ec91734_3117_1_136 P) (ec91734_3117_1_107 P) ec91734_3117_1_784 ec91734_3117_1_718 (ec91734_3117_1_1190 P u)

omit h in
theorem ec91734_3117_1_1195 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (u : Real), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec91734_3117_1_1059 P u) ec91734_3117_1_78 ec91734_3117_1_790 → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec91734_3117_1_1059 P u) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.add (ec91734_3117_1_136 P) ec91734_3117_1_78) (Nat.add ec91734_3117_1_787 ec91734_3117_1_790) :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (u : Real) ↦ ec91734_3117_1_1071 P u (ec91734_3117_1_136 P) ec91734_3117_1_78 ec91734_3117_1_787 ec91734_3117_1_790 (ec91734_3117_1_1191 P u)

omit h in
theorem ec91734_3117_1_1201 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (u : Real), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec91734_3117_1_1059 P u) (Nat.add ec91734_3117_1_955 ec91734_3117_1_957) (Bool.or Bool.false Bool.false) :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (u : Real) ↦ ec91734_3117_1_1149 P u (ec91734_3117_1_1126 P u)

omit h in
theorem ec91734_3117_1_1205 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (u : Real), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec91734_3117_1_1059 P u) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.add (ec91734_3117_1_136 P) ec91734_3117_1_78) ec91734_3117_1_927 → @Eq.{1} Real (ec91734_3117_1_512 P) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.add (ec91734_3117_1_136 P) ec91734_3117_1_78) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec91734_3117_1_1059 P u) (Nat.add ec91734_3117_1_780 ec91734_3117_1_927) Bool.false :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (u : Real) ↦ ec91734_3117_1_1072 P u (ec91734_3117_1_512 P) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.add (ec91734_3117_1_136 P) ec91734_3117_1_78) ec91734_3117_1_780 ec91734_3117_1_927 (ec91734_3117_1_1197 P u)

omit h in
theorem ec91734_3117_1_1211 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (u : Real), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec91734_3117_1_1059 P u) ec91734_3117_1_1008 Bool.true → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec91734_3117_1_1059 P u) (Nat.add ec91734_3117_1_1012 ec91734_3117_1_1008) (Bool.or Bool.false Bool.true) :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (u : Real) ↦ ec91734_3117_1_1064 P u ec91734_3117_1_1012 ec91734_3117_1_1008 Bool.false Bool.true (ec91734_3117_1_1201 P u)

omit h in
theorem ec91734_3117_1_1213 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (u : Real), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec91734_3117_1_1059 P u) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.add (ec91734_3117_1_680 P) ec91734_3117_1_74)) (Nat.add ec91734_3117_1_806 ec91734_3117_1_815) :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (u : Real) ↦ ec91734_3117_1_1160 P u (ec91734_3117_1_1117 P u)

omit h in
theorem ec91734_3117_1_1214 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (u : Real), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec91734_3117_1_1059 P u) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.add ec91734_3117_1_118 ec91734_3117_1_72) (Nat.add ec91734_3117_1_797 ec91734_3117_1_830) :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (u : Real) ↦ ec91734_3117_1_1188 P u (ec91734_3117_1_1061 P u ec91734_3117_1_613 ec91734_3117_1_72 (ec91734_3117_1_1054 P u) (ec91734_3117_1_1081 P u))

omit h in
theorem ec91734_3117_1_1220 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (u : Real), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec91734_3117_1_1059 P u) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale (nat_lit 65536) (ec91734_3117_1_434 P))) (Nat.mul (nat_lit 65536) ec91734_3117_1_769) :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (u : Real) ↦ ec91734_3117_1_1067 P u (ec91734_3117_1_434 P) ec91734_3117_1_769 (nat_lit 65536) (ec91734_3117_1_1217 P u)

omit h in
theorem ec91734_3117_1_1224 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (u : Real), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec91734_3117_1_1059 P u) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.add ec91734_3117_1_117 ec91734_3117_1_63)) (Nat.add ec91734_3117_1_800 ec91734_3117_1_824) :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (u : Real) ↦ ec91734_3117_1_1187 P u (ec91734_3117_1_1095 P u)

omit h in
theorem ec91734_3117_1_1225 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (u : Real), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec91734_3117_1_1059 P u) (ec91734_3117_1_490 P) ec91734_3117_1_872 → @LT.lt.{0} Real Real.instLT (ec91734_3117_1_450 P) (ec91734_3117_1_490 P) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec91734_3117_1_1059 P u) (Nat.add ec91734_3117_1_774 ec91734_3117_1_872) Bool.true :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (u : Real) ↦ ec91734_3117_1_1066 P u (ec91734_3117_1_450 P) (ec91734_3117_1_490 P) ec91734_3117_1_774 ec91734_3117_1_872 (ec91734_3117_1_1220 P u)

omit h in
theorem ec91734_3117_1_1226 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (u : Real), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec91734_3117_1_1059 P u) ec91734_3117_1_175 ec91734_3117_1_672 → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec91734_3117_1_1059 P u) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.add (ec91734_3117_1_416 P) ec91734_3117_1_175) (Nat.add ec91734_3117_1_768 ec91734_3117_1_672) :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (u : Real) ↦ ec91734_3117_1_1071 P u (ec91734_3117_1_416 P) ec91734_3117_1_175 ec91734_3117_1_768 ec91734_3117_1_672 (ec91734_3117_1_1221 P u)

omit h in
theorem ec91734_3117_1_1230 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (u : Real), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec91734_3117_1_1059 P u) ec91734_3117_1_66 ec91734_3117_1_813 → @Eq.{1} Real ec91734_3117_1_66 ec91734_3117_1_270 → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec91734_3117_1_1059 P u) (Nat.add ec91734_3117_1_941 ec91734_3117_1_813) Bool.false :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (u : Real) ↦ ec91734_3117_1_1070 P u ec91734_3117_1_270 ec91734_3117_1_66 ec91734_3117_1_941 ec91734_3117_1_813 (ec91734_3117_1_1224 P u)

omit h in
theorem ec91734_3117_1_1246 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (u : Real), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec91734_3117_1_1059 P u) (ec91734_3117_1_429 P) ec91734_3117_1_767 → @Eq.{1} Real (ec91734_3117_1_436 P) (ec91734_3117_1_429 P) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec91734_3117_1_1059 P u) (Nat.add ec91734_3117_1_727 ec91734_3117_1_767) Bool.false :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (u : Real) ↦ ec91734_3117_1_1072 P u (ec91734_3117_1_436 P) (ec91734_3117_1_429 P) ec91734_3117_1_727 ec91734_3117_1_767 (ec91734_3117_1_1243 P u)

omit h in
theorem ec91734_3117_1_1250 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (u : Real), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec91734_3117_1_1059 P u) (ec91734_3117_1_436 P) ec91734_3117_1_728 → @Eq.{1} Real (ec91734_3117_1_469 P) (ec91734_3117_1_436 P) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec91734_3117_1_1059 P u) (Nat.add ec91734_3117_1_721 ec91734_3117_1_728) Bool.false :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (u : Real) ↦ ec91734_3117_1_1072 P u (ec91734_3117_1_469 P) (ec91734_3117_1_436 P) ec91734_3117_1_721 ec91734_3117_1_728 (ec91734_3117_1_1249 P u)

omit h in
theorem ec91734_3117_1_1254 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (u : Real), @Eq.{1} Real ec91734_3117_1_64 (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.add ec91734_3117_1_118 ec91734_3117_1_72) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec91734_3117_1_1059 P u) (Nat.add ec91734_3117_1_820 ec91734_3117_1_944) Bool.false :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (u : Real) ↦ ec91734_3117_1_1110 P u (ec91734_3117_1_1214 P u)

omit h in
theorem ec91734_3117_1_1255 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (u : Real), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec91734_3117_1_1059 P u) (Nat.add ec91734_3117_1_820 ec91734_3117_1_944) Bool.false :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (u : Real) ↦ ec91734_3117_1_1254 P u (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.Scale.Kproduct Bool.false (nat_lit 10000) (nat_lit 4) (nat_lit 2) (nat_lit 625) (@Eq.refl.{1} Bool Bool.true) (@Eq.refl.{1} Bool Bool.true))

omit h in
theorem ec91734_3117_1_1260 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (u : Real), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec91734_3117_1_1059 P u) (Nat.mul (Nat.succ (nat_lit 28823037615171174399)) ec91734_3117_1_994) Bool.false :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (u : Real) ↦ ec91734_3117_1_1063 P u ec91734_3117_1_994 Bool.false (nat_lit 28823037615171174399) (ec91734_3117_1_1255 P u)

omit h in
theorem ec91734_3117_1_1265 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (u : Real), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec91734_3117_1_1059 P u) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale (nat_lit 10000) (ec91734_3117_1_786 P)) (Nat.mul (nat_lit 10000) ec91734_3117_1_711) :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (u : Real) ↦ ec91734_3117_1_1068 P u (ec91734_3117_1_786 P) ec91734_3117_1_711 (nat_lit 10000) (ec91734_3117_1_1259 P u)

omit h in
theorem ec91734_3117_1_1266 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (u : Real), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec91734_3117_1_1059 P u) (ec91734_3117_1_62 P u) ec91734_3117_1_686 → @LT.lt.{0} Real Real.instLT (ec91734_3117_1_786 P) (ec91734_3117_1_62 P u) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec91734_3117_1_1059 P u) (Nat.add ec91734_3117_1_714 ec91734_3117_1_686) Bool.true :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (u : Real) ↦ ec91734_3117_1_1066 P u (ec91734_3117_1_786 P) (ec91734_3117_1_62 P u) ec91734_3117_1_714 ec91734_3117_1_686 (ec91734_3117_1_1258 P u)

omit h in
theorem ec91734_3117_1_1271 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (u : Real), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec91734_3117_1_1059 P u) (ec91734_3117_1_789 P) ec91734_3117_1_717 → @Eq.{1} Real (ec91734_3117_1_789 P) (ec91734_3117_1_675 P) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec91734_3117_1_1059 P u) (Nat.add ec91734_3117_1_700 ec91734_3117_1_717) Bool.false :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (u : Real) ↦ ec91734_3117_1_1070 P u (ec91734_3117_1_675 P) (ec91734_3117_1_789 P) ec91734_3117_1_700 ec91734_3117_1_717 (ec91734_3117_1_1262 P u)

omit h in
theorem ec91734_3117_1_1275 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (u : Real), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec91734_3117_1_1059 P u) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale (nat_lit 18446744073709551616) (ec91734_3117_1_62 P u))) (Nat.mul (nat_lit 18446744073709551616) ec91734_3117_1_689) :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (u : Real) ↦ ec91734_3117_1_1067 P u (ec91734_3117_1_62 P u) ec91734_3117_1_689 (nat_lit 18446744073709551616) (ec91734_3117_1_1268 P u)

omit h in
theorem ec91734_3117_1_1279 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (u : Real), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec91734_3117_1_1059 P u) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale (nat_lit 594) ec91734_3117_1_430)) (Nat.mul (nat_lit 594) ec91734_3117_1_677) :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (u : Real) ↦ ec91734_3117_1_1067 P u ec91734_3117_1_430 ec91734_3117_1_677 (nat_lit 594) (ec91734_3117_1_1272 P u)

omit h in
theorem ec91734_3117_1_1280 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (u : Real), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec91734_3117_1_1059 P u) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale (nat_lit 100) ec91734_3117_1_430) (Nat.mul (nat_lit 100) ec91734_3117_1_671) :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (u : Real) ↦ ec91734_3117_1_1068 P u ec91734_3117_1_430 ec91734_3117_1_671 (nat_lit 100) (ec91734_3117_1_1274 P u)

omit h in
theorem ec91734_3117_1_1281 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (u : Real), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec91734_3117_1_1059 P u) ec91734_3117_1_113 ec91734_3117_1_665 → @LT.lt.{0} Real Real.instLT (ec91734_3117_1_83 P u) ec91734_3117_1_113 → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec91734_3117_1_1059 P u) (Nat.add ec91734_3117_1_698 ec91734_3117_1_665) Bool.true :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (u : Real) ↦ ec91734_3117_1_1066 P u (ec91734_3117_1_83 P u) ec91734_3117_1_113 ec91734_3117_1_698 ec91734_3117_1_665 (ec91734_3117_1_1275 P u)

omit h in
theorem ec91734_3117_1_1284 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (u : Real), @Eq.{1} Real ec91734_3117_1_66 ec91734_3117_1_270 → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec91734_3117_1_1059 P u) (Nat.add ec91734_3117_1_941 ec91734_3117_1_813) Bool.false :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (u : Real) ↦ ec91734_3117_1_1230 P u (ec91734_3117_1_1134 P u)

omit h in
theorem ec91734_3117_1_1285 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (u : Real), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec91734_3117_1_1059 P u) (Nat.add ec91734_3117_1_941 ec91734_3117_1_813) Bool.false :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (u : Real) ↦ ec91734_3117_1_1284 P u ec91734_3117_1_306

omit h in
theorem ec91734_3117_1_1286 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (u : Real), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec91734_3117_1_1059 P u) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale (nat_lit 69) ec91734_3117_1_113)) (Nat.mul (nat_lit 69) ec91734_3117_1_661) :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (u : Real) ↦ ec91734_3117_1_1067 P u ec91734_3117_1_113 ec91734_3117_1_661 (nat_lit 69) (ec91734_3117_1_1278 P u)

omit h in
theorem ec91734_3117_1_1287 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (u : Real), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec91734_3117_1_1059 P u) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale (nat_lit 1048576) ec91734_3117_1_113) (Nat.mul (nat_lit 1048576) ec91734_3117_1_665) :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (u : Real) ↦ ec91734_3117_1_1068 P u ec91734_3117_1_113 ec91734_3117_1_665 (nat_lit 1048576) (ec91734_3117_1_1277 P u)

omit h in
theorem ec91734_3117_1_1288 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (u : Real), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec91734_3117_1_1059 P u) ec91734_3117_1_120 ec91734_3117_1_834 → @LE.le.{0} Real Real.instLE ec91734_3117_1_446 ec91734_3117_1_120 → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec91734_3117_1_1059 P u) (Nat.add ec91734_3117_1_685 ec91734_3117_1_834) Bool.false :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (u : Real) ↦ ec91734_3117_1_1073 P u ec91734_3117_1_446 ec91734_3117_1_120 ec91734_3117_1_685 ec91734_3117_1_834 (ec91734_3117_1_1279 P u)

omit h in
theorem ec91734_3117_1_1289 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (u : Real), @LE.le.{0} Real Real.instLE ec91734_3117_1_471 (ec91734_3117_1_136 P) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec91734_3117_1_1059 P u) (Nat.add ec91734_3117_1_796 ec91734_3117_1_787) Bool.false :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (u : Real) ↦ ec91734_3117_1_1173 P u (ec91734_3117_1_1191 P u)

omit h in
theorem ec91734_3117_1_1290 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (u : Real), @LT.lt.{0} Real Real.instLT OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.zero ec91734_3117_1_113 → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec91734_3117_1_1059 P u) (Nat.add (nat_lit 0) ec91734_3117_1_665) Bool.true :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (u : Real) ↦ ec91734_3117_1_1066 P u OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.zero ec91734_3117_1_113 (nat_lit 0) ec91734_3117_1_665 (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.zeroM (ec91734_3117_1_1059 P u)) (ec91734_3117_1_1277 P u)

omit h in
theorem ec91734_3117_1_1291 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (u : Real), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec91734_3117_1_1059 P u) (Nat.add (nat_lit 0) ec91734_3117_1_665) Bool.true :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (u : Real) ↦ ec91734_3117_1_1290 P u OAI.NumberTheory.Transcendence.Arith.Scl.Rules.one_rule

omit h in
theorem ec91734_3117_1_1292 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (u : Real), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec91734_3117_1_1059 P u) ec91734_3117_1_447 ec91734_3117_1_684 → @LT.lt.{0} Real Real.instLT ec91734_3117_1_189 ec91734_3117_1_447 → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec91734_3117_1_1059 P u) (Nat.add ec91734_3117_1_674 ec91734_3117_1_684) Bool.true :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (u : Real) ↦ ec91734_3117_1_1066 P u ec91734_3117_1_189 ec91734_3117_1_447 ec91734_3117_1_674 ec91734_3117_1_684 (ec91734_3117_1_1286 P u)

omit h in
theorem ec91734_3117_1_1293 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (u : Real), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec91734_3117_1_1059 P u) (Nat.mul (Nat.succ (nat_lit 434457687600969744488857599)) ec91734_3117_1_991) Bool.false :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (u : Real) ↦ ec91734_3117_1_1063 P u ec91734_3117_1_991 Bool.false (nat_lit 434457687600969744488857599) (ec91734_3117_1_1285 P u)

omit h in
theorem ec91734_3117_1_1294 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (u : Real), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec91734_3117_1_1059 P u) (Nat.add ec91734_3117_1_796 ec91734_3117_1_787) Bool.false :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (u : Real) ↦ ec91734_3117_1_1289 P u (ec91734_3117_1_1050 P)

omit h in
theorem ec91734_3117_1_1297 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (u : Real), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec91734_3117_1_1059 P u) (Nat.mul (Nat.succ (nat_lit 5941872634880970960605790966)) ec91734_3117_1_673) Bool.true :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (u : Real) ↦ ec91734_3117_1_1063 P u ec91734_3117_1_673 Bool.true (nat_lit 5941872634880970960605790966) (ec91734_3117_1_1291 P u)

omit h in
theorem ec91734_3117_1_1298 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (u : Real), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec91734_3117_1_1059 P u) (Nat.mul (Nat.succ (nat_lit 434457687600969744488857599)) ec91734_3117_1_930) Bool.false :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (u : Real) ↦ ec91734_3117_1_1063 P u ec91734_3117_1_930 Bool.false (nat_lit 434457687600969744488857599) (ec91734_3117_1_1294 P u)

omit h in
theorem ec91734_3117_1_1299 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (u : Real), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec91734_3117_1_1059 P u) ec91734_3117_1_1020 Bool.false → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec91734_3117_1_1059 P u) (Nat.add ec91734_3117_1_993 ec91734_3117_1_1020) (Bool.or Bool.false Bool.false) :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (u : Real) ↦ ec91734_3117_1_1064 P u ec91734_3117_1_993 ec91734_3117_1_1020 Bool.false Bool.false (ec91734_3117_1_1293 P u)

omit h in
theorem ec91734_3117_1_1301 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (u : Real), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec91734_3117_1_1059 P u) ec91734_3117_1_845 Bool.true → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec91734_3117_1_1059 P u) (Nat.add ec91734_3117_1_695 ec91734_3117_1_845) (Bool.or Bool.true Bool.true) :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (u : Real) ↦ ec91734_3117_1_1064 P u ec91734_3117_1_695 ec91734_3117_1_845 Bool.true Bool.true (ec91734_3117_1_1297 P u)

omit h in
theorem ec91734_3117_1_1302 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (u : Real), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec91734_3117_1_1059 P u) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.add (ec91734_3117_1_136 P) ec91734_3117_1_78) (Nat.add ec91734_3117_1_787 ec91734_3117_1_790) :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (u : Real) ↦ ec91734_3117_1_1195 P u (ec91734_3117_1_1184 P u)

omit h in
theorem ec91734_3117_1_1303 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (u : Real), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec91734_3117_1_1059 P u) ec91734_3117_1_958 Bool.true → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec91734_3117_1_1059 P u) (Nat.add ec91734_3117_1_933 ec91734_3117_1_958) (Bool.or Bool.false Bool.true) :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (u : Real) ↦ ec91734_3117_1_1064 P u ec91734_3117_1_933 ec91734_3117_1_958 Bool.false Bool.true (ec91734_3117_1_1298 P u)

omit h in
theorem ec91734_3117_1_1304 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (u : Real), @LE.le.{0} Real Real.instLE ec91734_3117_1_446 ec91734_3117_1_120 → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec91734_3117_1_1059 P u) (Nat.add ec91734_3117_1_685 ec91734_3117_1_834) Bool.false :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (u : Real) ↦ ec91734_3117_1_1288 P u (ec91734_3117_1_1076 P u (nat_lit 256) (ec91734_3117_1_1082 P u))

omit h in
theorem ec91734_3117_1_1305 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (u : Real), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec91734_3117_1_1059 P u) (Nat.add ec91734_3117_1_685 ec91734_3117_1_834) Bool.false :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (u : Real) ↦ ec91734_3117_1_1304 P u ec91734_3117_1_319

omit h in
theorem ec91734_3117_1_1306 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (u : Real), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec91734_3117_1_1059 P u) (Nat.mul (Nat.succ (nat_lit 10182601602787765649407999)) ec91734_3117_1_926) Bool.false :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (u : Real) ↦ ec91734_3117_1_1063 P u ec91734_3117_1_926 Bool.false (nat_lit 10182601602787765649407999) (ec91734_3117_1_1305 P u)

omit h in
theorem ec91734_3117_1_1307 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (u : Real), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec91734_3117_1_1059 P u) ec91734_3117_1_935 Bool.true → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec91734_3117_1_1059 P u) (Nat.add ec91734_3117_1_928 ec91734_3117_1_935) (Bool.or Bool.false Bool.true) :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (u : Real) ↦ ec91734_3117_1_1064 P u ec91734_3117_1_928 ec91734_3117_1_935 Bool.false Bool.true (ec91734_3117_1_1306 P u)

omit h in
theorem ec91734_3117_1_1313 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (u : Real), @LE.le.{0} Real Real.instLE (ec91734_3117_1_94 P u) (ec91734_3117_1_469 P) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec91734_3117_1_1059 P u) (Nat.add ec91734_3117_1_805 ec91734_3117_1_722) Bool.false :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (u : Real) ↦ ec91734_3117_1_1168 P u (ec91734_3117_1_1248 P u)

omit h in
theorem ec91734_3117_1_1322 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (u : Real), @LE.le.{0} Real Real.instLE (ec91734_3117_1_136 P) (ec91734_3117_1_107 P) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec91734_3117_1_1059 P u) (Nat.add ec91734_3117_1_784 ec91734_3117_1_718) Bool.false :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (u : Real) ↦ ec91734_3117_1_1194 P u (ec91734_3117_1_1253 P u)

omit h in
theorem ec91734_3117_1_1324 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (u : Real), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec91734_3117_1_1059 P u) (Nat.add ec91734_3117_1_784 ec91734_3117_1_718) Bool.false :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (u : Real) ↦ ec91734_3117_1_1322 P u (ec91734_3117_1_1051 P)

omit h in
theorem ec91734_3117_1_1325 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (u : Real), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec91734_3117_1_1059 P u) (Nat.add ec91734_3117_1_949 ec91734_3117_1_997) (Bool.or Bool.false Bool.false) :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (u : Real) ↦ ec91734_3117_1_1193 P u (ec91734_3117_1_1260 P u)

omit h in
theorem ec91734_3117_1_1329 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (u : Real), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec91734_3117_1_1059 P u) (Nat.mul (Nat.succ (nat_lit 434457716424007359660031999)) ec91734_3117_1_896) Bool.false :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (u : Real) ↦ ec91734_3117_1_1063 P u ec91734_3117_1_896 Bool.false (nat_lit 434457716424007359660031999) (ec91734_3117_1_1324 P u)

omit h in
theorem ec91734_3117_1_1332 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (u : Real), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec91734_3117_1_1059 P u) ec91734_3117_1_976 Bool.false → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec91734_3117_1_1059 P u) (Nat.add ec91734_3117_1_901 ec91734_3117_1_976) (Bool.or Bool.false Bool.false) :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (u : Real) ↦ ec91734_3117_1_1064 P u ec91734_3117_1_901 ec91734_3117_1_976 Bool.false Bool.false (ec91734_3117_1_1329 P u)

omit h in
theorem ec91734_3117_1_1333 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (u : Real), @Eq.{1} Real (ec91734_3117_1_436 P) (ec91734_3117_1_429 P) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec91734_3117_1_1059 P u) (Nat.add ec91734_3117_1_727 ec91734_3117_1_767) Bool.false :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (u : Real) ↦ ec91734_3117_1_1246 P u (ec91734_3117_1_1222 P u)

omit h in
theorem ec91734_3117_1_1334 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (u : Real), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec91734_3117_1_1059 P u) (Nat.add ec91734_3117_1_727 ec91734_3117_1_767) Bool.false :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (u : Real) ↦ ec91734_3117_1_1333 P u (ec91734_3117_1_424 P)

omit h in
theorem ec91734_3117_1_1337 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (u : Real), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec91734_3117_1_1059 P u) (Nat.mul (Nat.succ (nat_lit 28823037615171174399)) ec91734_3117_1_884) Bool.false :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (u : Real) ↦ ec91734_3117_1_1063 P u ec91734_3117_1_884 Bool.false (nat_lit 28823037615171174399) (ec91734_3117_1_1334 P u)

omit h in
theorem ec91734_3117_1_1341 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (u : Real), @Eq.{1} Real (ec91734_3117_1_469 P) (ec91734_3117_1_436 P) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec91734_3117_1_1059 P u) (Nat.add ec91734_3117_1_721 ec91734_3117_1_728) Bool.false :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (u : Real) ↦ ec91734_3117_1_1250 P u (ec91734_3117_1_1244 P u)

omit h in
theorem ec91734_3117_1_1342 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (u : Real), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec91734_3117_1_1059 P u) (Nat.add ec91734_3117_1_721 ec91734_3117_1_728) Bool.false :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (u : Real) ↦ ec91734_3117_1_1341 P u (ec91734_3117_1_454 P)

omit h in
theorem ec91734_3117_1_1345 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (u : Real), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec91734_3117_1_1059 P u) (Nat.mul (Nat.succ (nat_lit 28823037615171174399)) ec91734_3117_1_874) Bool.false :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (u : Real) ↦ ec91734_3117_1_1063 P u ec91734_3117_1_874 Bool.false (nat_lit 28823037615171174399) (ec91734_3117_1_1342 P u)

omit h in
theorem ec91734_3117_1_1347 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (u : Real), @Eq.{1} Real (ec91734_3117_1_512 P) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.add (ec91734_3117_1_136 P) ec91734_3117_1_78) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec91734_3117_1_1059 P u) (Nat.add ec91734_3117_1_780 ec91734_3117_1_927) Bool.false :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (u : Real) ↦ ec91734_3117_1_1205 P u (ec91734_3117_1_1302 P u)

omit h in
theorem ec91734_3117_1_1348 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (u : Real), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec91734_3117_1_1059 P u) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.add (ec91734_3117_1_416 P) ec91734_3117_1_175) (Nat.add ec91734_3117_1_768 ec91734_3117_1_672) :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (u : Real) ↦ ec91734_3117_1_1226 P u (ec91734_3117_1_1287 P u)

omit h in
theorem ec91734_3117_1_1349 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (u : Real), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec91734_3117_1_1059 P u) (Nat.add ec91734_3117_1_780 ec91734_3117_1_927) Bool.false :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (u : Real) ↦ ec91734_3117_1_1347 P u ((OAI.NumberTheory.Transcendence.Arith.Scl.Rules.Scale.lift Bool.false (ec91734_3117_1_501 P) (ec91734_3117_1_105 P) Bool.false (nat_lit 8) (nat_lit 1) (ec91734_3117_1_494 P) (@Eq.refl.{1} Bool Bool.true)).1 (ec91734_3117_1_1049 P))

omit h in
theorem ec91734_3117_1_1351 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (u : Real), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec91734_3117_1_1059 P u) (Nat.mul (Nat.succ (nat_lit 28823037615171174399)) ec91734_3117_1_975) Bool.false :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (u : Real) ↦ ec91734_3117_1_1063 P u ec91734_3117_1_975 Bool.false (nat_lit 28823037615171174399) (ec91734_3117_1_1349 P u)

omit h in
theorem ec91734_3117_1_1352 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (u : Real), @LT.lt.{0} Real Real.instLT (ec91734_3117_1_786 P) (ec91734_3117_1_62 P u) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec91734_3117_1_1059 P u) (Nat.add ec91734_3117_1_714 ec91734_3117_1_686) Bool.true :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (u : Real) ↦ ec91734_3117_1_1266 P u (ec91734_3117_1_1269 P u)

omit h in
theorem ec91734_3117_1_1353 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (u : Real), @Eq.{1} Real (ec91734_3117_1_789 P) (ec91734_3117_1_675 P) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec91734_3117_1_1059 P u) (Nat.add ec91734_3117_1_700 ec91734_3117_1_717) Bool.false :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (u : Real) ↦ ec91734_3117_1_1271 P u (ec91734_3117_1_1265 P u)

omit h in
theorem ec91734_3117_1_1354 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (u : Real), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec91734_3117_1_1059 P u) (Nat.add ec91734_3117_1_700 ec91734_3117_1_717) Bool.false :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (u : Real) ↦ ec91734_3117_1_1353 P u (ec91734_3117_1_974 P)

omit h in
theorem ec91734_3117_1_1355 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (u : Real), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec91734_3117_1_1059 P u) (Nat.mul (Nat.succ (nat_lit 28823037615171174399)) ec91734_3117_1_854) Bool.false :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (u : Real) ↦ ec91734_3117_1_1063 P u ec91734_3117_1_854 Bool.false (nat_lit 28823037615171174399) (ec91734_3117_1_1354 P u)

omit h in
theorem ec91734_3117_1_1356 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (u : Real), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec91734_3117_1_1059 P u) ec91734_3117_1_893 Bool.false → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec91734_3117_1_1059 P u) (Nat.add ec91734_3117_1_859 ec91734_3117_1_893) (Bool.or Bool.false Bool.false) :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (u : Real) ↦ ec91734_3117_1_1064 P u ec91734_3117_1_859 ec91734_3117_1_893 Bool.false Bool.false (ec91734_3117_1_1355 P u)

omit h in
theorem ec91734_3117_1_1357 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (u : Real), @LT.lt.{0} Real Real.instLT (ec91734_3117_1_83 P u) ec91734_3117_1_113 → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec91734_3117_1_1059 P u) (Nat.add ec91734_3117_1_698 ec91734_3117_1_665) Bool.true :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (u : Real) ↦ ec91734_3117_1_1281 P u (ec91734_3117_1_1277 P u)

omit h in
theorem ec91734_3117_1_1358 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (u : Real), @LT.lt.{0} Real Real.instLT ec91734_3117_1_189 ec91734_3117_1_447 → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec91734_3117_1_1059 P u) (Nat.add ec91734_3117_1_674 ec91734_3117_1_684) Bool.true :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (u : Real) ↦ ec91734_3117_1_1292 P u (ec91734_3117_1_1280 P u)

omit h in
theorem ec91734_3117_1_1359 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (u : Real), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec91734_3117_1_1059 P u) (Nat.add ec91734_3117_1_674 ec91734_3117_1_684) Bool.true :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (u : Real) ↦ ec91734_3117_1_1358 P u OAI.NumberTheory.Transcendence.Arith.Scl.Rules.log_two_false.1

omit h in
theorem ec91734_3117_1_1360 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (u : Real), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec91734_3117_1_1059 P u) (Nat.mul (Nat.succ (nat_lit 86552112759004879564832767)) ec91734_3117_1_844) Bool.true :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (u : Real) ↦ ec91734_3117_1_1063 P u ec91734_3117_1_844 Bool.true (nat_lit 86552112759004879564832767) (ec91734_3117_1_1359 P u)

omit h in
theorem ec91734_3117_1_1365 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (u : Real), @LT.lt.{0} Real Real.instLT (ec91734_3117_1_450 P) (ec91734_3117_1_490 P) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec91734_3117_1_1059 P u) (Nat.add ec91734_3117_1_774 ec91734_3117_1_872) Bool.true :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (u : Real) ↦ ec91734_3117_1_1225 P u (ec91734_3117_1_1348 P u)

omit h in
theorem ec91734_3117_1_1366 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (u : Real), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec91734_3117_1_1059 P u) (Nat.add ec91734_3117_1_774 ec91734_3117_1_872) Bool.true :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (u : Real) ↦ ec91734_3117_1_1365 P u (ec91734_3117_1_521 P)

omit h in
theorem ec91734_3117_1_1368 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (u : Real), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec91734_3117_1_1059 P u) (Nat.mul (Nat.succ (nat_lit 28823037615171174399)) ec91734_3117_1_956) Bool.true :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (u : Real) ↦ ec91734_3117_1_1063 P u ec91734_3117_1_956 Bool.true (nat_lit 28823037615171174399) (ec91734_3117_1_1366 P u)

omit h in
theorem ec91734_3117_1_1370 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (u : Real), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec91734_3117_1_1059 P u) (Nat.add ec91734_3117_1_993 ec91734_3117_1_1020) (Bool.or Bool.false Bool.false) :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (u : Real) ↦ ec91734_3117_1_1299 P u (ec91734_3117_1_1325 P u)

omit h in
theorem ec91734_3117_1_1371 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (u : Real), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec91734_3117_1_1059 P u) ec91734_3117_1_1037 Bool.true → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec91734_3117_1_1059 P u) (Nat.add ec91734_3117_1_1034 ec91734_3117_1_1037) (Bool.or Bool.false Bool.true) :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (u : Real) ↦ ec91734_3117_1_1064 P u ec91734_3117_1_1034 ec91734_3117_1_1037 Bool.false Bool.true (ec91734_3117_1_1370 P u)

omit h in
theorem ec91734_3117_1_1372 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (u : Real), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec91734_3117_1_1059 P u) (Nat.add ec91734_3117_1_695 ec91734_3117_1_845) (Bool.or Bool.true Bool.true) :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (u : Real) ↦ ec91734_3117_1_1301 P u (ec91734_3117_1_1360 P u)

omit h in
theorem ec91734_3117_1_1373 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (u : Real), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec91734_3117_1_1059 P u) (Nat.add ec91734_3117_1_901 ec91734_3117_1_976) (Bool.or Bool.false Bool.false) :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (u : Real) ↦ ec91734_3117_1_1332 P u (ec91734_3117_1_1351 P u)

omit h in
theorem ec91734_3117_1_1374 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (u : Real), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec91734_3117_1_1059 P u) ec91734_3117_1_1007 Bool.false → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec91734_3117_1_1059 P u) (Nat.add ec91734_3117_1_1009 ec91734_3117_1_1007) (Bool.or Bool.false Bool.false) :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (u : Real) ↦ ec91734_3117_1_1064 P u ec91734_3117_1_1009 ec91734_3117_1_1007 Bool.false Bool.false (ec91734_3117_1_1373 P u)

omit h in
theorem ec91734_3117_1_1376 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (u : Real), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec91734_3117_1_1059 P u) (Nat.add ec91734_3117_1_859 ec91734_3117_1_893) (Bool.or Bool.false Bool.false) :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (u : Real) ↦ ec91734_3117_1_1356 P u (ec91734_3117_1_1337 P u)

omit h in
theorem ec91734_3117_1_1377 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (u : Real), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec91734_3117_1_1059 P u) (Nat.add ec91734_3117_1_933 ec91734_3117_1_958) (Bool.or Bool.false Bool.true) :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (u : Real) ↦ ec91734_3117_1_1303 P u (ec91734_3117_1_1368 P u)

omit h in
theorem ec91734_3117_1_1379 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (u : Real), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec91734_3117_1_1059 P u) (Nat.add ec91734_3117_1_1012 ec91734_3117_1_1008) (Bool.or Bool.false Bool.true) :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (u : Real) ↦ ec91734_3117_1_1211 P u (ec91734_3117_1_1377 P u)

omit h in
theorem ec91734_3117_1_1380 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (u : Real), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec91734_3117_1_1059 P u) (Nat.add ec91734_3117_1_928 ec91734_3117_1_935) (Bool.or Bool.false Bool.true) :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (u : Real) ↦ ec91734_3117_1_1307 P u (ec91734_3117_1_1372 P u)

omit h in
theorem ec91734_3117_1_1381 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (u : Real), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec91734_3117_1_1059 P u) ec91734_3117_1_1021 Bool.true → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec91734_3117_1_1059 P u) (Nat.add ec91734_3117_1_1004 ec91734_3117_1_1021) (Bool.or Bool.true Bool.true) :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (u : Real) ↦ ec91734_3117_1_1064 P u ec91734_3117_1_1004 ec91734_3117_1_1021 Bool.true Bool.true (ec91734_3117_1_1380 P u)

omit h in
theorem ec91734_3117_1_1385 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (u : Real), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec91734_3117_1_1059 P u) (Nat.add ec91734_3117_1_1034 ec91734_3117_1_1037) (Bool.or Bool.false Bool.true) :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (u : Real) ↦ ec91734_3117_1_1371 P u (ec91734_3117_1_1379 P u)

end Range

end OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport
end
end
end


