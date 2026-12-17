-- Prove2me | Definitions.hex_1d.hex_b4.Def_OAIQ844VE542
-- name    : OAIQ844VE542
-- status  : Definition
-- author  : @dbenbenn
-- created : 2026-12-17T05:33:38.719201+00:00
-- url     : https://prove2.me/theorems/1db43e56-2d2a-5e62-8d14-bfcd80e18fbd
-- title:
--   Definitions bundle OAIQ844VE542 of the split of OpenAI, Vojta's conjecture and strong Bombieri-Lang
-- statement:
--   A definitions bundle of the split of OpenAI's proof of `OAI.NumberTheory.EffectiveVojta.Solvers.solve_correct`, `OAI.NumberTheory.EffectiveVojta.Solvers.prescribed_correct` and `OAI.NumberTheory.EffectiveVojta.Solvers.coverage`, carved from OpenAI's openai/math development (OpenAI, *Vojta's conjecture and strong Bombieri-Lang*, OpenAI Math Release, December 11, 2026, result family 383, [github.com/openai/math](https://github.com/openai/math) at commit 0a7d702, Apache License 2.0) and ported to Lean 4.33.1 and Mathlib 0df444a. The declarations and their proofs are OpenAI's.
--
--   **Contents.** It holds 577 declarations of OpenAI's Lean: 280 definitions and 297 theorems. The definitions and types are `OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.ec47247_3900_1_1000`, `OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.ec47247_3900_1_1002`, `OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.ec47247_3900_1_1008`, `OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.ec47247_3900_1_1016`, `OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.ec47247_3900_1_1043`, `OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.ec47247_3900_1_105`, `OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.ec47247_3900_1_1053`, `OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.ec47247_3900_1_1056`, `OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.ec47247_3900_1_107`, `OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.ec47247_3900_1_1071`, `OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.ec47247_3900_1_1103`, `OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.ec47247_3900_1_113`, `OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.ec47247_3900_1_116`, `OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.ec47247_3900_1_119`, `OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.ec47247_3900_1_122`, `OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.ec47247_3900_1_123`, `OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.ec47247_3900_1_125`, `OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.ec47247_3900_1_126`, `OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.ec47247_3900_1_131`, `OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.ec47247_3900_1_132`, `OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.ec47247_3900_1_133`, `OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.ec47247_3900_1_134`, `OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.ec47247_3900_1_141`, `OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.ec47247_3900_1_142`, `OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.ec47247_3900_1_144`, `OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.ec47247_3900_1_147`, `OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.ec47247_3900_1_148`, `OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.ec47247_3900_1_149`, `OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.ec47247_3900_1_152`, `OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.ec47247_3900_1_154`, `OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.ec47247_3900_1_156`, `OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.ec47247_3900_1_157`, `OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.ec47247_3900_1_158`, `OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.ec47247_3900_1_159`, `OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.ec47247_3900_1_160`, `OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.ec47247_3900_1_161`, `OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.ec47247_3900_1_162`, `OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.ec47247_3900_1_164`, `OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.ec47247_3900_1_169`, `OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.ec47247_3900_1_170` and 240 more.
--
--   **Sources.** They come from these modules of lean/OAI/NumberTheory, in whole or in part: [`EffectiveVojta_Obstruction_CongruenceCorrection`](https://github.com/openai/math/blob/0a7d702ba75db81ba09de7600adeefcd637588c1/lean/OAI/NumberTheory/EffectiveVojta/Obstruction/CongruenceCorrection.lean).
--
--   **Imports.** It imports the bundle `OAIQ844VE529` of this split.
--
--   **Imported by** (directly, in this split): the bundle `OAIQ844VE556`.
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
import Definitions.hex_5b.hex_07.Def_OAIQ844VE529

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

section

variable {L : ℝ} (hL : span P 300 ≤ L) (A : SamplingPattern C (exp (-P.X / 5)))
include hL

omit hL in
theorem ec47247_3900_1_23 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters), @LE.le.{0} Real Real.instLE (@Nat.cast.{0} Real Real.instNatCast (OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters.s P)) (OAI.NumberTheory.ABC.Scale.S (OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters.σ P)) :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) ↦ (OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.scale_bounds P).2.1

omit hL in
theorem ec47247_3900_1_33 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters), And (@LE.le.{0} Real Real.instLE (@HPow.hPow.{0, 0, 0} Real Nat Real (@instHPow.{0, 0} Real Nat (@NPow.toPow.{0} Real (@Monoid.toNPow.{0} Real Real.instMonoid))) (OAI.NumberTheory.ABC.Scale.S (OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters.σ P)) (@OfNat.ofNat.{0} Nat (nat_lit 300) (instOfNatNat (nat_lit 300)))) (OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters.X P)) (@LE.le.{0} Real Real.instLE (Real.exp (@HMul.hMul.{0, 0, 0} Real Real Real (@instHMul.{0} Real Real.instMul) (@OfNat.ofNat.{0} Real (nat_lit 10000) (@instOfNatAtLeastTwo.{0} Real (nat_lit 10000) Real.instNatCast (@Nat.instAtLeastTwoHAddOfNat (@OfNat.ofNat.{0} Nat (nat_lit 9999) (instOfNatNat (nat_lit 9999))) (@Nat.instNeZeroSucc (@OfNat.ofNat.{0} Nat (nat_lit 9998) (instOfNatNat (nat_lit 9998))))))) (OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters.X P))) (OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters.H P)) :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) ↦ (OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.scale_bounds P).2.2

omit hL in
theorem ec47247_3900_1_37 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters), @LE.le.{0} Real Real.instLE (@HPow.hPow.{0, 0, 0} Real Nat Real (@instHPow.{0, 0} Real Nat (@NPow.toPow.{0} Real (@Monoid.toNPow.{0} Real Real.instMonoid))) (OAI.NumberTheory.ABC.Scale.S (OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters.σ P)) (@OfNat.ofNat.{0} Nat (nat_lit 300) (instOfNatNat (nat_lit 300)))) (OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters.X P) :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) ↦ (ec47247_3900_1_33 P).1

omit hL in
theorem ec47247_3900_1_38 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters), @LE.le.{0} Real Real.instLE (Real.exp (@HMul.hMul.{0, 0, 0} Real Real Real (@instHMul.{0} Real Real.instMul) (@OfNat.ofNat.{0} Real (nat_lit 10000) (@instOfNatAtLeastTwo.{0} Real (nat_lit 10000) Real.instNatCast (@Nat.instAtLeastTwoHAddOfNat (@OfNat.ofNat.{0} Nat (nat_lit 9999) (instOfNatNat (nat_lit 9999))) (@Nat.instNeZeroSucc (@OfNat.ofNat.{0} Nat (nat_lit 9998) (instOfNatNat (nat_lit 9998))))))) (OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters.X P))) (OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters.H P) :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) ↦ (ec47247_3900_1_33 P).2

omit hL in
@[reducible] noncomputable def ec47247_3900_1_78 :
    Nat → Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.neg ec47247_3900_1_71

omit hL in
@[reducible] noncomputable def ec47247_3900_1_79 :
    Nat → Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.neg ec47247_3900_1_66

omit hL in
@[reducible] noncomputable def ec47247_3900_1_80 :
    Nat → Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.neg ec47247_3900_1_51

omit hL in
@[reducible] noncomputable def ec47247_3900_1_84 :
    Nat → Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.pos ec47247_3900_1_71

omit hL in
@[reducible] noncomputable def ec47247_3900_1_88 :
    Nat → Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.pos ec47247_3900_1_51

omit hL in
@[reducible] noncomputable def ec47247_3900_1_90 :
    Nat → Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.pos ec47247_3900_1_66

omit hL in
@[reducible] noncomputable def ec47247_3900_1_105 :
    Nat :=
  ec47247_3900_1_84 (nat_lit 1)

omit hL in
@[reducible] noncomputable def ec47247_3900_1_107 :
    Nat :=
  ec47247_3900_1_80 (nat_lit 1)

omit hL in
@[reducible] noncomputable def ec47247_3900_1_113 :
    Nat :=
  ec47247_3900_1_88 (nat_lit 1)

omit hL in
@[reducible] noncomputable def ec47247_3900_1_116 :
    Nat :=
  ec47247_3900_1_79 (nat_lit 1)

omit hL in
@[reducible] noncomputable def ec47247_3900_1_119 :
    Nat :=
  ec47247_3900_1_90 (nat_lit 1)

omit hL in
@[reducible] noncomputable def ec47247_3900_1_122 :
    Nat :=
  ec47247_3900_1_78 (nat_lit 1)

omit hL in
@[reducible] noncomputable def ec47247_3900_1_123 :
    Nat → Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.neg ec47247_3900_1_117

omit hL in
@[reducible] noncomputable def ec47247_3900_1_125 :
    Nat → Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.pos ec47247_3900_1_120

omit hL in
@[reducible] noncomputable def ec47247_3900_1_126 :
    Nat → Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.pos ec47247_3900_1_115

omit hL in
@[reducible] noncomputable def ec47247_3900_1_131 :
    Nat → Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.neg ec47247_3900_1_106

omit hL in
@[reducible] noncomputable def ec47247_3900_1_132 :
    Nat → Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.pos ec47247_3900_1_117

omit hL in
@[reducible] noncomputable def ec47247_3900_1_133 :
    Nat → Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.neg ec47247_3900_1_120

omit hL in
@[reducible] noncomputable def ec47247_3900_1_134 :
    Nat → Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.pos ec47247_3900_1_106

omit hL in
@[reducible] noncomputable def ec47247_3900_1_141 :
    Nat → Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.pos ec47247_3900_1_109

omit hL in
@[reducible] noncomputable def ec47247_3900_1_142 :
    Nat → Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.neg ec47247_3900_1_109

omit hL in
@[reducible] noncomputable def ec47247_3900_1_144 :
    Nat → Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.neg ec47247_3900_1_115

omit hL in
@[reducible] noncomputable def ec47247_3900_1_147 :
    Nat :=
  Nat.mul (nat_lit 70) ec47247_3900_1_119

omit hL in
@[reducible] noncomputable def ec47247_3900_1_148 :
    Nat :=
  ec47247_3900_1_141 (nat_lit 1)

omit hL in
@[reducible] noncomputable def ec47247_3900_1_149 :
    Nat :=
  ec47247_3900_1_125 (nat_lit 1)

omit hL in
theorem ec47247_3900_1_150 :
    ∀ (slots : OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 16124) ec47247_3900_1_106) (k : Nat) (x y : Real) (kx ky : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 16124) ec47247_3900_1_106 slots) x kx → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 16124) ec47247_3900_1_106 slots) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg y) ky → ∀ (n : Nat), @Eq.{1} Bool (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.check (nat_lit 16124) ec47247_3900_1_106 (Nat.add k (Nat.mul (Nat.succ n) (Nat.add ky kx)))) Bool.true → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 16124) ec47247_3900_1_106 slots) k Bool.true → @LT.lt.{0} Real Real.instLT x y :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.concludeLT (nat_lit 16124) ec47247_3900_1_106

omit hL in
theorem ec47247_3900_1_151 :
    ∀ (s : OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 16124) ec47247_3900_1_106), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 16124) ec47247_3900_1_106 s ec47247_3900_1_106 s :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.full (nat_lit 16124) ec47247_3900_1_106

omit hL in
@[reducible] noncomputable def ec47247_3900_1_152 :
    Nat :=
  ec47247_3900_1_88 ec47247_3900_1_7

omit hL in
@[reducible] noncomputable def ec47247_3900_1_154 :
    Nat :=
  ec47247_3900_1_133 (nat_lit 1)

omit hL in
@[reducible] noncomputable def ec47247_3900_1_156 :
    Nat :=
  ec47247_3900_1_79 ec47247_3900_1_30

omit hL in
@[reducible] noncomputable def ec47247_3900_1_157 :
    Nat :=
  ec47247_3900_1_144 (nat_lit 1)

omit hL in
@[reducible] noncomputable def ec47247_3900_1_158 :
    Nat :=
  ec47247_3900_1_142 (nat_lit 1)

omit hL in
@[reducible] noncomputable def ec47247_3900_1_159 :
    Nat :=
  Nat.add (nat_lit 0) ec47247_3900_1_105

omit hL in
@[reducible] noncomputable def ec47247_3900_1_160 :
    Nat :=
  ec47247_3900_1_131 (nat_lit 1)

omit hL in
@[reducible] noncomputable def ec47247_3900_1_161 :
    Nat :=
  ec47247_3900_1_126 (nat_lit 1)

omit hL in
@[reducible] noncomputable def ec47247_3900_1_162 :
    Nat :=
  ec47247_3900_1_132 (nat_lit 1)

omit hL in
theorem ec47247_3900_1_163 :
    ∀ (s : OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 16124) ec47247_3900_1_106) (d : Nat) (x : Real) (t : OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 16124) d), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 16124) ec47247_3900_1_106 s (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 16124) d) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 16124) d x t) → @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 16124) ec47247_3900_1_106 s d t :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.tail (nat_lit 16124) ec47247_3900_1_106

omit hL in
@[reducible] noncomputable def ec47247_3900_1_164 :
    Nat :=
  Nat.mul (nat_lit 8) ec47247_3900_1_107

omit hL in
@[reducible] noncomputable def ec47247_3900_1_169 :
    Nat :=
  ec47247_3900_1_123 (nat_lit 1)

omit hL in
@[reducible] noncomputable def ec47247_3900_1_170 :
    Nat :=
  Nat.add (nat_lit 0) ec47247_3900_1_113

omit hL in
@[reducible] noncomputable def ec47247_3900_1_172 :
    Nat :=
  ec47247_3900_1_134 (nat_lit 1)

omit hL in
@[reducible] noncomputable def ec47247_3900_1_173 :
    Nat :=
  ec47247_3900_1_90 ec47247_3900_1_30

omit hL in
@[reducible] noncomputable def ec47247_3900_1_174 :
    Nat :=
  ec47247_3900_1_84 ec47247_3900_1_19

omit hL in
theorem ec47247_3900_1_176 :
    ∀ (s : OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 16124) ec47247_3900_1_106) (d : Nat) (x : Real) (t : OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 16124) d), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 16124) ec47247_3900_1_106 s (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 16124) d) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 16124) d x t) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 16124) ec47247_3900_1_106 s) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg x) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.neg ec47247_3900_1_106 d) :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.atomM (nat_lit 16124) ec47247_3900_1_106

omit hL in
@[reducible] noncomputable def ec47247_3900_1_180 :
    Nat :=
  Nat.mul (nat_lit 1000000) ec47247_3900_1_122

omit hL in
theorem ec47247_3900_1_182 :
    ∀ (s : OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 16124) ec47247_3900_1_106) (d : Nat) (x : Real) (t : OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 16124) d), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 16124) ec47247_3900_1_106 s (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 16124) d) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 16124) d x t) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 16124) ec47247_3900_1_106 s) x (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.pos ec47247_3900_1_106 d) :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.atomP (nat_lit 16124) ec47247_3900_1_106

omit hL in
@[reducible] noncomputable def ec47247_3900_1_184 :
    Nat → Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.pos ec47247_3900_1_171

omit hL in
@[reducible] noncomputable def ec47247_3900_1_185 :
    Nat → Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.neg ec47247_3900_1_165

omit hL in
@[reducible] noncomputable def ec47247_3900_1_187 :
    Nat → Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.pos ec47247_3900_1_165

omit hL in
@[reducible] noncomputable def ec47247_3900_1_188 :
    Nat → Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.neg ec47247_3900_1_171

omit hL in
@[reducible] noncomputable def ec47247_3900_1_191 :
    Nat :=
  ec47247_3900_1_144 ec47247_3900_1_36

omit hL in
@[reducible] noncomputable def ec47247_3900_1_193 :
    Nat :=
  ec47247_3900_1_126 ec47247_3900_1_36

omit hL in
@[reducible] noncomputable def ec47247_3900_1_194 :
    Nat :=
  ec47247_3900_1_133 ec47247_3900_1_24

omit hL in
@[reducible] noncomputable def ec47247_3900_1_196 :
    Nat :=
  ec47247_3900_1_185 (nat_lit 1)

omit hL in
@[reducible] noncomputable def ec47247_3900_1_197 :
    Nat :=
  ec47247_3900_1_184 (nat_lit 1)

omit hL in
@[reducible] noncomputable def ec47247_3900_1_198 :
    Nat :=
  Nat.mul (nat_lit 100) ec47247_3900_1_156

omit hL in
@[reducible] noncomputable def ec47247_3900_1_201 :
    Nat :=
  Nat.mul (nat_lit 3519) ec47247_3900_1_157

omit hL in
@[reducible] noncomputable def ec47247_3900_1_203 :
    Nat :=
  ec47247_3900_1_131 ec47247_3900_1_28

omit hL in
@[reducible] noncomputable def ec47247_3900_1_205 :
    Nat :=
  Nat.mul (nat_lit 3519) ec47247_3900_1_172

omit hL in
@[reducible] noncomputable def ec47247_3900_1_207 :
    Nat :=
  ec47247_3900_1_187 (nat_lit 1)

omit hL in
@[reducible] noncomputable def ec47247_3900_1_208 :
    Nat :=
  Nat.mul (nat_lit 3519) ec47247_3900_1_160

omit hL in
@[reducible] noncomputable def ec47247_3900_1_215 :
    Nat :=
  ec47247_3900_1_132 ec47247_3900_1_13

omit hL in
@[reducible] noncomputable def ec47247_3900_1_218 :
    Nat :=
  Nat.mul (nat_lit 69) ec47247_3900_1_169

omit hL in
@[reducible] noncomputable def ec47247_3900_1_219 :
    Nat :=
  Nat.mul (nat_lit 20493) ec47247_3900_1_158

omit hL in
@[reducible] noncomputable def ec47247_3900_1_221 :
    Nat :=
  ec47247_3900_1_134 ec47247_3900_1_28

omit hL in
@[reducible] noncomputable def ec47247_3900_1_222 :
    Nat :=
  ec47247_3900_1_123 ec47247_3900_1_13

omit hL in
@[reducible] noncomputable def ec47247_3900_1_223 :
    Nat :=
  ec47247_3900_1_188 (nat_lit 1)

omit hL in
@[reducible] noncomputable def ec47247_3900_1_225 :
    Nat :=
  ec47247_3900_1_142 ec47247_3900_1_25

omit hL in
@[reducible] noncomputable def ec47247_3900_1_228 :
    Nat :=
  ec47247_3900_1_141 ec47247_3900_1_25

omit hL in
@[reducible] noncomputable def ec47247_3900_1_229 :
    Nat :=
  ec47247_3900_1_125 ec47247_3900_1_24

omit hL in
@[reducible] noncomputable def ec47247_3900_1_230 :
    Nat :=
  Nat.mul (nat_lit 69) ec47247_3900_1_154

omit hL in
theorem ec47247_3900_1_231 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters), @LE.le.{0} Real Real.instLE (@OfNat.ofNat.{0} Real (nat_lit 0) (@Zero.toOfNat0.{0} Real Real.instZero)) (@HPow.hPow.{0, 0, 0} Real Nat Real (@instHPow.{0, 0} Real Nat (@NPow.toPow.{0} Real (@Monoid.toNPow.{0} Real Real.instMonoid))) (ec47247_3900_1_34 P) ec47247_3900_1_62) :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) ↦ (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.powEvenRules (ec47247_3900_1_34 P) ec47247_3900_1_62 (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.powEven (nat_lit 150))).1

omit hL in
@[reducible] noncomputable def ec47247_3900_1_233 :
    Nat → Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.pos ec47247_3900_1_206

omit hL in
@[reducible] noncomputable def ec47247_3900_1_234 :
    Nat :=
  Nat.mul (Nat.succ (nat_lit 999999)) ec47247_3900_1_159

omit hL in
@[reducible] noncomputable def ec47247_3900_1_235 :
    Nat → Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.neg ec47247_3900_1_206

omit hL in
@[reducible] noncomputable def ec47247_3900_1_238 :
    Nat → Nat :=
  Nat.add ec47247_3900_1_208

omit hL in
@[reducible] noncomputable def ec47247_3900_1_239 :
    Nat :=
  Nat.mul (Nat.succ (nat_lit 7)) ec47247_3900_1_170

omit hL in
@[reducible] noncomputable def ec47247_3900_1_241 :
    Nat :=
  ec47247_3900_1_188 ec47247_3900_1_15

omit hL in
@[reducible] noncomputable def ec47247_3900_1_242 :
    Nat :=
  ec47247_3900_1_144 ec47247_3900_1_56

omit hL in
@[reducible] noncomputable def ec47247_3900_1_244 :
    Nat :=
  ec47247_3900_1_133 ec47247_3900_1_61

omit hL in
@[reducible] noncomputable def ec47247_3900_1_246 :
    Nat :=
  Nat.mul (nat_lit 7) ec47247_3900_1_207

omit hL in
@[reducible] noncomputable def ec47247_3900_1_248 :
    Nat :=
  Nat.mul (nat_lit 69) ec47247_3900_1_223

omit hL in
@[reducible] noncomputable def ec47247_3900_1_249 :
    Nat :=
  ec47247_3900_1_126 ec47247_3900_1_56

omit hL in
@[reducible] noncomputable def ec47247_3900_1_250 :
    Nat :=
  ec47247_3900_1_131 ec47247_3900_1_60

omit hL in
@[reducible] noncomputable def ec47247_3900_1_251 :
    Nat :=
  ec47247_3900_1_184 ec47247_3900_1_15

omit hL in
@[reducible] noncomputable def ec47247_3900_1_252 :
    Nat :=
  ec47247_3900_1_141 ec47247_3900_1_55

omit hL in
@[reducible] noncomputable def ec47247_3900_1_253 :
    Nat :=
  Nat.mul (nat_lit 594) ec47247_3900_1_222

omit hL in
@[reducible] noncomputable def ec47247_3900_1_254 :
    Nat :=
  ec47247_3900_1_125 ec47247_3900_1_61

omit hL in
@[reducible] noncomputable def ec47247_3900_1_255 :
    Nat :=
  ec47247_3900_1_123 ec47247_3900_1_68

omit hL in
@[reducible] noncomputable def ec47247_3900_1_256 :
    Nat :=
  Nat.mul (nat_lit 256) ec47247_3900_1_221

omit hL in
@[reducible] noncomputable def ec47247_3900_1_257 :
    Nat :=
  ec47247_3900_1_132 ec47247_3900_1_68

omit hL in
@[reducible] noncomputable def ec47247_3900_1_258 :
    Nat :=
  Nat.add (nat_lit 0) ec47247_3900_1_207

omit hL in
@[reducible] noncomputable def ec47247_3900_1_259 :
    Nat :=
  Nat.mul (nat_lit 61479) ec47247_3900_1_223

omit hL in
@[reducible] noncomputable def ec47247_3900_1_260 :
    Nat :=
  Nat.mul (nat_lit 263925) ec47247_3900_1_196

omit hL in
@[reducible] noncomputable def ec47247_3900_1_261 :
    Nat :=
  ec47247_3900_1_187 ec47247_3900_1_6

omit hL in
@[reducible] noncomputable def ec47247_3900_1_262 :
    Nat :=
  Nat.mul (nat_lit 256) ec47247_3900_1_203

omit hL in
@[reducible] noncomputable def ec47247_3900_1_263 :
    Nat :=
  Nat.mul (nat_lit 100) ec47247_3900_1_215

omit hL in
@[reducible] noncomputable def ec47247_3900_1_264 :
    Nat :=
  ec47247_3900_1_134 ec47247_3900_1_60

omit hL in
@[reducible] noncomputable def ec47247_3900_1_265 :
    Nat :=
  ec47247_3900_1_142 ec47247_3900_1_55

omit hL in
@[reducible] noncomputable def ec47247_3900_1_266 :
    Nat :=
  Nat.mul (nat_lit 100) ec47247_3900_1_229

omit hL in
theorem ec47247_3900_1_268 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters), And (@LT.lt.{0} Real Real.instLT (@OfNat.ofNat.{0} Real (nat_lit 0) (@Zero.toOfNat0.{0} Real Real.instZero)) (ec47247_3900_1_34 P) → @LT.lt.{0} Real Real.instLT (@OfNat.ofNat.{0} Real (nat_lit 0) (@Zero.toOfNat0.{0} Real Real.instZero)) (@HPow.hPow.{0, 0, 0} Real Nat Real (@instHPow.{0, 0} Real Nat (@NPow.toPow.{0} Real (@Monoid.toNPow.{0} Real Real.instMonoid))) (ec47247_3900_1_34 P) ec47247_3900_1_62)) (And (@Eq.{1} Real (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.false (@HPow.hPow.{0, 0, 0} Real Nat Real (@instHPow.{0, 0} Real Nat (@NPow.toPow.{0} Real (@Monoid.toNPow.{0} Real Real.instMonoid))) (ec47247_3900_1_34 P) ec47247_3900_1_62)) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale ec47247_3900_1_62 (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.false (ec47247_3900_1_34 P)))) (@LE.le.{0} Real Real.instLE (@OfNat.ofNat.{0} Real (nat_lit 0) (@Zero.toOfNat0.{0} Real Real.instZero)) (ec47247_3900_1_34 P) → @LE.le.{0} Real Real.instLE (ec47247_3900_1_34 P) (@OfNat.ofNat.{0} Real (nat_lit 0) (@Zero.toOfNat0.{0} Real Real.instZero)) → @Eq.{1} Real (@HPow.hPow.{0, 0, 0} Real Nat Real (@instHPow.{0, 0} Real Nat (@NPow.toPow.{0} Real (@Monoid.toNPow.{0} Real Real.instMonoid))) (ec47247_3900_1_34 P) ec47247_3900_1_62) (@OfNat.ofNat.{0} Real (nat_lit 0) (@Zero.toOfNat0.{0} Real Real.instZero)))) :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) ↦ (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.npowLit Bool.false (ec47247_3900_1_34 P) ec47247_3900_1_62 (@Eq.refl.{1} Bool Bool.true)).2

omit hL in
theorem ec47247_3900_1_270 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters), @Eq.{1} Real (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.false (@HPow.hPow.{0, 0, 0} Real Nat Real (@instHPow.{0, 0} Real Nat (@NPow.toPow.{0} Real (@Monoid.toNPow.{0} Real Real.instMonoid))) (ec47247_3900_1_34 P) ec47247_3900_1_62)) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale ec47247_3900_1_62 (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.false (ec47247_3900_1_34 P))) :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) ↦ (ec47247_3900_1_268 P).2.1

omit hL in
@[reducible] noncomputable def ec47247_3900_1_271 :
    Nat :=
  Nat.mul (nat_lit 256) ec47247_3900_1_249

omit hL in
@[reducible] noncomputable def ec47247_3900_1_272 :
    Nat :=
  Nat.mul (nat_lit 12800) ec47247_3900_1_252

omit hL in
@[reducible] noncomputable def ec47247_3900_1_273 :
    Nat :=
  Nat.mul (nat_lit 300) ec47247_3900_1_242

omit hL in
@[reducible] noncomputable def ec47247_3900_1_274 :
    Nat :=
  Nat.mul (nat_lit 256) ec47247_3900_1_257

omit hL in
@[reducible] noncomputable def ec47247_3900_1_276 :
    Nat :=
  ec47247_3900_1_187 ec47247_3900_1_57

omit hL in
@[reducible] noncomputable def ec47247_3900_1_278 :
    Nat :=
  Nat.mul (nat_lit 6) ec47247_3900_1_265

omit hL in
@[reducible] noncomputable def ec47247_3900_1_279 :
    Nat :=
  ec47247_3900_1_185 ec47247_3900_1_57

omit hL in
@[reducible] noncomputable def ec47247_3900_1_280 :
    Nat :=
  Nat.mul (nat_lit 64) ec47247_3900_1_261

omit hL in
@[reducible] noncomputable def ec47247_3900_1_281 :
    Nat :=
  Nat.mul (nat_lit 256) ec47247_3900_1_264

omit hL in
@[reducible] noncomputable def ec47247_3900_1_282 :
    Nat :=
  ec47247_3900_1_188 ec47247_3900_1_65

omit hL in
@[reducible] noncomputable def ec47247_3900_1_286 :
    Nat :=
  ec47247_3900_1_184 ec47247_3900_1_65

omit hL in
@[reducible] noncomputable def ec47247_3900_1_287 :
    Nat :=
  Nat.mul (Nat.succ (nat_lit 2610577)) ec47247_3900_1_258

omit hL in
@[reducible] noncomputable def ec47247_3900_1_289 :
    Nat :=
  ec47247_3900_1_233 ec47247_3900_1_58

omit hL in
@[reducible] noncomputable def ec47247_3900_1_290 :
    Nat :=
  ec47247_3900_1_187 ec47247_3900_1_100

omit hL in
@[reducible] noncomputable def ec47247_3900_1_291 :
    Nat :=
  ec47247_3900_1_184 ec47247_3900_1_102

omit hL in
@[reducible] noncomputable def ec47247_3900_1_292 :
    Nat :=
  ec47247_3900_1_188 ec47247_3900_1_102

omit hL in
@[reducible] noncomputable def ec47247_3900_1_294 :
    Nat :=
  Nat.mul (nat_lit 6400) ec47247_3900_1_286

omit hL in
@[reducible] noncomputable def ec47247_3900_1_295 :
    Nat :=
  ec47247_3900_1_185 ec47247_3900_1_100

omit hL in
@[reducible] noncomputable def ec47247_3900_1_300 :
    Nat :=
  Nat.add ec47247_3900_1_279 (nat_lit 0)

omit hL in
@[reducible] noncomputable def ec47247_3900_1_304 :
    Nat :=
  Nat.mul (nat_lit 64) ec47247_3900_1_290

omit hL in
@[reducible] noncomputable def ec47247_3900_1_308 :
    Nat :=
  Nat.mul (nat_lit 10) ec47247_3900_1_295

omit hL in
@[reducible] noncomputable def ec47247_3900_1_312 :
    Nat :=
  ec47247_3900_1_235 ec47247_3900_1_118

omit hL in
@[reducible] noncomputable def ec47247_3900_1_313 :
    Nat :=
  Nat.add ec47247_3900_1_164 ec47247_3900_1_152

omit hL in
@[reducible] noncomputable def ec47247_3900_1_314 :
    Nat :=
  Nat.mul (nat_lit 6) ec47247_3900_1_292

omit hL in
@[reducible] noncomputable def ec47247_3900_1_315 :
    Nat :=
  Nat.mul (nat_lit 100) ec47247_3900_1_291

omit hL in
@[reducible] noncomputable def ec47247_3900_1_317 :
    Nat :=
  Nat.add ec47247_3900_1_180 ec47247_3900_1_174

omit hL in
@[reducible] noncomputable def ec47247_3900_1_321 :
    Nat :=
  Nat.mul (Nat.succ (nat_lit 639)) ec47247_3900_1_300

omit hL in
@[reducible] noncomputable def ec47247_3900_1_357 :
    Nat :=
  Nat.add ec47247_3900_1_203 ec47247_3900_1_264

omit hL in
@[reducible] noncomputable def ec47247_3900_1_359 :
    Nat :=
  ec47247_3900_1_238 ec47247_3900_1_256

omit hL in
@[reducible] noncomputable def ec47247_3900_1_361 :
    Nat :=
  Nat.add ec47247_3900_1_250 ec47247_3900_1_221

omit hL in
@[reducible] noncomputable def ec47247_3900_1_364 :
    Nat :=
  Nat.add ec47247_3900_1_230 ec47247_3900_1_266

omit hL in
@[reducible] noncomputable def ec47247_3900_1_366 :
    Nat :=
  Nat.add ec47247_3900_1_194 ec47247_3900_1_254

omit hL in
@[reducible] noncomputable def ec47247_3900_1_367 :
    Nat :=
  Nat.add ec47247_3900_1_218 ec47247_3900_1_263

omit hL in
@[reducible] noncomputable def ec47247_3900_1_368 :
    Nat :=
  Nat.add ec47247_3900_1_278 ec47247_3900_1_228

omit hL in
@[reducible] noncomputable def ec47247_3900_1_370 :
    Nat :=
  Nat.add ec47247_3900_1_273 ec47247_3900_1_193

omit hL in
@[reducible] noncomputable def ec47247_3900_1_371 :
    Nat :=
  ec47247_3900_1_238 ec47247_3900_1_281

omit hL in
@[reducible] noncomputable def ec47247_3900_1_372 :
    Nat :=
  Nat.add ec47247_3900_1_219 ec47247_3900_1_272

omit hL in
@[reducible] noncomputable def ec47247_3900_1_375 :
    Nat :=
  Nat.add ec47247_3900_1_201 ec47247_3900_1_271

omit hL in
theorem ec47247_3900_1_377 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters), @LE.le.{0} Real Real.instLE (@Nat.cast.{0} Real Real.instNatCast ec47247_3900_1_339) (@Nat.cast.{0} Real Real.instNatCast (OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters.s P)) :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Asym.natLe ec47247_3900_1_339 (OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters.s P) (OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.scale_bounds P).1

omit hL in
@[reducible] noncomputable def ec47247_3900_1_378 :
    Nat :=
  ec47247_3900_1_17 ec47247_3900_1_357

omit hL in
@[reducible] noncomputable def ec47247_3900_1_379 :
    Nat :=
  ec47247_3900_1_17 ec47247_3900_1_361

omit hL in
@[reducible] noncomputable def ec47247_3900_1_380 :
    Nat :=
  ec47247_3900_1_5 ec47247_3900_1_366

omit hL in
@[reducible] noncomputable def ec47247_3900_1_382 :
    Nat :=
  Nat.mul (Nat.succ (nat_lit 593)) ec47247_3900_1_367

omit hL in
theorem ec47247_3900_1_383 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters), And (@LT.lt.{0} Real Real.instLT (@OfNat.ofNat.{0} Real (nat_lit 0) (@Zero.toOfNat0.{0} Real Real.instZero)) (Real.exp (ec47247_3900_1_381 P))) (@Eq.{1} Real (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.false (Real.exp (ec47247_3900_1_381 P))) (ec47247_3900_1_381 P)) :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Rules.exp_false (ec47247_3900_1_381 P)

omit hL in
@[reducible] noncomputable def ec47247_3900_1_385 :
    Nat :=
  Nat.add ec47247_3900_1_260 ec47247_3900_1_280

omit hL in
@[reducible] noncomputable def ec47247_3900_1_389 :
    Nat :=
  Nat.add ec47247_3900_1_253 ec47247_3900_1_274

omit hL in
theorem ec47247_3900_1_392 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters), @LT.lt.{0} Real Real.instLT (@OfNat.ofNat.{0} Real (nat_lit 0) (@Zero.toOfNat0.{0} Real Real.instZero)) (Real.exp (ec47247_3900_1_381 P)) :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) ↦ (ec47247_3900_1_383 P).1

omit hL in
@[reducible] noncomputable def ec47247_3900_1_393 :
    Nat :=
  Nat.mul (Nat.succ (nat_lit 5)) ec47247_3900_1_372

omit hL in
theorem ec47247_3900_1_394 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters), OAI.NumberTheory.Transcendence.Arith.Scl.Rules.Scale (@HMul.hMul.{0, 0, 0} Real Real Real (@instHMul.{0} Real Real.instMul) ec47247_3900_1_318 (ec47247_3900_1_74 P)) (ec47247_3900_1_74 P) Bool.false (nat_lit 8) (nat_lit 1) :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Rules.Scale.left ec47247_3900_1_318 (ec47247_3900_1_74 P) Bool.false (nat_lit 8) (nat_lit 1) (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.Scale.nat (nat_lit 8))

omit hL in
@[reducible] noncomputable def ec47247_3900_1_395 :
    Nat :=
  Nat.mul (Nat.succ (nat_lit 299)) ec47247_3900_1_375

omit hL in
@[reducible] noncomputable def ec47247_3900_1_396 :
    Nat :=
  ec47247_3900_1_17 ec47247_3900_1_370

omit hL in
@[reducible] noncomputable def ec47247_3900_1_397 :
    Nat :=
  Nat.mul (Nat.succ (nat_lit 12799)) ec47247_3900_1_368

omit hL in
@[reducible] noncomputable def ec47247_3900_1_406 :
    Nat :=
  Nat.add ec47247_3900_1_259 ec47247_3900_1_294

omit hL in
@[reducible] noncomputable def ec47247_3900_1_411 :
    Nat :=
  Nat.mul (Nat.succ (nat_lit 9)) ec47247_3900_1_385

omit hL in
theorem ec47247_3900_1_412 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters), And (@LT.lt.{0} Real Real.instLT (@OfNat.ofNat.{0} Real (nat_lit 0) (@Zero.toOfNat0.{0} Real Real.instZero)) (Real.exp (ec47247_3900_1_400 P))) (@Eq.{1} Real (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.false (Real.exp (ec47247_3900_1_400 P))) (ec47247_3900_1_400 P)) :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Rules.exp_false (ec47247_3900_1_400 P)

omit hL in
theorem ec47247_3900_1_413 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters), And (@LT.lt.{0} Real Real.instLT (@OfNat.ofNat.{0} Real (nat_lit 0) (@Zero.toOfNat0.{0} Real Real.instZero)) (Real.exp (ec47247_3900_1_399 P))) (@Eq.{1} Real (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.false (Real.exp (ec47247_3900_1_399 P))) (ec47247_3900_1_399 P)) :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Rules.exp_false (ec47247_3900_1_399 P)

omit hL in
@[reducible] noncomputable def ec47247_3900_1_414 :
    Nat :=
  ec47247_3900_1_5 ec47247_3900_1_389

omit hL in
theorem ec47247_3900_1_415 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters), @Eq.{1} Real (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.false (Real.exp (ec47247_3900_1_400 P))) (ec47247_3900_1_400 P) :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) ↦ (ec47247_3900_1_412 P).2

omit hL in
theorem ec47247_3900_1_417 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters), And (@Eq.{1} Real (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.false (@Inv.inv.{0} Real Real.instInv (ec47247_3900_1_407 P))) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.false (ec47247_3900_1_407 P)))) (And (@LT.lt.{0} Real Real.instLT (@OfNat.ofNat.{0} Real (nat_lit 0) (@Zero.toOfNat0.{0} Real Real.instZero)) (ec47247_3900_1_407 P) → @LT.lt.{0} Real Real.instLT (@OfNat.ofNat.{0} Real (nat_lit 0) (@Zero.toOfNat0.{0} Real Real.instZero)) (@Inv.inv.{0} Real Real.instInv (ec47247_3900_1_407 P))) (And (@LT.lt.{0} Real Real.instLT (ec47247_3900_1_407 P) (@OfNat.ofNat.{0} Real (nat_lit 0) (@Zero.toOfNat0.{0} Real Real.instZero)) → @LT.lt.{0} Real Real.instLT (@Inv.inv.{0} Real Real.instInv (ec47247_3900_1_407 P)) (@OfNat.ofNat.{0} Real (nat_lit 0) (@Zero.toOfNat0.{0} Real Real.instZero))) (And (@LE.le.{0} Real Real.instLE (@OfNat.ofNat.{0} Real (nat_lit 0) (@Zero.toOfNat0.{0} Real Real.instZero)) (ec47247_3900_1_407 P) → @LE.le.{0} Real Real.instLE (@OfNat.ofNat.{0} Real (nat_lit 0) (@Zero.toOfNat0.{0} Real Real.instZero)) (@Inv.inv.{0} Real Real.instInv (ec47247_3900_1_407 P))) (@LE.le.{0} Real Real.instLE (ec47247_3900_1_407 P) (@OfNat.ofNat.{0} Real (nat_lit 0) (@Zero.toOfNat0.{0} Real Real.instZero)) → @LE.le.{0} Real Real.instLE (@Inv.inv.{0} Real Real.instInv (ec47247_3900_1_407 P)) (@OfNat.ofNat.{0} Real (nat_lit 0) (@Zero.toOfNat0.{0} Real Real.instZero)))))) :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Rules.inv_rules Bool.false (ec47247_3900_1_407 P)

omit hL in
@[reducible] noncomputable def ec47247_3900_1_419 :
    Nat :=
  Nat.add ec47247_3900_1_248 ec47247_3900_1_315

omit hL in
@[reducible] noncomputable def ec47247_3900_1_424 :
    Nat :=
  Nat.add ec47247_3900_1_308 ec47247_3900_1_246

omit hL in
theorem ec47247_3900_1_425 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters), @Eq.{1} Real (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.false (@Inv.inv.{0} Real Real.instInv (ec47247_3900_1_407 P))) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.false (ec47247_3900_1_407 P))) :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) ↦ (ec47247_3900_1_417 P).1

omit hL in
@[reducible] noncomputable def ec47247_3900_1_433 :
    Nat :=
  ec47247_3900_1_5 ec47247_3900_1_406

omit hL in
@[reducible] noncomputable def ec47247_3900_1_435 :
    Nat :=
  Nat.add ec47247_3900_1_314 ec47247_3900_1_282

omit hL in
@[reducible] noncomputable def ec47247_3900_1_443 :
    Nat → Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.neg ec47247_3900_1_441

omit hL in
@[reducible] noncomputable def ec47247_3900_1_445 :
    Nat → Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.pos ec47247_3900_1_441

omit hL in
theorem ec47247_3900_1_447 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters), And (@LT.lt.{0} Real Real.instLT (@OfNat.ofNat.{0} Real (nat_lit 0) (@Zero.toOfNat0.{0} Real Real.instZero)) (ec47247_3900_1_410 P) → @LT.lt.{0} Real Real.instLT (@OfNat.ofNat.{0} Real (nat_lit 0) (@Zero.toOfNat0.{0} Real Real.instZero)) (OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters.H P) → @LT.lt.{0} Real Real.instLT (@OfNat.ofNat.{0} Real (nat_lit 0) (@Zero.toOfNat0.{0} Real Real.instZero)) (@HMul.hMul.{0, 0, 0} Real Real Real (@instHMul.{0} Real Real.instMul) (ec47247_3900_1_410 P) (OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters.H P))) (And (@LT.lt.{0} Real Real.instLT (@OfNat.ofNat.{0} Real (nat_lit 0) (@Zero.toOfNat0.{0} Real Real.instZero)) (ec47247_3900_1_410 P) → @LT.lt.{0} Real Real.instLT (OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters.H P) (@OfNat.ofNat.{0} Real (nat_lit 0) (@Zero.toOfNat0.{0} Real Real.instZero)) → @LT.lt.{0} Real Real.instLT (@HMul.hMul.{0, 0, 0} Real Real Real (@instHMul.{0} Real Real.instMul) (ec47247_3900_1_410 P) (OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters.H P)) (@OfNat.ofNat.{0} Real (nat_lit 0) (@Zero.toOfNat0.{0} Real Real.instZero))) (And (@LT.lt.{0} Real Real.instLT (ec47247_3900_1_410 P) (@OfNat.ofNat.{0} Real (nat_lit 0) (@Zero.toOfNat0.{0} Real Real.instZero)) → @LT.lt.{0} Real Real.instLT (@OfNat.ofNat.{0} Real (nat_lit 0) (@Zero.toOfNat0.{0} Real Real.instZero)) (OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters.H P) → @LT.lt.{0} Real Real.instLT (@HMul.hMul.{0, 0, 0} Real Real Real (@instHMul.{0} Real Real.instMul) (ec47247_3900_1_410 P) (OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters.H P)) (@OfNat.ofNat.{0} Real (nat_lit 0) (@Zero.toOfNat0.{0} Real Real.instZero))) (And (@LT.lt.{0} Real Real.instLT (ec47247_3900_1_410 P) (@OfNat.ofNat.{0} Real (nat_lit 0) (@Zero.toOfNat0.{0} Real Real.instZero)) → @LT.lt.{0} Real Real.instLT (OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters.H P) (@OfNat.ofNat.{0} Real (nat_lit 0) (@Zero.toOfNat0.{0} Real Real.instZero)) → @LT.lt.{0} Real Real.instLT (@OfNat.ofNat.{0} Real (nat_lit 0) (@Zero.toOfNat0.{0} Real Real.instZero)) (@HMul.hMul.{0, 0, 0} Real Real Real (@instHMul.{0} Real Real.instMul) (ec47247_3900_1_410 P) (OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters.H P))) (And (@LE.le.{0} Real Real.instLE (@OfNat.ofNat.{0} Real (nat_lit 0) (@Zero.toOfNat0.{0} Real Real.instZero)) (ec47247_3900_1_410 P) → @LE.le.{0} Real Real.instLE (@OfNat.ofNat.{0} Real (nat_lit 0) (@Zero.toOfNat0.{0} Real Real.instZero)) (OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters.H P) → @LE.le.{0} Real Real.instLE (@OfNat.ofNat.{0} Real (nat_lit 0) (@Zero.toOfNat0.{0} Real Real.instZero)) (@HMul.hMul.{0, 0, 0} Real Real Real (@instHMul.{0} Real Real.instMul) (ec47247_3900_1_410 P) (OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters.H P))) (And (@LE.le.{0} Real Real.instLE (@OfNat.ofNat.{0} Real (nat_lit 0) (@Zero.toOfNat0.{0} Real Real.instZero)) (ec47247_3900_1_410 P) → @LE.le.{0} Real Real.instLE (OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters.H P) (@OfNat.ofNat.{0} Real (nat_lit 0) (@Zero.toOfNat0.{0} Real Real.instZero)) → @LE.le.{0} Real Real.instLE (@HMul.hMul.{0, 0, 0} Real Real Real (@instHMul.{0} Real Real.instMul) (ec47247_3900_1_410 P) (OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters.H P)) (@OfNat.ofNat.{0} Real (nat_lit 0) (@Zero.toOfNat0.{0} Real Real.instZero))) (And (@LE.le.{0} Real Real.instLE (ec47247_3900_1_410 P) (@OfNat.ofNat.{0} Real (nat_lit 0) (@Zero.toOfNat0.{0} Real Real.instZero)) → @LE.le.{0} Real Real.instLE (@OfNat.ofNat.{0} Real (nat_lit 0) (@Zero.toOfNat0.{0} Real Real.instZero)) (OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters.H P) → @LE.le.{0} Real Real.instLE (@HMul.hMul.{0, 0, 0} Real Real Real (@instHMul.{0} Real Real.instMul) (ec47247_3900_1_410 P) (OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters.H P)) (@OfNat.ofNat.{0} Real (nat_lit 0) (@Zero.toOfNat0.{0} Real Real.instZero))) (And (@LE.le.{0} Real Real.instLE (ec47247_3900_1_410 P) (@OfNat.ofNat.{0} Real (nat_lit 0) (@Zero.toOfNat0.{0} Real Real.instZero)) → @LE.le.{0} Real Real.instLE (OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters.H P) (@OfNat.ofNat.{0} Real (nat_lit 0) (@Zero.toOfNat0.{0} Real Real.instZero)) → @LE.le.{0} Real Real.instLE (@OfNat.ofNat.{0} Real (nat_lit 0) (@Zero.toOfNat0.{0} Real Real.instZero)) (@HMul.hMul.{0, 0, 0} Real Real Real (@instHMul.{0} Real Real.instMul) (ec47247_3900_1_410 P) (OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters.H P))) (And (@LE.le.{0} Real Real.instLE (@OfNat.ofNat.{0} Real (nat_lit 0) (@Zero.toOfNat0.{0} Real Real.instZero)) (ec47247_3900_1_410 P) → @LE.le.{0} Real Real.instLE (ec47247_3900_1_410 P) (@OfNat.ofNat.{0} Real (nat_lit 0) (@Zero.toOfNat0.{0} Real Real.instZero)) → @Eq.{1} Real (@HMul.hMul.{0, 0, 0} Real Real Real (@instHMul.{0} Real Real.instMul) (ec47247_3900_1_410 P) (OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters.H P)) (@OfNat.ofNat.{0} Real (nat_lit 0) (@Zero.toOfNat0.{0} Real Real.instZero))) (And (@LE.le.{0} Real Real.instLE (@OfNat.ofNat.{0} Real (nat_lit 0) (@Zero.toOfNat0.{0} Real Real.instZero)) (OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters.H P) → @LE.le.{0} Real Real.instLE (OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters.H P) (@OfNat.ofNat.{0} Real (nat_lit 0) (@Zero.toOfNat0.{0} Real Real.instZero)) → @Eq.{1} Real (@HMul.hMul.{0, 0, 0} Real Real Real (@instHMul.{0} Real Real.instMul) (ec47247_3900_1_410 P) (OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters.H P)) (@OfNat.ofNat.{0} Real (nat_lit 0) (@Zero.toOfNat0.{0} Real Real.instZero))) (And (@LT.lt.{0} Real Real.instLT (@OfNat.ofNat.{0} Real (nat_lit 0) (@Zero.toOfNat0.{0} Real Real.instZero)) (@HMul.hMul.{0, 0, 0} Real Real Real (@instHMul.{0} Real Real.instMul) (ec47247_3900_1_410 P) (OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters.H P)) → @Eq.{1} Real (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.false (@HMul.hMul.{0, 0, 0} Real Real Real (@instHMul.{0} Real Real.instMul) (ec47247_3900_1_410 P) (OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters.H P))) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.add (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.false (ec47247_3900_1_410 P)) (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.false (OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters.H P)))) (@LT.lt.{0} Real Real.instLT (@HMul.hMul.{0, 0, 0} Real Real Real (@instHMul.{0} Real Real.instMul) (ec47247_3900_1_410 P) (OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters.H P)) (@OfNat.ofNat.{0} Real (nat_lit 0) (@Zero.toOfNat0.{0} Real Real.instZero)) → @Eq.{1} Real (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.false (@HMul.hMul.{0, 0, 0} Real Real Real (@instHMul.{0} Real Real.instMul) (ec47247_3900_1_410 P) (OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters.H P))) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.add (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.false (ec47247_3900_1_410 P)) (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.false (OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters.H P)))))))))))))) :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Rules.mul_rules Bool.false (ec47247_3900_1_410 P) (OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters.H P)

omit hL in
theorem ec47247_3900_1_449 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters), And (@LT.lt.{0} Real Real.instLT (@OfNat.ofNat.{0} Real (nat_lit 0) (@Zero.toOfNat0.{0} Real Real.instZero)) (ec47247_3900_1_409 P) → @LT.lt.{0} Real Real.instLT (@OfNat.ofNat.{0} Real (nat_lit 0) (@Zero.toOfNat0.{0} Real Real.instZero)) (OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters.H P) → @LT.lt.{0} Real Real.instLT (@OfNat.ofNat.{0} Real (nat_lit 0) (@Zero.toOfNat0.{0} Real Real.instZero)) (@HMul.hMul.{0, 0, 0} Real Real Real (@instHMul.{0} Real Real.instMul) (ec47247_3900_1_409 P) (OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters.H P))) (And (@LT.lt.{0} Real Real.instLT (@OfNat.ofNat.{0} Real (nat_lit 0) (@Zero.toOfNat0.{0} Real Real.instZero)) (ec47247_3900_1_409 P) → @LT.lt.{0} Real Real.instLT (OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters.H P) (@OfNat.ofNat.{0} Real (nat_lit 0) (@Zero.toOfNat0.{0} Real Real.instZero)) → @LT.lt.{0} Real Real.instLT (@HMul.hMul.{0, 0, 0} Real Real Real (@instHMul.{0} Real Real.instMul) (ec47247_3900_1_409 P) (OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters.H P)) (@OfNat.ofNat.{0} Real (nat_lit 0) (@Zero.toOfNat0.{0} Real Real.instZero))) (And (@LT.lt.{0} Real Real.instLT (ec47247_3900_1_409 P) (@OfNat.ofNat.{0} Real (nat_lit 0) (@Zero.toOfNat0.{0} Real Real.instZero)) → @LT.lt.{0} Real Real.instLT (@OfNat.ofNat.{0} Real (nat_lit 0) (@Zero.toOfNat0.{0} Real Real.instZero)) (OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters.H P) → @LT.lt.{0} Real Real.instLT (@HMul.hMul.{0, 0, 0} Real Real Real (@instHMul.{0} Real Real.instMul) (ec47247_3900_1_409 P) (OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters.H P)) (@OfNat.ofNat.{0} Real (nat_lit 0) (@Zero.toOfNat0.{0} Real Real.instZero))) (And (@LT.lt.{0} Real Real.instLT (ec47247_3900_1_409 P) (@OfNat.ofNat.{0} Real (nat_lit 0) (@Zero.toOfNat0.{0} Real Real.instZero)) → @LT.lt.{0} Real Real.instLT (OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters.H P) (@OfNat.ofNat.{0} Real (nat_lit 0) (@Zero.toOfNat0.{0} Real Real.instZero)) → @LT.lt.{0} Real Real.instLT (@OfNat.ofNat.{0} Real (nat_lit 0) (@Zero.toOfNat0.{0} Real Real.instZero)) (@HMul.hMul.{0, 0, 0} Real Real Real (@instHMul.{0} Real Real.instMul) (ec47247_3900_1_409 P) (OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters.H P))) (And (@LE.le.{0} Real Real.instLE (@OfNat.ofNat.{0} Real (nat_lit 0) (@Zero.toOfNat0.{0} Real Real.instZero)) (ec47247_3900_1_409 P) → @LE.le.{0} Real Real.instLE (@OfNat.ofNat.{0} Real (nat_lit 0) (@Zero.toOfNat0.{0} Real Real.instZero)) (OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters.H P) → @LE.le.{0} Real Real.instLE (@OfNat.ofNat.{0} Real (nat_lit 0) (@Zero.toOfNat0.{0} Real Real.instZero)) (@HMul.hMul.{0, 0, 0} Real Real Real (@instHMul.{0} Real Real.instMul) (ec47247_3900_1_409 P) (OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters.H P))) (And (@LE.le.{0} Real Real.instLE (@OfNat.ofNat.{0} Real (nat_lit 0) (@Zero.toOfNat0.{0} Real Real.instZero)) (ec47247_3900_1_409 P) → @LE.le.{0} Real Real.instLE (OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters.H P) (@OfNat.ofNat.{0} Real (nat_lit 0) (@Zero.toOfNat0.{0} Real Real.instZero)) → @LE.le.{0} Real Real.instLE (@HMul.hMul.{0, 0, 0} Real Real Real (@instHMul.{0} Real Real.instMul) (ec47247_3900_1_409 P) (OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters.H P)) (@OfNat.ofNat.{0} Real (nat_lit 0) (@Zero.toOfNat0.{0} Real Real.instZero))) (And (@LE.le.{0} Real Real.instLE (ec47247_3900_1_409 P) (@OfNat.ofNat.{0} Real (nat_lit 0) (@Zero.toOfNat0.{0} Real Real.instZero)) → @LE.le.{0} Real Real.instLE (@OfNat.ofNat.{0} Real (nat_lit 0) (@Zero.toOfNat0.{0} Real Real.instZero)) (OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters.H P) → @LE.le.{0} Real Real.instLE (@HMul.hMul.{0, 0, 0} Real Real Real (@instHMul.{0} Real Real.instMul) (ec47247_3900_1_409 P) (OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters.H P)) (@OfNat.ofNat.{0} Real (nat_lit 0) (@Zero.toOfNat0.{0} Real Real.instZero))) (And (@LE.le.{0} Real Real.instLE (ec47247_3900_1_409 P) (@OfNat.ofNat.{0} Real (nat_lit 0) (@Zero.toOfNat0.{0} Real Real.instZero)) → @LE.le.{0} Real Real.instLE (OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters.H P) (@OfNat.ofNat.{0} Real (nat_lit 0) (@Zero.toOfNat0.{0} Real Real.instZero)) → @LE.le.{0} Real Real.instLE (@OfNat.ofNat.{0} Real (nat_lit 0) (@Zero.toOfNat0.{0} Real Real.instZero)) (@HMul.hMul.{0, 0, 0} Real Real Real (@instHMul.{0} Real Real.instMul) (ec47247_3900_1_409 P) (OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters.H P))) (And (@LE.le.{0} Real Real.instLE (@OfNat.ofNat.{0} Real (nat_lit 0) (@Zero.toOfNat0.{0} Real Real.instZero)) (ec47247_3900_1_409 P) → @LE.le.{0} Real Real.instLE (ec47247_3900_1_409 P) (@OfNat.ofNat.{0} Real (nat_lit 0) (@Zero.toOfNat0.{0} Real Real.instZero)) → @Eq.{1} Real (@HMul.hMul.{0, 0, 0} Real Real Real (@instHMul.{0} Real Real.instMul) (ec47247_3900_1_409 P) (OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters.H P)) (@OfNat.ofNat.{0} Real (nat_lit 0) (@Zero.toOfNat0.{0} Real Real.instZero))) (And (@LE.le.{0} Real Real.instLE (@OfNat.ofNat.{0} Real (nat_lit 0) (@Zero.toOfNat0.{0} Real Real.instZero)) (OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters.H P) → @LE.le.{0} Real Real.instLE (OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters.H P) (@OfNat.ofNat.{0} Real (nat_lit 0) (@Zero.toOfNat0.{0} Real Real.instZero)) → @Eq.{1} Real (@HMul.hMul.{0, 0, 0} Real Real Real (@instHMul.{0} Real Real.instMul) (ec47247_3900_1_409 P) (OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters.H P)) (@OfNat.ofNat.{0} Real (nat_lit 0) (@Zero.toOfNat0.{0} Real Real.instZero))) (And (@LT.lt.{0} Real Real.instLT (@OfNat.ofNat.{0} Real (nat_lit 0) (@Zero.toOfNat0.{0} Real Real.instZero)) (@HMul.hMul.{0, 0, 0} Real Real Real (@instHMul.{0} Real Real.instMul) (ec47247_3900_1_409 P) (OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters.H P)) → @Eq.{1} Real (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.false (@HMul.hMul.{0, 0, 0} Real Real Real (@instHMul.{0} Real Real.instMul) (ec47247_3900_1_409 P) (OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters.H P))) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.add (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.false (ec47247_3900_1_409 P)) (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.false (OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters.H P)))) (@LT.lt.{0} Real Real.instLT (@HMul.hMul.{0, 0, 0} Real Real Real (@instHMul.{0} Real Real.instMul) (ec47247_3900_1_409 P) (OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters.H P)) (@OfNat.ofNat.{0} Real (nat_lit 0) (@Zero.toOfNat0.{0} Real Real.instZero)) → @Eq.{1} Real (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.false (@HMul.hMul.{0, 0, 0} Real Real Real (@instHMul.{0} Real Real.instMul) (ec47247_3900_1_409 P) (OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters.H P))) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.add (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.false (ec47247_3900_1_409 P)) (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.false (OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters.H P)))))))))))))) :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Rules.mul_rules Bool.false (ec47247_3900_1_409 P) (OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters.H P)

omit hL in
@[reducible] noncomputable def ec47247_3900_1_451 :
    Nat :=
  Nat.mul (Nat.succ (nat_lit 4095)) ec47247_3900_1_424

omit hL in
@[reducible] noncomputable def ec47247_3900_1_452 :
    Nat :=
  Nat.mul (Nat.succ (nat_lit 38399)) ec47247_3900_1_419

omit hL in
theorem ec47247_3900_1_454 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (L : Real), And (@LT.lt.{0} Real Real.instLT (@OfNat.ofNat.{0} Real (nat_lit 0) (@Zero.toOfNat0.{0} Real Real.instZero)) L → @LT.lt.{0} Real Real.instLT (@OfNat.ofNat.{0} Real (nat_lit 0) (@Zero.toOfNat0.{0} Real Real.instZero)) (ec47247_3900_1_434 P) → @LT.lt.{0} Real Real.instLT (@OfNat.ofNat.{0} Real (nat_lit 0) (@Zero.toOfNat0.{0} Real Real.instZero)) (@HMul.hMul.{0, 0, 0} Real Real Real (@instHMul.{0} Real Real.instMul) L (ec47247_3900_1_434 P))) (And (@LT.lt.{0} Real Real.instLT (@OfNat.ofNat.{0} Real (nat_lit 0) (@Zero.toOfNat0.{0} Real Real.instZero)) L → @LT.lt.{0} Real Real.instLT (ec47247_3900_1_434 P) (@OfNat.ofNat.{0} Real (nat_lit 0) (@Zero.toOfNat0.{0} Real Real.instZero)) → @LT.lt.{0} Real Real.instLT (@HMul.hMul.{0, 0, 0} Real Real Real (@instHMul.{0} Real Real.instMul) L (ec47247_3900_1_434 P)) (@OfNat.ofNat.{0} Real (nat_lit 0) (@Zero.toOfNat0.{0} Real Real.instZero))) (And (@LT.lt.{0} Real Real.instLT L (@OfNat.ofNat.{0} Real (nat_lit 0) (@Zero.toOfNat0.{0} Real Real.instZero)) → @LT.lt.{0} Real Real.instLT (@OfNat.ofNat.{0} Real (nat_lit 0) (@Zero.toOfNat0.{0} Real Real.instZero)) (ec47247_3900_1_434 P) → @LT.lt.{0} Real Real.instLT (@HMul.hMul.{0, 0, 0} Real Real Real (@instHMul.{0} Real Real.instMul) L (ec47247_3900_1_434 P)) (@OfNat.ofNat.{0} Real (nat_lit 0) (@Zero.toOfNat0.{0} Real Real.instZero))) (And (@LT.lt.{0} Real Real.instLT L (@OfNat.ofNat.{0} Real (nat_lit 0) (@Zero.toOfNat0.{0} Real Real.instZero)) → @LT.lt.{0} Real Real.instLT (ec47247_3900_1_434 P) (@OfNat.ofNat.{0} Real (nat_lit 0) (@Zero.toOfNat0.{0} Real Real.instZero)) → @LT.lt.{0} Real Real.instLT (@OfNat.ofNat.{0} Real (nat_lit 0) (@Zero.toOfNat0.{0} Real Real.instZero)) (@HMul.hMul.{0, 0, 0} Real Real Real (@instHMul.{0} Real Real.instMul) L (ec47247_3900_1_434 P))) (And (@LE.le.{0} Real Real.instLE (@OfNat.ofNat.{0} Real (nat_lit 0) (@Zero.toOfNat0.{0} Real Real.instZero)) L → @LE.le.{0} Real Real.instLE (@OfNat.ofNat.{0} Real (nat_lit 0) (@Zero.toOfNat0.{0} Real Real.instZero)) (ec47247_3900_1_434 P) → @LE.le.{0} Real Real.instLE (@OfNat.ofNat.{0} Real (nat_lit 0) (@Zero.toOfNat0.{0} Real Real.instZero)) (@HMul.hMul.{0, 0, 0} Real Real Real (@instHMul.{0} Real Real.instMul) L (ec47247_3900_1_434 P))) (And (@LE.le.{0} Real Real.instLE (@OfNat.ofNat.{0} Real (nat_lit 0) (@Zero.toOfNat0.{0} Real Real.instZero)) L → @LE.le.{0} Real Real.instLE (ec47247_3900_1_434 P) (@OfNat.ofNat.{0} Real (nat_lit 0) (@Zero.toOfNat0.{0} Real Real.instZero)) → @LE.le.{0} Real Real.instLE (@HMul.hMul.{0, 0, 0} Real Real Real (@instHMul.{0} Real Real.instMul) L (ec47247_3900_1_434 P)) (@OfNat.ofNat.{0} Real (nat_lit 0) (@Zero.toOfNat0.{0} Real Real.instZero))) (And (@LE.le.{0} Real Real.instLE L (@OfNat.ofNat.{0} Real (nat_lit 0) (@Zero.toOfNat0.{0} Real Real.instZero)) → @LE.le.{0} Real Real.instLE (@OfNat.ofNat.{0} Real (nat_lit 0) (@Zero.toOfNat0.{0} Real Real.instZero)) (ec47247_3900_1_434 P) → @LE.le.{0} Real Real.instLE (@HMul.hMul.{0, 0, 0} Real Real Real (@instHMul.{0} Real Real.instMul) L (ec47247_3900_1_434 P)) (@OfNat.ofNat.{0} Real (nat_lit 0) (@Zero.toOfNat0.{0} Real Real.instZero))) (And (@LE.le.{0} Real Real.instLE L (@OfNat.ofNat.{0} Real (nat_lit 0) (@Zero.toOfNat0.{0} Real Real.instZero)) → @LE.le.{0} Real Real.instLE (ec47247_3900_1_434 P) (@OfNat.ofNat.{0} Real (nat_lit 0) (@Zero.toOfNat0.{0} Real Real.instZero)) → @LE.le.{0} Real Real.instLE (@OfNat.ofNat.{0} Real (nat_lit 0) (@Zero.toOfNat0.{0} Real Real.instZero)) (@HMul.hMul.{0, 0, 0} Real Real Real (@instHMul.{0} Real Real.instMul) L (ec47247_3900_1_434 P))) (And (@LE.le.{0} Real Real.instLE (@OfNat.ofNat.{0} Real (nat_lit 0) (@Zero.toOfNat0.{0} Real Real.instZero)) L → @LE.le.{0} Real Real.instLE L (@OfNat.ofNat.{0} Real (nat_lit 0) (@Zero.toOfNat0.{0} Real Real.instZero)) → @Eq.{1} Real (@HMul.hMul.{0, 0, 0} Real Real Real (@instHMul.{0} Real Real.instMul) L (ec47247_3900_1_434 P)) (@OfNat.ofNat.{0} Real (nat_lit 0) (@Zero.toOfNat0.{0} Real Real.instZero))) (And (@LE.le.{0} Real Real.instLE (@OfNat.ofNat.{0} Real (nat_lit 0) (@Zero.toOfNat0.{0} Real Real.instZero)) (ec47247_3900_1_434 P) → @LE.le.{0} Real Real.instLE (ec47247_3900_1_434 P) (@OfNat.ofNat.{0} Real (nat_lit 0) (@Zero.toOfNat0.{0} Real Real.instZero)) → @Eq.{1} Real (@HMul.hMul.{0, 0, 0} Real Real Real (@instHMul.{0} Real Real.instMul) L (ec47247_3900_1_434 P)) (@OfNat.ofNat.{0} Real (nat_lit 0) (@Zero.toOfNat0.{0} Real Real.instZero))) (And (@LT.lt.{0} Real Real.instLT (@OfNat.ofNat.{0} Real (nat_lit 0) (@Zero.toOfNat0.{0} Real Real.instZero)) (@HMul.hMul.{0, 0, 0} Real Real Real (@instHMul.{0} Real Real.instMul) L (ec47247_3900_1_434 P)) → @Eq.{1} Real (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.false (@HMul.hMul.{0, 0, 0} Real Real Real (@instHMul.{0} Real Real.instMul) L (ec47247_3900_1_434 P))) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.add (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.false L) (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.false (ec47247_3900_1_434 P)))) (@LT.lt.{0} Real Real.instLT (@HMul.hMul.{0, 0, 0} Real Real Real (@instHMul.{0} Real Real.instMul) L (ec47247_3900_1_434 P)) (@OfNat.ofNat.{0} Real (nat_lit 0) (@Zero.toOfNat0.{0} Real Real.instZero)) → @Eq.{1} Real (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.false (@HMul.hMul.{0, 0, 0} Real Real Real (@instHMul.{0} Real Real.instMul) L (ec47247_3900_1_434 P))) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.add (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.false L) (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.false (ec47247_3900_1_434 P)))))))))))))) :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (L : Real) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Rules.mul_rules Bool.false L (ec47247_3900_1_434 P)

omit hL in
@[reducible] noncomputable def ec47247_3900_1_455 :
    Nat :=
  ec47247_3900_1_443 (nat_lit 1)

omit hL in
@[reducible] noncomputable def ec47247_3900_1_457 :
    Nat :=
  ec47247_3900_1_445 (nat_lit 1)

omit hL in
@[reducible] noncomputable def ec47247_3900_1_464 :
    Nat :=
  Nat.mul (nat_lit 69) ec47247_3900_1_455

omit hL in
@[reducible] noncomputable def ec47247_3900_1_465 :
    Nat :=
  ec47247_3900_1_443 ec47247_3900_1_22

omit hL in
@[reducible] noncomputable def ec47247_3900_1_466 :
    Nat :=
  ec47247_3900_1_445 ec47247_3900_1_22

omit hL in
@[reducible] noncomputable def ec47247_3900_1_468 :
    Nat :=
  Nat.add (nat_lit 0) ec47247_3900_1_457

omit hL in
theorem ec47247_3900_1_472 :
    @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 850232) ec47247_3900_1_109 ec47247_3900_1_398 ec47247_3900_1_109 ec47247_3900_1_398 :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.full (nat_lit 850232) ec47247_3900_1_109 ec47247_3900_1_398

omit hL in
theorem ec47247_3900_1_473 :
    ∀ (d : Nat) (x : Real) (t : OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 850232) d), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 850232) ec47247_3900_1_109 ec47247_3900_1_398 (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 850232) d) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 850232) d x t) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 850232) ec47247_3900_1_109 ec47247_3900_1_398) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg x) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.neg ec47247_3900_1_109 d) :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.atomM (nat_lit 850232) ec47247_3900_1_109 ec47247_3900_1_398

omit hL in
theorem ec47247_3900_1_475 :
    ∀ (d : Nat) (x : Real) (t : OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 850232) d), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 850232) ec47247_3900_1_109 ec47247_3900_1_398 (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 850232) d) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 850232) d x t) → @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 850232) ec47247_3900_1_109 ec47247_3900_1_398 d t :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.tail (nat_lit 850232) ec47247_3900_1_109 ec47247_3900_1_398

omit hL in
theorem ec47247_3900_1_476 :
    ∀ (d : Nat) (x : Real) (t : OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 850232) d), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 850232) ec47247_3900_1_109 ec47247_3900_1_398 (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 850232) d) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 850232) d x t) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 850232) ec47247_3900_1_109 ec47247_3900_1_398) x (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.pos ec47247_3900_1_109 d) :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.atomP (nat_lit 850232) ec47247_3900_1_109 ec47247_3900_1_398

omit hL in
theorem ec47247_3900_1_478 :
    ∀ (x : Real) (k n : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word ec47247_3900_1_474 x k → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word ec47247_3900_1_474 (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale n x) (Nat.mul n k) :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.scaleP ec47247_3900_1_474

omit hL in
theorem ec47247_3900_1_483 :
    ∀ (k : Nat) (s : Bool) (n : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass ec47247_3900_1_474 k s → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass ec47247_3900_1_474 (Nat.mul (Nat.succ n) k) s :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.mul ec47247_3900_1_474

omit hL in
@[reducible] noncomputable def ec47247_3900_1_484 :
    Nat :=
  ec47247_3900_1_445 ec47247_3900_1_53

omit hL in
@[reducible] noncomputable def ec47247_3900_1_486 :
    Nat :=
  ec47247_3900_1_443 ec47247_3900_1_53

omit hL in
theorem ec47247_3900_1_488 :
    ∀ (x : Real) (k n : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word ec47247_3900_1_474 (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg x) k → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word ec47247_3900_1_474 (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale n x)) (Nat.mul n k) :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.scaleM ec47247_3900_1_474

omit hL in
@[reducible] noncomputable def ec47247_3900_1_491 :
    Nat :=
  Nat.mul (Nat.succ (nat_lit 96806)) ec47247_3900_1_468

omit hL in
@[reducible] noncomputable def ec47247_3900_1_492 :
    Nat → Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.neg ec47247_3900_1_479

omit hL in
@[reducible] noncomputable def ec47247_3900_1_497 :
    Nat :=
  ec47247_3900_1_492 (nat_lit 1)

omit hL in
@[reducible] noncomputable def ec47247_3900_1_498 :
    Nat :=
  ec47247_3900_1_445 ec47247_3900_1_104

omit hL in
@[reducible] noncomputable def ec47247_3900_1_499 :
    Nat :=
  Nat.add (nat_lit 0) ec47247_3900_1_484

omit hL in
theorem ec47247_3900_1_500 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (d : Nat) (x : Real) (t : OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 16124) d), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 16124) ec47247_3900_1_106 (ec47247_3900_1_438 P) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 16124) d) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 16124) d x t) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 16124) ec47247_3900_1_106 (ec47247_3900_1_438 P)) x (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.pos ec47247_3900_1_106 d) :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) ↦ ec47247_3900_1_182 (ec47247_3900_1_438 P)

omit hL in
theorem ec47247_3900_1_501 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 16124) ec47247_3900_1_106 (ec47247_3900_1_438 P) ec47247_3900_1_106 (ec47247_3900_1_438 P) :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) ↦ ec47247_3900_1_151 (ec47247_3900_1_438 P)

omit hL in
theorem ec47247_3900_1_502 :
    ∀ (d : Nat) (x : Real) (t : OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 680) d), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 680) ec47247_3900_1_66 ec47247_3900_1_453 (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 680) d) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 680) d x t) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 680) ec47247_3900_1_66 ec47247_3900_1_453) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg x) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.neg ec47247_3900_1_66 d) :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.atomM (nat_lit 680) ec47247_3900_1_66 ec47247_3900_1_453

omit hL in
theorem ec47247_3900_1_503 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (d : Nat) (x : Real) (t : OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 16124) d), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 16124) ec47247_3900_1_106 (ec47247_3900_1_438 P) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 16124) d) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 16124) d x t) → @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 16124) ec47247_3900_1_106 (ec47247_3900_1_438 P) d t :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) ↦ ec47247_3900_1_163 (ec47247_3900_1_438 P)

omit hL in
theorem ec47247_3900_1_509 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (d : Nat) (x : Real) (t : OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 16124) d), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 16124) ec47247_3900_1_106 (ec47247_3900_1_438 P) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 16124) d) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 16124) d x t) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 16124) ec47247_3900_1_106 (ec47247_3900_1_438 P)) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg x) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.neg ec47247_3900_1_106 d) :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) ↦ ec47247_3900_1_176 (ec47247_3900_1_438 P)

omit hL in
theorem ec47247_3900_1_510 :
    @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 680) ec47247_3900_1_66 ec47247_3900_1_453 ec47247_3900_1_66 ec47247_3900_1_453 :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.full (nat_lit 680) ec47247_3900_1_66 ec47247_3900_1_453

omit hL in
theorem ec47247_3900_1_512 :
    ∀ (d : Nat) (x : Real) (t : OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 680) d), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 680) ec47247_3900_1_66 ec47247_3900_1_453 (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 680) d) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 680) d x t) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 680) ec47247_3900_1_66 ec47247_3900_1_453) x (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.pos ec47247_3900_1_66 d) :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.atomP (nat_lit 680) ec47247_3900_1_66 ec47247_3900_1_453

omit hL in
@[reducible] noncomputable def ec47247_3900_1_514 :
    Nat :=
  ec47247_3900_1_492 ec47247_3900_1_31

omit hL in
@[reducible] noncomputable def ec47247_3900_1_515 :
    Nat :=
  ec47247_3900_1_443 ec47247_3900_1_177

omit hL in
theorem ec47247_3900_1_519 :
    ∀ (x : Real) (k n : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word ec47247_3900_1_506 x k → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word ec47247_3900_1_506 (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale n x) (Nat.mul n k) :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.scaleP ec47247_3900_1_506

omit hL in
@[reducible] noncomputable def ec47247_3900_1_522 :
    Nat :=
  Nat.mul (nat_lit 18446744073709551616) ec47247_3900_1_497

omit hL in
theorem ec47247_3900_1_523 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (x : Real) (k n : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec47247_3900_1_504 P) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg x) k → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec47247_3900_1_504 P) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale n x)) (Nat.mul n k) :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.scaleM (ec47247_3900_1_504 P)

omit hL in
@[reducible] noncomputable def ec47247_3900_1_524 :
    Nat :=
  ec47247_3900_1_445 ec47247_3900_1_177

omit hL in
theorem ec47247_3900_1_525 :
    ∀ (x : Real) (k n : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word ec47247_3900_1_506 (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg x) k → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word ec47247_3900_1_506 (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale n x)) (Nat.mul n k) :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.scaleM ec47247_3900_1_506

omit hL in
theorem ec47247_3900_1_526 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (x : Real) (k n : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec47247_3900_1_504 P) x k → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec47247_3900_1_504 P) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale n x) (Nat.mul n k) :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.scaleP (ec47247_3900_1_504 P)

omit hL in
@[reducible] noncomputable def ec47247_3900_1_527 :
    Nat :=
  ec47247_3900_1_35 ec47247_3900_1_499

omit hL in
@[reducible] noncomputable def ec47247_3900_1_531 :
    Nat :=
  ec47247_3900_1_443 ec47247_3900_1_195

omit hL in
@[reducible] noncomputable def ec47247_3900_1_532 :
    Nat :=
  ec47247_3900_1_445 ec47247_3900_1_195

omit hL in
@[reducible] noncomputable def ec47247_3900_1_535 :
    Nat :=
  ec47247_3900_1_492 ec47247_3900_1_70

omit hL in
theorem ec47247_3900_1_540 :
    ∀ (d : Nat) (x : Real) (t : OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 4000004) d), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 4000004) ec47247_3900_1_71 ec47247_3900_1_482 (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 4000004) d) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 4000004) d x t) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 4000004) ec47247_3900_1_71 ec47247_3900_1_482) x (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.pos ec47247_3900_1_71 d) :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.atomP (nat_lit 4000004) ec47247_3900_1_71 ec47247_3900_1_482

omit hL in
theorem ec47247_3900_1_541 :
    ∀ (d : Nat) (x : Real) (t : OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 4000004) d), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 4000004) ec47247_3900_1_71 ec47247_3900_1_482 (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 4000004) d) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 4000004) d x t) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 4000004) ec47247_3900_1_71 ec47247_3900_1_482) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg x) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.neg ec47247_3900_1_71 d) :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.atomM (nat_lit 4000004) ec47247_3900_1_71 ec47247_3900_1_482

omit hL in
theorem ec47247_3900_1_542 :
    @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 4000004) ec47247_3900_1_71 ec47247_3900_1_482 ec47247_3900_1_71 ec47247_3900_1_482 :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.full (nat_lit 4000004) ec47247_3900_1_71 ec47247_3900_1_482

omit hL in
@[reducible] noncomputable def ec47247_3900_1_543 :
    Nat :=
  ec47247_3900_1_492 ec47247_3900_1_97

omit hL in
@[reducible] noncomputable def ec47247_3900_1_545 :
    Nat :=
  ec47247_3900_1_443 ec47247_3900_1_267

omit hL in
@[reducible] noncomputable def ec47247_3900_1_546 :
    Nat :=
  Nat.mul (nat_lit 100) ec47247_3900_1_535

omit hL in
@[reducible] noncomputable def ec47247_3900_1_548 :
    Nat :=
  Nat.mul (nat_lit 100) ec47247_3900_1_532

omit hL in
@[reducible] noncomputable def ec47247_3900_1_549 :
    Nat :=
  Nat.mul (nat_lit 1) ec47247_3900_1_532

omit hL in
@[reducible] noncomputable def ec47247_3900_1_550 :
    Nat :=
  ec47247_3900_1_445 ec47247_3900_1_267

omit hL in
@[reducible] noncomputable def ec47247_3900_1_551 :
    Nat :=
  Nat.add ec47247_3900_1_435 ec47247_3900_1_251

omit hL in
@[reducible] noncomputable def ec47247_3900_1_552 :
    Nat :=
  Nat.mul (nat_lit 594) ec47247_3900_1_531

omit hL in
@[reducible] noncomputable def ec47247_3900_1_553 :
    Nat :=
  Nat.add ec47247_3900_1_411 ec47247_3900_1_287

omit hL in
@[reducible] noncomputable def ec47247_3900_1_557 :
    Nat :=
  ec47247_3900_1_445 ec47247_3900_1_277

omit hL in
@[reducible] noncomputable def ec47247_3900_1_558 :
    Nat :=
  ec47247_3900_1_492 ec47247_3900_1_153

omit hL in
@[reducible] noncomputable def ec47247_3900_1_562 :
    Nat :=
  ec47247_3900_1_443 ec47247_3900_1_277

omit hL in
@[reducible] noncomputable def ec47247_3900_1_563 :
    Nat :=
  Nat.mul (Nat.succ (nat_lit 639999)) ec47247_3900_1_551

omit hL in
@[reducible] noncomputable def ec47247_3900_1_565 :
    Nat :=
  ec47247_3900_1_443 ec47247_3900_1_296

omit hL in
theorem ec47247_3900_1_568 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 36) ec47247_3900_1_51 (ec47247_3900_1_528 P) ec47247_3900_1_51 (ec47247_3900_1_528 P) :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.full (nat_lit 36) ec47247_3900_1_51 (ec47247_3900_1_528 P)

omit hL in
@[reducible] noncomputable def ec47247_3900_1_569 :
    Nat :=
  ec47247_3900_1_492 ec47247_3900_1_220

omit hL in
theorem ec47247_3900_1_571 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (d : Nat) (x : Real) (t : OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 36) d), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 36) ec47247_3900_1_51 (ec47247_3900_1_528 P) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 36) d) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 36) d x t) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 36) ec47247_3900_1_51 (ec47247_3900_1_528 P)) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg x) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.neg ec47247_3900_1_51 d) :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.atomM (nat_lit 36) ec47247_3900_1_51 (ec47247_3900_1_528 P)

omit hL in
@[reducible] noncomputable def ec47247_3900_1_575 :
    Nat :=
  ec47247_3900_1_445 ec47247_3900_1_296

omit hL in
theorem ec47247_3900_1_576 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (d : Nat) (x : Real) (t : OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 36) d), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 36) ec47247_3900_1_51 (ec47247_3900_1_528 P) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 36) d) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 36) d x t) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 36) ec47247_3900_1_51 (ec47247_3900_1_528 P)) x (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.pos ec47247_3900_1_51 d) :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.atomP (nat_lit 36) ec47247_3900_1_51 (ec47247_3900_1_528 P)

omit hL in
@[reducible] noncomputable def ec47247_3900_1_579 :
    Nat :=
  ec47247_3900_1_445 ec47247_3900_1_307

omit hL in
theorem ec47247_3900_1_580 :
    ∀ (d : Nat) (x : Real) (t : OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 55670000) d), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 55670000) ec47247_3900_1_171 ec47247_3900_1_505 (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 55670000) d) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 55670000) d x t) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 55670000) ec47247_3900_1_171 ec47247_3900_1_505) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg x) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.neg ec47247_3900_1_171 d) :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.atomM (nat_lit 55670000) ec47247_3900_1_171 ec47247_3900_1_505

omit hL in
@[reducible] noncomputable def ec47247_3900_1_581 :
    Nat :=
  ec47247_3900_1_443 ec47247_3900_1_307

omit hL in
theorem ec47247_3900_1_582 :
    ∀ (d : Nat) (x : Real) (t : OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 55670000) d), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 55670000) ec47247_3900_1_171 ec47247_3900_1_505 (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 55670000) d) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 55670000) d x t) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 55670000) ec47247_3900_1_171 ec47247_3900_1_505) x (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.pos ec47247_3900_1_171 d) :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.atomP (nat_lit 55670000) ec47247_3900_1_171 ec47247_3900_1_505

omit hL in
theorem ec47247_3900_1_583 :
    ∀ (d : Nat) (x : Real) (t : OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 55670000) d), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 55670000) ec47247_3900_1_171 ec47247_3900_1_505 (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 55670000) d) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 55670000) d x t) → @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 55670000) ec47247_3900_1_171 ec47247_3900_1_505 d t :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.tail (nat_lit 55670000) ec47247_3900_1_171 ec47247_3900_1_505

omit hL in
theorem ec47247_3900_1_585 :
    @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 55670000) ec47247_3900_1_171 ec47247_3900_1_505 ec47247_3900_1_171 ec47247_3900_1_505 :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.full (nat_lit 55670000) ec47247_3900_1_171 ec47247_3900_1_505

omit hL in
@[reducible] noncomputable def ec47247_3900_1_586 :
    Nat :=
  ec47247_3900_1_492 ec47247_3900_1_247

omit hL in
theorem ec47247_3900_1_589 :
    ∀ (x y : Real) (k l : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word ec47247_3900_1_578 (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg x) k → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word ec47247_3900_1_578 y l → @LT.lt.{0} Real Real.instLT x y → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass ec47247_3900_1_578 (Nat.add k l) Bool.true :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.ofLT ec47247_3900_1_578

omit hL in
theorem ec47247_3900_1_590 :
    ∀ (k : Nat) (s : Bool) (n : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass ec47247_3900_1_578 k s → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass ec47247_3900_1_578 (Nat.mul (Nat.succ n) k) s :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.mul ec47247_3900_1_578

omit hL in
theorem ec47247_3900_1_592 :
    ∀ (x : Real) (k n : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word ec47247_3900_1_578 x k → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word ec47247_3900_1_578 (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale n x) (Nat.mul n k) :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.scaleP ec47247_3900_1_578

omit hL in
theorem ec47247_3900_1_595 :
    ∀ (x : Real) (k n : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word ec47247_3900_1_578 (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg x) k → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word ec47247_3900_1_578 (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale n x)) (Nat.mul n k) :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.scaleM ec47247_3900_1_578

omit hL in
theorem ec47247_3900_1_599 :
    ∀ (k l : Nat) (s t : Bool), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass ec47247_3900_1_578 k s → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass ec47247_3900_1_578 l t → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass ec47247_3900_1_578 (Nat.add k l) (Bool.or s t) :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.sum ec47247_3900_1_578

omit hL in
@[reducible] noncomputable def ec47247_3900_1_600 :
    Nat :=
  Nat.add ec47247_3900_1_371 ec47247_3900_1_379

omit hL in
theorem ec47247_3900_1_602 :
    ∀ (d : Nat) (x : Real) (t : OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 503944) d), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 503944) ec47247_3900_1_117 ec47247_3900_1_537 (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 503944) d) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 503944) d x t) → @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 503944) ec47247_3900_1_117 ec47247_3900_1_537 d t :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.tail (nat_lit 503944) ec47247_3900_1_117 ec47247_3900_1_537

omit hL in
@[reducible] noncomputable def ec47247_3900_1_603 :
    Nat :=
  ec47247_3900_1_445 ec47247_3900_1_331

omit hL in
theorem ec47247_3900_1_604 :
    ∀ (d : Nat) (x : Real) (t : OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 1076) d), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 1076) ec47247_3900_1_120 ec47247_3900_1_538 (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 1076) d) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 1076) d x t) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 1076) ec47247_3900_1_120 ec47247_3900_1_538) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg x) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.neg ec47247_3900_1_120 d) :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.atomM (nat_lit 1076) ec47247_3900_1_120 ec47247_3900_1_538

omit hL in
theorem ec47247_3900_1_607 :
    ∀ (d : Nat) (x : Real) (t : OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 503944) d), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 503944) ec47247_3900_1_117 ec47247_3900_1_537 (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 503944) d) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 503944) d x t) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 503944) ec47247_3900_1_117 ec47247_3900_1_537) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg x) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.neg ec47247_3900_1_117 d) :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.atomM (nat_lit 503944) ec47247_3900_1_117 ec47247_3900_1_537

omit hL in
theorem ec47247_3900_1_608 :
    @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 503944) ec47247_3900_1_117 ec47247_3900_1_537 ec47247_3900_1_117 ec47247_3900_1_537 :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.full (nat_lit 503944) ec47247_3900_1_117 ec47247_3900_1_537

omit hL in
theorem ec47247_3900_1_609 :
    @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 1076) ec47247_3900_1_120 ec47247_3900_1_538 ec47247_3900_1_120 ec47247_3900_1_538 :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.full (nat_lit 1076) ec47247_3900_1_120 ec47247_3900_1_538

omit hL in
@[reducible] noncomputable def ec47247_3900_1_611 :
    Nat :=
  ec47247_3900_1_492 ec47247_3900_1_283

omit hL in
@[reducible] noncomputable def ec47247_3900_1_613 :
    Nat :=
  ec47247_3900_1_443 ec47247_3900_1_331

omit hL in
@[reducible] noncomputable def ec47247_3900_1_614 :
    Nat :=
  Nat.add ec47247_3900_1_321 ec47247_3900_1_451

omit hL in
theorem ec47247_3900_1_615 :
    ∀ (d : Nat) (x : Real) (t : OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 1076) d), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 1076) ec47247_3900_1_120 ec47247_3900_1_538 (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 1076) d) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 1076) d x t) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 1076) ec47247_3900_1_120 ec47247_3900_1_538) x (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.pos ec47247_3900_1_120 d) :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.atomP (nat_lit 1076) ec47247_3900_1_120 ec47247_3900_1_538

omit hL in
theorem ec47247_3900_1_616 :
    ∀ (d : Nat) (x : Real) (t : OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 503944) d), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 503944) ec47247_3900_1_117 ec47247_3900_1_537 (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 503944) d) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 503944) d x t) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 503944) ec47247_3900_1_117 ec47247_3900_1_537) x (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.pos ec47247_3900_1_117 d) :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.atomP (nat_lit 503944) ec47247_3900_1_117 ec47247_3900_1_537

omit hL in
theorem ec47247_3900_1_617 :
    ∀ (d : Nat) (x : Real) (t : OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 1076) d), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 1076) ec47247_3900_1_120 ec47247_3900_1_538 (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 1076) d) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 1076) d x t) → @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 1076) ec47247_3900_1_120 ec47247_3900_1_538 d t :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.tail (nat_lit 1076) ec47247_3900_1_120 ec47247_3900_1_538

omit hL in
theorem ec47247_3900_1_618 :
    ∀ (x : Real) (k n : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word ec47247_3900_1_605 (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg x) k → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word ec47247_3900_1_605 (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale n x)) (Nat.mul n k) :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.scaleM ec47247_3900_1_605

omit hL in
theorem ec47247_3900_1_619 :
    ∀ (k : Nat) (s : Bool) (n : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass ec47247_3900_1_601 k s → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass ec47247_3900_1_601 (Nat.mul (Nat.succ n) k) s :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.mul ec47247_3900_1_601

omit hL in
theorem ec47247_3900_1_620 :
    ∀ (x : Real) (k n : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word ec47247_3900_1_601 (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg x) k → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word ec47247_3900_1_601 (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale n x)) (Nat.mul n k) :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.scaleM ec47247_3900_1_601

omit hL in
theorem ec47247_3900_1_621 :
    ∀ (x : Real) (k n : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word ec47247_3900_1_605 x k → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word ec47247_3900_1_605 (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale n x) (Nat.mul n k) :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.scaleP ec47247_3900_1_605

omit hL in
theorem ec47247_3900_1_622 :
    ∀ (x : Real) (k n : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word ec47247_3900_1_601 x k → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word ec47247_3900_1_601 (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale n x) (Nat.mul n k) :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.scaleP ec47247_3900_1_601

omit hL in
@[reducible] noncomputable def ec47247_3900_1_623 :
    Nat :=
  Nat.mul (nat_lit 360) ec47247_3900_1_611

omit hL in
theorem ec47247_3900_1_624 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 4531024) ec47247_3900_1_115 (ec47247_3900_1_555 P) ec47247_3900_1_115 (ec47247_3900_1_555 P) :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.full (nat_lit 4531024) ec47247_3900_1_115 (ec47247_3900_1_555 P)

omit hL in
@[reducible] noncomputable def ec47247_3900_1_625 :
    Nat :=
  ec47247_3900_1_445 ec47247_3900_1_342

omit hL in
@[reducible] noncomputable def ec47247_3900_1_626 :
    Nat :=
  ec47247_3900_1_443 ec47247_3900_1_342

omit hL in
theorem ec47247_3900_1_628 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (d : Nat) (x : Real) (t : OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 4531024) d), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 4531024) ec47247_3900_1_115 (ec47247_3900_1_555 P) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 4531024) d) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 4531024) d x t) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 4531024) ec47247_3900_1_115 (ec47247_3900_1_555 P)) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg x) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.neg ec47247_3900_1_115 d) :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.atomM (nat_lit 4531024) ec47247_3900_1_115 (ec47247_3900_1_555 P)

omit hL in
@[reducible] noncomputable def ec47247_3900_1_630 :
    Nat :=
  ec47247_3900_1_492 ec47247_3900_1_297

omit hL in
theorem ec47247_3900_1_632 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (d : Nat) (x : Real) (t : OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 4531024) d), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 4531024) ec47247_3900_1_115 (ec47247_3900_1_555 P) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 4531024) d) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 4531024) d x t) → @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 4531024) ec47247_3900_1_115 (ec47247_3900_1_555 P) d t :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.tail (nat_lit 4531024) ec47247_3900_1_115 (ec47247_3900_1_555 P)

omit hL in
theorem ec47247_3900_1_633 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (d : Nat) (x : Real) (t : OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 4531024) d), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 4531024) ec47247_3900_1_115 (ec47247_3900_1_555 P) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 4531024) d) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 4531024) d x t) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 4531024) ec47247_3900_1_115 (ec47247_3900_1_555 P)) x (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.pos ec47247_3900_1_115 d) :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.atomP (nat_lit 4531024) ec47247_3900_1_115 (ec47247_3900_1_555 P)

omit hL in
theorem ec47247_3900_1_635 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (x : Real) (k n : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec47247_3900_1_634 P) x k → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec47247_3900_1_634 P) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale n x) (Nat.mul n k) :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.scaleP (ec47247_3900_1_634 P)

omit hL in
theorem ec47247_3900_1_636 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (k : Nat) (s : Bool) (n : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec47247_3900_1_634 P) k s → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec47247_3900_1_634 P) (Nat.mul (Nat.succ n) k) s :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.mul (ec47247_3900_1_634 P)

omit hL in
theorem ec47247_3900_1_637 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (x : Real) (k n : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec47247_3900_1_634 P) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg x) k → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec47247_3900_1_634 P) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale n x)) (Nat.mul n k) :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.scaleM (ec47247_3900_1_634 P)

omit hL in
@[reducible] noncomputable def ec47247_3900_1_640 :
    Nat :=
  ec47247_3900_1_445 ec47247_3900_1_362

omit hL in
@[reducible] noncomputable def ec47247_3900_1_641 :
    Nat :=
  Nat.mul (nat_lit 3) ec47247_3900_1_626

omit hL in
@[reducible] noncomputable def ec47247_3900_1_644 :
    Nat :=
  ec47247_3900_1_492 ec47247_3900_1_303

omit hL in
@[reducible] noncomputable def ec47247_3900_1_645 :
    Nat :=
  ec47247_3900_1_443 ec47247_3900_1_362

omit hL in
@[reducible] noncomputable def ec47247_3900_1_646 :
    Nat :=
  Nat.mul (nat_lit 6) ec47247_3900_1_626

omit hL in
theorem ec47247_3900_1_649 :
    ∀ (d : Nat) (x : Real) (t : OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 16124) d), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 16124) ec47247_3900_1_106 ec47247_3900_1_577 (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 16124) d) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 16124) d x t) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 16124) ec47247_3900_1_106 ec47247_3900_1_577) x (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.pos ec47247_3900_1_106 d) :=
  ec47247_3900_1_182 ec47247_3900_1_577

omit hL in
theorem ec47247_3900_1_651 :
    ∀ (d : Nat) (x : Real) (t : OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 16124) d), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 16124) ec47247_3900_1_106 ec47247_3900_1_577 (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 16124) d) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 16124) d x t) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 16124) ec47247_3900_1_106 ec47247_3900_1_577) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg x) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.neg ec47247_3900_1_106 d) :=
  ec47247_3900_1_176 ec47247_3900_1_577

omit hL in
theorem ec47247_3900_1_652 :
    ∀ (d : Nat) (x : Real) (t : OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 16124) d), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 16124) ec47247_3900_1_106 ec47247_3900_1_577 (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 16124) d) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 16124) d x t) → @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 16124) ec47247_3900_1_106 ec47247_3900_1_577 d t :=
  ec47247_3900_1_163 ec47247_3900_1_577

omit hL in
@[reducible] noncomputable def ec47247_3900_1_653 :
    Nat :=
  ec47247_3900_1_443 ec47247_3900_1_374

omit hL in
@[reducible] noncomputable def ec47247_3900_1_654 :
    Nat :=
  ec47247_3900_1_492 ec47247_3900_1_327

omit hL in
@[reducible] noncomputable def ec47247_3900_1_656 :
    Nat :=
  ec47247_3900_1_445 ec47247_3900_1_374

omit hL in
theorem ec47247_3900_1_658 :
    @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 16124) ec47247_3900_1_106 ec47247_3900_1_577 ec47247_3900_1_106 ec47247_3900_1_577 :=
  ec47247_3900_1_151 ec47247_3900_1_577

omit hL in
theorem ec47247_3900_1_659 :
    ∀ (x : Real) (k n : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word ec47247_3900_1_647 (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg x) k → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word ec47247_3900_1_647 (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale n x)) (Nat.mul n k) :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.scaleM ec47247_3900_1_647

omit hL in
theorem ec47247_3900_1_660 :
    ∀ (x : Real) (k n : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word ec47247_3900_1_647 x k → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word ec47247_3900_1_647 (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale n x) (Nat.mul n k) :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.scaleP ec47247_3900_1_647

omit hL in
@[reducible] noncomputable def ec47247_3900_1_663 :
    Nat :=
  ec47247_3900_1_492 ec47247_3900_1_350

omit hL in
@[reducible] noncomputable def ec47247_3900_1_664 :
    Nat :=
  ec47247_3900_1_443 ec47247_3900_1_391

omit hL in
@[reducible] noncomputable def ec47247_3900_1_665 :
    Nat :=
  ec47247_3900_1_445 ec47247_3900_1_391

omit hL in
theorem ec47247_3900_1_666 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (d : Nat) (x : Real) (t : OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 16124) d), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 16124) ec47247_3900_1_106 (ec47247_3900_1_612 P) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 16124) d) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 16124) d x t) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 16124) ec47247_3900_1_106 (ec47247_3900_1_612 P)) x (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.pos ec47247_3900_1_106 d) :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) ↦ ec47247_3900_1_182 (ec47247_3900_1_612 P)

omit hL in
theorem ec47247_3900_1_667 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (d : Nat) (x : Real) (t : OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 16124) d), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 16124) ec47247_3900_1_106 (ec47247_3900_1_612 P) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 16124) d) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 16124) d x t) → @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 16124) ec47247_3900_1_106 (ec47247_3900_1_612 P) d t :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) ↦ ec47247_3900_1_163 (ec47247_3900_1_612 P)

omit hL in
theorem ec47247_3900_1_668 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 16124) ec47247_3900_1_106 (ec47247_3900_1_612 P) ec47247_3900_1_106 (ec47247_3900_1_612 P) :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) ↦ ec47247_3900_1_151 (ec47247_3900_1_612 P)

omit hL in
theorem ec47247_3900_1_669 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (d : Nat) (x : Real) (t : OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 16124) d), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 16124) ec47247_3900_1_106 (ec47247_3900_1_612 P) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 16124) d) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 16124) d x t) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 16124) ec47247_3900_1_106 (ec47247_3900_1_612 P)) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg x) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.neg ec47247_3900_1_106 d) :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) ↦ ec47247_3900_1_176 (ec47247_3900_1_612 P)

omit hL in
theorem ec47247_3900_1_671 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters), @LT.lt.{0} Real Real.instLT OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.zero (OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters.H P) :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.chainSW OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.zero (ec47247_3900_1_384 P) (OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters.H P) (ec47247_3900_1_392 P) (ec47247_3900_1_38 P)

omit hL in
@[reducible] noncomputable def ec47247_3900_1_674 :
    Nat :=
  ec47247_3900_1_443 ec47247_3900_1_404

omit hL in
theorem ec47247_3900_1_675 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (x : Real) (k n : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec47247_3900_1_670 P) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg x) k → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec47247_3900_1_670 P) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale n x)) (Nat.mul n k) :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.scaleM (ec47247_3900_1_670 P)

omit hL in
@[reducible] noncomputable def ec47247_3900_1_676 :
    Nat :=
  ec47247_3900_1_492 ec47247_3900_1_358

omit hL in
@[reducible] noncomputable def ec47247_3900_1_677 :
    Nat :=
  ec47247_3900_1_445 ec47247_3900_1_404

omit hL in
theorem ec47247_3900_1_678 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (x : Real) (k n : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec47247_3900_1_670 P) x k → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec47247_3900_1_670 P) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale n x) (Nat.mul n k) :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.scaleP (ec47247_3900_1_670 P)

omit hL in
@[reducible] noncomputable def ec47247_3900_1_682 :
    Nat :=
  ec47247_3900_1_492 ec47247_3900_1_369

omit hL in
@[reducible] noncomputable def ec47247_3900_1_683 :
    Nat :=
  ec47247_3900_1_445 ec47247_3900_1_418

omit hL in
@[reducible] noncomputable def ec47247_3900_1_684 :
    Nat :=
  ec47247_3900_1_443 ec47247_3900_1_418

omit hL in
@[reducible] noncomputable def ec47247_3900_1_686 :
    Nat :=
  Nat.mul (nat_lit 65536) ec47247_3900_1_676

omit hL in
@[reducible] noncomputable def ec47247_3900_1_691 :
    Nat :=
  Nat.mul (nat_lit 6) ec47247_3900_1_684

omit hL in
@[reducible] noncomputable def ec47247_3900_1_694 :
    Nat :=
  Nat.mul (nat_lit 256) ec47247_3900_1_683

omit hL in
@[reducible] noncomputable def ec47247_3900_1_695 :
    Nat :=
  Nat.mul (nat_lit 300) ec47247_3900_1_682

omit hL in
@[reducible] noncomputable def ec47247_3900_1_697 :
    Nat :=
  ec47247_3900_1_492 ec47247_3900_1_387

omit hL in
theorem ec47247_3900_1_704 :
    ∀ (n : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word ec47247_3900_1_578 (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg ec47247_3900_1_83) ec47247_3900_1_223 → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word ec47247_3900_1_578 (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale n ec47247_3900_1_83)) (Nat.mul n ec47247_3900_1_223) :=
  ec47247_3900_1_595 ec47247_3900_1_83 ec47247_3900_1_223

omit hL in
@[reducible] noncomputable def ec47247_3900_1_707 :
    Nat :=
  ec47247_3900_1_492 ec47247_3900_1_403

omit hL in
@[reducible] noncomputable def ec47247_3900_1_710 :
    Nat :=
  ec47247_3900_1_492 ec47247_3900_1_423

omit hL in
@[reducible] noncomputable def ec47247_3900_1_720 :
    Nat :=
  ec47247_3900_1_492 ec47247_3900_1_440

omit hL in
@[reducible] noncomputable def ec47247_3900_1_726 :
    Nat :=
  ec47247_3900_1_492 ec47247_3900_1_459

omit hL in
@[reducible] noncomputable def ec47247_3900_1_732 :
    Nat :=
  ec47247_3900_1_492 ec47247_3900_1_469

omit hL in
@[reducible] noncomputable def ec47247_3900_1_739 :
    Nat :=
  Nat.add ec47247_3900_1_433 ec47247_3900_1_563

omit hL in
@[reducible] noncomputable def ec47247_3900_1_743 :
    Nat :=
  Nat.add ec47247_3900_1_464 ec47247_3900_1_548

omit hL in
theorem ec47247_3900_1_746 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters), @Eq.{1} Real (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.Scale.coeff (@HAdd.hAdd.{0, 0, 0} Nat Nat Nat (@instHAdd.{0} Nat instAddNat) (nat_lit 0) (@OfNat.ofNat.{0} Nat (nat_lit 1) (instOfNatNat (nat_lit 1)))) (ec47247_3900_1_400 P)) (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.sgn Bool.true (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.Scale.coeff (nat_lit 300) (OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters.X P))) :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Rules.Scale.linear (ec47247_3900_1_400 P) (OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters.X P) Bool.true (nat_lit 300) (nat_lit 0) (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.Scale.left ec47247_3900_1_338 (OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters.X P) Bool.true (nat_lit 300) (nat_lit 1) (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.Scale.negate ec47247_3900_1_311 Bool.false (nat_lit 300) (nat_lit 1) (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.Scale.nat (nat_lit 300))))

omit hL in
@[reducible] noncomputable def ec47247_3900_1_750 :
    Nat :=
  Nat.mul (Nat.succ (nat_lit 1402)) ec47247_3900_1_743

omit hL in
theorem ec47247_3900_1_754 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (d : Nat) (x : Real) (t : OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 10725960) d), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 10725960) ec47247_3900_1_165 (ec47247_3900_1_735 P) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 10725960) d) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 10725960) d x t) → @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 10725960) ec47247_3900_1_165 (ec47247_3900_1_735 P) d t :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.tail (nat_lit 10725960) ec47247_3900_1_165 (ec47247_3900_1_735 P)

omit hL in
theorem ec47247_3900_1_755 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 10725960) ec47247_3900_1_165 (ec47247_3900_1_735 P) ec47247_3900_1_165 (ec47247_3900_1_735 P) :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.full (nat_lit 10725960) ec47247_3900_1_165 (ec47247_3900_1_735 P)

omit hL in
theorem ec47247_3900_1_756 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (d : Nat) (x : Real) (t : OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 10725960) d), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 10725960) ec47247_3900_1_165 (ec47247_3900_1_735 P) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 10725960) d) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 10725960) d x t) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 10725960) ec47247_3900_1_165 (ec47247_3900_1_735 P)) x (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.pos ec47247_3900_1_165 d) :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.atomP (nat_lit 10725960) ec47247_3900_1_165 (ec47247_3900_1_735 P)

omit hL in
theorem ec47247_3900_1_757 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (d : Nat) (x : Real) (t : OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 10725960) d), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 10725960) ec47247_3900_1_165 (ec47247_3900_1_735 P) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 10725960) d) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 10725960) d x t) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 10725960) ec47247_3900_1_165 (ec47247_3900_1_735 P)) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg x) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.neg ec47247_3900_1_165 d) :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.atomM (nat_lit 10725960) ec47247_3900_1_165 (ec47247_3900_1_735 P)

omit hL in
theorem ec47247_3900_1_762 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (x : Real) (k n : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec47247_3900_1_758 P) x k → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec47247_3900_1_758 P) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale n x) (Nat.mul n k) :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.scaleP (ec47247_3900_1_758 P)

omit hL in
theorem ec47247_3900_1_763 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (x y : Real) (k l : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec47247_3900_1_758 P) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg x) k → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec47247_3900_1_758 P) y l → @LT.lt.{0} Real Real.instLT x y → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec47247_3900_1_758 P) (Nat.add k l) Bool.true :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.ofLT (ec47247_3900_1_758 P)

omit hL in
@[reducible] noncomputable def ec47247_3900_1_765 :
    Nat :=
  Nat.add ec47247_3900_1_515 ec47247_3900_1_545

omit hL in
theorem ec47247_3900_1_766 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (k : Nat) (s : Bool) (n : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec47247_3900_1_758 P) k s → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec47247_3900_1_758 P) (Nat.mul (Nat.succ n) k) s :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.mul (ec47247_3900_1_758 P)

omit hL in
theorem ec47247_3900_1_769 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (x : Real) (k n : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec47247_3900_1_758 P) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg x) k → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec47247_3900_1_758 P) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale n x)) (Nat.mul n k) :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.scaleM (ec47247_3900_1_758 P)

omit hL in
theorem ec47247_3900_1_770 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (k l : Nat) (s t : Bool), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec47247_3900_1_758 P) k s → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec47247_3900_1_758 P) l t → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec47247_3900_1_758 P) (Nat.add k l) (Bool.or s t) :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.sum (ec47247_3900_1_758 P)

omit hL in
@[reducible] noncomputable def ec47247_3900_1_780 :
    Nat :=
  Nat.add ec47247_3900_1_550 ec47247_3900_1_557

omit hL in
@[reducible] noncomputable def ec47247_3900_1_788 :
    Nat :=
  Nat.add ec47247_3900_1_543 ec47247_3900_1_586

omit hL in
@[reducible] noncomputable def ec47247_3900_1_789 :
    Nat :=
  Nat.add ec47247_3900_1_486 ec47247_3900_1_656

omit hL in
@[reducible] noncomputable def ec47247_3900_1_793 :
    Nat :=
  Nat.add ec47247_3900_1_562 ec47247_3900_1_565

omit hL in
@[reducible] noncomputable def ec47247_3900_1_795 :
    Nat :=
  Nat.add ec47247_3900_1_531 ec47247_3900_1_625

omit hL in
@[reducible] noncomputable def ec47247_3900_1_797 :
    Nat :=
  ec47247_3900_1_35 ec47247_3900_1_793

omit hL in
@[reducible] noncomputable def ec47247_3900_1_798 :
    Nat :=
  ec47247_3900_1_35 ec47247_3900_1_789

omit hL in
@[reducible] noncomputable def ec47247_3900_1_799 :
    Nat :=
  Nat.add ec47247_3900_1_653 ec47247_3900_1_524

omit hL in
theorem ec47247_3900_1_802 :
    @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 850232) ec47247_3900_1_109 ec47247_3900_1_398 ec47247_3900_1_55 ec47247_3900_1_323 :=
  ec47247_3900_1_475 ec47247_3900_1_55 ec47247_3900_1_40 ec47247_3900_1_323 ec47247_3900_1_472

omit hL in
@[reducible] noncomputable def ec47247_3900_1_803 :
    Nat :=
  Nat.mul (Nat.succ (nat_lit 57599)) ec47247_3900_1_795

omit hL in
@[reducible] noncomputable def ec47247_3900_1_808 :
    Nat :=
  Nat.add ec47247_3900_1_558 ec47247_3900_1_623

omit hL in
@[reducible] noncomputable def ec47247_3900_1_809 :
    Nat :=
  ec47247_3900_1_35 ec47247_3900_1_799

omit hL in
@[reducible] noncomputable def ec47247_3900_1_812 :
    Nat :=
  Nat.add ec47247_3900_1_581 ec47247_3900_1_613

omit hL in
@[reducible] noncomputable def ec47247_3900_1_814 :
    Nat :=
  ec47247_3900_1_1 ec47247_3900_1_808

omit hL in
@[reducible] noncomputable def ec47247_3900_1_822 :
    Nat :=
  Nat.add ec47247_3900_1_645 ec47247_3900_1_579

omit hL in
@[reducible] noncomputable def ec47247_3900_1_826 :
    Nat :=
  Nat.add ec47247_3900_1_641 ec47247_3900_1_603

omit hL in
@[reducible] noncomputable def ec47247_3900_1_827 :
    Nat :=
  ec47247_3900_1_35 ec47247_3900_1_822

omit hL in
theorem ec47247_3900_1_830 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 16124) ec47247_3900_1_106 (ec47247_3900_1_438 P) ec47247_3900_1_60 (ec47247_3900_1_330 P) :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) ↦ ec47247_3900_1_503 P ec47247_3900_1_60 (ec47247_3900_1_96 P) (ec47247_3900_1_330 P) (ec47247_3900_1_501 P)

omit hL in
@[reducible] noncomputable def ec47247_3900_1_833 :
    Nat :=
  Nat.add ec47247_3900_1_552 ec47247_3900_1_694

omit hL in
@[reducible] noncomputable def ec47247_3900_1_835 :
    Nat :=
  ec47247_3900_1_35 ec47247_3900_1_826

omit hL in
theorem ec47247_3900_1_838 :
    @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 680) ec47247_3900_1_66 ec47247_3900_1_453 ec47247_3900_1_30 ec47247_3900_1_224 :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.tail (nat_lit 680) ec47247_3900_1_66 ec47247_3900_1_453 ec47247_3900_1_30 ec47247_3900_1_329 ec47247_3900_1_224 ec47247_3900_1_510

omit hL in
@[reducible] noncomputable def ec47247_3900_1_841 :
    Nat :=
  Nat.mul (Nat.succ (nat_lit 149)) ec47247_3900_1_833

omit hL in
@[reducible] noncomputable def ec47247_3900_1_848 :
    Nat :=
  Nat.add ec47247_3900_1_664 ec47247_3900_1_640

omit hL in
@[reducible] noncomputable def ec47247_3900_1_850 :
    Nat :=
  Nat.add ec47247_3900_1_646 ec47247_3900_1_674

omit hL in
@[reducible] noncomputable def ec47247_3900_1_852 :
    Nat :=
  ec47247_3900_1_35 ec47247_3900_1_848

omit hL in
theorem ec47247_3900_1_865 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters), @LT.lt.{0} Real Real.instLT (@OfNat.ofNat.{0} Real (nat_lit 0) (@Zero.toOfNat0.{0} Real Real.instZero)) (@HMul.hMul.{0, 0, 0} Real Real Real (@instHMul.{0} Real Real.instMul) (ec47247_3900_1_409 P) (OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters.H P)) :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) ↦ (ec47247_3900_1_449 P).1 (ec47247_3900_1_412 P).1 (ec47247_3900_1_671 P)

omit hL in
theorem ec47247_3900_1_867 :
    @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 4000004) ec47247_3900_1_71 ec47247_3900_1_482 ec47247_3900_1_19 ec47247_3900_1_213 :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.tail (nat_lit 4000004) ec47247_3900_1_71 ec47247_3900_1_482 ec47247_3900_1_19 ec47247_3900_1_363 ec47247_3900_1_213 ec47247_3900_1_542

omit hL in
@[reducible] noncomputable def ec47247_3900_1_871 :
    Nat :=
  Nat.add ec47247_3900_1_691 ec47247_3900_1_677

omit hL in
@[reducible] noncomputable def ec47247_3900_1_872 :
    Nat :=
  Nat.add ec47247_3900_1_765 ec47247_3900_1_498

omit hL in
@[reducible] noncomputable def ec47247_3900_1_875 :
    Nat :=
  Nat.add ec47247_3900_1_527 ec47247_3900_1_750

omit hL in
@[reducible] noncomputable def ec47247_3900_1_878 :
    Nat :=
  Nat.add ec47247_3900_1_465 ec47247_3900_1_780

omit hL in
@[reducible] noncomputable def ec47247_3900_1_879 :
    Nat :=
  ec47247_3900_1_35 ec47247_3900_1_872

omit hL in
@[reducible] noncomputable def ec47247_3900_1_881 :
    Nat :=
  ec47247_3900_1_35 ec47247_3900_1_871

omit hL in
@[reducible] noncomputable def ec47247_3900_1_883 :
    Nat :=
  ec47247_3900_1_35 ec47247_3900_1_878

omit hL in
@[reducible] noncomputable def ec47247_3900_1_886 :
    Nat :=
  Nat.add ec47247_3900_1_707 ec47247_3900_1_710

omit hL in
theorem ec47247_3900_1_888 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 36) ec47247_3900_1_51 (ec47247_3900_1_528 P) ec47247_3900_1_7 (ec47247_3900_1_183 P) :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.tail (nat_lit 36) ec47247_3900_1_51 (ec47247_3900_1_528 P) ec47247_3900_1_7 (ec47247_3900_1_407 P) (ec47247_3900_1_183 P) (ec47247_3900_1_568 P)

omit hL in
theorem ec47247_3900_1_891 :
    @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 55670000) ec47247_3900_1_171 ec47247_3900_1_505 ec47247_3900_1_102 ec47247_3900_1_405 :=
  ec47247_3900_1_583 ec47247_3900_1_102 ec47247_3900_1_44 ec47247_3900_1_405 ec47247_3900_1_585

omit hL in
theorem ec47247_3900_1_898 :
    @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 503944) ec47247_3900_1_117 ec47247_3900_1_537 ec47247_3900_1_68 ec47247_3900_1_456 :=
  ec47247_3900_1_602 ec47247_3900_1_68 ec47247_3900_1_40 ec47247_3900_1_456 ec47247_3900_1_608

omit hL in
theorem ec47247_3900_1_899 :
    @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 1076) ec47247_3900_1_120 ec47247_3900_1_538 ec47247_3900_1_61 ec47247_3900_1_461 :=
  ec47247_3900_1_617 ec47247_3900_1_61 ec47247_3900_1_44 ec47247_3900_1_461 ec47247_3900_1_609

omit hL in
theorem ec47247_3900_1_904 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 4531024) ec47247_3900_1_115 (ec47247_3900_1_555 P) ec47247_3900_1_56 (ec47247_3900_1_463 P) :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) ↦ ec47247_3900_1_632 P ec47247_3900_1_56 (ec47247_3900_1_64 P) (ec47247_3900_1_463 P) (ec47247_3900_1_624 P)

omit hL in
@[reducible] noncomputable def ec47247_3900_1_905 :
    Nat :=
  Nat.add ec47247_3900_1_812 ec47247_3900_1_575

omit hL in
@[reducible] noncomputable def ec47247_3900_1_906 :
    Nat :=
  Nat.add ec47247_3900_1_841 ec47247_3900_1_491

omit hL in
theorem ec47247_3900_1_907 :
    @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 850232) ec47247_3900_1_109 ec47247_3900_1_398 ec47247_3900_1_25 ec47247_3900_1_214 :=
  ec47247_3900_1_475 ec47247_3900_1_25 ec47247_3900_1_39 ec47247_3900_1_214 ec47247_3900_1_802

omit hL in
@[reducible] noncomputable def ec47247_3900_1_910 :
    Nat :=
  ec47247_3900_1_35 ec47247_3900_1_905

omit hL in
theorem ec47247_3900_1_915 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters), @Eq.{1} Real (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.false (@HMul.hMul.{0, 0, 0} Real Real Real (@instHMul.{0} Real Real.instMul) (ec47247_3900_1_409 P) (OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters.H P))) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.add (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.false (ec47247_3900_1_409 P)) (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.false (OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters.H P))) :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) ↦ (ec47247_3900_1_449 P).2.2.2.2.2.2.2.2.2.2.1 (ec47247_3900_1_865 P)

omit hL in
theorem ec47247_3900_1_918 :
    @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 16124) ec47247_3900_1_106 ec47247_3900_1_577 ec47247_3900_1_60 ec47247_3900_1_319 :=
  ec47247_3900_1_652 ec47247_3900_1_60 ec47247_3900_1_373 ec47247_3900_1_319 ec47247_3900_1_658

omit hL in
theorem ec47247_3900_1_920 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (L : Real), @LE.le.{0} Real Real.instLE (OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.span P (@OfNat.ofNat.{0} Real (nat_lit 300) (@instOfNatAtLeastTwo.{0} Real (nat_lit 300) Real.instNatCast (@Nat.instAtLeastTwoHAddOfNat (@OfNat.ofNat.{0} Nat (nat_lit 299) (instOfNatNat (nat_lit 299))) (@Nat.instNeZeroSucc (@OfNat.ofNat.{0} Nat (nat_lit 298) (instOfNatNat (nat_lit 298)))))))) L → @LE.le.{0} Real Real.instLE (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.false (ec47247_3900_1_487 P)) (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.false L) :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (L : Real) (hL : @LE.le.{0} Real Real.instLE (OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.span P (@OfNat.ofNat.{0} Real (nat_lit 300) (@instOfNatAtLeastTwo.{0} Real (nat_lit 300) Real.instNatCast (@Nat.instAtLeastTwoHAddOfNat (@OfNat.ofNat.{0} Nat (nat_lit 299) (instOfNatNat (nat_lit 299))) (@Nat.instNeZeroSucc (@OfNat.ofNat.{0} Nat (nat_lit 298) (instOfNatNat (nat_lit 298)))))))) L) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.liftLe Bool.false (ec47247_3900_1_487 P) L hL (ec47247_3900_1_865 P)

omit hL in
theorem ec47247_3900_1_921 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (L : Real), @LE.le.{0} Real Real.instLE (OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.span P (@OfNat.ofNat.{0} Real (nat_lit 300) (@instOfNatAtLeastTwo.{0} Real (nat_lit 300) Real.instNatCast (@Nat.instAtLeastTwoHAddOfNat (@OfNat.ofNat.{0} Nat (nat_lit 299) (instOfNatNat (nat_lit 299))) (@Nat.instNeZeroSucc (@OfNat.ofNat.{0} Nat (nat_lit 298) (instOfNatNat (nat_lit 298)))))))) L → @LT.lt.{0} Real Real.instLT OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.zero L :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (L : Real) (hL : @LE.le.{0} Real Real.instLE (OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.span P (@OfNat.ofNat.{0} Real (nat_lit 300) (@instOfNatAtLeastTwo.{0} Real (nat_lit 300) Real.instNatCast (@Nat.instAtLeastTwoHAddOfNat (@OfNat.ofNat.{0} Nat (nat_lit 299) (instOfNatNat (nat_lit 299))) (@Nat.instNeZeroSucc (@OfNat.ofNat.{0} Nat (nat_lit 298) (instOfNatNat (nat_lit 298)))))))) L) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.chainSW OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.zero (ec47247_3900_1_487 P) L (ec47247_3900_1_865 P) hL

omit hL in
theorem ec47247_3900_1_925 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 16124) ec47247_3900_1_106 (ec47247_3900_1_438 P) ec47247_3900_1_28 ec47247_3900_1_210 :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) ↦ ec47247_3900_1_503 P ec47247_3900_1_28 (ec47247_3900_1_64 P) ec47247_3900_1_210 (ec47247_3900_1_830 P)

omit hL in
theorem ec47247_3900_1_930 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 16124) ec47247_3900_1_106 (ec47247_3900_1_612 P) ec47247_3900_1_60 (ec47247_3900_1_346 P) :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) ↦ ec47247_3900_1_667 P ec47247_3900_1_60 ec47247_3900_1_373 (ec47247_3900_1_346 P) (ec47247_3900_1_668 P)

omit hL in
@[reducible] noncomputable def ec47247_3900_1_940 :
    Nat :=
  Nat.add ec47247_3900_1_850 ec47247_3900_1_665

omit hL in
@[reducible] noncomputable def ec47247_3900_1_944 :
    Nat :=
  ec47247_3900_1_35 ec47247_3900_1_940

omit hL in
@[reducible] noncomputable def ec47247_3900_1_958 :
    Nat :=
  Nat.add ec47247_3900_1_798 ec47247_3900_1_797

omit hL in
@[reducible] noncomputable def ec47247_3900_1_967 :
    Nat :=
  Nat.add ec47247_3900_1_835 ec47247_3900_1_803

omit hL in
theorem ec47247_3900_1_969 :
    @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 55670000) ec47247_3900_1_171 ec47247_3900_1_505 ec47247_3900_1_65 ec47247_3900_1_320 :=
  ec47247_3900_1_583 ec47247_3900_1_65 ec47247_3900_1_39 ec47247_3900_1_320 ec47247_3900_1_891

omit hL in
theorem ec47247_3900_1_980 :
    @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 503944) ec47247_3900_1_117 ec47247_3900_1_537 ec47247_3900_1_13 ec47247_3900_1_217 :=
  ec47247_3900_1_602 ec47247_3900_1_13 ec47247_3900_1_329 ec47247_3900_1_217 ec47247_3900_1_898

omit hL in
theorem ec47247_3900_1_981 :
    @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 1076) ec47247_3900_1_120 ec47247_3900_1_538 ec47247_3900_1_24 ec47247_3900_1_209 :=
  ec47247_3900_1_617 ec47247_3900_1_24 ec47247_3900_1_329 ec47247_3900_1_209 ec47247_3900_1_899

omit hL in
theorem ec47247_3900_1_985 :
    @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 16124) ec47247_3900_1_106 ec47247_3900_1_577 ec47247_3900_1_28 ec47247_3900_1_210 :=
  ec47247_3900_1_652 ec47247_3900_1_28 ec47247_3900_1_45 ec47247_3900_1_210 ec47247_3900_1_918

omit hL in
theorem ec47247_3900_1_987 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 4531024) ec47247_3900_1_115 (ec47247_3900_1_555 P) ec47247_3900_1_36 ec47247_3900_1_204 :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) ↦ ec47247_3900_1_632 P ec47247_3900_1_36 (ec47247_3900_1_333 P) ec47247_3900_1_204 (ec47247_3900_1_904 P)

omit hL in
@[reducible] noncomputable def ec47247_3900_1_989 :
    Nat :=
  Nat.add ec47247_3900_1_881 ec47247_3900_1_827

omit hL in
theorem ec47247_3900_1_993 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 10725960) ec47247_3900_1_165 (ec47247_3900_1_735 P) ec47247_3900_1_100 (ec47247_3900_1_573 P) :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) ↦ ec47247_3900_1_754 P ec47247_3900_1_100 ec47247_3900_1_329 (ec47247_3900_1_573 P) (ec47247_3900_1_755 P)

omit hL in
theorem ec47247_3900_1_995 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 16124) ec47247_3900_1_106 (ec47247_3900_1_612 P) ec47247_3900_1_28 ec47247_3900_1_210 :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) ↦ ec47247_3900_1_667 P ec47247_3900_1_28 (ec47247_3900_1_96 P) ec47247_3900_1_210 (ec47247_3900_1_930 P)

omit hL in
@[reducible] noncomputable def ec47247_3900_1_1000 :
    Nat :=
  Nat.add ec47247_3900_1_809 ec47247_3900_1_910

omit hL in
@[reducible] noncomputable def ec47247_3900_1_1002 :
    Nat :=
  Nat.add ec47247_3900_1_879 ec47247_3900_1_883

omit hL in
@[reducible] noncomputable def ec47247_3900_1_1008 :
    Nat :=
  Nat.add ec47247_3900_1_906 ec47247_3900_1_875

omit hL in
theorem ec47247_3900_1_1010 :
    @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 55670000) ec47247_3900_1_171 ec47247_3900_1_505 ec47247_3900_1_15 ec47247_3900_1_199 :=
  ec47247_3900_1_583 ec47247_3900_1_15 ec47247_3900_1_45 ec47247_3900_1_199 ec47247_3900_1_969

omit hL in
@[reducible] noncomputable def ec47247_3900_1_1016 :
    Nat :=
  Nat.add ec47247_3900_1_852 ec47247_3900_1_944

omit hL in
theorem ec47247_3900_1_1024 :
    OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 55670000) ec47247_3900_1_171 ec47247_3900_1_505) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg ec47247_3900_1_83) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.neg ec47247_3900_1_171 (nat_lit 1)) :=
  ec47247_3900_1_580 (nat_lit 1) ec47247_3900_1_83 (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.nil (nat_lit 55670000)) ec47247_3900_1_1010

omit hL in
theorem ec47247_3900_1_1036 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 10725960) ec47247_3900_1_165 (ec47247_3900_1_735 P) ec47247_3900_1_57 (ec47247_3900_1_462 P) :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) ↦ ec47247_3900_1_754 P ec47247_3900_1_57 ec47247_3900_1_138 (ec47247_3900_1_462 P) (ec47247_3900_1_993 P)

omit hL in
@[reducible] noncomputable def ec47247_3900_1_1043 :
    Nat :=
  Nat.add ec47247_3900_1_958 ec47247_3900_1_967

omit hL in
theorem ec47247_3900_1_1049 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 10725960) ec47247_3900_1_165 (ec47247_3900_1_735 P) ec47247_3900_1_6 ec47247_3900_1_216 :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) ↦ ec47247_3900_1_754 P ec47247_3900_1_6 (ec47247_3900_1_333 P) ec47247_3900_1_216 (ec47247_3900_1_1036 P)

omit hL in
@[reducible] noncomputable def ec47247_3900_1_1053 :
    Nat :=
  Nat.add ec47247_3900_1_1000 ec47247_3900_1_1002

omit hL in
@[reducible] noncomputable def ec47247_3900_1_1056 :
    Nat :=
  Nat.add ec47247_3900_1_1016 ec47247_3900_1_989

omit hL in
theorem ec47247_3900_1_1061 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 10725960) ec47247_3900_1_165 (ec47247_3900_1_735 P)) ec47247_3900_1_83 (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.pos ec47247_3900_1_165 (nat_lit 1)) :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) ↦ ec47247_3900_1_756 P (nat_lit 1) ec47247_3900_1_83 (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.nil (nat_lit 10725960)) (ec47247_3900_1_1049 P)

omit hL in
@[reducible] noncomputable def ec47247_3900_1_1071 :
    Nat :=
  Nat.add ec47247_3900_1_1008 ec47247_3900_1_1043

omit hL in
theorem ec47247_3900_1_1079 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (L : Real), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 87042658938466324318609735680) ec47247_3900_1_479 (ec47247_3900_1_1076 P L) ec47247_3900_1_479 (ec47247_3900_1_1076 P L) :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (L : Real) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.full (nat_lit 87042658938466324318609735680) ec47247_3900_1_479 (ec47247_3900_1_1076 P L)

omit hL in
theorem ec47247_3900_1_1080 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (L : Real) (d : Nat) (x : Real) (t : OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 87042658938466324318609735680) d), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 87042658938466324318609735680) ec47247_3900_1_479 (ec47247_3900_1_1076 P L) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 87042658938466324318609735680) d) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 87042658938466324318609735680) d x t) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 87042658938466324318609735680) ec47247_3900_1_479 (ec47247_3900_1_1076 P L)) x (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.pos ec47247_3900_1_479 d) :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (L : Real) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.atomP (nat_lit 87042658938466324318609735680) ec47247_3900_1_479 (ec47247_3900_1_1076 P L)

omit hL in
theorem ec47247_3900_1_1081 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (L : Real) (d : Nat) (x : Real) (t : OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 87042658938466324318609735680) d), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 87042658938466324318609735680) ec47247_3900_1_479 (ec47247_3900_1_1076 P L) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 87042658938466324318609735680) d) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 87042658938466324318609735680) d x t) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 87042658938466324318609735680) ec47247_3900_1_479 (ec47247_3900_1_1076 P L)) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg x) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.neg ec47247_3900_1_479 d) :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (L : Real) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.atomM (nat_lit 87042658938466324318609735680) ec47247_3900_1_479 (ec47247_3900_1_1076 P L)

omit hL in
theorem ec47247_3900_1_1082 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (L : Real) (d : Nat) (x : Real) (t : OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 87042658938466324318609735680) d), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 87042658938466324318609735680) ec47247_3900_1_479 (ec47247_3900_1_1076 P L) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 87042658938466324318609735680) d) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 87042658938466324318609735680) d x t) → @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 87042658938466324318609735680) ec47247_3900_1_479 (ec47247_3900_1_1076 P L) d t :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (L : Real) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.tail (nat_lit 87042658938466324318609735680) ec47247_3900_1_479 (ec47247_3900_1_1076 P L)

omit hL in
theorem ec47247_3900_1_1083 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (L x y : Real) (k l : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec47247_3900_1_1078 P L) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg x) k → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec47247_3900_1_1078 P L) y l → @LE.le.{0} Real Real.instLE x y → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec47247_3900_1_1078 P L) (Nat.add k l) Bool.false :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (L : Real) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.ofLE (ec47247_3900_1_1078 P L)

omit hL in
theorem ec47247_3900_1_1084 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (L x : Real) (k n : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec47247_3900_1_1078 P L) x k → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec47247_3900_1_1078 P L) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale n x) (Nat.mul n k) :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (L : Real) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.scaleP (ec47247_3900_1_1078 P L)

omit hL in
theorem ec47247_3900_1_1085 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (L x y : Real) (k l : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec47247_3900_1_1078 P L) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg x) k → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec47247_3900_1_1078 P L) y l → @LT.lt.{0} Real Real.instLT x y → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec47247_3900_1_1078 P L) (Nat.add k l) Bool.true :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (L : Real) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.ofLT (ec47247_3900_1_1078 P L)

omit hL in
theorem ec47247_3900_1_1086 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (L : Real) (k : Nat) (s : Bool) (n : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec47247_3900_1_1078 P L) k s → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec47247_3900_1_1078 P L) (Nat.mul (Nat.succ n) k) s :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (L : Real) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.mul (ec47247_3900_1_1078 P L)

omit hL in
theorem ec47247_3900_1_1087 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (L x : Real) (k n : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec47247_3900_1_1078 P L) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg x) k → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec47247_3900_1_1078 P L) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale n x)) (Nat.mul n k) :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (L : Real) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.scaleM (ec47247_3900_1_1078 P L)

omit hL in
theorem ec47247_3900_1_1088 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (L x y : Real) (k l : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec47247_3900_1_1078 P L) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg x) k → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec47247_3900_1_1078 P L) y l → @Eq.{1} Real x y → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec47247_3900_1_1078 P L) (Nat.add k l) Bool.false :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (L : Real) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.ofEq (ec47247_3900_1_1078 P L)

omit hL in
theorem ec47247_3900_1_1089 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (L x y : Real) (k l : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec47247_3900_1_1078 P L) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg x) k → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec47247_3900_1_1078 P L) y l → @Eq.{1} Real y x → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec47247_3900_1_1078 P L) (Nat.add k l) Bool.false :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (L : Real) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.ofEqRev (ec47247_3900_1_1078 P L)

omit hL in
theorem ec47247_3900_1_1090 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (L x y : Real) (k l : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec47247_3900_1_1078 P L) x k → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec47247_3900_1_1078 P L) y l → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec47247_3900_1_1078 P L) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.add x y) (Nat.add k l) :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (L : Real) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.addP (ec47247_3900_1_1078 P L)

omit hL in
theorem ec47247_3900_1_1091 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (L x : Real) (k : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec47247_3900_1_1078 P L) x k → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec47247_3900_1_1078 P L) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg x)) k :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (L : Real) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.negM (ec47247_3900_1_1078 P L)

omit hL in
theorem ec47247_3900_1_1092 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (L : Real) (k l : Nat) (s t : Bool), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec47247_3900_1_1078 P L) k s → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec47247_3900_1_1078 P L) l t → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec47247_3900_1_1078 P L) (Nat.add k l) (Bool.or s t) :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (L : Real) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.sum (ec47247_3900_1_1078 P L)

omit hL in
theorem ec47247_3900_1_1093 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (L x y : Real) (k l : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec47247_3900_1_1078 P L) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg x) k → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec47247_3900_1_1078 P L) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg y) l → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec47247_3900_1_1078 P L) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.add x y)) (Nat.add k l) :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (L : Real) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.addM (ec47247_3900_1_1078 P L)

omit hL in
@[reducible] noncomputable def ec47247_3900_1_1103 :
    Nat :=
  Nat.add ec47247_3900_1_1056 ec47247_3900_1_1053

omit hL in
theorem ec47247_3900_1_1108 :
    @LT.lt.{0} Real Real.instLT OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.zero ec47247_3900_1_363 :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.concludeLT (nat_lit 4000004) ec47247_3900_1_71 ec47247_3900_1_482 (Nat.add ec47247_3900_1_234 ec47247_3900_1_317) OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.zero ec47247_3900_1_363 (nat_lit 0) (ec47247_3900_1_78 ec47247_3900_1_19) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.zeroP ec47247_3900_1_536) (ec47247_3900_1_541 ec47247_3900_1_19 ec47247_3900_1_363 ec47247_3900_1_213 ec47247_3900_1_542) (nat_lit 0) (@Eq.refl.{1} Bool Bool.true) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.sum ec47247_3900_1_536 ec47247_3900_1_234 ec47247_3900_1_317 Bool.true Bool.false (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.mul ec47247_3900_1_536 ec47247_3900_1_159 Bool.true (nat_lit 999999) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.ofLT ec47247_3900_1_536 OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.zero ec47247_3900_1_83 (nat_lit 0) ec47247_3900_1_105 (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.zeroM ec47247_3900_1_536) (ec47247_3900_1_540 (nat_lit 1) ec47247_3900_1_83 (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.nil (nat_lit 4000004)) ec47247_3900_1_867) OAI.NumberTheory.Transcendence.Arith.Scl.Rules.one_rule)) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.ofEqRev ec47247_3900_1_536 (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale (nat_lit 1000000) ec47247_3900_1_83) ec47247_3900_1_363 ec47247_3900_1_180 ec47247_3900_1_174 (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.scaleM ec47247_3900_1_536 ec47247_3900_1_83 ec47247_3900_1_122 (nat_lit 1000000) (ec47247_3900_1_541 (nat_lit 1) ec47247_3900_1_83 (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.nil (nat_lit 4000004)) ec47247_3900_1_867)) (ec47247_3900_1_540 ec47247_3900_1_19 ec47247_3900_1_363 ec47247_3900_1_213 ec47247_3900_1_542) (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.Scale.linear ec47247_3900_1_363 ec47247_3900_1_83 Bool.false (nat_lit 1000000) (nat_lit 0) ec47247_3900_1_340)))

omit hL in
theorem ec47247_3900_1_1111 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters), @LE.le.{0} Real Real.instLE (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.false ec47247_3900_1_363) (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.false (ec47247_3900_1_74 P)) :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.liftLe Bool.false ec47247_3900_1_363 (ec47247_3900_1_74 P) (ec47247_3900_1_377 P) ec47247_3900_1_1108

omit hL in
theorem ec47247_3900_1_1112 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters), @LT.lt.{0} Real Real.instLT OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.zero (ec47247_3900_1_74 P) :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.chainSW OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.zero ec47247_3900_1_363 (ec47247_3900_1_74 P) ec47247_3900_1_1108 (ec47247_3900_1_377 P)

omit hL in
theorem ec47247_3900_1_1113 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters), @LE.le.{0} Real Real.instLE (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.false (ec47247_3900_1_74 P)) (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.false (ec47247_3900_1_34 P)) :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.liftLe Bool.false (ec47247_3900_1_74 P) (ec47247_3900_1_34 P) (ec47247_3900_1_23 P) (ec47247_3900_1_1112 P)

omit hL in
theorem ec47247_3900_1_1114 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters), @LT.lt.{0} Real Real.instLT (@OfNat.ofNat.{0} Real (nat_lit 0) (@Zero.toOfNat0.{0} Real Real.instZero)) (@HPow.hPow.{0, 0, 0} Real Nat Real (@instHPow.{0, 0} Real Nat (@NPow.toPow.{0} Real (@Monoid.toNPow.{0} Real Real.instMonoid))) (ec47247_3900_1_34 P) ec47247_3900_1_62) :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) ↦ (ec47247_3900_1_268 P).1 (OAI.NumberTheory.Transcendence.Arith.Scl.chainSW OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.zero (ec47247_3900_1_74 P) (ec47247_3900_1_34 P) (ec47247_3900_1_1112 P) (ec47247_3900_1_23 P))

omit hL in
theorem ec47247_3900_1_1116 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters), @Eq.{1} Real (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.false (ec47247_3900_1_407 P)) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.add (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.false (ec47247_3900_1_74 P)) (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.Scale.K Bool.false (nat_lit 8) (nat_lit 1))) :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) ↦ (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.Scale.lift Bool.false (ec47247_3900_1_407 P) (ec47247_3900_1_74 P) Bool.false (nat_lit 8) (nat_lit 1) (ec47247_3900_1_394 P) (@Eq.refl.{1} Bool Bool.true)).1 (ec47247_3900_1_1112 P)

omit hL in
theorem ec47247_3900_1_1147 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (L : Real), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 87042658938466324318609735680) ec47247_3900_1_479 (ec47247_3900_1_1076 P L) ec47247_3900_1_469 (ec47247_3900_1_1074 P L) :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (L : Real) ↦ ec47247_3900_1_1082 P L ec47247_3900_1_469 (ec47247_3900_1_400 P) (ec47247_3900_1_1074 P L) (ec47247_3900_1_1079 P L)

omit hL in
theorem ec47247_3900_1_1148 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (L : Real), @LE.le.{0} Real Real.instLE (OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.span P (@OfNat.ofNat.{0} Real (nat_lit 300) (@instOfNatAtLeastTwo.{0} Real (nat_lit 300) Real.instNatCast (@Nat.instAtLeastTwoHAddOfNat (@OfNat.ofNat.{0} Nat (nat_lit 299) (instOfNatNat (nat_lit 299))) (@Nat.instNeZeroSucc (@OfNat.ofNat.{0} Nat (nat_lit 298) (instOfNatNat (nat_lit 298)))))))) L → @LT.lt.{0} Real Real.instLT (@OfNat.ofNat.{0} Real (nat_lit 0) (@Zero.toOfNat0.{0} Real Real.instZero)) (@HMul.hMul.{0, 0, 0} Real Real Real (@instHMul.{0} Real Real.instMul) L (ec47247_3900_1_434 P)) :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (L : Real) (hL : @LE.le.{0} Real Real.instLE (OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.span P (@OfNat.ofNat.{0} Real (nat_lit 300) (@instOfNatAtLeastTwo.{0} Real (nat_lit 300) Real.instNatCast (@Nat.instAtLeastTwoHAddOfNat (@OfNat.ofNat.{0} Nat (nat_lit 299) (instOfNatNat (nat_lit 299))) (@Nat.instNeZeroSucc (@OfNat.ofNat.{0} Nat (nat_lit 298) (instOfNatNat (nat_lit 298)))))))) L) ↦ (ec47247_3900_1_454 P L).1 (ec47247_3900_1_921 P L hL) ((ec47247_3900_1_417 P).2.1 (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.concludeLT (nat_lit 36) ec47247_3900_1_51 (ec47247_3900_1_528 P) (Nat.add ec47247_3900_1_239 ec47247_3900_1_313) OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.zero (ec47247_3900_1_407 P) (nat_lit 0) (ec47247_3900_1_80 ec47247_3900_1_7) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.zeroP (ec47247_3900_1_564 P)) (ec47247_3900_1_571 P ec47247_3900_1_7 (ec47247_3900_1_407 P) (ec47247_3900_1_183 P) (ec47247_3900_1_568 P)) (nat_lit 0) (@Eq.refl.{1} Bool Bool.true) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.sum (ec47247_3900_1_564 P) ec47247_3900_1_239 ec47247_3900_1_313 Bool.true Bool.false (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.mul (ec47247_3900_1_564 P) ec47247_3900_1_170 Bool.true (nat_lit 7) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.ofLT (ec47247_3900_1_564 P) OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.zero (ec47247_3900_1_74 P) (nat_lit 0) ec47247_3900_1_113 (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.zeroM (ec47247_3900_1_564 P)) (ec47247_3900_1_576 P (nat_lit 1) (ec47247_3900_1_74 P) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.nil (nat_lit 36)) (ec47247_3900_1_888 P)) (ec47247_3900_1_1112 P))) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.ofEqRev (ec47247_3900_1_564 P) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale (nat_lit 8) (ec47247_3900_1_74 P)) (ec47247_3900_1_407 P) ec47247_3900_1_164 ec47247_3900_1_152 (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.scaleM (ec47247_3900_1_564 P) (ec47247_3900_1_74 P) ec47247_3900_1_107 (nat_lit 8) (ec47247_3900_1_571 P (nat_lit 1) (ec47247_3900_1_74 P) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.nil (nat_lit 36)) (ec47247_3900_1_888 P))) (ec47247_3900_1_576 P ec47247_3900_1_7 (ec47247_3900_1_407 P) (ec47247_3900_1_183 P) (ec47247_3900_1_568 P)) (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.Scale.linear (ec47247_3900_1_407 P) (ec47247_3900_1_74 P) Bool.false (nat_lit 8) (nat_lit 0) (ec47247_3900_1_394 P))))))

omit hL in
theorem ec47247_3900_1_1149 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (L : Real), @LE.le.{0} Real Real.instLE (OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.span P (@OfNat.ofNat.{0} Real (nat_lit 300) (@instOfNatAtLeastTwo.{0} Real (nat_lit 300) Real.instNatCast (@Nat.instAtLeastTwoHAddOfNat (@OfNat.ofNat.{0} Nat (nat_lit 299) (instOfNatNat (nat_lit 299))) (@Nat.instNeZeroSucc (@OfNat.ofNat.{0} Nat (nat_lit 298) (instOfNatNat (nat_lit 298)))))))) L → @Eq.{1} Real (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.false (@HMul.hMul.{0, 0, 0} Real Real Real (@instHMul.{0} Real Real.instMul) L (ec47247_3900_1_434 P))) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.add (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.false L) (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.false (ec47247_3900_1_434 P))) :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (L : Real) (hL : @LE.le.{0} Real Real.instLE (OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.span P (@OfNat.ofNat.{0} Real (nat_lit 300) (@instOfNatAtLeastTwo.{0} Real (nat_lit 300) Real.instNatCast (@Nat.instAtLeastTwoHAddOfNat (@OfNat.ofNat.{0} Nat (nat_lit 299) (instOfNatNat (nat_lit 299))) (@Nat.instNeZeroSucc (@OfNat.ofNat.{0} Nat (nat_lit 298) (instOfNatNat (nat_lit 298)))))))) L) ↦ (ec47247_3900_1_454 P L).2.2.2.2.2.2.2.2.2.2.1 (ec47247_3900_1_1148 P L hL)

omit hL in
theorem ec47247_3900_1_1151 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (L : Real), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 87042658938466324318609735680) ec47247_3900_1_479 (ec47247_3900_1_1076 P L) ec47247_3900_1_459 (ec47247_3900_1_1069 P L) :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (L : Real) ↦ ec47247_3900_1_1082 P L ec47247_3900_1_459 (ec47247_3900_1_426 P) (ec47247_3900_1_1069 P L) (ec47247_3900_1_1147 P L)

omit hL in
theorem ec47247_3900_1_1153 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (L : Real), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 87042658938466324318609735680) ec47247_3900_1_479 (ec47247_3900_1_1076 P L) ec47247_3900_1_440 (ec47247_3900_1_1059 P L) :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (L : Real) ↦ ec47247_3900_1_1082 P L ec47247_3900_1_440 (ec47247_3900_1_494 P) (ec47247_3900_1_1059 P L) (ec47247_3900_1_1151 P L)

omit hL in
theorem ec47247_3900_1_1156 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (L : Real), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 87042658938466324318609735680) ec47247_3900_1_479 (ec47247_3900_1_1076 P L) ec47247_3900_1_423 (ec47247_3900_1_1057 P L) :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (L : Real) ↦ ec47247_3900_1_1082 P L ec47247_3900_1_423 (ec47247_3900_1_48 P) (ec47247_3900_1_1057 P L) (ec47247_3900_1_1153 P L)

omit hL in
theorem ec47247_3900_1_1157 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (L : Real), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 87042658938466324318609735680) ec47247_3900_1_479 (ec47247_3900_1_1076 P L) ec47247_3900_1_403 (ec47247_3900_1_1048 P L) :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (L : Real) ↦ ec47247_3900_1_1082 P L ec47247_3900_1_403 (ec47247_3900_1_429 P) (ec47247_3900_1_1048 P L) (ec47247_3900_1_1156 P L)

omit hL in
theorem ec47247_3900_1_1158 :
    OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass ec47247_3900_1_578 (Nat.add ec47247_3900_1_452 ec47247_3900_1_739) (Bool.or Bool.true Bool.true) :=
  ec47247_3900_1_599 ec47247_3900_1_452 ec47247_3900_1_739 Bool.true Bool.true (ec47247_3900_1_590 ec47247_3900_1_419 Bool.true (nat_lit 38399) (ec47247_3900_1_589 ec47247_3900_1_127 ec47247_3900_1_86 ec47247_3900_1_248 ec47247_3900_1_315 (ec47247_3900_1_704 (nat_lit 69) ec47247_3900_1_1024) (ec47247_3900_1_592 ec47247_3900_1_44 ec47247_3900_1_291 (nat_lit 100) (ec47247_3900_1_582 ec47247_3900_1_102 ec47247_3900_1_44 ec47247_3900_1_405 ec47247_3900_1_585)) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.concludeLT (nat_lit 1076) ec47247_3900_1_120 ec47247_3900_1_538 (Nat.add ec47247_3900_1_364 ec47247_3900_1_380) ec47247_3900_1_127 ec47247_3900_1_86 (Nat.mul (nat_lit 69) ec47247_3900_1_149) (Nat.mul (nat_lit 100) ec47247_3900_1_244) (ec47247_3900_1_621 ec47247_3900_1_83 ec47247_3900_1_149 (nat_lit 69) (ec47247_3900_1_615 (nat_lit 1) ec47247_3900_1_83 (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.nil (nat_lit 1076)) ec47247_3900_1_981)) (ec47247_3900_1_618 ec47247_3900_1_44 ec47247_3900_1_244 (nat_lit 100) (ec47247_3900_1_604 ec47247_3900_1_61 ec47247_3900_1_44 ec47247_3900_1_461 ec47247_3900_1_609)) (nat_lit 0) (@Eq.refl.{1} Bool Bool.true) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.sum ec47247_3900_1_605 ec47247_3900_1_364 ec47247_3900_1_380 Bool.true Bool.false (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.ofLT ec47247_3900_1_605 ec47247_3900_1_127 ec47247_3900_1_347 ec47247_3900_1_230 ec47247_3900_1_266 (ec47247_3900_1_618 ec47247_3900_1_83 ec47247_3900_1_154 (nat_lit 69) (ec47247_3900_1_604 (nat_lit 1) ec47247_3900_1_83 (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.nil (nat_lit 1076)) ec47247_3900_1_981)) (ec47247_3900_1_621 ec47247_3900_1_329 ec47247_3900_1_229 (nat_lit 100) (ec47247_3900_1_615 ec47247_3900_1_24 ec47247_3900_1_329 ec47247_3900_1_209 ec47247_3900_1_899)) OAI.NumberTheory.Transcendence.Arith.Scl.Rules.log_two_false.1) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.mul ec47247_3900_1_605 ec47247_3900_1_366 Bool.false (nat_lit 99) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.ofEqRev ec47247_3900_1_605 ec47247_3900_1_329 ec47247_3900_1_44 ec47247_3900_1_194 ec47247_3900_1_254 (ec47247_3900_1_604 ec47247_3900_1_24 ec47247_3900_1_329 ec47247_3900_1_209 ec47247_3900_1_899) (ec47247_3900_1_615 ec47247_3900_1_61 ec47247_3900_1_44 ec47247_3900_1_461 ec47247_3900_1_609) (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.Scale.K2 Bool.false))))))) (ec47247_3900_1_599 ec47247_3900_1_433 ec47247_3900_1_563 Bool.true Bool.false (ec47247_3900_1_590 ec47247_3900_1_406 Bool.true (nat_lit 99) (ec47247_3900_1_589 ec47247_3900_1_140 ec47247_3900_1_81 ec47247_3900_1_259 ec47247_3900_1_294 (ec47247_3900_1_704 (nat_lit 61479) ec47247_3900_1_1024) (ec47247_3900_1_592 ec47247_3900_1_39 ec47247_3900_1_286 (nat_lit 6400) (ec47247_3900_1_582 ec47247_3900_1_65 ec47247_3900_1_39 ec47247_3900_1_320 ec47247_3900_1_891)) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.concludeLT (nat_lit 850232) ec47247_3900_1_109 ec47247_3900_1_398 (Nat.add ec47247_3900_1_393 ec47247_3900_1_397) ec47247_3900_1_140 ec47247_3900_1_81 (Nat.mul (nat_lit 61479) ec47247_3900_1_148) (Nat.mul (nat_lit 6400) ec47247_3900_1_225) (ec47247_3900_1_478 ec47247_3900_1_83 ec47247_3900_1_148 (nat_lit 61479) (ec47247_3900_1_476 (nat_lit 1) ec47247_3900_1_83 (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.nil (nat_lit 850232)) ec47247_3900_1_907)) (ec47247_3900_1_488 ec47247_3900_1_39 ec47247_3900_1_225 (nat_lit 6400) (ec47247_3900_1_473 ec47247_3900_1_25 ec47247_3900_1_39 ec47247_3900_1_214 ec47247_3900_1_802)) (nat_lit 1) (@Eq.refl.{1} Bool Bool.true) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.sum ec47247_3900_1_474 ec47247_3900_1_393 ec47247_3900_1_397 Bool.true Bool.false (ec47247_3900_1_483 ec47247_3900_1_372 Bool.true (nat_lit 5) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.ofLT ec47247_3900_1_474 ec47247_3900_1_145 ec47247_3900_1_76 ec47247_3900_1_219 ec47247_3900_1_272 (ec47247_3900_1_488 ec47247_3900_1_83 ec47247_3900_1_158 (nat_lit 20493) (ec47247_3900_1_473 (nat_lit 1) ec47247_3900_1_83 (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.nil (nat_lit 850232)) ec47247_3900_1_907)) (ec47247_3900_1_478 ec47247_3900_1_40 ec47247_3900_1_252 (nat_lit 12800) (ec47247_3900_1_476 ec47247_3900_1_55 ec47247_3900_1_40 ec47247_3900_1_323 ec47247_3900_1_472)) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.concludeLT (nat_lit 503944) ec47247_3900_1_117 ec47247_3900_1_537 (Nat.add ec47247_3900_1_382 ec47247_3900_1_414) ec47247_3900_1_145 ec47247_3900_1_76 (Nat.mul (nat_lit 20493) ec47247_3900_1_162) (Nat.mul (nat_lit 12800) ec47247_3900_1_255) (ec47247_3900_1_622 ec47247_3900_1_83 ec47247_3900_1_162 (nat_lit 20493) (ec47247_3900_1_616 (nat_lit 1) ec47247_3900_1_83 (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.nil (nat_lit 503944)) ec47247_3900_1_980)) (ec47247_3900_1_620 ec47247_3900_1_40 ec47247_3900_1_255 (nat_lit 12800) (ec47247_3900_1_607 ec47247_3900_1_68 ec47247_3900_1_40 ec47247_3900_1_456 ec47247_3900_1_608)) (nat_lit 1) (@Eq.refl.{1} Bool Bool.true) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.sum ec47247_3900_1_601 ec47247_3900_1_382 ec47247_3900_1_414 Bool.true Bool.false (ec47247_3900_1_619 ec47247_3900_1_367 Bool.true (nat_lit 593) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.ofLT ec47247_3900_1_601 ec47247_3900_1_127 ec47247_3900_1_347 ec47247_3900_1_218 ec47247_3900_1_263 (ec47247_3900_1_620 ec47247_3900_1_83 ec47247_3900_1_169 (nat_lit 69) (ec47247_3900_1_607 (nat_lit 1) ec47247_3900_1_83 (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.nil (nat_lit 503944)) ec47247_3900_1_980)) (ec47247_3900_1_622 ec47247_3900_1_329 ec47247_3900_1_215 (nat_lit 100) (ec47247_3900_1_616 ec47247_3900_1_13 ec47247_3900_1_329 ec47247_3900_1_217 ec47247_3900_1_898)) OAI.NumberTheory.Transcendence.Arith.Scl.Rules.log_two_false.1)) (ec47247_3900_1_619 ec47247_3900_1_389 Bool.false (nat_lit 99) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.ofLE ec47247_3900_1_601 ec47247_3900_1_348 ec47247_3900_1_95 ec47247_3900_1_253 ec47247_3900_1_274 (ec47247_3900_1_620 ec47247_3900_1_329 ec47247_3900_1_222 (nat_lit 594) (ec47247_3900_1_607 ec47247_3900_1_13 ec47247_3900_1_329 ec47247_3900_1_217 ec47247_3900_1_898)) (ec47247_3900_1_622 ec47247_3900_1_40 ec47247_3900_1_257 (nat_lit 256) (ec47247_3900_1_616 ec47247_3900_1_68 ec47247_3900_1_40 ec47247_3900_1_456 ec47247_3900_1_608)) ec47247_3900_1_240)))))) (ec47247_3900_1_483 ec47247_3900_1_368 Bool.false (nat_lit 12799) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.ofEqRev ec47247_3900_1_474 ec47247_3900_1_77 ec47247_3900_1_39 ec47247_3900_1_278 ec47247_3900_1_228 (ec47247_3900_1_488 ec47247_3900_1_40 ec47247_3900_1_265 (nat_lit 6) (ec47247_3900_1_473 ec47247_3900_1_55 ec47247_3900_1_40 ec47247_3900_1_323 ec47247_3900_1_472)) (ec47247_3900_1_476 ec47247_3900_1_25 ec47247_3900_1_39 ec47247_3900_1_214 ec47247_3900_1_802) ec47247_3900_1_128)))))) (ec47247_3900_1_590 ec47247_3900_1_551 Bool.false (nat_lit 639999) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.ofEqRev ec47247_3900_1_578 ec47247_3900_1_200 ec47247_3900_1_45 ec47247_3900_1_435 ec47247_3900_1_251 (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.addM ec47247_3900_1_578 ec47247_3900_1_91 ec47247_3900_1_39 ec47247_3900_1_314 ec47247_3900_1_282 (ec47247_3900_1_595 ec47247_3900_1_44 ec47247_3900_1_292 (nat_lit 6) (ec47247_3900_1_580 ec47247_3900_1_102 ec47247_3900_1_44 ec47247_3900_1_405 ec47247_3900_1_585)) (ec47247_3900_1_580 ec47247_3900_1_65 ec47247_3900_1_39 ec47247_3900_1_320 ec47247_3900_1_891)) (ec47247_3900_1_582 ec47247_3900_1_15 ec47247_3900_1_45 ec47247_3900_1_199 ec47247_3900_1_969) ec47247_3900_1_232)))

omit hL in
theorem ec47247_3900_1_1163 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (L : Real), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec47247_3900_1_1078 P L) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg (ec47247_3900_1_48 P)) ec47247_3900_1_710 → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec47247_3900_1_1078 P L) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.add (ec47247_3900_1_429 P) (ec47247_3900_1_48 P))) (Nat.add ec47247_3900_1_707 ec47247_3900_1_710) :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (L : Real) ↦ ec47247_3900_1_1093 P L (ec47247_3900_1_429 P) (ec47247_3900_1_48 P) ec47247_3900_1_707 ec47247_3900_1_710 (ec47247_3900_1_1081 P L ec47247_3900_1_403 (ec47247_3900_1_429 P) (ec47247_3900_1_1048 P L) (ec47247_3900_1_1156 P L))

omit hL in
theorem ec47247_3900_1_1167 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (L : Real), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 87042658938466324318609735680) ec47247_3900_1_479 (ec47247_3900_1_1076 P L) ec47247_3900_1_387 (ec47247_3900_1_1046 P L) :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (L : Real) ↦ ec47247_3900_1_1082 P L ec47247_3900_1_387 (ec47247_3900_1_495 P) (ec47247_3900_1_1046 P L) (ec47247_3900_1_1157 P L)

omit hL in
theorem ec47247_3900_1_1168 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (L : Real), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 87042658938466324318609735680) ec47247_3900_1_479 (ec47247_3900_1_1076 P L)) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg (ec47247_3900_1_495 P)) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.neg ec47247_3900_1_479 ec47247_3900_1_387) :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (L : Real) ↦ ec47247_3900_1_1081 P L ec47247_3900_1_387 (ec47247_3900_1_495 P) (ec47247_3900_1_1046 P L) (ec47247_3900_1_1157 P L)

omit hL in
theorem ec47247_3900_1_1169 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (L : Real), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 87042658938466324318609735680) ec47247_3900_1_479 (ec47247_3900_1_1076 P L)) (ec47247_3900_1_495 P) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.pos ec47247_3900_1_479 ec47247_3900_1_387) :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (L : Real) ↦ ec47247_3900_1_1080 P L ec47247_3900_1_387 (ec47247_3900_1_495 P) (ec47247_3900_1_1046 P L) (ec47247_3900_1_1157 P L)

omit hL in
theorem ec47247_3900_1_1172 :
    @LT.lt.{0} Real Real.instLT ec47247_3900_1_139 ec47247_3900_1_92 :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.concludeLT (nat_lit 55670000) ec47247_3900_1_171 ec47247_3900_1_505 (Nat.add ec47247_3900_1_452 ec47247_3900_1_739) ec47247_3900_1_139 ec47247_3900_1_92 (Nat.mul (nat_lit 3519) ec47247_3900_1_197) (Nat.mul (nat_lit 256) ec47247_3900_1_241) (ec47247_3900_1_592 ec47247_3900_1_83 ec47247_3900_1_197 (nat_lit 3519) (ec47247_3900_1_582 (nat_lit 1) ec47247_3900_1_83 (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.nil (nat_lit 55670000)) ec47247_3900_1_1010)) (ec47247_3900_1_595 ec47247_3900_1_45 ec47247_3900_1_241 (nat_lit 256) (ec47247_3900_1_580 ec47247_3900_1_15 ec47247_3900_1_45 ec47247_3900_1_199 ec47247_3900_1_969)) (nat_lit 2499) (@Eq.refl.{1} Bool Bool.true) ec47247_3900_1_1158

omit hL in
theorem ec47247_3900_1_1174 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (L : Real), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 87042658938466324318609735680) ec47247_3900_1_479 (ec47247_3900_1_1076 P L)) (ec47247_3900_1_64 P) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.pos ec47247_3900_1_479 ec47247_3900_1_369) :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (L : Real) ↦ ec47247_3900_1_1080 P L ec47247_3900_1_369 (ec47247_3900_1_64 P) (ec47247_3900_1_1040 P L) (ec47247_3900_1_1167 P L)

omit hL in
theorem ec47247_3900_1_1175 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (L : Real), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 87042658938466324318609735680) ec47247_3900_1_479 (ec47247_3900_1_1076 P L) ec47247_3900_1_369 (ec47247_3900_1_1040 P L) :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (L : Real) ↦ ec47247_3900_1_1082 P L ec47247_3900_1_369 (ec47247_3900_1_64 P) (ec47247_3900_1_1040 P L) (ec47247_3900_1_1167 P L)

omit hL in
theorem ec47247_3900_1_1176 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (L : Real), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 87042658938466324318609735680) ec47247_3900_1_479 (ec47247_3900_1_1076 P L)) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg (ec47247_3900_1_64 P)) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.neg ec47247_3900_1_479 ec47247_3900_1_369) :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (L : Real) ↦ ec47247_3900_1_1081 P L ec47247_3900_1_369 (ec47247_3900_1_64 P) (ec47247_3900_1_1040 P L) (ec47247_3900_1_1167 P L)

omit hL in
theorem ec47247_3900_1_1177 :
    OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass ec47247_3900_1_647 (Nat.add ec47247_3900_1_208 ec47247_3900_1_256) Bool.true :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.ofLT ec47247_3900_1_647 ec47247_3900_1_139 ec47247_3900_1_92 ec47247_3900_1_208 ec47247_3900_1_256 (ec47247_3900_1_659 ec47247_3900_1_83 ec47247_3900_1_160 (nat_lit 3519) (ec47247_3900_1_651 (nat_lit 1) ec47247_3900_1_83 (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.nil (nat_lit 16124)) ec47247_3900_1_985)) (ec47247_3900_1_660 ec47247_3900_1_45 ec47247_3900_1_221 (nat_lit 256) (ec47247_3900_1_649 ec47247_3900_1_28 ec47247_3900_1_45 ec47247_3900_1_210 ec47247_3900_1_918)) ec47247_3900_1_1172

omit hL in
theorem ec47247_3900_1_1178 :
    OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass ec47247_3900_1_647 ec47247_3900_1_378 Bool.false → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass ec47247_3900_1_647 (Nat.add ec47247_3900_1_359 ec47247_3900_1_378) (Bool.or Bool.true Bool.false) :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.sum ec47247_3900_1_647 ec47247_3900_1_359 ec47247_3900_1_378 Bool.true Bool.false ec47247_3900_1_1177

omit hL in
theorem ec47247_3900_1_1179 :
    OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass ec47247_3900_1_647 (Nat.add ec47247_3900_1_359 ec47247_3900_1_378) (Bool.or Bool.true Bool.false) :=
  ec47247_3900_1_1178 (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.mul ec47247_3900_1_647 ec47247_3900_1_357 Bool.false (nat_lit 255) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.ofEqRev ec47247_3900_1_647 ec47247_3900_1_45 ec47247_3900_1_373 ec47247_3900_1_203 ec47247_3900_1_264 (ec47247_3900_1_651 ec47247_3900_1_28 ec47247_3900_1_45 ec47247_3900_1_210 ec47247_3900_1_918) (ec47247_3900_1_649 ec47247_3900_1_60 ec47247_3900_1_373 ec47247_3900_1_319 ec47247_3900_1_658) ec47247_3900_1_574))

omit hL in
theorem ec47247_3900_1_1180 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (L : Real), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec47247_3900_1_1078 P L) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale (nat_lit 300) (ec47247_3900_1_64 P))) (Nat.mul (nat_lit 300) ec47247_3900_1_682) :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (L : Real) ↦ ec47247_3900_1_1087 P L (ec47247_3900_1_64 P) ec47247_3900_1_682 (nat_lit 300) (ec47247_3900_1_1176 P L)

omit hL in
theorem ec47247_3900_1_1184 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (L : Real), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 87042658938466324318609735680) ec47247_3900_1_479 (ec47247_3900_1_1076 P L)) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg (ec47247_3900_1_333 P)) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.neg ec47247_3900_1_479 ec47247_3900_1_358) :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (L : Real) ↦ ec47247_3900_1_1081 P L ec47247_3900_1_358 (ec47247_3900_1_333 P) (ec47247_3900_1_1028 P L) (ec47247_3900_1_1175 P L)

omit hL in
theorem ec47247_3900_1_1185 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (L : Real), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 87042658938466324318609735680) ec47247_3900_1_479 (ec47247_3900_1_1076 P L) ec47247_3900_1_358 (ec47247_3900_1_1028 P L) :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (L : Real) ↦ ec47247_3900_1_1082 P L ec47247_3900_1_358 (ec47247_3900_1_333 P) (ec47247_3900_1_1028 P L) (ec47247_3900_1_1175 P L)

omit hL in
theorem ec47247_3900_1_1186 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (L : Real), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 87042658938466324318609735680) ec47247_3900_1_479 (ec47247_3900_1_1076 P L)) (ec47247_3900_1_333 P) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.pos ec47247_3900_1_479 ec47247_3900_1_358) :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (L : Real) ↦ ec47247_3900_1_1080 P L ec47247_3900_1_358 (ec47247_3900_1_333 P) (ec47247_3900_1_1028 P L) (ec47247_3900_1_1175 P L)

omit hL in
theorem ec47247_3900_1_1187 :
    @LT.lt.{0} Real Real.instLT ec47247_3900_1_139 ec47247_3900_1_386 :=
  ec47247_3900_1_150 ec47247_3900_1_577 (Nat.add ec47247_3900_1_359 ec47247_3900_1_378) ec47247_3900_1_139 ec47247_3900_1_386 ec47247_3900_1_205 (Nat.mul (nat_lit 256) ec47247_3900_1_250) (ec47247_3900_1_660 ec47247_3900_1_83 ec47247_3900_1_172 (nat_lit 3519) (ec47247_3900_1_649 (nat_lit 1) ec47247_3900_1_83 (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.nil (nat_lit 16124)) ec47247_3900_1_985)) (ec47247_3900_1_659 ec47247_3900_1_373 ec47247_3900_1_250 (nat_lit 256) (ec47247_3900_1_651 ec47247_3900_1_60 ec47247_3900_1_373 ec47247_3900_1_319 ec47247_3900_1_658)) (nat_lit 0) (@Eq.refl.{1} Bool Bool.true) ec47247_3900_1_1179

omit hL in
theorem ec47247_3900_1_1190 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (L : Real), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec47247_3900_1_1078 P L) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale (nat_lit 65536) (ec47247_3900_1_333 P))) (Nat.mul (nat_lit 65536) ec47247_3900_1_676) :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (L : Real) ↦ ec47247_3900_1_1087 P L (ec47247_3900_1_333 P) ec47247_3900_1_676 (nat_lit 65536) (ec47247_3900_1_1184 P L)

omit hL in
theorem ec47247_3900_1_1194 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec47247_3900_1_670 P) (Nat.add ec47247_3900_1_208 ec47247_3900_1_281) Bool.true :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.ofLT (ec47247_3900_1_670 P) ec47247_3900_1_139 ec47247_3900_1_386 ec47247_3900_1_208 ec47247_3900_1_281 (ec47247_3900_1_675 P ec47247_3900_1_83 ec47247_3900_1_160 (nat_lit 3519) (ec47247_3900_1_669 P (nat_lit 1) ec47247_3900_1_83 (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.nil (nat_lit 16124)) (ec47247_3900_1_995 P))) (ec47247_3900_1_678 P ec47247_3900_1_373 ec47247_3900_1_264 (nat_lit 256) (ec47247_3900_1_666 P ec47247_3900_1_60 ec47247_3900_1_373 (ec47247_3900_1_346 P) (ec47247_3900_1_668 P))) ec47247_3900_1_1187

omit hL in
theorem ec47247_3900_1_1195 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (L : Real), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 87042658938466324318609735680) ec47247_3900_1_479 (ec47247_3900_1_1076 P L) ec47247_3900_1_350 (ec47247_3900_1_1019 P L) :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (L : Real) ↦ ec47247_3900_1_1082 P L ec47247_3900_1_350 ec47247_3900_1_44 (ec47247_3900_1_1019 P L) (ec47247_3900_1_1185 P L)

omit hL in
theorem ec47247_3900_1_1196 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (L : Real), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 87042658938466324318609735680) ec47247_3900_1_479 (ec47247_3900_1_1076 P L)) ec47247_3900_1_44 (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.pos ec47247_3900_1_479 ec47247_3900_1_350) :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (L : Real) ↦ ec47247_3900_1_1080 P L ec47247_3900_1_350 ec47247_3900_1_44 (ec47247_3900_1_1019 P L) (ec47247_3900_1_1185 P L)

omit hL in
theorem ec47247_3900_1_1197 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (L : Real), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 87042658938466324318609735680) ec47247_3900_1_479 (ec47247_3900_1_1076 P L)) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg ec47247_3900_1_44) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.neg ec47247_3900_1_479 ec47247_3900_1_350) :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (L : Real) ↦ ec47247_3900_1_1081 P L ec47247_3900_1_350 ec47247_3900_1_44 (ec47247_3900_1_1019 P L) (ec47247_3900_1_1185 P L)

omit hL in
theorem ec47247_3900_1_1198 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec47247_3900_1_670 P) ec47247_3900_1_379 Bool.false → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec47247_3900_1_670 P) (Nat.add ec47247_3900_1_371 ec47247_3900_1_379) (Bool.or Bool.true Bool.false) :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.sum (ec47247_3900_1_670 P) ec47247_3900_1_371 ec47247_3900_1_379 Bool.true Bool.false (ec47247_3900_1_1194 P)

omit hL in
theorem ec47247_3900_1_1202 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (L : Real), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 87042658938466324318609735680) ec47247_3900_1_479 (ec47247_3900_1_1076 P L) ec47247_3900_1_327 (ec47247_3900_1_1015 P L) :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (L : Real) ↦ ec47247_3900_1_1082 P L ec47247_3900_1_327 ec47247_3900_1_49 (ec47247_3900_1_1015 P L) (ec47247_3900_1_1195 P L)

omit hL in
theorem ec47247_3900_1_1203 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (L : Real), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 87042658938466324318609735680) ec47247_3900_1_479 (ec47247_3900_1_1076 P L)) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg ec47247_3900_1_49) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.neg ec47247_3900_1_479 ec47247_3900_1_327) :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (L : Real) ↦ ec47247_3900_1_1081 P L ec47247_3900_1_327 ec47247_3900_1_49 (ec47247_3900_1_1015 P L) (ec47247_3900_1_1195 P L)

omit hL in
theorem ec47247_3900_1_1204 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (L : Real), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 87042658938466324318609735680) ec47247_3900_1_479 (ec47247_3900_1_1076 P L)) ec47247_3900_1_49 (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.pos ec47247_3900_1_479 ec47247_3900_1_327) :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (L : Real) ↦ ec47247_3900_1_1080 P L ec47247_3900_1_327 ec47247_3900_1_49 (ec47247_3900_1_1015 P L) (ec47247_3900_1_1195 P L)

omit hL in
theorem ec47247_3900_1_1205 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec47247_3900_1_670 P) (Nat.add ec47247_3900_1_371 ec47247_3900_1_379) (Bool.or Bool.true Bool.false) :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) ↦ ec47247_3900_1_1198 P (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.mul (ec47247_3900_1_670 P) ec47247_3900_1_361 Bool.false (nat_lit 255) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.ofLE (ec47247_3900_1_670 P) ec47247_3900_1_373 (ec47247_3900_1_96 P) ec47247_3900_1_250 ec47247_3900_1_221 (ec47247_3900_1_669 P ec47247_3900_1_60 ec47247_3900_1_373 (ec47247_3900_1_346 P) (ec47247_3900_1_668 P)) (ec47247_3900_1_666 P ec47247_3900_1_28 (ec47247_3900_1_96 P) ec47247_3900_1_210 (ec47247_3900_1_930 P)) (ec47247_3900_1_1111 P)))

omit hL in
theorem ec47247_3900_1_1207 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (L : Real), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 87042658938466324318609735680) ec47247_3900_1_479 (ec47247_3900_1_1076 P L) ec47247_3900_1_303 (ec47247_3900_1_1006 P L) :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (L : Real) ↦ ec47247_3900_1_1082 P L ec47247_3900_1_303 (ec47247_3900_1_96 P) (ec47247_3900_1_1006 P L) (ec47247_3900_1_1202 P L)

omit hL in
theorem ec47247_3900_1_1208 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (L : Real), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 87042658938466324318609735680) ec47247_3900_1_479 (ec47247_3900_1_1076 P L)) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg (ec47247_3900_1_96 P)) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.neg ec47247_3900_1_479 ec47247_3900_1_303) :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (L : Real) ↦ ec47247_3900_1_1081 P L ec47247_3900_1_303 (ec47247_3900_1_96 P) (ec47247_3900_1_1006 P L) (ec47247_3900_1_1202 P L)

omit hL in
theorem ec47247_3900_1_1209 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (L : Real), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 87042658938466324318609735680) ec47247_3900_1_479 (ec47247_3900_1_1076 P L)) (ec47247_3900_1_96 P) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.pos ec47247_3900_1_479 ec47247_3900_1_303) :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (L : Real) ↦ ec47247_3900_1_1080 P L ec47247_3900_1_303 (ec47247_3900_1_96 P) (ec47247_3900_1_1006 P L) (ec47247_3900_1_1202 P L)

omit hL in
theorem ec47247_3900_1_1210 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters), @LT.lt.{0} Real Real.instLT ec47247_3900_1_139 (ec47247_3900_1_155 P) :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) ↦ ec47247_3900_1_150 (ec47247_3900_1_612 P) ec47247_3900_1_600 ec47247_3900_1_139 (ec47247_3900_1_155 P) ec47247_3900_1_205 ec47247_3900_1_262 (ec47247_3900_1_678 P ec47247_3900_1_83 ec47247_3900_1_172 (nat_lit 3519) (ec47247_3900_1_666 P (nat_lit 1) ec47247_3900_1_83 (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.nil (nat_lit 16124)) (ec47247_3900_1_995 P))) (ec47247_3900_1_675 P (ec47247_3900_1_96 P) ec47247_3900_1_203 (nat_lit 256) (ec47247_3900_1_669 P ec47247_3900_1_28 (ec47247_3900_1_96 P) ec47247_3900_1_210 (ec47247_3900_1_930 P))) (nat_lit 0) (@Eq.refl.{1} Bool Bool.true) (ec47247_3900_1_1205 P)

omit hL in
theorem ec47247_3900_1_1211 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (L : Real), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec47247_3900_1_1078 P L) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.add (ec47247_3900_1_429 P) (ec47247_3900_1_48 P))) (Nat.add ec47247_3900_1_707 ec47247_3900_1_710) :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (L : Real) ↦ ec47247_3900_1_1163 P L (ec47247_3900_1_1081 P L ec47247_3900_1_423 (ec47247_3900_1_48 P) (ec47247_3900_1_1057 P L) (ec47247_3900_1_1153 P L))

omit hL in
theorem ec47247_3900_1_1214 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec47247_3900_1_504 P) (Nat.add ec47247_3900_1_208 ec47247_3900_1_281) Bool.true :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.ofLT (ec47247_3900_1_504 P) ec47247_3900_1_139 (ec47247_3900_1_155 P) ec47247_3900_1_208 ec47247_3900_1_281 (ec47247_3900_1_523 P ec47247_3900_1_83 ec47247_3900_1_160 (nat_lit 3519) (ec47247_3900_1_509 P (nat_lit 1) ec47247_3900_1_83 (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.nil (nat_lit 16124)) (ec47247_3900_1_925 P))) (ec47247_3900_1_526 P (ec47247_3900_1_96 P) ec47247_3900_1_264 (nat_lit 256) (ec47247_3900_1_500 P ec47247_3900_1_60 (ec47247_3900_1_96 P) (ec47247_3900_1_330 P) (ec47247_3900_1_501 P))) (ec47247_3900_1_1210 P)

omit hL in
theorem ec47247_3900_1_1215 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (L : Real), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 87042658938466324318609735680) ec47247_3900_1_479 (ec47247_3900_1_1076 P L) ec47247_3900_1_297 (ec47247_3900_1_974 P L) :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (L : Real) ↦ ec47247_3900_1_1082 P L ec47247_3900_1_297 (ec47247_3900_1_416 P) (ec47247_3900_1_974 P L) (ec47247_3900_1_1207 P L)

omit hL in
theorem ec47247_3900_1_1216 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (L : Real), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 87042658938466324318609735680) ec47247_3900_1_479 (ec47247_3900_1_1076 P L)) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg (ec47247_3900_1_416 P)) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.neg ec47247_3900_1_479 ec47247_3900_1_297) :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (L : Real) ↦ ec47247_3900_1_1081 P L ec47247_3900_1_297 (ec47247_3900_1_416 P) (ec47247_3900_1_974 P L) (ec47247_3900_1_1207 P L)

omit hL in
theorem ec47247_3900_1_1217 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (L : Real), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 87042658938466324318609735680) ec47247_3900_1_479 (ec47247_3900_1_1076 P L)) (ec47247_3900_1_416 P) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.pos ec47247_3900_1_479 ec47247_3900_1_297) :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (L : Real) ↦ ec47247_3900_1_1080 P L ec47247_3900_1_297 (ec47247_3900_1_416 P) (ec47247_3900_1_974 P L) (ec47247_3900_1_1207 P L)

omit hL in
theorem ec47247_3900_1_1218 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec47247_3900_1_504 P) ec47247_3900_1_379 Bool.false → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec47247_3900_1_504 P) (Nat.add ec47247_3900_1_371 ec47247_3900_1_379) (Bool.or Bool.true Bool.false) :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.sum (ec47247_3900_1_504 P) ec47247_3900_1_371 ec47247_3900_1_379 Bool.true Bool.false (ec47247_3900_1_1214 P)

omit hL in
theorem ec47247_3900_1_1225 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (L : Real), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 87042658938466324318609735680) ec47247_3900_1_479 (ec47247_3900_1_1076 P L) ec47247_3900_1_283 (ec47247_3900_1_963 P L) :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (L : Real) ↦ ec47247_3900_1_1082 P L ec47247_3900_1_283 (OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters.X P) (ec47247_3900_1_963 P L) (ec47247_3900_1_1215 P L)

omit hL in
theorem ec47247_3900_1_1226 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (L : Real), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 87042658938466324318609735680) ec47247_3900_1_479 (ec47247_3900_1_1076 P L)) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg (OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters.X P)) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.neg ec47247_3900_1_479 ec47247_3900_1_283) :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (L : Real) ↦ ec47247_3900_1_1081 P L ec47247_3900_1_283 (OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters.X P) (ec47247_3900_1_963 P L) (ec47247_3900_1_1215 P L)

omit hL in
theorem ec47247_3900_1_1227 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (L : Real), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 87042658938466324318609735680) ec47247_3900_1_479 (ec47247_3900_1_1076 P L)) (OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters.X P) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.pos ec47247_3900_1_479 ec47247_3900_1_283) :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (L : Real) ↦ ec47247_3900_1_1080 P L ec47247_3900_1_283 (OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters.X P) (ec47247_3900_1_963 P L) (ec47247_3900_1_1215 P L)

omit hL in
theorem ec47247_3900_1_1228 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec47247_3900_1_504 P) (Nat.add ec47247_3900_1_371 ec47247_3900_1_379) (Bool.or Bool.true Bool.false) :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) ↦ ec47247_3900_1_1218 P (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.mul (ec47247_3900_1_504 P) ec47247_3900_1_361 Bool.false (nat_lit 255) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.ofLE (ec47247_3900_1_504 P) (ec47247_3900_1_96 P) (ec47247_3900_1_64 P) ec47247_3900_1_250 ec47247_3900_1_221 (ec47247_3900_1_509 P ec47247_3900_1_60 (ec47247_3900_1_96 P) (ec47247_3900_1_330 P) (ec47247_3900_1_501 P)) (ec47247_3900_1_500 P ec47247_3900_1_28 (ec47247_3900_1_64 P) ec47247_3900_1_210 (ec47247_3900_1_830 P)) (ec47247_3900_1_1113 P)))

omit hL in
theorem ec47247_3900_1_1232 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (L : Real), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec47247_3900_1_1078 P L) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale (nat_lit 360) (OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters.X P))) (Nat.mul (nat_lit 360) ec47247_3900_1_611) :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (L : Real) ↦ ec47247_3900_1_1087 P L (OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters.X P) ec47247_3900_1_611 (nat_lit 360) (ec47247_3900_1_1226 P L)

omit hL in
theorem ec47247_3900_1_1234 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (L : Real), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 87042658938466324318609735680) ec47247_3900_1_479 (ec47247_3900_1_1076 P L)) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg (ec47247_3900_1_444 P)) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.neg ec47247_3900_1_479 ec47247_3900_1_247) :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (L : Real) ↦ ec47247_3900_1_1081 P L ec47247_3900_1_247 (ec47247_3900_1_444 P) (ec47247_3900_1_914 P L) (ec47247_3900_1_1225 P L)

omit hL in
theorem ec47247_3900_1_1235 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (L : Real), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 87042658938466324318609735680) ec47247_3900_1_479 (ec47247_3900_1_1076 P L) ec47247_3900_1_247 (ec47247_3900_1_914 P L) :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (L : Real) ↦ ec47247_3900_1_1082 P L ec47247_3900_1_247 (ec47247_3900_1_444 P) (ec47247_3900_1_914 P L) (ec47247_3900_1_1225 P L)

omit hL in
theorem ec47247_3900_1_1236 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (L : Real), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 87042658938466324318609735680) ec47247_3900_1_479 (ec47247_3900_1_1076 P L)) (ec47247_3900_1_444 P) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.pos ec47247_3900_1_479 ec47247_3900_1_247) :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (L : Real) ↦ ec47247_3900_1_1080 P L ec47247_3900_1_247 (ec47247_3900_1_444 P) (ec47247_3900_1_914 P L) (ec47247_3900_1_1225 P L)

omit hL in
theorem ec47247_3900_1_1237 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters), @LT.lt.{0} Real Real.instLT ec47247_3900_1_139 (ec47247_3900_1_99 P) :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) ↦ ec47247_3900_1_150 (ec47247_3900_1_438 P) ec47247_3900_1_600 ec47247_3900_1_139 (ec47247_3900_1_99 P) ec47247_3900_1_205 ec47247_3900_1_262 (ec47247_3900_1_526 P ec47247_3900_1_83 ec47247_3900_1_172 (nat_lit 3519) (ec47247_3900_1_500 P (nat_lit 1) ec47247_3900_1_83 (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.nil (nat_lit 16124)) (ec47247_3900_1_925 P))) (ec47247_3900_1_523 P (ec47247_3900_1_64 P) ec47247_3900_1_203 (nat_lit 256) (ec47247_3900_1_509 P ec47247_3900_1_28 (ec47247_3900_1_64 P) ec47247_3900_1_210 (ec47247_3900_1_830 P))) (nat_lit 0) (@Eq.refl.{1} Bool Bool.true) (ec47247_3900_1_1228 P)

omit hL in
theorem ec47247_3900_1_1242 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec47247_3900_1_634 P) (Nat.add ec47247_3900_1_201 ec47247_3900_1_271) Bool.true :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.ofLT (ec47247_3900_1_634 P) ec47247_3900_1_139 (ec47247_3900_1_99 P) ec47247_3900_1_201 ec47247_3900_1_271 (ec47247_3900_1_637 P ec47247_3900_1_83 ec47247_3900_1_157 (nat_lit 3519) (ec47247_3900_1_628 P (nat_lit 1) ec47247_3900_1_83 (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.nil (nat_lit 4531024)) (ec47247_3900_1_987 P))) (ec47247_3900_1_635 P (ec47247_3900_1_64 P) ec47247_3900_1_249 (nat_lit 256) (ec47247_3900_1_633 P ec47247_3900_1_56 (ec47247_3900_1_64 P) (ec47247_3900_1_463 P) (ec47247_3900_1_624 P))) (ec47247_3900_1_1237 P)

omit hL in
theorem ec47247_3900_1_1243 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (L : Real), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 87042658938466324318609735680) ec47247_3900_1_479 (ec47247_3900_1_1076 P L)) (ec47247_3900_1_322 P) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.pos ec47247_3900_1_479 ec47247_3900_1_220) :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (L : Real) ↦ ec47247_3900_1_1080 P L ec47247_3900_1_220 (ec47247_3900_1_322 P) (ec47247_3900_1_882 P L) (ec47247_3900_1_1235 P L)

omit hL in
theorem ec47247_3900_1_1244 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (L : Real), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 87042658938466324318609735680) ec47247_3900_1_479 (ec47247_3900_1_1076 P L)) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg (ec47247_3900_1_322 P)) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.neg ec47247_3900_1_479 ec47247_3900_1_220) :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (L : Real) ↦ ec47247_3900_1_1081 P L ec47247_3900_1_220 (ec47247_3900_1_322 P) (ec47247_3900_1_882 P L) (ec47247_3900_1_1235 P L)

omit hL in
theorem ec47247_3900_1_1245 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (L : Real), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 87042658938466324318609735680) ec47247_3900_1_479 (ec47247_3900_1_1076 P L) ec47247_3900_1_220 (ec47247_3900_1_882 P L) :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (L : Real) ↦ ec47247_3900_1_1082 P L ec47247_3900_1_220 (ec47247_3900_1_322 P) (ec47247_3900_1_882 P L) (ec47247_3900_1_1235 P L)

omit hL in
theorem ec47247_3900_1_1247 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec47247_3900_1_634 P) (Nat.mul (Nat.succ (nat_lit 299)) ec47247_3900_1_375) Bool.true :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) ↦ ec47247_3900_1_636 P ec47247_3900_1_375 Bool.true (nat_lit 299) (ec47247_3900_1_1242 P)

omit hL in
theorem ec47247_3900_1_1248 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec47247_3900_1_634 P) ec47247_3900_1_396 Bool.false → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec47247_3900_1_634 P) (Nat.add ec47247_3900_1_395 ec47247_3900_1_396) (Bool.or Bool.true Bool.false) :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.sum (ec47247_3900_1_634 P) ec47247_3900_1_395 ec47247_3900_1_396 Bool.true Bool.false (ec47247_3900_1_1247 P)

omit hL in
theorem ec47247_3900_1_1253 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec47247_3900_1_634 P) (Nat.add ec47247_3900_1_395 ec47247_3900_1_396) (Bool.or Bool.true Bool.false) :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) ↦ ec47247_3900_1_1248 P (ec47247_3900_1_636 P ec47247_3900_1_370 Bool.false (nat_lit 255) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.ofEqRev (ec47247_3900_1_634 P) (ec47247_3900_1_103 P) (ec47247_3900_1_333 P) ec47247_3900_1_273 ec47247_3900_1_193 (ec47247_3900_1_637 P (ec47247_3900_1_64 P) ec47247_3900_1_242 (nat_lit 300) (ec47247_3900_1_628 P ec47247_3900_1_56 (ec47247_3900_1_64 P) (ec47247_3900_1_463 P) (ec47247_3900_1_624 P))) (ec47247_3900_1_633 P ec47247_3900_1_36 (ec47247_3900_1_333 P) ec47247_3900_1_204 (ec47247_3900_1_904 P)) (ec47247_3900_1_270 P)))

omit hL in
theorem ec47247_3900_1_1256 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (L : Real), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 87042658938466324318609735680) ec47247_3900_1_479 (ec47247_3900_1_1076 P L) ec47247_3900_1_153 (ec47247_3900_1_779 P L) :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (L : Real) ↦ ec47247_3900_1_1082 P L ec47247_3900_1_153 (ec47247_3900_1_399 P) (ec47247_3900_1_779 P L) (ec47247_3900_1_1245 P L)

omit hL in
theorem ec47247_3900_1_1257 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (L : Real), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 87042658938466324318609735680) ec47247_3900_1_479 (ec47247_3900_1_1076 P L)) (ec47247_3900_1_399 P) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.pos ec47247_3900_1_479 ec47247_3900_1_153) :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (L : Real) ↦ ec47247_3900_1_1080 P L ec47247_3900_1_153 (ec47247_3900_1_399 P) (ec47247_3900_1_779 P L) (ec47247_3900_1_1245 P L)

omit hL in
theorem ec47247_3900_1_1258 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (L : Real), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 87042658938466324318609735680) ec47247_3900_1_479 (ec47247_3900_1_1076 P L)) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg (ec47247_3900_1_399 P)) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.neg ec47247_3900_1_479 ec47247_3900_1_153) :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (L : Real) ↦ ec47247_3900_1_1081 P L ec47247_3900_1_153 (ec47247_3900_1_399 P) (ec47247_3900_1_779 P L) (ec47247_3900_1_1245 P L)

omit hL in
theorem ec47247_3900_1_1259 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters), @LT.lt.{0} Real Real.instLT ec47247_3900_1_136 (ec47247_3900_1_351 P) :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.concludeLT (nat_lit 4531024) ec47247_3900_1_115 (ec47247_3900_1_555 P) (Nat.add ec47247_3900_1_395 ec47247_3900_1_396) ec47247_3900_1_136 (ec47247_3900_1_351 P) (Nat.mul (nat_lit 263925) ec47247_3900_1_161) (Nat.mul (nat_lit 64) ec47247_3900_1_191) (ec47247_3900_1_635 P ec47247_3900_1_83 ec47247_3900_1_161 (nat_lit 263925) (ec47247_3900_1_633 P (nat_lit 1) ec47247_3900_1_83 (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.nil (nat_lit 4531024)) (ec47247_3900_1_987 P))) (ec47247_3900_1_637 P (ec47247_3900_1_333 P) ec47247_3900_1_191 (nat_lit 64) (ec47247_3900_1_628 P ec47247_3900_1_36 (ec47247_3900_1_333 P) ec47247_3900_1_204 (ec47247_3900_1_904 P))) (nat_lit 3) (@Eq.refl.{1} Bool Bool.true) (ec47247_3900_1_1253 P)

omit hL in
theorem ec47247_3900_1_1260 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (L : Real), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 87042658938466324318609735680) ec47247_3900_1_479 (ec47247_3900_1_1076 P L)) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg (ec47247_3900_1_21 L)) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.neg ec47247_3900_1_479 ec47247_3900_1_97) :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (L : Real) ↦ ec47247_3900_1_1081 P L ec47247_3900_1_97 (ec47247_3900_1_21 L) (ec47247_3900_1_742 P L) (ec47247_3900_1_1256 P L)

omit hL in
theorem ec47247_3900_1_1261 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (L : Real), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 87042658938466324318609735680) ec47247_3900_1_479 (ec47247_3900_1_1076 P L) ec47247_3900_1_97 (ec47247_3900_1_742 P L) :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (L : Real) ↦ ec47247_3900_1_1082 P L ec47247_3900_1_97 (ec47247_3900_1_21 L) (ec47247_3900_1_742 P L) (ec47247_3900_1_1256 P L)

omit hL in
theorem ec47247_3900_1_1262 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (L : Real), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 87042658938466324318609735680) ec47247_3900_1_479 (ec47247_3900_1_1076 P L)) (ec47247_3900_1_21 L) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.pos ec47247_3900_1_479 ec47247_3900_1_97) :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (L : Real) ↦ ec47247_3900_1_1080 P L ec47247_3900_1_97 (ec47247_3900_1_21 L) (ec47247_3900_1_742 P L) (ec47247_3900_1_1256 P L)

omit hL in
theorem ec47247_3900_1_1263 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (L : Real), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec47247_3900_1_1078 P L) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale (nat_lit 360) (OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters.X P))) ec47247_3900_1_623 → @Eq.{1} Real (ec47247_3900_1_399 P) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale (nat_lit 360) (OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters.X P))) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec47247_3900_1_1078 P L) (Nat.add ec47247_3900_1_558 ec47247_3900_1_623) Bool.false :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (L : Real) ↦ ec47247_3900_1_1088 P L (ec47247_3900_1_399 P) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale (nat_lit 360) (OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters.X P))) ec47247_3900_1_558 ec47247_3900_1_623 (ec47247_3900_1_1258 P L)

omit hL in
theorem ec47247_3900_1_1266 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (L : Real), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 87042658938466324318609735680) ec47247_3900_1_479 (ec47247_3900_1_1076 P L) ec47247_3900_1_70 (ec47247_3900_1_638 P L) :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (L : Real) ↦ ec47247_3900_1_1082 P L ec47247_3900_1_70 ec47247_3900_1_329 (ec47247_3900_1_638 P L) (ec47247_3900_1_1261 P L)

omit hL in
theorem ec47247_3900_1_1267 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (L : Real), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 87042658938466324318609735680) ec47247_3900_1_479 (ec47247_3900_1_1076 P L)) ec47247_3900_1_329 (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.pos ec47247_3900_1_479 ec47247_3900_1_70) :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (L : Real) ↦ ec47247_3900_1_1080 P L ec47247_3900_1_70 ec47247_3900_1_329 (ec47247_3900_1_638 P L) (ec47247_3900_1_1261 P L)

omit hL in
theorem ec47247_3900_1_1268 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (L : Real), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 87042658938466324318609735680) ec47247_3900_1_479 (ec47247_3900_1_1076 P L)) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg ec47247_3900_1_329) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.neg ec47247_3900_1_479 ec47247_3900_1_70) :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (L : Real) ↦ ec47247_3900_1_1081 P L ec47247_3900_1_70 ec47247_3900_1_329 (ec47247_3900_1_638 P L) (ec47247_3900_1_1261 P L)

omit hL in
theorem ec47247_3900_1_1269 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (L : Real), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec47247_3900_1_1078 P L) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg (ec47247_3900_1_444 P)) ec47247_3900_1_586 → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec47247_3900_1_1078 P L) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.add (ec47247_3900_1_21 L) (ec47247_3900_1_444 P))) (Nat.add ec47247_3900_1_543 ec47247_3900_1_586) :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (L : Real) ↦ ec47247_3900_1_1093 P L (ec47247_3900_1_21 L) (ec47247_3900_1_444 P) ec47247_3900_1_543 ec47247_3900_1_586 (ec47247_3900_1_1260 P L)

omit hL in
theorem ec47247_3900_1_1270 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec47247_3900_1_758 P) (Nat.add ec47247_3900_1_260 ec47247_3900_1_280) Bool.true :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) ↦ ec47247_3900_1_763 P ec47247_3900_1_136 (ec47247_3900_1_351 P) ec47247_3900_1_260 ec47247_3900_1_280 (ec47247_3900_1_769 P ec47247_3900_1_83 ec47247_3900_1_196 (nat_lit 263925) (ec47247_3900_1_757 P (nat_lit 1) ec47247_3900_1_83 (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.nil (nat_lit 10725960)) (ec47247_3900_1_1049 P))) (ec47247_3900_1_762 P (ec47247_3900_1_333 P) ec47247_3900_1_261 (nat_lit 64) (ec47247_3900_1_756 P ec47247_3900_1_6 (ec47247_3900_1_333 P) ec47247_3900_1_216 (ec47247_3900_1_1036 P))) (ec47247_3900_1_1259 P)

omit hL in
theorem ec47247_3900_1_1272 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec47247_3900_1_758 P) (Nat.mul (Nat.succ (nat_lit 9)) ec47247_3900_1_385) Bool.true :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) ↦ ec47247_3900_1_766 P ec47247_3900_1_385 Bool.true (nat_lit 9) (ec47247_3900_1_1270 P)

omit hL in
theorem ec47247_3900_1_1274 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec47247_3900_1_758 P) ec47247_3900_1_287 Bool.true → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec47247_3900_1_758 P) (Nat.add ec47247_3900_1_411 ec47247_3900_1_287) (Bool.or Bool.true Bool.true) :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) ↦ ec47247_3900_1_770 P ec47247_3900_1_411 ec47247_3900_1_287 Bool.true Bool.true (ec47247_3900_1_1272 P)

omit hL in
theorem ec47247_3900_1_1277 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (L : Real), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 87042658938466324318609735680) ec47247_3900_1_479 (ec47247_3900_1_1076 P L)) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg (ec47247_3900_1_507 P L)) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.neg ec47247_3900_1_479 ec47247_3900_1_31) :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (L : Real) ↦ ec47247_3900_1_1081 P L ec47247_3900_1_31 (ec47247_3900_1_507 P L) ec47247_3900_1_192 (ec47247_3900_1_1266 P L)

omit hL in
theorem ec47247_3900_1_1278 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (L : Real), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 87042658938466324318609735680) ec47247_3900_1_479 (ec47247_3900_1_1076 P L)) (ec47247_3900_1_507 P L) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.pos ec47247_3900_1_479 ec47247_3900_1_31) :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (L : Real) ↦ ec47247_3900_1_1080 P L ec47247_3900_1_31 (ec47247_3900_1_507 P L) ec47247_3900_1_192 (ec47247_3900_1_1266 P L)

omit hL in
theorem ec47247_3900_1_1279 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (L : Real), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 87042658938466324318609735680) ec47247_3900_1_479 (ec47247_3900_1_1076 P L) ec47247_3900_1_31 ec47247_3900_1_192 :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (L : Real) ↦ ec47247_3900_1_1082 P L ec47247_3900_1_31 (ec47247_3900_1_507 P L) ec47247_3900_1_192 (ec47247_3900_1_1266 P L)

omit hL in
theorem ec47247_3900_1_1280 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (L : Real), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec47247_3900_1_1078 P L) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale (nat_lit 100) ec47247_3900_1_329)) (Nat.mul (nat_lit 100) ec47247_3900_1_535) :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (L : Real) ↦ ec47247_3900_1_1087 P L ec47247_3900_1_329 ec47247_3900_1_535 (nat_lit 100) (ec47247_3900_1_1268 P L)

omit hL in
theorem ec47247_3900_1_1285 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec47247_3900_1_758 P) (Nat.add ec47247_3900_1_411 ec47247_3900_1_287) (Bool.or Bool.true Bool.true) :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) ↦ ec47247_3900_1_1274 P (ec47247_3900_1_766 P ec47247_3900_1_258 Bool.true (nat_lit 2610577) (ec47247_3900_1_763 P OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.zero ec47247_3900_1_83 (nat_lit 0) ec47247_3900_1_207 (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.zeroM (ec47247_3900_1_758 P)) (ec47247_3900_1_1061 P) OAI.NumberTheory.Transcendence.Arith.Scl.Rules.one_rule))

omit hL in
theorem ec47247_3900_1_1286 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (L : Real), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 87042658938466324318609735680) ec47247_3900_1_479 (ec47247_3900_1_1076 P L)) ec47247_3900_1_83 (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.pos ec47247_3900_1_479 (nat_lit 1)) :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (L : Real) ↦ ec47247_3900_1_1080 P L (nat_lit 1) ec47247_3900_1_83 (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.nil (nat_lit 87042658938466324318609735680)) (ec47247_3900_1_1279 P L)

omit hL in
theorem ec47247_3900_1_1287 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (L : Real), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 87042658938466324318609735680) ec47247_3900_1_479 (ec47247_3900_1_1076 P L)) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg ec47247_3900_1_83) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.neg ec47247_3900_1_479 (nat_lit 1)) :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (L : Real) ↦ ec47247_3900_1_1081 P L (nat_lit 1) ec47247_3900_1_83 (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.nil (nat_lit 87042658938466324318609735680)) (ec47247_3900_1_1279 P L)

omit hL in
theorem ec47247_3900_1_1293 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (L : Real), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec47247_3900_1_1078 P L) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale (nat_lit 18446744073709551616) ec47247_3900_1_83)) (Nat.mul (nat_lit 18446744073709551616) ec47247_3900_1_497) :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (L : Real) ↦ ec47247_3900_1_1087 P L ec47247_3900_1_83 ec47247_3900_1_497 (nat_lit 18446744073709551616) (ec47247_3900_1_1287 P L)

omit hL in
theorem ec47247_3900_1_1312 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec47247_3900_1_758 P) (Nat.add ec47247_3900_1_614 ec47247_3900_1_553) (Bool.or Bool.true Bool.true) :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) ↦ ec47247_3900_1_770 P ec47247_3900_1_614 ec47247_3900_1_553 Bool.true Bool.true (ec47247_3900_1_770 P ec47247_3900_1_321 ec47247_3900_1_451 Bool.false Bool.true (ec47247_3900_1_766 P ec47247_3900_1_300 Bool.false (nat_lit 639) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.ofLE (ec47247_3900_1_758 P) ec47247_3900_1_138 OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.zero ec47247_3900_1_279 (nat_lit 0) (ec47247_3900_1_757 P ec47247_3900_1_57 ec47247_3900_1_138 (ec47247_3900_1_462 P) (ec47247_3900_1_993 P)) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.zeroP (ec47247_3900_1_758 P)) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.eqLe ec47247_3900_1_138 OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.zero (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.log_one_rule Bool.false)))) (ec47247_3900_1_766 P ec47247_3900_1_424 Bool.true (nat_lit 4095) (ec47247_3900_1_763 P ec47247_3900_1_344 ec47247_3900_1_143 ec47247_3900_1_308 ec47247_3900_1_246 (ec47247_3900_1_769 P ec47247_3900_1_329 ec47247_3900_1_295 (nat_lit 10) (ec47247_3900_1_757 P ec47247_3900_1_100 ec47247_3900_1_329 (ec47247_3900_1_573 P) (ec47247_3900_1_755 P))) (ec47247_3900_1_762 P ec47247_3900_1_83 ec47247_3900_1_207 (nat_lit 7) (ec47247_3900_1_1061 P)) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.concludeLT (nat_lit 680) ec47247_3900_1_66 ec47247_3900_1_453 (Nat.add ec47247_3900_1_198 ec47247_3900_1_147) ec47247_3900_1_344 ec47247_3900_1_143 (Nat.mul (nat_lit 10) ec47247_3900_1_173) (Nat.mul (nat_lit 7) ec47247_3900_1_116) (ec47247_3900_1_519 ec47247_3900_1_329 ec47247_3900_1_173 (nat_lit 10) (ec47247_3900_1_512 ec47247_3900_1_30 ec47247_3900_1_329 ec47247_3900_1_224 ec47247_3900_1_510)) (ec47247_3900_1_525 ec47247_3900_1_83 ec47247_3900_1_116 (nat_lit 7) (ec47247_3900_1_502 (nat_lit 1) ec47247_3900_1_83 (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.nil (nat_lit 680)) ec47247_3900_1_838)) (nat_lit 9) (@Eq.refl.{1} Bool Bool.true) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.ofLT ec47247_3900_1_506 ec47247_3900_1_347 ec47247_3900_1_137 ec47247_3900_1_198 ec47247_3900_1_147 (ec47247_3900_1_525 ec47247_3900_1_329 ec47247_3900_1_156 (nat_lit 100) (ec47247_3900_1_502 ec47247_3900_1_30 ec47247_3900_1_329 ec47247_3900_1_224 ec47247_3900_1_510)) (ec47247_3900_1_519 ec47247_3900_1_83 ec47247_3900_1_119 (nat_lit 70) (ec47247_3900_1_512 (nat_lit 1) ec47247_3900_1_83 (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.nil (nat_lit 680)) ec47247_3900_1_838)) OAI.NumberTheory.Transcendence.Arith.Scl.Rules.log_two_false.2))))) (ec47247_3900_1_1285 P)

omit hL in
theorem ec47247_3900_1_1318 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters), @LT.lt.{0} Real Real.instLT ec47247_3900_1_408 (ec47247_3900_1_333 P) :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.concludeLT (nat_lit 10725960) ec47247_3900_1_165 (ec47247_3900_1_735 P) (Nat.add ec47247_3900_1_614 ec47247_3900_1_553) ec47247_3900_1_408 (ec47247_3900_1_333 P) (Nat.add ec47247_3900_1_276 ec47247_3900_1_304) (ec47247_3900_1_185 ec47247_3900_1_6) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.addP (ec47247_3900_1_758 P) ec47247_3900_1_138 ec47247_3900_1_341 ec47247_3900_1_276 ec47247_3900_1_304 (ec47247_3900_1_756 P ec47247_3900_1_57 ec47247_3900_1_138 (ec47247_3900_1_462 P) (ec47247_3900_1_993 P)) (ec47247_3900_1_762 P ec47247_3900_1_329 ec47247_3900_1_290 (nat_lit 64) (ec47247_3900_1_756 P ec47247_3900_1_100 ec47247_3900_1_329 (ec47247_3900_1_573 P) (ec47247_3900_1_755 P)))) (ec47247_3900_1_757 P ec47247_3900_1_6 (ec47247_3900_1_333 P) ec47247_3900_1_216 (ec47247_3900_1_1036 P)) (nat_lit 639) (@Eq.refl.{1} Bool Bool.true) (ec47247_3900_1_1312 P)

omit hL in
theorem ec47247_3900_1_1325 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters), OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.le (ec47247_3900_1_322 P) ec47247_3900_1_129 → False :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.revLe (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.le (ec47247_3900_1_322 P) ec47247_3900_1_129) (ec47247_3900_1_333 P) ec47247_3900_1_408 (ec47247_3900_1_50 (nat_lit 64) (ec47247_3900_1_322 P) ec47247_3900_1_83 (ec47247_3900_1_1114 P)) (ec47247_3900_1_1318 P)

omit hL in
theorem ec47247_3900_1_1326 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters), @LT.lt.{0} Real Real.instLT ec47247_3900_1_129 (ec47247_3900_1_322 P) :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.notLe (ec47247_3900_1_322 P) ec47247_3900_1_129 (ec47247_3900_1_1325 P)

omit hL in
theorem ec47247_3900_1_1361 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (L : Real), @Eq.{1} Real (ec47247_3900_1_399 P) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale (nat_lit 360) (OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters.X P))) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec47247_3900_1_1078 P L) (Nat.add ec47247_3900_1_558 ec47247_3900_1_623) Bool.false :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (L : Real) ↦ ec47247_3900_1_1263 P L (ec47247_3900_1_1232 P L)

omit hL in
theorem ec47247_3900_1_1365 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (L : Real), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec47247_3900_1_1078 P L) (Nat.add ec47247_3900_1_558 ec47247_3900_1_623) Bool.false :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (L : Real) ↦ ec47247_3900_1_1361 P L (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.Scale.linear (ec47247_3900_1_399 P) (OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters.X P) Bool.true (nat_lit 360) (nat_lit 0) (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.Scale.left ec47247_3900_1_336 (OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters.X P) Bool.true (nat_lit 360) (nat_lit 1) (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.Scale.negate ec47247_3900_1_302 Bool.false (nat_lit 360) (nat_lit 1) (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.Scale.nat (nat_lit 360)))))

omit hL in
theorem ec47247_3900_1_1367 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (L : Real), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec47247_3900_1_1078 P L) (Nat.mul (Nat.succ (nat_lit 19660799)) ec47247_3900_1_808) Bool.false :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (L : Real) ↦ ec47247_3900_1_1086 P L ec47247_3900_1_808 Bool.false (nat_lit 19660799) (ec47247_3900_1_1365 P L)

omit hL in
theorem ec47247_3900_1_1368 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (L : Real), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec47247_3900_1_1078 P L) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.add (ec47247_3900_1_21 L) (ec47247_3900_1_444 P))) (Nat.add ec47247_3900_1_543 ec47247_3900_1_586) :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (L : Real) ↦ ec47247_3900_1_1269 P L (ec47247_3900_1_1234 P L)

omit hL in
theorem ec47247_3900_1_1694 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (L : Real) (r : OAI.NumberTheory.ABC.Decoder.Root (OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters.s P)), And (@LT.lt.{0} Real Real.instLT (@OfNat.ofNat.{0} Real (nat_lit 0) (@Zero.toOfNat0.{0} Real Real.instZero)) (ec47247_3900_1_1689 P r) → @LT.lt.{0} Real Real.instLT (@OfNat.ofNat.{0} Real (nat_lit 0) (@Zero.toOfNat0.{0} Real Real.instZero)) L → @LT.lt.{0} Real Real.instLT (@OfNat.ofNat.{0} Real (nat_lit 0) (@Zero.toOfNat0.{0} Real Real.instZero)) (@HMul.hMul.{0, 0, 0} Real Real Real (@instHMul.{0} Real Real.instMul) (ec47247_3900_1_1689 P r) L)) (And (@LT.lt.{0} Real Real.instLT (@OfNat.ofNat.{0} Real (nat_lit 0) (@Zero.toOfNat0.{0} Real Real.instZero)) (ec47247_3900_1_1689 P r) → @LT.lt.{0} Real Real.instLT L (@OfNat.ofNat.{0} Real (nat_lit 0) (@Zero.toOfNat0.{0} Real Real.instZero)) → @LT.lt.{0} Real Real.instLT (@HMul.hMul.{0, 0, 0} Real Real Real (@instHMul.{0} Real Real.instMul) (ec47247_3900_1_1689 P r) L) (@OfNat.ofNat.{0} Real (nat_lit 0) (@Zero.toOfNat0.{0} Real Real.instZero))) (And (@LT.lt.{0} Real Real.instLT (ec47247_3900_1_1689 P r) (@OfNat.ofNat.{0} Real (nat_lit 0) (@Zero.toOfNat0.{0} Real Real.instZero)) → @LT.lt.{0} Real Real.instLT (@OfNat.ofNat.{0} Real (nat_lit 0) (@Zero.toOfNat0.{0} Real Real.instZero)) L → @LT.lt.{0} Real Real.instLT (@HMul.hMul.{0, 0, 0} Real Real Real (@instHMul.{0} Real Real.instMul) (ec47247_3900_1_1689 P r) L) (@OfNat.ofNat.{0} Real (nat_lit 0) (@Zero.toOfNat0.{0} Real Real.instZero))) (And (@LT.lt.{0} Real Real.instLT (ec47247_3900_1_1689 P r) (@OfNat.ofNat.{0} Real (nat_lit 0) (@Zero.toOfNat0.{0} Real Real.instZero)) → @LT.lt.{0} Real Real.instLT L (@OfNat.ofNat.{0} Real (nat_lit 0) (@Zero.toOfNat0.{0} Real Real.instZero)) → @LT.lt.{0} Real Real.instLT (@OfNat.ofNat.{0} Real (nat_lit 0) (@Zero.toOfNat0.{0} Real Real.instZero)) (@HMul.hMul.{0, 0, 0} Real Real Real (@instHMul.{0} Real Real.instMul) (ec47247_3900_1_1689 P r) L)) (And (@LE.le.{0} Real Real.instLE (@OfNat.ofNat.{0} Real (nat_lit 0) (@Zero.toOfNat0.{0} Real Real.instZero)) (ec47247_3900_1_1689 P r) → @LE.le.{0} Real Real.instLE (@OfNat.ofNat.{0} Real (nat_lit 0) (@Zero.toOfNat0.{0} Real Real.instZero)) L → @LE.le.{0} Real Real.instLE (@OfNat.ofNat.{0} Real (nat_lit 0) (@Zero.toOfNat0.{0} Real Real.instZero)) (@HMul.hMul.{0, 0, 0} Real Real Real (@instHMul.{0} Real Real.instMul) (ec47247_3900_1_1689 P r) L)) (And (@LE.le.{0} Real Real.instLE (@OfNat.ofNat.{0} Real (nat_lit 0) (@Zero.toOfNat0.{0} Real Real.instZero)) (ec47247_3900_1_1689 P r) → @LE.le.{0} Real Real.instLE L (@OfNat.ofNat.{0} Real (nat_lit 0) (@Zero.toOfNat0.{0} Real Real.instZero)) → @LE.le.{0} Real Real.instLE (@HMul.hMul.{0, 0, 0} Real Real Real (@instHMul.{0} Real Real.instMul) (ec47247_3900_1_1689 P r) L) (@OfNat.ofNat.{0} Real (nat_lit 0) (@Zero.toOfNat0.{0} Real Real.instZero))) (And (@LE.le.{0} Real Real.instLE (ec47247_3900_1_1689 P r) (@OfNat.ofNat.{0} Real (nat_lit 0) (@Zero.toOfNat0.{0} Real Real.instZero)) → @LE.le.{0} Real Real.instLE (@OfNat.ofNat.{0} Real (nat_lit 0) (@Zero.toOfNat0.{0} Real Real.instZero)) L → @LE.le.{0} Real Real.instLE (@HMul.hMul.{0, 0, 0} Real Real Real (@instHMul.{0} Real Real.instMul) (ec47247_3900_1_1689 P r) L) (@OfNat.ofNat.{0} Real (nat_lit 0) (@Zero.toOfNat0.{0} Real Real.instZero))) (And (@LE.le.{0} Real Real.instLE (ec47247_3900_1_1689 P r) (@OfNat.ofNat.{0} Real (nat_lit 0) (@Zero.toOfNat0.{0} Real Real.instZero)) → @LE.le.{0} Real Real.instLE L (@OfNat.ofNat.{0} Real (nat_lit 0) (@Zero.toOfNat0.{0} Real Real.instZero)) → @LE.le.{0} Real Real.instLE (@OfNat.ofNat.{0} Real (nat_lit 0) (@Zero.toOfNat0.{0} Real Real.instZero)) (@HMul.hMul.{0, 0, 0} Real Real Real (@instHMul.{0} Real Real.instMul) (ec47247_3900_1_1689 P r) L)) (And (@LE.le.{0} Real Real.instLE (@OfNat.ofNat.{0} Real (nat_lit 0) (@Zero.toOfNat0.{0} Real Real.instZero)) (ec47247_3900_1_1689 P r) → @LE.le.{0} Real Real.instLE (ec47247_3900_1_1689 P r) (@OfNat.ofNat.{0} Real (nat_lit 0) (@Zero.toOfNat0.{0} Real Real.instZero)) → @Eq.{1} Real (@HMul.hMul.{0, 0, 0} Real Real Real (@instHMul.{0} Real Real.instMul) (ec47247_3900_1_1689 P r) L) (@OfNat.ofNat.{0} Real (nat_lit 0) (@Zero.toOfNat0.{0} Real Real.instZero))) (And (@LE.le.{0} Real Real.instLE (@OfNat.ofNat.{0} Real (nat_lit 0) (@Zero.toOfNat0.{0} Real Real.instZero)) L → @LE.le.{0} Real Real.instLE L (@OfNat.ofNat.{0} Real (nat_lit 0) (@Zero.toOfNat0.{0} Real Real.instZero)) → @Eq.{1} Real (@HMul.hMul.{0, 0, 0} Real Real Real (@instHMul.{0} Real Real.instMul) (ec47247_3900_1_1689 P r) L) (@OfNat.ofNat.{0} Real (nat_lit 0) (@Zero.toOfNat0.{0} Real Real.instZero))) (And (@LT.lt.{0} Real Real.instLT (@OfNat.ofNat.{0} Real (nat_lit 0) (@Zero.toOfNat0.{0} Real Real.instZero)) (@HMul.hMul.{0, 0, 0} Real Real Real (@instHMul.{0} Real Real.instMul) (ec47247_3900_1_1689 P r) L) → @Eq.{1} Real (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.false (@HMul.hMul.{0, 0, 0} Real Real Real (@instHMul.{0} Real Real.instMul) (ec47247_3900_1_1689 P r) L)) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.add (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.false (ec47247_3900_1_1689 P r)) (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.false L))) (@LT.lt.{0} Real Real.instLT (@HMul.hMul.{0, 0, 0} Real Real Real (@instHMul.{0} Real Real.instMul) (ec47247_3900_1_1689 P r) L) (@OfNat.ofNat.{0} Real (nat_lit 0) (@Zero.toOfNat0.{0} Real Real.instZero)) → @Eq.{1} Real (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.false (@HMul.hMul.{0, 0, 0} Real Real Real (@instHMul.{0} Real Real.instMul) (ec47247_3900_1_1689 P r) L)) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.add (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.false (ec47247_3900_1_1689 P r)) (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.false L))))))))))))) :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (L : Real) (r : OAI.NumberTheory.ABC.Decoder.Root (OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters.s P)) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Rules.mul_rules Bool.false (ec47247_3900_1_1689 P r) L

omit hL in
theorem ec47247_3900_1_1697 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (r : OAI.NumberTheory.ABC.Decoder.Root (OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters.s P)), @LE.le.{0} Real Real.instLE (@Nat.cast.{0} Real Real.instNatCast ec47247_3900_1_72) (@Nat.cast.{0} Real Real.instNatCast (ec47247_3900_1_1687 P r)) :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (r : OAI.NumberTheory.ABC.Decoder.Root (OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters.s P)) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Asym.natLe ec47247_3900_1_72 (ec47247_3900_1_1687 P r) (@OAI.NumberTheory.ABC.Decoder.Root.step_pos (OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters.s P) r)

omit hL in
theorem ec47247_3900_1_1704 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (L : Real), @LE.le.{0} Real Real.instLE (OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.span P (@OfNat.ofNat.{0} Real (nat_lit 300) (@instOfNatAtLeastTwo.{0} Real (nat_lit 300) Real.instNatCast (@Nat.instAtLeastTwoHAddOfNat (@OfNat.ofNat.{0} Nat (nat_lit 299) (instOfNatNat (nat_lit 299))) (@Nat.instNeZeroSucc (@OfNat.ofNat.{0} Nat (nat_lit 298) (instOfNatNat (nat_lit 298)))))))) L → ∀ (r : OAI.NumberTheory.ABC.Decoder.Root (OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters.s P)), @LT.lt.{0} Real Real.instLT (@OfNat.ofNat.{0} Real (nat_lit 0) (@Zero.toOfNat0.{0} Real Real.instZero)) (@HMul.hMul.{0, 0, 0} Real Real Real (@instHMul.{0} Real Real.instMul) (ec47247_3900_1_1689 P r) L) :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (L : Real) (hL : @LE.le.{0} Real Real.instLE (OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.span P (@OfNat.ofNat.{0} Real (nat_lit 300) (@instOfNatAtLeastTwo.{0} Real (nat_lit 300) Real.instNatCast (@Nat.instAtLeastTwoHAddOfNat (@OfNat.ofNat.{0} Nat (nat_lit 299) (instOfNatNat (nat_lit 299))) (@Nat.instNeZeroSucc (@OfNat.ofNat.{0} Nat (nat_lit 298) (instOfNatNat (nat_lit 298)))))))) L) (r : OAI.NumberTheory.ABC.Decoder.Root (OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters.s P)) ↦ (ec47247_3900_1_1694 P L r).1 (OAI.NumberTheory.Transcendence.Arith.Scl.chainSW OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.zero ec47247_3900_1_130 (ec47247_3900_1_1689 P r) ec47247_3900_1_596 (ec47247_3900_1_1697 P r)) (ec47247_3900_1_921 P L hL)

omit hL in
theorem ec47247_3900_1_1707 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (L : Real) (r : OAI.NumberTheory.ABC.Decoder.Root (OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters.s P)) (d : Nat) (x : Real) (t : OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 24) d), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 24) ec47247_3900_1_206 (ec47247_3900_1_1705 P L r) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 24) d) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 24) d x t) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 24) ec47247_3900_1_206 (ec47247_3900_1_1705 P L r)) x (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.pos ec47247_3900_1_206 d) :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (L : Real) (r : OAI.NumberTheory.ABC.Decoder.Root (OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters.s P)) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.atomP (nat_lit 24) ec47247_3900_1_206 (ec47247_3900_1_1705 P L r)

omit hL in
theorem ec47247_3900_1_1708 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (L : Real) (r : OAI.NumberTheory.ABC.Decoder.Root (OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters.s P)), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 24) ec47247_3900_1_206 (ec47247_3900_1_1705 P L r) ec47247_3900_1_206 (ec47247_3900_1_1705 P L r) :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (L : Real) (r : OAI.NumberTheory.ABC.Decoder.Root (OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters.s P)) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.full (nat_lit 24) ec47247_3900_1_206 (ec47247_3900_1_1705 P L r)

omit hL in
theorem ec47247_3900_1_1709 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (L : Real) (r : OAI.NumberTheory.ABC.Decoder.Root (OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters.s P)) (d : Nat) (x : Real) (t : OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 24) d), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 24) ec47247_3900_1_206 (ec47247_3900_1_1705 P L r) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 24) d) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 24) d x t) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 24) ec47247_3900_1_206 (ec47247_3900_1_1705 P L r)) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg x) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.neg ec47247_3900_1_206 d) :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (L : Real) (r : OAI.NumberTheory.ABC.Decoder.Root (OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters.s P)) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.atomM (nat_lit 24) ec47247_3900_1_206 (ec47247_3900_1_1705 P L r)

omit hL in
theorem ec47247_3900_1_1711 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (L : Real) (r : OAI.NumberTheory.ABC.Decoder.Root (OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters.s P)) (d : Nat) (x : Real) (t : OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 24) d), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 24) ec47247_3900_1_206 (ec47247_3900_1_1705 P L r) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 24) d) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 24) d x t) → @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 24) ec47247_3900_1_206 (ec47247_3900_1_1705 P L r) d t :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (L : Real) (r : OAI.NumberTheory.ABC.Decoder.Root (OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters.s P)) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.tail (nat_lit 24) ec47247_3900_1_206 (ec47247_3900_1_1705 P L r)

omit hL in
theorem ec47247_3900_1_1712 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (L : Real) (r : OAI.NumberTheory.ABC.Decoder.Root (OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters.s P)) (x y : Real) (k l : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec47247_3900_1_1710 P L r) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg x) k → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec47247_3900_1_1710 P L r) y l → @LT.lt.{0} Real Real.instLT x y → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec47247_3900_1_1710 P L r) (Nat.add k l) Bool.true :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (L : Real) (r : OAI.NumberTheory.ABC.Decoder.Root (OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters.s P)) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.ofLT (ec47247_3900_1_1710 P L r)

omit hL in
theorem ec47247_3900_1_1713 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (L : Real) (r : OAI.NumberTheory.ABC.Decoder.Root (OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters.s P)) (k l : Nat) (s t : Bool), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec47247_3900_1_1710 P L r) k s → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec47247_3900_1_1710 P L r) l t → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec47247_3900_1_1710 P L r) (Nat.add k l) (Bool.or s t) :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (L : Real) (r : OAI.NumberTheory.ABC.Decoder.Root (OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters.s P)) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.sum (ec47247_3900_1_1710 P L r)

omit hL in
theorem ec47247_3900_1_1714 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (L : Real) (r : OAI.NumberTheory.ABC.Decoder.Root (OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters.s P)) (x y : Real) (k l : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec47247_3900_1_1710 P L r) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg x) k → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec47247_3900_1_1710 P L r) y l → @Eq.{1} Real y x → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec47247_3900_1_1710 P L r) (Nat.add k l) Bool.false :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (L : Real) (r : OAI.NumberTheory.ABC.Decoder.Root (OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters.s P)) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.ofEqRev (ec47247_3900_1_1710 P L r)

omit hL in
theorem ec47247_3900_1_1725 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (L : Real) (r : OAI.NumberTheory.ABC.Decoder.Root (OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters.s P)) (d : Nat) (x : Real) (t : OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 1690828) d), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 1690828) ec47247_3900_1_441 (ec47247_3900_1_1724 P L r) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 1690828) d) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 1690828) d x t) → @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 1690828) ec47247_3900_1_441 (ec47247_3900_1_1724 P L r) d t :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (L : Real) (r : OAI.NumberTheory.ABC.Decoder.Root (OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters.s P)) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.tail (nat_lit 1690828) ec47247_3900_1_441 (ec47247_3900_1_1724 P L r)

omit hL in
theorem ec47247_3900_1_1726 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (L : Real) (r : OAI.NumberTheory.ABC.Decoder.Root (OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters.s P)), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 1690828) ec47247_3900_1_441 (ec47247_3900_1_1724 P L r) ec47247_3900_1_441 (ec47247_3900_1_1724 P L r) :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (L : Real) (r : OAI.NumberTheory.ABC.Decoder.Root (OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters.s P)) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.full (nat_lit 1690828) ec47247_3900_1_441 (ec47247_3900_1_1724 P L r)

omit hL in
theorem ec47247_3900_1_1728 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (L : Real) (r : OAI.NumberTheory.ABC.Decoder.Root (OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters.s P)) (d : Nat) (x : Real) (t : OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 1690828) d), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 1690828) ec47247_3900_1_441 (ec47247_3900_1_1724 P L r) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 1690828) d) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 1690828) d x t) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 1690828) ec47247_3900_1_441 (ec47247_3900_1_1724 P L r)) x (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.pos ec47247_3900_1_441 d) :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (L : Real) (r : OAI.NumberTheory.ABC.Decoder.Root (OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters.s P)) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.atomP (nat_lit 1690828) ec47247_3900_1_441 (ec47247_3900_1_1724 P L r)

omit hL in
theorem ec47247_3900_1_1729 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (L : Real) (r : OAI.NumberTheory.ABC.Decoder.Root (OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters.s P)) (d : Nat) (x : Real) (t : OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 1690828) d), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 1690828) ec47247_3900_1_441 (ec47247_3900_1_1724 P L r) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 1690828) d) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 1690828) d x t) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 1690828) ec47247_3900_1_441 (ec47247_3900_1_1724 P L r)) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg x) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.neg ec47247_3900_1_441 d) :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (L : Real) (r : OAI.NumberTheory.ABC.Decoder.Root (OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters.s P)) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.atomM (nat_lit 1690828) ec47247_3900_1_441 (ec47247_3900_1_1724 P L r)

omit hL in
theorem ec47247_3900_1_1730 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (L : Real) (r : OAI.NumberTheory.ABC.Decoder.Root (OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters.s P)) (k : Nat) (s : Bool) (n : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec47247_3900_1_1727 P L r) k s → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec47247_3900_1_1727 P L r) (Nat.mul (Nat.succ n) k) s :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (L : Real) (r : OAI.NumberTheory.ABC.Decoder.Root (OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters.s P)) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.mul (ec47247_3900_1_1727 P L r)

omit hL in
theorem ec47247_3900_1_1731 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (L : Real) (r : OAI.NumberTheory.ABC.Decoder.Root (OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters.s P)) (x y : Real) (k l : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec47247_3900_1_1727 P L r) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg x) k → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec47247_3900_1_1727 P L r) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg y) l → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec47247_3900_1_1727 P L r) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.add x y)) (Nat.add k l) :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (L : Real) (r : OAI.NumberTheory.ABC.Decoder.Root (OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters.s P)) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.addM (ec47247_3900_1_1727 P L r)

omit hL in
theorem ec47247_3900_1_1732 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (L : Real) (r : OAI.NumberTheory.ABC.Decoder.Root (OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters.s P)) (x y : Real) (k l : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec47247_3900_1_1727 P L r) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg x) k → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec47247_3900_1_1727 P L r) y l → @LT.lt.{0} Real Real.instLT x y → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec47247_3900_1_1727 P L r) (Nat.add k l) Bool.true :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (L : Real) (r : OAI.NumberTheory.ABC.Decoder.Root (OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters.s P)) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.ofLT (ec47247_3900_1_1727 P L r)

omit hL in
theorem ec47247_3900_1_1733 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (L : Real) (r : OAI.NumberTheory.ABC.Decoder.Root (OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters.s P)), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec47247_3900_1_1727 P L r) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.zero) (@OfNat.ofNat.{0} Nat (nat_lit 0) (instOfNatNat (nat_lit 0))) :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (L : Real) (r : OAI.NumberTheory.ABC.Decoder.Root (OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters.s P)) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.zeroM (ec47247_3900_1_1727 P L r)

omit hL in
theorem ec47247_3900_1_1734 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (L : Real) (r : OAI.NumberTheory.ABC.Decoder.Root (OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters.s P)) (x y : Real) (k l : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec47247_3900_1_1727 P L r) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg x) k → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec47247_3900_1_1727 P L r) y l → @LE.le.{0} Real Real.instLE x y → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec47247_3900_1_1727 P L r) (Nat.add k l) Bool.false :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (L : Real) (r : OAI.NumberTheory.ABC.Decoder.Root (OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters.s P)) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.ofLE (ec47247_3900_1_1727 P L r)

omit hL in
theorem ec47247_3900_1_1735 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (L : Real) (r : OAI.NumberTheory.ABC.Decoder.Root (OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters.s P)) (x y : Real) (k l : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec47247_3900_1_1727 P L r) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg x) k → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec47247_3900_1_1727 P L r) y l → @Eq.{1} Real y x → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec47247_3900_1_1727 P L r) (Nat.add k l) Bool.false :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (L : Real) (r : OAI.NumberTheory.ABC.Decoder.Root (OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters.s P)) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.ofEqRev (ec47247_3900_1_1727 P L r)

omit hL in
theorem ec47247_3900_1_1736 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (L : Real) (r : OAI.NumberTheory.ABC.Decoder.Root (OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters.s P)) (k l : Nat) (s t : Bool), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec47247_3900_1_1727 P L r) k s → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec47247_3900_1_1727 P L r) l t → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec47247_3900_1_1727 P L r) (Nat.add k l) (Bool.or s t) :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (L : Real) (r : OAI.NumberTheory.ABC.Decoder.Root (OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters.s P)) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.sum (ec47247_3900_1_1727 P L r)

omit hL in
theorem ec47247_3900_1_1737 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (L : Real) (r : OAI.NumberTheory.ABC.Decoder.Root (OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters.s P)) (x y : Real) (k l : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec47247_3900_1_1727 P L r) x k → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec47247_3900_1_1727 P L r) y l → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec47247_3900_1_1727 P L r) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.add x y) (Nat.add k l) :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (L : Real) (r : OAI.NumberTheory.ABC.Decoder.Root (OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters.s P)) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.addP (ec47247_3900_1_1727 P L r)

omit hL in
theorem ec47247_3900_1_1738 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (L : Real) (r : OAI.NumberTheory.ABC.Decoder.Root (OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters.s P)) (x : Real) (k n : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec47247_3900_1_1727 P L r) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg x) k → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec47247_3900_1_1727 P L r) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale n x)) (Nat.mul n k) :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (L : Real) (r : OAI.NumberTheory.ABC.Decoder.Root (OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters.s P)) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.scaleM (ec47247_3900_1_1727 P L r)

omit hL in
theorem ec47247_3900_1_1739 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (L : Real) (r : OAI.NumberTheory.ABC.Decoder.Root (OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters.s P)) (x : Real) (k n : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec47247_3900_1_1727 P L r) x k → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec47247_3900_1_1727 P L r) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale n x) (Nat.mul n k) :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (L : Real) (r : OAI.NumberTheory.ABC.Decoder.Root (OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters.s P)) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.scaleP (ec47247_3900_1_1727 P L r)

omit hL in
theorem ec47247_3900_1_1740 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (L : Real) (r : OAI.NumberTheory.ABC.Decoder.Root (OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters.s P)) (x y : Real) (k l : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec47247_3900_1_1727 P L r) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg x) k → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec47247_3900_1_1727 P L r) y l → @Eq.{1} Real x y → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec47247_3900_1_1727 P L r) (Nat.add k l) Bool.false :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (L : Real) (r : OAI.NumberTheory.ABC.Decoder.Root (OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters.s P)) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.ofEq (ec47247_3900_1_1727 P L r)

omit hL in
theorem ec47247_3900_1_1741 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (L : Real) (r : OAI.NumberTheory.ABC.Decoder.Root (OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters.s P)) (n : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec47247_3900_1_1727 P L r) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg ec47247_3900_1_44) ec47247_3900_1_626 → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec47247_3900_1_1727 P L r) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale n ec47247_3900_1_44)) (Nat.mul n ec47247_3900_1_626) :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (L : Real) (r : OAI.NumberTheory.ABC.Decoder.Root (OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters.s P)) ↦ ec47247_3900_1_1738 P L r ec47247_3900_1_44 ec47247_3900_1_626

omit hL in
theorem ec47247_3900_1_1742 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (L : Real) (r : OAI.NumberTheory.ABC.Decoder.Root (OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters.s P)) (n : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec47247_3900_1_1727 P L r) ec47247_3900_1_329 ec47247_3900_1_532 → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec47247_3900_1_1727 P L r) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale n ec47247_3900_1_329) (Nat.mul n ec47247_3900_1_532) :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (L : Real) (r : OAI.NumberTheory.ABC.Decoder.Root (OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters.s P)) ↦ ec47247_3900_1_1739 P L r ec47247_3900_1_329 ec47247_3900_1_532

omit hL in
theorem ec47247_3900_1_1743 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (L : Real) (r : OAI.NumberTheory.ABC.Decoder.Root (OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters.s P)), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 24) ec47247_3900_1_206 (ec47247_3900_1_1705 P L r) ec47247_3900_1_168 (ec47247_3900_1_1701 P L r) :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (L : Real) (r : OAI.NumberTheory.ABC.Decoder.Root (OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters.s P)) ↦ ec47247_3900_1_1711 P L r ec47247_3900_1_168 (ec47247_3900_1_1696 P L r) (ec47247_3900_1_1701 P L r) (ec47247_3900_1_1708 P L r)

omit hL in
theorem ec47247_3900_1_1744 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (L : Real) (r : OAI.NumberTheory.ABC.Decoder.Root (OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters.s P)), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 24) ec47247_3900_1_206 (ec47247_3900_1_1705 P L r)) (ec47247_3900_1_1681 P L) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.pos ec47247_3900_1_206 ec47247_3900_1_118) :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (L : Real) (r : OAI.NumberTheory.ABC.Decoder.Root (OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters.s P)) ↦ ec47247_3900_1_1707 P L r ec47247_3900_1_118 (ec47247_3900_1_1681 P L) (ec47247_3900_1_1699 P L r) (ec47247_3900_1_1743 P L r)

omit hL in
theorem ec47247_3900_1_1745 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (L : Real) (r : OAI.NumberTheory.ABC.Decoder.Root (OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters.s P)), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 24) ec47247_3900_1_206 (ec47247_3900_1_1705 P L r) ec47247_3900_1_118 (ec47247_3900_1_1699 P L r) :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (L : Real) (r : OAI.NumberTheory.ABC.Decoder.Root (OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters.s P)) ↦ ec47247_3900_1_1711 P L r ec47247_3900_1_118 (ec47247_3900_1_1681 P L) (ec47247_3900_1_1699 P L r) (ec47247_3900_1_1743 P L r)

omit hL in
theorem ec47247_3900_1_1746 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (L : Real) (r : OAI.NumberTheory.ABC.Decoder.Root (OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters.s P)), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 24) ec47247_3900_1_206 (ec47247_3900_1_1705 P L r) ec47247_3900_1_58 (ec47247_3900_1_1686 P L) :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (L : Real) (r : OAI.NumberTheory.ABC.Decoder.Root (OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters.s P)) ↦ ec47247_3900_1_1711 P L r ec47247_3900_1_58 (ec47247_3900_1_1692 P L r) (ec47247_3900_1_1686 P L) (ec47247_3900_1_1745 P L r)

omit hL in
theorem ec47247_3900_1_1748 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (L : Real) (r : OAI.NumberTheory.ABC.Decoder.Root (OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters.s P)), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 1690828) ec47247_3900_1_441 (ec47247_3900_1_1724 P L r) ec47247_3900_1_418 (ec47247_3900_1_1723 P L r) :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (L : Real) (r : OAI.NumberTheory.ABC.Decoder.Root (OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters.s P)) ↦ ec47247_3900_1_1725 P L r ec47247_3900_1_418 ec47247_3900_1_40 (ec47247_3900_1_1723 P L r) (ec47247_3900_1_1726 P L r)

omit hL in
theorem ec47247_3900_1_1749 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (L : Real) (r : OAI.NumberTheory.ABC.Decoder.Root (OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters.s P)), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 1690828) ec47247_3900_1_441 (ec47247_3900_1_1724 P L r) ec47247_3900_1_404 (ec47247_3900_1_1722 P L r) :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (L : Real) (r : OAI.NumberTheory.ABC.Decoder.Root (OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters.s P)) ↦ ec47247_3900_1_1725 P L r ec47247_3900_1_404 ec47247_3900_1_39 (ec47247_3900_1_1722 P L r) (ec47247_3900_1_1748 P L r)

omit hL in
theorem ec47247_3900_1_1750 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (L : Real) (r : OAI.NumberTheory.ABC.Decoder.Root (OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters.s P)), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 1690828) ec47247_3900_1_441 (ec47247_3900_1_1724 P L r) ec47247_3900_1_391 (ec47247_3900_1_1721 P L r) :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (L : Real) (r : OAI.NumberTheory.ABC.Decoder.Root (OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters.s P)) ↦ ec47247_3900_1_1725 P L r ec47247_3900_1_391 ec47247_3900_1_45 (ec47247_3900_1_1721 P L r) (ec47247_3900_1_1749 P L r)

omit hL in
theorem ec47247_3900_1_1751 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (L : Real) (r : OAI.NumberTheory.ABC.Decoder.Root (OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters.s P)), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 1690828) ec47247_3900_1_441 (ec47247_3900_1_1724 P L r) ec47247_3900_1_374 (ec47247_3900_1_1720 P L r) :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (L : Real) (r : OAI.NumberTheory.ABC.Decoder.Root (OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters.s P)) ↦ ec47247_3900_1_1725 P L r ec47247_3900_1_374 ec47247_3900_1_190 (ec47247_3900_1_1720 P L r) (ec47247_3900_1_1750 P L r)

omit hL in
theorem ec47247_3900_1_1752 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (L : Real) (r : OAI.NumberTheory.ABC.Decoder.Root (OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters.s P)), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 1690828) ec47247_3900_1_441 (ec47247_3900_1_1724 P L r) ec47247_3900_1_362 (ec47247_3900_1_1719 P L r) :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (L : Real) (r : OAI.NumberTheory.ABC.Decoder.Root (OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters.s P)) ↦ ec47247_3900_1_1725 P L r ec47247_3900_1_362 ec47247_3900_1_373 (ec47247_3900_1_1719 P L r) (ec47247_3900_1_1751 P L r)

omit hL in
theorem ec47247_3900_1_1753 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (L : Real) (r : OAI.NumberTheory.ABC.Decoder.Root (OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters.s P)), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 1690828) ec47247_3900_1_441 (ec47247_3900_1_1724 P L r) ec47247_3900_1_342 (ec47247_3900_1_1718 P L r) :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (L : Real) (r : OAI.NumberTheory.ABC.Decoder.Root (OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters.s P)) ↦ ec47247_3900_1_1725 P L r ec47247_3900_1_342 ec47247_3900_1_44 (ec47247_3900_1_1718 P L r) (ec47247_3900_1_1752 P L r)

omit hL in
theorem ec47247_3900_1_1754 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (L : Real) (r : OAI.NumberTheory.ABC.Decoder.Root (OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters.s P)), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 1690828) ec47247_3900_1_441 (ec47247_3900_1_1724 P L r)) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg ec47247_3900_1_44) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.neg ec47247_3900_1_441 ec47247_3900_1_342) :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (L : Real) (r : OAI.NumberTheory.ABC.Decoder.Root (OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters.s P)) ↦ ec47247_3900_1_1729 P L r ec47247_3900_1_342 ec47247_3900_1_44 (ec47247_3900_1_1718 P L r) (ec47247_3900_1_1752 P L r)

omit hL in
theorem ec47247_3900_1_1755 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (L : Real) (r : OAI.NumberTheory.ABC.Decoder.Root (OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters.s P)), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 1690828) ec47247_3900_1_441 (ec47247_3900_1_1724 P L r) ec47247_3900_1_331 (ec47247_3900_1_1717 P L r) :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (L : Real) (r : OAI.NumberTheory.ABC.Decoder.Root (OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters.s P)) ↦ ec47247_3900_1_1725 P L r ec47247_3900_1_331 ec47247_3900_1_49 (ec47247_3900_1_1717 P L r) (ec47247_3900_1_1753 P L r)

omit hL in
theorem ec47247_3900_1_1756 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (L : Real) (r : OAI.NumberTheory.ABC.Decoder.Root (OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters.s P)), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 1690828) ec47247_3900_1_441 (ec47247_3900_1_1724 P L r) ec47247_3900_1_307 (ec47247_3900_1_1716 P L r) :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (L : Real) (r : OAI.NumberTheory.ABC.Decoder.Root (OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters.s P)) ↦ ec47247_3900_1_1725 P L r ec47247_3900_1_307 (ec47247_3900_1_96 P) (ec47247_3900_1_1716 P L r) (ec47247_3900_1_1755 P L r)

omit hL in
theorem ec47247_3900_1_1757 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (L : Real) (r : OAI.NumberTheory.ABC.Decoder.Root (OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters.s P)), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 1690828) ec47247_3900_1_441 (ec47247_3900_1_1724 P L r) ec47247_3900_1_296 (ec47247_3900_1_1715 P L r) :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (L : Real) (r : OAI.NumberTheory.ABC.Decoder.Root (OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters.s P)) ↦ ec47247_3900_1_1725 P L r ec47247_3900_1_296 (ec47247_3900_1_416 P) (ec47247_3900_1_1715 P L r) (ec47247_3900_1_1756 P L r)

omit hL in
theorem ec47247_3900_1_1758 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (L : Real) (r : OAI.NumberTheory.ABC.Decoder.Root (OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters.s P)), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 1690828) ec47247_3900_1_441 (ec47247_3900_1_1724 P L r) ec47247_3900_1_277 (ec47247_3900_1_1706 P L r) :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (L : Real) (r : OAI.NumberTheory.ABC.Decoder.Root (OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters.s P)) ↦ ec47247_3900_1_1725 P L r ec47247_3900_1_277 (ec47247_3900_1_444 P) (ec47247_3900_1_1706 P L r) (ec47247_3900_1_1757 P L r)

omit hL in
theorem ec47247_3900_1_1759 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (L : Real) (r : OAI.NumberTheory.ABC.Decoder.Root (OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters.s P)), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 1690828) ec47247_3900_1_441 (ec47247_3900_1_1724 P L r) ec47247_3900_1_267 (ec47247_3900_1_1703 P L r) :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (L : Real) (r : OAI.NumberTheory.ABC.Decoder.Root (OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters.s P)) ↦ ec47247_3900_1_1725 P L r ec47247_3900_1_267 (ec47247_3900_1_21 L) (ec47247_3900_1_1703 P L r) (ec47247_3900_1_1758 P L r)

omit hL in
theorem ec47247_3900_1_1760 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (L : Real) (r : OAI.NumberTheory.ABC.Decoder.Root (OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters.s P)), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 1690828) ec47247_3900_1_441 (ec47247_3900_1_1724 P L r)) ec47247_3900_1_329 (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.pos ec47247_3900_1_441 ec47247_3900_1_195) :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (L : Real) (r : OAI.NumberTheory.ABC.Decoder.Root (OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters.s P)) ↦ ec47247_3900_1_1728 P L r ec47247_3900_1_195 ec47247_3900_1_329 (ec47247_3900_1_1702 P L r) (ec47247_3900_1_1759 P L r)

omit hL in
theorem ec47247_3900_1_1761 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (L : Real) (r : OAI.NumberTheory.ABC.Decoder.Root (OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters.s P)), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 1690828) ec47247_3900_1_441 (ec47247_3900_1_1724 P L r)) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg ec47247_3900_1_329) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.neg ec47247_3900_1_441 ec47247_3900_1_195) :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (L : Real) (r : OAI.NumberTheory.ABC.Decoder.Root (OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters.s P)) ↦ ec47247_3900_1_1729 P L r ec47247_3900_1_195 ec47247_3900_1_329 (ec47247_3900_1_1702 P L r) (ec47247_3900_1_1759 P L r)

omit hL in
theorem ec47247_3900_1_1762 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (L : Real) (r : OAI.NumberTheory.ABC.Decoder.Root (OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters.s P)), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 1690828) ec47247_3900_1_441 (ec47247_3900_1_1724 P L r) ec47247_3900_1_195 (ec47247_3900_1_1702 P L r) :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (L : Real) (r : OAI.NumberTheory.ABC.Decoder.Root (OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters.s P)) ↦ ec47247_3900_1_1725 P L r ec47247_3900_1_195 ec47247_3900_1_329 (ec47247_3900_1_1702 P L r) (ec47247_3900_1_1759 P L r)

omit hL in
theorem ec47247_3900_1_1763 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (L : Real) (r : OAI.NumberTheory.ABC.Decoder.Root (OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters.s P)), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 1690828) ec47247_3900_1_441 (ec47247_3900_1_1724 P L r) ec47247_3900_1_177 (ec47247_3900_1_1700 P L r) :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (L : Real) (r : OAI.NumberTheory.ABC.Decoder.Root (OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters.s P)) ↦ ec47247_3900_1_1725 P L r ec47247_3900_1_177 (ec47247_3900_1_1693 P r) (ec47247_3900_1_1700 P L r) (ec47247_3900_1_1762 P L r)

omit hL in
theorem ec47247_3900_1_1764 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (L : Real) (r : OAI.NumberTheory.ABC.Decoder.Root (OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters.s P)), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 1690828) ec47247_3900_1_441 (ec47247_3900_1_1724 P L r) ec47247_3900_1_104 (ec47247_3900_1_1680 P L) :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (L : Real) (r : OAI.NumberTheory.ABC.Decoder.Root (OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters.s P)) ↦ ec47247_3900_1_1725 P L r ec47247_3900_1_104 (ec47247_3900_1_1695 P L r) (ec47247_3900_1_1680 P L) (ec47247_3900_1_1763 P L r)

omit hL in
theorem ec47247_3900_1_1765 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (L : Real) (r : OAI.NumberTheory.ABC.Decoder.Root (OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters.s P)), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 1690828) ec47247_3900_1_441 (ec47247_3900_1_1724 P L r) ec47247_3900_1_53 (ec47247_3900_1_1688 P L) :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (L : Real) (r : OAI.NumberTheory.ABC.Decoder.Root (OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters.s P)) ↦ ec47247_3900_1_1725 P L r ec47247_3900_1_53 ec47247_3900_1_138 (ec47247_3900_1_1688 P L) (ec47247_3900_1_1764 P L r)

omit hL in
theorem ec47247_3900_1_1766 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (L : Real) (r : OAI.NumberTheory.ABC.Decoder.Root (OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters.s P)), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 1690828) ec47247_3900_1_441 (ec47247_3900_1_1724 P L r) ec47247_3900_1_22 ec47247_3900_1_212 :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (L : Real) (r : OAI.NumberTheory.ABC.Decoder.Root (OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters.s P)) ↦ ec47247_3900_1_1725 P L r ec47247_3900_1_22 (ec47247_3900_1_1685 P L) ec47247_3900_1_212 (ec47247_3900_1_1765 P L r)

omit hL in
theorem ec47247_3900_1_1768 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (L : Real) (r : OAI.NumberTheory.ABC.Decoder.Root (OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters.s P)), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec47247_3900_1_1727 P L r) (Nat.add ec47247_3900_1_958 ec47247_3900_1_967) (Bool.or Bool.false Bool.false) :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (L : Real) (r : OAI.NumberTheory.ABC.Decoder.Root (OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters.s P)) ↦ ec47247_3900_1_1736 P L r ec47247_3900_1_958 ec47247_3900_1_967 Bool.false Bool.false (ec47247_3900_1_1736 P L r ec47247_3900_1_798 ec47247_3900_1_797 Bool.false Bool.false (ec47247_3900_1_1730 P L r ec47247_3900_1_789 Bool.false (nat_lit 6399) (ec47247_3900_1_1735 P L r ec47247_3900_1_138 ec47247_3900_1_190 ec47247_3900_1_486 ec47247_3900_1_656 (ec47247_3900_1_1729 P L r ec47247_3900_1_53 ec47247_3900_1_138 (ec47247_3900_1_1688 P L) (ec47247_3900_1_1764 P L r)) (ec47247_3900_1_1728 P L r ec47247_3900_1_374 ec47247_3900_1_190 (ec47247_3900_1_1720 P L r) (ec47247_3900_1_1750 P L r)) (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.compareEq Bool.false ec47247_3900_1_130 ec47247_3900_1_83 ec47247_3900_1_352))) (ec47247_3900_1_1730 P L r ec47247_3900_1_793 Bool.false (nat_lit 6399) (ec47247_3900_1_1740 P L r (ec47247_3900_1_444 P) (ec47247_3900_1_428 P) ec47247_3900_1_562 ec47247_3900_1_565 (ec47247_3900_1_1729 P L r ec47247_3900_1_277 (ec47247_3900_1_444 P) (ec47247_3900_1_1706 P L r) (ec47247_3900_1_1757 P L r)) (ec47247_3900_1_1729 P L r ec47247_3900_1_296 (ec47247_3900_1_416 P) (ec47247_3900_1_1715 P L r) (ec47247_3900_1_1756 P L r)) (ec47247_3900_1_425 P)))) (ec47247_3900_1_1736 P L r ec47247_3900_1_835 ec47247_3900_1_803 Bool.false Bool.false (ec47247_3900_1_1730 P L r ec47247_3900_1_826 Bool.false (nat_lit 6399) (ec47247_3900_1_1735 P L r ec47247_3900_1_87 ec47247_3900_1_49 ec47247_3900_1_641 ec47247_3900_1_603 (ec47247_3900_1_1741 P L r (nat_lit 3) (ec47247_3900_1_1754 P L r)) (ec47247_3900_1_1728 P L r ec47247_3900_1_331 ec47247_3900_1_49 (ec47247_3900_1_1717 P L r) (ec47247_3900_1_1753 P L r)) ec47247_3900_1_124)) (ec47247_3900_1_1730 P L r ec47247_3900_1_795 Bool.false (nat_lit 57599) (ec47247_3900_1_1735 P L r ec47247_3900_1_329 ec47247_3900_1_44 ec47247_3900_1_531 ec47247_3900_1_625 (ec47247_3900_1_1761 P L r) (ec47247_3900_1_1728 P L r ec47247_3900_1_342 ec47247_3900_1_44 (ec47247_3900_1_1718 P L r) (ec47247_3900_1_1752 P L r)) (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.Scale.K2 Bool.false))))

omit hL in
theorem ec47247_3900_1_1769 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (L : Real) (r : OAI.NumberTheory.ABC.Decoder.Root (OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters.s P)), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec47247_3900_1_1727 P L r) (Nat.add ec47247_3900_1_906 ec47247_3900_1_875) (Bool.or Bool.true Bool.true) :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (L : Real) (r : OAI.NumberTheory.ABC.Decoder.Root (OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters.s P)) ↦ ec47247_3900_1_1736 P L r ec47247_3900_1_906 ec47247_3900_1_875 Bool.true Bool.true (ec47247_3900_1_1736 P L r ec47247_3900_1_841 ec47247_3900_1_491 Bool.false Bool.true (ec47247_3900_1_1730 P L r ec47247_3900_1_833 Bool.false (nat_lit 149) (ec47247_3900_1_1734 P L r ec47247_3900_1_348 ec47247_3900_1_95 ec47247_3900_1_552 ec47247_3900_1_694 (ec47247_3900_1_1738 P L r ec47247_3900_1_329 ec47247_3900_1_531 (nat_lit 594) (ec47247_3900_1_1761 P L r)) (ec47247_3900_1_1739 P L r ec47247_3900_1_40 ec47247_3900_1_683 (nat_lit 256) (ec47247_3900_1_1728 P L r ec47247_3900_1_418 ec47247_3900_1_40 (ec47247_3900_1_1723 P L r) (ec47247_3900_1_1726 P L r))) ec47247_3900_1_240)) (ec47247_3900_1_1730 P L r ec47247_3900_1_468 Bool.true (nat_lit 96806) (ec47247_3900_1_1732 P L r OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.zero ec47247_3900_1_83 (nat_lit 0) ec47247_3900_1_457 (ec47247_3900_1_1733 P L r) (ec47247_3900_1_1728 P L r (nat_lit 1) ec47247_3900_1_83 (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.nil (nat_lit 1690828)) (ec47247_3900_1_1766 P L r)) OAI.NumberTheory.Transcendence.Arith.Scl.Rules.one_rule))) (ec47247_3900_1_1736 P L r ec47247_3900_1_527 ec47247_3900_1_750 Bool.false Bool.true (ec47247_3900_1_1730 P L r ec47247_3900_1_499 Bool.false (nat_lit 6399) (ec47247_3900_1_1735 P L r OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.zero ec47247_3900_1_138 (nat_lit 0) ec47247_3900_1_484 (ec47247_3900_1_1733 P L r) (ec47247_3900_1_1728 P L r ec47247_3900_1_53 ec47247_3900_1_138 (ec47247_3900_1_1688 P L) (ec47247_3900_1_1764 P L r)) (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.log_one_rule Bool.false))) (ec47247_3900_1_1730 P L r ec47247_3900_1_743 Bool.true (nat_lit 1402) (ec47247_3900_1_1732 P L r ec47247_3900_1_127 ec47247_3900_1_347 ec47247_3900_1_464 ec47247_3900_1_548 (ec47247_3900_1_1738 P L r ec47247_3900_1_83 ec47247_3900_1_455 (nat_lit 69) (ec47247_3900_1_1729 P L r (nat_lit 1) ec47247_3900_1_83 (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.nil (nat_lit 1690828)) (ec47247_3900_1_1766 P L r))) (ec47247_3900_1_1742 P L r (nat_lit 100) (ec47247_3900_1_1760 P L r)) OAI.NumberTheory.Transcendence.Arith.Scl.Rules.log_two_false.1)))

omit hL in
theorem ec47247_3900_1_1770 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (L : Real) (r : OAI.NumberTheory.ABC.Decoder.Root (OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters.s P)), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec47247_3900_1_1727 P L r) ec47247_3900_1_1043 Bool.false → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec47247_3900_1_1727 P L r) (Nat.add ec47247_3900_1_1008 ec47247_3900_1_1043) (Bool.or Bool.true Bool.false) :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (L : Real) (r : OAI.NumberTheory.ABC.Decoder.Root (OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters.s P)) ↦ ec47247_3900_1_1736 P L r ec47247_3900_1_1008 ec47247_3900_1_1043 Bool.true Bool.false (ec47247_3900_1_1769 P L r)

omit hL in
theorem ec47247_3900_1_1772 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (L : Real) (r : OAI.NumberTheory.ABC.Decoder.Root (OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters.s P)), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec47247_3900_1_1727 P L r) (Nat.add ec47247_3900_1_1008 ec47247_3900_1_1043) (Bool.or Bool.true Bool.false) :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (L : Real) (r : OAI.NumberTheory.ABC.Decoder.Root (OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters.s P)) ↦ ec47247_3900_1_1770 P L r (ec47247_3900_1_1768 P L r)

omit hL in
theorem ec47247_3900_1_1773 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (L : Real) (r : OAI.NumberTheory.ABC.Decoder.Root (OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters.s P)), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec47247_3900_1_1727 P L r) ec47247_3900_1_1103 Bool.false → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec47247_3900_1_1727 P L r) (Nat.add ec47247_3900_1_1071 ec47247_3900_1_1103) (Bool.or Bool.true Bool.false) :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (L : Real) (r : OAI.NumberTheory.ABC.Decoder.Root (OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters.s P)) ↦ ec47247_3900_1_1736 P L r ec47247_3900_1_1071 ec47247_3900_1_1103 Bool.true Bool.false (ec47247_3900_1_1772 P L r)

end

end OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport
end
end


