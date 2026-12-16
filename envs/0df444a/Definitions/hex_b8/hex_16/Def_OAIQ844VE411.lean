-- Prove2me | Definitions.hex_b8.hex_16.Def_OAIQ844VE411
-- name    : OAIQ844VE411
-- status  : Definition
-- author  : @dbenbenn
-- created : 2026-12-16T22:31:32.388737+00:00
-- url     : https://prove2.me/theorems/b81650c8-b38e-5d60-89ac-be768fc7f680
-- title:
--   Definitions bundle OAIQ844VE411 of the split of OpenAI, Vojta's conjecture and strong Bombieri-Lang
-- statement:
--   A definitions bundle of the split of OpenAI's proof of `OAI.NumberTheory.EffectiveVojta.Solvers.solve_correct`, `OAI.NumberTheory.EffectiveVojta.Solvers.prescribed_correct` and `OAI.NumberTheory.EffectiveVojta.Solvers.coverage`, carved from OpenAI's openai/math development (OpenAI, *Vojta's conjecture and strong Bombieri-Lang*, OpenAI Math Release, December 11, 2026, result family 383, [github.com/openai/math](https://github.com/openai/math) at commit 0a7d702, Apache License 2.0) and ported to Lean 4.33.1 and Mathlib 0df444a. The declarations and their proofs are OpenAI's.
--
--   **Contents.** It holds 192 declarations of OpenAI's Lean: 85 definitions and 107 theorems. The definitions and types are `OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.ec69537_1574_1_136`, `OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.ec69537_1574_1_144`, `OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.ec69537_1574_1_176`, `OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.ec85815_2805_1_108`, `OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.ec85815_2805_1_111`, `OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.ec85815_2805_1_136`, `OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.ec85815_2805_1_140`, `OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.ec85815_2805_1_200`, `OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.ec85815_2805_1_254`, `OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.ec85815_2805_1_255`, `OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.ec85815_2805_1_256`, `OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.ec85815_2805_1_257`, `OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.ec85815_2805_1_261`, `OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.ec85815_2805_1_262`, `OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.ec85815_2805_1_265`, `OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.ec85815_2805_1_272`, `OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.ec85815_2805_1_281`, `OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.ec85815_2805_1_284`, `OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.ec85815_2805_1_287`, `OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.ec85815_2805_1_298`, `OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.ec85815_2805_1_305`, `OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.ec85815_2805_1_314`, `OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.ec85815_2805_1_318`, `OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.ec85815_2805_1_320`, `OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.ec85815_2805_1_322`, `OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.ec85815_2805_1_323`, `OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.ec85815_2805_1_325`, `OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.ec85815_2805_1_327`, `OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.ec85815_2805_1_355`, `OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.ec85815_2805_1_356`, `OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.ec85815_2805_1_360`, `OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.ec85815_2805_1_362`, `OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.ec85815_2805_1_367`, `OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.ec85815_2805_1_375`, `OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.ec85815_2805_1_377`, `OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.ec85815_2805_1_379`, `OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.ec85815_2805_1_385`, `OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.ec85815_2805_1_407`, `OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.ec85815_2805_1_410`, `OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.ec85815_2805_1_414` and 45 more.
--
--   **Sources.** They come from these modules of lean/OAI/NumberTheory, in whole or in part: [`EffectiveVojta_Obstruction_HermiteCost`](https://github.com/openai/math/blob/0a7d702ba75db81ba09de7600adeefcd637588c1/lean/OAI/NumberTheory/EffectiveVojta/Obstruction/HermiteCost.lean), [`EffectiveVojta_Obstruction_Padding`](https://github.com/openai/math/blob/0a7d702ba75db81ba09de7600adeefcd637588c1/lean/OAI/NumberTheory/EffectiveVojta/Obstruction/Padding.lean), [`EffectiveVojta_Obstruction_SmallMasks`](https://github.com/openai/math/blob/0a7d702ba75db81ba09de7600adeefcd637588c1/lean/OAI/NumberTheory/EffectiveVojta/Obstruction/SmallMasks.lean).
--
--   **Imports.** It imports the bundles `OAIQ844VE403` and `OAIQ844VE406` of this split.
--
--   **Imported by** (directly, in this split): the bundles `OAIQ844VE417`, `OAIQ844VE418`, `OAIQ844VE419` and `OAIQ844VE420`.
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
import Definitions.hex_ab.hex_ba.Def_OAIQ844VE403
import Definitions.hex_2d.hex_a1.Def_OAIQ844VE406

section
-- module Solutions.OAIQ844VE.EffectiveVojta_Obstruction_HermiteCost
attribute [-instance] _root_.AlgebraicGeometry.AffineSpace.instSmoothOverSchemeInferInstanceOverClass_solutions _root_.AlgebraicGeometry.IsSchemeTheoreticallyDominant.instToImage_solutions _root_.AlgebraicGeometry.Scheme.IdealSheafData.instIsIntegralSubschemeVanishingIdealClosureCarrierCarrierCommRingCatSingletonSet_solutions _root_.AlgebraicGeometry.Scheme.IdealSheafData.instIsReducedSubschemeVanishingIdeal_solutions _root_.AlgebraicGeometry.flat_fromSpecStalk _root_.DualNumber.localRing _root_.OAI.NumberTheory.ABC.Scale.instNeZeroNatMstar _root_.OAI.NumberTheory.ABC.Scale.instNeZeroNatN _root_.OAI.NumberTheory.ABC.Scale.instNeZeroNatN_1 _root_.OAI.NumberTheory.Transcendence.Deep.instPreservesLimitsOfShapeArrowLeftFunc_solutions _root_.OAI.NumberTheory.Transcendence.Deep.instPreservesLimitsOfShapeArrowRightFunc_solutions _root_.OAI.NumberTheory.Transcendence.GA.Piece.instMulDeg0 _root_.OAI.NumberTheory.Transcendence.GA.Piece.instNatCastDeg0 _root_.OAI.NumberTheory.Transcendence.GA.Piece.instOneDeg0 _root_.OAI.NumberTheory.Transcendence.GA.Piece.instPowDeg0Nat _root_.OAI.NumberTheory.Transcendence.PrelogSh.instPowOverNat
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

/-!
# Bounds on Hermite transport after congruence correction

At interpolation parameter `f` the jet length is about `f^5 * q`.
The resulting normalized leakage, including the correction, is at
most `f^4`. The target shifts have absolute value at most `exp (f^100 * H)`.
The helpers use smaller shifts, of log size at most `span P 360`.
The row sums of each corrected matrix have log size at most `f^4`
times the rate at its label.

The uncorrected estimate is `ABC.Transport.Hermite.Fits.good`.
-/

noncomputable section

namespace OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport

open OAI.NumberTheory.ABC Decoder Transport Real

section

end

open Hermite Filter

variable {P : ProbeParameters} {C : Setup P} {f : ℝ} {m ν : ℕ}

@[reducible] noncomputable def ec85815_2805_1_43 :
    Nat → Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.pos ec85815_2805_1_35

@[reducible] noncomputable def ec85815_2805_1_45 :
    Nat → Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.neg ec85815_2805_1_35

@[reducible] noncomputable def ec85815_2805_1_50 :
    Nat → Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.pos ec85815_2805_1_36

@[reducible] noncomputable def ec85815_2805_1_54 :
    Nat → Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.neg ec85815_2805_1_36

@[reducible] noncomputable def ec85815_2805_1_56 :
    Nat :=
  ec85815_2805_1_54 (nat_lit 1)

@[reducible] noncomputable def ec85815_2805_1_57 :
    Nat :=
  ec85815_2805_1_45 (nat_lit 1)

@[reducible] noncomputable def ec85815_2805_1_61 :
    Nat :=
  ec85815_2805_1_43 (nat_lit 1)

@[reducible] noncomputable def ec85815_2805_1_63 :
    Nat :=
  ec85815_2805_1_50 (nat_lit 1)

@[reducible] noncomputable def ec85815_2805_1_71 :
    Nat :=
  Nat.add (nat_lit 0) ec85815_2805_1_61

@[reducible] noncomputable def ec85815_2805_1_75 :
    Nat :=
  Nat.add (nat_lit 0) ec85815_2805_1_63

@[reducible] noncomputable def ec85815_2805_1_76 :
    Nat :=
  ec85815_2805_1_50 ec85815_2805_1_18

@[reducible] noncomputable def ec85815_2805_1_79 :
    Nat :=
  Nat.mul (nat_lit 1000000) ec85815_2805_1_57

@[reducible] noncomputable def ec85815_2805_1_80 :
    Nat :=
  Nat.mul (nat_lit 10) ec85815_2805_1_56

@[reducible] noncomputable def ec85815_2805_1_81 :
    Nat :=
  ec85815_2805_1_43 ec85815_2805_1_5

@[reducible] noncomputable def ec85815_2805_1_89 :
    Nat :=
  Nat.mul (Nat.succ (nat_lit 999999)) ec85815_2805_1_71

@[reducible] noncomputable def ec85815_2805_1_90 :
    Nat :=
  ec85815_2805_1_13 ec85815_2805_1_75

@[reducible] noncomputable def ec85815_2805_1_108 :
    Nat :=
  Nat.add ec85815_2805_1_80 ec85815_2805_1_76

@[reducible] noncomputable def ec85815_2805_1_111 :
    Nat :=
  Nat.add ec85815_2805_1_79 ec85815_2805_1_81

@[reducible] noncomputable def ec85815_2805_1_136 :
    Real :=
  OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale (nat_lit 594) ec85815_2805_1_122

@[reducible] noncomputable def ec85815_2805_1_140 :
    Real :=
  OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale (nat_lit 100) ec85815_2805_1_122

theorem ec85815_2805_1_143 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters), @Eq.{1} Real (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.false (Real.exp (ec85815_2805_1_139 P))) (ec85815_2805_1_139 P) :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) ↦ (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.exp_false (ec85815_2805_1_139 P)).2

theorem ec85815_2805_1_152 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters), @LE.le.{0} Real Real.instLE (@Nat.cast.{0} Real Real.instNatCast ec85815_2805_1_129) (@Nat.cast.{0} Real Real.instNatCast (OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters.s P)) :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Asym.natLe ec85815_2805_1_129 (OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters.s P) (OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.scale_bounds P).1

theorem ec85815_2805_1_169 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters), And (@LT.lt.{0} Real Real.instLT (@OfNat.ofNat.{0} Real (nat_lit 0) (@Zero.toOfNat0.{0} Real Real.instZero)) (Real.exp (ec85815_2805_1_166 P))) (@Eq.{1} Real (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.false (Real.exp (ec85815_2805_1_166 P))) (ec85815_2805_1_166 P)) :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Rules.exp_false (ec85815_2805_1_166 P)

theorem ec85815_2805_1_171 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters), @LT.lt.{0} Real Real.instLT (@OfNat.ofNat.{0} Real (nat_lit 0) (@Zero.toOfNat0.{0} Real Real.instZero)) (Real.exp (ec85815_2805_1_166 P)) :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) ↦ (ec85815_2805_1_169 P).1

theorem ec85815_2805_1_172 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters), @LT.lt.{0} Real Real.instLT (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale (@OfNat.ofNat.{0} Nat (nat_lit 65536) (instOfNatNat (nat_lit 65536))) (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.false (ec85815_2805_1_116 P))) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.add (ec85815_2805_1_116 P) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale (@OfNat.ofNat.{0} Nat (nat_lit 1048576) (instOfNatNat (nat_lit 1048576))) (@OfNat.ofNat.{0} Real (nat_lit 1) (@One.toOfNat1.{0} Real Real.instOne)))) :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) ↦ (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.log_rules Bool.false (ec85815_2805_1_116 P)).2.1 (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.powEvenRules (ec85815_2805_1_7 P) ec85815_2805_1_40 (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.powEven (nat_lit 115))).1

theorem ec85815_2805_1_180 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (f : Real) (C : OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.Setup P), And (@LE.le.{0} Real Real.instLE (ec85815_2805_1_160 P f C) (@Max.max.{0} Real Real.instMax (ec85815_2805_1_160 P f C) ec85815_2805_1_53)) (And (@LE.le.{0} Real Real.instLE ec85815_2805_1_53 (@Max.max.{0} Real Real.instMax (ec85815_2805_1_160 P f C) ec85815_2805_1_53)) (And (@LE.le.{0} Real Real.instLE (ec85815_2805_1_160 P f C) ec85815_2805_1_53 → @Eq.{1} Real (@Max.max.{0} Real Real.instMax (ec85815_2805_1_160 P f C) ec85815_2805_1_53) ec85815_2805_1_53) (@LE.le.{0} Real Real.instLE ec85815_2805_1_53 (ec85815_2805_1_160 P f C) → @Eq.{1} Real (@Max.max.{0} Real Real.instMax (ec85815_2805_1_160 P f C) ec85815_2805_1_53) (ec85815_2805_1_160 P f C)))) :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (f : Real) (C : OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.Setup P) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Rules.max_rules (ec85815_2805_1_160 P f C) ec85815_2805_1_53

theorem ec85815_2805_1_181 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (f : Real) (C : OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.Setup P), And (@LE.le.{0} Real Real.instLE ec85815_2805_1_53 (@Max.max.{0} Real Real.instMax (ec85815_2805_1_160 P f C) ec85815_2805_1_53)) (And (@LE.le.{0} Real Real.instLE (ec85815_2805_1_160 P f C) ec85815_2805_1_53 → @Eq.{1} Real (@Max.max.{0} Real Real.instMax (ec85815_2805_1_160 P f C) ec85815_2805_1_53) ec85815_2805_1_53) (@LE.le.{0} Real Real.instLE ec85815_2805_1_53 (ec85815_2805_1_160 P f C) → @Eq.{1} Real (@Max.max.{0} Real Real.instMax (ec85815_2805_1_160 P f C) ec85815_2805_1_53) (ec85815_2805_1_160 P f C))) :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (f : Real) (C : OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.Setup P) ↦ (ec85815_2805_1_180 P f C).2

@[reducible] noncomputable def ec85815_2805_1_200 :
    Real → Real :=
  fun (f : Real) ↦ ec85815_2805_1_78 ec85815_2805_1_110 (ec85815_2805_1_102 f)

theorem ec85815_2805_1_209 :
    ∀ (d : Nat) (x : Real) (t : OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 4000004) d), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 4000004) ec85815_2805_1_35 ec85815_2805_1_186 (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 4000004) d) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 4000004) d x t) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 4000004) ec85815_2805_1_35 ec85815_2805_1_186) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg x) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.neg ec85815_2805_1_35 d) :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.atomM (nat_lit 4000004) ec85815_2805_1_35 ec85815_2805_1_186

theorem ec85815_2805_1_210 :
    @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 4000004) ec85815_2805_1_35 ec85815_2805_1_186 ec85815_2805_1_35 ec85815_2805_1_186 :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.full (nat_lit 4000004) ec85815_2805_1_35 ec85815_2805_1_186

theorem ec85815_2805_1_211 :
    ∀ (d : Nat) (x : Real) (t : OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 4000004) d), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 4000004) ec85815_2805_1_35 ec85815_2805_1_186 (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 4000004) d) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 4000004) d x t) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 4000004) ec85815_2805_1_35 ec85815_2805_1_186) x (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.pos ec85815_2805_1_35 d) :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.atomP (nat_lit 4000004) ec85815_2805_1_35 ec85815_2805_1_186

@[reducible] noncomputable def ec85815_2805_1_254 :
    Nat → Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.pos ec85815_2805_1_248

@[reducible] noncomputable def ec85815_2805_1_255 :
    Nat → Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.neg ec85815_2805_1_248

@[reducible] noncomputable def ec85815_2805_1_256 :
    Nat :=
  ec85815_2805_1_255 (nat_lit 1)

@[reducible] noncomputable def ec85815_2805_1_257 :
    Nat :=
  ec85815_2805_1_254 (nat_lit 1)

@[reducible] noncomputable def ec85815_2805_1_261 :
    Nat :=
  Nat.mul (nat_lit 69) ec85815_2805_1_256

@[reducible] noncomputable def ec85815_2805_1_262 :
    Nat :=
  ec85815_2805_1_254 ec85815_2805_1_24

@[reducible] noncomputable def ec85815_2805_1_265 :
    Nat :=
  Nat.mul (nat_lit 1048576) ec85815_2805_1_257

@[reducible] noncomputable def ec85815_2805_1_272 :
    Nat :=
  Nat.mul (nat_lit 100) ec85815_2805_1_262

@[reducible] noncomputable def ec85815_2805_1_281 :
    Nat :=
  ec85815_2805_1_255 ec85815_2805_1_65

@[reducible] noncomputable def ec85815_2805_1_284 :
    Nat :=
  ec85815_2805_1_254 ec85815_2805_1_70

@[reducible] noncomputable def ec85815_2805_1_287 :
    Nat :=
  ec85815_2805_1_254 ec85815_2805_1_82

@[reducible] noncomputable def ec85815_2805_1_298 :
    Nat :=
  ec85815_2805_1_254 ec85815_2805_1_96

@[reducible] noncomputable def ec85815_2805_1_305 :
    Nat :=
  ec85815_2805_1_254 ec85815_2805_1_101

theorem ec85815_2805_1_312 :
    ∀ (f : Real) (d : Nat) (x : Real) (t : OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 44) d), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 44) ec85815_2805_1_36 (ec85815_2805_1_294 f) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 44) d) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 44) d x t) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 44) ec85815_2805_1_36 (ec85815_2805_1_294 f)) x (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.pos ec85815_2805_1_36 d) :=
  fun (f : Real) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.atomP (nat_lit 44) ec85815_2805_1_36 (ec85815_2805_1_294 f)

@[reducible] noncomputable def ec85815_2805_1_314 :
    Nat :=
  ec85815_2805_1_255 ec85815_2805_1_106

theorem ec85815_2805_1_315 :
    ∀ (f : Real), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 44) ec85815_2805_1_36 (ec85815_2805_1_294 f) ec85815_2805_1_36 (ec85815_2805_1_294 f) :=
  fun (f : Real) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.full (nat_lit 44) ec85815_2805_1_36 (ec85815_2805_1_294 f)

theorem ec85815_2805_1_316 :
    ∀ (f : Real) (d : Nat) (x : Real) (t : OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 44) d), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 44) ec85815_2805_1_36 (ec85815_2805_1_294 f) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 44) d) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 44) d x t) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 44) ec85815_2805_1_36 (ec85815_2805_1_294 f)) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg x) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.neg ec85815_2805_1_36 d) :=
  fun (f : Real) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.atomM (nat_lit 44) ec85815_2805_1_36 (ec85815_2805_1_294 f)

@[reducible] noncomputable def ec85815_2805_1_318 :
    Nat :=
  ec85815_2805_1_254 ec85815_2805_1_127

@[reducible] noncomputable def ec85815_2805_1_320 :
    Nat :=
  ec85815_2805_1_255 ec85815_2805_1_135

@[reducible] noncomputable def ec85815_2805_1_322 :
    Nat :=
  ec85815_2805_1_255 ec85815_2805_1_146

@[reducible] noncomputable def ec85815_2805_1_323 :
    Nat :=
  ec85815_2805_1_254 ec85815_2805_1_146

@[reducible] noncomputable def ec85815_2805_1_325 :
    Nat :=
  ec85815_2805_1_254 ec85815_2805_1_150

@[reducible] noncomputable def ec85815_2805_1_327 :
    Nat :=
  ec85815_2805_1_254 ec85815_2805_1_158

theorem ec85815_2805_1_340 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (f : Real), OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.InterpolationScale P f → @LE.le.{0} Real Real.instLE (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.false f) (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.false (ec85815_2805_1_141 P)) :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (f : Real) (hf : OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.InterpolationScale P f) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.liftLe Bool.false f (ec85815_2805_1_141 P) hf.2 (OAI.NumberTheory.Transcendence.Arith.Scl.chainSW OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.zero (ec85815_2805_1_170 P) f (ec85815_2805_1_171 P) hf.1)

@[reducible] noncomputable def ec85815_2805_1_355 :
    Nat :=
  ec85815_2805_1_254 ec85815_2805_1_192

@[reducible] noncomputable def ec85815_2805_1_356 :
    Nat :=
  ec85815_2805_1_255 ec85815_2805_1_192

@[reducible] noncomputable def ec85815_2805_1_360 :
    Nat :=
  ec85815_2805_1_255 ec85815_2805_1_195

@[reducible] noncomputable def ec85815_2805_1_362 :
    Nat :=
  ec85815_2805_1_255 ec85815_2805_1_204

@[reducible] noncomputable def ec85815_2805_1_367 :
    Nat :=
  ec85815_2805_1_255 ec85815_2805_1_215

@[reducible] noncomputable def ec85815_2805_1_375 :
    Nat :=
  ec85815_2805_1_255 ec85815_2805_1_223

@[reducible] noncomputable def ec85815_2805_1_377 :
    Nat :=
  ec85815_2805_1_254 ec85815_2805_1_229

@[reducible] noncomputable def ec85815_2805_1_379 :
    Nat :=
  ec85815_2805_1_255 ec85815_2805_1_229

@[reducible] noncomputable def ec85815_2805_1_385 :
    Nat :=
  Nat.mul (nat_lit 65536) ec85815_2805_1_379

theorem ec85815_2805_1_402 :
    @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 4000004) ec85815_2805_1_35 ec85815_2805_1_186 ec85815_2805_1_5 ec85815_2805_1_83 :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.tail (nat_lit 4000004) ec85815_2805_1_35 ec85815_2805_1_186 ec85815_2805_1_5 ec85815_2805_1_144 ec85815_2805_1_83 ec85815_2805_1_210

@[reducible] noncomputable def ec85815_2805_1_407 :
    Nat :=
  Nat.add ec85815_2805_1_261 ec85815_2805_1_272

@[reducible] noncomputable def ec85815_2805_1_410 :
    Nat :=
  Nat.mul (Nat.succ (nat_lit 1289727138397264281599)) ec85815_2805_1_407

@[reducible] noncomputable def ec85815_2805_1_414 :
    Nat :=
  Nat.add ec85815_2805_1_281 ec85815_2805_1_284

@[reducible] noncomputable def ec85815_2805_1_416 :
    Nat :=
  ec85815_2805_1_10 ec85815_2805_1_414

@[reducible] noncomputable def ec85815_2805_1_427 :
    Nat :=
  Nat.add ec85815_2805_1_327 ec85815_2805_1_265

@[reducible] noncomputable def ec85815_2805_1_428 :
    Nat :=
  Nat.add ec85815_2805_1_314 ec85815_2805_1_305

@[reducible] noncomputable def ec85815_2805_1_435 :
    Nat :=
  Nat.add ec85815_2805_1_320 ec85815_2805_1_318

@[reducible] noncomputable def ec85815_2805_1_437 :
    Nat :=
  ec85815_2805_1_0 ec85815_2805_1_435

@[reducible] noncomputable def ec85815_2805_1_440 :
    Nat :=
  Nat.add ec85815_2805_1_322 ec85815_2805_1_325

@[reducible] noncomputable def ec85815_2805_1_444 :
    Nat :=
  ec85815_2805_1_15 ec85815_2805_1_440

@[reducible] noncomputable def ec85815_2805_1_451 :
    Nat :=
  Nat.add ec85815_2805_1_375 ec85815_2805_1_287

@[reducible] noncomputable def ec85815_2805_1_457 :
    Nat :=
  ec85815_2805_1_14 ec85815_2805_1_451

@[reducible] noncomputable def ec85815_2805_1_465 :
    Nat :=
  Nat.add ec85815_2805_1_367 ec85815_2805_1_323

@[reducible] noncomputable def ec85815_2805_1_467 :
    Nat :=
  ec85815_2805_1_15 ec85815_2805_1_465

@[reducible] noncomputable def ec85815_2805_1_474 :
    Nat :=
  Nat.add ec85815_2805_1_360 ec85815_2805_1_362

@[reducible] noncomputable def ec85815_2805_1_476 :
    Nat :=
  Nat.add ec85815_2805_1_356 ec85815_2805_1_377

@[reducible] noncomputable def ec85815_2805_1_479 :
    Nat :=
  ec85815_2805_1_4 ec85815_2805_1_476

theorem ec85815_2805_1_486 :
    ∀ (f : Real), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 44) ec85815_2805_1_36 (ec85815_2805_1_294 f) ec85815_2805_1_18 (ec85815_2805_1_147 f) :=
  fun (f : Real) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.tail (nat_lit 44) ec85815_2805_1_36 (ec85815_2805_1_294 f) ec85815_2805_1_18 (ec85815_2805_1_207 f) (ec85815_2805_1_147 f) (ec85815_2805_1_315 f)

@[reducible] noncomputable def ec85815_2805_1_498 :
    Nat :=
  Nat.add ec85815_2805_1_385 ec85815_2805_1_427

@[reducible] noncomputable def ec85815_2805_1_506 :
    Nat :=
  Nat.add ec85815_2805_1_474 ec85815_2805_1_355

@[reducible] noncomputable def ec85815_2805_1_508 :
    Nat :=
  ec85815_2805_1_4 ec85815_2805_1_506

@[reducible] noncomputable def ec85815_2805_1_535 :
    Nat :=
  Nat.add ec85815_2805_1_498 ec85815_2805_1_457

@[reducible] noncomputable def ec85815_2805_1_540 :
    Nat :=
  Nat.add ec85815_2805_1_479 ec85815_2805_1_508

@[reducible] noncomputable def ec85815_2805_1_554 :
    Nat :=
  Nat.add ec85815_2805_1_467 ec85815_2805_1_540

theorem ec85815_2805_1_574 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (f x y : Real) (k l : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec85815_2805_1_570 P f) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg x) k → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec85815_2805_1_570 P f) y l → @LE.le.{0} Real Real.instLE x y → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec85815_2805_1_570 P f) (Nat.add k l) Bool.false :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (f : Real) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.ofLE (ec85815_2805_1_570 P f)

theorem ec85815_2805_1_587 :
    @LT.lt.{0} Real Real.instLT OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.zero ec85815_2805_1_144 :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.concludeLT (nat_lit 4000004) ec85815_2805_1_35 ec85815_2805_1_186 (Nat.add ec85815_2805_1_89 ec85815_2805_1_111) OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.zero ec85815_2805_1_144 (nat_lit 0) (ec85815_2805_1_45 ec85815_2805_1_5) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.zeroP ec85815_2805_1_212) (ec85815_2805_1_209 ec85815_2805_1_5 ec85815_2805_1_144 ec85815_2805_1_83 ec85815_2805_1_210) (nat_lit 0) (@Eq.refl.{1} Bool Bool.true) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.sum ec85815_2805_1_212 ec85815_2805_1_89 ec85815_2805_1_111 Bool.true Bool.false (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.mul ec85815_2805_1_212 ec85815_2805_1_71 Bool.true (nat_lit 999999) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.ofLT ec85815_2805_1_212 OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.zero ec85815_2805_1_52 (nat_lit 0) ec85815_2805_1_61 (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.zeroM ec85815_2805_1_212) (ec85815_2805_1_211 (nat_lit 1) ec85815_2805_1_52 (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.nil (nat_lit 4000004)) ec85815_2805_1_402) OAI.NumberTheory.Transcendence.Arith.Scl.Rules.one_rule)) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.ofEqRev ec85815_2805_1_212 (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale (nat_lit 1000000) ec85815_2805_1_52) ec85815_2805_1_144 ec85815_2805_1_79 ec85815_2805_1_81 (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.scaleM ec85815_2805_1_212 ec85815_2805_1_52 ec85815_2805_1_57 (nat_lit 1000000) (ec85815_2805_1_209 (nat_lit 1) ec85815_2805_1_52 (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.nil (nat_lit 4000004)) ec85815_2805_1_402)) (ec85815_2805_1_211 ec85815_2805_1_5 ec85815_2805_1_144 ec85815_2805_1_83 ec85815_2805_1_210) (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.Scale.linear ec85815_2805_1_144 ec85815_2805_1_52 Bool.false (nat_lit 1000000) (nat_lit 0) ec85815_2805_1_138)))

theorem ec85815_2805_1_589 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters), @LE.le.{0} Real Real.instLE (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.false ec85815_2805_1_144) (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.false (ec85815_2805_1_31 P)) :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.liftLe Bool.false ec85815_2805_1_144 (ec85815_2805_1_31 P) (ec85815_2805_1_152 P) ec85815_2805_1_587

theorem ec85815_2805_1_590 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters), @LE.le.{0} Real Real.instLE (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.false (ec85815_2805_1_31 P)) (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.false (ec85815_2805_1_7 P)) :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.liftLe Bool.false (ec85815_2805_1_31 P) (ec85815_2805_1_7 P) (OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.scale_bounds P).2.1 (OAI.NumberTheory.Transcendence.Arith.Scl.chainSW OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.zero ec85815_2805_1_144 (ec85815_2805_1_31 P) ec85815_2805_1_587 (ec85815_2805_1_152 P))

theorem ec85815_2805_1_600 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (f : Real) (C : OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.Setup P) (d : Nat) (x : Real) (t : OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 1312195009781985093353500) d), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 1312195009781985093353500) ec85815_2805_1_248 (ec85815_2805_1_599 P f C) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 1312195009781985093353500) d) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 1312195009781985093353500) d x t) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 1312195009781985093353500) ec85815_2805_1_248 (ec85815_2805_1_599 P f C)) x (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.pos ec85815_2805_1_248 d) :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (f : Real) (C : OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.Setup P) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.atomP (nat_lit 1312195009781985093353500) ec85815_2805_1_248 (ec85815_2805_1_599 P f C)

theorem ec85815_2805_1_601 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (f : Real) (C : OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.Setup P) (d : Nat) (x : Real) (t : OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 1312195009781985093353500) d), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 1312195009781985093353500) ec85815_2805_1_248 (ec85815_2805_1_599 P f C) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 1312195009781985093353500) d) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 1312195009781985093353500) d x t) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 1312195009781985093353500) ec85815_2805_1_248 (ec85815_2805_1_599 P f C)) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg x) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.neg ec85815_2805_1_248 d) :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (f : Real) (C : OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.Setup P) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.atomM (nat_lit 1312195009781985093353500) ec85815_2805_1_248 (ec85815_2805_1_599 P f C)

theorem ec85815_2805_1_602 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (f : Real) (C : OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.Setup P) (d : Nat) (x : Real) (t : OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 1312195009781985093353500) d), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 1312195009781985093353500) ec85815_2805_1_248 (ec85815_2805_1_599 P f C) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 1312195009781985093353500) d) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 1312195009781985093353500) d x t) → @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 1312195009781985093353500) ec85815_2805_1_248 (ec85815_2805_1_599 P f C) d t :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (f : Real) (C : OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.Setup P) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.tail (nat_lit 1312195009781985093353500) ec85815_2805_1_248 (ec85815_2805_1_599 P f C)

theorem ec85815_2805_1_604 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (f : Real) (C : OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.Setup P), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 1312195009781985093353500) ec85815_2805_1_248 (ec85815_2805_1_599 P f C) ec85815_2805_1_248 (ec85815_2805_1_599 P f C) :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (f : Real) (C : OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.Setup P) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.full (nat_lit 1312195009781985093353500) ec85815_2805_1_248 (ec85815_2805_1_599 P f C)

theorem ec85815_2805_1_605 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (f : Real) (C : OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.Setup P) (k l : Nat) (s t : Bool), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec85815_2805_1_603 P f C) k s → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec85815_2805_1_603 P f C) l t → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec85815_2805_1_603 P f C) (Nat.add k l) (Bool.or s t) :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (f : Real) (C : OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.Setup P) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.sum (ec85815_2805_1_603 P f C)

theorem ec85815_2805_1_606 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (f : Real) (C : OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.Setup P) (x y : Real) (k l : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec85815_2805_1_603 P f C) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg x) k → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec85815_2805_1_603 P f C) y l → @Eq.{1} Real y x → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec85815_2805_1_603 P f C) (Nat.add k l) Bool.false :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (f : Real) (C : OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.Setup P) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.ofEqRev (ec85815_2805_1_603 P f C)

theorem ec85815_2805_1_607 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (f : Real) (C : OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.Setup P) (x y : Real) (k l : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec85815_2805_1_603 P f C) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg x) k → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec85815_2805_1_603 P f C) y l → @LT.lt.{0} Real Real.instLT x y → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec85815_2805_1_603 P f C) (Nat.add k l) Bool.true :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (f : Real) (C : OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.Setup P) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.ofLT (ec85815_2805_1_603 P f C)

theorem ec85815_2805_1_608 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (f : Real) (C : OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.Setup P) (x y : Real) (k l : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec85815_2805_1_603 P f C) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg x) k → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec85815_2805_1_603 P f C) y l → @LE.le.{0} Real Real.instLE x y → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec85815_2805_1_603 P f C) (Nat.add k l) Bool.false :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (f : Real) (C : OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.Setup P) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.ofLE (ec85815_2805_1_603 P f C)

theorem ec85815_2805_1_609 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (f : Real) (C : OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.Setup P) (x y : Real) (k l : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec85815_2805_1_603 P f C) x k → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec85815_2805_1_603 P f C) y l → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec85815_2805_1_603 P f C) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.add x y) (Nat.add k l) :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (f : Real) (C : OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.Setup P) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.addP (ec85815_2805_1_603 P f C)

theorem ec85815_2805_1_610 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (f : Real) (C : OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.Setup P) (x : Real) (k n : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec85815_2805_1_603 P f C) x k → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec85815_2805_1_603 P f C) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale n x) (Nat.mul n k) :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (f : Real) (C : OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.Setup P) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.scaleP (ec85815_2805_1_603 P f C)

theorem ec85815_2805_1_613 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (f : Real) (C : OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.Setup P) (x : Real) (k n : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec85815_2805_1_603 P f C) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg x) k → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec85815_2805_1_603 P f C) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale n x)) (Nat.mul n k) :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (f : Real) (C : OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.Setup P) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.scaleM (ec85815_2805_1_603 P f C)

theorem ec85815_2805_1_614 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (f : Real) (C : OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.Setup P) (k : Nat) (s : Bool) (n : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec85815_2805_1_603 P f C) k s → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec85815_2805_1_603 P f C) (Nat.mul (Nat.succ n) k) s :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (f : Real) (C : OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.Setup P) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.mul (ec85815_2805_1_603 P f C)

theorem ec85815_2805_1_621 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (f : Real) (C : OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.Setup P), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 1312195009781985093353500) ec85815_2805_1_248 (ec85815_2805_1_599 P f C) ec85815_2805_1_243 (ec85815_2805_1_598 P f C) :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (f : Real) (C : OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.Setup P) ↦ ec85815_2805_1_602 P f C ec85815_2805_1_243 ec85815_2805_1_26 (ec85815_2805_1_598 P f C) (ec85815_2805_1_604 P f C)

theorem ec85815_2805_1_624 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (f : Real) (C : OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.Setup P), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 1312195009781985093353500) ec85815_2805_1_248 (ec85815_2805_1_599 P f C) ec85815_2805_1_239 (ec85815_2805_1_597 P f C) :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (f : Real) (C : OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.Setup P) ↦ ec85815_2805_1_602 P f C ec85815_2805_1_239 ec85815_2805_1_25 (ec85815_2805_1_597 P f C) (ec85815_2805_1_621 P f C)

theorem ec85815_2805_1_632 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (f : Real) (C : OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.Setup P), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 1312195009781985093353500) ec85815_2805_1_248 (ec85815_2805_1_599 P f C) ec85815_2805_1_237 (ec85815_2805_1_594 P f C) :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (f : Real) (C : OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.Setup P) ↦ ec85815_2805_1_602 P f C ec85815_2805_1_237 ec85815_2805_1_28 (ec85815_2805_1_594 P f C) (ec85815_2805_1_624 P f C)

theorem ec85815_2805_1_645 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (f : Real) (C : OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.Setup P), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 1312195009781985093353500) ec85815_2805_1_248 (ec85815_2805_1_599 P f C) ec85815_2805_1_232 (ec85815_2805_1_592 P f C) :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (f : Real) (C : OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.Setup P) ↦ ec85815_2805_1_602 P f C ec85815_2805_1_232 ec85815_2805_1_27 (ec85815_2805_1_592 P f C) (ec85815_2805_1_632 P f C)

theorem ec85815_2805_1_665 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (f : Real) (C : OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.Setup P), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 1312195009781985093353500) ec85815_2805_1_248 (ec85815_2805_1_599 P f C)) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg (ec85815_2805_1_189 P f C)) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.neg ec85815_2805_1_248 ec85815_2805_1_229) :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (f : Real) (C : OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.Setup P) ↦ ec85815_2805_1_601 P f C ec85815_2805_1_229 (ec85815_2805_1_189 P f C) (ec85815_2805_1_591 P f C) (ec85815_2805_1_645 P f C)

theorem ec85815_2805_1_667 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (f : Real) (C : OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.Setup P), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 1312195009781985093353500) ec85815_2805_1_248 (ec85815_2805_1_599 P f C) ec85815_2805_1_229 (ec85815_2805_1_591 P f C) :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (f : Real) (C : OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.Setup P) ↦ ec85815_2805_1_602 P f C ec85815_2805_1_229 (ec85815_2805_1_189 P f C) (ec85815_2805_1_591 P f C) (ec85815_2805_1_645 P f C)

theorem ec85815_2805_1_677 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (f : Real) (C : OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.Setup P), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec85815_2805_1_603 P f C) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale (nat_lit 65536) (ec85815_2805_1_189 P f C))) (Nat.mul (nat_lit 65536) ec85815_2805_1_379) :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (f : Real) (C : OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.Setup P) ↦ ec85815_2805_1_613 P f C (ec85815_2805_1_189 P f C) ec85815_2805_1_379 (nat_lit 65536) (ec85815_2805_1_665 P f C)

theorem ec85815_2805_1_685 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (f : Real) (C : OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.Setup P), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 1312195009781985093353500) ec85815_2805_1_248 (ec85815_2805_1_599 P f C) ec85815_2805_1_223 (ec85815_2805_1_588 P f C) :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (f : Real) (C : OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.Setup P) ↦ ec85815_2805_1_602 P f C ec85815_2805_1_223 (ec85815_2805_1_64 P) (ec85815_2805_1_588 P f C) (ec85815_2805_1_667 P f C)

theorem ec85815_2805_1_687 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (f : Real) (C : OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.Setup P), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 1312195009781985093353500) ec85815_2805_1_248 (ec85815_2805_1_599 P f C)) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg (ec85815_2805_1_64 P)) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.neg ec85815_2805_1_248 ec85815_2805_1_223) :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (f : Real) (C : OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.Setup P) ↦ ec85815_2805_1_601 P f C ec85815_2805_1_223 (ec85815_2805_1_64 P) (ec85815_2805_1_588 P f C) (ec85815_2805_1_667 P f C)

theorem ec85815_2805_1_694 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (f : Real) (C : OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.Setup P), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec85815_2805_1_603 P f C) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.add (ec85815_2805_1_185 P f C) ec85815_2805_1_67) ec85815_2805_1_427 → @LT.lt.{0} Real Real.instLT (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale (nat_lit 65536) (ec85815_2805_1_189 P f C)) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.add (ec85815_2805_1_185 P f C) ec85815_2805_1_67) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec85815_2805_1_603 P f C) (Nat.add ec85815_2805_1_385 ec85815_2805_1_427) Bool.true :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (f : Real) (C : OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.Setup P) ↦ ec85815_2805_1_607 P f C (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale (nat_lit 65536) (ec85815_2805_1_189 P f C)) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.add (ec85815_2805_1_185 P f C) ec85815_2805_1_67) ec85815_2805_1_385 ec85815_2805_1_427 (ec85815_2805_1_677 P f C)

theorem ec85815_2805_1_701 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (f : Real) (C : OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.Setup P), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec85815_2805_1_603 P f C) (ec85815_2805_1_32 P) ec85815_2805_1_287 → @LE.le.{0} Real Real.instLE (ec85815_2805_1_64 P) (ec85815_2805_1_32 P) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec85815_2805_1_603 P f C) (Nat.add ec85815_2805_1_375 ec85815_2805_1_287) Bool.false :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (f : Real) (C : OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.Setup P) ↦ ec85815_2805_1_608 P f C (ec85815_2805_1_64 P) (ec85815_2805_1_32 P) ec85815_2805_1_375 ec85815_2805_1_287 (ec85815_2805_1_687 P f C)

theorem ec85815_2805_1_708 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (f : Real) (C : OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.Setup P), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 1312195009781985093353500) ec85815_2805_1_248 (ec85815_2805_1_599 P f C) ec85815_2805_1_219 (ec85815_2805_1_584 P f C) :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (f : Real) (C : OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.Setup P) ↦ ec85815_2805_1_602 P f C ec85815_2805_1_219 ec85815_2805_1_151 (ec85815_2805_1_584 P f C) (ec85815_2805_1_685 P f C)

theorem ec85815_2805_1_731 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (f : Real) (C : OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.Setup P), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 1312195009781985093353500) ec85815_2805_1_248 (ec85815_2805_1_599 P f C) ec85815_2805_1_215 (ec85815_2805_1_583 P f C) :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (f : Real) (C : OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.Setup P) ↦ ec85815_2805_1_602 P f C ec85815_2805_1_215 (ec85815_2805_1_2 f) (ec85815_2805_1_583 P f C) (ec85815_2805_1_708 P f C)

theorem ec85815_2805_1_751 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (f : Real) (C : OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.Setup P), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 1312195009781985093353500) ec85815_2805_1_248 (ec85815_2805_1_599 P f C) ec85815_2805_1_204 (ec85815_2805_1_582 P f C) :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (f : Real) (C : OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.Setup P) ↦ ec85815_2805_1_602 P f C ec85815_2805_1_204 (ec85815_2805_1_66 P C) (ec85815_2805_1_582 P f C) (ec85815_2805_1_731 P f C)

theorem ec85815_2805_1_762 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (f : Real) (C : OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.Setup P), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 1312195009781985093353500) ec85815_2805_1_248 (ec85815_2805_1_599 P f C) ec85815_2805_1_195 (ec85815_2805_1_581 P f C) :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (f : Real) (C : OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.Setup P) ↦ ec85815_2805_1_602 P f C ec85815_2805_1_195 (ec85815_2805_1_120 f) (ec85815_2805_1_581 P f C) (ec85815_2805_1_751 P f C)

theorem ec85815_2805_1_772 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (f : Real) (C : OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.Setup P), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 1312195009781985093353500) ec85815_2805_1_248 (ec85815_2805_1_599 P f C) ec85815_2805_1_192 (ec85815_2805_1_565 P f C) :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (f : Real) (C : OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.Setup P) ↦ ec85815_2805_1_602 P f C ec85815_2805_1_192 (ec85815_2805_1_165 P f C) (ec85815_2805_1_565 P f C) (ec85815_2805_1_762 P f C)

theorem ec85815_2805_1_781 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (f : Real) (C : OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.Setup P), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 1312195009781985093353500) ec85815_2805_1_248 (ec85815_2805_1_599 P f C) ec85815_2805_1_188 (ec85815_2805_1_560 P f C) :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (f : Real) (C : OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.Setup P) ↦ ec85815_2805_1_602 P f C ec85815_2805_1_188 (ec85815_2805_1_131 P) (ec85815_2805_1_560 P f C) (ec85815_2805_1_772 P f C)

theorem ec85815_2805_1_789 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (f : Real) (C : OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.Setup P), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 1312195009781985093353500) ec85815_2805_1_248 (ec85815_2805_1_599 P f C) ec85815_2805_1_183 (ec85815_2805_1_557 P f C) :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (f : Real) (C : OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.Setup P) ↦ ec85815_2805_1_602 P f C ec85815_2805_1_183 (ec85815_2805_1_116 P) (ec85815_2805_1_557 P f C) (ec85815_2805_1_781 P f C)

theorem ec85815_2805_1_803 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (f : Real) (C : OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.Setup P), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 1312195009781985093353500) ec85815_2805_1_248 (ec85815_2805_1_599 P f C) ec85815_2805_1_178 (ec85815_2805_1_556 P f C) :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (f : Real) (C : OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.Setup P) ↦ ec85815_2805_1_602 P f C ec85815_2805_1_178 (ec85815_2805_1_38 P) (ec85815_2805_1_556 P f C) (ec85815_2805_1_789 P f C)

theorem ec85815_2805_1_817 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (f : Real) (C : OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.Setup P), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 1312195009781985093353500) ec85815_2805_1_248 (ec85815_2805_1_599 P f C) ec85815_2805_1_174 (ec85815_2805_1_552 P f C) :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (f : Real) (C : OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.Setup P) ↦ ec85815_2805_1_602 P f C ec85815_2805_1_174 (ec85815_2805_1_29 P) (ec85815_2805_1_552 P f C) (ec85815_2805_1_803 P f C)

theorem ec85815_2805_1_833 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (f : Real) (C : OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.Setup P), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 1312195009781985093353500) ec85815_2805_1_248 (ec85815_2805_1_599 P f C) ec85815_2805_1_164 (ec85815_2805_1_549 P f C) :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (f : Real) (C : OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.Setup P) ↦ ec85815_2805_1_602 P f C ec85815_2805_1_164 (ec85815_2805_1_126 P) (ec85815_2805_1_549 P f C) (ec85815_2805_1_817 P f C)

theorem ec85815_2805_1_842 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (f : Real) (C : OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.Setup P), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 1312195009781985093353500) ec85815_2805_1_248 (ec85815_2805_1_599 P f C) ec85815_2805_1_162 (ec85815_2805_1_545 P f C) :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (f : Real) (C : OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.Setup P) ↦ ec85815_2805_1_602 P f C ec85815_2805_1_162 (ec85815_2805_1_160 P f C) (ec85815_2805_1_545 P f C) (ec85815_2805_1_833 P f C)

theorem ec85815_2805_1_851 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (f : Real) (C : OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.Setup P), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 1312195009781985093353500) ec85815_2805_1_248 (ec85815_2805_1_599 P f C)) (ec85815_2805_1_185 P f C) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.pos ec85815_2805_1_248 ec85815_2805_1_158) :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (f : Real) (C : OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.Setup P) ↦ ec85815_2805_1_600 P f C ec85815_2805_1_158 (ec85815_2805_1_185 P f C) (ec85815_2805_1_544 P f C) (ec85815_2805_1_842 P f C)

theorem ec85815_2805_1_853 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (f : Real) (C : OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.Setup P), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 1312195009781985093353500) ec85815_2805_1_248 (ec85815_2805_1_599 P f C) ec85815_2805_1_158 (ec85815_2805_1_544 P f C) :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (f : Real) (C : OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.Setup P) ↦ ec85815_2805_1_602 P f C ec85815_2805_1_158 (ec85815_2805_1_185 P f C) (ec85815_2805_1_544 P f C) (ec85815_2805_1_842 P f C)

theorem ec85815_2805_1_856 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (f : Real) (C : OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.Setup P), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec85815_2805_1_603 P f C) ec85815_2805_1_67 ec85815_2805_1_265 → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec85815_2805_1_603 P f C) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.add (ec85815_2805_1_185 P f C) ec85815_2805_1_67) (Nat.add ec85815_2805_1_327 ec85815_2805_1_265) :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (f : Real) (C : OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.Setup P) ↦ ec85815_2805_1_609 P f C (ec85815_2805_1_185 P f C) ec85815_2805_1_67 ec85815_2805_1_327 ec85815_2805_1_265 (ec85815_2805_1_851 P f C)

theorem ec85815_2805_1_862 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (f : Real) (C : OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.Setup P), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 1312195009781985093353500) ec85815_2805_1_248 (ec85815_2805_1_599 P f C) ec85815_2805_1_150 (ec85815_2805_1_537 P f C) :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (f : Real) (C : OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.Setup P) ↦ ec85815_2805_1_602 P f C ec85815_2805_1_150 (ec85815_2805_1_139 P) (ec85815_2805_1_537 P f C) (ec85815_2805_1_853 P f C)

theorem ec85815_2805_1_868 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (f : Real) (C : OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.Setup P), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 1312195009781985093353500) ec85815_2805_1_248 (ec85815_2805_1_599 P f C) ec85815_2805_1_146 (ec85815_2805_1_533 P f C) :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (f : Real) (C : OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.Setup P) ↦ ec85815_2805_1_602 P f C ec85815_2805_1_146 (ec85815_2805_1_148 P) (ec85815_2805_1_533 P f C) (ec85815_2805_1_862 P f C)

theorem ec85815_2805_1_877 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (f : Real) (C : OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.Setup P), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 1312195009781985093353500) ec85815_2805_1_248 (ec85815_2805_1_599 P f C) ec85815_2805_1_135 (ec85815_2805_1_523 P f C) :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (f : Real) (C : OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.Setup P) ↦ ec85815_2805_1_602 P f C ec85815_2805_1_135 (ec85815_2805_1_168 P) (ec85815_2805_1_523 P f C) (ec85815_2805_1_868 P f C)

theorem ec85815_2805_1_878 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (f : Real) (C : OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.Setup P), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 1312195009781985093353500) ec85815_2805_1_248 (ec85815_2805_1_599 P f C)) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg (ec85815_2805_1_168 P)) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.neg ec85815_2805_1_248 ec85815_2805_1_135) :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (f : Real) (C : OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.Setup P) ↦ ec85815_2805_1_601 P f C ec85815_2805_1_135 (ec85815_2805_1_168 P) (ec85815_2805_1_523 P f C) (ec85815_2805_1_868 P f C)

theorem ec85815_2805_1_885 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (f : Real) (C : OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.Setup P), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec85815_2805_1_603 P f C) (ec85815_2805_1_175 P) ec85815_2805_1_318 → @Eq.{1} Real (ec85815_2805_1_175 P) (ec85815_2805_1_168 P) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec85815_2805_1_603 P f C) (Nat.add ec85815_2805_1_320 ec85815_2805_1_318) Bool.false :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (f : Real) (C : OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.Setup P) ↦ ec85815_2805_1_606 P f C (ec85815_2805_1_168 P) (ec85815_2805_1_175 P) ec85815_2805_1_320 ec85815_2805_1_318 (ec85815_2805_1_878 P f C)

theorem ec85815_2805_1_886 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (f : Real) (C : OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.Setup P), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 1312195009781985093353500) ec85815_2805_1_248 (ec85815_2805_1_599 P f C)) (ec85815_2805_1_175 P) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.pos ec85815_2805_1_248 ec85815_2805_1_127) :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (f : Real) (C : OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.Setup P) ↦ ec85815_2805_1_600 P f C ec85815_2805_1_127 (ec85815_2805_1_175 P) (ec85815_2805_1_512 P f C) (ec85815_2805_1_877 P f C)

theorem ec85815_2805_1_888 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (f : Real) (C : OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.Setup P), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 1312195009781985093353500) ec85815_2805_1_248 (ec85815_2805_1_599 P f C) ec85815_2805_1_127 (ec85815_2805_1_512 P f C) :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (f : Real) (C : OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.Setup P) ↦ ec85815_2805_1_602 P f C ec85815_2805_1_127 (ec85815_2805_1_175 P) (ec85815_2805_1_512 P f C) (ec85815_2805_1_877 P f C)

theorem ec85815_2805_1_894 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (f : Real) (C : OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.Setup P), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 1312195009781985093353500) ec85815_2805_1_248 (ec85815_2805_1_599 P f C) ec85815_2805_1_106 (ec85815_2805_1_503 P f C) :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (f : Real) (C : OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.Setup P) ↦ ec85815_2805_1_602 P f C ec85815_2805_1_106 (ec85815_2805_1_113 P) (ec85815_2805_1_503 P f C) (ec85815_2805_1_888 P f C)

theorem ec85815_2805_1_901 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (f : Real) (C : OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.Setup P), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 1312195009781985093353500) ec85815_2805_1_248 (ec85815_2805_1_599 P f C) ec85815_2805_1_101 (ec85815_2805_1_495 P f C) :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (f : Real) (C : OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.Setup P) ↦ ec85815_2805_1_602 P f C ec85815_2805_1_101 (ec85815_2805_1_132 P) (ec85815_2805_1_495 P f C) (ec85815_2805_1_894 P f C)

theorem ec85815_2805_1_907 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (f : Real) (C : OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.Setup P), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 1312195009781985093353500) ec85815_2805_1_248 (ec85815_2805_1_599 P f C) ec85815_2805_1_99 (ec85815_2805_1_478 P f C) :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (f : Real) (C : OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.Setup P) ↦ ec85815_2805_1_602 P f C ec85815_2805_1_99 (ec85815_2805_1_153 P) (ec85815_2805_1_478 P f C) (ec85815_2805_1_901 P f C)

theorem ec85815_2805_1_910 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (f : Real) (C : OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.Setup P), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 1312195009781985093353500) ec85815_2805_1_248 (ec85815_2805_1_599 P f C) ec85815_2805_1_96 (ec85815_2805_1_442 P f C) :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (f : Real) (C : OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.Setup P) ↦ ec85815_2805_1_602 P f C ec85815_2805_1_96 (ec85815_2805_1_159 P) (ec85815_2805_1_442 P f C) (ec85815_2805_1_907 P f C)

theorem ec85815_2805_1_913 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (f : Real) (C : OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.Setup P), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 1312195009781985093353500) ec85815_2805_1_248 (ec85815_2805_1_599 P f C)) (ec85815_2805_1_32 P) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.pos ec85815_2805_1_248 ec85815_2805_1_82) :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (f : Real) (C : OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.Setup P) ↦ ec85815_2805_1_600 P f C ec85815_2805_1_82 (ec85815_2805_1_32 P) (ec85815_2805_1_429 P f C) (ec85815_2805_1_910 P f C)

theorem ec85815_2805_1_914 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (f : Real) (C : OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.Setup P), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 1312195009781985093353500) ec85815_2805_1_248 (ec85815_2805_1_599 P f C) ec85815_2805_1_82 (ec85815_2805_1_429 P f C) :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (f : Real) (C : OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.Setup P) ↦ ec85815_2805_1_602 P f C ec85815_2805_1_82 (ec85815_2805_1_32 P) (ec85815_2805_1_429 P f C) (ec85815_2805_1_910 P f C)

theorem ec85815_2805_1_919 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (f : Real) (C : OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.Setup P), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 1312195009781985093353500) ec85815_2805_1_248 (ec85815_2805_1_599 P f C) ec85815_2805_1_70 (ec85815_2805_1_331 P f C) :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (f : Real) (C : OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.Setup P) ↦ ec85815_2805_1_602 P f C ec85815_2805_1_70 (ec85815_2805_1_238 P f C) (ec85815_2805_1_331 P f C) (ec85815_2805_1_914 P f C)

theorem ec85815_2805_1_920 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (f : Real) (C : OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.Setup P), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 1312195009781985093353500) ec85815_2805_1_248 (ec85815_2805_1_599 P f C)) (ec85815_2805_1_238 P f C) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.pos ec85815_2805_1_248 ec85815_2805_1_70) :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (f : Real) (C : OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.Setup P) ↦ ec85815_2805_1_600 P f C ec85815_2805_1_70 (ec85815_2805_1_238 P f C) (ec85815_2805_1_331 P f C) (ec85815_2805_1_914 P f C)

theorem ec85815_2805_1_921 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (f : Real) (C : OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.Setup P), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 1312195009781985093353500) ec85815_2805_1_248 (ec85815_2805_1_599 P f C)) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg (ec85815_2805_1_191 P f C)) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.neg ec85815_2805_1_248 ec85815_2805_1_65) :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (f : Real) (C : OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.Setup P) ↦ ec85815_2805_1_601 P f C ec85815_2805_1_65 (ec85815_2805_1_191 P f C) (ec85815_2805_1_198 P) (ec85815_2805_1_919 P f C)

theorem ec85815_2805_1_923 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (f : Real) (C : OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.Setup P), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 1312195009781985093353500) ec85815_2805_1_248 (ec85815_2805_1_599 P f C) ec85815_2805_1_65 (ec85815_2805_1_198 P) :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (f : Real) (C : OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.Setup P) ↦ ec85815_2805_1_602 P f C ec85815_2805_1_65 (ec85815_2805_1_191 P f C) (ec85815_2805_1_198 P) (ec85815_2805_1_919 P f C)

theorem ec85815_2805_1_926 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (f : Real) (C : OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.Setup P), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 1312195009781985093353500) ec85815_2805_1_248 (ec85815_2805_1_599 P f C) ec85815_2805_1_42 ec85815_2805_1_179 :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (f : Real) (C : OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.Setup P) ↦ ec85815_2805_1_602 P f C ec85815_2805_1_42 (OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters.X P) ec85815_2805_1_179 (ec85815_2805_1_923 P f C)

theorem ec85815_2805_1_930 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (f : Real) (C : OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.Setup P), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec85815_2805_1_603 P f C) (ec85815_2805_1_238 P f C) ec85815_2805_1_284 → @LT.lt.{0} Real Real.instLT (ec85815_2805_1_191 P f C) (ec85815_2805_1_238 P f C) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec85815_2805_1_603 P f C) (Nat.add ec85815_2805_1_281 ec85815_2805_1_284) Bool.true :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (f : Real) (C : OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.Setup P) ↦ ec85815_2805_1_607 P f C (ec85815_2805_1_191 P f C) (ec85815_2805_1_238 P f C) ec85815_2805_1_281 ec85815_2805_1_284 (ec85815_2805_1_921 P f C)

theorem ec85815_2805_1_932 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (f : Real) (C : OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.Setup P), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 1312195009781985093353500) ec85815_2805_1_248 (ec85815_2805_1_599 P f C)) ec85815_2805_1_122 (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.pos ec85815_2805_1_248 ec85815_2805_1_24) :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (f : Real) (C : OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.Setup P) ↦ ec85815_2805_1_600 P f C ec85815_2805_1_24 ec85815_2805_1_122 ec85815_2805_1_86 (ec85815_2805_1_926 P f C)

theorem ec85815_2805_1_934 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (f : Real) (C : OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.Setup P), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 1312195009781985093353500) ec85815_2805_1_248 (ec85815_2805_1_599 P f C) ec85815_2805_1_24 ec85815_2805_1_86 :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (f : Real) (C : OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.Setup P) ↦ ec85815_2805_1_602 P f C ec85815_2805_1_24 ec85815_2805_1_122 ec85815_2805_1_86 (ec85815_2805_1_926 P f C)

theorem ec85815_2805_1_937 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (f : Real) (C : OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.Setup P), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 1312195009781985093353500) ec85815_2805_1_248 (ec85815_2805_1_599 P f C)) ec85815_2805_1_52 (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.pos ec85815_2805_1_248 (nat_lit 1)) :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (f : Real) (C : OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.Setup P) ↦ ec85815_2805_1_600 P f C (nat_lit 1) ec85815_2805_1_52 (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.nil (nat_lit 1312195009781985093353500)) (ec85815_2805_1_934 P f C)

theorem ec85815_2805_1_938 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (f : Real) (C : OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.Setup P), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 1312195009781985093353500) ec85815_2805_1_248 (ec85815_2805_1_599 P f C)) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg ec85815_2805_1_52) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.neg ec85815_2805_1_248 (nat_lit 1)) :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (f : Real) (C : OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.Setup P) ↦ ec85815_2805_1_601 P f C (nat_lit 1) ec85815_2805_1_52 (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.nil (nat_lit 1312195009781985093353500)) (ec85815_2805_1_934 P f C)

theorem ec85815_2805_1_940 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (f : Real) (C : OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.Setup P), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec85815_2805_1_603 P f C) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale (nat_lit 100) ec85815_2805_1_122) (Nat.mul (nat_lit 100) ec85815_2805_1_262) :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (f : Real) (C : OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.Setup P) ↦ ec85815_2805_1_610 P f C ec85815_2805_1_122 ec85815_2805_1_262 (nat_lit 100) (ec85815_2805_1_932 P f C)

theorem ec85815_2805_1_946 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (f : Real) (C : OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.Setup P), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec85815_2805_1_603 P f C) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale (nat_lit 69) ec85815_2805_1_52)) (Nat.mul (nat_lit 69) ec85815_2805_1_256) :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (f : Real) (C : OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.Setup P) ↦ ec85815_2805_1_613 P f C ec85815_2805_1_52 ec85815_2805_1_256 (nat_lit 69) (ec85815_2805_1_938 P f C)

theorem ec85815_2805_1_947 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (f : Real) (C : OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.Setup P), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec85815_2805_1_603 P f C) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale (nat_lit 1048576) ec85815_2805_1_52) (Nat.mul (nat_lit 1048576) ec85815_2805_1_257) :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (f : Real) (C : OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.Setup P) ↦ ec85815_2805_1_610 P f C ec85815_2805_1_52 ec85815_2805_1_257 (nat_lit 1048576) (ec85815_2805_1_937 P f C)

theorem ec85815_2805_1_951 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (f : Real) (C : OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.Setup P), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec85815_2805_1_603 P f C) ec85815_2805_1_140 ec85815_2805_1_272 → @LT.lt.{0} Real Real.instLT ec85815_2805_1_69 ec85815_2805_1_140 → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec85815_2805_1_603 P f C) (Nat.add ec85815_2805_1_261 ec85815_2805_1_272) Bool.true :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (f : Real) (C : OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.Setup P) ↦ ec85815_2805_1_607 P f C ec85815_2805_1_69 ec85815_2805_1_140 ec85815_2805_1_261 ec85815_2805_1_272 (ec85815_2805_1_946 P f C)

theorem ec85815_2805_1_968 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (f : Real) (C : OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.Setup P), @LE.le.{0} Real Real.instLE (ec85815_2805_1_64 P) (ec85815_2805_1_32 P) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec85815_2805_1_603 P f C) (Nat.add ec85815_2805_1_375 ec85815_2805_1_287) Bool.false :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (f : Real) (C : OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.Setup P) ↦ ec85815_2805_1_701 P f C (ec85815_2805_1_913 P f C)

theorem ec85815_2805_1_969 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (f : Real) (C : OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.Setup P), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec85815_2805_1_603 P f C) (Nat.add ec85815_2805_1_375 ec85815_2805_1_287) Bool.false :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (f : Real) (C : OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.Setup P) ↦ ec85815_2805_1_968 P f C (ec85815_2805_1_590 P)

theorem ec85815_2805_1_977 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (f : Real) (C : OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.Setup P), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec85815_2805_1_603 P f C) (Nat.mul (Nat.succ (nat_lit 6473924459405875609599)) ec85815_2805_1_451) Bool.false :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (f : Real) (C : OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.Setup P) ↦ ec85815_2805_1_614 P f C ec85815_2805_1_451 Bool.false (nat_lit 6473924459405875609599) (ec85815_2805_1_969 P f C)

theorem ec85815_2805_1_1005 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (f : Real) (C : OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.Setup P), @Eq.{1} Real (ec85815_2805_1_175 P) (ec85815_2805_1_168 P) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec85815_2805_1_603 P f C) (Nat.add ec85815_2805_1_320 ec85815_2805_1_318) Bool.false :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (f : Real) (C : OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.Setup P) ↦ ec85815_2805_1_885 P f C (ec85815_2805_1_886 P f C)

theorem ec85815_2805_1_1006 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (f : Real) (C : OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.Setup P), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec85815_2805_1_603 P f C) (Nat.add ec85815_2805_1_320 ec85815_2805_1_318) Bool.false :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (f : Real) (C : OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.Setup P) ↦ ec85815_2805_1_1005 P f C (ec85815_2805_1_169 P).2

theorem ec85815_2805_1_1010 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (f : Real) (C : OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.Setup P), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec85815_2805_1_603 P f C) (Nat.mul (Nat.succ (nat_lit 429496729599999)) ec85815_2805_1_435) Bool.false :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (f : Real) (C : OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.Setup P) ↦ ec85815_2805_1_614 P f C ec85815_2805_1_435 Bool.false (nat_lit 429496729599999) (ec85815_2805_1_1006 P f C)

theorem ec85815_2805_1_1019 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (f : Real) (C : OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.Setup P), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec85815_2805_1_603 P f C) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.add (ec85815_2805_1_185 P f C) ec85815_2805_1_67) (Nat.add ec85815_2805_1_327 ec85815_2805_1_265) :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (f : Real) (C : OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.Setup P) ↦ ec85815_2805_1_856 P f C (ec85815_2805_1_947 P f C)

theorem ec85815_2805_1_1033 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (f : Real) (C : OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.Setup P), @LT.lt.{0} Real Real.instLT (ec85815_2805_1_191 P f C) (ec85815_2805_1_238 P f C) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec85815_2805_1_603 P f C) (Nat.add ec85815_2805_1_281 ec85815_2805_1_284) Bool.true :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (f : Real) (C : OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.Setup P) ↦ ec85815_2805_1_930 P f C (ec85815_2805_1_920 P f C)

theorem ec85815_2805_1_1036 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (f : Real) (C : OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.Setup P), @LT.lt.{0} Real Real.instLT (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale (nat_lit 65536) (ec85815_2805_1_189 P f C)) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.add (ec85815_2805_1_185 P f C) ec85815_2805_1_67) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec85815_2805_1_603 P f C) (Nat.add ec85815_2805_1_385 ec85815_2805_1_427) Bool.true :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (f : Real) (C : OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.Setup P) ↦ ec85815_2805_1_694 P f C (ec85815_2805_1_1019 P f C)

theorem ec85815_2805_1_1037 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (f : Real) (C : OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.Setup P), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec85815_2805_1_603 P f C) (Nat.add ec85815_2805_1_385 ec85815_2805_1_427) Bool.true :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (f : Real) (C : OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.Setup P) ↦ ec85815_2805_1_1036 P f C ((OAI.NumberTheory.Transcendence.Arith.Scl.Rules.log_rules Bool.false (ec85815_2805_1_185 P f C)).2.1 (ec85815_2805_1_181 P f C).1)

theorem ec85815_2805_1_1038 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (f : Real) (C : OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.Setup P), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec85815_2805_1_603 P f C) ec85815_2805_1_457 Bool.false → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec85815_2805_1_603 P f C) (Nat.add ec85815_2805_1_498 ec85815_2805_1_457) (Bool.or Bool.true Bool.false) :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (f : Real) (C : OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.Setup P) ↦ ec85815_2805_1_605 P f C ec85815_2805_1_498 ec85815_2805_1_457 Bool.true Bool.false (ec85815_2805_1_1037 P f C)

theorem ec85815_2805_1_1039 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (f : Real) (C : OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.Setup P), @LT.lt.{0} Real Real.instLT ec85815_2805_1_69 ec85815_2805_1_140 → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec85815_2805_1_603 P f C) (Nat.add ec85815_2805_1_261 ec85815_2805_1_272) Bool.true :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (f : Real) (C : OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.Setup P) ↦ ec85815_2805_1_951 P f C (ec85815_2805_1_940 P f C)

theorem ec85815_2805_1_1040 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (f : Real) (C : OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.Setup P), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec85815_2805_1_603 P f C) (Nat.add ec85815_2805_1_261 ec85815_2805_1_272) Bool.true :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (f : Real) (C : OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.Setup P) ↦ ec85815_2805_1_1039 P f C OAI.NumberTheory.Transcendence.Arith.Scl.Rules.log_two_false.1

theorem ec85815_2805_1_1041 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (f : Real) (C : OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.Setup P), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec85815_2805_1_603 P f C) (Nat.mul (Nat.succ (nat_lit 1289727138397264281599)) ec85815_2805_1_407) Bool.true :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (f : Real) (C : OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.Setup P) ↦ ec85815_2805_1_614 P f C ec85815_2805_1_407 Bool.true (nat_lit 1289727138397264281599) (ec85815_2805_1_1040 P f C)

theorem ec85815_2805_1_1044 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (f : Real) (C : OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.Setup P), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec85815_2805_1_603 P f C) ec85815_2805_1_416 Bool.true → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec85815_2805_1_603 P f C) (Nat.add ec85815_2805_1_410 ec85815_2805_1_416) (Bool.or Bool.true Bool.true) :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (f : Real) (C : OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.Setup P) ↦ ec85815_2805_1_605 P f C ec85815_2805_1_410 ec85815_2805_1_416 Bool.true Bool.true (ec85815_2805_1_1041 P f C)

theorem ec85815_2805_1_1067 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (f : Real) (C : OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.Setup P), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec85815_2805_1_603 P f C) (Nat.add ec85815_2805_1_498 ec85815_2805_1_457) (Bool.or Bool.true Bool.false) :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (f : Real) (C : OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.Setup P) ↦ ec85815_2805_1_1038 P f C (ec85815_2805_1_977 P f C)

theorem ec85815_2805_1_1068 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (f : Real) (C : OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.Setup P), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec85815_2805_1_603 P f C) ec85815_2805_1_554 Bool.false → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec85815_2805_1_603 P f C) (Nat.add ec85815_2805_1_535 ec85815_2805_1_554) (Bool.or Bool.true Bool.false) :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (f : Real) (C : OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.Setup P) ↦ ec85815_2805_1_605 P f C ec85815_2805_1_535 ec85815_2805_1_554 Bool.true Bool.false (ec85815_2805_1_1067 P f C)

end OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport
end
end

section
-- module Solutions.OAIQ844VE.EffectiveVojta_Obstruction_SmallMasks
attribute [-instance] _root_.AlgebraicGeometry.AffineSpace.instSmoothOverSchemeInferInstanceOverClass_solutions _root_.AlgebraicGeometry.IsSchemeTheoreticallyDominant.instToImage_solutions _root_.AlgebraicGeometry.Scheme.IdealSheafData.instIsIntegralSubschemeVanishingIdealClosureCarrierCarrierCommRingCatSingletonSet_solutions _root_.AlgebraicGeometry.Scheme.IdealSheafData.instIsReducedSubschemeVanishingIdeal_solutions _root_.AlgebraicGeometry.flat_fromSpecStalk _root_.DualNumber.localRing _root_.OAI.NumberTheory.ABC.Scale.instNeZeroNatMstar _root_.OAI.NumberTheory.ABC.Scale.instNeZeroNatN _root_.OAI.NumberTheory.ABC.Scale.instNeZeroNatN_1 _root_.OAI.NumberTheory.EffectiveVojta.ManySortedModel.Cost.instLattice _root_.OAI.NumberTheory.Transcendence.Deep.instPreservesLimitsOfShapeArrowLeftFunc_solutions _root_.OAI.NumberTheory.Transcendence.Deep.instPreservesLimitsOfShapeArrowRightFunc_solutions _root_.OAI.NumberTheory.Transcendence.GA.Piece.instIntCastDeg0 _root_.OAI.NumberTheory.Transcendence.GA.Piece.instMulDeg0 _root_.OAI.NumberTheory.Transcendence.GA.Piece.instNatCastDeg0 _root_.OAI.NumberTheory.Transcendence.GA.Piece.instPowDeg0Nat _root_.OAI.NumberTheory.Transcendence.PrelogSh.instPowOverNat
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

theorem ec98142_1129_1_1 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters), And (@LE.le.{0} Real Real.instLE (@HPow.hPow.{0, 0, 0} Real Nat Real (@instHPow.{0, 0} Real Nat (@NPow.toPow.{0} Real (@Monoid.toNPow.{0} Real Real.instMonoid))) (OAI.NumberTheory.ABC.Scale.S (OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters.σ P)) (@OfNat.ofNat.{0} Nat (nat_lit 300) (instOfNatNat (nat_lit 300)))) (OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters.X P)) (@LE.le.{0} Real Real.instLE (Real.exp (@HMul.hMul.{0, 0, 0} Real Real Real (@instHMul.{0} Real Real.instMul) (@OfNat.ofNat.{0} Real (nat_lit 10000) (@instOfNatAtLeastTwo.{0} Real (nat_lit 10000) Real.instNatCast (@Nat.instAtLeastTwoHAddOfNat (@OfNat.ofNat.{0} Nat (nat_lit 9999) (instOfNatNat (nat_lit 9999))) (@Nat.instNeZeroSucc (@OfNat.ofNat.{0} Nat (nat_lit 9998) (instOfNatNat (nat_lit 9998))))))) (OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters.X P))) (OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters.H P)) :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) ↦ (OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.scale_bounds P).2.2

theorem ec98142_1129_1_294 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (i : OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.Label P) (z : Int), @Eq.{1} Real (@Int.cast.{0} Real Real.instIntCast (@abs.{0} Int instLatticeInt Int.instAddGroup (ec98142_1129_1_293 P i z))) (@abs.{0} Real Real.lattice Real.instAddGroup (@Int.cast.{0} Real Real.instIntCast (ec98142_1129_1_293 P i z))) :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (i : OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.Label P) (z : Int) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Rules.int_abs (ec98142_1129_1_293 P i z)

@[reducible] noncomputable def ec98142_1129_1_321 :
    Nat → Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.pos ec98142_1129_1_313

theorem ec98142_1129_1_322 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters), And (@LT.lt.{0} Real Real.instLT (@OfNat.ofNat.{0} Real (nat_lit 0) (@Zero.toOfNat0.{0} Real Real.instZero)) (Real.exp (ec98142_1129_1_310 P))) (@Eq.{1} Real (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.false (Real.exp (ec98142_1129_1_310 P))) (ec98142_1129_1_310 P)) :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Rules.exp_false (ec98142_1129_1_310 P)

@[reducible] noncomputable def ec98142_1129_1_326 :
    Nat → Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.neg ec98142_1129_1_313

@[reducible] noncomputable def ec98142_1129_1_369 :
    Nat :=
  ec98142_1129_1_326 ec98142_1129_1_115

@[reducible] noncomputable def ec98142_1129_1_400 :
    Nat :=
  ec98142_1129_1_321 ec98142_1129_1_206

@[reducible] noncomputable def ec98142_1129_1_415 :
    Nat :=
  ec98142_1129_1_326 ec98142_1129_1_231

@[reducible] noncomputable def ec98142_1129_1_464 :
    Nat :=
  ec98142_1129_1_321 ec98142_1129_1_285

theorem ec98142_1129_1_480 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters), @LT.lt.{0} Real Real.instLT OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.zero (OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters.H P) :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.chainSW OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.zero (Real.exp (ec98142_1129_1_292 P)) (OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters.H P) (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.exp_false (ec98142_1129_1_292 P)).1 (ec98142_1129_1_1 P).2

@[reducible] noncomputable def ec98142_1129_1_500 :
    Nat :=
  Nat.add ec98142_1129_1_369 ec98142_1129_1_400

@[reducible] noncomputable def ec98142_1129_1_525 :
    Nat :=
  Nat.add ec98142_1129_1_415 ec98142_1129_1_464

@[reducible] noncomputable def ec98142_1129_1_528 :
    Nat :=
  ec98142_1129_1_5 ec98142_1129_1_525

theorem ec98142_1129_1_588 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (i : OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.Label P) (z : Int) (x y : Real) (k l : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec98142_1129_1_582 P i z) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg x) k → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec98142_1129_1_582 P i z) y l → @Eq.{1} Real x y → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec98142_1129_1_582 P i z) (Nat.add k l) Bool.false :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (i : OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.Label P) (z : Int) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.ofEq (ec98142_1129_1_582 P i z)

theorem ec98142_1129_1_612 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (i : OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.Label P) (k : Nat) (s : Bool) (n : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec98142_1129_1_604 P i) k s → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec98142_1129_1_604 P i) (Nat.mul (Nat.succ n) k) s :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (i : OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.Label P) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.mul (ec98142_1129_1_604 P i)

end OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport
end
end

section
-- module Solutions.OAIQ844VE.EffectiveVojta_Obstruction_Padding
attribute [-instance] _root_.AlgebraicGeometry.AffineSpace.instSmoothOverSchemeInferInstanceOverClass_solutions _root_.AlgebraicGeometry.IsSchemeTheoreticallyDominant.instToImage_solutions _root_.AlgebraicGeometry.Scheme.IdealSheafData.instIsIntegralSubschemeVanishingIdealClosureCarrierCarrierCommRingCatSingletonSet_solutions _root_.AlgebraicGeometry.Scheme.IdealSheafData.instIsReducedSubschemeVanishingIdeal_solutions _root_.AlgebraicGeometry.flat_fromSpecStalk _root_.DualNumber.localRing _root_.OAI.NumberTheory.Transcendence.Deep.instPreservesLimitsOfShapeArrowLeftFunc_solutions _root_.OAI.NumberTheory.Transcendence.Deep.instPreservesLimitsOfShapeArrowRightFunc_solutions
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

@[reducible] noncomputable def ec69537_1574_1_136 :
    Nat :=
  ec69537_1574_1_91 ec69537_1574_1_59

@[reducible] noncomputable def ec69537_1574_1_144 :
    Nat :=
  ec69537_1574_1_91 ec69537_1574_1_71

@[reducible] noncomputable def ec69537_1574_1_176 :
    Nat :=
  Nat.add ec69537_1574_1_135 ec69537_1574_1_144

end OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport
end
end
end


