-- Prove2me | Definitions.hex_e7.hex_99.Def_OAIQ844VE412
-- name    : OAIQ844VE412
-- status  : Definition
-- author  : @dbenbenn
-- created : 2026-12-16T22:29:32.609492+00:00
-- url     : https://prove2.me/theorems/e79991f2-b5f5-5095-8901-cc2dc9b28d07
-- title:
--   Definitions bundle OAIQ844VE412 of the split of OpenAI, Vojta's conjecture and strong Bombieri-Lang
-- statement:
--   A definitions bundle of the split of OpenAI's proof of `OAI.NumberTheory.EffectiveVojta.Solvers.solve_correct`, `OAI.NumberTheory.EffectiveVojta.Solvers.prescribed_correct` and `OAI.NumberTheory.EffectiveVojta.Solvers.coverage`, carved from OpenAI's openai/math development (OpenAI, *Vojta's conjecture and strong Bombieri-Lang*, OpenAI Math Release, December 11, 2026, result family 383, [github.com/openai/math](https://github.com/openai/math) at commit 0a7d702, Apache License 2.0) and ported to Lean 4.33.1 and Mathlib 0df444a. The declarations and their proofs are OpenAI's.
--
--   **Contents.** It holds 566 declarations of OpenAI's Lean: 247 definitions and 319 theorems. The definitions and types are `OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.connFee`, `OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.ec69537_1574_1_100`, `OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.ec69537_1574_1_101`, `OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.ec69537_1574_1_103`, `OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.ec69537_1574_1_104`, `OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.ec69537_1574_1_106`, `OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.ec69537_1574_1_107`, `OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.ec69537_1574_1_108`, `OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.ec69537_1574_1_109`, `OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.ec69537_1574_1_110`, `OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.ec69537_1574_1_117`, `OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.ec69537_1574_1_118`, `OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.ec69537_1574_1_119`, `OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.ec69537_1574_1_120`, `OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.ec69537_1574_1_121`, `OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.ec69537_1574_1_122`, `OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.ec69537_1574_1_123`, `OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.ec69537_1574_1_124`, `OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.ec69537_1574_1_125`, `OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.ec69537_1574_1_126`, `OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.ec69537_1574_1_127`, `OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.ec69537_1574_1_128`, `OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.ec69537_1574_1_129`, `OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.ec69537_1574_1_130`, `OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.ec69537_1574_1_131`, `OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.ec69537_1574_1_132`, `OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.ec69537_1574_1_133`, `OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.ec69537_1574_1_134`, `OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.ec69537_1574_1_137`, `OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.ec69537_1574_1_140`, `OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.ec69537_1574_1_142`, `OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.ec69537_1574_1_145`, `OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.ec69537_1574_1_146`, `OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.ec69537_1574_1_147`, `OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.ec69537_1574_1_148`, `OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.ec69537_1574_1_149`, `OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.ec69537_1574_1_150`, `OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.ec69537_1574_1_151`, `OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.ec69537_1574_1_152`, `OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.ec69537_1574_1_153` and 207 more.
--
--   **Sources.** They come from these modules of lean/OAI/NumberTheory, in whole or in part: [`EffectiveVojta_Obstruction_HermiteCost`](https://github.com/openai/math/blob/0a7d702ba75db81ba09de7600adeefcd637588c1/lean/OAI/NumberTheory/EffectiveVojta/Obstruction/HermiteCost.lean), [`EffectiveVojta_Obstruction_PaddedPath`](https://github.com/openai/math/blob/0a7d702ba75db81ba09de7600adeefcd637588c1/lean/OAI/NumberTheory/EffectiveVojta/Obstruction/PaddedPath.lean), [`EffectiveVojta_Obstruction_Padding`](https://github.com/openai/math/blob/0a7d702ba75db81ba09de7600adeefcd637588c1/lean/OAI/NumberTheory/EffectiveVojta/Obstruction/Padding.lean), [`EffectiveVojta_Obstruction_SmallMasks`](https://github.com/openai/math/blob/0a7d702ba75db81ba09de7600adeefcd637588c1/lean/OAI/NumberTheory/EffectiveVojta/Obstruction/SmallMasks.lean).
--
--   **Imports.** It imports the bundles `OAIQ844VE390`, `OAIQ844VE396` and `OAIQ844VE403` of this split.
--
--   **Imported by** (directly, in this split): the bundles `OAIQ844VE416`, `OAIQ844VE417`, `OAIQ844VE418`, `OAIQ844VE419`, `OAIQ844VE420` and `OAIQ844VE421`.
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
import Definitions.hex_fc.hex_a7.Def_OAIQ844VE390
import Definitions.hex_f0.hex_98.Def_OAIQ844VE396
import Definitions.hex_ab.hex_ba.Def_OAIQ844VE403

section
-- module Solutions.OAIQ844VE.EffectiveVojta_Obstruction_HermiteCost
attribute [-instance] _root_.AlgebraicGeometry.AffineSpace.instSmoothOverSchemeInferInstanceOverClass_solutions _root_.AlgebraicGeometry.IsSchemeTheoreticallyDominant.instToImage_solutions _root_.AlgebraicGeometry.Scheme.IdealSheafData.instIsIntegralSubschemeVanishingIdealClosureCarrierCarrierCommRingCatSingletonSet_solutions _root_.AlgebraicGeometry.Scheme.IdealSheafData.instIsReducedSubschemeVanishingIdeal_solutions _root_.AlgebraicGeometry.flat_fromSpecStalk _root_.DualNumber.localRing _root_.OAI.NumberTheory.ABC.Scale.instNeZeroNatMstar _root_.OAI.NumberTheory.ABC.Scale.instNeZeroNatN _root_.OAI.NumberTheory.ABC.Scale.instNeZeroNatN_1 _root_.OAI.NumberTheory.EffectiveVojta.ManySortedModel.Cost.instLattice _root_.OAI.NumberTheory.Transcendence.Deep.instPreservesLimitsOfShapeArrowLeftFunc_solutions _root_.OAI.NumberTheory.Transcendence.Deep.instPreservesLimitsOfShapeArrowRightFunc_solutions _root_.OAI.NumberTheory.Transcendence.GA.Piece.instIntCastDeg0 _root_.OAI.NumberTheory.Transcendence.GA.Piece.instMulDeg0 _root_.OAI.NumberTheory.Transcendence.GA.Piece.instNatCastDeg0 _root_.OAI.NumberTheory.Transcendence.GA.Piece.instOneDeg0 _root_.OAI.NumberTheory.Transcendence.GA.Piece.instPowDeg0Nat _root_.OAI.NumberTheory.Transcendence.PrelogSh.instPowOverNat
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

@[reducible] noncomputable def ec85815_2805_1_44 :
    Nat → Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.neg ec85815_2805_1_41

@[reducible] noncomputable def ec85815_2805_1_51 :
    Nat → Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.pos ec85815_2805_1_41

@[reducible] noncomputable def ec85815_2805_1_55 :
    Nat :=
  ec85815_2805_1_51 (nat_lit 1)

@[reducible] noncomputable def ec85815_2805_1_59 :
    Nat :=
  ec85815_2805_1_44 (nat_lit 1)

@[reducible] noncomputable def ec85815_2805_1_72 :
    Nat :=
  ec85815_2805_1_51 ec85815_2805_1_21

@[reducible] noncomputable def ec85815_2805_1_73 :
    Nat :=
  Nat.add (nat_lit 0) ec85815_2805_1_55

@[reducible] noncomputable def ec85815_2805_1_74 :
    Nat :=
  Nat.mul (nat_lit 2) ec85815_2805_1_59

@[reducible] noncomputable def ec85815_2805_1_92 :
    Nat :=
  ec85815_2805_1_10 ec85815_2805_1_73

@[reducible] noncomputable def ec85815_2805_1_114 :
    Nat :=
  Nat.add ec85815_2805_1_74 ec85815_2805_1_72

theorem ec85815_2805_1_115 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters), And (@LT.lt.{0} Real Real.instLT (@OfNat.ofNat.{0} Real (nat_lit 0) (@Zero.toOfNat0.{0} Real Real.instZero)) (Real.exp (ec85815_2805_1_113 P))) (@Eq.{1} Real (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.false (Real.exp (ec85815_2805_1_113 P))) (ec85815_2805_1_113 P)) :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Rules.exp_false (ec85815_2805_1_113 P)

theorem ec85815_2805_1_157 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters), And (@LT.lt.{0} Real Real.instLT (@OfNat.ofNat.{0} Real (nat_lit 0) (@Zero.toOfNat0.{0} Real Real.instZero)) (Real.exp (ec85815_2805_1_153 P))) (@Eq.{1} Real (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.false (Real.exp (ec85815_2805_1_153 P))) (ec85815_2805_1_153 P)) :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Rules.exp_false (ec85815_2805_1_153 P)

theorem ec85815_2805_1_350 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (f : Real) (C : OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.Setup P), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 12) ec85815_2805_1_41 (ec85815_2805_1_339 P f C) ec85815_2805_1_41 (ec85815_2805_1_339 P f C) :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (f : Real) (C : OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.Setup P) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.full (nat_lit 12) ec85815_2805_1_41 (ec85815_2805_1_339 P f C)

theorem ec85815_2805_1_351 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (f : Real) (C : OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.Setup P) (d : Nat) (x : Real) (t : OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 12) d), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 12) ec85815_2805_1_41 (ec85815_2805_1_339 P f C) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 12) d) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 12) d x t) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 12) ec85815_2805_1_41 (ec85815_2805_1_339 P f C)) x (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.pos ec85815_2805_1_41 d) :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (f : Real) (C : OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.Setup P) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.atomP (nat_lit 12) ec85815_2805_1_41 (ec85815_2805_1_339 P f C)

theorem ec85815_2805_1_353 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (f : Real) (C : OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.Setup P) (d : Nat) (x : Real) (t : OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 12) d), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 12) ec85815_2805_1_41 (ec85815_2805_1_339 P f C) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 12) d) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 12) d x t) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 12) ec85815_2805_1_41 (ec85815_2805_1_339 P f C)) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg x) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.neg ec85815_2805_1_41 d) :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (f : Real) (C : OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.Setup P) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.atomM (nat_lit 12) ec85815_2805_1_41 (ec85815_2805_1_339 P f C)

theorem ec85815_2805_1_434 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (f : Real) (C : OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.Setup P), @Eq.{1} Real (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.Scale.coeff (@HAdd.hAdd.{0, 0, 0} Nat Nat Nat (@instHAdd.{0} Nat instAddNat) (nat_lit 1) (@OfNat.ofNat.{0} Nat (nat_lit 1) (instOfNatNat (nat_lit 1)))) (ec85815_2805_1_238 P f C)) (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.sgn Bool.false (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.Scale.coeff (nat_lit 1) (ec85815_2805_1_160 P f C))) :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (f : Real) (C : OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.Setup P) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Rules.Scale.linear (ec85815_2805_1_238 P f C) (ec85815_2805_1_160 P f C) Bool.false (nat_lit 1) (nat_lit 1) (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.Scale.right (ec85815_2805_1_160 P f C) ec85815_2805_1_128 Bool.false (nat_lit 1) (nat_lit 2) (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.Scale.inv ec85815_2805_1_107 Bool.false (nat_lit 2) (nat_lit 1) (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.Scale.nat (nat_lit 2))))

theorem ec85815_2805_1_502 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (f : Real) (C : OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.Setup P), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 12) ec85815_2805_1_41 (ec85815_2805_1_339 P f C) ec85815_2805_1_21 (ec85815_2805_1_249 P f C) :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (f : Real) (C : OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.Setup P) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.tail (nat_lit 12) ec85815_2805_1_41 (ec85815_2805_1_339 P f C) ec85815_2805_1_21 (ec85815_2805_1_160 P f C) (ec85815_2805_1_249 P f C) (ec85815_2805_1_350 P f C)

theorem ec85815_2805_1_611 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (f : Real) (C : OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.Setup P) (x y : Real) (k l : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec85815_2805_1_603 P f C) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg x) k → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec85815_2805_1_603 P f C) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg y) l → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec85815_2805_1_603 P f C) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.add x y)) (Nat.add k l) :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (f : Real) (C : OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.Setup P) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.addM (ec85815_2805_1_603 P f C)

theorem ec85815_2805_1_612 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (f : Real) (C : OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.Setup P) (x y : Real) (k l : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec85815_2805_1_603 P f C) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg x) k → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec85815_2805_1_603 P f C) y l → @Eq.{1} Real x y → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec85815_2805_1_603 P f C) (Nat.add k l) Bool.false :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (f : Real) (C : OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.Setup P) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.ofEq (ec85815_2805_1_603 P f C)

theorem ec85815_2805_1_1090 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (f : Real) (C : OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.Setup P), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 12) ec85815_2805_1_41 (ec85815_2805_1_339 P f C) ec85815_2805_1_21 (ec85815_2805_1_249 P f C) :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (f : Real) (C : OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.Setup P) ↦ ec85815_2805_1_502 P f C

theorem ec85815_2805_1_1093 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (f : Real) (C : OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.Setup P), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 12) ec85815_2805_1_41 (ec85815_2805_1_339 P f C) ec85815_2805_1_41 (ec85815_2805_1_339 P f C) :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (f : Real) (C : OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.Setup P) ↦ ec85815_2805_1_350 P f C

theorem ec85815_2805_1_1094 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (f : Real) (C : OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.Setup P) (d : Nat) (x : Real) (t : OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 12) d), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 12) ec85815_2805_1_41 (ec85815_2805_1_339 P f C) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 12) d) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 12) d x t) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 12) ec85815_2805_1_41 (ec85815_2805_1_339 P f C)) x (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.pos ec85815_2805_1_41 d) :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (f : Real) (C : OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.Setup P) ↦ ec85815_2805_1_351 P f C

theorem ec85815_2805_1_1096 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (f : Real) (C : OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.Setup P) (d : Nat) (x : Real) (t : OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 12) d), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 12) ec85815_2805_1_41 (ec85815_2805_1_339 P f C) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 12) d) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 12) d x t) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 12) ec85815_2805_1_41 (ec85815_2805_1_339 P f C)) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg x) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.neg ec85815_2805_1_41 d) :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (f : Real) (C : OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.Setup P) ↦ ec85815_2805_1_353 P f C

theorem ec85815_2805_1_1101 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (f : Real) (C : OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.Setup P), Not (@LE.le.{0} Real Real.instLE (ec85815_2805_1_234 P f C) (ec85815_2805_1_191 P f C)) → @LT.lt.{0} Real Real.instLT (ec85815_2805_1_1099 P f C) (ec85815_2805_1_234 P f C) :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (f : Real) (C : OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.Setup P) (h : Not (@LE.le.{0} Real Real.instLE (ec85815_2805_1_234 P f C) (ec85815_2805_1_191 P f C))) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Asym.realNLe (ec85815_2805_1_234 P f C) (ec85815_2805_1_1099 P f C) h

theorem ec85815_2805_1_1102 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (f : Real) (C : OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.Setup P), Not (@LE.le.{0} Real Real.instLE (ec85815_2805_1_234 P f C) (ec85815_2805_1_191 P f C)) → @LT.lt.{0} Real Real.instLT OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.zero (ec85815_2805_1_1097 P f C) :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (f : Real) (C : OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.Setup P) (h : Not (@LE.le.{0} Real Real.instLE (ec85815_2805_1_234 P f C) (ec85815_2805_1_191 P f C))) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.concludeLT (nat_lit 12) ec85815_2805_1_41 (ec85815_2805_1_339 P f C) (Nat.add ec85815_2805_1_92 ec85815_2805_1_114) OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.zero (ec85815_2805_1_1097 P f C) (nat_lit 0) (ec85815_2805_1_44 ec85815_2805_1_21) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.zeroP (ec85815_2805_1_1091 P f C)) (ec85815_2805_1_1096 P f C ec85815_2805_1_21 (ec85815_2805_1_1097 P f C) (ec85815_2805_1_1100 P f C) (ec85815_2805_1_1093 P f C)) (nat_lit 0) (@Eq.refl.{1} Bool Bool.true) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.sum (ec85815_2805_1_1091 P f C) ec85815_2805_1_92 ec85815_2805_1_114 Bool.true Bool.false (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.mul (ec85815_2805_1_1091 P f C) ec85815_2805_1_73 Bool.true (nat_lit 1) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.ofLT (ec85815_2805_1_1091 P f C) OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.zero (ec85815_2805_1_1092 P f C) (nat_lit 0) ec85815_2805_1_55 (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.zeroM (ec85815_2805_1_1091 P f C)) (ec85815_2805_1_1094 P f C (nat_lit 1) (ec85815_2805_1_1092 P f C) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.nil (nat_lit 12)) (ec85815_2805_1_1090 P f C)) (OAI.NumberTheory.Transcendence.Arith.Scl.chainWS OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.zero (ec85815_2805_1_1099 P f C) (ec85815_2805_1_1092 P f C) (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.nat_rules (ec85815_2805_1_184 P f C)).1 (ec85815_2805_1_1101 P f C h)))) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.ofEq (ec85815_2805_1_1091 P f C) (ec85815_2805_1_242 P f C) (ec85815_2805_1_1097 P f C) ec85815_2805_1_74 ec85815_2805_1_72 (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.scaleM (ec85815_2805_1_1091 P f C) (ec85815_2805_1_1092 P f C) ec85815_2805_1_59 (nat_lit 2) (ec85815_2805_1_1096 P f C (nat_lit 1) (ec85815_2805_1_1092 P f C) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.nil (nat_lit 12)) (ec85815_2805_1_1090 P f C))) (ec85815_2805_1_1094 P f C ec85815_2805_1_21 (ec85815_2805_1_1097 P f C) (ec85815_2805_1_1100 P f C) (ec85815_2805_1_1093 P f C)) (ec85815_2805_1_434 P f C)))

variable (hc : Count C f m ν)
include hc

omit hc in
theorem ec85815_3236_1_2 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters), And (@LE.le.{0} Real Real.instLE (@HPow.hPow.{0, 0, 0} Real Nat Real (@instHPow.{0, 0} Real Nat (@NPow.toPow.{0} Real (@Monoid.toNPow.{0} Real Real.instMonoid))) (OAI.NumberTheory.ABC.Scale.S (OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters.σ P)) (@OfNat.ofNat.{0} Nat (nat_lit 300) (instOfNatNat (nat_lit 300)))) (OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters.X P)) (@LE.le.{0} Real Real.instLE (Real.exp (@HMul.hMul.{0, 0, 0} Real Real Real (@instHMul.{0} Real Real.instMul) (@OfNat.ofNat.{0} Real (nat_lit 10000) (@instOfNatAtLeastTwo.{0} Real (nat_lit 10000) Real.instNatCast (@Nat.instAtLeastTwoHAddOfNat (@OfNat.ofNat.{0} Nat (nat_lit 9999) (instOfNatNat (nat_lit 9999))) (@Nat.instNeZeroSucc (@OfNat.ofNat.{0} Nat (nat_lit 9998) (instOfNatNat (nat_lit 9998))))))) (OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters.X P))) (OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters.H P)) :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) ↦ (OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.scale_bounds P).2.2

omit hc in
theorem ec85815_3236_1_8 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters), @LE.le.{0} Real Real.instLE (@Nat.cast.{0} Real Real.instNatCast (OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters.s P)) (OAI.NumberTheory.ABC.Scale.S (OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters.σ P)) :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) ↦ (OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.scale_bounds P).2.1

omit hc in
theorem ec85815_3236_1_27 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (C : OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.Setup P), @LE.le.{0} Real Real.instLE (Real.exp (@HPow.hPow.{0, 0, 0} Real Nat Real (@instHPow.{0, 0} Real Nat (@NPow.toPow.{0} Real (@Monoid.toNPow.{0} Real Real.instMonoid))) (OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters.H P) (@OfNat.ofNat.{0} Nat (nat_lit 2) (instOfNatNat (nat_lit 2))))) (@Nat.cast.{0} Real Real.instNatCast (@OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.Setup.q P C)) :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (C : OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.Setup P) ↦ @OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.Setup.huge P C

omit hc in
theorem ec85815_3236_1_38 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (n : Nat), @Even.{0} Nat instAddNat n → And (@LE.le.{0} Real Real.instLE (@OfNat.ofNat.{0} Real (nat_lit 0) (@Zero.toOfNat0.{0} Real Real.instZero)) (@HPow.hPow.{0, 0, 0} Real Nat Real (@instHPow.{0, 0} Real Nat (@NPow.toPow.{0} Real (@Monoid.toNPow.{0} Real Real.instMonoid))) (ec85815_3236_1_9 P) n)) (@LT.lt.{0} Real Real.instLT (ec85815_3236_1_9 P) (@OfNat.ofNat.{0} Real (nat_lit 0) (@Zero.toOfNat0.{0} Real Real.instZero)) → @LT.lt.{0} Real Real.instLT (@OfNat.ofNat.{0} Real (nat_lit 0) (@Zero.toOfNat0.{0} Real Real.instZero)) (@HPow.hPow.{0, 0, 0} Real Nat Real (@instHPow.{0, 0} Real Nat (@NPow.toPow.{0} Real (@Monoid.toNPow.{0} Real Real.instMonoid))) (ec85815_3236_1_9 P) n)) :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Rules.powEvenRules (ec85815_3236_1_9 P)

omit hc in
theorem ec85815_3236_1_56 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (n : Nat), @Eq.{1} Bool (Nat.ble (@OfNat.ofNat.{0} Nat (nat_lit 1) (instOfNatNat (nat_lit 1))) n) Bool.true → And (@LE.le.{0} Real Real.instLE (@OfNat.ofNat.{0} Real (nat_lit 0) (@Zero.toOfNat0.{0} Real Real.instZero)) (ec85815_3236_1_9 P) → @LE.le.{0} Real Real.instLE (@OfNat.ofNat.{0} Real (nat_lit 0) (@Zero.toOfNat0.{0} Real Real.instZero)) (@HPow.hPow.{0, 0, 0} Real Nat Real (@instHPow.{0, 0} Real Nat (@NPow.toPow.{0} Real (@Monoid.toNPow.{0} Real Real.instMonoid))) (ec85815_3236_1_9 P) n)) (And (@LT.lt.{0} Real Real.instLT (@OfNat.ofNat.{0} Real (nat_lit 0) (@Zero.toOfNat0.{0} Real Real.instZero)) (ec85815_3236_1_9 P) → @LT.lt.{0} Real Real.instLT (@OfNat.ofNat.{0} Real (nat_lit 0) (@Zero.toOfNat0.{0} Real Real.instZero)) (@HPow.hPow.{0, 0, 0} Real Nat Real (@instHPow.{0, 0} Real Nat (@NPow.toPow.{0} Real (@Monoid.toNPow.{0} Real Real.instMonoid))) (ec85815_3236_1_9 P) n)) (And (@Eq.{1} Real (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.false (@HPow.hPow.{0, 0, 0} Real Nat Real (@instHPow.{0, 0} Real Nat (@NPow.toPow.{0} Real (@Monoid.toNPow.{0} Real Real.instMonoid))) (ec85815_3236_1_9 P) n)) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale n (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.false (ec85815_3236_1_9 P)))) (@LE.le.{0} Real Real.instLE (@OfNat.ofNat.{0} Real (nat_lit 0) (@Zero.toOfNat0.{0} Real Real.instZero)) (ec85815_3236_1_9 P) → @LE.le.{0} Real Real.instLE (ec85815_3236_1_9 P) (@OfNat.ofNat.{0} Real (nat_lit 0) (@Zero.toOfNat0.{0} Real Real.instZero)) → @Eq.{1} Real (@HPow.hPow.{0, 0, 0} Real Nat Real (@instHPow.{0, 0} Real Nat (@NPow.toPow.{0} Real (@Monoid.toNPow.{0} Real Real.instMonoid))) (ec85815_3236_1_9 P) n) (@OfNat.ofNat.{0} Real (nat_lit 0) (@Zero.toOfNat0.{0} Real Real.instZero))))) :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Rules.npowLit Bool.false (ec85815_3236_1_9 P)

omit hc in
theorem ec85815_3236_1_90 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (n : Nat), @Eq.{1} Bool (Nat.ble (@OfNat.ofNat.{0} Nat (nat_lit 1) (instOfNatNat (nat_lit 1))) n) Bool.true → And (@LE.le.{0} Real Real.instLE (@OfNat.ofNat.{0} Real (nat_lit 0) (@Zero.toOfNat0.{0} Real Real.instZero)) (ec85815_3236_1_58 P) → @LE.le.{0} Real Real.instLE (@OfNat.ofNat.{0} Real (nat_lit 0) (@Zero.toOfNat0.{0} Real Real.instZero)) (@HPow.hPow.{0, 0, 0} Real Nat Real (@instHPow.{0, 0} Real Nat (@NPow.toPow.{0} Real (@Monoid.toNPow.{0} Real Real.instMonoid))) (ec85815_3236_1_58 P) n)) (And (@LT.lt.{0} Real Real.instLT (@OfNat.ofNat.{0} Real (nat_lit 0) (@Zero.toOfNat0.{0} Real Real.instZero)) (ec85815_3236_1_58 P) → @LT.lt.{0} Real Real.instLT (@OfNat.ofNat.{0} Real (nat_lit 0) (@Zero.toOfNat0.{0} Real Real.instZero)) (@HPow.hPow.{0, 0, 0} Real Nat Real (@instHPow.{0, 0} Real Nat (@NPow.toPow.{0} Real (@Monoid.toNPow.{0} Real Real.instMonoid))) (ec85815_3236_1_58 P) n)) (And (@Eq.{1} Real (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.false (@HPow.hPow.{0, 0, 0} Real Nat Real (@instHPow.{0, 0} Real Nat (@NPow.toPow.{0} Real (@Monoid.toNPow.{0} Real Real.instMonoid))) (ec85815_3236_1_58 P) n)) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale n (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.false (ec85815_3236_1_58 P)))) (@LE.le.{0} Real Real.instLE (@OfNat.ofNat.{0} Real (nat_lit 0) (@Zero.toOfNat0.{0} Real Real.instZero)) (ec85815_3236_1_58 P) → @LE.le.{0} Real Real.instLE (ec85815_3236_1_58 P) (@OfNat.ofNat.{0} Real (nat_lit 0) (@Zero.toOfNat0.{0} Real Real.instZero)) → @Eq.{1} Real (@HPow.hPow.{0, 0, 0} Real Nat Real (@instHPow.{0, 0} Real Nat (@NPow.toPow.{0} Real (@Monoid.toNPow.{0} Real Real.instMonoid))) (ec85815_3236_1_58 P) n) (@OfNat.ofNat.{0} Real (nat_lit 0) (@Zero.toOfNat0.{0} Real Real.instZero))))) :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Rules.npowLit Bool.false (ec85815_3236_1_58 P)

omit hc in
theorem ec85815_3236_1_91 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (C : OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.Setup P), @Eq.{1} Real (ec85815_3236_1_73 P C) (@HMul.hMul.{0, 0, 0} Real Real Real (@instHMul.{0} Real Real.instMul) (ec85815_3236_1_73 P C) (@OfNat.ofNat.{0} Real (nat_lit 1) (@One.toOfNat1.{0} Real Real.instOne))) :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (C : OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.Setup P) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Monomial.Proof.single (ec85815_3236_1_73 P C)

def price (m ν : ℕ) (t : ℤ) :=
  10 * (m : ℝ) * ν * log (2 + m + |(t : ℝ)|)

omit hc in
@[reducible] noncomputable def ec85815_5526_1_77 :
    Nat → Nat → Int → Real :=
  fun (m ν : Nat) (t : Int) ↦ OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.price m ν t

end OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport
end
end

section
-- module Solutions.OAIQ844VE.EffectiveVojta_Obstruction_SmallMasks
attribute [-instance] _root_.AlgebraicGeometry.AffineSpace.instSmoothOverSchemeInferInstanceOverClass_solutions _root_.AlgebraicGeometry.IsSchemeTheoreticallyDominant.instToImage_solutions _root_.AlgebraicGeometry.Scheme.IdealSheafData.instIsIntegralSubschemeVanishingIdealClosureCarrierCarrierCommRingCatSingletonSet_solutions _root_.AlgebraicGeometry.Scheme.IdealSheafData.instIsReducedSubschemeVanishingIdeal_solutions _root_.AlgebraicGeometry.flat_fromSpecStalk _root_.DualNumber.localRing _root_.OAI.NumberTheory.ABC.Scale.instNeZeroNatMstar _root_.OAI.NumberTheory.ABC.Scale.instNeZeroNatN _root_.OAI.NumberTheory.ABC.Scale.instNeZeroNatN_1 _root_.OAI.NumberTheory.Transcendence.Arith.instCharZeroClosureAt _root_.OAI.NumberTheory.Transcendence.Deep.instPreservesLimitsOfShapeArrowLeftFunc_solutions _root_.OAI.NumberTheory.Transcendence.Deep.instPreservesLimitsOfShapeArrowRightFunc_solutions _root_.OAI.NumberTheory.Transcendence.GA.Piece.instMulDeg0 _root_.OAI.NumberTheory.Transcendence.GA.Piece.instNatCastDeg0 _root_.OAI.NumberTheory.Transcendence.GA.Piece.instOneDeg0 _root_.OAI.NumberTheory.Transcendence.GA.Piece.instPowDeg0Nat _root_.OAI.NumberTheory.Transcendence.PrelogSh.instPowOverNat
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

@[reducible] noncomputable def ec98142_758_1_97 :
    Nat → Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.pos ec98142_758_1_93

@[reducible] noncomputable def ec98142_758_1_99 :
    Nat :=
  ec98142_758_1_97 (nat_lit 1)

theorem ec98142_1129_1_19 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters), @LE.le.{0} Real Real.instLE (@Nat.cast.{0} Real Real.instNatCast (OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters.s P)) (OAI.NumberTheory.ABC.Scale.S (OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters.σ P)) :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) ↦ (OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.scale_bounds P).2.1

theorem ec98142_1129_1_24 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (i : OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.Label P), @Ne.{1} (OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.Label P) i (OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters.star P) → And (@LT.lt.{0} Nat instLTNat (@OfNat.ofNat.{0} Nat (nat_lit 0) (instOfNatNat (nat_lit 0))) (OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters.prime P i)) (And (@LE.le.{0} Real Real.instLE (OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.span P (@OfNat.ofNat.{0} Real (nat_lit 400) (@instOfNatAtLeastTwo.{0} Real (nat_lit 400) Real.instNatCast (@Nat.instAtLeastTwoHAddOfNat (@OfNat.ofNat.{0} Nat (nat_lit 399) (instOfNatNat (nat_lit 399))) (@Nat.instNeZeroSucc (@OfNat.ofNat.{0} Nat (nat_lit 398) (instOfNatNat (nat_lit 398)))))))) (Real.log (@Nat.cast.{0} Real Real.instNatCast (OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters.prime P i)))) (@LE.le.{0} Real Real.instLE (Real.log (@Nat.cast.{0} Real Real.instNatCast (OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters.prime P i))) (OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.span P (@OfNat.ofNat.{0} Real (nat_lit 399) (@instOfNatAtLeastTwo.{0} Real (nat_lit 399) Real.instNatCast (@Nat.instAtLeastTwoHAddOfNat (@OfNat.ofNat.{0} Nat (nat_lit 398) (instOfNatNat (nat_lit 398))) (@Nat.instNeZeroSucc (@OfNat.ofNat.{0} Nat (nat_lit 397) (instOfNatNat (nat_lit 397)))))))))) :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (i : OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.Label P) (hi : @Ne.{1} (OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.Label P) i (OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters.star P)) ↦ @OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.prime_bounds P i hi

theorem ec98142_1129_1_30 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (i : OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.Label P), @Ne.{1} (OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.Label P) i (OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters.star P) → And (@LE.le.{0} Real Real.instLE (OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.span P (@OfNat.ofNat.{0} Real (nat_lit 400) (@instOfNatAtLeastTwo.{0} Real (nat_lit 400) Real.instNatCast (@Nat.instAtLeastTwoHAddOfNat (@OfNat.ofNat.{0} Nat (nat_lit 399) (instOfNatNat (nat_lit 399))) (@Nat.instNeZeroSucc (@OfNat.ofNat.{0} Nat (nat_lit 398) (instOfNatNat (nat_lit 398)))))))) (Real.log (@Nat.cast.{0} Real Real.instNatCast (OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters.prime P i)))) (@LE.le.{0} Real Real.instLE (Real.log (@Nat.cast.{0} Real Real.instNatCast (OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters.prime P i))) (OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.span P (@OfNat.ofNat.{0} Real (nat_lit 399) (@instOfNatAtLeastTwo.{0} Real (nat_lit 399) Real.instNatCast (@Nat.instAtLeastTwoHAddOfNat (@OfNat.ofNat.{0} Nat (nat_lit 398) (instOfNatNat (nat_lit 398))) (@Nat.instNeZeroSucc (@OfNat.ofNat.{0} Nat (nat_lit 397) (instOfNatNat (nat_lit 397))))))))) :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (i : OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.Label P) (hi : @Ne.{1} (OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.Label P) i (OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters.star P)) ↦ (ec98142_1129_1_24 P i hi).2

@[reducible] noncomputable def ec98142_1129_1_51 :
    Nat → Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.pos ec98142_1129_1_44

@[reducible] noncomputable def ec98142_1129_1_55 :
    Nat → Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.neg ec98142_1129_1_41

@[reducible] noncomputable def ec98142_1129_1_57 :
    Nat → Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.pos ec98142_1129_1_41

@[reducible] noncomputable def ec98142_1129_1_61 :
    Nat → Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.neg ec98142_1129_1_44

@[reducible] noncomputable def ec98142_1129_1_67 :
    Nat :=
  ec98142_1129_1_61 (nat_lit 1)

@[reducible] noncomputable def ec98142_1129_1_72 :
    Nat :=
  ec98142_1129_1_51 (nat_lit 1)

@[reducible] noncomputable def ec98142_1129_1_73 :
    Nat :=
  ec98142_1129_1_57 (nat_lit 1)

@[reducible] noncomputable def ec98142_1129_1_75 :
    Nat :=
  ec98142_1129_1_55 (nat_lit 1)

@[reducible] noncomputable def ec98142_1129_1_82 :
    Nat → Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.neg ec98142_1129_1_77

@[reducible] noncomputable def ec98142_1129_1_84 :
    Nat → Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.pos ec98142_1129_1_80

@[reducible] noncomputable def ec98142_1129_1_86 :
    Nat → Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.neg ec98142_1129_1_62

@[reducible] noncomputable def ec98142_1129_1_87 :
    Nat → Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.pos ec98142_1129_1_62

@[reducible] noncomputable def ec98142_1129_1_89 :
    Nat → Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.pos ec98142_1129_1_65

@[reducible] noncomputable def ec98142_1129_1_94 :
    Nat → Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.neg ec98142_1129_1_80

@[reducible] noncomputable def ec98142_1129_1_95 :
    Nat → Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.pos ec98142_1129_1_74

@[reducible] noncomputable def ec98142_1129_1_96 :
    Nat → Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.neg ec98142_1129_1_65

@[reducible] noncomputable def ec98142_1129_1_99 :
    Nat → Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.neg ec98142_1129_1_74

@[reducible] noncomputable def ec98142_1129_1_100 :
    Nat → Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.pos ec98142_1129_1_77

@[reducible] noncomputable def ec98142_1129_1_102 :
    Nat :=
  ec98142_1129_1_89 (nat_lit 1)

@[reducible] noncomputable def ec98142_1129_1_103 :
    Nat :=
  ec98142_1129_1_96 (nat_lit 1)

@[reducible] noncomputable def ec98142_1129_1_105 :
    Nat :=
  ec98142_1129_1_86 (nat_lit 1)

@[reducible] noncomputable def ec98142_1129_1_106 :
    Nat :=
  Nat.mul (nat_lit 70) ec98142_1129_1_73

@[reducible] noncomputable def ec98142_1129_1_107 :
    Nat :=
  ec98142_1129_1_87 (nat_lit 1)

theorem ec98142_1129_1_108 :
    ∀ (s : OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 16124) ec98142_1129_1_80), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 16124) ec98142_1129_1_80 s ec98142_1129_1_80 s :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.full (nat_lit 16124) ec98142_1129_1_80

@[reducible] noncomputable def ec98142_1129_1_109 :
    Nat :=
  ec98142_1129_1_84 (nat_lit 1)

theorem ec98142_1129_1_110 :
    ∀ (slots : OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 16124) ec98142_1129_1_80) (k : Nat) (x y : Real) (kx ky : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 16124) ec98142_1129_1_80 slots) x kx → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 16124) ec98142_1129_1_80 slots) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg y) ky → ∀ (n : Nat), @Eq.{1} Bool (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.check (nat_lit 16124) ec98142_1129_1_80 (Nat.add k (Nat.mul (Nat.succ n) (Nat.add ky kx)))) Bool.true → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 16124) ec98142_1129_1_80 slots) k Bool.true → @LT.lt.{0} Real Real.instLT x y :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.concludeLT (nat_lit 16124) ec98142_1129_1_80

@[reducible] noncomputable def ec98142_1129_1_111 :
    Nat :=
  ec98142_1129_1_95 (nat_lit 1)

@[reducible] noncomputable def ec98142_1129_1_112 :
    Nat :=
  ec98142_1129_1_94 (nat_lit 1)

@[reducible] noncomputable def ec98142_1129_1_113 :
    Nat :=
  ec98142_1129_1_100 (nat_lit 1)

@[reducible] noncomputable def ec98142_1129_1_114 :
    Nat :=
  Nat.mul (nat_lit 1000000) ec98142_1129_1_67

theorem ec98142_1129_1_117 :
    ∀ (s : OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 16124) ec98142_1129_1_80) (d : Nat) (x : Real) (t : OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 16124) d), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 16124) ec98142_1129_1_80 s (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 16124) d) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 16124) d x t) → @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 16124) ec98142_1129_1_80 s d t :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.tail (nat_lit 16124) ec98142_1129_1_80

theorem ec98142_1129_1_118 :
    ∀ (s : OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 16124) ec98142_1129_1_80) (d : Nat) (x : Real) (t : OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 16124) d), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 16124) ec98142_1129_1_80 s (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 16124) d) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 16124) d x t) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 16124) ec98142_1129_1_80 s) x (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.pos ec98142_1129_1_80 d) :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.atomP (nat_lit 16124) ec98142_1129_1_80

@[reducible] noncomputable def ec98142_1129_1_120 :
    Nat :=
  ec98142_1129_1_55 ec98142_1129_1_20

@[reducible] noncomputable def ec98142_1129_1_122 :
    Nat :=
  Nat.add (nat_lit 0) ec98142_1129_1_72

@[reducible] noncomputable def ec98142_1129_1_124 :
    Nat :=
  ec98142_1129_1_82 (nat_lit 1)

@[reducible] noncomputable def ec98142_1129_1_126 :
    Nat :=
  ec98142_1129_1_99 (nat_lit 1)

@[reducible] noncomputable def ec98142_1129_1_128 :
    Nat :=
  ec98142_1129_1_57 ec98142_1129_1_20

theorem ec98142_1129_1_129 :
    ∀ (s : OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 16124) ec98142_1129_1_80) (d : Nat) (x : Real) (t : OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 16124) d), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 16124) ec98142_1129_1_80 s (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 16124) d) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 16124) d x t) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 16124) ec98142_1129_1_80 s) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg x) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.neg ec98142_1129_1_80 d) :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.atomM (nat_lit 16124) ec98142_1129_1_80

@[reducible] noncomputable def ec98142_1129_1_130 :
    Nat :=
  ec98142_1129_1_51 ec98142_1129_1_4

@[reducible] noncomputable def ec98142_1129_1_131 :
    Nat → Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.pos ec98142_1129_1_119

@[reducible] noncomputable def ec98142_1129_1_133 :
    Nat → Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.neg ec98142_1129_1_121

@[reducible] noncomputable def ec98142_1129_1_134 :
    Nat → Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.pos ec98142_1129_1_121

@[reducible] noncomputable def ec98142_1129_1_135 :
    Nat → Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.neg ec98142_1129_1_119

@[reducible] noncomputable def ec98142_1129_1_136 :
    Nat :=
  ec98142_1129_1_131 (nat_lit 1)

@[reducible] noncomputable def ec98142_1129_1_137 :
    Nat :=
  ec98142_1129_1_96 ec98142_1129_1_2

@[reducible] noncomputable def ec98142_1129_1_142 :
    Nat :=
  Nat.mul (nat_lit 3519) ec98142_1129_1_109

@[reducible] noncomputable def ec98142_1129_1_145 :
    Nat :=
  Nat.mul (nat_lit 3519) ec98142_1129_1_126

@[reducible] noncomputable def ec98142_1129_1_146 :
    Nat :=
  Nat.mul (nat_lit 3519) ec98142_1129_1_112

@[reducible] noncomputable def ec98142_1129_1_147 :
    Nat :=
  ec98142_1129_1_100 ec98142_1129_1_10

@[reducible] noncomputable def ec98142_1129_1_148 :
    Nat :=
  ec98142_1129_1_94 ec98142_1129_1_12

@[reducible] noncomputable def ec98142_1129_1_150 :
    Nat :=
  ec98142_1129_1_89 ec98142_1129_1_2

@[reducible] noncomputable def ec98142_1129_1_151 :
    Nat :=
  ec98142_1129_1_82 ec98142_1129_1_10

@[reducible] noncomputable def ec98142_1129_1_152 :
    Nat :=
  Nat.mul (nat_lit 100) ec98142_1129_1_120

@[reducible] noncomputable def ec98142_1129_1_153 :
    Nat :=
  ec98142_1129_1_95 ec98142_1129_1_21

@[reducible] noncomputable def ec98142_1129_1_155 :
    Nat :=
  ec98142_1129_1_86 ec98142_1129_1_15

@[reducible] noncomputable def ec98142_1129_1_156 :
    Nat :=
  ec98142_1129_1_87 ec98142_1129_1_15

@[reducible] noncomputable def ec98142_1129_1_159 :
    Nat :=
  Nat.mul (nat_lit 69) ec98142_1129_1_105

@[reducible] noncomputable def ec98142_1129_1_161 :
    Nat :=
  ec98142_1129_1_135 (nat_lit 1)

@[reducible] noncomputable def ec98142_1129_1_162 :
    Nat :=
  ec98142_1129_1_84 ec98142_1129_1_12

@[reducible] noncomputable def ec98142_1129_1_163 :
    Nat :=
  ec98142_1129_1_133 (nat_lit 1)

@[reducible] noncomputable def ec98142_1129_1_164 :
    Nat :=
  Nat.mul (nat_lit 20493) ec98142_1129_1_103

@[reducible] noncomputable def ec98142_1129_1_165 :
    Nat :=
  ec98142_1129_1_134 (nat_lit 1)

@[reducible] noncomputable def ec98142_1129_1_166 :
    Nat :=
  ec98142_1129_1_99 ec98142_1129_1_21

@[reducible] noncomputable def ec98142_1129_1_169 :
    Nat :=
  Nat.mul (Nat.succ (nat_lit 999999)) ec98142_1129_1_122

@[reducible] noncomputable def ec98142_1129_1_170 :
    Nat → Nat :=
  Nat.add ec98142_1129_1_146

@[reducible] noncomputable def ec98142_1129_1_171 :
    Nat :=
  ec98142_1129_1_87 ec98142_1129_1_35

@[reducible] noncomputable def ec98142_1129_1_173 :
    Nat :=
  ec98142_1129_1_100 ec98142_1129_1_34

@[reducible] noncomputable def ec98142_1129_1_174 :
    Nat :=
  ec98142_1129_1_96 ec98142_1129_1_50

@[reducible] noncomputable def ec98142_1129_1_175 :
    Nat :=
  Nat.mul (nat_lit 69) ec98142_1129_1_161

@[reducible] noncomputable def ec98142_1129_1_176 :
    Nat :=
  Nat.mul (nat_lit 69) ec98142_1129_1_151

@[reducible] noncomputable def ec98142_1129_1_177 :
    Nat :=
  Nat.mul (nat_lit 7) ec98142_1129_1_165

@[reducible] noncomputable def ec98142_1129_1_178 :
    Nat :=
  ec98142_1129_1_95 ec98142_1129_1_47

@[reducible] noncomputable def ec98142_1129_1_179 :
    Nat :=
  ec98142_1129_1_89 ec98142_1129_1_50

@[reducible] noncomputable def ec98142_1129_1_180 :
    Nat :=
  ec98142_1129_1_99 ec98142_1129_1_47

@[reducible] noncomputable def ec98142_1129_1_181 :
    Nat :=
  ec98142_1129_1_135 ec98142_1129_1_16

@[reducible] noncomputable def ec98142_1129_1_182 :
    Nat :=
  ec98142_1129_1_94 ec98142_1129_1_38

@[reducible] noncomputable def ec98142_1129_1_183 :
    Nat :=
  Nat.mul (nat_lit 256) ec98142_1129_1_148

@[reducible] noncomputable def ec98142_1129_1_184 :
    Nat :=
  ec98142_1129_1_131 ec98142_1129_1_16

@[reducible] noncomputable def ec98142_1129_1_185 :
    Nat :=
  ec98142_1129_1_86 ec98142_1129_1_35

@[reducible] noncomputable def ec98142_1129_1_186 :
    Nat :=
  ec98142_1129_1_82 ec98142_1129_1_34

@[reducible] noncomputable def ec98142_1129_1_187 :
    Nat :=
  Nat.mul (nat_lit 256) ec98142_1129_1_162

@[reducible] noncomputable def ec98142_1129_1_189 :
    Nat :=
  ec98142_1129_1_134 ec98142_1129_1_8

@[reducible] noncomputable def ec98142_1129_1_190 :
    Nat :=
  Nat.mul (nat_lit 594) ec98142_1129_1_155

@[reducible] noncomputable def ec98142_1129_1_191 :
    Nat :=
  Nat.mul (nat_lit 100) ec98142_1129_1_156

@[reducible] noncomputable def ec98142_1129_1_192 :
    Nat :=
  Nat.add (nat_lit 0) ec98142_1129_1_165

@[reducible] noncomputable def ec98142_1129_1_193 :
    Nat :=
  Nat.mul (nat_lit 263925) ec98142_1129_1_163

@[reducible] noncomputable def ec98142_1129_1_194 :
    Nat :=
  ec98142_1129_1_133 ec98142_1129_1_8

@[reducible] noncomputable def ec98142_1129_1_195 :
    Nat :=
  ec98142_1129_1_84 ec98142_1129_1_38

@[reducible] noncomputable def ec98142_1129_1_196 :
    Nat :=
  Nat.mul (nat_lit 61479) ec98142_1129_1_161

theorem ec98142_1129_1_197 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters), And (@LT.lt.{0} Real Real.instLT (@OfNat.ofNat.{0} Real (nat_lit 0) (@Zero.toOfNat0.{0} Real Real.instZero)) (ec98142_1129_1_6 P) → @LT.lt.{0} Real Real.instLT (@OfNat.ofNat.{0} Real (nat_lit 0) (@Zero.toOfNat0.{0} Real Real.instZero)) (@HPow.hPow.{0, 0, 0} Real Nat Real (@instHPow.{0, 0} Real Nat (@NPow.toPow.{0} Real (@Monoid.toNPow.{0} Real Real.instMonoid))) (ec98142_1129_1_6 P) ec98142_1129_1_40)) (And (@Eq.{1} Real (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.false (@HPow.hPow.{0, 0, 0} Real Nat Real (@instHPow.{0, 0} Real Nat (@NPow.toPow.{0} Real (@Monoid.toNPow.{0} Real Real.instMonoid))) (ec98142_1129_1_6 P) ec98142_1129_1_40)) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale ec98142_1129_1_40 (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.false (ec98142_1129_1_6 P)))) (@LE.le.{0} Real Real.instLE (@OfNat.ofNat.{0} Real (nat_lit 0) (@Zero.toOfNat0.{0} Real Real.instZero)) (ec98142_1129_1_6 P) → @LE.le.{0} Real Real.instLE (ec98142_1129_1_6 P) (@OfNat.ofNat.{0} Real (nat_lit 0) (@Zero.toOfNat0.{0} Real Real.instZero)) → @Eq.{1} Real (@HPow.hPow.{0, 0, 0} Real Nat Real (@instHPow.{0, 0} Real Nat (@NPow.toPow.{0} Real (@Monoid.toNPow.{0} Real Real.instMonoid))) (ec98142_1129_1_6 P) ec98142_1129_1_40) (@OfNat.ofNat.{0} Real (nat_lit 0) (@Zero.toOfNat0.{0} Real Real.instZero)))) :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) ↦ (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.npowLit Bool.false (ec98142_1129_1_6 P) ec98142_1129_1_40 (@Eq.refl.{1} Bool Bool.true)).2

theorem ec98142_1129_1_200 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters), @Eq.{1} Real (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.false (@HPow.hPow.{0, 0, 0} Real Nat Real (@instHPow.{0, 0} Real Nat (@NPow.toPow.{0} Real (@Monoid.toNPow.{0} Real Real.instMonoid))) (ec98142_1129_1_6 P) ec98142_1129_1_40)) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale ec98142_1129_1_40 (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.false (ec98142_1129_1_6 P))) :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) ↦ (ec98142_1129_1_197 P).2.1

@[reducible] noncomputable def ec98142_1129_1_201 :
    Nat :=
  Nat.mul (nat_lit 100) ec98142_1129_1_184

@[reducible] noncomputable def ec98142_1129_1_202 :
    Nat :=
  ec98142_1129_1_135 ec98142_1129_1_39

@[reducible] noncomputable def ec98142_1129_1_203 :
    Nat :=
  Nat.mul (nat_lit 6) ec98142_1129_1_174

@[reducible] noncomputable def ec98142_1129_1_204 :
    Nat :=
  Nat.mul (nat_lit 12800) ec98142_1129_1_179

@[reducible] noncomputable def ec98142_1129_1_205 :
    Nat :=
  Nat.mul (nat_lit 256) ec98142_1129_1_195

@[reducible] noncomputable def ec98142_1129_1_207 :
    Nat :=
  ec98142_1129_1_131 ec98142_1129_1_39

@[reducible] noncomputable def ec98142_1129_1_208 :
    Nat :=
  Nat.mul (nat_lit 6) ec98142_1129_1_181

@[reducible] noncomputable def ec98142_1129_1_209 :
    Nat :=
  Nat.mul (nat_lit 256) ec98142_1129_1_171

@[reducible] noncomputable def ec98142_1129_1_210 :
    Nat :=
  ec98142_1129_1_133 ec98142_1129_1_33

@[reducible] noncomputable def ec98142_1129_1_212 :
    Nat :=
  Nat.mul (nat_lit 100) ec98142_1129_1_173

theorem ec98142_1129_1_213 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (i : OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.Label P), And (@LT.lt.{0} Real Real.instLT (@OfNat.ofNat.{0} Real (nat_lit 0) (@Zero.toOfNat0.{0} Real Real.instZero)) (ec98142_1129_1_49 P) → @LT.lt.{0} Real Real.instLT (@OfNat.ofNat.{0} Real (nat_lit 0) (@Zero.toOfNat0.{0} Real Real.instZero)) (ec98142_1129_1_91 P i) → @LT.lt.{0} Real Real.instLT (@OfNat.ofNat.{0} Real (nat_lit 0) (@Zero.toOfNat0.{0} Real Real.instZero)) (@HMul.hMul.{0, 0, 0} Real Real Real (@instHMul.{0} Real Real.instMul) (ec98142_1129_1_49 P) (ec98142_1129_1_91 P i))) (And (@LT.lt.{0} Real Real.instLT (@OfNat.ofNat.{0} Real (nat_lit 0) (@Zero.toOfNat0.{0} Real Real.instZero)) (ec98142_1129_1_49 P) → @LT.lt.{0} Real Real.instLT (ec98142_1129_1_91 P i) (@OfNat.ofNat.{0} Real (nat_lit 0) (@Zero.toOfNat0.{0} Real Real.instZero)) → @LT.lt.{0} Real Real.instLT (@HMul.hMul.{0, 0, 0} Real Real Real (@instHMul.{0} Real Real.instMul) (ec98142_1129_1_49 P) (ec98142_1129_1_91 P i)) (@OfNat.ofNat.{0} Real (nat_lit 0) (@Zero.toOfNat0.{0} Real Real.instZero))) (And (@LT.lt.{0} Real Real.instLT (ec98142_1129_1_49 P) (@OfNat.ofNat.{0} Real (nat_lit 0) (@Zero.toOfNat0.{0} Real Real.instZero)) → @LT.lt.{0} Real Real.instLT (@OfNat.ofNat.{0} Real (nat_lit 0) (@Zero.toOfNat0.{0} Real Real.instZero)) (ec98142_1129_1_91 P i) → @LT.lt.{0} Real Real.instLT (@HMul.hMul.{0, 0, 0} Real Real Real (@instHMul.{0} Real Real.instMul) (ec98142_1129_1_49 P) (ec98142_1129_1_91 P i)) (@OfNat.ofNat.{0} Real (nat_lit 0) (@Zero.toOfNat0.{0} Real Real.instZero))) (And (@LT.lt.{0} Real Real.instLT (ec98142_1129_1_49 P) (@OfNat.ofNat.{0} Real (nat_lit 0) (@Zero.toOfNat0.{0} Real Real.instZero)) → @LT.lt.{0} Real Real.instLT (ec98142_1129_1_91 P i) (@OfNat.ofNat.{0} Real (nat_lit 0) (@Zero.toOfNat0.{0} Real Real.instZero)) → @LT.lt.{0} Real Real.instLT (@OfNat.ofNat.{0} Real (nat_lit 0) (@Zero.toOfNat0.{0} Real Real.instZero)) (@HMul.hMul.{0, 0, 0} Real Real Real (@instHMul.{0} Real Real.instMul) (ec98142_1129_1_49 P) (ec98142_1129_1_91 P i))) (And (@LE.le.{0} Real Real.instLE (@OfNat.ofNat.{0} Real (nat_lit 0) (@Zero.toOfNat0.{0} Real Real.instZero)) (ec98142_1129_1_49 P) → @LE.le.{0} Real Real.instLE (@OfNat.ofNat.{0} Real (nat_lit 0) (@Zero.toOfNat0.{0} Real Real.instZero)) (ec98142_1129_1_91 P i) → @LE.le.{0} Real Real.instLE (@OfNat.ofNat.{0} Real (nat_lit 0) (@Zero.toOfNat0.{0} Real Real.instZero)) (@HMul.hMul.{0, 0, 0} Real Real Real (@instHMul.{0} Real Real.instMul) (ec98142_1129_1_49 P) (ec98142_1129_1_91 P i))) (And (@LE.le.{0} Real Real.instLE (@OfNat.ofNat.{0} Real (nat_lit 0) (@Zero.toOfNat0.{0} Real Real.instZero)) (ec98142_1129_1_49 P) → @LE.le.{0} Real Real.instLE (ec98142_1129_1_91 P i) (@OfNat.ofNat.{0} Real (nat_lit 0) (@Zero.toOfNat0.{0} Real Real.instZero)) → @LE.le.{0} Real Real.instLE (@HMul.hMul.{0, 0, 0} Real Real Real (@instHMul.{0} Real Real.instMul) (ec98142_1129_1_49 P) (ec98142_1129_1_91 P i)) (@OfNat.ofNat.{0} Real (nat_lit 0) (@Zero.toOfNat0.{0} Real Real.instZero))) (And (@LE.le.{0} Real Real.instLE (ec98142_1129_1_49 P) (@OfNat.ofNat.{0} Real (nat_lit 0) (@Zero.toOfNat0.{0} Real Real.instZero)) → @LE.le.{0} Real Real.instLE (@OfNat.ofNat.{0} Real (nat_lit 0) (@Zero.toOfNat0.{0} Real Real.instZero)) (ec98142_1129_1_91 P i) → @LE.le.{0} Real Real.instLE (@HMul.hMul.{0, 0, 0} Real Real Real (@instHMul.{0} Real Real.instMul) (ec98142_1129_1_49 P) (ec98142_1129_1_91 P i)) (@OfNat.ofNat.{0} Real (nat_lit 0) (@Zero.toOfNat0.{0} Real Real.instZero))) (And (@LE.le.{0} Real Real.instLE (ec98142_1129_1_49 P) (@OfNat.ofNat.{0} Real (nat_lit 0) (@Zero.toOfNat0.{0} Real Real.instZero)) → @LE.le.{0} Real Real.instLE (ec98142_1129_1_91 P i) (@OfNat.ofNat.{0} Real (nat_lit 0) (@Zero.toOfNat0.{0} Real Real.instZero)) → @LE.le.{0} Real Real.instLE (@OfNat.ofNat.{0} Real (nat_lit 0) (@Zero.toOfNat0.{0} Real Real.instZero)) (@HMul.hMul.{0, 0, 0} Real Real Real (@instHMul.{0} Real Real.instMul) (ec98142_1129_1_49 P) (ec98142_1129_1_91 P i))) (And (@LE.le.{0} Real Real.instLE (@OfNat.ofNat.{0} Real (nat_lit 0) (@Zero.toOfNat0.{0} Real Real.instZero)) (ec98142_1129_1_49 P) → @LE.le.{0} Real Real.instLE (ec98142_1129_1_49 P) (@OfNat.ofNat.{0} Real (nat_lit 0) (@Zero.toOfNat0.{0} Real Real.instZero)) → @Eq.{1} Real (@HMul.hMul.{0, 0, 0} Real Real Real (@instHMul.{0} Real Real.instMul) (ec98142_1129_1_49 P) (ec98142_1129_1_91 P i)) (@OfNat.ofNat.{0} Real (nat_lit 0) (@Zero.toOfNat0.{0} Real Real.instZero))) (And (@LE.le.{0} Real Real.instLE (@OfNat.ofNat.{0} Real (nat_lit 0) (@Zero.toOfNat0.{0} Real Real.instZero)) (ec98142_1129_1_91 P i) → @LE.le.{0} Real Real.instLE (ec98142_1129_1_91 P i) (@OfNat.ofNat.{0} Real (nat_lit 0) (@Zero.toOfNat0.{0} Real Real.instZero)) → @Eq.{1} Real (@HMul.hMul.{0, 0, 0} Real Real Real (@instHMul.{0} Real Real.instMul) (ec98142_1129_1_49 P) (ec98142_1129_1_91 P i)) (@OfNat.ofNat.{0} Real (nat_lit 0) (@Zero.toOfNat0.{0} Real Real.instZero))) (And (@LT.lt.{0} Real Real.instLT (@OfNat.ofNat.{0} Real (nat_lit 0) (@Zero.toOfNat0.{0} Real Real.instZero)) (@HMul.hMul.{0, 0, 0} Real Real Real (@instHMul.{0} Real Real.instMul) (ec98142_1129_1_49 P) (ec98142_1129_1_91 P i)) → @Eq.{1} Real (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.false (@HMul.hMul.{0, 0, 0} Real Real Real (@instHMul.{0} Real Real.instMul) (ec98142_1129_1_49 P) (ec98142_1129_1_91 P i))) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.add (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.false (ec98142_1129_1_49 P)) (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.false (ec98142_1129_1_91 P i)))) (@LT.lt.{0} Real Real.instLT (@HMul.hMul.{0, 0, 0} Real Real Real (@instHMul.{0} Real Real.instMul) (ec98142_1129_1_49 P) (ec98142_1129_1_91 P i)) (@OfNat.ofNat.{0} Real (nat_lit 0) (@Zero.toOfNat0.{0} Real Real.instZero)) → @Eq.{1} Real (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.false (@HMul.hMul.{0, 0, 0} Real Real Real (@instHMul.{0} Real Real.instMul) (ec98142_1129_1_49 P) (ec98142_1129_1_91 P i))) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.add (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.false (ec98142_1129_1_49 P)) (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.false (ec98142_1129_1_91 P i)))))))))))))) :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (i : OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.Label P) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Rules.mul_rules Bool.false (ec98142_1129_1_49 P) (ec98142_1129_1_91 P i)

@[reducible] noncomputable def ec98142_1129_1_214 :
    Nat :=
  Nat.mul (nat_lit 300) ec98142_1129_1_180

@[reducible] noncomputable def ec98142_1129_1_215 :
    Nat :=
  Nat.add ec98142_1129_1_194 (nat_lit 0)

@[reducible] noncomputable def ec98142_1129_1_216 :
    Nat :=
  Nat.mul (nat_lit 256) ec98142_1129_1_178

@[reducible] noncomputable def ec98142_1129_1_217 :
    Nat :=
  ec98142_1129_1_134 ec98142_1129_1_33

@[reducible] noncomputable def ec98142_1129_1_218 :
    Nat :=
  Nat.mul (Nat.succ (nat_lit 2610577)) ec98142_1129_1_192

@[reducible] noncomputable def ec98142_1129_1_219 :
    Nat :=
  ec98142_1129_1_135 ec98142_1129_1_63

@[reducible] noncomputable def ec98142_1129_1_221 :
    Nat :=
  Nat.mul (nat_lit 10) ec98142_1129_1_210

@[reducible] noncomputable def ec98142_1129_1_222 :
    Nat :=
  Nat.mul (nat_lit 64) ec98142_1129_1_217

@[reducible] noncomputable def ec98142_1129_1_223 :
    Nat :=
  Nat.mul (nat_lit 6400) ec98142_1129_1_207

@[reducible] noncomputable def ec98142_1129_1_225 :
    Nat :=
  ec98142_1129_1_131 ec98142_1129_1_63

@[reducible] noncomputable def ec98142_1129_1_226 :
    Nat :=
  ec98142_1129_1_134 ec98142_1129_1_79

@[reducible] noncomputable def ec98142_1129_1_230 :
    Nat :=
  Nat.mul (Nat.succ (nat_lit 639)) ec98142_1129_1_215

@[reducible] noncomputable def ec98142_1129_1_233 :
    Nat :=
  Nat.mul (nat_lit 64) ec98142_1129_1_226

@[reducible] noncomputable def ec98142_1129_1_237 :
    Nat :=
  Nat.add ec98142_1129_1_114 ec98142_1129_1_130

@[reducible] noncomputable def ec98142_1129_1_259 :
    Nat :=
  Nat.add ec98142_1129_1_186 ec98142_1129_1_113

@[reducible] noncomputable def ec98142_1129_1_271 :
    Nat :=
  Nat.add ec98142_1129_1_182 ec98142_1129_1_162

@[reducible] noncomputable def ec98142_1129_1_272 :
    Nat :=
  ec98142_1129_1_170 ec98142_1129_1_187

@[reducible] noncomputable def ec98142_1129_1_275 :
    Nat :=
  Nat.add ec98142_1129_1_148 ec98142_1129_1_195

@[reducible] noncomputable def ec98142_1129_1_276 :
    Nat :=
  Nat.add ec98142_1129_1_159 ec98142_1129_1_191

@[reducible] noncomputable def ec98142_1129_1_278 :
    Nat :=
  ec98142_1129_1_7 ec98142_1129_1_259

@[reducible] noncomputable def ec98142_1129_1_281 :
    Nat :=
  Nat.add ec98142_1129_1_145 ec98142_1129_1_216

@[reducible] noncomputable def ec98142_1129_1_282 :
    Nat :=
  Nat.add ec98142_1129_1_203 ec98142_1129_1_150

@[reducible] noncomputable def ec98142_1129_1_284 :
    Nat :=
  Nat.add ec98142_1129_1_214 ec98142_1129_1_153

@[reducible] noncomputable def ec98142_1129_1_286 :
    Nat :=
  ec98142_1129_1_170 ec98142_1129_1_205

@[reducible] noncomputable def ec98142_1129_1_287 :
    Nat :=
  Nat.add ec98142_1129_1_164 ec98142_1129_1_204

theorem ec98142_1129_1_288 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters), @LE.le.{0} Real Real.instLE (@Nat.cast.{0} Real Real.instNatCast ec98142_1129_1_251) (@Nat.cast.{0} Real Real.instNatCast (OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters.s P)) :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Asym.natLe ec98142_1129_1_251 (OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters.s P) (OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.scale_bounds P).1

@[reducible] noncomputable def ec98142_1129_1_289 :
    Nat :=
  Nat.mul (Nat.succ (nat_lit 593)) ec98142_1129_1_276

@[reducible] noncomputable def ec98142_1129_1_290 :
    Nat :=
  ec98142_1129_1_17 ec98142_1129_1_271

@[reducible] noncomputable def ec98142_1129_1_291 :
    Nat :=
  ec98142_1129_1_17 ec98142_1129_1_275

@[reducible] noncomputable def ec98142_1129_1_297 :
    Nat :=
  Nat.add ec98142_1129_1_190 ec98142_1129_1_209

@[reducible] noncomputable def ec98142_1129_1_299 :
    Nat :=
  Nat.add ec98142_1129_1_176 ec98142_1129_1_212

@[reducible] noncomputable def ec98142_1129_1_300 :
    Nat :=
  Nat.add ec98142_1129_1_175 ec98142_1129_1_201

@[reducible] noncomputable def ec98142_1129_1_302 :
    Nat :=
  Nat.mul (Nat.succ (nat_lit 5)) ec98142_1129_1_287

@[reducible] noncomputable def ec98142_1129_1_303 :
    Nat :=
  Nat.mul (Nat.succ (nat_lit 299)) ec98142_1129_1_281

@[reducible] noncomputable def ec98142_1129_1_304 :
    Nat :=
  ec98142_1129_1_17 ec98142_1129_1_284

@[reducible] noncomputable def ec98142_1129_1_305 :
    Nat :=
  Nat.mul (Nat.succ (nat_lit 12799)) ec98142_1129_1_282

@[reducible] noncomputable def ec98142_1129_1_306 :
    Nat :=
  Nat.add ec98142_1129_1_221 ec98142_1129_1_177

@[reducible] noncomputable def ec98142_1129_1_308 :
    Nat :=
  Nat.add ec98142_1129_1_208 ec98142_1129_1_202

@[reducible] noncomputable def ec98142_1129_1_311 :
    Nat :=
  Nat.add ec98142_1129_1_196 ec98142_1129_1_223

@[reducible] noncomputable def ec98142_1129_1_318 :
    Nat :=
  ec98142_1129_1_7 ec98142_1129_1_297

theorem ec98142_1129_1_319 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters), And (@LT.lt.{0} Real Real.instLT (@OfNat.ofNat.{0} Real (nat_lit 0) (@Zero.toOfNat0.{0} Real Real.instZero)) (Real.exp (ec98142_1129_1_309 P))) (@Eq.{1} Real (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.false (Real.exp (ec98142_1129_1_309 P))) (ec98142_1129_1_309 P)) :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Rules.exp_false (ec98142_1129_1_309 P)

@[reducible] noncomputable def ec98142_1129_1_323 :
    Nat :=
  Nat.mul (Nat.succ (nat_lit 38399)) ec98142_1129_1_300

@[reducible] noncomputable def ec98142_1129_1_330 :
    Nat :=
  Nat.add ec98142_1129_1_193 ec98142_1129_1_233

@[reducible] noncomputable def ec98142_1129_1_332 :
    Nat :=
  ec98142_1129_1_7 ec98142_1129_1_311

@[reducible] noncomputable def ec98142_1129_1_335 :
    Nat :=
  Nat.mul (Nat.succ (nat_lit 4095)) ec98142_1129_1_306

theorem ec98142_1129_1_344 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters), And (@LT.lt.{0} Real Real.instLT (@OfNat.ofNat.{0} Real (nat_lit 0) (@Zero.toOfNat0.{0} Real Real.instZero)) (ec98142_1129_1_317 P) → @LT.lt.{0} Real Real.instLT (@OfNat.ofNat.{0} Real (nat_lit 0) (@Zero.toOfNat0.{0} Real Real.instZero)) (OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters.H P) → @LT.lt.{0} Real Real.instLT (@OfNat.ofNat.{0} Real (nat_lit 0) (@Zero.toOfNat0.{0} Real Real.instZero)) (@HMul.hMul.{0, 0, 0} Real Real Real (@instHMul.{0} Real Real.instMul) (ec98142_1129_1_317 P) (OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters.H P))) (And (@LT.lt.{0} Real Real.instLT (@OfNat.ofNat.{0} Real (nat_lit 0) (@Zero.toOfNat0.{0} Real Real.instZero)) (ec98142_1129_1_317 P) → @LT.lt.{0} Real Real.instLT (OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters.H P) (@OfNat.ofNat.{0} Real (nat_lit 0) (@Zero.toOfNat0.{0} Real Real.instZero)) → @LT.lt.{0} Real Real.instLT (@HMul.hMul.{0, 0, 0} Real Real Real (@instHMul.{0} Real Real.instMul) (ec98142_1129_1_317 P) (OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters.H P)) (@OfNat.ofNat.{0} Real (nat_lit 0) (@Zero.toOfNat0.{0} Real Real.instZero))) (And (@LT.lt.{0} Real Real.instLT (ec98142_1129_1_317 P) (@OfNat.ofNat.{0} Real (nat_lit 0) (@Zero.toOfNat0.{0} Real Real.instZero)) → @LT.lt.{0} Real Real.instLT (@OfNat.ofNat.{0} Real (nat_lit 0) (@Zero.toOfNat0.{0} Real Real.instZero)) (OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters.H P) → @LT.lt.{0} Real Real.instLT (@HMul.hMul.{0, 0, 0} Real Real Real (@instHMul.{0} Real Real.instMul) (ec98142_1129_1_317 P) (OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters.H P)) (@OfNat.ofNat.{0} Real (nat_lit 0) (@Zero.toOfNat0.{0} Real Real.instZero))) (And (@LT.lt.{0} Real Real.instLT (ec98142_1129_1_317 P) (@OfNat.ofNat.{0} Real (nat_lit 0) (@Zero.toOfNat0.{0} Real Real.instZero)) → @LT.lt.{0} Real Real.instLT (OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters.H P) (@OfNat.ofNat.{0} Real (nat_lit 0) (@Zero.toOfNat0.{0} Real Real.instZero)) → @LT.lt.{0} Real Real.instLT (@OfNat.ofNat.{0} Real (nat_lit 0) (@Zero.toOfNat0.{0} Real Real.instZero)) (@HMul.hMul.{0, 0, 0} Real Real Real (@instHMul.{0} Real Real.instMul) (ec98142_1129_1_317 P) (OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters.H P))) (And (@LE.le.{0} Real Real.instLE (@OfNat.ofNat.{0} Real (nat_lit 0) (@Zero.toOfNat0.{0} Real Real.instZero)) (ec98142_1129_1_317 P) → @LE.le.{0} Real Real.instLE (@OfNat.ofNat.{0} Real (nat_lit 0) (@Zero.toOfNat0.{0} Real Real.instZero)) (OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters.H P) → @LE.le.{0} Real Real.instLE (@OfNat.ofNat.{0} Real (nat_lit 0) (@Zero.toOfNat0.{0} Real Real.instZero)) (@HMul.hMul.{0, 0, 0} Real Real Real (@instHMul.{0} Real Real.instMul) (ec98142_1129_1_317 P) (OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters.H P))) (And (@LE.le.{0} Real Real.instLE (@OfNat.ofNat.{0} Real (nat_lit 0) (@Zero.toOfNat0.{0} Real Real.instZero)) (ec98142_1129_1_317 P) → @LE.le.{0} Real Real.instLE (OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters.H P) (@OfNat.ofNat.{0} Real (nat_lit 0) (@Zero.toOfNat0.{0} Real Real.instZero)) → @LE.le.{0} Real Real.instLE (@HMul.hMul.{0, 0, 0} Real Real Real (@instHMul.{0} Real Real.instMul) (ec98142_1129_1_317 P) (OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters.H P)) (@OfNat.ofNat.{0} Real (nat_lit 0) (@Zero.toOfNat0.{0} Real Real.instZero))) (And (@LE.le.{0} Real Real.instLE (ec98142_1129_1_317 P) (@OfNat.ofNat.{0} Real (nat_lit 0) (@Zero.toOfNat0.{0} Real Real.instZero)) → @LE.le.{0} Real Real.instLE (@OfNat.ofNat.{0} Real (nat_lit 0) (@Zero.toOfNat0.{0} Real Real.instZero)) (OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters.H P) → @LE.le.{0} Real Real.instLE (@HMul.hMul.{0, 0, 0} Real Real Real (@instHMul.{0} Real Real.instMul) (ec98142_1129_1_317 P) (OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters.H P)) (@OfNat.ofNat.{0} Real (nat_lit 0) (@Zero.toOfNat0.{0} Real Real.instZero))) (And (@LE.le.{0} Real Real.instLE (ec98142_1129_1_317 P) (@OfNat.ofNat.{0} Real (nat_lit 0) (@Zero.toOfNat0.{0} Real Real.instZero)) → @LE.le.{0} Real Real.instLE (OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters.H P) (@OfNat.ofNat.{0} Real (nat_lit 0) (@Zero.toOfNat0.{0} Real Real.instZero)) → @LE.le.{0} Real Real.instLE (@OfNat.ofNat.{0} Real (nat_lit 0) (@Zero.toOfNat0.{0} Real Real.instZero)) (@HMul.hMul.{0, 0, 0} Real Real Real (@instHMul.{0} Real Real.instMul) (ec98142_1129_1_317 P) (OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters.H P))) (And (@LE.le.{0} Real Real.instLE (@OfNat.ofNat.{0} Real (nat_lit 0) (@Zero.toOfNat0.{0} Real Real.instZero)) (ec98142_1129_1_317 P) → @LE.le.{0} Real Real.instLE (ec98142_1129_1_317 P) (@OfNat.ofNat.{0} Real (nat_lit 0) (@Zero.toOfNat0.{0} Real Real.instZero)) → @Eq.{1} Real (@HMul.hMul.{0, 0, 0} Real Real Real (@instHMul.{0} Real Real.instMul) (ec98142_1129_1_317 P) (OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters.H P)) (@OfNat.ofNat.{0} Real (nat_lit 0) (@Zero.toOfNat0.{0} Real Real.instZero))) (And (@LE.le.{0} Real Real.instLE (@OfNat.ofNat.{0} Real (nat_lit 0) (@Zero.toOfNat0.{0} Real Real.instZero)) (OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters.H P) → @LE.le.{0} Real Real.instLE (OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters.H P) (@OfNat.ofNat.{0} Real (nat_lit 0) (@Zero.toOfNat0.{0} Real Real.instZero)) → @Eq.{1} Real (@HMul.hMul.{0, 0, 0} Real Real Real (@instHMul.{0} Real Real.instMul) (ec98142_1129_1_317 P) (OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters.H P)) (@OfNat.ofNat.{0} Real (nat_lit 0) (@Zero.toOfNat0.{0} Real Real.instZero))) (And (@LT.lt.{0} Real Real.instLT (@OfNat.ofNat.{0} Real (nat_lit 0) (@Zero.toOfNat0.{0} Real Real.instZero)) (@HMul.hMul.{0, 0, 0} Real Real Real (@instHMul.{0} Real Real.instMul) (ec98142_1129_1_317 P) (OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters.H P)) → @Eq.{1} Real (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.false (@HMul.hMul.{0, 0, 0} Real Real Real (@instHMul.{0} Real Real.instMul) (ec98142_1129_1_317 P) (OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters.H P))) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.add (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.false (ec98142_1129_1_317 P)) (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.false (OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters.H P)))) (@LT.lt.{0} Real Real.instLT (@HMul.hMul.{0, 0, 0} Real Real Real (@instHMul.{0} Real Real.instMul) (ec98142_1129_1_317 P) (OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters.H P)) (@OfNat.ofNat.{0} Real (nat_lit 0) (@Zero.toOfNat0.{0} Real Real.instZero)) → @Eq.{1} Real (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.false (@HMul.hMul.{0, 0, 0} Real Real Real (@instHMul.{0} Real Real.instMul) (ec98142_1129_1_317 P) (OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters.H P))) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.add (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.false (ec98142_1129_1_317 P)) (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.false (OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters.H P)))))))))))))) :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Rules.mul_rules Bool.false (ec98142_1129_1_317 P) (OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters.H P)

@[reducible] noncomputable def ec98142_1129_1_345 :
    Nat :=
  Nat.mul (Nat.succ (nat_lit 9)) ec98142_1129_1_330

theorem ec98142_1129_1_346 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters), And (@LT.lt.{0} Real Real.instLT (@OfNat.ofNat.{0} Real (nat_lit 0) (@Zero.toOfNat0.{0} Real Real.instZero)) (ec98142_1129_1_327 P) → @LT.lt.{0} Real Real.instLT (@OfNat.ofNat.{0} Real (nat_lit 0) (@Zero.toOfNat0.{0} Real Real.instZero)) (OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters.H P) → @LT.lt.{0} Real Real.instLT (@OfNat.ofNat.{0} Real (nat_lit 0) (@Zero.toOfNat0.{0} Real Real.instZero)) (@HMul.hMul.{0, 0, 0} Real Real Real (@instHMul.{0} Real Real.instMul) (ec98142_1129_1_327 P) (OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters.H P))) (And (@LT.lt.{0} Real Real.instLT (@OfNat.ofNat.{0} Real (nat_lit 0) (@Zero.toOfNat0.{0} Real Real.instZero)) (ec98142_1129_1_327 P) → @LT.lt.{0} Real Real.instLT (OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters.H P) (@OfNat.ofNat.{0} Real (nat_lit 0) (@Zero.toOfNat0.{0} Real Real.instZero)) → @LT.lt.{0} Real Real.instLT (@HMul.hMul.{0, 0, 0} Real Real Real (@instHMul.{0} Real Real.instMul) (ec98142_1129_1_327 P) (OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters.H P)) (@OfNat.ofNat.{0} Real (nat_lit 0) (@Zero.toOfNat0.{0} Real Real.instZero))) (And (@LT.lt.{0} Real Real.instLT (ec98142_1129_1_327 P) (@OfNat.ofNat.{0} Real (nat_lit 0) (@Zero.toOfNat0.{0} Real Real.instZero)) → @LT.lt.{0} Real Real.instLT (@OfNat.ofNat.{0} Real (nat_lit 0) (@Zero.toOfNat0.{0} Real Real.instZero)) (OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters.H P) → @LT.lt.{0} Real Real.instLT (@HMul.hMul.{0, 0, 0} Real Real Real (@instHMul.{0} Real Real.instMul) (ec98142_1129_1_327 P) (OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters.H P)) (@OfNat.ofNat.{0} Real (nat_lit 0) (@Zero.toOfNat0.{0} Real Real.instZero))) (And (@LT.lt.{0} Real Real.instLT (ec98142_1129_1_327 P) (@OfNat.ofNat.{0} Real (nat_lit 0) (@Zero.toOfNat0.{0} Real Real.instZero)) → @LT.lt.{0} Real Real.instLT (OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters.H P) (@OfNat.ofNat.{0} Real (nat_lit 0) (@Zero.toOfNat0.{0} Real Real.instZero)) → @LT.lt.{0} Real Real.instLT (@OfNat.ofNat.{0} Real (nat_lit 0) (@Zero.toOfNat0.{0} Real Real.instZero)) (@HMul.hMul.{0, 0, 0} Real Real Real (@instHMul.{0} Real Real.instMul) (ec98142_1129_1_327 P) (OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters.H P))) (And (@LE.le.{0} Real Real.instLE (@OfNat.ofNat.{0} Real (nat_lit 0) (@Zero.toOfNat0.{0} Real Real.instZero)) (ec98142_1129_1_327 P) → @LE.le.{0} Real Real.instLE (@OfNat.ofNat.{0} Real (nat_lit 0) (@Zero.toOfNat0.{0} Real Real.instZero)) (OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters.H P) → @LE.le.{0} Real Real.instLE (@OfNat.ofNat.{0} Real (nat_lit 0) (@Zero.toOfNat0.{0} Real Real.instZero)) (@HMul.hMul.{0, 0, 0} Real Real Real (@instHMul.{0} Real Real.instMul) (ec98142_1129_1_327 P) (OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters.H P))) (And (@LE.le.{0} Real Real.instLE (@OfNat.ofNat.{0} Real (nat_lit 0) (@Zero.toOfNat0.{0} Real Real.instZero)) (ec98142_1129_1_327 P) → @LE.le.{0} Real Real.instLE (OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters.H P) (@OfNat.ofNat.{0} Real (nat_lit 0) (@Zero.toOfNat0.{0} Real Real.instZero)) → @LE.le.{0} Real Real.instLE (@HMul.hMul.{0, 0, 0} Real Real Real (@instHMul.{0} Real Real.instMul) (ec98142_1129_1_327 P) (OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters.H P)) (@OfNat.ofNat.{0} Real (nat_lit 0) (@Zero.toOfNat0.{0} Real Real.instZero))) (And (@LE.le.{0} Real Real.instLE (ec98142_1129_1_327 P) (@OfNat.ofNat.{0} Real (nat_lit 0) (@Zero.toOfNat0.{0} Real Real.instZero)) → @LE.le.{0} Real Real.instLE (@OfNat.ofNat.{0} Real (nat_lit 0) (@Zero.toOfNat0.{0} Real Real.instZero)) (OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters.H P) → @LE.le.{0} Real Real.instLE (@HMul.hMul.{0, 0, 0} Real Real Real (@instHMul.{0} Real Real.instMul) (ec98142_1129_1_327 P) (OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters.H P)) (@OfNat.ofNat.{0} Real (nat_lit 0) (@Zero.toOfNat0.{0} Real Real.instZero))) (And (@LE.le.{0} Real Real.instLE (ec98142_1129_1_327 P) (@OfNat.ofNat.{0} Real (nat_lit 0) (@Zero.toOfNat0.{0} Real Real.instZero)) → @LE.le.{0} Real Real.instLE (OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters.H P) (@OfNat.ofNat.{0} Real (nat_lit 0) (@Zero.toOfNat0.{0} Real Real.instZero)) → @LE.le.{0} Real Real.instLE (@OfNat.ofNat.{0} Real (nat_lit 0) (@Zero.toOfNat0.{0} Real Real.instZero)) (@HMul.hMul.{0, 0, 0} Real Real Real (@instHMul.{0} Real Real.instMul) (ec98142_1129_1_327 P) (OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters.H P))) (And (@LE.le.{0} Real Real.instLE (@OfNat.ofNat.{0} Real (nat_lit 0) (@Zero.toOfNat0.{0} Real Real.instZero)) (ec98142_1129_1_327 P) → @LE.le.{0} Real Real.instLE (ec98142_1129_1_327 P) (@OfNat.ofNat.{0} Real (nat_lit 0) (@Zero.toOfNat0.{0} Real Real.instZero)) → @Eq.{1} Real (@HMul.hMul.{0, 0, 0} Real Real Real (@instHMul.{0} Real Real.instMul) (ec98142_1129_1_327 P) (OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters.H P)) (@OfNat.ofNat.{0} Real (nat_lit 0) (@Zero.toOfNat0.{0} Real Real.instZero))) (And (@LE.le.{0} Real Real.instLE (@OfNat.ofNat.{0} Real (nat_lit 0) (@Zero.toOfNat0.{0} Real Real.instZero)) (OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters.H P) → @LE.le.{0} Real Real.instLE (OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters.H P) (@OfNat.ofNat.{0} Real (nat_lit 0) (@Zero.toOfNat0.{0} Real Real.instZero)) → @Eq.{1} Real (@HMul.hMul.{0, 0, 0} Real Real Real (@instHMul.{0} Real Real.instMul) (ec98142_1129_1_327 P) (OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters.H P)) (@OfNat.ofNat.{0} Real (nat_lit 0) (@Zero.toOfNat0.{0} Real Real.instZero))) (And (@LT.lt.{0} Real Real.instLT (@OfNat.ofNat.{0} Real (nat_lit 0) (@Zero.toOfNat0.{0} Real Real.instZero)) (@HMul.hMul.{0, 0, 0} Real Real Real (@instHMul.{0} Real Real.instMul) (ec98142_1129_1_327 P) (OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters.H P)) → @Eq.{1} Real (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.false (@HMul.hMul.{0, 0, 0} Real Real Real (@instHMul.{0} Real Real.instMul) (ec98142_1129_1_327 P) (OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters.H P))) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.add (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.false (ec98142_1129_1_327 P)) (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.false (OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters.H P)))) (@LT.lt.{0} Real Real.instLT (@HMul.hMul.{0, 0, 0} Real Real Real (@instHMul.{0} Real Real.instMul) (ec98142_1129_1_327 P) (OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters.H P)) (@OfNat.ofNat.{0} Real (nat_lit 0) (@Zero.toOfNat0.{0} Real Real.instZero)) → @Eq.{1} Real (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.false (@HMul.hMul.{0, 0, 0} Real Real Real (@instHMul.{0} Real Real.instMul) (ec98142_1129_1_327 P) (OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters.H P))) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.add (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.false (ec98142_1129_1_327 P)) (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.false (OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters.H P)))))))))))))) :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Rules.mul_rules Bool.false (ec98142_1129_1_327 P) (OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters.H P)

theorem ec98142_1129_1_357 :
    ∀ (d : Nat) (x : Real) (t : OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 850232) d), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 850232) ec98142_1129_1_65 ec98142_1129_1_312 (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 850232) d) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 850232) d x t) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 850232) ec98142_1129_1_65 ec98142_1129_1_312) x (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.pos ec98142_1129_1_65 d) :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.atomP (nat_lit 850232) ec98142_1129_1_65 ec98142_1129_1_312

theorem ec98142_1129_1_358 :
    ∀ (d : Nat) (x : Real) (t : OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 850232) d), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 850232) ec98142_1129_1_65 ec98142_1129_1_312 (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 850232) d) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 850232) d x t) → @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 850232) ec98142_1129_1_65 ec98142_1129_1_312 d t :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.tail (nat_lit 850232) ec98142_1129_1_65 ec98142_1129_1_312

theorem ec98142_1129_1_360 :
    @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 850232) ec98142_1129_1_65 ec98142_1129_1_312 ec98142_1129_1_65 ec98142_1129_1_312 :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.full (nat_lit 850232) ec98142_1129_1_65 ec98142_1129_1_312

theorem ec98142_1129_1_361 :
    ∀ (d : Nat) (x : Real) (t : OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 850232) d), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 850232) ec98142_1129_1_65 ec98142_1129_1_312 (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 850232) d) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 850232) d x t) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 850232) ec98142_1129_1_65 ec98142_1129_1_312) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg x) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.neg ec98142_1129_1_65 d) :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.atomM (nat_lit 850232) ec98142_1129_1_65 ec98142_1129_1_312

theorem ec98142_1129_1_364 :
    ∀ (k : Nat) (s : Bool) (n : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass ec98142_1129_1_359 k s → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass ec98142_1129_1_359 (Nat.mul (Nat.succ n) k) s :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.mul ec98142_1129_1_359

theorem ec98142_1129_1_366 :
    ∀ (x : Real) (k n : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word ec98142_1129_1_359 (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg x) k → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word ec98142_1129_1_359 (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale n x)) (Nat.mul n k) :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.scaleM ec98142_1129_1_359

theorem ec98142_1129_1_372 :
    ∀ (x : Real) (k n : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word ec98142_1129_1_359 x k → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word ec98142_1129_1_359 (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale n x) (Nat.mul n k) :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.scaleP ec98142_1129_1_359

theorem ec98142_1129_1_382 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (d : Nat) (x : Real) (t : OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 16124) d), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 16124) ec98142_1129_1_80 (ec98142_1129_1_339 P) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 16124) d) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 16124) d x t) → @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 16124) ec98142_1129_1_80 (ec98142_1129_1_339 P) d t :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) ↦ ec98142_1129_1_117 (ec98142_1129_1_339 P)

theorem ec98142_1129_1_384 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 16124) ec98142_1129_1_80 (ec98142_1129_1_339 P) ec98142_1129_1_80 (ec98142_1129_1_339 P) :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) ↦ ec98142_1129_1_108 (ec98142_1129_1_339 P)

theorem ec98142_1129_1_385 :
    ∀ (d : Nat) (x : Real) (t : OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 680) d), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 680) ec98142_1129_1_41 ec98142_1129_1_347 (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 680) d) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 680) d x t) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 680) ec98142_1129_1_41 ec98142_1129_1_347) x (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.pos ec98142_1129_1_41 d) :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.atomP (nat_lit 680) ec98142_1129_1_41 ec98142_1129_1_347

theorem ec98142_1129_1_388 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (d : Nat) (x : Real) (t : OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 16124) d), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 16124) ec98142_1129_1_80 (ec98142_1129_1_339 P) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 16124) d) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 16124) d x t) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 16124) ec98142_1129_1_80 (ec98142_1129_1_339 P)) x (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.pos ec98142_1129_1_80 d) :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) ↦ ec98142_1129_1_118 (ec98142_1129_1_339 P)

theorem ec98142_1129_1_389 :
    ∀ (d : Nat) (x : Real) (t : OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 680) d), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 680) ec98142_1129_1_41 ec98142_1129_1_347 (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 680) d) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 680) d x t) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 680) ec98142_1129_1_41 ec98142_1129_1_347) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg x) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.neg ec98142_1129_1_41 d) :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.atomM (nat_lit 680) ec98142_1129_1_41 ec98142_1129_1_347

theorem ec98142_1129_1_390 :
    @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 680) ec98142_1129_1_41 ec98142_1129_1_347 ec98142_1129_1_41 ec98142_1129_1_347 :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.full (nat_lit 680) ec98142_1129_1_41 ec98142_1129_1_347

theorem ec98142_1129_1_392 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (d : Nat) (x : Real) (t : OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 16124) d), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 16124) ec98142_1129_1_80 (ec98142_1129_1_339 P) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 16124) d) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 16124) d x t) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 16124) ec98142_1129_1_80 (ec98142_1129_1_339 P)) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg x) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.neg ec98142_1129_1_80 d) :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) ↦ ec98142_1129_1_129 (ec98142_1129_1_339 P)

theorem ec98142_1129_1_393 :
    ∀ (x : Real) (k n : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word ec98142_1129_1_391 (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg x) k → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word ec98142_1129_1_391 (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale n x)) (Nat.mul n k) :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.scaleM ec98142_1129_1_391

theorem ec98142_1129_1_394 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (x : Real) (k n : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec98142_1129_1_387 P) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg x) k → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec98142_1129_1_387 P) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale n x)) (Nat.mul n k) :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.scaleM (ec98142_1129_1_387 P)

theorem ec98142_1129_1_396 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (x : Real) (k n : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec98142_1129_1_387 P) x k → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec98142_1129_1_387 P) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale n x) (Nat.mul n k) :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.scaleP (ec98142_1129_1_387 P)

theorem ec98142_1129_1_398 :
    ∀ (x : Real) (k n : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word ec98142_1129_1_391 x k → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word ec98142_1129_1_391 (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale n x) (Nat.mul n k) :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.scaleP ec98142_1129_1_391

theorem ec98142_1129_1_402 :
    @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 4000004) ec98142_1129_1_44 ec98142_1129_1_365 ec98142_1129_1_44 ec98142_1129_1_365 :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.full (nat_lit 4000004) ec98142_1129_1_44 ec98142_1129_1_365

theorem ec98142_1129_1_403 :
    ∀ (d : Nat) (x : Real) (t : OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 4000004) d), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 4000004) ec98142_1129_1_44 ec98142_1129_1_365 (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 4000004) d) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 4000004) d x t) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 4000004) ec98142_1129_1_44 ec98142_1129_1_365) x (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.pos ec98142_1129_1_44 d) :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.atomP (nat_lit 4000004) ec98142_1129_1_44 ec98142_1129_1_365

theorem ec98142_1129_1_404 :
    ∀ (d : Nat) (x : Real) (t : OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 4000004) d), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 4000004) ec98142_1129_1_44 ec98142_1129_1_365 (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 4000004) d) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 4000004) d x t) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 4000004) ec98142_1129_1_44 ec98142_1129_1_365) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg x) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.neg ec98142_1129_1_44 d) :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.atomM (nat_lit 4000004) ec98142_1129_1_44 ec98142_1129_1_365

@[reducible] noncomputable def ec98142_1129_1_412 :
    Nat :=
  Nat.add ec98142_1129_1_308 ec98142_1129_1_225

@[reducible] noncomputable def ec98142_1129_1_417 :
    Nat :=
  Nat.mul (Nat.succ (nat_lit 639999)) ec98142_1129_1_412

@[reducible] noncomputable def ec98142_1129_1_418 :
    Nat :=
  Nat.add ec98142_1129_1_345 ec98142_1129_1_218

@[reducible] noncomputable def ec98142_1129_1_419 :
    Nat :=
  Nat.add ec98142_1129_1_230 ec98142_1129_1_335

theorem ec98142_1129_1_426 :
    ∀ (d : Nat) (x : Real) (t : OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 55670000) d), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 55670000) ec98142_1129_1_119 ec98142_1129_1_383 (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 55670000) d) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 55670000) d x t) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 55670000) ec98142_1129_1_119 ec98142_1129_1_383) x (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.pos ec98142_1129_1_119 d) :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.atomP (nat_lit 55670000) ec98142_1129_1_119 ec98142_1129_1_383

theorem ec98142_1129_1_427 :
    ∀ (d : Nat) (x : Real) (t : OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 55670000) d), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 55670000) ec98142_1129_1_119 ec98142_1129_1_383 (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 55670000) d) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 55670000) d x t) → @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 55670000) ec98142_1129_1_119 ec98142_1129_1_383 d t :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.tail (nat_lit 55670000) ec98142_1129_1_119 ec98142_1129_1_383

theorem ec98142_1129_1_428 :
    ∀ (d : Nat) (x : Real) (t : OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 55670000) d), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 55670000) ec98142_1129_1_119 ec98142_1129_1_383 (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 55670000) d) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 55670000) d x t) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 55670000) ec98142_1129_1_119 ec98142_1129_1_383) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg x) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.neg ec98142_1129_1_119 d) :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.atomM (nat_lit 55670000) ec98142_1129_1_119 ec98142_1129_1_383

theorem ec98142_1129_1_430 :
    @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 55670000) ec98142_1129_1_119 ec98142_1129_1_383 ec98142_1129_1_119 ec98142_1129_1_383 :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.full (nat_lit 55670000) ec98142_1129_1_119 ec98142_1129_1_383

theorem ec98142_1129_1_432 :
    ∀ (x : Real) (k n : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word ec98142_1129_1_424 x k → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word ec98142_1129_1_424 (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale n x) (Nat.mul n k) :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.scaleP ec98142_1129_1_424

theorem ec98142_1129_1_433 :
    ∀ (k : Nat) (s : Bool) (n : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass ec98142_1129_1_424 k s → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass ec98142_1129_1_424 (Nat.mul (Nat.succ n) k) s :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.mul ec98142_1129_1_424

@[reducible] noncomputable def ec98142_1129_1_434 :
    Nat :=
  Nat.add ec98142_1129_1_286 ec98142_1129_1_290

theorem ec98142_1129_1_435 :
    ∀ (x : Real) (k n : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word ec98142_1129_1_424 (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg x) k → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word ec98142_1129_1_424 (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale n x)) (Nat.mul n k) :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.scaleM ec98142_1129_1_424

theorem ec98142_1129_1_436 :
    ∀ (k l : Nat) (s t : Bool), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass ec98142_1129_1_424 k s → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass ec98142_1129_1_424 l t → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass ec98142_1129_1_424 (Nat.add k l) (Bool.or s t) :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.sum ec98142_1129_1_424

theorem ec98142_1129_1_437 :
    ∀ (x y : Real) (k l : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word ec98142_1129_1_424 (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg x) k → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word ec98142_1129_1_424 y l → @LT.lt.{0} Real Real.instLT x y → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass ec98142_1129_1_424 (Nat.add k l) Bool.true :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.ofLT ec98142_1129_1_424

theorem ec98142_1129_1_439 :
    ∀ (d : Nat) (x : Real) (t : OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 503944) d), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 503944) ec98142_1129_1_62 ec98142_1129_1_406 (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 503944) d) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 503944) d x t) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 503944) ec98142_1129_1_62 ec98142_1129_1_406) x (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.pos ec98142_1129_1_62 d) :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.atomP (nat_lit 503944) ec98142_1129_1_62 ec98142_1129_1_406

theorem ec98142_1129_1_442 :
    @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 1076) ec98142_1129_1_77 ec98142_1129_1_405 ec98142_1129_1_77 ec98142_1129_1_405 :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.full (nat_lit 1076) ec98142_1129_1_77 ec98142_1129_1_405

theorem ec98142_1129_1_443 :
    ∀ (d : Nat) (x : Real) (t : OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 503944) d), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 503944) ec98142_1129_1_62 ec98142_1129_1_406 (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 503944) d) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 503944) d x t) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 503944) ec98142_1129_1_62 ec98142_1129_1_406) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg x) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.neg ec98142_1129_1_62 d) :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.atomM (nat_lit 503944) ec98142_1129_1_62 ec98142_1129_1_406

theorem ec98142_1129_1_444 :
    ∀ (d : Nat) (x : Real) (t : OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 503944) d), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 503944) ec98142_1129_1_62 ec98142_1129_1_406 (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 503944) d) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 503944) d x t) → @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 503944) ec98142_1129_1_62 ec98142_1129_1_406 d t :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.tail (nat_lit 503944) ec98142_1129_1_62 ec98142_1129_1_406

theorem ec98142_1129_1_445 :
    @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 503944) ec98142_1129_1_62 ec98142_1129_1_406 ec98142_1129_1_62 ec98142_1129_1_406 :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.full (nat_lit 503944) ec98142_1129_1_62 ec98142_1129_1_406

theorem ec98142_1129_1_446 :
    ∀ (d : Nat) (x : Real) (t : OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 1076) d), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 1076) ec98142_1129_1_77 ec98142_1129_1_405 (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 1076) d) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 1076) d x t) → @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 1076) ec98142_1129_1_77 ec98142_1129_1_405 d t :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.tail (nat_lit 1076) ec98142_1129_1_77 ec98142_1129_1_405

theorem ec98142_1129_1_447 :
    ∀ (d : Nat) (x : Real) (t : OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 1076) d), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 1076) ec98142_1129_1_77 ec98142_1129_1_405 (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 1076) d) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 1076) d x t) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 1076) ec98142_1129_1_77 ec98142_1129_1_405) x (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.pos ec98142_1129_1_77 d) :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.atomP (nat_lit 1076) ec98142_1129_1_77 ec98142_1129_1_405

theorem ec98142_1129_1_452 :
    ∀ (d : Nat) (x : Real) (t : OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 1076) d), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 1076) ec98142_1129_1_77 ec98142_1129_1_405 (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 1076) d) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 1076) d x t) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 1076) ec98142_1129_1_77 ec98142_1129_1_405) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg x) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.neg ec98142_1129_1_77 d) :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.atomM (nat_lit 1076) ec98142_1129_1_77 ec98142_1129_1_405

theorem ec98142_1129_1_453 :
    ∀ (k : Nat) (s : Bool) (n : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass ec98142_1129_1_441 k s → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass ec98142_1129_1_441 (Nat.mul (Nat.succ n) k) s :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.mul ec98142_1129_1_441

theorem ec98142_1129_1_454 :
    ∀ (x : Real) (k n : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word ec98142_1129_1_441 (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg x) k → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word ec98142_1129_1_441 (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale n x)) (Nat.mul n k) :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.scaleM ec98142_1129_1_441

theorem ec98142_1129_1_455 :
    ∀ (x : Real) (k n : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word ec98142_1129_1_440 (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg x) k → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word ec98142_1129_1_440 (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale n x)) (Nat.mul n k) :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.scaleM ec98142_1129_1_440

theorem ec98142_1129_1_456 :
    ∀ (x : Real) (k n : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word ec98142_1129_1_440 x k → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word ec98142_1129_1_440 (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale n x) (Nat.mul n k) :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.scaleP ec98142_1129_1_440

theorem ec98142_1129_1_457 :
    ∀ (x : Real) (k n : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word ec98142_1129_1_441 x k → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word ec98142_1129_1_441 (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale n x) (Nat.mul n k) :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.scaleP ec98142_1129_1_441

theorem ec98142_1129_1_459 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (d : Nat) (x : Real) (t : OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 4531024) d), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 4531024) ec98142_1129_1_74 (ec98142_1129_1_413 P) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 4531024) d) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 4531024) d x t) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 4531024) ec98142_1129_1_74 (ec98142_1129_1_413 P)) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg x) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.neg ec98142_1129_1_74 d) :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.atomM (nat_lit 4531024) ec98142_1129_1_74 (ec98142_1129_1_413 P)

theorem ec98142_1129_1_461 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (d : Nat) (x : Real) (t : OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 4531024) d), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 4531024) ec98142_1129_1_74 (ec98142_1129_1_413 P) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 4531024) d) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 4531024) d x t) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 4531024) ec98142_1129_1_74 (ec98142_1129_1_413 P)) x (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.pos ec98142_1129_1_74 d) :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.atomP (nat_lit 4531024) ec98142_1129_1_74 (ec98142_1129_1_413 P)

theorem ec98142_1129_1_462 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (d : Nat) (x : Real) (t : OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 4531024) d), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 4531024) ec98142_1129_1_74 (ec98142_1129_1_413 P) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 4531024) d) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 4531024) d x t) → @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 4531024) ec98142_1129_1_74 (ec98142_1129_1_413 P) d t :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.tail (nat_lit 4531024) ec98142_1129_1_74 (ec98142_1129_1_413 P)

theorem ec98142_1129_1_463 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 4531024) ec98142_1129_1_74 (ec98142_1129_1_413 P) ec98142_1129_1_74 (ec98142_1129_1_413 P) :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.full (nat_lit 4531024) ec98142_1129_1_74 (ec98142_1129_1_413 P)

theorem ec98142_1129_1_465 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (x : Real) (k n : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec98142_1129_1_460 P) x k → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec98142_1129_1_460 P) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale n x) (Nat.mul n k) :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.scaleP (ec98142_1129_1_460 P)

theorem ec98142_1129_1_466 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (x : Real) (k n : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec98142_1129_1_460 P) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg x) k → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec98142_1129_1_460 P) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale n x)) (Nat.mul n k) :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.scaleM (ec98142_1129_1_460 P)

theorem ec98142_1129_1_467 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (k : Nat) (s : Bool) (n : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec98142_1129_1_460 P) k s → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec98142_1129_1_460 P) (Nat.mul (Nat.succ n) k) s :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.mul (ec98142_1129_1_460 P)

theorem ec98142_1129_1_472 :
    ∀ (d : Nat) (x : Real) (t : OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 16124) d), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 16124) ec98142_1129_1_80 ec98142_1129_1_423 (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 16124) d) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 16124) d x t) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 16124) ec98142_1129_1_80 ec98142_1129_1_423) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg x) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.neg ec98142_1129_1_80 d) :=
  ec98142_1129_1_129 ec98142_1129_1_423

theorem ec98142_1129_1_473 :
    ∀ (d : Nat) (x : Real) (t : OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 16124) d), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 16124) ec98142_1129_1_80 ec98142_1129_1_423 (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 16124) d) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 16124) d x t) → @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 16124) ec98142_1129_1_80 ec98142_1129_1_423 d t :=
  ec98142_1129_1_117 ec98142_1129_1_423

theorem ec98142_1129_1_474 :
    ∀ (d : Nat) (x : Real) (t : OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 16124) d), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 16124) ec98142_1129_1_80 ec98142_1129_1_423 (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 16124) d) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 16124) d x t) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 16124) ec98142_1129_1_80 ec98142_1129_1_423) x (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.pos ec98142_1129_1_80 d) :=
  ec98142_1129_1_118 ec98142_1129_1_423

theorem ec98142_1129_1_475 :
    @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 16124) ec98142_1129_1_80 ec98142_1129_1_423 ec98142_1129_1_80 ec98142_1129_1_423 :=
  ec98142_1129_1_108 ec98142_1129_1_423

theorem ec98142_1129_1_476 :
    ∀ (x : Real) (k n : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word ec98142_1129_1_471 x k → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word ec98142_1129_1_471 (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale n x) (Nat.mul n k) :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.scaleP ec98142_1129_1_471

theorem ec98142_1129_1_477 :
    ∀ (x : Real) (k n : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word ec98142_1129_1_471 (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg x) k → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word ec98142_1129_1_471 (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale n x)) (Nat.mul n k) :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.scaleM ec98142_1129_1_471

theorem ec98142_1129_1_479 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (d : Nat) (x : Real) (t : OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 16124) d), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 16124) ec98142_1129_1_80 (ec98142_1129_1_449 P) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 16124) d) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 16124) d x t) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 16124) ec98142_1129_1_80 (ec98142_1129_1_449 P)) x (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.pos ec98142_1129_1_80 d) :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) ↦ ec98142_1129_1_118 (ec98142_1129_1_449 P)

theorem ec98142_1129_1_482 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (d : Nat) (x : Real) (t : OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 16124) d), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 16124) ec98142_1129_1_80 (ec98142_1129_1_449 P) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 16124) d) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 16124) d x t) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 16124) ec98142_1129_1_80 (ec98142_1129_1_449 P)) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg x) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.neg ec98142_1129_1_80 d) :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) ↦ ec98142_1129_1_129 (ec98142_1129_1_449 P)

theorem ec98142_1129_1_483 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (d : Nat) (x : Real) (t : OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 16124) d), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 16124) ec98142_1129_1_80 (ec98142_1129_1_449 P) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 16124) d) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 16124) d x t) → @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 16124) ec98142_1129_1_80 (ec98142_1129_1_449 P) d t :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) ↦ ec98142_1129_1_117 (ec98142_1129_1_449 P)

theorem ec98142_1129_1_484 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 16124) ec98142_1129_1_80 (ec98142_1129_1_449 P) ec98142_1129_1_80 (ec98142_1129_1_449 P) :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) ↦ ec98142_1129_1_108 (ec98142_1129_1_449 P)

theorem ec98142_1129_1_485 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (x : Real) (k n : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec98142_1129_1_481 P) x k → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec98142_1129_1_481 P) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale n x) (Nat.mul n k) :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.scaleP (ec98142_1129_1_481 P)

theorem ec98142_1129_1_486 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (x : Real) (k n : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec98142_1129_1_481 P) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg x) k → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec98142_1129_1_481 P) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale n x)) (Nat.mul n k) :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.scaleM (ec98142_1129_1_481 P)

theorem ec98142_1129_1_489 :
    ∀ (n : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word ec98142_1129_1_424 (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg ec98142_1129_1_56) ec98142_1129_1_161 → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word ec98142_1129_1_424 (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale n ec98142_1129_1_56)) (Nat.mul n ec98142_1129_1_161) :=
  ec98142_1129_1_435 ec98142_1129_1_56 ec98142_1129_1_161

@[reducible] noncomputable def ec98142_1129_1_498 :
    Nat :=
  Nat.add ec98142_1129_1_332 ec98142_1129_1_417

theorem ec98142_1129_1_505 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (d : Nat) (x : Real) (t : OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 10725960) d), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 10725960) ec98142_1129_1_121 (ec98142_1129_1_496 P) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 10725960) d) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 10725960) d x t) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 10725960) ec98142_1129_1_121 (ec98142_1129_1_496 P)) x (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.pos ec98142_1129_1_121 d) :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.atomP (nat_lit 10725960) ec98142_1129_1_121 (ec98142_1129_1_496 P)

theorem ec98142_1129_1_506 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (d : Nat) (x : Real) (t : OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 10725960) d), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 10725960) ec98142_1129_1_121 (ec98142_1129_1_496 P) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 10725960) d) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 10725960) d x t) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 10725960) ec98142_1129_1_121 (ec98142_1129_1_496 P)) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg x) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.neg ec98142_1129_1_121 d) :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.atomM (nat_lit 10725960) ec98142_1129_1_121 (ec98142_1129_1_496 P)

theorem ec98142_1129_1_508 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (d : Nat) (x : Real) (t : OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 10725960) d), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 10725960) ec98142_1129_1_121 (ec98142_1129_1_496 P) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 10725960) d) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 10725960) d x t) → @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 10725960) ec98142_1129_1_121 (ec98142_1129_1_496 P) d t :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.tail (nat_lit 10725960) ec98142_1129_1_121 (ec98142_1129_1_496 P)

theorem ec98142_1129_1_509 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 10725960) ec98142_1129_1_121 (ec98142_1129_1_496 P) ec98142_1129_1_121 (ec98142_1129_1_496 P) :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.full (nat_lit 10725960) ec98142_1129_1_121 (ec98142_1129_1_496 P)

theorem ec98142_1129_1_510 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (x : Real) (k n : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec98142_1129_1_507 P) x k → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec98142_1129_1_507 P) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale n x) (Nat.mul n k) :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.scaleP (ec98142_1129_1_507 P)

theorem ec98142_1129_1_511 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (k : Nat) (s : Bool) (n : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec98142_1129_1_507 P) k s → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec98142_1129_1_507 P) (Nat.mul (Nat.succ n) k) s :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.mul (ec98142_1129_1_507 P)

theorem ec98142_1129_1_513 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (x y : Real) (k l : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec98142_1129_1_507 P) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg x) k → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec98142_1129_1_507 P) y l → @LT.lt.{0} Real Real.instLT x y → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec98142_1129_1_507 P) (Nat.add k l) Bool.true :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.ofLT (ec98142_1129_1_507 P)

theorem ec98142_1129_1_514 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (k l : Nat) (s t : Bool), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec98142_1129_1_507 P) k s → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec98142_1129_1_507 P) l t → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec98142_1129_1_507 P) (Nat.add k l) (Bool.or s t) :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.sum (ec98142_1129_1_507 P)

theorem ec98142_1129_1_515 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (x : Real) (k n : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec98142_1129_1_507 P) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg x) k → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec98142_1129_1_507 P) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale n x)) (Nat.mul n k) :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.scaleM (ec98142_1129_1_507 P)

theorem ec98142_1129_1_524 :
    @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 850232) ec98142_1129_1_65 ec98142_1129_1_312 ec98142_1129_1_50 ec98142_1129_1_245 :=
  ec98142_1129_1_358 ec98142_1129_1_50 ec98142_1129_1_28 ec98142_1129_1_245 ec98142_1129_1_360

theorem ec98142_1129_1_532 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 16124) ec98142_1129_1_80 (ec98142_1129_1_339 P) ec98142_1129_1_38 (ec98142_1129_1_250 P) :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) ↦ ec98142_1129_1_382 P ec98142_1129_1_38 (ec98142_1129_1_70 P) (ec98142_1129_1_250 P) (ec98142_1129_1_384 P)

theorem ec98142_1129_1_533 :
    @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 680) ec98142_1129_1_41 ec98142_1129_1_347 ec98142_1129_1_20 ec98142_1129_1_144 :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.tail (nat_lit 680) ec98142_1129_1_41 ec98142_1129_1_347 ec98142_1129_1_20 ec98142_1129_1_248 ec98142_1129_1_144 ec98142_1129_1_390

theorem ec98142_1129_1_535 :
    @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 4000004) ec98142_1129_1_44 ec98142_1129_1_365 ec98142_1129_1_4 ec98142_1129_1_160 :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.tail (nat_lit 4000004) ec98142_1129_1_44 ec98142_1129_1_365 ec98142_1129_1_4 ec98142_1129_1_273 ec98142_1129_1_160 ec98142_1129_1_402

theorem ec98142_1129_1_544 :
    @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 55670000) ec98142_1129_1_119 ec98142_1129_1_383 ec98142_1129_1_63 ec98142_1129_1_316 :=
  ec98142_1129_1_427 ec98142_1129_1_63 ec98142_1129_1_29 ec98142_1129_1_316 ec98142_1129_1_430

theorem ec98142_1129_1_545 :
    @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 1076) ec98142_1129_1_77 ec98142_1129_1_405 ec98142_1129_1_34 ec98142_1129_1_240 :=
  ec98142_1129_1_446 ec98142_1129_1_34 ec98142_1129_1_248 ec98142_1129_1_240 ec98142_1129_1_442

theorem ec98142_1129_1_546 :
    @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 503944) ec98142_1129_1_62 ec98142_1129_1_406 ec98142_1129_1_35 ec98142_1129_1_352 :=
  ec98142_1129_1_444 ec98142_1129_1_35 ec98142_1129_1_28 ec98142_1129_1_352 ec98142_1129_1_445

theorem ec98142_1129_1_547 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 4531024) ec98142_1129_1_74 (ec98142_1129_1_413 P) ec98142_1129_1_47 (ec98142_1129_1_354 P) :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) ↦ ec98142_1129_1_462 P ec98142_1129_1_47 (ec98142_1129_1_46 P) (ec98142_1129_1_354 P) (ec98142_1129_1_463 P)

theorem ec98142_1129_1_548 :
    @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 850232) ec98142_1129_1_65 ec98142_1129_1_312 ec98142_1129_1_2 ec98142_1129_1_158 :=
  ec98142_1129_1_358 ec98142_1129_1_2 ec98142_1129_1_23 ec98142_1129_1_158 ec98142_1129_1_524

theorem ec98142_1129_1_551 :
    @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 16124) ec98142_1129_1_80 ec98142_1129_1_423 ec98142_1129_1_38 ec98142_1129_1_378 :=
  ec98142_1129_1_473 ec98142_1129_1_38 ec98142_1129_1_29 ec98142_1129_1_378 ec98142_1129_1_475

theorem ec98142_1129_1_554 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 16124) ec98142_1129_1_80 (ec98142_1129_1_339 P) ec98142_1129_1_12 ec98142_1129_1_149 :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) ↦ ec98142_1129_1_382 P ec98142_1129_1_12 (ec98142_1129_1_46 P) ec98142_1129_1_149 (ec98142_1129_1_532 P)

theorem ec98142_1129_1_557 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 16124) ec98142_1129_1_80 (ec98142_1129_1_449 P) ec98142_1129_1_38 ec98142_1129_1_378 :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) ↦ ec98142_1129_1_483 P ec98142_1129_1_38 (ec98142_1129_1_70 P) ec98142_1129_1_378 (ec98142_1129_1_484 P)

theorem ec98142_1129_1_565 :
    @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 1076) ec98142_1129_1_77 ec98142_1129_1_405 ec98142_1129_1_10 ec98142_1129_1_116 :=
  ec98142_1129_1_446 ec98142_1129_1_10 ec98142_1129_1_56 ec98142_1129_1_116 ec98142_1129_1_545

theorem ec98142_1129_1_566 :
    @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 55670000) ec98142_1129_1_119 ec98142_1129_1_383 ec98142_1129_1_39 ec98142_1129_1_242 :=
  ec98142_1129_1_427 ec98142_1129_1_39 ec98142_1129_1_23 ec98142_1129_1_242 ec98142_1129_1_544

theorem ec98142_1129_1_567 :
    @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 503944) ec98142_1129_1_62 ec98142_1129_1_406 ec98142_1129_1_15 ec98142_1129_1_154 :=
  ec98142_1129_1_444 ec98142_1129_1_15 ec98142_1129_1_248 ec98142_1129_1_154 ec98142_1129_1_546

theorem ec98142_1129_1_569 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 4531024) ec98142_1129_1_74 (ec98142_1129_1_413 P) ec98142_1129_1_21 ec98142_1129_1_139 :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) ↦ ec98142_1129_1_462 P ec98142_1129_1_21 (ec98142_1129_1_256 P) ec98142_1129_1_139 (ec98142_1129_1_547 P)

theorem ec98142_1129_1_570 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 10725960) ec98142_1129_1_121 (ec98142_1129_1_496 P) ec98142_1129_1_79 ec98142_1129_1_416 :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) ↦ ec98142_1129_1_508 P ec98142_1129_1_79 (ec98142_1129_1_256 P) ec98142_1129_1_416 (ec98142_1129_1_509 P)

theorem ec98142_1129_1_572 :
    @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 16124) ec98142_1129_1_80 ec98142_1129_1_423 ec98142_1129_1_12 ec98142_1129_1_149 :=
  ec98142_1129_1_473 ec98142_1129_1_12 ec98142_1129_1_279 ec98142_1129_1_149 ec98142_1129_1_551

theorem ec98142_1129_1_575 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 16124) ec98142_1129_1_80 (ec98142_1129_1_449 P) ec98142_1129_1_12 ec98142_1129_1_149 :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) ↦ ec98142_1129_1_483 P ec98142_1129_1_12 ec98142_1129_1_279 ec98142_1129_1_149 (ec98142_1129_1_557 P)

theorem ec98142_1129_1_578 :
    @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 55670000) ec98142_1129_1_119 ec98142_1129_1_383 ec98142_1129_1_16 ec98142_1129_1_138 :=
  ec98142_1129_1_427 ec98142_1129_1_16 ec98142_1129_1_26 ec98142_1129_1_138 ec98142_1129_1_566

theorem ec98142_1129_1_581 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (i : OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.Label P) (z : Int) (d : Nat) (x : Real) (t : OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 32) d), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 32) ec98142_1129_1_224 (ec98142_1129_1_580 P i z) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 32) d) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 32) d x t) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 32) ec98142_1129_1_224 (ec98142_1129_1_580 P i z)) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg x) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.neg ec98142_1129_1_224 d) :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (i : OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.Label P) (z : Int) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.atomM (nat_lit 32) ec98142_1129_1_224 (ec98142_1129_1_580 P i z)

theorem ec98142_1129_1_583 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (i : OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.Label P) (z : Int) (d : Nat) (x : Real) (t : OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 32) d), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 32) ec98142_1129_1_224 (ec98142_1129_1_580 P i z) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 32) d) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 32) d x t) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 32) ec98142_1129_1_224 (ec98142_1129_1_580 P i z)) x (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.pos ec98142_1129_1_224 d) :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (i : OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.Label P) (z : Int) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.atomP (nat_lit 32) ec98142_1129_1_224 (ec98142_1129_1_580 P i z)

theorem ec98142_1129_1_584 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (i : OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.Label P) (z : Int), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 32) ec98142_1129_1_224 (ec98142_1129_1_580 P i z) ec98142_1129_1_224 (ec98142_1129_1_580 P i z) :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (i : OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.Label P) (z : Int) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.full (nat_lit 32) ec98142_1129_1_224 (ec98142_1129_1_580 P i z)

theorem ec98142_1129_1_585 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (i : OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.Label P) (z : Int) (d : Nat) (x : Real) (t : OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 32) d), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 32) ec98142_1129_1_224 (ec98142_1129_1_580 P i z) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 32) d) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 32) d x t) → @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 32) ec98142_1129_1_224 (ec98142_1129_1_580 P i z) d t :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (i : OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.Label P) (z : Int) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.tail (nat_lit 32) ec98142_1129_1_224 (ec98142_1129_1_580 P i z)

theorem ec98142_1129_1_586 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (i : OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.Label P) (z : Int) (k l : Nat) (s t : Bool), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec98142_1129_1_582 P i z) k s → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec98142_1129_1_582 P i z) l t → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec98142_1129_1_582 P i z) (Nat.add k l) (Bool.or s t) :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (i : OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.Label P) (z : Int) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.sum (ec98142_1129_1_582 P i z)

theorem ec98142_1129_1_587 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (i : OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.Label P) (z : Int) (x y : Real) (k l : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec98142_1129_1_582 P i z) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg x) k → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec98142_1129_1_582 P i z) y l → @Eq.{1} Real y x → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec98142_1129_1_582 P i z) (Nat.add k l) Bool.false :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (i : OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.Label P) (z : Int) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.ofEqRev (ec98142_1129_1_582 P i z)

theorem ec98142_1129_1_590 :
    OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 55670000) ec98142_1129_1_119 ec98142_1129_1_383) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg ec98142_1129_1_56) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.neg ec98142_1129_1_119 (nat_lit 1)) :=
  ec98142_1129_1_428 (nat_lit 1) ec98142_1129_1_56 (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.nil (nat_lit 55670000)) ec98142_1129_1_578

theorem ec98142_1129_1_593 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 10725960) ec98142_1129_1_121 (ec98142_1129_1_496 P) ec98142_1129_1_33 ec98142_1129_1_267 :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) ↦ ec98142_1129_1_508 P ec98142_1129_1_33 ec98142_1129_1_248 ec98142_1129_1_267 (ec98142_1129_1_570 P)

theorem ec98142_1129_1_596 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (i : OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.Label P), @Ne.{1} (OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.Label P) i (OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters.star P) → @LT.lt.{0} Int Int.instLTInt ec98142_1129_1_37 (ec98142_1129_1_243 P i) :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (i : OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.Label P) (hi : @Ne.{1} (OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.Label P) i (OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters.star P)) ↦ @cast.{0} (@LT.lt.{0} Nat instLTNat ec98142_1129_1_31 (ec98142_1129_1_220 P i)) (@LT.lt.{0} Int Int.instLTInt ec98142_1129_1_37 (ec98142_1129_1_243 P i)) (@Eq.symm.{1} Prop (@LT.lt.{0} Int Int.instLTInt ec98142_1129_1_37 (ec98142_1129_1_243 P i)) (@LT.lt.{0} Nat instLTNat ec98142_1129_1_31 (ec98142_1129_1_220 P i)) (@Eq.trans.{1} Prop (@LT.lt.{0} Int Int.instLTInt ec98142_1129_1_37 (ec98142_1129_1_243 P i)) (@LT.lt.{0} Int Int.instLTInt ec98142_1129_1_98 (ec98142_1129_1_243 P i)) (@LT.lt.{0} Nat instLTNat ec98142_1129_1_31 (ec98142_1129_1_220 P i)) (@congrFun'.{1, 1} Int Prop (@LT.lt.{0} Int Int.instLTInt ec98142_1129_1_37) (@LT.lt.{0} Int Int.instLTInt ec98142_1129_1_98) (@congrArg.{1, 1} Int (Int → Prop) ec98142_1129_1_37 ec98142_1129_1_98 (@LT.lt.{0} Int Int.instLTInt) (@Eq.symm.{1} Int ec98142_1129_1_199 (ec98142_1129_1_18 (@Zero.toOfNat0.{0} Int (@AddZero.toZero.{0} Int (@AddZeroClass.toAddZero.{0} Int (@AddMonoid.toAddZeroClass.{0} Int (@AddMonoidWithOne.toAddMonoid.{0} Int ec98142_1129_1_42)))))) (@Nat.cast_zero.{0} Int ec98142_1129_1_42))) (ec98142_1129_1_243 P i)) (@propext (@LT.lt.{0} Int (@Preorder.toLT.{0} Int (@PartialOrder.toPreorder.{0} Int (inferInstance : PartialOrder Int))) ec98142_1129_1_199 (ec98142_1129_1_127 (ec98142_1129_1_220 P i))) (@LT.lt.{0} Nat instLTNat ec98142_1129_1_31 (ec98142_1129_1_220 P i)) (@Nat.cast_lt.{0} Int ec98142_1129_1_42 (inferInstance : PartialOrder Int) Int.instAddLeftMono Int.instZeroLEOneClass Int.instCharZero ec98142_1129_1_31 (ec98142_1129_1_220 P i))))) (@pow_pos.{0} Nat Nat.instMonoidWithZero Nat.instPartialOrder (ec98142_1129_1_0 P i) (@LinearOrderedCommMonoidWithZero.toPosMulStrictMono.{0} Nat Nat.instLinearOrderedCommMonoidWithZero) Nat.instZeroLEOneClass (@And.left (@LT.lt.{0} Nat instLTNat ec98142_1129_1_31 (ec98142_1129_1_0 P i)) (And (@LE.le.{0} Real Real.instLE (OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.span P ec98142_1129_1_236) (ec98142_1129_1_71 P i)) (@LE.le.{0} Real Real.instLE (ec98142_1129_1_71 P i) (OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.span P ec98142_1129_1_234))) (ec98142_1129_1_24 P i hi)) (OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters.s P))

theorem ec98142_1129_1_599 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 10725960) ec98142_1129_1_121 (ec98142_1129_1_496 P) ec98142_1129_1_8 ec98142_1129_1_141 :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) ↦ ec98142_1129_1_508 P ec98142_1129_1_8 ec98142_1129_1_88 ec98142_1129_1_141 (ec98142_1129_1_593 P)

theorem ec98142_1129_1_601 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (i : OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.Label P), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 20309953695738793873570529280) ec98142_1129_1_313 (ec98142_1129_1_600 P i) ec98142_1129_1_313 (ec98142_1129_1_600 P i) :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (i : OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.Label P) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.full (nat_lit 20309953695738793873570529280) ec98142_1129_1_313 (ec98142_1129_1_600 P i)

theorem ec98142_1129_1_602 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (i : OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.Label P) (d : Nat) (x : Real) (t : OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 20309953695738793873570529280) d), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 20309953695738793873570529280) ec98142_1129_1_313 (ec98142_1129_1_600 P i) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 20309953695738793873570529280) d) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 20309953695738793873570529280) d x t) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 20309953695738793873570529280) ec98142_1129_1_313 (ec98142_1129_1_600 P i)) x (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.pos ec98142_1129_1_313 d) :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (i : OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.Label P) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.atomP (nat_lit 20309953695738793873570529280) ec98142_1129_1_313 (ec98142_1129_1_600 P i)

theorem ec98142_1129_1_603 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (i : OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.Label P) (d : Nat) (x : Real) (t : OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 20309953695738793873570529280) d), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 20309953695738793873570529280) ec98142_1129_1_313 (ec98142_1129_1_600 P i) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 20309953695738793873570529280) d) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 20309953695738793873570529280) d x t) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 20309953695738793873570529280) ec98142_1129_1_313 (ec98142_1129_1_600 P i)) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg x) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.neg ec98142_1129_1_313 d) :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (i : OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.Label P) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.atomM (nat_lit 20309953695738793873570529280) ec98142_1129_1_313 (ec98142_1129_1_600 P i)

theorem ec98142_1129_1_605 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (i : OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.Label P) (d : Nat) (x : Real) (t : OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 20309953695738793873570529280) d), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 20309953695738793873570529280) ec98142_1129_1_313 (ec98142_1129_1_600 P i) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 20309953695738793873570529280) d) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 20309953695738793873570529280) d x t) → @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 20309953695738793873570529280) ec98142_1129_1_313 (ec98142_1129_1_600 P i) d t :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (i : OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.Label P) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.tail (nat_lit 20309953695738793873570529280) ec98142_1129_1_313 (ec98142_1129_1_600 P i)

theorem ec98142_1129_1_606 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (i : OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.Label P) (x y : Real) (k l : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec98142_1129_1_604 P i) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg x) k → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec98142_1129_1_604 P i) y l → @Eq.{1} Real x y → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec98142_1129_1_604 P i) (Nat.add k l) Bool.false :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (i : OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.Label P) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.ofEq (ec98142_1129_1_604 P i)

theorem ec98142_1129_1_607 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (i : OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.Label P) (x y : Real) (k l : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec98142_1129_1_604 P i) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg x) k → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec98142_1129_1_604 P i) y l → @Eq.{1} Real y x → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec98142_1129_1_604 P i) (Nat.add k l) Bool.false :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (i : OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.Label P) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.ofEqRev (ec98142_1129_1_604 P i)

theorem ec98142_1129_1_608 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (i : OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.Label P) (k l : Nat) (s t : Bool), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec98142_1129_1_604 P i) k s → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec98142_1129_1_604 P i) l t → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec98142_1129_1_604 P i) (Nat.add k l) (Bool.or s t) :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (i : OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.Label P) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.sum (ec98142_1129_1_604 P i)

theorem ec98142_1129_1_609 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (i : OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.Label P) (x y : Real) (k l : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec98142_1129_1_604 P i) x k → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec98142_1129_1_604 P i) y l → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec98142_1129_1_604 P i) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.add x y) (Nat.add k l) :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (i : OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.Label P) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.addP (ec98142_1129_1_604 P i)

theorem ec98142_1129_1_610 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (i : OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.Label P) (x : Real) (k n : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec98142_1129_1_604 P i) x k → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec98142_1129_1_604 P i) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale n x) (Nat.mul n k) :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (i : OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.Label P) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.scaleP (ec98142_1129_1_604 P i)

theorem ec98142_1129_1_611 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (i : OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.Label P) (x y : Real) (k l : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec98142_1129_1_604 P i) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg x) k → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec98142_1129_1_604 P i) y l → @LE.le.{0} Real Real.instLE x y → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec98142_1129_1_604 P i) (Nat.add k l) Bool.false :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (i : OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.Label P) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.ofLE (ec98142_1129_1_604 P i)

theorem ec98142_1129_1_613 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (i : OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.Label P) (x y : Real) (k l : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec98142_1129_1_604 P i) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg x) k → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec98142_1129_1_604 P i) y l → @LT.lt.{0} Real Real.instLT x y → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec98142_1129_1_604 P i) (Nat.add k l) Bool.true :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (i : OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.Label P) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.ofLT (ec98142_1129_1_604 P i)

theorem ec98142_1129_1_614 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (i : OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.Label P) (x : Real) (k n : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec98142_1129_1_604 P i) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg x) k → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec98142_1129_1_604 P i) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale n x)) (Nat.mul n k) :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (i : OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.Label P) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.scaleM (ec98142_1129_1_604 P i)

theorem ec98142_1129_1_616 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 10725960) ec98142_1129_1_121 (ec98142_1129_1_496 P)) ec98142_1129_1_56 (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.pos ec98142_1129_1_121 (nat_lit 1)) :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) ↦ ec98142_1129_1_505 P (nat_lit 1) ec98142_1129_1_56 (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.nil (nat_lit 10725960)) (ec98142_1129_1_599 P)

theorem ec98142_1129_1_618 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (i : OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.Label P) (z : Int), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 32) ec98142_1129_1_224 (ec98142_1129_1_580 P i z) ec98142_1129_1_211 (ec98142_1129_1_574 P i z) :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (i : OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.Label P) (z : Int) ↦ ec98142_1129_1_585 P i z ec98142_1129_1_211 (ec98142_1129_1_239 P i) (ec98142_1129_1_574 P i z) (ec98142_1129_1_584 P i z)

theorem ec98142_1129_1_619 :
    @LT.lt.{0} Real Real.instLT OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.zero ec98142_1129_1_273 :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.concludeLT (nat_lit 4000004) ec98142_1129_1_44 ec98142_1129_1_365 (Nat.add ec98142_1129_1_169 ec98142_1129_1_237) OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.zero ec98142_1129_1_273 (nat_lit 0) (ec98142_1129_1_61 ec98142_1129_1_4) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.zeroP ec98142_1129_1_407) (ec98142_1129_1_404 ec98142_1129_1_4 ec98142_1129_1_273 ec98142_1129_1_160 ec98142_1129_1_402) (nat_lit 0) (@Eq.refl.{1} Bool Bool.true) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.sum ec98142_1129_1_407 ec98142_1129_1_169 ec98142_1129_1_237 Bool.true Bool.false (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.mul ec98142_1129_1_407 ec98142_1129_1_122 Bool.true (nat_lit 999999) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.ofLT ec98142_1129_1_407 OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.zero ec98142_1129_1_56 (nat_lit 0) ec98142_1129_1_72 (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.zeroM ec98142_1129_1_407) (ec98142_1129_1_403 (nat_lit 1) ec98142_1129_1_56 (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.nil (nat_lit 4000004)) ec98142_1129_1_535) OAI.NumberTheory.Transcendence.Arith.Scl.Rules.one_rule)) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.ofEqRev ec98142_1129_1_407 (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale (nat_lit 1000000) ec98142_1129_1_56) ec98142_1129_1_273 ec98142_1129_1_114 ec98142_1129_1_130 (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.scaleM ec98142_1129_1_407 ec98142_1129_1_56 ec98142_1129_1_67 (nat_lit 1000000) (ec98142_1129_1_404 (nat_lit 1) ec98142_1129_1_56 (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.nil (nat_lit 4000004)) ec98142_1129_1_535)) (ec98142_1129_1_403 ec98142_1129_1_4 ec98142_1129_1_273 ec98142_1129_1_160 ec98142_1129_1_402) (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.Scale.linear ec98142_1129_1_273 ec98142_1129_1_56 Bool.false (nat_lit 1000000) (nat_lit 0) ec98142_1129_1_261)))

theorem ec98142_1129_1_620 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters), @LT.lt.{0} Real Real.instLT OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.zero (ec98142_1129_1_49 P) :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.chainSW OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.zero ec98142_1129_1_273 (ec98142_1129_1_49 P) ec98142_1129_1_619 (ec98142_1129_1_288 P)

theorem ec98142_1129_1_621 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters), @LE.le.{0} Real Real.instLE (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.false (ec98142_1129_1_49 P)) (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.false (ec98142_1129_1_6 P)) :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.liftLe Bool.false (ec98142_1129_1_49 P) (ec98142_1129_1_6 P) (ec98142_1129_1_19 P) (ec98142_1129_1_620 P)

theorem ec98142_1129_1_622 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (i : OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.Label P) (z : Int), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 32) ec98142_1129_1_224 (ec98142_1129_1_580 P i z) ec98142_1129_1_188 (ec98142_1129_1_568 P i z) :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (i : OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.Label P) (z : Int) ↦ ec98142_1129_1_585 P i z ec98142_1129_1_188 (ec98142_1129_1_253 P i) (ec98142_1129_1_568 P i z) (ec98142_1129_1_618 P i z)

theorem ec98142_1129_1_623 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (i : OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.Label P), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 20309953695738793873570529280) ec98142_1129_1_313 (ec98142_1129_1_600 P i) ec98142_1129_1_301 (ec98142_1129_1_597 P i) :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (i : OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.Label P) ↦ ec98142_1129_1_605 P i ec98142_1129_1_301 (ec98142_1129_1_333 P) (ec98142_1129_1_597 P i) (ec98142_1129_1_601 P i)

theorem ec98142_1129_1_624 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (i : OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.Label P) (z : Int), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 32) ec98142_1129_1_224 (ec98142_1129_1_580 P i z) ec98142_1129_1_157 (ec98142_1129_1_561 P i z) :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (i : OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.Label P) (z : Int) ↦ ec98142_1129_1_585 P i z ec98142_1129_1_157 (ec98142_1129_1_252 P i) (ec98142_1129_1_561 P i z) (ec98142_1129_1_622 P i z)

theorem ec98142_1129_1_625 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (i : OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.Label P) (z : Int), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 32) ec98142_1129_1_224 (ec98142_1129_1_580 P i z) ec98142_1129_1_125 (ec98142_1129_1_555 P i z) :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (i : OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.Label P) (z : Int) ↦ ec98142_1129_1_585 P i z ec98142_1129_1_125 (ec98142_1129_1_274 P i) (ec98142_1129_1_555 P i z) (ec98142_1129_1_624 P i z)

theorem ec98142_1129_1_626 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (i : OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.Label P), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 20309953695738793873570529280) ec98142_1129_1_313 (ec98142_1129_1_600 P i) ec98142_1129_1_285 (ec98142_1129_1_594 P i) :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (i : OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.Label P) ↦ ec98142_1129_1_605 P i ec98142_1129_1_285 (ec98142_1129_1_380 P) (ec98142_1129_1_594 P i) (ec98142_1129_1_623 P i)

theorem ec98142_1129_1_627 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (i : OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.Label P) (z : Int), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 32) ec98142_1129_1_224 (ec98142_1129_1_580 P i z) ec98142_1129_1_76 (ec98142_1129_1_538 P i z) :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (i : OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.Label P) (z : Int) ↦ ec98142_1129_1_585 P i z ec98142_1129_1_76 (ec98142_1129_1_351 P i z) (ec98142_1129_1_538 P i z) (ec98142_1129_1_625 P i z)

theorem ec98142_1129_1_628 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (i : OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.Label P) (z : Int), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 32) ec98142_1129_1_224 (ec98142_1129_1_580 P i z) ec98142_1129_1_48 (ec98142_1129_1_512 P) :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (i : OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.Label P) (z : Int) ↦ ec98142_1129_1_585 P i z ec98142_1129_1_48 (ec98142_1129_1_349 P i z) (ec98142_1129_1_512 P) (ec98142_1129_1_627 P i z)

theorem ec98142_1129_1_629 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (i : OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.Label P), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 20309953695738793873570529280) ec98142_1129_1_313 (ec98142_1129_1_600 P i) ec98142_1129_1_269 (ec98142_1129_1_592 P i) :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (i : OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.Label P) ↦ ec98142_1129_1_605 P i ec98142_1129_1_269 (ec98142_1129_1_27 P) (ec98142_1129_1_592 P i) (ec98142_1129_1_626 P i)

theorem ec98142_1129_1_630 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (i : OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.Label P) (z : Int), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 32) ec98142_1129_1_224 (ec98142_1129_1_580 P i z) ec98142_1129_1_3 (ec98142_1129_1_411 P) :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (i : OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.Label P) (z : Int) ↦ ec98142_1129_1_585 P i z ec98142_1129_1_3 (ec98142_1129_1_368 P) (ec98142_1129_1_411 P) (ec98142_1129_1_628 P i z)

theorem ec98142_1129_1_631 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (i : OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.Label P), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 20309953695738793873570529280) ec98142_1129_1_313 (ec98142_1129_1_600 P i) ec98142_1129_1_260 (ec98142_1129_1_589 P i) :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (i : OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.Label P) ↦ ec98142_1129_1_605 P i ec98142_1129_1_260 (ec98142_1129_1_46 P) (ec98142_1129_1_589 P i) (ec98142_1129_1_629 P i)

theorem ec98142_1129_1_632 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (i : OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.Label P), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 20309953695738793873570529280) ec98142_1129_1_313 (ec98142_1129_1_600 P i) ec98142_1129_1_249 (ec98142_1129_1_579 P i) :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (i : OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.Label P) ↦ ec98142_1129_1_605 P i ec98142_1129_1_249 (ec98142_1129_1_256 P) (ec98142_1129_1_579 P i) (ec98142_1129_1_631 P i)

theorem ec98142_1129_1_633 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (i : OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.Label P), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 20309953695738793873570529280) ec98142_1129_1_313 (ec98142_1129_1_600 P i) ec98142_1129_1_231 (ec98142_1129_1_576 P i) :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (i : OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.Label P) ↦ ec98142_1129_1_605 P i ec98142_1129_1_231 (ec98142_1129_1_132 P i) (ec98142_1129_1_576 P i) (ec98142_1129_1_632 P i)

theorem ec98142_1129_1_634 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (i : OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.Label P), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 20309953695738793873570529280) ec98142_1129_1_313 (ec98142_1129_1_600 P i) ec98142_1129_1_227 (ec98142_1129_1_571 P i) :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (i : OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.Label P) ↦ ec98142_1129_1_605 P i ec98142_1129_1_227 (ec98142_1129_1_70 P) (ec98142_1129_1_571 P i) (ec98142_1129_1_633 P i)

theorem ec98142_1129_1_635 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (i : OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.Label P), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 20309953695738793873570529280) ec98142_1129_1_313 (ec98142_1129_1_600 P i) ec98142_1129_1_206 (ec98142_1129_1_563 P) :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (i : OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.Label P) ↦ ec98142_1129_1_605 P i ec98142_1129_1_206 (ec98142_1129_1_254 P i) (ec98142_1129_1_563 P) (ec98142_1129_1_634 P i)

theorem ec98142_1129_1_636 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (i : OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.Label P), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 20309953695738793873570529280) ec98142_1129_1_313 (ec98142_1129_1_600 P i) ec98142_1129_1_172 (ec98142_1129_1_556 P) :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (i : OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.Label P) ↦ ec98142_1129_1_605 P i ec98142_1129_1_172 (ec98142_1129_1_310 P) (ec98142_1129_1_556 P) (ec98142_1129_1_635 P i)

theorem ec98142_1129_1_637 :
    OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass ec98142_1129_1_424 (Nat.add ec98142_1129_1_323 ec98142_1129_1_498) (Bool.or Bool.true Bool.true) :=
  ec98142_1129_1_436 ec98142_1129_1_323 ec98142_1129_1_498 Bool.true Bool.true (ec98142_1129_1_433 ec98142_1129_1_300 Bool.true (nat_lit 38399) (ec98142_1129_1_437 ec98142_1129_1_93 ec98142_1129_1_53 ec98142_1129_1_175 ec98142_1129_1_201 (ec98142_1129_1_489 (nat_lit 69) ec98142_1129_1_590) (ec98142_1129_1_432 ec98142_1129_1_26 ec98142_1129_1_184 (nat_lit 100) (ec98142_1129_1_426 ec98142_1129_1_16 ec98142_1129_1_26 ec98142_1129_1_138 ec98142_1129_1_566)) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.concludeLT (nat_lit 1076) ec98142_1129_1_77 ec98142_1129_1_405 (Nat.add ec98142_1129_1_299 ec98142_1129_1_278) ec98142_1129_1_93 ec98142_1129_1_53 (Nat.mul (nat_lit 69) ec98142_1129_1_147) (Nat.mul (nat_lit 100) ec98142_1129_1_124) (ec98142_1129_1_456 ec98142_1129_1_56 ec98142_1129_1_147 (nat_lit 69) (ec98142_1129_1_447 ec98142_1129_1_10 ec98142_1129_1_56 ec98142_1129_1_116 ec98142_1129_1_545)) (ec98142_1129_1_455 ec98142_1129_1_26 ec98142_1129_1_124 (nat_lit 100) (ec98142_1129_1_452 (nat_lit 1) ec98142_1129_1_26 (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.nil (nat_lit 1076)) ec98142_1129_1_565)) (nat_lit 0) (@Eq.refl.{1} Bool Bool.true) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.sum ec98142_1129_1_440 ec98142_1129_1_299 ec98142_1129_1_278 Bool.true Bool.false (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.ofLT ec98142_1129_1_440 ec98142_1129_1_93 ec98142_1129_1_258 ec98142_1129_1_176 ec98142_1129_1_212 (ec98142_1129_1_455 ec98142_1129_1_56 ec98142_1129_1_151 (nat_lit 69) (ec98142_1129_1_452 ec98142_1129_1_10 ec98142_1129_1_56 ec98142_1129_1_116 ec98142_1129_1_545)) (ec98142_1129_1_456 ec98142_1129_1_248 ec98142_1129_1_173 (nat_lit 100) (ec98142_1129_1_447 ec98142_1129_1_34 ec98142_1129_1_248 ec98142_1129_1_240 ec98142_1129_1_442)) OAI.NumberTheory.Transcendence.Arith.Scl.Rules.log_two_false.1) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.mul ec98142_1129_1_440 ec98142_1129_1_259 Bool.false (nat_lit 99) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.ofEqRev ec98142_1129_1_440 ec98142_1129_1_248 ec98142_1129_1_26 ec98142_1129_1_186 ec98142_1129_1_113 (ec98142_1129_1_452 ec98142_1129_1_34 ec98142_1129_1_248 ec98142_1129_1_240 ec98142_1129_1_442) (ec98142_1129_1_447 (nat_lit 1) ec98142_1129_1_26 (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.nil (nat_lit 1076)) ec98142_1129_1_565) (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.Scale.K2 Bool.false))))))) (ec98142_1129_1_436 ec98142_1129_1_332 ec98142_1129_1_417 Bool.true Bool.false (ec98142_1129_1_433 ec98142_1129_1_311 Bool.true (nat_lit 99) (ec98142_1129_1_437 ec98142_1129_1_101 ec98142_1129_1_52 ec98142_1129_1_196 ec98142_1129_1_223 (ec98142_1129_1_489 (nat_lit 61479) ec98142_1129_1_590) (ec98142_1129_1_432 ec98142_1129_1_23 ec98142_1129_1_207 (nat_lit 6400) (ec98142_1129_1_426 ec98142_1129_1_39 ec98142_1129_1_23 ec98142_1129_1_242 ec98142_1129_1_544)) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.concludeLT (nat_lit 850232) ec98142_1129_1_65 ec98142_1129_1_312 (Nat.add ec98142_1129_1_302 ec98142_1129_1_305) ec98142_1129_1_101 ec98142_1129_1_52 (Nat.mul (nat_lit 61479) ec98142_1129_1_102) (Nat.mul (nat_lit 6400) ec98142_1129_1_137) (ec98142_1129_1_372 ec98142_1129_1_56 ec98142_1129_1_102 (nat_lit 61479) (ec98142_1129_1_357 (nat_lit 1) ec98142_1129_1_56 (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.nil (nat_lit 850232)) ec98142_1129_1_548)) (ec98142_1129_1_366 ec98142_1129_1_23 ec98142_1129_1_137 (nat_lit 6400) (ec98142_1129_1_361 ec98142_1129_1_2 ec98142_1129_1_23 ec98142_1129_1_158 ec98142_1129_1_524)) (nat_lit 1) (@Eq.refl.{1} Bool Bool.true) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.sum ec98142_1129_1_359 ec98142_1129_1_302 ec98142_1129_1_305 Bool.true Bool.false (ec98142_1129_1_364 ec98142_1129_1_287 Bool.true (nat_lit 5) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.ofLT ec98142_1129_1_359 ec98142_1129_1_83 ec98142_1129_1_59 ec98142_1129_1_164 ec98142_1129_1_204 (ec98142_1129_1_366 ec98142_1129_1_56 ec98142_1129_1_103 (nat_lit 20493) (ec98142_1129_1_361 (nat_lit 1) ec98142_1129_1_56 (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.nil (nat_lit 850232)) ec98142_1129_1_548)) (ec98142_1129_1_372 ec98142_1129_1_28 ec98142_1129_1_179 (nat_lit 12800) (ec98142_1129_1_357 ec98142_1129_1_50 ec98142_1129_1_28 ec98142_1129_1_245 ec98142_1129_1_360)) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.concludeLT (nat_lit 503944) ec98142_1129_1_62 ec98142_1129_1_406 (Nat.add ec98142_1129_1_289 ec98142_1129_1_318) ec98142_1129_1_83 ec98142_1129_1_59 (Nat.mul (nat_lit 20493) ec98142_1129_1_107) (Nat.mul (nat_lit 12800) ec98142_1129_1_185) (ec98142_1129_1_457 ec98142_1129_1_56 ec98142_1129_1_107 (nat_lit 20493) (ec98142_1129_1_439 (nat_lit 1) ec98142_1129_1_56 (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.nil (nat_lit 503944)) ec98142_1129_1_567)) (ec98142_1129_1_454 ec98142_1129_1_28 ec98142_1129_1_185 (nat_lit 12800) (ec98142_1129_1_443 ec98142_1129_1_35 ec98142_1129_1_28 ec98142_1129_1_352 ec98142_1129_1_445)) (nat_lit 1) (@Eq.refl.{1} Bool Bool.true) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.sum ec98142_1129_1_441 ec98142_1129_1_289 ec98142_1129_1_318 Bool.true Bool.false (ec98142_1129_1_453 ec98142_1129_1_276 Bool.true (nat_lit 593) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.ofLT ec98142_1129_1_441 ec98142_1129_1_93 ec98142_1129_1_258 ec98142_1129_1_159 ec98142_1129_1_191 (ec98142_1129_1_454 ec98142_1129_1_56 ec98142_1129_1_105 (nat_lit 69) (ec98142_1129_1_443 (nat_lit 1) ec98142_1129_1_56 (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.nil (nat_lit 503944)) ec98142_1129_1_567)) (ec98142_1129_1_457 ec98142_1129_1_248 ec98142_1129_1_156 (nat_lit 100) (ec98142_1129_1_439 ec98142_1129_1_15 ec98142_1129_1_248 ec98142_1129_1_154 ec98142_1129_1_546)) OAI.NumberTheory.Transcendence.Arith.Scl.Rules.log_two_false.1)) (ec98142_1129_1_453 ec98142_1129_1_297 Bool.false (nat_lit 99) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.ofLE ec98142_1129_1_441 (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale (nat_lit 594) ec98142_1129_1_248) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale (nat_lit 256) ec98142_1129_1_28) ec98142_1129_1_190 ec98142_1129_1_209 (ec98142_1129_1_454 ec98142_1129_1_248 ec98142_1129_1_155 (nat_lit 594) (ec98142_1129_1_443 ec98142_1129_1_15 ec98142_1129_1_248 ec98142_1129_1_154 ec98142_1129_1_546)) (ec98142_1129_1_457 ec98142_1129_1_28 ec98142_1129_1_171 (nat_lit 256) (ec98142_1129_1_439 ec98142_1129_1_35 ec98142_1129_1_28 ec98142_1129_1_352 ec98142_1129_1_445)) (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.Scale.enclose Bool.false (nat_lit 5) (nat_lit 256) (nat_lit 594) (nat_lit 595) (@Eq.refl.{1} Bool Bool.true) (@Eq.refl.{1} Bool Bool.true)).1)))))) (ec98142_1129_1_364 ec98142_1129_1_282 Bool.false (nat_lit 12799) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.ofEqRev ec98142_1129_1_359 (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale (nat_lit 6) ec98142_1129_1_28) ec98142_1129_1_23 ec98142_1129_1_203 ec98142_1129_1_150 (ec98142_1129_1_366 ec98142_1129_1_28 ec98142_1129_1_174 (nat_lit 6) (ec98142_1129_1_361 ec98142_1129_1_50 ec98142_1129_1_28 ec98142_1129_1_245 ec98142_1129_1_360)) (ec98142_1129_1_357 ec98142_1129_1_2 ec98142_1129_1_23 ec98142_1129_1_158 ec98142_1129_1_524) (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.Scale.Kpower Bool.false (nat_lit 15625) (nat_lit 6) (nat_lit 5) (@Eq.refl.{1} Bool Bool.true)))))))) (ec98142_1129_1_433 ec98142_1129_1_412 Bool.false (nat_lit 639999) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.ofEqRev ec98142_1129_1_424 (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.add ec98142_1129_1_54 ec98142_1129_1_23) ec98142_1129_1_29 ec98142_1129_1_308 ec98142_1129_1_225 (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.addM ec98142_1129_1_424 ec98142_1129_1_54 ec98142_1129_1_23 ec98142_1129_1_208 ec98142_1129_1_202 (ec98142_1129_1_435 ec98142_1129_1_26 ec98142_1129_1_181 (nat_lit 6) (ec98142_1129_1_428 ec98142_1129_1_16 ec98142_1129_1_26 ec98142_1129_1_138 ec98142_1129_1_566)) (ec98142_1129_1_428 ec98142_1129_1_39 ec98142_1129_1_23 ec98142_1129_1_242 ec98142_1129_1_544)) (ec98142_1129_1_426 ec98142_1129_1_63 ec98142_1129_1_29 ec98142_1129_1_316 ec98142_1129_1_430) (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.Scale.Kproduct Bool.false (nat_lit 1000000) (nat_lit 6) (nat_lit 2) (nat_lit 15625) (@Eq.refl.{1} Bool Bool.true) (@Eq.refl.{1} Bool Bool.true)))))

theorem ec98142_1129_1_640 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (i : OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.Label P), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 20309953695738793873570529280) ec98142_1129_1_313 (ec98142_1129_1_600 P i)) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg (ec98142_1129_1_334 P)) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.neg ec98142_1129_1_313 ec98142_1129_1_143) :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (i : OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.Label P) ↦ ec98142_1129_1_603 P i ec98142_1129_1_143 (ec98142_1129_1_334 P) (ec98142_1129_1_537 P) (ec98142_1129_1_636 P i)

theorem ec98142_1129_1_641 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (i : OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.Label P), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 20309953695738793873570529280) ec98142_1129_1_313 (ec98142_1129_1_600 P i) ec98142_1129_1_143 (ec98142_1129_1_537 P) :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (i : OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.Label P) ↦ ec98142_1129_1_605 P i ec98142_1129_1_143 (ec98142_1129_1_334 P) (ec98142_1129_1_537 P) (ec98142_1129_1_636 P i)

theorem ec98142_1129_1_642 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (i : OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.Label P), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 20309953695738793873570529280) ec98142_1129_1_313 (ec98142_1129_1_600 P i)) (ec98142_1129_1_334 P) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.pos ec98142_1129_1_313 ec98142_1129_1_143) :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (i : OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.Label P) ↦ ec98142_1129_1_602 P i ec98142_1129_1_143 (ec98142_1129_1_334 P) (ec98142_1129_1_537 P) (ec98142_1129_1_636 P i)

theorem ec98142_1129_1_646 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (i : OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.Label P), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 20309953695738793873570529280) ec98142_1129_1_313 (ec98142_1129_1_600 P i)) (ec98142_1129_1_376 P) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.pos ec98142_1129_1_313 ec98142_1129_1_115) :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (i : OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.Label P) ↦ ec98142_1129_1_602 P i ec98142_1129_1_115 (ec98142_1129_1_376 P) (ec98142_1129_1_497 P) (ec98142_1129_1_641 P i)

theorem ec98142_1129_1_647 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (i : OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.Label P), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 20309953695738793873570529280) ec98142_1129_1_313 (ec98142_1129_1_600 P i) ec98142_1129_1_115 (ec98142_1129_1_497 P) :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (i : OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.Label P) ↦ ec98142_1129_1_605 P i ec98142_1129_1_115 (ec98142_1129_1_376 P) (ec98142_1129_1_497 P) (ec98142_1129_1_641 P i)

theorem ec98142_1129_1_648 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (i : OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.Label P), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 20309953695738793873570529280) ec98142_1129_1_313 (ec98142_1129_1_600 P i)) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg (ec98142_1129_1_376 P)) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.neg ec98142_1129_1_313 ec98142_1129_1_115) :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (i : OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.Label P) ↦ ec98142_1129_1_603 P i ec98142_1129_1_115 (ec98142_1129_1_376 P) (ec98142_1129_1_497 P) (ec98142_1129_1_641 P i)

theorem ec98142_1129_1_650 :
    @LT.lt.{0} Real Real.instLT ec98142_1129_1_90 ec98142_1129_1_60 :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.concludeLT (nat_lit 55670000) ec98142_1129_1_119 ec98142_1129_1_383 (Nat.add ec98142_1129_1_323 ec98142_1129_1_498) ec98142_1129_1_90 ec98142_1129_1_60 (Nat.mul (nat_lit 3519) ec98142_1129_1_136) (Nat.mul (nat_lit 256) ec98142_1129_1_219) (ec98142_1129_1_432 ec98142_1129_1_56 ec98142_1129_1_136 (nat_lit 3519) (ec98142_1129_1_426 (nat_lit 1) ec98142_1129_1_56 (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.nil (nat_lit 55670000)) ec98142_1129_1_578)) (ec98142_1129_1_435 ec98142_1129_1_29 ec98142_1129_1_219 (nat_lit 256) (ec98142_1129_1_428 ec98142_1129_1_63 ec98142_1129_1_29 ec98142_1129_1_316 ec98142_1129_1_430)) (nat_lit 2499) (@Eq.refl.{1} Bool Bool.true) ec98142_1129_1_637

theorem ec98142_1129_1_653 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (i : OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.Label P), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 20309953695738793873570529280) ec98142_1129_1_313 (ec98142_1129_1_600 P i)) (OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters.X P) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.pos ec98142_1129_1_313 ec98142_1129_1_68) :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (i : OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.Label P) ↦ ec98142_1129_1_602 P i ec98142_1129_1_68 (OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters.X P) (ec98142_1129_1_490 P) (ec98142_1129_1_647 P i)

theorem ec98142_1129_1_654 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (i : OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.Label P), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 20309953695738793873570529280) ec98142_1129_1_313 (ec98142_1129_1_600 P i) ec98142_1129_1_68 (ec98142_1129_1_490 P) :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (i : OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.Label P) ↦ ec98142_1129_1_605 P i ec98142_1129_1_68 (OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters.X P) (ec98142_1129_1_490 P) (ec98142_1129_1_647 P i)

theorem ec98142_1129_1_655 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (i : OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.Label P), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 20309953695738793873570529280) ec98142_1129_1_313 (ec98142_1129_1_600 P i)) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg (OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters.X P)) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.neg ec98142_1129_1_313 ec98142_1129_1_68) :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (i : OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.Label P) ↦ ec98142_1129_1_603 P i ec98142_1129_1_68 (OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters.X P) (ec98142_1129_1_490 P) (ec98142_1129_1_647 P i)

theorem ec98142_1129_1_657 :
    OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass ec98142_1129_1_471 (Nat.add ec98142_1129_1_146 ec98142_1129_1_205) Bool.true :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.ofLT ec98142_1129_1_471 ec98142_1129_1_90 ec98142_1129_1_60 ec98142_1129_1_146 ec98142_1129_1_205 (ec98142_1129_1_477 ec98142_1129_1_56 ec98142_1129_1_112 (nat_lit 3519) (ec98142_1129_1_472 (nat_lit 1) ec98142_1129_1_56 (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.nil (nat_lit 16124)) ec98142_1129_1_572)) (ec98142_1129_1_476 ec98142_1129_1_29 ec98142_1129_1_195 (nat_lit 256) (ec98142_1129_1_474 ec98142_1129_1_38 ec98142_1129_1_29 ec98142_1129_1_378 ec98142_1129_1_475)) ec98142_1129_1_650

theorem ec98142_1129_1_658 :
    OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass ec98142_1129_1_471 ec98142_1129_1_290 Bool.false → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass ec98142_1129_1_471 (Nat.add ec98142_1129_1_286 ec98142_1129_1_290) (Bool.or Bool.true Bool.false) :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.sum ec98142_1129_1_471 ec98142_1129_1_286 ec98142_1129_1_290 Bool.true Bool.false ec98142_1129_1_657

theorem ec98142_1129_1_664 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (i : OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.Label P), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 20309953695738793873570529280) ec98142_1129_1_313 (ec98142_1129_1_600 P i)) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg (ec98142_1129_1_246 P)) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.neg ec98142_1129_1_313 ec98142_1129_1_32) :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (i : OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.Label P) ↦ ec98142_1129_1_603 P i ec98142_1129_1_32 (ec98142_1129_1_246 P) (ec98142_1129_1_401 P) (ec98142_1129_1_654 P i)

theorem ec98142_1129_1_665 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (i : OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.Label P), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 20309953695738793873570529280) ec98142_1129_1_313 (ec98142_1129_1_600 P i)) (ec98142_1129_1_246 P) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.pos ec98142_1129_1_313 ec98142_1129_1_32) :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (i : OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.Label P) ↦ ec98142_1129_1_602 P i ec98142_1129_1_32 (ec98142_1129_1_246 P) (ec98142_1129_1_401 P) (ec98142_1129_1_654 P i)

theorem ec98142_1129_1_666 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (i : OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.Label P), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 20309953695738793873570529280) ec98142_1129_1_313 (ec98142_1129_1_600 P i) ec98142_1129_1_32 (ec98142_1129_1_401 P) :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (i : OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.Label P) ↦ ec98142_1129_1_605 P i ec98142_1129_1_32 (ec98142_1129_1_246 P) (ec98142_1129_1_401 P) (ec98142_1129_1_654 P i)

theorem ec98142_1129_1_667 :
    OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass ec98142_1129_1_471 (Nat.add ec98142_1129_1_286 ec98142_1129_1_290) (Bool.or Bool.true Bool.false) :=
  ec98142_1129_1_658 (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.mul ec98142_1129_1_471 ec98142_1129_1_271 Bool.false (nat_lit 255) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.ofEqRev ec98142_1129_1_471 ec98142_1129_1_29 ec98142_1129_1_279 ec98142_1129_1_182 ec98142_1129_1_162 (ec98142_1129_1_472 ec98142_1129_1_38 ec98142_1129_1_29 ec98142_1129_1_378 ec98142_1129_1_475) (ec98142_1129_1_474 ec98142_1129_1_12 ec98142_1129_1_279 ec98142_1129_1_149 ec98142_1129_1_551) (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.Scale.liftUnit Bool.false ec98142_1129_1_273 Bool.false (nat_lit 1000000) (nat_lit 1) ec98142_1129_1_261)))

theorem ec98142_1129_1_670 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (i : OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.Label P), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 20309953695738793873570529280) ec98142_1129_1_313 (ec98142_1129_1_600 P i)) (ec98142_1129_1_309 P) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.pos ec98142_1129_1_313 ec98142_1129_1_9) :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (i : OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.Label P) ↦ ec98142_1129_1_602 P i ec98142_1129_1_9 (ec98142_1129_1_309 P) ec98142_1129_1_140 (ec98142_1129_1_666 P i)

theorem ec98142_1129_1_671 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (i : OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.Label P), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 20309953695738793873570529280) ec98142_1129_1_313 (ec98142_1129_1_600 P i)) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg (ec98142_1129_1_309 P)) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.neg ec98142_1129_1_313 ec98142_1129_1_9) :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (i : OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.Label P) ↦ ec98142_1129_1_603 P i ec98142_1129_1_9 (ec98142_1129_1_309 P) ec98142_1129_1_140 (ec98142_1129_1_666 P i)

theorem ec98142_1129_1_672 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (i : OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.Label P), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 20309953695738793873570529280) ec98142_1129_1_313 (ec98142_1129_1_600 P i) ec98142_1129_1_9 ec98142_1129_1_140 :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (i : OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.Label P) ↦ ec98142_1129_1_605 P i ec98142_1129_1_9 (ec98142_1129_1_309 P) ec98142_1129_1_140 (ec98142_1129_1_666 P i)

theorem ec98142_1129_1_676 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (i : OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.Label P), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 20309953695738793873570529280) ec98142_1129_1_313 (ec98142_1129_1_600 P i)) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg ec98142_1129_1_56) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.neg ec98142_1129_1_313 (nat_lit 1)) :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (i : OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.Label P) ↦ ec98142_1129_1_603 P i (nat_lit 1) ec98142_1129_1_56 (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.nil (nat_lit 20309953695738793873570529280)) (ec98142_1129_1_672 P i)

theorem ec98142_1129_1_677 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (i : OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.Label P), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 20309953695738793873570529280) ec98142_1129_1_313 (ec98142_1129_1_600 P i)) ec98142_1129_1_56 (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.pos ec98142_1129_1_313 (nat_lit 1)) :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (i : OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.Label P) ↦ ec98142_1129_1_602 P i (nat_lit 1) ec98142_1129_1_56 (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.nil (nat_lit 20309953695738793873570529280)) (ec98142_1129_1_672 P i)

theorem ec98142_1129_1_679 :
    @LT.lt.{0} Real Real.instLT ec98142_1129_1_90 ec98142_1129_1_298 :=
  ec98142_1129_1_110 ec98142_1129_1_423 ec98142_1129_1_434 ec98142_1129_1_90 ec98142_1129_1_298 ec98142_1129_1_142 ec98142_1129_1_183 (ec98142_1129_1_476 ec98142_1129_1_56 ec98142_1129_1_109 (nat_lit 3519) (ec98142_1129_1_474 (nat_lit 1) ec98142_1129_1_56 (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.nil (nat_lit 16124)) ec98142_1129_1_572)) (ec98142_1129_1_477 ec98142_1129_1_279 ec98142_1129_1_148 (nat_lit 256) (ec98142_1129_1_472 ec98142_1129_1_12 ec98142_1129_1_279 ec98142_1129_1_149 ec98142_1129_1_551)) (nat_lit 0) (@Eq.refl.{1} Bool Bool.true) ec98142_1129_1_667

theorem ec98142_1129_1_686 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec98142_1129_1_481 P) (Nat.add ec98142_1129_1_146 ec98142_1129_1_187) Bool.true :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.ofLT (ec98142_1129_1_481 P) ec98142_1129_1_90 ec98142_1129_1_298 ec98142_1129_1_146 ec98142_1129_1_187 (ec98142_1129_1_486 P ec98142_1129_1_56 ec98142_1129_1_112 (nat_lit 3519) (ec98142_1129_1_482 P (nat_lit 1) ec98142_1129_1_56 (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.nil (nat_lit 16124)) (ec98142_1129_1_575 P))) (ec98142_1129_1_485 P ec98142_1129_1_279 ec98142_1129_1_162 (nat_lit 256) (ec98142_1129_1_479 P ec98142_1129_1_12 ec98142_1129_1_279 ec98142_1129_1_149 (ec98142_1129_1_557 P))) ec98142_1129_1_679

theorem ec98142_1129_1_688 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec98142_1129_1_481 P) ec98142_1129_1_291 Bool.false → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec98142_1129_1_481 P) (Nat.add ec98142_1129_1_272 ec98142_1129_1_291) (Bool.or Bool.true Bool.false) :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.sum (ec98142_1129_1_481 P) ec98142_1129_1_272 ec98142_1129_1_291 Bool.true Bool.false (ec98142_1129_1_686 P)

theorem ec98142_1129_1_703 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec98142_1129_1_481 P) (Nat.add ec98142_1129_1_272 ec98142_1129_1_291) (Bool.or Bool.true Bool.false) :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) ↦ ec98142_1129_1_688 P (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.mul (ec98142_1129_1_481 P) ec98142_1129_1_275 Bool.false (nat_lit 255) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.ofLE (ec98142_1129_1_481 P) ec98142_1129_1_279 (ec98142_1129_1_70 P) ec98142_1129_1_148 ec98142_1129_1_195 (ec98142_1129_1_482 P ec98142_1129_1_12 ec98142_1129_1_279 ec98142_1129_1_149 (ec98142_1129_1_557 P)) (ec98142_1129_1_479 P ec98142_1129_1_38 (ec98142_1129_1_70 P) ec98142_1129_1_378 (ec98142_1129_1_484 P)) (OAI.NumberTheory.Transcendence.Arith.Scl.liftLe Bool.false ec98142_1129_1_273 (ec98142_1129_1_49 P) (ec98142_1129_1_288 P) ec98142_1129_1_619)))

theorem ec98142_1129_1_704 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters), @LT.lt.{0} Real Real.instLT ec98142_1129_1_90 (ec98142_1129_1_104 P) :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) ↦ ec98142_1129_1_110 (ec98142_1129_1_449 P) (Nat.add ec98142_1129_1_272 ec98142_1129_1_291) ec98142_1129_1_90 (ec98142_1129_1_104 P) ec98142_1129_1_142 (Nat.mul (nat_lit 256) ec98142_1129_1_182) (ec98142_1129_1_485 P ec98142_1129_1_56 ec98142_1129_1_109 (nat_lit 3519) (ec98142_1129_1_479 P (nat_lit 1) ec98142_1129_1_56 (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.nil (nat_lit 16124)) (ec98142_1129_1_575 P))) (ec98142_1129_1_486 P (ec98142_1129_1_70 P) ec98142_1129_1_182 (nat_lit 256) (ec98142_1129_1_482 P ec98142_1129_1_38 (ec98142_1129_1_70 P) ec98142_1129_1_378 (ec98142_1129_1_484 P))) (nat_lit 0) (@Eq.refl.{1} Bool Bool.true) (ec98142_1129_1_703 P)

theorem ec98142_1129_1_705 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec98142_1129_1_387 P) (Nat.add ec98142_1129_1_146 ec98142_1129_1_205) Bool.true :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.ofLT (ec98142_1129_1_387 P) ec98142_1129_1_90 (ec98142_1129_1_104 P) ec98142_1129_1_146 ec98142_1129_1_205 (ec98142_1129_1_394 P ec98142_1129_1_56 ec98142_1129_1_112 (nat_lit 3519) (ec98142_1129_1_392 P (nat_lit 1) ec98142_1129_1_56 (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.nil (nat_lit 16124)) (ec98142_1129_1_554 P))) (ec98142_1129_1_396 P (ec98142_1129_1_70 P) ec98142_1129_1_195 (nat_lit 256) (ec98142_1129_1_388 P ec98142_1129_1_38 (ec98142_1129_1_70 P) (ec98142_1129_1_250 P) (ec98142_1129_1_384 P))) (ec98142_1129_1_704 P)

theorem ec98142_1129_1_706 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec98142_1129_1_387 P) ec98142_1129_1_290 Bool.false → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec98142_1129_1_387 P) (Nat.add ec98142_1129_1_286 ec98142_1129_1_290) (Bool.or Bool.true Bool.false) :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.sum (ec98142_1129_1_387 P) ec98142_1129_1_286 ec98142_1129_1_290 Bool.true Bool.false (ec98142_1129_1_705 P)

theorem ec98142_1129_1_707 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec98142_1129_1_387 P) (Nat.add ec98142_1129_1_286 ec98142_1129_1_290) (Bool.or Bool.true Bool.false) :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) ↦ ec98142_1129_1_706 P (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.mul (ec98142_1129_1_387 P) ec98142_1129_1_271 Bool.false (nat_lit 255) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.ofLE (ec98142_1129_1_387 P) (ec98142_1129_1_70 P) (ec98142_1129_1_46 P) ec98142_1129_1_182 ec98142_1129_1_162 (ec98142_1129_1_392 P ec98142_1129_1_38 (ec98142_1129_1_70 P) (ec98142_1129_1_250 P) (ec98142_1129_1_384 P)) (ec98142_1129_1_388 P ec98142_1129_1_12 (ec98142_1129_1_46 P) ec98142_1129_1_149 (ec98142_1129_1_532 P)) (ec98142_1129_1_621 P)))

theorem ec98142_1129_1_711 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters), @LT.lt.{0} Real Real.instLT ec98142_1129_1_90 (ec98142_1129_1_69 P) :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) ↦ ec98142_1129_1_110 (ec98142_1129_1_339 P) ec98142_1129_1_434 ec98142_1129_1_90 (ec98142_1129_1_69 P) ec98142_1129_1_142 ec98142_1129_1_183 (ec98142_1129_1_396 P ec98142_1129_1_56 ec98142_1129_1_109 (nat_lit 3519) (ec98142_1129_1_388 P (nat_lit 1) ec98142_1129_1_56 (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.nil (nat_lit 16124)) (ec98142_1129_1_554 P))) (ec98142_1129_1_394 P (ec98142_1129_1_46 P) ec98142_1129_1_148 (nat_lit 256) (ec98142_1129_1_392 P ec98142_1129_1_12 (ec98142_1129_1_46 P) ec98142_1129_1_149 (ec98142_1129_1_532 P))) (nat_lit 0) (@Eq.refl.{1} Bool Bool.true) (ec98142_1129_1_707 P)

theorem ec98142_1129_1_713 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec98142_1129_1_460 P) (Nat.add ec98142_1129_1_145 ec98142_1129_1_216) Bool.true :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.ofLT (ec98142_1129_1_460 P) ec98142_1129_1_90 (ec98142_1129_1_69 P) ec98142_1129_1_145 ec98142_1129_1_216 (ec98142_1129_1_466 P ec98142_1129_1_56 ec98142_1129_1_126 (nat_lit 3519) (ec98142_1129_1_459 P (nat_lit 1) ec98142_1129_1_56 (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.nil (nat_lit 4531024)) (ec98142_1129_1_569 P))) (ec98142_1129_1_465 P (ec98142_1129_1_46 P) ec98142_1129_1_178 (nat_lit 256) (ec98142_1129_1_461 P ec98142_1129_1_47 (ec98142_1129_1_46 P) (ec98142_1129_1_354 P) (ec98142_1129_1_463 P))) (ec98142_1129_1_711 P)

theorem ec98142_1129_1_714 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec98142_1129_1_460 P) (Nat.mul (Nat.succ (nat_lit 299)) ec98142_1129_1_281) Bool.true :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) ↦ ec98142_1129_1_467 P ec98142_1129_1_281 Bool.true (nat_lit 299) (ec98142_1129_1_713 P)

theorem ec98142_1129_1_715 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec98142_1129_1_460 P) ec98142_1129_1_304 Bool.false → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec98142_1129_1_460 P) (Nat.add ec98142_1129_1_303 ec98142_1129_1_304) (Bool.or Bool.true Bool.false) :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.sum (ec98142_1129_1_460 P) ec98142_1129_1_303 ec98142_1129_1_304 Bool.true Bool.false (ec98142_1129_1_714 P)

theorem ec98142_1129_1_716 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec98142_1129_1_460 P) (Nat.add ec98142_1129_1_303 ec98142_1129_1_304) (Bool.or Bool.true Bool.false) :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) ↦ ec98142_1129_1_715 P (ec98142_1129_1_467 P ec98142_1129_1_284 Bool.false (nat_lit 255) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.ofEqRev (ec98142_1129_1_460 P) (ec98142_1129_1_78 P) (ec98142_1129_1_256 P) ec98142_1129_1_214 ec98142_1129_1_153 (ec98142_1129_1_466 P (ec98142_1129_1_46 P) ec98142_1129_1_180 (nat_lit 300) (ec98142_1129_1_459 P ec98142_1129_1_47 (ec98142_1129_1_46 P) (ec98142_1129_1_354 P) (ec98142_1129_1_463 P))) (ec98142_1129_1_461 P ec98142_1129_1_21 (ec98142_1129_1_256 P) ec98142_1129_1_139 (ec98142_1129_1_547 P)) (ec98142_1129_1_200 P)))

theorem ec98142_1129_1_719 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters), @LT.lt.{0} Real Real.instLT ec98142_1129_1_97 (ec98142_1129_1_268 P) :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.concludeLT (nat_lit 4531024) ec98142_1129_1_74 (ec98142_1129_1_413 P) (Nat.add ec98142_1129_1_303 ec98142_1129_1_304) ec98142_1129_1_97 (ec98142_1129_1_268 P) (Nat.mul (nat_lit 263925) ec98142_1129_1_111) (Nat.mul (nat_lit 64) ec98142_1129_1_166) (ec98142_1129_1_465 P ec98142_1129_1_56 ec98142_1129_1_111 (nat_lit 263925) (ec98142_1129_1_461 P (nat_lit 1) ec98142_1129_1_56 (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.nil (nat_lit 4531024)) (ec98142_1129_1_569 P))) (ec98142_1129_1_466 P (ec98142_1129_1_256 P) ec98142_1129_1_166 (nat_lit 64) (ec98142_1129_1_459 P ec98142_1129_1_21 (ec98142_1129_1_256 P) ec98142_1129_1_139 (ec98142_1129_1_547 P))) (nat_lit 3) (@Eq.refl.{1} Bool Bool.true) (ec98142_1129_1_716 P)

theorem ec98142_1129_1_725 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec98142_1129_1_507 P) (Nat.add ec98142_1129_1_193 ec98142_1129_1_233) Bool.true :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) ↦ ec98142_1129_1_513 P ec98142_1129_1_97 (ec98142_1129_1_268 P) ec98142_1129_1_193 ec98142_1129_1_233 (ec98142_1129_1_515 P ec98142_1129_1_56 ec98142_1129_1_163 (nat_lit 263925) (ec98142_1129_1_506 P (nat_lit 1) ec98142_1129_1_56 (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.nil (nat_lit 10725960)) (ec98142_1129_1_599 P))) (ec98142_1129_1_510 P (ec98142_1129_1_256 P) ec98142_1129_1_226 (nat_lit 64) (ec98142_1129_1_505 P ec98142_1129_1_79 (ec98142_1129_1_256 P) ec98142_1129_1_416 (ec98142_1129_1_509 P))) (ec98142_1129_1_719 P)

theorem ec98142_1129_1_726 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec98142_1129_1_507 P) (Nat.mul (Nat.succ (nat_lit 9)) ec98142_1129_1_330) Bool.true :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) ↦ ec98142_1129_1_511 P ec98142_1129_1_330 Bool.true (nat_lit 9) (ec98142_1129_1_725 P)

theorem ec98142_1129_1_727 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec98142_1129_1_507 P) ec98142_1129_1_218 Bool.true → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec98142_1129_1_507 P) (Nat.add ec98142_1129_1_345 ec98142_1129_1_218) (Bool.or Bool.true Bool.true) :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) ↦ ec98142_1129_1_514 P ec98142_1129_1_345 ec98142_1129_1_218 Bool.true Bool.true (ec98142_1129_1_726 P)

theorem ec98142_1129_1_731 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec98142_1129_1_507 P) (Nat.add ec98142_1129_1_345 ec98142_1129_1_218) (Bool.or Bool.true Bool.true) :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) ↦ ec98142_1129_1_727 P (ec98142_1129_1_511 P ec98142_1129_1_192 Bool.true (nat_lit 2610577) (ec98142_1129_1_513 P OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.zero ec98142_1129_1_56 (nat_lit 0) ec98142_1129_1_165 (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.zeroM (ec98142_1129_1_507 P)) (ec98142_1129_1_616 P) OAI.NumberTheory.Transcendence.Arith.Scl.Rules.one_rule))

theorem ec98142_1129_1_743 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec98142_1129_1_507 P) (Nat.add ec98142_1129_1_419 ec98142_1129_1_418) (Bool.or Bool.true Bool.true) :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) ↦ ec98142_1129_1_514 P ec98142_1129_1_419 ec98142_1129_1_418 Bool.true Bool.true (ec98142_1129_1_514 P ec98142_1129_1_230 ec98142_1129_1_335 Bool.false Bool.true (ec98142_1129_1_511 P ec98142_1129_1_215 Bool.false (nat_lit 639) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.ofLE (ec98142_1129_1_507 P) ec98142_1129_1_88 OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.zero ec98142_1129_1_194 (nat_lit 0) (ec98142_1129_1_506 P ec98142_1129_1_8 ec98142_1129_1_88 ec98142_1129_1_141 (ec98142_1129_1_593 P)) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.zeroP (ec98142_1129_1_507 P)) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.eqLe ec98142_1129_1_88 OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.zero (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.log_one_rule Bool.false)))) (ec98142_1129_1_511 P ec98142_1129_1_306 Bool.true (nat_lit 4095) (ec98142_1129_1_513 P ec98142_1129_1_265 ec98142_1129_1_92 ec98142_1129_1_221 ec98142_1129_1_177 (ec98142_1129_1_515 P ec98142_1129_1_248 ec98142_1129_1_210 (nat_lit 10) (ec98142_1129_1_506 P ec98142_1129_1_33 ec98142_1129_1_248 ec98142_1129_1_267 (ec98142_1129_1_570 P))) (ec98142_1129_1_510 P ec98142_1129_1_56 ec98142_1129_1_165 (nat_lit 7) (ec98142_1129_1_616 P)) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.concludeLT (nat_lit 680) ec98142_1129_1_41 ec98142_1129_1_347 (Nat.add ec98142_1129_1_152 ec98142_1129_1_106) ec98142_1129_1_265 ec98142_1129_1_92 (Nat.mul (nat_lit 10) ec98142_1129_1_128) (Nat.mul (nat_lit 7) ec98142_1129_1_75) (ec98142_1129_1_398 ec98142_1129_1_248 ec98142_1129_1_128 (nat_lit 10) (ec98142_1129_1_385 ec98142_1129_1_20 ec98142_1129_1_248 ec98142_1129_1_144 ec98142_1129_1_390)) (ec98142_1129_1_393 ec98142_1129_1_56 ec98142_1129_1_75 (nat_lit 7) (ec98142_1129_1_389 (nat_lit 1) ec98142_1129_1_56 (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.nil (nat_lit 680)) ec98142_1129_1_533)) (nat_lit 9) (@Eq.refl.{1} Bool Bool.true) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.ofLT ec98142_1129_1_391 ec98142_1129_1_258 (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale (nat_lit 70) ec98142_1129_1_56) ec98142_1129_1_152 ec98142_1129_1_106 (ec98142_1129_1_393 ec98142_1129_1_248 ec98142_1129_1_120 (nat_lit 100) (ec98142_1129_1_389 ec98142_1129_1_20 ec98142_1129_1_248 ec98142_1129_1_144 ec98142_1129_1_390)) (ec98142_1129_1_398 ec98142_1129_1_56 ec98142_1129_1_73 (nat_lit 70) (ec98142_1129_1_385 (nat_lit 1) ec98142_1129_1_56 (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.nil (nat_lit 680)) ec98142_1129_1_533)) OAI.NumberTheory.Transcendence.Arith.Scl.Rules.log_two_false.2))))) (ec98142_1129_1_731 P)

theorem ec98142_1129_1_746 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters), @LT.lt.{0} Real Real.instLT ec98142_1129_1_324 (ec98142_1129_1_256 P) :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.concludeLT (nat_lit 10725960) ec98142_1129_1_121 (ec98142_1129_1_496 P) (Nat.add ec98142_1129_1_419 ec98142_1129_1_418) ec98142_1129_1_324 (ec98142_1129_1_256 P) (Nat.add ec98142_1129_1_189 ec98142_1129_1_222) (ec98142_1129_1_133 ec98142_1129_1_79) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.addP (ec98142_1129_1_507 P) ec98142_1129_1_88 ec98142_1129_1_263 ec98142_1129_1_189 ec98142_1129_1_222 (ec98142_1129_1_505 P ec98142_1129_1_8 ec98142_1129_1_88 ec98142_1129_1_141 (ec98142_1129_1_593 P)) (ec98142_1129_1_510 P ec98142_1129_1_248 ec98142_1129_1_217 (nat_lit 64) (ec98142_1129_1_505 P ec98142_1129_1_33 ec98142_1129_1_248 ec98142_1129_1_267 (ec98142_1129_1_570 P)))) (ec98142_1129_1_506 P ec98142_1129_1_79 (ec98142_1129_1_256 P) ec98142_1129_1_416 (ec98142_1129_1_509 P)) (nat_lit 639) (@Eq.refl.{1} Bool Bool.true) (ec98142_1129_1_743 P)

theorem ec98142_1129_1_747 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters), OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.le (ec98142_1129_1_246 P) ec98142_1129_1_81 → False :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.revLe (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.le (ec98142_1129_1_246 P) ec98142_1129_1_81) (ec98142_1129_1_256 P) ec98142_1129_1_324 (ec98142_1129_1_36 (nat_lit 64) (ec98142_1129_1_246 P) ec98142_1129_1_56 ((ec98142_1129_1_197 P).1 (OAI.NumberTheory.Transcendence.Arith.Scl.chainSW OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.zero (ec98142_1129_1_49 P) (ec98142_1129_1_6 P) (ec98142_1129_1_620 P) (ec98142_1129_1_19 P)))) (ec98142_1129_1_746 P)

theorem ec98142_1129_1_748 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters), @LT.lt.{0} Real Real.instLT ec98142_1129_1_81 (ec98142_1129_1_246 P) :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.notLe (ec98142_1129_1_246 P) ec98142_1129_1_81 (ec98142_1129_1_747 P)

theorem ec98142_1129_1_774 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (i : OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.Label P), @Ne.{1} (OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.Label P) i (OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters.star P) → @LT.lt.{0} Int Int.instLTInt ec98142_1129_1_37 (ec98142_1129_1_243 P i) :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (i : OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.Label P) (hi : @Ne.{1} (OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.Label P) i (OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters.star P)) ↦ ec98142_1129_1_596 P i hi

theorem ec98142_1129_1_775 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (i : OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.Label P) (z : Int) (d : Nat) (x : Real) (t : OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 32) d), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 32) ec98142_1129_1_224 (ec98142_1129_1_580 P i z) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 32) d) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 32) d x t) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 32) ec98142_1129_1_224 (ec98142_1129_1_580 P i z)) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg x) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.neg ec98142_1129_1_224 d) :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (i : OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.Label P) (z : Int) ↦ ec98142_1129_1_581 P i z

theorem ec98142_1129_1_776 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (i : OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.Label P) (z : Int), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 32) ec98142_1129_1_224 (ec98142_1129_1_580 P i z) ec98142_1129_1_224 (ec98142_1129_1_580 P i z) :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (i : OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.Label P) (z : Int) ↦ ec98142_1129_1_584 P i z

theorem ec98142_1129_1_781 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (i : OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.Label P) (z : Int) (k l : Nat) (s t : Bool), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec98142_1129_1_582 P i z) k s → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec98142_1129_1_582 P i z) l t → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec98142_1129_1_582 P i z) (Nat.add k l) (Bool.or s t) :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (i : OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.Label P) (z : Int) ↦ ec98142_1129_1_586 P i z

theorem ec98142_1129_1_783 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (i : OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.Label P) (z : Int) (d : Nat) (x : Real) (t : OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 32) d), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 32) ec98142_1129_1_224 (ec98142_1129_1_580 P i z) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 32) d) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 32) d x t) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 32) ec98142_1129_1_224 (ec98142_1129_1_580 P i z)) x (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.pos ec98142_1129_1_224 d) :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (i : OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.Label P) (z : Int) ↦ ec98142_1129_1_583 P i z

theorem ec98142_1129_1_784 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (i : OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.Label P) (z : Int), Not (@LE.le.{0} Real Real.instLE (ec98142_1129_1_337 P i z) (ec98142_1129_1_374 P)) → @LT.lt.{0} Real Real.instLT (ec98142_1129_1_374 P) (ec98142_1129_1_780 P i z) :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (i : OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.Label P) (z : Int) (h : Not (@LE.le.{0} Real Real.instLE (ec98142_1129_1_337 P i z) (ec98142_1129_1_374 P))) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Asym.realNLe (ec98142_1129_1_780 P i z) (ec98142_1129_1_374 P) h

end OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport
end
end

section
-- module Solutions.OAIQ844VE.EffectiveVojta_Obstruction_Padding
attribute [-instance] _root_.AlgebraicGeometry.AffineSpace.instSmoothOverSchemeInferInstanceOverClass_solutions _root_.AlgebraicGeometry.IsSchemeTheoreticallyDominant.instToImage_solutions _root_.AlgebraicGeometry.Scheme.IdealSheafData.instIsIntegralSubschemeVanishingIdealClosureCarrierCarrierCommRingCatSingletonSet_solutions _root_.AlgebraicGeometry.Scheme.IdealSheafData.instIsReducedSubschemeVanishingIdeal_solutions _root_.AlgebraicGeometry.flat_fromSpecStalk _root_.DualNumber.localRing _root_.OAI.NumberTheory.ABC.Scale.instNeZeroNatMstar _root_.OAI.NumberTheory.ABC.Scale.instNeZeroNatN _root_.OAI.NumberTheory.ABC.Scale.instNeZeroNatN_1 _root_.OAI.NumberTheory.Transcendence.Deep.instPreservesLimitsOfShapeArrowLeftFunc_solutions _root_.OAI.NumberTheory.Transcendence.Deep.instPreservesLimitsOfShapeArrowRightFunc_solutions _root_.OAI.NumberTheory.Transcendence.GA.Piece.instMulDeg0 _root_.OAI.NumberTheory.Transcendence.GA.Piece.instNatCastDeg0 _root_.OAI.NumberTheory.Transcendence.GA.Piece.instOneDeg0 _root_.OAI.NumberTheory.Transcendence.GA.Piece.instPowDeg0Nat _root_.OAI.NumberTheory.Transcendence.PrelogSh.instPowOverNat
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

@[reducible] noncomputable def ec69537_1574_1_27 :
    Nat → Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.pos ec69537_1574_1_26

@[reducible] noncomputable def ec69537_1574_1_32 :
    Nat → Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.neg ec69537_1574_1_26

@[reducible] noncomputable def ec69537_1574_1_33 :
    Nat :=
  ec69537_1574_1_27 (nat_lit 1)

@[reducible] noncomputable def ec69537_1574_1_35 :
    Nat :=
  ec69537_1574_1_32 (nat_lit 1)

@[reducible] noncomputable def ec69537_1574_1_39 :
    Nat :=
  Nat.mul (nat_lit 1000000) ec69537_1574_1_35

@[reducible] noncomputable def ec69537_1574_1_40 :
    Nat :=
  Nat.add (nat_lit 0) ec69537_1574_1_33

@[reducible] noncomputable def ec69537_1574_1_42 :
    Nat :=
  ec69537_1574_1_27 ec69537_1574_1_4

@[reducible] noncomputable def ec69537_1574_1_46 :
    Nat :=
  Nat.mul (Nat.succ (nat_lit 999999)) ec69537_1574_1_40

@[reducible] noncomputable def ec69537_1574_1_55 :
    Nat :=
  Nat.add ec69537_1574_1_39 ec69537_1574_1_42

theorem ec69537_1574_1_72 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters), @LE.le.{0} Real Real.instLE (@Nat.cast.{0} Real Real.instNatCast ec69537_1574_1_63) (@Nat.cast.{0} Real Real.instNatCast (OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters.s P)) :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Asym.natLe ec69537_1574_1_63 (OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters.s P) (OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.scale_bounds P).1

theorem ec69537_1574_1_81 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters), And (@LT.lt.{0} Real Real.instLT (@OfNat.ofNat.{0} Real (nat_lit 0) (@Zero.toOfNat0.{0} Real Real.instZero)) (Real.exp (ec69537_1574_1_76 P))) (@Eq.{1} Real (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.false (Real.exp (ec69537_1574_1_76 P))) (ec69537_1574_1_76 P)) :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Rules.exp_false (ec69537_1574_1_76 P)

theorem ec69537_1574_1_87 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters), And (@LT.lt.{0} Real Real.instLT (@OfNat.ofNat.{0} Real (nat_lit 0) (@Zero.toOfNat0.{0} Real Real.instZero)) (ec69537_1574_1_82 P) → @LT.lt.{0} Real Real.instLT (@OfNat.ofNat.{0} Real (nat_lit 0) (@Zero.toOfNat0.{0} Real Real.instZero)) (OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters.H P) → @LT.lt.{0} Real Real.instLT (@OfNat.ofNat.{0} Real (nat_lit 0) (@Zero.toOfNat0.{0} Real Real.instZero)) (@HMul.hMul.{0, 0, 0} Real Real Real (@instHMul.{0} Real Real.instMul) (ec69537_1574_1_82 P) (OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters.H P))) (And (@LT.lt.{0} Real Real.instLT (@OfNat.ofNat.{0} Real (nat_lit 0) (@Zero.toOfNat0.{0} Real Real.instZero)) (ec69537_1574_1_82 P) → @LT.lt.{0} Real Real.instLT (OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters.H P) (@OfNat.ofNat.{0} Real (nat_lit 0) (@Zero.toOfNat0.{0} Real Real.instZero)) → @LT.lt.{0} Real Real.instLT (@HMul.hMul.{0, 0, 0} Real Real Real (@instHMul.{0} Real Real.instMul) (ec69537_1574_1_82 P) (OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters.H P)) (@OfNat.ofNat.{0} Real (nat_lit 0) (@Zero.toOfNat0.{0} Real Real.instZero))) (And (@LT.lt.{0} Real Real.instLT (ec69537_1574_1_82 P) (@OfNat.ofNat.{0} Real (nat_lit 0) (@Zero.toOfNat0.{0} Real Real.instZero)) → @LT.lt.{0} Real Real.instLT (@OfNat.ofNat.{0} Real (nat_lit 0) (@Zero.toOfNat0.{0} Real Real.instZero)) (OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters.H P) → @LT.lt.{0} Real Real.instLT (@HMul.hMul.{0, 0, 0} Real Real Real (@instHMul.{0} Real Real.instMul) (ec69537_1574_1_82 P) (OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters.H P)) (@OfNat.ofNat.{0} Real (nat_lit 0) (@Zero.toOfNat0.{0} Real Real.instZero))) (And (@LT.lt.{0} Real Real.instLT (ec69537_1574_1_82 P) (@OfNat.ofNat.{0} Real (nat_lit 0) (@Zero.toOfNat0.{0} Real Real.instZero)) → @LT.lt.{0} Real Real.instLT (OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters.H P) (@OfNat.ofNat.{0} Real (nat_lit 0) (@Zero.toOfNat0.{0} Real Real.instZero)) → @LT.lt.{0} Real Real.instLT (@OfNat.ofNat.{0} Real (nat_lit 0) (@Zero.toOfNat0.{0} Real Real.instZero)) (@HMul.hMul.{0, 0, 0} Real Real Real (@instHMul.{0} Real Real.instMul) (ec69537_1574_1_82 P) (OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters.H P))) (And (@LE.le.{0} Real Real.instLE (@OfNat.ofNat.{0} Real (nat_lit 0) (@Zero.toOfNat0.{0} Real Real.instZero)) (ec69537_1574_1_82 P) → @LE.le.{0} Real Real.instLE (@OfNat.ofNat.{0} Real (nat_lit 0) (@Zero.toOfNat0.{0} Real Real.instZero)) (OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters.H P) → @LE.le.{0} Real Real.instLE (@OfNat.ofNat.{0} Real (nat_lit 0) (@Zero.toOfNat0.{0} Real Real.instZero)) (@HMul.hMul.{0, 0, 0} Real Real Real (@instHMul.{0} Real Real.instMul) (ec69537_1574_1_82 P) (OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters.H P))) (And (@LE.le.{0} Real Real.instLE (@OfNat.ofNat.{0} Real (nat_lit 0) (@Zero.toOfNat0.{0} Real Real.instZero)) (ec69537_1574_1_82 P) → @LE.le.{0} Real Real.instLE (OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters.H P) (@OfNat.ofNat.{0} Real (nat_lit 0) (@Zero.toOfNat0.{0} Real Real.instZero)) → @LE.le.{0} Real Real.instLE (@HMul.hMul.{0, 0, 0} Real Real Real (@instHMul.{0} Real Real.instMul) (ec69537_1574_1_82 P) (OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters.H P)) (@OfNat.ofNat.{0} Real (nat_lit 0) (@Zero.toOfNat0.{0} Real Real.instZero))) (And (@LE.le.{0} Real Real.instLE (ec69537_1574_1_82 P) (@OfNat.ofNat.{0} Real (nat_lit 0) (@Zero.toOfNat0.{0} Real Real.instZero)) → @LE.le.{0} Real Real.instLE (@OfNat.ofNat.{0} Real (nat_lit 0) (@Zero.toOfNat0.{0} Real Real.instZero)) (OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters.H P) → @LE.le.{0} Real Real.instLE (@HMul.hMul.{0, 0, 0} Real Real Real (@instHMul.{0} Real Real.instMul) (ec69537_1574_1_82 P) (OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters.H P)) (@OfNat.ofNat.{0} Real (nat_lit 0) (@Zero.toOfNat0.{0} Real Real.instZero))) (And (@LE.le.{0} Real Real.instLE (ec69537_1574_1_82 P) (@OfNat.ofNat.{0} Real (nat_lit 0) (@Zero.toOfNat0.{0} Real Real.instZero)) → @LE.le.{0} Real Real.instLE (OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters.H P) (@OfNat.ofNat.{0} Real (nat_lit 0) (@Zero.toOfNat0.{0} Real Real.instZero)) → @LE.le.{0} Real Real.instLE (@OfNat.ofNat.{0} Real (nat_lit 0) (@Zero.toOfNat0.{0} Real Real.instZero)) (@HMul.hMul.{0, 0, 0} Real Real Real (@instHMul.{0} Real Real.instMul) (ec69537_1574_1_82 P) (OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters.H P))) (And (@LE.le.{0} Real Real.instLE (@OfNat.ofNat.{0} Real (nat_lit 0) (@Zero.toOfNat0.{0} Real Real.instZero)) (ec69537_1574_1_82 P) → @LE.le.{0} Real Real.instLE (ec69537_1574_1_82 P) (@OfNat.ofNat.{0} Real (nat_lit 0) (@Zero.toOfNat0.{0} Real Real.instZero)) → @Eq.{1} Real (@HMul.hMul.{0, 0, 0} Real Real Real (@instHMul.{0} Real Real.instMul) (ec69537_1574_1_82 P) (OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters.H P)) (@OfNat.ofNat.{0} Real (nat_lit 0) (@Zero.toOfNat0.{0} Real Real.instZero))) (And (@LE.le.{0} Real Real.instLE (@OfNat.ofNat.{0} Real (nat_lit 0) (@Zero.toOfNat0.{0} Real Real.instZero)) (OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters.H P) → @LE.le.{0} Real Real.instLE (OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters.H P) (@OfNat.ofNat.{0} Real (nat_lit 0) (@Zero.toOfNat0.{0} Real Real.instZero)) → @Eq.{1} Real (@HMul.hMul.{0, 0, 0} Real Real Real (@instHMul.{0} Real Real.instMul) (ec69537_1574_1_82 P) (OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters.H P)) (@OfNat.ofNat.{0} Real (nat_lit 0) (@Zero.toOfNat0.{0} Real Real.instZero))) (And (@LT.lt.{0} Real Real.instLT (@OfNat.ofNat.{0} Real (nat_lit 0) (@Zero.toOfNat0.{0} Real Real.instZero)) (@HMul.hMul.{0, 0, 0} Real Real Real (@instHMul.{0} Real Real.instMul) (ec69537_1574_1_82 P) (OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters.H P)) → @Eq.{1} Real (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.false (@HMul.hMul.{0, 0, 0} Real Real Real (@instHMul.{0} Real Real.instMul) (ec69537_1574_1_82 P) (OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters.H P))) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.add (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.false (ec69537_1574_1_82 P)) (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.false (OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters.H P)))) (@LT.lt.{0} Real Real.instLT (@HMul.hMul.{0, 0, 0} Real Real Real (@instHMul.{0} Real Real.instMul) (ec69537_1574_1_82 P) (OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters.H P)) (@OfNat.ofNat.{0} Real (nat_lit 0) (@Zero.toOfNat0.{0} Real Real.instZero)) → @Eq.{1} Real (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.false (@HMul.hMul.{0, 0, 0} Real Real Real (@instHMul.{0} Real Real.instMul) (ec69537_1574_1_82 P) (OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters.H P))) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.add (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.false (ec69537_1574_1_82 P)) (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.false (OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters.H P)))))))))))))) :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Rules.mul_rules Bool.false (ec69537_1574_1_82 P) (OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters.H P)

@[reducible] noncomputable def ec69537_1574_1_94 :
    Nat :=
  ec69537_1574_1_91 (nat_lit 1)

@[reducible] noncomputable def ec69537_1574_1_100 :
    Nat :=
  ec69537_1574_1_92 ec69537_1574_1_6

@[reducible] noncomputable def ec69537_1574_1_101 :
    Nat :=
  ec69537_1574_1_91 ec69537_1574_1_6

@[reducible] noncomputable def ec69537_1574_1_103 :
    Nat :=
  Nat.mul (nat_lit 1048576) ec69537_1574_1_94

@[reducible] noncomputable def ec69537_1574_1_104 :
    Nat :=
  Nat.add (nat_lit 0) ec69537_1574_1_94

@[reducible] noncomputable def ec69537_1574_1_106 :
    Nat :=
  ec69537_1574_1_92 ec69537_1574_1_20

@[reducible] noncomputable def ec69537_1574_1_107 :
    Nat :=
  Nat.mul (Nat.succ (nat_lit 1346053119)) ec69537_1574_1_104

@[reducible] noncomputable def ec69537_1574_1_108 :
    Nat :=
  ec69537_1574_1_91 ec69537_1574_1_34

@[reducible] noncomputable def ec69537_1574_1_109 :
    Nat :=
  ec69537_1574_1_92 ec69537_1574_1_34

@[reducible] noncomputable def ec69537_1574_1_110 :
    Nat :=
  Nat.mul (nat_lit 594) ec69537_1574_1_106

theorem ec69537_1574_1_112 :
    @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 4000004) ec69537_1574_1_26 ec69537_1574_1_97 ec69537_1574_1_26 ec69537_1574_1_97 :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.full (nat_lit 4000004) ec69537_1574_1_26 ec69537_1574_1_97

theorem ec69537_1574_1_113 :
    ∀ (d : Nat) (x : Real) (t : OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 4000004) d), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 4000004) ec69537_1574_1_26 ec69537_1574_1_97 (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 4000004) d) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 4000004) d x t) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 4000004) ec69537_1574_1_26 ec69537_1574_1_97) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg x) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.neg ec69537_1574_1_26 d) :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.atomM (nat_lit 4000004) ec69537_1574_1_26 ec69537_1574_1_97

theorem ec69537_1574_1_115 :
    ∀ (d : Nat) (x : Real) (t : OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 4000004) d), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 4000004) ec69537_1574_1_26 ec69537_1574_1_97 (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 4000004) d) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 4000004) d x t) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 4000004) ec69537_1574_1_26 ec69537_1574_1_97) x (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.pos ec69537_1574_1_26 d) :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.atomP (nat_lit 4000004) ec69537_1574_1_26 ec69537_1574_1_97

@[reducible] noncomputable def ec69537_1574_1_117 :
    Nat :=
  ec69537_1574_1_91 ec69537_1574_1_41

@[reducible] noncomputable def ec69537_1574_1_118 :
    Nat :=
  ec69537_1574_1_92 ec69537_1574_1_41

@[reducible] noncomputable def ec69537_1574_1_119 :
    Nat :=
  Nat.mul (nat_lit 6) ec69537_1574_1_109

@[reducible] noncomputable def ec69537_1574_1_120 :
    Nat :=
  ec69537_1574_1_91 ec69537_1574_1_43

@[reducible] noncomputable def ec69537_1574_1_121 :
    Nat :=
  ec69537_1574_1_92 ec69537_1574_1_43

@[reducible] noncomputable def ec69537_1574_1_122 :
    Nat :=
  ec69537_1574_1_91 ec69537_1574_1_48

@[reducible] noncomputable def ec69537_1574_1_123 :
    Nat :=
  ec69537_1574_1_92 ec69537_1574_1_48

@[reducible] noncomputable def ec69537_1574_1_124 :
    Nat :=
  ec69537_1574_1_92 ec69537_1574_1_50

@[reducible] noncomputable def ec69537_1574_1_125 :
    Nat :=
  Nat.mul (nat_lit 256) ec69537_1574_1_122

@[reducible] noncomputable def ec69537_1574_1_126 :
    Nat :=
  ec69537_1574_1_91 ec69537_1574_1_50

@[reducible] noncomputable def ec69537_1574_1_127 :
    Nat :=
  Nat.mul (nat_lit 6) ec69537_1574_1_123

@[reducible] noncomputable def ec69537_1574_1_128 :
    Nat :=
  ec69537_1574_1_91 ec69537_1574_1_51

@[reducible] noncomputable def ec69537_1574_1_129 :
    Nat :=
  ec69537_1574_1_92 ec69537_1574_1_51

@[reducible] noncomputable def ec69537_1574_1_130 :
    Nat :=
  Nat.mul (nat_lit 380) ec69537_1574_1_126

@[reducible] noncomputable def ec69537_1574_1_131 :
    Nat :=
  Nat.mul (nat_lit 385) ec69537_1574_1_124

@[reducible] noncomputable def ec69537_1574_1_132 :
    Nat :=
  Nat.mul (nat_lit 65536) ec69537_1574_1_129

@[reducible] noncomputable def ec69537_1574_1_133 :
    Nat :=
  ec69537_1574_1_92 ec69537_1574_1_54

@[reducible] noncomputable def ec69537_1574_1_134 :
    Nat :=
  ec69537_1574_1_91 ec69537_1574_1_54

@[reducible] noncomputable def ec69537_1574_1_137 :
    Nat :=
  Nat.mul (nat_lit 300) ec69537_1574_1_133

@[reducible] noncomputable def ec69537_1574_1_140 :
    Nat :=
  ec69537_1574_1_91 ec69537_1574_1_66

@[reducible] noncomputable def ec69537_1574_1_142 :
    Nat :=
  ec69537_1574_1_91 ec69537_1574_1_68

@[reducible] noncomputable def ec69537_1574_1_145 :
    Nat :=
  ec69537_1574_1_92 ec69537_1574_1_71

@[reducible] noncomputable def ec69537_1574_1_146 :
    Nat :=
  ec69537_1574_1_92 ec69537_1574_1_74

@[reducible] noncomputable def ec69537_1574_1_147 :
    Nat :=
  ec69537_1574_1_91 ec69537_1574_1_74

@[reducible] noncomputable def ec69537_1574_1_148 :
    Nat :=
  ec69537_1574_1_91 ec69537_1574_1_77

@[reducible] noncomputable def ec69537_1574_1_149 :
    Nat :=
  ec69537_1574_1_92 ec69537_1574_1_77

@[reducible] noncomputable def ec69537_1574_1_150 :
    Nat :=
  ec69537_1574_1_92 ec69537_1574_1_83

@[reducible] noncomputable def ec69537_1574_1_151 :
    Nat :=
  ec69537_1574_1_91 ec69537_1574_1_83

@[reducible] noncomputable def ec69537_1574_1_152 :
    Nat :=
  ec69537_1574_1_91 ec69537_1574_1_86

@[reducible] noncomputable def ec69537_1574_1_153 :
    Nat :=
  ec69537_1574_1_92 ec69537_1574_1_86

@[reducible] noncomputable def ec69537_1574_1_155 :
    Nat :=
  ec69537_1574_1_91 ec69537_1574_1_89

@[reducible] noncomputable def ec69537_1574_1_156 :
    Nat :=
  ec69537_1574_1_92 ec69537_1574_1_89

@[reducible] noncomputable def ec69537_1574_1_158 :
    Nat :=
  Nat.add ec69537_1574_1_106 ec69537_1574_1_108

@[reducible] noncomputable def ec69537_1574_1_160 :
    Nat :=
  Nat.add ec69537_1574_1_120 ec69537_1574_1_103

@[reducible] noncomputable def ec69537_1574_1_161 :
    Nat :=
  Nat.mul (Nat.succ (nat_lit 589823999)) ec69537_1574_1_158

@[reducible] noncomputable def ec69537_1574_1_162 :
    Nat :=
  Nat.add ec69537_1574_1_119 ec69537_1574_1_118

@[reducible] noncomputable def ec69537_1574_1_163 :
    Nat :=
  Nat.add ec69537_1574_1_110 ec69537_1574_1_125

@[reducible] noncomputable def ec69537_1574_1_164 :
    Nat :=
  Nat.add ec69537_1574_1_127 ec69537_1574_1_117

@[reducible] noncomputable def ec69537_1574_1_165 :
    Nat :=
  Nat.mul (Nat.succ (nat_lit 2303999)) ec69537_1574_1_163

@[reducible] noncomputable def ec69537_1574_1_166 :
    Nat :=
  Nat.add ec69537_1574_1_121 ec69537_1574_1_126

@[reducible] noncomputable def ec69537_1574_1_167 :
    Nat :=
  ec69537_1574_1_10 ec69537_1574_1_164

@[reducible] noncomputable def ec69537_1574_1_169 :
    Nat :=
  ec69537_1574_1_5 ec69537_1574_1_166

@[reducible] noncomputable def ec69537_1574_1_170 :
    Nat :=
  Nat.add ec69537_1574_1_100 ec69537_1574_1_152

@[reducible] noncomputable def ec69537_1574_1_171 :
    Nat :=
  Nat.add ec69537_1574_1_137 ec69537_1574_1_128

@[reducible] noncomputable def ec69537_1574_1_172 :
    Nat :=
  ec69537_1574_1_10 ec69537_1574_1_170

@[reducible] noncomputable def ec69537_1574_1_173 :
    Nat :=
  Nat.mul (Nat.succ (nat_lit 327679)) ec69537_1574_1_171

@[reducible] noncomputable def ec69537_1574_1_177 :
    Nat :=
  Nat.add ec69537_1574_1_130 ec69537_1574_1_148

@[reducible] noncomputable def ec69537_1574_1_178 :
    Nat :=
  Nat.add ec69537_1574_1_150 ec69537_1574_1_131

theorem ec69537_1574_1_180 :
    @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 4000004) ec69537_1574_1_26 ec69537_1574_1_97 ec69537_1574_1_4 ec69537_1574_1_45 :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.tail (nat_lit 4000004) ec69537_1574_1_26 ec69537_1574_1_97 ec69537_1574_1_4 ec69537_1574_1_69 ec69537_1574_1_45 ec69537_1574_1_112

@[reducible] noncomputable def ec69537_1574_1_181 :
    Nat :=
  Nat.add ec69537_1574_1_149 ec69537_1574_1_140

@[reducible] noncomputable def ec69537_1574_1_182 :
    Nat :=
  Nat.add ec69537_1574_1_147 ec69537_1574_1_142

@[reducible] noncomputable def ec69537_1574_1_183 :
    Nat :=
  Nat.add ec69537_1574_1_156 ec69537_1574_1_134

@[reducible] noncomputable def ec69537_1574_1_184 :
    Nat :=
  ec69537_1574_1_10 ec69537_1574_1_183

@[reducible] noncomputable def ec69537_1574_1_185 :
    Nat :=
  Nat.add ec69537_1574_1_162 ec69537_1574_1_101

@[reducible] noncomputable def ec69537_1574_1_186 :
    Nat :=
  Nat.add ec69537_1574_1_146 ec69537_1574_1_151

@[reducible] noncomputable def ec69537_1574_1_187 :
    Nat :=
  ec69537_1574_1_10 ec69537_1574_1_185

@[reducible] noncomputable def ec69537_1574_1_189 :
    Nat :=
  Nat.add ec69537_1574_1_153 ec69537_1574_1_155

@[reducible] noncomputable def ec69537_1574_1_190 :
    Nat :=
  Nat.add ec69537_1574_1_132 ec69537_1574_1_160

@[reducible] noncomputable def ec69537_1574_1_191 :
    Nat :=
  ec69537_1574_1_10 ec69537_1574_1_189

@[reducible] noncomputable def ec69537_1574_1_192 :
    Nat :=
  ec69537_1574_1_5 ec69537_1574_1_190

@[reducible] noncomputable def ec69537_1574_1_195 :
    Nat :=
  Nat.add ec69537_1574_1_145 ec69537_1574_1_182

@[reducible] noncomputable def ec69537_1574_1_198 :
    Nat :=
  Nat.add ec69537_1574_1_167 ec69537_1574_1_165

@[reducible] noncomputable def ec69537_1574_1_199 :
    Nat :=
  Nat.add ec69537_1574_1_195 ec69537_1574_1_107

@[reducible] noncomputable def ec69537_1574_1_200 :
    Nat :=
  Nat.add ec69537_1574_1_173 ec69537_1574_1_181

@[reducible] noncomputable def ec69537_1574_1_201 :
    Nat :=
  Nat.add ec69537_1574_1_177 ec69537_1574_1_178

@[reducible] noncomputable def ec69537_1574_1_202 :
    Nat :=
  Nat.add ec69537_1574_1_172 ec69537_1574_1_187

@[reducible] noncomputable def ec69537_1574_1_204 :
    Nat :=
  Nat.add ec69537_1574_1_161 ec69537_1574_1_198

@[reducible] noncomputable def ec69537_1574_1_205 :
    Nat :=
  Nat.add ec69537_1574_1_191 ec69537_1574_1_192

@[reducible] noncomputable def ec69537_1574_1_209 :
    Nat :=
  Nat.add ec69537_1574_1_186 ec69537_1574_1_201

@[reducible] noncomputable def ec69537_1574_1_215 :
    Nat :=
  Nat.add ec69537_1574_1_202 ec69537_1574_1_204

@[reducible] noncomputable def ec69537_1574_1_217 :
    Nat :=
  Nat.add ec69537_1574_1_200 ec69537_1574_1_209

theorem ec69537_1574_1_221 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (d : Nat) (x : Real) (t : OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 19924768308) d), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 19924768308) ec69537_1574_1_90 (ec69537_1574_1_219 P) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 19924768308) d) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 19924768308) d x t) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 19924768308) ec69537_1574_1_90 (ec69537_1574_1_219 P)) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg x) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.neg ec69537_1574_1_90 d) :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.atomM (nat_lit 19924768308) ec69537_1574_1_90 (ec69537_1574_1_219 P)

theorem ec69537_1574_1_222 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (d : Nat) (x : Real) (t : OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 19924768308) d), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 19924768308) ec69537_1574_1_90 (ec69537_1574_1_219 P) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 19924768308) d) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 19924768308) d x t) → @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 19924768308) ec69537_1574_1_90 (ec69537_1574_1_219 P) d t :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.tail (nat_lit 19924768308) ec69537_1574_1_90 (ec69537_1574_1_219 P)

theorem ec69537_1574_1_223 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (d : Nat) (x : Real) (t : OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 19924768308) d), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 19924768308) ec69537_1574_1_90 (ec69537_1574_1_219 P) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 19924768308) d) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 19924768308) d x t) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 19924768308) ec69537_1574_1_90 (ec69537_1574_1_219 P)) x (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.pos ec69537_1574_1_90 d) :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.atomP (nat_lit 19924768308) ec69537_1574_1_90 (ec69537_1574_1_219 P)

theorem ec69537_1574_1_225 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 19924768308) ec69537_1574_1_90 (ec69537_1574_1_219 P) ec69537_1574_1_90 (ec69537_1574_1_219 P) :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.full (nat_lit 19924768308) ec69537_1574_1_90 (ec69537_1574_1_219 P)

theorem ec69537_1574_1_226 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (x y : Real) (k l : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec69537_1574_1_224 P) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg x) k → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec69537_1574_1_224 P) y l → @LT.lt.{0} Real Real.instLT x y → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec69537_1574_1_224 P) (Nat.add k l) Bool.true :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.ofLT (ec69537_1574_1_224 P)

theorem ec69537_1574_1_227 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (x : Real) (k n : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec69537_1574_1_224 P) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg x) k → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec69537_1574_1_224 P) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale n x)) (Nat.mul n k) :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.scaleM (ec69537_1574_1_224 P)

theorem ec69537_1574_1_229 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (x y : Real) (k l : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec69537_1574_1_224 P) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg x) k → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec69537_1574_1_224 P) y l → @LE.le.{0} Real Real.instLE x y → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec69537_1574_1_224 P) (Nat.add k l) Bool.false :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.ofLE (ec69537_1574_1_224 P)

theorem ec69537_1574_1_230 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (k : Nat) (s : Bool) (n : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec69537_1574_1_224 P) k s → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec69537_1574_1_224 P) (Nat.mul (Nat.succ n) k) s :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.mul (ec69537_1574_1_224 P)

theorem ec69537_1574_1_231 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (x y : Real) (k l : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec69537_1574_1_224 P) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg x) k → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec69537_1574_1_224 P) y l → @Eq.{1} Real y x → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec69537_1574_1_224 P) (Nat.add k l) Bool.false :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.ofEqRev (ec69537_1574_1_224 P)

theorem ec69537_1574_1_232 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (x y : Real) (k l : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec69537_1574_1_224 P) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg x) k → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec69537_1574_1_224 P) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg y) l → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec69537_1574_1_224 P) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.add x y)) (Nat.add k l) :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.addM (ec69537_1574_1_224 P)

theorem ec69537_1574_1_233 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (x : Real) (k n : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec69537_1574_1_224 P) x k → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec69537_1574_1_224 P) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale n x) (Nat.mul n k) :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.scaleP (ec69537_1574_1_224 P)

theorem ec69537_1574_1_234 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (x y : Real) (k l : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec69537_1574_1_224 P) x k → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec69537_1574_1_224 P) y l → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec69537_1574_1_224 P) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.add x y) (Nat.add k l) :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.addP (ec69537_1574_1_224 P)

theorem ec69537_1574_1_235 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (k l : Nat) (s t : Bool), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec69537_1574_1_224 P) k s → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec69537_1574_1_224 P) l t → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec69537_1574_1_224 P) (Nat.add k l) (Bool.or s t) :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.sum (ec69537_1574_1_224 P)

theorem ec69537_1574_1_237 :
    @LT.lt.{0} Real Real.instLT OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.zero ec69537_1574_1_69 :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.concludeLT (nat_lit 4000004) ec69537_1574_1_26 ec69537_1574_1_97 (Nat.add ec69537_1574_1_46 ec69537_1574_1_55) OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.zero ec69537_1574_1_69 (nat_lit 0) (ec69537_1574_1_32 ec69537_1574_1_4) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.zeroP ec69537_1574_1_114) (ec69537_1574_1_113 ec69537_1574_1_4 ec69537_1574_1_69 ec69537_1574_1_45 ec69537_1574_1_112) (nat_lit 0) (@Eq.refl.{1} Bool Bool.true) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.sum ec69537_1574_1_114 ec69537_1574_1_46 ec69537_1574_1_55 Bool.true Bool.false (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.mul ec69537_1574_1_114 ec69537_1574_1_40 Bool.true (nat_lit 999999) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.ofLT ec69537_1574_1_114 OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.zero ec69537_1574_1_31 (nat_lit 0) ec69537_1574_1_33 (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.zeroM ec69537_1574_1_114) (ec69537_1574_1_115 (nat_lit 1) ec69537_1574_1_31 (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.nil (nat_lit 4000004)) ec69537_1574_1_180) OAI.NumberTheory.Transcendence.Arith.Scl.Rules.one_rule)) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.ofEqRev ec69537_1574_1_114 (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale (nat_lit 1000000) ec69537_1574_1_31) ec69537_1574_1_69 ec69537_1574_1_39 ec69537_1574_1_42 (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.scaleM ec69537_1574_1_114 ec69537_1574_1_31 ec69537_1574_1_35 (nat_lit 1000000) (ec69537_1574_1_113 (nat_lit 1) ec69537_1574_1_31 (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.nil (nat_lit 4000004)) ec69537_1574_1_180)) (ec69537_1574_1_115 ec69537_1574_1_4 ec69537_1574_1_69 ec69537_1574_1_45 ec69537_1574_1_112) (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.Scale.linear ec69537_1574_1_69 ec69537_1574_1_31 Bool.false (nat_lit 1000000) (nat_lit 0) ec69537_1574_1_65)))

theorem ec69537_1574_1_239 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 19924768308) ec69537_1574_1_90 (ec69537_1574_1_219 P) ec69537_1574_1_89 (ec69537_1574_1_218 P) :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) ↦ ec69537_1574_1_222 P ec69537_1574_1_89 (ec69537_1574_1_36 P) (ec69537_1574_1_218 P) (ec69537_1574_1_225 P)

theorem ec69537_1574_1_240 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 19924768308) ec69537_1574_1_90 (ec69537_1574_1_219 P) ec69537_1574_1_86 (ec69537_1574_1_216 P) :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) ↦ ec69537_1574_1_222 P ec69537_1574_1_86 ec69537_1574_1_70 (ec69537_1574_1_216 P) (ec69537_1574_1_239 P)

theorem ec69537_1574_1_241 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 19924768308) ec69537_1574_1_90 (ec69537_1574_1_219 P) ec69537_1574_1_83 (ec69537_1574_1_214 P) :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) ↦ ec69537_1574_1_222 P ec69537_1574_1_83 (ec69537_1574_1_78 P) (ec69537_1574_1_214 P) (ec69537_1574_1_240 P)

theorem ec69537_1574_1_242 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 19924768308) ec69537_1574_1_90 (ec69537_1574_1_219 P) ec69537_1574_1_77 (ec69537_1574_1_213 P) :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) ↦ ec69537_1574_1_222 P ec69537_1574_1_77 (ec69537_1574_1_76 P) (ec69537_1574_1_213 P) (ec69537_1574_1_241 P)

theorem ec69537_1574_1_243 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 19924768308) ec69537_1574_1_90 (ec69537_1574_1_219 P) ec69537_1574_1_74 (ec69537_1574_1_210 P) :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) ↦ ec69537_1574_1_222 P ec69537_1574_1_74 (ec69537_1574_1_85 P) (ec69537_1574_1_210 P) (ec69537_1574_1_242 P)

theorem ec69537_1574_1_244 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 19924768308) ec69537_1574_1_90 (ec69537_1574_1_219 P) ec69537_1574_1_71 (ec69537_1574_1_208 P) :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) ↦ ec69537_1574_1_222 P ec69537_1574_1_71 (ec69537_1574_1_102 P) (ec69537_1574_1_208 P) (ec69537_1574_1_243 P)

theorem ec69537_1574_1_247 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 19924768308) ec69537_1574_1_90 (ec69537_1574_1_219 P)) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg (ec69537_1574_1_17 P)) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.neg ec69537_1574_1_90 ec69537_1574_1_68) :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) ↦ ec69537_1574_1_221 P ec69537_1574_1_68 (ec69537_1574_1_17 P) (ec69537_1574_1_207 P) (ec69537_1574_1_244 P)

theorem ec69537_1574_1_248 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 19924768308) ec69537_1574_1_90 (ec69537_1574_1_219 P) ec69537_1574_1_68 (ec69537_1574_1_207 P) :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) ↦ ec69537_1574_1_222 P ec69537_1574_1_68 (ec69537_1574_1_17 P) (ec69537_1574_1_207 P) (ec69537_1574_1_244 P)

theorem ec69537_1574_1_249 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec69537_1574_1_224 P) ec69537_1574_1_192 Bool.true → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec69537_1574_1_224 P) (Nat.add ec69537_1574_1_191 ec69537_1574_1_192) (Bool.or Bool.false Bool.true) :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) ↦ ec69537_1574_1_235 P ec69537_1574_1_191 ec69537_1574_1_192 Bool.false Bool.true (ec69537_1574_1_230 P ec69537_1574_1_189 Bool.false (nat_lit 98303999) (ec69537_1574_1_229 P ec69537_1574_1_70 (ec69537_1574_1_36 P) ec69537_1574_1_153 ec69537_1574_1_155 (ec69537_1574_1_221 P ec69537_1574_1_86 ec69537_1574_1_70 (ec69537_1574_1_216 P) (ec69537_1574_1_239 P)) (ec69537_1574_1_223 P ec69537_1574_1_89 (ec69537_1574_1_36 P) (ec69537_1574_1_218 P) (ec69537_1574_1_225 P)) (OAI.NumberTheory.Transcendence.Arith.Scl.liftLe Bool.false ec69537_1574_1_69 (ec69537_1574_1_21 P) (ec69537_1574_1_72 P) ec69537_1574_1_237)))

theorem ec69537_1574_1_251 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 19924768308) ec69537_1574_1_90 (ec69537_1574_1_219 P) ec69537_1574_1_66 (ec69537_1574_1_203 P) :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) ↦ ec69537_1574_1_222 P ec69537_1574_1_66 (ec69537_1574_1_84 P) (ec69537_1574_1_203 P) (ec69537_1574_1_248 P)

theorem ec69537_1574_1_252 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 19924768308) ec69537_1574_1_90 (ec69537_1574_1_219 P)) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg (ec69537_1574_1_84 P)) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.neg ec69537_1574_1_90 ec69537_1574_1_66) :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) ↦ ec69537_1574_1_221 P ec69537_1574_1_66 (ec69537_1574_1_84 P) (ec69537_1574_1_203 P) (ec69537_1574_1_248 P)

theorem ec69537_1574_1_254 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 19924768308) ec69537_1574_1_90 (ec69537_1574_1_219 P)) (ec69537_1574_1_99 P) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.pos ec69537_1574_1_90 ec69537_1574_1_59) :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) ↦ ec69537_1574_1_223 P ec69537_1574_1_59 (ec69537_1574_1_99 P) (ec69537_1574_1_197 P) (ec69537_1574_1_251 P)

theorem ec69537_1574_1_255 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 19924768308) ec69537_1574_1_90 (ec69537_1574_1_219 P) ec69537_1574_1_59 (ec69537_1574_1_197 P) :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) ↦ ec69537_1574_1_222 P ec69537_1574_1_59 (ec69537_1574_1_99 P) (ec69537_1574_1_197 P) (ec69537_1574_1_251 P)

theorem ec69537_1574_1_256 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 19924768308) ec69537_1574_1_90 (ec69537_1574_1_219 P)) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg (ec69537_1574_1_99 P)) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.neg ec69537_1574_1_90 ec69537_1574_1_59) :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) ↦ ec69537_1574_1_221 P ec69537_1574_1_59 (ec69537_1574_1_99 P) (ec69537_1574_1_197 P) (ec69537_1574_1_251 P)

theorem ec69537_1574_1_258 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 19924768308) ec69537_1574_1_90 (ec69537_1574_1_219 P) ec69537_1574_1_54 (ec69537_1574_1_193 P) :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) ↦ ec69537_1574_1_222 P ec69537_1574_1_54 (ec69537_1574_1_24 P) (ec69537_1574_1_193 P) (ec69537_1574_1_255 P)

theorem ec69537_1574_1_259 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 19924768308) ec69537_1574_1_90 (ec69537_1574_1_219 P)) (ec69537_1574_1_24 P) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.pos ec69537_1574_1_90 ec69537_1574_1_54) :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) ↦ ec69537_1574_1_223 P ec69537_1574_1_54 (ec69537_1574_1_24 P) (ec69537_1574_1_193 P) (ec69537_1574_1_255 P)

theorem ec69537_1574_1_264 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 19924768308) ec69537_1574_1_90 (ec69537_1574_1_219 P) ec69537_1574_1_51 (ec69537_1574_1_188 P) :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) ↦ ec69537_1574_1_222 P ec69537_1574_1_51 (ec69537_1574_1_62 P) (ec69537_1574_1_188 P) (ec69537_1574_1_258 P)

theorem ec69537_1574_1_265 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 19924768308) ec69537_1574_1_90 (ec69537_1574_1_219 P)) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg (ec69537_1574_1_62 P)) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.neg ec69537_1574_1_90 ec69537_1574_1_51) :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) ↦ ec69537_1574_1_221 P ec69537_1574_1_51 (ec69537_1574_1_62 P) (ec69537_1574_1_188 P) (ec69537_1574_1_258 P)

theorem ec69537_1574_1_268 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec69537_1574_1_224 P) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale (nat_lit 65536) (ec69537_1574_1_62 P))) (Nat.mul (nat_lit 65536) ec69537_1574_1_129) :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) ↦ ec69537_1574_1_227 P (ec69537_1574_1_62 P) ec69537_1574_1_129 (nat_lit 65536) (ec69537_1574_1_265 P)

theorem ec69537_1574_1_271 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 19924768308) ec69537_1574_1_90 (ec69537_1574_1_219 P) ec69537_1574_1_50 (ec69537_1574_1_174 P) :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) ↦ ec69537_1574_1_222 P ec69537_1574_1_50 (OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters.X P) (ec69537_1574_1_174 P) (ec69537_1574_1_264 P)

theorem ec69537_1574_1_275 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 19924768308) ec69537_1574_1_90 (ec69537_1574_1_219 P) ec69537_1574_1_48 (ec69537_1574_1_168 P) :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) ↦ ec69537_1574_1_222 P ec69537_1574_1_48 ec69537_1574_1_13 (ec69537_1574_1_168 P) (ec69537_1574_1_271 P)

theorem ec69537_1574_1_276 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 19924768308) ec69537_1574_1_90 (ec69537_1574_1_219 P)) ec69537_1574_1_13 (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.pos ec69537_1574_1_90 ec69537_1574_1_48) :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) ↦ ec69537_1574_1_223 P ec69537_1574_1_48 ec69537_1574_1_13 (ec69537_1574_1_168 P) (ec69537_1574_1_271 P)

theorem ec69537_1574_1_277 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 19924768308) ec69537_1574_1_90 (ec69537_1574_1_219 P)) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg ec69537_1574_1_13) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.neg ec69537_1574_1_90 ec69537_1574_1_48) :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) ↦ ec69537_1574_1_221 P ec69537_1574_1_48 ec69537_1574_1_13 (ec69537_1574_1_168 P) (ec69537_1574_1_271 P)

theorem ec69537_1574_1_278 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec69537_1574_1_224 P) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.add (ec69537_1574_1_56 P) ec69537_1574_1_38) ec69537_1574_1_160 → @LT.lt.{0} Real Real.instLT (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale (nat_lit 65536) (ec69537_1574_1_62 P)) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.add (ec69537_1574_1_56 P) ec69537_1574_1_38) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec69537_1574_1_224 P) (Nat.add ec69537_1574_1_132 ec69537_1574_1_160) Bool.true :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) ↦ ec69537_1574_1_226 P (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale (nat_lit 65536) (ec69537_1574_1_62 P)) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.add (ec69537_1574_1_56 P) ec69537_1574_1_38) ec69537_1574_1_132 ec69537_1574_1_160 (ec69537_1574_1_268 P)

theorem ec69537_1574_1_279 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters), @LE.le.{0} Real Real.instLE (ec69537_1574_1_36 P) (ec69537_1574_1_24 P) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec69537_1574_1_224 P) (Nat.add ec69537_1574_1_156 ec69537_1574_1_134) Bool.false :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) ↦ ec69537_1574_1_229 P (ec69537_1574_1_36 P) (ec69537_1574_1_24 P) ec69537_1574_1_156 ec69537_1574_1_134 (ec69537_1574_1_221 P ec69537_1574_1_89 (ec69537_1574_1_36 P) (ec69537_1574_1_218 P) (ec69537_1574_1_225 P)) (ec69537_1574_1_259 P)

theorem ec69537_1574_1_281 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec69537_1574_1_224 P) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale (nat_lit 6) ec69537_1574_1_13)) (Nat.mul (nat_lit 6) ec69537_1574_1_123) :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) ↦ ec69537_1574_1_227 P ec69537_1574_1_13 ec69537_1574_1_123 (nat_lit 6) (ec69537_1574_1_277 P)

theorem ec69537_1574_1_282 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec69537_1574_1_224 P) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale (nat_lit 256) ec69537_1574_1_13) (Nat.mul (nat_lit 256) ec69537_1574_1_122) :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) ↦ ec69537_1574_1_233 P ec69537_1574_1_13 ec69537_1574_1_122 (nat_lit 256) (ec69537_1574_1_276 P)

theorem ec69537_1574_1_283 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 19924768308) ec69537_1574_1_90 (ec69537_1574_1_219 P)) (ec69537_1574_1_56 P) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.pos ec69537_1574_1_90 ec69537_1574_1_43) :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) ↦ ec69537_1574_1_223 P ec69537_1574_1_43 (ec69537_1574_1_56 P) ec69537_1574_1_154 (ec69537_1574_1_275 P)

theorem ec69537_1574_1_285 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 19924768308) ec69537_1574_1_90 (ec69537_1574_1_219 P) ec69537_1574_1_43 ec69537_1574_1_154 :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) ↦ ec69537_1574_1_222 P ec69537_1574_1_43 (ec69537_1574_1_56 P) ec69537_1574_1_154 (ec69537_1574_1_275 P)

theorem ec69537_1574_1_287 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec69537_1574_1_224 P) ec69537_1574_1_18 ec69537_1574_1_117 → @Eq.{1} Real ec69537_1574_1_18 (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale (nat_lit 6) ec69537_1574_1_13) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec69537_1574_1_224 P) (Nat.add ec69537_1574_1_127 ec69537_1574_1_117) Bool.false :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) ↦ ec69537_1574_1_231 P (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale (nat_lit 6) ec69537_1574_1_13) ec69537_1574_1_18 ec69537_1574_1_127 ec69537_1574_1_117 (ec69537_1574_1_281 P)

theorem ec69537_1574_1_288 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 19924768308) ec69537_1574_1_90 (ec69537_1574_1_219 P)) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg ec69537_1574_1_18) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.neg ec69537_1574_1_90 ec69537_1574_1_41) :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) ↦ ec69537_1574_1_221 P ec69537_1574_1_41 ec69537_1574_1_18 ec69537_1574_1_138 (ec69537_1574_1_285 P)

theorem ec69537_1574_1_289 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 19924768308) ec69537_1574_1_90 (ec69537_1574_1_219 P) ec69537_1574_1_41 ec69537_1574_1_138 :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) ↦ ec69537_1574_1_222 P ec69537_1574_1_41 ec69537_1574_1_18 ec69537_1574_1_138 (ec69537_1574_1_285 P)

theorem ec69537_1574_1_290 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 19924768308) ec69537_1574_1_90 (ec69537_1574_1_219 P)) ec69537_1574_1_18 (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.pos ec69537_1574_1_90 ec69537_1574_1_41) :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) ↦ ec69537_1574_1_223 P ec69537_1574_1_41 ec69537_1574_1_18 ec69537_1574_1_138 (ec69537_1574_1_285 P)

theorem ec69537_1574_1_291 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec69537_1574_1_224 P) ec69537_1574_1_38 ec69537_1574_1_103 → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec69537_1574_1_224 P) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.add (ec69537_1574_1_56 P) ec69537_1574_1_38) (Nat.add ec69537_1574_1_120 ec69537_1574_1_103) :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) ↦ ec69537_1574_1_234 P (ec69537_1574_1_56 P) ec69537_1574_1_38 ec69537_1574_1_120 ec69537_1574_1_103 (ec69537_1574_1_283 P)

theorem ec69537_1574_1_292 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec69537_1574_1_224 P) (Nat.add ec69537_1574_1_156 ec69537_1574_1_134) Bool.false :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) ↦ ec69537_1574_1_279 P (OAI.NumberTheory.Transcendence.Arith.Scl.liftLe Bool.false (ec69537_1574_1_21 P) (ec69537_1574_1_3 P) (OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.scale_bounds P).2.1 (OAI.NumberTheory.Transcendence.Arith.Scl.chainSW OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.zero ec69537_1574_1_69 (ec69537_1574_1_21 P) ec69537_1574_1_237 (ec69537_1574_1_72 P)))

theorem ec69537_1574_1_294 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 19924768308) ec69537_1574_1_90 (ec69537_1574_1_219 P)) ec69537_1574_1_16 (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.pos ec69537_1574_1_90 ec69537_1574_1_34) :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) ↦ ec69537_1574_1_223 P ec69537_1574_1_34 ec69537_1574_1_16 ec69537_1574_1_116 (ec69537_1574_1_289 P)

theorem ec69537_1574_1_295 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 19924768308) ec69537_1574_1_90 (ec69537_1574_1_219 P) ec69537_1574_1_34 ec69537_1574_1_116 :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) ↦ ec69537_1574_1_222 P ec69537_1574_1_34 ec69537_1574_1_16 ec69537_1574_1_116 (ec69537_1574_1_289 P)

theorem ec69537_1574_1_296 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 19924768308) ec69537_1574_1_90 (ec69537_1574_1_219 P)) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg ec69537_1574_1_16) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.neg ec69537_1574_1_90 ec69537_1574_1_34) :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) ↦ ec69537_1574_1_221 P ec69537_1574_1_34 ec69537_1574_1_16 ec69537_1574_1_116 (ec69537_1574_1_289 P)

theorem ec69537_1574_1_299 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec69537_1574_1_224 P) (Nat.mul (Nat.succ (nat_lit 98303999)) ec69537_1574_1_183) Bool.false :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) ↦ ec69537_1574_1_230 P ec69537_1574_1_183 Bool.false (nat_lit 98303999) (ec69537_1574_1_292 P)

theorem ec69537_1574_1_302 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 19924768308) ec69537_1574_1_90 (ec69537_1574_1_219 P) ec69537_1574_1_20 ec69537_1574_1_57 :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) ↦ ec69537_1574_1_222 P ec69537_1574_1_20 ec69537_1574_1_60 ec69537_1574_1_57 (ec69537_1574_1_295 P)

theorem ec69537_1574_1_303 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 19924768308) ec69537_1574_1_90 (ec69537_1574_1_219 P)) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg ec69537_1574_1_60) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.neg ec69537_1574_1_90 ec69537_1574_1_20) :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) ↦ ec69537_1574_1_221 P ec69537_1574_1_20 ec69537_1574_1_60 ec69537_1574_1_57 (ec69537_1574_1_295 P)

theorem ec69537_1574_1_304 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec69537_1574_1_224 P) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale (nat_lit 6) ec69537_1574_1_16)) (Nat.mul (nat_lit 6) ec69537_1574_1_109) :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) ↦ ec69537_1574_1_227 P ec69537_1574_1_16 ec69537_1574_1_109 (nat_lit 6) (ec69537_1574_1_296 P)

theorem ec69537_1574_1_306 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 19924768308) ec69537_1574_1_90 (ec69537_1574_1_219 P)) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg ec69537_1574_1_15) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.neg ec69537_1574_1_90 ec69537_1574_1_6) :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) ↦ ec69537_1574_1_221 P ec69537_1574_1_6 ec69537_1574_1_15 ec69537_1574_1_44 (ec69537_1574_1_302 P)

theorem ec69537_1574_1_307 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 19924768308) ec69537_1574_1_90 (ec69537_1574_1_219 P)) ec69537_1574_1_15 (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.pos ec69537_1574_1_90 ec69537_1574_1_6) :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) ↦ ec69537_1574_1_223 P ec69537_1574_1_6 ec69537_1574_1_15 ec69537_1574_1_44 (ec69537_1574_1_302 P)

theorem ec69537_1574_1_308 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 19924768308) ec69537_1574_1_90 (ec69537_1574_1_219 P) ec69537_1574_1_6 ec69537_1574_1_44 :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) ↦ ec69537_1574_1_222 P ec69537_1574_1_6 ec69537_1574_1_15 ec69537_1574_1_44 (ec69537_1574_1_302 P)

theorem ec69537_1574_1_310 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec69537_1574_1_224 P) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale (nat_lit 594) ec69537_1574_1_60)) (Nat.mul (nat_lit 594) ec69537_1574_1_106) :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) ↦ ec69537_1574_1_227 P ec69537_1574_1_60 ec69537_1574_1_106 (nat_lit 594) (ec69537_1574_1_303 P)

theorem ec69537_1574_1_311 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec69537_1574_1_224 P) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg ec69537_1574_1_18) ec69537_1574_1_118 → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec69537_1574_1_224 P) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.add ec69537_1574_1_30 ec69537_1574_1_18)) (Nat.add ec69537_1574_1_119 ec69537_1574_1_118) :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) ↦ ec69537_1574_1_232 P ec69537_1574_1_30 ec69537_1574_1_18 ec69537_1574_1_119 ec69537_1574_1_118 (ec69537_1574_1_304 P)

theorem ec69537_1574_1_312 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec69537_1574_1_224 P) ec69537_1574_1_16 ec69537_1574_1_108 → @Eq.{1} Real ec69537_1574_1_16 ec69537_1574_1_60 → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec69537_1574_1_224 P) (Nat.add ec69537_1574_1_106 ec69537_1574_1_108) Bool.false :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) ↦ ec69537_1574_1_231 P ec69537_1574_1_60 ec69537_1574_1_16 ec69537_1574_1_106 ec69537_1574_1_108 (ec69537_1574_1_303 P)

theorem ec69537_1574_1_314 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 19924768308) ec69537_1574_1_90 (ec69537_1574_1_219 P)) ec69537_1574_1_31 (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.pos ec69537_1574_1_90 (nat_lit 1)) :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) ↦ ec69537_1574_1_223 P (nat_lit 1) ec69537_1574_1_31 (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.nil (nat_lit 19924768308)) (ec69537_1574_1_308 P)

theorem ec69537_1574_1_315 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec69537_1574_1_224 P) ec69537_1574_1_70 ec69537_1574_1_152 → @Eq.{1} Real ec69537_1574_1_70 ec69537_1574_1_15 → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec69537_1574_1_224 P) (Nat.add ec69537_1574_1_100 ec69537_1574_1_152) Bool.false :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) ↦ ec69537_1574_1_231 P ec69537_1574_1_15 ec69537_1574_1_70 ec69537_1574_1_100 ec69537_1574_1_152 (ec69537_1574_1_306 P)

theorem ec69537_1574_1_316 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec69537_1574_1_224 P) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale (nat_lit 256) ec69537_1574_1_13) ec69537_1574_1_125 → @LE.le.{0} Real Real.instLE (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale (nat_lit 594) ec69537_1574_1_60) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale (nat_lit 256) ec69537_1574_1_13) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec69537_1574_1_224 P) (Nat.add ec69537_1574_1_110 ec69537_1574_1_125) Bool.false :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) ↦ ec69537_1574_1_229 P (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale (nat_lit 594) ec69537_1574_1_60) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale (nat_lit 256) ec69537_1574_1_13) ec69537_1574_1_110 ec69537_1574_1_125 (ec69537_1574_1_310 P)

theorem ec69537_1574_1_317 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec69537_1574_1_224 P) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale (nat_lit 1048576) ec69537_1574_1_31) (Nat.mul (nat_lit 1048576) ec69537_1574_1_94) :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) ↦ ec69537_1574_1_233 P ec69537_1574_1_31 ec69537_1574_1_94 (nat_lit 1048576) (ec69537_1574_1_314 P)

theorem ec69537_1574_1_330 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters), @Eq.{1} Real ec69537_1574_1_70 ec69537_1574_1_15 → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec69537_1574_1_224 P) (Nat.add ec69537_1574_1_100 ec69537_1574_1_152) Bool.false :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) ↦ ec69537_1574_1_315 P (ec69537_1574_1_223 P ec69537_1574_1_86 ec69537_1574_1_70 (ec69537_1574_1_216 P) (ec69537_1574_1_239 P))

theorem ec69537_1574_1_331 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec69537_1574_1_224 P) (Nat.add ec69537_1574_1_100 ec69537_1574_1_152) Bool.false :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) ↦ ec69537_1574_1_330 P (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.Scale.liftUnit Bool.false ec69537_1574_1_69 Bool.false (nat_lit 1000000) (nat_lit 1) ec69537_1574_1_65)

theorem ec69537_1574_1_333 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec69537_1574_1_224 P) (Nat.mul (Nat.succ (nat_lit 98303999)) ec69537_1574_1_170) Bool.false :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) ↦ ec69537_1574_1_230 P ec69537_1574_1_170 Bool.false (nat_lit 98303999) (ec69537_1574_1_331 P)

theorem ec69537_1574_1_334 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec69537_1574_1_224 P) ec69537_1574_1_187 Bool.false → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec69537_1574_1_224 P) (Nat.add ec69537_1574_1_172 ec69537_1574_1_187) (Bool.or Bool.false Bool.false) :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) ↦ ec69537_1574_1_235 P ec69537_1574_1_172 ec69537_1574_1_187 Bool.false Bool.false (ec69537_1574_1_333 P)

theorem ec69537_1574_1_345 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters), @Eq.{1} Real ec69537_1574_1_18 (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale (nat_lit 6) ec69537_1574_1_13) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec69537_1574_1_224 P) (Nat.add ec69537_1574_1_127 ec69537_1574_1_117) Bool.false :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) ↦ ec69537_1574_1_287 P (ec69537_1574_1_290 P)

theorem ec69537_1574_1_346 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec69537_1574_1_224 P) (Nat.add ec69537_1574_1_127 ec69537_1574_1_117) Bool.false :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) ↦ ec69537_1574_1_345 P (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.Scale.Kpower Bool.false (nat_lit 15625) (nat_lit 6) (nat_lit 5) (@Eq.refl.{1} Bool Bool.true))

theorem ec69537_1574_1_349 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec69537_1574_1_224 P) (Nat.mul (Nat.succ (nat_lit 98303999)) ec69537_1574_1_164) Bool.false :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) ↦ ec69537_1574_1_230 P ec69537_1574_1_164 Bool.false (nat_lit 98303999) (ec69537_1574_1_346 P)

theorem ec69537_1574_1_350 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec69537_1574_1_224 P) ec69537_1574_1_165 Bool.false → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec69537_1574_1_224 P) (Nat.add ec69537_1574_1_167 ec69537_1574_1_165) (Bool.or Bool.false Bool.false) :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) ↦ ec69537_1574_1_235 P ec69537_1574_1_167 ec69537_1574_1_165 Bool.false Bool.false (ec69537_1574_1_349 P)

theorem ec69537_1574_1_351 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters), @LE.le.{0} Real Real.instLE (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale (nat_lit 594) ec69537_1574_1_60) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale (nat_lit 256) ec69537_1574_1_13) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec69537_1574_1_224 P) (Nat.add ec69537_1574_1_110 ec69537_1574_1_125) Bool.false :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) ↦ ec69537_1574_1_316 P (ec69537_1574_1_282 P)

theorem ec69537_1574_1_353 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec69537_1574_1_224 P) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.add ec69537_1574_1_30 ec69537_1574_1_18)) (Nat.add ec69537_1574_1_119 ec69537_1574_1_118) :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) ↦ ec69537_1574_1_311 P (ec69537_1574_1_288 P)

theorem ec69537_1574_1_354 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters), @Eq.{1} Real ec69537_1574_1_16 ec69537_1574_1_60 → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec69537_1574_1_224 P) (Nat.add ec69537_1574_1_106 ec69537_1574_1_108) Bool.false :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) ↦ ec69537_1574_1_312 P (ec69537_1574_1_294 P)

theorem ec69537_1574_1_355 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec69537_1574_1_224 P) (Nat.add ec69537_1574_1_106 ec69537_1574_1_108) Bool.false :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) ↦ ec69537_1574_1_354 P (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.Scale.K2 Bool.false)

theorem ec69537_1574_1_357 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec69537_1574_1_224 P) ec69537_1574_1_15 ec69537_1574_1_101 → @Eq.{1} Real ec69537_1574_1_15 (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.add ec69537_1574_1_30 ec69537_1574_1_18) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec69537_1574_1_224 P) (Nat.add ec69537_1574_1_162 ec69537_1574_1_101) Bool.false :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) ↦ ec69537_1574_1_231 P (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.add ec69537_1574_1_30 ec69537_1574_1_18) ec69537_1574_1_15 ec69537_1574_1_162 ec69537_1574_1_101 (ec69537_1574_1_353 P)

theorem ec69537_1574_1_358 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec69537_1574_1_224 P) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.add (ec69537_1574_1_56 P) ec69537_1574_1_38) (Nat.add ec69537_1574_1_120 ec69537_1574_1_103) :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) ↦ ec69537_1574_1_291 P (ec69537_1574_1_317 P)

theorem ec69537_1574_1_359 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec69537_1574_1_224 P) (Nat.mul (Nat.succ (nat_lit 589823999)) ec69537_1574_1_158) Bool.false :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) ↦ ec69537_1574_1_230 P ec69537_1574_1_158 Bool.false (nat_lit 589823999) (ec69537_1574_1_355 P)

theorem ec69537_1574_1_360 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec69537_1574_1_224 P) ec69537_1574_1_198 Bool.false → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec69537_1574_1_224 P) (Nat.add ec69537_1574_1_161 ec69537_1574_1_198) (Bool.or Bool.false Bool.false) :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) ↦ ec69537_1574_1_235 P ec69537_1574_1_161 ec69537_1574_1_198 Bool.false Bool.false (ec69537_1574_1_359 P)

theorem ec69537_1574_1_370 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters), @LT.lt.{0} Real Real.instLT (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale (nat_lit 65536) (ec69537_1574_1_62 P)) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.add (ec69537_1574_1_56 P) ec69537_1574_1_38) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec69537_1574_1_224 P) (Nat.add ec69537_1574_1_132 ec69537_1574_1_160) Bool.true :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) ↦ ec69537_1574_1_278 P (ec69537_1574_1_358 P)

theorem ec69537_1574_1_371 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec69537_1574_1_224 P) (Nat.add ec69537_1574_1_132 ec69537_1574_1_160) Bool.true :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) ↦ ec69537_1574_1_370 P ((OAI.NumberTheory.Transcendence.Arith.Scl.Rules.log_rules Bool.false (ec69537_1574_1_56 P)).2.1 (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.powEvenRules (ec69537_1574_1_3 P) ec69537_1574_1_25 (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.powEven (nat_lit 150))).1)

theorem ec69537_1574_1_372 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec69537_1574_1_224 P) (Nat.mul (Nat.succ (nat_lit 4)) ec69537_1574_1_190) Bool.true :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) ↦ ec69537_1574_1_230 P ec69537_1574_1_190 Bool.true (nat_lit 4) (ec69537_1574_1_371 P)

theorem ec69537_1574_1_373 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters), @Eq.{1} Real ec69537_1574_1_15 (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.add ec69537_1574_1_30 ec69537_1574_1_18) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec69537_1574_1_224 P) (Nat.add ec69537_1574_1_162 ec69537_1574_1_101) Bool.false :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) ↦ ec69537_1574_1_357 P (ec69537_1574_1_307 P)

theorem ec69537_1574_1_374 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec69537_1574_1_224 P) (Nat.add ec69537_1574_1_162 ec69537_1574_1_101) Bool.false :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) ↦ ec69537_1574_1_373 P (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.Scale.Kproduct Bool.false (nat_lit 1000000) (nat_lit 6) (nat_lit 2) (nat_lit 15625) (@Eq.refl.{1} Bool Bool.true) (@Eq.refl.{1} Bool Bool.true))

theorem ec69537_1574_1_375 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec69537_1574_1_224 P) (Nat.mul (Nat.succ (nat_lit 98303999)) ec69537_1574_1_185) Bool.false :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) ↦ ec69537_1574_1_230 P ec69537_1574_1_185 Bool.false (nat_lit 98303999) (ec69537_1574_1_374 P)

theorem ec69537_1574_1_377 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec69537_1574_1_224 P) (Nat.add ec69537_1574_1_191 ec69537_1574_1_192) (Bool.or Bool.false Bool.true) :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) ↦ ec69537_1574_1_249 P (ec69537_1574_1_372 P)

theorem ec69537_1574_1_381 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec69537_1574_1_224 P) (Nat.add ec69537_1574_1_172 ec69537_1574_1_187) (Bool.or Bool.false Bool.false) :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) ↦ ec69537_1574_1_334 P (ec69537_1574_1_375 P)

theorem ec69537_1574_1_382 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec69537_1574_1_224 P) ec69537_1574_1_204 Bool.false → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec69537_1574_1_224 P) (Nat.add ec69537_1574_1_202 ec69537_1574_1_204) (Bool.or Bool.false Bool.false) :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) ↦ ec69537_1574_1_235 P ec69537_1574_1_202 ec69537_1574_1_204 Bool.false Bool.false (ec69537_1574_1_381 P)

end OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport
end
end
end

section
-- module Solutions.OAIQ844VE.EffectiveVojta_Obstruction_PaddedPath
attribute [-instance] _root_.AlgebraicGeometry.AffineSpace.instSmoothOverSchemeInferInstanceOverClass_solutions _root_.AlgebraicGeometry.IsSchemeTheoreticallyDominant.instToImage_solutions _root_.AlgebraicGeometry.Scheme.IdealSheafData.instIsIntegralSubschemeVanishingIdealClosureCarrierCarrierCommRingCatSingletonSet_solutions _root_.AlgebraicGeometry.Scheme.IdealSheafData.instIsReducedSubschemeVanishingIdeal_solutions _root_.AlgebraicGeometry.flat_fromSpecStalk _root_.DualNumber.localRing _root_.OAI.NumberTheory.Transcendence.Deep.instPreservesLimitsOfShapeArrowLeftFunc_solutions _root_.OAI.NumberTheory.Transcendence.Deep.instPreservesLimitsOfShapeArrowRightFunc_solutions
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

/-- The leakage bound is the sum of the matching and correction bounds. -/
def connFee (P : ProbeParameters) : ℝ :=
  delta P + delta P

end OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport
end
end
end


