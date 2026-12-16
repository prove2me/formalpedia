-- Prove2me | Definitions.hex_75.hex_91.Def_OAIQ844VE389
-- name    : OAIQ844VE389
-- status  : Definition
-- author  : @dbenbenn
-- created : 2026-12-16T21:41:57.0707+00:00
-- url     : https://prove2.me/theorems/7591988a-9974-5781-9118-bda8dab283b6
-- title:
--   Definitions bundle OAIQ844VE389 of the split of OpenAI, Vojta's conjecture and strong Bombieri-Lang
-- statement:
--   A definitions bundle of the split of OpenAI's proof of `OAI.NumberTheory.EffectiveVojta.Solvers.solve_correct`, `OAI.NumberTheory.EffectiveVojta.Solvers.prescribed_correct` and `OAI.NumberTheory.EffectiveVojta.Solvers.coverage`, carved from OpenAI's openai/math development (OpenAI, *Vojta's conjecture and strong Bombieri-Lang*, OpenAI Math Release, December 11, 2026, result family 383, [github.com/openai/math](https://github.com/openai/math) at commit 0a7d702, Apache License 2.0) and ported to Lean 4.33.1 and Mathlib 0df444a. The declarations and their proofs are OpenAI's.
--
--   **Contents.** It holds 483 declarations of OpenAI's Lean: 186 definitions and 297 theorems. The definitions and types are `OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.Setup.ec74239_2671_1_34`, `OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.Setup.ec74239_2671_1_43`, `OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.Setup.ec74239_2671_1_54`, `OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.Setup.ec74239_2671_1_57`, `OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.Setup.ec74239_2671_1_65`, `OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.Setup.ec74239_2838_1_148`, `OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.Setup.ec74239_2838_1_149`, `OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.Setup.ec74239_2838_1_150`, `OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.Setup.ec74239_2838_1_152`, `OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.Setup.ec74239_2838_1_153`, `OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.Setup.ec74239_2838_1_154`, `OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.Setup.ec74239_2838_1_155`, `OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.Setup.ec74239_2838_1_156`, `OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.Setup.ec74239_2838_1_157`, `OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.Setup.ec74239_2838_1_158`, `OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.Setup.ec74239_2838_1_159`, `OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.Setup.ec74239_2838_1_160`, `OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.Setup.ec74239_2838_1_161`, `OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.Setup.ec74239_2838_1_162`, `OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.Setup.ec74239_2838_1_163`, `OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.Setup.ec74239_2838_1_164`, `OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.Setup.ec74239_2838_1_166`, `OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.Setup.ec74239_2838_1_167`, `OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.Setup.ec74239_2838_1_168`, `OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.Setup.ec74239_2838_1_169`, `OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.Setup.ec74239_2838_1_171`, `OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.Setup.ec74239_2838_1_172`, `OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.Setup.ec74239_2838_1_173`, `OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.Setup.ec74239_2838_1_174`, `OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.Setup.ec74239_2838_1_176`, `OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.Setup.ec74239_2838_1_177`, `OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.Setup.ec74239_2838_1_178`, `OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.Setup.ec74239_2838_1_179`, `OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.Setup.ec74239_2838_1_180`, `OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.Setup.ec74239_2838_1_181`, `OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.Setup.ec74239_2838_1_182`, `OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.Setup.ec74239_2838_1_183`, `OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.Setup.ec74239_2838_1_184`, `OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.Setup.ec74239_2838_1_185`, `OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.Setup.ec74239_2838_1_186` and 146 more.
--
--   **Sources.** They come from these modules of lean/OAI/NumberTheory, in whole or in part: [`EffectiveVojta_Obstruction_TransportParameters`](https://github.com/openai/math/blob/0a7d702ba75db81ba09de7600adeefcd637588c1/lean/OAI/NumberTheory/EffectiveVojta/Obstruction/TransportParameters.lean).
--
--   **Imports.** It imports the bundle `OAIQ844VE379` of this split.
--
--   **Imported by** (directly, in this split): the bundles `OAIQ844VE396` and `OAIQ844VE397`.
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
import Definitions.hex_d3.hex_cb.Def_OAIQ844VE379

section
-- module Solutions.OAIQ844VE.EffectiveVojta_Obstruction_TransportParameters
attribute [-instance] _root_.AlgebraicGeometry.AffineSpace.instSmoothOverSchemeInferInstanceOverClass_solutions _root_.AlgebraicGeometry.IsSchemeTheoreticallyDominant.instToImage_solutions _root_.AlgebraicGeometry.Scheme.IdealSheafData.instIsIntegralSubschemeVanishingIdealClosureCarrierCarrierCommRingCatSingletonSet_solutions _root_.AlgebraicGeometry.Scheme.IdealSheafData.instIsReducedSubschemeVanishingIdeal_solutions _root_.AlgebraicGeometry.flat_fromSpecStalk _root_.DualNumber.localRing _root_.OAI.NumberTheory.ABC.Scale.instNeZeroNatMstar _root_.OAI.NumberTheory.ABC.Scale.instNeZeroNatN _root_.OAI.NumberTheory.ABC.Scale.instNeZeroNatN_1 _root_.OAI.NumberTheory.Transcendence.Deep.instPreservesLimitsOfShapeArrowLeftFunc_solutions _root_.OAI.NumberTheory.Transcendence.Deep.instPreservesLimitsOfShapeArrowRightFunc_solutions _root_.OAI.NumberTheory.Transcendence.GA.Piece.instMulDeg0 _root_.OAI.NumberTheory.Transcendence.GA.Piece.instNatCastDeg0 _root_.OAI.NumberTheory.Transcendence.GA.Piece.instOneDeg0 _root_.OAI.NumberTheory.Transcendence.GA.Piece.instPowDeg0Nat _root_.OAI.NumberTheory.Transcendence.PrelogSh.instPowOverNat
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

open OAI.NumberTheory.ABC Decoder Transport Real

variable (P : ProbeParameters)

namespace Setup

variable {P} (C : Setup P)

theorem ec74239_2671_1_1 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (C : OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.Setup P), @LE.le.{0} Real Real.instLE (@HMul.hMul.{0, 0, 0} Real Real Real (@instHMul.{0} Real Real.instMul) (@HMul.hMul.{0, 0, 0} Real Real Real (@instHMul.{0} Real Real.instMul) (OAI.NumberTheory.ABC.Scale.gamma (OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters.σ P)) (@Nat.cast.{0} Real Real.instNatCast (OAI.NumberTheory.ABC.Scale.n (OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters.σ P)))) (@Nat.cast.{0} Real Real.instNatCast (@OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.Setup.q P C))) (@Nat.cast.{0} Real Real.instNatCast (@OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.Setup.T P C)) :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (C : OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.Setup P) ↦ @OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.Setup.Tlo P C

theorem ec74239_2671_1_10 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (C : OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.Setup P), @LE.le.{0} Real Real.instLE (Real.exp (@HPow.hPow.{0, 0, 0} Real Nat Real (@instHPow.{0, 0} Real Nat (@NPow.toPow.{0} Real (@Monoid.toNPow.{0} Real Real.instMonoid))) (OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters.H P) (@OfNat.ofNat.{0} Nat (nat_lit 2) (instOfNatNat (nat_lit 2))))) (@Nat.cast.{0} Real Real.instNatCast (@OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.Setup.q P C)) :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (C : OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.Setup P) ↦ @OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.Setup.huge P C

@[reducible] noncomputable def ec74239_2671_1_34 :
    Nat → Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.pos ec74239_2671_1_29

theorem ec74239_2671_1_38 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (C : OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.Setup P) (a b c : Real), @Eq.{1} Real (@HMul.hMul.{0, 0, 0} Real Real Real (@instHMul.{0} Real Real.instMul) a b) c → @Eq.{1} Real (@HMul.hMul.{0, 0, 0} Real Real Real (@instHMul.{0} Real Real.instMul) (@HMul.hMul.{0, 0, 0} Real Real Real (@instHMul.{0} Real Real.instMul) (ec74239_2671_1_31 P C) a) b) (@HMul.hMul.{0, 0, 0} Real Real Real (@instHMul.{0} Real Real.instMul) (ec74239_2671_1_31 P C) c) :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (C : OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.Setup P) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Monomial.Proof.takeL (ec74239_2671_1_31 P C)

theorem ec74239_2671_1_40 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters), @Eq.{1} Real (ec74239_2671_1_36 P) (@HMul.hMul.{0, 0, 0} Real Real Real (@instHMul.{0} Real Real.instMul) (ec74239_2671_1_36 P) (@OfNat.ofNat.{0} Real (nat_lit 1) (@One.toOfNat1.{0} Real Real.instOne))) :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Monomial.Proof.single (ec74239_2671_1_36 P)

@[reducible] noncomputable def ec74239_2671_1_43 :
    Nat :=
  ec74239_2671_1_34 (nat_lit 1)

theorem ec74239_2671_1_45 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (C : OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.Setup P), @Eq.{1} Real (ec74239_2671_1_31 P C) (@HMul.hMul.{0, 0, 0} Real Real Real (@instHMul.{0} Real Real.instMul) (ec74239_2671_1_31 P C) (@OfNat.ofNat.{0} Real (nat_lit 1) (@One.toOfNat1.{0} Real Real.instOne))) :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (C : OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.Setup P) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Monomial.Proof.single (ec74239_2671_1_31 P C)

@[reducible] noncomputable def ec74239_2671_1_54 :
    Nat :=
  Nat.add (nat_lit 0) ec74239_2671_1_43

@[reducible] noncomputable def ec74239_2671_1_57 :
    Nat :=
  ec74239_2671_1_34 ec74239_2671_1_5

theorem ec74239_2671_1_63 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters), @LE.le.{0} Real Real.instLE (@Nat.cast.{0} Real Real.instNatCast ec74239_2671_1_26) (@Nat.cast.{0} Real Real.instNatCast (ec74239_2671_1_6 P)) :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Asym.natLe ec74239_2671_1_26 (ec74239_2671_1_6 P) (OAI.NumberTheory.ABC.Scale.hn (OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters.σ P))

@[reducible] noncomputable def ec74239_2671_1_65 :
    Nat :=
  Nat.mul (Nat.succ (nat_lit 999999)) ec74239_2671_1_54

theorem ec74239_2671_1_70 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (C : OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.Setup P), And (@LT.lt.{0} Real Real.instLT (@OfNat.ofNat.{0} Real (nat_lit 0) (@Zero.toOfNat0.{0} Real Real.instZero)) (ec74239_2671_1_31 P C) → @LT.lt.{0} Real Real.instLT (@OfNat.ofNat.{0} Real (nat_lit 0) (@Zero.toOfNat0.{0} Real Real.instZero)) (ec74239_2671_1_36 P) → @LT.lt.{0} Real Real.instLT (@OfNat.ofNat.{0} Real (nat_lit 0) (@Zero.toOfNat0.{0} Real Real.instZero)) (@HMul.hMul.{0, 0, 0} Real Real Real (@instHMul.{0} Real Real.instMul) (ec74239_2671_1_31 P C) (ec74239_2671_1_36 P))) (And (@LT.lt.{0} Real Real.instLT (@OfNat.ofNat.{0} Real (nat_lit 0) (@Zero.toOfNat0.{0} Real Real.instZero)) (ec74239_2671_1_31 P C) → @LT.lt.{0} Real Real.instLT (ec74239_2671_1_36 P) (@OfNat.ofNat.{0} Real (nat_lit 0) (@Zero.toOfNat0.{0} Real Real.instZero)) → @LT.lt.{0} Real Real.instLT (@HMul.hMul.{0, 0, 0} Real Real Real (@instHMul.{0} Real Real.instMul) (ec74239_2671_1_31 P C) (ec74239_2671_1_36 P)) (@OfNat.ofNat.{0} Real (nat_lit 0) (@Zero.toOfNat0.{0} Real Real.instZero))) (And (@LT.lt.{0} Real Real.instLT (ec74239_2671_1_31 P C) (@OfNat.ofNat.{0} Real (nat_lit 0) (@Zero.toOfNat0.{0} Real Real.instZero)) → @LT.lt.{0} Real Real.instLT (@OfNat.ofNat.{0} Real (nat_lit 0) (@Zero.toOfNat0.{0} Real Real.instZero)) (ec74239_2671_1_36 P) → @LT.lt.{0} Real Real.instLT (@HMul.hMul.{0, 0, 0} Real Real Real (@instHMul.{0} Real Real.instMul) (ec74239_2671_1_31 P C) (ec74239_2671_1_36 P)) (@OfNat.ofNat.{0} Real (nat_lit 0) (@Zero.toOfNat0.{0} Real Real.instZero))) (And (@LT.lt.{0} Real Real.instLT (ec74239_2671_1_31 P C) (@OfNat.ofNat.{0} Real (nat_lit 0) (@Zero.toOfNat0.{0} Real Real.instZero)) → @LT.lt.{0} Real Real.instLT (ec74239_2671_1_36 P) (@OfNat.ofNat.{0} Real (nat_lit 0) (@Zero.toOfNat0.{0} Real Real.instZero)) → @LT.lt.{0} Real Real.instLT (@OfNat.ofNat.{0} Real (nat_lit 0) (@Zero.toOfNat0.{0} Real Real.instZero)) (@HMul.hMul.{0, 0, 0} Real Real Real (@instHMul.{0} Real Real.instMul) (ec74239_2671_1_31 P C) (ec74239_2671_1_36 P))) (And (@LE.le.{0} Real Real.instLE (@OfNat.ofNat.{0} Real (nat_lit 0) (@Zero.toOfNat0.{0} Real Real.instZero)) (ec74239_2671_1_31 P C) → @LE.le.{0} Real Real.instLE (@OfNat.ofNat.{0} Real (nat_lit 0) (@Zero.toOfNat0.{0} Real Real.instZero)) (ec74239_2671_1_36 P) → @LE.le.{0} Real Real.instLE (@OfNat.ofNat.{0} Real (nat_lit 0) (@Zero.toOfNat0.{0} Real Real.instZero)) (@HMul.hMul.{0, 0, 0} Real Real Real (@instHMul.{0} Real Real.instMul) (ec74239_2671_1_31 P C) (ec74239_2671_1_36 P))) (And (@LE.le.{0} Real Real.instLE (@OfNat.ofNat.{0} Real (nat_lit 0) (@Zero.toOfNat0.{0} Real Real.instZero)) (ec74239_2671_1_31 P C) → @LE.le.{0} Real Real.instLE (ec74239_2671_1_36 P) (@OfNat.ofNat.{0} Real (nat_lit 0) (@Zero.toOfNat0.{0} Real Real.instZero)) → @LE.le.{0} Real Real.instLE (@HMul.hMul.{0, 0, 0} Real Real Real (@instHMul.{0} Real Real.instMul) (ec74239_2671_1_31 P C) (ec74239_2671_1_36 P)) (@OfNat.ofNat.{0} Real (nat_lit 0) (@Zero.toOfNat0.{0} Real Real.instZero))) (And (@LE.le.{0} Real Real.instLE (ec74239_2671_1_31 P C) (@OfNat.ofNat.{0} Real (nat_lit 0) (@Zero.toOfNat0.{0} Real Real.instZero)) → @LE.le.{0} Real Real.instLE (@OfNat.ofNat.{0} Real (nat_lit 0) (@Zero.toOfNat0.{0} Real Real.instZero)) (ec74239_2671_1_36 P) → @LE.le.{0} Real Real.instLE (@HMul.hMul.{0, 0, 0} Real Real Real (@instHMul.{0} Real Real.instMul) (ec74239_2671_1_31 P C) (ec74239_2671_1_36 P)) (@OfNat.ofNat.{0} Real (nat_lit 0) (@Zero.toOfNat0.{0} Real Real.instZero))) (And (@LE.le.{0} Real Real.instLE (ec74239_2671_1_31 P C) (@OfNat.ofNat.{0} Real (nat_lit 0) (@Zero.toOfNat0.{0} Real Real.instZero)) → @LE.le.{0} Real Real.instLE (ec74239_2671_1_36 P) (@OfNat.ofNat.{0} Real (nat_lit 0) (@Zero.toOfNat0.{0} Real Real.instZero)) → @LE.le.{0} Real Real.instLE (@OfNat.ofNat.{0} Real (nat_lit 0) (@Zero.toOfNat0.{0} Real Real.instZero)) (@HMul.hMul.{0, 0, 0} Real Real Real (@instHMul.{0} Real Real.instMul) (ec74239_2671_1_31 P C) (ec74239_2671_1_36 P))) (And (@LE.le.{0} Real Real.instLE (@OfNat.ofNat.{0} Real (nat_lit 0) (@Zero.toOfNat0.{0} Real Real.instZero)) (ec74239_2671_1_31 P C) → @LE.le.{0} Real Real.instLE (ec74239_2671_1_31 P C) (@OfNat.ofNat.{0} Real (nat_lit 0) (@Zero.toOfNat0.{0} Real Real.instZero)) → @Eq.{1} Real (@HMul.hMul.{0, 0, 0} Real Real Real (@instHMul.{0} Real Real.instMul) (ec74239_2671_1_31 P C) (ec74239_2671_1_36 P)) (@OfNat.ofNat.{0} Real (nat_lit 0) (@Zero.toOfNat0.{0} Real Real.instZero))) (And (@LE.le.{0} Real Real.instLE (@OfNat.ofNat.{0} Real (nat_lit 0) (@Zero.toOfNat0.{0} Real Real.instZero)) (ec74239_2671_1_36 P) → @LE.le.{0} Real Real.instLE (ec74239_2671_1_36 P) (@OfNat.ofNat.{0} Real (nat_lit 0) (@Zero.toOfNat0.{0} Real Real.instZero)) → @Eq.{1} Real (@HMul.hMul.{0, 0, 0} Real Real Real (@instHMul.{0} Real Real.instMul) (ec74239_2671_1_31 P C) (ec74239_2671_1_36 P)) (@OfNat.ofNat.{0} Real (nat_lit 0) (@Zero.toOfNat0.{0} Real Real.instZero))) (And (@LT.lt.{0} Real Real.instLT (@OfNat.ofNat.{0} Real (nat_lit 0) (@Zero.toOfNat0.{0} Real Real.instZero)) (@HMul.hMul.{0, 0, 0} Real Real Real (@instHMul.{0} Real Real.instMul) (ec74239_2671_1_31 P C) (ec74239_2671_1_36 P)) → @Eq.{1} Real (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.false (@HMul.hMul.{0, 0, 0} Real Real Real (@instHMul.{0} Real Real.instMul) (ec74239_2671_1_31 P C) (ec74239_2671_1_36 P))) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.add (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.false (ec74239_2671_1_31 P C)) (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.false (ec74239_2671_1_36 P)))) (@LT.lt.{0} Real Real.instLT (@HMul.hMul.{0, 0, 0} Real Real Real (@instHMul.{0} Real Real.instMul) (ec74239_2671_1_31 P C) (ec74239_2671_1_36 P)) (@OfNat.ofNat.{0} Real (nat_lit 0) (@Zero.toOfNat0.{0} Real Real.instZero)) → @Eq.{1} Real (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.false (@HMul.hMul.{0, 0, 0} Real Real Real (@instHMul.{0} Real Real.instMul) (ec74239_2671_1_31 P C) (ec74239_2671_1_36 P))) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.add (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.false (ec74239_2671_1_31 P C)) (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.false (ec74239_2671_1_36 P)))))))))))))) :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (C : OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.Setup P) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Rules.mul_rules Bool.false (ec74239_2671_1_31 P C) (ec74239_2671_1_36 P)

theorem ec74239_2671_1_89 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters), And (@LT.lt.{0} Real Real.instLT (@OfNat.ofNat.{0} Real (nat_lit 0) (@Zero.toOfNat0.{0} Real Real.instZero)) (Real.exp (ec74239_2671_1_83 P))) (@Eq.{1} Real (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.false (Real.exp (ec74239_2671_1_83 P))) (ec74239_2671_1_83 P)) :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Rules.exp_false (ec74239_2671_1_83 P)

theorem ec74239_2671_1_94 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters), @LT.lt.{0} Real Real.instLT (@OfNat.ofNat.{0} Real (nat_lit 0) (@Zero.toOfNat0.{0} Real Real.instZero)) (Real.exp (ec74239_2671_1_83 P)) :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) ↦ (ec74239_2671_1_89 P).1

theorem ec74239_2671_1_98 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters), And (@Eq.{1} Real (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.false (@Inv.inv.{0} Real Real.instInv (ec74239_2671_1_82 P))) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.false (ec74239_2671_1_82 P)))) (And (@LT.lt.{0} Real Real.instLT (@OfNat.ofNat.{0} Real (nat_lit 0) (@Zero.toOfNat0.{0} Real Real.instZero)) (ec74239_2671_1_82 P) → @LT.lt.{0} Real Real.instLT (@OfNat.ofNat.{0} Real (nat_lit 0) (@Zero.toOfNat0.{0} Real Real.instZero)) (@Inv.inv.{0} Real Real.instInv (ec74239_2671_1_82 P))) (And (@LT.lt.{0} Real Real.instLT (ec74239_2671_1_82 P) (@OfNat.ofNat.{0} Real (nat_lit 0) (@Zero.toOfNat0.{0} Real Real.instZero)) → @LT.lt.{0} Real Real.instLT (@Inv.inv.{0} Real Real.instInv (ec74239_2671_1_82 P)) (@OfNat.ofNat.{0} Real (nat_lit 0) (@Zero.toOfNat0.{0} Real Real.instZero))) (And (@LE.le.{0} Real Real.instLE (@OfNat.ofNat.{0} Real (nat_lit 0) (@Zero.toOfNat0.{0} Real Real.instZero)) (ec74239_2671_1_82 P) → @LE.le.{0} Real Real.instLE (@OfNat.ofNat.{0} Real (nat_lit 0) (@Zero.toOfNat0.{0} Real Real.instZero)) (@Inv.inv.{0} Real Real.instInv (ec74239_2671_1_82 P))) (@LE.le.{0} Real Real.instLE (ec74239_2671_1_82 P) (@OfNat.ofNat.{0} Real (nat_lit 0) (@Zero.toOfNat0.{0} Real Real.instZero)) → @LE.le.{0} Real Real.instLE (@Inv.inv.{0} Real Real.instInv (ec74239_2671_1_82 P)) (@OfNat.ofNat.{0} Real (nat_lit 0) (@Zero.toOfNat0.{0} Real Real.instZero)))))) :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Rules.inv_rules Bool.false (ec74239_2671_1_82 P)

theorem ec74239_2671_1_115 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (C : OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.Setup P), And (@LT.lt.{0} Real Real.instLT (@OfNat.ofNat.{0} Real (nat_lit 0) (@Zero.toOfNat0.{0} Real Real.instZero)) (ec74239_2671_1_90 P) → @LT.lt.{0} Real Real.instLT (@OfNat.ofNat.{0} Real (nat_lit 0) (@Zero.toOfNat0.{0} Real Real.instZero)) (ec74239_2671_1_35 P C) → @LT.lt.{0} Real Real.instLT (@OfNat.ofNat.{0} Real (nat_lit 0) (@Zero.toOfNat0.{0} Real Real.instZero)) (@HMul.hMul.{0, 0, 0} Real Real Real (@instHMul.{0} Real Real.instMul) (ec74239_2671_1_90 P) (ec74239_2671_1_35 P C))) (And (@LT.lt.{0} Real Real.instLT (@OfNat.ofNat.{0} Real (nat_lit 0) (@Zero.toOfNat0.{0} Real Real.instZero)) (ec74239_2671_1_90 P) → @LT.lt.{0} Real Real.instLT (ec74239_2671_1_35 P C) (@OfNat.ofNat.{0} Real (nat_lit 0) (@Zero.toOfNat0.{0} Real Real.instZero)) → @LT.lt.{0} Real Real.instLT (@HMul.hMul.{0, 0, 0} Real Real Real (@instHMul.{0} Real Real.instMul) (ec74239_2671_1_90 P) (ec74239_2671_1_35 P C)) (@OfNat.ofNat.{0} Real (nat_lit 0) (@Zero.toOfNat0.{0} Real Real.instZero))) (And (@LT.lt.{0} Real Real.instLT (ec74239_2671_1_90 P) (@OfNat.ofNat.{0} Real (nat_lit 0) (@Zero.toOfNat0.{0} Real Real.instZero)) → @LT.lt.{0} Real Real.instLT (@OfNat.ofNat.{0} Real (nat_lit 0) (@Zero.toOfNat0.{0} Real Real.instZero)) (ec74239_2671_1_35 P C) → @LT.lt.{0} Real Real.instLT (@HMul.hMul.{0, 0, 0} Real Real Real (@instHMul.{0} Real Real.instMul) (ec74239_2671_1_90 P) (ec74239_2671_1_35 P C)) (@OfNat.ofNat.{0} Real (nat_lit 0) (@Zero.toOfNat0.{0} Real Real.instZero))) (And (@LT.lt.{0} Real Real.instLT (ec74239_2671_1_90 P) (@OfNat.ofNat.{0} Real (nat_lit 0) (@Zero.toOfNat0.{0} Real Real.instZero)) → @LT.lt.{0} Real Real.instLT (ec74239_2671_1_35 P C) (@OfNat.ofNat.{0} Real (nat_lit 0) (@Zero.toOfNat0.{0} Real Real.instZero)) → @LT.lt.{0} Real Real.instLT (@OfNat.ofNat.{0} Real (nat_lit 0) (@Zero.toOfNat0.{0} Real Real.instZero)) (@HMul.hMul.{0, 0, 0} Real Real Real (@instHMul.{0} Real Real.instMul) (ec74239_2671_1_90 P) (ec74239_2671_1_35 P C))) (And (@LE.le.{0} Real Real.instLE (@OfNat.ofNat.{0} Real (nat_lit 0) (@Zero.toOfNat0.{0} Real Real.instZero)) (ec74239_2671_1_90 P) → @LE.le.{0} Real Real.instLE (@OfNat.ofNat.{0} Real (nat_lit 0) (@Zero.toOfNat0.{0} Real Real.instZero)) (ec74239_2671_1_35 P C) → @LE.le.{0} Real Real.instLE (@OfNat.ofNat.{0} Real (nat_lit 0) (@Zero.toOfNat0.{0} Real Real.instZero)) (@HMul.hMul.{0, 0, 0} Real Real Real (@instHMul.{0} Real Real.instMul) (ec74239_2671_1_90 P) (ec74239_2671_1_35 P C))) (And (@LE.le.{0} Real Real.instLE (@OfNat.ofNat.{0} Real (nat_lit 0) (@Zero.toOfNat0.{0} Real Real.instZero)) (ec74239_2671_1_90 P) → @LE.le.{0} Real Real.instLE (ec74239_2671_1_35 P C) (@OfNat.ofNat.{0} Real (nat_lit 0) (@Zero.toOfNat0.{0} Real Real.instZero)) → @LE.le.{0} Real Real.instLE (@HMul.hMul.{0, 0, 0} Real Real Real (@instHMul.{0} Real Real.instMul) (ec74239_2671_1_90 P) (ec74239_2671_1_35 P C)) (@OfNat.ofNat.{0} Real (nat_lit 0) (@Zero.toOfNat0.{0} Real Real.instZero))) (And (@LE.le.{0} Real Real.instLE (ec74239_2671_1_90 P) (@OfNat.ofNat.{0} Real (nat_lit 0) (@Zero.toOfNat0.{0} Real Real.instZero)) → @LE.le.{0} Real Real.instLE (@OfNat.ofNat.{0} Real (nat_lit 0) (@Zero.toOfNat0.{0} Real Real.instZero)) (ec74239_2671_1_35 P C) → @LE.le.{0} Real Real.instLE (@HMul.hMul.{0, 0, 0} Real Real Real (@instHMul.{0} Real Real.instMul) (ec74239_2671_1_90 P) (ec74239_2671_1_35 P C)) (@OfNat.ofNat.{0} Real (nat_lit 0) (@Zero.toOfNat0.{0} Real Real.instZero))) (And (@LE.le.{0} Real Real.instLE (ec74239_2671_1_90 P) (@OfNat.ofNat.{0} Real (nat_lit 0) (@Zero.toOfNat0.{0} Real Real.instZero)) → @LE.le.{0} Real Real.instLE (ec74239_2671_1_35 P C) (@OfNat.ofNat.{0} Real (nat_lit 0) (@Zero.toOfNat0.{0} Real Real.instZero)) → @LE.le.{0} Real Real.instLE (@OfNat.ofNat.{0} Real (nat_lit 0) (@Zero.toOfNat0.{0} Real Real.instZero)) (@HMul.hMul.{0, 0, 0} Real Real Real (@instHMul.{0} Real Real.instMul) (ec74239_2671_1_90 P) (ec74239_2671_1_35 P C))) (And (@LE.le.{0} Real Real.instLE (@OfNat.ofNat.{0} Real (nat_lit 0) (@Zero.toOfNat0.{0} Real Real.instZero)) (ec74239_2671_1_90 P) → @LE.le.{0} Real Real.instLE (ec74239_2671_1_90 P) (@OfNat.ofNat.{0} Real (nat_lit 0) (@Zero.toOfNat0.{0} Real Real.instZero)) → @Eq.{1} Real (@HMul.hMul.{0, 0, 0} Real Real Real (@instHMul.{0} Real Real.instMul) (ec74239_2671_1_90 P) (ec74239_2671_1_35 P C)) (@OfNat.ofNat.{0} Real (nat_lit 0) (@Zero.toOfNat0.{0} Real Real.instZero))) (And (@LE.le.{0} Real Real.instLE (@OfNat.ofNat.{0} Real (nat_lit 0) (@Zero.toOfNat0.{0} Real Real.instZero)) (ec74239_2671_1_35 P C) → @LE.le.{0} Real Real.instLE (ec74239_2671_1_35 P C) (@OfNat.ofNat.{0} Real (nat_lit 0) (@Zero.toOfNat0.{0} Real Real.instZero)) → @Eq.{1} Real (@HMul.hMul.{0, 0, 0} Real Real Real (@instHMul.{0} Real Real.instMul) (ec74239_2671_1_90 P) (ec74239_2671_1_35 P C)) (@OfNat.ofNat.{0} Real (nat_lit 0) (@Zero.toOfNat0.{0} Real Real.instZero))) (And (@LT.lt.{0} Real Real.instLT (@OfNat.ofNat.{0} Real (nat_lit 0) (@Zero.toOfNat0.{0} Real Real.instZero)) (@HMul.hMul.{0, 0, 0} Real Real Real (@instHMul.{0} Real Real.instMul) (ec74239_2671_1_90 P) (ec74239_2671_1_35 P C)) → @Eq.{1} Real (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.false (@HMul.hMul.{0, 0, 0} Real Real Real (@instHMul.{0} Real Real.instMul) (ec74239_2671_1_90 P) (ec74239_2671_1_35 P C))) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.add (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.false (ec74239_2671_1_90 P)) (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.false (ec74239_2671_1_35 P C)))) (@LT.lt.{0} Real Real.instLT (@HMul.hMul.{0, 0, 0} Real Real Real (@instHMul.{0} Real Real.instMul) (ec74239_2671_1_90 P) (ec74239_2671_1_35 P C)) (@OfNat.ofNat.{0} Real (nat_lit 0) (@Zero.toOfNat0.{0} Real Real.instZero)) → @Eq.{1} Real (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.false (@HMul.hMul.{0, 0, 0} Real Real Real (@instHMul.{0} Real Real.instMul) (ec74239_2671_1_90 P) (ec74239_2671_1_35 P C))) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.add (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.false (ec74239_2671_1_90 P)) (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.false (ec74239_2671_1_35 P C)))))))))))))) :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (C : OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.Setup P) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Rules.mul_rules Bool.false (ec74239_2671_1_90 P) (ec74239_2671_1_35 P C)

theorem ec74239_2671_1_119 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (C : OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.Setup P), And (@LE.le.{0} Real Real.instLE (@OfNat.ofNat.{0} Real (nat_lit 0) (@Zero.toOfNat0.{0} Real Real.instZero)) (ec74239_2671_1_90 P) → @LE.le.{0} Real Real.instLE (@OfNat.ofNat.{0} Real (nat_lit 0) (@Zero.toOfNat0.{0} Real Real.instZero)) (ec74239_2671_1_35 P C) → @LE.le.{0} Real Real.instLE (@OfNat.ofNat.{0} Real (nat_lit 0) (@Zero.toOfNat0.{0} Real Real.instZero)) (@HMul.hMul.{0, 0, 0} Real Real Real (@instHMul.{0} Real Real.instMul) (ec74239_2671_1_90 P) (ec74239_2671_1_35 P C))) (And (@LE.le.{0} Real Real.instLE (@OfNat.ofNat.{0} Real (nat_lit 0) (@Zero.toOfNat0.{0} Real Real.instZero)) (ec74239_2671_1_90 P) → @LE.le.{0} Real Real.instLE (ec74239_2671_1_35 P C) (@OfNat.ofNat.{0} Real (nat_lit 0) (@Zero.toOfNat0.{0} Real Real.instZero)) → @LE.le.{0} Real Real.instLE (@HMul.hMul.{0, 0, 0} Real Real Real (@instHMul.{0} Real Real.instMul) (ec74239_2671_1_90 P) (ec74239_2671_1_35 P C)) (@OfNat.ofNat.{0} Real (nat_lit 0) (@Zero.toOfNat0.{0} Real Real.instZero))) (And (@LE.le.{0} Real Real.instLE (ec74239_2671_1_90 P) (@OfNat.ofNat.{0} Real (nat_lit 0) (@Zero.toOfNat0.{0} Real Real.instZero)) → @LE.le.{0} Real Real.instLE (@OfNat.ofNat.{0} Real (nat_lit 0) (@Zero.toOfNat0.{0} Real Real.instZero)) (ec74239_2671_1_35 P C) → @LE.le.{0} Real Real.instLE (@HMul.hMul.{0, 0, 0} Real Real Real (@instHMul.{0} Real Real.instMul) (ec74239_2671_1_90 P) (ec74239_2671_1_35 P C)) (@OfNat.ofNat.{0} Real (nat_lit 0) (@Zero.toOfNat0.{0} Real Real.instZero))) (And (@LE.le.{0} Real Real.instLE (ec74239_2671_1_90 P) (@OfNat.ofNat.{0} Real (nat_lit 0) (@Zero.toOfNat0.{0} Real Real.instZero)) → @LE.le.{0} Real Real.instLE (ec74239_2671_1_35 P C) (@OfNat.ofNat.{0} Real (nat_lit 0) (@Zero.toOfNat0.{0} Real Real.instZero)) → @LE.le.{0} Real Real.instLE (@OfNat.ofNat.{0} Real (nat_lit 0) (@Zero.toOfNat0.{0} Real Real.instZero)) (@HMul.hMul.{0, 0, 0} Real Real Real (@instHMul.{0} Real Real.instMul) (ec74239_2671_1_90 P) (ec74239_2671_1_35 P C))) (And (@LE.le.{0} Real Real.instLE (@OfNat.ofNat.{0} Real (nat_lit 0) (@Zero.toOfNat0.{0} Real Real.instZero)) (ec74239_2671_1_90 P) → @LE.le.{0} Real Real.instLE (ec74239_2671_1_90 P) (@OfNat.ofNat.{0} Real (nat_lit 0) (@Zero.toOfNat0.{0} Real Real.instZero)) → @Eq.{1} Real (@HMul.hMul.{0, 0, 0} Real Real Real (@instHMul.{0} Real Real.instMul) (ec74239_2671_1_90 P) (ec74239_2671_1_35 P C)) (@OfNat.ofNat.{0} Real (nat_lit 0) (@Zero.toOfNat0.{0} Real Real.instZero))) (And (@LE.le.{0} Real Real.instLE (@OfNat.ofNat.{0} Real (nat_lit 0) (@Zero.toOfNat0.{0} Real Real.instZero)) (ec74239_2671_1_35 P C) → @LE.le.{0} Real Real.instLE (ec74239_2671_1_35 P C) (@OfNat.ofNat.{0} Real (nat_lit 0) (@Zero.toOfNat0.{0} Real Real.instZero)) → @Eq.{1} Real (@HMul.hMul.{0, 0, 0} Real Real Real (@instHMul.{0} Real Real.instMul) (ec74239_2671_1_90 P) (ec74239_2671_1_35 P C)) (@OfNat.ofNat.{0} Real (nat_lit 0) (@Zero.toOfNat0.{0} Real Real.instZero))) (And (@LT.lt.{0} Real Real.instLT (@OfNat.ofNat.{0} Real (nat_lit 0) (@Zero.toOfNat0.{0} Real Real.instZero)) (@HMul.hMul.{0, 0, 0} Real Real Real (@instHMul.{0} Real Real.instMul) (ec74239_2671_1_90 P) (ec74239_2671_1_35 P C)) → @Eq.{1} Real (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.false (@HMul.hMul.{0, 0, 0} Real Real Real (@instHMul.{0} Real Real.instMul) (ec74239_2671_1_90 P) (ec74239_2671_1_35 P C))) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.add (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.false (ec74239_2671_1_90 P)) (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.false (ec74239_2671_1_35 P C)))) (@LT.lt.{0} Real Real.instLT (@HMul.hMul.{0, 0, 0} Real Real Real (@instHMul.{0} Real Real.instMul) (ec74239_2671_1_90 P) (ec74239_2671_1_35 P C)) (@OfNat.ofNat.{0} Real (nat_lit 0) (@Zero.toOfNat0.{0} Real Real.instZero)) → @Eq.{1} Real (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.false (@HMul.hMul.{0, 0, 0} Real Real Real (@instHMul.{0} Real Real.instMul) (ec74239_2671_1_90 P) (ec74239_2671_1_35 P C))) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.add (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.false (ec74239_2671_1_90 P)) (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.false (ec74239_2671_1_35 P C)))))))))) :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (C : OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.Setup P) ↦ (ec74239_2671_1_115 P C).2.2.2.2

theorem ec74239_2671_1_127 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters), @Eq.{1} Real (ec74239_2671_1_126 P) (@HMul.hMul.{0, 0, 0} Real Real Real (@instHMul.{0} Real Real.instMul) (ec74239_2671_1_126 P) (@OfNat.ofNat.{0} Real (nat_lit 1) (@One.toOfNat1.{0} Real Real.instOne))) :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Monomial.Proof.single (ec74239_2671_1_126 P)

theorem ec74239_2671_1_132 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (C : OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.Setup P), And (@LE.le.{0} Real Real.instLE ec74239_2671_1_30 (@Max.max.{0} Real Real.instMax (ec74239_2671_1_122 P C) ec74239_2671_1_30)) (And (@LE.le.{0} Real Real.instLE (ec74239_2671_1_122 P C) ec74239_2671_1_30 → @Eq.{1} Real (@Max.max.{0} Real Real.instMax (ec74239_2671_1_122 P C) ec74239_2671_1_30) ec74239_2671_1_30) (@LE.le.{0} Real Real.instLE ec74239_2671_1_30 (ec74239_2671_1_122 P C) → @Eq.{1} Real (@Max.max.{0} Real Real.instMax (ec74239_2671_1_122 P C) ec74239_2671_1_30) (ec74239_2671_1_122 P C))) :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (C : OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.Setup P) ↦ (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.max_rules (ec74239_2671_1_122 P C) ec74239_2671_1_30).2

theorem ec74239_2671_1_136 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (C : OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.Setup P), And (@LT.lt.{0} Real Real.instLT (@OfNat.ofNat.{0} Real (nat_lit 0) (@Zero.toOfNat0.{0} Real Real.instZero)) (ec74239_2671_1_77 P C) → @LT.lt.{0} Real Real.instLT (@OfNat.ofNat.{0} Real (nat_lit 0) (@Zero.toOfNat0.{0} Real Real.instZero)) (ec74239_2671_1_101 P) → @LT.lt.{0} Real Real.instLT (@OfNat.ofNat.{0} Real (nat_lit 0) (@Zero.toOfNat0.{0} Real Real.instZero)) (@HMul.hMul.{0, 0, 0} Real Real Real (@instHMul.{0} Real Real.instMul) (ec74239_2671_1_77 P C) (ec74239_2671_1_101 P))) (And (@LT.lt.{0} Real Real.instLT (@OfNat.ofNat.{0} Real (nat_lit 0) (@Zero.toOfNat0.{0} Real Real.instZero)) (ec74239_2671_1_77 P C) → @LT.lt.{0} Real Real.instLT (ec74239_2671_1_101 P) (@OfNat.ofNat.{0} Real (nat_lit 0) (@Zero.toOfNat0.{0} Real Real.instZero)) → @LT.lt.{0} Real Real.instLT (@HMul.hMul.{0, 0, 0} Real Real Real (@instHMul.{0} Real Real.instMul) (ec74239_2671_1_77 P C) (ec74239_2671_1_101 P)) (@OfNat.ofNat.{0} Real (nat_lit 0) (@Zero.toOfNat0.{0} Real Real.instZero))) (And (@LT.lt.{0} Real Real.instLT (ec74239_2671_1_77 P C) (@OfNat.ofNat.{0} Real (nat_lit 0) (@Zero.toOfNat0.{0} Real Real.instZero)) → @LT.lt.{0} Real Real.instLT (@OfNat.ofNat.{0} Real (nat_lit 0) (@Zero.toOfNat0.{0} Real Real.instZero)) (ec74239_2671_1_101 P) → @LT.lt.{0} Real Real.instLT (@HMul.hMul.{0, 0, 0} Real Real Real (@instHMul.{0} Real Real.instMul) (ec74239_2671_1_77 P C) (ec74239_2671_1_101 P)) (@OfNat.ofNat.{0} Real (nat_lit 0) (@Zero.toOfNat0.{0} Real Real.instZero))) (And (@LT.lt.{0} Real Real.instLT (ec74239_2671_1_77 P C) (@OfNat.ofNat.{0} Real (nat_lit 0) (@Zero.toOfNat0.{0} Real Real.instZero)) → @LT.lt.{0} Real Real.instLT (ec74239_2671_1_101 P) (@OfNat.ofNat.{0} Real (nat_lit 0) (@Zero.toOfNat0.{0} Real Real.instZero)) → @LT.lt.{0} Real Real.instLT (@OfNat.ofNat.{0} Real (nat_lit 0) (@Zero.toOfNat0.{0} Real Real.instZero)) (@HMul.hMul.{0, 0, 0} Real Real Real (@instHMul.{0} Real Real.instMul) (ec74239_2671_1_77 P C) (ec74239_2671_1_101 P))) (And (@LE.le.{0} Real Real.instLE (@OfNat.ofNat.{0} Real (nat_lit 0) (@Zero.toOfNat0.{0} Real Real.instZero)) (ec74239_2671_1_77 P C) → @LE.le.{0} Real Real.instLE (@OfNat.ofNat.{0} Real (nat_lit 0) (@Zero.toOfNat0.{0} Real Real.instZero)) (ec74239_2671_1_101 P) → @LE.le.{0} Real Real.instLE (@OfNat.ofNat.{0} Real (nat_lit 0) (@Zero.toOfNat0.{0} Real Real.instZero)) (@HMul.hMul.{0, 0, 0} Real Real Real (@instHMul.{0} Real Real.instMul) (ec74239_2671_1_77 P C) (ec74239_2671_1_101 P))) (And (@LE.le.{0} Real Real.instLE (@OfNat.ofNat.{0} Real (nat_lit 0) (@Zero.toOfNat0.{0} Real Real.instZero)) (ec74239_2671_1_77 P C) → @LE.le.{0} Real Real.instLE (ec74239_2671_1_101 P) (@OfNat.ofNat.{0} Real (nat_lit 0) (@Zero.toOfNat0.{0} Real Real.instZero)) → @LE.le.{0} Real Real.instLE (@HMul.hMul.{0, 0, 0} Real Real Real (@instHMul.{0} Real Real.instMul) (ec74239_2671_1_77 P C) (ec74239_2671_1_101 P)) (@OfNat.ofNat.{0} Real (nat_lit 0) (@Zero.toOfNat0.{0} Real Real.instZero))) (And (@LE.le.{0} Real Real.instLE (ec74239_2671_1_77 P C) (@OfNat.ofNat.{0} Real (nat_lit 0) (@Zero.toOfNat0.{0} Real Real.instZero)) → @LE.le.{0} Real Real.instLE (@OfNat.ofNat.{0} Real (nat_lit 0) (@Zero.toOfNat0.{0} Real Real.instZero)) (ec74239_2671_1_101 P) → @LE.le.{0} Real Real.instLE (@HMul.hMul.{0, 0, 0} Real Real Real (@instHMul.{0} Real Real.instMul) (ec74239_2671_1_77 P C) (ec74239_2671_1_101 P)) (@OfNat.ofNat.{0} Real (nat_lit 0) (@Zero.toOfNat0.{0} Real Real.instZero))) (And (@LE.le.{0} Real Real.instLE (ec74239_2671_1_77 P C) (@OfNat.ofNat.{0} Real (nat_lit 0) (@Zero.toOfNat0.{0} Real Real.instZero)) → @LE.le.{0} Real Real.instLE (ec74239_2671_1_101 P) (@OfNat.ofNat.{0} Real (nat_lit 0) (@Zero.toOfNat0.{0} Real Real.instZero)) → @LE.le.{0} Real Real.instLE (@OfNat.ofNat.{0} Real (nat_lit 0) (@Zero.toOfNat0.{0} Real Real.instZero)) (@HMul.hMul.{0, 0, 0} Real Real Real (@instHMul.{0} Real Real.instMul) (ec74239_2671_1_77 P C) (ec74239_2671_1_101 P))) (And (@LE.le.{0} Real Real.instLE (@OfNat.ofNat.{0} Real (nat_lit 0) (@Zero.toOfNat0.{0} Real Real.instZero)) (ec74239_2671_1_77 P C) → @LE.le.{0} Real Real.instLE (ec74239_2671_1_77 P C) (@OfNat.ofNat.{0} Real (nat_lit 0) (@Zero.toOfNat0.{0} Real Real.instZero)) → @Eq.{1} Real (@HMul.hMul.{0, 0, 0} Real Real Real (@instHMul.{0} Real Real.instMul) (ec74239_2671_1_77 P C) (ec74239_2671_1_101 P)) (@OfNat.ofNat.{0} Real (nat_lit 0) (@Zero.toOfNat0.{0} Real Real.instZero))) (And (@LE.le.{0} Real Real.instLE (@OfNat.ofNat.{0} Real (nat_lit 0) (@Zero.toOfNat0.{0} Real Real.instZero)) (ec74239_2671_1_101 P) → @LE.le.{0} Real Real.instLE (ec74239_2671_1_101 P) (@OfNat.ofNat.{0} Real (nat_lit 0) (@Zero.toOfNat0.{0} Real Real.instZero)) → @Eq.{1} Real (@HMul.hMul.{0, 0, 0} Real Real Real (@instHMul.{0} Real Real.instMul) (ec74239_2671_1_77 P C) (ec74239_2671_1_101 P)) (@OfNat.ofNat.{0} Real (nat_lit 0) (@Zero.toOfNat0.{0} Real Real.instZero))) (And (@LT.lt.{0} Real Real.instLT (@OfNat.ofNat.{0} Real (nat_lit 0) (@Zero.toOfNat0.{0} Real Real.instZero)) (@HMul.hMul.{0, 0, 0} Real Real Real (@instHMul.{0} Real Real.instMul) (ec74239_2671_1_77 P C) (ec74239_2671_1_101 P)) → @Eq.{1} Real (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.false (@HMul.hMul.{0, 0, 0} Real Real Real (@instHMul.{0} Real Real.instMul) (ec74239_2671_1_77 P C) (ec74239_2671_1_101 P))) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.add (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.false (ec74239_2671_1_77 P C)) (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.false (ec74239_2671_1_101 P)))) (@LT.lt.{0} Real Real.instLT (@HMul.hMul.{0, 0, 0} Real Real Real (@instHMul.{0} Real Real.instMul) (ec74239_2671_1_77 P C) (ec74239_2671_1_101 P)) (@OfNat.ofNat.{0} Real (nat_lit 0) (@Zero.toOfNat0.{0} Real Real.instZero)) → @Eq.{1} Real (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.false (@HMul.hMul.{0, 0, 0} Real Real Real (@instHMul.{0} Real Real.instMul) (ec74239_2671_1_77 P C) (ec74239_2671_1_101 P))) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.add (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.false (ec74239_2671_1_77 P C)) (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.false (ec74239_2671_1_101 P)))))))))))))) :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (C : OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.Setup P) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Rules.mul_rules Bool.false (ec74239_2671_1_77 P C) (ec74239_2671_1_101 P)

theorem ec74239_2671_1_142 :
    @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 4000004) ec74239_2671_1_29 ec74239_2671_1_130 ec74239_2671_1_29 ec74239_2671_1_130 :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.full (nat_lit 4000004) ec74239_2671_1_29 ec74239_2671_1_130

theorem ec74239_2671_1_144 :
    ∀ (d : Nat) (x : Real) (t : OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 4000004) d), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 4000004) ec74239_2671_1_29 ec74239_2671_1_130 (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 4000004) d) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 4000004) d x t) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 4000004) ec74239_2671_1_29 ec74239_2671_1_130) x (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.pos ec74239_2671_1_29 d) :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.atomP (nat_lit 4000004) ec74239_2671_1_29 ec74239_2671_1_130

theorem ec74239_2671_1_145 :
    ∀ (d : Nat) (x : Real) (t : OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 4000004) d), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 4000004) ec74239_2671_1_29 ec74239_2671_1_130 (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 4000004) d) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 4000004) d x t) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 4000004) ec74239_2671_1_29 ec74239_2671_1_130) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg x) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.neg ec74239_2671_1_29 d) :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.atomM (nat_lit 4000004) ec74239_2671_1_29 ec74239_2671_1_130

theorem ec74239_2671_1_239 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (C : OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.Setup P), @Eq.{1} Real (@Max.max.{0} Real Real.instMax (ec74239_2671_1_122 P C) ec74239_2671_1_30) (ec74239_2671_1_122 P C) :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (C : OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.Setup P) ↦ (ec74239_2671_1_132 P C).2.2 ((ec74239_2671_1_119 P C).1 (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.weaken OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.zero (ec74239_2671_1_90 P) (ec74239_2671_1_94 P)) (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.nat_rules (ec74239_2671_1_12 P C)).1)

theorem ec74239_2671_1_252 :
    @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 4000004) ec74239_2671_1_29 ec74239_2671_1_130 ec74239_2671_1_5 ec74239_2671_1_62 :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.tail (nat_lit 4000004) ec74239_2671_1_29 ec74239_2671_1_130 ec74239_2671_1_5 ec74239_2671_1_107 ec74239_2671_1_62 ec74239_2671_1_142

theorem ec74239_2671_1_401 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (C : OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.Setup P), @Eq.{1} Real (ec74239_2671_1_158 P C) (ec74239_2671_1_147 P C) :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (C : OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.Setup P) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Monomial.Proof.dist (ec74239_2671_1_77 P C) (ec74239_2671_1_126 P) (ec74239_2671_1_101 P) (ec74239_2671_1_158 P C) (ec74239_2671_1_147 P C) (OAI.NumberTheory.Transcendence.Arith.Scl.Monomial.Proof.join (ec74239_2671_1_108 P C (ec74239_2671_1_126 P)) (ec74239_2671_1_158 P C) (ec74239_2671_1_171 P C) (OAI.NumberTheory.Transcendence.Arith.Scl.Monomial.Proof.merge (ec74239_2671_1_77 P C) (ec74239_2671_1_126 P) (ec74239_2671_1_120 P C) (ec74239_2671_1_148 P) (ec74239_2671_1_171 P C) (OAI.NumberTheory.Transcendence.Arith.Scl.Monomial.Proof.merge (ec74239_2671_1_31 P C) (ec74239_2671_1_36 P) (ec74239_2671_1_79 P C) (ec74239_2671_1_76 P) (ec74239_2671_1_120 P C) (ec74239_2671_1_45 P C) (ec74239_2671_1_40 P) (ec74239_2671_1_38 P C ec74239_2671_1_33 (ec74239_2671_1_76 P) (ec74239_2671_1_76 P) (OAI.NumberTheory.Transcendence.Arith.Scl.Monomial.Proof.left (ec74239_2671_1_76 P)))) (ec74239_2671_1_127 P) (ec74239_2671_1_38 P C (ec74239_2671_1_76 P) (ec74239_2671_1_148 P) (ec74239_2671_1_159 P) (OAI.NumberTheory.Transcendence.Arith.Scl.Monomial.Proof.takeL (ec74239_2671_1_36 P) ec74239_2671_1_33 (ec74239_2671_1_148 P) (ec74239_2671_1_148 P) (OAI.NumberTheory.Transcendence.Arith.Scl.Monomial.Proof.left (ec74239_2671_1_148 P))))) (OAI.NumberTheory.Transcendence.Arith.Scl.Monomial.Proof.merge (ec74239_2671_1_146 P) (ec74239_2671_1_31 P C) (ec74239_2671_1_159 P) (ec74239_2671_1_79 P C) (ec74239_2671_1_171 P C) (OAI.NumberTheory.Transcendence.Arith.Scl.Monomial.Proof.merge (ec74239_2671_1_126 P) (ec74239_2671_1_36 P) (ec74239_2671_1_148 P) (ec74239_2671_1_76 P) (ec74239_2671_1_159 P) (ec74239_2671_1_127 P) (ec74239_2671_1_40 P) (OAI.NumberTheory.Transcendence.Arith.Scl.Monomial.Proof.takeR (ec74239_2671_1_36 P) (ec74239_2671_1_148 P) ec74239_2671_1_33 (ec74239_2671_1_148 P) (OAI.NumberTheory.Transcendence.Arith.Scl.Monomial.Proof.right (ec74239_2671_1_148 P)))) (ec74239_2671_1_45 P C) (OAI.NumberTheory.Transcendence.Arith.Scl.Monomial.Proof.takeR (ec74239_2671_1_31 P C) (ec74239_2671_1_159 P) ec74239_2671_1_33 (ec74239_2671_1_159 P) (OAI.NumberTheory.Transcendence.Arith.Scl.Monomial.Proof.right (ec74239_2671_1_159 P))))) (OAI.NumberTheory.Transcendence.Arith.Scl.Monomial.Proof.rfl' (ec74239_2671_1_147 P C)) (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.Scale.linear (ec74239_2671_1_126 P) (ec74239_2671_1_101 P) Bool.false (nat_lit 1) (nat_lit 0) (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.Scale.left ec74239_2671_1_33 (ec74239_2671_1_101 P) Bool.false (nat_lit 1) (nat_lit 1) OAI.NumberTheory.Transcendence.Arith.Scl.Rules.Scale.one))

theorem ec74239_2671_1_409 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (C : OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.Setup P) (x y : Real) (k l : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec74239_2671_1_406 P C) x k → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec74239_2671_1_406 P C) y l → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec74239_2671_1_406 P C) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.add x y) (Nat.add k l) :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (C : OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.Setup P) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.addP (ec74239_2671_1_406 P C)

theorem ec74239_2671_1_414 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (C : OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.Setup P) (x : Real) (k : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec74239_2671_1_406 P C) x k → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec74239_2671_1_406 P C) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg x)) k :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (C : OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.Setup P) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.negM (ec74239_2671_1_406 P C)

theorem ec74239_2671_1_415 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (C : OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.Setup P) (x y : Real) (k l : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec74239_2671_1_406 P C) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg x) k → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec74239_2671_1_406 P C) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg y) l → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec74239_2671_1_406 P C) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.add x y)) (Nat.add k l) :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (C : OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.Setup P) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.addM (ec74239_2671_1_406 P C)

theorem ec74239_2838_1_20 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (C : OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.Setup P), @LE.le.{0} Real Real.instLE (@OfNat.ofNat.{0} Real (nat_lit 0) (@Zero.toOfNat0.{0} Real Real.instZero)) (@Nat.cast.{0} Real Real.instNatCast (ec74239_2838_1_13 P C)) :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (C : OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.Setup P) ↦ (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.nat_rules (ec74239_2838_1_13 P C)).1

theorem ec74239_2838_1_21 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters), @LE.le.{0} Real Real.instLE (@OfNat.ofNat.{0} Real (nat_lit 0) (@Zero.toOfNat0.{0} Real Real.instZero)) (@Nat.cast.{0} Real Real.instNatCast (ec74239_2838_1_1 P)) :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) ↦ (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.nat_rules (ec74239_2838_1_1 P)).1

theorem ec74239_2838_1_28 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (n : Nat), @Eq.{1} Bool (Nat.ble (@OfNat.ofNat.{0} Nat (nat_lit 1) (instOfNatNat (nat_lit 1))) n) Bool.true → And (@LE.le.{0} Real Real.instLE (@OfNat.ofNat.{0} Real (nat_lit 0) (@Zero.toOfNat0.{0} Real Real.instZero)) (ec74239_2838_1_6 P) → @LE.le.{0} Real Real.instLE (@OfNat.ofNat.{0} Real (nat_lit 0) (@Zero.toOfNat0.{0} Real Real.instZero)) (@HPow.hPow.{0, 0, 0} Real Nat Real (@instHPow.{0, 0} Real Nat (@NPow.toPow.{0} Real (@Monoid.toNPow.{0} Real Real.instMonoid))) (ec74239_2838_1_6 P) n)) (And (@LT.lt.{0} Real Real.instLT (@OfNat.ofNat.{0} Real (nat_lit 0) (@Zero.toOfNat0.{0} Real Real.instZero)) (ec74239_2838_1_6 P) → @LT.lt.{0} Real Real.instLT (@OfNat.ofNat.{0} Real (nat_lit 0) (@Zero.toOfNat0.{0} Real Real.instZero)) (@HPow.hPow.{0, 0, 0} Real Nat Real (@instHPow.{0, 0} Real Nat (@NPow.toPow.{0} Real (@Monoid.toNPow.{0} Real Real.instMonoid))) (ec74239_2838_1_6 P) n)) (And (@Eq.{1} Real (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.false (@HPow.hPow.{0, 0, 0} Real Nat Real (@instHPow.{0, 0} Real Nat (@NPow.toPow.{0} Real (@Monoid.toNPow.{0} Real Real.instMonoid))) (ec74239_2838_1_6 P) n)) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale n (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.false (ec74239_2838_1_6 P)))) (@LE.le.{0} Real Real.instLE (@OfNat.ofNat.{0} Real (nat_lit 0) (@Zero.toOfNat0.{0} Real Real.instZero)) (ec74239_2838_1_6 P) → @LE.le.{0} Real Real.instLE (ec74239_2838_1_6 P) (@OfNat.ofNat.{0} Real (nat_lit 0) (@Zero.toOfNat0.{0} Real Real.instZero)) → @Eq.{1} Real (@HPow.hPow.{0, 0, 0} Real Nat Real (@instHPow.{0, 0} Real Nat (@NPow.toPow.{0} Real (@Monoid.toNPow.{0} Real Real.instMonoid))) (ec74239_2838_1_6 P) n) (@OfNat.ofNat.{0} Real (nat_lit 0) (@Zero.toOfNat0.{0} Real Real.instZero))))) :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Rules.npowLit Bool.false (ec74239_2838_1_6 P)

@[reducible] noncomputable def ec74239_2838_1_31 :
    Nat → Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.neg ec74239_2838_1_22

@[reducible] noncomputable def ec74239_2838_1_37 :
    Nat → Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.pos ec74239_2838_1_29

@[reducible] noncomputable def ec74239_2838_1_39 :
    Nat → Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.neg ec74239_2838_1_29

@[reducible] noncomputable def ec74239_2838_1_42 :
    Nat :=
  ec74239_2838_1_39 (nat_lit 1)

@[reducible] noncomputable def ec74239_2838_1_43 :
    Nat :=
  ec74239_2838_1_37 (nat_lit 1)

@[reducible] noncomputable def ec74239_2838_1_54 :
    Nat :=
  Nat.add (nat_lit 0) ec74239_2838_1_43

@[reducible] noncomputable def ec74239_2838_1_56 :
    Nat :=
  ec74239_2838_1_37 ec74239_2838_1_5

@[reducible] noncomputable def ec74239_2838_1_57 :
    Nat :=
  Nat.mul (nat_lit 1000000) ec74239_2838_1_42

@[reducible] noncomputable def ec74239_2838_1_63 :
    Nat :=
  Nat.mul (Nat.succ (nat_lit 999999)) ec74239_2838_1_54

theorem ec74239_2838_1_66 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters), And (@LT.lt.{0} Real Real.instLT (@OfNat.ofNat.{0} Real (nat_lit 0) (@Zero.toOfNat0.{0} Real Real.instZero)) (ec74239_2838_1_6 P) → @LT.lt.{0} Real Real.instLT (@OfNat.ofNat.{0} Real (nat_lit 0) (@Zero.toOfNat0.{0} Real Real.instZero)) (@HPow.hPow.{0, 0, 0} Real Nat Real (@instHPow.{0, 0} Real Nat (@NPow.toPow.{0} Real (@Monoid.toNPow.{0} Real Real.instMonoid))) (ec74239_2838_1_6 P) ec74239_2838_1_27)) (And (@Eq.{1} Real (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.false (@HPow.hPow.{0, 0, 0} Real Nat Real (@instHPow.{0, 0} Real Nat (@NPow.toPow.{0} Real (@Monoid.toNPow.{0} Real Real.instMonoid))) (ec74239_2838_1_6 P) ec74239_2838_1_27)) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale ec74239_2838_1_27 (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.false (ec74239_2838_1_6 P)))) (@LE.le.{0} Real Real.instLE (@OfNat.ofNat.{0} Real (nat_lit 0) (@Zero.toOfNat0.{0} Real Real.instZero)) (ec74239_2838_1_6 P) → @LE.le.{0} Real Real.instLE (ec74239_2838_1_6 P) (@OfNat.ofNat.{0} Real (nat_lit 0) (@Zero.toOfNat0.{0} Real Real.instZero)) → @Eq.{1} Real (@HPow.hPow.{0, 0, 0} Real Nat Real (@instHPow.{0, 0} Real Nat (@NPow.toPow.{0} Real (@Monoid.toNPow.{0} Real Real.instMonoid))) (ec74239_2838_1_6 P) ec74239_2838_1_27) (@OfNat.ofNat.{0} Real (nat_lit 0) (@Zero.toOfNat0.{0} Real Real.instZero)))) :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) ↦ (ec74239_2838_1_28 P ec74239_2838_1_27 (@Eq.refl.{1} Bool Bool.true)).2

@[reducible] noncomputable def ec74239_2838_1_70 :
    Nat :=
  Nat.add ec74239_2838_1_57 ec74239_2838_1_56

theorem ec74239_2838_1_82 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters), And (@LT.lt.{0} Real Real.instLT (@OfNat.ofNat.{0} Real (nat_lit 0) (@Zero.toOfNat0.{0} Real Real.instZero)) (Real.exp (ec74239_2838_1_76 P))) (@Eq.{1} Real (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.false (Real.exp (ec74239_2838_1_76 P))) (ec74239_2838_1_76 P)) :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Rules.exp_false (ec74239_2838_1_76 P)

theorem ec74239_2838_1_87 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters), And (@Eq.{1} Real (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.false (@Inv.inv.{0} Real Real.instInv (ec74239_2838_1_77 P))) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.false (ec74239_2838_1_77 P)))) (And (@LT.lt.{0} Real Real.instLT (@OfNat.ofNat.{0} Real (nat_lit 0) (@Zero.toOfNat0.{0} Real Real.instZero)) (ec74239_2838_1_77 P) → @LT.lt.{0} Real Real.instLT (@OfNat.ofNat.{0} Real (nat_lit 0) (@Zero.toOfNat0.{0} Real Real.instZero)) (@Inv.inv.{0} Real Real.instInv (ec74239_2838_1_77 P))) (And (@LT.lt.{0} Real Real.instLT (ec74239_2838_1_77 P) (@OfNat.ofNat.{0} Real (nat_lit 0) (@Zero.toOfNat0.{0} Real Real.instZero)) → @LT.lt.{0} Real Real.instLT (@Inv.inv.{0} Real Real.instInv (ec74239_2838_1_77 P)) (@OfNat.ofNat.{0} Real (nat_lit 0) (@Zero.toOfNat0.{0} Real Real.instZero))) (And (@LE.le.{0} Real Real.instLE (@OfNat.ofNat.{0} Real (nat_lit 0) (@Zero.toOfNat0.{0} Real Real.instZero)) (ec74239_2838_1_77 P) → @LE.le.{0} Real Real.instLE (@OfNat.ofNat.{0} Real (nat_lit 0) (@Zero.toOfNat0.{0} Real Real.instZero)) (@Inv.inv.{0} Real Real.instInv (ec74239_2838_1_77 P))) (@LE.le.{0} Real Real.instLE (ec74239_2838_1_77 P) (@OfNat.ofNat.{0} Real (nat_lit 0) (@Zero.toOfNat0.{0} Real Real.instZero)) → @LE.le.{0} Real Real.instLE (@Inv.inv.{0} Real Real.instInv (ec74239_2838_1_77 P)) (@OfNat.ofNat.{0} Real (nat_lit 0) (@Zero.toOfNat0.{0} Real Real.instZero)))))) :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Rules.inv_rules Bool.false (ec74239_2838_1_77 P)

theorem ec74239_2838_1_101 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (C : OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.Setup P), And (@LE.le.{0} Real Real.instLE (@OfNat.ofNat.{0} Real (nat_lit 0) (@Zero.toOfNat0.{0} Real Real.instZero)) (ec74239_2838_1_79 P) → @LE.le.{0} Real Real.instLE (@OfNat.ofNat.{0} Real (nat_lit 0) (@Zero.toOfNat0.{0} Real Real.instZero)) (ec74239_2838_1_30 P C) → @LE.le.{0} Real Real.instLE (@OfNat.ofNat.{0} Real (nat_lit 0) (@Zero.toOfNat0.{0} Real Real.instZero)) (@HMul.hMul.{0, 0, 0} Real Real Real (@instHMul.{0} Real Real.instMul) (ec74239_2838_1_79 P) (ec74239_2838_1_30 P C))) (And (@LE.le.{0} Real Real.instLE (@OfNat.ofNat.{0} Real (nat_lit 0) (@Zero.toOfNat0.{0} Real Real.instZero)) (ec74239_2838_1_79 P) → @LE.le.{0} Real Real.instLE (ec74239_2838_1_30 P C) (@OfNat.ofNat.{0} Real (nat_lit 0) (@Zero.toOfNat0.{0} Real Real.instZero)) → @LE.le.{0} Real Real.instLE (@HMul.hMul.{0, 0, 0} Real Real Real (@instHMul.{0} Real Real.instMul) (ec74239_2838_1_79 P) (ec74239_2838_1_30 P C)) (@OfNat.ofNat.{0} Real (nat_lit 0) (@Zero.toOfNat0.{0} Real Real.instZero))) (And (@LE.le.{0} Real Real.instLE (ec74239_2838_1_79 P) (@OfNat.ofNat.{0} Real (nat_lit 0) (@Zero.toOfNat0.{0} Real Real.instZero)) → @LE.le.{0} Real Real.instLE (@OfNat.ofNat.{0} Real (nat_lit 0) (@Zero.toOfNat0.{0} Real Real.instZero)) (ec74239_2838_1_30 P C) → @LE.le.{0} Real Real.instLE (@HMul.hMul.{0, 0, 0} Real Real Real (@instHMul.{0} Real Real.instMul) (ec74239_2838_1_79 P) (ec74239_2838_1_30 P C)) (@OfNat.ofNat.{0} Real (nat_lit 0) (@Zero.toOfNat0.{0} Real Real.instZero))) (And (@LE.le.{0} Real Real.instLE (ec74239_2838_1_79 P) (@OfNat.ofNat.{0} Real (nat_lit 0) (@Zero.toOfNat0.{0} Real Real.instZero)) → @LE.le.{0} Real Real.instLE (ec74239_2838_1_30 P C) (@OfNat.ofNat.{0} Real (nat_lit 0) (@Zero.toOfNat0.{0} Real Real.instZero)) → @LE.le.{0} Real Real.instLE (@OfNat.ofNat.{0} Real (nat_lit 0) (@Zero.toOfNat0.{0} Real Real.instZero)) (@HMul.hMul.{0, 0, 0} Real Real Real (@instHMul.{0} Real Real.instMul) (ec74239_2838_1_79 P) (ec74239_2838_1_30 P C))) (And (@LE.le.{0} Real Real.instLE (@OfNat.ofNat.{0} Real (nat_lit 0) (@Zero.toOfNat0.{0} Real Real.instZero)) (ec74239_2838_1_79 P) → @LE.le.{0} Real Real.instLE (ec74239_2838_1_79 P) (@OfNat.ofNat.{0} Real (nat_lit 0) (@Zero.toOfNat0.{0} Real Real.instZero)) → @Eq.{1} Real (@HMul.hMul.{0, 0, 0} Real Real Real (@instHMul.{0} Real Real.instMul) (ec74239_2838_1_79 P) (ec74239_2838_1_30 P C)) (@OfNat.ofNat.{0} Real (nat_lit 0) (@Zero.toOfNat0.{0} Real Real.instZero))) (And (@LE.le.{0} Real Real.instLE (@OfNat.ofNat.{0} Real (nat_lit 0) (@Zero.toOfNat0.{0} Real Real.instZero)) (ec74239_2838_1_30 P C) → @LE.le.{0} Real Real.instLE (ec74239_2838_1_30 P C) (@OfNat.ofNat.{0} Real (nat_lit 0) (@Zero.toOfNat0.{0} Real Real.instZero)) → @Eq.{1} Real (@HMul.hMul.{0, 0, 0} Real Real Real (@instHMul.{0} Real Real.instMul) (ec74239_2838_1_79 P) (ec74239_2838_1_30 P C)) (@OfNat.ofNat.{0} Real (nat_lit 0) (@Zero.toOfNat0.{0} Real Real.instZero))) (And (@LT.lt.{0} Real Real.instLT (@OfNat.ofNat.{0} Real (nat_lit 0) (@Zero.toOfNat0.{0} Real Real.instZero)) (@HMul.hMul.{0, 0, 0} Real Real Real (@instHMul.{0} Real Real.instMul) (ec74239_2838_1_79 P) (ec74239_2838_1_30 P C)) → @Eq.{1} Real (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.false (@HMul.hMul.{0, 0, 0} Real Real Real (@instHMul.{0} Real Real.instMul) (ec74239_2838_1_79 P) (ec74239_2838_1_30 P C))) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.add (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.false (ec74239_2838_1_79 P)) (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.false (ec74239_2838_1_30 P C)))) (@LT.lt.{0} Real Real.instLT (@HMul.hMul.{0, 0, 0} Real Real Real (@instHMul.{0} Real Real.instMul) (ec74239_2838_1_79 P) (ec74239_2838_1_30 P C)) (@OfNat.ofNat.{0} Real (nat_lit 0) (@Zero.toOfNat0.{0} Real Real.instZero)) → @Eq.{1} Real (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.false (@HMul.hMul.{0, 0, 0} Real Real Real (@instHMul.{0} Real Real.instMul) (ec74239_2838_1_79 P) (ec74239_2838_1_30 P C))) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.add (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.false (ec74239_2838_1_79 P)) (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.false (ec74239_2838_1_30 P C)))))))))) :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (C : OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.Setup P) ↦ (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.mul_rules Bool.false (ec74239_2838_1_79 P) (ec74239_2838_1_30 P C)).2.2.2.2

theorem ec74239_2838_1_103 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters), And (@LT.lt.{0} Real Real.instLT (@OfNat.ofNat.{0} Real (nat_lit 0) (@Zero.toOfNat0.{0} Real Real.instZero)) (Real.exp (ec74239_2838_1_100 P))) (@Eq.{1} Real (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.false (Real.exp (ec74239_2838_1_100 P))) (ec74239_2838_1_100 P)) :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Rules.exp_false (ec74239_2838_1_100 P)

theorem ec74239_2838_1_117 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (C : OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.Setup P), And (@LT.lt.{0} Real Real.instLT (@OfNat.ofNat.{0} Real (nat_lit 0) (@Zero.toOfNat0.{0} Real Real.instZero)) (ec74239_2838_1_104 P) → @LT.lt.{0} Real Real.instLT (@OfNat.ofNat.{0} Real (nat_lit 0) (@Zero.toOfNat0.{0} Real Real.instZero)) (ec74239_2838_1_38 P C) → @LT.lt.{0} Real Real.instLT (@OfNat.ofNat.{0} Real (nat_lit 0) (@Zero.toOfNat0.{0} Real Real.instZero)) (@HMul.hMul.{0, 0, 0} Real Real Real (@instHMul.{0} Real Real.instMul) (ec74239_2838_1_104 P) (ec74239_2838_1_38 P C))) (And (@LT.lt.{0} Real Real.instLT (@OfNat.ofNat.{0} Real (nat_lit 0) (@Zero.toOfNat0.{0} Real Real.instZero)) (ec74239_2838_1_104 P) → @LT.lt.{0} Real Real.instLT (ec74239_2838_1_38 P C) (@OfNat.ofNat.{0} Real (nat_lit 0) (@Zero.toOfNat0.{0} Real Real.instZero)) → @LT.lt.{0} Real Real.instLT (@HMul.hMul.{0, 0, 0} Real Real Real (@instHMul.{0} Real Real.instMul) (ec74239_2838_1_104 P) (ec74239_2838_1_38 P C)) (@OfNat.ofNat.{0} Real (nat_lit 0) (@Zero.toOfNat0.{0} Real Real.instZero))) (And (@LT.lt.{0} Real Real.instLT (ec74239_2838_1_104 P) (@OfNat.ofNat.{0} Real (nat_lit 0) (@Zero.toOfNat0.{0} Real Real.instZero)) → @LT.lt.{0} Real Real.instLT (@OfNat.ofNat.{0} Real (nat_lit 0) (@Zero.toOfNat0.{0} Real Real.instZero)) (ec74239_2838_1_38 P C) → @LT.lt.{0} Real Real.instLT (@HMul.hMul.{0, 0, 0} Real Real Real (@instHMul.{0} Real Real.instMul) (ec74239_2838_1_104 P) (ec74239_2838_1_38 P C)) (@OfNat.ofNat.{0} Real (nat_lit 0) (@Zero.toOfNat0.{0} Real Real.instZero))) (And (@LT.lt.{0} Real Real.instLT (ec74239_2838_1_104 P) (@OfNat.ofNat.{0} Real (nat_lit 0) (@Zero.toOfNat0.{0} Real Real.instZero)) → @LT.lt.{0} Real Real.instLT (ec74239_2838_1_38 P C) (@OfNat.ofNat.{0} Real (nat_lit 0) (@Zero.toOfNat0.{0} Real Real.instZero)) → @LT.lt.{0} Real Real.instLT (@OfNat.ofNat.{0} Real (nat_lit 0) (@Zero.toOfNat0.{0} Real Real.instZero)) (@HMul.hMul.{0, 0, 0} Real Real Real (@instHMul.{0} Real Real.instMul) (ec74239_2838_1_104 P) (ec74239_2838_1_38 P C))) (And (@LE.le.{0} Real Real.instLE (@OfNat.ofNat.{0} Real (nat_lit 0) (@Zero.toOfNat0.{0} Real Real.instZero)) (ec74239_2838_1_104 P) → @LE.le.{0} Real Real.instLE (@OfNat.ofNat.{0} Real (nat_lit 0) (@Zero.toOfNat0.{0} Real Real.instZero)) (ec74239_2838_1_38 P C) → @LE.le.{0} Real Real.instLE (@OfNat.ofNat.{0} Real (nat_lit 0) (@Zero.toOfNat0.{0} Real Real.instZero)) (@HMul.hMul.{0, 0, 0} Real Real Real (@instHMul.{0} Real Real.instMul) (ec74239_2838_1_104 P) (ec74239_2838_1_38 P C))) (And (@LE.le.{0} Real Real.instLE (@OfNat.ofNat.{0} Real (nat_lit 0) (@Zero.toOfNat0.{0} Real Real.instZero)) (ec74239_2838_1_104 P) → @LE.le.{0} Real Real.instLE (ec74239_2838_1_38 P C) (@OfNat.ofNat.{0} Real (nat_lit 0) (@Zero.toOfNat0.{0} Real Real.instZero)) → @LE.le.{0} Real Real.instLE (@HMul.hMul.{0, 0, 0} Real Real Real (@instHMul.{0} Real Real.instMul) (ec74239_2838_1_104 P) (ec74239_2838_1_38 P C)) (@OfNat.ofNat.{0} Real (nat_lit 0) (@Zero.toOfNat0.{0} Real Real.instZero))) (And (@LE.le.{0} Real Real.instLE (ec74239_2838_1_104 P) (@OfNat.ofNat.{0} Real (nat_lit 0) (@Zero.toOfNat0.{0} Real Real.instZero)) → @LE.le.{0} Real Real.instLE (@OfNat.ofNat.{0} Real (nat_lit 0) (@Zero.toOfNat0.{0} Real Real.instZero)) (ec74239_2838_1_38 P C) → @LE.le.{0} Real Real.instLE (@HMul.hMul.{0, 0, 0} Real Real Real (@instHMul.{0} Real Real.instMul) (ec74239_2838_1_104 P) (ec74239_2838_1_38 P C)) (@OfNat.ofNat.{0} Real (nat_lit 0) (@Zero.toOfNat0.{0} Real Real.instZero))) (And (@LE.le.{0} Real Real.instLE (ec74239_2838_1_104 P) (@OfNat.ofNat.{0} Real (nat_lit 0) (@Zero.toOfNat0.{0} Real Real.instZero)) → @LE.le.{0} Real Real.instLE (ec74239_2838_1_38 P C) (@OfNat.ofNat.{0} Real (nat_lit 0) (@Zero.toOfNat0.{0} Real Real.instZero)) → @LE.le.{0} Real Real.instLE (@OfNat.ofNat.{0} Real (nat_lit 0) (@Zero.toOfNat0.{0} Real Real.instZero)) (@HMul.hMul.{0, 0, 0} Real Real Real (@instHMul.{0} Real Real.instMul) (ec74239_2838_1_104 P) (ec74239_2838_1_38 P C))) (And (@LE.le.{0} Real Real.instLE (@OfNat.ofNat.{0} Real (nat_lit 0) (@Zero.toOfNat0.{0} Real Real.instZero)) (ec74239_2838_1_104 P) → @LE.le.{0} Real Real.instLE (ec74239_2838_1_104 P) (@OfNat.ofNat.{0} Real (nat_lit 0) (@Zero.toOfNat0.{0} Real Real.instZero)) → @Eq.{1} Real (@HMul.hMul.{0, 0, 0} Real Real Real (@instHMul.{0} Real Real.instMul) (ec74239_2838_1_104 P) (ec74239_2838_1_38 P C)) (@OfNat.ofNat.{0} Real (nat_lit 0) (@Zero.toOfNat0.{0} Real Real.instZero))) (And (@LE.le.{0} Real Real.instLE (@OfNat.ofNat.{0} Real (nat_lit 0) (@Zero.toOfNat0.{0} Real Real.instZero)) (ec74239_2838_1_38 P C) → @LE.le.{0} Real Real.instLE (ec74239_2838_1_38 P C) (@OfNat.ofNat.{0} Real (nat_lit 0) (@Zero.toOfNat0.{0} Real Real.instZero)) → @Eq.{1} Real (@HMul.hMul.{0, 0, 0} Real Real Real (@instHMul.{0} Real Real.instMul) (ec74239_2838_1_104 P) (ec74239_2838_1_38 P C)) (@OfNat.ofNat.{0} Real (nat_lit 0) (@Zero.toOfNat0.{0} Real Real.instZero))) (And (@LT.lt.{0} Real Real.instLT (@OfNat.ofNat.{0} Real (nat_lit 0) (@Zero.toOfNat0.{0} Real Real.instZero)) (@HMul.hMul.{0, 0, 0} Real Real Real (@instHMul.{0} Real Real.instMul) (ec74239_2838_1_104 P) (ec74239_2838_1_38 P C)) → @Eq.{1} Real (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.false (@HMul.hMul.{0, 0, 0} Real Real Real (@instHMul.{0} Real Real.instMul) (ec74239_2838_1_104 P) (ec74239_2838_1_38 P C))) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.add (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.false (ec74239_2838_1_104 P)) (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.false (ec74239_2838_1_38 P C)))) (@LT.lt.{0} Real Real.instLT (@HMul.hMul.{0, 0, 0} Real Real Real (@instHMul.{0} Real Real.instMul) (ec74239_2838_1_104 P) (ec74239_2838_1_38 P C)) (@OfNat.ofNat.{0} Real (nat_lit 0) (@Zero.toOfNat0.{0} Real Real.instZero)) → @Eq.{1} Real (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.false (@HMul.hMul.{0, 0, 0} Real Real Real (@instHMul.{0} Real Real.instMul) (ec74239_2838_1_104 P) (ec74239_2838_1_38 P C))) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.add (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.false (ec74239_2838_1_104 P)) (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.false (ec74239_2838_1_38 P C)))))))))))))) :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (C : OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.Setup P) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Rules.mul_rules Bool.false (ec74239_2838_1_104 P) (ec74239_2838_1_38 P C)

theorem ec74239_2838_1_121 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (C : OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.Setup P), And (@LE.le.{0} Real Real.instLE (ec74239_2838_1_108 P C) ec74239_2838_1_36 → @Eq.{1} Real (@Max.max.{0} Real Real.instMax (ec74239_2838_1_108 P C) ec74239_2838_1_36) ec74239_2838_1_36) (@LE.le.{0} Real Real.instLE ec74239_2838_1_36 (ec74239_2838_1_108 P C) → @Eq.{1} Real (@Max.max.{0} Real Real.instMax (ec74239_2838_1_108 P C) ec74239_2838_1_36) (ec74239_2838_1_108 P C)) :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (C : OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.Setup P) ↦ (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.max_rules (ec74239_2838_1_108 P C) ec74239_2838_1_36).2.2

theorem ec74239_2838_1_122 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (C : OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.Setup P), And (@LE.le.{0} Real Real.instLE (@OfNat.ofNat.{0} Real (nat_lit 0) (@Zero.toOfNat0.{0} Real Real.instZero)) (ec74239_2838_1_104 P) → @LE.le.{0} Real Real.instLE (@OfNat.ofNat.{0} Real (nat_lit 0) (@Zero.toOfNat0.{0} Real Real.instZero)) (ec74239_2838_1_38 P C) → @LE.le.{0} Real Real.instLE (@OfNat.ofNat.{0} Real (nat_lit 0) (@Zero.toOfNat0.{0} Real Real.instZero)) (@HMul.hMul.{0, 0, 0} Real Real Real (@instHMul.{0} Real Real.instMul) (ec74239_2838_1_104 P) (ec74239_2838_1_38 P C))) (And (@LE.le.{0} Real Real.instLE (@OfNat.ofNat.{0} Real (nat_lit 0) (@Zero.toOfNat0.{0} Real Real.instZero)) (ec74239_2838_1_104 P) → @LE.le.{0} Real Real.instLE (ec74239_2838_1_38 P C) (@OfNat.ofNat.{0} Real (nat_lit 0) (@Zero.toOfNat0.{0} Real Real.instZero)) → @LE.le.{0} Real Real.instLE (@HMul.hMul.{0, 0, 0} Real Real Real (@instHMul.{0} Real Real.instMul) (ec74239_2838_1_104 P) (ec74239_2838_1_38 P C)) (@OfNat.ofNat.{0} Real (nat_lit 0) (@Zero.toOfNat0.{0} Real Real.instZero))) (And (@LE.le.{0} Real Real.instLE (ec74239_2838_1_104 P) (@OfNat.ofNat.{0} Real (nat_lit 0) (@Zero.toOfNat0.{0} Real Real.instZero)) → @LE.le.{0} Real Real.instLE (@OfNat.ofNat.{0} Real (nat_lit 0) (@Zero.toOfNat0.{0} Real Real.instZero)) (ec74239_2838_1_38 P C) → @LE.le.{0} Real Real.instLE (@HMul.hMul.{0, 0, 0} Real Real Real (@instHMul.{0} Real Real.instMul) (ec74239_2838_1_104 P) (ec74239_2838_1_38 P C)) (@OfNat.ofNat.{0} Real (nat_lit 0) (@Zero.toOfNat0.{0} Real Real.instZero))) (And (@LE.le.{0} Real Real.instLE (ec74239_2838_1_104 P) (@OfNat.ofNat.{0} Real (nat_lit 0) (@Zero.toOfNat0.{0} Real Real.instZero)) → @LE.le.{0} Real Real.instLE (ec74239_2838_1_38 P C) (@OfNat.ofNat.{0} Real (nat_lit 0) (@Zero.toOfNat0.{0} Real Real.instZero)) → @LE.le.{0} Real Real.instLE (@OfNat.ofNat.{0} Real (nat_lit 0) (@Zero.toOfNat0.{0} Real Real.instZero)) (@HMul.hMul.{0, 0, 0} Real Real Real (@instHMul.{0} Real Real.instMul) (ec74239_2838_1_104 P) (ec74239_2838_1_38 P C))) (And (@LE.le.{0} Real Real.instLE (@OfNat.ofNat.{0} Real (nat_lit 0) (@Zero.toOfNat0.{0} Real Real.instZero)) (ec74239_2838_1_104 P) → @LE.le.{0} Real Real.instLE (ec74239_2838_1_104 P) (@OfNat.ofNat.{0} Real (nat_lit 0) (@Zero.toOfNat0.{0} Real Real.instZero)) → @Eq.{1} Real (@HMul.hMul.{0, 0, 0} Real Real Real (@instHMul.{0} Real Real.instMul) (ec74239_2838_1_104 P) (ec74239_2838_1_38 P C)) (@OfNat.ofNat.{0} Real (nat_lit 0) (@Zero.toOfNat0.{0} Real Real.instZero))) (And (@LE.le.{0} Real Real.instLE (@OfNat.ofNat.{0} Real (nat_lit 0) (@Zero.toOfNat0.{0} Real Real.instZero)) (ec74239_2838_1_38 P C) → @LE.le.{0} Real Real.instLE (ec74239_2838_1_38 P C) (@OfNat.ofNat.{0} Real (nat_lit 0) (@Zero.toOfNat0.{0} Real Real.instZero)) → @Eq.{1} Real (@HMul.hMul.{0, 0, 0} Real Real Real (@instHMul.{0} Real Real.instMul) (ec74239_2838_1_104 P) (ec74239_2838_1_38 P C)) (@OfNat.ofNat.{0} Real (nat_lit 0) (@Zero.toOfNat0.{0} Real Real.instZero))) (And (@LT.lt.{0} Real Real.instLT (@OfNat.ofNat.{0} Real (nat_lit 0) (@Zero.toOfNat0.{0} Real Real.instZero)) (@HMul.hMul.{0, 0, 0} Real Real Real (@instHMul.{0} Real Real.instMul) (ec74239_2838_1_104 P) (ec74239_2838_1_38 P C)) → @Eq.{1} Real (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.false (@HMul.hMul.{0, 0, 0} Real Real Real (@instHMul.{0} Real Real.instMul) (ec74239_2838_1_104 P) (ec74239_2838_1_38 P C))) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.add (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.false (ec74239_2838_1_104 P)) (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.false (ec74239_2838_1_38 P C)))) (@LT.lt.{0} Real Real.instLT (@HMul.hMul.{0, 0, 0} Real Real Real (@instHMul.{0} Real Real.instMul) (ec74239_2838_1_104 P) (ec74239_2838_1_38 P C)) (@OfNat.ofNat.{0} Real (nat_lit 0) (@Zero.toOfNat0.{0} Real Real.instZero)) → @Eq.{1} Real (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.false (@HMul.hMul.{0, 0, 0} Real Real Real (@instHMul.{0} Real Real.instMul) (ec74239_2838_1_104 P) (ec74239_2838_1_38 P C))) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.add (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.false (ec74239_2838_1_104 P)) (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.false (ec74239_2838_1_38 P C)))))))))) :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (C : OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.Setup P) ↦ (ec74239_2838_1_117 P C).2.2.2.2

theorem ec74239_2838_1_125 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters), @LE.le.{0} Real Real.instLE OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.zero (ec74239_2838_1_79 P) :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.weaken OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.zero (ec74239_2838_1_79 P) (ec74239_2838_1_82 P).1

theorem ec74239_2838_1_134 :
    ∀ (d : Nat) (x : Real) (t : OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 4000004) d), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 4000004) ec74239_2838_1_29 ec74239_2838_1_119 (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 4000004) d) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 4000004) d x t) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 4000004) ec74239_2838_1_29 ec74239_2838_1_119) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg x) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.neg ec74239_2838_1_29 d) :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.atomM (nat_lit 4000004) ec74239_2838_1_29 ec74239_2838_1_119

theorem ec74239_2838_1_135 :
    ∀ (d : Nat) (x : Real) (t : OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 4000004) d), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 4000004) ec74239_2838_1_29 ec74239_2838_1_119 (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 4000004) d) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 4000004) d x t) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 4000004) ec74239_2838_1_29 ec74239_2838_1_119) x (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.pos ec74239_2838_1_29 d) :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.atomP (nat_lit 4000004) ec74239_2838_1_29 ec74239_2838_1_119

theorem ec74239_2838_1_136 :
    @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 4000004) ec74239_2838_1_29 ec74239_2838_1_119 ec74239_2838_1_29 ec74239_2838_1_119 :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.full (nat_lit 4000004) ec74239_2838_1_29 ec74239_2838_1_119

theorem ec74239_2838_1_144 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters), OAI.NumberTheory.Transcendence.Arith.Scl.Rules.Scale (@HMul.hMul.{0, 0, 0} Real Real Real (@instHMul.{0} Real Real.instMul) ec74239_2838_1_71 (ec74239_2838_1_109 P)) (ec74239_2838_1_109 P) Bool.false (nat_lit 2) (nat_lit 1) :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Rules.Scale.left ec74239_2838_1_71 (ec74239_2838_1_109 P) Bool.false (nat_lit 2) (nat_lit 1) (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.Scale.nat (nat_lit 2))

@[reducible] noncomputable def ec74239_2838_1_148 :
    Nat → Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.pos ec74239_2838_1_145

@[reducible] noncomputable def ec74239_2838_1_149 :
    Nat → Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.neg ec74239_2838_1_145

@[reducible] noncomputable def ec74239_2838_1_150 :
    Nat :=
  ec74239_2838_1_149 (nat_lit 1)

@[reducible] noncomputable def ec74239_2838_1_152 :
    Nat :=
  ec74239_2838_1_148 (nat_lit 1)

@[reducible] noncomputable def ec74239_2838_1_153 :
    Nat :=
  ec74239_2838_1_148 ec74239_2838_1_10

@[reducible] noncomputable def ec74239_2838_1_154 :
    Nat :=
  Nat.add (nat_lit 0) ec74239_2838_1_152

@[reducible] noncomputable def ec74239_2838_1_155 :
    Nat :=
  ec74239_2838_1_149 ec74239_2838_1_10

@[reducible] noncomputable def ec74239_2838_1_156 :
    Nat :=
  Nat.mul (nat_lit 69) ec74239_2838_1_150

@[reducible] noncomputable def ec74239_2838_1_157 :
    Nat :=
  Nat.mul (nat_lit 1048576) ec74239_2838_1_152

@[reducible] noncomputable def ec74239_2838_1_158 :
    Nat :=
  ec74239_2838_1_148 ec74239_2838_1_25

@[reducible] noncomputable def ec74239_2838_1_159 :
    Nat :=
  ec74239_2838_1_149 ec74239_2838_1_25

@[reducible] noncomputable def ec74239_2838_1_160 :
    Nat :=
  Nat.mul (Nat.succ (nat_lit 441067996315903)) ec74239_2838_1_154

@[reducible] noncomputable def ec74239_2838_1_161 :
    Nat :=
  Nat.mul (nat_lit 100) ec74239_2838_1_158

@[reducible] noncomputable def ec74239_2838_1_162 :
    Nat :=
  ec74239_2838_1_149 ec74239_2838_1_41

@[reducible] noncomputable def ec74239_2838_1_163 :
    Nat :=
  ec74239_2838_1_148 ec74239_2838_1_41

@[reducible] noncomputable def ec74239_2838_1_164 :
    Nat :=
  Nat.mul (nat_lit 594) ec74239_2838_1_159

theorem ec74239_2838_1_165 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters), And (@LE.le.{0} Real Real.instLE (@OfNat.ofNat.{0} Real (nat_lit 0) (@Zero.toOfNat0.{0} Real Real.instZero)) (ec74239_2838_1_147 P) → @LE.le.{0} Real Real.instLE (@OfNat.ofNat.{0} Real (nat_lit 0) (@Zero.toOfNat0.{0} Real Real.instZero)) (ec74239_2838_1_32 P) → @LE.le.{0} Real Real.instLE (@OfNat.ofNat.{0} Real (nat_lit 0) (@Zero.toOfNat0.{0} Real Real.instZero)) (@HMul.hMul.{0, 0, 0} Real Real Real (@instHMul.{0} Real Real.instMul) (ec74239_2838_1_147 P) (ec74239_2838_1_32 P))) (And (@LE.le.{0} Real Real.instLE (@OfNat.ofNat.{0} Real (nat_lit 0) (@Zero.toOfNat0.{0} Real Real.instZero)) (ec74239_2838_1_147 P) → @LE.le.{0} Real Real.instLE (ec74239_2838_1_32 P) (@OfNat.ofNat.{0} Real (nat_lit 0) (@Zero.toOfNat0.{0} Real Real.instZero)) → @LE.le.{0} Real Real.instLE (@HMul.hMul.{0, 0, 0} Real Real Real (@instHMul.{0} Real Real.instMul) (ec74239_2838_1_147 P) (ec74239_2838_1_32 P)) (@OfNat.ofNat.{0} Real (nat_lit 0) (@Zero.toOfNat0.{0} Real Real.instZero))) (And (@LE.le.{0} Real Real.instLE (ec74239_2838_1_147 P) (@OfNat.ofNat.{0} Real (nat_lit 0) (@Zero.toOfNat0.{0} Real Real.instZero)) → @LE.le.{0} Real Real.instLE (@OfNat.ofNat.{0} Real (nat_lit 0) (@Zero.toOfNat0.{0} Real Real.instZero)) (ec74239_2838_1_32 P) → @LE.le.{0} Real Real.instLE (@HMul.hMul.{0, 0, 0} Real Real Real (@instHMul.{0} Real Real.instMul) (ec74239_2838_1_147 P) (ec74239_2838_1_32 P)) (@OfNat.ofNat.{0} Real (nat_lit 0) (@Zero.toOfNat0.{0} Real Real.instZero))) (And (@LE.le.{0} Real Real.instLE (ec74239_2838_1_147 P) (@OfNat.ofNat.{0} Real (nat_lit 0) (@Zero.toOfNat0.{0} Real Real.instZero)) → @LE.le.{0} Real Real.instLE (ec74239_2838_1_32 P) (@OfNat.ofNat.{0} Real (nat_lit 0) (@Zero.toOfNat0.{0} Real Real.instZero)) → @LE.le.{0} Real Real.instLE (@OfNat.ofNat.{0} Real (nat_lit 0) (@Zero.toOfNat0.{0} Real Real.instZero)) (@HMul.hMul.{0, 0, 0} Real Real Real (@instHMul.{0} Real Real.instMul) (ec74239_2838_1_147 P) (ec74239_2838_1_32 P))) (And (@LE.le.{0} Real Real.instLE (@OfNat.ofNat.{0} Real (nat_lit 0) (@Zero.toOfNat0.{0} Real Real.instZero)) (ec74239_2838_1_147 P) → @LE.le.{0} Real Real.instLE (ec74239_2838_1_147 P) (@OfNat.ofNat.{0} Real (nat_lit 0) (@Zero.toOfNat0.{0} Real Real.instZero)) → @Eq.{1} Real (@HMul.hMul.{0, 0, 0} Real Real Real (@instHMul.{0} Real Real.instMul) (ec74239_2838_1_147 P) (ec74239_2838_1_32 P)) (@OfNat.ofNat.{0} Real (nat_lit 0) (@Zero.toOfNat0.{0} Real Real.instZero))) (And (@LE.le.{0} Real Real.instLE (@OfNat.ofNat.{0} Real (nat_lit 0) (@Zero.toOfNat0.{0} Real Real.instZero)) (ec74239_2838_1_32 P) → @LE.le.{0} Real Real.instLE (ec74239_2838_1_32 P) (@OfNat.ofNat.{0} Real (nat_lit 0) (@Zero.toOfNat0.{0} Real Real.instZero)) → @Eq.{1} Real (@HMul.hMul.{0, 0, 0} Real Real Real (@instHMul.{0} Real Real.instMul) (ec74239_2838_1_147 P) (ec74239_2838_1_32 P)) (@OfNat.ofNat.{0} Real (nat_lit 0) (@Zero.toOfNat0.{0} Real Real.instZero))) (And (@LT.lt.{0} Real Real.instLT (@OfNat.ofNat.{0} Real (nat_lit 0) (@Zero.toOfNat0.{0} Real Real.instZero)) (@HMul.hMul.{0, 0, 0} Real Real Real (@instHMul.{0} Real Real.instMul) (ec74239_2838_1_147 P) (ec74239_2838_1_32 P)) → @Eq.{1} Real (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.false (@HMul.hMul.{0, 0, 0} Real Real Real (@instHMul.{0} Real Real.instMul) (ec74239_2838_1_147 P) (ec74239_2838_1_32 P))) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.add (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.false (ec74239_2838_1_147 P)) (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.false (ec74239_2838_1_32 P)))) (@LT.lt.{0} Real Real.instLT (@HMul.hMul.{0, 0, 0} Real Real Real (@instHMul.{0} Real Real.instMul) (ec74239_2838_1_147 P) (ec74239_2838_1_32 P)) (@OfNat.ofNat.{0} Real (nat_lit 0) (@Zero.toOfNat0.{0} Real Real.instZero)) → @Eq.{1} Real (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.false (@HMul.hMul.{0, 0, 0} Real Real Real (@instHMul.{0} Real Real.instMul) (ec74239_2838_1_147 P) (ec74239_2838_1_32 P))) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.add (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.false (ec74239_2838_1_147 P)) (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.false (ec74239_2838_1_32 P)))))))))) :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) ↦ (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.mul_rules Bool.false (ec74239_2838_1_147 P) (ec74239_2838_1_32 P)).2.2.2.2

@[reducible] noncomputable def ec74239_2838_1_166 :
    Nat :=
  ec74239_2838_1_148 ec74239_2838_1_53

@[reducible] noncomputable def ec74239_2838_1_167 :
    Nat :=
  ec74239_2838_1_149 ec74239_2838_1_53

@[reducible] noncomputable def ec74239_2838_1_168 :
    Nat :=
  ec74239_2838_1_149 ec74239_2838_1_61

@[reducible] noncomputable def ec74239_2838_1_169 :
    Nat :=
  ec74239_2838_1_148 ec74239_2838_1_61

@[reducible] noncomputable def ec74239_2838_1_171 :
    Nat :=
  ec74239_2838_1_149 ec74239_2838_1_65

@[reducible] noncomputable def ec74239_2838_1_172 :
    Nat :=
  Nat.mul (nat_lit 10) ec74239_2838_1_168

@[reducible] noncomputable def ec74239_2838_1_173 :
    Nat :=
  Nat.mul (nat_lit 9) ec74239_2838_1_169

@[reducible] noncomputable def ec74239_2838_1_174 :
    Nat :=
  ec74239_2838_1_148 ec74239_2838_1_65

@[reducible] noncomputable def ec74239_2838_1_176 :
    Nat :=
  Nat.mul (nat_lit 256) ec74239_2838_1_174

@[reducible] noncomputable def ec74239_2838_1_177 :
    Nat :=
  ec74239_2838_1_149 ec74239_2838_1_68

@[reducible] noncomputable def ec74239_2838_1_178 :
    Nat :=
  ec74239_2838_1_148 ec74239_2838_1_68

@[reducible] noncomputable def ec74239_2838_1_179 :
    Nat :=
  Nat.mul (nat_lit 6) ec74239_2838_1_171

@[reducible] noncomputable def ec74239_2838_1_180 :
    Nat :=
  ec74239_2838_1_148 ec74239_2838_1_69

@[reducible] noncomputable def ec74239_2838_1_181 :
    Nat :=
  ec74239_2838_1_149 ec74239_2838_1_69

@[reducible] noncomputable def ec74239_2838_1_182 :
    Nat :=
  ec74239_2838_1_149 ec74239_2838_1_74

@[reducible] noncomputable def ec74239_2838_1_183 :
    Nat :=
  ec74239_2838_1_148 ec74239_2838_1_74

@[reducible] noncomputable def ec74239_2838_1_184 :
    Nat :=
  Nat.mul (nat_lit 65536) ec74239_2838_1_181

@[reducible] noncomputable def ec74239_2838_1_185 :
    Nat :=
  Nat.mul (nat_lit 300) ec74239_2838_1_182

@[reducible] noncomputable def ec74239_2838_1_186 :
    Nat :=
  Nat.mul (nat_lit 3) ec74239_2838_1_182

@[reducible] noncomputable def ec74239_2838_1_187 :
    Nat :=
  ec74239_2838_1_148 ec74239_2838_1_80

@[reducible] noncomputable def ec74239_2838_1_188 :
    Nat :=
  ec74239_2838_1_149 ec74239_2838_1_80

@[reducible] noncomputable def ec74239_2838_1_190 :
    Nat :=
  ec74239_2838_1_149 ec74239_2838_1_89

@[reducible] noncomputable def ec74239_2838_1_192 :
    Nat :=
  ec74239_2838_1_148 ec74239_2838_1_89

@[reducible] noncomputable def ec74239_2838_1_194 :
    Nat :=
  ec74239_2838_1_149 ec74239_2838_1_93

@[reducible] noncomputable def ec74239_2838_1_195 :
    Nat :=
  ec74239_2838_1_148 ec74239_2838_1_93

@[reducible] noncomputable def ec74239_2838_1_197 :
    Nat :=
  ec74239_2838_1_148 ec74239_2838_1_95

@[reducible] noncomputable def ec74239_2838_1_198 :
    Nat :=
  ec74239_2838_1_149 ec74239_2838_1_95

@[reducible] noncomputable def ec74239_2838_1_199 :
    Nat :=
  ec74239_2838_1_149 ec74239_2838_1_98

@[reducible] noncomputable def ec74239_2838_1_200 :
    Nat :=
  ec74239_2838_1_148 ec74239_2838_1_98

@[reducible] noncomputable def ec74239_2838_1_202 :
    Nat :=
  ec74239_2838_1_148 ec74239_2838_1_99

@[reducible] noncomputable def ec74239_2838_1_203 :
    Nat :=
  ec74239_2838_1_149 ec74239_2838_1_99

@[reducible] noncomputable def ec74239_2838_1_204 :
    Nat :=
  ec74239_2838_1_148 ec74239_2838_1_106

@[reducible] noncomputable def ec74239_2838_1_205 :
    Nat :=
  ec74239_2838_1_149 ec74239_2838_1_106

theorem ec74239_2838_1_206 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters), @Eq.{1} Real (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.Scale.coeff (@HAdd.hAdd.{0, 0, 0} Nat Nat Nat (@instHAdd.{0} Nat instAddNat) (nat_lit 0) (@OfNat.ofNat.{0} Nat (nat_lit 1) (instOfNatNat (nat_lit 1)))) (ec74239_2838_1_112 P)) (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.sgn Bool.false (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.Scale.coeff (nat_lit 1) (ec74239_2838_1_88 P))) :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Rules.Scale.linear (ec74239_2838_1_112 P) (ec74239_2838_1_88 P) Bool.false (nat_lit 1) (nat_lit 0) (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.Scale.left ec74239_2838_1_33 (ec74239_2838_1_88 P) Bool.false (nat_lit 1) (nat_lit 1) OAI.NumberTheory.Transcendence.Arith.Scl.Rules.Scale.one)

@[reducible] noncomputable def ec74239_2838_1_207 :
    Nat :=
  ec74239_2838_1_149 ec74239_2838_1_110

@[reducible] noncomputable def ec74239_2838_1_208 :
    Nat :=
  Nat.mul (nat_lit 65536) ec74239_2838_1_205

@[reducible] noncomputable def ec74239_2838_1_209 :
    Nat :=
  ec74239_2838_1_148 ec74239_2838_1_110

@[reducible] noncomputable def ec74239_2838_1_210 :
    Nat :=
  ec74239_2838_1_148 ec74239_2838_1_114

@[reducible] noncomputable def ec74239_2838_1_211 :
    Nat :=
  ec74239_2838_1_149 ec74239_2838_1_114

@[reducible] noncomputable def ec74239_2838_1_212 :
    Nat :=
  ec74239_2838_1_148 ec74239_2838_1_116

@[reducible] noncomputable def ec74239_2838_1_213 :
    Nat :=
  ec74239_2838_1_149 ec74239_2838_1_116

@[reducible] noncomputable def ec74239_2838_1_214 :
    Nat :=
  ec74239_2838_1_149 ec74239_2838_1_120

@[reducible] noncomputable def ec74239_2838_1_215 :
    Nat :=
  ec74239_2838_1_148 ec74239_2838_1_120

@[reducible] noncomputable def ec74239_2838_1_216 :
    Nat :=
  ec74239_2838_1_149 ec74239_2838_1_123

@[reducible] noncomputable def ec74239_2838_1_217 :
    Nat :=
  ec74239_2838_1_148 ec74239_2838_1_123

@[reducible] noncomputable def ec74239_2838_1_220 :
    Nat :=
  ec74239_2838_1_148 ec74239_2838_1_128

@[reducible] noncomputable def ec74239_2838_1_221 :
    Nat :=
  ec74239_2838_1_149 ec74239_2838_1_128

@[reducible] noncomputable def ec74239_2838_1_222 :
    Nat :=
  ec74239_2838_1_149 ec74239_2838_1_131

@[reducible] noncomputable def ec74239_2838_1_223 :
    Nat :=
  ec74239_2838_1_148 ec74239_2838_1_131

@[reducible] noncomputable def ec74239_2838_1_224 :
    Nat :=
  Nat.mul (nat_lit 6) ec74239_2838_1_221

@[reducible] noncomputable def ec74239_2838_1_225 :
    Nat :=
  ec74239_2838_1_149 ec74239_2838_1_138

@[reducible] noncomputable def ec74239_2838_1_226 :
    Nat :=
  ec74239_2838_1_148 ec74239_2838_1_138

@[reducible] noncomputable def ec74239_2838_1_227 :
    Nat :=
  ec74239_2838_1_149 ec74239_2838_1_139

@[reducible] noncomputable def ec74239_2838_1_228 :
    Nat :=
  ec74239_2838_1_148 ec74239_2838_1_139

@[reducible] noncomputable def ec74239_2838_1_233 :
    Nat :=
  ec74239_2838_1_148 ec74239_2838_1_140

@[reducible] noncomputable def ec74239_2838_1_234 :
    Nat :=
  ec74239_2838_1_149 ec74239_2838_1_140

@[reducible] noncomputable def ec74239_2838_1_235 :
    Nat :=
  ec74239_2838_1_148 ec74239_2838_1_141

@[reducible] noncomputable def ec74239_2838_1_236 :
    Nat :=
  ec74239_2838_1_149 ec74239_2838_1_141

@[reducible] noncomputable def ec74239_2838_1_237 :
    Nat :=
  ec74239_2838_1_148 ec74239_2838_1_142

@[reducible] noncomputable def ec74239_2838_1_238 :
    Nat :=
  ec74239_2838_1_149 ec74239_2838_1_142

@[reducible] noncomputable def ec74239_2838_1_239 :
    Nat :=
  ec74239_2838_1_148 ec74239_2838_1_143

@[reducible] noncomputable def ec74239_2838_1_240 :
    Nat :=
  ec74239_2838_1_149 ec74239_2838_1_143

@[reducible] noncomputable def ec74239_2838_1_242 :
    Nat :=
  Nat.add ec74239_2838_1_156 ec74239_2838_1_161

theorem ec74239_2838_1_243 :
    @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 4000004) ec74239_2838_1_29 ec74239_2838_1_119 ec74239_2838_1_5 ec74239_2838_1_60 :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.tail (nat_lit 4000004) ec74239_2838_1_29 ec74239_2838_1_119 ec74239_2838_1_5 ec74239_2838_1_94 ec74239_2838_1_60 ec74239_2838_1_136

@[reducible] noncomputable def ec74239_2838_1_244 :
    Nat :=
  Nat.add ec74239_2838_1_166 ec74239_2838_1_157

@[reducible] noncomputable def ec74239_2838_1_245 :
    Nat :=
  Nat.mul (Nat.succ (nat_lit 6417188162815)) ec74239_2838_1_242

@[reducible] noncomputable def ec74239_2838_1_246 :
    Nat :=
  Nat.add ec74239_2838_1_178 ec74239_2838_1_157

@[reducible] noncomputable def ec74239_2838_1_247 :
    Nat :=
  Nat.add ec74239_2838_1_167 ec74239_2838_1_169

@[reducible] noncomputable def ec74239_2838_1_248 :
    Nat :=
  Nat.add ec74239_2838_1_164 ec74239_2838_1_176

@[reducible] noncomputable def ec74239_2838_1_249 :
    Nat :=
  Nat.add ec74239_2838_1_179 ec74239_2838_1_163

@[reducible] noncomputable def ec74239_2838_1_250 :
    Nat :=
  ec74239_2838_1_9 ec74239_2838_1_247

@[reducible] noncomputable def ec74239_2838_1_252 :
    Nat :=
  ec74239_2838_1_8 ec74239_2838_1_249

@[reducible] noncomputable def ec74239_2838_1_253 :
    Nat :=
  Nat.mul (Nat.succ (nat_lit 754963315199)) ec74239_2838_1_248

@[reducible] noncomputable def ec74239_2838_1_254 :
    Nat :=
  Nat.add ec74239_2838_1_177 ec74239_2838_1_169

@[reducible] noncomputable def ec74239_2838_1_255 :
    Nat :=
  ec74239_2838_1_2 ec74239_2838_1_254

@[reducible] noncomputable def ec74239_2838_1_256 :
    Nat :=
  Nat.add ec74239_2838_1_185 ec74239_2838_1_180

@[reducible] noncomputable def ec74239_2838_1_257 :
    Nat :=
  Nat.mul (Nat.succ (nat_lit 107372543999)) ec74239_2838_1_256

@[reducible] noncomputable def ec74239_2838_1_258 :
    Nat :=
  Nat.add ec74239_2838_1_192 ec74239_2838_1_195

@[reducible] noncomputable def ec74239_2838_1_259 :
    Nat :=
  Nat.add ec74239_2838_1_173 ec74239_2838_1_209

@[reducible] noncomputable def ec74239_2838_1_260 :
    Nat :=
  Nat.add ec74239_2838_1_159 ec74239_2838_1_220

@[reducible] noncomputable def ec74239_2838_1_261 :
    Nat :=
  ec74239_2838_1_3 ec74239_2838_1_259

@[reducible] noncomputable def ec74239_2838_1_262 :
    Nat :=
  Nat.mul (Nat.succ (nat_lit 193270607052799)) ec74239_2838_1_260

@[reducible] noncomputable def ec74239_2838_1_263 :
    Nat :=
  Nat.add ec74239_2838_1_224 ec74239_2838_1_162

@[reducible] noncomputable def ec74239_2838_1_264 :
    Nat :=
  Nat.add ec74239_2838_1_199 ec74239_2838_1_194

@[reducible] noncomputable def ec74239_2838_1_265 :
    Nat :=
  Nat.add ec74239_2838_1_155 ec74239_2838_1_233

@[reducible] noncomputable def ec74239_2838_1_266 :
    Nat :=
  ec74239_2838_1_8 ec74239_2838_1_265

@[reducible] noncomputable def ec74239_2838_1_267 :
    Nat :=
  Nat.add ec74239_2838_1_222 ec74239_2838_1_172

@[reducible] noncomputable def ec74239_2838_1_268 :
    Nat :=
  Nat.add ec74239_2838_1_214 ec74239_2838_1_187

@[reducible] noncomputable def ec74239_2838_1_269 :
    Nat :=
  ec74239_2838_1_3 ec74239_2838_1_267

@[reducible] noncomputable def ec74239_2838_1_270 :
    Nat :=
  Nat.add ec74239_2838_1_202 ec74239_2838_1_204

@[reducible] noncomputable def ec74239_2838_1_271 :
    Nat :=
  Nat.add ec74239_2838_1_207 ec74239_2838_1_200

@[reducible] noncomputable def ec74239_2838_1_272 :
    Nat :=
  ec74239_2838_1_3 ec74239_2838_1_268

@[reducible] noncomputable def ec74239_2838_1_274 :
    Nat :=
  ec74239_2838_1_3 ec74239_2838_1_271

@[reducible] noncomputable def ec74239_2838_1_275 :
    Nat :=
  Nat.add ec74239_2838_1_186 ec74239_2838_1_228

@[reducible] noncomputable def ec74239_2838_1_276 :
    Nat :=
  Nat.add ec74239_2838_1_236 ec74239_2838_1_183

@[reducible] noncomputable def ec74239_2838_1_277 :
    Nat :=
  ec74239_2838_1_3 ec74239_2838_1_275

@[reducible] noncomputable def ec74239_2838_1_278 :
    Nat :=
  ec74239_2838_1_8 ec74239_2838_1_276

@[reducible] noncomputable def ec74239_2838_1_279 :
    Nat :=
  Nat.add ec74239_2838_1_212 ec74239_2838_1_215

@[reducible] noncomputable def ec74239_2838_1_280 :
    Nat :=
  Nat.add ec74239_2838_1_160 ec74239_2838_1_245

@[reducible] noncomputable def ec74239_2838_1_281 :
    Nat :=
  Nat.add ec74239_2838_1_198 ec74239_2838_1_237

@[reducible] noncomputable def ec74239_2838_1_282 :
    Nat :=
  Nat.add ec74239_2838_1_213 ec74239_2838_1_223

@[reducible] noncomputable def ec74239_2838_1_283 :
    Nat :=
  ec74239_2838_1_3 ec74239_2838_1_281

@[reducible] noncomputable def ec74239_2838_1_284 :
    Nat :=
  Nat.add ec74239_2838_1_217 ec74239_2838_1_220

@[reducible] noncomputable def ec74239_2838_1_285 :
    Nat :=
  ec74239_2838_1_3 ec74239_2838_1_282

@[reducible] noncomputable def ec74239_2838_1_287 :
    Nat :=
  Nat.add ec74239_2838_1_216 ec74239_2838_1_226

@[reducible] noncomputable def ec74239_2838_1_288 :
    Nat :=
  Nat.add ec74239_2838_1_184 ec74239_2838_1_244

@[reducible] noncomputable def ec74239_2838_1_289 :
    Nat :=
  ec74239_2838_1_3 ec74239_2838_1_287

@[reducible] noncomputable def ec74239_2838_1_290 :
    Nat :=
  Nat.add ec74239_2838_1_240 ec74239_2838_1_210

@[reducible] noncomputable def ec74239_2838_1_291 :
    Nat :=
  ec74239_2838_1_9 ec74239_2838_1_288

@[reducible] noncomputable def ec74239_2838_1_292 :
    Nat :=
  ec74239_2838_1_3 ec74239_2838_1_290

@[reducible] noncomputable def ec74239_2838_1_293 :
    Nat :=
  Nat.add ec74239_2838_1_225 ec74239_2838_1_227

@[reducible] noncomputable def ec74239_2838_1_294 :
    Nat :=
  ec74239_2838_1_3 ec74239_2838_1_293

@[reducible] noncomputable def ec74239_2838_1_295 :
    Nat :=
  Nat.add ec74239_2838_1_234 ec74239_2838_1_235

@[reducible] noncomputable def ec74239_2838_1_296 :
    Nat :=
  ec74239_2838_1_8 ec74239_2838_1_295

@[reducible] noncomputable def ec74239_2838_1_297 :
    Nat :=
  Nat.add ec74239_2838_1_208 ec74239_2838_1_246

@[reducible] noncomputable def ec74239_2838_1_298 :
    Nat :=
  Nat.add ec74239_2838_1_238 ec74239_2838_1_239

@[reducible] noncomputable def ec74239_2838_1_299 :
    Nat :=
  ec74239_2838_1_2 ec74239_2838_1_297

@[reducible] noncomputable def ec74239_2838_1_300 :
    Nat :=
  ec74239_2838_1_3 ec74239_2838_1_298

@[reducible] noncomputable def ec74239_2838_1_301 :
    Nat :=
  Nat.add ec74239_2838_1_263 ec74239_2838_1_153

@[reducible] noncomputable def ec74239_2838_1_302 :
    Nat :=
  ec74239_2838_1_8 ec74239_2838_1_301

@[reducible] noncomputable def ec74239_2838_1_303 :
    Nat :=
  Nat.add ec74239_2838_1_188 ec74239_2838_1_258

@[reducible] noncomputable def ec74239_2838_1_304 :
    Nat :=
  ec74239_2838_1_3 ec74239_2838_1_303

@[reducible] noncomputable def ec74239_2838_1_305 :
    Nat :=
  Nat.add ec74239_2838_1_264 ec74239_2838_1_197

@[reducible] noncomputable def ec74239_2838_1_306 :
    Nat :=
  ec74239_2838_1_3 ec74239_2838_1_305

@[reducible] noncomputable def ec74239_2838_1_307 :
    Nat :=
  Nat.add ec74239_2838_1_190 ec74239_2838_1_270

@[reducible] noncomputable def ec74239_2838_1_308 :
    Nat :=
  ec74239_2838_1_3 ec74239_2838_1_307

@[reducible] noncomputable def ec74239_2838_1_309 :
    Nat :=
  Nat.add ec74239_2838_1_211 ec74239_2838_1_279

@[reducible] noncomputable def ec74239_2838_1_310 :
    Nat :=
  Nat.add ec74239_2838_1_203 ec74239_2838_1_284

@[reducible] noncomputable def ec74239_2838_1_311 :
    Nat :=
  ec74239_2838_1_3 ec74239_2838_1_309

@[reducible] noncomputable def ec74239_2838_1_312 :
    Nat :=
  ec74239_2838_1_3 ec74239_2838_1_310

@[reducible] noncomputable def ec74239_2838_1_313 :
    Nat :=
  Nat.add ec74239_2838_1_250 ec74239_2838_1_257

@[reducible] noncomputable def ec74239_2838_1_316 :
    Nat :=
  Nat.add ec74239_2838_1_255 ec74239_2838_1_280

@[reducible] noncomputable def ec74239_2838_1_317 :
    Nat :=
  Nat.add ec74239_2838_1_262 ec74239_2838_1_269

@[reducible] noncomputable def ec74239_2838_1_318 :
    Nat :=
  Nat.add ec74239_2838_1_274 ec74239_2838_1_261

@[reducible] noncomputable def ec74239_2838_1_319 :
    Nat :=
  Nat.add ec74239_2838_1_253 ec74239_2838_1_296

@[reducible] noncomputable def ec74239_2838_1_320 :
    Nat :=
  Nat.add ec74239_2838_1_278 ec74239_2838_1_292

@[reducible] noncomputable def ec74239_2838_1_322 :
    Nat :=
  Nat.add ec74239_2838_1_294 ec74239_2838_1_277

@[reducible] noncomputable def ec74239_2838_1_323 :
    Nat :=
  Nat.add ec74239_2838_1_266 ec74239_2838_1_302

@[reducible] noncomputable def ec74239_2838_1_324 :
    Nat :=
  Nat.add ec74239_2838_1_285 ec74239_2838_1_289

@[reducible] noncomputable def ec74239_2838_1_326 :
    Nat :=
  Nat.add ec74239_2838_1_291 ec74239_2838_1_299

@[reducible] noncomputable def ec74239_2838_1_327 :
    Nat :=
  Nat.add ec74239_2838_1_283 ec74239_2838_1_306

@[reducible] noncomputable def ec74239_2838_1_328 :
    Nat :=
  Nat.add ec74239_2838_1_312 ec74239_2838_1_272

@[reducible] noncomputable def ec74239_2838_1_329 :
    Nat :=
  Nat.add ec74239_2838_1_252 ec74239_2838_1_319

@[reducible] noncomputable def ec74239_2838_1_330 :
    Nat :=
  Nat.add ec74239_2838_1_304 ec74239_2838_1_308

@[reducible] noncomputable def ec74239_2838_1_332 :
    Nat :=
  Nat.add ec74239_2838_1_300 ec74239_2838_1_311

@[reducible] noncomputable def ec74239_2838_1_334 :
    Nat :=
  Nat.add ec74239_2838_1_313 ec74239_2838_1_318

@[reducible] noncomputable def ec74239_2838_1_337 :
    Nat :=
  Nat.add ec74239_2838_1_324 ec74239_2838_1_317

@[reducible] noncomputable def ec74239_2838_1_339 :
    Nat :=
  Nat.add ec74239_2838_1_322 ec74239_2838_1_323

@[reducible] noncomputable def ec74239_2838_1_341 :
    Nat :=
  Nat.add ec74239_2838_1_326 ec74239_2838_1_320

@[reducible] noncomputable def ec74239_2838_1_344 :
    Nat :=
  Nat.add ec74239_2838_1_330 ec74239_2838_1_327

@[reducible] noncomputable def ec74239_2838_1_345 :
    Nat :=
  Nat.add ec74239_2838_1_316 ec74239_2838_1_334

@[reducible] noncomputable def ec74239_2838_1_346 :
    Nat :=
  Nat.add ec74239_2838_1_332 ec74239_2838_1_328

theorem ec74239_2838_1_351 :
    @LT.lt.{0} Real Real.instLT OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.zero ec74239_2838_1_94 :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.concludeLT (nat_lit 4000004) ec74239_2838_1_29 ec74239_2838_1_119 (Nat.add ec74239_2838_1_63 ec74239_2838_1_70) OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.zero ec74239_2838_1_94 (nat_lit 0) (ec74239_2838_1_39 ec74239_2838_1_5) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.zeroP ec74239_2838_1_137) (ec74239_2838_1_134 ec74239_2838_1_5 ec74239_2838_1_94 ec74239_2838_1_60 ec74239_2838_1_136) (nat_lit 0) (@Eq.refl.{1} Bool Bool.true) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.sum ec74239_2838_1_137 ec74239_2838_1_63 ec74239_2838_1_70 Bool.true Bool.false (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.mul ec74239_2838_1_137 ec74239_2838_1_54 Bool.true (nat_lit 999999) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.ofLT ec74239_2838_1_137 OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.zero ec74239_2838_1_33 (nat_lit 0) ec74239_2838_1_43 (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.zeroM ec74239_2838_1_137) (ec74239_2838_1_135 (nat_lit 1) ec74239_2838_1_33 (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.nil (nat_lit 4000004)) ec74239_2838_1_243) OAI.NumberTheory.Transcendence.Arith.Scl.Rules.one_rule)) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.ofEqRev ec74239_2838_1_137 (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale (nat_lit 1000000) ec74239_2838_1_33) ec74239_2838_1_94 ec74239_2838_1_57 ec74239_2838_1_56 (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.scaleM ec74239_2838_1_137 ec74239_2838_1_33 ec74239_2838_1_42 (nat_lit 1000000) (ec74239_2838_1_134 (nat_lit 1) ec74239_2838_1_33 (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.nil (nat_lit 4000004)) ec74239_2838_1_243)) (ec74239_2838_1_135 ec74239_2838_1_5 ec74239_2838_1_94 ec74239_2838_1_60 ec74239_2838_1_136) (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.Scale.linear ec74239_2838_1_94 ec74239_2838_1_33 Bool.false (nat_lit 1000000) (nat_lit 0) ec74239_2838_1_90)))

@[reducible] noncomputable def ec74239_2838_1_354 :
    Nat :=
  Nat.add ec74239_2838_1_329 ec74239_2838_1_341

@[reducible] noncomputable def ec74239_2838_1_359 :
    Nat :=
  Nat.add ec74239_2838_1_337 ec74239_2838_1_339

theorem ec74239_2838_1_361 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (C : OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.Setup P) (d : Nat) (x : Real) (t : OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 6528849103574016) d), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 6528849103574016) ec74239_2838_1_145 (ec74239_2838_1_360 P C) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 6528849103574016) d) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 6528849103574016) d x t) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 6528849103574016) ec74239_2838_1_145 (ec74239_2838_1_360 P C)) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg x) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.neg ec74239_2838_1_145 d) :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (C : OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.Setup P) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.atomM (nat_lit 6528849103574016) ec74239_2838_1_145 (ec74239_2838_1_360 P C)

theorem ec74239_2838_1_362 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (C : OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.Setup P), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 6528849103574016) ec74239_2838_1_145 (ec74239_2838_1_360 P C) ec74239_2838_1_145 (ec74239_2838_1_360 P C) :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (C : OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.Setup P) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.full (nat_lit 6528849103574016) ec74239_2838_1_145 (ec74239_2838_1_360 P C)

theorem ec74239_2838_1_363 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (C : OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.Setup P) (d : Nat) (x : Real) (t : OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 6528849103574016) d), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 6528849103574016) ec74239_2838_1_145 (ec74239_2838_1_360 P C) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 6528849103574016) d) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 6528849103574016) d x t) → @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 6528849103574016) ec74239_2838_1_145 (ec74239_2838_1_360 P C) d t :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (C : OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.Setup P) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.tail (nat_lit 6528849103574016) ec74239_2838_1_145 (ec74239_2838_1_360 P C)

theorem ec74239_2838_1_365 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (C : OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.Setup P) (d : Nat) (x : Real) (t : OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 6528849103574016) d), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 6528849103574016) ec74239_2838_1_145 (ec74239_2838_1_360 P C) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 6528849103574016) d) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 6528849103574016) d x t) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 6528849103574016) ec74239_2838_1_145 (ec74239_2838_1_360 P C)) x (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.pos ec74239_2838_1_145 d) :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (C : OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.Setup P) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.atomP (nat_lit 6528849103574016) ec74239_2838_1_145 (ec74239_2838_1_360 P C)

theorem ec74239_2838_1_366 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (C : OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.Setup P) (x y : Real) (k l : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec74239_2838_1_364 P C) x k → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec74239_2838_1_364 P C) y l → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec74239_2838_1_364 P C) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.add x y) (Nat.add k l) :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (C : OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.Setup P) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.addP (ec74239_2838_1_364 P C)

theorem ec74239_2838_1_367 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (C : OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.Setup P) (x : Real) (k n : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec74239_2838_1_364 P C) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg x) k → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec74239_2838_1_364 P C) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale n x)) (Nat.mul n k) :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (C : OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.Setup P) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.scaleM (ec74239_2838_1_364 P C)

theorem ec74239_2838_1_368 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (C : OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.Setup P) (k : Nat) (s : Bool) (n : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec74239_2838_1_364 P C) k s → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec74239_2838_1_364 P C) (Nat.mul (Nat.succ n) k) s :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (C : OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.Setup P) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.mul (ec74239_2838_1_364 P C)

theorem ec74239_2838_1_369 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (C : OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.Setup P) (x y : Real) (k l : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec74239_2838_1_364 P C) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg x) k → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec74239_2838_1_364 P C) y l → @LT.lt.{0} Real Real.instLT x y → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec74239_2838_1_364 P C) (Nat.add k l) Bool.true :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (C : OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.Setup P) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.ofLT (ec74239_2838_1_364 P C)

theorem ec74239_2838_1_370 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (C : OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.Setup P) (x y : Real) (k l : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec74239_2838_1_364 P C) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg x) k → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec74239_2838_1_364 P C) y l → @Eq.{1} Real x y → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec74239_2838_1_364 P C) (Nat.add k l) Bool.false :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (C : OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.Setup P) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.ofEq (ec74239_2838_1_364 P C)

theorem ec74239_2838_1_371 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (C : OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.Setup P) (x : Real) (k n : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec74239_2838_1_364 P C) x k → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec74239_2838_1_364 P C) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale n x) (Nat.mul n k) :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (C : OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.Setup P) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.scaleP (ec74239_2838_1_364 P C)

theorem ec74239_2838_1_372 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (C : OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.Setup P) (x y : Real) (k l : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec74239_2838_1_364 P C) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg x) k → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec74239_2838_1_364 P C) y l → @Eq.{1} Real y x → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec74239_2838_1_364 P C) (Nat.add k l) Bool.false :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (C : OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.Setup P) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.ofEqRev (ec74239_2838_1_364 P C)

theorem ec74239_2838_1_373 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (C : OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.Setup P) (x y : Real) (k l : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec74239_2838_1_364 P C) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg x) k → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec74239_2838_1_364 P C) y l → @LE.le.{0} Real Real.instLE x y → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec74239_2838_1_364 P C) (Nat.add k l) Bool.false :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (C : OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.Setup P) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.ofLE (ec74239_2838_1_364 P C)

theorem ec74239_2838_1_374 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (C : OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.Setup P) (k l : Nat) (s t : Bool), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec74239_2838_1_364 P C) k s → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec74239_2838_1_364 P C) l t → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec74239_2838_1_364 P C) (Nat.add k l) (Bool.or s t) :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (C : OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.Setup P) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.sum (ec74239_2838_1_364 P C)

theorem ec74239_2838_1_375 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (C : OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.Setup P) (x y : Real) (k l : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec74239_2838_1_364 P C) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg x) k → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec74239_2838_1_364 P C) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg y) l → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec74239_2838_1_364 P C) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.add x y)) (Nat.add k l) :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (C : OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.Setup P) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.addM (ec74239_2838_1_364 P C)

theorem ec74239_2838_1_376 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (C : OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.Setup P) (n : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec74239_2838_1_364 P C) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg (ec74239_2838_1_26 P)) ec74239_2838_1_182 → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec74239_2838_1_364 P C) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale n (ec74239_2838_1_26 P))) (Nat.mul n ec74239_2838_1_182) :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (C : OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.Setup P) ↦ ec74239_2838_1_367 P C (ec74239_2838_1_26 P) ec74239_2838_1_182

@[reducible] noncomputable def ec74239_2838_1_377 :
    Nat :=
  Nat.add ec74239_2838_1_346 ec74239_2838_1_344

@[reducible] noncomputable def ec74239_2838_1_378 :
    Nat :=
  Nat.add ec74239_2838_1_345 ec74239_2838_1_359

@[reducible] noncomputable def ec74239_2838_1_379 :
    Nat :=
  Nat.add ec74239_2838_1_354 ec74239_2838_1_377

theorem ec74239_2838_1_380 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (C : OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.Setup P), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 6528849103574016) ec74239_2838_1_145 (ec74239_2838_1_360 P C) ec74239_2838_1_143 (ec74239_2838_1_357 P C) :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (C : OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.Setup P) ↦ ec74239_2838_1_363 P C ec74239_2838_1_143 (ec74239_2838_1_126 P C) (ec74239_2838_1_357 P C) (ec74239_2838_1_362 P C)

theorem ec74239_2838_1_381 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (C : OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.Setup P), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 6528849103574016) ec74239_2838_1_145 (ec74239_2838_1_360 P C) ec74239_2838_1_142 (ec74239_2838_1_356 P C) :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (C : OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.Setup P) ↦ ec74239_2838_1_363 P C ec74239_2838_1_142 (ec74239_2838_1_132 P C) (ec74239_2838_1_356 P C) (ec74239_2838_1_380 P C)

theorem ec74239_2838_1_382 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (C : OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.Setup P), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec74239_2838_1_364 P C) (ec74239_2838_1_126 P C) ec74239_2838_1_239 → @LE.le.{0} Real Real.instLE (ec74239_2838_1_132 P C) (ec74239_2838_1_126 P C) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec74239_2838_1_364 P C) (Nat.add ec74239_2838_1_238 ec74239_2838_1_239) Bool.false :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (C : OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.Setup P) ↦ ec74239_2838_1_373 P C (ec74239_2838_1_132 P C) (ec74239_2838_1_126 P C) ec74239_2838_1_238 ec74239_2838_1_239 (ec74239_2838_1_361 P C ec74239_2838_1_142 (ec74239_2838_1_132 P C) (ec74239_2838_1_356 P C) (ec74239_2838_1_380 P C))

theorem ec74239_2838_1_383 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (C : OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.Setup P), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 6528849103574016) ec74239_2838_1_145 (ec74239_2838_1_360 P C) ec74239_2838_1_141 (ec74239_2838_1_355 P C) :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (C : OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.Setup P) ↦ ec74239_2838_1_363 P C ec74239_2838_1_141 (ec74239_2838_1_40 P) (ec74239_2838_1_355 P C) (ec74239_2838_1_381 P C)

theorem ec74239_2838_1_384 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (C : OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.Setup P), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 6528849103574016) ec74239_2838_1_145 (ec74239_2838_1_360 P C)) (ec74239_2838_1_40 P) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.pos ec74239_2838_1_145 ec74239_2838_1_141) :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (C : OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.Setup P) ↦ ec74239_2838_1_365 P C ec74239_2838_1_141 (ec74239_2838_1_40 P) (ec74239_2838_1_355 P C) (ec74239_2838_1_381 P C)

theorem ec74239_2838_1_385 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (C : OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.Setup P), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 6528849103574016) ec74239_2838_1_145 (ec74239_2838_1_360 P C)) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg (ec74239_2838_1_40 P)) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.neg ec74239_2838_1_145 ec74239_2838_1_141) :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (C : OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.Setup P) ↦ ec74239_2838_1_361 P C ec74239_2838_1_141 (ec74239_2838_1_40 P) (ec74239_2838_1_355 P C) (ec74239_2838_1_381 P C)

theorem ec74239_2838_1_386 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (C : OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.Setup P), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec74239_2838_1_364 P C) (ec74239_2838_1_26 P) ec74239_2838_1_183 → @LE.le.{0} Real Real.instLE (ec74239_2838_1_40 P) (ec74239_2838_1_26 P) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec74239_2838_1_364 P C) (Nat.add ec74239_2838_1_236 ec74239_2838_1_183) Bool.false :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (C : OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.Setup P) ↦ ec74239_2838_1_373 P C (ec74239_2838_1_40 P) (ec74239_2838_1_26 P) ec74239_2838_1_236 ec74239_2838_1_183 (ec74239_2838_1_385 P C)

theorem ec74239_2838_1_387 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (C : OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.Setup P), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 6528849103574016) ec74239_2838_1_145 (ec74239_2838_1_360 P C)) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg ec74239_2838_1_96) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.neg ec74239_2838_1_145 ec74239_2838_1_140) :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (C : OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.Setup P) ↦ ec74239_2838_1_361 P C ec74239_2838_1_140 ec74239_2838_1_96 (ec74239_2838_1_352 P C) (ec74239_2838_1_383 P C)

theorem ec74239_2838_1_388 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (C : OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.Setup P), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 6528849103574016) ec74239_2838_1_145 (ec74239_2838_1_360 P C) ec74239_2838_1_140 (ec74239_2838_1_352 P C) :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (C : OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.Setup P) ↦ ec74239_2838_1_363 P C ec74239_2838_1_140 ec74239_2838_1_96 (ec74239_2838_1_352 P C) (ec74239_2838_1_383 P C)

theorem ec74239_2838_1_389 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (C : OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.Setup P), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 6528849103574016) ec74239_2838_1_145 (ec74239_2838_1_360 P C)) ec74239_2838_1_96 (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.pos ec74239_2838_1_145 ec74239_2838_1_140) :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (C : OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.Setup P) ↦ ec74239_2838_1_365 P C ec74239_2838_1_140 ec74239_2838_1_96 (ec74239_2838_1_352 P C) (ec74239_2838_1_383 P C)

theorem ec74239_2838_1_390 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (C : OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.Setup P), @LE.le.{0} Real Real.instLE (ec74239_2838_1_132 P C) (ec74239_2838_1_126 P C) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec74239_2838_1_364 P C) (Nat.add ec74239_2838_1_238 ec74239_2838_1_239) Bool.false :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (C : OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.Setup P) ↦ ec74239_2838_1_382 P C (ec74239_2838_1_365 P C ec74239_2838_1_143 (ec74239_2838_1_126 P C) (ec74239_2838_1_357 P C) (ec74239_2838_1_362 P C))

theorem ec74239_2838_1_391 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (C : OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.Setup P), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec74239_2838_1_364 P C) (ec74239_2838_1_40 P) ec74239_2838_1_235 → @LE.le.{0} Real Real.instLE ec74239_2838_1_96 (ec74239_2838_1_40 P) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec74239_2838_1_364 P C) (Nat.add ec74239_2838_1_234 ec74239_2838_1_235) Bool.false :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (C : OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.Setup P) ↦ ec74239_2838_1_373 P C ec74239_2838_1_96 (ec74239_2838_1_40 P) ec74239_2838_1_234 ec74239_2838_1_235 (ec74239_2838_1_387 P C)

theorem ec74239_2838_1_392 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (C : OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.Setup P), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 6528849103574016) ec74239_2838_1_145 (ec74239_2838_1_360 P C)) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg (ec74239_2838_1_83 P)) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.neg ec74239_2838_1_145 ec74239_2838_1_139) :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (C : OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.Setup P) ↦ ec74239_2838_1_361 P C ec74239_2838_1_139 (ec74239_2838_1_83 P) (ec74239_2838_1_350 P C) (ec74239_2838_1_388 P C)

theorem ec74239_2838_1_393 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (C : OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.Setup P), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 6528849103574016) ec74239_2838_1_145 (ec74239_2838_1_360 P C) ec74239_2838_1_139 (ec74239_2838_1_350 P C) :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (C : OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.Setup P) ↦ ec74239_2838_1_363 P C ec74239_2838_1_139 (ec74239_2838_1_83 P) (ec74239_2838_1_350 P C) (ec74239_2838_1_388 P C)

theorem ec74239_2838_1_394 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (C : OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.Setup P), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 6528849103574016) ec74239_2838_1_145 (ec74239_2838_1_360 P C)) (ec74239_2838_1_83 P) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.pos ec74239_2838_1_145 ec74239_2838_1_139) :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (C : OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.Setup P) ↦ ec74239_2838_1_365 P C ec74239_2838_1_139 (ec74239_2838_1_83 P) (ec74239_2838_1_350 P C) (ec74239_2838_1_388 P C)

theorem ec74239_2838_1_395 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (C : OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.Setup P), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 6528849103574016) ec74239_2838_1_145 (ec74239_2838_1_360 P C)) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg (ec74239_2838_1_92 P)) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.neg ec74239_2838_1_145 ec74239_2838_1_138) :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (C : OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.Setup P) ↦ ec74239_2838_1_361 P C ec74239_2838_1_138 (ec74239_2838_1_92 P) (ec74239_2838_1_349 P C) (ec74239_2838_1_393 P C)

theorem ec74239_2838_1_396 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (C : OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.Setup P), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 6528849103574016) ec74239_2838_1_145 (ec74239_2838_1_360 P C) ec74239_2838_1_138 (ec74239_2838_1_349 P C) :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (C : OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.Setup P) ↦ ec74239_2838_1_363 P C ec74239_2838_1_138 (ec74239_2838_1_92 P) (ec74239_2838_1_349 P C) (ec74239_2838_1_393 P C)

theorem ec74239_2838_1_397 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (C : OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.Setup P), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 6528849103574016) ec74239_2838_1_145 (ec74239_2838_1_360 P C)) (ec74239_2838_1_92 P) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.pos ec74239_2838_1_145 ec74239_2838_1_138) :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (C : OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.Setup P) ↦ ec74239_2838_1_365 P C ec74239_2838_1_138 (ec74239_2838_1_92 P) (ec74239_2838_1_349 P C) (ec74239_2838_1_393 P C)

theorem ec74239_2838_1_398 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (C : OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.Setup P), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec74239_2838_1_364 P C) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg (ec74239_2838_1_83 P)) ec74239_2838_1_227 → @Eq.{1} Real (ec74239_2838_1_92 P) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg (ec74239_2838_1_83 P)) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec74239_2838_1_364 P C) (Nat.add ec74239_2838_1_225 ec74239_2838_1_227) Bool.false :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (C : OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.Setup P) ↦ ec74239_2838_1_370 P C (ec74239_2838_1_92 P) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg (ec74239_2838_1_83 P)) ec74239_2838_1_225 ec74239_2838_1_227 (ec74239_2838_1_395 P C)

theorem ec74239_2838_1_399 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (C : OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.Setup P), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 6528849103574016) ec74239_2838_1_145 (ec74239_2838_1_360 P C)) (ec74239_2838_1_76 P) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.pos ec74239_2838_1_145 ec74239_2838_1_131) :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (C : OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.Setup P) ↦ ec74239_2838_1_365 P C ec74239_2838_1_131 (ec74239_2838_1_76 P) (ec74239_2838_1_348 P C) (ec74239_2838_1_396 P C)

theorem ec74239_2838_1_400 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (C : OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.Setup P), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 6528849103574016) ec74239_2838_1_145 (ec74239_2838_1_360 P C) ec74239_2838_1_131 (ec74239_2838_1_348 P C) :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (C : OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.Setup P) ↦ ec74239_2838_1_363 P C ec74239_2838_1_131 (ec74239_2838_1_76 P) (ec74239_2838_1_348 P C) (ec74239_2838_1_396 P C)

theorem ec74239_2838_1_401 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (C : OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.Setup P), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 6528849103574016) ec74239_2838_1_145 (ec74239_2838_1_360 P C)) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg (ec74239_2838_1_76 P)) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.neg ec74239_2838_1_145 ec74239_2838_1_131) :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (C : OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.Setup P) ↦ ec74239_2838_1_361 P C ec74239_2838_1_131 (ec74239_2838_1_76 P) (ec74239_2838_1_348 P C) (ec74239_2838_1_396 P C)

theorem ec74239_2838_1_402 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (C : OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.Setup P), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec74239_2838_1_364 P C) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale (nat_lit 10) (OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters.X P))) ec74239_2838_1_172 → @Eq.{1} Real (ec74239_2838_1_76 P) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale (nat_lit 10) (OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters.X P))) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec74239_2838_1_364 P C) (Nat.add ec74239_2838_1_222 ec74239_2838_1_172) Bool.false :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (C : OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.Setup P) ↦ ec74239_2838_1_370 P C (ec74239_2838_1_76 P) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale (nat_lit 10) (OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters.X P))) ec74239_2838_1_222 ec74239_2838_1_172 (ec74239_2838_1_401 P C)

theorem ec74239_2838_1_403 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (C : OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.Setup P), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 6528849103574016) ec74239_2838_1_145 (ec74239_2838_1_360 P C)) ec74239_2838_1_15 (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.pos ec74239_2838_1_145 ec74239_2838_1_128) :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (C : OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.Setup P) ↦ ec74239_2838_1_365 P C ec74239_2838_1_128 ec74239_2838_1_15 (ec74239_2838_1_347 P C) (ec74239_2838_1_400 P C)

theorem ec74239_2838_1_404 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (C : OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.Setup P), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 6528849103574016) ec74239_2838_1_145 (ec74239_2838_1_360 P C) ec74239_2838_1_128 (ec74239_2838_1_347 P C) :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (C : OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.Setup P) ↦ ec74239_2838_1_363 P C ec74239_2838_1_128 ec74239_2838_1_15 (ec74239_2838_1_347 P C) (ec74239_2838_1_400 P C)

theorem ec74239_2838_1_405 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (C : OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.Setup P), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 6528849103574016) ec74239_2838_1_145 (ec74239_2838_1_360 P C)) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg ec74239_2838_1_15) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.neg ec74239_2838_1_145 ec74239_2838_1_128) :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (C : OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.Setup P) ↦ ec74239_2838_1_361 P C ec74239_2838_1_128 ec74239_2838_1_15 (ec74239_2838_1_347 P C) (ec74239_2838_1_400 P C)

theorem ec74239_2838_1_406 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (C : OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.Setup P), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec74239_2838_1_364 P C) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale (nat_lit 6) ec74239_2838_1_15)) (Nat.mul (nat_lit 6) ec74239_2838_1_221) :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (C : OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.Setup P) ↦ ec74239_2838_1_367 P C ec74239_2838_1_15 ec74239_2838_1_221 (nat_lit 6) (ec74239_2838_1_405 P C)

theorem ec74239_2838_1_407 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (C : OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.Setup P), @LE.le.{0} Real Real.instLE ec74239_2838_1_96 (ec74239_2838_1_40 P) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec74239_2838_1_364 P C) (Nat.add ec74239_2838_1_234 ec74239_2838_1_235) Bool.false :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (C : OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.Setup P) ↦ ec74239_2838_1_391 P C (ec74239_2838_1_384 P C)

theorem ec74239_2838_1_408 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (C : OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.Setup P), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 6528849103574016) ec74239_2838_1_145 (ec74239_2838_1_360 P C)) (ec74239_2838_1_115 P) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.pos ec74239_2838_1_145 ec74239_2838_1_123) :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (C : OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.Setup P) ↦ ec74239_2838_1_365 P C ec74239_2838_1_123 (ec74239_2838_1_115 P) (ec74239_2838_1_343 P C) (ec74239_2838_1_404 P C)

theorem ec74239_2838_1_409 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (C : OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.Setup P), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 6528849103574016) ec74239_2838_1_145 (ec74239_2838_1_360 P C)) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg (ec74239_2838_1_115 P)) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.neg ec74239_2838_1_145 ec74239_2838_1_123) :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (C : OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.Setup P) ↦ ec74239_2838_1_361 P C ec74239_2838_1_123 (ec74239_2838_1_115 P) (ec74239_2838_1_343 P C) (ec74239_2838_1_404 P C)

theorem ec74239_2838_1_410 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (C : OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.Setup P), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 6528849103574016) ec74239_2838_1_145 (ec74239_2838_1_360 P C) ec74239_2838_1_123 (ec74239_2838_1_343 P C) :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (C : OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.Setup P) ↦ ec74239_2838_1_363 P C ec74239_2838_1_123 (ec74239_2838_1_115 P) (ec74239_2838_1_343 P C) (ec74239_2838_1_404 P C)

theorem ec74239_2838_1_412 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (C : OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.Setup P), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec74239_2838_1_364 P C) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg ec74239_2838_1_17) ec74239_2838_1_162 → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec74239_2838_1_364 P C) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.add ec74239_2838_1_34 ec74239_2838_1_17)) (Nat.add ec74239_2838_1_224 ec74239_2838_1_162) :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (C : OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.Setup P) ↦ ec74239_2838_1_375 P C ec74239_2838_1_34 ec74239_2838_1_17 ec74239_2838_1_224 ec74239_2838_1_162 (ec74239_2838_1_406 P C)

theorem ec74239_2838_1_413 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (C : OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.Setup P), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec74239_2838_1_364 P C) ec74239_2838_1_15 ec74239_2838_1_220 → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec74239_2838_1_364 P C) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.add (ec74239_2838_1_115 P) ec74239_2838_1_15) (Nat.add ec74239_2838_1_217 ec74239_2838_1_220) :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (C : OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.Setup P) ↦ ec74239_2838_1_366 P C (ec74239_2838_1_115 P) ec74239_2838_1_15 ec74239_2838_1_217 ec74239_2838_1_220 (ec74239_2838_1_408 P C)

theorem ec74239_2838_1_414 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (C : OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.Setup P), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec74239_2838_1_364 P C) (ec74239_2838_1_92 P) ec74239_2838_1_226 → @Eq.{1} Real (ec74239_2838_1_115 P) (ec74239_2838_1_92 P) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec74239_2838_1_364 P C) (Nat.add ec74239_2838_1_216 ec74239_2838_1_226) Bool.false :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (C : OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.Setup P) ↦ ec74239_2838_1_370 P C (ec74239_2838_1_115 P) (ec74239_2838_1_92 P) ec74239_2838_1_216 ec74239_2838_1_226 (ec74239_2838_1_409 P C)

theorem ec74239_2838_1_416 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (C : OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.Setup P), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 6528849103574016) ec74239_2838_1_145 (ec74239_2838_1_360 P C) ec74239_2838_1_120 (ec74239_2838_1_342 P C) :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (C : OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.Setup P) ↦ ec74239_2838_1_363 P C ec74239_2838_1_120 (ec74239_2838_1_48 P C) (ec74239_2838_1_342 P C) (ec74239_2838_1_410 P C)

theorem ec74239_2838_1_417 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (C : OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.Setup P), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 6528849103574016) ec74239_2838_1_145 (ec74239_2838_1_360 P C)) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg (ec74239_2838_1_48 P C)) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.neg ec74239_2838_1_145 ec74239_2838_1_120) :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (C : OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.Setup P) ↦ ec74239_2838_1_361 P C ec74239_2838_1_120 (ec74239_2838_1_48 P C) (ec74239_2838_1_342 P C) (ec74239_2838_1_410 P C)

theorem ec74239_2838_1_418 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (C : OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.Setup P), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 6528849103574016) ec74239_2838_1_145 (ec74239_2838_1_360 P C)) (ec74239_2838_1_48 P C) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.pos ec74239_2838_1_145 ec74239_2838_1_120) :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (C : OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.Setup P) ↦ ec74239_2838_1_365 P C ec74239_2838_1_120 (ec74239_2838_1_48 P C) (ec74239_2838_1_342 P C) (ec74239_2838_1_410 P C)

theorem ec74239_2838_1_419 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (C : OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.Setup P), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec74239_2838_1_364 P C) (ec74239_2838_1_196 P C) ec74239_2838_1_187 → @LE.le.{0} Real Real.instLE (ec74239_2838_1_48 P C) (ec74239_2838_1_196 P C) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec74239_2838_1_364 P C) (Nat.add ec74239_2838_1_214 ec74239_2838_1_187) Bool.false :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (C : OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.Setup P) ↦ ec74239_2838_1_373 P C (ec74239_2838_1_48 P C) (ec74239_2838_1_196 P C) ec74239_2838_1_214 ec74239_2838_1_187 (ec74239_2838_1_417 P C)

theorem ec74239_2838_1_420 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (C : OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.Setup P), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 6528849103574016) ec74239_2838_1_145 (ec74239_2838_1_360 P C)) (ec74239_2838_1_91 P) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.pos ec74239_2838_1_145 ec74239_2838_1_116) :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (C : OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.Setup P) ↦ ec74239_2838_1_365 P C ec74239_2838_1_116 (ec74239_2838_1_91 P) (ec74239_2838_1_340 P C) (ec74239_2838_1_416 P C)

theorem ec74239_2838_1_421 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (C : OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.Setup P), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 6528849103574016) ec74239_2838_1_145 (ec74239_2838_1_360 P C) ec74239_2838_1_116 (ec74239_2838_1_340 P C) :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (C : OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.Setup P) ↦ ec74239_2838_1_363 P C ec74239_2838_1_116 (ec74239_2838_1_91 P) (ec74239_2838_1_340 P C) (ec74239_2838_1_416 P C)

theorem ec74239_2838_1_422 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (C : OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.Setup P), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 6528849103574016) ec74239_2838_1_145 (ec74239_2838_1_360 P C)) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg (ec74239_2838_1_91 P)) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.neg ec74239_2838_1_145 ec74239_2838_1_116) :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (C : OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.Setup P) ↦ ec74239_2838_1_361 P C ec74239_2838_1_116 (ec74239_2838_1_91 P) (ec74239_2838_1_340 P C) (ec74239_2838_1_416 P C)

theorem ec74239_2838_1_423 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (C : OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.Setup P), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec74239_2838_1_364 P C) (ec74239_2838_1_48 P C) ec74239_2838_1_215 → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec74239_2838_1_364 P C) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.add (ec74239_2838_1_91 P) (ec74239_2838_1_48 P C)) (Nat.add ec74239_2838_1_212 ec74239_2838_1_215) :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (C : OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.Setup P) ↦ ec74239_2838_1_366 P C (ec74239_2838_1_91 P) (ec74239_2838_1_48 P C) ec74239_2838_1_212 ec74239_2838_1_215 (ec74239_2838_1_420 P C)

theorem ec74239_2838_1_424 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (C : OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.Setup P), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec74239_2838_1_364 P C) (ec74239_2838_1_76 P) ec74239_2838_1_223 → @Eq.{1} Real (ec74239_2838_1_91 P) (ec74239_2838_1_76 P) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec74239_2838_1_364 P C) (Nat.add ec74239_2838_1_213 ec74239_2838_1_223) Bool.false :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (C : OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.Setup P) ↦ ec74239_2838_1_370 P C (ec74239_2838_1_91 P) (ec74239_2838_1_76 P) ec74239_2838_1_213 ec74239_2838_1_223 (ec74239_2838_1_422 P C)

theorem ec74239_2838_1_425 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (C : OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.Setup P), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 6528849103574016) ec74239_2838_1_145 (ec74239_2838_1_360 P C)) (ec74239_2838_1_113 P C) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.pos ec74239_2838_1_145 ec74239_2838_1_114) :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (C : OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.Setup P) ↦ ec74239_2838_1_365 P C ec74239_2838_1_114 (ec74239_2838_1_113 P C) (ec74239_2838_1_338 P C) (ec74239_2838_1_421 P C)

theorem ec74239_2838_1_426 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (C : OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.Setup P), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 6528849103574016) ec74239_2838_1_145 (ec74239_2838_1_360 P C) ec74239_2838_1_114 (ec74239_2838_1_338 P C) :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (C : OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.Setup P) ↦ ec74239_2838_1_363 P C ec74239_2838_1_114 (ec74239_2838_1_113 P C) (ec74239_2838_1_338 P C) (ec74239_2838_1_421 P C)

theorem ec74239_2838_1_427 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (C : OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.Setup P), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 6528849103574016) ec74239_2838_1_145 (ec74239_2838_1_360 P C)) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg (ec74239_2838_1_113 P C)) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.neg ec74239_2838_1_145 ec74239_2838_1_114) :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (C : OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.Setup P) ↦ ec74239_2838_1_361 P C ec74239_2838_1_114 (ec74239_2838_1_113 P C) (ec74239_2838_1_338 P C) (ec74239_2838_1_421 P C)

theorem ec74239_2838_1_428 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (C : OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.Setup P), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec74239_2838_1_364 P C) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.add (ec74239_2838_1_91 P) (ec74239_2838_1_48 P C)) ec74239_2838_1_279 → @Eq.{1} Real (ec74239_2838_1_113 P C) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.add (ec74239_2838_1_91 P) (ec74239_2838_1_48 P C)) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec74239_2838_1_364 P C) (Nat.add ec74239_2838_1_211 ec74239_2838_1_279) Bool.false :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (C : OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.Setup P) ↦ ec74239_2838_1_370 P C (ec74239_2838_1_113 P C) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.add (ec74239_2838_1_91 P) (ec74239_2838_1_48 P C)) ec74239_2838_1_211 ec74239_2838_1_279 (ec74239_2838_1_427 P C)

theorem ec74239_2838_1_429 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (C : OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.Setup P), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 6528849103574016) ec74239_2838_1_145 (ec74239_2838_1_360 P C)) (ec74239_2838_1_100 P) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.pos ec74239_2838_1_145 ec74239_2838_1_110) :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (C : OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.Setup P) ↦ ec74239_2838_1_365 P C ec74239_2838_1_110 (ec74239_2838_1_100 P) (ec74239_2838_1_336 P C) (ec74239_2838_1_426 P C)

theorem ec74239_2838_1_430 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (C : OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.Setup P), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 6528849103574016) ec74239_2838_1_145 (ec74239_2838_1_360 P C)) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg (ec74239_2838_1_100 P)) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.neg ec74239_2838_1_145 ec74239_2838_1_110) :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (C : OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.Setup P) ↦ ec74239_2838_1_361 P C ec74239_2838_1_110 (ec74239_2838_1_100 P) (ec74239_2838_1_336 P C) (ec74239_2838_1_426 P C)

theorem ec74239_2838_1_431 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (C : OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.Setup P), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 6528849103574016) ec74239_2838_1_145 (ec74239_2838_1_360 P C) ec74239_2838_1_110 (ec74239_2838_1_336 P C) :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (C : OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.Setup P) ↦ ec74239_2838_1_363 P C ec74239_2838_1_110 (ec74239_2838_1_100 P) (ec74239_2838_1_336 P C) (ec74239_2838_1_426 P C)

theorem ec74239_2838_1_432 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (C : OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.Setup P), @Eq.{1} Real (ec74239_2838_1_92 P) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg (ec74239_2838_1_83 P)) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec74239_2838_1_364 P C) (Nat.add ec74239_2838_1_225 ec74239_2838_1_227) Bool.false :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (C : OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.Setup P) ↦ ec74239_2838_1_398 P C (ec74239_2838_1_392 P C)

theorem ec74239_2838_1_433 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (C : OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.Setup P), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec74239_2838_1_364 P C) (Nat.add ec74239_2838_1_225 ec74239_2838_1_227) Bool.false :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (C : OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.Setup P) ↦ ec74239_2838_1_432 P C (ec74239_2838_1_87 P).1

theorem ec74239_2838_1_434 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (C : OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.Setup P), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec74239_2838_1_364 P C) (ec74239_2838_1_107 P) ec74239_2838_1_200 → @Eq.{1} Real (ec74239_2838_1_107 P) (ec74239_2838_1_100 P) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec74239_2838_1_364 P C) (Nat.add ec74239_2838_1_207 ec74239_2838_1_200) Bool.false :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (C : OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.Setup P) ↦ ec74239_2838_1_372 P C (ec74239_2838_1_100 P) (ec74239_2838_1_107 P) ec74239_2838_1_207 ec74239_2838_1_200 (ec74239_2838_1_430 P C)

theorem ec74239_2838_1_435 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (C : OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.Setup P), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 6528849103574016) ec74239_2838_1_145 (ec74239_2838_1_360 P C) ec74239_2838_1_106 (ec74239_2838_1_335 P C) :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (C : OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.Setup P) ↦ ec74239_2838_1_363 P C ec74239_2838_1_106 (ec74239_2838_1_51 P) (ec74239_2838_1_335 P C) (ec74239_2838_1_431 P C)

theorem ec74239_2838_1_436 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (C : OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.Setup P), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 6528849103574016) ec74239_2838_1_145 (ec74239_2838_1_360 P C)) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg (ec74239_2838_1_51 P)) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.neg ec74239_2838_1_145 ec74239_2838_1_106) :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (C : OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.Setup P) ↦ ec74239_2838_1_361 P C ec74239_2838_1_106 (ec74239_2838_1_51 P) (ec74239_2838_1_335 P C) (ec74239_2838_1_431 P C)

theorem ec74239_2838_1_437 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (C : OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.Setup P), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 6528849103574016) ec74239_2838_1_145 (ec74239_2838_1_360 P C)) (ec74239_2838_1_51 P) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.pos ec74239_2838_1_145 ec74239_2838_1_106) :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (C : OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.Setup P) ↦ ec74239_2838_1_365 P C ec74239_2838_1_106 (ec74239_2838_1_51 P) (ec74239_2838_1_335 P C) (ec74239_2838_1_431 P C)

theorem ec74239_2838_1_438 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (C : OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.Setup P), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec74239_2838_1_364 P C) (Nat.mul (Nat.succ (nat_lit 1638399)) ec74239_2838_1_293) Bool.false :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (C : OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.Setup P) ↦ ec74239_2838_1_368 P C ec74239_2838_1_293 Bool.false (nat_lit 1638399) (ec74239_2838_1_433 P C)

theorem ec74239_2838_1_439 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (C : OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.Setup P), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec74239_2838_1_364 P C) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale (nat_lit 65536) (ec74239_2838_1_51 P))) (Nat.mul (nat_lit 65536) ec74239_2838_1_205) :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (C : OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.Setup P) ↦ ec74239_2838_1_367 P C (ec74239_2838_1_51 P) ec74239_2838_1_205 (nat_lit 65536) (ec74239_2838_1_436 P C)

theorem ec74239_2838_1_440 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (C : OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.Setup P), @Eq.{1} Real (ec74239_2838_1_126 P C) (ec74239_2838_1_113 P C) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec74239_2838_1_364 P C) (Nat.add ec74239_2838_1_240 ec74239_2838_1_210) Bool.false :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (C : OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.Setup P) ↦ ec74239_2838_1_370 P C (ec74239_2838_1_126 P C) (ec74239_2838_1_113 P C) ec74239_2838_1_240 ec74239_2838_1_210 (ec74239_2838_1_361 P C ec74239_2838_1_143 (ec74239_2838_1_126 P C) (ec74239_2838_1_357 P C) (ec74239_2838_1_362 P C)) (ec74239_2838_1_425 P C)

theorem ec74239_2838_1_441 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (C : OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.Setup P), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec74239_2838_1_364 P C) (Nat.add ec74239_2838_1_240 ec74239_2838_1_210) Bool.false :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (C : OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.Setup P) ↦ ec74239_2838_1_440 P C (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.compareEq Bool.false (ec74239_2838_1_124 P C) (ec74239_2838_1_108 P C) ((ec74239_2838_1_121 P C).2 ((ec74239_2838_1_101 P C).1 (ec74239_2838_1_125 P) (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.nat_rules (ec74239_2838_1_11 P C)).1)))

theorem ec74239_2838_1_442 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (C : OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.Setup P), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 6528849103574016) ec74239_2838_1_145 (ec74239_2838_1_360 P C)) (ec74239_2838_1_151 P) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.pos ec74239_2838_1_145 ec74239_2838_1_99) :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (C : OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.Setup P) ↦ ec74239_2838_1_365 P C ec74239_2838_1_99 (ec74239_2838_1_151 P) (ec74239_2838_1_333 P C) (ec74239_2838_1_435 P C)

theorem ec74239_2838_1_443 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (C : OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.Setup P), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 6528849103574016) ec74239_2838_1_145 (ec74239_2838_1_360 P C) ec74239_2838_1_99 (ec74239_2838_1_333 P C) :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (C : OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.Setup P) ↦ ec74239_2838_1_363 P C ec74239_2838_1_99 (ec74239_2838_1_151 P) (ec74239_2838_1_333 P C) (ec74239_2838_1_435 P C)

theorem ec74239_2838_1_444 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (C : OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.Setup P), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 6528849103574016) ec74239_2838_1_145 (ec74239_2838_1_360 P C)) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg (ec74239_2838_1_151 P)) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.neg ec74239_2838_1_145 ec74239_2838_1_99) :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (C : OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.Setup P) ↦ ec74239_2838_1_361 P C ec74239_2838_1_99 (ec74239_2838_1_151 P) (ec74239_2838_1_333 P C) (ec74239_2838_1_435 P C)

theorem ec74239_2838_1_445 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (C : OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.Setup P), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec74239_2838_1_364 P C) ec74239_2838_1_277 Bool.false → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec74239_2838_1_364 P C) (Nat.add ec74239_2838_1_294 ec74239_2838_1_277) (Bool.or Bool.false Bool.false) :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (C : OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.Setup P) ↦ ec74239_2838_1_374 P C ec74239_2838_1_294 ec74239_2838_1_277 Bool.false Bool.false (ec74239_2838_1_438 P C)

theorem ec74239_2838_1_446 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (C : OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.Setup P), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec74239_2838_1_364 P C) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.add (ec74239_2838_1_32 P) ec74239_2838_1_47) ec74239_2838_1_246 → @LT.lt.{0} Real Real.instLT (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale (nat_lit 65536) (ec74239_2838_1_51 P)) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.add (ec74239_2838_1_32 P) ec74239_2838_1_47) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec74239_2838_1_364 P C) (Nat.add ec74239_2838_1_208 ec74239_2838_1_246) Bool.true :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (C : OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.Setup P) ↦ ec74239_2838_1_369 P C (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale (nat_lit 65536) (ec74239_2838_1_51 P)) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.add (ec74239_2838_1_32 P) ec74239_2838_1_47) ec74239_2838_1_208 ec74239_2838_1_246 (ec74239_2838_1_439 P C)

theorem ec74239_2838_1_447 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (C : OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.Setup P), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec74239_2838_1_364 P C) (Nat.mul (Nat.succ (nat_lit 1638399)) ec74239_2838_1_290) Bool.false :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (C : OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.Setup P) ↦ ec74239_2838_1_368 P C ec74239_2838_1_290 Bool.false (nat_lit 1638399) (ec74239_2838_1_441 P C)

theorem ec74239_2838_1_448 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (C : OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.Setup P), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec74239_2838_1_364 P C) (ec74239_2838_1_51 P) ec74239_2838_1_204 → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec74239_2838_1_364 P C) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.add (ec74239_2838_1_151 P) (ec74239_2838_1_51 P)) (Nat.add ec74239_2838_1_202 ec74239_2838_1_204) :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (C : OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.Setup P) ↦ ec74239_2838_1_366 P C (ec74239_2838_1_151 P) (ec74239_2838_1_51 P) ec74239_2838_1_202 ec74239_2838_1_204 (ec74239_2838_1_442 P C)

theorem ec74239_2838_1_449 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (C : OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.Setup P), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec74239_2838_1_364 P C) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.add (ec74239_2838_1_115 P) ec74239_2838_1_15) ec74239_2838_1_284 → @Eq.{1} Real (ec74239_2838_1_151 P) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.add (ec74239_2838_1_115 P) ec74239_2838_1_15) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec74239_2838_1_364 P C) (Nat.add ec74239_2838_1_203 ec74239_2838_1_284) Bool.false :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (C : OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.Setup P) ↦ ec74239_2838_1_370 P C (ec74239_2838_1_151 P) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.add (ec74239_2838_1_115 P) ec74239_2838_1_15) ec74239_2838_1_203 ec74239_2838_1_284 (ec74239_2838_1_444 P C)

theorem ec74239_2838_1_450 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (C : OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.Setup P), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 6528849103574016) ec74239_2838_1_145 (ec74239_2838_1_360 P C) ec74239_2838_1_98 (ec74239_2838_1_331 P C) :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (C : OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.Setup P) ↦ ec74239_2838_1_363 P C ec74239_2838_1_98 (ec74239_2838_1_107 P) (ec74239_2838_1_331 P C) (ec74239_2838_1_443 P C)

theorem ec74239_2838_1_451 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (C : OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.Setup P), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 6528849103574016) ec74239_2838_1_145 (ec74239_2838_1_360 P C)) (ec74239_2838_1_107 P) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.pos ec74239_2838_1_145 ec74239_2838_1_98) :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (C : OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.Setup P) ↦ ec74239_2838_1_365 P C ec74239_2838_1_98 (ec74239_2838_1_107 P) (ec74239_2838_1_331 P C) (ec74239_2838_1_443 P C)

theorem ec74239_2838_1_452 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (C : OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.Setup P), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 6528849103574016) ec74239_2838_1_145 (ec74239_2838_1_360 P C)) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg (ec74239_2838_1_107 P)) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.neg ec74239_2838_1_145 ec74239_2838_1_98) :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (C : OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.Setup P) ↦ ec74239_2838_1_361 P C ec74239_2838_1_98 (ec74239_2838_1_107 P) (ec74239_2838_1_331 P C) (ec74239_2838_1_443 P C)

theorem ec74239_2838_1_453 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (C : OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.Setup P), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec74239_2838_1_364 P C) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg (ec74239_2838_1_50 P C)) ec74239_2838_1_194 → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec74239_2838_1_364 P C) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.add (ec74239_2838_1_107 P) (ec74239_2838_1_50 P C))) (Nat.add ec74239_2838_1_199 ec74239_2838_1_194) :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (C : OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.Setup P) ↦ ec74239_2838_1_375 P C (ec74239_2838_1_107 P) (ec74239_2838_1_50 P C) ec74239_2838_1_199 ec74239_2838_1_194 (ec74239_2838_1_452 P C)

theorem ec74239_2838_1_454 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (C : OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.Setup P), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 6528849103574016) ec74239_2838_1_145 (ec74239_2838_1_360 P C)) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg (ec74239_2838_1_130 P C)) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.neg ec74239_2838_1_145 ec74239_2838_1_95) :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (C : OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.Setup P) ↦ ec74239_2838_1_361 P C ec74239_2838_1_95 (ec74239_2838_1_130 P C) (ec74239_2838_1_325 P C) (ec74239_2838_1_450 P C)

theorem ec74239_2838_1_455 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (C : OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.Setup P), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 6528849103574016) ec74239_2838_1_145 (ec74239_2838_1_360 P C) ec74239_2838_1_95 (ec74239_2838_1_325 P C) :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (C : OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.Setup P) ↦ ec74239_2838_1_363 P C ec74239_2838_1_95 (ec74239_2838_1_130 P C) (ec74239_2838_1_325 P C) (ec74239_2838_1_450 P C)

theorem ec74239_2838_1_456 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (C : OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.Setup P), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 6528849103574016) ec74239_2838_1_145 (ec74239_2838_1_360 P C)) (ec74239_2838_1_130 P C) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.pos ec74239_2838_1_145 ec74239_2838_1_95) :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (C : OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.Setup P) ↦ ec74239_2838_1_365 P C ec74239_2838_1_95 (ec74239_2838_1_130 P C) (ec74239_2838_1_325 P C) (ec74239_2838_1_450 P C)

theorem ec74239_2838_1_457 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (C : OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.Setup P), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec74239_2838_1_364 P C) (ec74239_2838_1_132 P C) ec74239_2838_1_237 → @LT.lt.{0} Real Real.instLT (ec74239_2838_1_130 P C) (ec74239_2838_1_132 P C) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec74239_2838_1_364 P C) (Nat.add ec74239_2838_1_198 ec74239_2838_1_237) Bool.true :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (C : OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.Setup P) ↦ ec74239_2838_1_369 P C (ec74239_2838_1_130 P C) (ec74239_2838_1_132 P C) ec74239_2838_1_198 ec74239_2838_1_237 (ec74239_2838_1_454 P C)

theorem ec74239_2838_1_458 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (C : OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.Setup P), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 6528849103574016) ec74239_2838_1_145 (ec74239_2838_1_360 P C)) (ec74239_2838_1_50 P C) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.pos ec74239_2838_1_145 ec74239_2838_1_93) :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (C : OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.Setup P) ↦ ec74239_2838_1_365 P C ec74239_2838_1_93 (ec74239_2838_1_50 P C) (ec74239_2838_1_321 P C) (ec74239_2838_1_455 P C)

theorem ec74239_2838_1_459 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (C : OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.Setup P), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 6528849103574016) ec74239_2838_1_145 (ec74239_2838_1_360 P C)) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg (ec74239_2838_1_50 P C)) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.neg ec74239_2838_1_145 ec74239_2838_1_93) :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (C : OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.Setup P) ↦ ec74239_2838_1_361 P C ec74239_2838_1_93 (ec74239_2838_1_50 P C) (ec74239_2838_1_321 P C) (ec74239_2838_1_455 P C)

theorem ec74239_2838_1_460 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (C : OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.Setup P), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 6528849103574016) ec74239_2838_1_145 (ec74239_2838_1_360 P C) ec74239_2838_1_93 (ec74239_2838_1_321 P C) :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (C : OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.Setup P) ↦ ec74239_2838_1_363 P C ec74239_2838_1_93 (ec74239_2838_1_50 P C) (ec74239_2838_1_321 P C) (ec74239_2838_1_455 P C)

theorem ec74239_2838_1_461 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (C : OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.Setup P), @Eq.{1} Real (ec74239_2838_1_115 P) (ec74239_2838_1_92 P) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec74239_2838_1_364 P C) (Nat.add ec74239_2838_1_216 ec74239_2838_1_226) Bool.false :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (C : OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.Setup P) ↦ ec74239_2838_1_414 P C (ec74239_2838_1_397 P C)

theorem ec74239_2838_1_462 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (C : OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.Setup P), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec74239_2838_1_364 P C) (Nat.add ec74239_2838_1_216 ec74239_2838_1_226) Bool.false :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (C : OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.Setup P) ↦ ec74239_2838_1_461 P C (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.compareEq Bool.false (ec74239_2838_1_112 P) (ec74239_2838_1_88 P) (ec74239_2838_1_206 P))

theorem ec74239_2838_1_463 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (C : OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.Setup P), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 6528849103574016) ec74239_2838_1_145 (ec74239_2838_1_360 P C)) (ec74239_2838_1_175 P) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.pos ec74239_2838_1_145 ec74239_2838_1_89) :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (C : OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.Setup P) ↦ ec74239_2838_1_365 P C ec74239_2838_1_89 (ec74239_2838_1_175 P) (ec74239_2838_1_314 P C) (ec74239_2838_1_460 P C)

theorem ec74239_2838_1_464 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (C : OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.Setup P), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 6528849103574016) ec74239_2838_1_145 (ec74239_2838_1_360 P C)) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg (ec74239_2838_1_175 P)) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.neg ec74239_2838_1_145 ec74239_2838_1_89) :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (C : OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.Setup P) ↦ ec74239_2838_1_361 P C ec74239_2838_1_89 (ec74239_2838_1_175 P) (ec74239_2838_1_314 P C) (ec74239_2838_1_460 P C)

theorem ec74239_2838_1_465 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (C : OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.Setup P), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 6528849103574016) ec74239_2838_1_145 (ec74239_2838_1_360 P C) ec74239_2838_1_89 (ec74239_2838_1_314 P C) :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (C : OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.Setup P) ↦ ec74239_2838_1_363 P C ec74239_2838_1_89 (ec74239_2838_1_175 P) (ec74239_2838_1_314 P C) (ec74239_2838_1_460 P C)

theorem ec74239_2838_1_466 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (C : OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.Setup P), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec74239_2838_1_364 P C) (Nat.mul (Nat.succ (nat_lit 1638399)) ec74239_2838_1_287) Bool.false :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (C : OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.Setup P) ↦ ec74239_2838_1_368 P C ec74239_2838_1_287 Bool.false (nat_lit 1638399) (ec74239_2838_1_462 P C)

theorem ec74239_2838_1_467 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (C : OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.Setup P), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec74239_2838_1_364 P C) (ec74239_2838_1_50 P C) ec74239_2838_1_195 → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec74239_2838_1_364 P C) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.add (ec74239_2838_1_175 P) (ec74239_2838_1_50 P C)) (Nat.add ec74239_2838_1_192 ec74239_2838_1_195) :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (C : OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.Setup P) ↦ ec74239_2838_1_366 P C (ec74239_2838_1_175 P) (ec74239_2838_1_50 P C) ec74239_2838_1_192 ec74239_2838_1_195 (ec74239_2838_1_463 P C)

theorem ec74239_2838_1_468 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (C : OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.Setup P), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 6528849103574016) ec74239_2838_1_145 (ec74239_2838_1_360 P C) ec74239_2838_1_80 (ec74239_2838_1_286 P) :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (C : OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.Setup P) ↦ ec74239_2838_1_363 P C ec74239_2838_1_80 (ec74239_2838_1_196 P C) (ec74239_2838_1_286 P) (ec74239_2838_1_465 P C)

theorem ec74239_2838_1_469 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (C : OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.Setup P), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 6528849103574016) ec74239_2838_1_145 (ec74239_2838_1_360 P C)) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg (ec74239_2838_1_196 P C)) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.neg ec74239_2838_1_145 ec74239_2838_1_80) :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (C : OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.Setup P) ↦ ec74239_2838_1_361 P C ec74239_2838_1_80 (ec74239_2838_1_196 P C) (ec74239_2838_1_286 P) (ec74239_2838_1_465 P C)

theorem ec74239_2838_1_470 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (C : OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.Setup P), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 6528849103574016) ec74239_2838_1_145 (ec74239_2838_1_360 P C)) (ec74239_2838_1_196 P C) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.pos ec74239_2838_1_145 ec74239_2838_1_80) :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (C : OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.Setup P) ↦ ec74239_2838_1_365 P C ec74239_2838_1_80 (ec74239_2838_1_196 P C) (ec74239_2838_1_286 P) (ec74239_2838_1_465 P C)

theorem ec74239_2838_1_471 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (C : OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.Setup P), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec74239_2838_1_364 P C) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.add (ec74239_2838_1_151 P) (ec74239_2838_1_51 P)) ec74239_2838_1_270 → @Eq.{1} Real (ec74239_2838_1_175 P) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.add (ec74239_2838_1_151 P) (ec74239_2838_1_51 P)) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec74239_2838_1_364 P C) (Nat.add ec74239_2838_1_190 ec74239_2838_1_270) Bool.false :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (C : OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.Setup P) ↦ ec74239_2838_1_370 P C (ec74239_2838_1_175 P) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.add (ec74239_2838_1_151 P) (ec74239_2838_1_51 P)) ec74239_2838_1_190 ec74239_2838_1_270 (ec74239_2838_1_464 P C)

theorem ec74239_2838_1_472 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (C : OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.Setup P), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 6528849103574016) ec74239_2838_1_145 (ec74239_2838_1_360 P C)) (ec74239_2838_1_26 P) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.pos ec74239_2838_1_145 ec74239_2838_1_74) :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (C : OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.Setup P) ↦ ec74239_2838_1_365 P C ec74239_2838_1_74 (ec74239_2838_1_26 P) (ec74239_2838_1_273 P) (ec74239_2838_1_468 P C)

theorem ec74239_2838_1_473 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (C : OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.Setup P), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 6528849103574016) ec74239_2838_1_145 (ec74239_2838_1_360 P C)) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg (ec74239_2838_1_26 P)) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.neg ec74239_2838_1_145 ec74239_2838_1_74) :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (C : OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.Setup P) ↦ ec74239_2838_1_361 P C ec74239_2838_1_74 (ec74239_2838_1_26 P) (ec74239_2838_1_273 P) (ec74239_2838_1_468 P C)

theorem ec74239_2838_1_474 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (C : OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.Setup P), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 6528849103574016) ec74239_2838_1_145 (ec74239_2838_1_360 P C) ec74239_2838_1_74 (ec74239_2838_1_273 P) :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (C : OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.Setup P) ↦ ec74239_2838_1_363 P C ec74239_2838_1_74 (ec74239_2838_1_26 P) (ec74239_2838_1_273 P) (ec74239_2838_1_468 P C)

theorem ec74239_2838_1_475 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (C : OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.Setup P), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec74239_2838_1_364 P C) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.add (ec74239_2838_1_175 P) (ec74239_2838_1_50 P C)) ec74239_2838_1_258 → @Eq.{1} Real (ec74239_2838_1_196 P C) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.add (ec74239_2838_1_175 P) (ec74239_2838_1_50 P C)) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec74239_2838_1_364 P C) (Nat.add ec74239_2838_1_188 ec74239_2838_1_258) Bool.false :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (C : OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.Setup P) ↦ ec74239_2838_1_370 P C (ec74239_2838_1_196 P C) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.add (ec74239_2838_1_175 P) (ec74239_2838_1_50 P C)) ec74239_2838_1_188 ec74239_2838_1_258 (ec74239_2838_1_469 P C)

theorem ec74239_2838_1_476 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (C : OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.Setup P), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec74239_2838_1_364 P C) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.add (ec74239_2838_1_115 P) ec74239_2838_1_15) (Nat.add ec74239_2838_1_217 ec74239_2838_1_220) :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (C : OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.Setup P) ↦ ec74239_2838_1_413 P C (ec74239_2838_1_403 P C)

theorem ec74239_2838_1_477 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (C : OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.Setup P), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec74239_2838_1_364 P C) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale (nat_lit 3) (ec74239_2838_1_26 P))) (Nat.mul (nat_lit 3) ec74239_2838_1_182) :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (C : OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.Setup P) ↦ ec74239_2838_1_376 P C (nat_lit 3) (ec74239_2838_1_473 P C)

theorem ec74239_2838_1_478 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (C : OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.Setup P), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec74239_2838_1_364 P C) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale (nat_lit 300) (ec74239_2838_1_26 P))) (Nat.mul (nat_lit 300) ec74239_2838_1_182) :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (C : OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.Setup P) ↦ ec74239_2838_1_376 P C (nat_lit 300) (ec74239_2838_1_473 P C)

theorem ec74239_2838_1_479 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (C : OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.Setup P), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 6528849103574016) ec74239_2838_1_145 (ec74239_2838_1_360 P C) ec74239_2838_1_69 (ec74239_2838_1_251 P) :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (C : OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.Setup P) ↦ ec74239_2838_1_363 P C ec74239_2838_1_69 (ec74239_2838_1_86 P) (ec74239_2838_1_251 P) (ec74239_2838_1_474 P C)

theorem ec74239_2838_1_480 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (C : OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.Setup P), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 6528849103574016) ec74239_2838_1_145 (ec74239_2838_1_360 P C)) (ec74239_2838_1_86 P) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.pos ec74239_2838_1_145 ec74239_2838_1_69) :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (C : OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.Setup P) ↦ ec74239_2838_1_365 P C ec74239_2838_1_69 (ec74239_2838_1_86 P) (ec74239_2838_1_251 P) (ec74239_2838_1_474 P C)

theorem ec74239_2838_1_481 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (C : OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.Setup P), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 6528849103574016) ec74239_2838_1_145 (ec74239_2838_1_360 P C)) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg (ec74239_2838_1_86 P)) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.neg ec74239_2838_1_145 ec74239_2838_1_69) :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (C : OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.Setup P) ↦ ec74239_2838_1_361 P C ec74239_2838_1_69 (ec74239_2838_1_86 P) (ec74239_2838_1_251 P) (ec74239_2838_1_474 P C)

theorem ec74239_2838_1_482 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (C : OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.Setup P), @LT.lt.{0} Real Real.instLT (ec74239_2838_1_130 P C) (ec74239_2838_1_132 P C) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec74239_2838_1_364 P C) (Nat.add ec74239_2838_1_198 ec74239_2838_1_237) Bool.true :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (C : OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.Setup P) ↦ ec74239_2838_1_457 P C (ec74239_2838_1_365 P C ec74239_2838_1_142 (ec74239_2838_1_132 P C) (ec74239_2838_1_356 P C) (ec74239_2838_1_380 P C))

theorem ec74239_2838_1_483 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (C : OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.Setup P), @Eq.{1} Real (ec74239_2838_1_91 P) (ec74239_2838_1_76 P) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec74239_2838_1_364 P C) (Nat.add ec74239_2838_1_213 ec74239_2838_1_223) Bool.false :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (C : OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.Setup P) ↦ ec74239_2838_1_424 P C (ec74239_2838_1_399 P C)

theorem ec74239_2838_1_484 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (C : OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.Setup P), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec74239_2838_1_364 P C) (Nat.add ec74239_2838_1_213 ec74239_2838_1_223) Bool.false :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (C : OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.Setup P) ↦ ec74239_2838_1_483 P C (ec74239_2838_1_82 P).2

theorem ec74239_2838_1_485 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (C : OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.Setup P), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec74239_2838_1_364 P C) (ec74239_2838_1_86 P) ec74239_2838_1_180 → @Eq.{1} Real (ec74239_2838_1_86 P) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale (nat_lit 300) (ec74239_2838_1_26 P)) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec74239_2838_1_364 P C) (Nat.add ec74239_2838_1_185 ec74239_2838_1_180) Bool.false :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (C : OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.Setup P) ↦ ec74239_2838_1_372 P C (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale (nat_lit 300) (ec74239_2838_1_26 P)) (ec74239_2838_1_86 P) ec74239_2838_1_185 ec74239_2838_1_180 (ec74239_2838_1_478 P C)

theorem ec74239_2838_1_486 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (C : OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.Setup P), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec74239_2838_1_364 P C) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale (nat_lit 65536) (ec74239_2838_1_86 P))) (Nat.mul (nat_lit 65536) ec74239_2838_1_181) :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (C : OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.Setup P) ↦ ec74239_2838_1_367 P C (ec74239_2838_1_86 P) ec74239_2838_1_181 (nat_lit 65536) (ec74239_2838_1_481 P C)

theorem ec74239_2838_1_487 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (C : OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.Setup P), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec74239_2838_1_364 P C) (ec74239_2838_1_83 P) ec74239_2838_1_228 → @Eq.{1} Real (ec74239_2838_1_83 P) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale (nat_lit 3) (ec74239_2838_1_26 P)) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec74239_2838_1_364 P C) (Nat.add ec74239_2838_1_186 ec74239_2838_1_228) Bool.false :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (C : OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.Setup P) ↦ ec74239_2838_1_372 P C (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale (nat_lit 3) (ec74239_2838_1_26 P)) (ec74239_2838_1_83 P) ec74239_2838_1_186 ec74239_2838_1_228 (ec74239_2838_1_477 P C)

theorem ec74239_2838_1_488 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (C : OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.Setup P), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 6528849103574016) ec74239_2838_1_145 (ec74239_2838_1_360 P C) ec74239_2838_1_68 (ec74239_2838_1_241 P) :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (C : OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.Setup P) ↦ ec74239_2838_1_363 P C ec74239_2838_1_68 (ec74239_2838_1_32 P) (ec74239_2838_1_241 P) (ec74239_2838_1_479 P C)

theorem ec74239_2838_1_489 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (C : OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.Setup P), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 6528849103574016) ec74239_2838_1_145 (ec74239_2838_1_360 P C)) (ec74239_2838_1_32 P) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.pos ec74239_2838_1_145 ec74239_2838_1_68) :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (C : OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.Setup P) ↦ ec74239_2838_1_365 P C ec74239_2838_1_68 (ec74239_2838_1_32 P) (ec74239_2838_1_241 P) (ec74239_2838_1_479 P C)

theorem ec74239_2838_1_490 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (C : OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.Setup P), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 6528849103574016) ec74239_2838_1_145 (ec74239_2838_1_360 P C)) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg (ec74239_2838_1_32 P)) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.neg ec74239_2838_1_145 ec74239_2838_1_68) :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (C : OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.Setup P) ↦ ec74239_2838_1_361 P C ec74239_2838_1_68 (ec74239_2838_1_32 P) (ec74239_2838_1_241 P) (ec74239_2838_1_479 P C)

theorem ec74239_2838_1_491 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (C : OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.Setup P), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec74239_2838_1_364 P C) (Nat.mul (Nat.succ (nat_lit 1638399)) ec74239_2838_1_282) Bool.false :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (C : OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.Setup P) ↦ ec74239_2838_1_368 P C ec74239_2838_1_282 Bool.false (nat_lit 1638399) (ec74239_2838_1_484 P C)

theorem ec74239_2838_1_492 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (C : OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.Setup P), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 6528849103574016) ec74239_2838_1_145 (ec74239_2838_1_360 P C) ec74239_2838_1_65 (ec74239_2838_1_218 P) :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (C : OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.Setup P) ↦ ec74239_2838_1_363 P C ec74239_2838_1_65 ec74239_2838_1_19 (ec74239_2838_1_218 P) (ec74239_2838_1_488 P C)

theorem ec74239_2838_1_493 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (C : OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.Setup P), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 6528849103574016) ec74239_2838_1_145 (ec74239_2838_1_360 P C)) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg ec74239_2838_1_19) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.neg ec74239_2838_1_145 ec74239_2838_1_65) :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (C : OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.Setup P) ↦ ec74239_2838_1_361 P C ec74239_2838_1_65 ec74239_2838_1_19 (ec74239_2838_1_218 P) (ec74239_2838_1_488 P C)

theorem ec74239_2838_1_494 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (C : OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.Setup P), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 6528849103574016) ec74239_2838_1_145 (ec74239_2838_1_360 P C)) ec74239_2838_1_19 (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.pos ec74239_2838_1_145 ec74239_2838_1_65) :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (C : OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.Setup P) ↦ ec74239_2838_1_365 P C ec74239_2838_1_65 ec74239_2838_1_19 (ec74239_2838_1_218 P) (ec74239_2838_1_488 P C)

theorem ec74239_2838_1_495 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (C : OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.Setup P), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec74239_2838_1_364 P C) ec74239_2838_1_47 ec74239_2838_1_157 → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec74239_2838_1_364 P C) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.add (ec74239_2838_1_32 P) ec74239_2838_1_47) (Nat.add ec74239_2838_1_178 ec74239_2838_1_157) :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (C : OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.Setup P) ↦ ec74239_2838_1_366 P C (ec74239_2838_1_32 P) ec74239_2838_1_47 ec74239_2838_1_178 ec74239_2838_1_157 (ec74239_2838_1_489 P C)

theorem ec74239_2838_1_496 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (C : OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.Setup P), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec74239_2838_1_364 P C) (OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters.X P) ec74239_2838_1_169 → @LE.le.{0} Real Real.instLE (ec74239_2838_1_32 P) (OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters.X P) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec74239_2838_1_364 P C) (Nat.add ec74239_2838_1_177 ec74239_2838_1_169) Bool.false :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (C : OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.Setup P) ↦ ec74239_2838_1_373 P C (ec74239_2838_1_32 P) (OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters.X P) ec74239_2838_1_177 ec74239_2838_1_169 (ec74239_2838_1_490 P C)

theorem ec74239_2838_1_497 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (C : OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.Setup P), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec74239_2838_1_364 P C) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.add (ec74239_2838_1_75 P) ec74239_2838_1_47) ec74239_2838_1_244 → @LT.lt.{0} Real Real.instLT (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale (nat_lit 65536) (ec74239_2838_1_86 P)) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.add (ec74239_2838_1_75 P) ec74239_2838_1_47) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec74239_2838_1_364 P C) (Nat.add ec74239_2838_1_184 ec74239_2838_1_244) Bool.true :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (C : OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.Setup P) ↦ ec74239_2838_1_369 P C (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale (nat_lit 65536) (ec74239_2838_1_86 P)) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.add (ec74239_2838_1_75 P) ec74239_2838_1_47) ec74239_2838_1_184 ec74239_2838_1_244 (ec74239_2838_1_486 P C)

theorem ec74239_2838_1_498 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (C : OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.Setup P), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec74239_2838_1_364 P C) ec74239_2838_1_289 Bool.false → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec74239_2838_1_364 P C) (Nat.add ec74239_2838_1_285 ec74239_2838_1_289) (Bool.or Bool.false Bool.false) :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (C : OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.Setup P) ↦ ec74239_2838_1_374 P C ec74239_2838_1_285 ec74239_2838_1_289 Bool.false Bool.false (ec74239_2838_1_491 P C)

theorem ec74239_2838_1_499 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (C : OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.Setup P), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec74239_2838_1_364 P C) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale (nat_lit 256) ec74239_2838_1_19) (Nat.mul (nat_lit 256) ec74239_2838_1_174) :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (C : OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.Setup P) ↦ ec74239_2838_1_371 P C ec74239_2838_1_19 ec74239_2838_1_174 (nat_lit 256) (ec74239_2838_1_494 P C)

theorem ec74239_2838_1_500 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (C : OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.Setup P), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec74239_2838_1_364 P C) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale (nat_lit 6) ec74239_2838_1_19)) (Nat.mul (nat_lit 6) ec74239_2838_1_171) :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (C : OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.Setup P) ↦ ec74239_2838_1_367 P C ec74239_2838_1_19 ec74239_2838_1_171 (nat_lit 6) (ec74239_2838_1_493 P C)

theorem ec74239_2838_1_501 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (C : OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.Setup P), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 6528849103574016) ec74239_2838_1_145 (ec74239_2838_1_360 P C)) (OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters.X P) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.pos ec74239_2838_1_145 ec74239_2838_1_61) :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (C : OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.Setup P) ↦ ec74239_2838_1_365 P C ec74239_2838_1_61 (OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters.X P) (ec74239_2838_1_201 P) (ec74239_2838_1_492 P C)

theorem ec74239_2838_1_502 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (C : OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.Setup P), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 6528849103574016) ec74239_2838_1_145 (ec74239_2838_1_360 P C) ec74239_2838_1_61 (ec74239_2838_1_201 P) :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (C : OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.Setup P) ↦ ec74239_2838_1_363 P C ec74239_2838_1_61 (OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters.X P) (ec74239_2838_1_201 P) (ec74239_2838_1_492 P C)

theorem ec74239_2838_1_503 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (C : OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.Setup P), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 6528849103574016) ec74239_2838_1_145 (ec74239_2838_1_360 P C)) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg (OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters.X P)) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.neg ec74239_2838_1_145 ec74239_2838_1_61) :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (C : OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.Setup P) ↦ ec74239_2838_1_361 P C ec74239_2838_1_61 (OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters.X P) (ec74239_2838_1_201 P) (ec74239_2838_1_492 P C)

theorem ec74239_2838_1_504 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (C : OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.Setup P), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec74239_2838_1_364 P C) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale (nat_lit 10) (OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters.X P))) (Nat.mul (nat_lit 10) ec74239_2838_1_168) :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (C : OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.Setup P) ↦ ec74239_2838_1_367 P C (OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters.X P) ec74239_2838_1_168 (nat_lit 10) (ec74239_2838_1_503 P C)

theorem ec74239_2838_1_505 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (C : OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.Setup P), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec74239_2838_1_364 P C) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale (nat_lit 9) (OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters.X P)) (Nat.mul (nat_lit 9) ec74239_2838_1_169) :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (C : OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.Setup P) ↦ ec74239_2838_1_371 P C (OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters.X P) ec74239_2838_1_169 (nat_lit 9) (ec74239_2838_1_501 P C)

theorem ec74239_2838_1_506 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (C : OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.Setup P), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 6528849103574016) ec74239_2838_1_145 (ec74239_2838_1_360 P C)) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg (ec74239_2838_1_75 P)) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.neg ec74239_2838_1_145 ec74239_2838_1_53) :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (C : OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.Setup P) ↦ ec74239_2838_1_361 P C ec74239_2838_1_53 (ec74239_2838_1_75 P) ec74239_2838_1_146 (ec74239_2838_1_502 P C)

theorem ec74239_2838_1_507 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (C : OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.Setup P), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 6528849103574016) ec74239_2838_1_145 (ec74239_2838_1_360 P C) ec74239_2838_1_53 ec74239_2838_1_146 :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (C : OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.Setup P) ↦ ec74239_2838_1_363 P C ec74239_2838_1_53 (ec74239_2838_1_75 P) ec74239_2838_1_146 (ec74239_2838_1_502 P C)

theorem ec74239_2838_1_508 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (C : OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.Setup P), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 6528849103574016) ec74239_2838_1_145 (ec74239_2838_1_360 P C)) (ec74239_2838_1_75 P) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.pos ec74239_2838_1_145 ec74239_2838_1_53) :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (C : OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.Setup P) ↦ ec74239_2838_1_365 P C ec74239_2838_1_53 (ec74239_2838_1_75 P) ec74239_2838_1_146 (ec74239_2838_1_502 P C)

theorem ec74239_2838_1_509 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (C : OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.Setup P), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec74239_2838_1_364 P C) ec74239_2838_1_17 ec74239_2838_1_163 → @Eq.{1} Real ec74239_2838_1_17 (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale (nat_lit 6) ec74239_2838_1_19) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec74239_2838_1_364 P C) (Nat.add ec74239_2838_1_179 ec74239_2838_1_163) Bool.false :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (C : OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.Setup P) ↦ ec74239_2838_1_372 P C (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale (nat_lit 6) ec74239_2838_1_19) ec74239_2838_1_17 ec74239_2838_1_179 ec74239_2838_1_163 (ec74239_2838_1_500 P C)

theorem ec74239_2838_1_510 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (C : OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.Setup P), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 6528849103574016) ec74239_2838_1_145 (ec74239_2838_1_360 P C)) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg ec74239_2838_1_17) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.neg ec74239_2838_1_145 ec74239_2838_1_41) :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (C : OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.Setup P) ↦ ec74239_2838_1_361 P C ec74239_2838_1_41 ec74239_2838_1_17 ec74239_2838_1_133 (ec74239_2838_1_507 P C)

theorem ec74239_2838_1_511 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (C : OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.Setup P), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 6528849103574016) ec74239_2838_1_145 (ec74239_2838_1_360 P C) ec74239_2838_1_41 ec74239_2838_1_133 :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (C : OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.Setup P) ↦ ec74239_2838_1_363 P C ec74239_2838_1_41 ec74239_2838_1_17 ec74239_2838_1_133 (ec74239_2838_1_507 P C)

theorem ec74239_2838_1_512 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (C : OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.Setup P), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 6528849103574016) ec74239_2838_1_145 (ec74239_2838_1_360 P C)) ec74239_2838_1_17 (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.pos ec74239_2838_1_145 ec74239_2838_1_41) :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (C : OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.Setup P) ↦ ec74239_2838_1_365 P C ec74239_2838_1_41 ec74239_2838_1_17 ec74239_2838_1_133 (ec74239_2838_1_507 P C)

theorem ec74239_2838_1_513 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (C : OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.Setup P), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec74239_2838_1_364 P C) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg (ec74239_2838_1_18 P))) ec74239_2838_1_173 :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (C : OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.Setup P) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.negM (ec74239_2838_1_364 P C) (ec74239_2838_1_18 P) ec74239_2838_1_173 (ec74239_2838_1_505 P C)

theorem ec74239_2838_1_514 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (C : OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.Setup P), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec74239_2838_1_364 P C) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.add (ec74239_2838_1_91 P) (ec74239_2838_1_48 P C)) (Nat.add ec74239_2838_1_212 ec74239_2838_1_215) :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (C : OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.Setup P) ↦ ec74239_2838_1_423 P C (ec74239_2838_1_418 P C)

theorem ec74239_2838_1_515 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (C : OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.Setup P), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec74239_2838_1_364 P C) ec74239_2838_1_47 ec74239_2838_1_157 → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec74239_2838_1_364 P C) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.add (ec74239_2838_1_75 P) ec74239_2838_1_47) (Nat.add ec74239_2838_1_166 ec74239_2838_1_157) :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (C : OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.Setup P) ↦ ec74239_2838_1_366 P C (ec74239_2838_1_75 P) ec74239_2838_1_47 ec74239_2838_1_166 ec74239_2838_1_157 (ec74239_2838_1_508 P C)

theorem ec74239_2838_1_516 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (C : OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.Setup P), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec74239_2838_1_364 P C) (OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters.X P) ec74239_2838_1_169 → @LE.le.{0} Real Real.instLE (ec74239_2838_1_75 P) (OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters.X P) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec74239_2838_1_364 P C) (Nat.add ec74239_2838_1_167 ec74239_2838_1_169) Bool.false :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (C : OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.Setup P) ↦ ec74239_2838_1_373 P C (ec74239_2838_1_75 P) (OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters.X P) ec74239_2838_1_167 ec74239_2838_1_169 (ec74239_2838_1_506 P C)

theorem ec74239_2838_1_517 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (C : OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.Setup P), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 6528849103574016) ec74239_2838_1_145 (ec74239_2838_1_360 P C)) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg ec74239_2838_1_81) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.neg ec74239_2838_1_145 ec74239_2838_1_25) :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (C : OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.Setup P) ↦ ec74239_2838_1_361 P C ec74239_2838_1_25 ec74239_2838_1_81 ec74239_2838_1_78 (ec74239_2838_1_511 P C)

theorem ec74239_2838_1_518 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (C : OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.Setup P), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 6528849103574016) ec74239_2838_1_145 (ec74239_2838_1_360 P C) ec74239_2838_1_25 ec74239_2838_1_78 :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (C : OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.Setup P) ↦ ec74239_2838_1_363 P C ec74239_2838_1_25 ec74239_2838_1_81 ec74239_2838_1_78 (ec74239_2838_1_511 P C)

theorem ec74239_2838_1_519 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (C : OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.Setup P), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 6528849103574016) ec74239_2838_1_145 (ec74239_2838_1_360 P C)) ec74239_2838_1_81 (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.pos ec74239_2838_1_145 ec74239_2838_1_25) :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (C : OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.Setup P) ↦ ec74239_2838_1_365 P C ec74239_2838_1_25 ec74239_2838_1_81 ec74239_2838_1_78 (ec74239_2838_1_511 P C)

theorem ec74239_2838_1_520 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (C : OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.Setup P), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec74239_2838_1_364 P C) (ec74239_2838_1_100 P) ec74239_2838_1_209 → @Eq.{1} Real (ec74239_2838_1_100 P) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg (ec74239_2838_1_18 P)) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec74239_2838_1_364 P C) (Nat.add ec74239_2838_1_173 ec74239_2838_1_209) Bool.false :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (C : OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.Setup P) ↦ ec74239_2838_1_372 P C (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg (ec74239_2838_1_18 P)) (ec74239_2838_1_100 P) ec74239_2838_1_173 ec74239_2838_1_209 (ec74239_2838_1_513 P C)

theorem ec74239_2838_1_521 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (C : OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.Setup P), @LE.le.{0} Real Real.instLE (ec74239_2838_1_40 P) (ec74239_2838_1_26 P) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec74239_2838_1_364 P C) (Nat.add ec74239_2838_1_236 ec74239_2838_1_183) Bool.false :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (C : OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.Setup P) ↦ ec74239_2838_1_386 P C (ec74239_2838_1_472 P C)

theorem ec74239_2838_1_522 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (C : OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.Setup P), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 6528849103574016) ec74239_2838_1_145 (ec74239_2838_1_360 P C) ec74239_2838_1_10 ec74239_2838_1_59 :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (C : OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.Setup P) ↦ ec74239_2838_1_363 P C ec74239_2838_1_10 ec74239_2838_1_16 ec74239_2838_1_59 (ec74239_2838_1_518 P C)

theorem ec74239_2838_1_523 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (C : OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.Setup P), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 6528849103574016) ec74239_2838_1_145 (ec74239_2838_1_360 P C)) ec74239_2838_1_16 (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.pos ec74239_2838_1_145 ec74239_2838_1_10) :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (C : OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.Setup P) ↦ ec74239_2838_1_365 P C ec74239_2838_1_10 ec74239_2838_1_16 ec74239_2838_1_59 (ec74239_2838_1_518 P C)

theorem ec74239_2838_1_524 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (C : OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.Setup P), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 6528849103574016) ec74239_2838_1_145 (ec74239_2838_1_360 P C)) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg ec74239_2838_1_16) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.neg ec74239_2838_1_145 ec74239_2838_1_10) :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (C : OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.Setup P) ↦ ec74239_2838_1_361 P C ec74239_2838_1_10 ec74239_2838_1_16 ec74239_2838_1_59 (ec74239_2838_1_518 P C)

theorem ec74239_2838_1_525 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (C : OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.Setup P), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec74239_2838_1_364 P C) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale (nat_lit 594) ec74239_2838_1_81)) (Nat.mul (nat_lit 594) ec74239_2838_1_159) :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (C : OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.Setup P) ↦ ec74239_2838_1_367 P C ec74239_2838_1_81 ec74239_2838_1_159 (nat_lit 594) (ec74239_2838_1_517 P C)

theorem ec74239_2838_1_526 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (C : OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.Setup P), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec74239_2838_1_364 P C) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale (nat_lit 100) ec74239_2838_1_81) (Nat.mul (nat_lit 100) ec74239_2838_1_158) :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (C : OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.Setup P) ↦ ec74239_2838_1_371 P C ec74239_2838_1_81 ec74239_2838_1_158 (nat_lit 100) (ec74239_2838_1_519 P C)

theorem ec74239_2838_1_527 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (C : OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.Setup P), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec74239_2838_1_364 P C) ec74239_2838_1_15 ec74239_2838_1_220 → @Eq.{1} Real ec74239_2838_1_15 ec74239_2838_1_81 → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec74239_2838_1_364 P C) (Nat.add ec74239_2838_1_159 ec74239_2838_1_220) Bool.false :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (C : OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.Setup P) ↦ ec74239_2838_1_372 P C ec74239_2838_1_81 ec74239_2838_1_15 ec74239_2838_1_159 ec74239_2838_1_220 (ec74239_2838_1_517 P C)

theorem ec74239_2838_1_529 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (C : OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.Setup P), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 6528849103574016) ec74239_2838_1_145 (ec74239_2838_1_360 P C)) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg ec74239_2838_1_33) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.neg ec74239_2838_1_145 (nat_lit 1)) :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (C : OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.Setup P) ↦ ec74239_2838_1_361 P C (nat_lit 1) ec74239_2838_1_33 (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.nil (nat_lit 6528849103574016)) (ec74239_2838_1_522 P C)

theorem ec74239_2838_1_530 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (C : OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.Setup P), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 6528849103574016) ec74239_2838_1_145 (ec74239_2838_1_360 P C)) ec74239_2838_1_33 (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.pos ec74239_2838_1_145 (nat_lit 1)) :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (C : OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.Setup P) ↦ ec74239_2838_1_365 P C (nat_lit 1) ec74239_2838_1_33 (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.nil (nat_lit 6528849103574016)) (ec74239_2838_1_522 P C)

theorem ec74239_2838_1_531 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (C : OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.Setup P), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec74239_2838_1_364 P C) ec74239_2838_1_96 ec74239_2838_1_233 → @Eq.{1} Real ec74239_2838_1_96 ec74239_2838_1_16 → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec74239_2838_1_364 P C) (Nat.add ec74239_2838_1_155 ec74239_2838_1_233) Bool.false :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (C : OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.Setup P) ↦ ec74239_2838_1_372 P C ec74239_2838_1_16 ec74239_2838_1_96 ec74239_2838_1_155 ec74239_2838_1_233 (ec74239_2838_1_524 P C)

theorem ec74239_2838_1_532 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (C : OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.Setup P), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec74239_2838_1_364 P C) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale (nat_lit 256) ec74239_2838_1_19) ec74239_2838_1_176 → @LE.le.{0} Real Real.instLE (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale (nat_lit 594) ec74239_2838_1_81) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale (nat_lit 256) ec74239_2838_1_19) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec74239_2838_1_364 P C) (Nat.add ec74239_2838_1_164 ec74239_2838_1_176) Bool.false :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (C : OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.Setup P) ↦ ec74239_2838_1_373 P C (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale (nat_lit 594) ec74239_2838_1_81) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale (nat_lit 256) ec74239_2838_1_19) ec74239_2838_1_164 ec74239_2838_1_176 (ec74239_2838_1_525 P C)

theorem ec74239_2838_1_534 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (C : OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.Setup P), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec74239_2838_1_364 P C) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale (nat_lit 1048576) ec74239_2838_1_33) (Nat.mul (nat_lit 1048576) ec74239_2838_1_152) :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (C : OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.Setup P) ↦ ec74239_2838_1_371 P C ec74239_2838_1_33 ec74239_2838_1_152 (nat_lit 1048576) (ec74239_2838_1_530 P C)

theorem ec74239_2838_1_535 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (C : OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.Setup P), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec74239_2838_1_364 P C) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale (nat_lit 69) ec74239_2838_1_33)) (Nat.mul (nat_lit 69) ec74239_2838_1_150) :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (C : OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.Setup P) ↦ ec74239_2838_1_367 P C ec74239_2838_1_33 ec74239_2838_1_150 (nat_lit 69) (ec74239_2838_1_529 P C)

theorem ec74239_2838_1_537 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (C : OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.Setup P), @LT.lt.{0} Real Real.instLT OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.zero ec74239_2838_1_33 → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec74239_2838_1_364 P C) (Nat.add (nat_lit 0) ec74239_2838_1_152) Bool.true :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (C : OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.Setup P) ↦ ec74239_2838_1_369 P C OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.zero ec74239_2838_1_33 (nat_lit 0) ec74239_2838_1_152 (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.zeroM (ec74239_2838_1_364 P C)) (ec74239_2838_1_530 P C)

theorem ec74239_2838_1_538 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (C : OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.Setup P), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec74239_2838_1_364 P C) (Nat.add (nat_lit 0) ec74239_2838_1_152) Bool.true :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (C : OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.Setup P) ↦ ec74239_2838_1_537 P C OAI.NumberTheory.Transcendence.Arith.Scl.Rules.one_rule

theorem ec74239_2838_1_539 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (C : OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.Setup P), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec74239_2838_1_364 P C) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale (nat_lit 100) ec74239_2838_1_81) ec74239_2838_1_161 → @LT.lt.{0} Real Real.instLT (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale (nat_lit 69) ec74239_2838_1_33) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale (nat_lit 100) ec74239_2838_1_81) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec74239_2838_1_364 P C) (Nat.add ec74239_2838_1_156 ec74239_2838_1_161) Bool.true :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (C : OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.Setup P) ↦ ec74239_2838_1_369 P C (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale (nat_lit 69) ec74239_2838_1_33) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale (nat_lit 100) ec74239_2838_1_81) ec74239_2838_1_156 ec74239_2838_1_161 (ec74239_2838_1_535 P C)

theorem ec74239_2838_1_540 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (C : OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.Setup P), @Eq.{1} Real (ec74239_2838_1_83 P) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale (nat_lit 3) (ec74239_2838_1_26 P)) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec74239_2838_1_364 P C) (Nat.add ec74239_2838_1_186 ec74239_2838_1_228) Bool.false :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (C : OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.Setup P) ↦ ec74239_2838_1_487 P C (ec74239_2838_1_394 P C)

theorem ec74239_2838_1_541 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (C : OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.Setup P), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec74239_2838_1_364 P C) (Nat.add ec74239_2838_1_186 ec74239_2838_1_228) Bool.false :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (C : OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.Setup P) ↦ ec74239_2838_1_540 P C (ec74239_2838_1_66 P).2.1

theorem ec74239_2838_1_542 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (C : OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.Setup P), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec74239_2838_1_364 P C) (Nat.mul (Nat.succ (nat_lit 441067996315903)) ec74239_2838_1_154) Bool.true :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (C : OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.Setup P) ↦ ec74239_2838_1_368 P C ec74239_2838_1_154 Bool.true (nat_lit 441067996315903) (ec74239_2838_1_538 P C)

theorem ec74239_2838_1_543 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (C : OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.Setup P), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec74239_2838_1_364 P C) (Nat.mul (Nat.succ (nat_lit 1638399)) ec74239_2838_1_275) Bool.false :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (C : OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.Setup P) ↦ ec74239_2838_1_368 P C ec74239_2838_1_275 Bool.false (nat_lit 1638399) (ec74239_2838_1_541 P C)

theorem ec74239_2838_1_544 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (C : OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.Setup P), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec74239_2838_1_364 P C) ec74239_2838_1_245 Bool.true → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec74239_2838_1_364 P C) (Nat.add ec74239_2838_1_160 ec74239_2838_1_245) (Bool.or Bool.true Bool.true) :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (C : OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.Setup P) ↦ ec74239_2838_1_374 P C ec74239_2838_1_160 ec74239_2838_1_245 Bool.true Bool.true (ec74239_2838_1_542 P C)

theorem ec74239_2838_1_545 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (C : OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.Setup P), @Eq.{1} Real (ec74239_2838_1_107 P) (ec74239_2838_1_100 P) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec74239_2838_1_364 P C) (Nat.add ec74239_2838_1_207 ec74239_2838_1_200) Bool.false :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (C : OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.Setup P) ↦ ec74239_2838_1_434 P C (ec74239_2838_1_451 P C)

theorem ec74239_2838_1_546 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (C : OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.Setup P), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec74239_2838_1_364 P C) (Nat.add ec74239_2838_1_207 ec74239_2838_1_200) Bool.false :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (C : OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.Setup P) ↦ ec74239_2838_1_545 P C (ec74239_2838_1_103 P).2

theorem ec74239_2838_1_547 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (C : OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.Setup P), @Eq.{1} Real ec74239_2838_1_96 ec74239_2838_1_16 → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec74239_2838_1_364 P C) (Nat.add ec74239_2838_1_155 ec74239_2838_1_233) Bool.false :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (C : OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.Setup P) ↦ ec74239_2838_1_531 P C (ec74239_2838_1_389 P C)

theorem ec74239_2838_1_548 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (C : OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.Setup P), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec74239_2838_1_364 P C) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.add (ec74239_2838_1_151 P) (ec74239_2838_1_51 P)) (Nat.add ec74239_2838_1_202 ec74239_2838_1_204) :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (C : OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.Setup P) ↦ ec74239_2838_1_448 P C (ec74239_2838_1_437 P C)

theorem ec74239_2838_1_549 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (C : OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.Setup P), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec74239_2838_1_364 P C) (Nat.add ec74239_2838_1_155 ec74239_2838_1_233) Bool.false :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (C : OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.Setup P) ↦ ec74239_2838_1_547 P C (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.Scale.liftUnit Bool.false ec74239_2838_1_94 Bool.false (nat_lit 1000000) (nat_lit 1) ec74239_2838_1_90)

theorem ec74239_2838_1_550 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (C : OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.Setup P), @LE.le.{0} Real Real.instLE (ec74239_2838_1_48 P C) (ec74239_2838_1_196 P C) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec74239_2838_1_364 P C) (Nat.add ec74239_2838_1_214 ec74239_2838_1_187) Bool.false :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (C : OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.Setup P) ↦ ec74239_2838_1_419 P C (ec74239_2838_1_470 P C)

theorem ec74239_2838_1_551 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (C : OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.Setup P), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec74239_2838_1_364 P C) (Nat.mul (Nat.succ (nat_lit 1638399)) ec74239_2838_1_271) Bool.false :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (C : OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.Setup P) ↦ ec74239_2838_1_368 P C ec74239_2838_1_271 Bool.false (nat_lit 1638399) (ec74239_2838_1_546 P C)

theorem ec74239_2838_1_552 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (C : OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.Setup P), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec74239_2838_1_364 P C) (Nat.mul (Nat.succ (nat_lit 32211768115199)) ec74239_2838_1_265) Bool.false :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (C : OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.Setup P) ↦ ec74239_2838_1_368 P C ec74239_2838_1_265 Bool.false (nat_lit 32211768115199) (ec74239_2838_1_549 P C)

theorem ec74239_2838_1_553 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (C : OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.Setup P), @Eq.{1} Real (ec74239_2838_1_76 P) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale (nat_lit 10) (OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters.X P))) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec74239_2838_1_364 P C) (Nat.add ec74239_2838_1_222 ec74239_2838_1_172) Bool.false :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (C : OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.Setup P) ↦ ec74239_2838_1_402 P C (ec74239_2838_1_504 P C)

theorem ec74239_2838_1_554 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (C : OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.Setup P), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec74239_2838_1_364 P C) (Nat.add ec74239_2838_1_222 ec74239_2838_1_172) Bool.false :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (C : OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.Setup P) ↦ ec74239_2838_1_553 P C (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.Scale.linear (ec74239_2838_1_76 P) (OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters.X P) Bool.true (nat_lit 10) (nat_lit 0) (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.Scale.left ec74239_2838_1_62 (OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters.X P) Bool.true (nat_lit 10) (nat_lit 1) (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.Scale.negate ec74239_2838_1_49 Bool.false (nat_lit 10) (nat_lit 1) (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.Scale.nat (nat_lit 10)))))

theorem ec74239_2838_1_555 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (C : OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.Setup P), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec74239_2838_1_364 P C) ec74239_2838_1_261 Bool.false → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec74239_2838_1_364 P C) (Nat.add ec74239_2838_1_274 ec74239_2838_1_261) (Bool.or Bool.false Bool.false) :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (C : OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.Setup P) ↦ ec74239_2838_1_374 P C ec74239_2838_1_274 ec74239_2838_1_261 Bool.false Bool.false (ec74239_2838_1_551 P C)

theorem ec74239_2838_1_556 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (C : OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.Setup P), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec74239_2838_1_364 P C) ec74239_2838_1_302 Bool.false → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec74239_2838_1_364 P C) (Nat.add ec74239_2838_1_266 ec74239_2838_1_302) (Bool.or Bool.false Bool.false) :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (C : OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.Setup P) ↦ ec74239_2838_1_374 P C ec74239_2838_1_266 ec74239_2838_1_302 Bool.false Bool.false (ec74239_2838_1_552 P C)

theorem ec74239_2838_1_557 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (C : OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.Setup P), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec74239_2838_1_364 P C) (Nat.mul (Nat.succ (nat_lit 1638399)) ec74239_2838_1_267) Bool.false :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (C : OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.Setup P) ↦ ec74239_2838_1_368 P C ec74239_2838_1_267 Bool.false (nat_lit 1638399) (ec74239_2838_1_554 P C)

theorem ec74239_2838_1_558 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (C : OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.Setup P), @Eq.{1} Real ec74239_2838_1_15 ec74239_2838_1_81 → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec74239_2838_1_364 P C) (Nat.add ec74239_2838_1_159 ec74239_2838_1_220) Bool.false :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (C : OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.Setup P) ↦ ec74239_2838_1_527 P C (ec74239_2838_1_403 P C)

theorem ec74239_2838_1_559 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (C : OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.Setup P), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec74239_2838_1_364 P C) (Nat.add ec74239_2838_1_159 ec74239_2838_1_220) Bool.false :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (C : OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.Setup P) ↦ ec74239_2838_1_558 P C (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.Scale.K2 Bool.false)

theorem ec74239_2838_1_560 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (C : OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.Setup P), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec74239_2838_1_364 P C) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.add ec74239_2838_1_34 ec74239_2838_1_17)) (Nat.add ec74239_2838_1_224 ec74239_2838_1_162) :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (C : OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.Setup P) ↦ ec74239_2838_1_412 P C (ec74239_2838_1_510 P C)

theorem ec74239_2838_1_561 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (C : OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.Setup P), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec74239_2838_1_364 P C) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.add (ec74239_2838_1_107 P) (ec74239_2838_1_50 P C))) (Nat.add ec74239_2838_1_199 ec74239_2838_1_194) :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (C : OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.Setup P) ↦ ec74239_2838_1_453 P C (ec74239_2838_1_459 P C)

theorem ec74239_2838_1_562 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (C : OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.Setup P), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec74239_2838_1_364 P C) (Nat.mul (Nat.succ (nat_lit 193270607052799)) ec74239_2838_1_260) Bool.false :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (C : OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.Setup P) ↦ ec74239_2838_1_368 P C ec74239_2838_1_260 Bool.false (nat_lit 193270607052799) (ec74239_2838_1_559 P C)

theorem ec74239_2838_1_563 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (C : OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.Setup P), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec74239_2838_1_364 P C) ec74239_2838_1_16 ec74239_2838_1_153 → @Eq.{1} Real ec74239_2838_1_16 (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.add ec74239_2838_1_34 ec74239_2838_1_17) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec74239_2838_1_364 P C) (Nat.add ec74239_2838_1_263 ec74239_2838_1_153) Bool.false :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (C : OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.Setup P) ↦ ec74239_2838_1_372 P C (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.add ec74239_2838_1_34 ec74239_2838_1_17) ec74239_2838_1_16 ec74239_2838_1_263 ec74239_2838_1_153 (ec74239_2838_1_560 P C)

theorem ec74239_2838_1_564 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (C : OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.Setup P), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec74239_2838_1_364 P C) (ec74239_2838_1_130 P C) ec74239_2838_1_197 → @Eq.{1} Real (ec74239_2838_1_130 P C) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.add (ec74239_2838_1_107 P) (ec74239_2838_1_50 P C)) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec74239_2838_1_364 P C) (Nat.add ec74239_2838_1_264 ec74239_2838_1_197) Bool.false :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (C : OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.Setup P) ↦ ec74239_2838_1_372 P C (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.add (ec74239_2838_1_107 P) (ec74239_2838_1_50 P C)) (ec74239_2838_1_130 P C) ec74239_2838_1_264 ec74239_2838_1_197 (ec74239_2838_1_561 P C)

theorem ec74239_2838_1_565 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (C : OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.Setup P), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec74239_2838_1_364 P C) ec74239_2838_1_269 Bool.false → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec74239_2838_1_364 P C) (Nat.add ec74239_2838_1_262 ec74239_2838_1_269) (Bool.or Bool.false Bool.false) :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (C : OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.Setup P) ↦ ec74239_2838_1_374 P C ec74239_2838_1_262 ec74239_2838_1_269 Bool.false Bool.false (ec74239_2838_1_562 P C)

theorem ec74239_2838_1_566 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (C : OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.Setup P), @Eq.{1} Real (ec74239_2838_1_151 P) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.add (ec74239_2838_1_115 P) ec74239_2838_1_15) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec74239_2838_1_364 P C) (Nat.add ec74239_2838_1_203 ec74239_2838_1_284) Bool.false :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (C : OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.Setup P) ↦ ec74239_2838_1_449 P C (ec74239_2838_1_476 P C)

theorem ec74239_2838_1_568 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (C : OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.Setup P), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec74239_2838_1_364 P C) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.add (ec74239_2838_1_175 P) (ec74239_2838_1_50 P C)) (Nat.add ec74239_2838_1_192 ec74239_2838_1_195) :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (C : OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.Setup P) ↦ ec74239_2838_1_467 P C (ec74239_2838_1_458 P C)

theorem ec74239_2838_1_569 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (C : OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.Setup P), @Eq.{1} Real (ec74239_2838_1_113 P C) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.add (ec74239_2838_1_91 P) (ec74239_2838_1_48 P C)) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec74239_2838_1_364 P C) (Nat.add ec74239_2838_1_211 ec74239_2838_1_279) Bool.false :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (C : OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.Setup P) ↦ ec74239_2838_1_428 P C (ec74239_2838_1_514 P C)

theorem ec74239_2838_1_571 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (C : OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.Setup P), @Eq.{1} Real (ec74239_2838_1_100 P) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg (ec74239_2838_1_18 P)) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec74239_2838_1_364 P C) (Nat.add ec74239_2838_1_173 ec74239_2838_1_209) Bool.false :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (C : OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.Setup P) ↦ ec74239_2838_1_520 P C (ec74239_2838_1_429 P C)

theorem ec74239_2838_1_572 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (C : OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.Setup P), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec74239_2838_1_364 P C) (Nat.add ec74239_2838_1_173 ec74239_2838_1_209) Bool.false :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (C : OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.Setup P) ↦ ec74239_2838_1_571 P C (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.Scale.linear (ec74239_2838_1_100 P) (OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters.X P) Bool.true (nat_lit 9) (nat_lit 0) (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.Scale.left ec74239_2838_1_84 (OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters.X P) Bool.true (nat_lit 9) (nat_lit 1) (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.Scale.negate ec74239_2838_1_72 Bool.false (nat_lit 9) (nat_lit 1) (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.Scale.nat (nat_lit 9)))))

theorem ec74239_2838_1_574 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (C : OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.Setup P), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec74239_2838_1_364 P C) (Nat.mul (Nat.succ (nat_lit 1638399)) ec74239_2838_1_259) Bool.false :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (C : OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.Setup P) ↦ ec74239_2838_1_368 P C ec74239_2838_1_259 Bool.false (nat_lit 1638399) (ec74239_2838_1_572 P C)

theorem ec74239_2838_1_575 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (C : OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.Setup P), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec74239_2838_1_364 P C) (Nat.add ec74239_2838_1_285 ec74239_2838_1_289) (Bool.or Bool.false Bool.false) :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (C : OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.Setup P) ↦ ec74239_2838_1_498 P C (ec74239_2838_1_466 P C)

theorem ec74239_2838_1_576 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (C : OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.Setup P), @Eq.{1} Real (ec74239_2838_1_86 P) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale (nat_lit 300) (ec74239_2838_1_26 P)) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec74239_2838_1_364 P C) (Nat.add ec74239_2838_1_185 ec74239_2838_1_180) Bool.false :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (C : OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.Setup P) ↦ ec74239_2838_1_485 P C (ec74239_2838_1_480 P C)

theorem ec74239_2838_1_577 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (C : OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.Setup P), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec74239_2838_1_364 P C) (Nat.add ec74239_2838_1_185 ec74239_2838_1_180) Bool.false :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (C : OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.Setup P) ↦ ec74239_2838_1_576 P C (ec74239_2838_1_28 P ec74239_2838_1_24 (@Eq.refl.{1} Bool Bool.true)).2.2.1

theorem ec74239_2838_1_578 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (C : OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.Setup P), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec74239_2838_1_364 P C) ec74239_2838_1_317 Bool.false → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec74239_2838_1_364 P C) (Nat.add ec74239_2838_1_324 ec74239_2838_1_317) (Bool.or Bool.false Bool.false) :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (C : OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.Setup P) ↦ ec74239_2838_1_374 P C ec74239_2838_1_324 ec74239_2838_1_317 Bool.false Bool.false (ec74239_2838_1_575 P C)

theorem ec74239_2838_1_579 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (C : OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.Setup P), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec74239_2838_1_364 P C) (Nat.mul (Nat.succ (nat_lit 107372543999)) ec74239_2838_1_256) Bool.false :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (C : OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.Setup P) ↦ ec74239_2838_1_368 P C ec74239_2838_1_256 Bool.false (nat_lit 107372543999) (ec74239_2838_1_577 P C)

theorem ec74239_2838_1_581 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (C : OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.Setup P), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec74239_2838_1_364 P C) (Nat.add ec74239_2838_1_294 ec74239_2838_1_277) (Bool.or Bool.false Bool.false) :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (C : OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.Setup P) ↦ ec74239_2838_1_445 P C (ec74239_2838_1_543 P C)

theorem ec74239_2838_1_582 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (C : OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.Setup P), @LE.le.{0} Real Real.instLE (ec74239_2838_1_32 P) (OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters.X P) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec74239_2838_1_364 P C) (Nat.add ec74239_2838_1_177 ec74239_2838_1_169) Bool.false :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (C : OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.Setup P) ↦ ec74239_2838_1_496 P C (ec74239_2838_1_501 P C)

theorem ec74239_2838_1_583 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (C : OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.Setup P), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec74239_2838_1_364 P C) (Nat.add ec74239_2838_1_177 ec74239_2838_1_169) Bool.false :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (C : OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.Setup P) ↦ ec74239_2838_1_582 P C (OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.n_le P)

theorem ec74239_2838_1_584 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (C : OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.Setup P), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec74239_2838_1_364 P C) ec74239_2838_1_323 Bool.false → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec74239_2838_1_364 P C) (Nat.add ec74239_2838_1_322 ec74239_2838_1_323) (Bool.or Bool.false Bool.false) :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (C : OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.Setup P) ↦ ec74239_2838_1_374 P C ec74239_2838_1_322 ec74239_2838_1_323 Bool.false Bool.false (ec74239_2838_1_581 P C)

theorem ec74239_2838_1_585 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (C : OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.Setup P), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec74239_2838_1_364 P C) (Nat.mul (Nat.succ (nat_lit 24)) ec74239_2838_1_254) Bool.false :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (C : OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.Setup P) ↦ ec74239_2838_1_368 P C ec74239_2838_1_254 Bool.false (nat_lit 24) (ec74239_2838_1_583 P C)

theorem ec74239_2838_1_586 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (C : OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.Setup P), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec74239_2838_1_364 P C) ec74239_2838_1_280 Bool.true → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec74239_2838_1_364 P C) (Nat.add ec74239_2838_1_255 ec74239_2838_1_280) (Bool.or Bool.false Bool.true) :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (C : OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.Setup P) ↦ ec74239_2838_1_374 P C ec74239_2838_1_255 ec74239_2838_1_280 Bool.false Bool.true (ec74239_2838_1_585 P C)

theorem ec74239_2838_1_587 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (C : OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.Setup P), @LE.le.{0} Real Real.instLE (ec74239_2838_1_75 P) (OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters.X P) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec74239_2838_1_364 P C) (Nat.add ec74239_2838_1_167 ec74239_2838_1_169) Bool.false :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (C : OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.Setup P) ↦ ec74239_2838_1_516 P C (ec74239_2838_1_501 P C)

theorem ec74239_2838_1_589 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (C : OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.Setup P), @Eq.{1} Real ec74239_2838_1_17 (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale (nat_lit 6) ec74239_2838_1_19) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec74239_2838_1_364 P C) (Nat.add ec74239_2838_1_179 ec74239_2838_1_163) Bool.false :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (C : OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.Setup P) ↦ ec74239_2838_1_509 P C (ec74239_2838_1_512 P C)

theorem ec74239_2838_1_590 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (C : OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.Setup P), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec74239_2838_1_364 P C) (Nat.add ec74239_2838_1_179 ec74239_2838_1_163) Bool.false :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (C : OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.Setup P) ↦ ec74239_2838_1_589 P C (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.Scale.Kpower Bool.false (nat_lit 15625) (nat_lit 6) (nat_lit 5) (@Eq.refl.{1} Bool Bool.true))

theorem ec74239_2838_1_592 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (C : OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.Setup P), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec74239_2838_1_364 P C) (Nat.mul (Nat.succ (nat_lit 32211768115199)) ec74239_2838_1_249) Bool.false :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (C : OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.Setup P) ↦ ec74239_2838_1_368 P C ec74239_2838_1_249 Bool.false (nat_lit 32211768115199) (ec74239_2838_1_590 P C)

theorem ec74239_2838_1_594 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (C : OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.Setup P), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec74239_2838_1_364 P C) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.add (ec74239_2838_1_32 P) ec74239_2838_1_47) (Nat.add ec74239_2838_1_178 ec74239_2838_1_157) :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (C : OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.Setup P) ↦ ec74239_2838_1_495 P C (ec74239_2838_1_534 P C)

theorem ec74239_2838_1_595 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (C : OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.Setup P), @LE.le.{0} Real Real.instLE (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale (nat_lit 594) ec74239_2838_1_81) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale (nat_lit 256) ec74239_2838_1_19) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec74239_2838_1_364 P C) (Nat.add ec74239_2838_1_164 ec74239_2838_1_176) Bool.false :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (C : OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.Setup P) ↦ ec74239_2838_1_532 P C (ec74239_2838_1_499 P C)

theorem ec74239_2838_1_596 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (C : OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.Setup P), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec74239_2838_1_364 P C) (Nat.add ec74239_2838_1_164 ec74239_2838_1_176) Bool.false :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (C : OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.Setup P) ↦ ec74239_2838_1_595 P C (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.Scale.enclose Bool.false (nat_lit 5) (nat_lit 256) (nat_lit 594) (nat_lit 595) (@Eq.refl.{1} Bool Bool.true) (@Eq.refl.{1} Bool Bool.true)).1

theorem ec74239_2838_1_597 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (C : OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.Setup P), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec74239_2838_1_364 P C) ec74239_2838_1_319 Bool.false → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec74239_2838_1_364 P C) (Nat.add ec74239_2838_1_252 ec74239_2838_1_319) (Bool.or Bool.false Bool.false) :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (C : OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.Setup P) ↦ ec74239_2838_1_374 P C ec74239_2838_1_252 ec74239_2838_1_319 Bool.false Bool.false (ec74239_2838_1_592 P C)

theorem ec74239_2838_1_598 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (C : OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.Setup P), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec74239_2838_1_364 P C) (Nat.mul (Nat.succ (nat_lit 754963315199)) ec74239_2838_1_248) Bool.false :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (C : OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.Setup P) ↦ ec74239_2838_1_368 P C ec74239_2838_1_248 Bool.false (nat_lit 754963315199) (ec74239_2838_1_596 P C)

theorem ec74239_2838_1_599 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (C : OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.Setup P), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec74239_2838_1_364 P C) ec74239_2838_1_296 Bool.false → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec74239_2838_1_364 P C) (Nat.add ec74239_2838_1_253 ec74239_2838_1_296) (Bool.or Bool.false Bool.false) :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (C : OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.Setup P) ↦ ec74239_2838_1_374 P C ec74239_2838_1_253 ec74239_2838_1_296 Bool.false Bool.false (ec74239_2838_1_598 P C)

theorem ec74239_2838_1_600 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (C : OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.Setup P), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec74239_2838_1_364 P C) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.add (ec74239_2838_1_75 P) ec74239_2838_1_47) (Nat.add ec74239_2838_1_166 ec74239_2838_1_157) :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (C : OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.Setup P) ↦ ec74239_2838_1_515 P C (ec74239_2838_1_534 P C)

theorem ec74239_2838_1_601 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (C : OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.Setup P), @Eq.{1} Real (ec74239_2838_1_175 P) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.add (ec74239_2838_1_151 P) (ec74239_2838_1_51 P)) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec74239_2838_1_364 P C) (Nat.add ec74239_2838_1_190 ec74239_2838_1_270) Bool.false :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (C : OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.Setup P) ↦ ec74239_2838_1_471 P C (ec74239_2838_1_548 P C)

theorem ec74239_2838_1_602 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (C : OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.Setup P), @LT.lt.{0} Real Real.instLT (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale (nat_lit 69) ec74239_2838_1_33) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale (nat_lit 100) ec74239_2838_1_81) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec74239_2838_1_364 P C) (Nat.add ec74239_2838_1_156 ec74239_2838_1_161) Bool.true :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (C : OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.Setup P) ↦ ec74239_2838_1_539 P C (ec74239_2838_1_526 P C)

theorem ec74239_2838_1_603 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (C : OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.Setup P), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec74239_2838_1_364 P C) (Nat.add ec74239_2838_1_156 ec74239_2838_1_161) Bool.true :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (C : OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.Setup P) ↦ ec74239_2838_1_602 P C OAI.NumberTheory.Transcendence.Arith.Scl.Rules.log_two_false.1

theorem ec74239_2838_1_604 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (C : OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.Setup P), @Eq.{1} Real (ec74239_2838_1_130 P C) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.add (ec74239_2838_1_107 P) (ec74239_2838_1_50 P C)) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec74239_2838_1_364 P C) (Nat.add ec74239_2838_1_264 ec74239_2838_1_197) Bool.false :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (C : OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.Setup P) ↦ ec74239_2838_1_564 P C (ec74239_2838_1_456 P C)

theorem ec74239_2838_1_605 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (C : OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.Setup P), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec74239_2838_1_364 P C) (Nat.mul (Nat.succ (nat_lit 6417188162815)) ec74239_2838_1_242) Bool.true :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (C : OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.Setup P) ↦ ec74239_2838_1_368 P C ec74239_2838_1_242 Bool.true (nat_lit 6417188162815) (ec74239_2838_1_603 P C)

theorem ec74239_2838_1_606 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (C : OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.Setup P), @Eq.{1} Real (ec74239_2838_1_196 P C) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.add (ec74239_2838_1_175 P) (ec74239_2838_1_50 P C)) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec74239_2838_1_364 P C) (Nat.add ec74239_2838_1_188 ec74239_2838_1_258) Bool.false :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (C : OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.Setup P) ↦ ec74239_2838_1_475 P C (ec74239_2838_1_568 P C)

theorem ec74239_2838_1_607 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (C : OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.Setup P), @Eq.{1} Real ec74239_2838_1_16 (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.add ec74239_2838_1_34 ec74239_2838_1_17) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec74239_2838_1_364 P C) (Nat.add ec74239_2838_1_263 ec74239_2838_1_153) Bool.false :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (C : OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.Setup P) ↦ ec74239_2838_1_563 P C (ec74239_2838_1_523 P C)

theorem ec74239_2838_1_608 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (C : OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.Setup P), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec74239_2838_1_364 P C) (Nat.add ec74239_2838_1_263 ec74239_2838_1_153) Bool.false :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (C : OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.Setup P) ↦ ec74239_2838_1_607 P C (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.Scale.Kproduct Bool.false (nat_lit 1000000) (nat_lit 6) (nat_lit 2) (nat_lit 15625) (@Eq.refl.{1} Bool Bool.true) (@Eq.refl.{1} Bool Bool.true))

theorem ec74239_2838_1_610 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (C : OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.Setup P), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec74239_2838_1_364 P C) (Nat.mul (Nat.succ (nat_lit 32211768115199)) ec74239_2838_1_301) Bool.false :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (C : OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.Setup P) ↦ ec74239_2838_1_368 P C ec74239_2838_1_301 Bool.false (nat_lit 32211768115199) (ec74239_2838_1_608 P C)

theorem ec74239_2838_1_611 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (C : OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.Setup P), @LT.lt.{0} Real Real.instLT (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale (nat_lit 65536) (ec74239_2838_1_51 P)) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.add (ec74239_2838_1_32 P) ec74239_2838_1_47) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec74239_2838_1_364 P C) (Nat.add ec74239_2838_1_208 ec74239_2838_1_246) Bool.true :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (C : OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.Setup P) ↦ ec74239_2838_1_446 P C (ec74239_2838_1_594 P C)

theorem ec74239_2838_1_612 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (C : OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.Setup P), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec74239_2838_1_364 P C) (Nat.add ec74239_2838_1_208 ec74239_2838_1_246) Bool.true :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (C : OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.Setup P) ↦ ec74239_2838_1_611 P C ((OAI.NumberTheory.Transcendence.Arith.Scl.Rules.log_rules Bool.false (ec74239_2838_1_32 P)).2.1 (ec74239_2838_1_21 P))

theorem ec74239_2838_1_613 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (C : OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.Setup P), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec74239_2838_1_364 P C) (Nat.mul (Nat.succ (nat_lit 24)) ec74239_2838_1_297) Bool.true :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (C : OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.Setup P) ↦ ec74239_2838_1_368 P C ec74239_2838_1_297 Bool.true (nat_lit 24) (ec74239_2838_1_612 P C)

theorem ec74239_2838_1_614 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (C : OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.Setup P), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec74239_2838_1_364 P C) (Nat.add ec74239_2838_1_262 ec74239_2838_1_269) (Bool.or Bool.false Bool.false) :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (C : OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.Setup P) ↦ ec74239_2838_1_565 P C (ec74239_2838_1_557 P C)

theorem ec74239_2838_1_615 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (C : OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.Setup P), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec74239_2838_1_364 P C) (Nat.add ec74239_2838_1_274 ec74239_2838_1_261) (Bool.or Bool.false Bool.false) :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (C : OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.Setup P) ↦ ec74239_2838_1_555 P C (ec74239_2838_1_574 P C)

theorem ec74239_2838_1_616 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (C : OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.Setup P), @LT.lt.{0} Real Real.instLT (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale (nat_lit 65536) (ec74239_2838_1_86 P)) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.add (ec74239_2838_1_75 P) ec74239_2838_1_47) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec74239_2838_1_364 P C) (Nat.add ec74239_2838_1_184 ec74239_2838_1_244) Bool.true :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (C : OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.Setup P) ↦ ec74239_2838_1_497 P C (ec74239_2838_1_600 P C)

theorem ec74239_2838_1_617 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (C : OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.Setup P), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec74239_2838_1_364 P C) (Nat.add ec74239_2838_1_184 ec74239_2838_1_244) Bool.true :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (C : OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.Setup P) ↦ ec74239_2838_1_616 P C ((OAI.NumberTheory.Transcendence.Arith.Scl.Rules.log_rules Bool.false (ec74239_2838_1_75 P)).2.1 (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.powEvenRules (ec74239_2838_1_6 P) ec74239_2838_1_24 (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.powEven (nat_lit 150))).1)

theorem ec74239_2838_1_618 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (C : OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.Setup P), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec74239_2838_1_364 P C) (Nat.mul (Nat.succ (nat_lit 1638374)) ec74239_2838_1_288) Bool.true :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (C : OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.Setup P) ↦ ec74239_2838_1_368 P C ec74239_2838_1_288 Bool.true (nat_lit 1638374) (ec74239_2838_1_617 P C)

theorem ec74239_2838_1_619 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (C : OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.Setup P), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec74239_2838_1_364 P C) ec74239_2838_1_299 Bool.true → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec74239_2838_1_364 P C) (Nat.add ec74239_2838_1_291 ec74239_2838_1_299) (Bool.or Bool.true Bool.true) :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (C : OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.Setup P) ↦ ec74239_2838_1_374 P C ec74239_2838_1_291 ec74239_2838_1_299 Bool.true Bool.true (ec74239_2838_1_618 P C)

theorem ec74239_2838_1_620 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (C : OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.Setup P), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec74239_2838_1_364 P C) (Nat.add ec74239_2838_1_160 ec74239_2838_1_245) (Bool.or Bool.true Bool.true) :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (C : OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.Setup P) ↦ ec74239_2838_1_544 P C (ec74239_2838_1_605 P C)

theorem ec74239_2838_1_623 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (C : OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.Setup P), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec74239_2838_1_364 P C) (Nat.add ec74239_2838_1_266 ec74239_2838_1_302) (Bool.or Bool.false Bool.false) :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (C : OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.Setup P) ↦ ec74239_2838_1_556 P C (ec74239_2838_1_610 P C)

theorem ec74239_2838_1_626 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (C : OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.Setup P), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec74239_2838_1_364 P C) (Nat.add ec74239_2838_1_324 ec74239_2838_1_317) (Bool.or Bool.false Bool.false) :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (C : OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.Setup P) ↦ ec74239_2838_1_578 P C (ec74239_2838_1_614 P C)

theorem ec74239_2838_1_627 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (C : OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.Setup P), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec74239_2838_1_364 P C) ec74239_2838_1_339 Bool.false → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec74239_2838_1_364 P C) (Nat.add ec74239_2838_1_337 ec74239_2838_1_339) (Bool.or Bool.false Bool.false) :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (C : OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.Setup P) ↦ ec74239_2838_1_374 P C ec74239_2838_1_337 ec74239_2838_1_339 Bool.false Bool.false (ec74239_2838_1_626 P C)

theorem ec74239_2838_1_628 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (C : OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.Setup P), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec74239_2838_1_364 P C) (Nat.add ec74239_2838_1_255 ec74239_2838_1_280) (Bool.or Bool.false Bool.true) :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (C : OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.Setup P) ↦ ec74239_2838_1_586 P C (ec74239_2838_1_620 P C)

theorem ec74239_2838_1_629 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (C : OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.Setup P), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec74239_2838_1_364 P C) ec74239_2838_1_334 Bool.false → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec74239_2838_1_364 P C) (Nat.add ec74239_2838_1_316 ec74239_2838_1_334) (Bool.or Bool.true Bool.false) :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (C : OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.Setup P) ↦ ec74239_2838_1_374 P C ec74239_2838_1_316 ec74239_2838_1_334 Bool.true Bool.false (ec74239_2838_1_628 P C)

theorem ec74239_2838_1_630 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (C : OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.Setup P), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec74239_2838_1_364 P C) (Nat.add ec74239_2838_1_322 ec74239_2838_1_323) (Bool.or Bool.false Bool.false) :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (C : OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.Setup P) ↦ ec74239_2838_1_584 P C (ec74239_2838_1_623 P C)

theorem ec74239_2838_1_631 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (C : OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.Setup P), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec74239_2838_1_364 P C) (Nat.add ec74239_2838_1_291 ec74239_2838_1_299) (Bool.or Bool.true Bool.true) :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (C : OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.Setup P) ↦ ec74239_2838_1_619 P C (ec74239_2838_1_613 P C)

theorem ec74239_2838_1_632 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (C : OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.Setup P), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec74239_2838_1_364 P C) ec74239_2838_1_320 Bool.false → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec74239_2838_1_364 P C) (Nat.add ec74239_2838_1_326 ec74239_2838_1_320) (Bool.or Bool.true Bool.false) :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (C : OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.Setup P) ↦ ec74239_2838_1_374 P C ec74239_2838_1_326 ec74239_2838_1_320 Bool.true Bool.false (ec74239_2838_1_631 P C)

theorem ec74239_2838_1_635 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (C : OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.Setup P), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec74239_2838_1_364 P C) (Nat.add ec74239_2838_1_337 ec74239_2838_1_339) (Bool.or Bool.false Bool.false) :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (C : OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.Setup P) ↦ ec74239_2838_1_627 P C (ec74239_2838_1_630 P C)

theorem ec74239_2838_1_651 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (C : OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.Setup P), @LE.le.{0} Real Real.instLE (@OfNat.ofNat.{0} Real (nat_lit 0) (@Zero.toOfNat0.{0} Real Real.instZero)) (@Nat.cast.{0} Real Real.instNatCast (ec74239_2838_1_13 P C)) :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (C : OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.Setup P) ↦ ec74239_2838_1_20 P C

end Setup

end OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport
end
end
end


