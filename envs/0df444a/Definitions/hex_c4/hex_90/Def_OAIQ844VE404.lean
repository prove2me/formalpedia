-- Prove2me | Definitions.hex_c4.hex_90.Def_OAIQ844VE404
-- name    : OAIQ844VE404
-- status  : Definition
-- author  : @dbenbenn
-- created : 2026-12-16T22:07:21.127699+00:00
-- url     : https://prove2.me/theorems/c4905e46-a586-594c-ac5d-822b80184c25
-- title:
--   Definitions bundle OAIQ844VE404 of the split of OpenAI, Vojta's conjecture and strong Bombieri-Lang
-- statement:
--   A definitions bundle of the split of OpenAI's proof of `OAI.NumberTheory.EffectiveVojta.Solvers.solve_correct`, `OAI.NumberTheory.EffectiveVojta.Solvers.prescribed_correct` and `OAI.NumberTheory.EffectiveVojta.Solvers.coverage`, carved from OpenAI's openai/math development (OpenAI, *Vojta's conjecture and strong Bombieri-Lang*, OpenAI Math Release, December 11, 2026, result family 383, [github.com/openai/math](https://github.com/openai/math) at commit 0a7d702, Apache License 2.0) and ported to Lean 4.33.1 and Mathlib 0df444a. The declarations and their proofs are OpenAI's.
--
--   **Contents.** It holds 607 declarations of OpenAI's Lean: 273 definitions and 334 theorems. The definitions and types are `OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.ec74239_5041_1_100`, `OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.ec74239_5041_1_101`, `OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.ec74239_5041_1_102`, `OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.ec74239_5041_1_104`, `OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.ec74239_5041_1_105`, `OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.ec74239_5041_1_106`, `OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.ec74239_5041_1_107`, `OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.ec74239_5041_1_108`, `OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.ec74239_5041_1_109`, `OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.ec74239_5041_1_112`, `OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.ec74239_5041_1_113`, `OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.ec74239_5041_1_115`, `OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.ec74239_5041_1_119`, `OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.ec74239_5041_1_121`, `OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.ec74239_5041_1_122`, `OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.ec74239_5041_1_125`, `OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.ec74239_5041_1_127`, `OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.ec74239_5041_1_128`, `OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.ec74239_5041_1_129`, `OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.ec74239_5041_1_131`, `OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.ec74239_5041_1_132`, `OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.ec74239_5041_1_133`, `OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.ec74239_5041_1_134`, `OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.ec74239_5041_1_135`, `OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.ec74239_5041_1_136`, `OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.ec74239_5041_1_137`, `OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.ec74239_5041_1_138`, `OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.ec74239_5041_1_139`, `OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.ec74239_5041_1_140`, `OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.ec74239_5041_1_141`, `OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.ec74239_5041_1_142`, `OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.ec74239_5041_1_144`, `OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.ec74239_5041_1_147`, `OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.ec74239_5041_1_148`, `OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.ec74239_5041_1_149`, `OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.ec74239_5041_1_150`, `OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.ec74239_5041_1_152`, `OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.ec74239_5041_1_154`, `OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.ec74239_5041_1_155`, `OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.ec74239_5041_1_156` and 233 more.
--
--   **Sources.** They come from these modules of lean/OAI/NumberTheory, in whole or in part: [`EffectiveVojta_Obstruction_CongruenceCorrection`](https://github.com/openai/math/blob/0a7d702ba75db81ba09de7600adeefcd637588c1/lean/OAI/NumberTheory/EffectiveVojta/Obstruction/CongruenceCorrection.lean), [`EffectiveVojta_Obstruction_IdentityCongruences`](https://github.com/openai/math/blob/0a7d702ba75db81ba09de7600adeefcd637588c1/lean/OAI/NumberTheory/EffectiveVojta/Obstruction/IdentityCongruences.lean), [`EffectiveVojta_Obstruction_TransportParameters`](https://github.com/openai/math/blob/0a7d702ba75db81ba09de7600adeefcd637588c1/lean/OAI/NumberTheory/EffectiveVojta/Obstruction/TransportParameters.lean).
--
--   **Imports.** It imports the bundles `OAIQ844VE395` and `OAIQ844VE396` of this split.
--
--   **Imported by** (directly, in this split): the bundle `OAIQ844VE410`.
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
import Definitions.hex_cf.hex_d2.Def_OAIQ844VE395
import Definitions.hex_f0.hex_98.Def_OAIQ844VE396

section
-- module Solutions.OAIQ844VE.EffectiveVojta_Obstruction_TransportParameters
attribute [-instance] _root_.AlgebraicGeometry.AffineSpace.instSmoothOverSchemeInferInstanceOverClass_solutions _root_.AlgebraicGeometry.IsSchemeTheoreticallyDominant.instToImage_solutions _root_.AlgebraicGeometry.Scheme.IdealSheafData.instIsIntegralSubschemeVanishingIdealClosureCarrierCarrierCommRingCatSingletonSet_solutions _root_.AlgebraicGeometry.Scheme.IdealSheafData.instIsReducedSubschemeVanishingIdeal_solutions _root_.AlgebraicGeometry.flat_fromSpecStalk _root_.DualNumber.localRing _root_.OAI.NumberTheory.ABC.Decoder.instFintypeAmbient _root_.OAI.NumberTheory.ABC.Decoder.instFintypeAperture _root_.OAI.NumberTheory.ABC.Scale.instNeZeroNatMstar _root_.OAI.NumberTheory.ABC.Scale.instNeZeroNatN _root_.OAI.NumberTheory.ABC.Scale.instNeZeroNatN_1 _root_.OAI.NumberTheory.Transcendence.Arith.FinPlace.instFintypeAbove _root_.OAI.NumberTheory.Transcendence.Arith.Place.instFintypeAbove _root_.OAI.NumberTheory.Transcendence.Arith.instFintypePPlace _root_.OAI.NumberTheory.Transcendence.Deep.instPreservesLimitsOfShapeArrowLeftFunc_solutions _root_.OAI.NumberTheory.Transcendence.Deep.instPreservesLimitsOfShapeArrowRightFunc_solutions _root_.OAI.NumberTheory.Transcendence.GA.Piece.instMulDeg0 _root_.OAI.NumberTheory.Transcendence.GA.Piece.instNatCastDeg0 _root_.OAI.NumberTheory.Transcendence.GA.Piece.instOneDeg0 _root_.OAI.NumberTheory.Transcendence.GA.Piece.instPowDeg0Nat _root_.OAI.NumberTheory.Transcendence.PrelogSh.instPowOverNat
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

theorem ec74239_3176_1_905 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (d : Nat) (x : Real) (t : OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 388212548) d), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 388212548) ec74239_3176_1_327 (ec74239_3176_1_884 P) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 388212548) d) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 388212548) d x t) → @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 388212548) ec74239_3176_1_327 (ec74239_3176_1_884 P) d t :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.tail (nat_lit 388212548) ec74239_3176_1_327 (ec74239_3176_1_884 P)

theorem ec74239_3176_1_1013 :
    @LT.lt.{0} Real Real.instLT OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.zero ec74239_3176_1_347 :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.concludeLT (nat_lit 4000004) ec74239_3176_1_52 ec74239_3176_1_465 (Nat.add ec74239_3176_1_224 ec74239_3176_1_302) OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.zero ec74239_3176_1_347 (nat_lit 0) (ec74239_3176_1_71 ec74239_3176_1_6) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.zeroP ec74239_3176_1_521) (ec74239_3176_1_519 ec74239_3176_1_6 ec74239_3176_1_347 ec74239_3176_1_214 ec74239_3176_1_516) (nat_lit 0) (@Eq.refl.{1} Bool Bool.true) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.sum ec74239_3176_1_521 ec74239_3176_1_224 ec74239_3176_1_302 Bool.true Bool.false (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.mul ec74239_3176_1_521 ec74239_3176_1_149 Bool.true (nat_lit 999999) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.ofLT ec74239_3176_1_521 OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.zero ec74239_3176_1_83 (nat_lit 0) ec74239_3176_1_100 (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.zeroM ec74239_3176_1_521) (ec74239_3176_1_520 (nat_lit 1) ec74239_3176_1_83 (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.nil (nat_lit 4000004)) ec74239_3176_1_783) OAI.NumberTheory.Transcendence.Arith.Scl.Rules.one_rule)) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.ofEqRev ec74239_3176_1_521 (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale (nat_lit 1000000) ec74239_3176_1_83) ec74239_3176_1_347 ec74239_3176_1_145 ec74239_3176_1_176 (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.scaleM ec74239_3176_1_521 ec74239_3176_1_83 ec74239_3176_1_92 (nat_lit 1000000) (ec74239_3176_1_519 (nat_lit 1) ec74239_3176_1_83 (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.nil (nat_lit 4000004)) ec74239_3176_1_783)) (ec74239_3176_1_520 ec74239_3176_1_6 ec74239_3176_1_347 ec74239_3176_1_214 ec74239_3176_1_516) (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.Scale.linear ec74239_3176_1_347 ec74239_3176_1_83 Bool.false (nat_lit 1000000) (nat_lit 0) ec74239_3176_1_336)))

theorem ec74239_3176_1_1017 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters), @LT.lt.{0} Real Real.instLT OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.zero (ec74239_3176_1_50 P) :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.chainSW OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.zero ec74239_3176_1_347 (ec74239_3176_1_50 P) ec74239_3176_1_1013 (ec74239_3176_1_367 P)

theorem ec74239_3176_1_1018 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters), @LT.lt.{0} Real Real.instLT OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.zero (ec74239_3176_1_4 P) :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.chainSW OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.zero (ec74239_3176_1_50 P) (ec74239_3176_1_4 P) (ec74239_3176_1_1017 P) (ec74239_3176_1_30 P)

theorem ec74239_3176_1_1019 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters), @LE.le.{0} Real Real.instLE (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.false (ec74239_3176_1_50 P)) (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.false (ec74239_3176_1_4 P)) :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.liftLe Bool.false (ec74239_3176_1_50 P) (ec74239_3176_1_4 P) (ec74239_3176_1_30 P) (ec74239_3176_1_1017 P)

theorem ec74239_3176_1_1020 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters), @LT.lt.{0} Real Real.instLT (@OfNat.ofNat.{0} Real (nat_lit 0) (@Zero.toOfNat0.{0} Real Real.instZero)) (@HPow.hPow.{0, 0, 0} Real Nat Real (@instHPow.{0, 0} Real Nat (@NPow.toPow.{0} Real (@Monoid.toNPow.{0} Real Real.instMonoid))) (ec74239_3176_1_4 P) ec74239_3176_1_47) :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) ↦ (ec74239_3176_1_259 P).1 (ec74239_3176_1_1018 P)

end Setup

variable {P} {ι : Type} [Fintype ι]

variable {x y z : ι → Mask P} {R S : Matrix ι ι ℤ} {d e : ℝ} {C : Setup P} {i : Label P}

omit [Fintype ι] in
theorem ec74239_5041_1_4 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters), @LE.le.{0} Real Real.instLE (@Nat.cast.{0} Real Real.instNatCast (OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters.s P)) (OAI.NumberTheory.ABC.Scale.S (OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters.σ P)) :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) ↦ (OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.scale_bounds P).2.1

omit [Fintype ι] in
theorem ec74239_5041_1_12 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (C : OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.Setup P), @LE.le.{0} Real Real.instLE (Real.exp (@HPow.hPow.{0, 0, 0} Real Nat Real (@instHPow.{0, 0} Real Nat (@NPow.toPow.{0} Real (@Monoid.toNPow.{0} Real Real.instMonoid))) (OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters.H P) (@OfNat.ofNat.{0} Nat (nat_lit 2) (instOfNatNat (nat_lit 2))))) (@Nat.cast.{0} Real Real.instNatCast (@OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.Setup.q P C)) :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (C : OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.Setup P) ↦ @OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.Setup.huge P C

omit [Fintype ι] in
theorem ec74239_5041_1_19 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters), And (@LE.le.{0} Real Real.instLE (@HPow.hPow.{0, 0, 0} Real Nat Real (@instHPow.{0, 0} Real Nat (@NPow.toPow.{0} Real (@Monoid.toNPow.{0} Real Real.instMonoid))) (OAI.NumberTheory.ABC.Scale.S (OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters.σ P)) (@OfNat.ofNat.{0} Nat (nat_lit 300) (instOfNatNat (nat_lit 300)))) (OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters.X P)) (@LE.le.{0} Real Real.instLE (Real.exp (@HMul.hMul.{0, 0, 0} Real Real Real (@instHMul.{0} Real Real.instMul) (@OfNat.ofNat.{0} Real (nat_lit 10000) (@instOfNatAtLeastTwo.{0} Real (nat_lit 10000) Real.instNatCast (@Nat.instAtLeastTwoHAddOfNat (@OfNat.ofNat.{0} Nat (nat_lit 9999) (instOfNatNat (nat_lit 9999))) (@Nat.instNeZeroSucc (@OfNat.ofNat.{0} Nat (nat_lit 9998) (instOfNatNat (nat_lit 9998))))))) (OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters.X P))) (OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters.H P)) :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) ↦ (OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.scale_bounds P).2.2

omit [Fintype ι] in
theorem ec74239_5041_1_23 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters), @LE.le.{0} Real Real.instLE (Real.exp (@HMul.hMul.{0, 0, 0} Real Real Real (@instHMul.{0} Real Real.instMul) (@OfNat.ofNat.{0} Real (nat_lit 10000) (@instOfNatAtLeastTwo.{0} Real (nat_lit 10000) Real.instNatCast (@Nat.instAtLeastTwoHAddOfNat (@OfNat.ofNat.{0} Nat (nat_lit 9999) (instOfNatNat (nat_lit 9999))) (@Nat.instNeZeroSucc (@OfNat.ofNat.{0} Nat (nat_lit 9998) (instOfNatNat (nat_lit 9998))))))) (OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters.X P))) (OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters.H P) :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) ↦ (ec74239_5041_1_19 P).2

omit [Fintype ι] in
@[reducible] noncomputable def ec74239_5041_1_50 :
    Nat → Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.pos ec74239_5041_1_36

omit [Fintype ι] in
@[reducible] noncomputable def ec74239_5041_1_52 :
    Nat → Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.neg ec74239_5041_1_44

omit [Fintype ι] in
@[reducible] noncomputable def ec74239_5041_1_54 :
    Nat → Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.neg ec74239_5041_1_36

omit [Fintype ι] in
@[reducible] noncomputable def ec74239_5041_1_56 :
    Nat → Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.neg ec74239_5041_1_38

omit [Fintype ι] in
@[reducible] noncomputable def ec74239_5041_1_57 :
    Nat → Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.pos ec74239_5041_1_44

omit [Fintype ι] in
@[reducible] noncomputable def ec74239_5041_1_60 :
    Nat → Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.pos ec74239_5041_1_38

omit [Fintype ι] in
@[reducible] noncomputable def ec74239_5041_1_64 :
    Nat :=
  ec74239_5041_1_50 (nat_lit 1)

omit [Fintype ι] in
@[reducible] noncomputable def ec74239_5041_1_65 :
    Nat :=
  ec74239_5041_1_57 (nat_lit 1)

omit [Fintype ι] in
@[reducible] noncomputable def ec74239_5041_1_68 :
    Nat :=
  ec74239_5041_1_56 (nat_lit 1)

omit [Fintype ι] in
@[reducible] noncomputable def ec74239_5041_1_72 :
    Nat :=
  ec74239_5041_1_60 (nat_lit 1)

omit [Fintype ι] in
@[reducible] noncomputable def ec74239_5041_1_74 :
    Nat :=
  ec74239_5041_1_54 (nat_lit 1)

omit [Fintype ι] in
@[reducible] noncomputable def ec74239_5041_1_81 :
    Nat → Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.neg ec74239_5041_1_67

omit [Fintype ι] in
@[reducible] noncomputable def ec74239_5041_1_82 :
    Nat → Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.neg ec74239_5041_1_62

omit [Fintype ι] in
@[reducible] noncomputable def ec74239_5041_1_83 :
    Nat → Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.neg ec74239_5041_1_76

omit [Fintype ι] in
@[reducible] noncomputable def ec74239_5041_1_85 :
    Nat → Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.pos ec74239_5041_1_62

omit [Fintype ι] in
@[reducible] noncomputable def ec74239_5041_1_91 :
    Nat → Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.pos ec74239_5041_1_67

omit [Fintype ι] in
@[reducible] noncomputable def ec74239_5041_1_95 :
    Nat → Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.pos ec74239_5041_1_76

omit [Fintype ι] in
theorem ec74239_5041_1_97 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (L : Real), @LE.le.{0} Real Real.instLE (@HPow.hPow.{0, 0, 0} Real Nat Real (@instHPow.{0, 0} Real Nat (@NPow.toPow.{0} Real (@Monoid.toNPow.{0} Real Real.instMonoid))) (@Nat.cast.{0} Real Real.instNatCast (OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters.s P)) (@OfNat.ofNat.{0} Nat (nat_lit 4) (instOfNatNat (nat_lit 4)))) L → @LE.le.{0} Real Real.instLE (Real.log (@Nat.cast.{0} Real Real.instNatCast (@Fintype.card.{0} (OAI.NumberTheory.ABC.Transport.Box (OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters.s P) L) (@OAI.NumberTheory.ABC.Transport.Box.instFintype (OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters.s P) L)))) (@HMul.hMul.{0, 0, 0} Real Real Real (@instHMul.{0} Real Real.instMul) (@HMul.hMul.{0, 0, 0} Real Real Real (@instHMul.{0} Real Real.instMul) (@OfNat.ofNat.{0} Real (nat_lit 4) (@instOfNatAtLeastTwo.{0} Real (nat_lit 4) Real.instNatCast (@Nat.instAtLeastTwoHAddOfNat (@OfNat.ofNat.{0} Nat (nat_lit 3) (instOfNatNat (nat_lit 3))) (@Nat.instNeZeroSucc (@OfNat.ofNat.{0} Nat (nat_lit 2) (instOfNatNat (nat_lit 2))))))) (@HPow.hPow.{0, 0, 0} Real Nat Real (@instHPow.{0, 0} Real Nat (@NPow.toPow.{0} Real (@Monoid.toNPow.{0} Real Real.instMonoid))) (@Nat.cast.{0} Real Real.instNatCast (OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters.s P)) (@OfNat.ofNat.{0} Nat (nat_lit 3) (instOfNatNat (nat_lit 3))))) L) :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (L : Real) (h : @LE.le.{0} Real Real.instLE (@HPow.hPow.{0, 0, 0} Real Nat Real (@instHPow.{0, 0} Real Nat (@NPow.toPow.{0} Real (@Monoid.toNPow.{0} Real Real.instMonoid))) (@Nat.cast.{0} Real Real.instNatCast (OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters.s P)) (@OfNat.ofNat.{0} Nat (nat_lit 4) (instOfNatNat (nat_lit 4)))) L) ↦ @OAI.NumberTheory.ABC.Transport.BoxTheorems.log_card OAI.NumberTheory.ABC.Transport.boxTheorems (OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters.s P) L (OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.s_min P) h

omit [Fintype ι] in
@[reducible] noncomputable def ec74239_5041_1_99 :
    Nat → Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.neg ec74239_5041_1_69

omit [Fintype ι] in
@[reducible] noncomputable def ec74239_5041_1_100 :
    Nat → Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.neg ec74239_5041_1_66

omit [Fintype ι] in
@[reducible] noncomputable def ec74239_5041_1_101 :
    Nat → Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.pos ec74239_5041_1_69

omit [Fintype ι] in
@[reducible] noncomputable def ec74239_5041_1_102 :
    Nat → Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.pos ec74239_5041_1_66

omit [Fintype ι] in
@[reducible] noncomputable def ec74239_5041_1_104 :
    Nat :=
  ec74239_5041_1_83 (nat_lit 1)

omit [Fintype ι] in
@[reducible] noncomputable def ec74239_5041_1_105 :
    Nat :=
  ec74239_5041_1_99 (nat_lit 1)

omit [Fintype ι] in
@[reducible] noncomputable def ec74239_5041_1_106 :
    Nat :=
  ec74239_5041_1_100 (nat_lit 1)

omit [Fintype ι] in
@[reducible] noncomputable def ec74239_5041_1_107 :
    Nat :=
  ec74239_5041_1_91 (nat_lit 1)

omit [Fintype ι] in
@[reducible] noncomputable def ec74239_5041_1_108 :
    Nat :=
  ec74239_5041_1_56 ec74239_5041_1_21

omit [Fintype ι] in
@[reducible] noncomputable def ec74239_5041_1_109 :
    Nat :=
  ec74239_5041_1_52 ec74239_5041_1_16

omit [Fintype ι] in
theorem ec74239_5041_1_110 :
    ∀ (s : OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 16124) ec74239_5041_1_62) (d : Nat) (x : Real) (t : OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 16124) d), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 16124) ec74239_5041_1_62 s (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 16124) d) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 16124) d x t) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 16124) ec74239_5041_1_62 s) x (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.pos ec74239_5041_1_62 d) :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.atomP (nat_lit 16124) ec74239_5041_1_62

omit [Fintype ι] in
@[reducible] noncomputable def ec74239_5041_1_112 :
    Nat :=
  ec74239_5041_1_82 (nat_lit 1)

omit [Fintype ι] in
@[reducible] noncomputable def ec74239_5041_1_113 :
    Nat :=
  Nat.mul (nat_lit 70) ec74239_5041_1_72

omit [Fintype ι] in
theorem ec74239_5041_1_114 :
    ∀ (s : OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 16124) ec74239_5041_1_62), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 16124) ec74239_5041_1_62 s ec74239_5041_1_62 s :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.full (nat_lit 16124) ec74239_5041_1_62

omit [Fintype ι] in
@[reducible] noncomputable def ec74239_5041_1_115 :
    Nat :=
  ec74239_5041_1_101 (nat_lit 1)

omit [Fintype ι] in
theorem ec74239_5041_1_116 :
    ∀ (slots : OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 16124) ec74239_5041_1_62) (k : Nat) (x y : Real) (kx ky : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 16124) ec74239_5041_1_62 slots) x kx → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 16124) ec74239_5041_1_62 slots) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg y) ky → ∀ (n : Nat), @Eq.{1} Bool (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.check (nat_lit 16124) ec74239_5041_1_62 (Nat.add k (Nat.mul (Nat.succ n) (Nat.add ky kx)))) Bool.true → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 16124) ec74239_5041_1_62 slots) k Bool.true → @LT.lt.{0} Real Real.instLT x y :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.concludeLT (nat_lit 16124) ec74239_5041_1_62

omit [Fintype ι] in
theorem ec74239_5041_1_117 :
    ∀ (s : OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 16124) ec74239_5041_1_62) (d : Nat) (x : Real) (t : OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 16124) d), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 16124) ec74239_5041_1_62 s (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 16124) d) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 16124) d x t) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 16124) ec74239_5041_1_62 s) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg x) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.neg ec74239_5041_1_62 d) :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.atomM (nat_lit 16124) ec74239_5041_1_62

omit [Fintype ι] in
@[reducible] noncomputable def ec74239_5041_1_119 :
    Nat :=
  ec74239_5041_1_81 (nat_lit 1)

omit [Fintype ι] in
theorem ec74239_5041_1_120 :
    ∀ (s : OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 16124) ec74239_5041_1_62) (d : Nat) (x : Real) (t : OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 16124) d), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 16124) ec74239_5041_1_62 s (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 16124) d) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 16124) d x t) → @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 16124) ec74239_5041_1_62 s d t :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.tail (nat_lit 16124) ec74239_5041_1_62

omit [Fintype ι] in
@[reducible] noncomputable def ec74239_5041_1_121 :
    Nat :=
  ec74239_5041_1_102 (nat_lit 1)

omit [Fintype ι] in
@[reducible] noncomputable def ec74239_5041_1_122 :
    Nat :=
  ec74239_5041_1_95 (nat_lit 1)

omit [Fintype ι] in
@[reducible] noncomputable def ec74239_5041_1_125 :
    Nat :=
  ec74239_5041_1_85 (nat_lit 1)

omit [Fintype ι] in
@[reducible] noncomputable def ec74239_5041_1_127 :
    Nat :=
  Nat.mul (nat_lit 1000000) ec74239_5041_1_74

omit [Fintype ι] in
@[reducible] noncomputable def ec74239_5041_1_128 :
    Nat :=
  ec74239_5041_1_60 ec74239_5041_1_21

omit [Fintype ι] in
@[reducible] noncomputable def ec74239_5041_1_129 :
    Nat :=
  ec74239_5041_1_57 ec74239_5041_1_16

omit [Fintype ι] in
@[reducible] noncomputable def ec74239_5041_1_131 :
    Nat :=
  ec74239_5041_1_50 ec74239_5041_1_2

omit [Fintype ι] in
@[reducible] noncomputable def ec74239_5041_1_132 :
    Nat :=
  Nat.add (nat_lit 0) ec74239_5041_1_64

omit [Fintype ι] in
@[reducible] noncomputable def ec74239_5041_1_133 :
    Nat → Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.neg ec74239_5041_1_123

omit [Fintype ι] in
@[reducible] noncomputable def ec74239_5041_1_134 :
    Nat → Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.pos ec74239_5041_1_130

omit [Fintype ι] in
@[reducible] noncomputable def ec74239_5041_1_135 :
    Nat → Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.neg ec74239_5041_1_130

omit [Fintype ι] in
@[reducible] noncomputable def ec74239_5041_1_136 :
    Nat → Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.pos ec74239_5041_1_123

omit [Fintype ι] in
@[reducible] noncomputable def ec74239_5041_1_137 :
    Nat → Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.neg ec74239_5041_1_124

omit [Fintype ι] in
@[reducible] noncomputable def ec74239_5041_1_138 :
    Nat → Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.pos ec74239_5041_1_124

omit [Fintype ι] in
@[reducible] noncomputable def ec74239_5041_1_139 :
    Nat :=
  ec74239_5041_1_136 (nat_lit 1)

omit [Fintype ι] in
@[reducible] noncomputable def ec74239_5041_1_140 :
    Nat :=
  ec74239_5041_1_135 (nat_lit 1)

omit [Fintype ι] in
@[reducible] noncomputable def ec74239_5041_1_141 :
    Nat :=
  Nat.mul (nat_lit 69) ec74239_5041_1_104

omit [Fintype ι] in
@[reducible] noncomputable def ec74239_5041_1_142 :
    Nat :=
  Nat.mul (nat_lit 100) ec74239_5041_1_108

omit [Fintype ι] in
@[reducible] noncomputable def ec74239_5041_1_144 :
    Nat :=
  Nat.mul (nat_lit 20493) ec74239_5041_1_119

omit [Fintype ι] in
@[reducible] noncomputable def ec74239_5041_1_147 :
    Nat :=
  Nat.add (nat_lit 0) ec74239_5041_1_129

omit [Fintype ι] in
@[reducible] noncomputable def ec74239_5041_1_148 :
    Nat :=
  Nat.mul (nat_lit 4) ec74239_5041_1_109

omit [Fintype ι] in
@[reducible] noncomputable def ec74239_5041_1_149 :
    Nat :=
  ec74239_5041_1_95 ec74239_5041_1_8

omit [Fintype ι] in
@[reducible] noncomputable def ec74239_5041_1_150 :
    Nat :=
  ec74239_5041_1_82 ec74239_5041_1_1

omit [Fintype ι] in
@[reducible] noncomputable def ec74239_5041_1_152 :
    Nat :=
  ec74239_5041_1_91 ec74239_5041_1_13

omit [Fintype ι] in
@[reducible] noncomputable def ec74239_5041_1_154 :
    Nat :=
  ec74239_5041_1_83 ec74239_5041_1_8

omit [Fintype ι] in
@[reducible] noncomputable def ec74239_5041_1_155 :
    Nat :=
  ec74239_5041_1_81 ec74239_5041_1_13

omit [Fintype ι] in
@[reducible] noncomputable def ec74239_5041_1_156 :
    Nat :=
  ec74239_5041_1_134 (nat_lit 1)

omit [Fintype ι] in
@[reducible] noncomputable def ec74239_5041_1_157 :
    Nat :=
  ec74239_5041_1_99 ec74239_5041_1_17

omit [Fintype ι] in
@[reducible] noncomputable def ec74239_5041_1_160 :
    Nat :=
  Nat.mul (nat_lit 3519) ec74239_5041_1_106

omit [Fintype ι] in
@[reducible] noncomputable def ec74239_5041_1_162 :
    Nat :=
  Nat.mul (nat_lit 3519) ec74239_5041_1_125

omit [Fintype ι] in
@[reducible] noncomputable def ec74239_5041_1_163 :
    Nat :=
  ec74239_5041_1_137 (nat_lit 1)

omit [Fintype ι] in
@[reducible] noncomputable def ec74239_5041_1_165 :
    Nat :=
  ec74239_5041_1_102 ec74239_5041_1_22

omit [Fintype ι] in
@[reducible] noncomputable def ec74239_5041_1_166 :
    Nat :=
  ec74239_5041_1_101 ec74239_5041_1_17

omit [Fintype ι] in
@[reducible] noncomputable def ec74239_5041_1_168 :
    Nat :=
  Nat.mul (nat_lit 69) ec74239_5041_1_105

omit [Fintype ι] in
@[reducible] noncomputable def ec74239_5041_1_169 :
    Nat :=
  ec74239_5041_1_138 (nat_lit 1)

omit [Fintype ι] in
@[reducible] noncomputable def ec74239_5041_1_171 :
    Nat :=
  ec74239_5041_1_133 (nat_lit 1)

omit [Fintype ι] in
@[reducible] noncomputable def ec74239_5041_1_172 :
    Nat :=
  ec74239_5041_1_85 ec74239_5041_1_1

omit [Fintype ι] in
@[reducible] noncomputable def ec74239_5041_1_173 :
    Nat :=
  ec74239_5041_1_100 ec74239_5041_1_22

omit [Fintype ι] in
@[reducible] noncomputable def ec74239_5041_1_174 :
    Nat :=
  Nat.mul (nat_lit 3519) ec74239_5041_1_112

omit [Fintype ι] in
@[reducible] noncomputable def ec74239_5041_1_175 :
    Nat → Nat :=
  Nat.add ec74239_5041_1_174

omit [Fintype ι] in
@[reducible] noncomputable def ec74239_5041_1_178 :
    Nat :=
  Nat.mul (Nat.succ (nat_lit 999999)) ec74239_5041_1_132

omit [Fintype ι] in
theorem ec74239_5041_1_180 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters), And (@LT.lt.{0} Real Real.instLT (@OfNat.ofNat.{0} Real (nat_lit 0) (@Zero.toOfNat0.{0} Real Real.instZero)) (OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters.H P) → @LT.lt.{0} Real Real.instLT (@OfNat.ofNat.{0} Real (nat_lit 0) (@Zero.toOfNat0.{0} Real Real.instZero)) (@HPow.hPow.{0, 0, 0} Real Nat Real (@instHPow.{0, 0} Real Nat (@NPow.toPow.{0} Real (@Monoid.toNPow.{0} Real Real.instMonoid))) (OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters.H P) ec74239_5041_1_40)) (And (@Eq.{1} Real (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.false (@HPow.hPow.{0, 0, 0} Real Nat Real (@instHPow.{0, 0} Real Nat (@NPow.toPow.{0} Real (@Monoid.toNPow.{0} Real Real.instMonoid))) (OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters.H P) ec74239_5041_1_40)) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale ec74239_5041_1_40 (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.false (OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters.H P)))) (@LE.le.{0} Real Real.instLE (@OfNat.ofNat.{0} Real (nat_lit 0) (@Zero.toOfNat0.{0} Real Real.instZero)) (OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters.H P) → @LE.le.{0} Real Real.instLE (OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters.H P) (@OfNat.ofNat.{0} Real (nat_lit 0) (@Zero.toOfNat0.{0} Real Real.instZero)) → @Eq.{1} Real (@HPow.hPow.{0, 0, 0} Real Nat Real (@instHPow.{0, 0} Real Nat (@NPow.toPow.{0} Real (@Monoid.toNPow.{0} Real Real.instMonoid))) (OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters.H P) ec74239_5041_1_40) (@OfNat.ofNat.{0} Real (nat_lit 0) (@Zero.toOfNat0.{0} Real Real.instZero)))) :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) ↦ (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.npowLit Bool.false (OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters.H P) ec74239_5041_1_40 (@Eq.refl.{1} Bool Bool.true)).2

omit [Fintype ι] in
@[reducible] noncomputable def ec74239_5041_1_181 :
    Nat :=
  Nat.mul (nat_lit 100) ec74239_5041_1_166

omit [Fintype ι] in
@[reducible] noncomputable def ec74239_5041_1_182 :
    Nat :=
  ec74239_5041_1_101 ec74239_5041_1_35

omit [Fintype ι] in
@[reducible] noncomputable def ec74239_5041_1_183 :
    Nat :=
  ec74239_5041_1_91 ec74239_5041_1_37

omit [Fintype ι] in
@[reducible] noncomputable def ec74239_5041_1_184 :
    Nat :=
  ec74239_5041_1_133 ec74239_5041_1_20

omit [Fintype ι] in
@[reducible] noncomputable def ec74239_5041_1_185 :
    Nat :=
  Nat.add (nat_lit 0) ec74239_5041_1_156

omit [Fintype ι] in
@[reducible] noncomputable def ec74239_5041_1_186 :
    Nat :=
  ec74239_5041_1_100 ec74239_5041_1_45

omit [Fintype ι] in
@[reducible] noncomputable def ec74239_5041_1_187 :
    Nat :=
  Nat.mul (nat_lit 61479) ec74239_5041_1_171

omit [Fintype ι] in
@[reducible] noncomputable def ec74239_5041_1_188 :
    Nat :=
  Nat.mul (nat_lit 7) ec74239_5041_1_156

omit [Fintype ι] in
@[reducible] noncomputable def ec74239_5041_1_189 :
    Nat :=
  ec74239_5041_1_99 ec74239_5041_1_35

omit [Fintype ι] in
@[reducible] noncomputable def ec74239_5041_1_191 :
    Nat :=
  ec74239_5041_1_83 ec74239_5041_1_34

omit [Fintype ι] in
@[reducible] noncomputable def ec74239_5041_1_192 :
    Nat :=
  ec74239_5041_1_95 ec74239_5041_1_34

omit [Fintype ι] in
@[reducible] noncomputable def ec74239_5041_1_193 :
    Nat :=
  Nat.mul (nat_lit 256) ec74239_5041_1_172

omit [Fintype ι] in
@[reducible] noncomputable def ec74239_5041_1_194 :
    Nat :=
  ec74239_5041_1_82 ec74239_5041_1_41

omit [Fintype ι] in
@[reducible] noncomputable def ec74239_5041_1_195 :
    Nat :=
  ec74239_5041_1_138 ec74239_5041_1_5

omit [Fintype ι] in
@[reducible] noncomputable def ec74239_5041_1_196 :
    Nat :=
  ec74239_5041_1_85 ec74239_5041_1_41

omit [Fintype ι] in
@[reducible] noncomputable def ec74239_5041_1_197 :
    Nat :=
  ec74239_5041_1_136 ec74239_5041_1_20

omit [Fintype ι] in
@[reducible] noncomputable def ec74239_5041_1_198 :
    Nat :=
  Nat.mul (nat_lit 69) ec74239_5041_1_171

omit [Fintype ι] in
@[reducible] noncomputable def ec74239_5041_1_199 :
    Nat :=
  Nat.mul (nat_lit 594) ec74239_5041_1_157

omit [Fintype ι] in
@[reducible] noncomputable def ec74239_5041_1_200 :
    Nat :=
  Nat.mul (nat_lit 263925) ec74239_5041_1_140

omit [Fintype ι] in
@[reducible] noncomputable def ec74239_5041_1_201 :
    Nat :=
  ec74239_5041_1_134 ec74239_5041_1_6

omit [Fintype ι] in
@[reducible] noncomputable def ec74239_5041_1_202 :
    Nat :=
  ec74239_5041_1_81 ec74239_5041_1_37

omit [Fintype ι] in
@[reducible] noncomputable def ec74239_5041_1_203 :
    Nat :=
  Nat.mul (nat_lit 3519) ec74239_5041_1_150

omit [Fintype ι] in
@[reducible] noncomputable def ec74239_5041_1_204 :
    Nat :=
  ec74239_5041_1_137 ec74239_5041_1_5

omit [Fintype ι] in
@[reducible] noncomputable def ec74239_5041_1_205 :
    Nat :=
  ec74239_5041_1_102 ec74239_5041_1_45

omit [Fintype ι] in
theorem ec74239_5041_1_206 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters), And (@LT.lt.{0} Real Real.instLT (@OfNat.ofNat.{0} Real (nat_lit 0) (@Zero.toOfNat0.{0} Real Real.instZero)) (ec74239_5041_1_0 P) → @LT.lt.{0} Real Real.instLT (@OfNat.ofNat.{0} Real (nat_lit 0) (@Zero.toOfNat0.{0} Real Real.instZero)) (@HPow.hPow.{0, 0, 0} Real Nat Real (@instHPow.{0, 0} Real Nat (@NPow.toPow.{0} Real (@Monoid.toNPow.{0} Real Real.instMonoid))) (ec74239_5041_1_0 P) ec74239_5041_1_32)) (And (@Eq.{1} Real (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.false (@HPow.hPow.{0, 0, 0} Real Nat Real (@instHPow.{0, 0} Real Nat (@NPow.toPow.{0} Real (@Monoid.toNPow.{0} Real Real.instMonoid))) (ec74239_5041_1_0 P) ec74239_5041_1_32)) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale ec74239_5041_1_32 (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.false (ec74239_5041_1_0 P)))) (@LE.le.{0} Real Real.instLE (@OfNat.ofNat.{0} Real (nat_lit 0) (@Zero.toOfNat0.{0} Real Real.instZero)) (ec74239_5041_1_0 P) → @LE.le.{0} Real Real.instLE (ec74239_5041_1_0 P) (@OfNat.ofNat.{0} Real (nat_lit 0) (@Zero.toOfNat0.{0} Real Real.instZero)) → @Eq.{1} Real (@HPow.hPow.{0, 0, 0} Real Nat Real (@instHPow.{0, 0} Real Nat (@NPow.toPow.{0} Real (@Monoid.toNPow.{0} Real Real.instMonoid))) (ec74239_5041_1_0 P) ec74239_5041_1_32) (@OfNat.ofNat.{0} Real (nat_lit 0) (@Zero.toOfNat0.{0} Real Real.instZero)))) :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) ↦ (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.npowLit Bool.false (ec74239_5041_1_0 P) ec74239_5041_1_32 (@Eq.refl.{1} Bool Bool.true)).2

omit [Fintype ι] in
@[reducible] noncomputable def ec74239_5041_1_208 :
    Nat :=
  Nat.mul (Nat.succ (nat_lit 3)) ec74239_5041_1_147

omit [Fintype ι] in
@[reducible] noncomputable def ec74239_5041_1_209 :
    Nat → Nat :=
  Nat.add ec74239_5041_1_194

omit [Fintype ι] in
theorem ec74239_5041_1_210 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters), @Eq.{1} Real (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.false (@HPow.hPow.{0, 0, 0} Real Nat Real (@instHPow.{0, 0} Real Nat (@NPow.toPow.{0} Real (@Monoid.toNPow.{0} Real Real.instMonoid))) (ec74239_5041_1_0 P) ec74239_5041_1_32)) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale ec74239_5041_1_32 (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.false (ec74239_5041_1_0 P))) :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) ↦ (ec74239_5041_1_206 P).2.1

omit [Fintype ι] in
@[reducible] noncomputable def ec74239_5041_1_211 :
    Nat :=
  Nat.mul (nat_lit 256) ec74239_5041_1_196

omit [Fintype ι] in
@[reducible] noncomputable def ec74239_5041_1_212 :
    Nat :=
  ec74239_5041_1_134 ec74239_5041_1_43

omit [Fintype ι] in
theorem ec74239_5041_1_213 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters), And (@LE.le.{0} Real Real.instLE (@OfNat.ofNat.{0} Real (nat_lit 0) (@Zero.toOfNat0.{0} Real Real.instZero)) (ec74239_5041_1_47 P) → @LE.le.{0} Real Real.instLE (@OfNat.ofNat.{0} Real (nat_lit 0) (@Zero.toOfNat0.{0} Real Real.instZero)) (@HPow.hPow.{0, 0, 0} Real Nat Real (@instHPow.{0, 0} Real Nat (@NPow.toPow.{0} Real (@Monoid.toNPow.{0} Real Real.instMonoid))) (ec74239_5041_1_47 P) ec74239_5041_1_33)) (And (@LT.lt.{0} Real Real.instLT (@OfNat.ofNat.{0} Real (nat_lit 0) (@Zero.toOfNat0.{0} Real Real.instZero)) (ec74239_5041_1_47 P) → @LT.lt.{0} Real Real.instLT (@OfNat.ofNat.{0} Real (nat_lit 0) (@Zero.toOfNat0.{0} Real Real.instZero)) (@HPow.hPow.{0, 0, 0} Real Nat Real (@instHPow.{0, 0} Real Nat (@NPow.toPow.{0} Real (@Monoid.toNPow.{0} Real Real.instMonoid))) (ec74239_5041_1_47 P) ec74239_5041_1_33)) (And (@Eq.{1} Real (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.false (@HPow.hPow.{0, 0, 0} Real Nat Real (@instHPow.{0, 0} Real Nat (@NPow.toPow.{0} Real (@Monoid.toNPow.{0} Real Real.instMonoid))) (ec74239_5041_1_47 P) ec74239_5041_1_33)) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale ec74239_5041_1_33 (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.false (ec74239_5041_1_47 P)))) (@LE.le.{0} Real Real.instLE (@OfNat.ofNat.{0} Real (nat_lit 0) (@Zero.toOfNat0.{0} Real Real.instZero)) (ec74239_5041_1_47 P) → @LE.le.{0} Real Real.instLE (ec74239_5041_1_47 P) (@OfNat.ofNat.{0} Real (nat_lit 0) (@Zero.toOfNat0.{0} Real Real.instZero)) → @Eq.{1} Real (@HPow.hPow.{0, 0, 0} Real Nat Real (@instHPow.{0, 0} Real Nat (@NPow.toPow.{0} Real (@Monoid.toNPow.{0} Real Real.instMonoid))) (ec74239_5041_1_47 P) ec74239_5041_1_33) (@OfNat.ofNat.{0} Real (nat_lit 0) (@Zero.toOfNat0.{0} Real Real.instZero))))) :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Rules.npowLit Bool.false (ec74239_5041_1_47 P) ec74239_5041_1_33 (@Eq.refl.{1} Bool Bool.true)

omit [Fintype ι] in
@[reducible] noncomputable def ec74239_5041_1_214 :
    Nat :=
  ec74239_5041_1_136 ec74239_5041_1_42

omit [Fintype ι] in
@[reducible] noncomputable def ec74239_5041_1_215 :
    Nat :=
  Nat.mul (nat_lit 100) ec74239_5041_1_197

omit [Fintype ι] in
@[reducible] noncomputable def ec74239_5041_1_216 :
    Nat :=
  Nat.mul (nat_lit 300) ec74239_5041_1_186

omit [Fintype ι] in
@[reducible] noncomputable def ec74239_5041_1_217 :
    Nat :=
  Nat.mul (nat_lit 12800) ec74239_5041_1_183

omit [Fintype ι] in
@[reducible] noncomputable def ec74239_5041_1_218 :
    Nat :=
  ec74239_5041_1_133 ec74239_5041_1_42

omit [Fintype ι] in
@[reducible] noncomputable def ec74239_5041_1_219 :
    Nat :=
  Nat.mul (nat_lit 6) ec74239_5041_1_184

omit [Fintype ι] in
@[reducible] noncomputable def ec74239_5041_1_220 :
    Nat :=
  Nat.mul (nat_lit 100) ec74239_5041_1_192

omit [Fintype ι] in
@[reducible] noncomputable def ec74239_5041_1_221 :
    Nat :=
  Nat.mul (nat_lit 256) ec74239_5041_1_182

omit [Fintype ι] in
@[reducible] noncomputable def ec74239_5041_1_222 :
    Nat :=
  ec74239_5041_1_135 ec74239_5041_1_43

omit [Fintype ι] in
@[reducible] noncomputable def ec74239_5041_1_224 :
    Nat :=
  Nat.mul (nat_lit 6) ec74239_5041_1_202

omit [Fintype ι] in
@[reducible] noncomputable def ec74239_5041_1_225 :
    Nat :=
  Nat.mul (nat_lit 64) ec74239_5041_1_201

omit [Fintype ι] in
@[reducible] noncomputable def ec74239_5041_1_226 :
    Nat :=
  ec74239_5041_1_137 ec74239_5041_1_31

omit [Fintype ι] in
@[reducible] noncomputable def ec74239_5041_1_227 :
    Nat :=
  Nat.mul (nat_lit 256) ec74239_5041_1_205

omit [Fintype ι] in
theorem ec74239_5041_1_228 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters), And (@LT.lt.{0} Real Real.instLT (@OfNat.ofNat.{0} Real (nat_lit 0) (@Zero.toOfNat0.{0} Real Real.instZero)) (ec74239_5041_1_47 P) → @LT.lt.{0} Real Real.instLT (@OfNat.ofNat.{0} Real (nat_lit 0) (@Zero.toOfNat0.{0} Real Real.instZero)) (@HPow.hPow.{0, 0, 0} Real Nat Real (@instHPow.{0, 0} Real Nat (@NPow.toPow.{0} Real (@Monoid.toNPow.{0} Real Real.instMonoid))) (ec74239_5041_1_47 P) ec74239_5041_1_33)) (And (@Eq.{1} Real (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.false (@HPow.hPow.{0, 0, 0} Real Nat Real (@instHPow.{0, 0} Real Nat (@NPow.toPow.{0} Real (@Monoid.toNPow.{0} Real Real.instMonoid))) (ec74239_5041_1_47 P) ec74239_5041_1_33)) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale ec74239_5041_1_33 (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.false (ec74239_5041_1_47 P)))) (@LE.le.{0} Real Real.instLE (@OfNat.ofNat.{0} Real (nat_lit 0) (@Zero.toOfNat0.{0} Real Real.instZero)) (ec74239_5041_1_47 P) → @LE.le.{0} Real Real.instLE (ec74239_5041_1_47 P) (@OfNat.ofNat.{0} Real (nat_lit 0) (@Zero.toOfNat0.{0} Real Real.instZero)) → @Eq.{1} Real (@HPow.hPow.{0, 0, 0} Real Nat Real (@instHPow.{0, 0} Real Nat (@NPow.toPow.{0} Real (@Monoid.toNPow.{0} Real Real.instMonoid))) (ec74239_5041_1_47 P) ec74239_5041_1_33) (@OfNat.ofNat.{0} Real (nat_lit 0) (@Zero.toOfNat0.{0} Real Real.instZero)))) :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) ↦ (ec74239_5041_1_213 P).2

omit [Fintype ι] in
@[reducible] noncomputable def ec74239_5041_1_229 :
    Nat :=
  Nat.mul (Nat.succ (nat_lit 2610577)) ec74239_5041_1_185

omit [Fintype ι] in
@[reducible] noncomputable def ec74239_5041_1_231 :
    Nat :=
  ec74239_5041_1_136 ec74239_5041_1_80

omit [Fintype ι] in
@[reducible] noncomputable def ec74239_5041_1_232 :
    Nat :=
  ec74239_5041_1_138 ec74239_5041_1_75

omit [Fintype ι] in
@[reducible] noncomputable def ec74239_5041_1_233 :
    Nat :=
  ec74239_5041_1_135 ec74239_5041_1_78

omit [Fintype ι] in
@[reducible] noncomputable def ec74239_5041_1_234 :
    Nat :=
  ec74239_5041_1_134 ec74239_5041_1_78

omit [Fintype ι] in
@[reducible] noncomputable def ec74239_5041_1_235 :
    Nat :=
  ec74239_5041_1_133 ec74239_5041_1_80

omit [Fintype ι] in
@[reducible] noncomputable def ec74239_5041_1_237 :
    Nat :=
  Nat.add ec74239_5041_1_222 (nat_lit 0)

omit [Fintype ι] in
@[reducible] noncomputable def ec74239_5041_1_238 :
    Nat :=
  Nat.mul (nat_lit 10) ec74239_5041_1_233

omit [Fintype ι] in
@[reducible] noncomputable def ec74239_5041_1_239 :
    Nat :=
  Nat.mul (nat_lit 6400) ec74239_5041_1_231

omit [Fintype ι] in
@[reducible] noncomputable def ec74239_5041_1_241 :
    Nat :=
  Nat.add ec74239_5041_1_148 ec74239_5041_1_65

omit [Fintype ι] in
@[reducible] noncomputable def ec74239_5041_1_242 :
    Nat :=
  Nat.add ec74239_5041_1_127 ec74239_5041_1_131

omit [Fintype ι] in
@[reducible] noncomputable def ec74239_5041_1_243 :
    Nat :=
  Nat.mul (nat_lit 64) ec74239_5041_1_234

omit [Fintype ι] in
@[reducible] noncomputable def ec74239_5041_1_247 :
    Nat :=
  Nat.mul (Nat.succ (nat_lit 639)) ec74239_5041_1_237

omit [Fintype ι] in
theorem ec74239_5041_1_249 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters), And (@LT.lt.{0} Real Real.instLT (@OfNat.ofNat.{0} Real (nat_lit 0) (@Zero.toOfNat0.{0} Real Real.instZero)) (Real.exp (ec74239_5041_1_246 P))) (@Eq.{1} Real (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.false (Real.exp (ec74239_5041_1_246 P))) (ec74239_5041_1_246 P)) :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Rules.exp_false (ec74239_5041_1_246 P)

omit [Fintype ι] in
theorem ec74239_5041_1_254 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters), @LT.lt.{0} Real Real.instLT (@OfNat.ofNat.{0} Real (nat_lit 0) (@Zero.toOfNat0.{0} Real Real.instZero)) (Real.exp (ec74239_5041_1_246 P)) :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) ↦ (ec74239_5041_1_249 P).1

omit [Fintype ι] in
theorem ec74239_5041_1_255 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters), @Eq.{1} Real (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.false (Real.exp (ec74239_5041_1_246 P))) (ec74239_5041_1_246 P) :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) ↦ (ec74239_5041_1_249 P).2

omit [Fintype ι] in
@[reducible] noncomputable def ec74239_5041_1_265 :
    Nat :=
  ec74239_5041_1_209 ec74239_5041_1_125

omit [Fintype ι] in
@[reducible] noncomputable def ec74239_5041_1_274 :
    Nat :=
  ec74239_5041_1_209 ec74239_5041_1_172

omit [Fintype ι] in
@[reducible] noncomputable def ec74239_5041_1_275 :
    Nat :=
  Nat.add ec74239_5041_1_163 ec74239_5041_1_195

omit [Fintype ι] in
@[reducible] noncomputable def ec74239_5041_1_276 :
    Nat :=
  Nat.add ec74239_5041_1_168 ec74239_5041_1_181

omit [Fintype ι] in
@[reducible] noncomputable def ec74239_5041_1_278 :
    Nat :=
  Nat.add ec74239_5041_1_191 ec74239_5041_1_149

omit [Fintype ι] in
@[reducible] noncomputable def ec74239_5041_1_279 :
    Nat :=
  ec74239_5041_1_175 ec74239_5041_1_193

omit [Fintype ι] in
@[reducible] noncomputable def ec74239_5041_1_281 :
    Nat :=
  Nat.add ec74239_5041_1_150 ec74239_5041_1_196

omit [Fintype ι] in
@[reducible] noncomputable def ec74239_5041_1_282 :
    Nat :=
  ec74239_5041_1_18 ec74239_5041_1_265

omit [Fintype ι] in
@[reducible] noncomputable def ec74239_5041_1_283 :
    Nat :=
  Nat.add ec74239_5041_1_216 ec74239_5041_1_165

omit [Fintype ι] in
@[reducible] noncomputable def ec74239_5041_1_285 :
    Nat :=
  Nat.add ec74239_5041_1_226 ec74239_5041_1_169

omit [Fintype ι] in
@[reducible] noncomputable def ec74239_5041_1_286 :
    Nat :=
  Nat.add ec74239_5041_1_144 ec74239_5041_1_217

omit [Fintype ι] in
@[reducible] noncomputable def ec74239_5041_1_287 :
    Nat :=
  ec74239_5041_1_175 ec74239_5041_1_211

omit [Fintype ι] in
@[reducible] noncomputable def ec74239_5041_1_288 :
    Nat :=
  Nat.add ec74239_5041_1_141 ec74239_5041_1_220

omit [Fintype ι] in
@[reducible] noncomputable def ec74239_5041_1_289 :
    Nat :=
  Nat.add ec74239_5041_1_224 ec74239_5041_1_152

omit [Fintype ι] in
@[reducible] noncomputable def ec74239_5041_1_291 :
    Nat :=
  Nat.add ec74239_5041_1_160 ec74239_5041_1_227

omit [Fintype ι] in
theorem ec74239_5041_1_293 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters), @LE.le.{0} Real Real.instLE (@Nat.cast.{0} Real Real.instNatCast ec74239_5041_1_259) (@Nat.cast.{0} Real Real.instNatCast (OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters.s P)) :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Asym.natLe ec74239_5041_1_259 (OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters.s P) (OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.scale_bounds P).1

omit [Fintype ι] in
@[reducible] noncomputable def ec74239_5041_1_294 :
    Nat :=
  ec74239_5041_1_3 ec74239_5041_1_278

omit [Fintype ι] in
@[reducible] noncomputable def ec74239_5041_1_296 :
    Nat :=
  ec74239_5041_1_18 ec74239_5041_1_281

omit [Fintype ι] in
@[reducible] noncomputable def ec74239_5041_1_297 :
    Nat :=
  Nat.mul (Nat.succ (nat_lit 593)) ec74239_5041_1_276

omit [Fintype ι] in
@[reducible] noncomputable def ec74239_5041_1_298 :
    Nat :=
  ec74239_5041_1_18 ec74239_5041_1_274

omit [Fintype ι] in
theorem ec74239_5041_1_299 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters), And (@LT.lt.{0} Real Real.instLT (@OfNat.ofNat.{0} Real (nat_lit 0) (@Zero.toOfNat0.{0} Real Real.instZero)) (Real.exp (ec74239_5041_1_295 P))) (@Eq.{1} Real (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.false (Real.exp (ec74239_5041_1_295 P))) (ec74239_5041_1_295 P)) :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Rules.exp_false (ec74239_5041_1_295 P)

omit [Fintype ι] in
@[reducible] noncomputable def ec74239_5041_1_300 :
    Nat :=
  Nat.add ec74239_5041_1_199 ec74239_5041_1_221

omit [Fintype ι] in
@[reducible] noncomputable def ec74239_5041_1_301 :
    Nat :=
  Nat.add ec74239_5041_1_200 ec74239_5041_1_225

omit [Fintype ι] in
@[reducible] noncomputable def ec74239_5041_1_302 :
    Nat :=
  Nat.add ec74239_5041_1_198 ec74239_5041_1_215

omit [Fintype ι] in
@[reducible] noncomputable def ec74239_5041_1_305 :
    Nat :=
  Nat.add ec74239_5041_1_203 ec74239_5041_1_211

omit [Fintype ι] in
theorem ec74239_5041_1_307 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters), @LT.lt.{0} Real Real.instLT (@OfNat.ofNat.{0} Real (nat_lit 0) (@Zero.toOfNat0.{0} Real Real.instZero)) (Real.exp (ec74239_5041_1_295 P)) :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) ↦ (ec74239_5041_1_299 P).1

omit [Fintype ι] in
@[reducible] noncomputable def ec74239_5041_1_308 :
    Nat :=
  Nat.mul (Nat.succ (nat_lit 299)) ec74239_5041_1_291

omit [Fintype ι] in
@[reducible] noncomputable def ec74239_5041_1_309 :
    Nat :=
  Nat.mul (Nat.succ (nat_lit 5)) ec74239_5041_1_286

omit [Fintype ι] in
@[reducible] noncomputable def ec74239_5041_1_310 :
    Nat :=
  Nat.mul (Nat.succ (nat_lit 12799)) ec74239_5041_1_289

omit [Fintype ι] in
@[reducible] noncomputable def ec74239_5041_1_311 :
    Nat :=
  ec74239_5041_1_18 ec74239_5041_1_283

omit [Fintype ι] in
@[reducible] noncomputable def ec74239_5041_1_316 :
    Nat :=
  Nat.add ec74239_5041_1_204 ec74239_5041_1_232

omit [Fintype ι] in
@[reducible] noncomputable def ec74239_5041_1_317 :
    Nat :=
  ec74239_5041_1_3 ec74239_5041_1_300

omit [Fintype ι] in
@[reducible] noncomputable def ec74239_5041_1_318 :
    Nat :=
  Nat.mul (Nat.succ (nat_lit 9)) ec74239_5041_1_301

omit [Fintype ι] in
@[reducible] noncomputable def ec74239_5041_1_319 :
    Nat :=
  Nat.mul (Nat.succ (nat_lit 38399)) ec74239_5041_1_302

omit [Fintype ι] in
@[reducible] noncomputable def ec74239_5041_1_321 :
    Nat :=
  Nat.add ec74239_5041_1_187 ec74239_5041_1_239

omit [Fintype ι] in
@[reducible] noncomputable def ec74239_5041_1_322 :
    Nat :=
  Nat.add ec74239_5041_1_219 ec74239_5041_1_235

omit [Fintype ι] in
@[reducible] noncomputable def ec74239_5041_1_324 :
    Nat :=
  Nat.add ec74239_5041_1_238 ec74239_5041_1_188

omit [Fintype ι] in
@[reducible] noncomputable def ec74239_5041_1_328 :
    Nat :=
  ec74239_5041_1_3 ec74239_5041_1_321

omit [Fintype ι] in
@[reducible] noncomputable def ec74239_5041_1_329 :
    Nat :=
  Nat.mul (Nat.succ (nat_lit 4095)) ec74239_5041_1_324

omit [Fintype ι] in
@[reducible] noncomputable def ec74239_5041_1_335 :
    Nat → Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.neg ec74239_5041_1_331

omit [Fintype ι] in
@[reducible] noncomputable def ec74239_5041_1_336 :
    Nat → Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.pos ec74239_5041_1_331

omit [Fintype ι] in
@[reducible] noncomputable def ec74239_5041_1_337 :
    Nat :=
  ec74239_5041_1_336 (nat_lit 1)

omit [Fintype ι] in
@[reducible] noncomputable def ec74239_5041_1_338 :
    Nat :=
  ec74239_5041_1_335 (nat_lit 1)

omit [Fintype ι] in
theorem ec74239_5041_1_340 :
    ∀ (d : Nat) (x : Real) (t : OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 850232) d), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 850232) ec74239_5041_1_67 ec74239_5041_1_314 (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 850232) d) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 850232) d x t) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 850232) ec74239_5041_1_67 ec74239_5041_1_314) x (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.pos ec74239_5041_1_67 d) :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.atomP (nat_lit 850232) ec74239_5041_1_67 ec74239_5041_1_314

omit [Fintype ι] in
theorem ec74239_5041_1_341 :
    ∀ (d : Nat) (x : Real) (t : OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 850232) d), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 850232) ec74239_5041_1_67 ec74239_5041_1_314 (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 850232) d) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 850232) d x t) → @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 850232) ec74239_5041_1_67 ec74239_5041_1_314 d t :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.tail (nat_lit 850232) ec74239_5041_1_67 ec74239_5041_1_314

omit [Fintype ι] in
theorem ec74239_5041_1_342 :
    ∀ (d : Nat) (x : Real) (t : OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 850232) d), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 850232) ec74239_5041_1_67 ec74239_5041_1_314 (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 850232) d) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 850232) d x t) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 850232) ec74239_5041_1_67 ec74239_5041_1_314) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg x) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.neg ec74239_5041_1_67 d) :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.atomM (nat_lit 850232) ec74239_5041_1_67 ec74239_5041_1_314

omit [Fintype ι] in
theorem ec74239_5041_1_344 :
    @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 850232) ec74239_5041_1_67 ec74239_5041_1_314 ec74239_5041_1_67 ec74239_5041_1_314 :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.full (nat_lit 850232) ec74239_5041_1_67 ec74239_5041_1_314

omit [Fintype ι] in
@[reducible] noncomputable def ec74239_5041_1_345 :
    Nat :=
  Nat.mul (nat_lit 70) ec74239_5041_1_337

omit [Fintype ι] in
@[reducible] noncomputable def ec74239_5041_1_346 :
    Nat :=
  ec74239_5041_1_336 ec74239_5041_1_7

omit [Fintype ι] in
theorem ec74239_5041_1_347 :
    ∀ (x : Real) (k n : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word ec74239_5041_1_339 x k → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word ec74239_5041_1_339 (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale n x) (Nat.mul n k) :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.scaleP ec74239_5041_1_339

omit [Fintype ι] in
theorem ec74239_5041_1_348 :
    ∀ (x : Real) (k n : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word ec74239_5041_1_339 (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg x) k → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word ec74239_5041_1_339 (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale n x)) (Nat.mul n k) :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.scaleM ec74239_5041_1_339

omit [Fintype ι] in
@[reducible] noncomputable def ec74239_5041_1_349 :
    Nat :=
  Nat.mul (nat_lit 1048576) ec74239_5041_1_337

omit [Fintype ι] in
@[reducible] noncomputable def ec74239_5041_1_351 :
    Nat :=
  ec74239_5041_1_335 ec74239_5041_1_7

omit [Fintype ι] in
@[reducible] noncomputable def ec74239_5041_1_352 :
    Nat :=
  Nat.mul (nat_lit 18446744073709551616) ec74239_5041_1_338

omit [Fintype ι] in
theorem ec74239_5041_1_353 :
    ∀ (k : Nat) (s : Bool) (n : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass ec74239_5041_1_339 k s → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass ec74239_5041_1_339 (Nat.mul (Nat.succ n) k) s :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.mul ec74239_5041_1_339

omit [Fintype ι] in
@[reducible] noncomputable def ec74239_5041_1_354 :
    Nat :=
  Nat.add (nat_lit 0) ec74239_5041_1_337

omit [Fintype ι] in
@[reducible] noncomputable def ec74239_5041_1_355 :
    Nat :=
  ec74239_5041_1_335 ec74239_5041_1_48

omit [Fintype ι] in
@[reducible] noncomputable def ec74239_5041_1_356 :
    Nat :=
  ec74239_5041_1_336 ec74239_5041_1_48

omit [Fintype ι] in
@[reducible] noncomputable def ec74239_5041_1_358 :
    Nat :=
  Nat.mul (nat_lit 3) ec74239_5041_1_346

omit [Fintype ι] in
theorem ec74239_5041_1_359 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (d : Nat) (x : Real) (t : OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 16124) d), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 16124) ec74239_5041_1_62 (ec74239_5041_1_326 P) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 16124) d) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 16124) d x t) → @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 16124) ec74239_5041_1_62 (ec74239_5041_1_326 P) d t :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) ↦ ec74239_5041_1_120 (ec74239_5041_1_326 P)

omit [Fintype ι] in
theorem ec74239_5041_1_361 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 16124) ec74239_5041_1_62 (ec74239_5041_1_326 P) ec74239_5041_1_62 (ec74239_5041_1_326 P) :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) ↦ ec74239_5041_1_114 (ec74239_5041_1_326 P)

omit [Fintype ι] in
theorem ec74239_5041_1_362 :
    ∀ (d : Nat) (x : Real) (t : OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 680) d), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 680) ec74239_5041_1_38 ec74239_5041_1_332 (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 680) d) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 680) d x t) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 680) ec74239_5041_1_38 ec74239_5041_1_332) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg x) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.neg ec74239_5041_1_38 d) :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.atomM (nat_lit 680) ec74239_5041_1_38 ec74239_5041_1_332

omit [Fintype ι] in
theorem ec74239_5041_1_363 :
    @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 680) ec74239_5041_1_38 ec74239_5041_1_332 ec74239_5041_1_38 ec74239_5041_1_332 :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.full (nat_lit 680) ec74239_5041_1_38 ec74239_5041_1_332

omit [Fintype ι] in
theorem ec74239_5041_1_364 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (d : Nat) (x : Real) (t : OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 16124) d), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 16124) ec74239_5041_1_62 (ec74239_5041_1_326 P) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 16124) d) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 16124) d x t) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 16124) ec74239_5041_1_62 (ec74239_5041_1_326 P)) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg x) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.neg ec74239_5041_1_62 d) :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) ↦ ec74239_5041_1_117 (ec74239_5041_1_326 P)

omit [Fintype ι] in
theorem ec74239_5041_1_367 :
    ∀ (d : Nat) (x : Real) (t : OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 680) d), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 680) ec74239_5041_1_38 ec74239_5041_1_332 (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 680) d) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 680) d x t) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 680) ec74239_5041_1_38 ec74239_5041_1_332) x (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.pos ec74239_5041_1_38 d) :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.atomP (nat_lit 680) ec74239_5041_1_38 ec74239_5041_1_332

omit [Fintype ι] in
@[reducible] noncomputable def ec74239_5041_1_368 :
    Nat :=
  Nat.mul (Nat.succ (nat_lit 1208925819596182430632456224767)) ec74239_5041_1_354

omit [Fintype ι] in
theorem ec74239_5041_1_369 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (d : Nat) (x : Real) (t : OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 16124) d), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 16124) ec74239_5041_1_62 (ec74239_5041_1_326 P) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 16124) d) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 16124) d x t) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 16124) ec74239_5041_1_62 (ec74239_5041_1_326 P)) x (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.pos ec74239_5041_1_62 d) :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) ↦ ec74239_5041_1_110 (ec74239_5041_1_326 P)

omit [Fintype ι] in
@[reducible] noncomputable def ec74239_5041_1_370 :
    Nat :=
  Nat.mul (nat_lit 2) ec74239_5041_1_356

omit [Fintype ι] in
theorem ec74239_5041_1_371 :
    ∀ (x : Real) (k n : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word ec74239_5041_1_366 (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg x) k → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word ec74239_5041_1_366 (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale n x)) (Nat.mul n k) :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.scaleM ec74239_5041_1_366

omit [Fintype ι] in
@[reducible] noncomputable def ec74239_5041_1_372 :
    Nat :=
  ec74239_5041_1_335 ec74239_5041_1_79

omit [Fintype ι] in
theorem ec74239_5041_1_373 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (x : Real) (k n : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec74239_5041_1_360 P) x k → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec74239_5041_1_360 P) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale n x) (Nat.mul n k) :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.scaleP (ec74239_5041_1_360 P)

omit [Fintype ι] in
@[reducible] noncomputable def ec74239_5041_1_374 :
    Nat :=
  ec74239_5041_1_336 ec74239_5041_1_79

omit [Fintype ι] in
theorem ec74239_5041_1_375 :
    ∀ (x : Real) (k n : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word ec74239_5041_1_366 x k → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word ec74239_5041_1_366 (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale n x) (Nat.mul n k) :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.scaleP ec74239_5041_1_366

omit [Fintype ι] in
theorem ec74239_5041_1_376 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (x : Real) (k n : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec74239_5041_1_360 P) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg x) k → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec74239_5041_1_360 P) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale n x)) (Nat.mul n k) :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.scaleM (ec74239_5041_1_360 P)

omit [Fintype ι] in
@[reducible] noncomputable def ec74239_5041_1_377 :
    Nat :=
  ec74239_5041_1_335 ec74239_5041_1_118

omit [Fintype ι] in
@[reducible] noncomputable def ec74239_5041_1_378 :
    Nat :=
  ec74239_5041_1_336 ec74239_5041_1_118

omit [Fintype ι] in
theorem ec74239_5041_1_379 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters), OAI.NumberTheory.Transcendence.Arith.Scl.Rules.Scale (@HMul.hMul.{0, 0, 0} Real Real Real (@instHMul.{0} Real Real.instMul) ec74239_5041_1_240 (ec74239_5041_1_260 P)) (ec74239_5041_1_260 P) Bool.false (nat_lit 4) (nat_lit 1) :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Rules.Scale.left ec74239_5041_1_240 (ec74239_5041_1_260 P) Bool.false (nat_lit 4) (nat_lit 1) (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.Scale.nat (nat_lit 4))

omit [Fintype ι] in
@[reducible] noncomputable def ec74239_5041_1_380 :
    Nat :=
  Nat.mul (nat_lit 100) ec74239_5041_1_372

omit [Fintype ι] in
theorem ec74239_5041_1_383 :
    ∀ (d : Nat) (x : Real) (t : OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 4000004) d), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 4000004) ec74239_5041_1_36 ec74239_5041_1_350 (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 4000004) d) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 4000004) d x t) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 4000004) ec74239_5041_1_36 ec74239_5041_1_350) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg x) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.neg ec74239_5041_1_36 d) :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.atomM (nat_lit 4000004) ec74239_5041_1_36 ec74239_5041_1_350

omit [Fintype ι] in
theorem ec74239_5041_1_384 :
    ∀ (d : Nat) (x : Real) (t : OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 4000004) d), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 4000004) ec74239_5041_1_36 ec74239_5041_1_350 (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 4000004) d) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 4000004) d x t) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 4000004) ec74239_5041_1_36 ec74239_5041_1_350) x (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.pos ec74239_5041_1_36 d) :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.atomP (nat_lit 4000004) ec74239_5041_1_36 ec74239_5041_1_350

omit [Fintype ι] in
theorem ec74239_5041_1_386 :
    @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 4000004) ec74239_5041_1_36 ec74239_5041_1_350 ec74239_5041_1_36 ec74239_5041_1_350 :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.full (nat_lit 4000004) ec74239_5041_1_36 ec74239_5041_1_350

omit [Fintype ι] in
@[reducible] noncomputable def ec74239_5041_1_388 :
    Nat :=
  ec74239_5041_1_335 ec74239_5041_1_159

omit [Fintype ι] in
@[reducible] noncomputable def ec74239_5041_1_389 :
    Nat :=
  Nat.add ec74239_5041_1_318 ec74239_5041_1_229

omit [Fintype ι] in
@[reducible] noncomputable def ec74239_5041_1_390 :
    Nat :=
  ec74239_5041_1_336 ec74239_5041_1_159

omit [Fintype ι] in
@[reducible] noncomputable def ec74239_5041_1_391 :
    Nat :=
  Nat.add ec74239_5041_1_322 ec74239_5041_1_214

omit [Fintype ι] in
@[reducible] noncomputable def ec74239_5041_1_394 :
    Nat :=
  ec74239_5041_1_336 ec74239_5041_1_190

omit [Fintype ι] in
@[reducible] noncomputable def ec74239_5041_1_395 :
    Nat :=
  ec74239_5041_1_335 ec74239_5041_1_190

omit [Fintype ι] in
theorem ec74239_5041_1_396 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (C : OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.Setup P), @LE.le.{0} Real Real.instLE (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.false (ec74239_5041_1_250 P)) (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.false (ec74239_5041_1_51 P C)) :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (C : OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.Setup P) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.liftLe Bool.false (ec74239_5041_1_250 P) (ec74239_5041_1_51 P C) (ec74239_5041_1_12 P C) (ec74239_5041_1_254 P)

omit [Fintype ι] in
@[reducible] noncomputable def ec74239_5041_1_397 :
    Nat :=
  Nat.mul (Nat.succ (nat_lit 639999)) ec74239_5041_1_391

omit [Fintype ι] in
@[reducible] noncomputable def ec74239_5041_1_399 :
    Nat :=
  Nat.mul (nat_lit 10000) ec74239_5041_1_395

omit [Fintype ι] in
@[reducible] noncomputable def ec74239_5041_1_400 :
    Nat :=
  ec74239_5041_1_336 ec74239_5041_1_223

omit [Fintype ι] in
@[reducible] noncomputable def ec74239_5041_1_402 :
    Nat :=
  ec74239_5041_1_335 ec74239_5041_1_223

omit [Fintype ι] in
theorem ec74239_5041_1_403 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (L : Real), And (@LE.le.{0} Real Real.instLE (@OfNat.ofNat.{0} Real (nat_lit 0) (@Zero.toOfNat0.{0} Real Real.instZero)) (ec74239_5041_1_382 P) → @LE.le.{0} Real Real.instLE L (@OfNat.ofNat.{0} Real (nat_lit 0) (@Zero.toOfNat0.{0} Real Real.instZero)) → @LE.le.{0} Real Real.instLE (@HMul.hMul.{0, 0, 0} Real Real Real (@instHMul.{0} Real Real.instMul) (ec74239_5041_1_382 P) L) (@OfNat.ofNat.{0} Real (nat_lit 0) (@Zero.toOfNat0.{0} Real Real.instZero))) (And (@LE.le.{0} Real Real.instLE (ec74239_5041_1_382 P) (@OfNat.ofNat.{0} Real (nat_lit 0) (@Zero.toOfNat0.{0} Real Real.instZero)) → @LE.le.{0} Real Real.instLE (@OfNat.ofNat.{0} Real (nat_lit 0) (@Zero.toOfNat0.{0} Real Real.instZero)) L → @LE.le.{0} Real Real.instLE (@HMul.hMul.{0, 0, 0} Real Real Real (@instHMul.{0} Real Real.instMul) (ec74239_5041_1_382 P) L) (@OfNat.ofNat.{0} Real (nat_lit 0) (@Zero.toOfNat0.{0} Real Real.instZero))) (And (@LE.le.{0} Real Real.instLE (ec74239_5041_1_382 P) (@OfNat.ofNat.{0} Real (nat_lit 0) (@Zero.toOfNat0.{0} Real Real.instZero)) → @LE.le.{0} Real Real.instLE L (@OfNat.ofNat.{0} Real (nat_lit 0) (@Zero.toOfNat0.{0} Real Real.instZero)) → @LE.le.{0} Real Real.instLE (@OfNat.ofNat.{0} Real (nat_lit 0) (@Zero.toOfNat0.{0} Real Real.instZero)) (@HMul.hMul.{0, 0, 0} Real Real Real (@instHMul.{0} Real Real.instMul) (ec74239_5041_1_382 P) L)) (And (@LE.le.{0} Real Real.instLE (@OfNat.ofNat.{0} Real (nat_lit 0) (@Zero.toOfNat0.{0} Real Real.instZero)) (ec74239_5041_1_382 P) → @LE.le.{0} Real Real.instLE (ec74239_5041_1_382 P) (@OfNat.ofNat.{0} Real (nat_lit 0) (@Zero.toOfNat0.{0} Real Real.instZero)) → @Eq.{1} Real (@HMul.hMul.{0, 0, 0} Real Real Real (@instHMul.{0} Real Real.instMul) (ec74239_5041_1_382 P) L) (@OfNat.ofNat.{0} Real (nat_lit 0) (@Zero.toOfNat0.{0} Real Real.instZero))) (And (@LE.le.{0} Real Real.instLE (@OfNat.ofNat.{0} Real (nat_lit 0) (@Zero.toOfNat0.{0} Real Real.instZero)) L → @LE.le.{0} Real Real.instLE L (@OfNat.ofNat.{0} Real (nat_lit 0) (@Zero.toOfNat0.{0} Real Real.instZero)) → @Eq.{1} Real (@HMul.hMul.{0, 0, 0} Real Real Real (@instHMul.{0} Real Real.instMul) (ec74239_5041_1_382 P) L) (@OfNat.ofNat.{0} Real (nat_lit 0) (@Zero.toOfNat0.{0} Real Real.instZero))) (And (@LT.lt.{0} Real Real.instLT (@OfNat.ofNat.{0} Real (nat_lit 0) (@Zero.toOfNat0.{0} Real Real.instZero)) (@HMul.hMul.{0, 0, 0} Real Real Real (@instHMul.{0} Real Real.instMul) (ec74239_5041_1_382 P) L) → @Eq.{1} Real (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.false (@HMul.hMul.{0, 0, 0} Real Real Real (@instHMul.{0} Real Real.instMul) (ec74239_5041_1_382 P) L)) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.add (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.false (ec74239_5041_1_382 P)) (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.false L))) (@LT.lt.{0} Real Real.instLT (@HMul.hMul.{0, 0, 0} Real Real Real (@instHMul.{0} Real Real.instMul) (ec74239_5041_1_382 P) L) (@OfNat.ofNat.{0} Real (nat_lit 0) (@Zero.toOfNat0.{0} Real Real.instZero)) → @Eq.{1} Real (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.false (@HMul.hMul.{0, 0, 0} Real Real Real (@instHMul.{0} Real Real.instMul) (ec74239_5041_1_382 P) L)) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.add (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.false (ec74239_5041_1_382 P)) (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.false L)))))))) :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (L : Real) ↦ (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.mul_rules Bool.false (ec74239_5041_1_382 P) L).2.2.2.2.2

omit [Fintype ι] in
theorem ec74239_5041_1_405 :
    ∀ (d : Nat) (x : Real) (t : OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 55670000) d), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 55670000) ec74239_5041_1_123 ec74239_5041_1_365 (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 55670000) d) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 55670000) d x t) → @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 55670000) ec74239_5041_1_123 ec74239_5041_1_365 d t :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.tail (nat_lit 55670000) ec74239_5041_1_123 ec74239_5041_1_365

omit [Fintype ι] in
theorem ec74239_5041_1_406 :
    ∀ (d : Nat) (x : Real) (t : OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 55670000) d), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 55670000) ec74239_5041_1_123 ec74239_5041_1_365 (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 55670000) d) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 55670000) d x t) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 55670000) ec74239_5041_1_123 ec74239_5041_1_365) x (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.pos ec74239_5041_1_123 d) :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.atomP (nat_lit 55670000) ec74239_5041_1_123 ec74239_5041_1_365

omit [Fintype ι] in
@[reducible] noncomputable def ec74239_5041_1_407 :
    Nat :=
  ec74239_5041_1_336 ec74239_5041_1_236

omit [Fintype ι] in
@[reducible] noncomputable def ec74239_5041_1_409 :
    Nat :=
  ec74239_5041_1_335 ec74239_5041_1_236

omit [Fintype ι] in
theorem ec74239_5041_1_410 :
    ∀ (d : Nat) (x : Real) (t : OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 55670000) d), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 55670000) ec74239_5041_1_123 ec74239_5041_1_365 (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 55670000) d) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 55670000) d x t) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 55670000) ec74239_5041_1_123 ec74239_5041_1_365) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg x) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.neg ec74239_5041_1_123 d) :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.atomM (nat_lit 55670000) ec74239_5041_1_123 ec74239_5041_1_365

omit [Fintype ι] in
@[reducible] noncomputable def ec74239_5041_1_411 :
    Nat :=
  Nat.mul (nat_lit 65536) ec74239_5041_1_402

omit [Fintype ι] in
theorem ec74239_5041_1_412 :
    @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 55670000) ec74239_5041_1_123 ec74239_5041_1_365 ec74239_5041_1_123 ec74239_5041_1_365 :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.full (nat_lit 55670000) ec74239_5041_1_123 ec74239_5041_1_365

omit [Fintype ι] in
theorem ec74239_5041_1_413 :
    ∀ (k l : Nat) (s t : Bool), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass ec74239_5041_1_408 k s → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass ec74239_5041_1_408 l t → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass ec74239_5041_1_408 (Nat.add k l) (Bool.or s t) :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.sum ec74239_5041_1_408

omit [Fintype ι] in
theorem ec74239_5041_1_415 :
    ∀ (k : Nat) (s : Bool) (n : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass ec74239_5041_1_408 k s → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass ec74239_5041_1_408 (Nat.mul (Nat.succ n) k) s :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.mul ec74239_5041_1_408

omit [Fintype ι] in
theorem ec74239_5041_1_416 :
    ∀ (x : Real) (k n : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word ec74239_5041_1_408 (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg x) k → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word ec74239_5041_1_408 (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale n x)) (Nat.mul n k) :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.scaleM ec74239_5041_1_408

omit [Fintype ι] in
theorem ec74239_5041_1_417 :
    ∀ (x y : Real) (k l : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word ec74239_5041_1_408 (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg x) k → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word ec74239_5041_1_408 y l → @LT.lt.{0} Real Real.instLT x y → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass ec74239_5041_1_408 (Nat.add k l) Bool.true :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.ofLT ec74239_5041_1_408

omit [Fintype ι] in
theorem ec74239_5041_1_418 :
    ∀ (x : Real) (k n : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word ec74239_5041_1_408 x k → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word ec74239_5041_1_408 (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale n x) (Nat.mul n k) :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.scaleP ec74239_5041_1_408

omit [Fintype ι] in
@[reducible] noncomputable def ec74239_5041_1_419 :
    Nat :=
  Nat.add ec74239_5041_1_275 ec74239_5041_1_316

omit [Fintype ι] in
@[reducible] noncomputable def ec74239_5041_1_420 :
    Nat :=
  Nat.add ec74239_5041_1_247 ec74239_5041_1_329

omit [Fintype ι] in
theorem ec74239_5041_1_422 :
    @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 503944) ec74239_5041_1_69 ec74239_5041_1_381 ec74239_5041_1_69 ec74239_5041_1_381 :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.full (nat_lit 503944) ec74239_5041_1_69 ec74239_5041_1_381

omit [Fintype ι] in
theorem ec74239_5041_1_423 :
    @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 1076) ec74239_5041_1_76 ec74239_5041_1_387 ec74239_5041_1_76 ec74239_5041_1_387 :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.full (nat_lit 1076) ec74239_5041_1_76 ec74239_5041_1_387

omit [Fintype ι] in
theorem ec74239_5041_1_425 :
    ∀ (d : Nat) (x : Real) (t : OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 503944) d), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 503944) ec74239_5041_1_69 ec74239_5041_1_381 (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 503944) d) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 503944) d x t) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 503944) ec74239_5041_1_69 ec74239_5041_1_381) x (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.pos ec74239_5041_1_69 d) :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.atomP (nat_lit 503944) ec74239_5041_1_69 ec74239_5041_1_381

omit [Fintype ι] in
theorem ec74239_5041_1_426 :
    ∀ (d : Nat) (x : Real) (t : OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 503944) d), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 503944) ec74239_5041_1_69 ec74239_5041_1_381 (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 503944) d) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 503944) d x t) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 503944) ec74239_5041_1_69 ec74239_5041_1_381) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg x) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.neg ec74239_5041_1_69 d) :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.atomM (nat_lit 503944) ec74239_5041_1_69 ec74239_5041_1_381

omit [Fintype ι] in
theorem ec74239_5041_1_427 :
    ∀ (d : Nat) (x : Real) (t : OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 503944) d), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 503944) ec74239_5041_1_69 ec74239_5041_1_381 (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 503944) d) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 503944) d x t) → @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 503944) ec74239_5041_1_69 ec74239_5041_1_381 d t :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.tail (nat_lit 503944) ec74239_5041_1_69 ec74239_5041_1_381

omit [Fintype ι] in
@[reducible] noncomputable def ec74239_5041_1_428 :
    Nat :=
  ec74239_5041_1_335 ec74239_5041_1_245

omit [Fintype ι] in
@[reducible] noncomputable def ec74239_5041_1_429 :
    Nat :=
  Nat.mul (nat_lit 300) ec74239_5041_1_409

omit [Fintype ι] in
@[reducible] noncomputable def ec74239_5041_1_430 :
    Nat :=
  ec74239_5041_1_336 ec74239_5041_1_245

omit [Fintype ι] in
theorem ec74239_5041_1_432 :
    ∀ (d : Nat) (x : Real) (t : OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 1076) d), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 1076) ec74239_5041_1_76 ec74239_5041_1_387 (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 1076) d) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 1076) d x t) → @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 1076) ec74239_5041_1_76 ec74239_5041_1_387 d t :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.tail (nat_lit 1076) ec74239_5041_1_76 ec74239_5041_1_387

omit [Fintype ι] in
theorem ec74239_5041_1_433 :
    ∀ (d : Nat) (x : Real) (t : OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 1076) d), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 1076) ec74239_5041_1_76 ec74239_5041_1_387 (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 1076) d) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 1076) d x t) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 1076) ec74239_5041_1_76 ec74239_5041_1_387) x (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.pos ec74239_5041_1_76 d) :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.atomP (nat_lit 1076) ec74239_5041_1_76 ec74239_5041_1_387

omit [Fintype ι] in
theorem ec74239_5041_1_434 :
    ∀ (d : Nat) (x : Real) (t : OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 1076) d), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 1076) ec74239_5041_1_76 ec74239_5041_1_387 (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 1076) d) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 1076) d x t) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 1076) ec74239_5041_1_76 ec74239_5041_1_387) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg x) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.neg ec74239_5041_1_76 d) :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.atomM (nat_lit 1076) ec74239_5041_1_76 ec74239_5041_1_387

omit [Fintype ι] in
theorem ec74239_5041_1_435 :
    ∀ (x : Real) (k n : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word ec74239_5041_1_424 (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg x) k → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word ec74239_5041_1_424 (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale n x)) (Nat.mul n k) :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.scaleM ec74239_5041_1_424

omit [Fintype ι] in
theorem ec74239_5041_1_436 :
    ∀ (x : Real) (k n : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word ec74239_5041_1_431 x k → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word ec74239_5041_1_431 (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale n x) (Nat.mul n k) :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.scaleP ec74239_5041_1_431

omit [Fintype ι] in
theorem ec74239_5041_1_437 :
    ∀ (x : Real) (k n : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word ec74239_5041_1_424 x k → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word ec74239_5041_1_424 (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale n x) (Nat.mul n k) :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.scaleP ec74239_5041_1_424

omit [Fintype ι] in
theorem ec74239_5041_1_439 :
    ∀ (k : Nat) (s : Bool) (n : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass ec74239_5041_1_424 k s → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass ec74239_5041_1_424 (Nat.mul (Nat.succ n) k) s :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.mul ec74239_5041_1_424

omit [Fintype ι] in
theorem ec74239_5041_1_440 :
    ∀ (x : Real) (k n : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word ec74239_5041_1_431 (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg x) k → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word ec74239_5041_1_431 (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale n x)) (Nat.mul n k) :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.scaleM ec74239_5041_1_431

omit [Fintype ι] in
@[reducible] noncomputable def ec74239_5041_1_441 :
    Nat :=
  ec74239_5041_1_335 ec74239_5041_1_258

omit [Fintype ι] in
@[reducible] noncomputable def ec74239_5041_1_442 :
    Nat :=
  ec74239_5041_1_336 ec74239_5041_1_258

omit [Fintype ι] in
theorem ec74239_5041_1_443 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (d : Nat) (x : Real) (t : OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 4531024) d), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 4531024) ec74239_5041_1_66 (ec74239_5041_1_393 P) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 4531024) d) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 4531024) d x t) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 4531024) ec74239_5041_1_66 (ec74239_5041_1_393 P)) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg x) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.neg ec74239_5041_1_66 d) :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.atomM (nat_lit 4531024) ec74239_5041_1_66 (ec74239_5041_1_393 P)

omit [Fintype ι] in
theorem ec74239_5041_1_444 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (d : Nat) (x : Real) (t : OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 4531024) d), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 4531024) ec74239_5041_1_66 (ec74239_5041_1_393 P) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 4531024) d) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 4531024) d x t) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 4531024) ec74239_5041_1_66 (ec74239_5041_1_393 P)) x (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.pos ec74239_5041_1_66 d) :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.atomP (nat_lit 4531024) ec74239_5041_1_66 (ec74239_5041_1_393 P)

omit [Fintype ι] in
theorem ec74239_5041_1_446 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 4531024) ec74239_5041_1_66 (ec74239_5041_1_393 P) ec74239_5041_1_66 (ec74239_5041_1_393 P) :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.full (nat_lit 4531024) ec74239_5041_1_66 (ec74239_5041_1_393 P)

omit [Fintype ι] in
theorem ec74239_5041_1_447 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (d : Nat) (x : Real) (t : OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 4531024) d), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 4531024) ec74239_5041_1_66 (ec74239_5041_1_393 P) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 4531024) d) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 4531024) d x t) → @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 4531024) ec74239_5041_1_66 (ec74239_5041_1_393 P) d t :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.tail (nat_lit 4531024) ec74239_5041_1_66 (ec74239_5041_1_393 P)

omit [Fintype ι] in
theorem ec74239_5041_1_448 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (x : Real) (k n : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec74239_5041_1_445 P) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg x) k → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec74239_5041_1_445 P) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale n x)) (Nat.mul n k) :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.scaleM (ec74239_5041_1_445 P)

omit [Fintype ι] in
theorem ec74239_5041_1_449 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (x : Real) (k n : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec74239_5041_1_445 P) x k → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec74239_5041_1_445 P) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale n x) (Nat.mul n k) :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.scaleP (ec74239_5041_1_445 P)

omit [Fintype ι] in
theorem ec74239_5041_1_450 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (k : Nat) (s : Bool) (n : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec74239_5041_1_445 P) k s → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec74239_5041_1_445 P) (Nat.mul (Nat.succ n) k) s :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.mul (ec74239_5041_1_445 P)

omit [Fintype ι] in
@[reducible] noncomputable def ec74239_5041_1_451 :
    Nat :=
  ec74239_5041_1_336 ec74239_5041_1_266

omit [Fintype ι] in
@[reducible] noncomputable def ec74239_5041_1_452 :
    Nat :=
  ec74239_5041_1_335 ec74239_5041_1_266

omit [Fintype ι] in
theorem ec74239_5041_1_453 :
    ∀ (d : Nat) (x : Real) (t : OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 16124) d), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 16124) ec74239_5041_1_62 ec74239_5041_1_404 (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 16124) d) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 16124) d x t) → @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 16124) ec74239_5041_1_62 ec74239_5041_1_404 d t :=
  ec74239_5041_1_120 ec74239_5041_1_404

omit [Fintype ι] in
theorem ec74239_5041_1_454 :
    ∀ (d : Nat) (x : Real) (t : OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 16124) d), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 16124) ec74239_5041_1_62 ec74239_5041_1_404 (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 16124) d) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 16124) d x t) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 16124) ec74239_5041_1_62 ec74239_5041_1_404) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg x) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.neg ec74239_5041_1_62 d) :=
  ec74239_5041_1_117 ec74239_5041_1_404

omit [Fintype ι] in
theorem ec74239_5041_1_455 :
    ∀ (d : Nat) (x : Real) (t : OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 16124) d), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 16124) ec74239_5041_1_62 ec74239_5041_1_404 (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 16124) d) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 16124) d x t) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 16124) ec74239_5041_1_62 ec74239_5041_1_404) x (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.pos ec74239_5041_1_62 d) :=
  ec74239_5041_1_110 ec74239_5041_1_404

omit [Fintype ι] in
@[reducible] noncomputable def ec74239_5041_1_456 :
    Nat :=
  ec74239_5041_1_336 ec74239_5041_1_277

omit [Fintype ι] in
theorem ec74239_5041_1_457 :
    @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 16124) ec74239_5041_1_62 ec74239_5041_1_404 ec74239_5041_1_62 ec74239_5041_1_404 :=
  ec74239_5041_1_114 ec74239_5041_1_404

omit [Fintype ι] in
@[reducible] noncomputable def ec74239_5041_1_458 :
    Nat :=
  ec74239_5041_1_335 ec74239_5041_1_277

omit [Fintype ι] in
theorem ec74239_5041_1_461 :
    ∀ (x : Real) (k n : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word ec74239_5041_1_459 (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg x) k → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word ec74239_5041_1_459 (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale n x)) (Nat.mul n k) :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.scaleM ec74239_5041_1_459

omit [Fintype ι] in
theorem ec74239_5041_1_462 :
    ∀ (x : Real) (k n : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word ec74239_5041_1_459 x k → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word ec74239_5041_1_459 (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale n x) (Nat.mul n k) :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.scaleP ec74239_5041_1_459

omit [Fintype ι] in
@[reducible] noncomputable def ec74239_5041_1_463 :
    Nat :=
  ec74239_5041_1_335 ec74239_5041_1_284

omit [Fintype ι] in
@[reducible] noncomputable def ec74239_5041_1_464 :
    Nat :=
  ec74239_5041_1_336 ec74239_5041_1_284

omit [Fintype ι] in
theorem ec74239_5041_1_465 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 16124) ec74239_5041_1_62 (ec74239_5041_1_421 P) ec74239_5041_1_62 (ec74239_5041_1_421 P) :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) ↦ ec74239_5041_1_114 (ec74239_5041_1_421 P)

omit [Fintype ι] in
theorem ec74239_5041_1_466 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (d : Nat) (x : Real) (t : OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 16124) d), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 16124) ec74239_5041_1_62 (ec74239_5041_1_421 P) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 16124) d) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 16124) d x t) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 16124) ec74239_5041_1_62 (ec74239_5041_1_421 P)) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg x) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.neg ec74239_5041_1_62 d) :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) ↦ ec74239_5041_1_117 (ec74239_5041_1_421 P)

omit [Fintype ι] in
theorem ec74239_5041_1_468 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (d : Nat) (x : Real) (t : OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 16124) d), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 16124) ec74239_5041_1_62 (ec74239_5041_1_421 P) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 16124) d) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 16124) d x t) → @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 16124) ec74239_5041_1_62 (ec74239_5041_1_421 P) d t :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) ↦ ec74239_5041_1_120 (ec74239_5041_1_421 P)

omit [Fintype ι] in
theorem ec74239_5041_1_469 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (d : Nat) (x : Real) (t : OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 16124) d), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 16124) ec74239_5041_1_62 (ec74239_5041_1_421 P) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 16124) d) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 16124) d x t) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 16124) ec74239_5041_1_62 (ec74239_5041_1_421 P)) x (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.pos ec74239_5041_1_62 d) :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) ↦ ec74239_5041_1_110 (ec74239_5041_1_421 P)

omit [Fintype ι] in
theorem ec74239_5041_1_471 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (x : Real) (k n : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec74239_5041_1_467 P) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg x) k → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec74239_5041_1_467 P) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale n x)) (Nat.mul n k) :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.scaleM (ec74239_5041_1_467 P)

omit [Fintype ι] in
@[reducible] noncomputable def ec74239_5041_1_472 :
    Nat :=
  ec74239_5041_1_335 ec74239_5041_1_304

omit [Fintype ι] in
theorem ec74239_5041_1_473 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (x : Real) (k n : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec74239_5041_1_467 P) x k → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec74239_5041_1_467 P) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale n x) (Nat.mul n k) :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.scaleP (ec74239_5041_1_467 P)

omit [Fintype ι] in
@[reducible] noncomputable def ec74239_5041_1_474 :
    Nat :=
  ec74239_5041_1_336 ec74239_5041_1_304

omit [Fintype ι] in
@[reducible] noncomputable def ec74239_5041_1_475 :
    Nat :=
  ec74239_5041_1_336 ec74239_5041_1_312

omit [Fintype ι] in
@[reducible] noncomputable def ec74239_5041_1_476 :
    Nat :=
  ec74239_5041_1_335 ec74239_5041_1_312

omit [Fintype ι] in
@[reducible] noncomputable def ec74239_5041_1_477 :
    Nat :=
  ec74239_5041_1_336 ec74239_5041_1_323

omit [Fintype ι] in
@[reducible] noncomputable def ec74239_5041_1_478 :
    Nat :=
  ec74239_5041_1_335 ec74239_5041_1_323

omit [Fintype ι] in
@[reducible] noncomputable def ec74239_5041_1_479 :
    Nat :=
  Nat.mul (nat_lit 2) ec74239_5041_1_476

omit [Fintype ι] in
@[reducible] noncomputable def ec74239_5041_1_480 :
    Nat :=
  ec74239_5041_1_336 ec74239_5041_1_327

omit [Fintype ι] in
@[reducible] noncomputable def ec74239_5041_1_481 :
    Nat :=
  ec74239_5041_1_335 ec74239_5041_1_327

omit [Fintype ι] in
theorem ec74239_5041_1_482 :
    ∀ (n : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word ec74239_5041_1_408 (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg ec74239_5041_1_49) ec74239_5041_1_171 → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word ec74239_5041_1_408 (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale n ec74239_5041_1_49)) (Nat.mul n ec74239_5041_1_171) :=
  ec74239_5041_1_416 ec74239_5041_1_49 ec74239_5041_1_171

omit [Fintype ι] in
theorem ec74239_5041_1_486 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (d : Nat) (x : Real) (t : OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 20) d), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 20) ec74239_5041_1_44 (ec74239_5041_1_483 P) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 20) d) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 20) d x t) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 20) ec74239_5041_1_44 (ec74239_5041_1_483 P)) x (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.pos ec74239_5041_1_44 d) :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.atomP (nat_lit 20) ec74239_5041_1_44 (ec74239_5041_1_483 P)

omit [Fintype ι] in
theorem ec74239_5041_1_487 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (d : Nat) (x : Real) (t : OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 20) d), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 20) ec74239_5041_1_44 (ec74239_5041_1_483 P) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 20) d) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 20) d x t) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 20) ec74239_5041_1_44 (ec74239_5041_1_483 P)) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg x) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.neg ec74239_5041_1_44 d) :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.atomM (nat_lit 20) ec74239_5041_1_44 (ec74239_5041_1_483 P)

omit [Fintype ι] in
theorem ec74239_5041_1_488 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 20) ec74239_5041_1_44 (ec74239_5041_1_483 P) ec74239_5041_1_44 (ec74239_5041_1_483 P) :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.full (nat_lit 20) ec74239_5041_1_44 (ec74239_5041_1_483 P)

omit [Fintype ι] in
@[reducible] noncomputable def ec74239_5041_1_489 :
    Nat :=
  Nat.add ec74239_5041_1_355 ec74239_5041_1_374

omit [Fintype ι] in
@[reducible] noncomputable def ec74239_5041_1_490 :
    Nat :=
  Nat.add ec74239_5041_1_380 ec74239_5041_1_345

omit [Fintype ι] in
@[reducible] noncomputable def ec74239_5041_1_492 :
    Nat :=
  Nat.add ec74239_5041_1_328 ec74239_5041_1_397

omit [Fintype ι] in
@[reducible] noncomputable def ec74239_5041_1_493 :
    Nat :=
  Nat.add ec74239_5041_1_390 ec74239_5041_1_349

omit [Fintype ι] in
@[reducible] noncomputable def ec74239_5041_1_495 :
    Nat :=
  Nat.add ec74239_5041_1_352 ec74239_5041_1_390

omit [Fintype ι] in
@[reducible] noncomputable def ec74239_5041_1_496 :
    Nat :=
  Nat.mul (Nat.succ (nat_lit 13107199)) ec74239_5041_1_489

omit [Fintype ι] in
@[reducible] noncomputable def ec74239_5041_1_497 :
    Nat :=
  Nat.mul (Nat.succ (nat_lit 131071)) ec74239_5041_1_490

omit [Fintype ι] in
theorem ec74239_5041_1_498 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (d : Nat) (x : Real) (t : OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 10725960) d), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 10725960) ec74239_5041_1_130 (ec74239_5041_1_484 P) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 10725960) d) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 10725960) d x t) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 10725960) ec74239_5041_1_130 (ec74239_5041_1_484 P)) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg x) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.neg ec74239_5041_1_130 d) :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.atomM (nat_lit 10725960) ec74239_5041_1_130 (ec74239_5041_1_484 P)

omit [Fintype ι] in
@[reducible] noncomputable def ec74239_5041_1_500 :
    Nat :=
  Nat.mul (Nat.succ (nat_lit 65535999998)) ec74239_5041_1_495

omit [Fintype ι] in
theorem ec74239_5041_1_501 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 10725960) ec74239_5041_1_130 (ec74239_5041_1_484 P) ec74239_5041_1_130 (ec74239_5041_1_484 P) :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.full (nat_lit 10725960) ec74239_5041_1_130 (ec74239_5041_1_484 P)

omit [Fintype ι] in
theorem ec74239_5041_1_502 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (d : Nat) (x : Real) (t : OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 10725960) d), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 10725960) ec74239_5041_1_130 (ec74239_5041_1_484 P) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 10725960) d) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 10725960) d x t) → @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 10725960) ec74239_5041_1_130 (ec74239_5041_1_484 P) d t :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.tail (nat_lit 10725960) ec74239_5041_1_130 (ec74239_5041_1_484 P)

omit [Fintype ι] in
theorem ec74239_5041_1_503 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (d : Nat) (x : Real) (t : OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 10725960) d), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 10725960) ec74239_5041_1_130 (ec74239_5041_1_484 P) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 10725960) d) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 10725960) d x t) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 10725960) ec74239_5041_1_130 (ec74239_5041_1_484 P)) x (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.pos ec74239_5041_1_130 d) :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.atomP (nat_lit 10725960) ec74239_5041_1_130 (ec74239_5041_1_484 P)

omit [Fintype ι] in
theorem ec74239_5041_1_504 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (x : Real) (k n : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec74239_5041_1_499 P) x k → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec74239_5041_1_499 P) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale n x) (Nat.mul n k) :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.scaleP (ec74239_5041_1_499 P)

omit [Fintype ι] in
theorem ec74239_5041_1_505 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (k l : Nat) (s t : Bool), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec74239_5041_1_499 P) k s → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec74239_5041_1_499 P) l t → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec74239_5041_1_499 P) (Nat.add k l) (Bool.or s t) :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.sum (ec74239_5041_1_499 P)

omit [Fintype ι] in
theorem ec74239_5041_1_506 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (k : Nat) (s : Bool) (n : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec74239_5041_1_499 P) k s → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec74239_5041_1_499 P) (Nat.mul (Nat.succ n) k) s :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.mul (ec74239_5041_1_499 P)

omit [Fintype ι] in
theorem ec74239_5041_1_507 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (x y : Real) (k l : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec74239_5041_1_499 P) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg x) k → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec74239_5041_1_499 P) y l → @LT.lt.{0} Real Real.instLT x y → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec74239_5041_1_499 P) (Nat.add k l) Bool.true :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.ofLT (ec74239_5041_1_499 P)

omit [Fintype ι] in
theorem ec74239_5041_1_508 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (x : Real) (k n : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec74239_5041_1_499 P) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg x) k → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec74239_5041_1_499 P) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale n x)) (Nat.mul n k) :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.scaleM (ec74239_5041_1_499 P)

omit [Fintype ι] in
@[reducible] noncomputable def ec74239_5041_1_509 :
    Nat :=
  Nat.add ec74239_5041_1_351 ec74239_5041_1_407

omit [Fintype ι] in
theorem ec74239_5041_1_510 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (C : OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.Setup P) (L : Real) (d : Nat) (x : Real) (t : OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 16) d), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 16) ec74239_5041_1_124 (ec74239_5041_1_491 P C L) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 16) d) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 16) d x t) → @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 16) ec74239_5041_1_124 (ec74239_5041_1_491 P C L) d t :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (C : OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.Setup P) (L : Real) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.tail (nat_lit 16) ec74239_5041_1_124 (ec74239_5041_1_491 P C L)

omit [Fintype ι] in
theorem ec74239_5041_1_512 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (C : OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.Setup P) (L : Real) (d : Nat) (x : Real) (t : OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 16) d), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 16) ec74239_5041_1_124 (ec74239_5041_1_491 P C L) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 16) d) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 16) d x t) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 16) ec74239_5041_1_124 (ec74239_5041_1_491 P C L)) x (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.pos ec74239_5041_1_124 d) :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (C : OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.Setup P) (L : Real) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.atomP (nat_lit 16) ec74239_5041_1_124 (ec74239_5041_1_491 P C L)

omit [Fintype ι] in
@[reducible] noncomputable def ec74239_5041_1_513 :
    Nat :=
  Nat.mul (Nat.succ (nat_lit 19660799)) ec74239_5041_1_509

omit [Fintype ι] in
theorem ec74239_5041_1_514 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (C : OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.Setup P) (L : Real) (d : Nat) (x : Real) (t : OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 16) d), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 16) ec74239_5041_1_124 (ec74239_5041_1_491 P C L) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 16) d) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 16) d x t) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 16) ec74239_5041_1_124 (ec74239_5041_1_491 P C L)) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg x) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.neg ec74239_5041_1_124 d) :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (C : OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.Setup P) (L : Real) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.atomM (nat_lit 16) ec74239_5041_1_124 (ec74239_5041_1_491 P C L)

omit [Fintype ι] in
theorem ec74239_5041_1_515 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (C : OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.Setup P) (L : Real), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 16) ec74239_5041_1_124 (ec74239_5041_1_491 P C L) ec74239_5041_1_124 (ec74239_5041_1_491 P C L) :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (C : OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.Setup P) (L : Real) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.full (nat_lit 16) ec74239_5041_1_124 (ec74239_5041_1_491 P C L)

omit [Fintype ι] in
@[reducible] noncomputable def ec74239_5041_1_516 :
    Nat :=
  Nat.add ec74239_5041_1_388 ec74239_5041_1_394

omit [Fintype ι] in
theorem ec74239_5041_1_517 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (C : OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.Setup P) (L : Real) (k l : Nat) (s t : Bool), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec74239_5041_1_511 P C L) k s → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec74239_5041_1_511 P C L) l t → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec74239_5041_1_511 P C L) (Nat.add k l) (Bool.or s t) :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (C : OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.Setup P) (L : Real) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.sum (ec74239_5041_1_511 P C L)

omit [Fintype ι] in
@[reducible] noncomputable def ec74239_5041_1_518 :
    Nat :=
  Nat.mul (Nat.succ (nat_lit 65535999999)) ec74239_5041_1_516

omit [Fintype ι] in
theorem ec74239_5041_1_519 :
    @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 850232) ec74239_5041_1_67 ec74239_5041_1_314 ec74239_5041_1_37 ec74239_5041_1_252 :=
  ec74239_5041_1_341 ec74239_5041_1_37 ec74239_5041_1_26 ec74239_5041_1_252 ec74239_5041_1_344

omit [Fintype ι] in
@[reducible] noncomputable def ec74239_5041_1_520 :
    Nat :=
  Nat.add ec74239_5041_1_377 ec74239_5041_1_451

omit [Fintype ι] in
@[reducible] noncomputable def ec74239_5041_1_521 :
    Nat :=
  Nat.add ec74239_5041_1_429 ec74239_5041_1_400

omit [Fintype ι] in
@[reducible] noncomputable def ec74239_5041_1_522 :
    Nat :=
  ec74239_5041_1_9 ec74239_5041_1_520

omit [Fintype ι] in
@[reducible] noncomputable def ec74239_5041_1_523 :
    Nat :=
  Nat.add ec74239_5041_1_399 ec74239_5041_1_442

omit [Fintype ι] in
@[reducible] noncomputable def ec74239_5041_1_524 :
    Nat :=
  Nat.mul (Nat.succ (nat_lit 65535)) ec74239_5041_1_521

omit [Fintype ι] in
@[reducible] noncomputable def ec74239_5041_1_525 :
    Nat :=
  Nat.add ec74239_5041_1_478 ec74239_5041_1_358

omit [Fintype ι] in
@[reducible] noncomputable def ec74239_5041_1_526 :
    Nat :=
  Nat.add ec74239_5041_1_472 ec74239_5041_1_378

omit [Fintype ι] in
@[reducible] noncomputable def ec74239_5041_1_527 :
    Nat :=
  ec74239_5041_1_9 ec74239_5041_1_523

omit [Fintype ι] in
@[reducible] noncomputable def ec74239_5041_1_528 :
    Nat :=
  Nat.add ec74239_5041_1_441 ec74239_5041_1_430

omit [Fintype ι] in
@[reducible] noncomputable def ec74239_5041_1_529 :
    Nat :=
  ec74239_5041_1_9 ec74239_5041_1_525

omit [Fintype ι] in
@[reducible] noncomputable def ec74239_5041_1_530 :
    Nat :=
  ec74239_5041_1_9 ec74239_5041_1_526

omit [Fintype ι] in
@[reducible] noncomputable def ec74239_5041_1_531 :
    Nat :=
  Nat.add ec74239_5041_1_481 ec74239_5041_1_370

omit [Fintype ι] in
@[reducible] noncomputable def ec74239_5041_1_532 :
    Nat :=
  ec74239_5041_1_9 ec74239_5041_1_528

omit [Fintype ι] in
theorem ec74239_5041_1_533 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 16124) ec74239_5041_1_62 (ec74239_5041_1_326 P) ec74239_5041_1_41 (ec74239_5041_1_263 P) :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) ↦ ec74239_5041_1_359 P ec74239_5041_1_41 (ec74239_5041_1_30 P) (ec74239_5041_1_263 P) (ec74239_5041_1_361 P)

omit [Fintype ι] in
@[reducible] noncomputable def ec74239_5041_1_534 :
    Nat :=
  ec74239_5041_1_9 ec74239_5041_1_531

omit [Fintype ι] in
theorem ec74239_5041_1_535 :
    @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 680) ec74239_5041_1_38 ec74239_5041_1_332 ec74239_5041_1_21 ec74239_5041_1_146 :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.tail (nat_lit 680) ec74239_5041_1_38 ec74239_5041_1_332 ec74239_5041_1_21 ec74239_5041_1_256 ec74239_5041_1_146 ec74239_5041_1_363

omit [Fintype ι] in
@[reducible] noncomputable def ec74239_5041_1_537 :
    Nat :=
  Nat.add ec74239_5041_1_428 ec74239_5041_1_475

omit [Fintype ι] in
@[reducible] noncomputable def ec74239_5041_1_538 :
    Nat :=
  Nat.add ec74239_5041_1_456 ec74239_5041_1_464

omit [Fintype ι] in
@[reducible] noncomputable def ec74239_5041_1_539 :
    Nat :=
  ec74239_5041_1_9 ec74239_5041_1_537

omit [Fintype ι] in
@[reducible] noncomputable def ec74239_5041_1_540 :
    Nat :=
  Nat.add ec74239_5041_1_463 ec74239_5041_1_475

omit [Fintype ι] in
theorem ec74239_5041_1_541 :
    @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 4000004) ec74239_5041_1_36 ec74239_5041_1_350 ec74239_5041_1_2 ec74239_5041_1_170 :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.tail (nat_lit 4000004) ec74239_5041_1_36 ec74239_5041_1_350 ec74239_5041_1_2 ec74239_5041_1_280 ec74239_5041_1_170 ec74239_5041_1_386

omit [Fintype ι] in
@[reducible] noncomputable def ec74239_5041_1_542 :
    Nat :=
  ec74239_5041_1_9 ec74239_5041_1_540

omit [Fintype ι] in
@[reducible] noncomputable def ec74239_5041_1_543 :
    Nat :=
  Nat.add ec74239_5041_1_479 ec74239_5041_1_474

omit [Fintype ι] in
@[reducible] noncomputable def ec74239_5041_1_545 :
    Nat :=
  ec74239_5041_1_9 ec74239_5041_1_543

omit [Fintype ι] in
@[reducible] noncomputable def ec74239_5041_1_546 :
    Nat :=
  Nat.add ec74239_5041_1_477 ec74239_5041_1_480

omit [Fintype ι] in
@[reducible] noncomputable def ec74239_5041_1_547 :
    Nat :=
  Nat.add ec74239_5041_1_411 ec74239_5041_1_493

omit [Fintype ι] in
theorem ec74239_5041_1_548 :
    @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 55670000) ec74239_5041_1_123 ec74239_5041_1_365 ec74239_5041_1_80 ec74239_5041_1_315 :=
  ec74239_5041_1_405 ec74239_5041_1_80 ec74239_5041_1_29 ec74239_5041_1_315 ec74239_5041_1_412

omit [Fintype ι] in
theorem ec74239_5041_1_549 :
    @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 1076) ec74239_5041_1_76 ec74239_5041_1_387 ec74239_5041_1_34 ec74239_5041_1_248 :=
  ec74239_5041_1_432 ec74239_5041_1_34 ec74239_5041_1_256 ec74239_5041_1_248 ec74239_5041_1_423

omit [Fintype ι] in
theorem ec74239_5041_1_550 :
    @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 503944) ec74239_5041_1_69 ec74239_5041_1_381 ec74239_5041_1_35 ec74239_5041_1_330 :=
  ec74239_5041_1_427 ec74239_5041_1_35 ec74239_5041_1_26 ec74239_5041_1_330 ec74239_5041_1_422

omit [Fintype ι] in
theorem ec74239_5041_1_551 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 4531024) ec74239_5041_1_66 (ec74239_5041_1_393 P) ec74239_5041_1_45 (ec74239_5041_1_334 P) :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) ↦ ec74239_5041_1_447 P ec74239_5041_1_45 (ec74239_5041_1_30 P) (ec74239_5041_1_334 P) (ec74239_5041_1_446 P)

omit [Fintype ι] in
theorem ec74239_5041_1_552 :
    @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 850232) ec74239_5041_1_67 ec74239_5041_1_314 ec74239_5041_1_13 ec74239_5041_1_143 :=
  ec74239_5041_1_341 ec74239_5041_1_13 ec74239_5041_1_29 ec74239_5041_1_143 ec74239_5041_1_519

omit [Fintype ι] in
theorem ec74239_5041_1_553 :
    @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 16124) ec74239_5041_1_62 ec74239_5041_1_404 ec74239_5041_1_41 ec74239_5041_1_357 :=
  ec74239_5041_1_453 ec74239_5041_1_41 ec74239_5041_1_27 ec74239_5041_1_357 ec74239_5041_1_457

omit [Fintype ι] in
@[reducible] noncomputable def ec74239_5041_1_555 :
    Nat :=
  Nat.add ec74239_5041_1_542 ec74239_5041_1_368

omit [Fintype ι] in
theorem ec74239_5041_1_556 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 16124) ec74239_5041_1_62 (ec74239_5041_1_326 P) ec74239_5041_1_1 ec74239_5041_1_164 :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) ↦ ec74239_5041_1_359 P ec74239_5041_1_1 (ec74239_5041_1_71 P) ec74239_5041_1_164 (ec74239_5041_1_533 P)

omit [Fintype ι] in
theorem ec74239_5041_1_557 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 16124) ec74239_5041_1_62 (ec74239_5041_1_421 P) ec74239_5041_1_41 (ec74239_5041_1_264 P) :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) ↦ ec74239_5041_1_468 P ec74239_5041_1_41 ec74239_5041_1_292 (ec74239_5041_1_264 P) (ec74239_5041_1_465 P)

omit [Fintype ι] in
@[reducible] noncomputable def ec74239_5041_1_558 :
    Nat :=
  Nat.add ec74239_5041_1_452 ec74239_5041_1_538

omit [Fintype ι] in
@[reducible] noncomputable def ec74239_5041_1_559 :
    Nat :=
  ec74239_5041_1_9 ec74239_5041_1_558

omit [Fintype ι] in
@[reducible] noncomputable def ec74239_5041_1_560 :
    Nat :=
  Nat.add ec74239_5041_1_497 ec74239_5041_1_518

omit [Fintype ι] in
@[reducible] noncomputable def ec74239_5041_1_562 :
    Nat :=
  Nat.add ec74239_5041_1_458 ec74239_5041_1_546

omit [Fintype ι] in
@[reducible] noncomputable def ec74239_5041_1_563 :
    Nat :=
  ec74239_5041_1_9 ec74239_5041_1_562

omit [Fintype ι] in
@[reducible] noncomputable def ec74239_5041_1_564 :
    Nat :=
  Nat.add ec74239_5041_1_500 ec74239_5041_1_530

omit [Fintype ι] in
@[reducible] noncomputable def ec74239_5041_1_565 :
    Nat :=
  Nat.add ec74239_5041_1_534 ec74239_5041_1_496

omit [Fintype ι] in
@[reducible] noncomputable def ec74239_5041_1_566 :
    Nat :=
  Nat.add ec74239_5041_1_524 ec74239_5041_1_532

omit [Fintype ι] in
theorem ec74239_5041_1_567 :
    @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 1076) ec74239_5041_1_76 ec74239_5041_1_387 ec74239_5041_1_8 ec74239_5041_1_153 :=
  ec74239_5041_1_432 ec74239_5041_1_8 ec74239_5041_1_25 ec74239_5041_1_153 ec74239_5041_1_549

omit [Fintype ι] in
theorem ec74239_5041_1_568 :
    @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 55670000) ec74239_5041_1_123 ec74239_5041_1_365 ec74239_5041_1_42 ec74239_5041_1_253 :=
  ec74239_5041_1_405 ec74239_5041_1_42 ec74239_5041_1_27 ec74239_5041_1_253 ec74239_5041_1_548

omit [Fintype ι] in
@[reducible] noncomputable def ec74239_5041_1_569 :
    Nat :=
  Nat.add ec74239_5041_1_547 ec74239_5041_1_513

omit [Fintype ι] in
theorem ec74239_5041_1_570 :
    @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 503944) ec74239_5041_1_69 ec74239_5041_1_381 ec74239_5041_1_17 ec74239_5041_1_167 :=
  ec74239_5041_1_427 ec74239_5041_1_17 ec74239_5041_1_256 ec74239_5041_1_167 ec74239_5041_1_550

omit [Fintype ι] in
theorem ec74239_5041_1_571 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 20) ec74239_5041_1_44 (ec74239_5041_1_483 P) ec74239_5041_1_16 (ec74239_5041_1_398 P) :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.tail (nat_lit 20) ec74239_5041_1_44 (ec74239_5041_1_483 P) ec74239_5041_1_16 (ec74239_5041_1_260 P) (ec74239_5041_1_398 P) (ec74239_5041_1_488 P)

omit [Fintype ι] in
@[reducible] noncomputable def ec74239_5041_1_573 :
    Nat :=
  Nat.add ec74239_5041_1_545 ec74239_5041_1_529

omit [Fintype ι] in
theorem ec74239_5041_1_574 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 4531024) ec74239_5041_1_66 (ec74239_5041_1_393 P) ec74239_5041_1_22 ec74239_5041_1_161 :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) ↦ ec74239_5041_1_447 P ec74239_5041_1_22 (ec74239_5041_1_261 P) ec74239_5041_1_161 (ec74239_5041_1_551 P)

omit [Fintype ι] in
theorem ec74239_5041_1_575 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 10725960) ec74239_5041_1_130 (ec74239_5041_1_484 P) ec74239_5041_1_78 (ec74239_5041_1_401 P) :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) ↦ ec74239_5041_1_502 P ec74239_5041_1_78 ec74239_5041_1_256 (ec74239_5041_1_401 P) (ec74239_5041_1_501 P)

omit [Fintype ι] in
theorem ec74239_5041_1_576 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 16124) ec74239_5041_1_62 (ec74239_5041_1_421 P) ec74239_5041_1_1 (ec74239_5041_1_176 P) :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) ↦ ec74239_5041_1_468 P ec74239_5041_1_1 ec74239_5041_1_49 (ec74239_5041_1_176 P) (ec74239_5041_1_557 P)

omit [Fintype ι] in
theorem ec74239_5041_1_577 :
    @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 16124) ec74239_5041_1_62 ec74239_5041_1_404 ec74239_5041_1_1 ec74239_5041_1_164 :=
  ec74239_5041_1_453 ec74239_5041_1_1 ec74239_5041_1_292 ec74239_5041_1_164 ec74239_5041_1_553

omit [Fintype ι] in
theorem ec74239_5041_1_578 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (C : OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.Setup P) (L : Real), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 16) ec74239_5041_1_124 (ec74239_5041_1_491 P C L) ec74239_5041_1_75 (ec74239_5041_1_470 P C) :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (C : OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.Setup P) (L : Real) ↦ ec74239_5041_1_510 P C L ec74239_5041_1_75 (ec74239_5041_1_207 P L) (ec74239_5041_1_470 P C) (ec74239_5041_1_515 P C L)

omit [Fintype ι] in
theorem ec74239_5041_1_580 :
    @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 55670000) ec74239_5041_1_123 ec74239_5041_1_365 ec74239_5041_1_20 ec74239_5041_1_145 :=
  ec74239_5041_1_405 ec74239_5041_1_20 ec74239_5041_1_25 ec74239_5041_1_145 ec74239_5041_1_568

omit [Fintype ι] in
@[reducible] noncomputable def ec74239_5041_1_581 :
    Nat :=
  Nat.add ec74239_5041_1_522 ec74239_5041_1_563

omit [Fintype ι] in
theorem ec74239_5041_1_582 :
    OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 55670000) ec74239_5041_1_123 ec74239_5041_1_365) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg ec74239_5041_1_49) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.neg ec74239_5041_1_123 (nat_lit 1)) :=
  ec74239_5041_1_410 (nat_lit 1) ec74239_5041_1_49 (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.nil (nat_lit 55670000)) ec74239_5041_1_580

omit [Fintype ι] in
@[reducible] noncomputable def ec74239_5041_1_583 :
    Nat :=
  Nat.add ec74239_5041_1_527 ec74239_5041_1_573

omit [Fintype ι] in
@[reducible] noncomputable def ec74239_5041_1_584 :
    Nat :=
  Nat.add ec74239_5041_1_539 ec74239_5041_1_569

omit [Fintype ι] in
@[reducible] noncomputable def ec74239_5041_1_585 :
    Nat :=
  Nat.add ec74239_5041_1_555 ec74239_5041_1_560

omit [Fintype ι] in
@[reducible] noncomputable def ec74239_5041_1_587 :
    Nat :=
  Nat.add ec74239_5041_1_559 ec74239_5041_1_564

omit [Fintype ι] in
theorem ec74239_5041_1_588 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 10725960) ec74239_5041_1_130 (ec74239_5041_1_484 P) ec74239_5041_1_43 (ec74239_5041_1_333 P) :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) ↦ ec74239_5041_1_502 P ec74239_5041_1_43 ec74239_5041_1_93 (ec74239_5041_1_333 P) (ec74239_5041_1_575 P)

omit [Fintype ι] in
theorem ec74239_5041_1_589 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (C : OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.Setup P) (L : Real), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 16) ec74239_5041_1_124 (ec74239_5041_1_491 P C L) ec74239_5041_1_31 (ec74239_5041_1_343 P C) :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (C : OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.Setup P) (L : Real) ↦ ec74239_5041_1_510 P C L ec74239_5041_1_31 (ec74239_5041_1_246 P) (ec74239_5041_1_343 P C) (ec74239_5041_1_578 P C L)

omit [Fintype ι] in
theorem ec74239_5041_1_592 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 10725960) ec74239_5041_1_130 (ec74239_5041_1_484 P) ec74239_5041_1_6 ec74239_5041_1_158 :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) ↦ ec74239_5041_1_502 P ec74239_5041_1_6 (ec74239_5041_1_261 P) ec74239_5041_1_158 (ec74239_5041_1_588 P)

omit [Fintype ι] in
theorem ec74239_5041_1_595 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (C : OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.Setup P) (L : Real), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 16) ec74239_5041_1_124 (ec74239_5041_1_491 P C L) ec74239_5041_1_5 (ec74239_5041_1_290 P) :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (C : OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.Setup P) (L : Real) ↦ ec74239_5041_1_510 P C L ec74239_5041_1_5 (ec74239_5041_1_86 P C) (ec74239_5041_1_290 P) (ec74239_5041_1_589 P C L)

omit [Fintype ι] in
@[reducible] noncomputable def ec74239_5041_1_596 :
    Nat :=
  Nat.add ec74239_5041_1_565 ec74239_5041_1_584

omit [Fintype ι] in
@[reducible] noncomputable def ec74239_5041_1_597 :
    Nat :=
  Nat.add ec74239_5041_1_566 ec74239_5041_1_583

omit [Fintype ι] in
theorem ec74239_5041_1_598 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 10725960) ec74239_5041_1_130 (ec74239_5041_1_484 P)) ec74239_5041_1_49 (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.pos ec74239_5041_1_130 (nat_lit 1)) :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) ↦ ec74239_5041_1_503 P (nat_lit 1) ec74239_5041_1_49 (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.nil (nat_lit 10725960)) (ec74239_5041_1_592 P)

omit [Fintype ι] in
theorem ec74239_5041_1_601 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (L : Real) (d : Nat) (x : Real) (t : OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 4835703278384729723054704558080) d), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 4835703278384729723054704558080) ec74239_5041_1_331 (ec74239_5041_1_600 P L) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 4835703278384729723054704558080) d) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 4835703278384729723054704558080) d x t) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 4835703278384729723054704558080) ec74239_5041_1_331 (ec74239_5041_1_600 P L)) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg x) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.neg ec74239_5041_1_331 d) :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (L : Real) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.atomM (nat_lit 4835703278384729723054704558080) ec74239_5041_1_331 (ec74239_5041_1_600 P L)

omit [Fintype ι] in
theorem ec74239_5041_1_603 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (L : Real) (d : Nat) (x : Real) (t : OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 4835703278384729723054704558080) d), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 4835703278384729723054704558080) ec74239_5041_1_331 (ec74239_5041_1_600 P L) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 4835703278384729723054704558080) d) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 4835703278384729723054704558080) d x t) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 4835703278384729723054704558080) ec74239_5041_1_331 (ec74239_5041_1_600 P L)) x (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.pos ec74239_5041_1_331 d) :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (L : Real) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.atomP (nat_lit 4835703278384729723054704558080) ec74239_5041_1_331 (ec74239_5041_1_600 P L)

omit [Fintype ι] in
theorem ec74239_5041_1_604 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (L : Real), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 4835703278384729723054704558080) ec74239_5041_1_331 (ec74239_5041_1_600 P L) ec74239_5041_1_331 (ec74239_5041_1_600 P L) :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (L : Real) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.full (nat_lit 4835703278384729723054704558080) ec74239_5041_1_331 (ec74239_5041_1_600 P L)

omit [Fintype ι] in
theorem ec74239_5041_1_605 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (L : Real) (d : Nat) (x : Real) (t : OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 4835703278384729723054704558080) d), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 4835703278384729723054704558080) ec74239_5041_1_331 (ec74239_5041_1_600 P L) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 4835703278384729723054704558080) d) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 4835703278384729723054704558080) d x t) → @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 4835703278384729723054704558080) ec74239_5041_1_331 (ec74239_5041_1_600 P L) d t :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (L : Real) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.tail (nat_lit 4835703278384729723054704558080) ec74239_5041_1_331 (ec74239_5041_1_600 P L)

omit [Fintype ι] in
theorem ec74239_5041_1_606 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (L x : Real) (k n : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec74239_5041_1_602 P L) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg x) k → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec74239_5041_1_602 P L) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale n x)) (Nat.mul n k) :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (L : Real) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.scaleM (ec74239_5041_1_602 P L)

omit [Fintype ι] in
theorem ec74239_5041_1_607 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (L x y : Real) (k l : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec74239_5041_1_602 P L) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg x) k → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec74239_5041_1_602 P L) y l → @LE.le.{0} Real Real.instLE x y → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec74239_5041_1_602 P L) (Nat.add k l) Bool.false :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (L : Real) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.ofLE (ec74239_5041_1_602 P L)

omit [Fintype ι] in
theorem ec74239_5041_1_608 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (L x y : Real) (k l : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec74239_5041_1_602 P L) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg x) k → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec74239_5041_1_602 P L) y l → @LT.lt.{0} Real Real.instLT x y → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec74239_5041_1_602 P L) (Nat.add k l) Bool.true :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (L : Real) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.ofLT (ec74239_5041_1_602 P L)

omit [Fintype ι] in
theorem ec74239_5041_1_609 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (L x y : Real) (k l : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec74239_5041_1_602 P L) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg x) k → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec74239_5041_1_602 P L) y l → @Eq.{1} Real x y → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec74239_5041_1_602 P L) (Nat.add k l) Bool.false :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (L : Real) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.ofEq (ec74239_5041_1_602 P L)

omit [Fintype ι] in
theorem ec74239_5041_1_610 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (L x y : Real) (k l : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec74239_5041_1_602 P L) x k → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec74239_5041_1_602 P L) y l → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec74239_5041_1_602 P L) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.add x y) (Nat.add k l) :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (L : Real) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.addP (ec74239_5041_1_602 P L)

omit [Fintype ι] in
theorem ec74239_5041_1_611 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (L x : Real) (k n : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec74239_5041_1_602 P L) x k → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec74239_5041_1_602 P L) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale n x) (Nat.mul n k) :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (L : Real) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.scaleP (ec74239_5041_1_602 P L)

omit [Fintype ι] in
theorem ec74239_5041_1_612 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (L : Real) (k : Nat) (s : Bool) (n : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec74239_5041_1_602 P L) k s → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec74239_5041_1_602 P L) (Nat.mul (Nat.succ n) k) s :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (L : Real) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.mul (ec74239_5041_1_602 P L)

omit [Fintype ι] in
theorem ec74239_5041_1_613 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (L x y : Real) (k l : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec74239_5041_1_602 P L) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg x) k → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec74239_5041_1_602 P L) y l → @Eq.{1} Real y x → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec74239_5041_1_602 P L) (Nat.add k l) Bool.false :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (L : Real) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.ofEqRev (ec74239_5041_1_602 P L)

omit [Fintype ι] in
theorem ec74239_5041_1_614 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (L : Real) (k l : Nat) (s t : Bool), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec74239_5041_1_602 P L) k s → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec74239_5041_1_602 P L) l t → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec74239_5041_1_602 P L) (Nat.add k l) (Bool.or s t) :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (L : Real) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.sum (ec74239_5041_1_602 P L)

omit [Fintype ι] in
@[reducible] noncomputable def ec74239_5041_1_615 :
    Nat :=
  Nat.add ec74239_5041_1_581 ec74239_5041_1_587

omit [Fintype ι] in
theorem ec74239_5041_1_616 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (L : Real) (n : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec74239_5041_1_602 P L) ec74239_5041_1_49 ec74239_5041_1_337 → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec74239_5041_1_602 P L) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale n ec74239_5041_1_49) (Nat.mul n ec74239_5041_1_337) :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (L : Real) ↦ ec74239_5041_1_611 P L ec74239_5041_1_49 ec74239_5041_1_337

omit [Fintype ι] in
@[reducible] noncomputable def ec74239_5041_1_617 :
    Nat :=
  Nat.add ec74239_5041_1_585 ec74239_5041_1_597

omit [Fintype ι] in
theorem ec74239_5041_1_618 :
    @LT.lt.{0} Real Real.instLT OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.zero ec74239_5041_1_280 :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.concludeLT (nat_lit 4000004) ec74239_5041_1_36 ec74239_5041_1_350 (Nat.add ec74239_5041_1_178 ec74239_5041_1_242) OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.zero ec74239_5041_1_280 (nat_lit 0) (ec74239_5041_1_54 ec74239_5041_1_2) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.zeroP ec74239_5041_1_385) (ec74239_5041_1_383 ec74239_5041_1_2 ec74239_5041_1_280 ec74239_5041_1_170 ec74239_5041_1_386) (nat_lit 0) (@Eq.refl.{1} Bool Bool.true) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.sum ec74239_5041_1_385 ec74239_5041_1_178 ec74239_5041_1_242 Bool.true Bool.false (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.mul ec74239_5041_1_385 ec74239_5041_1_132 Bool.true (nat_lit 999999) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.ofLT ec74239_5041_1_385 OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.zero ec74239_5041_1_49 (nat_lit 0) ec74239_5041_1_64 (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.zeroM ec74239_5041_1_385) (ec74239_5041_1_384 (nat_lit 1) ec74239_5041_1_49 (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.nil (nat_lit 4000004)) ec74239_5041_1_541) OAI.NumberTheory.Transcendence.Arith.Scl.Rules.one_rule)) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.ofEqRev ec74239_5041_1_385 (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale (nat_lit 1000000) ec74239_5041_1_49) ec74239_5041_1_280 ec74239_5041_1_127 ec74239_5041_1_131 (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.scaleM ec74239_5041_1_385 ec74239_5041_1_49 ec74239_5041_1_74 (nat_lit 1000000) (ec74239_5041_1_383 (nat_lit 1) ec74239_5041_1_49 (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.nil (nat_lit 4000004)) ec74239_5041_1_541)) (ec74239_5041_1_384 ec74239_5041_1_2 ec74239_5041_1_280 ec74239_5041_1_170 ec74239_5041_1_386) (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.Scale.linear ec74239_5041_1_280 ec74239_5041_1_49 Bool.false (nat_lit 1000000) (nat_lit 0) ec74239_5041_1_267)))

omit [Fintype ι] in
@[reducible] noncomputable def ec74239_5041_1_619 :
    Nat :=
  Nat.add ec74239_5041_1_596 ec74239_5041_1_615

omit [Fintype ι] in
theorem ec74239_5041_1_620 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters), @LT.lt.{0} Real Real.instLT OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.zero (ec74239_5041_1_47 P) :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.chainSW OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.zero ec74239_5041_1_280 (ec74239_5041_1_47 P) ec74239_5041_1_618 (ec74239_5041_1_293 P)

omit [Fintype ι] in
theorem ec74239_5041_1_621 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters), @LE.le.{0} Real Real.instLE (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.false (ec74239_5041_1_47 P)) (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.false (ec74239_5041_1_0 P)) :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.liftLe Bool.false (ec74239_5041_1_47 P) (ec74239_5041_1_0 P) (ec74239_5041_1_4 P) (ec74239_5041_1_620 P)

omit [Fintype ι] in
theorem ec74239_5041_1_622 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (L : Real), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 4835703278384729723054704558080) ec74239_5041_1_331 (ec74239_5041_1_600 P L) ec74239_5041_1_327 (ec74239_5041_1_599 P L) :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (L : Real) ↦ ec74239_5041_1_605 P L ec74239_5041_1_327 ec74239_5041_1_28 (ec74239_5041_1_599 P L) (ec74239_5041_1_604 P L)

omit [Fintype ι] in
theorem ec74239_5041_1_623 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (L : Real), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 4835703278384729723054704558080) ec74239_5041_1_331 (ec74239_5041_1_600 P L) ec74239_5041_1_323 (ec74239_5041_1_594 P L) :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (L : Real) ↦ ec74239_5041_1_605 P L ec74239_5041_1_323 (ec74239_5041_1_272 P) (ec74239_5041_1_594 P L) (ec74239_5041_1_622 P L)

omit [Fintype ι] in
theorem ec74239_5041_1_624 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (L : Real), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 4835703278384729723054704558080) ec74239_5041_1_331 (ec74239_5041_1_600 P L)) (ec74239_5041_1_24 P) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.pos ec74239_5041_1_331 ec74239_5041_1_312) :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (L : Real) ↦ ec74239_5041_1_603 P L ec74239_5041_1_312 (ec74239_5041_1_24 P) (ec74239_5041_1_593 P L) (ec74239_5041_1_623 P L)

omit [Fintype ι] in
theorem ec74239_5041_1_625 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (L : Real), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 4835703278384729723054704558080) ec74239_5041_1_331 (ec74239_5041_1_600 P L) ec74239_5041_1_312 (ec74239_5041_1_593 P L) :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (L : Real) ↦ ec74239_5041_1_605 P L ec74239_5041_1_312 (ec74239_5041_1_24 P) (ec74239_5041_1_593 P L) (ec74239_5041_1_623 P L)

omit [Fintype ι] in
theorem ec74239_5041_1_626 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (L : Real), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 4835703278384729723054704558080) ec74239_5041_1_331 (ec74239_5041_1_600 P L) ec74239_5041_1_304 (ec74239_5041_1_591 P L) :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (L : Real) ↦ ec74239_5041_1_605 P L ec74239_5041_1_304 (ec74239_5041_1_257 P) (ec74239_5041_1_591 P L) (ec74239_5041_1_625 P L)

omit [Fintype ι] in
theorem ec74239_5041_1_627 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (L : Real), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 4835703278384729723054704558080) ec74239_5041_1_331 (ec74239_5041_1_600 P L) ec74239_5041_1_284 (ec74239_5041_1_590 P L) :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (L : Real) ↦ ec74239_5041_1_605 P L ec74239_5041_1_284 (ec74239_5041_1_10 L) (ec74239_5041_1_590 P L) (ec74239_5041_1_626 P L)

omit [Fintype ι] in
theorem ec74239_5041_1_628 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (L : Real), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 4835703278384729723054704558080) ec74239_5041_1_331 (ec74239_5041_1_600 P L) ec74239_5041_1_277 (ec74239_5041_1_586 P L) :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (L : Real) ↦ ec74239_5041_1_605 P L ec74239_5041_1_277 (ec74239_5041_1_392 P) (ec74239_5041_1_586 P L) (ec74239_5041_1_627 P L)

omit [Fintype ι] in
theorem ec74239_5041_1_629 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (L : Real), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 4835703278384729723054704558080) ec74239_5041_1_331 (ec74239_5041_1_600 P L) ec74239_5041_1_266 (ec74239_5041_1_579 P L) :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (L : Real) ↦ ec74239_5041_1_605 P L ec74239_5041_1_266 (ec74239_5041_1_438 P L) (ec74239_5041_1_579 P L) (ec74239_5041_1_628 P L)

omit [Fintype ι] in
theorem ec74239_5041_1_630 :
    OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass ec74239_5041_1_408 (Nat.add ec74239_5041_1_319 ec74239_5041_1_492) (Bool.or Bool.true Bool.true) :=
  ec74239_5041_1_413 ec74239_5041_1_319 ec74239_5041_1_492 Bool.true Bool.true (ec74239_5041_1_415 ec74239_5041_1_302 Bool.true (nat_lit 38399) (ec74239_5041_1_417 ec74239_5041_1_87 ec74239_5041_1_53 ec74239_5041_1_198 ec74239_5041_1_215 (ec74239_5041_1_482 (nat_lit 69) ec74239_5041_1_582) (ec74239_5041_1_418 ec74239_5041_1_25 ec74239_5041_1_197 (nat_lit 100) (ec74239_5041_1_406 ec74239_5041_1_20 ec74239_5041_1_25 ec74239_5041_1_145 ec74239_5041_1_568)) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.concludeLT (nat_lit 1076) ec74239_5041_1_76 ec74239_5041_1_387 (Nat.add ec74239_5041_1_288 ec74239_5041_1_294) ec74239_5041_1_87 ec74239_5041_1_53 (Nat.mul (nat_lit 69) ec74239_5041_1_122) (Nat.mul (nat_lit 100) ec74239_5041_1_154) (ec74239_5041_1_436 ec74239_5041_1_49 ec74239_5041_1_122 (nat_lit 69) (ec74239_5041_1_433 (nat_lit 1) ec74239_5041_1_49 (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.nil (nat_lit 1076)) ec74239_5041_1_567)) (ec74239_5041_1_440 ec74239_5041_1_25 ec74239_5041_1_154 (nat_lit 100) (ec74239_5041_1_434 ec74239_5041_1_8 ec74239_5041_1_25 ec74239_5041_1_153 ec74239_5041_1_549)) (nat_lit 0) (@Eq.refl.{1} Bool Bool.true) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.sum ec74239_5041_1_431 ec74239_5041_1_288 ec74239_5041_1_294 Bool.true Bool.false (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.ofLT ec74239_5041_1_431 ec74239_5041_1_87 ec74239_5041_1_271 ec74239_5041_1_141 ec74239_5041_1_220 (ec74239_5041_1_440 ec74239_5041_1_49 ec74239_5041_1_104 (nat_lit 69) (ec74239_5041_1_434 (nat_lit 1) ec74239_5041_1_49 (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.nil (nat_lit 1076)) ec74239_5041_1_567)) (ec74239_5041_1_436 ec74239_5041_1_256 ec74239_5041_1_192 (nat_lit 100) (ec74239_5041_1_433 ec74239_5041_1_34 ec74239_5041_1_256 ec74239_5041_1_248 ec74239_5041_1_423)) OAI.NumberTheory.Transcendence.Arith.Scl.Rules.log_two_false.1) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.mul ec74239_5041_1_431 ec74239_5041_1_278 Bool.false (nat_lit 99) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.ofEqRev ec74239_5041_1_431 ec74239_5041_1_256 ec74239_5041_1_25 ec74239_5041_1_191 ec74239_5041_1_149 (ec74239_5041_1_434 ec74239_5041_1_34 ec74239_5041_1_256 ec74239_5041_1_248 ec74239_5041_1_423) (ec74239_5041_1_433 ec74239_5041_1_8 ec74239_5041_1_25 ec74239_5041_1_153 ec74239_5041_1_549) (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.Scale.K2 Bool.false))))))) (ec74239_5041_1_413 ec74239_5041_1_328 ec74239_5041_1_397 Bool.true Bool.false (ec74239_5041_1_415 ec74239_5041_1_321 Bool.true (nat_lit 99) (ec74239_5041_1_417 ec74239_5041_1_94 ec74239_5041_1_61 ec74239_5041_1_187 ec74239_5041_1_239 (ec74239_5041_1_482 (nat_lit 61479) ec74239_5041_1_582) (ec74239_5041_1_418 ec74239_5041_1_29 ec74239_5041_1_231 (nat_lit 6400) (ec74239_5041_1_406 ec74239_5041_1_80 ec74239_5041_1_29 ec74239_5041_1_315 ec74239_5041_1_412)) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.concludeLT (nat_lit 850232) ec74239_5041_1_67 ec74239_5041_1_314 (Nat.add ec74239_5041_1_309 ec74239_5041_1_310) ec74239_5041_1_94 ec74239_5041_1_61 (Nat.mul (nat_lit 61479) ec74239_5041_1_107) (Nat.mul (nat_lit 6400) ec74239_5041_1_155) (ec74239_5041_1_347 ec74239_5041_1_49 ec74239_5041_1_107 (nat_lit 61479) (ec74239_5041_1_340 (nat_lit 1) ec74239_5041_1_49 (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.nil (nat_lit 850232)) ec74239_5041_1_552)) (ec74239_5041_1_348 ec74239_5041_1_29 ec74239_5041_1_155 (nat_lit 6400) (ec74239_5041_1_342 ec74239_5041_1_13 ec74239_5041_1_29 ec74239_5041_1_143 ec74239_5041_1_519)) (nat_lit 1) (@Eq.refl.{1} Bool Bool.true) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.sum ec74239_5041_1_339 ec74239_5041_1_309 ec74239_5041_1_310 Bool.true Bool.false (ec74239_5041_1_353 ec74239_5041_1_286 Bool.true (nat_lit 5) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.ofLT ec74239_5041_1_339 ec74239_5041_1_88 ec74239_5041_1_58 ec74239_5041_1_144 ec74239_5041_1_217 (ec74239_5041_1_348 ec74239_5041_1_49 ec74239_5041_1_119 (nat_lit 20493) (ec74239_5041_1_342 (nat_lit 1) ec74239_5041_1_49 (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.nil (nat_lit 850232)) ec74239_5041_1_552)) (ec74239_5041_1_347 ec74239_5041_1_26 ec74239_5041_1_183 (nat_lit 12800) (ec74239_5041_1_340 ec74239_5041_1_37 ec74239_5041_1_26 ec74239_5041_1_252 ec74239_5041_1_344)) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.concludeLT (nat_lit 503944) ec74239_5041_1_69 ec74239_5041_1_381 (Nat.add ec74239_5041_1_297 ec74239_5041_1_317) ec74239_5041_1_88 ec74239_5041_1_58 (Nat.mul (nat_lit 20493) ec74239_5041_1_115) (Nat.mul (nat_lit 12800) ec74239_5041_1_189) (ec74239_5041_1_437 ec74239_5041_1_49 ec74239_5041_1_115 (nat_lit 20493) (ec74239_5041_1_425 (nat_lit 1) ec74239_5041_1_49 (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.nil (nat_lit 503944)) ec74239_5041_1_570)) (ec74239_5041_1_435 ec74239_5041_1_26 ec74239_5041_1_189 (nat_lit 12800) (ec74239_5041_1_426 ec74239_5041_1_35 ec74239_5041_1_26 ec74239_5041_1_330 ec74239_5041_1_422)) (nat_lit 1) (@Eq.refl.{1} Bool Bool.true) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.sum ec74239_5041_1_424 ec74239_5041_1_297 ec74239_5041_1_317 Bool.true Bool.false (ec74239_5041_1_439 ec74239_5041_1_276 Bool.true (nat_lit 593) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.ofLT ec74239_5041_1_424 ec74239_5041_1_87 ec74239_5041_1_271 ec74239_5041_1_168 ec74239_5041_1_181 (ec74239_5041_1_435 ec74239_5041_1_49 ec74239_5041_1_105 (nat_lit 69) (ec74239_5041_1_426 (nat_lit 1) ec74239_5041_1_49 (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.nil (nat_lit 503944)) ec74239_5041_1_570)) (ec74239_5041_1_437 ec74239_5041_1_256 ec74239_5041_1_166 (nat_lit 100) (ec74239_5041_1_425 ec74239_5041_1_17 ec74239_5041_1_256 ec74239_5041_1_167 ec74239_5041_1_550)) OAI.NumberTheory.Transcendence.Arith.Scl.Rules.log_two_false.1)) (ec74239_5041_1_439 ec74239_5041_1_300 Bool.false (nat_lit 99) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.ofLE ec74239_5041_1_424 (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale (nat_lit 594) ec74239_5041_1_256) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale (nat_lit 256) ec74239_5041_1_26) ec74239_5041_1_199 ec74239_5041_1_221 (ec74239_5041_1_435 ec74239_5041_1_256 ec74239_5041_1_157 (nat_lit 594) (ec74239_5041_1_426 ec74239_5041_1_17 ec74239_5041_1_256 ec74239_5041_1_167 ec74239_5041_1_550)) (ec74239_5041_1_437 ec74239_5041_1_26 ec74239_5041_1_182 (nat_lit 256) (ec74239_5041_1_425 ec74239_5041_1_35 ec74239_5041_1_26 ec74239_5041_1_330 ec74239_5041_1_422)) (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.Scale.enclose Bool.false (nat_lit 5) (nat_lit 256) (nat_lit 594) (nat_lit 595) (@Eq.refl.{1} Bool Bool.true) (@Eq.refl.{1} Bool Bool.true)).1)))))) (ec74239_5041_1_353 ec74239_5041_1_289 Bool.false (nat_lit 12799) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.ofEqRev ec74239_5041_1_339 (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale (nat_lit 6) ec74239_5041_1_26) ec74239_5041_1_29 ec74239_5041_1_224 ec74239_5041_1_152 (ec74239_5041_1_348 ec74239_5041_1_26 ec74239_5041_1_202 (nat_lit 6) (ec74239_5041_1_342 ec74239_5041_1_37 ec74239_5041_1_26 ec74239_5041_1_252 ec74239_5041_1_344)) (ec74239_5041_1_340 ec74239_5041_1_13 ec74239_5041_1_29 ec74239_5041_1_143 ec74239_5041_1_519) (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.Scale.Kpower Bool.false (nat_lit 15625) (nat_lit 6) (nat_lit 5) (@Eq.refl.{1} Bool Bool.true)))))))) (ec74239_5041_1_415 ec74239_5041_1_391 Bool.false (nat_lit 639999) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.ofEqRev ec74239_5041_1_408 (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.add ec74239_5041_1_55 ec74239_5041_1_29) ec74239_5041_1_27 ec74239_5041_1_322 ec74239_5041_1_214 (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.addM ec74239_5041_1_408 ec74239_5041_1_55 ec74239_5041_1_29 ec74239_5041_1_219 ec74239_5041_1_235 (ec74239_5041_1_416 ec74239_5041_1_25 ec74239_5041_1_184 (nat_lit 6) (ec74239_5041_1_410 ec74239_5041_1_20 ec74239_5041_1_25 ec74239_5041_1_145 ec74239_5041_1_568)) (ec74239_5041_1_410 ec74239_5041_1_80 ec74239_5041_1_29 ec74239_5041_1_315 ec74239_5041_1_412)) (ec74239_5041_1_406 ec74239_5041_1_42 ec74239_5041_1_27 ec74239_5041_1_253 ec74239_5041_1_548) (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.Scale.Kproduct Bool.false (nat_lit 1000000) (nat_lit 6) (nat_lit 2) (nat_lit 15625) (@Eq.refl.{1} Bool Bool.true) (@Eq.refl.{1} Bool Bool.true)))))

omit [Fintype ι] in
theorem ec74239_5041_1_631 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (L : Real), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec74239_5041_1_602 P L) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.add (ec74239_5041_1_392 P) (ec74239_5041_1_10 L)) ec74239_5041_1_538 → @Eq.{1} Real (ec74239_5041_1_438 P L) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.add (ec74239_5041_1_392 P) (ec74239_5041_1_10 L)) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec74239_5041_1_602 P L) (Nat.add ec74239_5041_1_452 ec74239_5041_1_538) Bool.false :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (L : Real) ↦ ec74239_5041_1_609 P L (ec74239_5041_1_438 P L) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.add (ec74239_5041_1_392 P) (ec74239_5041_1_10 L)) ec74239_5041_1_452 ec74239_5041_1_538 (ec74239_5041_1_601 P L ec74239_5041_1_266 (ec74239_5041_1_438 P L) (ec74239_5041_1_579 P L) (ec74239_5041_1_628 P L))

omit [Fintype ι] in
theorem ec74239_5041_1_632 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (L : Real), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 4835703278384729723054704558080) ec74239_5041_1_331 (ec74239_5041_1_600 P L) ec74239_5041_1_258 (ec74239_5041_1_572 P L) :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (L : Real) ↦ ec74239_5041_1_605 P L ec74239_5041_1_258 (ec74239_5041_1_295 P) (ec74239_5041_1_572 P L) (ec74239_5041_1_629 P L)

omit [Fintype ι] in
theorem ec74239_5041_1_633 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (L : Real), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 4835703278384729723054704558080) ec74239_5041_1_331 (ec74239_5041_1_600 P L)) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg (ec74239_5041_1_295 P)) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.neg ec74239_5041_1_331 ec74239_5041_1_258) :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (L : Real) ↦ ec74239_5041_1_601 P L ec74239_5041_1_258 (ec74239_5041_1_295 P) (ec74239_5041_1_572 P L) (ec74239_5041_1_629 P L)

omit [Fintype ι] in
theorem ec74239_5041_1_634 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (L : Real), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 4835703278384729723054704558080) ec74239_5041_1_331 (ec74239_5041_1_600 P L)) (ec74239_5041_1_295 P) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.pos ec74239_5041_1_331 ec74239_5041_1_258) :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (L : Real) ↦ ec74239_5041_1_603 P L ec74239_5041_1_258 (ec74239_5041_1_295 P) (ec74239_5041_1_572 P L) (ec74239_5041_1_629 P L)

omit [Fintype ι] in
theorem ec74239_5041_1_635 :
    @LT.lt.{0} Real Real.instLT ec74239_5041_1_92 ec74239_5041_1_59 :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.concludeLT (nat_lit 55670000) ec74239_5041_1_123 ec74239_5041_1_365 (Nat.add ec74239_5041_1_319 ec74239_5041_1_492) ec74239_5041_1_92 ec74239_5041_1_59 (Nat.mul (nat_lit 3519) ec74239_5041_1_139) (Nat.mul (nat_lit 256) ec74239_5041_1_218) (ec74239_5041_1_418 ec74239_5041_1_49 ec74239_5041_1_139 (nat_lit 3519) (ec74239_5041_1_406 (nat_lit 1) ec74239_5041_1_49 (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.nil (nat_lit 55670000)) ec74239_5041_1_580)) (ec74239_5041_1_416 ec74239_5041_1_27 ec74239_5041_1_218 (nat_lit 256) (ec74239_5041_1_410 ec74239_5041_1_42 ec74239_5041_1_27 ec74239_5041_1_253 ec74239_5041_1_548)) (nat_lit 2499) (@Eq.refl.{1} Bool Bool.true) ec74239_5041_1_630

omit [Fintype ι] in
theorem ec74239_5041_1_636 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (L : Real), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec74239_5041_1_602 P L) (ec74239_5041_1_313 P) ec74239_5041_1_430 → @Eq.{1} Real (ec74239_5041_1_313 P) (ec74239_5041_1_295 P) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec74239_5041_1_602 P L) (Nat.add ec74239_5041_1_441 ec74239_5041_1_430) Bool.false :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (L : Real) ↦ ec74239_5041_1_613 P L (ec74239_5041_1_295 P) (ec74239_5041_1_313 P) ec74239_5041_1_441 ec74239_5041_1_430 (ec74239_5041_1_633 P L)

omit [Fintype ι] in
theorem ec74239_5041_1_637 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (L : Real), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 4835703278384729723054704558080) ec74239_5041_1_331 (ec74239_5041_1_600 P L) ec74239_5041_1_245 (ec74239_5041_1_561 P L) :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (L : Real) ↦ ec74239_5041_1_605 P L ec74239_5041_1_245 (ec74239_5041_1_313 P) (ec74239_5041_1_561 P L) (ec74239_5041_1_632 P L)

omit [Fintype ι] in
theorem ec74239_5041_1_638 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (L : Real), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 4835703278384729723054704558080) ec74239_5041_1_331 (ec74239_5041_1_600 P L)) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg (ec74239_5041_1_313 P)) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.neg ec74239_5041_1_331 ec74239_5041_1_245) :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (L : Real) ↦ ec74239_5041_1_601 P L ec74239_5041_1_245 (ec74239_5041_1_313 P) (ec74239_5041_1_561 P L) (ec74239_5041_1_632 P L)

omit [Fintype ι] in
theorem ec74239_5041_1_639 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (L : Real), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 4835703278384729723054704558080) ec74239_5041_1_331 (ec74239_5041_1_600 P L)) (ec74239_5041_1_313 P) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.pos ec74239_5041_1_331 ec74239_5041_1_245) :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (L : Real) ↦ ec74239_5041_1_603 P L ec74239_5041_1_245 (ec74239_5041_1_313 P) (ec74239_5041_1_561 P L) (ec74239_5041_1_632 P L)

omit [Fintype ι] in
theorem ec74239_5041_1_640 :
    OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass ec74239_5041_1_459 (Nat.add ec74239_5041_1_174 ec74239_5041_1_211) Bool.true :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.ofLT ec74239_5041_1_459 ec74239_5041_1_92 ec74239_5041_1_59 ec74239_5041_1_174 ec74239_5041_1_211 (ec74239_5041_1_461 ec74239_5041_1_49 ec74239_5041_1_112 (nat_lit 3519) (ec74239_5041_1_454 (nat_lit 1) ec74239_5041_1_49 (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.nil (nat_lit 16124)) ec74239_5041_1_577)) (ec74239_5041_1_462 ec74239_5041_1_27 ec74239_5041_1_196 (nat_lit 256) (ec74239_5041_1_455 ec74239_5041_1_41 ec74239_5041_1_27 ec74239_5041_1_357 ec74239_5041_1_457)) ec74239_5041_1_635

omit [Fintype ι] in
theorem ec74239_5041_1_641 :
    OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass ec74239_5041_1_459 ec74239_5041_1_298 Bool.false → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass ec74239_5041_1_459 (Nat.add ec74239_5041_1_287 ec74239_5041_1_298) (Bool.or Bool.true Bool.false) :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.sum ec74239_5041_1_459 ec74239_5041_1_287 ec74239_5041_1_298 Bool.true Bool.false ec74239_5041_1_640

omit [Fintype ι] in
theorem ec74239_5041_1_642 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (L : Real), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec74239_5041_1_602 P L) (ec74239_5041_1_24 P) ec74239_5041_1_475 → @LE.le.{0} Real Real.instLE (ec74239_5041_1_313 P) (ec74239_5041_1_24 P) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec74239_5041_1_602 P L) (Nat.add ec74239_5041_1_428 ec74239_5041_1_475) Bool.false :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (L : Real) ↦ ec74239_5041_1_607 P L (ec74239_5041_1_313 P) (ec74239_5041_1_24 P) ec74239_5041_1_428 ec74239_5041_1_475 (ec74239_5041_1_638 P L)

omit [Fintype ι] in
theorem ec74239_5041_1_643 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (L : Real), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 4835703278384729723054704558080) ec74239_5041_1_331 (ec74239_5041_1_600 P L)) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg (ec74239_5041_1_30 P)) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.neg ec74239_5041_1_331 ec74239_5041_1_236) :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (L : Real) ↦ ec74239_5041_1_601 P L ec74239_5041_1_236 (ec74239_5041_1_30 P) (ec74239_5041_1_554 P L) (ec74239_5041_1_637 P L)

omit [Fintype ι] in
theorem ec74239_5041_1_644 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (L : Real), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 4835703278384729723054704558080) ec74239_5041_1_331 (ec74239_5041_1_600 P L) ec74239_5041_1_236 (ec74239_5041_1_554 P L) :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (L : Real) ↦ ec74239_5041_1_605 P L ec74239_5041_1_236 (ec74239_5041_1_30 P) (ec74239_5041_1_554 P L) (ec74239_5041_1_637 P L)

omit [Fintype ι] in
theorem ec74239_5041_1_645 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (L : Real), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 4835703278384729723054704558080) ec74239_5041_1_331 (ec74239_5041_1_600 P L)) (ec74239_5041_1_30 P) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.pos ec74239_5041_1_331 ec74239_5041_1_236) :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (L : Real) ↦ ec74239_5041_1_603 P L ec74239_5041_1_236 (ec74239_5041_1_30 P) (ec74239_5041_1_554 P L) (ec74239_5041_1_637 P L)

omit [Fintype ι] in
theorem ec74239_5041_1_646 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (L : Real), @Eq.{1} Real (ec74239_5041_1_257 P) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale (nat_lit 2) (ec74239_5041_1_24 P)) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec74239_5041_1_602 P L) (Nat.add ec74239_5041_1_479 ec74239_5041_1_474) Bool.false :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (L : Real) ↦ ec74239_5041_1_613 P L (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale (nat_lit 2) (ec74239_5041_1_24 P)) (ec74239_5041_1_257 P) ec74239_5041_1_479 ec74239_5041_1_474 (ec74239_5041_1_606 P L (ec74239_5041_1_24 P) ec74239_5041_1_476 (nat_lit 2) (ec74239_5041_1_601 P L ec74239_5041_1_312 (ec74239_5041_1_24 P) (ec74239_5041_1_593 P L) (ec74239_5041_1_623 P L))) (ec74239_5041_1_603 P L ec74239_5041_1_304 (ec74239_5041_1_257 P) (ec74239_5041_1_591 P L) (ec74239_5041_1_625 P L))

omit [Fintype ι] in
theorem ec74239_5041_1_647 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (L : Real), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec74239_5041_1_602 P L) (Nat.add ec74239_5041_1_479 ec74239_5041_1_474) Bool.false :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (L : Real) ↦ ec74239_5041_1_646 P L (ec74239_5041_1_180 P).2.1

omit [Fintype ι] in
theorem ec74239_5041_1_648 :
    OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass ec74239_5041_1_459 (Nat.add ec74239_5041_1_287 ec74239_5041_1_298) (Bool.or Bool.true Bool.false) :=
  ec74239_5041_1_641 (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.mul ec74239_5041_1_459 ec74239_5041_1_274 Bool.false (nat_lit 255) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.ofEqRev ec74239_5041_1_459 ec74239_5041_1_27 ec74239_5041_1_292 ec74239_5041_1_194 ec74239_5041_1_172 (ec74239_5041_1_454 ec74239_5041_1_41 ec74239_5041_1_27 ec74239_5041_1_357 ec74239_5041_1_457) (ec74239_5041_1_455 ec74239_5041_1_1 ec74239_5041_1_292 ec74239_5041_1_164 ec74239_5041_1_553) (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.Scale.liftUnit Bool.false ec74239_5041_1_280 Bool.false (nat_lit 1000000) (nat_lit 1) ec74239_5041_1_267)))

omit [Fintype ι] in
theorem ec74239_5041_1_649 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (L : Real), @LE.le.{0} Real Real.instLE (ec74239_5041_1_10 L) (ec74239_5041_1_24 P) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec74239_5041_1_602 P L) (Nat.add ec74239_5041_1_463 ec74239_5041_1_475) Bool.false :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (L : Real) ↦ ec74239_5041_1_607 P L (ec74239_5041_1_10 L) (ec74239_5041_1_24 P) ec74239_5041_1_463 ec74239_5041_1_475 (ec74239_5041_1_601 P L ec74239_5041_1_284 (ec74239_5041_1_10 L) (ec74239_5041_1_590 P L) (ec74239_5041_1_626 P L)) (ec74239_5041_1_624 P L)

omit [Fintype ι] in
theorem ec74239_5041_1_650 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (L : Real), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec74239_5041_1_602 P L) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale (nat_lit 300) (ec74239_5041_1_30 P))) (Nat.mul (nat_lit 300) ec74239_5041_1_409) :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (L : Real) ↦ ec74239_5041_1_606 P L (ec74239_5041_1_30 P) ec74239_5041_1_409 (nat_lit 300) (ec74239_5041_1_643 P L)

omit [Fintype ι] in
theorem ec74239_5041_1_651 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (L : Real), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 4835703278384729723054704558080) ec74239_5041_1_331 (ec74239_5041_1_600 P L) ec74239_5041_1_223 (ec74239_5041_1_544 P L) :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (L : Real) ↦ ec74239_5041_1_605 P L ec74239_5041_1_223 (ec74239_5041_1_261 P) (ec74239_5041_1_544 P L) (ec74239_5041_1_644 P L)

omit [Fintype ι] in
theorem ec74239_5041_1_652 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (L : Real), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 4835703278384729723054704558080) ec74239_5041_1_331 (ec74239_5041_1_600 P L)) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg (ec74239_5041_1_261 P)) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.neg ec74239_5041_1_331 ec74239_5041_1_223) :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (L : Real) ↦ ec74239_5041_1_601 P L ec74239_5041_1_223 (ec74239_5041_1_261 P) (ec74239_5041_1_544 P L) (ec74239_5041_1_644 P L)

omit [Fintype ι] in
theorem ec74239_5041_1_653 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (L : Real), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 4835703278384729723054704558080) ec74239_5041_1_331 (ec74239_5041_1_600 P L)) (ec74239_5041_1_261 P) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.pos ec74239_5041_1_331 ec74239_5041_1_223) :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (L : Real) ↦ ec74239_5041_1_603 P L ec74239_5041_1_223 (ec74239_5041_1_261 P) (ec74239_5041_1_544 P L) (ec74239_5041_1_644 P L)

omit [Fintype ι] in
theorem ec74239_5041_1_654 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (L : Real), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec74239_5041_1_602 P L) (Nat.mul (Nat.succ (nat_lit 6553599)) ec74239_5041_1_543) Bool.false :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (L : Real) ↦ ec74239_5041_1_612 P L ec74239_5041_1_543 Bool.false (nat_lit 6553599) (ec74239_5041_1_647 P L)

omit [Fintype ι] in
theorem ec74239_5041_1_655 :
    @LT.lt.{0} Real Real.instLT ec74239_5041_1_92 ec74239_5041_1_306 :=
  ec74239_5041_1_116 ec74239_5041_1_404 (Nat.add ec74239_5041_1_287 ec74239_5041_1_298) ec74239_5041_1_92 ec74239_5041_1_306 ec74239_5041_1_162 (Nat.mul (nat_lit 256) ec74239_5041_1_150) (ec74239_5041_1_462 ec74239_5041_1_49 ec74239_5041_1_125 (nat_lit 3519) (ec74239_5041_1_455 (nat_lit 1) ec74239_5041_1_49 (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.nil (nat_lit 16124)) ec74239_5041_1_577)) (ec74239_5041_1_461 ec74239_5041_1_292 ec74239_5041_1_150 (nat_lit 256) (ec74239_5041_1_454 ec74239_5041_1_1 ec74239_5041_1_292 ec74239_5041_1_164 ec74239_5041_1_553)) (nat_lit 0) (@Eq.refl.{1} Bool Bool.true) ec74239_5041_1_648

omit [Fintype ι] in
theorem ec74239_5041_1_656 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (L : Real), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec74239_5041_1_602 P L) (ec74239_5041_1_261 P) ec74239_5041_1_400 → @Eq.{1} Real (ec74239_5041_1_261 P) (ec74239_5041_1_77 P) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec74239_5041_1_602 P L) (Nat.add ec74239_5041_1_429 ec74239_5041_1_400) Bool.false :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (L : Real) ↦ ec74239_5041_1_613 P L (ec74239_5041_1_77 P) (ec74239_5041_1_261 P) ec74239_5041_1_429 ec74239_5041_1_400 (ec74239_5041_1_650 P L)

omit [Fintype ι] in
theorem ec74239_5041_1_657 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (L : Real), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec74239_5041_1_602 P L) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale (nat_lit 65536) (ec74239_5041_1_261 P))) (Nat.mul (nat_lit 65536) ec74239_5041_1_402) :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (L : Real) ↦ ec74239_5041_1_606 P L (ec74239_5041_1_261 P) ec74239_5041_1_402 (nat_lit 65536) (ec74239_5041_1_652 P L)

omit [Fintype ι] in
theorem ec74239_5041_1_658 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (L : Real), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 4835703278384729723054704558080) ec74239_5041_1_331 (ec74239_5041_1_600 P L) ec74239_5041_1_190 (ec74239_5041_1_536 P L) :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (L : Real) ↦ ec74239_5041_1_605 P L ec74239_5041_1_190 (OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters.X P) (ec74239_5041_1_536 P L) (ec74239_5041_1_651 P L)

omit [Fintype ι] in
theorem ec74239_5041_1_659 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (L : Real), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 4835703278384729723054704558080) ec74239_5041_1_331 (ec74239_5041_1_600 P L)) (OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters.X P) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.pos ec74239_5041_1_331 ec74239_5041_1_190) :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (L : Real) ↦ ec74239_5041_1_603 P L ec74239_5041_1_190 (OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters.X P) (ec74239_5041_1_536 P L) (ec74239_5041_1_651 P L)

omit [Fintype ι] in
theorem ec74239_5041_1_660 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (L : Real), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 4835703278384729723054704558080) ec74239_5041_1_331 (ec74239_5041_1_600 P L)) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg (OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters.X P)) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.neg ec74239_5041_1_331 ec74239_5041_1_190) :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (L : Real) ↦ ec74239_5041_1_601 P L ec74239_5041_1_190 (OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters.X P) (ec74239_5041_1_536 P L) (ec74239_5041_1_651 P L)

omit [Fintype ι] in
theorem ec74239_5041_1_661 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec74239_5041_1_467 P) (Nat.add ec74239_5041_1_203 ec74239_5041_1_211) Bool.true :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.ofLT (ec74239_5041_1_467 P) ec74239_5041_1_92 ec74239_5041_1_306 ec74239_5041_1_203 ec74239_5041_1_211 (ec74239_5041_1_471 P ec74239_5041_1_49 ec74239_5041_1_150 (nat_lit 3519) (ec74239_5041_1_466 P ec74239_5041_1_1 ec74239_5041_1_49 (ec74239_5041_1_176 P) (ec74239_5041_1_557 P))) (ec74239_5041_1_473 P ec74239_5041_1_292 ec74239_5041_1_196 (nat_lit 256) (ec74239_5041_1_469 P ec74239_5041_1_41 ec74239_5041_1_292 (ec74239_5041_1_264 P) (ec74239_5041_1_465 P))) ec74239_5041_1_655

omit [Fintype ι] in
theorem ec74239_5041_1_662 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (L : Real), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec74239_5041_1_602 P L) ec74239_5041_1_529 Bool.false → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec74239_5041_1_602 P L) (Nat.add ec74239_5041_1_545 ec74239_5041_1_529) (Bool.or Bool.false Bool.false) :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (L : Real) ↦ ec74239_5041_1_614 P L ec74239_5041_1_545 ec74239_5041_1_529 Bool.false Bool.false (ec74239_5041_1_654 P L)

omit [Fintype ι] in
theorem ec74239_5041_1_663 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec74239_5041_1_467 P) ec74239_5041_1_282 Bool.false → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec74239_5041_1_467 P) (Nat.add ec74239_5041_1_305 ec74239_5041_1_282) (Bool.or Bool.true Bool.false) :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.sum (ec74239_5041_1_467 P) ec74239_5041_1_305 ec74239_5041_1_282 Bool.true Bool.false (ec74239_5041_1_661 P)

omit [Fintype ι] in
theorem ec74239_5041_1_664 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (L : Real), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec74239_5041_1_602 P L) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale (nat_lit 10000) (OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters.X P))) (Nat.mul (nat_lit 10000) ec74239_5041_1_395) :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (L : Real) ↦ ec74239_5041_1_606 P L (OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters.X P) ec74239_5041_1_395 (nat_lit 10000) (ec74239_5041_1_660 P L)

omit [Fintype ι] in
theorem ec74239_5041_1_665 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (L : Real), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 4835703278384729723054704558080) ec74239_5041_1_331 (ec74239_5041_1_600 P L)) (ec74239_5041_1_251 P) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.pos ec74239_5041_1_331 ec74239_5041_1_159) :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (L : Real) ↦ ec74239_5041_1_603 P L ec74239_5041_1_159 (ec74239_5041_1_251 P) (ec74239_5041_1_494 P L) (ec74239_5041_1_658 P L)

omit [Fintype ι] in
theorem ec74239_5041_1_666 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (L : Real), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 4835703278384729723054704558080) ec74239_5041_1_331 (ec74239_5041_1_600 P L)) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg (ec74239_5041_1_251 P)) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.neg ec74239_5041_1_331 ec74239_5041_1_159) :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (L : Real) ↦ ec74239_5041_1_601 P L ec74239_5041_1_159 (ec74239_5041_1_251 P) (ec74239_5041_1_494 P L) (ec74239_5041_1_658 P L)

omit [Fintype ι] in
theorem ec74239_5041_1_667 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (L : Real), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 4835703278384729723054704558080) ec74239_5041_1_331 (ec74239_5041_1_600 P L) ec74239_5041_1_159 (ec74239_5041_1_494 P L) :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (L : Real) ↦ ec74239_5041_1_605 P L ec74239_5041_1_159 (ec74239_5041_1_251 P) (ec74239_5041_1_494 P L) (ec74239_5041_1_658 P L)

omit [Fintype ι] in
theorem ec74239_5041_1_668 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (L : Real), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec74239_5041_1_602 P L) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.add (ec74239_5041_1_251 P) ec74239_5041_1_96) ec74239_5041_1_493 → @LT.lt.{0} Real Real.instLT (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale (nat_lit 65536) (ec74239_5041_1_261 P)) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.add (ec74239_5041_1_251 P) ec74239_5041_1_96) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec74239_5041_1_602 P L) (Nat.add ec74239_5041_1_411 ec74239_5041_1_493) Bool.true :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (L : Real) ↦ ec74239_5041_1_608 P L (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale (nat_lit 65536) (ec74239_5041_1_261 P)) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.add (ec74239_5041_1_251 P) ec74239_5041_1_96) ec74239_5041_1_411 ec74239_5041_1_493 (ec74239_5041_1_657 P L)

omit [Fintype ι] in
theorem ec74239_5041_1_669 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (L : Real), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec74239_5041_1_602 P L) (ec74239_5041_1_295 P) ec74239_5041_1_442 → @Eq.{1} Real (ec74239_5041_1_295 P) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale (nat_lit 10000) (OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters.X P)) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec74239_5041_1_602 P L) (Nat.add ec74239_5041_1_399 ec74239_5041_1_442) Bool.false :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (L : Real) ↦ ec74239_5041_1_613 P L (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale (nat_lit 10000) (OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters.X P)) (ec74239_5041_1_295 P) ec74239_5041_1_399 ec74239_5041_1_442 (ec74239_5041_1_664 P L)

omit [Fintype ι] in
theorem ec74239_5041_1_670 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (L : Real), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 4835703278384729723054704558080) ec74239_5041_1_331 (ec74239_5041_1_600 P L)) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg (ec74239_5041_1_230 P L)) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.neg ec74239_5041_1_331 ec74239_5041_1_118) :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (L : Real) ↦ ec74239_5041_1_601 P L ec74239_5041_1_118 (ec74239_5041_1_230 P L) (ec74239_5041_1_460 P) (ec74239_5041_1_667 P L)

omit [Fintype ι] in
theorem ec74239_5041_1_671 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (L : Real), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 4835703278384729723054704558080) ec74239_5041_1_331 (ec74239_5041_1_600 P L)) (ec74239_5041_1_230 P L) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.pos ec74239_5041_1_331 ec74239_5041_1_118) :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (L : Real) ↦ ec74239_5041_1_603 P L ec74239_5041_1_118 (ec74239_5041_1_230 P L) (ec74239_5041_1_460 P) (ec74239_5041_1_667 P L)

omit [Fintype ι] in
theorem ec74239_5041_1_672 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (L : Real), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 4835703278384729723054704558080) ec74239_5041_1_331 (ec74239_5041_1_600 P L) ec74239_5041_1_118 (ec74239_5041_1_460 P) :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (L : Real) ↦ ec74239_5041_1_605 P L ec74239_5041_1_118 (ec74239_5041_1_230 P L) (ec74239_5041_1_460 P) (ec74239_5041_1_667 P L)

omit [Fintype ι] in
theorem ec74239_5041_1_673 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (L : Real), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec74239_5041_1_602 P L) ec74239_5041_1_96 ec74239_5041_1_349 → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec74239_5041_1_602 P L) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.add (ec74239_5041_1_251 P) ec74239_5041_1_96) (Nat.add ec74239_5041_1_390 ec74239_5041_1_349) :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (L : Real) ↦ ec74239_5041_1_610 P L (ec74239_5041_1_251 P) ec74239_5041_1_96 ec74239_5041_1_390 ec74239_5041_1_349 (ec74239_5041_1_665 P L)

omit [Fintype ι] in
theorem ec74239_5041_1_674 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (L : Real), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec74239_5041_1_602 P L) (OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters.X P) ec74239_5041_1_394 → @LE.le.{0} Real Real.instLE (ec74239_5041_1_251 P) (OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters.X P) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec74239_5041_1_602 P L) (Nat.add ec74239_5041_1_388 ec74239_5041_1_394) Bool.false :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (L : Real) ↦ ec74239_5041_1_607 P L (ec74239_5041_1_251 P) (OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters.X P) ec74239_5041_1_388 ec74239_5041_1_394 (ec74239_5041_1_666 P L)

omit [Fintype ι] in
theorem ec74239_5041_1_675 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (L : Real), @Eq.{1} Real (ec74239_5041_1_392 P) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.add (ec74239_5041_1_272 P) ec74239_5041_1_28) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec74239_5041_1_602 P L) (Nat.add ec74239_5041_1_458 ec74239_5041_1_546) Bool.false :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (L : Real) ↦ ec74239_5041_1_609 P L (ec74239_5041_1_392 P) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.add (ec74239_5041_1_272 P) ec74239_5041_1_28) ec74239_5041_1_458 ec74239_5041_1_546 (ec74239_5041_1_601 P L ec74239_5041_1_277 (ec74239_5041_1_392 P) (ec74239_5041_1_586 P L) (ec74239_5041_1_627 P L)) (ec74239_5041_1_610 P L (ec74239_5041_1_272 P) ec74239_5041_1_28 ec74239_5041_1_477 ec74239_5041_1_480 (ec74239_5041_1_603 P L ec74239_5041_1_323 (ec74239_5041_1_272 P) (ec74239_5041_1_594 P L) (ec74239_5041_1_622 P L)) (ec74239_5041_1_603 P L ec74239_5041_1_327 ec74239_5041_1_28 (ec74239_5041_1_599 P L) (ec74239_5041_1_604 P L)))

omit [Fintype ι] in
theorem ec74239_5041_1_676 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec74239_5041_1_467 P) (Nat.add ec74239_5041_1_305 ec74239_5041_1_282) (Bool.or Bool.true Bool.false) :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) ↦ ec74239_5041_1_663 P (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.mul (ec74239_5041_1_467 P) ec74239_5041_1_265 Bool.false (nat_lit 255) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.ofLE (ec74239_5041_1_467 P) ec74239_5041_1_292 (ec74239_5041_1_71 P) ec74239_5041_1_194 ec74239_5041_1_125 (ec74239_5041_1_466 P ec74239_5041_1_41 ec74239_5041_1_292 (ec74239_5041_1_264 P) (ec74239_5041_1_465 P)) (ec74239_5041_1_469 P (nat_lit 1) (ec74239_5041_1_71 P) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.nil (nat_lit 16124)) (ec74239_5041_1_576 P)) (OAI.NumberTheory.Transcendence.Arith.Scl.liftLe Bool.false ec74239_5041_1_280 (ec74239_5041_1_47 P) (ec74239_5041_1_293 P) ec74239_5041_1_618)))

omit [Fintype ι] in
theorem ec74239_5041_1_677 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (L : Real), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec74239_5041_1_602 P L) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.add (ec74239_5041_1_392 P) (ec74239_5041_1_10 L)) (Nat.add ec74239_5041_1_456 ec74239_5041_1_464) :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (L : Real) ↦ ec74239_5041_1_610 P L (ec74239_5041_1_392 P) (ec74239_5041_1_10 L) ec74239_5041_1_456 ec74239_5041_1_464 (ec74239_5041_1_603 P L ec74239_5041_1_277 (ec74239_5041_1_392 P) (ec74239_5041_1_586 P L) (ec74239_5041_1_627 P L)) (ec74239_5041_1_603 P L ec74239_5041_1_284 (ec74239_5041_1_10 L) (ec74239_5041_1_590 P L) (ec74239_5041_1_626 P L))

omit [Fintype ι] in
theorem ec74239_5041_1_678 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (L : Real), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 4835703278384729723054704558080) ec74239_5041_1_331 (ec74239_5041_1_600 P L)) ec74239_5041_1_256 (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.pos ec74239_5041_1_331 ec74239_5041_1_79) :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (L : Real) ↦ ec74239_5041_1_603 P L ec74239_5041_1_79 ec74239_5041_1_256 (ec74239_5041_1_325 P) (ec74239_5041_1_672 P L)

omit [Fintype ι] in
theorem ec74239_5041_1_679 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (L : Real), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 4835703278384729723054704558080) ec74239_5041_1_331 (ec74239_5041_1_600 P L) ec74239_5041_1_79 (ec74239_5041_1_325 P) :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (L : Real) ↦ ec74239_5041_1_605 P L ec74239_5041_1_79 ec74239_5041_1_256 (ec74239_5041_1_325 P) (ec74239_5041_1_672 P L)

omit [Fintype ι] in
theorem ec74239_5041_1_680 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (L : Real), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 4835703278384729723054704558080) ec74239_5041_1_331 (ec74239_5041_1_600 P L)) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg ec74239_5041_1_256) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.neg ec74239_5041_1_331 ec74239_5041_1_79) :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (L : Real) ↦ ec74239_5041_1_601 P L ec74239_5041_1_79 ec74239_5041_1_256 (ec74239_5041_1_325 P) (ec74239_5041_1_672 P L)

omit [Fintype ι] in
theorem ec74239_5041_1_681 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (L : Real), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec74239_5041_1_602 P L) (ec74239_5041_1_438 P L) ec74239_5041_1_451 → @LE.le.{0} Real Real.instLE (ec74239_5041_1_230 P L) (ec74239_5041_1_438 P L) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec74239_5041_1_602 P L) (Nat.add ec74239_5041_1_377 ec74239_5041_1_451) Bool.false :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (L : Real) ↦ ec74239_5041_1_607 P L (ec74239_5041_1_230 P L) (ec74239_5041_1_438 P L) ec74239_5041_1_377 ec74239_5041_1_451 (ec74239_5041_1_670 P L)

omit [Fintype ι] in
theorem ec74239_5041_1_682 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (L : Real), @LE.le.{0} Real Real.instLE (ec74239_5041_1_313 P) (ec74239_5041_1_24 P) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec74239_5041_1_602 P L) (Nat.add ec74239_5041_1_428 ec74239_5041_1_475) Bool.false :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (L : Real) ↦ ec74239_5041_1_642 P L (ec74239_5041_1_624 P L)

omit [Fintype ι] in
theorem ec74239_5041_1_683 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (L : Real), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec74239_5041_1_602 P L) (Nat.add ec74239_5041_1_428 ec74239_5041_1_475) Bool.false :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (L : Real) ↦ ec74239_5041_1_682 P L (OAI.NumberTheory.Transcendence.Arith.Scl.liftLe Bool.false (ec74239_5041_1_303 P) (OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters.H P) (ec74239_5041_1_23 P) (ec74239_5041_1_307 P))

omit [Fintype ι] in
theorem ec74239_5041_1_684 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (L : Real), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 4835703278384729723054704558080) ec74239_5041_1_331 (ec74239_5041_1_600 P L)) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg ec74239_5041_1_25) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.neg ec74239_5041_1_331 ec74239_5041_1_48) :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (L : Real) ↦ ec74239_5041_1_601 P L ec74239_5041_1_48 ec74239_5041_1_25 (ec74239_5041_1_269 P) (ec74239_5041_1_679 P L)

omit [Fintype ι] in
theorem ec74239_5041_1_685 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (L : Real), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 4835703278384729723054704558080) ec74239_5041_1_331 (ec74239_5041_1_600 P L)) ec74239_5041_1_25 (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.pos ec74239_5041_1_331 ec74239_5041_1_48) :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (L : Real) ↦ ec74239_5041_1_603 P L ec74239_5041_1_48 ec74239_5041_1_25 (ec74239_5041_1_269 P) (ec74239_5041_1_679 P L)

omit [Fintype ι] in
theorem ec74239_5041_1_686 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (L : Real), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 4835703278384729723054704558080) ec74239_5041_1_331 (ec74239_5041_1_600 P L) ec74239_5041_1_48 (ec74239_5041_1_269 P) :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (L : Real) ↦ ec74239_5041_1_605 P L ec74239_5041_1_48 ec74239_5041_1_25 (ec74239_5041_1_269 P) (ec74239_5041_1_679 P L)

omit [Fintype ι] in
theorem ec74239_5041_1_687 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (L : Real), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec74239_5041_1_602 P L) (Nat.add ec74239_5041_1_458 ec74239_5041_1_546) Bool.false :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (L : Real) ↦ ec74239_5041_1_675 P L ((OAI.NumberTheory.Transcendence.Arith.Scl.Rules.Scale.lift Bool.false (ec74239_5041_1_382 P) (ec74239_5041_1_260 P) Bool.false (nat_lit 4) (nat_lit 1) (ec74239_5041_1_379 P) (@Eq.refl.{1} Bool Bool.true)).1 ((ec74239_5041_1_228 P).1 (ec74239_5041_1_620 P)))

omit [Fintype ι] in
theorem ec74239_5041_1_688 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (L : Real), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec74239_5041_1_602 P L) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale (nat_lit 100) ec74239_5041_1_256)) (Nat.mul (nat_lit 100) ec74239_5041_1_372) :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (L : Real) ↦ ec74239_5041_1_606 P L ec74239_5041_1_256 ec74239_5041_1_372 (nat_lit 100) (ec74239_5041_1_680 P L)

omit [Fintype ι] in
theorem ec74239_5041_1_689 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters), @LT.lt.{0} Real Real.instLT ec74239_5041_1_92 (ec74239_5041_1_103 P) :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) ↦ ec74239_5041_1_116 (ec74239_5041_1_421 P) (Nat.add ec74239_5041_1_305 ec74239_5041_1_282) ec74239_5041_1_92 (ec74239_5041_1_103 P) (Nat.mul (nat_lit 3519) ec74239_5041_1_172) (Nat.mul (nat_lit 256) ec74239_5041_1_112) (ec74239_5041_1_473 P ec74239_5041_1_49 ec74239_5041_1_172 (nat_lit 3519) (ec74239_5041_1_469 P ec74239_5041_1_1 ec74239_5041_1_49 (ec74239_5041_1_176 P) (ec74239_5041_1_557 P))) (ec74239_5041_1_471 P (ec74239_5041_1_71 P) ec74239_5041_1_112 (nat_lit 256) (ec74239_5041_1_466 P (nat_lit 1) (ec74239_5041_1_71 P) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.nil (nat_lit 16124)) (ec74239_5041_1_576 P))) (nat_lit 0) (@Eq.refl.{1} Bool Bool.true) (ec74239_5041_1_676 P)

omit [Fintype ι] in
theorem ec74239_5041_1_690 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (L : Real), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec74239_5041_1_602 P L) (Nat.mul (Nat.succ (nat_lit 6553599)) ec74239_5041_1_537) Bool.false :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (L : Real) ↦ ec74239_5041_1_612 P L ec74239_5041_1_537 Bool.false (nat_lit 6553599) (ec74239_5041_1_683 P L)

omit [Fintype ι] in
theorem ec74239_5041_1_691 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (L : Real), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 4835703278384729723054704558080) ec74239_5041_1_331 (ec74239_5041_1_600 P L)) (ec74239_5041_1_71 P) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.pos ec74239_5041_1_331 ec74239_5041_1_7) :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (L : Real) ↦ ec74239_5041_1_603 P L ec74239_5041_1_7 (ec74239_5041_1_71 P) ec74239_5041_1_151 (ec74239_5041_1_686 P L)

omit [Fintype ι] in
theorem ec74239_5041_1_692 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (L : Real), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 4835703278384729723054704558080) ec74239_5041_1_331 (ec74239_5041_1_600 P L)) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg (ec74239_5041_1_71 P)) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.neg ec74239_5041_1_331 ec74239_5041_1_7) :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (L : Real) ↦ ec74239_5041_1_601 P L ec74239_5041_1_7 (ec74239_5041_1_71 P) ec74239_5041_1_151 (ec74239_5041_1_686 P L)

omit [Fintype ι] in
theorem ec74239_5041_1_693 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (L : Real), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 4835703278384729723054704558080) ec74239_5041_1_331 (ec74239_5041_1_600 P L) ec74239_5041_1_7 ec74239_5041_1_151 :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (L : Real) ↦ ec74239_5041_1_605 P L ec74239_5041_1_7 (ec74239_5041_1_71 P) ec74239_5041_1_151 (ec74239_5041_1_686 P L)

omit [Fintype ι] in
theorem ec74239_5041_1_694 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec74239_5041_1_360 P) (Nat.add ec74239_5041_1_174 ec74239_5041_1_193) Bool.true :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.ofLT (ec74239_5041_1_360 P) ec74239_5041_1_92 (ec74239_5041_1_103 P) ec74239_5041_1_174 ec74239_5041_1_193 (ec74239_5041_1_376 P ec74239_5041_1_49 ec74239_5041_1_112 (nat_lit 3519) (ec74239_5041_1_364 P (nat_lit 1) ec74239_5041_1_49 (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.nil (nat_lit 16124)) (ec74239_5041_1_556 P))) (ec74239_5041_1_373 P (ec74239_5041_1_71 P) ec74239_5041_1_172 (nat_lit 256) (ec74239_5041_1_369 P ec74239_5041_1_1 (ec74239_5041_1_71 P) ec74239_5041_1_164 (ec74239_5041_1_533 P))) (ec74239_5041_1_689 P)

omit [Fintype ι] in
theorem ec74239_5041_1_695 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (L : Real), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec74239_5041_1_602 P L) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale (nat_lit 2) ec74239_5041_1_25) (Nat.mul (nat_lit 2) ec74239_5041_1_356) :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (L : Real) ↦ ec74239_5041_1_611 P L ec74239_5041_1_25 ec74239_5041_1_356 (nat_lit 2) (ec74239_5041_1_685 P L)

omit [Fintype ι] in
theorem ec74239_5041_1_696 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (L : Real), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec74239_5041_1_602 P L) ec74239_5041_1_256 ec74239_5041_1_374 → @Eq.{1} Real ec74239_5041_1_25 ec74239_5041_1_256 → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec74239_5041_1_602 P L) (Nat.add ec74239_5041_1_355 ec74239_5041_1_374) Bool.false :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (L : Real) ↦ ec74239_5041_1_609 P L ec74239_5041_1_25 ec74239_5041_1_256 ec74239_5041_1_355 ec74239_5041_1_374 (ec74239_5041_1_684 P L)

omit [Fintype ι] in
theorem ec74239_5041_1_697 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec74239_5041_1_360 P) ec74239_5041_1_296 Bool.false → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec74239_5041_1_360 P) (Nat.add ec74239_5041_1_279 ec74239_5041_1_296) (Bool.or Bool.true Bool.false) :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.sum (ec74239_5041_1_360 P) ec74239_5041_1_279 ec74239_5041_1_296 Bool.true Bool.false (ec74239_5041_1_694 P)

omit [Fintype ι] in
theorem ec74239_5041_1_698 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (L : Real), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec74239_5041_1_602 P L) ec74239_5041_1_84 ec74239_5041_1_345 → @LT.lt.{0} Real Real.instLT ec74239_5041_1_271 ec74239_5041_1_84 → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec74239_5041_1_602 P L) (Nat.add ec74239_5041_1_380 ec74239_5041_1_345) Bool.true :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (L : Real) ↦ ec74239_5041_1_608 P L ec74239_5041_1_271 ec74239_5041_1_84 ec74239_5041_1_380 ec74239_5041_1_345 (ec74239_5041_1_688 P L)

omit [Fintype ι] in
theorem ec74239_5041_1_699 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (L : Real), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec74239_5041_1_602 P L) (Nat.mul (Nat.succ (nat_lit 6553599)) ec74239_5041_1_562) Bool.false :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (L : Real) ↦ ec74239_5041_1_612 P L ec74239_5041_1_562 Bool.false (nat_lit 6553599) (ec74239_5041_1_687 P L)

omit [Fintype ι] in
theorem ec74239_5041_1_700 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (L : Real), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 4835703278384729723054704558080) ec74239_5041_1_331 (ec74239_5041_1_600 P L)) ec74239_5041_1_49 (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.pos ec74239_5041_1_331 (nat_lit 1)) :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (L : Real) ↦ ec74239_5041_1_603 P L (nat_lit 1) ec74239_5041_1_49 (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.nil (nat_lit 4835703278384729723054704558080)) (ec74239_5041_1_693 P L)

omit [Fintype ι] in
theorem ec74239_5041_1_701 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (L : Real), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 4835703278384729723054704558080) ec74239_5041_1_331 (ec74239_5041_1_600 P L)) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg ec74239_5041_1_49) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.neg ec74239_5041_1_331 (nat_lit 1)) :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (L : Real) ↦ ec74239_5041_1_601 P L (nat_lit 1) ec74239_5041_1_49 (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.nil (nat_lit 4835703278384729723054704558080)) (ec74239_5041_1_693 P L)

omit [Fintype ι] in
theorem ec74239_5041_1_702 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (L : Real), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec74239_5041_1_602 P L) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale (nat_lit 3) (ec74239_5041_1_71 P)) (Nat.mul (nat_lit 3) ec74239_5041_1_346) :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (L : Real) ↦ ec74239_5041_1_611 P L (ec74239_5041_1_71 P) ec74239_5041_1_346 (nat_lit 3) (ec74239_5041_1_691 P L)

omit [Fintype ι] in
theorem ec74239_5041_1_703 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (L : Real), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec74239_5041_1_602 P L) (ec74239_5041_1_30 P) ec74239_5041_1_407 → @LE.le.{0} Real Real.instLE (ec74239_5041_1_71 P) (ec74239_5041_1_30 P) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec74239_5041_1_602 P L) (Nat.add ec74239_5041_1_351 ec74239_5041_1_407) Bool.false :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (L : Real) ↦ ec74239_5041_1_607 P L (ec74239_5041_1_71 P) (ec74239_5041_1_30 P) ec74239_5041_1_351 ec74239_5041_1_407 (ec74239_5041_1_692 P L)

omit [Fintype ι] in
theorem ec74239_5041_1_704 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (L : Real), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec74239_5041_1_602 P L) ec74239_5041_1_569 Bool.true → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec74239_5041_1_602 P L) (Nat.add ec74239_5041_1_539 ec74239_5041_1_569) (Bool.or Bool.false Bool.true) :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (L : Real) ↦ ec74239_5041_1_614 P L ec74239_5041_1_539 ec74239_5041_1_569 Bool.false Bool.true (ec74239_5041_1_690 P L)

omit [Fintype ι] in
theorem ec74239_5041_1_705 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (L : Real), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec74239_5041_1_602 P L) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale (nat_lit 70) ec74239_5041_1_49) (Nat.mul (nat_lit 70) ec74239_5041_1_337) :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (L : Real) ↦ ec74239_5041_1_616 P L (nat_lit 70) (ec74239_5041_1_700 P L)

omit [Fintype ι] in
theorem ec74239_5041_1_706 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (L : Real), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec74239_5041_1_602 P L) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale (nat_lit 1048576) ec74239_5041_1_49) (Nat.mul (nat_lit 1048576) ec74239_5041_1_337) :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (L : Real) ↦ ec74239_5041_1_616 P L (nat_lit 1048576) (ec74239_5041_1_700 P L)

omit [Fintype ι] in
theorem ec74239_5041_1_707 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (L : Real), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec74239_5041_1_602 P L) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale (nat_lit 18446744073709551616) ec74239_5041_1_49)) (Nat.mul (nat_lit 18446744073709551616) ec74239_5041_1_338) :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (L : Real) ↦ ec74239_5041_1_606 P L ec74239_5041_1_49 ec74239_5041_1_338 (nat_lit 18446744073709551616) (ec74239_5041_1_701 P L)

omit [Fintype ι] in
theorem ec74239_5041_1_708 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec74239_5041_1_360 P) (Nat.add ec74239_5041_1_279 ec74239_5041_1_296) (Bool.or Bool.true Bool.false) :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) ↦ ec74239_5041_1_697 P (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.mul (ec74239_5041_1_360 P) ec74239_5041_1_281 Bool.false (nat_lit 255) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.ofLE (ec74239_5041_1_360 P) (ec74239_5041_1_71 P) (ec74239_5041_1_30 P) ec74239_5041_1_150 ec74239_5041_1_196 (ec74239_5041_1_364 P ec74239_5041_1_1 (ec74239_5041_1_71 P) ec74239_5041_1_164 (ec74239_5041_1_533 P)) (ec74239_5041_1_369 P ec74239_5041_1_41 (ec74239_5041_1_30 P) (ec74239_5041_1_263 P) (ec74239_5041_1_361 P)) (ec74239_5041_1_621 P)))

omit [Fintype ι] in
theorem ec74239_5041_1_709 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (L : Real), @LT.lt.{0} Real Real.instLT OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.zero ec74239_5041_1_49 → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec74239_5041_1_602 P L) (Nat.add (nat_lit 0) ec74239_5041_1_337) Bool.true :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (L : Real) ↦ ec74239_5041_1_608 P L OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.zero ec74239_5041_1_49 (nat_lit 0) ec74239_5041_1_337 (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.zeroM (ec74239_5041_1_602 P L)) (ec74239_5041_1_700 P L)

omit [Fintype ι] in
theorem ec74239_5041_1_710 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (L : Real), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec74239_5041_1_602 P L) (Nat.add (nat_lit 0) ec74239_5041_1_337) Bool.true :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (L : Real) ↦ ec74239_5041_1_709 P L OAI.NumberTheory.Transcendence.Arith.Scl.Rules.one_rule

omit [Fintype ι] in
theorem ec74239_5041_1_711 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (L : Real), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec74239_5041_1_602 P L) (ec74239_5041_1_251 P) ec74239_5041_1_390 → @LT.lt.{0} Real Real.instLT ec74239_5041_1_89 (ec74239_5041_1_251 P) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec74239_5041_1_602 P L) (Nat.add ec74239_5041_1_352 ec74239_5041_1_390) Bool.true :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (L : Real) ↦ ec74239_5041_1_608 P L ec74239_5041_1_89 (ec74239_5041_1_251 P) ec74239_5041_1_352 ec74239_5041_1_390 (ec74239_5041_1_707 P L)

omit [Fintype ι] in
theorem ec74239_5041_1_712 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters), @LT.lt.{0} Real Real.instLT ec74239_5041_1_92 (ec74239_5041_1_73 P) :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) ↦ ec74239_5041_1_116 (ec74239_5041_1_326 P) (Nat.add ec74239_5041_1_279 ec74239_5041_1_296) ec74239_5041_1_92 (ec74239_5041_1_73 P) ec74239_5041_1_162 (Nat.mul (nat_lit 256) ec74239_5041_1_194) (ec74239_5041_1_373 P ec74239_5041_1_49 ec74239_5041_1_125 (nat_lit 3519) (ec74239_5041_1_369 P (nat_lit 1) ec74239_5041_1_49 (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.nil (nat_lit 16124)) (ec74239_5041_1_556 P))) (ec74239_5041_1_376 P (ec74239_5041_1_30 P) ec74239_5041_1_194 (nat_lit 256) (ec74239_5041_1_364 P ec74239_5041_1_41 (ec74239_5041_1_30 P) (ec74239_5041_1_263 P) (ec74239_5041_1_361 P))) (nat_lit 0) (@Eq.refl.{1} Bool Bool.true) (ec74239_5041_1_708 P)

omit [Fintype ι] in
theorem ec74239_5041_1_713 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (L : Real), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec74239_5041_1_602 P L) (Nat.mul (Nat.succ (nat_lit 1208925819596182430632456224767)) ec74239_5041_1_354) Bool.true :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (L : Real) ↦ ec74239_5041_1_612 P L ec74239_5041_1_354 Bool.true (nat_lit 1208925819596182430632456224767) (ec74239_5041_1_710 P L)

omit [Fintype ι] in
theorem ec74239_5041_1_714 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (L : Real), @Eq.{1} Real ec74239_5041_1_28 (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale (nat_lit 2) ec74239_5041_1_25) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec74239_5041_1_602 P L) (Nat.add ec74239_5041_1_481 ec74239_5041_1_370) Bool.false :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (L : Real) ↦ ec74239_5041_1_609 P L ec74239_5041_1_28 (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale (nat_lit 2) ec74239_5041_1_25) ec74239_5041_1_481 ec74239_5041_1_370 (ec74239_5041_1_601 P L ec74239_5041_1_327 ec74239_5041_1_28 (ec74239_5041_1_599 P L) (ec74239_5041_1_604 P L)) (ec74239_5041_1_695 P L)

omit [Fintype ι] in
theorem ec74239_5041_1_715 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (L : Real), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec74239_5041_1_602 P L) (Nat.add ec74239_5041_1_481 ec74239_5041_1_370) Bool.false :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (L : Real) ↦ ec74239_5041_1_714 P L (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.Scale.Kpower Bool.false (nat_lit 4) (nat_lit 2) (nat_lit 2) (@Eq.refl.{1} Bool Bool.true))

omit [Fintype ι] in
theorem ec74239_5041_1_716 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec74239_5041_1_445 P) (Nat.add ec74239_5041_1_160 ec74239_5041_1_227) Bool.true :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.ofLT (ec74239_5041_1_445 P) ec74239_5041_1_92 (ec74239_5041_1_73 P) ec74239_5041_1_160 ec74239_5041_1_227 (ec74239_5041_1_448 P ec74239_5041_1_49 ec74239_5041_1_106 (nat_lit 3519) (ec74239_5041_1_443 P (nat_lit 1) ec74239_5041_1_49 (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.nil (nat_lit 4531024)) (ec74239_5041_1_574 P))) (ec74239_5041_1_449 P (ec74239_5041_1_30 P) ec74239_5041_1_205 (nat_lit 256) (ec74239_5041_1_444 P ec74239_5041_1_45 (ec74239_5041_1_30 P) (ec74239_5041_1_334 P) (ec74239_5041_1_446 P))) (ec74239_5041_1_712 P)

omit [Fintype ι] in
theorem ec74239_5041_1_717 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec74239_5041_1_445 P) (Nat.mul (Nat.succ (nat_lit 299)) ec74239_5041_1_291) Bool.true :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) ↦ ec74239_5041_1_450 P ec74239_5041_1_291 Bool.true (nat_lit 299) (ec74239_5041_1_716 P)

omit [Fintype ι] in
theorem ec74239_5041_1_718 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec74239_5041_1_445 P) ec74239_5041_1_311 Bool.false → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec74239_5041_1_445 P) (Nat.add ec74239_5041_1_308 ec74239_5041_1_311) (Bool.or Bool.true Bool.false) :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.sum (ec74239_5041_1_445 P) ec74239_5041_1_308 ec74239_5041_1_311 Bool.true Bool.false (ec74239_5041_1_717 P)

omit [Fintype ι] in
theorem ec74239_5041_1_719 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (L : Real), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec74239_5041_1_602 P L) (Nat.mul (Nat.succ (nat_lit 6553599)) ec74239_5041_1_531) Bool.false :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (L : Real) ↦ ec74239_5041_1_612 P L ec74239_5041_1_531 Bool.false (nat_lit 6553599) (ec74239_5041_1_715 P L)

omit [Fintype ι] in
theorem ec74239_5041_1_720 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec74239_5041_1_445 P) (Nat.add ec74239_5041_1_308 ec74239_5041_1_311) (Bool.or Bool.true Bool.false) :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) ↦ ec74239_5041_1_718 P (ec74239_5041_1_450 P ec74239_5041_1_283 Bool.false (nat_lit 255) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.ofEqRev (ec74239_5041_1_445 P) (ec74239_5041_1_77 P) (ec74239_5041_1_261 P) ec74239_5041_1_216 ec74239_5041_1_165 (ec74239_5041_1_448 P (ec74239_5041_1_30 P) ec74239_5041_1_186 (nat_lit 300) (ec74239_5041_1_443 P ec74239_5041_1_45 (ec74239_5041_1_30 P) (ec74239_5041_1_334 P) (ec74239_5041_1_446 P))) (ec74239_5041_1_444 P ec74239_5041_1_22 (ec74239_5041_1_261 P) ec74239_5041_1_161 (ec74239_5041_1_551 P)) (ec74239_5041_1_210 P)))

omit [Fintype ι] in
theorem ec74239_5041_1_721 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (L : Real), @LE.le.{0} Real Real.instLE (ec74239_5041_1_257 P) (ec74239_5041_1_230 P L) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec74239_5041_1_602 P L) (Nat.add ec74239_5041_1_472 ec74239_5041_1_378) Bool.false :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (L : Real) ↦ ec74239_5041_1_607 P L (ec74239_5041_1_257 P) (ec74239_5041_1_230 P L) ec74239_5041_1_472 ec74239_5041_1_378 (ec74239_5041_1_601 P L ec74239_5041_1_304 (ec74239_5041_1_257 P) (ec74239_5041_1_591 P L) (ec74239_5041_1_625 P L)) (ec74239_5041_1_671 P L)

omit [Fintype ι] in
theorem ec74239_5041_1_722 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (L : Real), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec74239_5041_1_602 P L) ec74239_5041_1_496 Bool.false → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec74239_5041_1_602 P L) (Nat.add ec74239_5041_1_534 ec74239_5041_1_496) (Bool.or Bool.false Bool.false) :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (L : Real) ↦ ec74239_5041_1_614 P L ec74239_5041_1_534 ec74239_5041_1_496 Bool.false Bool.false (ec74239_5041_1_719 P L)

omit [Fintype ι] in
theorem ec74239_5041_1_723 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (L : Real), @Eq.{1} Real (ec74239_5041_1_313 P) (ec74239_5041_1_295 P) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec74239_5041_1_602 P L) (Nat.add ec74239_5041_1_441 ec74239_5041_1_430) Bool.false :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (L : Real) ↦ ec74239_5041_1_636 P L (ec74239_5041_1_639 P L)

omit [Fintype ι] in
theorem ec74239_5041_1_724 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (L : Real), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec74239_5041_1_602 P L) (Nat.add ec74239_5041_1_441 ec74239_5041_1_430) Bool.false :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (L : Real) ↦ ec74239_5041_1_723 P L (ec74239_5041_1_299 P).2

omit [Fintype ι] in
theorem ec74239_5041_1_725 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (L : Real), @Eq.{1} Real (ec74239_5041_1_272 P) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale (nat_lit 3) (ec74239_5041_1_71 P)) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec74239_5041_1_602 P L) (Nat.add ec74239_5041_1_478 ec74239_5041_1_358) Bool.false :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (L : Real) ↦ ec74239_5041_1_609 P L (ec74239_5041_1_272 P) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale (nat_lit 3) (ec74239_5041_1_71 P)) ec74239_5041_1_478 ec74239_5041_1_358 (ec74239_5041_1_601 P L ec74239_5041_1_323 (ec74239_5041_1_272 P) (ec74239_5041_1_594 P L) (ec74239_5041_1_622 P L)) (ec74239_5041_1_702 P L)

omit [Fintype ι] in
theorem ec74239_5041_1_726 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (L : Real), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec74239_5041_1_602 P L) (Nat.add ec74239_5041_1_478 ec74239_5041_1_358) Bool.false :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (L : Real) ↦ ec74239_5041_1_725 P L (ec74239_5041_1_228 P).2.1

omit [Fintype ι] in
theorem ec74239_5041_1_727 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters), @LT.lt.{0} Real Real.instLT ec74239_5041_1_98 (ec74239_5041_1_273 P) :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.concludeLT (nat_lit 4531024) ec74239_5041_1_66 (ec74239_5041_1_393 P) (Nat.add ec74239_5041_1_308 ec74239_5041_1_311) ec74239_5041_1_98 (ec74239_5041_1_273 P) (Nat.mul (nat_lit 263925) ec74239_5041_1_121) (Nat.mul (nat_lit 64) ec74239_5041_1_173) (ec74239_5041_1_449 P ec74239_5041_1_49 ec74239_5041_1_121 (nat_lit 263925) (ec74239_5041_1_444 P (nat_lit 1) ec74239_5041_1_49 (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.nil (nat_lit 4531024)) (ec74239_5041_1_574 P))) (ec74239_5041_1_448 P (ec74239_5041_1_261 P) ec74239_5041_1_173 (nat_lit 64) (ec74239_5041_1_443 P ec74239_5041_1_22 (ec74239_5041_1_261 P) ec74239_5041_1_161 (ec74239_5041_1_551 P))) (nat_lit 3) (@Eq.refl.{1} Bool Bool.true) (ec74239_5041_1_720 P)

omit [Fintype ι] in
theorem ec74239_5041_1_728 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (L : Real), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec74239_5041_1_602 P L) (Nat.mul (Nat.succ (nat_lit 6553599)) ec74239_5041_1_528) Bool.false :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (L : Real) ↦ ec74239_5041_1_612 P L ec74239_5041_1_528 Bool.false (nat_lit 6553599) (ec74239_5041_1_724 P L)

omit [Fintype ι] in
theorem ec74239_5041_1_729 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (L : Real), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec74239_5041_1_602 P L) (Nat.mul (Nat.succ (nat_lit 6553599)) ec74239_5041_1_525) Bool.false :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (L : Real) ↦ ec74239_5041_1_612 P L ec74239_5041_1_525 Bool.false (nat_lit 6553599) (ec74239_5041_1_726 P L)

omit [Fintype ι] in
theorem ec74239_5041_1_730 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec74239_5041_1_499 P) (Nat.add ec74239_5041_1_200 ec74239_5041_1_225) Bool.true :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) ↦ ec74239_5041_1_507 P ec74239_5041_1_98 (ec74239_5041_1_273 P) ec74239_5041_1_200 ec74239_5041_1_225 (ec74239_5041_1_508 P ec74239_5041_1_49 ec74239_5041_1_140 (nat_lit 263925) (ec74239_5041_1_498 P (nat_lit 1) ec74239_5041_1_49 (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.nil (nat_lit 10725960)) (ec74239_5041_1_592 P))) (ec74239_5041_1_504 P (ec74239_5041_1_261 P) ec74239_5041_1_201 (nat_lit 64) (ec74239_5041_1_503 P ec74239_5041_1_6 (ec74239_5041_1_261 P) ec74239_5041_1_158 (ec74239_5041_1_588 P))) (ec74239_5041_1_727 P)

omit [Fintype ι] in
theorem ec74239_5041_1_731 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec74239_5041_1_499 P) (Nat.mul (Nat.succ (nat_lit 9)) ec74239_5041_1_301) Bool.true :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) ↦ ec74239_5041_1_506 P ec74239_5041_1_301 Bool.true (nat_lit 9) (ec74239_5041_1_730 P)

omit [Fintype ι] in
theorem ec74239_5041_1_732 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec74239_5041_1_499 P) ec74239_5041_1_229 Bool.true → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec74239_5041_1_499 P) (Nat.add ec74239_5041_1_318 ec74239_5041_1_229) (Bool.or Bool.true Bool.true) :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) ↦ ec74239_5041_1_505 P ec74239_5041_1_318 ec74239_5041_1_229 Bool.true Bool.true (ec74239_5041_1_731 P)

omit [Fintype ι] in
theorem ec74239_5041_1_733 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec74239_5041_1_499 P) (Nat.add ec74239_5041_1_318 ec74239_5041_1_229) (Bool.or Bool.true Bool.true) :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) ↦ ec74239_5041_1_732 P (ec74239_5041_1_506 P ec74239_5041_1_185 Bool.true (nat_lit 2610577) (ec74239_5041_1_507 P OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.zero ec74239_5041_1_49 (nat_lit 0) ec74239_5041_1_156 (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.zeroM (ec74239_5041_1_499 P)) (ec74239_5041_1_598 P) OAI.NumberTheory.Transcendence.Arith.Scl.Rules.one_rule))

omit [Fintype ι] in
theorem ec74239_5041_1_734 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (L : Real), @LE.le.{0} Real Real.instLE (ec74239_5041_1_230 P L) (ec74239_5041_1_438 P L) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec74239_5041_1_602 P L) (Nat.add ec74239_5041_1_377 ec74239_5041_1_451) Bool.false :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (L : Real) ↦ ec74239_5041_1_681 P L (ec74239_5041_1_603 P L ec74239_5041_1_266 (ec74239_5041_1_438 P L) (ec74239_5041_1_579 P L) (ec74239_5041_1_628 P L))

omit [Fintype ι] in
theorem ec74239_5041_1_735 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (L : Real), @Eq.{1} Real (ec74239_5041_1_295 P) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale (nat_lit 10000) (OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters.X P)) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec74239_5041_1_602 P L) (Nat.add ec74239_5041_1_399 ec74239_5041_1_442) Bool.false :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (L : Real) ↦ ec74239_5041_1_669 P L (ec74239_5041_1_634 P L)

omit [Fintype ι] in
theorem ec74239_5041_1_736 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (L : Real), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec74239_5041_1_602 P L) (Nat.add ec74239_5041_1_399 ec74239_5041_1_442) Bool.false :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (L : Real) ↦ ec74239_5041_1_735 P L (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.Scale.linear (ec74239_5041_1_295 P) (OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters.X P) Bool.false (nat_lit 10000) (nat_lit 0) (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.Scale.left ec74239_5041_1_244 (OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters.X P) Bool.false (nat_lit 10000) (nat_lit 1) (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.Scale.nat (nat_lit 10000))))

omit [Fintype ι] in
theorem ec74239_5041_1_737 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (L : Real), @Eq.{1} Real (ec74239_5041_1_438 P L) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.add (ec74239_5041_1_392 P) (ec74239_5041_1_10 L)) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec74239_5041_1_602 P L) (Nat.add ec74239_5041_1_452 ec74239_5041_1_538) Bool.false :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (L : Real) ↦ ec74239_5041_1_631 P L (ec74239_5041_1_677 P L)

omit [Fintype ι] in
theorem ec74239_5041_1_738 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (L : Real), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec74239_5041_1_602 P L) (Nat.mul (Nat.succ (nat_lit 6553599)) ec74239_5041_1_523) Bool.false :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (L : Real) ↦ ec74239_5041_1_612 P L ec74239_5041_1_523 Bool.false (nat_lit 6553599) (ec74239_5041_1_736 P L)

omit [Fintype ι] in
theorem ec74239_5041_1_739 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (L : Real), @Eq.{1} Real (ec74239_5041_1_261 P) (ec74239_5041_1_77 P) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec74239_5041_1_602 P L) (Nat.add ec74239_5041_1_429 ec74239_5041_1_400) Bool.false :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (L : Real) ↦ ec74239_5041_1_656 P L (ec74239_5041_1_653 P L)

omit [Fintype ι] in
theorem ec74239_5041_1_740 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (L : Real), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec74239_5041_1_602 P L) (Nat.add ec74239_5041_1_429 ec74239_5041_1_400) Bool.false :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (L : Real) ↦ ec74239_5041_1_739 P L (ec74239_5041_1_210 P)

omit [Fintype ι] in
theorem ec74239_5041_1_741 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (L : Real), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec74239_5041_1_602 P L) (Nat.mul (Nat.succ (nat_lit 65535)) ec74239_5041_1_521) Bool.false :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (L : Real) ↦ ec74239_5041_1_612 P L ec74239_5041_1_521 Bool.false (nat_lit 65535) (ec74239_5041_1_740 P L)

omit [Fintype ι] in
theorem ec74239_5041_1_742 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (L : Real), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec74239_5041_1_602 P L) ec74239_5041_1_573 Bool.false → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec74239_5041_1_602 P L) (Nat.add ec74239_5041_1_527 ec74239_5041_1_573) (Bool.or Bool.false Bool.false) :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (L : Real) ↦ ec74239_5041_1_614 P L ec74239_5041_1_527 ec74239_5041_1_573 Bool.false Bool.false (ec74239_5041_1_738 P L)

omit [Fintype ι] in
theorem ec74239_5041_1_743 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (L : Real), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec74239_5041_1_602 P L) ec74239_5041_1_532 Bool.false → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec74239_5041_1_602 P L) (Nat.add ec74239_5041_1_524 ec74239_5041_1_532) (Bool.or Bool.false Bool.false) :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (L : Real) ↦ ec74239_5041_1_614 P L ec74239_5041_1_524 ec74239_5041_1_532 Bool.false Bool.false (ec74239_5041_1_741 P L)

omit [Fintype ι] in
theorem ec74239_5041_1_744 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec74239_5041_1_499 P) (Nat.add ec74239_5041_1_420 ec74239_5041_1_389) (Bool.or Bool.true Bool.true) :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) ↦ ec74239_5041_1_505 P ec74239_5041_1_420 ec74239_5041_1_389 Bool.true Bool.true (ec74239_5041_1_505 P ec74239_5041_1_247 ec74239_5041_1_329 Bool.false Bool.true (ec74239_5041_1_506 P ec74239_5041_1_237 Bool.false (nat_lit 639) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.ofLE (ec74239_5041_1_499 P) ec74239_5041_1_93 OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.zero ec74239_5041_1_222 (nat_lit 0) (ec74239_5041_1_498 P ec74239_5041_1_43 ec74239_5041_1_93 (ec74239_5041_1_333 P) (ec74239_5041_1_575 P)) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.zeroP (ec74239_5041_1_499 P)) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.eqLe ec74239_5041_1_93 OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.zero (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.log_one_rule Bool.false)))) (ec74239_5041_1_506 P ec74239_5041_1_324 Bool.true (nat_lit 4095) (ec74239_5041_1_507 P ec74239_5041_1_270 ec74239_5041_1_90 ec74239_5041_1_238 ec74239_5041_1_188 (ec74239_5041_1_508 P ec74239_5041_1_256 ec74239_5041_1_233 (nat_lit 10) (ec74239_5041_1_498 P ec74239_5041_1_78 ec74239_5041_1_256 (ec74239_5041_1_401 P) (ec74239_5041_1_501 P))) (ec74239_5041_1_504 P ec74239_5041_1_49 ec74239_5041_1_156 (nat_lit 7) (ec74239_5041_1_598 P)) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.concludeLT (nat_lit 680) ec74239_5041_1_38 ec74239_5041_1_332 (Nat.add ec74239_5041_1_142 ec74239_5041_1_113) ec74239_5041_1_270 ec74239_5041_1_90 (Nat.mul (nat_lit 10) ec74239_5041_1_128) (Nat.mul (nat_lit 7) ec74239_5041_1_68) (ec74239_5041_1_375 ec74239_5041_1_256 ec74239_5041_1_128 (nat_lit 10) (ec74239_5041_1_367 ec74239_5041_1_21 ec74239_5041_1_256 ec74239_5041_1_146 ec74239_5041_1_363)) (ec74239_5041_1_371 ec74239_5041_1_49 ec74239_5041_1_68 (nat_lit 7) (ec74239_5041_1_362 (nat_lit 1) ec74239_5041_1_49 (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.nil (nat_lit 680)) ec74239_5041_1_535)) (nat_lit 9) (@Eq.refl.{1} Bool Bool.true) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.ofLT ec74239_5041_1_366 ec74239_5041_1_271 ec74239_5041_1_84 ec74239_5041_1_142 ec74239_5041_1_113 (ec74239_5041_1_371 ec74239_5041_1_256 ec74239_5041_1_108 (nat_lit 100) (ec74239_5041_1_362 ec74239_5041_1_21 ec74239_5041_1_256 ec74239_5041_1_146 ec74239_5041_1_363)) (ec74239_5041_1_375 ec74239_5041_1_49 ec74239_5041_1_72 (nat_lit 70) (ec74239_5041_1_367 (nat_lit 1) ec74239_5041_1_49 (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.nil (nat_lit 680)) ec74239_5041_1_535)) OAI.NumberTheory.Transcendence.Arith.Scl.Rules.log_two_false.2))))) (ec74239_5041_1_733 P)

omit [Fintype ι] in
theorem ec74239_5041_1_745 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (L : Real), @LE.le.{0} Real Real.instLE (ec74239_5041_1_251 P) (OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters.X P) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec74239_5041_1_602 P L) (Nat.add ec74239_5041_1_388 ec74239_5041_1_394) Bool.false :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (L : Real) ↦ ec74239_5041_1_674 P L (ec74239_5041_1_659 P L)

omit [Fintype ι] in
theorem ec74239_5041_1_746 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (L : Real), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec74239_5041_1_602 P L) (Nat.add ec74239_5041_1_388 ec74239_5041_1_394) Bool.false :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (L : Real) ↦ ec74239_5041_1_745 P L (ec74239_5041_1_19 P).1

omit [Fintype ι] in
theorem ec74239_5041_1_747 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (L : Real), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec74239_5041_1_602 P L) (Nat.mul (Nat.succ (nat_lit 65535999999)) ec74239_5041_1_516) Bool.false :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (L : Real) ↦ ec74239_5041_1_612 P L ec74239_5041_1_516 Bool.false (nat_lit 65535999999) (ec74239_5041_1_746 P L)

omit [Fintype ι] in
theorem ec74239_5041_1_748 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (L : Real), @LE.le.{0} Real Real.instLE (ec74239_5041_1_71 P) (ec74239_5041_1_30 P) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec74239_5041_1_602 P L) (Nat.add ec74239_5041_1_351 ec74239_5041_1_407) Bool.false :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (L : Real) ↦ ec74239_5041_1_703 P L (ec74239_5041_1_645 P L)

omit [Fintype ι] in
theorem ec74239_5041_1_749 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters), @LT.lt.{0} Real Real.instLT ec74239_5041_1_320 (ec74239_5041_1_261 P) :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.concludeLT (nat_lit 10725960) ec74239_5041_1_130 (ec74239_5041_1_484 P) (Nat.add ec74239_5041_1_420 ec74239_5041_1_389) ec74239_5041_1_320 (ec74239_5041_1_261 P) (Nat.add ec74239_5041_1_212 ec74239_5041_1_243) (ec74239_5041_1_135 ec74239_5041_1_6) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.addP (ec74239_5041_1_499 P) ec74239_5041_1_93 ec74239_5041_1_268 ec74239_5041_1_212 ec74239_5041_1_243 (ec74239_5041_1_503 P ec74239_5041_1_43 ec74239_5041_1_93 (ec74239_5041_1_333 P) (ec74239_5041_1_575 P)) (ec74239_5041_1_504 P ec74239_5041_1_256 ec74239_5041_1_234 (nat_lit 64) (ec74239_5041_1_503 P ec74239_5041_1_78 ec74239_5041_1_256 (ec74239_5041_1_401 P) (ec74239_5041_1_501 P)))) (ec74239_5041_1_498 P ec74239_5041_1_6 (ec74239_5041_1_261 P) ec74239_5041_1_158 (ec74239_5041_1_588 P)) (nat_lit 639) (@Eq.refl.{1} Bool Bool.true) (ec74239_5041_1_744 P)

omit [Fintype ι] in
theorem ec74239_5041_1_750 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (L : Real), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec74239_5041_1_602 P L) (Nat.add ec74239_5041_1_351 ec74239_5041_1_407) Bool.false :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (L : Real) ↦ ec74239_5041_1_748 P L (ec74239_5041_1_621 P)

omit [Fintype ι] in
theorem ec74239_5041_1_751 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters), OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.le (ec74239_5041_1_251 P) ec74239_5041_1_89 → False :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.revLe (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.le (ec74239_5041_1_251 P) ec74239_5041_1_89) (ec74239_5041_1_261 P) ec74239_5041_1_320 (ec74239_5041_1_39 (nat_lit 64) (ec74239_5041_1_251 P) ec74239_5041_1_49 ((ec74239_5041_1_206 P).1 (OAI.NumberTheory.Transcendence.Arith.Scl.chainSW OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.zero (ec74239_5041_1_47 P) (ec74239_5041_1_0 P) (ec74239_5041_1_620 P) (ec74239_5041_1_4 P)))) (ec74239_5041_1_749 P)

omit [Fintype ι] in
theorem ec74239_5041_1_752 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters), @LT.lt.{0} Real Real.instLT ec74239_5041_1_89 (ec74239_5041_1_251 P) :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.notLe (ec74239_5041_1_251 P) ec74239_5041_1_89 (ec74239_5041_1_751 P)

omit [Fintype ι] in
theorem ec74239_5041_1_753 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (L : Real), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec74239_5041_1_602 P L) (Nat.mul (Nat.succ (nat_lit 19660799)) ec74239_5041_1_509) Bool.false :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (L : Real) ↦ ec74239_5041_1_612 P L ec74239_5041_1_509 Bool.false (nat_lit 19660799) (ec74239_5041_1_750 P L)

omit [Fintype ι] in
theorem ec74239_5041_1_754 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (L : Real), @Eq.{1} Real ec74239_5041_1_25 ec74239_5041_1_256 → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec74239_5041_1_602 P L) (Nat.add ec74239_5041_1_355 ec74239_5041_1_374) Bool.false :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (L : Real) ↦ ec74239_5041_1_696 P L (ec74239_5041_1_678 P L)

omit [Fintype ι] in
theorem ec74239_5041_1_755 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (L : Real), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec74239_5041_1_602 P L) (Nat.add ec74239_5041_1_355 ec74239_5041_1_374) Bool.false :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (L : Real) ↦ ec74239_5041_1_754 P L (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.Scale.K2 Bool.false)

omit [Fintype ι] in
theorem ec74239_5041_1_756 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (L : Real), @LT.lt.{0} Real Real.instLT ec74239_5041_1_89 (ec74239_5041_1_251 P) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec74239_5041_1_602 P L) (Nat.add ec74239_5041_1_352 ec74239_5041_1_390) Bool.true :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (L : Real) ↦ ec74239_5041_1_711 P L (ec74239_5041_1_665 P L)

omit [Fintype ι] in
theorem ec74239_5041_1_757 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (L : Real), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec74239_5041_1_602 P L) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.add (ec74239_5041_1_251 P) ec74239_5041_1_96) (Nat.add ec74239_5041_1_390 ec74239_5041_1_349) :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (L : Real) ↦ ec74239_5041_1_673 P L (ec74239_5041_1_706 P L)

omit [Fintype ι] in
theorem ec74239_5041_1_758 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (L : Real), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec74239_5041_1_602 P L) (Nat.mul (Nat.succ (nat_lit 13107199)) ec74239_5041_1_489) Bool.false :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (L : Real) ↦ ec74239_5041_1_612 P L ec74239_5041_1_489 Bool.false (nat_lit 13107199) (ec74239_5041_1_755 P L)

omit [Fintype ι] in
theorem ec74239_5041_1_759 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (L : Real), @LT.lt.{0} Real Real.instLT ec74239_5041_1_271 ec74239_5041_1_84 → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec74239_5041_1_602 P L) (Nat.add ec74239_5041_1_380 ec74239_5041_1_345) Bool.true :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (L : Real) ↦ ec74239_5041_1_698 P L (ec74239_5041_1_705 P L)

omit [Fintype ι] in
theorem ec74239_5041_1_760 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (L : Real), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec74239_5041_1_602 P L) (Nat.add ec74239_5041_1_380 ec74239_5041_1_345) Bool.true :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (L : Real) ↦ ec74239_5041_1_759 P L OAI.NumberTheory.Transcendence.Arith.Scl.Rules.log_two_false.2

omit [Fintype ι] in
theorem ec74239_5041_1_761 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (L : Real), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec74239_5041_1_602 P L) (Nat.add ec74239_5041_1_545 ec74239_5041_1_529) (Bool.or Bool.false Bool.false) :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (L : Real) ↦ ec74239_5041_1_662 P L (ec74239_5041_1_729 P L)

omit [Fintype ι] in
theorem ec74239_5041_1_762 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (L : Real), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec74239_5041_1_602 P L) (Nat.mul (Nat.succ (nat_lit 131071)) ec74239_5041_1_490) Bool.true :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (L : Real) ↦ ec74239_5041_1_612 P L ec74239_5041_1_490 Bool.true (nat_lit 131071) (ec74239_5041_1_760 P L)

omit [Fintype ι] in
theorem ec74239_5041_1_763 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (L : Real), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec74239_5041_1_602 P L) ec74239_5041_1_518 Bool.false → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec74239_5041_1_602 P L) (Nat.add ec74239_5041_1_497 ec74239_5041_1_518) (Bool.or Bool.true Bool.false) :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (L : Real) ↦ ec74239_5041_1_614 P L ec74239_5041_1_497 ec74239_5041_1_518 Bool.true Bool.false (ec74239_5041_1_762 P L)

omit [Fintype ι] in
theorem ec74239_5041_1_764 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (L : Real), @LT.lt.{0} Real Real.instLT (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale (nat_lit 65536) (ec74239_5041_1_261 P)) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.add (ec74239_5041_1_251 P) ec74239_5041_1_96) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec74239_5041_1_602 P L) (Nat.add ec74239_5041_1_411 ec74239_5041_1_493) Bool.true :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (L : Real) ↦ ec74239_5041_1_668 P L (ec74239_5041_1_757 P L)

omit [Fintype ι] in
theorem ec74239_5041_1_765 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (L : Real), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec74239_5041_1_602 P L) (Nat.add ec74239_5041_1_411 ec74239_5041_1_493) Bool.true :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (L : Real) ↦ ec74239_5041_1_764 P L ((OAI.NumberTheory.Transcendence.Arith.Scl.Rules.log_rules Bool.false (ec74239_5041_1_251 P)).2.1 (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.powEvenRules (ec74239_5041_1_0 P) ec74239_5041_1_32 (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.powEven (nat_lit 150))).1)

omit [Fintype ι] in
theorem ec74239_5041_1_766 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (L : Real), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec74239_5041_1_602 P L) ec74239_5041_1_513 Bool.false → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec74239_5041_1_602 P L) (Nat.add ec74239_5041_1_547 ec74239_5041_1_513) (Bool.or Bool.true Bool.false) :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (L : Real) ↦ ec74239_5041_1_614 P L ec74239_5041_1_547 ec74239_5041_1_513 Bool.true Bool.false (ec74239_5041_1_765 P L)

omit [Fintype ι] in
theorem ec74239_5041_1_767 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (L : Real), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec74239_5041_1_602 P L) (Nat.add ec74239_5041_1_524 ec74239_5041_1_532) (Bool.or Bool.false Bool.false) :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (L : Real) ↦ ec74239_5041_1_743 P L (ec74239_5041_1_728 P L)

omit [Fintype ι] in
theorem ec74239_5041_1_768 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (L : Real), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec74239_5041_1_602 P L) ec74239_5041_1_583 Bool.false → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec74239_5041_1_602 P L) (Nat.add ec74239_5041_1_566 ec74239_5041_1_583) (Bool.or Bool.false Bool.false) :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (L : Real) ↦ ec74239_5041_1_614 P L ec74239_5041_1_566 ec74239_5041_1_583 Bool.false Bool.false (ec74239_5041_1_767 P L)

omit [Fintype ι] in
theorem ec74239_5041_1_769 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (L : Real), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec74239_5041_1_602 P L) (Nat.add ec74239_5041_1_534 ec74239_5041_1_496) (Bool.or Bool.false Bool.false) :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (L : Real) ↦ ec74239_5041_1_722 P L (ec74239_5041_1_758 P L)

omit [Fintype ι] in
theorem ec74239_5041_1_770 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (L : Real), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec74239_5041_1_602 P L) ec74239_5041_1_584 Bool.true → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec74239_5041_1_602 P L) (Nat.add ec74239_5041_1_565 ec74239_5041_1_584) (Bool.or Bool.false Bool.true) :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (L : Real) ↦ ec74239_5041_1_614 P L ec74239_5041_1_565 ec74239_5041_1_584 Bool.false Bool.true (ec74239_5041_1_769 P L)

omit [Fintype ι] in
theorem ec74239_5041_1_771 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (L : Real), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec74239_5041_1_602 P L) (Nat.add ec74239_5041_1_527 ec74239_5041_1_573) (Bool.or Bool.false Bool.false) :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (L : Real) ↦ ec74239_5041_1_742 P L (ec74239_5041_1_761 P L)

omit [Fintype ι] in
theorem ec74239_5041_1_772 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (L : Real), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec74239_5041_1_602 P L) (Nat.add ec74239_5041_1_352 ec74239_5041_1_390) Bool.true :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (L : Real) ↦ ec74239_5041_1_756 P L (ec74239_5041_1_752 P)

omit [Fintype ι] in
theorem ec74239_5041_1_773 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (L : Real), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec74239_5041_1_602 P L) (Nat.mul (Nat.succ (nat_lit 65535999998)) ec74239_5041_1_495) Bool.true :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (L : Real) ↦ ec74239_5041_1_612 P L ec74239_5041_1_495 Bool.true (nat_lit 65535999998) (ec74239_5041_1_772 P L)

omit [Fintype ι] in
theorem ec74239_5041_1_774 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (L : Real), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec74239_5041_1_602 P L) ec74239_5041_1_530 Bool.false → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec74239_5041_1_602 P L) (Nat.add ec74239_5041_1_500 ec74239_5041_1_530) (Bool.or Bool.true Bool.false) :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (L : Real) ↦ ec74239_5041_1_614 P L ec74239_5041_1_500 ec74239_5041_1_530 Bool.true Bool.false (ec74239_5041_1_773 P L)

omit [Fintype ι] in
theorem ec74239_5041_1_775 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (L : Real), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec74239_5041_1_602 P L) (Nat.add ec74239_5041_1_497 ec74239_5041_1_518) (Bool.or Bool.true Bool.false) :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (L : Real) ↦ ec74239_5041_1_763 P L (ec74239_5041_1_747 P L)

omit [Fintype ι] in
theorem ec74239_5041_1_776 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (L : Real), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec74239_5041_1_602 P L) (Nat.add ec74239_5041_1_547 ec74239_5041_1_513) (Bool.or Bool.true Bool.false) :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (L : Real) ↦ ec74239_5041_1_766 P L (ec74239_5041_1_753 P L)

omit [Fintype ι] in
theorem ec74239_5041_1_777 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (L : Real), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec74239_5041_1_602 P L) (Nat.add ec74239_5041_1_539 ec74239_5041_1_569) (Bool.or Bool.false Bool.true) :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (L : Real) ↦ ec74239_5041_1_704 P L (ec74239_5041_1_776 P L)

omit [Fintype ι] in
theorem ec74239_5041_1_778 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (L : Real), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec74239_5041_1_602 P L) (Nat.add ec74239_5041_1_566 ec74239_5041_1_583) (Bool.or Bool.false Bool.false) :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (L : Real) ↦ ec74239_5041_1_768 P L (ec74239_5041_1_771 P L)

omit [Fintype ι] in
theorem ec74239_5041_1_779 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (L : Real), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec74239_5041_1_602 P L) (Nat.add ec74239_5041_1_565 ec74239_5041_1_584) (Bool.or Bool.false Bool.true) :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (L : Real) ↦ ec74239_5041_1_770 P L (ec74239_5041_1_777 P L)

omit [Fintype ι] in
theorem ec74239_5041_1_780 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (L : Real), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec74239_5041_1_602 P L) ec74239_5041_1_615 Bool.true → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec74239_5041_1_602 P L) (Nat.add ec74239_5041_1_596 ec74239_5041_1_615) (Bool.or Bool.true Bool.true) :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (L : Real) ↦ ec74239_5041_1_614 P L ec74239_5041_1_596 ec74239_5041_1_615 Bool.true Bool.true (ec74239_5041_1_779 P L)

omit [Fintype ι] in
theorem ec74239_5041_1_781 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (L : Real), And (@LE.le.{0} Real Real.instLE (@OfNat.ofNat.{0} Real (nat_lit 0) (@Zero.toOfNat0.{0} Real Real.instZero)) (ec74239_5041_1_382 P) → @LE.le.{0} Real Real.instLE L (@OfNat.ofNat.{0} Real (nat_lit 0) (@Zero.toOfNat0.{0} Real Real.instZero)) → @LE.le.{0} Real Real.instLE (@HMul.hMul.{0, 0, 0} Real Real Real (@instHMul.{0} Real Real.instMul) (ec74239_5041_1_382 P) L) (@OfNat.ofNat.{0} Real (nat_lit 0) (@Zero.toOfNat0.{0} Real Real.instZero))) (And (@LE.le.{0} Real Real.instLE (ec74239_5041_1_382 P) (@OfNat.ofNat.{0} Real (nat_lit 0) (@Zero.toOfNat0.{0} Real Real.instZero)) → @LE.le.{0} Real Real.instLE (@OfNat.ofNat.{0} Real (nat_lit 0) (@Zero.toOfNat0.{0} Real Real.instZero)) L → @LE.le.{0} Real Real.instLE (@HMul.hMul.{0, 0, 0} Real Real Real (@instHMul.{0} Real Real.instMul) (ec74239_5041_1_382 P) L) (@OfNat.ofNat.{0} Real (nat_lit 0) (@Zero.toOfNat0.{0} Real Real.instZero))) (And (@LE.le.{0} Real Real.instLE (ec74239_5041_1_382 P) (@OfNat.ofNat.{0} Real (nat_lit 0) (@Zero.toOfNat0.{0} Real Real.instZero)) → @LE.le.{0} Real Real.instLE L (@OfNat.ofNat.{0} Real (nat_lit 0) (@Zero.toOfNat0.{0} Real Real.instZero)) → @LE.le.{0} Real Real.instLE (@OfNat.ofNat.{0} Real (nat_lit 0) (@Zero.toOfNat0.{0} Real Real.instZero)) (@HMul.hMul.{0, 0, 0} Real Real Real (@instHMul.{0} Real Real.instMul) (ec74239_5041_1_382 P) L)) (And (@LE.le.{0} Real Real.instLE (@OfNat.ofNat.{0} Real (nat_lit 0) (@Zero.toOfNat0.{0} Real Real.instZero)) (ec74239_5041_1_382 P) → @LE.le.{0} Real Real.instLE (ec74239_5041_1_382 P) (@OfNat.ofNat.{0} Real (nat_lit 0) (@Zero.toOfNat0.{0} Real Real.instZero)) → @Eq.{1} Real (@HMul.hMul.{0, 0, 0} Real Real Real (@instHMul.{0} Real Real.instMul) (ec74239_5041_1_382 P) L) (@OfNat.ofNat.{0} Real (nat_lit 0) (@Zero.toOfNat0.{0} Real Real.instZero))) (And (@LE.le.{0} Real Real.instLE (@OfNat.ofNat.{0} Real (nat_lit 0) (@Zero.toOfNat0.{0} Real Real.instZero)) L → @LE.le.{0} Real Real.instLE L (@OfNat.ofNat.{0} Real (nat_lit 0) (@Zero.toOfNat0.{0} Real Real.instZero)) → @Eq.{1} Real (@HMul.hMul.{0, 0, 0} Real Real Real (@instHMul.{0} Real Real.instMul) (ec74239_5041_1_382 P) L) (@OfNat.ofNat.{0} Real (nat_lit 0) (@Zero.toOfNat0.{0} Real Real.instZero))) (And (@LT.lt.{0} Real Real.instLT (@OfNat.ofNat.{0} Real (nat_lit 0) (@Zero.toOfNat0.{0} Real Real.instZero)) (@HMul.hMul.{0, 0, 0} Real Real Real (@instHMul.{0} Real Real.instMul) (ec74239_5041_1_382 P) L) → @Eq.{1} Real (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.false (@HMul.hMul.{0, 0, 0} Real Real Real (@instHMul.{0} Real Real.instMul) (ec74239_5041_1_382 P) L)) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.add (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.false (ec74239_5041_1_382 P)) (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.false L))) (@LT.lt.{0} Real Real.instLT (@HMul.hMul.{0, 0, 0} Real Real Real (@instHMul.{0} Real Real.instMul) (ec74239_5041_1_382 P) L) (@OfNat.ofNat.{0} Real (nat_lit 0) (@Zero.toOfNat0.{0} Real Real.instZero)) → @Eq.{1} Real (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.false (@HMul.hMul.{0, 0, 0} Real Real Real (@instHMul.{0} Real Real.instMul) (ec74239_5041_1_382 P) L)) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.add (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.false (ec74239_5041_1_382 P)) (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.false L)))))))) :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (L : Real) ↦ ec74239_5041_1_403 P L

omit [Fintype ι] in
theorem ec74239_5041_1_786 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (C : OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.Setup P), @LE.le.{0} Real Real.instLE (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.false (ec74239_5041_1_250 P)) (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.false (ec74239_5041_1_51 P C)) :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (C : OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.Setup P) ↦ ec74239_5041_1_396 P C

omit [Fintype ι] in
theorem ec74239_5041_1_789 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (L : Real) (k : Nat) (s : Bool) (n : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec74239_5041_1_602 P L) k s → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec74239_5041_1_602 P L) (Nat.mul (Nat.succ n) k) s :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (L : Real) ↦ ec74239_5041_1_612 P L

omit [Fintype ι] in
theorem ec74239_5041_1_790 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (L : Real) (k l : Nat) (s t : Bool), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec74239_5041_1_602 P L) k s → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec74239_5041_1_602 P L) l t → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec74239_5041_1_602 P L) (Nat.add k l) (Bool.or s t) :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (L : Real) ↦ ec74239_5041_1_614 P L

omit [Fintype ι] in
theorem ec74239_5041_1_791 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (C : OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.Setup P) (L : Real), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 16) ec74239_5041_1_124 (ec74239_5041_1_491 P C L) ec74239_5041_1_5 (ec74239_5041_1_290 P) :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (C : OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.Setup P) (L : Real) ↦ ec74239_5041_1_595 P C L

omit [Fintype ι] in
theorem ec74239_5041_1_792 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (C : OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.Setup P) (L : Real) (d : Nat) (x : Real) (t : OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 16) d), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 16) ec74239_5041_1_124 (ec74239_5041_1_491 P C L) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 16) d) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 16) d x t) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 16) ec74239_5041_1_124 (ec74239_5041_1_491 P C L)) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg x) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.neg ec74239_5041_1_124 d) :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (C : OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.Setup P) (L : Real) ↦ ec74239_5041_1_514 P C L

omit [Fintype ι] in
theorem ec74239_5041_1_794 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (L : Real), @LE.le.{0} Real Real.instLE (@HPow.hPow.{0, 0, 0} Real Nat Real (@instHPow.{0, 0} Real Nat (@NPow.toPow.{0} Real (@Monoid.toNPow.{0} Real Real.instMonoid))) (@Nat.cast.{0} Real Real.instNatCast (OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters.s P)) (@OfNat.ofNat.{0} Nat (nat_lit 4) (instOfNatNat (nat_lit 4)))) L → @LE.le.{0} Real Real.instLE (Real.log (@Nat.cast.{0} Real Real.instNatCast (@Fintype.card.{0} (OAI.NumberTheory.ABC.Transport.Box (OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters.s P) L) (@OAI.NumberTheory.ABC.Transport.Box.instFintype (OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters.s P) L)))) (@HMul.hMul.{0, 0, 0} Real Real Real (@instHMul.{0} Real Real.instMul) (@HMul.hMul.{0, 0, 0} Real Real Real (@instHMul.{0} Real Real.instMul) (@OfNat.ofNat.{0} Real (nat_lit 4) (@instOfNatAtLeastTwo.{0} Real (nat_lit 4) Real.instNatCast (@Nat.instAtLeastTwoHAddOfNat (@OfNat.ofNat.{0} Nat (nat_lit 3) (instOfNatNat (nat_lit 3))) (@Nat.instNeZeroSucc (@OfNat.ofNat.{0} Nat (nat_lit 2) (instOfNatNat (nat_lit 2))))))) (@HPow.hPow.{0, 0, 0} Real Nat Real (@instHPow.{0, 0} Real Nat (@NPow.toPow.{0} Real (@Monoid.toNPow.{0} Real Real.instMonoid))) (@Nat.cast.{0} Real Real.instNatCast (OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters.s P)) (@OfNat.ofNat.{0} Nat (nat_lit 3) (instOfNatNat (nat_lit 3))))) L) :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (L : Real) (h : @LE.le.{0} Real Real.instLE (@HPow.hPow.{0, 0, 0} Real Nat Real (@instHPow.{0, 0} Real Nat (@NPow.toPow.{0} Real (@Monoid.toNPow.{0} Real Real.instMonoid))) (@Nat.cast.{0} Real Real.instNatCast (OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters.s P)) (@OfNat.ofNat.{0} Nat (nat_lit 4) (instOfNatNat (nat_lit 4)))) L) ↦ ec74239_5041_1_97 P L h

omit [Fintype ι] in
theorem ec74239_5041_1_795 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (C : OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.Setup P) (L : Real) (k l : Nat) (s t : Bool), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec74239_5041_1_511 P C L) k s → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec74239_5041_1_511 P C L) l t → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec74239_5041_1_511 P C L) (Nat.add k l) (Bool.or s t) :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (C : OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.Setup P) (L : Real) ↦ ec74239_5041_1_517 P C L

omit [Fintype ι] in
theorem ec74239_5041_1_796 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (C : OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.Setup P) (L : Real), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 16) ec74239_5041_1_124 (ec74239_5041_1_491 P C L) ec74239_5041_1_31 (ec74239_5041_1_343 P C) :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (C : OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.Setup P) (L : Real) ↦ ec74239_5041_1_589 P C L

omit [Fintype ι] in
theorem ec74239_5041_1_797 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (C : OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.Setup P) (L : Real), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 16) ec74239_5041_1_124 (ec74239_5041_1_491 P C L) ec74239_5041_1_75 (ec74239_5041_1_470 P C) :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (C : OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.Setup P) (L : Real) ↦ ec74239_5041_1_578 P C L

omit [Fintype ι] in
theorem ec74239_5041_1_798 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (C : OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.Setup P) (L : Real) (d : Nat) (x : Real) (t : OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 16) d), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 16) ec74239_5041_1_124 (ec74239_5041_1_491 P C L) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 16) d) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 16) d x t) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 16) ec74239_5041_1_124 (ec74239_5041_1_491 P C L)) x (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.pos ec74239_5041_1_124 d) :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (C : OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.Setup P) (L : Real) ↦ ec74239_5041_1_512 P C L

omit [Fintype ι] in
theorem ec74239_5041_1_799 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (C : OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.Setup P) (L : Real), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 16) ec74239_5041_1_124 (ec74239_5041_1_491 P C L) ec74239_5041_1_124 (ec74239_5041_1_491 P C L) :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (C : OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.Setup P) (L : Real) ↦ ec74239_5041_1_515 P C L

omit [Fintype ι] in
theorem ec74239_5041_1_800 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (C : OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.Setup P) (L : Real), Not (@LE.le.{0} Nat instLENat (ec74239_5041_1_111 P L) (ec74239_5041_1_11 P C)) → @LT.lt.{0} Real Real.instLT (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.false (ec74239_5041_1_788 P C)) (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.false (ec74239_5041_1_179 P L)) :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (C : OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.Setup P) (L : Real) (h : Not (@LE.le.{0} Nat instLENat (ec74239_5041_1_111 P L) (ec74239_5041_1_11 P C))) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.liftLt Bool.false (ec74239_5041_1_788 P C) (ec74239_5041_1_179 P L) (OAI.NumberTheory.Transcendence.Arith.Scl.Asym.natNLe (ec74239_5041_1_111 P L) (ec74239_5041_1_11 P C) h).1 (OAI.NumberTheory.Transcendence.Arith.Scl.chainSW OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.zero (ec74239_5041_1_250 P) (ec74239_5041_1_788 P C) (ec74239_5041_1_254 P) (ec74239_5041_1_12 P C))

omit [Fintype ι] in
theorem ec74239_5041_1_801 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (C : OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.Setup P) (L : Real), Not (@LE.le.{0} Nat instLENat (ec74239_5041_1_111 P L) (ec74239_5041_1_11 P C)) → @LT.lt.{0} Real Real.instLT OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.zero (ec74239_5041_1_785 P L) :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (C : OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.Setup P) (L : Real) (h : Not (@LE.le.{0} Nat instLENat (ec74239_5041_1_111 P L) (ec74239_5041_1_11 P C))) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.chainWS OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.zero (ec74239_5041_1_783 P C) (ec74239_5041_1_785 P L) (OAI.NumberTheory.Transcendence.Arith.Scl.chainWW OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.zero (ec74239_5041_1_262 P) (ec74239_5041_1_783 P C) (OAI.NumberTheory.Transcendence.Arith.Scl.chainWW OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.zero (ec74239_5041_1_246 P) (ec74239_5041_1_262 P) (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.powEvenRules (OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters.H P) ec74239_5041_1_40 (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.powEven (nat_lit 1))).1 (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.eqGe (ec74239_5041_1_262 P) (ec74239_5041_1_246 P) (ec74239_5041_1_255 P))) (ec74239_5041_1_786 P C)) (ec74239_5041_1_800 P C L h)

omit [Fintype ι] in
theorem ec74239_5041_1_802 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (C : OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.Setup P) (L : Real), @LE.le.{0} Real Real.instLE (@HPow.hPow.{0, 0, 0} Real Nat Real (@instHPow.{0, 0} Real Nat (@NPow.toPow.{0} Real (@Monoid.toNPow.{0} Real Real.instMonoid))) (@Nat.cast.{0} Real Real.instNatCast (OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters.s P)) (@OfNat.ofNat.{0} Nat (nat_lit 4) (instOfNatNat (nat_lit 4)))) L → Not (@LE.le.{0} Nat instLENat (ec74239_5041_1_111 P L) (ec74239_5041_1_11 P C)) → @LT.lt.{0} Real Real.instLT OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.zero (ec74239_5041_1_784 P L) :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (C : OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.Setup P) (L : Real) (h : @LE.le.{0} Real Real.instLE (@HPow.hPow.{0, 0, 0} Real Nat Real (@instHPow.{0, 0} Real Nat (@NPow.toPow.{0} Real (@Monoid.toNPow.{0} Real Real.instMonoid))) (@Nat.cast.{0} Real Real.instNatCast (OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters.s P)) (@OfNat.ofNat.{0} Nat (nat_lit 4) (instOfNatNat (nat_lit 4)))) L) (h_1 : Not (@LE.le.{0} Nat instLENat (ec74239_5041_1_111 P L) (ec74239_5041_1_11 P C))) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.chainSW OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.zero (ec74239_5041_1_785 P L) (ec74239_5041_1_784 P L) (ec74239_5041_1_801 P C L h_1) (ec74239_5041_1_794 P L h)

omit [Fintype ι] in
theorem ec74239_5041_1_803 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (C : OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.Setup P) (L : Real), @LE.le.{0} Real Real.instLE (@HPow.hPow.{0, 0, 0} Real Nat Real (@instHPow.{0, 0} Real Nat (@NPow.toPow.{0} Real (@Monoid.toNPow.{0} Real Real.instMonoid))) (@Nat.cast.{0} Real Real.instNatCast (OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters.s P)) (@OfNat.ofNat.{0} Nat (nat_lit 4) (instOfNatNat (nat_lit 4)))) L → @LE.le.{0} Real Real.instLE L (OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters.H P) → Not (@LE.le.{0} Nat instLENat (ec74239_5041_1_111 P L) (ec74239_5041_1_11 P C)) → False :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (C : OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.Setup P) (L : Real) (h : @LE.le.{0} Real Real.instLE (@HPow.hPow.{0, 0, 0} Real Nat Real (@instHPow.{0, 0} Real Nat (@NPow.toPow.{0} Real (@Monoid.toNPow.{0} Real Real.instMonoid))) (@Nat.cast.{0} Real Real.instNatCast (OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters.s P)) (@OfNat.ofNat.{0} Nat (nat_lit 4) (instOfNatNat (nat_lit 4)))) L) (h' : @LE.le.{0} Real Real.instLE L (OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters.H P)) (h_1 : Not (@LE.le.{0} Nat instLENat (ec74239_5041_1_111 P L) (ec74239_5041_1_11 P C))) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.finish (nat_lit 4835703278384729723054704558080) ec74239_5041_1_331 (ec74239_5041_1_600 P L) (Nat.add ec74239_5041_1_617 ec74239_5041_1_619) (ec74239_5041_1_790 P L ec74239_5041_1_617 ec74239_5041_1_619 Bool.true Bool.true (ec74239_5041_1_790 P L ec74239_5041_1_585 ec74239_5041_1_597 Bool.true Bool.false (ec74239_5041_1_790 P L ec74239_5041_1_555 ec74239_5041_1_560 Bool.true Bool.true (ec74239_5041_1_790 P L ec74239_5041_1_542 ec74239_5041_1_368 Bool.false Bool.true (ec74239_5041_1_789 P L ec74239_5041_1_540 Bool.false (nat_lit 6553599) (ec74239_5041_1_649 P L (OAI.NumberTheory.Transcendence.Arith.Scl.liftLe Bool.false L (OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters.H P) h' (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.notLe L OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.zero (OAI.NumberTheory.Transcendence.Arith.Scl.revLe (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.le L OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.zero) (ec74239_5041_1_784 P L) OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.zero ((ec74239_5041_1_781 P L).1 (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.concludeLE (nat_lit 20) ec74239_5041_1_44 (ec74239_5041_1_483 P) (Nat.add ec74239_5041_1_208 ec74239_5041_1_241) OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.zero (ec74239_5041_1_382 P) (nat_lit 0) (ec74239_5041_1_52 (nat_lit 1)) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.zeroP (ec74239_5041_1_485 P)) (ec74239_5041_1_487 P (nat_lit 1) (ec74239_5041_1_382 P) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.nil (nat_lit 20)) (ec74239_5041_1_571 P)) (nat_lit 0) (@Eq.refl.{1} Bool Bool.true) Bool.false (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.sum (ec74239_5041_1_485 P) ec74239_5041_1_208 ec74239_5041_1_241 Bool.false Bool.false (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.mul (ec74239_5041_1_485 P) ec74239_5041_1_147 Bool.false (nat_lit 3) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.ofLE (ec74239_5041_1_485 P) OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.zero (ec74239_5041_1_260 P) (nat_lit 0) ec74239_5041_1_129 (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.zeroM (ec74239_5041_1_485 P)) (ec74239_5041_1_486 P ec74239_5041_1_16 (ec74239_5041_1_260 P) (ec74239_5041_1_398 P) (ec74239_5041_1_488 P)) ((ec74239_5041_1_213 P).1 (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.nat_rules (OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters.s P)).1))) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.ofEqRev (ec74239_5041_1_485 P) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale (nat_lit 4) (ec74239_5041_1_260 P)) (ec74239_5041_1_382 P) ec74239_5041_1_148 ec74239_5041_1_65 (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.scaleM (ec74239_5041_1_485 P) (ec74239_5041_1_260 P) ec74239_5041_1_109 (nat_lit 4) (ec74239_5041_1_487 P ec74239_5041_1_16 (ec74239_5041_1_260 P) (ec74239_5041_1_398 P) (ec74239_5041_1_488 P))) (ec74239_5041_1_486 P (nat_lit 1) (ec74239_5041_1_382 P) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.nil (nat_lit 20)) (ec74239_5041_1_571 P)) (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.Scale.linear (ec74239_5041_1_382 P) (ec74239_5041_1_260 P) Bool.false (nat_lit 4) (nat_lit 0) (ec74239_5041_1_379 P)))))) (ec74239_5041_1_802 P C L h h_1)))))) (ec74239_5041_1_713 P L)) (ec74239_5041_1_775 P L)) (ec74239_5041_1_778 P L)) (ec74239_5041_1_780 P L (ec74239_5041_1_790 P L ec74239_5041_1_581 ec74239_5041_1_587 Bool.false Bool.true (ec74239_5041_1_790 P L ec74239_5041_1_522 ec74239_5041_1_563 Bool.false Bool.false (ec74239_5041_1_789 P L ec74239_5041_1_520 Bool.false (nat_lit 6553599) (ec74239_5041_1_734 P L (OAI.NumberTheory.Transcendence.Arith.Scl.liftLe Bool.false (ec74239_5041_1_785 P L) (ec74239_5041_1_784 P L) (ec74239_5041_1_794 P L h) (ec74239_5041_1_801 P C L h_1)))) (ec74239_5041_1_699 P L)) (ec74239_5041_1_790 P L ec74239_5041_1_559 ec74239_5041_1_564 Bool.false Bool.true (ec74239_5041_1_789 P L ec74239_5041_1_558 Bool.false (nat_lit 6553599) (ec74239_5041_1_737 P L ((ec74239_5041_1_781 P L).2.2.2.2.2.1 (ec74239_5041_1_802 P C L h h_1)))) (ec74239_5041_1_774 P L (ec74239_5041_1_789 P L ec74239_5041_1_526 Bool.false (nat_lit 6553599) (ec74239_5041_1_721 P L (ec74239_5041_1_39 (nat_lit 0) (ec74239_5041_1_246 P) (ec74239_5041_1_785 P L) ((ec74239_5041_1_180 P).1 (OAI.NumberTheory.Transcendence.Arith.Scl.chainSW OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.zero (ec74239_5041_1_303 P) (OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters.H P) (ec74239_5041_1_307 P) (ec74239_5041_1_23 P))) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.concludeLE (nat_lit 16) ec74239_5041_1_124 (ec74239_5041_1_491 P C L) (Nat.add ec74239_5041_1_285 ec74239_5041_1_419) (ec74239_5041_1_246 P) (ec74239_5041_1_785 P L) (ec74239_5041_1_138 ec74239_5041_1_31) (ec74239_5041_1_137 ec74239_5041_1_75) (ec74239_5041_1_798 P C L ec74239_5041_1_31 (ec74239_5041_1_246 P) (ec74239_5041_1_782 P C) (ec74239_5041_1_797 P C L)) (ec74239_5041_1_792 P C L ec74239_5041_1_75 (ec74239_5041_1_785 P L) (ec74239_5041_1_787 P C) (ec74239_5041_1_799 P C L)) (nat_lit 0) (@Eq.refl.{1} Bool Bool.true) Bool.true (ec74239_5041_1_795 P C L ec74239_5041_1_285 ec74239_5041_1_419 Bool.false Bool.true (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.ofEqRev (ec74239_5041_1_793 P C L) (ec74239_5041_1_246 P) (ec74239_5041_1_262 P) ec74239_5041_1_226 ec74239_5041_1_169 (ec74239_5041_1_792 P C L ec74239_5041_1_31 (ec74239_5041_1_246 P) (ec74239_5041_1_782 P C) (ec74239_5041_1_797 P C L)) (ec74239_5041_1_798 P C L (nat_lit 1) (ec74239_5041_1_262 P) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.nil (nat_lit 16)) (ec74239_5041_1_791 P C L)) (ec74239_5041_1_255 P)) (ec74239_5041_1_795 P C L ec74239_5041_1_275 ec74239_5041_1_316 Bool.false Bool.true (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.ofLE (ec74239_5041_1_793 P C L) (ec74239_5041_1_262 P) (ec74239_5041_1_783 P C) ec74239_5041_1_163 ec74239_5041_1_195 (ec74239_5041_1_792 P C L (nat_lit 1) (ec74239_5041_1_262 P) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.nil (nat_lit 16)) (ec74239_5041_1_791 P C L)) (ec74239_5041_1_798 P C L ec74239_5041_1_5 (ec74239_5041_1_783 P C) (ec74239_5041_1_290 P) (ec74239_5041_1_796 P C L)) (ec74239_5041_1_786 P C)) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.ofLT (ec74239_5041_1_793 P C L) (ec74239_5041_1_783 P C) (ec74239_5041_1_785 P L) ec74239_5041_1_204 ec74239_5041_1_232 (ec74239_5041_1_792 P C L ec74239_5041_1_5 (ec74239_5041_1_783 P C) (ec74239_5041_1_290 P) (ec74239_5041_1_796 P C L)) (ec74239_5041_1_798 P C L ec74239_5041_1_75 (ec74239_5041_1_785 P L) (ec74239_5041_1_787 P C) (ec74239_5041_1_799 P C L)) (ec74239_5041_1_800 P C L h_1))))))))))))) (@Eq.refl.{1} Bool Bool.true)

set_option maxRecDepth 4000000 in
set_option maxHeartbeats 2000000 in
lemma card_box (C : Setup P) {L : ℝ} (h : (P.s : ℝ)^4 ≤ L) (h' : L ≤ P.H) :
    Fintype.card (Box P.s L) ≤ C.q := by
  exact (@Classical.byContradiction (@LE.le Nat instLENat (ec74239_5041_1_111 P L) (ec74239_5041_1_11 P C)) (ec74239_5041_1_803 P C L h h'))

end OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport
end
end
end

section
-- module Solutions.OAIQ844VE.EffectiveVojta_Obstruction_IdentityCongruences
attribute [-instance] _root_.AlgebraicGeometry.AffineSpace.instSmoothOverSchemeInferInstanceOverClass_solutions _root_.AlgebraicGeometry.IsSchemeTheoreticallyDominant.instToImage_solutions _root_.AlgebraicGeometry.Scheme.IdealSheafData.instIsIntegralSubschemeVanishingIdealClosureCarrierCarrierCommRingCatSingletonSet_solutions _root_.AlgebraicGeometry.Scheme.IdealSheafData.instIsReducedSubschemeVanishingIdeal_solutions _root_.AlgebraicGeometry.flat_fromSpecStalk _root_.DualNumber.localRing _root_.OAI.NumberTheory.EffectiveVojta.ManySortedModel.instCommRingZ _root_.OAI.NumberTheory.Transcendence.Deep.instPreservesLimitsOfShapeArrowLeftFunc_solutions _root_.OAI.NumberTheory.Transcendence.Deep.instPreservesLimitsOfShapeArrowRightFunc_solutions _root_.OAI.NumberTheory.Transcendence.GA.Piece.instCommRingDeg0 _root_.OAI.NumberTheory.Transcendence.GA.Piece.instMulDeg0
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

/-!
# Transports reducing to the identity

The transport calculus of `ABC.Effective.Fold.IdTrip` applies with
modulus `C.modulus a` and height allowance `e * C.rate a` at label `a`.
Conjugating a matrix by a matching permutation preserves its reduction
to the identity.
-/

section

namespace OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport

open OAI.NumberTheory.ABC Decoder Transport

variable {P : ProbeParameters} {ι κ : Type} [Fintype ι] [Fintype κ]

namespace IdentityTransport

variable {C : Setup P} {a : Label P} {x y z : ι → Mask P} {e e' : ℝ}

theorem reindex (t : IdentityTransport C a x y e) (f : κ ≃ ι) :
    IdentityTransport C a (x ∘ f) (y ∘ f) e :=
  ABC.Effective.Fold.IdTrip.reindex t f

end IdentityTransport
end OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport
end
end

section
-- module Solutions.OAIQ844VE.EffectiveVojta_Obstruction_CongruenceCorrection
attribute [-instance] _root_.AlgebraicGeometry.AffineSpace.instSmoothOverSchemeInferInstanceOverClass_solutions _root_.AlgebraicGeometry.IsSchemeTheoreticallyDominant.instToImage_solutions _root_.AlgebraicGeometry.Scheme.IdealSheafData.instIsIntegralSubschemeVanishingIdealClosureCarrierCarrierCommRingCatSingletonSet_solutions _root_.AlgebraicGeometry.Scheme.IdealSheafData.instIsReducedSubschemeVanishingIdeal_solutions _root_.AlgebraicGeometry.flat_fromSpecStalk _root_.DualNumber.localRing _root_.OAI.NumberTheory.ABC.Decoder.instFintypeAmbient _root_.OAI.NumberTheory.ABC.Decoder.instFintypeAperture _root_.OAI.NumberTheory.EffectiveVojta.ManySortedModel.Cost.instIsOrderedAddMonoid _root_.OAI.NumberTheory.EffectiveVojta.ManySortedModel.Cost.instSMulR _root_.OAI.NumberTheory.EffectiveVojta.ManySortedModel.instCommRingZ _root_.OAI.NumberTheory.Transcendence.Arith.FinPlace.instFintypeAbove _root_.OAI.NumberTheory.Transcendence.Arith.Place.instFintypeAbove _root_.OAI.NumberTheory.Transcendence.Arith.instFiniteSubtypePlaceEqOptionPrimesBase _root_.OAI.NumberTheory.Transcendence.Arith.instFintypePPlace _root_.OAI.NumberTheory.Transcendence.Deep.instPreservesLimitsOfShapeArrowLeftFunc_solutions _root_.OAI.NumberTheory.Transcendence.Deep.instPreservesLimitsOfShapeArrowRightFunc_solutions _root_.OAI.NumberTheory.Transcendence.GA.Piece.instCommRingDeg0 _root_.OAI.NumberTheory.Transcendence.GA.Piece.instMulDeg0 _root_.OAI.NumberTheory.Transcendence.GA.Piece.instNatCastDeg0 _root_.OAI.NumberTheory.Transcendence.GA.instSMulDeg0Piece _root_.OAI.NumberTheory.Transcendence.Tensor.Diagonal.Loom.instFiniteConfig _root_.OAI.NumberTheory.Transcendence.Tensor.Diagonal.Soup.instFiniteConfig _root_.OAI.NumberTheory.Transcendence.Tensor.Diagonal.instFiniteSigned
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

section

variable {M I J : Type} [Fintype I] [Fintype J] {e d : ℝ}

lemma match_mono {x y : I → M} (m : Match x y e) (he : e ≤ d) :
    Match x y d :=
  m.imp fun _ hi => hi.trans (mul_le_mul_of_nonneg_right he (Nat.cast_nonneg _))

lemma match_batch {x y : I × J → M}
    (m : ∀ j, Match (fun i => x (i, j)) (fun i => y (i, j)) e) :
    Match x y e := by
  choose π hπ using m
  let f := Equiv.prodCongrLeft π
  refine ⟨f, ?_⟩
  let E : {a // x a ≠ y (f a)} ≃ Σ j, {i // x (i, j) ≠ y (π j i, j)} :=
    ⟨fun ⟨⟨i, j⟩, hj⟩ => ⟨j, i, hj⟩, fun ⟨j, i, hj⟩ => ⟨(i, j), hj⟩,
     fun _ => rfl, fun _ => rfl⟩
  rw [Nat.card_congr E, Nat.card_sigma, Nat.cast_sum]
  refine (Finset.sum_le_sum (fun j _ => hπ j)).trans ?_
  rw [Finset.sum_const, nsmul_eq_mul, Finset.card_univ, Fintype.card_prod,
    Nat.cast_mul, mul_comm, mul_assoc]

end

/-! ## The padded list -/

end OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport
end
end


