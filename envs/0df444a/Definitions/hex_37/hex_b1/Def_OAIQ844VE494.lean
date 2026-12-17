-- Prove2me | Definitions.hex_37.hex_b1.Def_OAIQ844VE494
-- name    : OAIQ844VE494
-- status  : Definition
-- author  : @dbenbenn
-- created : 2026-12-17T02:44:57.741558+00:00
-- url     : https://prove2.me/theorems/37b11377-cb61-586d-b8c7-c587dab6c154
-- title:
--   Definitions bundle OAIQ844VE494 of the split of OpenAI, Vojta's conjecture and strong Bombieri-Lang
-- statement:
--   A definitions bundle of the split of OpenAI's proof of `OAI.NumberTheory.EffectiveVojta.Solvers.solve_correct`, `OAI.NumberTheory.EffectiveVojta.Solvers.prescribed_correct` and `OAI.NumberTheory.EffectiveVojta.Solvers.coverage`, carved from OpenAI's openai/math development (OpenAI, *Vojta's conjecture and strong Bombieri-Lang*, OpenAI Math Release, December 11, 2026, result family 383, [github.com/openai/math](https://github.com/openai/math) at commit 0a7d702, Apache License 2.0) and ported to Lean 4.33.1 and Mathlib 0df444a. The declarations and their proofs are OpenAI's.
--
--   **Contents.** It holds 351 declarations of OpenAI's Lean: 9 definitions and 342 theorems. The definitions and types are `OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.ec27420_3653_1_23`, `OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.ec27420_3653_1_24`, `OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.ec27420_3653_1_26`, `OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.ec27420_3653_1_29`, `OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.ec27420_3653_1_35`, `OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.ec27420_3653_1_36`, `OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.ec27420_3653_1_37`, `OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.ec27420_3653_1_42`, `OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.ec27420_3653_1_53`.
--
--   **Sources.** They come from these modules of lean/OAI/NumberTheory, in whole or in part: [`EffectiveVojta_Obstruction_HermiteCost`](https://github.com/openai/math/blob/0a7d702ba75db81ba09de7600adeefcd637588c1/lean/OAI/NumberTheory/EffectiveVojta/Obstruction/HermiteCost.lean), [`EffectiveVojta_Obstruction_PaddedPath`](https://github.com/openai/math/blob/0a7d702ba75db81ba09de7600adeefcd637588c1/lean/OAI/NumberTheory/EffectiveVojta/Obstruction/PaddedPath.lean).
--
--   **Imports.** It imports the bundles `OAIQ844VE486` and `OAIQ844VE487` of this split.
--
--   **Imported by** (directly, in this split): the bundles `OAIQ844VE496` and `OAIQ844VE501`.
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
import Definitions.hex_64.hex_30.Def_OAIQ844VE486
import Definitions.hex_75.hex_13.Def_OAIQ844VE487

section
-- module Solutions.OAIQ844VE.EffectiveVojta_Obstruction_HermiteCost
attribute [-instance] _root_.AlgebraicGeometry.AffineSpace.instSmoothOverSchemeInferInstanceOverClass_solutions _root_.AlgebraicGeometry.IsSchemeTheoreticallyDominant.instToImage_solutions _root_.AlgebraicGeometry.Scheme.IdealSheafData.instIsIntegralSubschemeVanishingIdealClosureCarrierCarrierCommRingCatSingletonSet_solutions _root_.AlgebraicGeometry.Scheme.IdealSheafData.instIsReducedSubschemeVanishingIdeal_solutions _root_.AlgebraicGeometry.flat_fromSpecStalk _root_.DualNumber.localRing _root_.OAI.NumberTheory.Transcendence.Deep.instPreservesLimitsOfShapeArrowLeftFunc_solutions _root_.OAI.NumberTheory.Transcendence.Deep.instPreservesLimitsOfShapeArrowRightFunc_solutions _root_.OAI.NumberTheory.Transcendence.GA.Piece.instMulDeg0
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

variable (hf : InterpolationScale P f) (hc : Count C f m ν)
include hf hc

omit hf hc in
theorem ec85815_4825_1_93 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters), And (@LT.lt.{0} Real Real.instLT (@OfNat.ofNat.{0} Real (nat_lit 0) (@Zero.toOfNat0.{0} Real Real.instZero)) (ec85815_4825_1_68 P) → @LT.lt.{0} Real Real.instLT (@OfNat.ofNat.{0} Real (nat_lit 0) (@Zero.toOfNat0.{0} Real Real.instZero)) (OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters.H P) → @LT.lt.{0} Real Real.instLT (@OfNat.ofNat.{0} Real (nat_lit 0) (@Zero.toOfNat0.{0} Real Real.instZero)) (@HMul.hMul.{0, 0, 0} Real Real Real (@instHMul.{0} Real Real.instMul) (ec85815_4825_1_68 P) (OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters.H P))) (And (@LT.lt.{0} Real Real.instLT (@OfNat.ofNat.{0} Real (nat_lit 0) (@Zero.toOfNat0.{0} Real Real.instZero)) (ec85815_4825_1_68 P) → @LT.lt.{0} Real Real.instLT (OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters.H P) (@OfNat.ofNat.{0} Real (nat_lit 0) (@Zero.toOfNat0.{0} Real Real.instZero)) → @LT.lt.{0} Real Real.instLT (@HMul.hMul.{0, 0, 0} Real Real Real (@instHMul.{0} Real Real.instMul) (ec85815_4825_1_68 P) (OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters.H P)) (@OfNat.ofNat.{0} Real (nat_lit 0) (@Zero.toOfNat0.{0} Real Real.instZero))) (And (@LT.lt.{0} Real Real.instLT (ec85815_4825_1_68 P) (@OfNat.ofNat.{0} Real (nat_lit 0) (@Zero.toOfNat0.{0} Real Real.instZero)) → @LT.lt.{0} Real Real.instLT (@OfNat.ofNat.{0} Real (nat_lit 0) (@Zero.toOfNat0.{0} Real Real.instZero)) (OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters.H P) → @LT.lt.{0} Real Real.instLT (@HMul.hMul.{0, 0, 0} Real Real Real (@instHMul.{0} Real Real.instMul) (ec85815_4825_1_68 P) (OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters.H P)) (@OfNat.ofNat.{0} Real (nat_lit 0) (@Zero.toOfNat0.{0} Real Real.instZero))) (And (@LT.lt.{0} Real Real.instLT (ec85815_4825_1_68 P) (@OfNat.ofNat.{0} Real (nat_lit 0) (@Zero.toOfNat0.{0} Real Real.instZero)) → @LT.lt.{0} Real Real.instLT (OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters.H P) (@OfNat.ofNat.{0} Real (nat_lit 0) (@Zero.toOfNat0.{0} Real Real.instZero)) → @LT.lt.{0} Real Real.instLT (@OfNat.ofNat.{0} Real (nat_lit 0) (@Zero.toOfNat0.{0} Real Real.instZero)) (@HMul.hMul.{0, 0, 0} Real Real Real (@instHMul.{0} Real Real.instMul) (ec85815_4825_1_68 P) (OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters.H P))) (And (@LE.le.{0} Real Real.instLE (@OfNat.ofNat.{0} Real (nat_lit 0) (@Zero.toOfNat0.{0} Real Real.instZero)) (ec85815_4825_1_68 P) → @LE.le.{0} Real Real.instLE (@OfNat.ofNat.{0} Real (nat_lit 0) (@Zero.toOfNat0.{0} Real Real.instZero)) (OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters.H P) → @LE.le.{0} Real Real.instLE (@OfNat.ofNat.{0} Real (nat_lit 0) (@Zero.toOfNat0.{0} Real Real.instZero)) (@HMul.hMul.{0, 0, 0} Real Real Real (@instHMul.{0} Real Real.instMul) (ec85815_4825_1_68 P) (OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters.H P))) (And (@LE.le.{0} Real Real.instLE (@OfNat.ofNat.{0} Real (nat_lit 0) (@Zero.toOfNat0.{0} Real Real.instZero)) (ec85815_4825_1_68 P) → @LE.le.{0} Real Real.instLE (OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters.H P) (@OfNat.ofNat.{0} Real (nat_lit 0) (@Zero.toOfNat0.{0} Real Real.instZero)) → @LE.le.{0} Real Real.instLE (@HMul.hMul.{0, 0, 0} Real Real Real (@instHMul.{0} Real Real.instMul) (ec85815_4825_1_68 P) (OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters.H P)) (@OfNat.ofNat.{0} Real (nat_lit 0) (@Zero.toOfNat0.{0} Real Real.instZero))) (And (@LE.le.{0} Real Real.instLE (ec85815_4825_1_68 P) (@OfNat.ofNat.{0} Real (nat_lit 0) (@Zero.toOfNat0.{0} Real Real.instZero)) → @LE.le.{0} Real Real.instLE (@OfNat.ofNat.{0} Real (nat_lit 0) (@Zero.toOfNat0.{0} Real Real.instZero)) (OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters.H P) → @LE.le.{0} Real Real.instLE (@HMul.hMul.{0, 0, 0} Real Real Real (@instHMul.{0} Real Real.instMul) (ec85815_4825_1_68 P) (OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters.H P)) (@OfNat.ofNat.{0} Real (nat_lit 0) (@Zero.toOfNat0.{0} Real Real.instZero))) (And (@LE.le.{0} Real Real.instLE (ec85815_4825_1_68 P) (@OfNat.ofNat.{0} Real (nat_lit 0) (@Zero.toOfNat0.{0} Real Real.instZero)) → @LE.le.{0} Real Real.instLE (OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters.H P) (@OfNat.ofNat.{0} Real (nat_lit 0) (@Zero.toOfNat0.{0} Real Real.instZero)) → @LE.le.{0} Real Real.instLE (@OfNat.ofNat.{0} Real (nat_lit 0) (@Zero.toOfNat0.{0} Real Real.instZero)) (@HMul.hMul.{0, 0, 0} Real Real Real (@instHMul.{0} Real Real.instMul) (ec85815_4825_1_68 P) (OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters.H P))) (And (@LE.le.{0} Real Real.instLE (@OfNat.ofNat.{0} Real (nat_lit 0) (@Zero.toOfNat0.{0} Real Real.instZero)) (ec85815_4825_1_68 P) → @LE.le.{0} Real Real.instLE (ec85815_4825_1_68 P) (@OfNat.ofNat.{0} Real (nat_lit 0) (@Zero.toOfNat0.{0} Real Real.instZero)) → @Eq.{1} Real (@HMul.hMul.{0, 0, 0} Real Real Real (@instHMul.{0} Real Real.instMul) (ec85815_4825_1_68 P) (OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters.H P)) (@OfNat.ofNat.{0} Real (nat_lit 0) (@Zero.toOfNat0.{0} Real Real.instZero))) (And (@LE.le.{0} Real Real.instLE (@OfNat.ofNat.{0} Real (nat_lit 0) (@Zero.toOfNat0.{0} Real Real.instZero)) (OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters.H P) → @LE.le.{0} Real Real.instLE (OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters.H P) (@OfNat.ofNat.{0} Real (nat_lit 0) (@Zero.toOfNat0.{0} Real Real.instZero)) → @Eq.{1} Real (@HMul.hMul.{0, 0, 0} Real Real Real (@instHMul.{0} Real Real.instMul) (ec85815_4825_1_68 P) (OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters.H P)) (@OfNat.ofNat.{0} Real (nat_lit 0) (@Zero.toOfNat0.{0} Real Real.instZero))) (And (@LT.lt.{0} Real Real.instLT (@OfNat.ofNat.{0} Real (nat_lit 0) (@Zero.toOfNat0.{0} Real Real.instZero)) (@HMul.hMul.{0, 0, 0} Real Real Real (@instHMul.{0} Real Real.instMul) (ec85815_4825_1_68 P) (OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters.H P)) → @Eq.{1} Real (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.false (@HMul.hMul.{0, 0, 0} Real Real Real (@instHMul.{0} Real Real.instMul) (ec85815_4825_1_68 P) (OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters.H P))) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.add (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.false (ec85815_4825_1_68 P)) (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.false (OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters.H P)))) (@LT.lt.{0} Real Real.instLT (@HMul.hMul.{0, 0, 0} Real Real Real (@instHMul.{0} Real Real.instMul) (ec85815_4825_1_68 P) (OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters.H P)) (@OfNat.ofNat.{0} Real (nat_lit 0) (@Zero.toOfNat0.{0} Real Real.instZero)) → @Eq.{1} Real (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.false (@HMul.hMul.{0, 0, 0} Real Real Real (@instHMul.{0} Real Real.instMul) (ec85815_4825_1_68 P) (OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters.H P))) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.add (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.false (ec85815_4825_1_68 P)) (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.false (OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters.H P)))))))))))))) :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Rules.mul_rules Bool.false (ec85815_4825_1_68 P) (OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters.H P)

end OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport
end
end

section
-- module Solutions.OAIQ844VE.EffectiveVojta_Obstruction_PaddedPath
attribute [-instance] _root_.AlgebraicGeometry.AffineSpace.instSmoothOverSchemeInferInstanceOverClass_solutions _root_.AlgebraicGeometry.IsSchemeTheoreticallyDominant.instToImage_solutions _root_.AlgebraicGeometry.Scheme.IdealSheafData.instIsIntegralSubschemeVanishingIdealClosureCarrierCarrierCommRingCatSingletonSet_solutions _root_.AlgebraicGeometry.Scheme.IdealSheafData.instIsReducedSubschemeVanishingIdeal_solutions _root_.AlgebraicGeometry.flat_fromSpecStalk _root_.DualNumber.localRing _root_.OAI.NumberTheory.ABC.Decoder.instFintypeAmbient _root_.OAI.NumberTheory.ABC.Decoder.instFintypeAperture _root_.OAI.NumberTheory.ABC.Scale.instNeZeroNatMstar _root_.OAI.NumberTheory.ABC.Scale.instNeZeroNatN _root_.OAI.NumberTheory.ABC.Scale.instNeZeroNatN_1 _root_.OAI.NumberTheory.EffectiveVojta.ManySortedModel.instCommRingZ _root_.OAI.NumberTheory.EffectiveVojta.ManySortedModel.instCommSemiringN _root_.OAI.NumberTheory.Transcendence.Arith.FinPlace.instFintypeAbove _root_.OAI.NumberTheory.Transcendence.Arith.Place.instFintypeAbove _root_.OAI.NumberTheory.Transcendence.Arith.instFintypePPlace _root_.OAI.NumberTheory.Transcendence.Deep.instPreservesLimitsOfShapeArrowLeftFunc_solutions _root_.OAI.NumberTheory.Transcendence.Deep.instPreservesLimitsOfShapeArrowRightFunc_solutions _root_.OAI.NumberTheory.Transcendence.GA.Piece.instCommRingDeg0 _root_.OAI.NumberTheory.Transcendence.GA.Piece.instIntCastDeg0 _root_.OAI.NumberTheory.Transcendence.GA.Piece.instMulDeg0 _root_.OAI.NumberTheory.Transcendence.GA.Piece.instNatCastDeg0 _root_.OAI.NumberTheory.Transcendence.GA.Piece.instOneDeg0 _root_.OAI.NumberTheory.Transcendence.GA.Piece.instPowDeg0Nat _root_.OAI.NumberTheory.Transcendence.PrelogSh.instPowOverNat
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
theorem ec27420_2864_1_734 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 4531024) ec27420_2864_1_78 (ec27420_2864_1_520 P) ec27420_2864_1_27 ec27420_2864_1_175 :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) ↦ ec27420_2864_1_563 P ec27420_2864_1_27 (ec27420_2864_1_284 P) ec27420_2864_1_175 (ec27420_2864_1_704 P)

omit hy in
theorem ec27420_2864_1_735 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 10725960) ec27420_2864_1_122 (ec27420_2864_1_629 P) ec27420_2864_1_73 ec27420_2864_1_525 :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) ↦ ec27420_2864_1_654 P ec27420_2864_1_73 (ec27420_2864_1_284 P) ec27420_2864_1_525 (ec27420_2864_1_650 P)

omit hy in
theorem ec27420_2864_1_740 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 16124) ec27420_2864_1_76 (ec27420_2864_1_551 P) ec27420_2864_1_14 ec27420_2864_1_179 :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) ↦ ec27420_2864_1_585 P ec27420_2864_1_14 ec27420_2864_1_324 ec27420_2864_1_179 (ec27420_2864_1_714 P)

omit hy in
theorem ec27420_2864_1_750 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 128) ec27420_2864_1_204 (ec27420_2864_1_745 P) ec27420_2864_1_204 (ec27420_2864_1_745 P) :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.full (nat_lit 128) ec27420_2864_1_204 (ec27420_2864_1_745 P)

omit hy in
theorem ec27420_2864_1_752 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (d : Nat) (x : Real) (t : OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 128) d), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 128) ec27420_2864_1_204 (ec27420_2864_1_745 P) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 128) d) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 128) d x t) → @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 128) ec27420_2864_1_204 (ec27420_2864_1_745 P) d t :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.tail (nat_lit 128) ec27420_2864_1_204 (ec27420_2864_1_745 P)

omit hy in
theorem ec27420_2864_1_753 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (d : Nat) (x : Real) (t : OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 128) d), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 128) ec27420_2864_1_204 (ec27420_2864_1_745 P) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 128) d) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 128) d x t) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 128) ec27420_2864_1_204 (ec27420_2864_1_745 P)) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg x) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.neg ec27420_2864_1_204 d) :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.atomM (nat_lit 128) ec27420_2864_1_204 (ec27420_2864_1_745 P)

omit hy in
theorem ec27420_2864_1_754 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (d : Nat) (x : Real) (t : OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 128) d), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 128) ec27420_2864_1_204 (ec27420_2864_1_745 P) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 128) d) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 128) d x t) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 128) ec27420_2864_1_204 (ec27420_2864_1_745 P)) x (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.pos ec27420_2864_1_204 d) :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.atomP (nat_lit 128) ec27420_2864_1_204 (ec27420_2864_1_745 P)

omit hy in
theorem ec27420_2864_1_755 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (x y : Real) (k l : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec27420_2864_1_751 P) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg x) k → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec27420_2864_1_751 P) y l → @LT.lt.{0} Real Real.instLT x y → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec27420_2864_1_751 P) (Nat.add k l) Bool.true :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.ofLT (ec27420_2864_1_751 P)

omit hy in
theorem ec27420_2864_1_756 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (x y : Real) (k l : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec27420_2864_1_751 P) x k → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec27420_2864_1_751 P) y l → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec27420_2864_1_751 P) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.add x y) (Nat.add k l) :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.addP (ec27420_2864_1_751 P)

omit hy in
theorem ec27420_2864_1_757 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (k l : Nat) (s t : Bool), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec27420_2864_1_751 P) k s → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec27420_2864_1_751 P) l t → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec27420_2864_1_751 P) (Nat.add k l) (Bool.or s t) :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.sum (ec27420_2864_1_751 P)

omit hy in
theorem ec27420_2864_1_758 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (x y : Real) (k l : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec27420_2864_1_751 P) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg x) k → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec27420_2864_1_751 P) y l → @Eq.{1} Real x y → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec27420_2864_1_751 P) (Nat.add k l) Bool.false :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.ofEq (ec27420_2864_1_751 P)

omit hy in
theorem ec27420_2864_1_759 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (k : Nat) (s : Bool) (n : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec27420_2864_1_751 P) k s → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec27420_2864_1_751 P) (Nat.mul (Nat.succ n) k) s :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.mul (ec27420_2864_1_751 P)

omit hy in
theorem ec27420_2864_1_760 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (x : Real) (k n : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec27420_2864_1_751 P) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg x) k → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec27420_2864_1_751 P) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale n x)) (Nat.mul n k) :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.scaleM (ec27420_2864_1_751 P)

omit hy in
theorem ec27420_2864_1_767 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 29514790517935282666600) ec27420_2864_1_296 (ec27420_2864_1_763 P) ec27420_2864_1_296 (ec27420_2864_1_763 P) :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.full (nat_lit 29514790517935282666600) ec27420_2864_1_296 (ec27420_2864_1_763 P)

omit hy in
theorem ec27420_2864_1_768 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (d : Nat) (x : Real) (t : OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 18446744073709551695800) d), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 18446744073709551695800) ec27420_2864_1_301 (ec27420_2864_1_764 P) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 18446744073709551695800) d) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 18446744073709551695800) d x t) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 18446744073709551695800) ec27420_2864_1_301 (ec27420_2864_1_764 P)) x (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.pos ec27420_2864_1_301 d) :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.atomP (nat_lit 18446744073709551695800) ec27420_2864_1_301 (ec27420_2864_1_764 P)

omit hy in
theorem ec27420_2864_1_769 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (d : Nat) (x : Real) (t : OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 18446744073709551695800) d), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 18446744073709551695800) ec27420_2864_1_301 (ec27420_2864_1_764 P) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 18446744073709551695800) d) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 18446744073709551695800) d x t) → @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 18446744073709551695800) ec27420_2864_1_301 (ec27420_2864_1_764 P) d t :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.tail (nat_lit 18446744073709551695800) ec27420_2864_1_301 (ec27420_2864_1_764 P)

omit hy in
theorem ec27420_2864_1_770 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (d : Nat) (x : Real) (t : OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 29514790517935282666600) d), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 29514790517935282666600) ec27420_2864_1_296 (ec27420_2864_1_763 P) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 29514790517935282666600) d) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 29514790517935282666600) d x t) → @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 29514790517935282666600) ec27420_2864_1_296 (ec27420_2864_1_763 P) d t :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.tail (nat_lit 29514790517935282666600) ec27420_2864_1_296 (ec27420_2864_1_763 P)

omit hy in
theorem ec27420_2864_1_772 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (d : Nat) (x : Real) (t : OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 18446744073709551695800) d), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 18446744073709551695800) ec27420_2864_1_301 (ec27420_2864_1_764 P) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 18446744073709551695800) d) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 18446744073709551695800) d x t) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 18446744073709551695800) ec27420_2864_1_301 (ec27420_2864_1_764 P)) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg x) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.neg ec27420_2864_1_301 d) :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.atomM (nat_lit 18446744073709551695800) ec27420_2864_1_301 (ec27420_2864_1_764 P)

omit hy in
theorem ec27420_2864_1_773 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 18446744073709551695800) ec27420_2864_1_301 (ec27420_2864_1_764 P) ec27420_2864_1_301 (ec27420_2864_1_764 P) :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.full (nat_lit 18446744073709551695800) ec27420_2864_1_301 (ec27420_2864_1_764 P)

omit hy in
theorem ec27420_2864_1_774 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (d : Nat) (x : Real) (t : OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 29514790517935282666600) d), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 29514790517935282666600) ec27420_2864_1_296 (ec27420_2864_1_763 P) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 29514790517935282666600) d) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 29514790517935282666600) d x t) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 29514790517935282666600) ec27420_2864_1_296 (ec27420_2864_1_763 P)) x (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.pos ec27420_2864_1_296 d) :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.atomP (nat_lit 29514790517935282666600) ec27420_2864_1_296 (ec27420_2864_1_763 P)

omit hy in
theorem ec27420_2864_1_775 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (d : Nat) (x : Real) (t : OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 29514790517935282666600) d), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 29514790517935282666600) ec27420_2864_1_296 (ec27420_2864_1_763 P) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 29514790517935282666600) d) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 29514790517935282666600) d x t) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 29514790517935282666600) ec27420_2864_1_296 (ec27420_2864_1_763 P)) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg x) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.neg ec27420_2864_1_296 d) :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.atomM (nat_lit 29514790517935282666600) ec27420_2864_1_296 (ec27420_2864_1_763 P)

omit hy in
theorem ec27420_2864_1_776 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (x y : Real) (k l : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec27420_2864_1_771 P) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg x) k → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec27420_2864_1_771 P) y l → @Eq.{1} Real x y → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec27420_2864_1_771 P) (Nat.add k l) Bool.false :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.ofEq (ec27420_2864_1_771 P)

omit hy in
theorem ec27420_2864_1_777 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (k : Nat) (s : Bool) (n : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec27420_2864_1_766 P) k s → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec27420_2864_1_766 P) (Nat.mul (Nat.succ n) k) s :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.mul (ec27420_2864_1_766 P)

omit hy in
theorem ec27420_2864_1_778 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (k : Nat) (s : Bool) (n : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec27420_2864_1_771 P) k s → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec27420_2864_1_771 P) (Nat.mul (Nat.succ n) k) s :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.mul (ec27420_2864_1_771 P)

omit hy in
theorem ec27420_2864_1_779 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (x y : Real) (k l : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec27420_2864_1_766 P) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg x) k → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec27420_2864_1_766 P) y l → @LT.lt.{0} Real Real.instLT x y → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec27420_2864_1_766 P) (Nat.add k l) Bool.true :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.ofLT (ec27420_2864_1_766 P)

omit hy in
theorem ec27420_2864_1_780 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (x : Real) (k n : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec27420_2864_1_766 P) x k → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec27420_2864_1_766 P) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale n x) (Nat.mul n k) :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.scaleP (ec27420_2864_1_766 P)

omit hy in
theorem ec27420_2864_1_781 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (x y : Real) (k l : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec27420_2864_1_771 P) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg x) k → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec27420_2864_1_771 P) y l → @Eq.{1} Real y x → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec27420_2864_1_771 P) (Nat.add k l) Bool.false :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.ofEqRev (ec27420_2864_1_771 P)

omit hy in
theorem ec27420_2864_1_782 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (x y : Real) (k l : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec27420_2864_1_766 P) x k → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec27420_2864_1_766 P) y l → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec27420_2864_1_766 P) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.add x y) (Nat.add k l) :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.addP (ec27420_2864_1_766 P)

omit hy in
theorem ec27420_2864_1_783 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (k l : Nat) (s t : Bool), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec27420_2864_1_766 P) k s → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec27420_2864_1_766 P) l t → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec27420_2864_1_766 P) (Nat.add k l) (Bool.or s t) :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.sum (ec27420_2864_1_766 P)

omit hy in
theorem ec27420_2864_1_784 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (x : Real) (k n : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec27420_2864_1_771 P) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg x) k → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec27420_2864_1_771 P) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale n x)) (Nat.mul n k) :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.scaleM (ec27420_2864_1_771 P)

omit hy in
theorem ec27420_2864_1_785 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (x y : Real) (k l : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec27420_2864_1_771 P) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg x) k → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec27420_2864_1_771 P) y l → @LT.lt.{0} Real Real.instLT x y → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec27420_2864_1_771 P) (Nat.add k l) Bool.true :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.ofLT (ec27420_2864_1_771 P)

omit hy in
theorem ec27420_2864_1_786 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (x y : Real) (k l : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec27420_2864_1_766 P) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg x) k → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec27420_2864_1_766 P) y l → @Eq.{1} Real y x → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec27420_2864_1_766 P) (Nat.add k l) Bool.false :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.ofEqRev (ec27420_2864_1_766 P)

omit hy in
theorem ec27420_2864_1_787 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (x : Real) (k n : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec27420_2864_1_771 P) x k → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec27420_2864_1_771 P) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale n x) (Nat.mul n k) :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.scaleP (ec27420_2864_1_771 P)

omit hy in
theorem ec27420_2864_1_788 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (x y : Real) (k l : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec27420_2864_1_771 P) x k → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec27420_2864_1_771 P) y l → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec27420_2864_1_771 P) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.add x y) (Nat.add k l) :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.addP (ec27420_2864_1_771 P)

omit hy in
theorem ec27420_2864_1_789 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (x y : Real) (k l : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec27420_2864_1_766 P) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg x) k → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec27420_2864_1_766 P) y l → @Eq.{1} Real x y → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec27420_2864_1_766 P) (Nat.add k l) Bool.false :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.ofEq (ec27420_2864_1_766 P)

omit hy in
theorem ec27420_2864_1_790 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (k l : Nat) (s t : Bool), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec27420_2864_1_771 P) k s → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec27420_2864_1_771 P) l t → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec27420_2864_1_771 P) (Nat.add k l) (Bool.or s t) :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.sum (ec27420_2864_1_771 P)

omit hy in
theorem ec27420_2864_1_791 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (x : Real) (k n : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec27420_2864_1_766 P) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg x) k → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec27420_2864_1_766 P) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale n x)) (Nat.mul n k) :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.scaleM (ec27420_2864_1_766 P)

omit hy in
theorem ec27420_2864_1_792 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 10725960) ec27420_2864_1_122 (ec27420_2864_1_629 P) ec27420_2864_1_42 ec27420_2864_1_303 :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) ↦ ec27420_2864_1_654 P ec27420_2864_1_42 ec27420_2864_1_277 ec27420_2864_1_303 (ec27420_2864_1_735 P)

omit hy in
theorem ec27420_2864_1_798 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (d : Nat) (x : Real) (t : OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 13944233973689191777979191001088) d), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 13944233973689191777979191001088) ec27420_2864_1_332 (ec27420_2864_1_795 P) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 13944233973689191777979191001088) d) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 13944233973689191777979191001088) d x t) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 13944233973689191777979191001088) ec27420_2864_1_332 (ec27420_2864_1_795 P)) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg x) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.neg ec27420_2864_1_332 d) :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.atomM (nat_lit 13944233973689191777979191001088) ec27420_2864_1_332 (ec27420_2864_1_795 P)

omit hy in
theorem ec27420_2864_1_799 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 13944233973689191777979191001088) ec27420_2864_1_332 (ec27420_2864_1_795 P) ec27420_2864_1_332 (ec27420_2864_1_795 P) :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.full (nat_lit 13944233973689191777979191001088) ec27420_2864_1_332 (ec27420_2864_1_795 P)

omit hy in
theorem ec27420_2864_1_800 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (d : Nat) (x : Real) (t : OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 13944233973689191777979191001088) d), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 13944233973689191777979191001088) ec27420_2864_1_332 (ec27420_2864_1_795 P) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 13944233973689191777979191001088) d) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 13944233973689191777979191001088) d x t) → @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 13944233973689191777979191001088) ec27420_2864_1_332 (ec27420_2864_1_795 P) d t :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.tail (nat_lit 13944233973689191777979191001088) ec27420_2864_1_332 (ec27420_2864_1_795 P)

omit hy in
theorem ec27420_2864_1_801 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (d : Nat) (x : Real) (t : OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 13944233973689191777979191001088) d), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 13944233973689191777979191001088) ec27420_2864_1_332 (ec27420_2864_1_795 P) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 13944233973689191777979191001088) d) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 13944233973689191777979191001088) d x t) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 13944233973689191777979191001088) ec27420_2864_1_332 (ec27420_2864_1_795 P)) x (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.pos ec27420_2864_1_332 d) :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.atomP (nat_lit 13944233973689191777979191001088) ec27420_2864_1_332 (ec27420_2864_1_795 P)

omit hy in
theorem ec27420_2864_1_802 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (x : Real) (k n : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec27420_2864_1_797 P) x k → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec27420_2864_1_797 P) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale n x) (Nat.mul n k) :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.scaleP (ec27420_2864_1_797 P)

omit hy in
theorem ec27420_2864_1_803 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (k l : Nat) (s t : Bool), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec27420_2864_1_797 P) k s → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec27420_2864_1_797 P) l t → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec27420_2864_1_797 P) (Nat.add k l) (Bool.or s t) :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.sum (ec27420_2864_1_797 P)

omit hy in
theorem ec27420_2864_1_804 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (k : Nat) (s : Bool) (n : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec27420_2864_1_797 P) k s → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec27420_2864_1_797 P) (Nat.mul (Nat.succ n) k) s :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.mul (ec27420_2864_1_797 P)

omit hy in
theorem ec27420_2864_1_805 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (x y : Real) (k l : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec27420_2864_1_797 P) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg x) k → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec27420_2864_1_797 P) y l → @Eq.{1} Real y x → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec27420_2864_1_797 P) (Nat.add k l) Bool.false :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.ofEqRev (ec27420_2864_1_797 P)

omit hy in
theorem ec27420_2864_1_806 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (x y : Real) (k l : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec27420_2864_1_797 P) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg x) k → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec27420_2864_1_797 P) y l → @LT.lt.{0} Real Real.instLT x y → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec27420_2864_1_797 P) (Nat.add k l) Bool.true :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.ofLT (ec27420_2864_1_797 P)

omit hy in
theorem ec27420_2864_1_807 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (x y : Real) (k l : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec27420_2864_1_797 P) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg x) k → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec27420_2864_1_797 P) y l → @LE.le.{0} Real Real.instLE x y → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec27420_2864_1_797 P) (Nat.add k l) Bool.false :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.ofLE (ec27420_2864_1_797 P)

omit hy in
theorem ec27420_2864_1_808 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (x y : Real) (k l : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec27420_2864_1_797 P) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg x) k → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec27420_2864_1_797 P) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg y) l → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec27420_2864_1_797 P) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.add x y)) (Nat.add k l) :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.addM (ec27420_2864_1_797 P)

omit hy in
theorem ec27420_2864_1_809 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (x : Real) (k n : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec27420_2864_1_797 P) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg x) k → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec27420_2864_1_797 P) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale n x)) (Nat.mul n k) :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.scaleM (ec27420_2864_1_797 P)

omit hy in
theorem ec27420_2864_1_810 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (n : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec27420_2864_1_797 P) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg ec27420_2864_1_62) ec27420_2864_1_349 → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec27420_2864_1_797 P) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale n ec27420_2864_1_62)) (Nat.mul n ec27420_2864_1_349) :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) ↦ ec27420_2864_1_809 P ec27420_2864_1_62 ec27420_2864_1_349

omit hy in
theorem ec27420_2864_1_811 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 10725960) ec27420_2864_1_122 (ec27420_2864_1_629 P) ec27420_2864_1_7 ec27420_2864_1_157 :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) ↦ ec27420_2864_1_654 P ec27420_2864_1_7 ec27420_2864_1_97 ec27420_2864_1_157 (ec27420_2864_1_792 P)

omit hy in
theorem ec27420_2864_1_813 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 10725960) ec27420_2864_1_122 (ec27420_2864_1_629 P)) ec27420_2864_1_62 (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.pos ec27420_2864_1_122 (nat_lit 1)) :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) ↦ ec27420_2864_1_653 P (nat_lit 1) ec27420_2864_1_62 (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.nil (nat_lit 10725960)) (ec27420_2864_1_811 P)

omit hy in
theorem ec27420_2864_1_815 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 128) ec27420_2864_1_204 (ec27420_2864_1_745 P) ec27420_2864_1_178 (ec27420_2864_1_722 P) :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) ↦ ec27420_2864_1_752 P ec27420_2864_1_178 (ec27420_2864_1_668 P) (ec27420_2864_1_722 P) (ec27420_2864_1_750 P)

omit hy in
theorem ec27420_2864_1_816 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 18446744073709551695800) ec27420_2864_1_301 (ec27420_2864_1_764 P) ec27420_2864_1_281 (ec27420_2864_1_749 P) :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) ↦ ec27420_2864_1_769 P ec27420_2864_1_281 (ec27420_2864_1_381 P) (ec27420_2864_1_749 P) (ec27420_2864_1_773 P)

omit hy in
theorem ec27420_2864_1_817 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 29514790517935282666600) ec27420_2864_1_296 (ec27420_2864_1_763 P) ec27420_2864_1_275 (ec27420_2864_1_748 P) :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) ↦ ec27420_2864_1_770 P ec27420_2864_1_275 (ec27420_2864_1_406 P) (ec27420_2864_1_748 P) (ec27420_2864_1_767 P)

omit hy in
theorem ec27420_2864_1_818 :
    @LT.lt.{0} Real Real.instLT OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.zero ec27420_2864_1_310 :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.concludeLT (nat_lit 4000004) ec27420_2864_1_41 ec27420_2864_1_461 (Nat.add ec27420_2864_1_189 ec27420_2864_1_259) OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.zero ec27420_2864_1_310 (nat_lit 0) (ec27420_2864_1_65 ec27420_2864_1_3) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.zeroP ec27420_2864_1_516) (ec27420_2864_1_511 ec27420_2864_1_3 ec27420_2864_1_310 ec27420_2864_1_180 ec27420_2864_1_515) (nat_lit 0) (@Eq.refl.{1} Bool Bool.true) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.sum ec27420_2864_1_516 ec27420_2864_1_189 ec27420_2864_1_259 Bool.true Bool.false (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.mul ec27420_2864_1_516 ec27420_2864_1_140 Bool.true (nat_lit 999999) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.ofLT ec27420_2864_1_516 OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.zero ec27420_2864_1_62 (nat_lit 0) ec27420_2864_1_84 (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.zeroM ec27420_2864_1_516) (ec27420_2864_1_514 (nat_lit 1) ec27420_2864_1_62 (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.nil (nat_lit 4000004)) ec27420_2864_1_689) OAI.NumberTheory.Transcendence.Arith.Scl.Rules.one_rule)) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.ofEqRev ec27420_2864_1_516 (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale (nat_lit 1000000) ec27420_2864_1_62) ec27420_2864_1_310 ec27420_2864_1_130 ec27420_2864_1_145 (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.scaleM ec27420_2864_1_516 ec27420_2864_1_62 ec27420_2864_1_92 (nat_lit 1000000) (ec27420_2864_1_511 (nat_lit 1) ec27420_2864_1_62 (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.nil (nat_lit 4000004)) ec27420_2864_1_689)) (ec27420_2864_1_514 ec27420_2864_1_3 ec27420_2864_1_310 ec27420_2864_1_180 ec27420_2864_1_515) (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.Scale.linear ec27420_2864_1_310 ec27420_2864_1_62 Bool.false (nat_lit 1000000) (nat_lit 0) ec27420_2864_1_300)))

omit hy in
theorem ec27420_2864_1_819 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters), @LT.lt.{0} Real Real.instLT OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.zero (ec27420_2864_1_60 P) :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.chainSW OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.zero ec27420_2864_1_310 (ec27420_2864_1_60 P) ec27420_2864_1_818 (ec27420_2864_1_336 P)

omit hy in
theorem ec27420_2864_1_820 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters), @LE.le.{0} Real Real.instLE (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.false (ec27420_2864_1_60 P)) (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.false (ec27420_2864_1_4 P)) :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.liftLe Bool.false (ec27420_2864_1_60 P) (ec27420_2864_1_4 P) (ec27420_2864_1_2 P) (ec27420_2864_1_819 P)

omit hy in
theorem ec27420_2864_1_821 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 13944233973689191777979191001088) ec27420_2864_1_332 (ec27420_2864_1_795 P) ec27420_2864_1_318 (ec27420_2864_1_765 P) :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) ↦ ec27420_2864_1_800 P ec27420_2864_1_318 (ec27420_2864_1_406 P) (ec27420_2864_1_765 P) (ec27420_2864_1_799 P)

omit hy in
theorem ec27420_2864_1_822 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 128) ec27420_2864_1_204 (ec27420_2864_1_745 P)) (ec27420_2864_1_363 P) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.pos ec27420_2864_1_204 ec27420_2864_1_129) :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) ↦ ec27420_2864_1_754 P ec27420_2864_1_129 (ec27420_2864_1_363 P) (ec27420_2864_1_703 P) (ec27420_2864_1_815 P)

omit hy in
theorem ec27420_2864_1_823 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 128) ec27420_2864_1_204 (ec27420_2864_1_745 P) ec27420_2864_1_129 (ec27420_2864_1_703 P) :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) ↦ ec27420_2864_1_752 P ec27420_2864_1_129 (ec27420_2864_1_363 P) (ec27420_2864_1_703 P) (ec27420_2864_1_815 P)

omit hy in
theorem ec27420_2864_1_824 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 29514790517935282666600) ec27420_2864_1_296 (ec27420_2864_1_763 P) ec27420_2864_1_264 (ec27420_2864_1_733 P) :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) ↦ ec27420_2864_1_770 P ec27420_2864_1_264 (ec27420_2864_1_475 P) (ec27420_2864_1_733 P) (ec27420_2864_1_817 P)

omit hy in
theorem ec27420_2864_1_825 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 18446744073709551695800) ec27420_2864_1_301 (ec27420_2864_1_764 P) ec27420_2864_1_258 (ec27420_2864_1_736 P) :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) ↦ ec27420_2864_1_769 P ec27420_2864_1_258 (ec27420_2864_1_404 P) (ec27420_2864_1_736 P) (ec27420_2864_1_816 P)

omit hy in
theorem ec27420_2864_1_826 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 128) ec27420_2864_1_204 (ec27420_2864_1_745 P) ec27420_2864_1_88 (ec27420_2864_1_675 P) :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) ↦ ec27420_2864_1_752 P ec27420_2864_1_88 (ec27420_2864_1_453 P) (ec27420_2864_1_675 P) (ec27420_2864_1_823 P)

omit hy in
theorem ec27420_2864_1_827 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 128) ec27420_2864_1_204 (ec27420_2864_1_745 P)) (ec27420_2864_1_453 P) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.pos ec27420_2864_1_204 ec27420_2864_1_88) :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) ↦ ec27420_2864_1_754 P ec27420_2864_1_88 (ec27420_2864_1_453 P) (ec27420_2864_1_675 P) (ec27420_2864_1_823 P)

omit hy in
theorem ec27420_2864_1_828 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 13944233973689191777979191001088) ec27420_2864_1_332 (ec27420_2864_1_795 P) ec27420_2864_1_297 (ec27420_2864_1_746 P) :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) ↦ ec27420_2864_1_800 P ec27420_2864_1_297 (ec27420_2864_1_475 P) (ec27420_2864_1_746 P) (ec27420_2864_1_821 P)

omit hy in
theorem ec27420_2864_1_829 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 128) ec27420_2864_1_204 (ec27420_2864_1_745 P) ec27420_2864_1_43 (ec27420_2864_1_599 P) :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) ↦ ec27420_2864_1_752 P ec27420_2864_1_43 (ec27420_2864_1_466 P) (ec27420_2864_1_599 P) (ec27420_2864_1_826 P)

omit hy in
theorem ec27420_2864_1_830 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 29514790517935282666600) ec27420_2864_1_296 (ec27420_2864_1_763 P) ec27420_2864_1_247 (ec27420_2864_1_729 P) :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) ↦ ec27420_2864_1_770 P ec27420_2864_1_247 (OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters.X P) (ec27420_2864_1_729 P) (ec27420_2864_1_824 P)

omit hy in
theorem ec27420_2864_1_831 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 29514790517935282666600) ec27420_2864_1_296 (ec27420_2864_1_763 P)) (OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters.X P) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.pos ec27420_2864_1_296 ec27420_2864_1_247) :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) ↦ ec27420_2864_1_774 P ec27420_2864_1_247 (OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters.X P) (ec27420_2864_1_729 P) (ec27420_2864_1_824 P)

omit hy in
theorem ec27420_2864_1_832 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 18446744073709551695800) ec27420_2864_1_301 (ec27420_2864_1_764 P) ec27420_2864_1_245 (ec27420_2864_1_723 P) :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) ↦ ec27420_2864_1_769 P ec27420_2864_1_245 (ec27420_2864_1_468 P) (ec27420_2864_1_723 P) (ec27420_2864_1_825 P)

omit hy in
theorem ec27420_2864_1_833 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 128) ec27420_2864_1_204 (ec27420_2864_1_745 P) ec27420_2864_1_28 (ec27420_2864_1_146 P) :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) ↦ ec27420_2864_1_752 P ec27420_2864_1_28 (ec27420_2864_1_528 P) (ec27420_2864_1_146 P) (ec27420_2864_1_829 P)

omit hy in
theorem ec27420_2864_1_834 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 13944233973689191777979191001088) ec27420_2864_1_332 (ec27420_2864_1_795 P) ec27420_2864_1_282 (ec27420_2864_1_741 P) :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) ↦ ec27420_2864_1_800 P ec27420_2864_1_282 (ec27420_2864_1_37 P) (ec27420_2864_1_741 P) (ec27420_2864_1_828 P)

omit hy in
theorem ec27420_2864_1_835 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 18446744073709551695800) ec27420_2864_1_301 (ec27420_2864_1_764 P)) (OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters.X P) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.pos ec27420_2864_1_301 ec27420_2864_1_223) :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) ↦ ec27420_2864_1_768 P ec27420_2864_1_223 (OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters.X P) (ec27420_2864_1_717 P) (ec27420_2864_1_832 P)

omit hy in
theorem ec27420_2864_1_836 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 18446744073709551695800) ec27420_2864_1_301 (ec27420_2864_1_764 P) ec27420_2864_1_223 (ec27420_2864_1_717 P) :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) ↦ ec27420_2864_1_769 P ec27420_2864_1_223 (OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters.X P) (ec27420_2864_1_717 P) (ec27420_2864_1_832 P)

omit hy in
theorem ec27420_2864_1_837 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 29514790517935282666600) ec27420_2864_1_296 (ec27420_2864_1_763 P) ec27420_2864_1_235 (ec27420_2864_1_721 P) :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) ↦ ec27420_2864_1_770 P ec27420_2864_1_235 (ec27420_2864_1_269 P) (ec27420_2864_1_721 P) (ec27420_2864_1_830 P)

omit hy in
theorem ec27420_2864_1_838 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 18446744073709551695800) ec27420_2864_1_301 (ec27420_2864_1_764 P) ec27420_2864_1_202 (ec27420_2864_1_698 P) :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) ↦ ec27420_2864_1_769 P ec27420_2864_1_202 (ec27420_2864_1_269 P) (ec27420_2864_1_698 P) (ec27420_2864_1_836 P)

omit hy in
theorem ec27420_2864_1_839 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 29514790517935282666600) ec27420_2864_1_296 (ec27420_2864_1_763 P) ec27420_2864_1_209 (ec27420_2864_1_705 P) :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) ↦ ec27420_2864_1_770 P ec27420_2864_1_209 (ec27420_2864_1_268 P) (ec27420_2864_1_705 P) (ec27420_2864_1_837 P)

omit hy in
theorem ec27420_2864_1_840 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 13944233973689191777979191001088) ec27420_2864_1_332 (ec27420_2864_1_795 P) ec27420_2864_1_260 (ec27420_2864_1_731 P) :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) ↦ ec27420_2864_1_800 P ec27420_2864_1_260 (ec27420_2864_1_340 P) (ec27420_2864_1_731 P) (ec27420_2864_1_834 P)

omit hy in
theorem ec27420_2864_1_841 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 18446744073709551695800) ec27420_2864_1_301 (ec27420_2864_1_764 P) ec27420_2864_1_172 (ec27420_2864_1_682 P) :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) ↦ ec27420_2864_1_769 P ec27420_2864_1_172 (ec27420_2864_1_268 P) (ec27420_2864_1_682 P) (ec27420_2864_1_838 P)

omit hy in
theorem ec27420_2864_1_842 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 29514790517935282666600) ec27420_2864_1_296 (ec27420_2864_1_763 P) ec27420_2864_1_163 (ec27420_2864_1_694 P) :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) ↦ ec27420_2864_1_770 P ec27420_2864_1_163 (ec27420_2864_1_37 P) (ec27420_2864_1_694 P) (ec27420_2864_1_839 P)

omit hy in
theorem ec27420_2864_1_843 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 13944233973689191777979191001088) ec27420_2864_1_332 (ec27420_2864_1_795 P) ec27420_2864_1_243 (ec27420_2864_1_718 P) :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) ↦ ec27420_2864_1_800 P ec27420_2864_1_243 (ec27420_2864_1_375 P) (ec27420_2864_1_718 P) (ec27420_2864_1_840 P)

omit hy in
theorem ec27420_2864_1_844 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 18446744073709551695800) ec27420_2864_1_301 (ec27420_2864_1_764 P) ec27420_2864_1_123 (ec27420_2864_1_670 P) :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) ↦ ec27420_2864_1_769 P ec27420_2864_1_123 (ec27420_2864_1_37 P) (ec27420_2864_1_670 P) (ec27420_2864_1_841 P)

omit hy in
theorem ec27420_2864_1_845 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 29514790517935282666600) ec27420_2864_1_296 (ec27420_2864_1_763 P) ec27420_2864_1_141 (ec27420_2864_1_676 P) :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) ↦ ec27420_2864_1_770 P ec27420_2864_1_141 ec27420_2864_1_277 (ec27420_2864_1_676 P) (ec27420_2864_1_842 P)

omit hy in
theorem ec27420_2864_1_846 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 13944233973689191777979191001088) ec27420_2864_1_332 (ec27420_2864_1_795 P) ec27420_2864_1_231 (ec27420_2864_1_707 P) :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) ↦ ec27420_2864_1_800 P ec27420_2864_1_231 (ec27420_2864_1_59 P) (ec27420_2864_1_707 P) (ec27420_2864_1_843 P)

omit hy in
theorem ec27420_2864_1_847 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 18446744073709551695800) ec27420_2864_1_301 (ec27420_2864_1_764 P) ec27420_2864_1_72 (ec27420_2864_1_621 P) :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) ↦ ec27420_2864_1_769 P ec27420_2864_1_72 ec27420_2864_1_277 (ec27420_2864_1_621 P) (ec27420_2864_1_844 P)

omit hy in
theorem ec27420_2864_1_848 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 29514790517935282666600) ec27420_2864_1_296 (ec27420_2864_1_763 P) ec27420_2864_1_89 (ec27420_2864_1_634 P) :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) ↦ ec27420_2864_1_770 P ec27420_2864_1_89 (ec27420_2864_1_293 P) (ec27420_2864_1_634 P) (ec27420_2864_1_845 P)

omit hy in
theorem ec27420_2864_1_849 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 18446744073709551695800) ec27420_2864_1_301 (ec27420_2864_1_764 P) ec27420_2864_1_44 (ec27420_2864_1_510 P) :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) ↦ ec27420_2864_1_769 P ec27420_2864_1_44 (ec27420_2864_1_293 P) (ec27420_2864_1_510 P) (ec27420_2864_1_847 P)

omit hy in
theorem ec27420_2864_1_850 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 13944233973689191777979191001088) ec27420_2864_1_332 (ec27420_2864_1_795 P) ec27420_2864_1_196 (ec27420_2864_1_690 P) :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) ↦ ec27420_2864_1_800 P ec27420_2864_1_196 (ec27420_2864_1_284 P) (ec27420_2864_1_690 P) (ec27420_2864_1_846 P)

omit hy in
theorem ec27420_2864_1_851 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 29514790517935282666600) ec27420_2864_1_296 (ec27420_2864_1_763 P) ec27420_2864_1_45 (ec27420_2864_1_507 P) :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) ↦ ec27420_2864_1_770 P ec27420_2864_1_45 (ec27420_2864_1_385 P) (ec27420_2864_1_507 P) (ec27420_2864_1_848 P)

omit hy in
theorem ec27420_2864_1_852 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 18446744073709551695800) ec27420_2864_1_301 (ec27420_2864_1_764 P) ec27420_2864_1_10 ec27420_2864_1_161 :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) ↦ ec27420_2864_1_769 P ec27420_2864_1_10 (ec27420_2864_1_385 P) ec27420_2864_1_161 (ec27420_2864_1_849 P)

omit hy in
theorem ec27420_2864_1_853 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 29514790517935282666600) ec27420_2864_1_296 (ec27420_2864_1_763 P) ec27420_2864_1_1 (ec27420_2864_1_420 P) :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) ↦ ec27420_2864_1_770 P ec27420_2864_1_1 ec27420_2864_1_62 (ec27420_2864_1_420 P) (ec27420_2864_1_851 P)

omit hy in
theorem ec27420_2864_1_854 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 29514790517935282666600) ec27420_2864_1_296 (ec27420_2864_1_763 P)) ec27420_2864_1_62 (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.pos ec27420_2864_1_296 ec27420_2864_1_1) :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) ↦ ec27420_2864_1_774 P ec27420_2864_1_1 ec27420_2864_1_62 (ec27420_2864_1_420 P) (ec27420_2864_1_851 P)

omit hy in
theorem ec27420_2864_1_855 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 13944233973689191777979191001088) ec27420_2864_1_332 (ec27420_2864_1_795 P)) (OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters.X P) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.pos ec27420_2864_1_332 ec27420_2864_1_168) :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) ↦ ec27420_2864_1_801 P ec27420_2864_1_168 (OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters.X P) (ec27420_2864_1_681 P) (ec27420_2864_1_850 P)

omit hy in
theorem ec27420_2864_1_856 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 13944233973689191777979191001088) ec27420_2864_1_332 (ec27420_2864_1_795 P) ec27420_2864_1_168 (ec27420_2864_1_681 P) :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) ↦ ec27420_2864_1_800 P ec27420_2864_1_168 (OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters.X P) (ec27420_2864_1_681 P) (ec27420_2864_1_850 P)

omit hy in
theorem ec27420_2864_1_857 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 18446744073709551695800) ec27420_2864_1_301 (ec27420_2864_1_764 P)) ec27420_2864_1_62 (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.pos ec27420_2864_1_301 (nat_lit 1)) :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) ↦ ec27420_2864_1_768 P (nat_lit 1) ec27420_2864_1_62 (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.nil (nat_lit 18446744073709551695800)) (ec27420_2864_1_852 P)

omit hy in
theorem ec27420_2864_1_858 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 13944233973689191777979191001088) ec27420_2864_1_332 (ec27420_2864_1_795 P)) (ec27420_2864_1_269 P) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.pos ec27420_2864_1_332 ec27420_2864_1_127) :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) ↦ ec27420_2864_1_801 P ec27420_2864_1_127 (ec27420_2864_1_269 P) (ec27420_2864_1_645 P) (ec27420_2864_1_856 P)

omit hy in
theorem ec27420_2864_1_859 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 13944233973689191777979191001088) ec27420_2864_1_332 (ec27420_2864_1_795 P) ec27420_2864_1_127 (ec27420_2864_1_645 P) :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) ↦ ec27420_2864_1_800 P ec27420_2864_1_127 (ec27420_2864_1_269 P) (ec27420_2864_1_645 P) (ec27420_2864_1_856 P)

omit hy in
theorem ec27420_2864_1_860 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 13944233973689191777979191001088) ec27420_2864_1_332 (ec27420_2864_1_795 P) ec27420_2864_1_91 (ec27420_2864_1_572 P) :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) ↦ ec27420_2864_1_800 P ec27420_2864_1_91 ec27420_2864_1_277 (ec27420_2864_1_572 P) (ec27420_2864_1_859 P)

omit hy in
theorem ec27420_2864_1_861 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 13944233973689191777979191001088) ec27420_2864_1_332 (ec27420_2864_1_795 P) ec27420_2864_1_46 (ec27420_2864_1_505 P) :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) ↦ ec27420_2864_1_800 P ec27420_2864_1_46 (ec27420_2864_1_93 P) (ec27420_2864_1_505 P) (ec27420_2864_1_860 P)

omit hy in
theorem ec27420_2864_1_862 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 13944233973689191777979191001088) ec27420_2864_1_332 (ec27420_2864_1_795 P) ec27420_2864_1_19 ec27420_2864_1_155 :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) ↦ ec27420_2864_1_800 P ec27420_2864_1_19 (ec27420_2864_1_366 P) ec27420_2864_1_155 (ec27420_2864_1_861 P)

omit hy in
theorem ec27420_2864_1_863 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 13944233973689191777979191001088) ec27420_2864_1_332 (ec27420_2864_1_795 P)) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg ec27420_2864_1_62) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.neg ec27420_2864_1_332 (nat_lit 1)) :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) ↦ ec27420_2864_1_798 P (nat_lit 1) ec27420_2864_1_62 (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.nil (nat_lit 13944233973689191777979191001088)) (ec27420_2864_1_862 P)

omit hy in
theorem ec27420_2864_1_864 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 13944233973689191777979191001088) ec27420_2864_1_332 (ec27420_2864_1_795 P)) ec27420_2864_1_62 (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.pos ec27420_2864_1_332 (nat_lit 1)) :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) ↦ ec27420_2864_1_801 P (nat_lit 1) ec27420_2864_1_62 (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.nil (nat_lit 13944233973689191777979191001088)) (ec27420_2864_1_862 P)

omit hy in
theorem ec27420_2864_1_865 :
    OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass ec27420_2864_1_534 (Nat.add ec27420_2864_1_436 ec27420_2864_1_630) (Bool.or Bool.true Bool.true) :=
  ec27420_2864_1_543 ec27420_2864_1_436 ec27420_2864_1_630 Bool.true Bool.true (ec27420_2864_1_544 ec27420_2864_1_414 Bool.true (nat_lit 38399) (ec27420_2864_1_542 ec27420_2864_1_99 ec27420_2864_1_68 ec27420_2864_1_230 ec27420_2864_1_256 (ec27420_2864_1_614 (nat_lit 69) ec27420_2864_1_743) (ec27420_2864_1_541 ec27420_2864_1_31 ec27420_2864_1_250 (nat_lit 100) (ec27420_2864_1_536 ec27420_2864_1_90 ec27420_2864_1_31 ec27420_2864_1_377 ec27420_2864_1_537)) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.concludeLT (nat_lit 1076) ec27420_2864_1_74 ec27420_2864_1_513 (Nat.add ec27420_2864_1_316 ec27420_2864_1_339) ec27420_2864_1_99 ec27420_2864_1_68 (Nat.mul (nat_lit 69) ec27420_2864_1_144) (Nat.mul (nat_lit 100) ec27420_2864_1_208) (ec27420_2864_1_561 ec27420_2864_1_62 ec27420_2864_1_144 (nat_lit 69) (ec27420_2864_1_550 (nat_lit 1) ec27420_2864_1_62 (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.nil (nat_lit 1076)) ec27420_2864_1_732)) (ec27420_2864_1_557 ec27420_2864_1_31 ec27420_2864_1_208 (nat_lit 100) (ec27420_2864_1_555 ec27420_2864_1_40 ec27420_2864_1_31 ec27420_2864_1_429 ec27420_2864_1_549)) (nat_lit 0) (@Eq.refl.{1} Bool Bool.true) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.sum ec27420_2864_1_552 ec27420_2864_1_316 ec27420_2864_1_339 Bool.true Bool.false (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.ofLT ec27420_2864_1_552 ec27420_2864_1_99 ec27420_2864_1_288 ec27420_2864_1_159 ec27420_2864_1_214 (ec27420_2864_1_557 ec27420_2864_1_62 ec27420_2864_1_133 (nat_lit 69) (ec27420_2864_1_555 (nat_lit 1) ec27420_2864_1_62 (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.nil (nat_lit 1076)) ec27420_2864_1_732)) (ec27420_2864_1_561 ec27420_2864_1_277 ec27420_2864_1_164 (nat_lit 100) (ec27420_2864_1_550 ec27420_2864_1_8 ec27420_2864_1_277 ec27420_2864_1_167 ec27420_2864_1_701)) OAI.NumberTheory.Transcendence.Arith.Scl.Rules.log_two_false.1) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.mul ec27420_2864_1_552 ec27420_2864_1_313 Bool.false (nat_lit 99) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.ofEqRev ec27420_2864_1_552 ec27420_2864_1_277 ec27420_2864_1_31 ec27420_2864_1_169 ec27420_2864_1_205 (ec27420_2864_1_555 ec27420_2864_1_8 ec27420_2864_1_277 ec27420_2864_1_167 ec27420_2864_1_701) (ec27420_2864_1_550 ec27420_2864_1_40 ec27420_2864_1_31 ec27420_2864_1_429 ec27420_2864_1_549) (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.Scale.K2 Bool.false))))))) (ec27420_2864_1_543 ec27420_2864_1_384 ec27420_2864_1_522 Bool.true Bool.false (ec27420_2864_1_544 ec27420_2864_1_350 Bool.true (nat_lit 99) (ec27420_2864_1_542 ec27420_2864_1_94 ec27420_2864_1_61 ec27420_2864_1_227 ec27420_2864_1_193 (ec27420_2864_1_614 (nat_lit 61479) ec27420_2864_1_743) (ec27420_2864_1_541 ec27420_2864_1_36 ec27420_2864_1_154 (nat_lit 6400) (ec27420_2864_1_536 (nat_lit 1) ec27420_2864_1_36 (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.nil (nat_lit 55670000)) ec27420_2864_1_744)) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.concludeLT (nat_lit 850232) ec27420_2864_1_83 ec27420_2864_1_376 (Nat.add ec27420_2864_1_387 ec27420_2864_1_337) ec27420_2864_1_94 ec27420_2864_1_61 (Nat.mul (nat_lit 61479) ec27420_2864_1_166) (Nat.mul (nat_lit 6400) ec27420_2864_1_126) (ec27420_2864_1_458 ec27420_2864_1_62 ec27420_2864_1_166 (nat_lit 61479) (ec27420_2864_1_447 ec27420_2864_1_13 ec27420_2864_1_62 ec27420_2864_1_143 ec27420_2864_1_671)) (ec27420_2864_1_456 ec27420_2864_1_36 ec27420_2864_1_126 (nat_lit 6400) (ec27420_2864_1_450 (nat_lit 1) ec27420_2864_1_36 (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.nil (nat_lit 850232)) ec27420_2864_1_706)) (nat_lit 1) (@Eq.refl.{1} Bool Bool.true) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.sum ec27420_2864_1_446 ec27420_2864_1_387 ec27420_2864_1_337 Bool.true Bool.false (ec27420_2864_1_462 ec27420_2864_1_351 Bool.true (nat_lit 5) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.ofLT ec27420_2864_1_446 ec27420_2864_1_111 ec27420_2864_1_70 ec27420_2864_1_213 ec27420_2864_1_226 (ec27420_2864_1_456 ec27420_2864_1_62 ec27420_2864_1_170 (nat_lit 20493) (ec27420_2864_1_450 ec27420_2864_1_13 ec27420_2864_1_62 ec27420_2864_1_143 ec27420_2864_1_671)) (ec27420_2864_1_458 ec27420_2864_1_38 ec27420_2864_1_199 (nat_lit 12800) (ec27420_2864_1_447 ec27420_2864_1_51 ec27420_2864_1_38 ec27420_2864_1_267 ec27420_2864_1_448)) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.concludeLT (nat_lit 503944) ec27420_2864_1_82 ec27420_2864_1_512 (Nat.add ec27420_2864_1_365 ec27420_2864_1_393) ec27420_2864_1_111 ec27420_2864_1_70 (Nat.mul (nat_lit 20493) ec27420_2864_1_119) (Nat.mul (nat_lit 12800) ec27420_2864_1_171) (ec27420_2864_1_562 ec27420_2864_1_62 ec27420_2864_1_119 (nat_lit 20493) (ec27420_2864_1_548 (nat_lit 1) ec27420_2864_1_62 (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.nil (nat_lit 503944)) ec27420_2864_1_726)) (ec27420_2864_1_559 ec27420_2864_1_38 ec27420_2864_1_171 (nat_lit 12800) (ec27420_2864_1_554 ec27420_2864_1_18 ec27420_2864_1_38 ec27420_2864_1_185 ec27420_2864_1_702)) (nat_lit 1) (@Eq.refl.{1} Bool Bool.true) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.sum ec27420_2864_1_547 ec27420_2864_1_365 ec27420_2864_1_393 Bool.true Bool.false (ec27420_2864_1_558 ec27420_2864_1_325 Bool.true (nat_lit 593) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.ofLT ec27420_2864_1_547 ec27420_2864_1_99 ec27420_2864_1_288 ec27420_2864_1_183 ec27420_2864_1_241 (ec27420_2864_1_559 ec27420_2864_1_62 ec27420_2864_1_115 (nat_lit 69) (ec27420_2864_1_554 (nat_lit 1) ec27420_2864_1_62 (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.nil (nat_lit 503944)) ec27420_2864_1_726)) (ec27420_2864_1_562 ec27420_2864_1_277 ec27420_2864_1_192 (nat_lit 100) (ec27420_2864_1_548 ec27420_2864_1_47 ec27420_2864_1_277 ec27420_2864_1_270 ec27420_2864_1_556)) OAI.NumberTheory.Transcendence.Arith.Scl.Rules.log_two_false.1)) (ec27420_2864_1_558 ec27420_2864_1_346 Bool.false (nat_lit 99) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.ofLE ec27420_2864_1_547 (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale (nat_lit 594) ec27420_2864_1_277) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale (nat_lit 256) ec27420_2864_1_38) ec27420_2864_1_228 ec27420_2864_1_211 (ec27420_2864_1_559 ec27420_2864_1_277 ec27420_2864_1_215 (nat_lit 594) (ec27420_2864_1_554 ec27420_2864_1_47 ec27420_2864_1_277 ec27420_2864_1_270 ec27420_2864_1_556)) (ec27420_2864_1_562 ec27420_2864_1_38 ec27420_2864_1_182 (nat_lit 256) (ec27420_2864_1_548 ec27420_2864_1_18 ec27420_2864_1_38 ec27420_2864_1_185 ec27420_2864_1_702)) (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.Scale.enclose Bool.false (nat_lit 5) (nat_lit 256) (nat_lit 594) (nat_lit 595) (@Eq.refl.{1} Bool Bool.true) (@Eq.refl.{1} Bool Bool.true)).1)))))) (ec27420_2864_1_462 ec27420_2864_1_309 Bool.false (nat_lit 12799) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.ofEqRev ec27420_2864_1_446 (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale (nat_lit 6) ec27420_2864_1_38) ec27420_2864_1_36 ec27420_2864_1_238 ec27420_2864_1_125 (ec27420_2864_1_456 ec27420_2864_1_38 ec27420_2864_1_197 (nat_lit 6) (ec27420_2864_1_450 ec27420_2864_1_51 ec27420_2864_1_38 ec27420_2864_1_267 ec27420_2864_1_448)) (ec27420_2864_1_447 (nat_lit 1) ec27420_2864_1_36 (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.nil (nat_lit 850232)) ec27420_2864_1_706) (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.Scale.Kpower Bool.false (nat_lit 15625) (nat_lit 6) (nat_lit 5) (@Eq.refl.{1} Bool Bool.true)))))))) (ec27420_2864_1_544 ec27420_2864_1_508 Bool.false (nat_lit 639999) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.ofEqRev ec27420_2864_1_534 (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.add ec27420_2864_1_66 ec27420_2864_1_36) ec27420_2864_1_33 ec27420_2864_1_368 ec27420_2864_1_233 (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.addM ec27420_2864_1_534 ec27420_2864_1_66 ec27420_2864_1_36 ec27420_2864_1_266 ec27420_2864_1_186 (ec27420_2864_1_540 ec27420_2864_1_31 ec27420_2864_1_251 (nat_lit 6) (ec27420_2864_1_538 ec27420_2864_1_90 ec27420_2864_1_31 ec27420_2864_1_377 ec27420_2864_1_537)) (ec27420_2864_1_538 (nat_lit 1) ec27420_2864_1_36 (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.nil (nat_lit 55670000)) ec27420_2864_1_744)) (ec27420_2864_1_536 ec27420_2864_1_53 ec27420_2864_1_33 ec27420_2864_1_271 ec27420_2864_1_695) (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.Scale.Kproduct Bool.false (nat_lit 1000000) (nat_lit 6) (nat_lit 2) (nat_lit 15625) (@Eq.refl.{1} Bool Bool.true) (@Eq.refl.{1} Bool Bool.true)))))

omit hy in
theorem ec27420_2864_1_866 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters), @LT.lt.{0} Real Real.instLT OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.zero ec27420_2864_1_62 → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec27420_2864_1_797 P) (Nat.add (nat_lit 0) ec27420_2864_1_348) Bool.true :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) ↦ ec27420_2864_1_806 P OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.zero ec27420_2864_1_62 (nat_lit 0) ec27420_2864_1_348 (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.zeroM (ec27420_2864_1_797 P)) (ec27420_2864_1_864 P)

omit hy in
theorem ec27420_2864_1_867 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec27420_2864_1_797 P) (Nat.add (nat_lit 0) ec27420_2864_1_348) Bool.true :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) ↦ ec27420_2864_1_866 P OAI.NumberTheory.Transcendence.Arith.Scl.Rules.one_rule

omit hy in
theorem ec27420_2864_1_868 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec27420_2864_1_771 P) (Nat.mul (Nat.succ (nat_lit 49)) ec27420_2864_1_605) Bool.false :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) ↦ ec27420_2864_1_778 P ec27420_2864_1_605 Bool.false (nat_lit 49) (ec27420_2864_1_781 P (ec27420_2864_1_268 P) (ec27420_2864_1_293 P) ec27420_2864_1_432 ec27420_2864_1_382 (ec27420_2864_1_775 P ec27420_2864_1_209 (ec27420_2864_1_268 P) (ec27420_2864_1_705 P) (ec27420_2864_1_837 P)) (ec27420_2864_1_774 P ec27420_2864_1_89 (ec27420_2864_1_293 P) (ec27420_2864_1_634 P) (ec27420_2864_1_845 P)) (ec27420_2864_1_283 P))

omit hy in
theorem ec27420_2864_1_869 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec27420_2864_1_797 P) (ec27420_2864_1_269 P) ec27420_2864_1_425 → @LT.lt.{0} Real Real.instLT ec27420_2864_1_113 (ec27420_2864_1_269 P) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec27420_2864_1_797 P) (Nat.add ec27420_2864_1_369 ec27420_2864_1_425) Bool.true :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) ↦ ec27420_2864_1_806 P ec27420_2864_1_113 (ec27420_2864_1_269 P) ec27420_2864_1_369 ec27420_2864_1_425 (ec27420_2864_1_810 P (nat_lit 18446744073709551616) (ec27420_2864_1_863 P))

omit hy in
theorem ec27420_2864_1_870 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec27420_2864_1_797 P) ec27420_2864_1_288 ec27420_2864_1_426 → @LT.lt.{0} Real Real.instLT ec27420_2864_1_99 ec27420_2864_1_288 → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec27420_2864_1_797 P) (Nat.add ec27420_2864_1_379 ec27420_2864_1_426) Bool.true :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) ↦ ec27420_2864_1_806 P ec27420_2864_1_99 ec27420_2864_1_288 ec27420_2864_1_379 ec27420_2864_1_426 (ec27420_2864_1_810 P (nat_lit 69) (ec27420_2864_1_863 P))

omit hy in
theorem ec27420_2864_1_871 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec27420_2864_1_771 P) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.add (ec27420_2864_1_293 P) (ec27420_2864_1_37 P))) (Nat.add ec27420_2864_1_378 ec27420_2864_1_413) :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.addM (ec27420_2864_1_771 P) (ec27420_2864_1_293 P) (ec27420_2864_1_37 P) ec27420_2864_1_378 ec27420_2864_1_413 (ec27420_2864_1_775 P ec27420_2864_1_89 (ec27420_2864_1_293 P) (ec27420_2864_1_634 P) (ec27420_2864_1_845 P)) (ec27420_2864_1_775 P ec27420_2864_1_163 (ec27420_2864_1_37 P) (ec27420_2864_1_694 P) (ec27420_2864_1_839 P))

omit hy in
theorem ec27420_2864_1_872 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters), @Eq.{1} Real (ec27420_2864_1_366 P) (ec27420_2864_1_52 P) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec27420_2864_1_771 P) (Nat.add ec27420_2864_1_314 ec27420_2864_1_480) Bool.false :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) ↦ ec27420_2864_1_776 P (ec27420_2864_1_366 P) (ec27420_2864_1_52 P) ec27420_2864_1_314 ec27420_2864_1_480 (ec27420_2864_1_775 P (nat_lit 1) (ec27420_2864_1_366 P) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.nil (nat_lit 29514790517935282666600)) (ec27420_2864_1_853 P)) (ec27420_2864_1_784 P (OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters.X P) ec27420_2864_1_455 (nat_lit 388) (ec27420_2864_1_775 P ec27420_2864_1_247 (OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters.X P) (ec27420_2864_1_729 P) (ec27420_2864_1_824 P)))

omit hy in
theorem ec27420_2864_1_873 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 18446744073709551695800) ec27420_2864_1_301 (ec27420_2864_1_764 P)) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg (ec27420_2864_1_385 P)) (ec27420_2864_1_304 ec27420_2864_1_10) → ∀ (n : Nat), @Eq.{1} Bool (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.check (nat_lit 18446744073709551695800) ec27420_2864_1_301 (Nat.add (Nat.add ec27420_2864_1_747 ec27420_2864_1_796) (Nat.mul (Nat.succ n) (Nat.add (ec27420_2864_1_304 ec27420_2864_1_10) (Nat.add ec27420_2864_1_463 ec27420_2864_1_403))))) Bool.true → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 18446744073709551695800) ec27420_2864_1_301 (ec27420_2864_1_764 P)) (Nat.add ec27420_2864_1_747 ec27420_2864_1_796) Bool.true → @LT.lt.{0} Real Real.instLT (ec27420_2864_1_592 P) (ec27420_2864_1_385 P) :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.concludeLT (nat_lit 18446744073709551695800) ec27420_2864_1_301 (ec27420_2864_1_764 P) (Nat.add ec27420_2864_1_747 ec27420_2864_1_796) (ec27420_2864_1_592 P) (ec27420_2864_1_385 P) (Nat.add ec27420_2864_1_463 ec27420_2864_1_403) (ec27420_2864_1_304 ec27420_2864_1_10) (ec27420_2864_1_782 P (ec27420_2864_1_468 P) ec27420_2864_1_290 ec27420_2864_1_463 ec27420_2864_1_403 (ec27420_2864_1_768 P ec27420_2864_1_245 (ec27420_2864_1_468 P) (ec27420_2864_1_723 P) (ec27420_2864_1_825 P)) (ec27420_2864_1_780 P ec27420_2864_1_277 ec27420_2864_1_367 (nat_lit 2) (ec27420_2864_1_768 P ec27420_2864_1_72 ec27420_2864_1_277 (ec27420_2864_1_621 P) (ec27420_2864_1_844 P))))

omit hy in
theorem ec27420_2864_1_874 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec27420_2864_1_771 P) (Nat.add ec27420_2864_1_314 ec27420_2864_1_480) Bool.false :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) ↦ ec27420_2864_1_872 P (ec27420_2864_1_641 P)

omit hy in
theorem ec27420_2864_1_875 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters), @Eq.{1} Real (ec27420_2864_1_468 P) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.add (ec27420_2864_1_404 P) (ec27420_2864_1_37 P)) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec27420_2864_1_766 P) (Nat.add ec27420_2864_1_452 ec27420_2864_1_619) Bool.false :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) ↦ ec27420_2864_1_789 P (ec27420_2864_1_468 P) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.add (ec27420_2864_1_404 P) (ec27420_2864_1_37 P)) ec27420_2864_1_452 ec27420_2864_1_619 (ec27420_2864_1_772 P ec27420_2864_1_245 (ec27420_2864_1_468 P) (ec27420_2864_1_723 P) (ec27420_2864_1_825 P)) (ec27420_2864_1_782 P (ec27420_2864_1_404 P) (ec27420_2864_1_37 P) ec27420_2864_1_472 ec27420_2864_1_400 (ec27420_2864_1_768 P ec27420_2864_1_258 (ec27420_2864_1_404 P) (ec27420_2864_1_736 P) (ec27420_2864_1_816 P)) (ec27420_2864_1_768 P ec27420_2864_1_123 (ec27420_2864_1_37 P) (ec27420_2864_1_670 P) (ec27420_2864_1_841 P)))

omit hy in
theorem ec27420_2864_1_876 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters), @LT.lt.{0} Real Real.instLT ec27420_2864_1_113 (ec27420_2864_1_269 P) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec27420_2864_1_771 P) (Nat.add ec27420_2864_1_352 ec27420_2864_1_445) Bool.true :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) ↦ ec27420_2864_1_785 P ec27420_2864_1_113 (ec27420_2864_1_269 P) ec27420_2864_1_352 ec27420_2864_1_445 (ec27420_2864_1_784 P ec27420_2864_1_62 ec27420_2864_1_328 (nat_lit 18446744073709551616) (ec27420_2864_1_775 P ec27420_2864_1_1 ec27420_2864_1_62 (ec27420_2864_1_420 P) (ec27420_2864_1_851 P))) (ec27420_2864_1_774 P ec27420_2864_1_235 (ec27420_2864_1_269 P) (ec27420_2864_1_721 P) (ec27420_2864_1_830 P))

omit hy in
theorem ec27420_2864_1_877 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec27420_2864_1_766 P) (Nat.add ec27420_2864_1_452 ec27420_2864_1_619) Bool.false :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) ↦ ec27420_2864_1_875 P ((ec27420_2864_1_423 P).2.2.2.2.2.2.2.2.2.2.1 ((ec27420_2864_1_423 P).1 (ec27420_2864_1_390 P).1 (ec27420_2864_1_586 P)))

omit hy in
theorem ec27420_2864_1_878 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec27420_2864_1_797 P) (Nat.mul (Nat.succ (nat_lit 3486058493422297944109032079359)) ec27420_2864_1_372) Bool.true :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) ↦ ec27420_2864_1_804 P ec27420_2864_1_372 Bool.true (nat_lit 3486058493422297944109032079359) (ec27420_2864_1_867 P)

omit hy in
theorem ec27420_2864_1_879 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec27420_2864_1_766 P) (Nat.add ec27420_2864_1_648 ec27420_2864_1_642) (Bool.or Bool.false Bool.false) :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) ↦ ec27420_2864_1_783 P ec27420_2864_1_648 ec27420_2864_1_642 Bool.false Bool.false (ec27420_2864_1_777 P ec27420_2864_1_639 Bool.false (nat_lit 49) (ec27420_2864_1_789 P (ec27420_2864_1_404 P) (ec27420_2864_1_381 P) ec27420_2864_1_474 ec27420_2864_1_492 (ec27420_2864_1_772 P ec27420_2864_1_258 (ec27420_2864_1_404 P) (ec27420_2864_1_736 P) (ec27420_2864_1_816 P)) (ec27420_2864_1_768 P ec27420_2864_1_281 (ec27420_2864_1_381 P) (ec27420_2864_1_749 P) (ec27420_2864_1_773 P)) (ec27420_2864_1_390 P).2)) (ec27420_2864_1_777 P ec27420_2864_1_635 Bool.false (nat_lit 49) (ec27420_2864_1_789 P (ec27420_2864_1_381 P) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale (nat_lit 385) (OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters.X P))) ec27420_2864_1_502 ec27420_2864_1_460 (ec27420_2864_1_772 P ec27420_2864_1_281 (ec27420_2864_1_381 P) (ec27420_2864_1_749 P) (ec27420_2864_1_773 P)) (ec27420_2864_1_791 P (OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters.X P) ec27420_2864_1_443 (nat_lit 385) (ec27420_2864_1_772 P ec27420_2864_1_223 (OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters.X P) (ec27420_2864_1_717 P) (ec27420_2864_1_832 P))) (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.Scale.linear (ec27420_2864_1_381 P) (OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters.X P) Bool.true (nat_lit 385) (nat_lit 0) (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.Scale.left ec27420_2864_1_287 (OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters.X P) Bool.true (nat_lit 385) (nat_lit 1) (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.Scale.negate ec27420_2864_1_257 Bool.false (nat_lit 385) (nat_lit 1) (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.Scale.nat (nat_lit 385)))))))

omit hy in
theorem ec27420_2864_1_880 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters), @Eq.{1} Real (ec27420_2864_1_293 P) (ec27420_2864_1_268 P) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec27420_2864_1_766 P) (Nat.add ec27420_2864_1_417 ec27420_2864_1_357) Bool.false :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) ↦ ec27420_2864_1_786 P (ec27420_2864_1_268 P) (ec27420_2864_1_293 P) ec27420_2864_1_417 ec27420_2864_1_357 (ec27420_2864_1_772 P ec27420_2864_1_172 (ec27420_2864_1_268 P) (ec27420_2864_1_682 P) (ec27420_2864_1_838 P)) (ec27420_2864_1_768 P ec27420_2864_1_44 (ec27420_2864_1_293 P) (ec27420_2864_1_510 P) (ec27420_2864_1_847 P))

omit hy in
theorem ec27420_2864_1_881 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters), @Eq.{1} Real (ec27420_2864_1_406 P) (ec27420_2864_1_366 P) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec27420_2864_1_797 P) (Nat.add ec27420_2864_1_371 ec27420_2864_1_530) Bool.false :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) ↦ ec27420_2864_1_805 P (ec27420_2864_1_366 P) (ec27420_2864_1_406 P) ec27420_2864_1_371 ec27420_2864_1_530 (ec27420_2864_1_798 P ec27420_2864_1_19 (ec27420_2864_1_366 P) ec27420_2864_1_155 (ec27420_2864_1_861 P)) (ec27420_2864_1_801 P ec27420_2864_1_318 (ec27420_2864_1_406 P) (ec27420_2864_1_765 P) (ec27420_2864_1_799 P))

omit hy in
theorem ec27420_2864_1_882 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec27420_2864_1_766 P) (Nat.add ec27420_2864_1_417 ec27420_2864_1_357) Bool.false :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) ↦ ec27420_2864_1_880 P (ec27420_2864_1_283 P)

omit hy in
theorem ec27420_2864_1_883 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec27420_2864_1_797 P) (Nat.add ec27420_2864_1_371 ec27420_2864_1_530) Bool.false :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) ↦ ec27420_2864_1_881 P (ec27420_2864_1_394 P)

omit hy in
theorem ec27420_2864_1_884 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec27420_2864_1_771 P) ec27420_2864_1_631 Bool.false → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec27420_2864_1_771 P) (Nat.add ec27420_2864_1_609 ec27420_2864_1_631) (Bool.or Bool.false Bool.false) :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) ↦ ec27420_2864_1_790 P ec27420_2864_1_609 ec27420_2864_1_631 Bool.false Bool.false (ec27420_2864_1_868 P)

omit hy in
theorem ec27420_2864_1_885 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec27420_2864_1_771 P) (ec27420_2864_1_385 P) ec27420_2864_1_354 → @Eq.{1} Real (ec27420_2864_1_385 P) (ec27420_2864_1_342 P) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec27420_2864_1_771 P) (Nat.add ec27420_2864_1_595 ec27420_2864_1_354) Bool.false :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) ↦ ec27420_2864_1_781 P (ec27420_2864_1_342 P) (ec27420_2864_1_385 P) ec27420_2864_1_595 ec27420_2864_1_354 (ec27420_2864_1_871 P)

omit hy in
theorem ec27420_2864_1_886 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec27420_2864_1_771 P) (Nat.mul (Nat.succ (nat_lit 49)) ec27420_2864_1_600) Bool.false :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) ↦ ec27420_2864_1_778 P ec27420_2864_1_600 Bool.false (nat_lit 49) (ec27420_2864_1_874 P)

omit hy in
theorem ec27420_2864_1_887 :
    @LT.lt.{0} Real Real.instLT ec27420_2864_1_104 ec27420_2864_1_71 :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.concludeLT (nat_lit 55670000) ec27420_2864_1_132 ec27420_2864_1_488 (Nat.add ec27420_2864_1_436 ec27420_2864_1_630) ec27420_2864_1_104 ec27420_2864_1_71 (Nat.mul (nat_lit 3519) ec27420_2864_1_206) (Nat.mul (nat_lit 256) ec27420_2864_1_225) (ec27420_2864_1_541 ec27420_2864_1_62 ec27420_2864_1_206 (nat_lit 3519) (ec27420_2864_1_536 ec27420_2864_1_21 ec27420_2864_1_62 ec27420_2864_1_131 ec27420_2864_1_727)) (ec27420_2864_1_540 ec27420_2864_1_33 ec27420_2864_1_225 (nat_lit 256) (ec27420_2864_1_538 ec27420_2864_1_53 ec27420_2864_1_33 ec27420_2864_1_271 ec27420_2864_1_695)) (nat_lit 2499) (@Eq.refl.{1} Bool Bool.true) ec27420_2864_1_865

omit hy in
theorem ec27420_2864_1_888 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec27420_2864_1_797 P) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.add (ec27420_2864_1_475 P) ec27420_2864_1_298)) (Nat.add ec27420_2864_1_523 ec27420_2864_1_430) :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) ↦ ec27420_2864_1_808 P (ec27420_2864_1_475 P) ec27420_2864_1_298 ec27420_2864_1_523 ec27420_2864_1_430 (ec27420_2864_1_798 P ec27420_2864_1_297 (ec27420_2864_1_475 P) (ec27420_2864_1_746 P) (ec27420_2864_1_821 P)) (ec27420_2864_1_809 P ec27420_2864_1_277 ec27420_2864_1_412 (nat_lit 1) (ec27420_2864_1_798 P ec27420_2864_1_91 ec27420_2864_1_277 (ec27420_2864_1_572 P) (ec27420_2864_1_859 P)))

omit hy in
theorem ec27420_2864_1_889 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec27420_2864_1_766 P) (Nat.mul (Nat.succ (nat_lit 49)) ec27420_2864_1_677) Bool.false :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) ↦ ec27420_2864_1_777 P ec27420_2864_1_677 Bool.false (nat_lit 49) (ec27420_2864_1_877 P)

omit hy in
theorem ec27420_2864_1_890 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec27420_2864_1_766 P) (Nat.mul (Nat.succ (nat_lit 49)) ec27420_2864_1_583) Bool.false :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) ↦ ec27420_2864_1_777 P ec27420_2864_1_583 Bool.false (nat_lit 49) (ec27420_2864_1_882 P)

omit hy in
theorem ec27420_2864_1_891 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec27420_2864_1_766 P) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.add (ec27420_2864_1_293 P) (ec27420_2864_1_37 P))) (Nat.add ec27420_2864_1_356 ec27420_2864_1_401) :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.addM (ec27420_2864_1_766 P) (ec27420_2864_1_293 P) (ec27420_2864_1_37 P) ec27420_2864_1_356 ec27420_2864_1_401 (ec27420_2864_1_772 P ec27420_2864_1_44 (ec27420_2864_1_293 P) (ec27420_2864_1_510 P) (ec27420_2864_1_847 P)) (ec27420_2864_1_772 P ec27420_2864_1_123 (ec27420_2864_1_37 P) (ec27420_2864_1_670 P) (ec27420_2864_1_841 P))

omit hy in
theorem ec27420_2864_1_892 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec27420_2864_1_797 P) ec27420_2864_1_625 Bool.false → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec27420_2864_1_797 P) (Nat.add ec27420_2864_1_407 ec27420_2864_1_625) (Bool.or Bool.true Bool.false) :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) ↦ ec27420_2864_1_803 P ec27420_2864_1_407 ec27420_2864_1_625 Bool.true Bool.false (ec27420_2864_1_878 P)

omit hy in
theorem ec27420_2864_1_893 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec27420_2864_1_797 P) (Nat.mul (Nat.succ (nat_lit 19660799)) ec27420_2864_1_633) Bool.false :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) ↦ ec27420_2864_1_804 P ec27420_2864_1_633 Bool.false (nat_lit 19660799) (ec27420_2864_1_883 P)

omit hy in
theorem ec27420_2864_1_894 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters), @Eq.{1} Real (ec27420_2864_1_340 P) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale (nat_lit 10000) (OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters.X P)) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec27420_2864_1_797 P) (Nat.add ec27420_2864_1_451 ec27420_2864_1_504) Bool.false :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) ↦ ec27420_2864_1_805 P (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale (nat_lit 10000) (OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters.X P)) (ec27420_2864_1_340 P) ec27420_2864_1_451 ec27420_2864_1_504 (ec27420_2864_1_809 P (OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters.X P) ec27420_2864_1_441 (nat_lit 10000) (ec27420_2864_1_798 P ec27420_2864_1_168 (OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters.X P) (ec27420_2864_1_681 P) (ec27420_2864_1_850 P))) (ec27420_2864_1_801 P ec27420_2864_1_260 (ec27420_2864_1_340 P) (ec27420_2864_1_731 P) (ec27420_2864_1_834 P))

omit hy in
theorem ec27420_2864_1_895 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters), @LT.lt.{0} Real Real.instLT ec27420_2864_1_113 (ec27420_2864_1_269 P) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec27420_2864_1_766 P) (Nat.add ec27420_2864_1_327 ec27420_2864_1_434) Bool.true :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) ↦ ec27420_2864_1_779 P ec27420_2864_1_113 (ec27420_2864_1_269 P) ec27420_2864_1_327 ec27420_2864_1_434 (ec27420_2864_1_791 P ec27420_2864_1_62 ec27420_2864_1_312 (nat_lit 18446744073709551616) (ec27420_2864_1_772 P (nat_lit 1) ec27420_2864_1_62 (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.nil (nat_lit 18446744073709551695800)) (ec27420_2864_1_852 P))) (ec27420_2864_1_768 P ec27420_2864_1_202 (ec27420_2864_1_269 P) (ec27420_2864_1_698 P) (ec27420_2864_1_836 P))

omit hy in
theorem ec27420_2864_1_896 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec27420_2864_1_797 P) (Nat.add ec27420_2864_1_451 ec27420_2864_1_504) Bool.false :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) ↦ ec27420_2864_1_894 P (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.Scale.linear (ec27420_2864_1_340 P) (OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters.X P) Bool.false (nat_lit 10000) (nat_lit 0) (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.Scale.left ec27420_2864_1_255 (OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters.X P) Bool.false (nat_lit 10000) (nat_lit 1) (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.Scale.nat (nat_lit 10000))))

omit hy in
theorem ec27420_2864_1_897 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec27420_2864_1_766 P) ec27420_2864_1_738 Bool.true → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec27420_2864_1_766 P) (Nat.add ec27420_2864_1_711 ec27420_2864_1_738) (Bool.or Bool.false Bool.true) :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) ↦ ec27420_2864_1_783 P ec27420_2864_1_711 ec27420_2864_1_738 Bool.false Bool.true (ec27420_2864_1_879 P)

omit hy in
theorem ec27420_2864_1_898 :
    OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass ec27420_2864_1_575 (Nat.add ec27420_2864_1_158 ec27420_2864_1_229) Bool.true :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.ofLT ec27420_2864_1_575 ec27420_2864_1_104 ec27420_2864_1_71 ec27420_2864_1_158 ec27420_2864_1_229 (ec27420_2864_1_581 ec27420_2864_1_62 ec27420_2864_1_138 (nat_lit 3519) (ec27420_2864_1_578 (nat_lit 1) ec27420_2864_1_62 (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.nil (nat_lit 16124)) ec27420_2864_1_737)) (ec27420_2864_1_580 ec27420_2864_1_33 ec27420_2864_1_210 (nat_lit 256) (ec27420_2864_1_579 ec27420_2864_1_50 ec27420_2864_1_33 ec27420_2864_1_476 ec27420_2864_1_577)) ec27420_2864_1_887

omit hy in
theorem ec27420_2864_1_899 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec27420_2864_1_797 P) (ec27420_2864_1_93 P) ec27420_2864_1_397 → @LE.le.{0} Real Real.instLE (ec27420_2864_1_483 P ec27420_2864_1_298) (ec27420_2864_1_93 P) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec27420_2864_1_797 P) (Nat.add ec27420_2864_1_638 ec27420_2864_1_397) Bool.false :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) ↦ ec27420_2864_1_807 P (ec27420_2864_1_483 P ec27420_2864_1_298) (ec27420_2864_1_93 P) ec27420_2864_1_638 ec27420_2864_1_397 (ec27420_2864_1_888 P)

omit hy in
theorem ec27420_2864_1_900 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec27420_2864_1_766 P) ec27420_2864_1_623 Bool.false → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec27420_2864_1_766 P) (Nat.add ec27420_2864_1_598 ec27420_2864_1_623) (Bool.or Bool.false Bool.false) :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) ↦ ec27420_2864_1_783 P ec27420_2864_1_598 ec27420_2864_1_623 Bool.false Bool.false (ec27420_2864_1_890 P)

omit hy in
theorem ec27420_2864_1_901 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec27420_2864_1_766 P) (ec27420_2864_1_385 P) ec27420_2864_1_335 → @Eq.{1} Real (ec27420_2864_1_385 P) (ec27420_2864_1_342 P) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec27420_2864_1_766 P) (Nat.add ec27420_2864_1_576 ec27420_2864_1_335) Bool.false :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) ↦ ec27420_2864_1_786 P (ec27420_2864_1_342 P) (ec27420_2864_1_385 P) ec27420_2864_1_576 ec27420_2864_1_335 (ec27420_2864_1_891 P)

omit hy in
theorem ec27420_2864_1_902 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec27420_2864_1_766 P) ec27420_2864_1_597 Bool.true → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec27420_2864_1_766 P) (Nat.add ec27420_2864_1_680 ec27420_2864_1_597) (Bool.or Bool.false Bool.true) :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) ↦ ec27420_2864_1_783 P ec27420_2864_1_680 ec27420_2864_1_597 Bool.false Bool.true (ec27420_2864_1_889 P)

omit hy in
theorem ec27420_2864_1_903 :
    OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass ec27420_2864_1_575 ec27420_2864_1_338 Bool.false → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass ec27420_2864_1_575 (Nat.add ec27420_2864_1_331 ec27420_2864_1_338) (Bool.or Bool.true Bool.false) :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.sum ec27420_2864_1_575 ec27420_2864_1_331 ec27420_2864_1_338 Bool.true Bool.false ec27420_2864_1_898

omit hy in
theorem ec27420_2864_1_904 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec27420_2864_1_797 P) (Nat.mul (Nat.succ (nat_lit 19660799)) ec27420_2864_1_640) Bool.false :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) ↦ ec27420_2864_1_804 P ec27420_2864_1_640 Bool.false (nat_lit 19660799) (ec27420_2864_1_896 P)

omit hy in
theorem ec27420_2864_1_905 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters), @Eq.{1} Real (ec27420_2864_1_284 P) (ec27420_2864_1_80 P) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec27420_2864_1_797 P) (Nat.add ec27420_2864_1_495 ec27420_2864_1_465) Bool.false :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) ↦ ec27420_2864_1_805 P (ec27420_2864_1_80 P) (ec27420_2864_1_284 P) ec27420_2864_1_495 ec27420_2864_1_465 (ec27420_2864_1_809 P (ec27420_2864_1_59 P) ec27420_2864_1_478 (nat_lit 300) (ec27420_2864_1_798 P ec27420_2864_1_231 (ec27420_2864_1_59 P) (ec27420_2864_1_707 P) (ec27420_2864_1_843 P))) (ec27420_2864_1_801 P ec27420_2864_1_196 (ec27420_2864_1_284 P) (ec27420_2864_1_690 P) (ec27420_2864_1_846 P))

omit hy in
theorem ec27420_2864_1_906 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec27420_2864_1_797 P) (Nat.add ec27420_2864_1_495 ec27420_2864_1_465) Bool.false :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) ↦ ec27420_2864_1_905 P (ec27420_2864_1_222 P)

omit hy in
theorem ec27420_2864_1_907 :
    OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass ec27420_2864_1_575 (Nat.add ec27420_2864_1_331 ec27420_2864_1_338) (Bool.or Bool.true Bool.false) :=
  ec27420_2864_1_903 (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.mul ec27420_2864_1_575 ec27420_2864_1_315 Bool.false (nat_lit 255) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.ofEqRev ec27420_2864_1_575 ec27420_2864_1_33 ec27420_2864_1_324 ec27420_2864_1_195 ec27420_2864_1_184 (ec27420_2864_1_578 ec27420_2864_1_50 ec27420_2864_1_33 ec27420_2864_1_476 ec27420_2864_1_577) (ec27420_2864_1_579 ec27420_2864_1_14 ec27420_2864_1_324 ec27420_2864_1_179 ec27420_2864_1_709) (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.Scale.liftUnit Bool.false ec27420_2864_1_310 Bool.false (nat_lit 1000000) (nat_lit 1) ec27420_2864_1_300)))

omit hy in
theorem ec27420_2864_1_908 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters), @LT.lt.{0} Real Real.instLT ec27420_2864_1_288 ec27420_2864_1_95 → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec27420_2864_1_771 P) (Nat.add ec27420_2864_1_415 ec27420_2864_1_355) Bool.true :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) ↦ ec27420_2864_1_785 P ec27420_2864_1_288 ec27420_2864_1_95 ec27420_2864_1_415 ec27420_2864_1_355 (ec27420_2864_1_784 P ec27420_2864_1_277 ec27420_2864_1_402 (nat_lit 100) (ec27420_2864_1_775 P ec27420_2864_1_141 ec27420_2864_1_277 (ec27420_2864_1_676 P) (ec27420_2864_1_842 P))) (ec27420_2864_1_787 P ec27420_2864_1_62 ec27420_2864_1_333 (nat_lit 70) (ec27420_2864_1_854 P))

omit hy in
theorem ec27420_2864_1_909 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec27420_2864_1_771 P) (Nat.add ec27420_2864_1_415 ec27420_2864_1_355) Bool.true :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) ↦ ec27420_2864_1_908 P OAI.NumberTheory.Transcendence.Arith.Scl.Rules.log_two_false.2

omit hy in
theorem ec27420_2864_1_910 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec27420_2864_1_797 P) ec27420_2864_1_637 Bool.false → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec27420_2864_1_797 P) (Nat.add ec27420_2864_1_647 ec27420_2864_1_637) (Bool.or Bool.false Bool.false) :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) ↦ ec27420_2864_1_803 P ec27420_2864_1_647 ec27420_2864_1_637 Bool.false Bool.false (ec27420_2864_1_904 P)

omit hy in
theorem ec27420_2864_1_911 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec27420_2864_1_797 P) (Nat.mul (Nat.succ (nat_lit 65535)) ec27420_2864_1_636) Bool.false :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) ↦ ec27420_2864_1_804 P ec27420_2864_1_636 Bool.false (nat_lit 65535) (ec27420_2864_1_906 P)

omit hy in
theorem ec27420_2864_1_912 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec27420_2864_1_797 P) ec27420_2864_1_662 Bool.false → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec27420_2864_1_797 P) (Nat.add ec27420_2864_1_643 ec27420_2864_1_662) (Bool.or Bool.false Bool.false) :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) ↦ ec27420_2864_1_803 P ec27420_2864_1_643 ec27420_2864_1_662 Bool.false Bool.false (ec27420_2864_1_911 P)

omit hy in
theorem ec27420_2864_1_913 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters), @LT.lt.{0} Real Real.instLT ec27420_2864_1_288 ec27420_2864_1_95 → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec27420_2864_1_766 P) (Nat.add ec27420_2864_1_395 ec27420_2864_1_329) Bool.true :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) ↦ ec27420_2864_1_779 P ec27420_2864_1_288 ec27420_2864_1_95 ec27420_2864_1_395 ec27420_2864_1_329 (ec27420_2864_1_791 P ec27420_2864_1_277 ec27420_2864_1_374 (nat_lit 100) (ec27420_2864_1_772 P ec27420_2864_1_72 ec27420_2864_1_277 (ec27420_2864_1_621 P) (ec27420_2864_1_844 P))) (ec27420_2864_1_780 P ec27420_2864_1_62 ec27420_2864_1_320 (nat_lit 70) (ec27420_2864_1_857 P))

omit hy in
theorem ec27420_2864_1_914 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec27420_2864_1_766 P) (Nat.add ec27420_2864_1_395 ec27420_2864_1_329) Bool.true :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) ↦ ec27420_2864_1_913 P OAI.NumberTheory.Transcendence.Arith.Scl.Rules.log_two_false.2

omit hy in
theorem ec27420_2864_1_915 :
    @LT.lt.{0} Real Real.instLT ec27420_2864_1_104 ec27420_2864_1_347 :=
  ec27420_2864_1_121 ec27420_2864_1_532 (Nat.add ec27420_2864_1_331 ec27420_2864_1_338) ec27420_2864_1_104 ec27420_2864_1_347 ec27420_2864_1_176 (Nat.mul (nat_lit 256) ec27420_2864_1_165) (ec27420_2864_1_580 ec27420_2864_1_62 ec27420_2864_1_124 (nat_lit 3519) (ec27420_2864_1_579 (nat_lit 1) ec27420_2864_1_62 (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.nil (nat_lit 16124)) ec27420_2864_1_737)) (ec27420_2864_1_581 ec27420_2864_1_324 ec27420_2864_1_165 (nat_lit 256) (ec27420_2864_1_578 ec27420_2864_1_14 ec27420_2864_1_324 ec27420_2864_1_179 ec27420_2864_1_709)) (nat_lit 0) (@Eq.refl.{1} Bool Bool.true) ec27420_2864_1_907

omit hy in
theorem ec27420_2864_1_916 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters), @LE.le.{0} Real Real.instLE (ec27420_2864_1_93 P) (ec27420_2864_1_59 P) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec27420_2864_1_797 P) (Nat.add ec27420_2864_1_398 ec27420_2864_1_477) Bool.false :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) ↦ ec27420_2864_1_807 P (ec27420_2864_1_93 P) (ec27420_2864_1_59 P) ec27420_2864_1_398 ec27420_2864_1_477 (ec27420_2864_1_798 P ec27420_2864_1_46 (ec27420_2864_1_93 P) (ec27420_2864_1_505 P) (ec27420_2864_1_860 P)) (ec27420_2864_1_801 P ec27420_2864_1_231 (ec27420_2864_1_59 P) (ec27420_2864_1_707 P) (ec27420_2864_1_843 P))

omit hy in
theorem ec27420_2864_1_917 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters), @LE.le.{0} Real Real.instLE (ec27420_2864_1_269 P) (OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters.X P) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec27420_2864_1_797 P) (Nat.add ec27420_2864_1_435 ec27420_2864_1_442) Bool.false :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) ↦ ec27420_2864_1_807 P (ec27420_2864_1_269 P) (OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters.X P) ec27420_2864_1_435 ec27420_2864_1_442 (ec27420_2864_1_798 P ec27420_2864_1_127 (ec27420_2864_1_269 P) (ec27420_2864_1_645 P) (ec27420_2864_1_856 P)) (ec27420_2864_1_855 P)

omit hy in
theorem ec27420_2864_1_918 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec27420_2864_1_797 P) (Nat.add ec27420_2864_1_435 ec27420_2864_1_442) Bool.false :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) ↦ ec27420_2864_1_917 P (ec27420_2864_1_29 P)

omit hy in
theorem ec27420_2864_1_919 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec27420_2864_1_591 P) (Nat.add ec27420_2864_1_158 ec27420_2864_1_194) Bool.true :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.ofLT (ec27420_2864_1_591 P) ec27420_2864_1_104 ec27420_2864_1_347 ec27420_2864_1_158 ec27420_2864_1_194 (ec27420_2864_1_596 P ec27420_2864_1_62 ec27420_2864_1_138 (nat_lit 3519) (ec27420_2864_1_589 P (nat_lit 1) ec27420_2864_1_62 (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.nil (nat_lit 16124)) (ec27420_2864_1_740 P))) (ec27420_2864_1_593 P ec27420_2864_1_324 ec27420_2864_1_184 (nat_lit 256) (ec27420_2864_1_590 P ec27420_2864_1_14 ec27420_2864_1_324 ec27420_2864_1_179 (ec27420_2864_1_714 P))) ec27420_2864_1_915

omit hy in
theorem ec27420_2864_1_920 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec27420_2864_1_591 P) ec27420_2864_1_341 Bool.false → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec27420_2864_1_591 P) (Nat.add ec27420_2864_1_322 ec27420_2864_1_341) (Bool.or Bool.true Bool.false) :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.sum (ec27420_2864_1_591 P) ec27420_2864_1_322 ec27420_2864_1_341 Bool.true Bool.false (ec27420_2864_1_919 P)

omit hy in
theorem ec27420_2864_1_921 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec27420_2864_1_797 P) (Nat.mul (Nat.succ (nat_lit 188979609599)) ec27420_2864_1_620) Bool.false :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) ↦ ec27420_2864_1_804 P ec27420_2864_1_620 Bool.false (nat_lit 188979609599) (ec27420_2864_1_918 P)

omit hy in
theorem ec27420_2864_1_922 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (n : Nat), @Eq.{1} Bool (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.check (nat_lit 29514790517935282666600) ec27420_2864_1_296 (Nat.add (Nat.add ec27420_2864_1_761 ec27420_2864_1_794) (Nat.mul (Nat.succ n) (Nat.add (ec27420_2864_1_307 ec27420_2864_1_45) (Nat.add ec27420_2864_1_469 ec27420_2864_1_416))))) Bool.true → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 29514790517935282666600) ec27420_2864_1_296 (ec27420_2864_1_763 P)) (Nat.add ec27420_2864_1_761 ec27420_2864_1_794) Bool.true → @LT.lt.{0} Real Real.instLT (ec27420_2864_1_594 P) (ec27420_2864_1_385 P) :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.concludeLT (nat_lit 29514790517935282666600) ec27420_2864_1_296 (ec27420_2864_1_763 P) (Nat.add ec27420_2864_1_761 ec27420_2864_1_794) (ec27420_2864_1_594 P) (ec27420_2864_1_385 P) (Nat.add ec27420_2864_1_469 ec27420_2864_1_416) (ec27420_2864_1_307 ec27420_2864_1_45) (ec27420_2864_1_788 P (ec27420_2864_1_475 P) ec27420_2864_1_290 ec27420_2864_1_469 ec27420_2864_1_416 (ec27420_2864_1_774 P ec27420_2864_1_264 (ec27420_2864_1_475 P) (ec27420_2864_1_733 P) (ec27420_2864_1_817 P)) (ec27420_2864_1_787 P ec27420_2864_1_277 ec27420_2864_1_399 (nat_lit 2) (ec27420_2864_1_774 P ec27420_2864_1_141 ec27420_2864_1_277 (ec27420_2864_1_676 P) (ec27420_2864_1_842 P)))) (ec27420_2864_1_775 P ec27420_2864_1_45 (ec27420_2864_1_385 P) (ec27420_2864_1_507 P) (ec27420_2864_1_848 P))

omit hy in
theorem ec27420_2864_1_923 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters), @Eq.{1} Bool (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.check (nat_lit 29514790517935282666600) ec27420_2864_1_296 (Nat.add (Nat.add ec27420_2864_1_761 ec27420_2864_1_794) (Nat.mul (Nat.succ (nat_lit 49)) (Nat.add (ec27420_2864_1_307 ec27420_2864_1_45) (Nat.add ec27420_2864_1_469 ec27420_2864_1_416))))) Bool.true → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 29514790517935282666600) ec27420_2864_1_296 (ec27420_2864_1_763 P)) (Nat.add ec27420_2864_1_761 ec27420_2864_1_794) Bool.true → @LT.lt.{0} Real Real.instLT (ec27420_2864_1_594 P) (ec27420_2864_1_385 P) :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) ↦ ec27420_2864_1_922 P (nat_lit 49)

omit hy in
theorem ec27420_2864_1_924 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 29514790517935282666600) ec27420_2864_1_296 (ec27420_2864_1_763 P)) (Nat.add ec27420_2864_1_761 ec27420_2864_1_794) Bool.true → @LT.lt.{0} Real Real.instLT (ec27420_2864_1_594 P) (ec27420_2864_1_385 P) :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) ↦ ec27420_2864_1_923 P (@Eq.refl.{1} Bool Bool.true)

omit hy in
theorem ec27420_2864_1_925 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec27420_2864_1_797 P) (Nat.add ec27420_2864_1_398 ec27420_2864_1_477) Bool.false :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) ↦ ec27420_2864_1_916 P (ec27420_2864_1_820 P)

omit hy in
theorem ec27420_2864_1_926 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec27420_2864_1_797 P) (Nat.mul (Nat.succ (nat_lit 19660799)) ec27420_2864_1_616) Bool.false :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) ↦ ec27420_2864_1_804 P ec27420_2864_1_616 Bool.false (nat_lit 19660799) (ec27420_2864_1_925 P)

omit hy in
theorem ec27420_2864_1_927 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec27420_2864_1_797 P) ec27420_2864_1_700 Bool.false → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec27420_2864_1_797 P) (Nat.add ec27420_2864_1_624 ec27420_2864_1_700) (Bool.or Bool.false Bool.false) :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) ↦ ec27420_2864_1_803 P ec27420_2864_1_624 ec27420_2864_1_700 Bool.false Bool.false (ec27420_2864_1_926 P)

omit hy in
theorem ec27420_2864_1_928 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (n : Nat), @Eq.{1} Bool (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.check (nat_lit 18446744073709551695800) ec27420_2864_1_301 (Nat.add (Nat.add ec27420_2864_1_747 ec27420_2864_1_796) (Nat.mul (Nat.succ n) (Nat.add (ec27420_2864_1_304 ec27420_2864_1_10) (Nat.add ec27420_2864_1_463 ec27420_2864_1_403))))) Bool.true → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 18446744073709551695800) ec27420_2864_1_301 (ec27420_2864_1_764 P)) (Nat.add ec27420_2864_1_747 ec27420_2864_1_796) Bool.true → @LT.lt.{0} Real Real.instLT (ec27420_2864_1_592 P) (ec27420_2864_1_385 P) :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) ↦ ec27420_2864_1_873 P (ec27420_2864_1_772 P ec27420_2864_1_10 (ec27420_2864_1_385 P) ec27420_2864_1_161 (ec27420_2864_1_849 P))

omit hy in
theorem ec27420_2864_1_929 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters), @Eq.{1} Bool (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.check (nat_lit 18446744073709551695800) ec27420_2864_1_301 (Nat.add (Nat.add ec27420_2864_1_747 ec27420_2864_1_796) (Nat.mul (Nat.succ (nat_lit 49)) (Nat.add (ec27420_2864_1_304 ec27420_2864_1_10) (Nat.add ec27420_2864_1_463 ec27420_2864_1_403))))) Bool.true → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 18446744073709551695800) ec27420_2864_1_301 (ec27420_2864_1_764 P)) (Nat.add ec27420_2864_1_747 ec27420_2864_1_796) Bool.true → @LT.lt.{0} Real Real.instLT (ec27420_2864_1_592 P) (ec27420_2864_1_385 P) :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) ↦ ec27420_2864_1_928 P (nat_lit 49)

omit hy in
theorem ec27420_2864_1_930 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 18446744073709551695800) ec27420_2864_1_301 (ec27420_2864_1_764 P)) (Nat.add ec27420_2864_1_747 ec27420_2864_1_796) Bool.true → @LT.lt.{0} Real Real.instLT (ec27420_2864_1_592 P) (ec27420_2864_1_385 P) :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) ↦ ec27420_2864_1_929 P (@Eq.refl.{1} Bool Bool.true)

omit hy in
theorem ec27420_2864_1_931 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec27420_2864_1_591 P) (Nat.add ec27420_2864_1_322 ec27420_2864_1_341) (Bool.or Bool.true Bool.false) :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) ↦ ec27420_2864_1_920 P (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.mul (ec27420_2864_1_591 P) ec27420_2864_1_321 Bool.false (nat_lit 255) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.ofLE (ec27420_2864_1_591 P) ec27420_2864_1_324 (ec27420_2864_1_93 P) ec27420_2864_1_165 ec27420_2864_1_210 (ec27420_2864_1_589 P ec27420_2864_1_14 ec27420_2864_1_324 ec27420_2864_1_179 (ec27420_2864_1_714 P)) (ec27420_2864_1_590 P ec27420_2864_1_50 (ec27420_2864_1_93 P) ec27420_2864_1_476 (ec27420_2864_1_588 P)) (OAI.NumberTheory.Transcendence.Arith.Scl.liftLe Bool.false ec27420_2864_1_310 (ec27420_2864_1_60 P) (ec27420_2864_1_336 P) ec27420_2864_1_818)))

omit hy in
theorem ec27420_2864_1_932 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters), @Eq.{1} Real (ec27420_2864_1_366 P) (ec27420_2864_1_52 P) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec27420_2864_1_797 P) (Nat.add ec27420_2864_1_454 ec27420_2864_1_383) Bool.false :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) ↦ ec27420_2864_1_805 P (ec27420_2864_1_52 P) (ec27420_2864_1_366 P) ec27420_2864_1_454 ec27420_2864_1_383 (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.negM (ec27420_2864_1_797 P) (ec27420_2864_1_39 P) ec27420_2864_1_454 (ec27420_2864_1_802 P (OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters.X P) ec27420_2864_1_442 (nat_lit 388) (ec27420_2864_1_855 P))) (ec27420_2864_1_801 P ec27420_2864_1_19 (ec27420_2864_1_366 P) ec27420_2864_1_155 (ec27420_2864_1_861 P))

omit hy in
theorem ec27420_2864_1_933 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters), @Eq.{1} Real (ec27420_2864_1_385 P) (ec27420_2864_1_342 P) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec27420_2864_1_771 P) (Nat.add ec27420_2864_1_595 ec27420_2864_1_354) Bool.false :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) ↦ ec27420_2864_1_885 P (ec27420_2864_1_774 P ec27420_2864_1_45 (ec27420_2864_1_385 P) (ec27420_2864_1_507 P) (ec27420_2864_1_848 P))

omit hy in
theorem ec27420_2864_1_934 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec27420_2864_1_797 P) (Nat.add ec27420_2864_1_454 ec27420_2864_1_383) Bool.false :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) ↦ ec27420_2864_1_932 P (ec27420_2864_1_641 P)

omit hy in
theorem ec27420_2864_1_935 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec27420_2864_1_771 P) (Nat.add ec27420_2864_1_595 ec27420_2864_1_354) Bool.false :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) ↦ ec27420_2864_1_933 P (ec27420_2864_1_691 P)

omit hy in
theorem ec27420_2864_1_936 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec27420_2864_1_797 P) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.add (ec27420_2864_1_269 P) ec27420_2864_1_105) (Nat.add ec27420_2864_1_425 ec27420_2864_1_380) :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.addP (ec27420_2864_1_797 P) (ec27420_2864_1_269 P) ec27420_2864_1_105 ec27420_2864_1_425 ec27420_2864_1_380 (ec27420_2864_1_858 P) (ec27420_2864_1_802 P ec27420_2864_1_62 ec27420_2864_1_348 (nat_lit 1048576) (ec27420_2864_1_864 P))

omit hy in
theorem ec27420_2864_1_937 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters), @LT.lt.{0} Real Real.instLT ec27420_2864_1_113 (ec27420_2864_1_269 P) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec27420_2864_1_797 P) (Nat.add ec27420_2864_1_369 ec27420_2864_1_425) Bool.true :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) ↦ ec27420_2864_1_869 P (ec27420_2864_1_858 P)

omit hy in
theorem ec27420_2864_1_938 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec27420_2864_1_797 P) (Nat.mul (Nat.succ (nat_lit 19660799)) ec27420_2864_1_612) Bool.false :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) ↦ ec27420_2864_1_804 P ec27420_2864_1_612 Bool.false (nat_lit 19660799) (ec27420_2864_1_934 P)

omit hy in
theorem ec27420_2864_1_939 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec27420_2864_1_771 P) (Nat.mul (Nat.succ (nat_lit 49)) ec27420_2864_1_664) Bool.false :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) ↦ ec27420_2864_1_778 P ec27420_2864_1_664 Bool.false (nat_lit 49) (ec27420_2864_1_935 P)

omit hy in
theorem ec27420_2864_1_940 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters), @LT.lt.{0} Real Real.instLT ec27420_2864_1_104 (ec27420_2864_1_137 P) :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) ↦ ec27420_2864_1_121 (ec27420_2864_1_551 P) ec27420_2864_1_533 ec27420_2864_1_104 (ec27420_2864_1_137 P) ec27420_2864_1_176 ec27420_2864_1_234 (ec27420_2864_1_593 P ec27420_2864_1_62 ec27420_2864_1_124 (nat_lit 3519) (ec27420_2864_1_590 P (nat_lit 1) ec27420_2864_1_62 (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.nil (nat_lit 16124)) (ec27420_2864_1_740 P))) (ec27420_2864_1_596 P (ec27420_2864_1_93 P) ec27420_2864_1_195 (nat_lit 256) (ec27420_2864_1_589 P ec27420_2864_1_50 (ec27420_2864_1_93 P) ec27420_2864_1_476 (ec27420_2864_1_588 P))) (nat_lit 0) (@Eq.refl.{1} Bool Bool.true) (ec27420_2864_1_931 P)

omit hy in
theorem ec27420_2864_1_941 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters), @Eq.{1} Real (ec27420_2864_1_385 P) (ec27420_2864_1_342 P) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec27420_2864_1_766 P) (Nat.add ec27420_2864_1_576 ec27420_2864_1_335) Bool.false :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) ↦ ec27420_2864_1_901 P (ec27420_2864_1_768 P ec27420_2864_1_10 (ec27420_2864_1_385 P) ec27420_2864_1_161 (ec27420_2864_1_849 P))

omit hy in
theorem ec27420_2864_1_942 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec27420_2864_1_771 P) ec27420_2864_1_720 Bool.true → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec27420_2864_1_771 P) (Nat.add ec27420_2864_1_667 ec27420_2864_1_720) (Bool.or Bool.false Bool.true) :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) ↦ ec27420_2864_1_790 P ec27420_2864_1_667 ec27420_2864_1_720 Bool.false Bool.true (ec27420_2864_1_939 P)

omit hy in
theorem ec27420_2864_1_943 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec27420_2864_1_797 P) ec27420_2864_1_724 Bool.true → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec27420_2864_1_797 P) (Nat.add ec27420_2864_1_615 ec27420_2864_1_724) (Bool.or Bool.false Bool.true) :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) ↦ ec27420_2864_1_803 P ec27420_2864_1_615 ec27420_2864_1_724 Bool.false Bool.true (ec27420_2864_1_938 P)

omit hy in
theorem ec27420_2864_1_944 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec27420_2864_1_766 P) (Nat.add ec27420_2864_1_576 ec27420_2864_1_335) Bool.false :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) ↦ ec27420_2864_1_941 P (ec27420_2864_1_691 P)

omit hy in
theorem ec27420_2864_1_945 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec27420_2864_1_490 P) (Nat.add ec27420_2864_1_158 ec27420_2864_1_194) Bool.true :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.ofLT (ec27420_2864_1_490 P) ec27420_2864_1_104 (ec27420_2864_1_137 P) ec27420_2864_1_158 ec27420_2864_1_194 (ec27420_2864_1_497 P ec27420_2864_1_62 ec27420_2864_1_138 (nat_lit 3519) (ec27420_2864_1_485 P (nat_lit 1) ec27420_2864_1_62 (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.nil (nat_lit 16124)) (ec27420_2864_1_712 P))) (ec27420_2864_1_501 P (ec27420_2864_1_93 P) ec27420_2864_1_184 (nat_lit 256) (ec27420_2864_1_482 P ec27420_2864_1_14 (ec27420_2864_1_93 P) ec27420_2864_1_179 (ec27420_2864_1_679 P))) (ec27420_2864_1_940 P)

omit hy in
theorem ec27420_2864_1_946 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec27420_2864_1_490 P) ec27420_2864_1_341 Bool.false → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec27420_2864_1_490 P) (Nat.add ec27420_2864_1_322 ec27420_2864_1_341) (Bool.or Bool.true Bool.false) :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.sum (ec27420_2864_1_490 P) ec27420_2864_1_322 ec27420_2864_1_341 Bool.true Bool.false (ec27420_2864_1_945 P)

omit hy in
theorem ec27420_2864_1_947 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters), @LT.lt.{0} Real Real.instLT ec27420_2864_1_99 ec27420_2864_1_288 → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec27420_2864_1_797 P) (Nat.add ec27420_2864_1_379 ec27420_2864_1_426) Bool.true :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) ↦ ec27420_2864_1_870 P (ec27420_2864_1_802 P ec27420_2864_1_277 ec27420_2864_1_410 (nat_lit 100) (ec27420_2864_1_801 P ec27420_2864_1_91 ec27420_2864_1_277 (ec27420_2864_1_572 P) (ec27420_2864_1_859 P)))

omit hy in
theorem ec27420_2864_1_948 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec27420_2864_1_797 P) (Nat.add ec27420_2864_1_379 ec27420_2864_1_426) Bool.true :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) ↦ ec27420_2864_1_947 P OAI.NumberTheory.Transcendence.Arith.Scl.Rules.log_two_false.1

omit hy in
theorem ec27420_2864_1_949 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec27420_2864_1_766 P) (Nat.mul (Nat.succ (nat_lit 49)) ec27420_2864_1_644) Bool.false :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) ↦ ec27420_2864_1_777 P ec27420_2864_1_644 Bool.false (nat_lit 49) (ec27420_2864_1_944 P)

omit hy in
theorem ec27420_2864_1_950 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec27420_2864_1_797 P) (Nat.mul (Nat.succ (nat_lit 196607)) ec27420_2864_1_604) Bool.true :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) ↦ ec27420_2864_1_804 P ec27420_2864_1_604 Bool.true (nat_lit 196607) (ec27420_2864_1_948 P)

omit hy in
theorem ec27420_2864_1_951 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec27420_2864_1_771 P) (Nat.add ec27420_2864_1_609 ec27420_2864_1_631) (Bool.or Bool.false Bool.false) :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) ↦ ec27420_2864_1_884 P (ec27420_2864_1_778 P ec27420_2864_1_628 Bool.false (nat_lit 49) (ec27420_2864_1_781 P (ec27420_2864_1_54 P) (ec27420_2864_1_268 P) ec27420_2864_1_467 ec27420_2864_1_428 (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.negM (ec27420_2864_1_771 P) (ec27420_2864_1_32 P) ec27420_2864_1_467 (ec27420_2864_1_787 P (OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters.X P) ec27420_2864_1_459 (nat_lit 380) (ec27420_2864_1_831 P))) (ec27420_2864_1_774 P ec27420_2864_1_209 (ec27420_2864_1_268 P) (ec27420_2864_1_705 P) (ec27420_2864_1_837 P)) (ec27420_2864_1_553 P)))

omit hy in
theorem ec27420_2864_1_952 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec27420_2864_1_766 P) ec27420_2864_1_716 Bool.true → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec27420_2864_1_766 P) (Nat.add ec27420_2864_1_655 ec27420_2864_1_716) (Bool.or Bool.false Bool.true) :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) ↦ ec27420_2864_1_783 P ec27420_2864_1_655 ec27420_2864_1_716 Bool.false Bool.true (ec27420_2864_1_949 P)

omit hy in
theorem ec27420_2864_1_953 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec27420_2864_1_797 P) ec27420_2864_1_674 Bool.true → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec27420_2864_1_797 P) (Nat.add ec27420_2864_1_610 ec27420_2864_1_674) (Bool.or Bool.true Bool.true) :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) ↦ ec27420_2864_1_803 P ec27420_2864_1_610 ec27420_2864_1_674 Bool.true Bool.true (ec27420_2864_1_950 P)

omit hy in
theorem ec27420_2864_1_954 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters), @LE.le.{0} Real Real.instLE (ec27420_2864_1_483 P ec27420_2864_1_298) (ec27420_2864_1_93 P) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec27420_2864_1_797 P) (Nat.add ec27420_2864_1_638 ec27420_2864_1_397) Bool.false :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) ↦ ec27420_2864_1_899 P (ec27420_2864_1_801 P ec27420_2864_1_46 (ec27420_2864_1_93 P) (ec27420_2864_1_505 P) (ec27420_2864_1_860 P))

omit hy in
theorem ec27420_2864_1_955 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec27420_2864_1_490 P) (Nat.add ec27420_2864_1_322 ec27420_2864_1_341) (Bool.or Bool.true Bool.false) :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) ↦ ec27420_2864_1_946 P (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.mul (ec27420_2864_1_490 P) ec27420_2864_1_321 Bool.false (nat_lit 255) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.ofLE (ec27420_2864_1_490 P) (ec27420_2864_1_93 P) (ec27420_2864_1_59 P) ec27420_2864_1_165 ec27420_2864_1_210 (ec27420_2864_1_485 P ec27420_2864_1_14 (ec27420_2864_1_93 P) ec27420_2864_1_179 (ec27420_2864_1_679 P)) (ec27420_2864_1_482 P ec27420_2864_1_50 (ec27420_2864_1_59 P) (ec27420_2864_1_291 P) (ec27420_2864_1_486 P)) (ec27420_2864_1_820 P)))

omit hy in
theorem ec27420_2864_1_956 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec27420_2864_1_771 P) (Nat.add ec27420_2864_1_613 ec27420_2864_1_607) (Bool.or Bool.false Bool.false) :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) ↦ ec27420_2864_1_790 P ec27420_2864_1_613 ec27420_2864_1_607 Bool.false Bool.false (ec27420_2864_1_778 P ec27420_2864_1_606 Bool.false (nat_lit 49) (ec27420_2864_1_776 P (ec27420_2864_1_406 P) (ec27420_2864_1_366 P) ec27420_2864_1_498 ec27420_2864_1_323 (ec27420_2864_1_775 P ec27420_2864_1_275 (ec27420_2864_1_406 P) (ec27420_2864_1_748 P) (ec27420_2864_1_767 P)) (ec27420_2864_1_774 P (nat_lit 1) (ec27420_2864_1_366 P) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.nil (nat_lit 29514790517935282666600)) (ec27420_2864_1_853 P)) (ec27420_2864_1_394 P))) (ec27420_2864_1_886 P)

omit hy in
theorem ec27420_2864_1_957 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters), @LT.lt.{0} Real Real.instLT ec27420_2864_1_104 (ec27420_2864_1_75 P) :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) ↦ ec27420_2864_1_121 (ec27420_2864_1_409 P) ec27420_2864_1_533 ec27420_2864_1_104 (ec27420_2864_1_75 P) ec27420_2864_1_176 ec27420_2864_1_234 (ec27420_2864_1_501 P ec27420_2864_1_62 ec27420_2864_1_124 (nat_lit 3519) (ec27420_2864_1_482 P (nat_lit 1) ec27420_2864_1_62 (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.nil (nat_lit 16124)) (ec27420_2864_1_712 P))) (ec27420_2864_1_497 P (ec27420_2864_1_59 P) ec27420_2864_1_195 (nat_lit 256) (ec27420_2864_1_485 P ec27420_2864_1_50 (ec27420_2864_1_59 P) (ec27420_2864_1_291 P) (ec27420_2864_1_486 P))) (nat_lit 0) (@Eq.refl.{1} Bool Bool.true) (ec27420_2864_1_955 P)

omit hy in
theorem ec27420_2864_1_958 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec27420_2864_1_771 P) (Nat.add ec27420_2864_1_389 ec27420_2864_1_584) (Bool.or Bool.true Bool.true) :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) ↦ ec27420_2864_1_790 P ec27420_2864_1_389 ec27420_2864_1_584 Bool.true Bool.true (ec27420_2864_1_778 P ec27420_2864_1_359 Bool.true (nat_lit 7378697629483820646329) (ec27420_2864_1_785 P OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.zero ec27420_2864_1_62 (nat_lit 0) ec27420_2864_1_333 (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.zeroM (ec27420_2864_1_771 P)) (ec27420_2864_1_854 P) OAI.NumberTheory.Transcendence.Arith.Scl.Rules.one_rule)) (ec27420_2864_1_909 P)

omit hy in
theorem ec27420_2864_1_959 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec27420_2864_1_766 P) (Nat.add ec27420_2864_1_598 ec27420_2864_1_623) (Bool.or Bool.false Bool.false) :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) ↦ ec27420_2864_1_900 P (ec27420_2864_1_777 P ec27420_2864_1_617 Bool.false (nat_lit 49) (ec27420_2864_1_786 P (ec27420_2864_1_54 P) (ec27420_2864_1_268 P) ec27420_2864_1_457 ec27420_2864_1_411 (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.negM (ec27420_2864_1_766 P) (ec27420_2864_1_32 P) ec27420_2864_1_457 (ec27420_2864_1_780 P (OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters.X P) ec27420_2864_1_438 (nat_lit 380) (ec27420_2864_1_835 P))) (ec27420_2864_1_768 P ec27420_2864_1_172 (ec27420_2864_1_268 P) (ec27420_2864_1_682 P) (ec27420_2864_1_838 P)) (ec27420_2864_1_553 P)))

omit hy in
theorem ec27420_2864_1_960 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec27420_2864_1_771 P) ec27420_2864_1_742 Bool.true → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec27420_2864_1_771 P) (Nat.add ec27420_2864_1_692 ec27420_2864_1_742) (Bool.or Bool.false Bool.true) :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) ↦ ec27420_2864_1_790 P ec27420_2864_1_692 ec27420_2864_1_742 Bool.false Bool.true (ec27420_2864_1_956 P)

omit hy in
theorem ec27420_2864_1_961 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec27420_2864_1_566 P) (Nat.add ec27420_2864_1_177 ec27420_2864_1_240) Bool.true :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.ofLT (ec27420_2864_1_566 P) ec27420_2864_1_104 (ec27420_2864_1_75 P) ec27420_2864_1_177 ec27420_2864_1_240 (ec27420_2864_1_569 P ec27420_2864_1_62 ec27420_2864_1_135 (nat_lit 3519) (ec27420_2864_1_567 P (nat_lit 1) ec27420_2864_1_62 (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.nil (nat_lit 4531024)) (ec27420_2864_1_734 P))) (ec27420_2864_1_570 P (ec27420_2864_1_59 P) ec27420_2864_1_198 (nat_lit 256) (ec27420_2864_1_565 P ec27420_2864_1_55 (ec27420_2864_1_59 P) (ec27420_2864_1_437 P) (ec27420_2864_1_564 P))) (ec27420_2864_1_957 P)

omit hy in
theorem ec27420_2864_1_962 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec27420_2864_1_566 P) (Nat.mul (Nat.succ (nat_lit 299)) ec27420_2864_1_326) Bool.true :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) ↦ ec27420_2864_1_568 P ec27420_2864_1_326 Bool.true (nat_lit 299) (ec27420_2864_1_961 P)

omit hy in
theorem ec27420_2864_1_963 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec27420_2864_1_771 P) ec27420_2864_1_730 Bool.false → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec27420_2864_1_771 P) (Nat.add ec27420_2864_1_666 ec27420_2864_1_730) (Bool.or Bool.true Bool.false) :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) ↦ ec27420_2864_1_790 P ec27420_2864_1_666 ec27420_2864_1_730 Bool.true Bool.false (ec27420_2864_1_958 P)

omit hy in
theorem ec27420_2864_1_964 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec27420_2864_1_566 P) ec27420_2864_1_361 Bool.false → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec27420_2864_1_566 P) (Nat.add ec27420_2864_1_362 ec27420_2864_1_361) (Bool.or Bool.true Bool.false) :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.sum (ec27420_2864_1_566 P) ec27420_2864_1_362 ec27420_2864_1_361 Bool.true Bool.false (ec27420_2864_1_962 P)

omit hy in
theorem ec27420_2864_1_965 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec27420_2864_1_766 P) (Nat.add ec27420_2864_1_364 ec27420_2864_1_571) (Bool.or Bool.true Bool.true) :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) ↦ ec27420_2864_1_783 P ec27420_2864_1_364 ec27420_2864_1_571 Bool.true Bool.true (ec27420_2864_1_777 P ec27420_2864_1_330 Bool.true (nat_lit 4611686018427387903929) (ec27420_2864_1_779 P OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.zero ec27420_2864_1_62 (nat_lit 0) ec27420_2864_1_320 (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.zeroM (ec27420_2864_1_766 P)) (ec27420_2864_1_857 P) OAI.NumberTheory.Transcendence.Arith.Scl.Rules.one_rule)) (ec27420_2864_1_914 P)

omit hy in
theorem ec27420_2864_1_966 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec27420_2864_1_566 P) (Nat.add ec27420_2864_1_362 ec27420_2864_1_361) (Bool.or Bool.true Bool.false) :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) ↦ ec27420_2864_1_964 P (ec27420_2864_1_568 P ec27420_2864_1_334 Bool.false (nat_lit 255) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.ofEqRev (ec27420_2864_1_566 P) (ec27420_2864_1_80 P) (ec27420_2864_1_284 P) ec27420_2864_1_237 ec27420_2864_1_181 (ec27420_2864_1_569 P (ec27420_2864_1_59 P) ec27420_2864_1_217 (nat_lit 300) (ec27420_2864_1_567 P ec27420_2864_1_55 (ec27420_2864_1_59 P) (ec27420_2864_1_437 P) (ec27420_2864_1_564 P))) (ec27420_2864_1_565 P ec27420_2864_1_27 (ec27420_2864_1_284 P) ec27420_2864_1_175 (ec27420_2864_1_704 P)) (ec27420_2864_1_222 P)))

omit hy in
theorem ec27420_2864_1_967 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec27420_2864_1_766 P) ec27420_2864_1_725 Bool.false → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec27420_2864_1_766 P) (Nat.add ec27420_2864_1_646 ec27420_2864_1_725) (Bool.or Bool.true Bool.false) :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) ↦ ec27420_2864_1_783 P ec27420_2864_1_646 ec27420_2864_1_725 Bool.true Bool.false (ec27420_2864_1_965 P)

omit hy in
theorem ec27420_2864_1_968 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec27420_2864_1_797 P) (Nat.add ec27420_2864_1_643 ec27420_2864_1_662) (Bool.or Bool.false Bool.false) :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) ↦ ec27420_2864_1_912 P (ec27420_2864_1_804 P ec27420_2864_1_649 Bool.false (nat_lit 19660799) (ec27420_2864_1_805 P (ec27420_2864_1_340 P) (ec27420_2864_1_375 P) ec27420_2864_1_509 ec27420_2864_1_496 (ec27420_2864_1_798 P ec27420_2864_1_260 (ec27420_2864_1_340 P) (ec27420_2864_1_731 P) (ec27420_2864_1_834 P)) (ec27420_2864_1_801 P ec27420_2864_1_243 (ec27420_2864_1_375 P) (ec27420_2864_1_718 P) (ec27420_2864_1_840 P)) (ec27420_2864_1_345 P).2))

omit hy in
theorem ec27420_2864_1_969 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters), @LT.lt.{0} Real Real.instLT ec27420_2864_1_109 (ec27420_2864_1_305 P) :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.concludeLT (nat_lit 4531024) ec27420_2864_1_78 (ec27420_2864_1_520 P) (Nat.add ec27420_2864_1_362 ec27420_2864_1_361) ec27420_2864_1_109 (ec27420_2864_1_305 P) (Nat.mul (nat_lit 263925) ec27420_2864_1_117) (Nat.mul (nat_lit 64) ec27420_2864_1_187) (ec27420_2864_1_570 P ec27420_2864_1_62 ec27420_2864_1_117 (nat_lit 263925) (ec27420_2864_1_565 P (nat_lit 1) ec27420_2864_1_62 (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.nil (nat_lit 4531024)) (ec27420_2864_1_734 P))) (ec27420_2864_1_569 P (ec27420_2864_1_284 P) ec27420_2864_1_187 (nat_lit 64) (ec27420_2864_1_567 P ec27420_2864_1_27 (ec27420_2864_1_284 P) ec27420_2864_1_175 (ec27420_2864_1_704 P))) (nat_lit 3) (@Eq.refl.{1} Bool Bool.true) (ec27420_2864_1_966 P)

omit hy in
theorem ec27420_2864_1_970 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec27420_2864_1_797 P) ec27420_2864_1_710 Bool.false → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec27420_2864_1_797 P) (Nat.add ec27420_2864_1_713 ec27420_2864_1_710) (Bool.or Bool.false Bool.false) :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) ↦ ec27420_2864_1_803 P ec27420_2864_1_713 ec27420_2864_1_710 Bool.false Bool.false (ec27420_2864_1_968 P)

omit hy in
theorem ec27420_2864_1_971 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec27420_2864_1_797 P) (Nat.add ec27420_2864_1_647 ec27420_2864_1_637) (Bool.or Bool.false Bool.false) :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) ↦ ec27420_2864_1_910 P (ec27420_2864_1_893 P)

omit hy in
theorem ec27420_2864_1_972 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters), @LT.lt.{0} Real Real.instLT (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale (nat_lit 65536) (ec27420_2864_1_284 P)) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.add (ec27420_2864_1_269 P) ec27420_2864_1_105) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec27420_2864_1_797 P) (Nat.add ec27420_2864_1_471 ec27420_2864_1_601) Bool.true :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) ↦ ec27420_2864_1_806 P (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale (nat_lit 65536) (ec27420_2864_1_284 P)) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.add (ec27420_2864_1_269 P) ec27420_2864_1_105) ec27420_2864_1_471 ec27420_2864_1_601 (ec27420_2864_1_809 P (ec27420_2864_1_284 P) ec27420_2864_1_464 (nat_lit 65536) (ec27420_2864_1_798 P ec27420_2864_1_196 (ec27420_2864_1_284 P) (ec27420_2864_1_690 P) (ec27420_2864_1_846 P))) (ec27420_2864_1_936 P)

omit hy in
theorem ec27420_2864_1_973 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec27420_2864_1_797 P) (Nat.add ec27420_2864_1_471 ec27420_2864_1_601) Bool.true :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) ↦ ec27420_2864_1_972 P ((OAI.NumberTheory.Transcendence.Arith.Scl.Rules.log_rules Bool.false (ec27420_2864_1_269 P)).2.1 (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.powEvenRules (ec27420_2864_1_4 P) ec27420_2864_1_49 (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.powEven (nat_lit 150))).1)

omit hy in
theorem ec27420_2864_1_974 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec27420_2864_1_652 P) (Nat.add ec27420_2864_1_216 ec27420_2864_1_262) Bool.true :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) ↦ ec27420_2864_1_661 P ec27420_2864_1_109 (ec27420_2864_1_305 P) ec27420_2864_1_216 ec27420_2864_1_262 (ec27420_2864_1_658 P ec27420_2864_1_62 ec27420_2864_1_156 (nat_lit 263925) (ec27420_2864_1_651 P (nat_lit 1) ec27420_2864_1_62 (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.nil (nat_lit 10725960)) (ec27420_2864_1_811 P))) (ec27420_2864_1_657 P (ec27420_2864_1_284 P) ec27420_2864_1_252 (nat_lit 64) (ec27420_2864_1_653 P ec27420_2864_1_73 (ec27420_2864_1_284 P) ec27420_2864_1_525 (ec27420_2864_1_650 P))) (ec27420_2864_1_969 P)

omit hy in
theorem ec27420_2864_1_975 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec27420_2864_1_652 P) (Nat.mul (Nat.succ (nat_lit 9)) ec27420_2864_1_396) Bool.true :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) ↦ ec27420_2864_1_656 P ec27420_2864_1_396 Bool.true (nat_lit 9) (ec27420_2864_1_974 P)

omit hy in
theorem ec27420_2864_1_976 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec27420_2864_1_652 P) ec27420_2864_1_242 Bool.true → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec27420_2864_1_652 P) (Nat.add ec27420_2864_1_419 ec27420_2864_1_242) (Bool.or Bool.true Bool.true) :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) ↦ ec27420_2864_1_659 P ec27420_2864_1_419 ec27420_2864_1_242 Bool.true Bool.true (ec27420_2864_1_975 P)

omit hy in
theorem ec27420_2864_1_977 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec27420_2864_1_797 P) (Nat.add ec27420_2864_1_624 ec27420_2864_1_700) (Bool.or Bool.false Bool.false) :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) ↦ ec27420_2864_1_927 P (ec27420_2864_1_804 P ec27420_2864_1_696 Bool.false (nat_lit 19660799) (ec27420_2864_1_805 P (ec27420_2864_1_440 P) (ec27420_2864_1_475 P) ec27420_2864_1_669 ec27420_2864_1_524 (ec27420_2864_1_808 P (ec27420_2864_1_406 P) (ec27420_2864_1_37 P) ec27420_2864_1_529 ec27420_2864_1_517 (ec27420_2864_1_798 P ec27420_2864_1_318 (ec27420_2864_1_406 P) (ec27420_2864_1_765 P) (ec27420_2864_1_799 P)) (ec27420_2864_1_798 P ec27420_2864_1_282 (ec27420_2864_1_37 P) (ec27420_2864_1_741 P) (ec27420_2864_1_828 P))) (ec27420_2864_1_801 P ec27420_2864_1_297 (ec27420_2864_1_475 P) (ec27420_2864_1_746 P) (ec27420_2864_1_821 P)) (ec27420_2864_1_708 P)))

omit hy in
theorem ec27420_2864_1_978 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec27420_2864_1_652 P) (Nat.add ec27420_2864_1_419 ec27420_2864_1_242) (Bool.or Bool.true Bool.true) :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) ↦ ec27420_2864_1_976 P (ec27420_2864_1_656 P ec27420_2864_1_200 Bool.true (nat_lit 2610577) (ec27420_2864_1_661 P OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.zero ec27420_2864_1_62 (nat_lit 0) ec27420_2864_1_173 (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.zeroM (ec27420_2864_1_652 P)) (ec27420_2864_1_813 P) OAI.NumberTheory.Transcendence.Arith.Scl.Rules.one_rule))

omit hy in
theorem ec27420_2864_1_979 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec27420_2864_1_797 P) (Nat.add ec27420_2864_1_407 ec27420_2864_1_625) (Bool.or Bool.true Bool.false) :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) ↦ ec27420_2864_1_892 P (ec27420_2864_1_921 P)

omit hy in
theorem ec27420_2864_1_980 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec27420_2864_1_797 P) ec27420_2864_1_719 Bool.true → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec27420_2864_1_797 P) (Nat.add ec27420_2864_1_728 ec27420_2864_1_719) (Bool.or Bool.false Bool.true) :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) ↦ ec27420_2864_1_803 P ec27420_2864_1_728 ec27420_2864_1_719 Bool.false Bool.true (ec27420_2864_1_977 P)

omit hy in
theorem ec27420_2864_1_981 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec27420_2864_1_771 P) (Nat.add ec27420_2864_1_632 ec27420_2864_1_699) (Bool.or Bool.false Bool.false) :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) ↦ ec27420_2864_1_790 P ec27420_2864_1_632 ec27420_2864_1_699 Bool.false Bool.false (ec27420_2864_1_778 P ec27420_2864_1_626 Bool.false (nat_lit 399) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.ofLE (ec27420_2864_1_771 P) (ec27420_2864_1_269 P) (OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters.X P) ec27420_2864_1_439 ec27420_2864_1_459 (ec27420_2864_1_775 P ec27420_2864_1_235 (ec27420_2864_1_269 P) (ec27420_2864_1_721 P) (ec27420_2864_1_830 P)) (ec27420_2864_1_831 P) (ec27420_2864_1_29 P))) (ec27420_2864_1_951 P)

omit hy in
theorem ec27420_2864_1_982 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec27420_2864_1_652 P) (Nat.add ec27420_2864_1_527 ec27420_2864_1_531) (Bool.or Bool.true Bool.true) :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) ↦ ec27420_2864_1_659 P ec27420_2864_1_527 ec27420_2864_1_531 Bool.true Bool.true (ec27420_2864_1_659 P ec27420_2864_1_254 ec27420_2864_1_405 Bool.false Bool.true (ec27420_2864_1_656 P ec27420_2864_1_239 Bool.false (nat_lit 639) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.ofLE (ec27420_2864_1_652 P) ec27420_2864_1_97 OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.zero ec27420_2864_1_201 (nat_lit 0) (ec27420_2864_1_651 P ec27420_2864_1_7 ec27420_2864_1_97 ec27420_2864_1_157 (ec27420_2864_1_792 P)) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.zeroP (ec27420_2864_1_652 P)) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.eqLe ec27420_2864_1_97 OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.zero (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.log_one_rule Bool.false)))) (ec27420_2864_1_656 P ec27420_2864_1_370 Bool.true (nat_lit 4095) (ec27420_2864_1_661 P ec27420_2864_1_294 ec27420_2864_1_101 ec27420_2864_1_249 ec27420_2864_1_203 (ec27420_2864_1_658 P ec27420_2864_1_277 ec27420_2864_1_236 (nat_lit 10) (ec27420_2864_1_651 P ec27420_2864_1_42 ec27420_2864_1_277 ec27420_2864_1_303 (ec27420_2864_1_735 P))) (ec27420_2864_1_657 P ec27420_2864_1_62 ec27420_2864_1_173 (nat_lit 7) (ec27420_2864_1_813 P)) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.concludeLT (nat_lit 680) ec27420_2864_1_56 ec27420_2864_1_433 (Nat.add ec27420_2864_1_160 ec27420_2864_1_118) ec27420_2864_1_294 ec27420_2864_1_101 (Nat.mul (nat_lit 10) ec27420_2864_1_142) (Nat.mul (nat_lit 7) ec27420_2864_1_81) (ec27420_2864_1_493 ec27420_2864_1_277 ec27420_2864_1_142 (nat_lit 10) (ec27420_2864_1_491 ec27420_2864_1_25 ec27420_2864_1_277 ec27420_2864_1_162 ec27420_2864_1_489)) (ec27420_2864_1_499 ec27420_2864_1_62 ec27420_2864_1_81 (nat_lit 7) (ec27420_2864_1_487 (nat_lit 1) ec27420_2864_1_62 (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.nil (nat_lit 680)) ec27420_2864_1_684)) (nat_lit 9) (@Eq.refl.{1} Bool Bool.true) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.ofLT ec27420_2864_1_481 ec27420_2864_1_288 ec27420_2864_1_95 ec27420_2864_1_160 ec27420_2864_1_118 (ec27420_2864_1_499 ec27420_2864_1_277 ec27420_2864_1_139 (nat_lit 100) (ec27420_2864_1_487 ec27420_2864_1_25 ec27420_2864_1_277 ec27420_2864_1_162 ec27420_2864_1_489)) (ec27420_2864_1_493 ec27420_2864_1_62 ec27420_2864_1_77 (nat_lit 70) (ec27420_2864_1_491 (nat_lit 1) ec27420_2864_1_62 (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.nil (nat_lit 680)) ec27420_2864_1_684)) OAI.NumberTheory.Transcendence.Arith.Scl.Rules.log_two_false.2))))) (ec27420_2864_1_978 P)

omit hy in
theorem ec27420_2864_1_983 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec27420_2864_1_766 P) (Nat.add ec27420_2864_1_622 ec27420_2864_1_693) (Bool.or Bool.false Bool.false) :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) ↦ ec27420_2864_1_783 P ec27420_2864_1_622 ec27420_2864_1_693 Bool.false Bool.false (ec27420_2864_1_777 P ec27420_2864_1_618 Bool.false (nat_lit 249) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.ofLE (ec27420_2864_1_766 P) (ec27420_2864_1_269 P) (OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters.X P) ec27420_2864_1_427 ec27420_2864_1_438 (ec27420_2864_1_772 P ec27420_2864_1_202 (ec27420_2864_1_269 P) (ec27420_2864_1_698 P) (ec27420_2864_1_836 P)) (ec27420_2864_1_835 P) (ec27420_2864_1_29 P))) (ec27420_2864_1_959 P)

omit hy in
theorem ec27420_2864_1_984 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters), @LT.lt.{0} Real Real.instLT ec27420_2864_1_386 (ec27420_2864_1_284 P) :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.concludeLT (nat_lit 10725960) ec27420_2864_1_122 (ec27420_2864_1_629 P) (Nat.add ec27420_2864_1_527 ec27420_2864_1_531) ec27420_2864_1_386 (ec27420_2864_1_284 P) (Nat.add ec27420_2864_1_212 ec27420_2864_1_244) (ec27420_2864_1_152 ec27420_2864_1_73) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.addP (ec27420_2864_1_652 P) ec27420_2864_1_97 ec27420_2864_1_299 ec27420_2864_1_212 ec27420_2864_1_244 (ec27420_2864_1_653 P ec27420_2864_1_7 ec27420_2864_1_97 ec27420_2864_1_157 (ec27420_2864_1_792 P)) (ec27420_2864_1_657 P ec27420_2864_1_277 ec27420_2864_1_232 (nat_lit 64) (ec27420_2864_1_653 P ec27420_2864_1_42 ec27420_2864_1_277 ec27420_2864_1_303 (ec27420_2864_1_735 P)))) (ec27420_2864_1_651 P ec27420_2864_1_73 (ec27420_2864_1_284 P) ec27420_2864_1_525 (ec27420_2864_1_650 P)) (nat_lit 639) (@Eq.refl.{1} Bool Bool.true) (ec27420_2864_1_982 P)

omit hy in
theorem ec27420_2864_1_985 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters), OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.le (ec27420_2864_1_269 P) ec27420_2864_1_113 → False :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.revLe (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.le (ec27420_2864_1_269 P) ec27420_2864_1_113) (ec27420_2864_1_284 P) ec27420_2864_1_386 (ec27420_2864_1_48 (nat_lit 64) (ec27420_2864_1_269 P) ec27420_2864_1_62 ((ec27420_2864_1_218 P).1 (OAI.NumberTheory.Transcendence.Arith.Scl.chainSW OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.zero (ec27420_2864_1_60 P) (ec27420_2864_1_4 P) (ec27420_2864_1_819 P) (ec27420_2864_1_2 P)))) (ec27420_2864_1_984 P)

omit hy in
theorem ec27420_2864_1_986 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters), @LT.lt.{0} Real Real.instLT ec27420_2864_1_113 (ec27420_2864_1_269 P) :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.notLe (ec27420_2864_1_269 P) ec27420_2864_1_113 (ec27420_2864_1_985 P)

omit hy in
theorem ec27420_2864_1_987 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec27420_2864_1_797 P) (Nat.add ec27420_2864_1_665 ec27420_2864_1_672) (Bool.or Bool.false Bool.true) :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) ↦ ec27420_2864_1_803 P ec27420_2864_1_665 ec27420_2864_1_672 Bool.false Bool.true (ec27420_2864_1_804 P ec27420_2864_1_660 Bool.false (nat_lit 19660799) (ec27420_2864_1_807 P (ec27420_2864_1_375 P) (ec27420_2864_1_37 P) ec27420_2864_1_500 ec27420_2864_1_519 (ec27420_2864_1_798 P ec27420_2864_1_243 (ec27420_2864_1_375 P) (ec27420_2864_1_718 P) (ec27420_2864_1_840 P)) (ec27420_2864_1_801 P ec27420_2864_1_282 (ec27420_2864_1_37 P) (ec27420_2864_1_741 P) (ec27420_2864_1_828 P)) (OAI.NumberTheory.Transcendence.Arith.Scl.liftLe Bool.false (ec27420_2864_1_353 P) (OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters.H P) (ec27420_2864_1_30 P) (ec27420_2864_1_360 P)))) (ec27420_2864_1_973 P)

omit hy in
theorem ec27420_2864_1_988 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec27420_2864_1_771 P) (Nat.add ec27420_2864_1_352 ec27420_2864_1_445) Bool.true :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) ↦ ec27420_2864_1_876 P (ec27420_2864_1_986 P)

omit hy in
theorem ec27420_2864_1_989 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec27420_2864_1_771 P) (Nat.mul (Nat.succ (nat_lit 399)) ec27420_2864_1_603) Bool.true :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) ↦ ec27420_2864_1_778 P ec27420_2864_1_603 Bool.true (nat_lit 399) (ec27420_2864_1_988 P)

omit hy in
theorem ec27420_2864_1_990 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec27420_2864_1_766 P) (Nat.add ec27420_2864_1_327 ec27420_2864_1_434) Bool.true :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) ↦ ec27420_2864_1_895 P (ec27420_2864_1_986 P)

omit hy in
theorem ec27420_2864_1_991 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec27420_2864_1_766 P) (Nat.mul (Nat.succ (nat_lit 249)) ec27420_2864_1_582) Bool.true :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) ↦ ec27420_2864_1_777 P ec27420_2864_1_582 Bool.true (nat_lit 249) (ec27420_2864_1_990 P)

omit hy in
theorem ec27420_2864_1_992 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec27420_2864_1_797 P) (Nat.add ec27420_2864_1_610 ec27420_2864_1_674) (Bool.or Bool.true Bool.true) :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) ↦ ec27420_2864_1_953 P (ec27420_2864_1_979 P)

omit hy in
theorem ec27420_2864_1_993 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec27420_2864_1_797 P) ec27420_2864_1_762 Bool.false → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec27420_2864_1_797 P) (Nat.add ec27420_2864_1_715 ec27420_2864_1_762) (Bool.or Bool.true Bool.false) :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) ↦ ec27420_2864_1_803 P ec27420_2864_1_715 ec27420_2864_1_762 Bool.true Bool.false (ec27420_2864_1_992 P)

omit hy in
theorem ec27420_2864_1_994 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec27420_2864_1_797 P) (Nat.add ec27420_2864_1_713 ec27420_2864_1_710) (Bool.or Bool.false Bool.false) :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) ↦ ec27420_2864_1_970 P (ec27420_2864_1_971 P)

omit hy in
theorem ec27420_2864_1_995 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec27420_2864_1_771 P) (Nat.add ec27420_2864_1_666 ec27420_2864_1_730) (Bool.or Bool.true Bool.false) :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) ↦ ec27420_2864_1_963 P (ec27420_2864_1_981 P)

omit hy in
theorem ec27420_2864_1_996 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec27420_2864_1_771 P) ec27420_2864_1_794 Bool.true → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec27420_2864_1_771 P) (Nat.add ec27420_2864_1_761 ec27420_2864_1_794) (Bool.or Bool.true Bool.true) :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) ↦ ec27420_2864_1_790 P ec27420_2864_1_761 ec27420_2864_1_794 Bool.true Bool.true (ec27420_2864_1_995 P)

omit hy in
theorem ec27420_2864_1_997 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec27420_2864_1_797 P) (Nat.add ec27420_2864_1_369 ec27420_2864_1_425) Bool.true :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) ↦ ec27420_2864_1_937 P (ec27420_2864_1_986 P)

omit hy in
theorem ec27420_2864_1_998 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec27420_2864_1_797 P) (Nat.mul (Nat.succ (nat_lit 188979609598)) ec27420_2864_1_602) Bool.true :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) ↦ ec27420_2864_1_804 P ec27420_2864_1_602 Bool.true (nat_lit 188979609598) (ec27420_2864_1_997 P)

omit hy in
theorem ec27420_2864_1_999 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec27420_2864_1_797 P) ec27420_2864_1_686 Bool.false → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec27420_2864_1_797 P) (Nat.add ec27420_2864_1_608 ec27420_2864_1_686) (Bool.or Bool.true Bool.false) :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) ↦ ec27420_2864_1_803 P ec27420_2864_1_608 ec27420_2864_1_686 Bool.true Bool.false (ec27420_2864_1_998 P)

omit hy in
theorem ec27420_2864_1_1000 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec27420_2864_1_797 P) (Nat.add ec27420_2864_1_615 ec27420_2864_1_724) (Bool.or Bool.false Bool.true) :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) ↦ ec27420_2864_1_943 P (ec27420_2864_1_987 P)

omit hy in
theorem ec27420_2864_1_1001 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec27420_2864_1_766 P) (Nat.add ec27420_2864_1_646 ec27420_2864_1_725) (Bool.or Bool.true Bool.false) :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) ↦ ec27420_2864_1_967 P (ec27420_2864_1_983 P)

omit hy in
theorem ec27420_2864_1_1002 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec27420_2864_1_797 P) ec27420_2864_1_793 Bool.true → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec27420_2864_1_797 P) (Nat.add ec27420_2864_1_739 ec27420_2864_1_793) (Bool.or Bool.true Bool.true) :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) ↦ ec27420_2864_1_803 P ec27420_2864_1_739 ec27420_2864_1_793 Bool.true Bool.true (ec27420_2864_1_1000 P)

omit hy in
theorem ec27420_2864_1_1003 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec27420_2864_1_766 P) ec27420_2864_1_796 Bool.true → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec27420_2864_1_766 P) (Nat.add ec27420_2864_1_747 ec27420_2864_1_796) (Bool.or Bool.true Bool.true) :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) ↦ ec27420_2864_1_783 P ec27420_2864_1_747 ec27420_2864_1_796 Bool.true Bool.true (ec27420_2864_1_1001 P)

omit hy in
theorem ec27420_2864_1_1004 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec27420_2864_1_771 P) (Nat.add ec27420_2864_1_687 ec27420_2864_1_611) (Bool.or Bool.false Bool.true) :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) ↦ ec27420_2864_1_790 P ec27420_2864_1_687 ec27420_2864_1_611 Bool.false Bool.true (ec27420_2864_1_778 P ec27420_2864_1_685 Bool.false (nat_lit 49) (ec27420_2864_1_776 P (ec27420_2864_1_475 P) (ec27420_2864_1_440 P) ec27420_2864_1_473 ec27420_2864_1_627 (ec27420_2864_1_775 P ec27420_2864_1_264 (ec27420_2864_1_475 P) (ec27420_2864_1_733 P) (ec27420_2864_1_817 P)) (ec27420_2864_1_788 P (ec27420_2864_1_406 P) (ec27420_2864_1_37 P) ec27420_2864_1_503 ec27420_2864_1_408 (ec27420_2864_1_774 P ec27420_2864_1_275 (ec27420_2864_1_406 P) (ec27420_2864_1_748 P) (ec27420_2864_1_767 P)) (ec27420_2864_1_774 P ec27420_2864_1_163 (ec27420_2864_1_37 P) (ec27420_2864_1_694 P) (ec27420_2864_1_839 P))) (ec27420_2864_1_708 P))) (ec27420_2864_1_989 P)

omit hy in
theorem ec27420_2864_1_1005 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec27420_2864_1_766 P) (Nat.add ec27420_2864_1_680 ec27420_2864_1_597) (Bool.or Bool.false Bool.true) :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) ↦ ec27420_2864_1_902 P (ec27420_2864_1_991 P)

omit hy in
theorem ec27420_2864_1_1006 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec27420_2864_1_771 P) (Nat.add ec27420_2864_1_667 ec27420_2864_1_720) (Bool.or Bool.false Bool.true) :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) ↦ ec27420_2864_1_942 P (ec27420_2864_1_1004 P)

omit hy in
theorem ec27420_2864_1_1007 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec27420_2864_1_766 P) (Nat.add ec27420_2864_1_655 ec27420_2864_1_716) (Bool.or Bool.false Bool.true) :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) ↦ ec27420_2864_1_952 P (ec27420_2864_1_1005 P)

omit hy in
theorem ec27420_2864_1_1008 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec27420_2864_1_766 P) (Nat.add ec27420_2864_1_711 ec27420_2864_1_738) (Bool.or Bool.false Bool.true) :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) ↦ ec27420_2864_1_897 P (ec27420_2864_1_1007 P)

omit hy in
theorem ec27420_2864_1_1009 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec27420_2864_1_771 P) (Nat.add ec27420_2864_1_692 ec27420_2864_1_742) (Bool.or Bool.false Bool.true) :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) ↦ ec27420_2864_1_960 P (ec27420_2864_1_1006 P)

omit hy in
theorem ec27420_2864_1_1010 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec27420_2864_1_797 P) (Nat.add ec27420_2864_1_715 ec27420_2864_1_762) (Bool.or Bool.true Bool.false) :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) ↦ ec27420_2864_1_993 P (ec27420_2864_1_994 P)

omit hy in
theorem ec27420_2864_1_1011 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec27420_2864_1_797 P) ec27420_2864_1_814 Bool.true → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec27420_2864_1_797 P) (Nat.add ec27420_2864_1_812 ec27420_2864_1_814) (Bool.or Bool.true Bool.true) :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) ↦ ec27420_2864_1_803 P ec27420_2864_1_812 ec27420_2864_1_814 Bool.true Bool.true (ec27420_2864_1_1010 P)

omit hy in
theorem ec27420_2864_1_1012 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec27420_2864_1_766 P) (Nat.add ec27420_2864_1_747 ec27420_2864_1_796) (Bool.or Bool.true Bool.true) :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) ↦ ec27420_2864_1_1003 P (ec27420_2864_1_1008 P)

omit hy in
theorem ec27420_2864_1_1013 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec27420_2864_1_771 P) (Nat.add ec27420_2864_1_761 ec27420_2864_1_794) (Bool.or Bool.true Bool.true) :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) ↦ ec27420_2864_1_996 P (ec27420_2864_1_1009 P)

omit hy in
theorem ec27420_2864_1_1014 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters), @LT.lt.{0} Real Real.instLT (ec27420_2864_1_594 P) (ec27420_2864_1_385 P) :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) ↦ ec27420_2864_1_924 P (ec27420_2864_1_1013 P)

omit hy in
theorem ec27420_2864_1_1015 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters), @LT.lt.{0} Real Real.instLT (ec27420_2864_1_592 P) (ec27420_2864_1_385 P) :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) ↦ ec27420_2864_1_930 P (ec27420_2864_1_1012 P)

omit hy in
theorem ec27420_2864_1_1016 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters), OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.le (ec27420_2864_1_363 P) (ec27420_2864_1_470 P) → False :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.revLe (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.le (ec27420_2864_1_363 P) (ec27420_2864_1_470 P)) (ec27420_2864_1_385 P) (ec27420_2864_1_594 P) (ec27420_2864_1_422 P (ec27420_2864_1_453 P) (ec27420_2864_1_673 P)) (ec27420_2864_1_1014 P)

omit hy in
theorem ec27420_2864_1_1017 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters), OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.le (ec27420_2864_1_363 P) (ec27420_2864_1_479 P) → False :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.revLe (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.le (ec27420_2864_1_363 P) (ec27420_2864_1_479 P)) (ec27420_2864_1_385 P) (ec27420_2864_1_592 P) (ec27420_2864_1_422 P (ec27420_2864_1_466 P) (ec27420_2864_1_673 P)) (ec27420_2864_1_1015 P)

omit hy in
theorem ec27420_2864_1_1018 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters), @LT.lt.{0} Real Real.instLT (ec27420_2864_1_470 P) (ec27420_2864_1_363 P) :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) ↦ ec27420_2864_1_373 P (ec27420_2864_1_470 P) (ec27420_2864_1_1016 P)

omit hy in
theorem ec27420_2864_1_1019 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters), @LT.lt.{0} Real Real.instLT (ec27420_2864_1_479 P) (ec27420_2864_1_363 P) :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) ↦ ec27420_2864_1_373 P (ec27420_2864_1_479 P) (ec27420_2864_1_1017 P)

omit hy in
theorem ec27420_2864_1_1020 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec27420_2864_1_751 P) (Nat.add ec27420_2864_1_295 ec27420_2864_1_289) Bool.true :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) ↦ ec27420_2864_1_755 P (ec27420_2864_1_470 P) (ec27420_2864_1_363 P) ec27420_2864_1_295 ec27420_2864_1_289 (ec27420_2864_1_760 P (ec27420_2864_1_453 P) ec27420_2864_1_279 (nat_lit 4) (ec27420_2864_1_753 P ec27420_2864_1_88 (ec27420_2864_1_453 P) (ec27420_2864_1_675 P) (ec27420_2864_1_823 P))) (ec27420_2864_1_822 P) (ec27420_2864_1_1018 P)

omit hy in
theorem ec27420_2864_1_1021 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec27420_2864_1_751 P) (Nat.mul (Nat.succ (nat_lit 2)) ec27420_2864_1_506) Bool.true :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) ↦ ec27420_2864_1_759 P ec27420_2864_1_506 Bool.true (nat_lit 2) (ec27420_2864_1_1020 P)

omit hy in
theorem ec27420_2864_1_1022 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec27420_2864_1_751 P) (Nat.add ec27420_2864_1_280 ec27420_2864_1_289) Bool.true :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) ↦ ec27420_2864_1_755 P (ec27420_2864_1_479 P) (ec27420_2864_1_363 P) ec27420_2864_1_280 ec27420_2864_1_289 (ec27420_2864_1_760 P (ec27420_2864_1_466 P) ec27420_2864_1_265 (nat_lit 4) (ec27420_2864_1_753 P ec27420_2864_1_43 (ec27420_2864_1_466 P) (ec27420_2864_1_599 P) (ec27420_2864_1_826 P))) (ec27420_2864_1_822 P) (ec27420_2864_1_1019 P)

omit hy in
theorem ec27420_2864_1_1023 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec27420_2864_1_751 P) ec27420_2864_1_494 Bool.true → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec27420_2864_1_751 P) (Nat.add ec27420_2864_1_521 ec27420_2864_1_494) (Bool.or Bool.true Bool.true) :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) ↦ ec27420_2864_1_757 P ec27420_2864_1_521 ec27420_2864_1_494 Bool.true Bool.true (ec27420_2864_1_1021 P)

omit hy in
theorem ec27420_2864_1_1024 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec27420_2864_1_751 P) (Nat.add ec27420_2864_1_521 ec27420_2864_1_494) (Bool.or Bool.true Bool.true) :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) ↦ ec27420_2864_1_1023 P (ec27420_2864_1_1022 P)

omit hy in
theorem ec27420_2864_1_1025 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec27420_2864_1_751 P) (Nat.add ec27420_2864_1_560 ec27420_2864_1_663) (Bool.or Bool.false Bool.true) :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) ↦ ec27420_2864_1_757 P ec27420_2864_1_560 ec27420_2864_1_663 Bool.false Bool.true (ec27420_2864_1_759 P ec27420_2864_1_539 Bool.false (nat_lit 3) (ec27420_2864_1_758 P (ec27420_2864_1_528 P) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.add (ec27420_2864_1_60 P) (ec27420_2864_1_453 P)) ec27420_2864_1_246 ec27420_2864_1_424 (ec27420_2864_1_753 P ec27420_2864_1_28 (ec27420_2864_1_528 P) (ec27420_2864_1_146 P) (ec27420_2864_1_829 P)) (ec27420_2864_1_756 P (ec27420_2864_1_60 P) (ec27420_2864_1_453 P) ec27420_2864_1_224 ec27420_2864_1_276 (ec27420_2864_1_754 P (nat_lit 1) (ec27420_2864_1_60 P) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.nil (nat_lit 128)) (ec27420_2864_1_833 P)) (ec27420_2864_1_827 P)) (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.add_rule (ec27420_2864_1_60 P) (ec27420_2864_1_453 P)))) (ec27420_2864_1_1024 P)

omit hy in
theorem ec27420_2864_1_1026 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters), Not (@LE.le.{0} Real Real.instLE (ec27420_2864_1_668 P) (ec27420_2864_1_363 P)) → False :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (h : Not (@LE.le.{0} Real Real.instLE (ec27420_2864_1_668 P) (ec27420_2864_1_363 P))) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.finish (nat_lit 13944233973689191777979191001088) ec27420_2864_1_332 (ec27420_2864_1_795 P) (Nat.add ec27420_2864_1_812 ec27420_2864_1_814) (ec27420_2864_1_1011 P (ec27420_2864_1_1002 P (ec27420_2864_1_980 P (ec27420_2864_1_999 P (ec27420_2864_1_804 P ec27420_2864_1_683 Bool.false (nat_lit 19660799) (ec27420_2864_1_954 P (ec27420_2864_1_35 (nat_lit 1) (nat_lit 0) (ec27420_2864_1_453 P) (ec27420_2864_1_60 P) (ec27420_2864_1_688 P) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.concludeLE (nat_lit 128) ec27420_2864_1_204 (ec27420_2864_1_745 P) (Nat.add ec27420_2864_1_678 ec27420_2864_1_697) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale (nat_lit 2) (ec27420_2864_1_453 P)) (ec27420_2864_1_60 P) (Nat.mul (nat_lit 2) ec27420_2864_1_276) (ec27420_2864_1_221 (nat_lit 1)) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.scaleP (ec27420_2864_1_751 P) (ec27420_2864_1_453 P) ec27420_2864_1_276 (nat_lit 2) (ec27420_2864_1_827 P)) (ec27420_2864_1_753 P (nat_lit 1) (ec27420_2864_1_60 P) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.nil (nat_lit 128)) (ec27420_2864_1_833 P)) (nat_lit 3) (@Eq.refl.{1} Bool Bool.true) Bool.true (ec27420_2864_1_757 P ec27420_2864_1_678 ec27420_2864_1_697 Bool.true Bool.true (ec27420_2864_1_757 P ec27420_2864_1_526 ec27420_2864_1_587 Bool.true Bool.false (ec27420_2864_1_759 P ec27420_2864_1_518 Bool.true (nat_lit 3) (ec27420_2864_1_755 P (ec27420_2864_1_363 P) (ec27420_2864_1_668 P) ec27420_2864_1_302 ec27420_2864_1_317 (ec27420_2864_1_753 P ec27420_2864_1_129 (ec27420_2864_1_363 P) (ec27420_2864_1_703 P) (ec27420_2864_1_815 P)) (ec27420_2864_1_754 P ec27420_2864_1_178 (ec27420_2864_1_668 P) (ec27420_2864_1_722 P) (ec27420_2864_1_750 P)) (OAI.NumberTheory.Transcendence.Arith.Scl.Asym.realNLe (ec27420_2864_1_668 P) (ec27420_2864_1_363 P) h))) (ec27420_2864_1_759 P ec27420_2864_1_574 Bool.false (nat_lit 3) (ec27420_2864_1_758 P (ec27420_2864_1_668 P) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.add (ec27420_2864_1_528 P) (ec27420_2864_1_466 P)) ec27420_2864_1_319 ec27420_2864_1_431 (ec27420_2864_1_753 P ec27420_2864_1_178 (ec27420_2864_1_668 P) (ec27420_2864_1_722 P) (ec27420_2864_1_750 P)) (ec27420_2864_1_756 P (ec27420_2864_1_528 P) (ec27420_2864_1_466 P) ec27420_2864_1_253 ec27420_2864_1_263 (ec27420_2864_1_754 P ec27420_2864_1_28 (ec27420_2864_1_528 P) (ec27420_2864_1_146 P) (ec27420_2864_1_829 P)) (ec27420_2864_1_754 P ec27420_2864_1_43 (ec27420_2864_1_466 P) (ec27420_2864_1_599 P) (ec27420_2864_1_826 P))) (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.add_rule (ec27420_2864_1_528 P) (ec27420_2864_1_466 P))))) (ec27420_2864_1_1025 P)))))))))) (@Eq.refl.{1} Bool Bool.true)

omit hy in
theorem ec27420_2864_1_1027 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters), @LE.le.{0} Real Real.instLE (ec27420_2864_1_668 P) (ec27420_2864_1_363 P) :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) ↦ @Classical.byContradiction (@LE.le.{0} Real Real.instLE (ec27420_2864_1_668 P) (ec27420_2864_1_363 P)) (ec27420_2864_1_1026 P)

omit hy in
theorem ec27420_2864_1_1039 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (i : Fin (OAI.NumberTheory.ABC.Scale.N (OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters.σ P))) (z : Int), @Eq.{1} (@OAI.NumberTheory.ABC.Decoder.G.{0} (OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters.s P) (ZMod (@HPow.hPow.{0, 0, 0} Nat Nat Nat (@instHPow.{0, 0} Nat Nat (@NPow.toPow.{0} Nat (@Monoid.toNPow.{0} Nat Nat.instMonoid))) (ec27420_2864_1_1029 P i) (OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters.s P))) (ZMod.commRing (@HPow.hPow.{0, 0, 0} Nat Nat Nat (@instHPow.{0, 0} Nat Nat (@NPow.toPow.{0} Nat (@Monoid.toNPow.{0} Nat Nat.instMonoid))) (ec27420_2864_1_1029 P i) (OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters.s P)))) (@DFunLike.coe.{1, 1, 1} (@MonoidHom.{0, 0} (@OAI.NumberTheory.ABC.Decoder.G.{0} (OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters.s P) Int Int.instCommRing) (@OAI.NumberTheory.ABC.Decoder.G.{0} (OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters.s P) (ZMod (@HPow.hPow.{0, 0, 0} Nat Nat Nat (@instHPow.{0, 0} Nat Nat (@NPow.toPow.{0} Nat (@Monoid.toNPow.{0} Nat Nat.instMonoid))) (ec27420_2864_1_1029 P i) (OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters.s P))) (ZMod.commRing (@HPow.hPow.{0, 0, 0} Nat Nat Nat (@instHPow.{0, 0} Nat Nat (@NPow.toPow.{0} Nat (@Monoid.toNPow.{0} Nat Nat.instMonoid))) (ec27420_2864_1_1029 P i) (OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters.s P)))) (@MulOneClass.toMulOne.{0} (@OAI.NumberTheory.ABC.Decoder.G.{0} (OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters.s P) Int Int.instCommRing) (@Monoid.toMulOneClass.{0} (@OAI.NumberTheory.ABC.Decoder.G.{0} (OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters.s P) Int Int.instCommRing) (@OAI.LinearAlgebra.Unitriangular.instMonoid.{0} Int Int.instCommRing (@HAdd.hAdd.{0, 0, 0} Nat Nat Nat (@instHAdd.{0} Nat instAddNat) (OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters.s P) (@OfNat.ofNat.{0} Nat (nat_lit 1) (instOfNatNat (nat_lit 1))))))) (@MulOneClass.toMulOne.{0} (@OAI.NumberTheory.ABC.Decoder.G.{0} (OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters.s P) (ZMod (@HPow.hPow.{0, 0, 0} Nat Nat Nat (@instHPow.{0, 0} Nat Nat (@NPow.toPow.{0} Nat (@Monoid.toNPow.{0} Nat Nat.instMonoid))) (ec27420_2864_1_1029 P i) (OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters.s P))) (ZMod.commRing (@HPow.hPow.{0, 0, 0} Nat Nat Nat (@instHPow.{0, 0} Nat Nat (@NPow.toPow.{0} Nat (@Monoid.toNPow.{0} Nat Nat.instMonoid))) (ec27420_2864_1_1029 P i) (OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters.s P)))) (@Monoid.toMulOneClass.{0} (@OAI.NumberTheory.ABC.Decoder.G.{0} (OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters.s P) (ZMod (@HPow.hPow.{0, 0, 0} Nat Nat Nat (@instHPow.{0, 0} Nat Nat (@NPow.toPow.{0} Nat (@Monoid.toNPow.{0} Nat Nat.instMonoid))) (ec27420_2864_1_1029 P i) (OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters.s P))) (ZMod.commRing (@HPow.hPow.{0, 0, 0} Nat Nat Nat (@instHPow.{0, 0} Nat Nat (@NPow.toPow.{0} Nat (@Monoid.toNPow.{0} Nat Nat.instMonoid))) (ec27420_2864_1_1029 P i) (OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters.s P)))) (@OAI.LinearAlgebra.Unitriangular.instMonoid.{0} (ZMod (@HPow.hPow.{0, 0, 0} Nat Nat Nat (@instHPow.{0, 0} Nat Nat (@NPow.toPow.{0} Nat (@Monoid.toNPow.{0} Nat Nat.instMonoid))) (ec27420_2864_1_1029 P i) (OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters.s P))) (ZMod.commRing (@HPow.hPow.{0, 0, 0} Nat Nat Nat (@instHPow.{0, 0} Nat Nat (@NPow.toPow.{0} Nat (@Monoid.toNPow.{0} Nat Nat.instMonoid))) (ec27420_2864_1_1029 P i) (OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters.s P))) (@HAdd.hAdd.{0, 0, 0} Nat Nat Nat (@instHAdd.{0} Nat instAddNat) (OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters.s P) (@OfNat.ofNat.{0} Nat (nat_lit 1) (instOfNatNat (nat_lit 1)))))))) (@OAI.NumberTheory.ABC.Decoder.G.{0} (OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters.s P) Int Int.instCommRing) (fun (x : @OAI.NumberTheory.ABC.Decoder.G.{0} (OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters.s P) Int Int.instCommRing) ↦ @OAI.NumberTheory.ABC.Decoder.G.{0} (OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters.s P) (ZMod (@HPow.hPow.{0, 0, 0} Nat Nat Nat (@instHPow.{0, 0} Nat Nat (@NPow.toPow.{0} Nat (@Monoid.toNPow.{0} Nat Nat.instMonoid))) (ec27420_2864_1_1029 P i) (OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters.s P))) (ZMod.commRing (@HPow.hPow.{0, 0, 0} Nat Nat Nat (@instHPow.{0, 0} Nat Nat (@NPow.toPow.{0} Nat (@Monoid.toNPow.{0} Nat Nat.instMonoid))) (ec27420_2864_1_1029 P i) (OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters.s P)))) (@MonoidHom.instFunLike.{0, 0} (@OAI.NumberTheory.ABC.Decoder.G.{0} (OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters.s P) Int Int.instCommRing) (@OAI.NumberTheory.ABC.Decoder.G.{0} (OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters.s P) (ZMod (@HPow.hPow.{0, 0, 0} Nat Nat Nat (@instHPow.{0, 0} Nat Nat (@NPow.toPow.{0} Nat (@Monoid.toNPow.{0} Nat Nat.instMonoid))) (ec27420_2864_1_1029 P i) (OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters.s P))) (ZMod.commRing (@HPow.hPow.{0, 0, 0} Nat Nat Nat (@instHPow.{0, 0} Nat Nat (@NPow.toPow.{0} Nat (@Monoid.toNPow.{0} Nat Nat.instMonoid))) (ec27420_2864_1_1029 P i) (OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters.s P)))) (@MulOneClass.toMulOne.{0} (@OAI.NumberTheory.ABC.Decoder.G.{0} (OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters.s P) Int Int.instCommRing) (@Monoid.toMulOneClass.{0} (@OAI.NumberTheory.ABC.Decoder.G.{0} (OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters.s P) Int Int.instCommRing) (@OAI.LinearAlgebra.Unitriangular.instMonoid.{0} Int Int.instCommRing (@HAdd.hAdd.{0, 0, 0} Nat Nat Nat (@instHAdd.{0} Nat instAddNat) (OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters.s P) (@OfNat.ofNat.{0} Nat (nat_lit 1) (instOfNatNat (nat_lit 1))))))) (@MulOneClass.toMulOne.{0} (@OAI.NumberTheory.ABC.Decoder.G.{0} (OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters.s P) (ZMod (@HPow.hPow.{0, 0, 0} Nat Nat Nat (@instHPow.{0, 0} Nat Nat (@NPow.toPow.{0} Nat (@Monoid.toNPow.{0} Nat Nat.instMonoid))) (ec27420_2864_1_1029 P i) (OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters.s P))) (ZMod.commRing (@HPow.hPow.{0, 0, 0} Nat Nat Nat (@instHPow.{0, 0} Nat Nat (@NPow.toPow.{0} Nat (@Monoid.toNPow.{0} Nat Nat.instMonoid))) (ec27420_2864_1_1029 P i) (OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters.s P)))) (@Monoid.toMulOneClass.{0} (@OAI.NumberTheory.ABC.Decoder.G.{0} (OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters.s P) (ZMod (@HPow.hPow.{0, 0, 0} Nat Nat Nat (@instHPow.{0, 0} Nat Nat (@NPow.toPow.{0} Nat (@Monoid.toNPow.{0} Nat Nat.instMonoid))) (ec27420_2864_1_1029 P i) (OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters.s P))) (ZMod.commRing (@HPow.hPow.{0, 0, 0} Nat Nat Nat (@instHPow.{0, 0} Nat Nat (@NPow.toPow.{0} Nat (@Monoid.toNPow.{0} Nat Nat.instMonoid))) (ec27420_2864_1_1029 P i) (OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters.s P)))) (@OAI.LinearAlgebra.Unitriangular.instMonoid.{0} (ZMod (@HPow.hPow.{0, 0, 0} Nat Nat Nat (@instHPow.{0, 0} Nat Nat (@NPow.toPow.{0} Nat (@Monoid.toNPow.{0} Nat Nat.instMonoid))) (ec27420_2864_1_1029 P i) (OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters.s P))) (ZMod.commRing (@HPow.hPow.{0, 0, 0} Nat Nat Nat (@instHPow.{0, 0} Nat Nat (@NPow.toPow.{0} Nat (@Monoid.toNPow.{0} Nat Nat.instMonoid))) (ec27420_2864_1_1029 P i) (OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters.s P))) (@HAdd.hAdd.{0, 0, 0} Nat Nat Nat (@instHAdd.{0} Nat instAddNat) (OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters.s P) (@OfNat.ofNat.{0} Nat (nat_lit 1) (instOfNatNat (nat_lit 1)))))))) (OAI.NumberTheory.ABC.Effective.Fold.reduceHom (OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters.s P) (ec27420_2864_1_1029 P i)) (@OAI.NumberTheory.ABC.Decoder.central.{0} Int Int.instCommRing (OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters.s P) (OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.s_ne_zero P) z)) (@OAI.NumberTheory.ABC.Decoder.central.{0} (ZMod (@HPow.hPow.{0, 0, 0} Nat Nat Nat (@instHPow.{0, 0} Nat Nat (@NPow.toPow.{0} Nat (@Monoid.toNPow.{0} Nat Nat.instMonoid))) (ec27420_2864_1_1029 P i) (OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters.s P))) (ZMod.commRing (@HPow.hPow.{0, 0, 0} Nat Nat Nat (@instHPow.{0, 0} Nat Nat (@NPow.toPow.{0} Nat (@Monoid.toNPow.{0} Nat Nat.instMonoid))) (ec27420_2864_1_1029 P i) (OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters.s P))) (OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters.s P) (OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.s_ne_zero P) (@Int.cast.{0} (ZMod (@HPow.hPow.{0, 0, 0} Nat Nat Nat (@instHPow.{0, 0} Nat Nat (@NPow.toPow.{0} Nat (@Monoid.toNPow.{0} Nat Nat.instMonoid))) (ec27420_2864_1_1029 P i) (OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters.s P))) (@AddGroupWithOne.toIntCast.{0} (ZMod (@HPow.hPow.{0, 0, 0} Nat Nat Nat (@instHPow.{0, 0} Nat Nat (@NPow.toPow.{0} Nat (@Monoid.toNPow.{0} Nat Nat.instMonoid))) (ec27420_2864_1_1029 P i) (OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters.s P))) (@Ring.toAddGroupWithOne.{0} (ZMod (@HPow.hPow.{0, 0, 0} Nat Nat Nat (@instHPow.{0, 0} Nat Nat (@NPow.toPow.{0} Nat (@Monoid.toNPow.{0} Nat Nat.instMonoid))) (ec27420_2864_1_1029 P i) (OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters.s P))) (@CommRing.toRing.{0} (ZMod (@HPow.hPow.{0, 0, 0} Nat Nat Nat (@instHPow.{0, 0} Nat Nat (@NPow.toPow.{0} Nat (@Monoid.toNPow.{0} Nat Nat.instMonoid))) (ec27420_2864_1_1029 P i) (OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters.s P))) (ZMod.commRing (@HPow.hPow.{0, 0, 0} Nat Nat Nat (@instHPow.{0, 0} Nat Nat (@NPow.toPow.{0} Nat (@Monoid.toNPow.{0} Nat Nat.instMonoid))) (ec27420_2864_1_1029 P i) (OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters.s P)))))) z)) :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (i : Fin (OAI.NumberTheory.ABC.Scale.N (OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters.σ P))) ↦ @OAI.NumberTheory.ABC.Effective.Fold.reduceHom_central (OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters.s P) (OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.s_ne_zero P) (ec27420_2864_1_1029 P i)

omit hy in
theorem ec27420_2864_1_1043 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (i : Fin (OAI.NumberTheory.ABC.Scale.N (OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters.σ P))) {β : Type} {a₁ a₂ : @OAI.NumberTheory.ABC.Decoder.G.{0} (OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters.s P) (ZMod (ec27420_2864_1_1034 P i)) (ec27420_2864_1_1036 P i)} (f : @OAI.NumberTheory.ABC.Decoder.G.{0} (OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters.s P) (ZMod (ec27420_2864_1_1034 P i)) (ec27420_2864_1_1036 P i) → β), @Eq.{1} (@OAI.NumberTheory.ABC.Decoder.G.{0} (OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters.s P) (ZMod (ec27420_2864_1_1034 P i)) (ec27420_2864_1_1036 P i)) a₁ a₂ → @Eq.{1} β (f a₁) (f a₂) :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (i : Fin (OAI.NumberTheory.ABC.Scale.N (OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters.σ P))) ↦ @congrArg.{1, 1} (@OAI.NumberTheory.ABC.Decoder.G.{0} (OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters.s P) (ZMod (ec27420_2864_1_1034 P i)) (ec27420_2864_1_1036 P i))

omit hy in
theorem ec27420_2864_1_1044 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (i : Fin (OAI.NumberTheory.ABC.Scale.N (OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters.σ P))) {a b c : @OAI.NumberTheory.ABC.Decoder.G.{0} (OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters.s P) (ZMod (ec27420_2864_1_1034 P i)) (ec27420_2864_1_1036 P i)}, @Eq.{1} (@OAI.NumberTheory.ABC.Decoder.G.{0} (OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters.s P) (ZMod (ec27420_2864_1_1034 P i)) (ec27420_2864_1_1036 P i)) a b → @Eq.{1} (@OAI.NumberTheory.ABC.Decoder.G.{0} (OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters.s P) (ZMod (ec27420_2864_1_1034 P i)) (ec27420_2864_1_1036 P i)) b c → @Eq.{1} (@OAI.NumberTheory.ABC.Decoder.G.{0} (OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters.s P) (ZMod (ec27420_2864_1_1034 P i)) (ec27420_2864_1_1036 P i)) a c :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (i : Fin (OAI.NumberTheory.ABC.Scale.N (OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters.σ P))) ↦ @Eq.trans.{1} (@OAI.NumberTheory.ABC.Decoder.G.{0} (OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters.s P) (ZMod (ec27420_2864_1_1034 P i)) (ec27420_2864_1_1036 P i))

omit hy in
theorem ec27420_2864_1_1048 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (i : Fin (OAI.NumberTheory.ABC.Scale.N (OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters.σ P))) {f g : @OAI.NumberTheory.ABC.Decoder.G.{0} (OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters.s P) (ZMod (ec27420_2864_1_1034 P i)) (ec27420_2864_1_1036 P i) → @OAI.NumberTheory.ABC.Decoder.G.{0} (OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters.s P) (ZMod (ec27420_2864_1_1034 P i)) (ec27420_2864_1_1036 P i)}, @Eq.{1} (@OAI.NumberTheory.ABC.Decoder.G.{0} (OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters.s P) (ZMod (ec27420_2864_1_1034 P i)) (ec27420_2864_1_1036 P i) → @OAI.NumberTheory.ABC.Decoder.G.{0} (OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters.s P) (ZMod (ec27420_2864_1_1034 P i)) (ec27420_2864_1_1036 P i)) f g → ∀ (a : @OAI.NumberTheory.ABC.Decoder.G.{0} (OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters.s P) (ZMod (ec27420_2864_1_1034 P i)) (ec27420_2864_1_1036 P i)), @Eq.{1} (@OAI.NumberTheory.ABC.Decoder.G.{0} (OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters.s P) (ZMod (ec27420_2864_1_1034 P i)) (ec27420_2864_1_1036 P i)) (f a) (g a) :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (i : Fin (OAI.NumberTheory.ABC.Scale.N (OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters.σ P))) ↦ @congrFun'.{1, 1} (@OAI.NumberTheory.ABC.Decoder.G.{0} (OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters.s P) (ZMod (ec27420_2864_1_1034 P i)) (ec27420_2864_1_1036 P i)) (@OAI.NumberTheory.ABC.Decoder.G.{0} (OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters.s P) (ZMod (ec27420_2864_1_1034 P i)) (ec27420_2864_1_1036 P i))

omit hy in
theorem ec27420_2864_1_1053 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (i : Fin (OAI.NumberTheory.ABC.Scale.N (OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters.σ P))) {a₁ a₂ : @OAI.NumberTheory.ABC.Decoder.G.{0} (OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters.s P) (ZMod (ec27420_2864_1_1034 P i)) (ec27420_2864_1_1036 P i)} (f : @OAI.NumberTheory.ABC.Decoder.G.{0} (OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters.s P) (ZMod (ec27420_2864_1_1034 P i)) (ec27420_2864_1_1036 P i) → @OAI.NumberTheory.ABC.Decoder.G.{0} (OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters.s P) (ZMod (ec27420_2864_1_1034 P i)) (ec27420_2864_1_1036 P i) → @OAI.NumberTheory.ABC.Decoder.G.{0} (OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters.s P) (ZMod (ec27420_2864_1_1034 P i)) (ec27420_2864_1_1036 P i)), @Eq.{1} (@OAI.NumberTheory.ABC.Decoder.G.{0} (OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters.s P) (ZMod (ec27420_2864_1_1034 P i)) (ec27420_2864_1_1036 P i)) a₁ a₂ → @Eq.{1} (@OAI.NumberTheory.ABC.Decoder.G.{0} (OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters.s P) (ZMod (ec27420_2864_1_1034 P i)) (ec27420_2864_1_1036 P i) → @OAI.NumberTheory.ABC.Decoder.G.{0} (OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters.s P) (ZMod (ec27420_2864_1_1034 P i)) (ec27420_2864_1_1036 P i)) (f a₁) (f a₂) :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (i : Fin (OAI.NumberTheory.ABC.Scale.N (OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters.σ P))) ↦ @ec27420_2864_1_1043 P i (@OAI.NumberTheory.ABC.Decoder.G.{0} (OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters.s P) (ZMod (ec27420_2864_1_1034 P i)) (ec27420_2864_1_1036 P i) → @OAI.NumberTheory.ABC.Decoder.G.{0} (OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters.s P) (ZMod (ec27420_2864_1_1034 P i)) (ec27420_2864_1_1036 P i))

omit hy in
theorem ec27420_2864_1_1070 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (i : Fin (OAI.NumberTheory.ABC.Scale.N (OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters.σ P))) (x y : @OAI.NumberTheory.ABC.Decoder.G.{0} (OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters.s P) Int Int.instCommRing), @Eq.{1} (@OAI.NumberTheory.ABC.Decoder.G.{0} (OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters.s P) (ZMod (ec27420_2864_1_1034 P i)) (ec27420_2864_1_1036 P i)) (@DFunLike.coe.{1, 1, 1} (@MonoidHom.{0, 0} (@OAI.NumberTheory.ABC.Decoder.G.{0} (OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters.s P) Int Int.instCommRing) (@OAI.NumberTheory.ABC.Decoder.G.{0} (OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters.s P) (ZMod (ec27420_2864_1_1034 P i)) (ec27420_2864_1_1036 P i)) (ec27420_2864_1_358 P) (ec27420_2864_1_1054 P i)) (@OAI.NumberTheory.ABC.Decoder.G.{0} (OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters.s P) Int Int.instCommRing) (fun (x : @OAI.NumberTheory.ABC.Decoder.G.{0} (OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters.s P) Int Int.instCommRing) ↦ @OAI.NumberTheory.ABC.Decoder.G.{0} (OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters.s P) (ZMod (ec27420_2864_1_1034 P i)) (ec27420_2864_1_1036 P i)) (ec27420_2864_1_1056 P i) (ec27420_2864_1_1033 P i) (@HMul.hMul.{0, 0, 0} (@OAI.NumberTheory.ABC.Decoder.G.{0} (OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters.s P) Int Int.instCommRing) (@OAI.NumberTheory.ABC.Decoder.G.{0} (OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters.s P) Int Int.instCommRing) (@OAI.NumberTheory.ABC.Decoder.G.{0} (OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters.s P) Int Int.instCommRing) (@instHMul.{0} (@OAI.NumberTheory.ABC.Decoder.G.{0} (OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters.s P) Int Int.instCommRing) (ec27420_2864_1_248 P)) x y)) (@HMul.hMul.{0, 0, 0} (@OAI.NumberTheory.ABC.Decoder.G.{0} (OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters.s P) (ZMod (ec27420_2864_1_1034 P i)) (ec27420_2864_1_1036 P i)) (@OAI.NumberTheory.ABC.Decoder.G.{0} (OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters.s P) (ZMod (ec27420_2864_1_1034 P i)) (ec27420_2864_1_1036 P i)) (@OAI.NumberTheory.ABC.Decoder.G.{0} (OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters.s P) (ZMod (ec27420_2864_1_1034 P i)) (ec27420_2864_1_1036 P i)) (@instHMul.{0} (@OAI.NumberTheory.ABC.Decoder.G.{0} (OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters.s P) (ZMod (ec27420_2864_1_1034 P i)) (ec27420_2864_1_1036 P i)) (ec27420_2864_1_1042 P i)) (@DFunLike.coe.{1, 1, 1} (@MonoidHom.{0, 0} (@OAI.NumberTheory.ABC.Decoder.G.{0} (OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters.s P) Int Int.instCommRing) (@OAI.NumberTheory.ABC.Decoder.G.{0} (OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters.s P) (ZMod (ec27420_2864_1_1034 P i)) (ec27420_2864_1_1036 P i)) (ec27420_2864_1_358 P) (ec27420_2864_1_1054 P i)) (@OAI.NumberTheory.ABC.Decoder.G.{0} (OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters.s P) Int Int.instCommRing) (fun (x : @OAI.NumberTheory.ABC.Decoder.G.{0} (OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters.s P) Int Int.instCommRing) ↦ @OAI.NumberTheory.ABC.Decoder.G.{0} (OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters.s P) (ZMod (ec27420_2864_1_1034 P i)) (ec27420_2864_1_1036 P i)) (ec27420_2864_1_1056 P i) (ec27420_2864_1_1033 P i) x) (@DFunLike.coe.{1, 1, 1} (@MonoidHom.{0, 0} (@OAI.NumberTheory.ABC.Decoder.G.{0} (OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters.s P) Int Int.instCommRing) (@OAI.NumberTheory.ABC.Decoder.G.{0} (OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters.s P) (ZMod (ec27420_2864_1_1034 P i)) (ec27420_2864_1_1036 P i)) (ec27420_2864_1_358 P) (ec27420_2864_1_1054 P i)) (@OAI.NumberTheory.ABC.Decoder.G.{0} (OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters.s P) Int Int.instCommRing) (fun (x : @OAI.NumberTheory.ABC.Decoder.G.{0} (OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters.s P) Int Int.instCommRing) ↦ @OAI.NumberTheory.ABC.Decoder.G.{0} (OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters.s P) (ZMod (ec27420_2864_1_1034 P i)) (ec27420_2864_1_1036 P i)) (ec27420_2864_1_1056 P i) (ec27420_2864_1_1033 P i) y)) :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (i : Fin (OAI.NumberTheory.ABC.Scale.N (OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters.σ P))) ↦ @map_mul.{0, 0, 0} (@OAI.NumberTheory.ABC.Decoder.G.{0} (OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters.s P) Int Int.instCommRing) (@OAI.NumberTheory.ABC.Decoder.G.{0} (OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters.s P) (ZMod (ec27420_2864_1_1034 P i)) (ec27420_2864_1_1036 P i)) (@MonoidHom.{0, 0} (@OAI.NumberTheory.ABC.Decoder.G.{0} (OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters.s P) Int Int.instCommRing) (@OAI.NumberTheory.ABC.Decoder.G.{0} (OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters.s P) (ZMod (ec27420_2864_1_1034 P i)) (ec27420_2864_1_1036 P i)) (ec27420_2864_1_358 P) (ec27420_2864_1_1054 P i)) (ec27420_2864_1_248 P) (ec27420_2864_1_1042 P i) (ec27420_2864_1_1056 P i) (@MonoidHomClass.toMulHomClass.{0, 0, 0} (@MonoidHom.{0, 0} (@OAI.NumberTheory.ABC.Decoder.G.{0} (OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters.s P) Int Int.instCommRing) (@OAI.NumberTheory.ABC.Decoder.G.{0} (OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters.s P) (ZMod (ec27420_2864_1_1034 P i)) (ec27420_2864_1_1036 P i)) (ec27420_2864_1_358 P) (ec27420_2864_1_1054 P i)) (@OAI.NumberTheory.ABC.Decoder.G.{0} (OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters.s P) Int Int.instCommRing) (@OAI.NumberTheory.ABC.Decoder.G.{0} (OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters.s P) (ZMod (ec27420_2864_1_1034 P i)) (ec27420_2864_1_1036 P i)) (ec27420_2864_1_358 P) (ec27420_2864_1_1054 P i) (ec27420_2864_1_1056 P i) (@MonoidHom.instMonoidHomClass.{0, 0} (@OAI.NumberTheory.ABC.Decoder.G.{0} (OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters.s P) Int Int.instCommRing) (@OAI.NumberTheory.ABC.Decoder.G.{0} (OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters.s P) (ZMod (ec27420_2864_1_1034 P i)) (ec27420_2864_1_1036 P i)) (ec27420_2864_1_358 P) (ec27420_2864_1_1054 P i))) (ec27420_2864_1_1033 P i)

omit hy in
theorem ec27420_2864_1_1071 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (y : OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.Label P → Int), OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.Admissible P y → ∀ (x : OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.Mask P) (i : Fin (OAI.NumberTheory.ABC.Scale.N (OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters.σ P))), @Ne.{1} (Fin (OAI.NumberTheory.ABC.Scale.N (OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters.σ P))) i (OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters.star P) → @Eq.{1} Prop (@Eq.{1} (@OAI.NumberTheory.ABC.Decoder.G.{0} (OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters.s P) (ZMod (ec27420_2864_1_1034 P i)) (ec27420_2864_1_1036 P i)) (ec27420_2864_1_1066 P y x i) (ec27420_2864_1_1065 P y x i)) (@Eq.{1} (@OAI.NumberTheory.ABC.Decoder.G.{0} (OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters.s P) (ZMod (ec27420_2864_1_1034 P i)) (ec27420_2864_1_1036 P i)) (ec27420_2864_1_1069 P y x i) (ec27420_2864_1_1069 P y x i)) :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (y : OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.Label P → Int) (hy : OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.Admissible P y) (x : OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.Mask P) (i : Fin (OAI.NumberTheory.ABC.Scale.N (OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters.σ P))) (hi : @Ne.{1} (Fin (OAI.NumberTheory.ABC.Scale.N (OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters.σ P))) i (OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters.star P)) ↦ @congr.{1, 1} (@OAI.NumberTheory.ABC.Decoder.G.{0} (OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters.s P) (ZMod (ec27420_2864_1_1034 P i)) (ec27420_2864_1_1036 P i)) Prop (@Eq.{1} (@OAI.NumberTheory.ABC.Decoder.G.{0} (OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters.s P) (ZMod (ec27420_2864_1_1034 P i)) (ec27420_2864_1_1036 P i)) (ec27420_2864_1_1066 P y x i)) (@Eq.{1} (@OAI.NumberTheory.ABC.Decoder.G.{0} (OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters.s P) (ZMod (ec27420_2864_1_1034 P i)) (ec27420_2864_1_1036 P i)) (ec27420_2864_1_1069 P y x i)) (ec27420_2864_1_1065 P y x i) (ec27420_2864_1_1069 P y x i) (@ec27420_2864_1_1043 P i (@OAI.NumberTheory.ABC.Decoder.G.{0} (OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters.s P) (ZMod (ec27420_2864_1_1034 P i)) (ec27420_2864_1_1036 P i) → Prop) (ec27420_2864_1_1066 P y x i) (ec27420_2864_1_1069 P y x i) (@Eq.{1} (@OAI.NumberTheory.ABC.Decoder.G.{0} (OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters.s P) (ZMod (ec27420_2864_1_1034 P i)) (ec27420_2864_1_1036 P i))) (@ec27420_2864_1_1044 P i (ec27420_2864_1_1061 P i (ec27420_2864_1_1035 P y x i)) (ec27420_2864_1_1068 P y i (ec27420_2864_1_1062 P x i)) (ec27420_2864_1_1069 P y x i) (ec27420_2864_1_1070 P i (ec27420_2864_1_1031 P y i) x) (@ec27420_2864_1_1048 P i (ec27420_2864_1_1068 P y i) (ec27420_2864_1_1059 P y i) (@ec27420_2864_1_1053 P i (ec27420_2864_1_1064 P y i) (ec27420_2864_1_1055 P y i) (ec27420_2864_1_1058 P i) (ec27420_2864_1_1039 P i (y i))) (ec27420_2864_1_1062 P x i)))) (@ec27420_2864_1_1044 P i (ec27420_2864_1_1061 P i (ec27420_2864_1_444 P (ec27420_2864_1_1030 P y) x)) (ec27420_2864_1_1067 P y i (ec27420_2864_1_1062 P x i)) (ec27420_2864_1_1069 P y x i) (ec27420_2864_1_1070 P i (ec27420_2864_1_1030 P y) x) (@ec27420_2864_1_1048 P i (ec27420_2864_1_1067 P y i) (ec27420_2864_1_1059 P y i) (@ec27420_2864_1_1053 P i (ec27420_2864_1_1063 P y i) (ec27420_2864_1_1055 P y i) (ec27420_2864_1_1058 P i) (@ec27420_2864_1_1044 P i (ec27420_2864_1_1063 P y i) (ec27420_2864_1_1045 P i (ec27420_2864_1_1051 P y i)) (ec27420_2864_1_1055 P y i) (ec27420_2864_1_1039 P i (ec27420_2864_1_1028 P y)) (@OAI.NumberTheory.ABC.Decoder.central.congr_simp.{0} (ZMod (ec27420_2864_1_1034 P i)) (ec27420_2864_1_1036 P i) (OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters.s P) (OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.s_ne_zero P) (ec27420_2864_1_1051 P y i) (ec27420_2864_1_1050 P y i) (@Eq.mpr.{0} (@Eq.{1} (ZMod (ec27420_2864_1_1034 P i)) (ec27420_2864_1_1051 P y i) (ec27420_2864_1_1050 P y i)) (@Eq.{1} (ZMod (ec27420_2864_1_1034 P i)) (ec27420_2864_1_1060 P y i) (ec27420_2864_1_1057 P i)) (@id.{0} (@Eq.{1} Prop (@Eq.{1} (ZMod (ec27420_2864_1_1034 P i)) (ec27420_2864_1_1051 P y i) (ec27420_2864_1_1050 P y i)) (@Eq.{1} (ZMod (ec27420_2864_1_1034 P i)) (ec27420_2864_1_1060 P y i) (ec27420_2864_1_1057 P i))) (@ec27420_2864_1_24 (@Eq.{1} (ZMod (ec27420_2864_1_1034 P i)) (ec27420_2864_1_1051 P y i) (ec27420_2864_1_1050 P y i)) (@Eq.{1} (ZMod (ec27420_2864_1_1034 P i)) (ec27420_2864_1_1060 P y i) (ec27420_2864_1_1057 P i)) (fun (_a : Prop) ↦ _a) (@Eq.symm.{1} Prop (@Eq.{1} (ZMod (ec27420_2864_1_1034 P i)) (ec27420_2864_1_1060 P y i) (ec27420_2864_1_1057 P i)) (@Eq.{1} (ZMod (ec27420_2864_1_1034 P i)) (ec27420_2864_1_1051 P y i) (ec27420_2864_1_1050 P y i)) (@propext (@Eq.{1} (ZMod (ec27420_2864_1_1034 P i)) (ec27420_2864_1_1060 P y i) (ec27420_2864_1_1057 P i)) (@Eq.{1} (ZMod (ec27420_2864_1_1034 P i)) (ec27420_2864_1_1051 P y i) (ec27420_2864_1_1050 P y i)) (@sub_eq_zero.{0} (ZMod (ec27420_2864_1_1034 P i)) (ec27420_2864_1_1047 P i) (ec27420_2864_1_1051 P y i) (ec27420_2864_1_1050 P y i)))))) (@Eq.mpr.{0} (@Eq.{1} (ZMod (ec27420_2864_1_1034 P i)) (ec27420_2864_1_1060 P y i) (ec27420_2864_1_1057 P i)) (@Eq.{1} (ZMod (ec27420_2864_1_1034 P i)) (ec27420_2864_1_1052 P y i) (ec27420_2864_1_1057 P i)) (@id.{0} (@Eq.{1} Prop (@Eq.{1} (ZMod (ec27420_2864_1_1034 P i)) (ec27420_2864_1_1060 P y i) (ec27420_2864_1_1057 P i)) (@Eq.{1} (ZMod (ec27420_2864_1_1034 P i)) (ec27420_2864_1_1052 P y i) (ec27420_2864_1_1057 P i))) (@congrArg.{1, 1} (ZMod (ec27420_2864_1_1034 P i)) Prop (ec27420_2864_1_1060 P y i) (ec27420_2864_1_1052 P y i) (fun (_a : ZMod (ec27420_2864_1_1034 P i)) ↦ @Eq.{1} (ZMod (ec27420_2864_1_1034 P i)) _a (ec27420_2864_1_1057 P i)) (@Eq.symm.{1} (ZMod (ec27420_2864_1_1034 P i)) (ec27420_2864_1_1052 P y i) (ec27420_2864_1_1060 P y i) (@Int.cast_sub.{0} (ZMod (ec27420_2864_1_1034 P i)) (ec27420_2864_1_1046 P i) (ec27420_2864_1_1028 P y) (y i))))) (@Eq.mpr.{0} (@Eq.{1} (ZMod (ec27420_2864_1_1034 P i)) (ec27420_2864_1_1052 P y i) (ec27420_2864_1_1057 P i)) (@Dvd.dvd.{0} Int Int.instDvd (ec27420_2864_1_16 (ec27420_2864_1_1034 P i)) (ec27420_2864_1_1032 P y i)) ((by (try delta NegZeroClass.toZero SubNegZeroMonoid.toNegZeroClass SubtractionMonoid.toSubNegZeroMonoid AddGroup.toSubtractionMonoid AddGroupWithOne.toAddGroup); exact (@ec27420_2864_1_24 (@Eq.{1} (ZMod (ec27420_2864_1_1034 P i)) (ec27420_2864_1_1052 P y i) (ec27420_2864_1_1040 P i (ec27420_2864_1_1038 P i (@MulZeroClass.toZero.{0} (ZMod (ec27420_2864_1_1034 P i)) (@instMulZeroClassOfSemiring.{0} (ZMod (ec27420_2864_1_1034 P i)) (@CommSemiring.toSemiring.{0} (ZMod (ec27420_2864_1_1034 P i)) (@CommRing.toCommSemiring.{0} (ZMod (ec27420_2864_1_1034 P i)) (ec27420_2864_1_1036 P i)))))))) (@Dvd.dvd.{0} Int Int.instDvd (ec27420_2864_1_16 (ec27420_2864_1_1034 P i)) (ec27420_2864_1_1032 P y i)) (fun (_a : Prop) ↦ _a) (@propext (@Eq.{1} (ZMod (ec27420_2864_1_1034 P i)) (ec27420_2864_1_1052 P y i) (ec27420_2864_1_1040 P i (ec27420_2864_1_1038 P i (@MulZeroClass.toZero.{0} (ZMod (ec27420_2864_1_1034 P i)) (@instMulZeroClassOfSemiring.{0} (ZMod (ec27420_2864_1_1034 P i)) (@CommSemiring.toSemiring.{0} (ZMod (ec27420_2864_1_1034 P i)) (@CommRing.toCommSemiring.{0} (ZMod (ec27420_2864_1_1034 P i)) (ec27420_2864_1_1036 P i)))))))) (@Dvd.dvd.{0} Int Int.instDvd (ec27420_2864_1_16 (ec27420_2864_1_1034 P i)) (ec27420_2864_1_1032 P y i)) (ZMod.intCast_zmod_eq_zero_iff_dvd (ec27420_2864_1_1032 P y i) (ec27420_2864_1_1034 P i)))))) (@Eq.mpr.{0} (@Dvd.dvd.{0} Int Int.instDvd (ec27420_2864_1_16 (ec27420_2864_1_1034 P i)) (ec27420_2864_1_1032 P y i)) (@Dvd.dvd.{0} Int Int.instDvd (ec27420_2864_1_1041 P i) (ec27420_2864_1_1032 P y i)) ((by (try delta NPow.toPow Monoid.toNPow Nat.instMonoid); exact (@congrArg.{1, 1} Int Prop (ec27420_2864_1_16 (ec27420_2864_1_34 (ec27420_2864_1_12 (@instPowNat.{0} Nat instNatPowNat)) (ec27420_2864_1_1029 P i) (OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters.s P))) (ec27420_2864_1_1041 P i) (fun (_a : Int) ↦ @Dvd.dvd.{0} Int Int.instDvd _a (ec27420_2864_1_1032 P y i)) (Int.natCast_pow (ec27420_2864_1_1029 P i) (OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters.s P))))) (@OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.Admissible.cong P y hy i hi)))))))) (ec27420_2864_1_1062 P x i)))

omit hy in
theorem ec27420_2864_1_1072 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (y : OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.Label P → Int), OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.Admissible P y → ∀ (x : OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.Mask P) (i : Fin (OAI.NumberTheory.ABC.Scale.N (OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters.σ P))), @Ne.{1} (Fin (OAI.NumberTheory.ABC.Scale.N (OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters.σ P))) i (OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters.star P) → @Eq.{1} Prop (@Eq.{1} (@OAI.NumberTheory.ABC.Decoder.G.{0} (OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters.s P) (ZMod (ec27420_2864_1_1034 P i)) (ec27420_2864_1_1036 P i)) (ec27420_2864_1_1069 P y x i) (ec27420_2864_1_1069 P y x i)) True → @Eq.{1} Prop (@Eq.{1} (@OAI.NumberTheory.ABC.Decoder.G.{0} (OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters.s P) (ZMod (ec27420_2864_1_1034 P i)) (ec27420_2864_1_1036 P i)) (ec27420_2864_1_1066 P y x i) (ec27420_2864_1_1065 P y x i)) True :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (y : OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.Label P → Int) (hy : OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.Admissible P y) (x : OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.Mask P) (i : Fin (OAI.NumberTheory.ABC.Scale.N (OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters.σ P))) (hi : @Ne.{1} (Fin (OAI.NumberTheory.ABC.Scale.N (OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters.σ P))) i (OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters.star P)) ↦ @Eq.trans.{1} Prop (@Eq.{1} (@OAI.NumberTheory.ABC.Decoder.G.{0} (OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters.s P) (ZMod (ec27420_2864_1_1034 P i)) (ec27420_2864_1_1036 P i)) (ec27420_2864_1_1066 P y x i) (ec27420_2864_1_1065 P y x i)) (@Eq.{1} (@OAI.NumberTheory.ABC.Decoder.G.{0} (OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters.s P) (ZMod (ec27420_2864_1_1034 P i)) (ec27420_2864_1_1036 P i)) (ec27420_2864_1_1069 P y x i) (ec27420_2864_1_1069 P y x i)) True (ec27420_2864_1_1071 P y hy x i hi)

omit hy in
theorem ec27420_2864_1_1073 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (y : OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.Label P → Int), OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.Admissible P y → ∀ (x : OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.Mask P) (i : Fin (OAI.NumberTheory.ABC.Scale.N (OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters.σ P))), @Ne.{1} (Fin (OAI.NumberTheory.ABC.Scale.N (OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters.σ P))) i (OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters.star P) → @Eq.{1} Prop (@Eq.{1} (@OAI.NumberTheory.ABC.Decoder.G.{0} (OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters.s P) (ZMod (ec27420_2864_1_1034 P i)) (ec27420_2864_1_1036 P i)) (ec27420_2864_1_1066 P y x i) (ec27420_2864_1_1065 P y x i)) True :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (y : OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.Label P → Int) (hy : OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.Admissible P y) (x : OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.Mask P) (i : Fin (OAI.NumberTheory.ABC.Scale.N (OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters.σ P))) (hi : @Ne.{1} (Fin (OAI.NumberTheory.ABC.Scale.N (OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters.σ P))) i (OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters.star P)) ↦ ec27420_2864_1_1072 P y hy x i hi (@eq_self.{1} (@OAI.NumberTheory.ABC.Decoder.G.{0} (OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters.s P) (ZMod (ec27420_2864_1_1034 P i)) (ec27420_2864_1_1036 P i)) (ec27420_2864_1_1069 P y x i))

omit hy in
theorem ec27420_2864_1_1074 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (y : OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.Label P → Int), OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.Admissible P y → ∀ (x : OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.Mask P) (i : Fin (OAI.NumberTheory.ABC.Scale.N (OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters.σ P))), @Ne.{1} (Fin (OAI.NumberTheory.ABC.Scale.N (OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters.σ P))) i (OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters.star P) → @Eq.{1} (@OAI.NumberTheory.ABC.Decoder.G.{0} (OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters.s P) (ZMod (ec27420_2864_1_1034 P i)) (ec27420_2864_1_1036 P i)) (ec27420_2864_1_1066 P y x i) (ec27420_2864_1_1065 P y x i) :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (y : OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.Label P → Int) (hy : OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.Admissible P y) (x : OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.Mask P) (i : Fin (OAI.NumberTheory.ABC.Scale.N (OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters.σ P))) (hi : @Ne.{1} (Fin (OAI.NumberTheory.ABC.Scale.N (OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters.σ P))) i (OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters.star P)) ↦ @of_eq_true (@Eq.{1} (@OAI.NumberTheory.ABC.Decoder.G.{0} (OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters.s P) (ZMod (ec27420_2864_1_1034 P i)) (ec27420_2864_1_1036 P i)) (ec27420_2864_1_1066 P y x i) (ec27420_2864_1_1065 P y x i)) (ec27420_2864_1_1073 P y hy x i hi)

set_option maxRecDepth 4000000 in
set_option maxHeartbeats 2000000 in
lemma fits_central {x : Mask P} (hx : _root_.OAI.NumberTheory.ABC.Effective.Fold.Tiny (span P 385) x) :
    FitsLabel (fun i => central P.s (y i) * x) := by
  exact (fun (i : Fin (OAI.NumberTheory.ABC.Scale.N (OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters.σ P))) (hi : @Ne (Fin (OAI.NumberTheory.ABC.Scale.N (OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters.σ P))) i (OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters.star P)) ↦ @And.intro (@OAI.NumberTheory.ABC.Effective.Fold.Tiny (OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters.s P) (ec27420_2864_1_147 P) (ec27420_2864_1_1037 P y x i)) (@Eq (@OAI.NumberTheory.ABC.Decoder.G (OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters.s P) (ZMod (ec27420_2864_1_1034 P i)) (ec27420_2864_1_1036 P i)) (ec27420_2864_1_1066 P y x i) (ec27420_2864_1_1065 P y x i)) (@OAI.NumberTheory.ABC.Effective.Fold.Tiny.mono (OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters.s P) (ec27420_2864_1_1035 P y x i) (ec27420_2864_1_147 P) (ec27420_2864_1_87 (ec27420_2864_1_190 P (ec27420_2864_1_273 P)) (ec27420_2864_1_274 P)) (@OAI.NumberTheory.ABC.Effective.Fold.Tiny.mul (OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters.s P) (ec27420_2864_1_1031 P y i) x (ec27420_2864_1_274 P) (ec27420_2864_1_273 P) (@OAI.NumberTheory.ABC.Effective.Fold.Tiny.central (OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters.s P) (ec27420_2864_1_273 P) (OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.s_ne_zero P) (y i) (@LT.lt.le Real Real.instPreorder (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) (ec27420_2864_1_273 P) (OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.span_pos P ec27420_2864_1_261)) (@OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.Admissible.small P y hy i hi)) hx) (ec27420_2864_1_1027 P)) (ec27420_2864_1_1074 P y hy x i hi))

omit hy in
@[reducible] noncomputable def ec27420_3653_1_23 :
    Nat → Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.pos ec27420_3653_1_21

omit hy in
@[reducible] noncomputable def ec27420_3653_1_24 :
    Nat → Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.neg ec27420_3653_1_21

omit hy in
@[reducible] noncomputable def ec27420_3653_1_26 :
    Nat :=
  ec27420_3653_1_23 (nat_lit 1)

omit hy in
@[reducible] noncomputable def ec27420_3653_1_29 :
    Nat :=
  ec27420_3653_1_24 (nat_lit 1)

omit hy in
theorem ec27420_3653_1_33 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (C : OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.Setup P) (L : Real) (b : @OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.Pad P C L) {f g : @OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.Pad.I P C L b → OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.Mask P}, @Eq.{1} (@OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.Pad.I P C L b → OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.Mask P) f g → ∀ (a : @OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.Pad.I P C L b), @Eq.{1} (OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.Mask P) (f a) (g a) :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (C : OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.Setup P) (L : Real) (b : @OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.Pad P C L) ↦ @congrFun'.{1, 1} (@OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.Pad.I P C L b) (OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.Mask P)

omit hy in
@[reducible] noncomputable def ec27420_3653_1_35 :
    Nat :=
  Nat.add (nat_lit 0) ec27420_3653_1_26

omit hy in
@[reducible] noncomputable def ec27420_3653_1_36 :
    Nat :=
  ec27420_3653_1_23 ec27420_3653_1_2

omit hy in
@[reducible] noncomputable def ec27420_3653_1_37 :
    Nat :=
  Nat.mul (nat_lit 1000000) ec27420_3653_1_29

omit hy in
theorem ec27420_3653_1_38 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (C : OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.Setup P) (L : Real) (b : @OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.Pad P C L) {a₁ a₂ : OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.Mask P} (f : OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.Mask P → @OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.Pad.I P C L b → OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.Mask P), @Eq.{1} (OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.Mask P) a₁ a₂ → @Eq.{1} (@OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.Pad.I P C L b → OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.Mask P) (f a₁) (f a₂) :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (C : OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.Setup P) (L : Real) (b : @OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.Pad P C L) ↦ @congrArg.{1, 1} (OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.Mask P) (@OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.Pad.I P C L b → OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.Mask P)

omit hy in
@[reducible] noncomputable def ec27420_3653_1_42 :
    Nat :=
  Nat.mul (Nat.succ (nat_lit 999999)) ec27420_3653_1_35

omit hy in
theorem ec27420_3653_1_46 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (C : OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.Setup P) (L : Real) (b : @OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.Pad P C L) (J : Type) {f g : OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.Label P → Prod.{0, 0} J (@OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.Pad.I P C L b) → OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.Mask P}, (∀ (x : OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.Label P), @Eq.{1} (Prod.{0, 0} J (@OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.Pad.I P C L b) → OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.Mask P) (f x) (g x)) → @Eq.{1} (OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.Label P → Prod.{0, 0} J (@OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.Pad.I P C L b) → OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.Mask P) f g :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (C : OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.Setup P) (L : Real) (b : @OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.Pad P C L) (J : Type) ↦ @funext.{1, 1} (OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.Label P) fun (x : OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.Label P) ↦ Prod.{0, 0} J (@OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.Pad.I P C L b) → OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.Mask P

omit hy in
theorem ec27420_3653_1_48 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (C : OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.Setup P) (L : Real) (b : @OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.Pad P C L) (J : Type) (ec_h0 : Fintype.{0} J) {x y : OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.Label P → Prod.{0, 0} J (@OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.Pad.I P C L b) → OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.Mask P}, (∀ (j : J), @OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.CongruentTransport P (@OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.Pad.I P C L b) (ec27420_3653_1_19 P C L b) C (fun (i : OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.Label P) (k : @OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.Pad.I P C L b) ↦ x i (@Prod.mk.{0, 0} J (@OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.Pad.I P C L b) j k)) (fun (i : OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.Label P) (k : @OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.Pad.I P C L b) ↦ y i (@Prod.mk.{0, 0} J (@OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.Pad.I P C L b) j k)) (OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.connFee P)) → @OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.CongruentTransport P (Prod.{0, 0} J (@OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.Pad.I P C L b)) (@instFintypeProd.{0, 0} J (@OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.Pad.I P C L b) ec_h0 (ec27420_3653_1_19 P C L b)) C x y (OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.connFee P) :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (C : OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.Setup P) (L : Real) (b : @OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.Pad P C L) (J : Type) (ec_h0 : Fintype.{0} J) ↦ @OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.CongruentTransport.batch P J (@OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.Pad.I P C L b) ec_h0 (ec27420_3653_1_19 P C L b) C (OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.connFee P)

omit hy in
@[reducible] noncomputable def ec27420_3653_1_53 :
    Nat :=
  Nat.add ec27420_3653_1_37 ec27420_3653_1_36

omit hy in
theorem ec27420_3653_1_73 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters), @LE.le.{0} Real Real.instLE (@Nat.cast.{0} Real Real.instNatCast ec27420_3653_1_62) (@Nat.cast.{0} Real Real.instNatCast (OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters.s P)) :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Asym.natLe ec27420_3653_1_62 (OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters.s P) (OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.scale_bounds P).1

omit hy in
theorem ec27420_3653_1_79 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters), And (@LT.lt.{0} Real Real.instLT (@OfNat.ofNat.{0} Real (nat_lit 0) (@Zero.toOfNat0.{0} Real Real.instZero)) (Real.exp (ec27420_3653_1_78 P))) (@Eq.{1} Real (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.false (Real.exp (ec27420_3653_1_78 P))) (ec27420_3653_1_78 P)) :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Rules.exp_false (ec27420_3653_1_78 P)

omit hy in
theorem ec27420_3653_1_90 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters), And (@LT.lt.{0} Real Real.instLT (@OfNat.ofNat.{0} Real (nat_lit 0) (@Zero.toOfNat0.{0} Real Real.instZero)) (ec27420_3653_1_83 P) → @LT.lt.{0} Real Real.instLT (@OfNat.ofNat.{0} Real (nat_lit 0) (@Zero.toOfNat0.{0} Real Real.instZero)) (OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters.H P) → @LT.lt.{0} Real Real.instLT (@OfNat.ofNat.{0} Real (nat_lit 0) (@Zero.toOfNat0.{0} Real Real.instZero)) (@HMul.hMul.{0, 0, 0} Real Real Real (@instHMul.{0} Real Real.instMul) (ec27420_3653_1_83 P) (OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters.H P))) (And (@LT.lt.{0} Real Real.instLT (@OfNat.ofNat.{0} Real (nat_lit 0) (@Zero.toOfNat0.{0} Real Real.instZero)) (ec27420_3653_1_83 P) → @LT.lt.{0} Real Real.instLT (OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters.H P) (@OfNat.ofNat.{0} Real (nat_lit 0) (@Zero.toOfNat0.{0} Real Real.instZero)) → @LT.lt.{0} Real Real.instLT (@HMul.hMul.{0, 0, 0} Real Real Real (@instHMul.{0} Real Real.instMul) (ec27420_3653_1_83 P) (OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters.H P)) (@OfNat.ofNat.{0} Real (nat_lit 0) (@Zero.toOfNat0.{0} Real Real.instZero))) (And (@LT.lt.{0} Real Real.instLT (ec27420_3653_1_83 P) (@OfNat.ofNat.{0} Real (nat_lit 0) (@Zero.toOfNat0.{0} Real Real.instZero)) → @LT.lt.{0} Real Real.instLT (@OfNat.ofNat.{0} Real (nat_lit 0) (@Zero.toOfNat0.{0} Real Real.instZero)) (OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters.H P) → @LT.lt.{0} Real Real.instLT (@HMul.hMul.{0, 0, 0} Real Real Real (@instHMul.{0} Real Real.instMul) (ec27420_3653_1_83 P) (OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters.H P)) (@OfNat.ofNat.{0} Real (nat_lit 0) (@Zero.toOfNat0.{0} Real Real.instZero))) (And (@LT.lt.{0} Real Real.instLT (ec27420_3653_1_83 P) (@OfNat.ofNat.{0} Real (nat_lit 0) (@Zero.toOfNat0.{0} Real Real.instZero)) → @LT.lt.{0} Real Real.instLT (OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters.H P) (@OfNat.ofNat.{0} Real (nat_lit 0) (@Zero.toOfNat0.{0} Real Real.instZero)) → @LT.lt.{0} Real Real.instLT (@OfNat.ofNat.{0} Real (nat_lit 0) (@Zero.toOfNat0.{0} Real Real.instZero)) (@HMul.hMul.{0, 0, 0} Real Real Real (@instHMul.{0} Real Real.instMul) (ec27420_3653_1_83 P) (OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters.H P))) (And (@LE.le.{0} Real Real.instLE (@OfNat.ofNat.{0} Real (nat_lit 0) (@Zero.toOfNat0.{0} Real Real.instZero)) (ec27420_3653_1_83 P) → @LE.le.{0} Real Real.instLE (@OfNat.ofNat.{0} Real (nat_lit 0) (@Zero.toOfNat0.{0} Real Real.instZero)) (OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters.H P) → @LE.le.{0} Real Real.instLE (@OfNat.ofNat.{0} Real (nat_lit 0) (@Zero.toOfNat0.{0} Real Real.instZero)) (@HMul.hMul.{0, 0, 0} Real Real Real (@instHMul.{0} Real Real.instMul) (ec27420_3653_1_83 P) (OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters.H P))) (And (@LE.le.{0} Real Real.instLE (@OfNat.ofNat.{0} Real (nat_lit 0) (@Zero.toOfNat0.{0} Real Real.instZero)) (ec27420_3653_1_83 P) → @LE.le.{0} Real Real.instLE (OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters.H P) (@OfNat.ofNat.{0} Real (nat_lit 0) (@Zero.toOfNat0.{0} Real Real.instZero)) → @LE.le.{0} Real Real.instLE (@HMul.hMul.{0, 0, 0} Real Real Real (@instHMul.{0} Real Real.instMul) (ec27420_3653_1_83 P) (OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters.H P)) (@OfNat.ofNat.{0} Real (nat_lit 0) (@Zero.toOfNat0.{0} Real Real.instZero))) (And (@LE.le.{0} Real Real.instLE (ec27420_3653_1_83 P) (@OfNat.ofNat.{0} Real (nat_lit 0) (@Zero.toOfNat0.{0} Real Real.instZero)) → @LE.le.{0} Real Real.instLE (@OfNat.ofNat.{0} Real (nat_lit 0) (@Zero.toOfNat0.{0} Real Real.instZero)) (OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters.H P) → @LE.le.{0} Real Real.instLE (@HMul.hMul.{0, 0, 0} Real Real Real (@instHMul.{0} Real Real.instMul) (ec27420_3653_1_83 P) (OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters.H P)) (@OfNat.ofNat.{0} Real (nat_lit 0) (@Zero.toOfNat0.{0} Real Real.instZero))) (And (@LE.le.{0} Real Real.instLE (ec27420_3653_1_83 P) (@OfNat.ofNat.{0} Real (nat_lit 0) (@Zero.toOfNat0.{0} Real Real.instZero)) → @LE.le.{0} Real Real.instLE (OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters.H P) (@OfNat.ofNat.{0} Real (nat_lit 0) (@Zero.toOfNat0.{0} Real Real.instZero)) → @LE.le.{0} Real Real.instLE (@OfNat.ofNat.{0} Real (nat_lit 0) (@Zero.toOfNat0.{0} Real Real.instZero)) (@HMul.hMul.{0, 0, 0} Real Real Real (@instHMul.{0} Real Real.instMul) (ec27420_3653_1_83 P) (OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters.H P))) (And (@LE.le.{0} Real Real.instLE (@OfNat.ofNat.{0} Real (nat_lit 0) (@Zero.toOfNat0.{0} Real Real.instZero)) (ec27420_3653_1_83 P) → @LE.le.{0} Real Real.instLE (ec27420_3653_1_83 P) (@OfNat.ofNat.{0} Real (nat_lit 0) (@Zero.toOfNat0.{0} Real Real.instZero)) → @Eq.{1} Real (@HMul.hMul.{0, 0, 0} Real Real Real (@instHMul.{0} Real Real.instMul) (ec27420_3653_1_83 P) (OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters.H P)) (@OfNat.ofNat.{0} Real (nat_lit 0) (@Zero.toOfNat0.{0} Real Real.instZero))) (And (@LE.le.{0} Real Real.instLE (@OfNat.ofNat.{0} Real (nat_lit 0) (@Zero.toOfNat0.{0} Real Real.instZero)) (OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters.H P) → @LE.le.{0} Real Real.instLE (OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters.H P) (@OfNat.ofNat.{0} Real (nat_lit 0) (@Zero.toOfNat0.{0} Real Real.instZero)) → @Eq.{1} Real (@HMul.hMul.{0, 0, 0} Real Real Real (@instHMul.{0} Real Real.instMul) (ec27420_3653_1_83 P) (OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters.H P)) (@OfNat.ofNat.{0} Real (nat_lit 0) (@Zero.toOfNat0.{0} Real Real.instZero))) (And (@LT.lt.{0} Real Real.instLT (@OfNat.ofNat.{0} Real (nat_lit 0) (@Zero.toOfNat0.{0} Real Real.instZero)) (@HMul.hMul.{0, 0, 0} Real Real Real (@instHMul.{0} Real Real.instMul) (ec27420_3653_1_83 P) (OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters.H P)) → @Eq.{1} Real (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.false (@HMul.hMul.{0, 0, 0} Real Real Real (@instHMul.{0} Real Real.instMul) (ec27420_3653_1_83 P) (OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters.H P))) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.add (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.false (ec27420_3653_1_83 P)) (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.false (OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters.H P)))) (@LT.lt.{0} Real Real.instLT (@HMul.hMul.{0, 0, 0} Real Real Real (@instHMul.{0} Real Real.instMul) (ec27420_3653_1_83 P) (OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters.H P)) (@OfNat.ofNat.{0} Real (nat_lit 0) (@Zero.toOfNat0.{0} Real Real.instZero)) → @Eq.{1} Real (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.false (@HMul.hMul.{0, 0, 0} Real Real Real (@instHMul.{0} Real Real.instMul) (ec27420_3653_1_83 P) (OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters.H P))) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.add (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.false (ec27420_3653_1_83 P)) (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.false (OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters.H P)))))))))))))) :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Rules.mul_rules Bool.false (ec27420_3653_1_83 P) (OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters.H P)

omit hy in
theorem ec27420_3653_1_107 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (C : OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.Setup P) (L : Real) (b : @OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.Pad P C L) (J : Type) (ec_h0 : Fintype.{0} J) {y z : OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.Label P → Prod.{0, 0} J (@OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.Pad.I P C L b) → OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.Mask P} {l l' : Real}, @OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.CongruentTransport P (Prod.{0, 0} J (@OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.Pad.I P C L b)) (ec27420_3653_1_44 P C L b J ec_h0) C (ec27420_3653_1_64 P C L b J) y l → @OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.CongruentTransport P (Prod.{0, 0} J (@OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.Pad.I P C L b)) (ec27420_3653_1_44 P C L b J ec_h0) C y z l' → @OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.CongruentTransport P (Prod.{0, 0} J (@OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.Pad.I P C L b)) (ec27420_3653_1_44 P C L b J ec_h0) C (ec27420_3653_1_64 P C L b J) z (@HAdd.hAdd.{0, 0, 0} Real Real Real (@instHAdd.{0} Real Real.instAdd) l l') :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (C : OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.Setup P) (L : Real) (b : @OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.Pad P C L) (J : Type) (ec_h0 : Fintype.{0} J) ↦ @OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.CongruentTransport.trans P (Prod.{0, 0} J (@OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.Pad.I P C L b)) (ec27420_3653_1_44 P C L b J ec_h0) C (ec27420_3653_1_64 P C L b J)

omit hy in
theorem ec27420_3653_1_231 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (d : Nat) (x : Real) (t : OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 19924768308) d), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 19924768308) ec27420_3653_1_92 (ec27420_3653_1_228 P) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 19924768308) d) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 19924768308) d x t) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 19924768308) ec27420_3653_1_92 (ec27420_3653_1_228 P)) x (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.pos ec27420_3653_1_92 d) :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.atomP (nat_lit 19924768308) ec27420_3653_1_92 (ec27420_3653_1_228 P)

omit hy in
theorem ec27420_3653_1_232 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (d : Nat) (x : Real) (t : OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 19924768308) d), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 19924768308) ec27420_3653_1_92 (ec27420_3653_1_228 P) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 19924768308) d) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 19924768308) d x t) → @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 19924768308) ec27420_3653_1_92 (ec27420_3653_1_228 P) d t :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.tail (nat_lit 19924768308) ec27420_3653_1_92 (ec27420_3653_1_228 P)

omit hy in
theorem ec27420_3653_1_233 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 19924768308) ec27420_3653_1_92 (ec27420_3653_1_228 P) ec27420_3653_1_92 (ec27420_3653_1_228 P) :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.full (nat_lit 19924768308) ec27420_3653_1_92 (ec27420_3653_1_228 P)

omit hy in
theorem ec27420_3653_1_234 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (d : Nat) (x : Real) (t : OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 19924768308) d), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 19924768308) ec27420_3653_1_92 (ec27420_3653_1_228 P) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 19924768308) d) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 19924768308) d x t) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 19924768308) ec27420_3653_1_92 (ec27420_3653_1_228 P)) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg x) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.neg ec27420_3653_1_92 d) :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.atomM (nat_lit 19924768308) ec27420_3653_1_92 (ec27420_3653_1_228 P)

omit hy in
theorem ec27420_3653_1_236 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (x y : Real) (k l : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec27420_3653_1_230 P) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg x) k → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec27420_3653_1_230 P) y l → @LE.le.{0} Real Real.instLE x y → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec27420_3653_1_230 P) (Nat.add k l) Bool.false :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.ofLE (ec27420_3653_1_230 P)

omit hy in
theorem ec27420_3653_1_237 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (x : Real) (k n : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec27420_3653_1_230 P) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg x) k → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec27420_3653_1_230 P) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale n x)) (Nat.mul n k) :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.scaleM (ec27420_3653_1_230 P)

omit hy in
theorem ec27420_3653_1_239 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (x y : Real) (k l : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec27420_3653_1_230 P) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg x) k → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec27420_3653_1_230 P) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg y) l → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec27420_3653_1_230 P) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.add x y)) (Nat.add k l) :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.addM (ec27420_3653_1_230 P)

omit hy in
theorem ec27420_3653_1_240 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (x y : Real) (k l : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec27420_3653_1_230 P) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg x) k → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec27420_3653_1_230 P) y l → @Eq.{1} Real x y → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec27420_3653_1_230 P) (Nat.add k l) Bool.false :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.ofEq (ec27420_3653_1_230 P)

omit hy in
theorem ec27420_3653_1_241 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (x y : Real) (k l : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec27420_3653_1_230 P) x k → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec27420_3653_1_230 P) y l → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec27420_3653_1_230 P) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.add x y) (Nat.add k l) :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.addP (ec27420_3653_1_230 P)

omit hy in
theorem ec27420_3653_1_242 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (x : Real) (k n : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec27420_3653_1_230 P) x k → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec27420_3653_1_230 P) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale n x) (Nat.mul n k) :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.scaleP (ec27420_3653_1_230 P)

omit hy in
theorem ec27420_3653_1_243 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (x y : Real) (k l : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec27420_3653_1_230 P) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg x) k → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec27420_3653_1_230 P) y l → @LT.lt.{0} Real Real.instLT x y → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec27420_3653_1_230 P) (Nat.add k l) Bool.true :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.ofLT (ec27420_3653_1_230 P)

omit hy in
theorem ec27420_3653_1_244 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (x y : Real) (k l : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec27420_3653_1_230 P) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg x) k → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec27420_3653_1_230 P) y l → @Eq.{1} Real y x → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec27420_3653_1_230 P) (Nat.add k l) Bool.false :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.ofEqRev (ec27420_3653_1_230 P)

omit hy in
theorem ec27420_3653_1_248 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 19924768308) ec27420_3653_1_92 (ec27420_3653_1_228 P) ec27420_3653_1_91 (ec27420_3653_1_227 P) :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) ↦ ec27420_3653_1_232 P ec27420_3653_1_91 (ec27420_3653_1_27 P) (ec27420_3653_1_227 P) (ec27420_3653_1_233 P)

omit hy in
theorem ec27420_3653_1_249 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 19924768308) ec27420_3653_1_92 (ec27420_3653_1_228 P) ec27420_3653_1_87 (ec27420_3653_1_225 P) :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) ↦ ec27420_3653_1_232 P ec27420_3653_1_87 ec27420_3653_1_71 (ec27420_3653_1_225 P) (ec27420_3653_1_248 P)

omit hy in
theorem ec27420_3653_1_250 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 19924768308) ec27420_3653_1_92 (ec27420_3653_1_228 P) ec27420_3653_1_84 (ec27420_3653_1_223 P) :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) ↦ ec27420_3653_1_232 P ec27420_3653_1_84 (ec27420_3653_1_78 P) (ec27420_3653_1_223 P) (ec27420_3653_1_249 P)

omit hy in
theorem ec27420_3653_1_251 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 19924768308) ec27420_3653_1_92 (ec27420_3653_1_228 P) ec27420_3653_1_76 (ec27420_3653_1_222 P) :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) ↦ ec27420_3653_1_232 P ec27420_3653_1_76 (ec27420_3653_1_77 P) (ec27420_3653_1_222 P) (ec27420_3653_1_250 P)

omit hy in
theorem ec27420_3653_1_252 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 19924768308) ec27420_3653_1_92 (ec27420_3653_1_228 P) ec27420_3653_1_75 (ec27420_3653_1_219 P) :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) ↦ ec27420_3653_1_232 P ec27420_3653_1_75 (ec27420_3653_1_85 P) (ec27420_3653_1_219 P) (ec27420_3653_1_251 P)

omit hy in
theorem ec27420_3653_1_253 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 19924768308) ec27420_3653_1_92 (ec27420_3653_1_228 P) ec27420_3653_1_72 (ec27420_3653_1_217 P) :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) ↦ ec27420_3653_1_232 P ec27420_3653_1_72 (ec27420_3653_1_102 P) (ec27420_3653_1_217 P) (ec27420_3653_1_252 P)

omit hy in
theorem ec27420_3653_1_255 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 19924768308) ec27420_3653_1_92 (ec27420_3653_1_228 P)) (ec27420_3653_1_13 P) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.pos ec27420_3653_1_92 ec27420_3653_1_70) :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) ↦ ec27420_3653_1_231 P ec27420_3653_1_70 (ec27420_3653_1_13 P) (ec27420_3653_1_216 P) (ec27420_3653_1_253 P)

omit hy in
theorem ec27420_3653_1_256 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 19924768308) ec27420_3653_1_92 (ec27420_3653_1_228 P) ec27420_3653_1_70 (ec27420_3653_1_216 P) :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) ↦ ec27420_3653_1_232 P ec27420_3653_1_70 (ec27420_3653_1_13 P) (ec27420_3653_1_216 P) (ec27420_3653_1_253 P)

omit hy in
theorem ec27420_3653_1_257 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 19924768308) ec27420_3653_1_92 (ec27420_3653_1_228 P)) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg (ec27420_3653_1_13 P)) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.neg ec27420_3653_1_92 ec27420_3653_1_70) :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) ↦ ec27420_3653_1_234 P ec27420_3653_1_70 (ec27420_3653_1_13 P) (ec27420_3653_1_216 P) (ec27420_3653_1_253 P)

omit hy in
theorem ec27420_3653_1_259 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 19924768308) ec27420_3653_1_92 (ec27420_3653_1_228 P)) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg (ec27420_3653_1_86 P)) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.neg ec27420_3653_1_92 ec27420_3653_1_66) :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) ↦ ec27420_3653_1_234 P ec27420_3653_1_66 (ec27420_3653_1_86 P) (ec27420_3653_1_212 P) (ec27420_3653_1_256 P)

omit hy in
theorem ec27420_3653_1_260 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 19924768308) ec27420_3653_1_92 (ec27420_3653_1_228 P) ec27420_3653_1_66 (ec27420_3653_1_212 P) :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) ↦ ec27420_3653_1_232 P ec27420_3653_1_66 (ec27420_3653_1_86 P) (ec27420_3653_1_212 P) (ec27420_3653_1_256 P)

omit hy in
theorem ec27420_3653_1_261 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 19924768308) ec27420_3653_1_92 (ec27420_3653_1_228 P)) (ec27420_3653_1_86 P) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.pos ec27420_3653_1_92 ec27420_3653_1_66) :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) ↦ ec27420_3653_1_231 P ec27420_3653_1_66 (ec27420_3653_1_86 P) (ec27420_3653_1_212 P) (ec27420_3653_1_256 P)

omit hy in
theorem ec27420_3653_1_263 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 19924768308) ec27420_3653_1_92 (ec27420_3653_1_228 P)) (ec27420_3653_1_106 P) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.pos ec27420_3653_1_92 ec27420_3653_1_59) :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) ↦ ec27420_3653_1_231 P ec27420_3653_1_59 (ec27420_3653_1_106 P) (ec27420_3653_1_206 P) (ec27420_3653_1_260 P)

omit hy in
theorem ec27420_3653_1_264 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 19924768308) ec27420_3653_1_92 (ec27420_3653_1_228 P) ec27420_3653_1_59 (ec27420_3653_1_206 P) :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) ↦ ec27420_3653_1_232 P ec27420_3653_1_59 (ec27420_3653_1_106 P) (ec27420_3653_1_206 P) (ec27420_3653_1_260 P)

omit hy in
theorem ec27420_3653_1_265 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 19924768308) ec27420_3653_1_92 (ec27420_3653_1_228 P)) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg (ec27420_3653_1_106 P)) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.neg ec27420_3653_1_92 ec27420_3653_1_59) :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) ↦ ec27420_3653_1_234 P ec27420_3653_1_59 (ec27420_3653_1_106 P) (ec27420_3653_1_206 P) (ec27420_3653_1_260 P)

omit hy in
theorem ec27420_3653_1_266 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 19924768308) ec27420_3653_1_92 (ec27420_3653_1_228 P)) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg (ec27420_3653_1_14 P)) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.neg ec27420_3653_1_92 ec27420_3653_1_52) :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) ↦ ec27420_3653_1_234 P ec27420_3653_1_52 (ec27420_3653_1_14 P) (ec27420_3653_1_202 P) (ec27420_3653_1_264 P)

omit hy in
theorem ec27420_3653_1_267 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 19924768308) ec27420_3653_1_92 (ec27420_3653_1_228 P)) (ec27420_3653_1_14 P) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.pos ec27420_3653_1_92 ec27420_3653_1_52) :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) ↦ ec27420_3653_1_231 P ec27420_3653_1_52 (ec27420_3653_1_14 P) (ec27420_3653_1_202 P) (ec27420_3653_1_264 P)

omit hy in
theorem ec27420_3653_1_268 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 19924768308) ec27420_3653_1_92 (ec27420_3653_1_228 P) ec27420_3653_1_52 (ec27420_3653_1_202 P) :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) ↦ ec27420_3653_1_232 P ec27420_3653_1_52 (ec27420_3653_1_14 P) (ec27420_3653_1_202 P) (ec27420_3653_1_264 P)

omit hy in
theorem ec27420_3653_1_273 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 19924768308) ec27420_3653_1_92 (ec27420_3653_1_228 P) ec27420_3653_1_49 (ec27420_3653_1_197 P) :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) ↦ ec27420_3653_1_232 P ec27420_3653_1_49 (ec27420_3653_1_60 P) (ec27420_3653_1_197 P) (ec27420_3653_1_268 P)

omit hy in
theorem ec27420_3653_1_274 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 19924768308) ec27420_3653_1_92 (ec27420_3653_1_228 P)) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg (ec27420_3653_1_60 P)) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.neg ec27420_3653_1_92 ec27420_3653_1_49) :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) ↦ ec27420_3653_1_234 P ec27420_3653_1_49 (ec27420_3653_1_60 P) (ec27420_3653_1_197 P) (ec27420_3653_1_268 P)

omit hy in
theorem ec27420_3653_1_275 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 19924768308) ec27420_3653_1_92 (ec27420_3653_1_228 P)) (ec27420_3653_1_60 P) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.pos ec27420_3653_1_92 ec27420_3653_1_49) :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) ↦ ec27420_3653_1_231 P ec27420_3653_1_49 (ec27420_3653_1_60 P) (ec27420_3653_1_197 P) (ec27420_3653_1_268 P)

omit hy in
theorem ec27420_3653_1_279 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 19924768308) ec27420_3653_1_92 (ec27420_3653_1_228 P) ec27420_3653_1_47 (ec27420_3653_1_182 P) :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) ↦ ec27420_3653_1_232 P ec27420_3653_1_47 (OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters.X P) (ec27420_3653_1_182 P) (ec27420_3653_1_273 P)

omit hy in
theorem ec27420_3653_1_280 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 19924768308) ec27420_3653_1_92 (ec27420_3653_1_228 P)) (OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters.X P) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.pos ec27420_3653_1_92 ec27420_3653_1_47) :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) ↦ ec27420_3653_1_231 P ec27420_3653_1_47 (OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters.X P) (ec27420_3653_1_182 P) (ec27420_3653_1_273 P)

omit hy in
theorem ec27420_3653_1_281 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 19924768308) ec27420_3653_1_92 (ec27420_3653_1_228 P)) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg (OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters.X P)) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.neg ec27420_3653_1_92 ec27420_3653_1_47) :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) ↦ ec27420_3653_1_234 P ec27420_3653_1_47 (OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters.X P) (ec27420_3653_1_182 P) (ec27420_3653_1_273 P)

omit hy in
theorem ec27420_3653_1_284 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 19924768308) ec27420_3653_1_92 (ec27420_3653_1_228 P)) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg ec27420_3653_1_10) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.neg ec27420_3653_1_92 ec27420_3653_1_43) :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) ↦ ec27420_3653_1_234 P ec27420_3653_1_43 ec27420_3653_1_10 (ec27420_3653_1_176 P) (ec27420_3653_1_279 P)

omit hy in
theorem ec27420_3653_1_285 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 19924768308) ec27420_3653_1_92 (ec27420_3653_1_228 P)) ec27420_3653_1_10 (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.pos ec27420_3653_1_92 ec27420_3653_1_43) :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) ↦ ec27420_3653_1_231 P ec27420_3653_1_43 ec27420_3653_1_10 (ec27420_3653_1_176 P) (ec27420_3653_1_279 P)

omit hy in
theorem ec27420_3653_1_286 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 19924768308) ec27420_3653_1_92 (ec27420_3653_1_228 P) ec27420_3653_1_43 (ec27420_3653_1_176 P) :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) ↦ ec27420_3653_1_232 P ec27420_3653_1_43 ec27420_3653_1_10 (ec27420_3653_1_176 P) (ec27420_3653_1_279 P)

omit hy in
theorem ec27420_3653_1_292 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 19924768308) ec27420_3653_1_92 (ec27420_3653_1_228 P) ec27420_3653_1_39 ec27420_3653_1_160 :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) ↦ ec27420_3653_1_232 P ec27420_3653_1_39 (ec27420_3653_1_56 P) ec27420_3653_1_160 (ec27420_3653_1_286 P)

omit hy in
theorem ec27420_3653_1_293 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 19924768308) ec27420_3653_1_92 (ec27420_3653_1_228 P)) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg (ec27420_3653_1_56 P)) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.neg ec27420_3653_1_92 ec27420_3653_1_39) :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) ↦ ec27420_3653_1_234 P ec27420_3653_1_39 (ec27420_3653_1_56 P) ec27420_3653_1_160 (ec27420_3653_1_286 P)

omit hy in
theorem ec27420_3653_1_294 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 19924768308) ec27420_3653_1_92 (ec27420_3653_1_228 P)) (ec27420_3653_1_56 P) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.pos ec27420_3653_1_92 ec27420_3653_1_39) :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) ↦ ec27420_3653_1_231 P ec27420_3653_1_39 (ec27420_3653_1_56 P) ec27420_3653_1_160 (ec27420_3653_1_286 P)

omit hy in
theorem ec27420_3653_1_297 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 19924768308) ec27420_3653_1_92 (ec27420_3653_1_228 P) ec27420_3653_1_34 ec27420_3653_1_141 :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) ↦ ec27420_3653_1_232 P ec27420_3653_1_34 ec27420_3653_1_12 ec27420_3653_1_141 (ec27420_3653_1_292 P)

omit hy in
theorem ec27420_3653_1_298 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 19924768308) ec27420_3653_1_92 (ec27420_3653_1_228 P)) ec27420_3653_1_12 (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.pos ec27420_3653_1_92 ec27420_3653_1_34) :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) ↦ ec27420_3653_1_231 P ec27420_3653_1_34 ec27420_3653_1_12 ec27420_3653_1_141 (ec27420_3653_1_292 P)

omit hy in
theorem ec27420_3653_1_299 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 19924768308) ec27420_3653_1_92 (ec27420_3653_1_228 P)) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg ec27420_3653_1_12) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.neg ec27420_3653_1_92 ec27420_3653_1_34) :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) ↦ ec27420_3653_1_234 P ec27420_3653_1_34 ec27420_3653_1_12 ec27420_3653_1_141 (ec27420_3653_1_292 P)

omit hy in
theorem ec27420_3653_1_303 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 19924768308) ec27420_3653_1_92 (ec27420_3653_1_228 P)) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg ec27420_3653_1_11) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.neg ec27420_3653_1_92 ec27420_3653_1_28) :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) ↦ ec27420_3653_1_234 P ec27420_3653_1_28 ec27420_3653_1_11 ec27420_3653_1_119 (ec27420_3653_1_297 P)

omit hy in
theorem ec27420_3653_1_304 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 19924768308) ec27420_3653_1_92 (ec27420_3653_1_228 P) ec27420_3653_1_28 ec27420_3653_1_119 :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) ↦ ec27420_3653_1_232 P ec27420_3653_1_28 ec27420_3653_1_11 ec27420_3653_1_119 (ec27420_3653_1_297 P)

omit hy in
theorem ec27420_3653_1_305 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 19924768308) ec27420_3653_1_92 (ec27420_3653_1_228 P)) ec27420_3653_1_11 (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.pos ec27420_3653_1_92 ec27420_3653_1_28) :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) ↦ ec27420_3653_1_231 P ec27420_3653_1_28 ec27420_3653_1_11 ec27420_3653_1_119 (ec27420_3653_1_297 P)

omit hy in
theorem ec27420_3653_1_310 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 19924768308) ec27420_3653_1_92 (ec27420_3653_1_228 P)) ec27420_3653_1_58 (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.pos ec27420_3653_1_92 ec27420_3653_1_18) :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) ↦ ec27420_3653_1_231 P ec27420_3653_1_18 ec27420_3653_1_58 ec27420_3653_1_57 (ec27420_3653_1_304 P)

omit hy in
theorem ec27420_3653_1_311 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 19924768308) ec27420_3653_1_92 (ec27420_3653_1_228 P)) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg ec27420_3653_1_58) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.neg ec27420_3653_1_92 ec27420_3653_1_18) :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) ↦ ec27420_3653_1_234 P ec27420_3653_1_18 ec27420_3653_1_58 ec27420_3653_1_57 (ec27420_3653_1_304 P)

omit hy in
theorem ec27420_3653_1_312 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 19924768308) ec27420_3653_1_92 (ec27420_3653_1_228 P) ec27420_3653_1_18 ec27420_3653_1_57 :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) ↦ ec27420_3653_1_232 P ec27420_3653_1_18 ec27420_3653_1_58 ec27420_3653_1_57 (ec27420_3653_1_304 P)

omit hy in
theorem ec27420_3653_1_315 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 19924768308) ec27420_3653_1_92 (ec27420_3653_1_228 P)) ec27420_3653_1_8 (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.pos ec27420_3653_1_92 ec27420_3653_1_1) :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) ↦ ec27420_3653_1_231 P ec27420_3653_1_1 ec27420_3653_1_8 ec27420_3653_1_41 (ec27420_3653_1_312 P)

omit hy in
theorem ec27420_3653_1_316 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 19924768308) ec27420_3653_1_92 (ec27420_3653_1_228 P)) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg ec27420_3653_1_8) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.neg ec27420_3653_1_92 ec27420_3653_1_1) :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) ↦ ec27420_3653_1_234 P ec27420_3653_1_1 ec27420_3653_1_8 ec27420_3653_1_41 (ec27420_3653_1_312 P)

omit hy in
theorem ec27420_3653_1_317 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 19924768308) ec27420_3653_1_92 (ec27420_3653_1_228 P) ec27420_3653_1_1 ec27420_3653_1_41 :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) ↦ ec27420_3653_1_232 P ec27420_3653_1_1 ec27420_3653_1_8 ec27420_3653_1_41 (ec27420_3653_1_312 P)

omit hy in
theorem ec27420_3653_1_322 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 19924768308) ec27420_3653_1_92 (ec27420_3653_1_228 P)) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg ec27420_3653_1_25) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.neg ec27420_3653_1_92 (nat_lit 1)) :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) ↦ ec27420_3653_1_234 P (nat_lit 1) ec27420_3653_1_25 (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.nil (nat_lit 19924768308)) (ec27420_3653_1_317 P)

omit hy in
theorem ec27420_3653_1_323 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 19924768308) ec27420_3653_1_92 (ec27420_3653_1_228 P)) ec27420_3653_1_25 (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.pos ec27420_3653_1_92 (nat_lit 1)) :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) ↦ ec27420_3653_1_231 P (nat_lit 1) ec27420_3653_1_25 (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.nil (nat_lit 19924768308)) (ec27420_3653_1_317 P)

end OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport
end
end
end


