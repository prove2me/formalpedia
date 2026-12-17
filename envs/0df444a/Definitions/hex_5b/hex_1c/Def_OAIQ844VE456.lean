-- Prove2me | Definitions.hex_5b.hex_1c.Def_OAIQ844VE456
-- name    : OAIQ844VE456
-- status  : Definition
-- author  : @dbenbenn
-- created : 2026-12-17T00:16:33.893284+00:00
-- url     : https://prove2.me/theorems/5b1c59da-3b3c-55ca-bcf2-cb112ba58f0a
-- title:
--   Definitions bundle OAIQ844VE456 of the split of OpenAI, Vojta's conjecture and strong Bombieri-Lang
-- statement:
--   A definitions bundle of the split of OpenAI's proof of `OAI.NumberTheory.EffectiveVojta.Solvers.solve_correct`, `OAI.NumberTheory.EffectiveVojta.Solvers.prescribed_correct` and `OAI.NumberTheory.EffectiveVojta.Solvers.coverage`, carved from OpenAI's openai/math development (OpenAI, *Vojta's conjecture and strong Bombieri-Lang*, OpenAI Math Release, December 11, 2026, result family 383, [github.com/openai/math](https://github.com/openai/math) at commit 0a7d702, Apache License 2.0) and ported to Lean 4.33.1 and Mathlib 0df444a. The declarations and their proofs are OpenAI's.
--
--   **Contents.** It holds 170 declarations of OpenAI's Lean: 43 definitions and 127 theorems. The definitions and types are `OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.ec27420_2864_1_739`, `OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.ec85815_3236_1_348`, `OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.ec85815_3236_1_409`, `OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.ec85815_3236_1_421`, `OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.ec85815_4058_1_102`, `OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.ec85815_4058_1_103`, `OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.ec85815_4058_1_108`, `OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.ec85815_4058_1_109`, `OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.ec85815_4058_1_28`, `OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.ec85815_4058_1_31`, `OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.ec85815_4058_1_45`, `OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.ec85815_4058_1_46`, `OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.ec85815_4058_1_47`, `OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.ec85815_4058_1_49`, `OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.ec85815_4058_1_50`, `OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.ec85815_4058_1_52`, `OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.ec85815_4058_1_54`, `OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.ec85815_4058_1_56`, `OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.ec85815_4058_1_60`, `OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.ec85815_4058_1_61`, `OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.ec85815_4058_1_62`, `OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.ec85815_4058_1_63`, `OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.ec85815_4058_1_64`, `OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.ec85815_4058_1_65`, `OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.ec85815_4058_1_66`, `OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.ec85815_4058_1_69`, `OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.ec85815_4058_1_72`, `OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.ec85815_4058_1_73`, `OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.ec85815_4058_1_74`, `OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.ec85815_4058_1_75`, `OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.ec85815_4058_1_76`, `OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.ec85815_4058_1_77`, `OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.ec85815_4058_1_78`, `OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.ec85815_4058_1_79`, `OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.ec85815_4058_1_80`, `OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.ec85815_4058_1_81`, `OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.ec85815_4058_1_83`, `OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.ec85815_4058_1_84`, `OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.ec85815_4058_1_85`, `OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.ec85815_4058_1_87` and 3 more.
--
--   **Sources.** They come from these modules of lean/OAI/NumberTheory, in whole or in part: [`EffectiveVojta_Obstruction_HermiteCost`](https://github.com/openai/math/blob/0a7d702ba75db81ba09de7600adeefcd637588c1/lean/OAI/NumberTheory/EffectiveVojta/Obstruction/HermiteCost.lean), [`EffectiveVojta_Obstruction_PaddedPath`](https://github.com/openai/math/blob/0a7d702ba75db81ba09de7600adeefcd637588c1/lean/OAI/NumberTheory/EffectiveVojta/Obstruction/PaddedPath.lean).
--
--   **Imports.** It imports the bundle `OAIQ844VE448` of this split.
--
--   **Imported by** (directly, in this split): the bundles `OAIQ844VE466`, `OAIQ844VE467` and `OAIQ844VE468`.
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
import Definitions.hex_3a.hex_01.Def_OAIQ844VE448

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

variable (hf : InterpolationScale P f) (hc : Count C f m ν)
include hf hc

omit hf hc in
@[reducible] noncomputable def ec85815_3236_1_348 :
    Nat → Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.neg ec85815_3236_1_341

omit hf hc in
@[reducible] noncomputable def ec85815_3236_1_409 :
    Nat :=
  ec85815_3236_1_348 ec85815_3236_1_149

omit hf hc in
@[reducible] noncomputable def ec85815_3236_1_421 :
    Nat :=
  ec85815_3236_1_348 ec85815_3236_1_163

omit hf hc in
theorem ec85815_3236_1_789 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 12) ec85815_3236_1_57 (ec85815_3236_1_465 P) ec85815_3236_1_16 (ec85815_3236_1_344 P) :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) ↦ ec85815_3236_1_89 (ec85815_3236_1_465 P) ec85815_3236_1_16 (ec85815_3236_1_211 P) (ec85815_3236_1_344 P) (ec85815_3236_1_493 P)

omit hf hc in
theorem ec85815_3236_1_936 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (f : Real) (d : Nat) (x : Real) (t : OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 48883067041668) d), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 48883067041668) ec85815_3236_1_298 (ec85815_3236_1_933 P f) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 48883067041668) d) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 48883067041668) d x t) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 48883067041668) ec85815_3236_1_298 (ec85815_3236_1_933 P f)) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg x) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.neg ec85815_3236_1_298 d) :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (f : Real) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.atomM (nat_lit 48883067041668) ec85815_3236_1_298 (ec85815_3236_1_933 P f)

omit hf hc in
theorem ec85815_3236_1_937 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (f : Real) (d : Nat) (x : Real) (t : OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 48883067041668) d), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 48883067041668) ec85815_3236_1_298 (ec85815_3236_1_933 P f) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 48883067041668) d) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 48883067041668) d x t) → @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 48883067041668) ec85815_3236_1_298 (ec85815_3236_1_933 P f) d t :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (f : Real) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.tail (nat_lit 48883067041668) ec85815_3236_1_298 (ec85815_3236_1_933 P f)

omit hf hc in
theorem ec85815_3236_1_938 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (f : Real) (d : Nat) (x : Real) (t : OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 48883067041668) d), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 48883067041668) ec85815_3236_1_298 (ec85815_3236_1_933 P f) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 48883067041668) d) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 48883067041668) d x t) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 48883067041668) ec85815_3236_1_298 (ec85815_3236_1_933 P f)) x (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.pos ec85815_3236_1_298 d) :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (f : Real) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.atomP (nat_lit 48883067041668) ec85815_3236_1_298 (ec85815_3236_1_933 P f)

omit hf hc in
theorem ec85815_3236_1_939 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (f : Real), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 48883067041668) ec85815_3236_1_298 (ec85815_3236_1_933 P f) ec85815_3236_1_298 (ec85815_3236_1_933 P f) :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (f : Real) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.full (nat_lit 48883067041668) ec85815_3236_1_298 (ec85815_3236_1_933 P f)

omit hf hc in
theorem ec85815_3236_1_941 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (f : Real) (k l : Nat) (s t : Bool), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec85815_3236_1_940 P f) k s → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec85815_3236_1_940 P f) l t → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec85815_3236_1_940 P f) (Nat.add k l) (Bool.or s t) :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (f : Real) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.sum (ec85815_3236_1_940 P f)

omit hf hc in
theorem ec85815_3236_1_942 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (f x y : Real) (k l : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec85815_3236_1_940 P f) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg x) k → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec85815_3236_1_940 P f) y l → @Eq.{1} Real x y → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec85815_3236_1_940 P f) (Nat.add k l) Bool.false :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (f : Real) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.ofEq (ec85815_3236_1_940 P f)

omit hf hc in
theorem ec85815_3236_1_943 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (f : Real) (k : Nat) (s : Bool) (n : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec85815_3236_1_940 P f) k s → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec85815_3236_1_940 P f) (Nat.mul (Nat.succ n) k) s :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (f : Real) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.mul (ec85815_3236_1_940 P f)

omit hf hc in
theorem ec85815_3236_1_944 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (f x : Real) (k n : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec85815_3236_1_940 P f) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg x) k → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec85815_3236_1_940 P f) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale n x)) (Nat.mul n k) :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (f : Real) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.scaleM (ec85815_3236_1_940 P f)

omit hf hc in
theorem ec85815_3236_1_945 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (f x : Real) (k : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec85815_3236_1_940 P f) x k → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec85815_3236_1_940 P f) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg x)) k :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (f : Real) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.negM (ec85815_3236_1_940 P f)

omit hf hc in
theorem ec85815_3236_1_947 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (f x y : Real) (k l : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec85815_3236_1_940 P f) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg x) k → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec85815_3236_1_940 P f) y l → @Eq.{1} Real y x → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec85815_3236_1_940 P f) (Nat.add k l) Bool.false :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (f : Real) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.ofEqRev (ec85815_3236_1_940 P f)

omit hf hc in
theorem ec85815_3236_1_949 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (f x : Real) (k n : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec85815_3236_1_940 P f) x k → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec85815_3236_1_940 P f) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale n x) (Nat.mul n k) :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (f : Real) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.scaleP (ec85815_3236_1_940 P f)

omit hf hc in
theorem ec85815_3236_1_951 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (f x y : Real) (k l : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec85815_3236_1_940 P f) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg x) k → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec85815_3236_1_940 P f) y l → @LT.lt.{0} Real Real.instLT x y → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec85815_3236_1_940 P f) (Nat.add k l) Bool.true :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (f : Real) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.ofLT (ec85815_3236_1_940 P f)

omit hf hc in
theorem ec85815_3236_1_971 :
    @LT.lt.{0} Real Real.instLT OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.zero ec85815_3236_1_232 :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.concludeLT (nat_lit 4000004) ec85815_3236_1_51 ec85815_3236_1_292 (Nat.add ec85815_3236_1_144 ec85815_3236_1_176) OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.zero ec85815_3236_1_232 (nat_lit 0) (ec85815_3236_1_67 ec85815_3236_1_4) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.zeroP ec85815_3236_1_312) (ec85815_3236_1_317 ec85815_3236_1_4 ec85815_3236_1_232 ec85815_3236_1_129 ec85815_3236_1_315) (nat_lit 0) (@Eq.refl.{1} Bool Bool.true) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.sum ec85815_3236_1_312 ec85815_3236_1_144 ec85815_3236_1_176 Bool.true Bool.false (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.mul ec85815_3236_1_312 ec85815_3236_1_123 Bool.true (nat_lit 999999) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.ofLT ec85815_3236_1_312 OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.zero ec85815_3236_1_62 (nat_lit 0) ec85815_3236_1_86 (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.zeroM ec85815_3236_1_312) (ec85815_3236_1_314 (nat_lit 1) ec85815_3236_1_62 (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.nil (nat_lit 4000004)) ec85815_3236_1_639) OAI.NumberTheory.Transcendence.Arith.Scl.Rules.one_rule)) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.ofEqRev ec85815_3236_1_312 (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale (nat_lit 1000000) ec85815_3236_1_62) ec85815_3236_1_232 ec85815_3236_1_114 ec85815_3236_1_122 (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.scaleM ec85815_3236_1_312 ec85815_3236_1_62 ec85815_3236_1_99 (nat_lit 1000000) (ec85815_3236_1_317 (nat_lit 1) ec85815_3236_1_62 (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.nil (nat_lit 4000004)) ec85815_3236_1_639)) (ec85815_3236_1_314 ec85815_3236_1_4 ec85815_3236_1_232 ec85815_3236_1_129 ec85815_3236_1_315) (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.Scale.linear ec85815_3236_1_232 ec85815_3236_1_62 Bool.false (nat_lit 1000000) (nat_lit 0) ec85815_3236_1_216)))

omit hf hc in
theorem ec85815_3236_1_975 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters), @LT.lt.{0} Real Real.instLT OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.zero (ec85815_3236_1_58 P) :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.chainSW OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.zero ec85815_3236_1_232 (ec85815_3236_1_58 P) ec85815_3236_1_971 (ec85815_3236_1_242 P)

omit hf hc in
theorem ec85815_3236_1_978 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters), @LT.lt.{0} Real Real.instLT (@OfNat.ofNat.{0} Real (nat_lit 0) (@Zero.toOfNat0.{0} Real Real.instZero)) (@HPow.hPow.{0, 0, 0} Real Nat Real (@instHPow.{0, 0} Real Nat (@NPow.toPow.{0} Real (@Monoid.toNPow.{0} Real Real.instMonoid))) (ec85815_3236_1_58 P) ec85815_3236_1_50) :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) ↦ (ec85815_3236_1_161 P).1 (ec85815_3236_1_975 P)

omit hf hc in
theorem ec85815_3236_1_1024 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (f : Real), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 48883067041668) ec85815_3236_1_298 (ec85815_3236_1_933 P f) ec85815_3236_1_297 (ec85815_3236_1_927 P f) :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (f : Real) ↦ ec85815_3236_1_937 P f ec85815_3236_1_297 (ec85815_3236_1_209 P) (ec85815_3236_1_927 P f) (ec85815_3236_1_939 P f)

omit hf hc in
theorem ec85815_3236_1_1026 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters), @LT.lt.{0} Real Real.instLT (@OfNat.ofNat.{0} Real (nat_lit 0) (@Zero.toOfNat0.{0} Real Real.instZero)) (@Inv.inv.{0} Real Real.instInv (ec85815_3236_1_313 P)) :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) ↦ (ec85815_3236_1_331 P).2.1 (ec85815_3236_1_95 (ec85815_3236_1_465 P) (Nat.add ec85815_3236_1_153 ec85815_3236_1_172) OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.zero (ec85815_3236_1_313 P) (nat_lit 0) ec85815_3236_1_93 (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.zeroP (ec85815_3236_1_501 P)) (ec85815_3236_1_503 P (nat_lit 1) (ec85815_3236_1_313 P) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.nil (nat_lit 12)) (ec85815_3236_1_789 P)) (nat_lit 0) (@Eq.refl.{1} Bool Bool.true) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.sum (ec85815_3236_1_501 P) ec85815_3236_1_153 ec85815_3236_1_172 Bool.true Bool.false (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.mul (ec85815_3236_1_501 P) ec85815_3236_1_127 Bool.true (nat_lit 1) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.ofLT (ec85815_3236_1_501 P) OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.zero (ec85815_3236_1_211 P) (nat_lit 0) ec85815_3236_1_109 (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.zeroM (ec85815_3236_1_501 P)) (ec85815_3236_1_496 P ec85815_3236_1_16 (ec85815_3236_1_211 P) (ec85815_3236_1_344 P) (ec85815_3236_1_493 P)) (ec85815_3236_1_978 P))) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.ofEqRev (ec85815_3236_1_501 P) (ec85815_3236_1_226 P) (ec85815_3236_1_313 P) ec85815_3236_1_135 ec85815_3236_1_97 (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.scaleM (ec85815_3236_1_501 P) (ec85815_3236_1_211 P) ec85815_3236_1_108 (nat_lit 2) (ec85815_3236_1_503 P ec85815_3236_1_16 (ec85815_3236_1_211 P) (ec85815_3236_1_344 P) (ec85815_3236_1_493 P))) (ec85815_3236_1_496 P (nat_lit 1) (ec85815_3236_1_313 P) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.nil (nat_lit 12)) (ec85815_3236_1_789 P)) (ec85815_3236_1_602 P))))

omit hf hc in
theorem ec85815_3236_1_1029 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (f : Real), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 48883067041668) ec85815_3236_1_298 (ec85815_3236_1_933 P f) ec85815_3236_1_290 (ec85815_3236_1_923 P f) :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (f : Real) ↦ ec85815_3236_1_937 P f ec85815_3236_1_290 (ec85815_3236_1_189 P) (ec85815_3236_1_923 P f) (ec85815_3236_1_1024 P f)

omit hf hc in
theorem ec85815_3236_1_1034 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (f : Real), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 48883067041668) ec85815_3236_1_298 (ec85815_3236_1_933 P f) ec85815_3236_1_286 (ec85815_3236_1_921 P f) :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (f : Real) ↦ ec85815_3236_1_937 P f ec85815_3236_1_286 (ec85815_3236_1_7 f) (ec85815_3236_1_921 P f) (ec85815_3236_1_1029 P f)

omit hf hc in
theorem ec85815_3236_1_1037 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (f : Real), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 48883067041668) ec85815_3236_1_298 (ec85815_3236_1_933 P f) ec85815_3236_1_281 (ec85815_3236_1_916 P) :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (f : Real) ↦ ec85815_3236_1_937 P f ec85815_3236_1_281 (ec85815_3236_1_187 f) (ec85815_3236_1_916 P) (ec85815_3236_1_1034 P f)

omit hf hc in
theorem ec85815_3236_1_1042 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (f : Real), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec85815_3236_1_940 P f) (ec85815_3236_1_53 f) ec85815_3236_1_500 → @Eq.{1} Real (ec85815_3236_1_187 f) (ec85815_3236_1_53 f) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec85815_3236_1_940 P f) (Nat.add ec85815_3236_1_475 ec85815_3236_1_500) Bool.false :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (f : Real) ↦ ec85815_3236_1_942 P f (ec85815_3236_1_187 f) (ec85815_3236_1_53 f) ec85815_3236_1_475 ec85815_3236_1_500 (ec85815_3236_1_936 P f ec85815_3236_1_281 (ec85815_3236_1_187 f) (ec85815_3236_1_916 P) (ec85815_3236_1_1034 P f))

omit hf hc in
theorem ec85815_3236_1_1047 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (f : Real), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 48883067041668) ec85815_3236_1_298 (ec85815_3236_1_933 P f) ec85815_3236_1_268 (ec85815_3236_1_906 P) :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (f : Real) ↦ ec85815_3236_1_937 P f ec85815_3236_1_268 (ec85815_3236_1_347 P) (ec85815_3236_1_906 P) (ec85815_3236_1_1037 P f)

omit hf hc in
theorem ec85815_3236_1_1049 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (f : Real), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 48883067041668) ec85815_3236_1_298 (ec85815_3236_1_933 P f)) (ec85815_3236_1_347 P) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.pos ec85815_3236_1_298 ec85815_3236_1_268) :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (f : Real) ↦ ec85815_3236_1_938 P f ec85815_3236_1_268 (ec85815_3236_1_347 P) (ec85815_3236_1_906 P) (ec85815_3236_1_1037 P f)

omit hf hc in
theorem ec85815_3236_1_1061 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (f : Real), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 48883067041668) ec85815_3236_1_298 (ec85815_3236_1_933 P f)) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg (ec85815_3236_1_529 P)) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.neg ec85815_3236_1_298 ec85815_3236_1_258) :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (f : Real) ↦ ec85815_3236_1_936 P f ec85815_3236_1_258 (ec85815_3236_1_529 P) (ec85815_3236_1_895 P) (ec85815_3236_1_1047 P f)

omit hf hc in
theorem ec85815_3236_1_1062 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (f : Real), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 48883067041668) ec85815_3236_1_298 (ec85815_3236_1_933 P f) ec85815_3236_1_258 (ec85815_3236_1_895 P) :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (f : Real) ↦ ec85815_3236_1_937 P f ec85815_3236_1_258 (ec85815_3236_1_529 P) (ec85815_3236_1_895 P) (ec85815_3236_1_1047 P f)

omit hf hc in
theorem ec85815_3236_1_1071 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (f : Real), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec85815_3236_1_940 P f) (ec85815_3236_1_187 f) ec85815_3236_1_480 → @LT.lt.{0} Real Real.instLT (ec85815_3236_1_529 P) (ec85815_3236_1_187 f) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec85815_3236_1_940 P f) (Nat.add ec85815_3236_1_464 ec85815_3236_1_480) Bool.true :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (f : Real) ↦ ec85815_3236_1_951 P f (ec85815_3236_1_529 P) (ec85815_3236_1_187 f) ec85815_3236_1_464 ec85815_3236_1_480 (ec85815_3236_1_1061 P f)

omit hf hc in
theorem ec85815_3236_1_1072 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (f : Real), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 48883067041668) ec85815_3236_1_298 (ec85815_3236_1_933 P f)) (ec85815_3236_1_217 P) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.pos ec85815_3236_1_298 ec85815_3236_1_252) :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (f : Real) ↦ ec85815_3236_1_938 P f ec85815_3236_1_252 (ec85815_3236_1_217 P) (ec85815_3236_1_893 P) (ec85815_3236_1_1062 P f)

omit hf hc in
theorem ec85815_3236_1_1073 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (f : Real), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 48883067041668) ec85815_3236_1_298 (ec85815_3236_1_933 P f)) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg (ec85815_3236_1_217 P)) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.neg ec85815_3236_1_298 ec85815_3236_1_252) :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (f : Real) ↦ ec85815_3236_1_936 P f ec85815_3236_1_252 (ec85815_3236_1_217 P) (ec85815_3236_1_893 P) (ec85815_3236_1_1062 P f)

omit hf hc in
theorem ec85815_3236_1_1074 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (f : Real), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 48883067041668) ec85815_3236_1_298 (ec85815_3236_1_933 P f) ec85815_3236_1_252 (ec85815_3236_1_893 P) :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (f : Real) ↦ ec85815_3236_1_937 P f ec85815_3236_1_252 (ec85815_3236_1_217 P) (ec85815_3236_1_893 P) (ec85815_3236_1_1062 P f)

omit hf hc in
theorem ec85815_3236_1_1082 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (f : Real), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec85815_3236_1_940 P f) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg (ec85815_3236_1_189 P)) ec85815_3236_1_494 → @Eq.{1} Real (ec85815_3236_1_217 P) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg (ec85815_3236_1_189 P)) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec85815_3236_1_940 P f) (Nat.add ec85815_3236_1_446 ec85815_3236_1_494) Bool.false :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (f : Real) ↦ ec85815_3236_1_942 P f (ec85815_3236_1_217 P) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg (ec85815_3236_1_189 P)) ec85815_3236_1_446 ec85815_3236_1_494 (ec85815_3236_1_1073 P f)

omit hf hc in
theorem ec85815_3236_1_1085 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (f : Real), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 48883067041668) ec85815_3236_1_298 (ec85815_3236_1_933 P f) ec85815_3236_1_249 (ec85815_3236_1_889 P) :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (f : Real) ↦ ec85815_3236_1_937 P f ec85815_3236_1_249 ec85815_3236_1_31 (ec85815_3236_1_889 P) (ec85815_3236_1_1074 P f)

omit hf hc in
theorem ec85815_3236_1_1095 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (f : Real), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 48883067041668) ec85815_3236_1_298 (ec85815_3236_1_933 P f) ec85815_3236_1_238 (ec85815_3236_1_875 P) :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (f : Real) ↦ ec85815_3236_1_937 P f ec85815_3236_1_238 (ec85815_3236_1_236 P) (ec85815_3236_1_875 P) (ec85815_3236_1_1085 P f)

omit hf hc in
theorem ec85815_3236_1_1097 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (f : Real), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 48883067041668) ec85815_3236_1_298 (ec85815_3236_1_933 P f)) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg (ec85815_3236_1_236 P)) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.neg ec85815_3236_1_298 ec85815_3236_1_238) :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (f : Real) ↦ ec85815_3236_1_936 P f ec85815_3236_1_238 (ec85815_3236_1_236 P) (ec85815_3236_1_875 P) (ec85815_3236_1_1085 P f)

omit hf hc in
theorem ec85815_3236_1_1100 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (f : Real), @Eq.{1} Real (ec85815_3236_1_187 f) (ec85815_3236_1_53 f) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec85815_3236_1_940 P f) (Nat.add ec85815_3236_1_475 ec85815_3236_1_500) Bool.false :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (f : Real) ↦ ec85815_3236_1_1042 P f (ec85815_3236_1_949 P f (ec85815_3236_1_7 f) ec85815_3236_1_483 (nat_lit 5) (ec85815_3236_1_938 P f ec85815_3236_1_286 (ec85815_3236_1_7 f) (ec85815_3236_1_921 P f) (ec85815_3236_1_1029 P f)))

omit hf hc in
theorem ec85815_3236_1_1101 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (f : Real), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec85815_3236_1_940 P f) (Nat.add ec85815_3236_1_475 ec85815_3236_1_500) Bool.false :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (f : Real) ↦ ec85815_3236_1_1100 P f (ec85815_3236_1_145 f)

omit hf hc in
theorem ec85815_3236_1_1103 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (f : Real), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec85815_3236_1_940 P f) (ec85815_3236_1_217 P) ec85815_3236_1_447 → @Eq.{1} Real (ec85815_3236_1_236 P) (ec85815_3236_1_217 P) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec85815_3236_1_940 P f) (Nat.add ec85815_3236_1_433 ec85815_3236_1_447) Bool.false :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (f : Real) ↦ ec85815_3236_1_942 P f (ec85815_3236_1_236 P) (ec85815_3236_1_217 P) ec85815_3236_1_433 ec85815_3236_1_447 (ec85815_3236_1_1097 P f)

omit hf hc in
theorem ec85815_3236_1_1105 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (f : Real), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 48883067041668) ec85815_3236_1_298 (ec85815_3236_1_933 P f) ec85815_3236_1_233 (ec85815_3236_1_870 P) :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (f : Real) ↦ ec85815_3236_1_937 P f ec85815_3236_1_233 ec85815_3236_1_35 (ec85815_3236_1_870 P) (ec85815_3236_1_1095 P f)

omit hf hc in
theorem ec85815_3236_1_1113 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (f : Real), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec85815_3236_1_940 P f) (Nat.mul (Nat.succ (nat_lit 3199)) ec85815_3236_1_707) Bool.false :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (f : Real) ↦ ec85815_3236_1_943 P f ec85815_3236_1_707 Bool.false (nat_lit 3199) (ec85815_3236_1_1101 P f)

omit hf hc in
theorem ec85815_3236_1_1118 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (f : Real), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 48883067041668) ec85815_3236_1_298 (ec85815_3236_1_933 P f) ec85815_3236_1_220 (ec85815_3236_1_867 P) :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (f : Real) ↦ ec85815_3236_1_937 P f ec85815_3236_1_220 (ec85815_3236_1_42 P) (ec85815_3236_1_867 P) (ec85815_3236_1_1105 P f)

omit hf hc in
theorem ec85815_3236_1_1119 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (f : Real), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 48883067041668) ec85815_3236_1_298 (ec85815_3236_1_933 P f)) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg (ec85815_3236_1_42 P)) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.neg ec85815_3236_1_298 ec85815_3236_1_220) :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (f : Real) ↦ ec85815_3236_1_936 P f ec85815_3236_1_220 (ec85815_3236_1_42 P) (ec85815_3236_1_867 P) (ec85815_3236_1_1105 P f)

omit hf hc in
theorem ec85815_3236_1_1120 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (f : Real), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 48883067041668) ec85815_3236_1_298 (ec85815_3236_1_933 P f)) (ec85815_3236_1_42 P) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.pos ec85815_3236_1_298 ec85815_3236_1_220) :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (f : Real) ↦ ec85815_3236_1_938 P f ec85815_3236_1_220 (ec85815_3236_1_42 P) (ec85815_3236_1_867 P) (ec85815_3236_1_1105 P f)

omit hf hc in
theorem ec85815_3236_1_1121 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (f : Real), @Eq.{1} Real (ec85815_3236_1_217 P) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg (ec85815_3236_1_189 P)) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec85815_3236_1_940 P f) (Nat.add ec85815_3236_1_446 ec85815_3236_1_494) Bool.false :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (f : Real) ↦ ec85815_3236_1_1082 P f (ec85815_3236_1_936 P f ec85815_3236_1_290 (ec85815_3236_1_189 P) (ec85815_3236_1_923 P f) (ec85815_3236_1_1024 P f))

omit hf hc in
theorem ec85815_3236_1_1122 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (f : Real), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec85815_3236_1_940 P f) (Nat.add ec85815_3236_1_446 ec85815_3236_1_494) Bool.false :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (f : Real) ↦ ec85815_3236_1_1121 P f (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.neg_rule (ec85815_3236_1_189 P))

omit hf hc in
theorem ec85815_3236_1_1126 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (f : Real), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec85815_3236_1_940 P f) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale (nat_lit 7) (ec85815_3236_1_42 P)) (Nat.mul (nat_lit 7) ec85815_3236_1_416) :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (f : Real) ↦ ec85815_3236_1_949 P f (ec85815_3236_1_42 P) ec85815_3236_1_416 (nat_lit 7) (ec85815_3236_1_1120 P f)

omit hf hc in
theorem ec85815_3236_1_1127 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (f : Real), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec85815_3236_1_940 P f) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale (nat_lit 230) (ec85815_3236_1_42 P))) (Nat.mul (nat_lit 230) ec85815_3236_1_414) :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (f : Real) ↦ ec85815_3236_1_944 P f (ec85815_3236_1_42 P) ec85815_3236_1_414 (nat_lit 230) (ec85815_3236_1_1119 P f)

omit hf hc in
theorem ec85815_3236_1_1134 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (f : Real), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 48883067041668) ec85815_3236_1_298 (ec85815_3236_1_933 P f) ec85815_3236_1_198 (ec85815_3236_1_856 P) :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (f : Real) ↦ ec85815_3236_1_937 P f ec85815_3236_1_198 ec85815_3236_1_33 (ec85815_3236_1_856 P) (ec85815_3236_1_1118 P f)

omit hf hc in
theorem ec85815_3236_1_1136 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (f : Real), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec85815_3236_1_940 P f) (Nat.mul (Nat.succ (nat_lit 15999)) ec85815_3236_1_698) Bool.false :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (f : Real) ↦ ec85815_3236_1_943 P f ec85815_3236_1_698 Bool.false (nat_lit 15999) (ec85815_3236_1_1122 P f)

omit hf hc in
theorem ec85815_3236_1_1145 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (f : Real), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec85815_3236_1_940 P f) (ec85815_3236_1_209 P) ec85815_3236_1_505 → @Eq.{1} Real (ec85815_3236_1_209 P) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale (nat_lit 230) (ec85815_3236_1_42 P)) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec85815_3236_1_940 P f) (Nat.add ec85815_3236_1_420 ec85815_3236_1_505) Bool.false :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (f : Real) ↦ ec85815_3236_1_947 P f (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale (nat_lit 230) (ec85815_3236_1_42 P)) (ec85815_3236_1_209 P) ec85815_3236_1_420 ec85815_3236_1_505 (ec85815_3236_1_1127 P f)

omit hf hc in
theorem ec85815_3236_1_1146 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (f : Real), @LT.lt.{0} Real Real.instLT (ec85815_3236_1_529 P) (ec85815_3236_1_187 f) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec85815_3236_1_940 P f) (Nat.add ec85815_3236_1_464 ec85815_3236_1_480) Bool.true :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (f : Real) ↦ ec85815_3236_1_1071 P f (ec85815_3236_1_938 P f ec85815_3236_1_281 (ec85815_3236_1_187 f) (ec85815_3236_1_916 P) (ec85815_3236_1_1034 P f))

omit hf hc in
theorem ec85815_3236_1_1148 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (f : Real), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 48883067041668) ec85815_3236_1_298 (ec85815_3236_1_933 P f) ec85815_3236_1_179 (ec85815_3236_1_837 P) :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (f : Real) ↦ ec85815_3236_1_937 P f ec85815_3236_1_179 ec85815_3236_1_240 (ec85815_3236_1_837 P) (ec85815_3236_1_1134 P f)

omit hf hc in
theorem ec85815_3236_1_1151 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (f : Real), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec85815_3236_1_940 P f) ec85815_3236_1_818 Bool.false → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec85815_3236_1_940 P f) (Nat.add ec85815_3236_1_703 ec85815_3236_1_818) (Bool.or Bool.false Bool.false) :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (f : Real) ↦ ec85815_3236_1_941 P f ec85815_3236_1_703 ec85815_3236_1_818 Bool.false Bool.false (ec85815_3236_1_1136 P f)

omit hf hc in
theorem ec85815_3236_1_1164 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (f : Real), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 48883067041668) ec85815_3236_1_298 (ec85815_3236_1_933 P f) ec85815_3236_1_165 (ec85815_3236_1_782 P) :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (f : Real) ↦ ec85815_3236_1_937 P f ec85815_3236_1_165 (ec85815_3236_1_477 P) (ec85815_3236_1_782 P) (ec85815_3236_1_1148 P f)

omit hf hc in
theorem ec85815_3236_1_1175 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (f : Real), @Eq.{1} Real (ec85815_3236_1_209 P) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale (nat_lit 230) (ec85815_3236_1_42 P)) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec85815_3236_1_940 P f) (Nat.add ec85815_3236_1_420 ec85815_3236_1_505) Bool.false :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (f : Real) ↦ ec85815_3236_1_1145 P f (ec85815_3236_1_938 P f ec85815_3236_1_297 (ec85815_3236_1_209 P) (ec85815_3236_1_927 P f) (ec85815_3236_1_939 P f))

omit hf hc in
theorem ec85815_3236_1_1176 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (f : Real), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec85815_3236_1_940 P f) (Nat.add ec85815_3236_1_420 ec85815_3236_1_505) Bool.false :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (f : Real) ↦ ec85815_3236_1_1175 P f (ec85815_3236_1_56 P ec85815_3236_1_55 (@Eq.refl.{1} Bool Bool.true)).2.2.1

omit hf hc in
theorem ec85815_3236_1_1178 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (f : Real), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 48883067041668) ec85815_3236_1_298 (ec85815_3236_1_933 P f) ec85815_3236_1_158 (ec85815_3236_1_758 P) :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (f : Real) ↦ ec85815_3236_1_937 P f ec85815_3236_1_158 (ec85815_3236_1_94 P) (ec85815_3236_1_758 P) (ec85815_3236_1_1164 P f)

omit hf hc in
theorem ec85815_3236_1_1186 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (f : Real), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec85815_3236_1_940 P f) (Nat.mul (Nat.succ (nat_lit 1048575999)) ec85815_3236_1_688) Bool.false :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (f : Real) ↦ ec85815_3236_1_943 P f ec85815_3236_1_688 Bool.false (nat_lit 1048575999) (ec85815_3236_1_1176 P f)

omit hf hc in
theorem ec85815_3236_1_1191 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (f : Real), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 48883067041668) ec85815_3236_1_298 (ec85815_3236_1_933 P f) ec85815_3236_1_147 (ec85815_3236_1_735 P) :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (f : Real) ↦ ec85815_3236_1_937 P f ec85815_3236_1_147 ec85815_3236_1_36 (ec85815_3236_1_735 P) (ec85815_3236_1_1178 P f)

omit hf hc in
theorem ec85815_3236_1_1203 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (f : Real), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 48883067041668) ec85815_3236_1_298 (ec85815_3236_1_933 P f) ec85815_3236_1_130 (ec85815_3236_1_689 P) :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (f : Real) ↦ ec85815_3236_1_937 P f ec85815_3236_1_130 (ec85815_3236_1_224 P) (ec85815_3236_1_689 P) (ec85815_3236_1_1191 P f)

omit hf hc in
theorem ec85815_3236_1_1213 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (f : Real), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 48883067041668) ec85815_3236_1_298 (ec85815_3236_1_933 P f)) (ec85815_3236_1_203 P) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.pos ec85815_3236_1_298 ec85815_3236_1_111) :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (f : Real) ↦ ec85815_3236_1_938 P f ec85815_3236_1_111 (ec85815_3236_1_203 P) (ec85815_3236_1_615 P) (ec85815_3236_1_1203 P f)

omit hf hc in
theorem ec85815_3236_1_1214 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (f : Real), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 48883067041668) ec85815_3236_1_298 (ec85815_3236_1_933 P f)) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg (ec85815_3236_1_203 P)) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.neg ec85815_3236_1_298 ec85815_3236_1_111) :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (f : Real) ↦ ec85815_3236_1_936 P f ec85815_3236_1_111 (ec85815_3236_1_203 P) (ec85815_3236_1_615 P) (ec85815_3236_1_1203 P f)

omit hf hc in
theorem ec85815_3236_1_1215 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (f : Real), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 48883067041668) ec85815_3236_1_298 (ec85815_3236_1_933 P f) ec85815_3236_1_111 (ec85815_3236_1_615 P) :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (f : Real) ↦ ec85815_3236_1_937 P f ec85815_3236_1_111 (ec85815_3236_1_203 P) (ec85815_3236_1_615 P) (ec85815_3236_1_1203 P f)

omit hf hc in
theorem ec85815_3236_1_1223 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (f : Real), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec85815_3236_1_940 P f) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg (ec85815_3236_1_203 P))) ec85815_3236_1_352 :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (f : Real) ↦ ec85815_3236_1_945 P f (ec85815_3236_1_203 P) ec85815_3236_1_352 (ec85815_3236_1_1213 P f)

omit hf hc in
theorem ec85815_3236_1_1225 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (f : Real), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 48883067041668) ec85815_3236_1_298 (ec85815_3236_1_933 P f) ec85815_3236_1_80 (ec85815_3236_1_538 P) :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (f : Real) ↦ ec85815_3236_1_937 P f ec85815_3236_1_80 ec85815_3236_1_199 (ec85815_3236_1_538 P) (ec85815_3236_1_1215 P f)

omit hf hc in
theorem ec85815_3236_1_1226 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (f : Real), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 48883067041668) ec85815_3236_1_298 (ec85815_3236_1_933 P f)) ec85815_3236_1_199 (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.pos ec85815_3236_1_298 ec85815_3236_1_80) :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (f : Real) ↦ ec85815_3236_1_938 P f ec85815_3236_1_80 ec85815_3236_1_199 (ec85815_3236_1_538 P) (ec85815_3236_1_1215 P f)

omit hf hc in
theorem ec85815_3236_1_1227 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (f : Real), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec85815_3236_1_940 P f) (ec85815_3236_1_83 P) ec85815_3236_1_417 → @Eq.{1} Real (ec85815_3236_1_203 P) (ec85815_3236_1_83 P) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec85815_3236_1_940 P f) (Nat.add ec85815_3236_1_353 ec85815_3236_1_417) Bool.false :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (f : Real) ↦ ec85815_3236_1_942 P f (ec85815_3236_1_203 P) (ec85815_3236_1_83 P) ec85815_3236_1_353 ec85815_3236_1_417 (ec85815_3236_1_1214 P f)

omit hf hc in
theorem ec85815_3236_1_1235 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (f : Real), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec85815_3236_1_940 P f) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale (nat_lit 100) ec85815_3236_1_199) (Nat.mul (nat_lit 100) ec85815_3236_1_346) :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (f : Real) ↦ ec85815_3236_1_949 P f ec85815_3236_1_199 ec85815_3236_1_346 (nat_lit 100) (ec85815_3236_1_1226 P f)

omit hf hc in
theorem ec85815_3236_1_1238 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (f : Real), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 48883067041668) ec85815_3236_1_298 (ec85815_3236_1_933 P f)) (ec85815_3236_1_231 P) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.pos ec85815_3236_1_298 ec85815_3236_1_44) :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (f : Real) ↦ ec85815_3236_1_938 P f ec85815_3236_1_44 (ec85815_3236_1_231 P) (ec85815_3236_1_404 P) (ec85815_3236_1_1225 P f)

omit hf hc in
theorem ec85815_3236_1_1239 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (f : Real), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 48883067041668) ec85815_3236_1_298 (ec85815_3236_1_933 P f) ec85815_3236_1_44 (ec85815_3236_1_404 P) :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (f : Real) ↦ ec85815_3236_1_937 P f ec85815_3236_1_44 (ec85815_3236_1_231 P) (ec85815_3236_1_404 P) (ec85815_3236_1_1225 P f)

omit hf hc in
theorem ec85815_3236_1_1240 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (f : Real), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec85815_3236_1_940 P f) (ec85815_3236_1_231 P) ec85815_3236_1_335 → @Eq.{1} Real (ec85815_3236_1_231 P) (ec85815_3236_1_219 P) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec85815_3236_1_940 P f) (Nat.add ec85815_3236_1_352 ec85815_3236_1_335) Bool.false :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (f : Real) ↦ ec85815_3236_1_947 P f (ec85815_3236_1_219 P) (ec85815_3236_1_231 P) ec85815_3236_1_352 ec85815_3236_1_335 (ec85815_3236_1_1223 P f)

omit hf hc in
theorem ec85815_3236_1_1243 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (f : Real), @Eq.{1} Real (ec85815_3236_1_236 P) (ec85815_3236_1_217 P) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec85815_3236_1_940 P f) (Nat.add ec85815_3236_1_433 ec85815_3236_1_447) Bool.false :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (f : Real) ↦ ec85815_3236_1_1103 P f (ec85815_3236_1_1072 P f)

omit hf hc in
theorem ec85815_3236_1_1244 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (f : Real), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec85815_3236_1_940 P f) (Nat.add ec85815_3236_1_433 ec85815_3236_1_447) Bool.false :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (f : Real) ↦ ec85815_3236_1_1243 P f (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.exp_false (ec85815_3236_1_217 P)).2

omit hf hc in
theorem ec85815_3236_1_1246 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (f : Real), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 48883067041668) ec85815_3236_1_298 (ec85815_3236_1_933 P f) ec85815_3236_1_20 ec85815_3236_1_128 :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (f : Real) ↦ ec85815_3236_1_937 P f ec85815_3236_1_20 (ec85815_3236_1_332 P) ec85815_3236_1_128 (ec85815_3236_1_1239 P f)

omit hf hc in
theorem ec85815_3236_1_1248 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (f : Real), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 48883067041668) ec85815_3236_1_298 (ec85815_3236_1_933 P f)) (ec85815_3236_1_332 P) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.pos ec85815_3236_1_298 ec85815_3236_1_20) :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (f : Real) ↦ ec85815_3236_1_938 P f ec85815_3236_1_20 (ec85815_3236_1_332 P) ec85815_3236_1_128 (ec85815_3236_1_1239 P f)

omit hf hc in
theorem ec85815_3236_1_1256 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (f : Real), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec85815_3236_1_940 P f) (Nat.mul (Nat.succ (nat_lit 15999)) ec85815_3236_1_671) Bool.false :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (f : Real) ↦ ec85815_3236_1_943 P f ec85815_3236_1_671 Bool.false (nat_lit 15999) (ec85815_3236_1_1244 P f)

omit hf hc in
theorem ec85815_3236_1_1257 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (f : Real), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 48883067041668) ec85815_3236_1_298 (ec85815_3236_1_933 P f)) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg ec85815_3236_1_62) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.neg ec85815_3236_1_298 (nat_lit 1)) :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (f : Real) ↦ ec85815_3236_1_936 P f (nat_lit 1) ec85815_3236_1_62 (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.nil (nat_lit 48883067041668)) (ec85815_3236_1_1246 P f)

omit hf hc in
theorem ec85815_3236_1_1258 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (f : Real), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 48883067041668) ec85815_3236_1_298 (ec85815_3236_1_933 P f)) ec85815_3236_1_62 (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.pos ec85815_3236_1_298 (nat_lit 1)) :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (f : Real) ↦ ec85815_3236_1_938 P f (nat_lit 1) ec85815_3236_1_62 (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.nil (nat_lit 48883067041668)) (ec85815_3236_1_1246 P f)

omit hf hc in
theorem ec85815_3236_1_1259 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (f : Real), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec85815_3236_1_940 P f) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg (ec85815_3236_1_332 P))) ec85815_3236_1_325 :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (f : Real) ↦ ec85815_3236_1_945 P f (ec85815_3236_1_332 P) ec85815_3236_1_325 (ec85815_3236_1_1248 P f)

omit hf hc in
theorem ec85815_3236_1_1269 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (f : Real), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec85815_3236_1_940 P f) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale (nat_lit 69) ec85815_3236_1_62)) (Nat.mul (nat_lit 69) ec85815_3236_1_307) :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (f : Real) ↦ ec85815_3236_1_944 P f ec85815_3236_1_62 ec85815_3236_1_307 (nat_lit 69) (ec85815_3236_1_1257 P f)

omit hf hc in
theorem ec85815_3236_1_1271 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (f : Real), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec85815_3236_1_940 P f) ec85815_3236_1_712 Bool.false → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec85815_3236_1_940 P f) (Nat.add ec85815_3236_1_676 ec85815_3236_1_712) (Bool.or Bool.false Bool.false) :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (f : Real) ↦ ec85815_3236_1_941 P f ec85815_3236_1_676 ec85815_3236_1_712 Bool.false Bool.false (ec85815_3236_1_1256 P f)

omit hf hc in
theorem ec85815_3236_1_1272 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (f : Real), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec85815_3236_1_940 P f) (ec85815_3236_1_347 P) ec85815_3236_1_469 → @Eq.{1} Real (ec85815_3236_1_347 P) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg (ec85815_3236_1_332 P)) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec85815_3236_1_940 P f) (Nat.add ec85815_3236_1_325 ec85815_3236_1_469) Bool.false :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (f : Real) ↦ ec85815_3236_1_947 P f (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg (ec85815_3236_1_332 P)) (ec85815_3236_1_347 P) ec85815_3236_1_325 ec85815_3236_1_469 (ec85815_3236_1_1259 P f)

omit hf hc in
theorem ec85815_3236_1_1277 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (f : Real), @LT.lt.{0} Real Real.instLT OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.zero ec85815_3236_1_62 → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec85815_3236_1_940 P f) (Nat.add (nat_lit 0) ec85815_3236_1_306) Bool.true :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (f : Real) ↦ ec85815_3236_1_951 P f OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.zero ec85815_3236_1_62 (nat_lit 0) ec85815_3236_1_306 (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.zeroM (ec85815_3236_1_940 P f)) (ec85815_3236_1_1258 P f)

omit hf hc in
theorem ec85815_3236_1_1278 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (f : Real), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec85815_3236_1_940 P f) (Nat.add (nat_lit 0) ec85815_3236_1_306) Bool.true :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (f : Real) ↦ ec85815_3236_1_1277 P f OAI.NumberTheory.Transcendence.Arith.Scl.Rules.one_rule

omit hf hc in
theorem ec85815_3236_1_1280 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (f : Real), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec85815_3236_1_940 P f) ec85815_3236_1_214 ec85815_3236_1_355 → @LT.lt.{0} Real Real.instLT ec85815_3236_1_104 ec85815_3236_1_214 → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec85815_3236_1_940 P f) (Nat.add ec85815_3236_1_326 ec85815_3236_1_355) Bool.true :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (f : Real) ↦ ec85815_3236_1_951 P f ec85815_3236_1_104 ec85815_3236_1_214 ec85815_3236_1_326 ec85815_3236_1_355 (ec85815_3236_1_1269 P f)

omit hf hc in
theorem ec85815_3236_1_1288 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (f : Real), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec85815_3236_1_940 P f) (Nat.mul (Nat.succ (nat_lit 3298401861916)) ec85815_3236_1_320) Bool.true :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (f : Real) ↦ ec85815_3236_1_943 P f ec85815_3236_1_320 Bool.true (nat_lit 3298401861916) (ec85815_3236_1_1278 P f)

omit hf hc in
theorem ec85815_3236_1_1361 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (f : Real), @Eq.{1} Real (ec85815_3236_1_347 P) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg (ec85815_3236_1_332 P)) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec85815_3236_1_940 P f) (Nat.add ec85815_3236_1_325 ec85815_3236_1_469) Bool.false :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (f : Real) ↦ ec85815_3236_1_1272 P f (ec85815_3236_1_1049 P f)

omit hf hc in
theorem ec85815_3236_1_1363 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (f : Real), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec85815_3236_1_940 P f) (Nat.add ec85815_3236_1_325 ec85815_3236_1_469) Bool.false :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (f : Real) ↦ ec85815_3236_1_1361 P f (ec85815_3236_1_331 P).1

omit hf hc in
theorem ec85815_3236_1_1373 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (f : Real), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec85815_3236_1_940 P f) (Nat.mul (Nat.succ (nat_lit 3199)) ec85815_3236_1_624) Bool.false :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (f : Real) ↦ ec85815_3236_1_943 P f ec85815_3236_1_624 Bool.false (nat_lit 3199) (ec85815_3236_1_1363 P f)

omit hf hc in
theorem ec85815_3236_1_1383 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (f : Real), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec85815_3236_1_940 P f) ec85815_3236_1_696 Bool.false → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec85815_3236_1_940 P f) (Nat.add ec85815_3236_1_638 ec85815_3236_1_696) (Bool.or Bool.false Bool.false) :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (f : Real) ↦ ec85815_3236_1_941 P f ec85815_3236_1_638 ec85815_3236_1_696 Bool.false Bool.false (ec85815_3236_1_1373 P f)

omit hf hc in
theorem ec85815_3236_1_1417 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (f : Real), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec85815_3236_1_940 P f) (Nat.add ec85815_3236_1_676 ec85815_3236_1_712) (Bool.or Bool.false Bool.false) :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (f : Real) ↦ ec85815_3236_1_1271 P f (ec85815_3236_1_1113 P f)

omit hf hc in
theorem ec85815_3236_1_1461 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (f : Real), @Eq.{1} Real (ec85815_3236_1_231 P) (ec85815_3236_1_219 P) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec85815_3236_1_940 P f) (Nat.add ec85815_3236_1_352 ec85815_3236_1_335) Bool.false :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (f : Real) ↦ ec85815_3236_1_1240 P f (ec85815_3236_1_1238 P f)

omit hf hc in
theorem ec85815_3236_1_1462 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (f : Real), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec85815_3236_1_940 P f) (Nat.add ec85815_3236_1_352 ec85815_3236_1_335) Bool.false :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (f : Real) ↦ ec85815_3236_1_1461 P f (ec85815_3236_1_213 P)

omit hf hc in
theorem ec85815_3236_1_1465 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (f : Real), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec85815_3236_1_940 P f) (Nat.mul (Nat.succ (nat_lit 3199)) ec85815_3236_1_559) Bool.false :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (f : Real) ↦ ec85815_3236_1_943 P f ec85815_3236_1_559 Bool.false (nat_lit 3199) (ec85815_3236_1_1462 P f)

omit hf hc in
theorem ec85815_3236_1_1470 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (f : Real), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec85815_3236_1_940 P f) ec85815_3236_1_792 Bool.false → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec85815_3236_1_940 P f) (Nat.add ec85815_3236_1_573 ec85815_3236_1_792) (Bool.or Bool.false Bool.false) :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (f : Real) ↦ ec85815_3236_1_941 P f ec85815_3236_1_573 ec85815_3236_1_792 Bool.false Bool.false (ec85815_3236_1_1465 P f)

omit hf hc in
theorem ec85815_3236_1_1478 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (f : Real), @LT.lt.{0} Real Real.instLT ec85815_3236_1_104 ec85815_3236_1_214 → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec85815_3236_1_940 P f) (Nat.add ec85815_3236_1_326 ec85815_3236_1_355) Bool.true :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (f : Real) ↦ ec85815_3236_1_1280 P f (ec85815_3236_1_1235 P f)

omit hf hc in
theorem ec85815_3236_1_1479 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (f : Real), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec85815_3236_1_940 P f) (Nat.add ec85815_3236_1_326 ec85815_3236_1_355) Bool.true :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (f : Real) ↦ ec85815_3236_1_1478 P f OAI.NumberTheory.Transcendence.Arith.Scl.Rules.log_two_false.1

omit hf hc in
theorem ec85815_3236_1_1483 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (f : Real), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec85815_3236_1_940 P f) (Nat.mul (Nat.succ (nat_lit 48046073592)) ec85815_3236_1_556) Bool.true :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (f : Real) ↦ ec85815_3236_1_943 P f ec85815_3236_1_556 Bool.true (nat_lit 48046073592) (ec85815_3236_1_1479 P f)

omit hf hc in
theorem ec85815_3236_1_1489 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (f : Real), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec85815_3236_1_940 P f) ec85815_3236_1_832 Bool.false → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec85815_3236_1_940 P f) (Nat.add ec85815_3236_1_566 ec85815_3236_1_832) (Bool.or Bool.true Bool.false) :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (f : Real) ↦ ec85815_3236_1_941 P f ec85815_3236_1_566 ec85815_3236_1_832 Bool.true Bool.false (ec85815_3236_1_1483 P f)

omit hf hc in
theorem ec85815_3236_1_1508 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (f : Real), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec85815_3236_1_940 P f) (Nat.add ec85815_3236_1_638 ec85815_3236_1_696) (Bool.or Bool.false Bool.false) :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (f : Real) ↦ ec85815_3236_1_1383 P f (ec85815_3236_1_1186 P f)

omit hf hc in
theorem ec85815_3236_1_1584 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (f : Real), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec85815_3236_1_940 P f) (Nat.add ec85815_3236_1_703 ec85815_3236_1_818) (Bool.or Bool.false Bool.false) :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (f : Real) ↦ ec85815_3236_1_1151 P f (ec85815_3236_1_1508 P f)

omit hf hc in
theorem ec85815_3236_1_1586 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (f : Real), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec85815_3236_1_940 P f) ec85815_3236_1_849 Bool.false → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec85815_3236_1_940 P f) (Nat.add ec85815_3236_1_872 ec85815_3236_1_849) (Bool.or Bool.false Bool.false) :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (f : Real) ↦ ec85815_3236_1_941 P f ec85815_3236_1_872 ec85815_3236_1_849 Bool.false Bool.false (ec85815_3236_1_1584 P f)

omit hf hc in
theorem ec85815_3236_1_1647 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (f : Real), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec85815_3236_1_940 P f) (Nat.add ec85815_3236_1_566 ec85815_3236_1_832) (Bool.or Bool.true Bool.false) :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (f : Real) ↦ ec85815_3236_1_1489 P f (ec85815_3236_1_1417 P f)

omit hf hc in
theorem ec85815_4058_1_27 :
    ∀ (s : OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 4) ec85815_4058_1_13), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 4) ec85815_4058_1_13 s ec85815_4058_1_13 s :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.full (nat_lit 4) ec85815_4058_1_13

omit hf hc in
@[reducible] noncomputable def ec85815_4058_1_28 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.neg ec85815_4058_1_13 (nat_lit 1)

omit hf hc in
theorem ec85815_4058_1_29 :
    ∀ (s : OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 4) ec85815_4058_1_13) (d : Nat) (x : Real) (t : OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 4) d), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 4) ec85815_4058_1_13 s (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 4) d) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 4) d x t) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 4) ec85815_4058_1_13 s) x (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.pos ec85815_4058_1_13 d) :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.atomP (nat_lit 4) ec85815_4058_1_13

omit hf hc in
@[reducible] noncomputable def ec85815_4058_1_31 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.pos ec85815_4058_1_13 (nat_lit 1)

omit hf hc in
theorem ec85815_4058_1_33 :
    ∀ (s : OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 4) ec85815_4058_1_13) (d : Nat) (x : Real) (t : OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 4) d), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 4) ec85815_4058_1_13 s (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 4) d) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 4) d x t) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 4) ec85815_4058_1_13 s) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg x) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.neg ec85815_4058_1_13 d) :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.atomM (nat_lit 4) ec85815_4058_1_13

omit hf hc in
theorem ec85815_4058_1_37 :
    ∀ (slots : OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 4) ec85815_4058_1_13) (k : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 4) ec85815_4058_1_13 slots) k Bool.true → @Eq.{1} Bool (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.check (nat_lit 4) ec85815_4058_1_13 k) Bool.true → False :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.finish (nat_lit 4) ec85815_4058_1_13

omit hf hc in
@[reducible] noncomputable def ec85815_4058_1_45 :
    Nat → Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.pos ec85815_4058_1_25

omit hf hc in
@[reducible] noncomputable def ec85815_4058_1_46 :
    Nat → Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.pos ec85815_4058_1_35

omit hf hc in
@[reducible] noncomputable def ec85815_4058_1_47 :
    Nat → Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.neg ec85815_4058_1_25

omit hf hc in
@[reducible] noncomputable def ec85815_4058_1_49 :
    Nat → Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.neg ec85815_4058_1_35

omit hf hc in
@[reducible] noncomputable def ec85815_4058_1_50 :
    Nat → Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.pos ec85815_4058_1_32

omit hf hc in
@[reducible] noncomputable def ec85815_4058_1_52 :
    Nat → Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.pos ec85815_4058_1_36

omit hf hc in
@[reducible] noncomputable def ec85815_4058_1_54 :
    Nat → Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.neg ec85815_4058_1_36

omit hf hc in
@[reducible] noncomputable def ec85815_4058_1_56 :
    Nat → Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.neg ec85815_4058_1_32

omit hf hc in
@[reducible] noncomputable def ec85815_4058_1_60 :
    Nat :=
  ec85815_4058_1_49 (nat_lit 1)

omit hf hc in
@[reducible] noncomputable def ec85815_4058_1_61 :
    Nat :=
  ec85815_4058_1_47 (nat_lit 1)

omit hf hc in
@[reducible] noncomputable def ec85815_4058_1_62 :
    Nat :=
  ec85815_4058_1_45 (nat_lit 1)

omit hf hc in
@[reducible] noncomputable def ec85815_4058_1_63 :
    Nat :=
  ec85815_4058_1_52 (nat_lit 1)

omit hf hc in
@[reducible] noncomputable def ec85815_4058_1_64 :
    Nat :=
  Nat.add (nat_lit 0) ec85815_4058_1_31

omit hf hc in
@[reducible] noncomputable def ec85815_4058_1_65 :
    Nat :=
  Nat.add ec85815_4058_1_28 (nat_lit 0)

omit hf hc in
@[reducible] noncomputable def ec85815_4058_1_66 :
    Nat :=
  ec85815_4058_1_56 (nat_lit 1)

omit hf hc in
@[reducible] noncomputable def ec85815_4058_1_69 :
    Nat :=
  ec85815_4058_1_46 (nat_lit 1)

omit hf hc in
@[reducible] noncomputable def ec85815_4058_1_72 :
    Nat :=
  ec85815_4058_1_49 ec85815_4058_1_11

omit hf hc in
@[reducible] noncomputable def ec85815_4058_1_73 :
    Nat :=
  Nat.add (nat_lit 0) ec85815_4058_1_62

omit hf hc in
@[reducible] noncomputable def ec85815_4058_1_74 :
    Nat :=
  Nat.mul (nat_lit 1000000) ec85815_4058_1_61

omit hf hc in
@[reducible] noncomputable def ec85815_4058_1_75 :
    Nat :=
  ec85815_4058_1_54 ec85815_4058_1_10

omit hf hc in
@[reducible] noncomputable def ec85815_4058_1_76 :
    Nat :=
  ec85815_4058_1_50 ec85815_4058_1_0

omit hf hc in
@[reducible] noncomputable def ec85815_4058_1_77 :
    Nat :=
  ec85815_4058_1_52 ec85815_4058_1_10

omit hf hc in
@[reducible] noncomputable def ec85815_4058_1_78 :
    Nat :=
  Nat.mul (nat_lit 2) ec85815_4058_1_69

omit hf hc in
@[reducible] noncomputable def ec85815_4058_1_79 :
    Nat :=
  Nat.mul (nat_lit 20) ec85815_4058_1_63

omit hf hc in
@[reducible] noncomputable def ec85815_4058_1_80 :
    Nat :=
  Nat.add ec85815_4058_1_60 (nat_lit 0)

omit hf hc in
@[reducible] noncomputable def ec85815_4058_1_81 :
    Nat :=
  Nat.mul (nat_lit 10) ec85815_4058_1_66

omit hf hc in
@[reducible] noncomputable def ec85815_4058_1_83 :
    Nat :=
  ec85815_4058_1_45 ec85815_4058_1_3

omit hf hc in
@[reducible] noncomputable def ec85815_4058_1_84 :
    Nat :=
  ec85815_4058_1_56 ec85815_4058_1_0

omit hf hc in
@[reducible] noncomputable def ec85815_4058_1_85 :
    Nat :=
  Nat.add ec85815_4058_1_84 (nat_lit 0)

omit hf hc in
@[reducible] noncomputable def ec85815_4058_1_87 :
    Nat :=
  Nat.add (nat_lit 0) ec85815_4058_1_77

omit hf hc in
@[reducible] noncomputable def ec85815_4058_1_91 :
    Nat :=
  Nat.mul (Nat.succ (nat_lit 999999)) ec85815_4058_1_73

omit hf hc in
@[reducible] noncomputable def ec85815_4058_1_93 :
    Nat :=
  Nat.mul (Nat.succ (nat_lit 1)) ec85815_4058_1_80

omit hf hc in
@[reducible] noncomputable def ec85815_4058_1_97 :
    Nat :=
  Nat.add ec85815_4058_1_65 ec85815_4058_1_64

omit hf hc in
@[reducible] noncomputable def ec85815_4058_1_102 :
    Nat :=
  Nat.add ec85815_4058_1_74 ec85815_4058_1_83

omit hf hc in
@[reducible] noncomputable def ec85815_4058_1_103 :
    Nat :=
  Nat.add ec85815_4058_1_72 ec85815_4058_1_78

omit hf hc in
@[reducible] noncomputable def ec85815_4058_1_108 :
    Nat :=
  Nat.add ec85815_4058_1_75 ec85815_4058_1_79

omit hf hc in
@[reducible] noncomputable def ec85815_4058_1_109 :
    Nat :=
  Nat.add ec85815_4058_1_81 ec85815_4058_1_76

omit hf hc in
theorem ec85815_4058_1_133 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters), @LE.le.{0} Real Real.instLE (@Nat.cast.{0} Real Real.instNatCast ec85815_4058_1_121) (@Nat.cast.{0} Real Real.instNatCast (OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters.s P)) :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Asym.natLe ec85815_4058_1_121 (OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters.s P) (OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.scale_bounds P).1

omit hf hc in
theorem ec85815_4058_1_137 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters), And (@LT.lt.{0} Real Real.instLT (@OfNat.ofNat.{0} Real (nat_lit 0) (@Zero.toOfNat0.{0} Real Real.instZero)) (Real.exp (ec85815_4058_1_134 P))) (@Eq.{1} Real (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.false (Real.exp (ec85815_4058_1_134 P))) (ec85815_4058_1_134 P)) :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Rules.exp_false (ec85815_4058_1_134 P)

omit hf hc in
theorem ec85815_4058_1_138 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters), @LT.lt.{0} Real Real.instLT (@OfNat.ofNat.{0} Real (nat_lit 0) (@Zero.toOfNat0.{0} Real Real.instZero)) (Real.exp (ec85815_4058_1_134 P)) :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) ↦ (ec85815_4058_1_137 P).1

omit hf hc in
theorem ec85815_4058_1_142 :
    ∀ (f : Real), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 4) ec85815_4058_1_13 (ec85815_4058_1_128 f) ec85815_4058_1_13 (ec85815_4058_1_128 f) :=
  fun (f : Real) ↦ ec85815_4058_1_27 (ec85815_4058_1_128 f)

omit hf hc in
theorem ec85815_4058_1_149 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters), And (@LT.lt.{0} Real Real.instLT (@OfNat.ofNat.{0} Real (nat_lit 0) (@Zero.toOfNat0.{0} Real Real.instZero)) (Real.exp (ec85815_4058_1_146 P))) (@Eq.{1} Real (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.false (Real.exp (ec85815_4058_1_146 P))) (ec85815_4058_1_146 P)) :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Rules.exp_false (ec85815_4058_1_146 P)

omit hf hc in
theorem ec85815_4058_1_150 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters), @LT.lt.{0} Real Real.instLT (@OfNat.ofNat.{0} Real (nat_lit 0) (@Zero.toOfNat0.{0} Real Real.instZero)) (Real.exp (ec85815_4058_1_146 P)) :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) ↦ (ec85815_4058_1_149 P).1

omit hf hc in
theorem ec85815_4058_1_159 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (C : OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.Setup P) (f : Real), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 4) ec85815_4058_1_13 (ec85815_4058_1_152 P C f) ec85815_4058_1_13 (ec85815_4058_1_152 P C f) :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (C : OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.Setup P) (f : Real) ↦ ec85815_4058_1_27 (ec85815_4058_1_152 P C f)

omit hf hc in
theorem ec85815_4058_1_170 :
    @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 4000004) ec85815_4058_1_25 ec85815_4058_1_156 ec85815_4058_1_25 ec85815_4058_1_156 :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.full (nat_lit 4000004) ec85815_4058_1_25 ec85815_4058_1_156

omit hf hc in
theorem ec85815_4058_1_171 :
    ∀ (d : Nat) (x : Real) (t : OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 4000004) d), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 4000004) ec85815_4058_1_25 ec85815_4058_1_156 (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 4000004) d) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 4000004) d x t) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 4000004) ec85815_4058_1_25 ec85815_4058_1_156) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg x) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.neg ec85815_4058_1_25 d) :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.atomM (nat_lit 4000004) ec85815_4058_1_25 ec85815_4058_1_156

omit hf hc in
theorem ec85815_4058_1_172 :
    ∀ (d : Nat) (x : Real) (t : OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 4000004) d), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 4000004) ec85815_4058_1_25 ec85815_4058_1_156 (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 4000004) d) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 4000004) d x t) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 4000004) ec85815_4058_1_25 ec85815_4058_1_156) x (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.pos ec85815_4058_1_25 d) :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.atomP (nat_lit 4000004) ec85815_4058_1_25 ec85815_4058_1_156

omit hf hc in
theorem ec85815_4058_1_203 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (f : Real), OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.InterpolationScale P f → @LE.le.{0} Real Real.instLE (ec85815_4058_1_147 P) f :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (f : Real) (hf : OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.InterpolationScale P f) ↦ @And.left (@LE.le.{0} Real Real.instLE (ec85815_4058_1_147 P) f) (@LE.le.{0} Real Real.instLE f (Real.exp (ec85815_4058_1_17 (ec85815_4058_1_96 P (@OfNat.ofNat.{0} Nat (nat_lit 230) (instOfNatNat (nat_lit 230))))))) hf

omit hf hc in
theorem ec85815_4058_1_227 :
    ∀ (f : Real) (d : Nat) (x : Real) (t : OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 44) d), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 44) ec85815_4058_1_32 (ec85815_4058_1_215 f) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 44) d) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 44) d x t) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 44) ec85815_4058_1_32 (ec85815_4058_1_215 f)) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg x) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.neg ec85815_4058_1_32 d) :=
  fun (f : Real) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.atomM (nat_lit 44) ec85815_4058_1_32 (ec85815_4058_1_215 f)

omit hf hc in
theorem ec85815_4058_1_228 :
    ∀ (f : Real), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 44) ec85815_4058_1_32 (ec85815_4058_1_215 f) ec85815_4058_1_32 (ec85815_4058_1_215 f) :=
  fun (f : Real) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.full (nat_lit 44) ec85815_4058_1_32 (ec85815_4058_1_215 f)

omit hf hc in
theorem ec85815_4058_1_230 :
    ∀ (f : Real), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 84) ec85815_4058_1_36 (ec85815_4058_1_216 f) ec85815_4058_1_36 (ec85815_4058_1_216 f) :=
  fun (f : Real) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.full (nat_lit 84) ec85815_4058_1_36 (ec85815_4058_1_216 f)

omit hf hc in
theorem ec85815_4058_1_232 :
    ∀ (f : Real) (d : Nat) (x : Real) (t : OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 84) d), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 84) ec85815_4058_1_36 (ec85815_4058_1_216 f) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 84) d) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 84) d x t) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 84) ec85815_4058_1_36 (ec85815_4058_1_216 f)) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg x) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.neg ec85815_4058_1_36 d) :=
  fun (f : Real) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.atomM (nat_lit 84) ec85815_4058_1_36 (ec85815_4058_1_216 f)

omit hf hc in
theorem ec85815_4058_1_233 :
    ∀ (f : Real) (d : Nat) (x : Real) (t : OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 84) d), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 84) ec85815_4058_1_36 (ec85815_4058_1_216 f) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 84) d) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 84) d x t) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 84) ec85815_4058_1_36 (ec85815_4058_1_216 f)) x (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.pos ec85815_4058_1_36 d) :=
  fun (f : Real) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.atomP (nat_lit 84) ec85815_4058_1_36 (ec85815_4058_1_216 f)

omit hf hc in
theorem ec85815_4058_1_235 :
    ∀ (f : Real) (d : Nat) (x : Real) (t : OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 44) d), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 44) ec85815_4058_1_32 (ec85815_4058_1_215 f) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 44) d) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 44) d x t) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 44) ec85815_4058_1_32 (ec85815_4058_1_215 f)) x (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.pos ec85815_4058_1_32 d) :=
  fun (f : Real) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.atomP (nat_lit 44) ec85815_4058_1_32 (ec85815_4058_1_215 f)

omit hf hc in
theorem ec85815_4058_1_252 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (C : OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.Setup P) (f : Real) (d : Nat) (x : Real) (t : OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 12) d), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 12) ec85815_4058_1_35 (ec85815_4058_1_249 P C f) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 12) d) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 12) d x t) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 12) ec85815_4058_1_35 (ec85815_4058_1_249 P C f)) x (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.pos ec85815_4058_1_35 d) :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (C : OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.Setup P) (f : Real) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.atomP (nat_lit 12) ec85815_4058_1_35 (ec85815_4058_1_249 P C f)

omit hf hc in
theorem ec85815_4058_1_272 :
    @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 4000004) ec85815_4058_1_25 ec85815_4058_1_156 ec85815_4058_1_3 ec85815_4058_1_86 :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.tail (nat_lit 4000004) ec85815_4058_1_25 ec85815_4058_1_156 ec85815_4058_1_3 ec85815_4058_1_127 ec85815_4058_1_86 ec85815_4058_1_170

omit hf hc in
theorem ec85815_4058_1_308 :
    ∀ (f : Real), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 44) ec85815_4058_1_32 (ec85815_4058_1_215 f) ec85815_4058_1_0 (ec85815_4058_1_129 f) :=
  fun (f : Real) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.tail (nat_lit 44) ec85815_4058_1_32 (ec85815_4058_1_215 f) ec85815_4058_1_0 (ec85815_4058_1_165 f) (ec85815_4058_1_129 f) (ec85815_4058_1_228 f)

omit hf hc in
theorem ec85815_4058_1_309 :
    ∀ (f : Real), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 84) ec85815_4058_1_36 (ec85815_4058_1_216 f) ec85815_4058_1_10 (ec85815_4058_1_130 f) :=
  fun (f : Real) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.tail (nat_lit 84) ec85815_4058_1_36 (ec85815_4058_1_216 f) ec85815_4058_1_10 (ec85815_4058_1_163 f) (ec85815_4058_1_130 f) (ec85815_4058_1_230 f)

end OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport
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

variable (y : Label P → ℤ)

variable (hy : Admissible P y)
include hy

omit hy in
@[reducible] noncomputable def ec27420_2864_1_739 :
    Nat :=
  Nat.add ec27420_2864_1_615 ec27420_2864_1_724

end OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport
end
end
end


