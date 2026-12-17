-- Prove2me | Definitions.hex_1b.hex_59.Def_OAIQ844VE458
-- name    : OAIQ844VE458
-- status  : Definition
-- author  : @dbenbenn
-- created : 2026-12-17T00:17:05.090784+00:00
-- url     : https://prove2.me/theorems/1b59ed9f-bc99-5d61-85b2-39017316bd07
-- title:
--   Definitions bundle OAIQ844VE458 of the split of OpenAI, Vojta's conjecture and strong Bombieri-Lang
-- statement:
--   A definitions bundle of the split of OpenAI's proof of `OAI.NumberTheory.EffectiveVojta.Solvers.solve_correct`, `OAI.NumberTheory.EffectiveVojta.Solvers.prescribed_correct` and `OAI.NumberTheory.EffectiveVojta.Solvers.coverage`, carved from OpenAI's openai/math development (OpenAI, *Vojta's conjecture and strong Bombieri-Lang*, OpenAI Math Release, December 11, 2026, result family 383, [github.com/openai/math](https://github.com/openai/math) at commit 0a7d702, Apache License 2.0) and ported to Lean 4.33.1 and Mathlib 0df444a. The declarations and their proofs are OpenAI's.
--
--   **Contents.** It holds 101 declarations of OpenAI's Lean: 101 theorems.
--
--   **Sources.** They come from these modules of lean/OAI/NumberTheory, in whole or in part: [`EffectiveVojta_Obstruction_HermiteCost`](https://github.com/openai/math/blob/0a7d702ba75db81ba09de7600adeefcd637588c1/lean/OAI/NumberTheory/EffectiveVojta/Obstruction/HermiteCost.lean), [`EffectiveVojta_Obstruction_PaddedPath`](https://github.com/openai/math/blob/0a7d702ba75db81ba09de7600adeefcd637588c1/lean/OAI/NumberTheory/EffectiveVojta/Obstruction/PaddedPath.lean).
--
--   **Imports.** It imports the bundles `OAIQ844VE446` and `OAIQ844VE448` of this split.
--
--   **Imported by** (directly, in this split): the bundles `OAIQ844VE468`, `OAIQ844VE469` and `OAIQ844VE470`.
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
import Definitions.hex_bb.hex_14.Def_OAIQ844VE446
import Definitions.hex_3a.hex_01.Def_OAIQ844VE448

section
-- module Solutions.OAIQ844VE.EffectiveVojta_Obstruction_HermiteCost
attribute [-instance] _root_.AlgebraicGeometry.AffineSpace.instSmoothOverSchemeInferInstanceOverClass_solutions _root_.AlgebraicGeometry.IsSchemeTheoreticallyDominant.instToImage_solutions _root_.AlgebraicGeometry.Scheme.IdealSheafData.instIsIntegralSubschemeVanishingIdealClosureCarrierCarrierCommRingCatSingletonSet_solutions _root_.AlgebraicGeometry.Scheme.IdealSheafData.instIsReducedSubschemeVanishingIdeal_solutions _root_.AlgebraicGeometry.flat_fromSpecStalk _root_.DualNumber.localRing _root_.OAI.NumberTheory.Transcendence.Deep.instPreservesLimitsOfShapeArrowLeftFunc_solutions _root_.OAI.NumberTheory.Transcendence.Deep.instPreservesLimitsOfShapeArrowRightFunc_solutions _root_.OAI.NumberTheory.Transcendence.GA.Piece.instMulDeg0 _root_.OAI.NumberTheory.Transcendence.GA.Piece.instNatCastDeg0 _root_.OAI.NumberTheory.Transcendence.GA.Piece.instPowDeg0Nat _root_.OAI.NumberTheory.Transcendence.PrelogSh.instPowOverNat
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
theorem ec85815_3236_1_718 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (f : Real), OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.InterpolationScale P f → @LT.lt.{0} Real Real.instLT (@OfNat.ofNat.{0} Real (nat_lit 0) (@Zero.toOfNat0.{0} Real Real.instZero)) (@Inv.inv.{0} Real Real.instInv (ec85815_3236_1_169 f)) :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (f : Real) (hf : OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.InterpolationScale P f) ↦ (ec85815_3236_1_190 f).2.1 ((ec85815_3236_1_137 f).1 (ec85815_3236_1_668 P f hf))

omit hf hc in
theorem ec85815_3236_1_786 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (C : OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.Setup P) (f : Real), OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.InterpolationScale P f → @LT.lt.{0} Real Real.instLT (@OfNat.ofNat.{0} Real (nat_lit 0) (@Zero.toOfNat0.{0} Real Real.instZero)) (@HMul.hMul.{0, 0, 0} Real Real Real (@instHMul.{0} Real Real.instMul) (ec85815_3236_1_168 f) (ec85815_3236_1_73 P C)) :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (C : OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.Setup P) (f : Real) (hf : OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.InterpolationScale P f) ↦ ec85815_3236_1_237 P C f (ec85815_3236_1_683 P f hf) (ec85815_3236_1_386 P C)

omit hf hc in
theorem ec85815_3236_1_825 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (C : OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.Setup P) (f : Real), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 12) ec85815_3236_1_57 (ec85815_3236_1_544 P C f) ec85815_3236_1_16 (ec85815_3236_1_273 P C f) :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (C : OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.Setup P) (f : Real) ↦ ec85815_3236_1_89 (ec85815_3236_1_544 P C f) ec85815_3236_1_16 (ec85815_3236_1_375 P C f) (ec85815_3236_1_273 P C f) (ec85815_3236_1_570 P C f)

omit hf hc in
theorem ec85815_3236_1_861 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (f : Real), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 12) ec85815_3236_1_57 (ec85815_3236_1_619 P f) ec85815_3236_1_16 (ec85815_3236_1_339 P f) :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (f : Real) ↦ ec85815_3236_1_89 (ec85815_3236_1_619 P f) ec85815_3236_1_16 (ec85815_3236_1_432 P f) (ec85815_3236_1_339 P f) (ec85815_3236_1_647 P f)

omit hf hc in
theorem ec85815_3236_1_1004 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (C : OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.Setup P) (f : Real) (m ν d : Nat) (x : Real) (t : OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 22915844) d), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 22915844) ec85815_3236_1_422 (ec85815_3236_1_1001 P C f m ν) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 22915844) d) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 22915844) d x t) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 22915844) ec85815_3236_1_422 (ec85815_3236_1_1001 P C f m ν)) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg x) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.neg ec85815_3236_1_422 d) :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (C : OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.Setup P) (f : Real) (m ν : Nat) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.atomM (nat_lit 22915844) ec85815_3236_1_422 (ec85815_3236_1_1001 P C f m ν)

omit hf hc in
theorem ec85815_3236_1_1005 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (C : OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.Setup P) (f : Real) (m ν : Nat), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 22915844) ec85815_3236_1_422 (ec85815_3236_1_1001 P C f m ν) ec85815_3236_1_422 (ec85815_3236_1_1001 P C f m ν) :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (C : OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.Setup P) (f : Real) (m ν : Nat) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.full (nat_lit 22915844) ec85815_3236_1_422 (ec85815_3236_1_1001 P C f m ν)

omit hf hc in
theorem ec85815_3236_1_1006 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (C : OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.Setup P) (f : Real) (m ν d : Nat) (x : Real) (t : OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 22915844) d), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 22915844) ec85815_3236_1_422 (ec85815_3236_1_1001 P C f m ν) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 22915844) d) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 22915844) d x t) → @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 22915844) ec85815_3236_1_422 (ec85815_3236_1_1001 P C f m ν) d t :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (C : OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.Setup P) (f : Real) (m ν : Nat) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.tail (nat_lit 22915844) ec85815_3236_1_422 (ec85815_3236_1_1001 P C f m ν)

omit hf hc in
theorem ec85815_3236_1_1007 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (C : OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.Setup P) (f : Real) (m ν d : Nat) (x : Real) (t : OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 22915844) d), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 22915844) ec85815_3236_1_422 (ec85815_3236_1_1001 P C f m ν) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 22915844) d) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 22915844) d x t) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 22915844) ec85815_3236_1_422 (ec85815_3236_1_1001 P C f m ν)) x (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.pos ec85815_3236_1_422 d) :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (C : OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.Setup P) (f : Real) (m ν : Nat) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.atomP (nat_lit 22915844) ec85815_3236_1_422 (ec85815_3236_1_1001 P C f m ν)

omit hf hc in
theorem ec85815_3236_1_1008 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (C : OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.Setup P) (f : Real) (m ν k : Nat) (s : Bool) (n : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec85815_3236_1_1003 P C f m ν) k s → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec85815_3236_1_1003 P C f m ν) (Nat.mul (Nat.succ n) k) s :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (C : OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.Setup P) (f : Real) (m ν : Nat) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.mul (ec85815_3236_1_1003 P C f m ν)

omit hf hc in
theorem ec85815_3236_1_1009 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (C : OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.Setup P) (f : Real) (m ν : Nat) (x y : Real) (k l : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec85815_3236_1_1003 P C f m ν) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg x) k → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec85815_3236_1_1003 P C f m ν) y l → @Eq.{1} Real x y → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec85815_3236_1_1003 P C f m ν) (Nat.add k l) Bool.false :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (C : OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.Setup P) (f : Real) (m ν : Nat) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.ofEq (ec85815_3236_1_1003 P C f m ν)

omit hf hc in
theorem ec85815_3236_1_1010 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (C : OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.Setup P) (f : Real) (m ν : Nat) (x y : Real) (k l : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec85815_3236_1_1003 P C f m ν) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg x) k → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec85815_3236_1_1003 P C f m ν) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg y) l → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec85815_3236_1_1003 P C f m ν) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.add x y)) (Nat.add k l) :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (C : OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.Setup P) (f : Real) (m ν : Nat) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.addM (ec85815_3236_1_1003 P C f m ν)

omit hf hc in
theorem ec85815_3236_1_1012 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (C : OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.Setup P) (f : Real) (m ν : Nat) (x y : Real) (k l : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec85815_3236_1_1003 P C f m ν) x k → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec85815_3236_1_1003 P C f m ν) y l → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec85815_3236_1_1003 P C f m ν) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.add x y) (Nat.add k l) :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (C : OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.Setup P) (f : Real) (m ν : Nat) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.addP (ec85815_3236_1_1003 P C f m ν)

omit hf hc in
theorem ec85815_3236_1_1014 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (C : OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.Setup P) (f : Real) (m ν : Nat) (x y : Real) (k l : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec85815_3236_1_1003 P C f m ν) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg x) k → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec85815_3236_1_1003 P C f m ν) y l → @Eq.{1} Real y x → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec85815_3236_1_1003 P C f m ν) (Nat.add k l) Bool.false :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (C : OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.Setup P) (f : Real) (m ν : Nat) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.ofEqRev (ec85815_3236_1_1003 P C f m ν)

omit hf hc in
theorem ec85815_3236_1_1016 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (C : OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.Setup P) (f : Real) (m ν k l : Nat) (s t : Bool), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec85815_3236_1_1003 P C f m ν) k s → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec85815_3236_1_1003 P C f m ν) l t → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec85815_3236_1_1003 P C f m ν) (Nat.add k l) (Bool.or s t) :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (C : OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.Setup P) (f : Real) (m ν : Nat) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.sum (ec85815_3236_1_1003 P C f m ν)

omit hf hc in
theorem ec85815_3236_1_1017 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (C : OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.Setup P) (f : Real) (m ν : Nat) (x y : Real) (k l : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec85815_3236_1_1003 P C f m ν) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg x) k → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec85815_3236_1_1003 P C f m ν) y l → @LE.le.{0} Real Real.instLE x y → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec85815_3236_1_1003 P C f m ν) (Nat.add k l) Bool.false :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (C : OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.Setup P) (f : Real) (m ν : Nat) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.ofLE (ec85815_3236_1_1003 P C f m ν)

omit hf hc in
theorem ec85815_3236_1_1018 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (C : OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.Setup P) (f : Real) (m ν : Nat) (x y : Real) (k l : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec85815_3236_1_1003 P C f m ν) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg x) k → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec85815_3236_1_1003 P C f m ν) y l → @LT.lt.{0} Real Real.instLT x y → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec85815_3236_1_1003 P C f m ν) (Nat.add k l) Bool.true :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (C : OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.Setup P) (f : Real) (m ν : Nat) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.ofLT (ec85815_3236_1_1003 P C f m ν)

omit hf hc in
theorem ec85815_3236_1_1019 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (f : Real), OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.InterpolationScale P f → @LT.lt.{0} Real Real.instLT OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.zero (ec85815_3236_1_311 f) :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (f : Real) (hf : OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.InterpolationScale P f) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.concludeLT (nat_lit 44) ec85815_3236_1_41 (ec85815_3236_1_457 f) (Nat.add ec85815_3236_1_138 ec85815_3236_1_182) OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.zero (ec85815_3236_1_311 f) (nat_lit 0) (ec85815_3236_1_78 ec85815_3236_1_22) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.zeroP (ec85815_3236_1_491 f)) (ec85815_3236_1_485 f ec85815_3236_1_22 (ec85815_3236_1_311 f) (ec85815_3236_1_235 f) (ec85815_3236_1_489 f)) (nat_lit 0) (@Eq.refl.{1} Bool Bool.true) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.sum (ec85815_3236_1_491 f) ec85815_3236_1_138 ec85815_3236_1_182 Bool.true Bool.false (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.mul (ec85815_3236_1_491 f) ec85815_3236_1_106 Bool.true (nat_lit 9) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.ofLT (ec85815_3236_1_491 f) OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.zero (ec85815_3236_1_200 f) (nat_lit 0) ec85815_3236_1_81 (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.zeroM (ec85815_3236_1_491 f)) (ec85815_3236_1_490 f (nat_lit 1) (ec85815_3236_1_200 f) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.nil (nat_lit 44)) (ec85815_3236_1_785 f)) (ec85815_3236_1_718 P f hf))) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.ofEqRev (ec85815_3236_1_491 f) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale (nat_lit 10) (ec85815_3236_1_200 f)) (ec85815_3236_1_311 f) ec85815_3236_1_121 ec85815_3236_1_107 (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.scaleM (ec85815_3236_1_491 f) (ec85815_3236_1_200 f) ec85815_3236_1_88 (nat_lit 10) (ec85815_3236_1_485 f (nat_lit 1) (ec85815_3236_1_200 f) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.nil (nat_lit 44)) (ec85815_3236_1_785 f))) (ec85815_3236_1_490 f ec85815_3236_1_22 (ec85815_3236_1_311 f) (ec85815_3236_1_235 f) (ec85815_3236_1_489 f)) (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.Scale.linear (ec85815_3236_1_311 f) (ec85815_3236_1_200 f) Bool.false (nat_lit 10) (nat_lit 0) (ec85815_3236_1_303 f))))

omit hf hc in
theorem ec85815_3236_1_1023 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (C : OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.Setup P) (f : Real), OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.InterpolationScale P f → @LT.lt.{0} Real Real.instLT OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.zero (ec85815_3236_1_375 P C f) :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (C : OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.Setup P) (f : Real) (hf : OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.InterpolationScale P f) ↦ ec85815_3236_1_95 (ec85815_3236_1_544 P C f) (Nat.add ec85815_3236_1_110 ec85815_3236_1_185) OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.zero (ec85815_3236_1_375 P C f) (nat_lit 0) ec85815_3236_1_108 (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.zeroP (ec85815_3236_1_568 P C f)) (ec85815_3236_1_567 P C f ec85815_3236_1_16 (ec85815_3236_1_375 P C f) (ec85815_3236_1_273 P C f) (ec85815_3236_1_570 P C f)) (nat_lit 1) (@Eq.refl.{1} Bool Bool.true) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.sum (ec85815_3236_1_568 P C f) ec85815_3236_1_110 ec85815_3236_1_185 Bool.true Bool.false (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.ofLT (ec85815_3236_1_568 P C f) OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.zero (ec85815_3236_1_253 P C f) (nat_lit 0) ec85815_3236_1_97 (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.zeroM (ec85815_3236_1_568 P C f)) (ec85815_3236_1_565 P C f (nat_lit 1) (ec85815_3236_1_253 P C f) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.nil (nat_lit 12)) (ec85815_3236_1_825 P C f)) (ec85815_3236_1_786 P C f hf)) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.ofEqRev (ec85815_3236_1_568 P C f) (ec85815_3236_1_253 P C f) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale (nat_lit 2) (ec85815_3236_1_375 P C f)) ec85815_3236_1_93 ec85815_3236_1_126 (ec85815_3236_1_567 P C f (nat_lit 1) (ec85815_3236_1_253 P C f) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.nil (nat_lit 12)) (ec85815_3236_1_825 P C f)) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.scaleP (ec85815_3236_1_568 P C f) (ec85815_3236_1_375 P C f) ec85815_3236_1_109 (nat_lit 2) (ec85815_3236_1_565 P C f ec85815_3236_1_16 (ec85815_3236_1_375 P C f) (ec85815_3236_1_273 P C f) (ec85815_3236_1_570 P C f))) (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.Scale.linear (ec85815_3236_1_375 P C f) (ec85815_3236_1_253 P C f) Bool.false (nat_lit 1) (nat_lit 1) (ec85815_3236_1_474 P C f))))

omit hf hc in
theorem ec85815_3236_1_1030 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (C : OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.Setup P) (f : Real) (m ν : Nat), OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.InterpolationScale P f → @OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.Count P C f m ν → @LT.lt.{0} Real Real.instLT (@OfNat.ofNat.{0} Real (nat_lit 0) (@Zero.toOfNat0.{0} Real Real.instZero)) (@HMul.hMul.{0, 0, 0} Real Real Real (@instHMul.{0} Real Real.instMul) (ec85815_3236_1_34 m) (ec85815_3236_1_30 ν)) :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (C : OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.Setup P) (f : Real) (m ν : Nat) (hf : OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.InterpolationScale P f) (hc : @OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.Count P C f m ν) ↦ (ec85815_3236_1_124 m ν).1 (OAI.NumberTheory.Transcendence.Arith.Scl.chainSW OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.zero (ec85815_3236_1_311 f) (ec85815_3236_1_34 m) (ec85815_3236_1_1019 P f hf) hc.1) (OAI.NumberTheory.Transcendence.Arith.Scl.chainSW OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.zero (ec85815_3236_1_375 P C f) (ec85815_3236_1_30 ν) (ec85815_3236_1_1023 P C f hf) hc.2.2.1)

omit hf hc in
theorem ec85815_3236_1_1033 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (C : OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.Setup P) (f : Real) (m ν : Nat), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 22915844) ec85815_3236_1_422 (ec85815_3236_1_1001 P C f m ν) ec85815_3236_1_415 (ec85815_3236_1_1000 P C f m ν) :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (C : OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.Setup P) (f : Real) (m ν : Nat) ↦ ec85815_3236_1_1006 P C f m ν ec85815_3236_1_415 (ec85815_3236_1_203 P) (ec85815_3236_1_1000 P C f m ν) (ec85815_3236_1_1005 P C f m ν)

omit hf hc in
theorem ec85815_3236_1_1043 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (C : OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.Setup P) (f : Real) (m ν : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 22915844) ec85815_3236_1_422 (ec85815_3236_1_1001 P C f m ν)) (Nat.add ec85815_3236_1_1027 ec85815_3236_1_1028) Bool.true → @Eq.{1} Bool (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.check (nat_lit 22915844) ec85815_3236_1_422 (Nat.add ec85815_3236_1_1027 ec85815_3236_1_1028)) Bool.true → False :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (C : OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.Setup P) (f : Real) (m ν : Nat) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.finish (nat_lit 22915844) ec85815_3236_1_422 (ec85815_3236_1_1001 P C f m ν) (Nat.add ec85815_3236_1_1027 ec85815_3236_1_1028)

omit hf hc in
theorem ec85815_3236_1_1051 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (C : OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.Setup P) (f : Real) (m ν : Nat), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 22915844) ec85815_3236_1_422 (ec85815_3236_1_1001 P C f m ν) ec85815_3236_1_408 (ec85815_3236_1_999 P C f m ν) :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (C : OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.Setup P) (f : Real) (m ν : Nat) ↦ ec85815_3236_1_1006 P C f m ν ec85815_3236_1_408 (ec85815_3236_1_231 P) (ec85815_3236_1_999 P C f m ν) (ec85815_3236_1_1033 P C f m ν)

omit hf hc in
theorem ec85815_3236_1_1076 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (C : OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.Setup P) (f : Real) (m ν : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 22915844) ec85815_3236_1_422 (ec85815_3236_1_1001 P C f m ν)) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg (ec85815_3236_1_224 P)) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.neg ec85815_3236_1_422 ec85815_3236_1_402) :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (C : OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.Setup P) (f : Real) (m ν : Nat) ↦ ec85815_3236_1_1004 P C f m ν ec85815_3236_1_402 (ec85815_3236_1_224 P) (ec85815_3236_1_998 P C f m ν) (ec85815_3236_1_1051 P C f m ν)

omit hf hc in
theorem ec85815_3236_1_1077 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (C : OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.Setup P) (f : Real) (m ν : Nat), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 22915844) ec85815_3236_1_422 (ec85815_3236_1_1001 P C f m ν) ec85815_3236_1_402 (ec85815_3236_1_998 P C f m ν) :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (C : OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.Setup P) (f : Real) (m ν : Nat) ↦ ec85815_3236_1_1006 P C f m ν ec85815_3236_1_402 (ec85815_3236_1_224 P) (ec85815_3236_1_998 P C f m ν) (ec85815_3236_1_1051 P C f m ν)

omit hf hc in
theorem ec85815_3236_1_1098 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (C : OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.Setup P) (f : Real) (m ν : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec85815_3236_1_1003 P C f m ν) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg ec85815_3236_1_36) ec85815_3236_1_642 → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec85815_3236_1_1003 P C f m ν) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.add (ec85815_3236_1_224 P) ec85815_3236_1_36)) (Nat.add ec85815_3236_1_654 ec85815_3236_1_642) :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (C : OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.Setup P) (f : Real) (m ν : Nat) ↦ ec85815_3236_1_1010 P C f m ν (ec85815_3236_1_224 P) ec85815_3236_1_36 ec85815_3236_1_654 ec85815_3236_1_642 (ec85815_3236_1_1076 P C f m ν)

omit hf hc in
theorem ec85815_3236_1_1110 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (C : OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.Setup P) (f : Real) (m ν : Nat), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 22915844) ec85815_3236_1_422 (ec85815_3236_1_1001 P C f m ν) ec85815_3236_1_392 (ec85815_3236_1_997 P C f m ν) :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (C : OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.Setup P) (f : Real) (m ν : Nat) ↦ ec85815_3236_1_1006 P C f m ν ec85815_3236_1_392 ec85815_3236_1_36 (ec85815_3236_1_997 P C f m ν) (ec85815_3236_1_1077 P C f m ν)

omit hf hc in
theorem ec85815_3236_1_1112 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (C : OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.Setup P) (f : Real) (m ν : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 22915844) ec85815_3236_1_422 (ec85815_3236_1_1001 P C f m ν)) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg ec85815_3236_1_36) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.neg ec85815_3236_1_422 ec85815_3236_1_392) :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (C : OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.Setup P) (f : Real) (m ν : Nat) ↦ ec85815_3236_1_1004 P C f m ν ec85815_3236_1_392 ec85815_3236_1_36 (ec85815_3236_1_997 P C f m ν) (ec85815_3236_1_1077 P C f m ν)

omit hf hc in
theorem ec85815_3236_1_1153 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (C : OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.Setup P) (f : Real) (m ν : Nat), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 22915844) ec85815_3236_1_422 (ec85815_3236_1_1001 P C f m ν) ec85815_3236_1_381 (ec85815_3236_1_994 P C f m ν) :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (C : OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.Setup P) (f : Real) (m ν : Nat) ↦ ec85815_3236_1_1006 P C f m ν ec85815_3236_1_381 (ec85815_3236_1_94 P) (ec85815_3236_1_994 P C f m ν) (ec85815_3236_1_1110 P C f m ν)

omit hf hc in
theorem ec85815_3236_1_1198 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (C : OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.Setup P) (f : Real) (m ν : Nat), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 22915844) ec85815_3236_1_422 (ec85815_3236_1_1001 P C f m ν) ec85815_3236_1_374 (ec85815_3236_1_992 P C f m ν) :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (C : OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.Setup P) (f : Real) (m ν : Nat) ↦ ec85815_3236_1_1006 P C f m ν ec85815_3236_1_374 (ec85815_3236_1_284 P) (ec85815_3236_1_992 P C f m ν) (ec85815_3236_1_1153 P C f m ν)

omit hf hc in
theorem ec85815_3236_1_1228 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (C : OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.Setup P) (f : Real) (m ν : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 22915844) ec85815_3236_1_422 (ec85815_3236_1_1001 P C f m ν)) (ec85815_3236_1_332 P) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.pos ec85815_3236_1_422 ec85815_3236_1_362) :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (C : OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.Setup P) (f : Real) (m ν : Nat) ↦ ec85815_3236_1_1007 P C f m ν ec85815_3236_1_362 (ec85815_3236_1_332 P) (ec85815_3236_1_991 P C f m ν) (ec85815_3236_1_1198 P C f m ν)

omit hf hc in
theorem ec85815_3236_1_1229 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (C : OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.Setup P) (f : Real) (m ν : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 22915844) ec85815_3236_1_422 (ec85815_3236_1_1001 P C f m ν)) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg (ec85815_3236_1_332 P)) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.neg ec85815_3236_1_422 ec85815_3236_1_362) :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (C : OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.Setup P) (f : Real) (m ν : Nat) ↦ ec85815_3236_1_1004 P C f m ν ec85815_3236_1_362 (ec85815_3236_1_332 P) (ec85815_3236_1_991 P C f m ν) (ec85815_3236_1_1198 P C f m ν)

omit hf hc in
theorem ec85815_3236_1_1230 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (C : OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.Setup P) (f : Real) (m ν : Nat), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 22915844) ec85815_3236_1_422 (ec85815_3236_1_1001 P C f m ν) ec85815_3236_1_362 (ec85815_3236_1_991 P C f m ν) :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (C : OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.Setup P) (f : Real) (m ν : Nat) ↦ ec85815_3236_1_1006 P C f m ν ec85815_3236_1_362 (ec85815_3236_1_332 P) (ec85815_3236_1_991 P C f m ν) (ec85815_3236_1_1198 P C f m ν)

omit hf hc in
theorem ec85815_3236_1_1255 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (C : OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.Setup P) (f : Real) (m ν : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec85815_3236_1_1003 P C f m ν) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg (ec85815_3236_1_187 f)) ec85815_3236_1_535 → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec85815_3236_1_1003 P C f m ν) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.add (ec85815_3236_1_332 P) (ec85815_3236_1_187 f))) (Nat.add ec85815_3236_1_617 ec85815_3236_1_535) :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (C : OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.Setup P) (f : Real) (m ν : Nat) ↦ ec85815_3236_1_1010 P C f m ν (ec85815_3236_1_332 P) (ec85815_3236_1_187 f) ec85815_3236_1_617 ec85815_3236_1_535 (ec85815_3236_1_1229 P C f m ν)

omit hf hc in
theorem ec85815_3236_1_1266 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (C : OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.Setup P) (f : Real) (m ν : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 22915844) ec85815_3236_1_422 (ec85815_3236_1_1001 P C f m ν)) ec85815_3236_1_40 (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.pos ec85815_3236_1_422 ec85815_3236_1_350) :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (C : OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.Setup P) (f : Real) (m ν : Nat) ↦ ec85815_3236_1_1007 P C f m ν ec85815_3236_1_350 ec85815_3236_1_40 (ec85815_3236_1_988 P C f m ν) (ec85815_3236_1_1230 P C f m ν)

omit hf hc in
theorem ec85815_3236_1_1268 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (C : OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.Setup P) (f : Real) (m ν : Nat), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 22915844) ec85815_3236_1_422 (ec85815_3236_1_1001 P C f m ν) ec85815_3236_1_350 (ec85815_3236_1_988 P C f m ν) :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (C : OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.Setup P) (f : Real) (m ν : Nat) ↦ ec85815_3236_1_1006 P C f m ν ec85815_3236_1_350 ec85815_3236_1_40 (ec85815_3236_1_988 P C f m ν) (ec85815_3236_1_1230 P C f m ν)

omit hf hc in
theorem ec85815_3236_1_1287 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (C : OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.Setup P) (f : Real) (m ν : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec85815_3236_1_1003 P C f m ν) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.add (ec85815_3236_1_224 P) ec85815_3236_1_36)) (Nat.add ec85815_3236_1_654 ec85815_3236_1_642) :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (C : OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.Setup P) (f : Real) (m ν : Nat) ↦ ec85815_3236_1_1098 P C f m ν (ec85815_3236_1_1112 P C f m ν)

omit hf hc in
theorem ec85815_3236_1_1298 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (C : OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.Setup P) (f : Real) (m ν : Nat), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 22915844) ec85815_3236_1_422 (ec85815_3236_1_1001 P C f m ν) ec85815_3236_1_342 (ec85815_3236_1_986 P C f m ν) :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (C : OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.Setup P) (f : Real) (m ν : Nat) ↦ ec85815_3236_1_1006 P C f m ν ec85815_3236_1_342 (ec85815_3236_1_227 P) (ec85815_3236_1_986 P C f m ν) (ec85815_3236_1_1268 P C f m ν)

omit hf hc in
theorem ec85815_3236_1_1300 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (C : OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.Setup P) (f : Real) (m ν : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 22915844) ec85815_3236_1_422 (ec85815_3236_1_1001 P C f m ν)) (ec85815_3236_1_227 P) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.pos ec85815_3236_1_422 ec85815_3236_1_342) :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (C : OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.Setup P) (f : Real) (m ν : Nat) ↦ ec85815_3236_1_1007 P C f m ν ec85815_3236_1_342 (ec85815_3236_1_227 P) (ec85815_3236_1_986 P C f m ν) (ec85815_3236_1_1268 P C f m ν)

omit hf hc in
theorem ec85815_3236_1_1307 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (C : OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.Setup P) (f : Real) (m ν : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec85815_3236_1_1003 P C f m ν) (ec85815_3236_1_332 P) ec85815_3236_1_616 → @Eq.{1} Real (ec85815_3236_1_332 P) (ec85815_3236_1_245 P) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec85815_3236_1_1003 P C f m ν) (Nat.add ec85815_3236_1_803 ec85815_3236_1_616) Bool.false :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (C : OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.Setup P) (f : Real) (m ν : Nat) ↦ ec85815_3236_1_1014 P C f m ν (ec85815_3236_1_245 P) (ec85815_3236_1_332 P) ec85815_3236_1_803 ec85815_3236_1_616 (ec85815_3236_1_1287 P C f m ν)

omit hf hc in
theorem ec85815_3236_1_1318 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (C : OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.Setup P) (f : Real) (m ν : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec85815_3236_1_1003 P C f m ν) ec85815_3236_1_40 ec85815_3236_1_614 → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec85815_3236_1_1003 P C f m ν) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.add (ec85815_3236_1_227 P) ec85815_3236_1_40) (Nat.add ec85815_3236_1_608 ec85815_3236_1_614) :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (C : OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.Setup P) (f : Real) (m ν : Nat) ↦ ec85815_3236_1_1012 P C f m ν (ec85815_3236_1_227 P) ec85815_3236_1_40 ec85815_3236_1_608 ec85815_3236_1_614 (ec85815_3236_1_1300 P C f m ν)

omit hf hc in
theorem ec85815_3236_1_1332 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (C : OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.Setup P) (f : Real) (m ν : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 22915844) ec85815_3236_1_422 (ec85815_3236_1_1001 P C f m ν)) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg (ec85815_3236_1_63 ν)) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.neg ec85815_3236_1_422 ec85815_3236_1_333) :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (C : OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.Setup P) (f : Real) (m ν : Nat) ↦ ec85815_3236_1_1004 P C f m ν ec85815_3236_1_333 (ec85815_3236_1_63 ν) (ec85815_3236_1_983 P C f m ν) (ec85815_3236_1_1298 P C f m ν)

omit hf hc in
theorem ec85815_3236_1_1333 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (C : OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.Setup P) (f : Real) (m ν : Nat), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 22915844) ec85815_3236_1_422 (ec85815_3236_1_1001 P C f m ν) ec85815_3236_1_333 (ec85815_3236_1_983 P C f m ν) :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (C : OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.Setup P) (f : Real) (m ν : Nat) ↦ ec85815_3236_1_1006 P C f m ν ec85815_3236_1_333 (ec85815_3236_1_63 ν) (ec85815_3236_1_983 P C f m ν) (ec85815_3236_1_1298 P C f m ν)

omit hf hc in
theorem ec85815_3236_1_1358 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (C : OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.Setup P) (f : Real) (m ν : Nat), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 22915844) ec85815_3236_1_422 (ec85815_3236_1_1001 P C f m ν) ec85815_3236_1_323 (ec85815_3236_1_982 P C f m ν) :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (C : OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.Setup P) (f : Real) (m ν : Nat) ↦ ec85815_3236_1_1006 P C f m ν ec85815_3236_1_323 (ec85815_3236_1_75 m) (ec85815_3236_1_982 P C f m ν) (ec85815_3236_1_1333 P C f m ν)

omit hf hc in
theorem ec85815_3236_1_1359 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (C : OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.Setup P) (f : Real) (m ν : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 22915844) ec85815_3236_1_422 (ec85815_3236_1_1001 P C f m ν)) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg (ec85815_3236_1_75 m)) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.neg ec85815_3236_1_422 ec85815_3236_1_323) :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (C : OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.Setup P) (f : Real) (m ν : Nat) ↦ ec85815_3236_1_1004 P C f m ν ec85815_3236_1_323 (ec85815_3236_1_75 m) (ec85815_3236_1_982 P C f m ν) (ec85815_3236_1_1333 P C f m ν)

omit hf hc in
theorem ec85815_3236_1_1360 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (C : OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.Setup P) (f : Real) (m ν : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 22915844) ec85815_3236_1_422 (ec85815_3236_1_1001 P C f m ν)) (ec85815_3236_1_75 m) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.pos ec85815_3236_1_422 ec85815_3236_1_323) :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (C : OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.Setup P) (f : Real) (m ν : Nat) ↦ ec85815_3236_1_1007 P C f m ν ec85815_3236_1_323 (ec85815_3236_1_75 m) (ec85815_3236_1_982 P C f m ν) (ec85815_3236_1_1333 P C f m ν)

omit hf hc in
theorem ec85815_3236_1_1380 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (C : OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.Setup P) (f : Real) (m ν : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec85815_3236_1_1003 P C f m ν) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg (ec85815_3236_1_63 ν)) ec85815_3236_1_605 → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec85815_3236_1_1003 P C f m ν) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.add (ec85815_3236_1_75 m) (ec85815_3236_1_63 ν))) (Nat.add ec85815_3236_1_600 ec85815_3236_1_605) :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (C : OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.Setup P) (f : Real) (m ν : Nat) ↦ ec85815_3236_1_1010 P C f m ν (ec85815_3236_1_75 m) (ec85815_3236_1_63 ν) ec85815_3236_1_600 ec85815_3236_1_605 (ec85815_3236_1_1359 P C f m ν)

omit hf hc in
theorem ec85815_3236_1_1387 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (C : OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.Setup P) (f : Real) (m ν : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 22915844) ec85815_3236_1_422 (ec85815_3236_1_1001 P C f m ν)) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg (ec85815_3236_1_288 P)) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.neg ec85815_3236_1_422 ec85815_3236_1_309) :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (C : OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.Setup P) (f : Real) (m ν : Nat) ↦ ec85815_3236_1_1004 P C f m ν ec85815_3236_1_309 (ec85815_3236_1_288 P) (ec85815_3236_1_974 P C f m ν) (ec85815_3236_1_1358 P C f m ν)

omit hf hc in
theorem ec85815_3236_1_1388 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (C : OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.Setup P) (f : Real) (m ν : Nat), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 22915844) ec85815_3236_1_422 (ec85815_3236_1_1001 P C f m ν) ec85815_3236_1_309 (ec85815_3236_1_974 P C f m ν) :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (C : OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.Setup P) (f : Real) (m ν : Nat) ↦ ec85815_3236_1_1006 P C f m ν ec85815_3236_1_309 (ec85815_3236_1_288 P) (ec85815_3236_1_974 P C f m ν) (ec85815_3236_1_1358 P C f m ν)

omit hf hc in
theorem ec85815_3236_1_1407 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (C : OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.Setup P) (f : Real) (m ν : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 22915844) ec85815_3236_1_422 (ec85815_3236_1_1001 P C f m ν)) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg (ec85815_3236_1_436 P f)) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.neg ec85815_3236_1_422 ec85815_3236_1_299) :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (C : OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.Setup P) (f : Real) (m ν : Nat) ↦ ec85815_3236_1_1004 P C f m ν ec85815_3236_1_299 (ec85815_3236_1_436 P f) (ec85815_3236_1_969 P C f m ν) (ec85815_3236_1_1388 P C f m ν)

omit hf hc in
theorem ec85815_3236_1_1408 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (C : OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.Setup P) (f : Real) (m ν : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 22915844) ec85815_3236_1_422 (ec85815_3236_1_1001 P C f m ν)) (ec85815_3236_1_436 P f) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.pos ec85815_3236_1_422 ec85815_3236_1_299) :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (C : OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.Setup P) (f : Real) (m ν : Nat) ↦ ec85815_3236_1_1007 P C f m ν ec85815_3236_1_299 (ec85815_3236_1_436 P f) (ec85815_3236_1_969 P C f m ν) (ec85815_3236_1_1388 P C f m ν)

omit hf hc in
theorem ec85815_3236_1_1409 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (C : OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.Setup P) (f : Real) (m ν : Nat), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 22915844) ec85815_3236_1_422 (ec85815_3236_1_1001 P C f m ν) ec85815_3236_1_299 (ec85815_3236_1_969 P C f m ν) :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (C : OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.Setup P) (f : Real) (m ν : Nat) ↦ ec85815_3236_1_1006 P C f m ν ec85815_3236_1_299 (ec85815_3236_1_436 P f) (ec85815_3236_1_969 P C f m ν) (ec85815_3236_1_1388 P C f m ν)

omit hf hc in
theorem ec85815_3236_1_1419 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (C : OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.Setup P) (f : Real) (m ν : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec85815_3236_1_1003 P C f m ν) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg (ec85815_3236_1_288 P)) ec85815_3236_1_595 → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec85815_3236_1_1003 P C f m ν) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.add (ec85815_3236_1_436 P f) (ec85815_3236_1_288 P))) (Nat.add ec85815_3236_1_594 ec85815_3236_1_595) :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (C : OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.Setup P) (f : Real) (m ν : Nat) ↦ ec85815_3236_1_1010 P C f m ν (ec85815_3236_1_436 P f) (ec85815_3236_1_288 P) ec85815_3236_1_594 ec85815_3236_1_595 (ec85815_3236_1_1407 P C f m ν)

omit hf hc in
theorem ec85815_3236_1_1423 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (C : OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.Setup P) (f : Real) (m ν : Nat), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 22915844) ec85815_3236_1_422 (ec85815_3236_1_1001 P C f m ν) ec85815_3236_1_294 (ec85815_3236_1_954 P C f m ν) :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (C : OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.Setup P) (f : Real) (m ν : Nat) ↦ ec85815_3236_1_1006 P C f m ν ec85815_3236_1_294 (ec85815_3236_1_7 f) (ec85815_3236_1_954 P C f m ν) (ec85815_3236_1_1409 P C f m ν)

omit hf hc in
theorem ec85815_3236_1_1443 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (C : OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.Setup P) (f : Real) (m ν : Nat), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 22915844) ec85815_3236_1_422 (ec85815_3236_1_1001 P C f m ν) ec85815_3236_1_293 (ec85815_3236_1_935 P C f m ν) :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (C : OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.Setup P) (f : Real) (m ν : Nat) ↦ ec85815_3236_1_1006 P C f m ν ec85815_3236_1_293 (ec85815_3236_1_195 f) (ec85815_3236_1_935 P C f m ν) (ec85815_3236_1_1423 P C f m ν)

omit hf hc in
theorem ec85815_3236_1_1460 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (C : OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.Setup P) (f : Real) (m ν : Nat), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 22915844) ec85815_3236_1_422 (ec85815_3236_1_1001 P C f m ν) ec85815_3236_1_287 (ec85815_3236_1_931 P C f m ν) :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (C : OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.Setup P) (f : Real) (m ν : Nat) ↦ ec85815_3236_1_1006 P C f m ν ec85815_3236_1_287 (ec85815_3236_1_218 f) (ec85815_3236_1_931 P C f m ν) (ec85815_3236_1_1443 P C f m ν)

omit hf hc in
theorem ec85815_3236_1_1472 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (C : OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.Setup P) (f : Real) (m ν : Nat), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 22915844) ec85815_3236_1_422 (ec85815_3236_1_1001 P C f m ν) ec85815_3236_1_279 (ec85815_3236_1_924 P C f m ν) :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (C : OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.Setup P) (f : Real) (m ν : Nat) ↦ ec85815_3236_1_1006 P C f m ν ec85815_3236_1_279 (ec85815_3236_1_330 P) (ec85815_3236_1_924 P C f m ν) (ec85815_3236_1_1460 P C f m ν)

omit hf hc in
theorem ec85815_3236_1_1473 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (C : OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.Setup P) (f : Real) (m ν : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 22915844) ec85815_3236_1_422 (ec85815_3236_1_1001 P C f m ν)) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg (ec85815_3236_1_330 P)) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.neg ec85815_3236_1_422 ec85815_3236_1_279) :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (C : OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.Setup P) (f : Real) (m ν : Nat) ↦ ec85815_3236_1_1004 P C f m ν ec85815_3236_1_279 (ec85815_3236_1_330 P) (ec85815_3236_1_924 P C f m ν) (ec85815_3236_1_1460 P C f m ν)

omit hf hc in
theorem ec85815_3236_1_1482 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (C : OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.Setup P) (f : Real) (m ν : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec85815_3236_1_1003 P C f m ν) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.add (ec85815_3236_1_227 P) ec85815_3236_1_40) ec85815_3236_1_790 → @Eq.{1} Real (ec85815_3236_1_330 P) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.add (ec85815_3236_1_227 P) ec85815_3236_1_40) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec85815_3236_1_1003 P C f m ν) (Nat.add ec85815_3236_1_572 ec85815_3236_1_790) Bool.false :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (C : OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.Setup P) (f : Real) (m ν : Nat) ↦ ec85815_3236_1_1009 P C f m ν (ec85815_3236_1_330 P) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.add (ec85815_3236_1_227 P) ec85815_3236_1_40) ec85815_3236_1_572 ec85815_3236_1_790 (ec85815_3236_1_1473 P C f m ν)

omit hf hc in
theorem ec85815_3236_1_1485 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (C : OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.Setup P) (f : Real) (m ν : Nat), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 22915844) ec85815_3236_1_422 (ec85815_3236_1_1001 P C f m ν) ec85815_3236_1_271 (ec85815_3236_1_917 P C f m ν) :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (C : OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.Setup P) (f : Real) (m ν : Nat) ↦ ec85815_3236_1_1006 P C f m ν ec85815_3236_1_271 (ec85815_3236_1_390 P C) (ec85815_3236_1_917 P C f m ν) (ec85815_3236_1_1472 P C f m ν)

omit hf hc in
theorem ec85815_3236_1_1486 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (C : OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.Setup P) (f : Real) (m ν : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 22915844) ec85815_3236_1_422 (ec85815_3236_1_1001 P C f m ν)) (ec85815_3236_1_390 P C) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.pos ec85815_3236_1_422 ec85815_3236_1_271) :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (C : OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.Setup P) (f : Real) (m ν : Nat) ↦ ec85815_3236_1_1007 P C f m ν ec85815_3236_1_271 (ec85815_3236_1_390 P C) (ec85815_3236_1_917 P C f m ν) (ec85815_3236_1_1472 P C f m ν)

omit hf hc in
theorem ec85815_3236_1_1490 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (C : OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.Setup P) (f : Real) (m ν : Nat), @Eq.{1} Real (ec85815_3236_1_332 P) (ec85815_3236_1_245 P) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec85815_3236_1_1003 P C f m ν) (Nat.add ec85815_3236_1_803 ec85815_3236_1_616) Bool.false :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (C : OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.Setup P) (f : Real) (m ν : Nat) ↦ ec85815_3236_1_1307 P C f m ν (ec85815_3236_1_1228 P C f m ν)

omit hf hc in
theorem ec85815_3236_1_1498 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (C : OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.Setup P) (f : Real) (m ν : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 22915844) ec85815_3236_1_422 (ec85815_3236_1_1001 P C f m ν)) (ec85815_3236_1_166 m ν) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.pos ec85815_3236_1_422 ec85815_3236_1_259) :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (C : OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.Setup P) (f : Real) (m ν : Nat) ↦ ec85815_3236_1_1007 P C f m ν ec85815_3236_1_259 (ec85815_3236_1_166 m ν) (ec85815_3236_1_911 P C f m ν) (ec85815_3236_1_1485 P C f m ν)

omit hf hc in
theorem ec85815_3236_1_1499 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (C : OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.Setup P) (f : Real) (m ν : Nat), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 22915844) ec85815_3236_1_422 (ec85815_3236_1_1001 P C f m ν) ec85815_3236_1_259 (ec85815_3236_1_911 P C f m ν) :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (C : OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.Setup P) (f : Real) (m ν : Nat) ↦ ec85815_3236_1_1006 P C f m ν ec85815_3236_1_259 (ec85815_3236_1_166 m ν) (ec85815_3236_1_911 P C f m ν) (ec85815_3236_1_1485 P C f m ν)

omit hf hc in
theorem ec85815_3236_1_1500 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (C : OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.Setup P) (f : Real) (m ν : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 22915844) ec85815_3236_1_422 (ec85815_3236_1_1001 P C f m ν)) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg (ec85815_3236_1_166 m ν)) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.neg ec85815_3236_1_422 ec85815_3236_1_259) :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (C : OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.Setup P) (f : Real) (m ν : Nat) ↦ ec85815_3236_1_1004 P C f m ν ec85815_3236_1_259 (ec85815_3236_1_166 m ν) (ec85815_3236_1_911 P C f m ν) (ec85815_3236_1_1485 P C f m ν)

omit hf hc in
theorem ec85815_3236_1_1505 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (C : OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.Setup P) (f : Real) (m ν : Nat), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 22915844) ec85815_3236_1_422 (ec85815_3236_1_1001 P C f m ν) ec85815_3236_1_256 (ec85815_3236_1_897 P C f m ν) :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (C : OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.Setup P) (f : Real) (m ν : Nat) ↦ ec85815_3236_1_1006 P C f m ν ec85815_3236_1_256 (ec85815_3236_1_598 P f) (ec85815_3236_1_897 P C f m ν) (ec85815_3236_1_1499 P C f m ν)

omit hf hc in
theorem ec85815_3236_1_1506 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (C : OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.Setup P) (f : Real) (m ν : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 22915844) ec85815_3236_1_422 (ec85815_3236_1_1001 P C f m ν)) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg (ec85815_3236_1_598 P f)) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.neg ec85815_3236_1_422 ec85815_3236_1_256) :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (C : OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.Setup P) (f : Real) (m ν : Nat) ↦ ec85815_3236_1_1004 P C f m ν ec85815_3236_1_256 (ec85815_3236_1_598 P f) (ec85815_3236_1_897 P C f m ν) (ec85815_3236_1_1499 P C f m ν)

omit hf hc in
theorem ec85815_3236_1_1507 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (C : OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.Setup P) (f : Real) (m ν : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 22915844) ec85815_3236_1_422 (ec85815_3236_1_1001 P C f m ν)) (ec85815_3236_1_598 P f) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.pos ec85815_3236_1_422 ec85815_3236_1_256) :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (C : OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.Setup P) (f : Real) (m ν : Nat) ↦ ec85815_3236_1_1007 P C f m ν ec85815_3236_1_256 (ec85815_3236_1_598 P f) (ec85815_3236_1_897 P C f m ν) (ec85815_3236_1_1499 P C f m ν)

omit hf hc in
theorem ec85815_3236_1_1512 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (C : OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.Setup P) (f : Real) (m ν : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec85815_3236_1_1003 P C f m ν) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.add (ec85815_3236_1_227 P) ec85815_3236_1_40) (Nat.add ec85815_3236_1_608 ec85815_3236_1_614) :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (C : OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.Setup P) (f : Real) (m ν : Nat) ↦ ec85815_3236_1_1318 P C f m ν (ec85815_3236_1_1266 P C f m ν)

omit hf hc in
theorem ec85815_3236_1_1518 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (C : OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.Setup P) (f : Real) (m ν : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec85815_3236_1_1003 P C f m ν) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg (ec85815_3236_1_166 m ν)) ec85815_3236_1_554 → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec85815_3236_1_1003 P C f m ν) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.add (ec85815_3236_1_598 P f) (ec85815_3236_1_166 m ν))) (Nat.add ec85815_3236_1_550 ec85815_3236_1_554) :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (C : OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.Setup P) (f : Real) (m ν : Nat) ↦ ec85815_3236_1_1010 P C f m ν (ec85815_3236_1_598 P f) (ec85815_3236_1_166 m ν) ec85815_3236_1_550 ec85815_3236_1_554 (ec85815_3236_1_1506 P C f m ν)

omit hf hc in
theorem ec85815_3236_1_1519 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (C : OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.Setup P) (f : Real) (m ν : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 22915844) ec85815_3236_1_422 (ec85815_3236_1_1001 P C f m ν)) (ec85815_3236_1_662 P f m ν) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.pos ec85815_3236_1_422 ec85815_3236_1_248) :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (C : OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.Setup P) (f : Real) (m ν : Nat) ↦ ec85815_3236_1_1007 P C f m ν ec85815_3236_1_248 (ec85815_3236_1_662 P f m ν) (ec85815_3236_1_874 P C f) (ec85815_3236_1_1505 P C f m ν)

omit hf hc in
theorem ec85815_3236_1_1520 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (C : OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.Setup P) (f : Real) (m ν : Nat), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 22915844) ec85815_3236_1_422 (ec85815_3236_1_1001 P C f m ν) ec85815_3236_1_248 (ec85815_3236_1_874 P C f) :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (C : OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.Setup P) (f : Real) (m ν : Nat) ↦ ec85815_3236_1_1006 P C f m ν ec85815_3236_1_248 (ec85815_3236_1_662 P f m ν) (ec85815_3236_1_874 P C f) (ec85815_3236_1_1505 P C f m ν)

omit hf hc in
theorem ec85815_3236_1_1521 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (C : OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.Setup P) (f : Real) (m ν : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 22915844) ec85815_3236_1_422 (ec85815_3236_1_1001 P C f m ν)) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg (ec85815_3236_1_662 P f m ν)) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.neg ec85815_3236_1_422 ec85815_3236_1_248) :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (C : OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.Setup P) (f : Real) (m ν : Nat) ↦ ec85815_3236_1_1004 P C f m ν ec85815_3236_1_248 (ec85815_3236_1_662 P f m ν) (ec85815_3236_1_874 P C f) (ec85815_3236_1_1505 P C f m ν)

omit hf hc in
theorem ec85815_3236_1_1527 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (C : OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.Setup P) (f : Real) (m ν : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec85815_3236_1_1003 P C f m ν) (ec85815_3236_1_390 P C) ec85815_3236_1_562 → @LT.lt.{0} Real Real.instLT (ec85815_3236_1_662 P f m ν) (ec85815_3236_1_390 P C) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec85815_3236_1_1003 P C f m ν) (Nat.add ec85815_3236_1_543 ec85815_3236_1_562) Bool.true :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (C : OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.Setup P) (f : Real) (m ν : Nat) ↦ ec85815_3236_1_1018 P C f m ν (ec85815_3236_1_662 P f m ν) (ec85815_3236_1_390 P C) ec85815_3236_1_543 ec85815_3236_1_562 (ec85815_3236_1_1521 P C f m ν)

omit hf hc in
theorem ec85815_3236_1_1530 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (C : OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.Setup P) (f : Real) (m ν : Nat), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 22915844) ec85815_3236_1_422 (ec85815_3236_1_1001 P C f m ν) ec85815_3236_1_241 (ec85815_3236_1_869 P C f) :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (C : OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.Setup P) (f : Real) (m ν : Nat) ↦ ec85815_3236_1_1006 P C f m ν ec85815_3236_1_241 (ec85815_3236_1_101 P C) (ec85815_3236_1_869 P C f) (ec85815_3236_1_1520 P C f m ν)

omit hf hc in
theorem ec85815_3236_1_1538 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (C : OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.Setup P) (f : Real) (m ν : Nat), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 22915844) ec85815_3236_1_422 (ec85815_3236_1_1001 P C f m ν) ec85815_3236_1_229 (ec85815_3236_1_857 P C f) :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (C : OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.Setup P) (f : Real) (m ν : Nat) ↦ ec85815_3236_1_1006 P C f m ν ec85815_3236_1_229 (ec85815_3236_1_187 f) (ec85815_3236_1_857 P C f) (ec85815_3236_1_1530 P C f m ν)

omit hf hc in
theorem ec85815_3236_1_1539 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (C : OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.Setup P) (f : Real) (m ν : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 22915844) ec85815_3236_1_422 (ec85815_3236_1_1001 P C f m ν)) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg (ec85815_3236_1_187 f)) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.neg ec85815_3236_1_422 ec85815_3236_1_229) :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (C : OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.Setup P) (f : Real) (m ν : Nat) ↦ ec85815_3236_1_1004 P C f m ν ec85815_3236_1_229 (ec85815_3236_1_187 f) (ec85815_3236_1_857 P C f) (ec85815_3236_1_1530 P C f m ν)

omit hf hc in
theorem ec85815_3236_1_1546 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (C : OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.Setup P) (f : Real) (m ν : Nat), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 22915844) ec85815_3236_1_422 (ec85815_3236_1_1001 P C f m ν) ec85815_3236_1_222 (ec85815_3236_1_835 P C f) :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (C : OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.Setup P) (f : Real) (m ν : Nat) ↦ ec85815_3236_1_1006 P C f m ν ec85815_3236_1_222 (ec85815_3236_1_262 P C f) (ec85815_3236_1_835 P C f) (ec85815_3236_1_1538 P C f m ν)

omit hf hc in
theorem ec85815_3236_1_1554 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (C : OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.Setup P) (f : Real) (m ν : Nat), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 22915844) ec85815_3236_1_422 (ec85815_3236_1_1001 P C f m ν) ec85815_3236_1_197 (ec85815_3236_1_820 P C f) :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (C : OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.Setup P) (f : Real) (m ν : Nat) ↦ ec85815_3236_1_1006 P C f m ν ec85815_3236_1_197 ec85815_3236_1_31 (ec85815_3236_1_820 P C f) (ec85815_3236_1_1546 P C f m ν)

omit hf hc in
theorem ec85815_3236_1_1559 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (C : OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.Setup P) (f : Real) (m ν : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec85815_3236_1_1003 P C f m ν) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.add (ec85815_3236_1_75 m) (ec85815_3236_1_63 ν))) (Nat.add ec85815_3236_1_600 ec85815_3236_1_605) :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (C : OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.Setup P) (f : Real) (m ν : Nat) ↦ ec85815_3236_1_1380 P C f m ν (ec85815_3236_1_1332 P C f m ν)

omit hf hc in
theorem ec85815_3236_1_1569 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (C : OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.Setup P) (f : Real) (m ν : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec85815_3236_1_1003 P C f m ν) (ec85815_3236_1_166 m ν) ec85815_3236_1_555 → @Eq.{1} Real (ec85815_3236_1_166 m ν) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.add (ec85815_3236_1_75 m) (ec85815_3236_1_63 ν)) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec85815_3236_1_1003 P C f m ν) (Nat.add ec85815_3236_1_784 ec85815_3236_1_555) Bool.false :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (C : OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.Setup P) (f : Real) (m ν : Nat) ↦ ec85815_3236_1_1014 P C f m ν (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.add (ec85815_3236_1_75 m) (ec85815_3236_1_63 ν)) (ec85815_3236_1_166 m ν) ec85815_3236_1_784 ec85815_3236_1_555 (ec85815_3236_1_1559 P C f m ν)

omit hf hc in
theorem ec85815_3236_1_1597 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (C : OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.Setup P) (f : Real) (m ν : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec85815_3236_1_1003 P C f m ν) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.add (ec85815_3236_1_436 P f) (ec85815_3236_1_288 P))) (Nat.add ec85815_3236_1_594 ec85815_3236_1_595) :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (C : OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.Setup P) (f : Real) (m ν : Nat) ↦ ec85815_3236_1_1419 P C f m ν (ec85815_3236_1_1387 P C f m ν)

omit hf hc in
theorem ec85815_3236_1_1604 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (C : OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.Setup P) (f : Real) (m ν : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec85815_3236_1_1003 P C f m ν) (ec85815_3236_1_598 P f) ec85815_3236_1_548 → @Eq.{1} Real (ec85815_3236_1_598 P f) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.add (ec85815_3236_1_436 P f) (ec85815_3236_1_288 P)) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec85815_3236_1_1003 P C f m ν) (Nat.add ec85815_3236_1_780 ec85815_3236_1_548) Bool.false :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (C : OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.Setup P) (f : Real) (m ν : Nat) ↦ ec85815_3236_1_1014 P C f m ν (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.add (ec85815_3236_1_436 P f) (ec85815_3236_1_288 P)) (ec85815_3236_1_598 P f) ec85815_3236_1_780 ec85815_3236_1_548 (ec85815_3236_1_1597 P C f m ν)

omit hf hc in
theorem ec85815_3236_1_1630 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (C : OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.Setup P) (f : Real) (m ν : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec85815_3236_1_1003 P C f m ν) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.add (ec85815_3236_1_332 P) (ec85815_3236_1_187 f))) (Nat.add ec85815_3236_1_617 ec85815_3236_1_535) :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (C : OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.Setup P) (f : Real) (m ν : Nat) ↦ ec85815_3236_1_1255 P C f m ν (ec85815_3236_1_1539 P C f m ν)

omit hf hc in
theorem ec85815_3236_1_1636 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (C : OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.Setup P) (f : Real) (m ν : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec85815_3236_1_1003 P C f m ν) (ec85815_3236_1_436 P f) ec85815_3236_1_590 → @Eq.{1} Real (ec85815_3236_1_436 P f) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.add (ec85815_3236_1_332 P) (ec85815_3236_1_187 f)) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec85815_3236_1_1003 P C f m ν) (Nat.add ec85815_3236_1_769 ec85815_3236_1_590) Bool.false :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (C : OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.Setup P) (f : Real) (m ν : Nat) ↦ ec85815_3236_1_1014 P C f m ν (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.add (ec85815_3236_1_332 P) (ec85815_3236_1_187 f)) (ec85815_3236_1_436 P f) ec85815_3236_1_769 ec85815_3236_1_590 (ec85815_3236_1_1630 P C f m ν)

omit hf hc in
theorem ec85815_3236_1_1669 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (C : OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.Setup P) (f : Real) (m ν : Nat), @Eq.{1} Real (ec85815_3236_1_330 P) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.add (ec85815_3236_1_227 P) ec85815_3236_1_40) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec85815_3236_1_1003 P C f m ν) (Nat.add ec85815_3236_1_572 ec85815_3236_1_790) Bool.false :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (C : OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.Setup P) (f : Real) (m ν : Nat) ↦ ec85815_3236_1_1482 P C f m ν (ec85815_3236_1_1512 P C f m ν)

omit hf hc in
theorem ec85815_3236_1_1676 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (C : OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.Setup P) (f : Real) (m ν : Nat), @LT.lt.{0} Real Real.instLT (ec85815_3236_1_662 P f m ν) (ec85815_3236_1_390 P C) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec85815_3236_1_1003 P C f m ν) (Nat.add ec85815_3236_1_543 ec85815_3236_1_562) Bool.true :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (C : OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.Setup P) (f : Real) (m ν : Nat) ↦ ec85815_3236_1_1527 P C f m ν (ec85815_3236_1_1486 P C f m ν)

omit hf hc in
theorem ec85815_3236_1_1677 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (C : OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.Setup P) (f : Real) (m ν : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec85815_3236_1_1003 P C f m ν) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.add (ec85815_3236_1_598 P f) (ec85815_3236_1_166 m ν))) (Nat.add ec85815_3236_1_550 ec85815_3236_1_554) :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (C : OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.Setup P) (f : Real) (m ν : Nat) ↦ ec85815_3236_1_1518 P C f m ν (ec85815_3236_1_1500 P C f m ν)

omit hf hc in
theorem ec85815_3236_1_1682 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (C : OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.Setup P) (f : Real) (m ν : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec85815_3236_1_1003 P C f m ν) (ec85815_3236_1_662 P f m ν) ec85815_3236_1_545 → @Eq.{1} Real (ec85815_3236_1_662 P f m ν) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.add (ec85815_3236_1_598 P f) (ec85815_3236_1_166 m ν)) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec85815_3236_1_1003 P C f m ν) (Nat.add ec85815_3236_1_748 ec85815_3236_1_545) Bool.false :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (C : OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.Setup P) (f : Real) (m ν : Nat) ↦ ec85815_3236_1_1014 P C f m ν (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.add (ec85815_3236_1_598 P f) (ec85815_3236_1_166 m ν)) (ec85815_3236_1_662 P f m ν) ec85815_3236_1_748 ec85815_3236_1_545 (ec85815_3236_1_1677 P C f m ν)

omit hf hc in
theorem ec85815_3236_1_1696 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (C : OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.Setup P) (f : Real) (m ν : Nat), @Eq.{1} Real (ec85815_3236_1_166 m ν) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.add (ec85815_3236_1_75 m) (ec85815_3236_1_63 ν)) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec85815_3236_1_1003 P C f m ν) (Nat.add ec85815_3236_1_784 ec85815_3236_1_555) Bool.false :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (C : OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.Setup P) (f : Real) (m ν : Nat) ↦ ec85815_3236_1_1569 P C f m ν (ec85815_3236_1_1498 P C f m ν)

omit hf hc in
theorem ec85815_3236_1_1701 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (C : OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.Setup P) (f : Real) (m ν : Nat), OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.InterpolationScale P f → @OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.Count P C f m ν → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec85815_3236_1_1003 P C f m ν) (Nat.add ec85815_3236_1_784 ec85815_3236_1_555) Bool.false :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (C : OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.Setup P) (f : Real) (m ν : Nat) (hf : OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.InterpolationScale P f) (hc : @OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.Count P C f m ν) ↦ ec85815_3236_1_1696 P C f m ν ((ec85815_3236_1_124 m ν).2.2.2.2.2.2.2.2.2.2.1 (ec85815_3236_1_1030 P C f m ν hf hc))

omit hf hc in
theorem ec85815_3236_1_1702 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (C : OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.Setup P) (f : Real) (m ν : Nat), @Eq.{1} Real (ec85815_3236_1_436 P f) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.add (ec85815_3236_1_332 P) (ec85815_3236_1_187 f)) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec85815_3236_1_1003 P C f m ν) (Nat.add ec85815_3236_1_769 ec85815_3236_1_590) Bool.false :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (C : OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.Setup P) (f : Real) (m ν : Nat) ↦ ec85815_3236_1_1636 P C f m ν (ec85815_3236_1_1408 P C f m ν)

omit hf hc in
theorem ec85815_3236_1_1703 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (C : OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.Setup P) (f : Real) (m ν : Nat), OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.InterpolationScale P f → @OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.Count P C f m ν → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec85815_3236_1_1003 P C f m ν) (Nat.mul (Nat.succ (nat_lit 12799)) ec85815_3236_1_842) Bool.false :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (C : OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.Setup P) (f : Real) (m ν : Nat) (hf : OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.InterpolationScale P f) (hc : @OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.Count P C f m ν) ↦ ec85815_3236_1_1008 P C f m ν ec85815_3236_1_842 Bool.false (nat_lit 12799) (ec85815_3236_1_1701 P C f m ν hf hc)

omit hf hc in
theorem ec85815_3236_1_1710 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (C : OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.Setup P) (f : Real) (m ν : Nat), @Eq.{1} Real (ec85815_3236_1_598 P f) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.add (ec85815_3236_1_436 P f) (ec85815_3236_1_288 P)) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec85815_3236_1_1003 P C f m ν) (Nat.add ec85815_3236_1_780 ec85815_3236_1_548) Bool.false :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (C : OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.Setup P) (f : Real) (m ν : Nat) ↦ ec85815_3236_1_1604 P C f m ν (ec85815_3236_1_1507 P C f m ν)

omit hf hc in
theorem ec85815_3236_1_1747 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (C : OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.Setup P) (f : Real) (m ν : Nat), @Eq.{1} Real (ec85815_3236_1_662 P f m ν) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.add (ec85815_3236_1_598 P f) (ec85815_3236_1_166 m ν)) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec85815_3236_1_1003 P C f m ν) (Nat.add ec85815_3236_1_748 ec85815_3236_1_545) Bool.false :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (C : OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.Setup P) (f : Real) (m ν : Nat) ↦ ec85815_3236_1_1682 P C f m ν (ec85815_3236_1_1519 P C f m ν)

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
theorem ec27420_2864_1_554 :
    ∀ (d : Nat) (x : Real) (t : OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 503944) d), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 503944) ec27420_2864_1_82 ec27420_2864_1_512 (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 503944) d) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 503944) d x t) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 503944) ec27420_2864_1_82 ec27420_2864_1_512) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg x) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.neg ec27420_2864_1_82 d) :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.atomM (nat_lit 503944) ec27420_2864_1_82 ec27420_2864_1_512

omit hy in
theorem ec27420_2864_1_555 :
    ∀ (d : Nat) (x : Real) (t : OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 1076) d), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 1076) ec27420_2864_1_74 ec27420_2864_1_513 (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 1076) d) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 1076) d x t) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 1076) ec27420_2864_1_74 ec27420_2864_1_513) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg x) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.neg ec27420_2864_1_74 d) :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.atomM (nat_lit 1076) ec27420_2864_1_74 ec27420_2864_1_513

omit hy in
theorem ec27420_2864_1_557 :
    ∀ (x : Real) (k n : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word ec27420_2864_1_552 (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg x) k → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word ec27420_2864_1_552 (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale n x)) (Nat.mul n k) :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.scaleM ec27420_2864_1_552

omit hy in
theorem ec27420_2864_1_559 :
    ∀ (x : Real) (k n : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word ec27420_2864_1_547 (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg x) k → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word ec27420_2864_1_547 (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale n x)) (Nat.mul n k) :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.scaleM ec27420_2864_1_547

omit hy in
theorem ec27420_2864_1_561 :
    ∀ (x : Real) (k n : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word ec27420_2864_1_552 x k → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word ec27420_2864_1_552 (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale n x) (Nat.mul n k) :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.scaleP ec27420_2864_1_552

omit hy in
theorem ec27420_2864_1_562 :
    ∀ (x : Real) (k n : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word ec27420_2864_1_547 x k → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word ec27420_2864_1_547 (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale n x) (Nat.mul n k) :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.scaleP ec27420_2864_1_547

omit hy in
theorem ec27420_2864_1_614 :
    ∀ (n : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word ec27420_2864_1_534 (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg ec27420_2864_1_62) ec27420_2864_1_207 → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word ec27420_2864_1_534 (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale n ec27420_2864_1_62)) (Nat.mul n ec27420_2864_1_207) :=
  ec27420_2864_1_540 ec27420_2864_1_62 ec27420_2864_1_207

end OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport
end
end
end


