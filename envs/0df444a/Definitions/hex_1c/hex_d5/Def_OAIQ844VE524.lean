-- Prove2me | Definitions.hex_1c.hex_d5.Def_OAIQ844VE524
-- name    : OAIQ844VE524
-- status  : Definition
-- author  : @dbenbenn
-- created : 2026-12-17T04:49:17.712751+00:00
-- url     : https://prove2.me/theorems/1cd589b6-116a-548e-9166-05555896b31f
-- title:
--   Definitions bundle OAIQ844VE524 of the split of OpenAI, Vojta's conjecture and strong Bombieri-Lang
-- statement:
--   A definitions bundle of the split of OpenAI's proof of `OAI.NumberTheory.EffectiveVojta.Solvers.solve_correct`, `OAI.NumberTheory.EffectiveVojta.Solvers.prescribed_correct` and `OAI.NumberTheory.EffectiveVojta.Solvers.coverage`, carved from OpenAI's openai/math development (OpenAI, *Vojta's conjecture and strong Bombieri-Lang*, OpenAI Math Release, December 11, 2026, result family 383, [github.com/openai/math](https://github.com/openai/math) at commit 0a7d702, Apache License 2.0) and ported to Lean 4.33.1 and Mathlib 0df444a. The declarations and their proofs are OpenAI's.
--
--   **Contents.** It holds 97 declarations of OpenAI's Lean: 1 definition and 96 theorems. The definitions and types are `OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.ec85815_5526_1_1142`.
--
--   **Sources.** They come from these modules of lean/OAI/NumberTheory, in whole or in part: [`EffectiveVojta_Obstruction_HermiteCost`](https://github.com/openai/math/blob/0a7d702ba75db81ba09de7600adeefcd637588c1/lean/OAI/NumberTheory/EffectiveVojta/Obstruction/HermiteCost.lean).
--
--   **Imports.** It imports the bundle `OAIQ844VE517` of this split.
--
--   **Imported by** (directly, in this split): the bundles `OAIQ844VE534`, `OAIQ844VE535` and `OAIQ844VE536`.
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
import Definitions.hex_6b.hex_d2.Def_OAIQ844VE517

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
@[reducible] noncomputable def ec85815_5526_1_1142 :
    Nat → Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.neg ec85815_5526_1_1139

omit hf hc in
theorem ec85815_5526_1_2031 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (C : OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.Setup P) (i : OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.Label P) (d : Nat) (x : Real) (t : OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 231127295876) d), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 231127295876) ec85815_5526_1_923 (ec85815_5526_1_2019 P C i) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 231127295876) d) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 231127295876) d x t) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 231127295876) ec85815_5526_1_923 (ec85815_5526_1_2019 P C i)) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg x) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.neg ec85815_5526_1_923 d) :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (C : OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.Setup P) (i : OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.Label P) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.atomM (nat_lit 231127295876) ec85815_5526_1_923 (ec85815_5526_1_2019 P C i)

omit hf hc in
theorem ec85815_5526_1_2032 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (C : OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.Setup P) (i : OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.Label P), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 231127295876) ec85815_5526_1_923 (ec85815_5526_1_2019 P C i) ec85815_5526_1_923 (ec85815_5526_1_2019 P C i) :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (C : OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.Setup P) (i : OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.Label P) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.full (nat_lit 231127295876) ec85815_5526_1_923 (ec85815_5526_1_2019 P C i)

omit hf hc in
theorem ec85815_5526_1_2033 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (C : OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.Setup P) (i : OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.Label P) (x : Real) (k n : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec85815_5526_1_2030 P C i) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg x) k → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec85815_5526_1_2030 P C i) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale n x)) (Nat.mul n k) :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (C : OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.Setup P) (i : OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.Label P) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.scaleM (ec85815_5526_1_2030 P C i)

omit hf hc in
theorem ec85815_5526_1_2034 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (C : OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.Setup P) (i : OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.Label P) (x y : Real) (k l : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec85815_5526_1_2030 P C i) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg x) k → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec85815_5526_1_2030 P C i) y l → @LE.le.{0} Real Real.instLE x y → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec85815_5526_1_2030 P C i) (Nat.add k l) Bool.false :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (C : OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.Setup P) (i : OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.Label P) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.ofLE (ec85815_5526_1_2030 P C i)

omit hf hc in
theorem ec85815_5526_1_2035 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (C : OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.Setup P) (i : OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.Label P) (k : Nat) (s : Bool) (n : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec85815_5526_1_2030 P C i) k s → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec85815_5526_1_2030 P C i) (Nat.mul (Nat.succ n) k) s :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (C : OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.Setup P) (i : OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.Label P) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.mul (ec85815_5526_1_2030 P C i)

omit hf hc in
theorem ec85815_5526_1_2036 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (C : OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.Setup P) (i : OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.Label P) (x : Real) (k n : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec85815_5526_1_2030 P C i) x k → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec85815_5526_1_2030 P C i) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale n x) (Nat.mul n k) :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (C : OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.Setup P) (i : OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.Label P) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.scaleP (ec85815_5526_1_2030 P C i)

omit hf hc in
theorem ec85815_5526_1_2037 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (C : OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.Setup P) (i : OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.Label P) (x y : Real) (k l : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec85815_5526_1_2030 P C i) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg x) k → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec85815_5526_1_2030 P C i) y l → @LT.lt.{0} Real Real.instLT x y → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec85815_5526_1_2030 P C i) (Nat.add k l) Bool.true :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (C : OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.Setup P) (i : OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.Label P) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.ofLT (ec85815_5526_1_2030 P C i)

omit hf hc in
theorem ec85815_5526_1_2038 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (C : OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.Setup P) (i : OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.Label P) (x y : Real) (k l : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec85815_5526_1_2030 P C i) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg x) k → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec85815_5526_1_2030 P C i) y l → @Eq.{1} Real x y → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec85815_5526_1_2030 P C i) (Nat.add k l) Bool.false :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (C : OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.Setup P) (i : OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.Label P) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.ofEq (ec85815_5526_1_2030 P C i)

omit hf hc in
theorem ec85815_5526_1_2039 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (C : OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.Setup P) (i : OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.Label P) (k l : Nat) (s t : Bool), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec85815_5526_1_2030 P C i) k s → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec85815_5526_1_2030 P C i) l t → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec85815_5526_1_2030 P C i) (Nat.add k l) (Bool.or s t) :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (C : OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.Setup P) (i : OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.Label P) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.sum (ec85815_5526_1_2030 P C i)

omit hf hc in
theorem ec85815_5526_1_2040 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (C : OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.Setup P) (i : OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.Label P) (x y : Real) (k l : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec85815_5526_1_2030 P C i) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg x) k → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec85815_5526_1_2030 P C i) y l → @Eq.{1} Real y x → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec85815_5526_1_2030 P C i) (Nat.add k l) Bool.false :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (C : OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.Setup P) (i : OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.Label P) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.ofEqRev (ec85815_5526_1_2030 P C i)

omit hf hc in
theorem ec85815_5526_1_2041 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (C : OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.Setup P) (i : OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.Label P) (x y : Real) (k l : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec85815_5526_1_2030 P C i) x k → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec85815_5526_1_2030 P C i) y l → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec85815_5526_1_2030 P C i) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.add x y) (Nat.add k l) :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (C : OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.Setup P) (i : OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.Label P) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.addP (ec85815_5526_1_2030 P C i)

omit hf hc in
theorem ec85815_5526_1_2042 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (C : OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.Setup P) (i : OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.Label P) (x y : Real) (k l : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec85815_5526_1_2030 P C i) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg x) k → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec85815_5526_1_2030 P C i) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg y) l → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec85815_5526_1_2030 P C i) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.add x y)) (Nat.add k l) :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (C : OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.Setup P) (i : OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.Label P) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.addM (ec85815_5526_1_2030 P C i)

omit hf hc in
theorem ec85815_5526_1_2044 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (C : OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.Setup P) (m ν d : Nat) (x : Real) (t : OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 2520173762854780928) d), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 2520173762854780928) ec85815_5526_1_954 (ec85815_5526_1_2023 P C m ν) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 2520173762854780928) d) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 2520173762854780928) d x t) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 2520173762854780928) ec85815_5526_1_954 (ec85815_5526_1_2023 P C m ν)) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg x) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.neg ec85815_5526_1_954 d) :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (C : OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.Setup P) (m ν : Nat) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.atomM (nat_lit 2520173762854780928) ec85815_5526_1_954 (ec85815_5526_1_2023 P C m ν)

omit hf hc in
theorem ec85815_5526_1_2045 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (C : OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.Setup P) (m ν d : Nat) (x : Real) (t : OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 2520173762854780928) d), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 2520173762854780928) ec85815_5526_1_954 (ec85815_5526_1_2023 P C m ν) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 2520173762854780928) d) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 2520173762854780928) d x t) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 2520173762854780928) ec85815_5526_1_954 (ec85815_5526_1_2023 P C m ν)) x (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.pos ec85815_5526_1_954 d) :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (C : OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.Setup P) (m ν : Nat) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.atomP (nat_lit 2520173762854780928) ec85815_5526_1_954 (ec85815_5526_1_2023 P C m ν)

omit hf hc in
theorem ec85815_5526_1_2046 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (C : OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.Setup P) (m ν d : Nat) (x : Real) (t : OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 2520173762854780928) d), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 2520173762854780928) ec85815_5526_1_954 (ec85815_5526_1_2023 P C m ν) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 2520173762854780928) d) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 2520173762854780928) d x t) → @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 2520173762854780928) ec85815_5526_1_954 (ec85815_5526_1_2023 P C m ν) d t :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (C : OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.Setup P) (m ν : Nat) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.tail (nat_lit 2520173762854780928) ec85815_5526_1_954 (ec85815_5526_1_2023 P C m ν)

omit hf hc in
theorem ec85815_5526_1_2048 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (C : OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.Setup P) (m ν : Nat), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 2520173762854780928) ec85815_5526_1_954 (ec85815_5526_1_2023 P C m ν) ec85815_5526_1_954 (ec85815_5526_1_2023 P C m ν) :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (C : OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.Setup P) (m ν : Nat) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.full (nat_lit 2520173762854780928) ec85815_5526_1_954 (ec85815_5526_1_2023 P C m ν)

omit hf hc in
theorem ec85815_5526_1_2049 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (C : OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.Setup P) (m ν : Nat) (x y : Real) (k l : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec85815_5526_1_2047 P C m ν) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg x) k → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec85815_5526_1_2047 P C m ν) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg y) l → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec85815_5526_1_2047 P C m ν) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.add x y)) (Nat.add k l) :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (C : OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.Setup P) (m ν : Nat) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.addM (ec85815_5526_1_2047 P C m ν)

omit hf hc in
theorem ec85815_5526_1_2050 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (C : OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.Setup P) (m ν : Nat) (x y : Real) (k l : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec85815_5526_1_2047 P C m ν) x k → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec85815_5526_1_2047 P C m ν) y l → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec85815_5526_1_2047 P C m ν) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.add x y) (Nat.add k l) :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (C : OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.Setup P) (m ν : Nat) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.addP (ec85815_5526_1_2047 P C m ν)

omit hf hc in
theorem ec85815_5526_1_2051 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (C : OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.Setup P) (m ν k l : Nat) (s t : Bool), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec85815_5526_1_2047 P C m ν) k s → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec85815_5526_1_2047 P C m ν) l t → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec85815_5526_1_2047 P C m ν) (Nat.add k l) (Bool.or s t) :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (C : OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.Setup P) (m ν : Nat) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.sum (ec85815_5526_1_2047 P C m ν)

omit hf hc in
theorem ec85815_5526_1_2052 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (C : OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.Setup P) (m ν : Nat) (x y : Real) (k l : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec85815_5526_1_2047 P C m ν) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg x) k → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec85815_5526_1_2047 P C m ν) y l → @Eq.{1} Real y x → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec85815_5526_1_2047 P C m ν) (Nat.add k l) Bool.false :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (C : OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.Setup P) (m ν : Nat) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.ofEqRev (ec85815_5526_1_2047 P C m ν)

omit hf hc in
theorem ec85815_5526_1_2053 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (C : OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.Setup P) (m ν : Nat) (x : Real) (k n : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec85815_5526_1_2047 P C m ν) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg x) k → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec85815_5526_1_2047 P C m ν) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale n x)) (Nat.mul n k) :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (C : OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.Setup P) (m ν : Nat) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.scaleM (ec85815_5526_1_2047 P C m ν)

omit hf hc in
theorem ec85815_5526_1_2054 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (C : OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.Setup P) (m ν : Nat) (x y : Real) (k l : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec85815_5526_1_2047 P C m ν) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg x) k → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec85815_5526_1_2047 P C m ν) y l → @LE.le.{0} Real Real.instLE x y → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec85815_5526_1_2047 P C m ν) (Nat.add k l) Bool.false :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (C : OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.Setup P) (m ν : Nat) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.ofLE (ec85815_5526_1_2047 P C m ν)

omit hf hc in
theorem ec85815_5526_1_2055 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (C : OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.Setup P) (m ν k : Nat) (s : Bool) (n : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec85815_5526_1_2047 P C m ν) k s → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec85815_5526_1_2047 P C m ν) (Nat.mul (Nat.succ n) k) s :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (C : OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.Setup P) (m ν : Nat) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.mul (ec85815_5526_1_2047 P C m ν)

omit hf hc in
theorem ec85815_5526_1_2056 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (C : OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.Setup P) (m ν : Nat) (x y : Real) (k l : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec85815_5526_1_2047 P C m ν) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg x) k → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec85815_5526_1_2047 P C m ν) y l → @Eq.{1} Real x y → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec85815_5526_1_2047 P C m ν) (Nat.add k l) Bool.false :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (C : OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.Setup P) (m ν : Nat) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.ofEq (ec85815_5526_1_2047 P C m ν)

omit hf hc in
theorem ec85815_5526_1_2057 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (C : OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.Setup P) (m ν : Nat) (x : Real) (k n : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec85815_5526_1_2047 P C m ν) x k → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec85815_5526_1_2047 P C m ν) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale n x) (Nat.mul n k) :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (C : OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.Setup P) (m ν : Nat) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.scaleP (ec85815_5526_1_2047 P C m ν)

omit hf hc in
theorem ec85815_5526_1_2058 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (C : OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.Setup P) (m ν : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec85815_5526_1_2047 P C m ν) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.zero) (@OfNat.ofNat.{0} Nat (nat_lit 0) (instOfNatNat (nat_lit 0))) :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (C : OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.Setup P) (m ν : Nat) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.zeroM (ec85815_5526_1_2047 P C m ν)

omit hf hc in
theorem ec85815_5526_1_2059 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (C : OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.Setup P) (m ν : Nat) (x y : Real) (k l : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec85815_5526_1_2047 P C m ν) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg x) k → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec85815_5526_1_2047 P C m ν) y l → @LT.lt.{0} Real Real.instLT x y → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec85815_5526_1_2047 P C m ν) (Nat.add k l) Bool.true :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (C : OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.Setup P) (m ν : Nat) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.ofLT (ec85815_5526_1_2047 P C m ν)

omit hf hc in
theorem ec85815_5526_1_2060 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (C : OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.Setup P) (m ν : Nat) (y : Real) (k l : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec85815_5526_1_2047 P C m ν) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.zero) k → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec85815_5526_1_2047 P C m ν) y l → @LT.lt.{0} Real Real.instLT OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.zero y → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec85815_5526_1_2047 P C m ν) (Nat.add k l) Bool.true :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (C : OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.Setup P) (m ν : Nat) ↦ ec85815_5526_1_2059 P C m ν OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.zero

omit hf hc in
theorem ec85815_5526_1_2110 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (C : OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.Setup P) (m ν : Nat), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 2520173762854780928) ec85815_5526_1_954 (ec85815_5526_1_2023 P C m ν) ec85815_5526_1_920 (ec85815_5526_1_2016 P C m ν) :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (C : OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.Setup P) (m ν : Nat) ↦ ec85815_5526_1_2046 P C m ν ec85815_5526_1_920 ec85815_5526_1_66 (ec85815_5526_1_2016 P C m ν) (ec85815_5526_1_2048 P C m ν)

omit hf hc in
theorem ec85815_5526_1_2120 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (C : OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.Setup P) (m ν : Nat), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 2520173762854780928) ec85815_5526_1_954 (ec85815_5526_1_2023 P C m ν) ec85815_5526_1_905 (ec85815_5526_1_2012 P C m ν) :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (C : OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.Setup P) (m ν : Nat) ↦ ec85815_5526_1_2046 P C m ν ec85815_5526_1_905 ec85815_5526_1_70 (ec85815_5526_1_2012 P C m ν) (ec85815_5526_1_2110 P C m ν)

omit hf hc in
theorem ec85815_5526_1_2126 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (C : OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.Setup P) (m ν : Nat), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 2520173762854780928) ec85815_5526_1_954 (ec85815_5526_1_2023 P C m ν) ec85815_5526_1_891 (ec85815_5526_1_2009 P C m ν) :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (C : OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.Setup P) (m ν : Nat) ↦ ec85815_5526_1_2046 P C m ν ec85815_5526_1_891 ec85815_5526_1_71 (ec85815_5526_1_2009 P C m ν) (ec85815_5526_1_2120 P C m ν)

omit hf hc in
theorem ec85815_5526_1_2166 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (C : OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.Setup P) (m ν : Nat), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 2520173762854780928) ec85815_5526_1_954 (ec85815_5526_1_2023 P C m ν) ec85815_5526_1_864 (ec85815_5526_1_2003 P C m ν) :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (C : OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.Setup P) (m ν : Nat) ↦ ec85815_5526_1_2046 P C m ν ec85815_5526_1_864 ec85815_5526_1_65 (ec85815_5526_1_2003 P C m ν) (ec85815_5526_1_2126 P C m ν)

omit hf hc in
theorem ec85815_5526_1_2167 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (C : OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.Setup P) (m ν : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 2520173762854780928) ec85815_5526_1_954 (ec85815_5526_1_2023 P C m ν)) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg ec85815_5526_1_65) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.neg ec85815_5526_1_954 ec85815_5526_1_864) :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (C : OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.Setup P) (m ν : Nat) ↦ ec85815_5526_1_2044 P C m ν ec85815_5526_1_864 ec85815_5526_1_65 (ec85815_5526_1_2003 P C m ν) (ec85815_5526_1_2126 P C m ν)

omit hf hc in
theorem ec85815_5526_1_2168 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (C : OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.Setup P) (m ν : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 2520173762854780928) ec85815_5526_1_954 (ec85815_5526_1_2023 P C m ν)) ec85815_5526_1_65 (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.pos ec85815_5526_1_954 ec85815_5526_1_864) :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (C : OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.Setup P) (m ν : Nat) ↦ ec85815_5526_1_2045 P C m ν ec85815_5526_1_864 ec85815_5526_1_65 (ec85815_5526_1_2003 P C m ν) (ec85815_5526_1_2126 P C m ν)

omit hf hc in
theorem ec85815_5526_1_2212 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (C : OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.Setup P) (m ν : Nat), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 2520173762854780928) ec85815_5526_1_954 (ec85815_5526_1_2023 P C m ν) ec85815_5526_1_837 (ec85815_5526_1_1995 P C m ν) :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (C : OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.Setup P) (m ν : Nat) ↦ ec85815_5526_1_2046 P C m ν ec85815_5526_1_837 (ec85815_5526_1_565 P C) (ec85815_5526_1_1995 P C m ν) (ec85815_5526_1_2166 P C m ν)

omit hf hc in
theorem ec85815_5526_1_2213 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (C : OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.Setup P) (m ν : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 2520173762854780928) ec85815_5526_1_954 (ec85815_5526_1_2023 P C m ν)) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg (ec85815_5526_1_565 P C)) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.neg ec85815_5526_1_954 ec85815_5526_1_837) :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (C : OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.Setup P) (m ν : Nat) ↦ ec85815_5526_1_2044 P C m ν ec85815_5526_1_837 (ec85815_5526_1_565 P C) (ec85815_5526_1_1995 P C m ν) (ec85815_5526_1_2166 P C m ν)

omit hf hc in
theorem ec85815_5526_1_2256 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (C : OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.Setup P) (m ν : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 2520173762854780928) ec85815_5526_1_954 (ec85815_5526_1_2023 P C m ν)) (ec85815_5526_1_430 m ν) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.pos ec85815_5526_1_954 ec85815_5526_1_824) :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (C : OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.Setup P) (m ν : Nat) ↦ ec85815_5526_1_2045 P C m ν ec85815_5526_1_824 (ec85815_5526_1_430 m ν) (ec85815_5526_1_1976 P C m ν) (ec85815_5526_1_2212 P C m ν)

omit hf hc in
theorem ec85815_5526_1_2257 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (C : OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.Setup P) (m ν : Nat), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 2520173762854780928) ec85815_5526_1_954 (ec85815_5526_1_2023 P C m ν) ec85815_5526_1_824 (ec85815_5526_1_1976 P C m ν) :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (C : OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.Setup P) (m ν : Nat) ↦ ec85815_5526_1_2046 P C m ν ec85815_5526_1_824 (ec85815_5526_1_430 m ν) (ec85815_5526_1_1976 P C m ν) (ec85815_5526_1_2212 P C m ν)

omit hf hc in
theorem ec85815_5526_1_2304 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (C : OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.Setup P) (m ν : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 2520173762854780928) ec85815_5526_1_954 (ec85815_5526_1_2023 P C m ν)) (ec85815_5526_1_152 P) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.pos ec85815_5526_1_954 ec85815_5526_1_793) :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (C : OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.Setup P) (m ν : Nat) ↦ ec85815_5526_1_2045 P C m ν ec85815_5526_1_793 (ec85815_5526_1_152 P) (ec85815_5526_1_1954 P C m ν) (ec85815_5526_1_2257 P C m ν)

omit hf hc in
theorem ec85815_5526_1_2305 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (C : OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.Setup P) (m ν : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 2520173762854780928) ec85815_5526_1_954 (ec85815_5526_1_2023 P C m ν)) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg (ec85815_5526_1_152 P)) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.neg ec85815_5526_1_954 ec85815_5526_1_793) :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (C : OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.Setup P) (m ν : Nat) ↦ ec85815_5526_1_2044 P C m ν ec85815_5526_1_793 (ec85815_5526_1_152 P) (ec85815_5526_1_1954 P C m ν) (ec85815_5526_1_2257 P C m ν)

omit hf hc in
theorem ec85815_5526_1_2306 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (C : OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.Setup P) (m ν : Nat), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 2520173762854780928) ec85815_5526_1_954 (ec85815_5526_1_2023 P C m ν) ec85815_5526_1_793 (ec85815_5526_1_1954 P C m ν) :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (C : OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.Setup P) (m ν : Nat) ↦ ec85815_5526_1_2046 P C m ν ec85815_5526_1_793 (ec85815_5526_1_152 P) (ec85815_5526_1_1954 P C m ν) (ec85815_5526_1_2257 P C m ν)

omit hf hc in
theorem ec85815_5526_1_2373 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (C : OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.Setup P) (m ν : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 2520173762854780928) ec85815_5526_1_954 (ec85815_5526_1_2023 P C m ν)) ec85815_5526_1_594 (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.pos ec85815_5526_1_954 ec85815_5526_1_768) :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (C : OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.Setup P) (m ν : Nat) ↦ ec85815_5526_1_2045 P C m ν ec85815_5526_1_768 ec85815_5526_1_594 (ec85815_5526_1_1941 P C m ν) (ec85815_5526_1_2306 P C m ν)

omit hf hc in
theorem ec85815_5526_1_2374 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (C : OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.Setup P) (m ν : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 2520173762854780928) ec85815_5526_1_954 (ec85815_5526_1_2023 P C m ν)) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg ec85815_5526_1_594) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.neg ec85815_5526_1_954 ec85815_5526_1_768) :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (C : OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.Setup P) (m ν : Nat) ↦ ec85815_5526_1_2044 P C m ν ec85815_5526_1_768 ec85815_5526_1_594 (ec85815_5526_1_1941 P C m ν) (ec85815_5526_1_2306 P C m ν)

omit hf hc in
theorem ec85815_5526_1_2375 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (C : OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.Setup P) (m ν : Nat), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 2520173762854780928) ec85815_5526_1_954 (ec85815_5526_1_2023 P C m ν) ec85815_5526_1_768 (ec85815_5526_1_1941 P C m ν) :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (C : OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.Setup P) (m ν : Nat) ↦ ec85815_5526_1_2046 P C m ν ec85815_5526_1_768 ec85815_5526_1_594 (ec85815_5526_1_1941 P C m ν) (ec85815_5526_1_2306 P C m ν)

omit hf hc in
theorem ec85815_5526_1_2430 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (C : OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.Setup P) (m ν : Nat), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 2520173762854780928) ec85815_5526_1_954 (ec85815_5526_1_2023 P C m ν) ec85815_5526_1_735 (ec85815_5526_1_1918 P C m ν) :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (C : OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.Setup P) (m ν : Nat) ↦ ec85815_5526_1_2046 P C m ν ec85815_5526_1_735 (ec85815_5526_1_633 P) (ec85815_5526_1_1918 P C m ν) (ec85815_5526_1_2375 P C m ν)

omit hf hc in
theorem ec85815_5526_1_2431 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (C : OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.Setup P) (m ν : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 2520173762854780928) ec85815_5526_1_954 (ec85815_5526_1_2023 P C m ν)) (ec85815_5526_1_633 P) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.pos ec85815_5526_1_954 ec85815_5526_1_735) :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (C : OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.Setup P) (m ν : Nat) ↦ ec85815_5526_1_2045 P C m ν ec85815_5526_1_735 (ec85815_5526_1_633 P) (ec85815_5526_1_1918 P C m ν) (ec85815_5526_1_2375 P C m ν)

omit hf hc in
theorem ec85815_5526_1_2432 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (C : OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.Setup P) (m ν : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 2520173762854780928) ec85815_5526_1_954 (ec85815_5526_1_2023 P C m ν)) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg (ec85815_5526_1_633 P)) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.neg ec85815_5526_1_954 ec85815_5526_1_735) :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (C : OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.Setup P) (m ν : Nat) ↦ ec85815_5526_1_2044 P C m ν ec85815_5526_1_735 (ec85815_5526_1_633 P) (ec85815_5526_1_1918 P C m ν) (ec85815_5526_1_2375 P C m ν)

omit hf hc in
theorem ec85815_5526_1_2476 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (C : OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.Setup P) (m ν : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 2520173762854780928) ec85815_5526_1_954 (ec85815_5526_1_2023 P C m ν)) (ec85815_5526_1_78 P) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.pos ec85815_5526_1_954 ec85815_5526_1_724) :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (C : OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.Setup P) (m ν : Nat) ↦ ec85815_5526_1_2045 P C m ν ec85815_5526_1_724 (ec85815_5526_1_78 P) (ec85815_5526_1_1912 P C m ν) (ec85815_5526_1_2430 P C m ν)

omit hf hc in
theorem ec85815_5526_1_2477 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (C : OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.Setup P) (m ν : Nat), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 2520173762854780928) ec85815_5526_1_954 (ec85815_5526_1_2023 P C m ν) ec85815_5526_1_724 (ec85815_5526_1_1912 P C m ν) :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (C : OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.Setup P) (m ν : Nat) ↦ ec85815_5526_1_2046 P C m ν ec85815_5526_1_724 (ec85815_5526_1_78 P) (ec85815_5526_1_1912 P C m ν) (ec85815_5526_1_2430 P C m ν)

omit hf hc in
theorem ec85815_5526_1_2518 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (C : OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.Setup P) (m ν : Nat), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 2520173762854780928) ec85815_5526_1_954 (ec85815_5526_1_2023 P C m ν) ec85815_5526_1_702 (ec85815_5526_1_1898 P C m ν) :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (C : OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.Setup P) (m ν : Nat) ↦ ec85815_5526_1_2046 P C m ν ec85815_5526_1_702 (ec85815_5526_1_691 P) (ec85815_5526_1_1898 P C m ν) (ec85815_5526_1_2477 P C m ν)

omit hf hc in
theorem ec85815_5526_1_2520 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (C : OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.Setup P) (m ν : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 2520173762854780928) ec85815_5526_1_954 (ec85815_5526_1_2023 P C m ν)) (ec85815_5526_1_691 P) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.pos ec85815_5526_1_954 ec85815_5526_1_702) :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (C : OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.Setup P) (m ν : Nat) ↦ ec85815_5526_1_2045 P C m ν ec85815_5526_1_702 (ec85815_5526_1_691 P) (ec85815_5526_1_1898 P C m ν) (ec85815_5526_1_2477 P C m ν)

omit hf hc in
theorem ec85815_5526_1_2550 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (C : OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.Setup P) (m ν : Nat), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 2520173762854780928) ec85815_5526_1_954 (ec85815_5526_1_2023 P C m ν) ec85815_5526_1_673 (ec85815_5526_1_1886 P C m ν) :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (C : OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.Setup P) (m ν : Nat) ↦ ec85815_5526_1_2046 P C m ν ec85815_5526_1_673 (ec85815_5526_1_576 P C) (ec85815_5526_1_1886 P C m ν) (ec85815_5526_1_2518 P C m ν)

omit hf hc in
theorem ec85815_5526_1_2551 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (C : OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.Setup P) (m ν : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 2520173762854780928) ec85815_5526_1_954 (ec85815_5526_1_2023 P C m ν)) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg (ec85815_5526_1_576 P C)) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.neg ec85815_5526_1_954 ec85815_5526_1_673) :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (C : OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.Setup P) (m ν : Nat) ↦ ec85815_5526_1_2044 P C m ν ec85815_5526_1_673 (ec85815_5526_1_576 P C) (ec85815_5526_1_1886 P C m ν) (ec85815_5526_1_2518 P C m ν)

omit hf hc in
theorem ec85815_5526_1_2552 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (C : OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.Setup P) (m ν : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 2520173762854780928) ec85815_5526_1_954 (ec85815_5526_1_2023 P C m ν)) (ec85815_5526_1_576 P C) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.pos ec85815_5526_1_954 ec85815_5526_1_673) :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (C : OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.Setup P) (m ν : Nat) ↦ ec85815_5526_1_2045 P C m ν ec85815_5526_1_673 (ec85815_5526_1_576 P C) (ec85815_5526_1_1886 P C m ν) (ec85815_5526_1_2518 P C m ν)

omit hf hc in
theorem ec85815_5526_1_2583 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (C : OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.Setup P) (m ν : Nat), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 2520173762854780928) ec85815_5526_1_954 (ec85815_5526_1_2023 P C m ν) ec85815_5526_1_642 (ec85815_5526_1_1879 P C m ν) :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (C : OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.Setup P) (m ν : Nat) ↦ ec85815_5526_1_2046 P C m ν ec85815_5526_1_642 (ec85815_5526_1_472 m ν) (ec85815_5526_1_1879 P C m ν) (ec85815_5526_1_2550 P C m ν)

omit hf hc in
theorem ec85815_5526_1_2584 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (C : OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.Setup P) (m ν : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 2520173762854780928) ec85815_5526_1_954 (ec85815_5526_1_2023 P C m ν)) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg (ec85815_5526_1_472 m ν)) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.neg ec85815_5526_1_954 ec85815_5526_1_642) :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (C : OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.Setup P) (m ν : Nat) ↦ ec85815_5526_1_2044 P C m ν ec85815_5526_1_642 (ec85815_5526_1_472 m ν) (ec85815_5526_1_1879 P C m ν) (ec85815_5526_1_2550 P C m ν)

omit hf hc in
theorem ec85815_5526_1_2614 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (C : OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.Setup P) (m ν : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 2520173762854780928) ec85815_5526_1_954 (ec85815_5526_1_2023 P C m ν)) (ec85815_5526_1_133 ν) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.pos ec85815_5526_1_954 ec85815_5526_1_619) :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (C : OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.Setup P) (m ν : Nat) ↦ ec85815_5526_1_2045 P C m ν ec85815_5526_1_619 (ec85815_5526_1_133 ν) (ec85815_5526_1_1867 P C m ν) (ec85815_5526_1_2583 P C m ν)

omit hf hc in
theorem ec85815_5526_1_2616 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (C : OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.Setup P) (m ν : Nat), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 2520173762854780928) ec85815_5526_1_954 (ec85815_5526_1_2023 P C m ν) ec85815_5526_1_619 (ec85815_5526_1_1867 P C m ν) :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (C : OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.Setup P) (m ν : Nat) ↦ ec85815_5526_1_2046 P C m ν ec85815_5526_1_619 (ec85815_5526_1_133 ν) (ec85815_5526_1_1867 P C m ν) (ec85815_5526_1_2583 P C m ν)

omit hf hc in
theorem ec85815_5526_1_2634 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (C : OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.Setup P) (m ν : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 2520173762854780928) ec85815_5526_1_954 (ec85815_5526_1_2023 P C m ν)) (ec85815_5526_1_129 m) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.pos ec85815_5526_1_954 ec85815_5526_1_589) :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (C : OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.Setup P) (m ν : Nat) ↦ ec85815_5526_1_2045 P C m ν ec85815_5526_1_589 (ec85815_5526_1_129 m) (ec85815_5526_1_1860 P C m ν) (ec85815_5526_1_2616 P C m ν)

omit hf hc in
theorem ec85815_5526_1_2635 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (C : OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.Setup P) (m ν : Nat), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 2520173762854780928) ec85815_5526_1_954 (ec85815_5526_1_2023 P C m ν) ec85815_5526_1_589 (ec85815_5526_1_1860 P C m ν) :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (C : OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.Setup P) (m ν : Nat) ↦ ec85815_5526_1_2046 P C m ν ec85815_5526_1_589 (ec85815_5526_1_129 m) (ec85815_5526_1_1860 P C m ν) (ec85815_5526_1_2616 P C m ν)

omit hf hc in
theorem ec85815_5526_1_2660 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (C : OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.Setup P) (m ν : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 2520173762854780928) ec85815_5526_1_954 (ec85815_5526_1_2023 P C m ν)) (ec85815_5526_1_189 P C) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.pos ec85815_5526_1_954 ec85815_5526_1_564) :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (C : OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.Setup P) (m ν : Nat) ↦ ec85815_5526_1_2045 P C m ν ec85815_5526_1_564 (ec85815_5526_1_189 P C) (ec85815_5526_1_1848 P C m ν) (ec85815_5526_1_2635 P C m ν)

omit hf hc in
theorem ec85815_5526_1_2662 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (C : OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.Setup P) (m ν : Nat), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 2520173762854780928) ec85815_5526_1_954 (ec85815_5526_1_2023 P C m ν) ec85815_5526_1_564 (ec85815_5526_1_1848 P C m ν) :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (C : OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.Setup P) (m ν : Nat) ↦ ec85815_5526_1_2046 P C m ν ec85815_5526_1_564 (ec85815_5526_1_189 P C) (ec85815_5526_1_1848 P C m ν) (ec85815_5526_1_2635 P C m ν)

omit hf hc in
theorem ec85815_5526_1_2685 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (C : OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.Setup P) (m ν : Nat), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 2520173762854780928) ec85815_5526_1_954 (ec85815_5526_1_2023 P C m ν) ec85815_5526_1_549 (ec85815_5526_1_1820 P C m ν) :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (C : OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.Setup P) (m ν : Nat) ↦ ec85815_5526_1_2046 P C m ν ec85815_5526_1_549 (ec85815_5526_1_783 P) (ec85815_5526_1_1820 P C m ν) (ec85815_5526_1_2662 P C m ν)

omit hf hc in
theorem ec85815_5526_1_2707 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (C : OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.Setup P) (m ν : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 2520173762854780928) ec85815_5526_1_954 (ec85815_5526_1_2023 P C m ν)) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg (ec85815_5526_1_937 P C)) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.neg ec85815_5526_1_954 ec85815_5526_1_525) :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (C : OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.Setup P) (m ν : Nat) ↦ ec85815_5526_1_2044 P C m ν ec85815_5526_1_525 (ec85815_5526_1_937 P C) (ec85815_5526_1_1786 P C m ν) (ec85815_5526_1_2685 P C m ν)

omit hf hc in
theorem ec85815_5526_1_2708 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (C : OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.Setup P) (m ν : Nat), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 2520173762854780928) ec85815_5526_1_954 (ec85815_5526_1_2023 P C m ν) ec85815_5526_1_525 (ec85815_5526_1_1786 P C m ν) :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (C : OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.Setup P) (m ν : Nat) ↦ ec85815_5526_1_2046 P C m ν ec85815_5526_1_525 (ec85815_5526_1_937 P C) (ec85815_5526_1_1786 P C m ν) (ec85815_5526_1_2685 P C m ν)

omit hf hc in
theorem ec85815_5526_1_2732 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (C : OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.Setup P) (m ν : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 2520173762854780928) ec85815_5526_1_954 (ec85815_5526_1_2023 P C m ν)) (ec85815_5526_1_606 P) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.pos ec85815_5526_1_954 ec85815_5526_1_500) :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (C : OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.Setup P) (m ν : Nat) ↦ ec85815_5526_1_2045 P C m ν ec85815_5526_1_500 (ec85815_5526_1_606 P) (ec85815_5526_1_1749 P C m ν) (ec85815_5526_1_2708 P C m ν)

omit hf hc in
theorem ec85815_5526_1_2733 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (C : OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.Setup P) (m ν : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 2520173762854780928) ec85815_5526_1_954 (ec85815_5526_1_2023 P C m ν)) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg (ec85815_5526_1_606 P)) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.neg ec85815_5526_1_954 ec85815_5526_1_500) :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (C : OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.Setup P) (m ν : Nat) ↦ ec85815_5526_1_2044 P C m ν ec85815_5526_1_500 (ec85815_5526_1_606 P) (ec85815_5526_1_1749 P C m ν) (ec85815_5526_1_2708 P C m ν)

omit hf hc in
theorem ec85815_5526_1_2734 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (C : OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.Setup P) (m ν : Nat), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 2520173762854780928) ec85815_5526_1_954 (ec85815_5526_1_2023 P C m ν) ec85815_5526_1_500 (ec85815_5526_1_1749 P C m ν) :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (C : OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.Setup P) (m ν : Nat) ↦ ec85815_5526_1_2046 P C m ν ec85815_5526_1_500 (ec85815_5526_1_606 P) (ec85815_5526_1_1749 P C m ν) (ec85815_5526_1_2708 P C m ν)

omit hf hc in
theorem ec85815_5526_1_2758 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (C : OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.Setup P) (m ν : Nat), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 2520173762854780928) ec85815_5526_1_954 (ec85815_5526_1_2023 P C m ν) ec85815_5526_1_468 (ec85815_5526_1_1691 P C m ν) :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (C : OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.Setup P) (m ν : Nat) ↦ ec85815_5526_1_2046 P C m ν ec85815_5526_1_468 (ec85815_5526_1_635 P) (ec85815_5526_1_1691 P C m ν) (ec85815_5526_1_2734 P C m ν)

omit hf hc in
theorem ec85815_5526_1_2759 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (C : OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.Setup P) (m ν : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 2520173762854780928) ec85815_5526_1_954 (ec85815_5526_1_2023 P C m ν)) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg (ec85815_5526_1_635 P)) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.neg ec85815_5526_1_954 ec85815_5526_1_468) :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (C : OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.Setup P) (m ν : Nat) ↦ ec85815_5526_1_2044 P C m ν ec85815_5526_1_468 (ec85815_5526_1_635 P) (ec85815_5526_1_1691 P C m ν) (ec85815_5526_1_2734 P C m ν)

omit hf hc in
theorem ec85815_5526_1_2760 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (C : OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.Setup P) (m ν : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 2520173762854780928) ec85815_5526_1_954 (ec85815_5526_1_2023 P C m ν)) (ec85815_5526_1_635 P) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.pos ec85815_5526_1_954 ec85815_5526_1_468) :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (C : OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.Setup P) (m ν : Nat) ↦ ec85815_5526_1_2045 P C m ν ec85815_5526_1_468 (ec85815_5526_1_635 P) (ec85815_5526_1_1691 P C m ν) (ec85815_5526_1_2734 P C m ν)

omit hf hc in
theorem ec85815_5526_1_2780 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (C : OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.Setup P) (m ν : Nat), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 2520173762854780928) ec85815_5526_1_954 (ec85815_5526_1_2023 P C m ν) ec85815_5526_1_432 (ec85815_5526_1_1647 P C m ν) :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (C : OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.Setup P) (m ν : Nat) ↦ ec85815_5526_1_2046 P C m ν ec85815_5526_1_432 (ec85815_5526_1_103 P) (ec85815_5526_1_1647 P C m ν) (ec85815_5526_1_2758 P C m ν)

omit hf hc in
theorem ec85815_5526_1_2781 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (C : OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.Setup P) (m ν : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 2520173762854780928) ec85815_5526_1_954 (ec85815_5526_1_2023 P C m ν)) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg (ec85815_5526_1_103 P)) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.neg ec85815_5526_1_954 ec85815_5526_1_432) :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (C : OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.Setup P) (m ν : Nat) ↦ ec85815_5526_1_2044 P C m ν ec85815_5526_1_432 (ec85815_5526_1_103 P) (ec85815_5526_1_1647 P C m ν) (ec85815_5526_1_2758 P C m ν)

omit hf hc in
theorem ec85815_5526_1_2782 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (C : OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.Setup P) (m ν : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 2520173762854780928) ec85815_5526_1_954 (ec85815_5526_1_2023 P C m ν)) (ec85815_5526_1_103 P) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.pos ec85815_5526_1_954 ec85815_5526_1_432) :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (C : OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.Setup P) (m ν : Nat) ↦ ec85815_5526_1_2045 P C m ν ec85815_5526_1_432 (ec85815_5526_1_103 P) (ec85815_5526_1_1647 P C m ν) (ec85815_5526_1_2758 P C m ν)

omit hf hc in
theorem ec85815_5526_1_2802 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (C : OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.Setup P) (m ν : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 2520173762854780928) ec85815_5526_1_954 (ec85815_5526_1_2023 P C m ν)) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg (ec85815_5526_1_529 P)) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.neg ec85815_5526_1_954 ec85815_5526_1_391) :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (C : OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.Setup P) (m ν : Nat) ↦ ec85815_5526_1_2044 P C m ν ec85815_5526_1_391 (ec85815_5526_1_529 P) (ec85815_5526_1_1566 P C m ν) (ec85815_5526_1_2780 P C m ν)

omit hf hc in
theorem ec85815_5526_1_2803 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (C : OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.Setup P) (m ν : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 2520173762854780928) ec85815_5526_1_954 (ec85815_5526_1_2023 P C m ν)) (ec85815_5526_1_529 P) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.pos ec85815_5526_1_954 ec85815_5526_1_391) :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (C : OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.Setup P) (m ν : Nat) ↦ ec85815_5526_1_2045 P C m ν ec85815_5526_1_391 (ec85815_5526_1_529 P) (ec85815_5526_1_1566 P C m ν) (ec85815_5526_1_2780 P C m ν)

omit hf hc in
theorem ec85815_5526_1_2804 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (C : OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.Setup P) (m ν : Nat), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 2520173762854780928) ec85815_5526_1_954 (ec85815_5526_1_2023 P C m ν) ec85815_5526_1_391 (ec85815_5526_1_1566 P C m ν) :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (C : OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.Setup P) (m ν : Nat) ↦ ec85815_5526_1_2046 P C m ν ec85815_5526_1_391 (ec85815_5526_1_529 P) (ec85815_5526_1_1566 P C m ν) (ec85815_5526_1_2780 P C m ν)

omit hf hc in
theorem ec85815_5526_1_2823 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (C : OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.Setup P) (m ν : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 2520173762854780928) ec85815_5526_1_954 (ec85815_5526_1_2023 P C m ν)) (ec85815_5526_1_467 m ν) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.pos ec85815_5526_1_954 ec85815_5526_1_344) :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (C : OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.Setup P) (m ν : Nat) ↦ ec85815_5526_1_2045 P C m ν ec85815_5526_1_344 (ec85815_5526_1_467 m ν) (ec85815_5526_1_1503 P C) (ec85815_5526_1_2804 P C m ν)

omit hf hc in
theorem ec85815_5526_1_2824 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (C : OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.Setup P) (m ν : Nat), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 2520173762854780928) ec85815_5526_1_954 (ec85815_5526_1_2023 P C m ν) ec85815_5526_1_344 (ec85815_5526_1_1503 P C) :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (C : OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.Setup P) (m ν : Nat) ↦ ec85815_5526_1_2046 P C m ν ec85815_5526_1_344 (ec85815_5526_1_467 m ν) (ec85815_5526_1_1503 P C) (ec85815_5526_1_2804 P C m ν)

omit hf hc in
theorem ec85815_5526_1_2825 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (C : OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.Setup P) (m ν : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 2520173762854780928) ec85815_5526_1_954 (ec85815_5526_1_2023 P C m ν)) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg (ec85815_5526_1_467 m ν)) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.neg ec85815_5526_1_954 ec85815_5526_1_344) :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (C : OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.Setup P) (m ν : Nat) ↦ ec85815_5526_1_2044 P C m ν ec85815_5526_1_344 (ec85815_5526_1_467 m ν) (ec85815_5526_1_1503 P C) (ec85815_5526_1_2804 P C m ν)

omit hf hc in
theorem ec85815_5526_1_2848 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (C : OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.Setup P) (m ν : Nat), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 2520173762854780928) ec85815_5526_1_954 (ec85815_5526_1_2023 P C m ν) ec85815_5526_1_254 (ec85815_5526_1_1163 P) :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (C : OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.Setup P) (m ν : Nat) ↦ ec85815_5526_1_2046 P C m ν ec85815_5526_1_254 (ec85815_5526_1_914 P C) (ec85815_5526_1_1163 P) (ec85815_5526_1_2824 P C m ν)

omit hf hc in
theorem ec85815_5526_1_2849 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (C : OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.Setup P) (m ν : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 2520173762854780928) ec85815_5526_1_954 (ec85815_5526_1_2023 P C m ν)) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg (ec85815_5526_1_914 P C)) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.neg ec85815_5526_1_954 ec85815_5526_1_254) :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (C : OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.Setup P) (m ν : Nat) ↦ ec85815_5526_1_2044 P C m ν ec85815_5526_1_254 (ec85815_5526_1_914 P C) (ec85815_5526_1_1163 P) (ec85815_5526_1_2824 P C m ν)

omit hf hc in
theorem ec85815_5526_1_2850 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (C : OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.Setup P) (m ν : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 2520173762854780928) ec85815_5526_1_954 (ec85815_5526_1_2023 P C m ν)) (ec85815_5526_1_914 P C) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.pos ec85815_5526_1_954 ec85815_5526_1_254) :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (C : OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.Setup P) (m ν : Nat) ↦ ec85815_5526_1_2045 P C m ν ec85815_5526_1_254 (ec85815_5526_1_914 P C) (ec85815_5526_1_1163 P) (ec85815_5526_1_2824 P C m ν)

omit hf hc in
theorem ec85815_5526_1_2867 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (C : OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.Setup P) (m ν : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 2520173762854780928) ec85815_5526_1_954 (ec85815_5526_1_2023 P C m ν)) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg (OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters.X P)) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.neg ec85815_5526_1_954 ec85815_5526_1_172) :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (C : OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.Setup P) (m ν : Nat) ↦ ec85815_5526_1_2044 P C m ν ec85815_5526_1_172 (OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters.X P) (ec85815_5526_1_1074 P) (ec85815_5526_1_2848 P C m ν)

omit hf hc in
theorem ec85815_5526_1_2868 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (C : OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.Setup P) (m ν : Nat), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 2520173762854780928) ec85815_5526_1_954 (ec85815_5526_1_2023 P C m ν) ec85815_5526_1_172 (ec85815_5526_1_1074 P) :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (C : OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.Setup P) (m ν : Nat) ↦ ec85815_5526_1_2046 P C m ν ec85815_5526_1_172 (OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters.X P) (ec85815_5526_1_1074 P) (ec85815_5526_1_2848 P C m ν)

omit hf hc in
theorem ec85815_5526_1_2869 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (C : OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.Setup P) (m ν : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 2520173762854780928) ec85815_5526_1_954 (ec85815_5526_1_2023 P C m ν)) (OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters.X P) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.pos ec85815_5526_1_954 ec85815_5526_1_172) :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (C : OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.Setup P) (m ν : Nat) ↦ ec85815_5526_1_2045 P C m ν ec85815_5526_1_172 (OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters.X P) (ec85815_5526_1_1074 P) (ec85815_5526_1_2848 P C m ν)

omit hf hc in
theorem ec85815_5526_1_2888 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (C : OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.Setup P) (m ν : Nat), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 2520173762854780928) ec85815_5526_1_954 (ec85815_5526_1_2023 P C m ν) ec85815_5526_1_114 ec85815_5526_1_725 :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (C : OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.Setup P) (m ν : Nat) ↦ ec85815_5526_1_2046 P C m ν ec85815_5526_1_114 (ec85815_5526_1_511 P) ec85815_5526_1_725 (ec85815_5526_1_2868 P C m ν)

omit hf hc in
theorem ec85815_5526_1_2889 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (C : OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.Setup P) (m ν : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 2520173762854780928) ec85815_5526_1_954 (ec85815_5526_1_2023 P C m ν)) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg (ec85815_5526_1_511 P)) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.neg ec85815_5526_1_954 ec85815_5526_1_114) :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (C : OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.Setup P) (m ν : Nat) ↦ ec85815_5526_1_2044 P C m ν ec85815_5526_1_114 (ec85815_5526_1_511 P) ec85815_5526_1_725 (ec85815_5526_1_2868 P C m ν)

omit hf hc in
theorem ec85815_5526_1_2904 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (C : OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.Setup P) (m ν : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 2520173762854780928) ec85815_5526_1_954 (ec85815_5526_1_2023 P C m ν)) ec85815_5526_1_519 (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.pos ec85815_5526_1_954 ec85815_5526_1_26) :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (C : OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.Setup P) (m ν : Nat) ↦ ec85815_5526_1_2045 P C m ν ec85815_5526_1_26 ec85815_5526_1_519 ec85815_5526_1_324 (ec85815_5526_1_2888 P C m ν)

omit hf hc in
theorem ec85815_5526_1_2905 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (C : OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.Setup P) (m ν : Nat), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 2520173762854780928) ec85815_5526_1_954 (ec85815_5526_1_2023 P C m ν) ec85815_5526_1_26 ec85815_5526_1_324 :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (C : OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.Setup P) (m ν : Nat) ↦ ec85815_5526_1_2046 P C m ν ec85815_5526_1_26 ec85815_5526_1_519 ec85815_5526_1_324 (ec85815_5526_1_2888 P C m ν)

omit hf hc in
theorem ec85815_5526_1_2906 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (C : OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.Setup P) (m ν : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 2520173762854780928) ec85815_5526_1_954 (ec85815_5526_1_2023 P C m ν)) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg ec85815_5526_1_519) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.neg ec85815_5526_1_954 ec85815_5526_1_26) :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (C : OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.Setup P) (m ν : Nat) ↦ ec85815_5526_1_2044 P C m ν ec85815_5526_1_26 ec85815_5526_1_519 ec85815_5526_1_324 (ec85815_5526_1_2888 P C m ν)

omit hf hc in
theorem ec85815_5526_1_2928 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (C : OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.Setup P) (m ν : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 2520173762854780928) ec85815_5526_1_954 (ec85815_5526_1_2023 P C m ν)) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg ec85815_5526_1_134) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.neg ec85815_5526_1_954 (nat_lit 1)) :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (C : OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.Setup P) (m ν : Nat) ↦ ec85815_5526_1_2044 P C m ν (nat_lit 1) ec85815_5526_1_134 (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.nil (nat_lit 2520173762854780928)) (ec85815_5526_1_2905 P C m ν)

omit hf hc in
theorem ec85815_5526_1_2929 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (C : OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.Setup P) (m ν : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 2520173762854780928) ec85815_5526_1_954 (ec85815_5526_1_2023 P C m ν)) ec85815_5526_1_134 (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.pos ec85815_5526_1_954 (nat_lit 1)) :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (C : OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.Setup P) (m ν : Nat) ↦ ec85815_5526_1_2045 P C m ν (nat_lit 1) ec85815_5526_1_134 (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.nil (nat_lit 2520173762854780928)) (ec85815_5526_1_2905 P C m ν)

omit hf hc in
theorem ec85815_5526_1_3463 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (C : OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.Setup P) (i : OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.Label P) (k l : Nat) (s t : Bool), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec85815_5526_1_2030 P C i) k s → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec85815_5526_1_2030 P C i) l t → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec85815_5526_1_2030 P C i) (Nat.add k l) (Bool.or s t) :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (C : OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.Setup P) (i : OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.Label P) ↦ ec85815_5526_1_2039 P C i

omit hf hc in
theorem ec85815_5526_1_3465 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (C : OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.Setup P) (i : OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.Label P), And (@LE.le.{0} Real Real.instLE (ec85815_5526_1_192 P C) (@OfNat.ofNat.{0} Real (nat_lit 0) (@Zero.toOfNat0.{0} Real Real.instZero)) → @LE.le.{0} Real Real.instLE (@OfNat.ofNat.{0} Real (nat_lit 0) (@Zero.toOfNat0.{0} Real Real.instZero)) (ec85815_5526_1_169 P i) → @LE.le.{0} Real Real.instLE (@HMul.hMul.{0, 0, 0} Real Real Real (@instHMul.{0} Real Real.instMul) (ec85815_5526_1_192 P C) (ec85815_5526_1_169 P i)) (@OfNat.ofNat.{0} Real (nat_lit 0) (@Zero.toOfNat0.{0} Real Real.instZero))) (And (@LE.le.{0} Real Real.instLE (ec85815_5526_1_192 P C) (@OfNat.ofNat.{0} Real (nat_lit 0) (@Zero.toOfNat0.{0} Real Real.instZero)) → @LE.le.{0} Real Real.instLE (ec85815_5526_1_169 P i) (@OfNat.ofNat.{0} Real (nat_lit 0) (@Zero.toOfNat0.{0} Real Real.instZero)) → @LE.le.{0} Real Real.instLE (@OfNat.ofNat.{0} Real (nat_lit 0) (@Zero.toOfNat0.{0} Real Real.instZero)) (@HMul.hMul.{0, 0, 0} Real Real Real (@instHMul.{0} Real Real.instMul) (ec85815_5526_1_192 P C) (ec85815_5526_1_169 P i))) (And (@LE.le.{0} Real Real.instLE (@OfNat.ofNat.{0} Real (nat_lit 0) (@Zero.toOfNat0.{0} Real Real.instZero)) (ec85815_5526_1_192 P C) → @LE.le.{0} Real Real.instLE (ec85815_5526_1_192 P C) (@OfNat.ofNat.{0} Real (nat_lit 0) (@Zero.toOfNat0.{0} Real Real.instZero)) → @Eq.{1} Real (@HMul.hMul.{0, 0, 0} Real Real Real (@instHMul.{0} Real Real.instMul) (ec85815_5526_1_192 P C) (ec85815_5526_1_169 P i)) (@OfNat.ofNat.{0} Real (nat_lit 0) (@Zero.toOfNat0.{0} Real Real.instZero))) (And (@LE.le.{0} Real Real.instLE (@OfNat.ofNat.{0} Real (nat_lit 0) (@Zero.toOfNat0.{0} Real Real.instZero)) (ec85815_5526_1_169 P i) → @LE.le.{0} Real Real.instLE (ec85815_5526_1_169 P i) (@OfNat.ofNat.{0} Real (nat_lit 0) (@Zero.toOfNat0.{0} Real Real.instZero)) → @Eq.{1} Real (@HMul.hMul.{0, 0, 0} Real Real Real (@instHMul.{0} Real Real.instMul) (ec85815_5526_1_192 P C) (ec85815_5526_1_169 P i)) (@OfNat.ofNat.{0} Real (nat_lit 0) (@Zero.toOfNat0.{0} Real Real.instZero))) (And (@LT.lt.{0} Real Real.instLT (@OfNat.ofNat.{0} Real (nat_lit 0) (@Zero.toOfNat0.{0} Real Real.instZero)) (@HMul.hMul.{0, 0, 0} Real Real Real (@instHMul.{0} Real Real.instMul) (ec85815_5526_1_192 P C) (ec85815_5526_1_169 P i)) → @Eq.{1} Real (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.false (@HMul.hMul.{0, 0, 0} Real Real Real (@instHMul.{0} Real Real.instMul) (ec85815_5526_1_192 P C) (ec85815_5526_1_169 P i))) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.add (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.false (ec85815_5526_1_192 P C)) (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.false (ec85815_5526_1_169 P i)))) (@LT.lt.{0} Real Real.instLT (@HMul.hMul.{0, 0, 0} Real Real Real (@instHMul.{0} Real Real.instMul) (ec85815_5526_1_192 P C) (ec85815_5526_1_169 P i)) (@OfNat.ofNat.{0} Real (nat_lit 0) (@Zero.toOfNat0.{0} Real Real.instZero)) → @Eq.{1} Real (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.false (@HMul.hMul.{0, 0, 0} Real Real Real (@instHMul.{0} Real Real.instMul) (ec85815_5526_1_192 P C) (ec85815_5526_1_169 P i))) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.add (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.false (ec85815_5526_1_192 P C)) (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.false (ec85815_5526_1_169 P i)))))))) :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (C : OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.Setup P) (i : OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.Label P) ↦ ec85815_5526_1_512 P C i

omit hf hc in
theorem ec85815_5526_1_3466 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (C : OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.Setup P) (i : OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.Label P), Not (@LE.le.{0} Real Real.instLE (ec85815_5526_1_528 P C i) (ec85815_5526_1_914 P C)) → @LT.lt.{0} Real Real.instLT (ec85815_5526_1_914 P C) (ec85815_5526_1_3464 P C i) :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (C : OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.Setup P) (i : OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.Label P) (h : Not (@LE.le.{0} Real Real.instLE (ec85815_5526_1_528 P C i) (ec85815_5526_1_914 P C))) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Asym.realNLe (ec85815_5526_1_3464 P C i) (ec85815_5526_1_914 P C) h

end OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport
end
end


