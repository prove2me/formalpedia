-- Prove2me | Definitions.hex_d4.hex_57.Def_OAIQ844VE526
-- name    : OAIQ844VE526
-- status  : Definition
-- author  : @dbenbenn
-- created : 2026-12-17T04:51:06.134068+00:00
-- url     : https://prove2.me/theorems/d457d32c-1bcf-5f9a-80b3-889deaf8c873
-- title:
--   Definitions bundle OAIQ844VE526 of the split of OpenAI, Vojta's conjecture and strong Bombieri-Lang
-- statement:
--   A definitions bundle of the split of OpenAI's proof of `OAI.NumberTheory.EffectiveVojta.Solvers.solve_correct`, `OAI.NumberTheory.EffectiveVojta.Solvers.prescribed_correct` and `OAI.NumberTheory.EffectiveVojta.Solvers.coverage`, carved from OpenAI's openai/math development (OpenAI, *Vojta's conjecture and strong Bombieri-Lang*, OpenAI Math Release, December 11, 2026, result family 383, [github.com/openai/math](https://github.com/openai/math) at commit 0a7d702, Apache License 2.0) and ported to Lean 4.33.1 and Mathlib 0df444a. The declarations and their proofs are OpenAI's.
--
--   **Contents.** It holds 105 declarations of OpenAI's Lean: 105 theorems.
--
--   **Sources.** They come from these modules of lean/OAI/NumberTheory, in whole or in part: [`EffectiveVojta_Obstruction_HermiteCost`](https://github.com/openai/math/blob/0a7d702ba75db81ba09de7600adeefcd637588c1/lean/OAI/NumberTheory/EffectiveVojta/Obstruction/HermiteCost.lean).
--
--   **Imports.** It imports the bundle `OAIQ844VE517` of this split.
--
--   **Imported by** (directly, in this split): the bundles `OAIQ844VE536` and `OAIQ844VE537`.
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
attribute [-instance] _root_.AlgebraicGeometry.AffineSpace.instSmoothOverSchemeInferInstanceOverClass_solutions _root_.AlgebraicGeometry.IsSchemeTheoreticallyDominant.instToImage_solutions _root_.AlgebraicGeometry.Scheme.IdealSheafData.instIsIntegralSubschemeVanishingIdealClosureCarrierCarrierCommRingCatSingletonSet_solutions _root_.AlgebraicGeometry.Scheme.IdealSheafData.instIsReducedSubschemeVanishingIdeal_solutions _root_.AlgebraicGeometry.flat_fromSpecStalk _root_.DualNumber.localRing _root_.OAI.NumberTheory.Transcendence.Deep.instPreservesLimitsOfShapeArrowLeftFunc_solutions _root_.OAI.NumberTheory.Transcendence.Deep.instPreservesLimitsOfShapeArrowRightFunc_solutions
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
theorem ec85815_5526_1_2081 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (C : OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.Setup P) (f : Real) (d : Nat) (x : Real) (t : OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 459069005434532) d), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 459069005434532) ec85815_5526_1_1139 (ec85815_5526_1_2078 P C f) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 459069005434532) d) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 459069005434532) d x t) → @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 459069005434532) ec85815_5526_1_1139 (ec85815_5526_1_2078 P C f) d t :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (C : OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.Setup P) (f : Real) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.tail (nat_lit 459069005434532) ec85815_5526_1_1139 (ec85815_5526_1_2078 P C f)

omit hf hc in
theorem ec85815_5526_1_2083 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (C : OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.Setup P) (f : Real), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 459069005434532) ec85815_5526_1_1139 (ec85815_5526_1_2078 P C f) ec85815_5526_1_1139 (ec85815_5526_1_2078 P C f) :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (C : OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.Setup P) (f : Real) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.full (nat_lit 459069005434532) ec85815_5526_1_1139 (ec85815_5526_1_2078 P C f)

omit hf hc in
theorem ec85815_5526_1_2084 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (C : OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.Setup P) (f : Real) (d : Nat) (x : Real) (t : OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 459069005434532) d), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 459069005434532) ec85815_5526_1_1139 (ec85815_5526_1_2078 P C f) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 459069005434532) d) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 459069005434532) d x t) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 459069005434532) ec85815_5526_1_1139 (ec85815_5526_1_2078 P C f)) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg x) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.neg ec85815_5526_1_1139 d) :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (C : OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.Setup P) (f : Real) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.atomM (nat_lit 459069005434532) ec85815_5526_1_1139 (ec85815_5526_1_2078 P C f)

omit hf hc in
theorem ec85815_5526_1_2085 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (C : OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.Setup P) (f : Real) (d : Nat) (x : Real) (t : OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 459069005434532) d), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 459069005434532) ec85815_5526_1_1139 (ec85815_5526_1_2078 P C f) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 459069005434532) d) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 459069005434532) d x t) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 459069005434532) ec85815_5526_1_1139 (ec85815_5526_1_2078 P C f)) x (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.pos ec85815_5526_1_1139 d) :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (C : OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.Setup P) (f : Real) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.atomP (nat_lit 459069005434532) ec85815_5526_1_1139 (ec85815_5526_1_2078 P C f)

omit hf hc in
theorem ec85815_5526_1_2086 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (C : OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.Setup P) (f x : Real) (k n : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec85815_5526_1_2082 P C f) x k → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec85815_5526_1_2082 P C f) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale n x) (Nat.mul n k) :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (C : OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.Setup P) (f : Real) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.scaleP (ec85815_5526_1_2082 P C f)

omit hf hc in
theorem ec85815_5526_1_2087 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (C : OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.Setup P) (f x y : Real) (k l : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec85815_5526_1_2082 P C f) x k → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec85815_5526_1_2082 P C f) y l → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec85815_5526_1_2082 P C f) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.add x y) (Nat.add k l) :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (C : OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.Setup P) (f : Real) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.addP (ec85815_5526_1_2082 P C f)

omit hf hc in
theorem ec85815_5526_1_2088 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (C : OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.Setup P) (f x y : Real) (k l : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec85815_5526_1_2082 P C f) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg x) k → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec85815_5526_1_2082 P C f) y l → @LE.le.{0} Real Real.instLE x y → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec85815_5526_1_2082 P C f) (Nat.add k l) Bool.false :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (C : OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.Setup P) (f : Real) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.ofLE (ec85815_5526_1_2082 P C f)

omit hf hc in
theorem ec85815_5526_1_2089 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (C : OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.Setup P) (f : Real) (k : Nat) (s : Bool) (n : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec85815_5526_1_2082 P C f) k s → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec85815_5526_1_2082 P C f) (Nat.mul (Nat.succ n) k) s :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (C : OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.Setup P) (f : Real) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.mul (ec85815_5526_1_2082 P C f)

omit hf hc in
theorem ec85815_5526_1_2090 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (C : OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.Setup P) (f x y : Real) (k l : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec85815_5526_1_2082 P C f) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg x) k → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec85815_5526_1_2082 P C f) y l → @LT.lt.{0} Real Real.instLT x y → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec85815_5526_1_2082 P C f) (Nat.add k l) Bool.true :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (C : OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.Setup P) (f : Real) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.ofLT (ec85815_5526_1_2082 P C f)

omit hf hc in
theorem ec85815_5526_1_2091 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (C : OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.Setup P) (f : Real) (k l : Nat) (s t : Bool), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec85815_5526_1_2082 P C f) k s → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec85815_5526_1_2082 P C f) l t → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec85815_5526_1_2082 P C f) (Nat.add k l) (Bool.or s t) :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (C : OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.Setup P) (f : Real) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.sum (ec85815_5526_1_2082 P C f)

omit hf hc in
theorem ec85815_5526_1_2092 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (C : OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.Setup P) (f x y : Real) (k l : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec85815_5526_1_2082 P C f) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg x) k → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec85815_5526_1_2082 P C f) y l → @Eq.{1} Real x y → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec85815_5526_1_2082 P C f) (Nat.add k l) Bool.false :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (C : OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.Setup P) (f : Real) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.ofEq (ec85815_5526_1_2082 P C f)

omit hf hc in
theorem ec85815_5526_1_2093 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (C : OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.Setup P) (f x y : Real) (k l : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec85815_5526_1_2082 P C f) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg x) k → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec85815_5526_1_2082 P C f) y l → @Eq.{1} Real y x → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec85815_5526_1_2082 P C f) (Nat.add k l) Bool.false :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (C : OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.Setup P) (f : Real) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.ofEqRev (ec85815_5526_1_2082 P C f)

omit hf hc in
theorem ec85815_5526_1_2094 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (C : OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.Setup P) (f x : Real) (k : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec85815_5526_1_2082 P C f) x k → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec85815_5526_1_2082 P C f) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg x)) k :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (C : OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.Setup P) (f : Real) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.negM (ec85815_5526_1_2082 P C f)

omit hf hc in
theorem ec85815_5526_1_2095 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (C : OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.Setup P) (f x : Real) (k n : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec85815_5526_1_2082 P C f) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg x) k → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec85815_5526_1_2082 P C f) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale n x)) (Nat.mul n k) :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (C : OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.Setup P) (f : Real) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.scaleM (ec85815_5526_1_2082 P C f)

omit hf hc in
theorem ec85815_5526_1_2096 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (C : OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.Setup P) (f x y : Real) (k l : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec85815_5526_1_2082 P C f) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg x) k → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec85815_5526_1_2082 P C f) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg y) l → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec85815_5526_1_2082 P C f) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.add x y)) (Nat.add k l) :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (C : OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.Setup P) (f : Real) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.addM (ec85815_5526_1_2082 P C f)

omit hf hc in
theorem ec85815_5526_1_2115 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (C : OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.Setup P) (f : Real), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 459069005434532) ec85815_5526_1_1139 (ec85815_5526_1_2078 P C f) ec85815_5526_1_1122 (ec85815_5526_1_2077 P C f) :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (C : OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.Setup P) (f : Real) ↦ ec85815_5526_1_2081 P C f ec85815_5526_1_1122 (ec85815_5526_1_708 P) (ec85815_5526_1_2077 P C f) (ec85815_5526_1_2083 P C f)

omit hf hc in
theorem ec85815_5526_1_2136 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (C : OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.Setup P) (f : Real), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 459069005434532) ec85815_5526_1_1139 (ec85815_5526_1_2078 P C f)) (ec85815_5526_1_152 P) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.pos ec85815_5526_1_1139 ec85815_5526_1_1111) :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (C : OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.Setup P) (f : Real) ↦ ec85815_5526_1_2085 P C f ec85815_5526_1_1111 (ec85815_5526_1_152 P) (ec85815_5526_1_2076 P C f) (ec85815_5526_1_2115 P C f)

omit hf hc in
theorem ec85815_5526_1_2137 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (C : OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.Setup P) (f : Real), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 459069005434532) ec85815_5526_1_1139 (ec85815_5526_1_2078 P C f) ec85815_5526_1_1111 (ec85815_5526_1_2076 P C f) :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (C : OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.Setup P) (f : Real) ↦ ec85815_5526_1_2081 P C f ec85815_5526_1_1111 (ec85815_5526_1_152 P) (ec85815_5526_1_2076 P C f) (ec85815_5526_1_2115 P C f)

omit hf hc in
theorem ec85815_5526_1_2138 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (C : OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.Setup P) (f : Real), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 459069005434532) ec85815_5526_1_1139 (ec85815_5526_1_2078 P C f)) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg (ec85815_5526_1_152 P)) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.neg ec85815_5526_1_1139 ec85815_5526_1_1111) :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (C : OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.Setup P) (f : Real) ↦ ec85815_5526_1_2084 P C f ec85815_5526_1_1111 (ec85815_5526_1_152 P) (ec85815_5526_1_2076 P C f) (ec85815_5526_1_2115 P C f)

omit hf hc in
theorem ec85815_5526_1_2200 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (C : OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.Setup P) (f : Real), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 459069005434532) ec85815_5526_1_1139 (ec85815_5526_1_2078 P C f) ec85815_5526_1_1092 (ec85815_5526_1_2074 P C f) :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (C : OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.Setup P) (f : Real) ↦ ec85815_5526_1_2081 P C f ec85815_5526_1_1092 ec85815_5526_1_594 (ec85815_5526_1_2074 P C f) (ec85815_5526_1_2137 P C f)

omit hf hc in
theorem ec85815_5526_1_2201 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (C : OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.Setup P) (f : Real), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 459069005434532) ec85815_5526_1_1139 (ec85815_5526_1_2078 P C f)) ec85815_5526_1_594 (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.pos ec85815_5526_1_1139 ec85815_5526_1_1092) :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (C : OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.Setup P) (f : Real) ↦ ec85815_5526_1_2085 P C f ec85815_5526_1_1092 ec85815_5526_1_594 (ec85815_5526_1_2074 P C f) (ec85815_5526_1_2137 P C f)

omit hf hc in
theorem ec85815_5526_1_2202 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (C : OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.Setup P) (f : Real), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 459069005434532) ec85815_5526_1_1139 (ec85815_5526_1_2078 P C f)) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg ec85815_5526_1_594) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.neg ec85815_5526_1_1139 ec85815_5526_1_1092) :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (C : OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.Setup P) (f : Real) ↦ ec85815_5526_1_2084 P C f ec85815_5526_1_1092 ec85815_5526_1_594 (ec85815_5526_1_2074 P C f) (ec85815_5526_1_2137 P C f)

omit hf hc in
theorem ec85815_5526_1_2280 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (C : OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.Setup P) (f : Real), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 459069005434532) ec85815_5526_1_1139 (ec85815_5526_1_2078 P C f)) ec85815_5526_1_66 (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.pos ec85815_5526_1_1139 ec85815_5526_1_1068) :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (C : OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.Setup P) (f : Real) ↦ ec85815_5526_1_2085 P C f ec85815_5526_1_1068 ec85815_5526_1_66 (ec85815_5526_1_2073 P C f) (ec85815_5526_1_2200 P C f)

omit hf hc in
theorem ec85815_5526_1_2281 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (C : OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.Setup P) (f : Real), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 459069005434532) ec85815_5526_1_1139 (ec85815_5526_1_2078 P C f)) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg ec85815_5526_1_66) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.neg ec85815_5526_1_1139 ec85815_5526_1_1068) :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (C : OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.Setup P) (f : Real) ↦ ec85815_5526_1_2084 P C f ec85815_5526_1_1068 ec85815_5526_1_66 (ec85815_5526_1_2073 P C f) (ec85815_5526_1_2200 P C f)

omit hf hc in
theorem ec85815_5526_1_2282 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (C : OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.Setup P) (f : Real), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 459069005434532) ec85815_5526_1_1139 (ec85815_5526_1_2078 P C f) ec85815_5526_1_1068 (ec85815_5526_1_2073 P C f) :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (C : OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.Setup P) (f : Real) ↦ ec85815_5526_1_2081 P C f ec85815_5526_1_1068 ec85815_5526_1_66 (ec85815_5526_1_2073 P C f) (ec85815_5526_1_2200 P C f)

omit hf hc in
theorem ec85815_5526_1_2379 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (C : OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.Setup P) (f : Real), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 459069005434532) ec85815_5526_1_1139 (ec85815_5526_1_2078 P C f)) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg (ec85815_5526_1_50 f)) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.neg ec85815_5526_1_1139 ec85815_5526_1_1043) :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (C : OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.Setup P) (f : Real) ↦ ec85815_5526_1_2084 P C f ec85815_5526_1_1043 (ec85815_5526_1_50 f) (ec85815_5526_1_2071 P C f) (ec85815_5526_1_2282 P C f)

omit hf hc in
theorem ec85815_5526_1_2381 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (C : OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.Setup P) (f : Real), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 459069005434532) ec85815_5526_1_1139 (ec85815_5526_1_2078 P C f) ec85815_5526_1_1043 (ec85815_5526_1_2071 P C f) :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (C : OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.Setup P) (f : Real) ↦ ec85815_5526_1_2081 P C f ec85815_5526_1_1043 (ec85815_5526_1_50 f) (ec85815_5526_1_2071 P C f) (ec85815_5526_1_2282 P C f)

omit hf hc in
theorem ec85815_5526_1_2466 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (C : OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.Setup P) (f : Real), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 459069005434532) ec85815_5526_1_1139 (ec85815_5526_1_2078 P C f) ec85815_5526_1_1022 (ec85815_5526_1_2068 P C f) :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (C : OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.Setup P) (f : Real) ↦ ec85815_5526_1_2081 P C f ec85815_5526_1_1022 ec85815_5526_1_76 (ec85815_5526_1_2068 P C f) (ec85815_5526_1_2381 P C f)

omit hf hc in
theorem ec85815_5526_1_2467 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (C : OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.Setup P) (f : Real), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 459069005434532) ec85815_5526_1_1139 (ec85815_5526_1_2078 P C f)) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg ec85815_5526_1_76) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.neg ec85815_5526_1_1139 ec85815_5526_1_1022) :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (C : OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.Setup P) (f : Real) ↦ ec85815_5526_1_2084 P C f ec85815_5526_1_1022 ec85815_5526_1_76 (ec85815_5526_1_2068 P C f) (ec85815_5526_1_2381 P C f)

omit hf hc in
theorem ec85815_5526_1_2468 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (C : OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.Setup P) (f : Real), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 459069005434532) ec85815_5526_1_1139 (ec85815_5526_1_2078 P C f)) ec85815_5526_1_76 (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.pos ec85815_5526_1_1139 ec85815_5526_1_1022) :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (C : OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.Setup P) (f : Real) ↦ ec85815_5526_1_2085 P C f ec85815_5526_1_1022 ec85815_5526_1_76 (ec85815_5526_1_2068 P C f) (ec85815_5526_1_2381 P C f)

omit hf hc in
theorem ec85815_5526_1_2535 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (C : OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.Setup P) (f : Real), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 459069005434532) ec85815_5526_1_1139 (ec85815_5526_1_2078 P C f)) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg ec85815_5526_1_71) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.neg ec85815_5526_1_1139 ec85815_5526_1_977) :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (C : OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.Setup P) (f : Real) ↦ ec85815_5526_1_2084 P C f ec85815_5526_1_977 ec85815_5526_1_71 (ec85815_5526_1_2067 P C f) (ec85815_5526_1_2466 P C f)

omit hf hc in
theorem ec85815_5526_1_2536 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (C : OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.Setup P) (f : Real), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 459069005434532) ec85815_5526_1_1139 (ec85815_5526_1_2078 P C f) ec85815_5526_1_977 (ec85815_5526_1_2067 P C f) :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (C : OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.Setup P) (f : Real) ↦ ec85815_5526_1_2081 P C f ec85815_5526_1_977 ec85815_5526_1_71 (ec85815_5526_1_2067 P C f) (ec85815_5526_1_2466 P C f)

omit hf hc in
theorem ec85815_5526_1_2537 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (C : OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.Setup P) (f : Real), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 459069005434532) ec85815_5526_1_1139 (ec85815_5526_1_2078 P C f)) ec85815_5526_1_71 (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.pos ec85815_5526_1_1139 ec85815_5526_1_977) :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (C : OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.Setup P) (f : Real) ↦ ec85815_5526_1_2085 P C f ec85815_5526_1_977 ec85815_5526_1_71 (ec85815_5526_1_2067 P C f) (ec85815_5526_1_2466 P C f)

omit hf hc in
theorem ec85815_5526_1_2595 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (C : OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.Setup P) (f : Real), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 459069005434532) ec85815_5526_1_1139 (ec85815_5526_1_2078 P C f) ec85815_5526_1_927 (ec85815_5526_1_2063 P C f) :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (C : OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.Setup P) (f : Real) ↦ ec85815_5526_1_2081 P C f ec85815_5526_1_927 (ec85815_5526_1_509 f) (ec85815_5526_1_2063 P C f) (ec85815_5526_1_2536 P C f)

omit hf hc in
theorem ec85815_5526_1_2596 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (C : OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.Setup P) (f : Real), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 459069005434532) ec85815_5526_1_1139 (ec85815_5526_1_2078 P C f)) (ec85815_5526_1_509 f) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.pos ec85815_5526_1_1139 ec85815_5526_1_927) :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (C : OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.Setup P) (f : Real) ↦ ec85815_5526_1_2085 P C f ec85815_5526_1_927 (ec85815_5526_1_509 f) (ec85815_5526_1_2063 P C f) (ec85815_5526_1_2536 P C f)

omit hf hc in
theorem ec85815_5526_1_2597 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (C : OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.Setup P) (f : Real), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 459069005434532) ec85815_5526_1_1139 (ec85815_5526_1_2078 P C f)) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg (ec85815_5526_1_509 f)) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.neg ec85815_5526_1_1139 ec85815_5526_1_927) :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (C : OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.Setup P) (f : Real) ↦ ec85815_5526_1_2084 P C f ec85815_5526_1_927 (ec85815_5526_1_509 f) (ec85815_5526_1_2063 P C f) (ec85815_5526_1_2536 P C f)

omit hf hc in
theorem ec85815_5526_1_2638 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (C : OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.Setup P) (f : Real), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 459069005434532) ec85815_5526_1_1139 (ec85815_5526_1_2078 P C f)) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg (ec85815_5526_1_647 P)) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.neg ec85815_5526_1_1139 ec85815_5526_1_901) :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (C : OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.Setup P) (f : Real) ↦ ec85815_5526_1_2084 P C f ec85815_5526_1_901 (ec85815_5526_1_647 P) (ec85815_5526_1_2026 P C f) (ec85815_5526_1_2595 P C f)

omit hf hc in
theorem ec85815_5526_1_2639 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (C : OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.Setup P) (f : Real), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 459069005434532) ec85815_5526_1_1139 (ec85815_5526_1_2078 P C f) ec85815_5526_1_901 (ec85815_5526_1_2026 P C f) :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (C : OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.Setup P) (f : Real) ↦ ec85815_5526_1_2081 P C f ec85815_5526_1_901 (ec85815_5526_1_647 P) (ec85815_5526_1_2026 P C f) (ec85815_5526_1_2595 P C f)

omit hf hc in
theorem ec85815_5526_1_2640 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (C : OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.Setup P) (f : Real), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 459069005434532) ec85815_5526_1_1139 (ec85815_5526_1_2078 P C f)) (ec85815_5526_1_647 P) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.pos ec85815_5526_1_1139 ec85815_5526_1_901) :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (C : OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.Setup P) (f : Real) ↦ ec85815_5526_1_2085 P C f ec85815_5526_1_901 (ec85815_5526_1_647 P) (ec85815_5526_1_2026 P C f) (ec85815_5526_1_2595 P C f)

omit hf hc in
theorem ec85815_5526_1_2686 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (C : OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.Setup P) (f : Real), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 459069005434532) ec85815_5526_1_1139 (ec85815_5526_1_2078 P C f)) ec85815_5526_1_69 (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.pos ec85815_5526_1_1139 ec85815_5526_1_887) :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (C : OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.Setup P) (f : Real) ↦ ec85815_5526_1_2085 P C f ec85815_5526_1_887 ec85815_5526_1_69 (ec85815_5526_1_2017 P C f) (ec85815_5526_1_2639 P C f)

omit hf hc in
theorem ec85815_5526_1_2687 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (C : OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.Setup P) (f : Real), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 459069005434532) ec85815_5526_1_1139 (ec85815_5526_1_2078 P C f) ec85815_5526_1_887 (ec85815_5526_1_2017 P C f) :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (C : OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.Setup P) (f : Real) ↦ ec85815_5526_1_2081 P C f ec85815_5526_1_887 ec85815_5526_1_69 (ec85815_5526_1_2017 P C f) (ec85815_5526_1_2639 P C f)

omit hf hc in
theorem ec85815_5526_1_2688 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (C : OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.Setup P) (f : Real), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 459069005434532) ec85815_5526_1_1139 (ec85815_5526_1_2078 P C f)) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg ec85815_5526_1_69) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.neg ec85815_5526_1_1139 ec85815_5526_1_887) :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (C : OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.Setup P) (f : Real) ↦ ec85815_5526_1_2084 P C f ec85815_5526_1_887 ec85815_5526_1_69 (ec85815_5526_1_2017 P C f) (ec85815_5526_1_2639 P C f)

omit hf hc in
theorem ec85815_5526_1_2735 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (C : OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.Setup P) (f : Real), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 459069005434532) ec85815_5526_1_1139 (ec85815_5526_1_2078 P C f)) (ec85815_5526_1_550 f) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.pos ec85815_5526_1_1139 ec85815_5526_1_867) :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (C : OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.Setup P) (f : Real) ↦ ec85815_5526_1_2085 P C f ec85815_5526_1_867 (ec85815_5526_1_550 f) (ec85815_5526_1_2013 P C f) (ec85815_5526_1_2687 P C f)

omit hf hc in
theorem ec85815_5526_1_2736 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (C : OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.Setup P) (f : Real), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 459069005434532) ec85815_5526_1_1139 (ec85815_5526_1_2078 P C f)) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg (ec85815_5526_1_550 f)) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.neg ec85815_5526_1_1139 ec85815_5526_1_867) :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (C : OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.Setup P) (f : Real) ↦ ec85815_5526_1_2084 P C f ec85815_5526_1_867 (ec85815_5526_1_550 f) (ec85815_5526_1_2013 P C f) (ec85815_5526_1_2687 P C f)

omit hf hc in
theorem ec85815_5526_1_2737 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (C : OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.Setup P) (f : Real), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 459069005434532) ec85815_5526_1_1139 (ec85815_5526_1_2078 P C f) ec85815_5526_1_867 (ec85815_5526_1_2013 P C f) :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (C : OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.Setup P) (f : Real) ↦ ec85815_5526_1_2081 P C f ec85815_5526_1_867 (ec85815_5526_1_550 f) (ec85815_5526_1_2013 P C f) (ec85815_5526_1_2687 P C f)

omit hf hc in
theorem ec85815_5526_1_2783 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (C : OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.Setup P) (f : Real), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 459069005434532) ec85815_5526_1_1139 (ec85815_5526_1_2078 P C f)) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg (ec85815_5526_1_633 P)) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.neg ec85815_5526_1_1139 ec85815_5526_1_838) :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (C : OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.Setup P) (f : Real) ↦ ec85815_5526_1_2084 P C f ec85815_5526_1_838 (ec85815_5526_1_633 P) (ec85815_5526_1_2007 P C f) (ec85815_5526_1_2737 P C f)

omit hf hc in
theorem ec85815_5526_1_2784 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (C : OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.Setup P) (f : Real), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 459069005434532) ec85815_5526_1_1139 (ec85815_5526_1_2078 P C f)) (ec85815_5526_1_633 P) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.pos ec85815_5526_1_1139 ec85815_5526_1_838) :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (C : OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.Setup P) (f : Real) ↦ ec85815_5526_1_2085 P C f ec85815_5526_1_838 (ec85815_5526_1_633 P) (ec85815_5526_1_2007 P C f) (ec85815_5526_1_2737 P C f)

omit hf hc in
theorem ec85815_5526_1_2785 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (C : OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.Setup P) (f : Real), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 459069005434532) ec85815_5526_1_1139 (ec85815_5526_1_2078 P C f) ec85815_5526_1_838 (ec85815_5526_1_2007 P C f) :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (C : OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.Setup P) (f : Real) ↦ ec85815_5526_1_2081 P C f ec85815_5526_1_838 (ec85815_5526_1_633 P) (ec85815_5526_1_2007 P C f) (ec85815_5526_1_2737 P C f)

omit hf hc in
theorem ec85815_5526_1_2827 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (C : OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.Setup P) (f : Real), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 459069005434532) ec85815_5526_1_1139 (ec85815_5526_1_2078 P C f) ec85815_5526_1_823 (ec85815_5526_1_2001 P C f) :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (C : OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.Setup P) (f : Real) ↦ ec85815_5526_1_2081 P C f ec85815_5526_1_823 (ec85815_5526_1_72 P) (ec85815_5526_1_2001 P C f) (ec85815_5526_1_2785 P C f)

omit hf hc in
theorem ec85815_5526_1_2828 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (C : OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.Setup P) (f : Real), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 459069005434532) ec85815_5526_1_1139 (ec85815_5526_1_2078 P C f)) (ec85815_5526_1_72 P) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.pos ec85815_5526_1_1139 ec85815_5526_1_823) :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (C : OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.Setup P) (f : Real) ↦ ec85815_5526_1_2085 P C f ec85815_5526_1_823 (ec85815_5526_1_72 P) (ec85815_5526_1_2001 P C f) (ec85815_5526_1_2785 P C f)

omit hf hc in
theorem ec85815_5526_1_2878 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (C : OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.Setup P) (f : Real), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 459069005434532) ec85815_5526_1_1139 (ec85815_5526_1_2078 P C f)) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg (ec85815_5526_1_167 P)) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.neg ec85815_5526_1_1139 ec85815_5526_1_790) :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (C : OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.Setup P) (f : Real) ↦ ec85815_5526_1_2084 P C f ec85815_5526_1_790 (ec85815_5526_1_167 P) (ec85815_5526_1_1996 P C f) (ec85815_5526_1_2827 P C f)

omit hf hc in
theorem ec85815_5526_1_2880 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (C : OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.Setup P) (f : Real), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 459069005434532) ec85815_5526_1_1139 (ec85815_5526_1_2078 P C f) ec85815_5526_1_790 (ec85815_5526_1_1996 P C f) :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (C : OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.Setup P) (f : Real) ↦ ec85815_5526_1_2081 P C f ec85815_5526_1_790 (ec85815_5526_1_167 P) (ec85815_5526_1_1996 P C f) (ec85815_5526_1_2827 P C f)

omit hf hc in
theorem ec85815_5526_1_2922 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (C : OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.Setup P) (f : Real), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 459069005434532) ec85815_5526_1_1139 (ec85815_5526_1_2078 P C f) ec85815_5526_1_763 (ec85815_5526_1_1975 P C f) :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (C : OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.Setup P) (f : Real) ↦ ec85815_5526_1_2081 P C f ec85815_5526_1_763 (ec85815_5526_1_685 P) (ec85815_5526_1_1975 P C f) (ec85815_5526_1_2880 P C f)

omit hf hc in
theorem ec85815_5526_1_2923 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (C : OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.Setup P) (f : Real), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 459069005434532) ec85815_5526_1_1139 (ec85815_5526_1_2078 P C f)) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg (ec85815_5526_1_685 P)) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.neg ec85815_5526_1_1139 ec85815_5526_1_763) :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (C : OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.Setup P) (f : Real) ↦ ec85815_5526_1_2084 P C f ec85815_5526_1_763 (ec85815_5526_1_685 P) (ec85815_5526_1_1975 P C f) (ec85815_5526_1_2880 P C f)

omit hf hc in
theorem ec85815_5526_1_2924 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (C : OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.Setup P) (f : Real), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 459069005434532) ec85815_5526_1_1139 (ec85815_5526_1_2078 P C f)) (ec85815_5526_1_685 P) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.pos ec85815_5526_1_1139 ec85815_5526_1_763) :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (C : OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.Setup P) (f : Real) ↦ ec85815_5526_1_2085 P C f ec85815_5526_1_763 (ec85815_5526_1_685 P) (ec85815_5526_1_1975 P C f) (ec85815_5526_1_2880 P C f)

omit hf hc in
theorem ec85815_5526_1_2950 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (C : OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.Setup P) (f : Real), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 459069005434532) ec85815_5526_1_1139 (ec85815_5526_1_2078 P C f) ec85815_5526_1_732 (ec85815_5526_1_1945 P C f) :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (C : OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.Setup P) (f : Real) ↦ ec85815_5526_1_2081 P C f ec85815_5526_1_732 (ec85815_5526_1_861 f) (ec85815_5526_1_1945 P C f) (ec85815_5526_1_2922 P C f)

omit hf hc in
theorem ec85815_5526_1_2951 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (C : OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.Setup P) (f : Real), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 459069005434532) ec85815_5526_1_1139 (ec85815_5526_1_2078 P C f)) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg (ec85815_5526_1_861 f)) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.neg ec85815_5526_1_1139 ec85815_5526_1_732) :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (C : OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.Setup P) (f : Real) ↦ ec85815_5526_1_2084 P C f ec85815_5526_1_732 (ec85815_5526_1_861 f) (ec85815_5526_1_1945 P C f) (ec85815_5526_1_2922 P C f)

omit hf hc in
theorem ec85815_5526_1_2952 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (C : OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.Setup P) (f : Real), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 459069005434532) ec85815_5526_1_1139 (ec85815_5526_1_2078 P C f)) (ec85815_5526_1_861 f) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.pos ec85815_5526_1_1139 ec85815_5526_1_732) :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (C : OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.Setup P) (f : Real) ↦ ec85815_5526_1_2085 P C f ec85815_5526_1_732 (ec85815_5526_1_861 f) (ec85815_5526_1_1945 P C f) (ec85815_5526_1_2922 P C f)

omit hf hc in
theorem ec85815_5526_1_2974 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (C : OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.Setup P) (f : Real), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 459069005434532) ec85815_5526_1_1139 (ec85815_5526_1_2078 P C f)) (ec85815_5526_1_78 P) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.pos ec85815_5526_1_1139 ec85815_5526_1_719) :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (C : OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.Setup P) (f : Real) ↦ ec85815_5526_1_2085 P C f ec85815_5526_1_719 (ec85815_5526_1_78 P) (ec85815_5526_1_1939 P C f) (ec85815_5526_1_2950 P C f)

omit hf hc in
theorem ec85815_5526_1_2975 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (C : OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.Setup P) (f : Real), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 459069005434532) ec85815_5526_1_1139 (ec85815_5526_1_2078 P C f)) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg (ec85815_5526_1_78 P)) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.neg ec85815_5526_1_1139 ec85815_5526_1_719) :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (C : OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.Setup P) (f : Real) ↦ ec85815_5526_1_2084 P C f ec85815_5526_1_719 (ec85815_5526_1_78 P) (ec85815_5526_1_1939 P C f) (ec85815_5526_1_2950 P C f)

omit hf hc in
theorem ec85815_5526_1_2976 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (C : OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.Setup P) (f : Real), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 459069005434532) ec85815_5526_1_1139 (ec85815_5526_1_2078 P C f) ec85815_5526_1_719 (ec85815_5526_1_1939 P C f) :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (C : OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.Setup P) (f : Real) ↦ ec85815_5526_1_2081 P C f ec85815_5526_1_719 (ec85815_5526_1_78 P) (ec85815_5526_1_1939 P C f) (ec85815_5526_1_2950 P C f)

omit hf hc in
theorem ec85815_5526_1_2998 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (C : OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.Setup P) (f : Real), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 459069005434532) ec85815_5526_1_1139 (ec85815_5526_1_2078 P C f)) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg (ec85815_5526_1_691 P)) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.neg ec85815_5526_1_1139 ec85815_5526_1_703) :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (C : OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.Setup P) (f : Real) ↦ ec85815_5526_1_2084 P C f ec85815_5526_1_703 (ec85815_5526_1_691 P) (ec85815_5526_1_1916 P C f) (ec85815_5526_1_2976 P C f)

omit hf hc in
theorem ec85815_5526_1_2999 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (C : OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.Setup P) (f : Real), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 459069005434532) ec85815_5526_1_1139 (ec85815_5526_1_2078 P C f) ec85815_5526_1_703 (ec85815_5526_1_1916 P C f) :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (C : OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.Setup P) (f : Real) ↦ ec85815_5526_1_2081 P C f ec85815_5526_1_703 (ec85815_5526_1_691 P) (ec85815_5526_1_1916 P C f) (ec85815_5526_1_2976 P C f)

omit hf hc in
theorem ec85815_5526_1_3000 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (C : OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.Setup P) (f : Real), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 459069005434532) ec85815_5526_1_1139 (ec85815_5526_1_2078 P C f)) (ec85815_5526_1_691 P) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.pos ec85815_5526_1_1139 ec85815_5526_1_703) :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (C : OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.Setup P) (f : Real) ↦ ec85815_5526_1_2085 P C f ec85815_5526_1_703 (ec85815_5526_1_691 P) (ec85815_5526_1_1916 P C f) (ec85815_5526_1_2976 P C f)

omit hf hc in
theorem ec85815_5526_1_3012 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (C : OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.Setup P) (f : Real), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 459069005434532) ec85815_5526_1_1139 (ec85815_5526_1_2078 P C f) ec85815_5526_1_676 (ec85815_5526_1_1909 P C f) :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (C : OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.Setup P) (f : Real) ↦ ec85815_5526_1_2081 P C f ec85815_5526_1_676 (ec85815_5526_1_108 P) (ec85815_5526_1_1909 P C f) (ec85815_5526_1_2999 P C f)

omit hf hc in
theorem ec85815_5526_1_3021 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (C : OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.Setup P) (f : Real), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 459069005434532) ec85815_5526_1_1139 (ec85815_5526_1_2078 P C f)) (ec85815_5526_1_797 P) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.pos ec85815_5526_1_1139 ec85815_5526_1_639) :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (C : OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.Setup P) (f : Real) ↦ ec85815_5526_1_2085 P C f ec85815_5526_1_639 (ec85815_5526_1_797 P) (ec85815_5526_1_1895 P C f) (ec85815_5526_1_3012 P C f)

omit hf hc in
theorem ec85815_5526_1_3022 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (C : OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.Setup P) (f : Real), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 459069005434532) ec85815_5526_1_1139 (ec85815_5526_1_2078 P C f) ec85815_5526_1_639 (ec85815_5526_1_1895 P C f) :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (C : OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.Setup P) (f : Real) ↦ ec85815_5526_1_2081 P C f ec85815_5526_1_639 (ec85815_5526_1_797 P) (ec85815_5526_1_1895 P C f) (ec85815_5526_1_3012 P C f)

omit hf hc in
theorem ec85815_5526_1_3023 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (C : OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.Setup P) (f : Real), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 459069005434532) ec85815_5526_1_1139 (ec85815_5526_1_2078 P C f)) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg (ec85815_5526_1_797 P)) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.neg ec85815_5526_1_1139 ec85815_5526_1_639) :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (C : OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.Setup P) (f : Real) ↦ ec85815_5526_1_2084 P C f ec85815_5526_1_639 (ec85815_5526_1_797 P) (ec85815_5526_1_1895 P C f) (ec85815_5526_1_3012 P C f)

omit hf hc in
theorem ec85815_5526_1_3046 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (C : OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.Setup P) (f : Real), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 459069005434532) ec85815_5526_1_1139 (ec85815_5526_1_2078 P C f)) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg (ec85815_5526_1_1045 P C f)) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.neg ec85815_5526_1_1139 ec85815_5526_1_616) :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (C : OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.Setup P) (f : Real) ↦ ec85815_5526_1_2084 P C f ec85815_5526_1_616 (ec85815_5526_1_1045 P C f) (ec85815_5526_1_1877 P C f) (ec85815_5526_1_3022 P C f)

omit hf hc in
theorem ec85815_5526_1_3047 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (C : OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.Setup P) (f : Real), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 459069005434532) ec85815_5526_1_1139 (ec85815_5526_1_2078 P C f)) (ec85815_5526_1_1045 P C f) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.pos ec85815_5526_1_1139 ec85815_5526_1_616) :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (C : OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.Setup P) (f : Real) ↦ ec85815_5526_1_2085 P C f ec85815_5526_1_616 (ec85815_5526_1_1045 P C f) (ec85815_5526_1_1877 P C f) (ec85815_5526_1_3022 P C f)

omit hf hc in
theorem ec85815_5526_1_3048 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (C : OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.Setup P) (f : Real), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 459069005434532) ec85815_5526_1_1139 (ec85815_5526_1_2078 P C f) ec85815_5526_1_616 (ec85815_5526_1_1877 P C f) :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (C : OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.Setup P) (f : Real) ↦ ec85815_5526_1_2081 P C f ec85815_5526_1_616 (ec85815_5526_1_1045 P C f) (ec85815_5526_1_1877 P C f) (ec85815_5526_1_3022 P C f)

omit hf hc in
theorem ec85815_5526_1_3055 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (C : OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.Setup P) (f : Real), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 459069005434532) ec85815_5526_1_1139 (ec85815_5526_1_2078 P C f)) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg (ec85815_5526_1_1372 P C f)) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.neg ec85815_5526_1_1139 ec85815_5526_1_587) :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (C : OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.Setup P) (f : Real) ↦ ec85815_5526_1_2084 P C f ec85815_5526_1_587 (ec85815_5526_1_1372 P C f) (ec85815_5526_1_1836 P C) (ec85815_5526_1_3048 P C f)

omit hf hc in
theorem ec85815_5526_1_3056 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (C : OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.Setup P) (f : Real), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 459069005434532) ec85815_5526_1_1139 (ec85815_5526_1_2078 P C f) ec85815_5526_1_587 (ec85815_5526_1_1836 P C) :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (C : OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.Setup P) (f : Real) ↦ ec85815_5526_1_2081 P C f ec85815_5526_1_587 (ec85815_5526_1_1372 P C f) (ec85815_5526_1_1836 P C) (ec85815_5526_1_3048 P C f)

omit hf hc in
theorem ec85815_5526_1_3057 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (C : OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.Setup P) (f : Real), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 459069005434532) ec85815_5526_1_1139 (ec85815_5526_1_2078 P C f)) (ec85815_5526_1_1372 P C f) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.pos ec85815_5526_1_1139 ec85815_5526_1_587) :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (C : OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.Setup P) (f : Real) ↦ ec85815_5526_1_2085 P C f ec85815_5526_1_587 (ec85815_5526_1_1372 P C f) (ec85815_5526_1_1836 P C) (ec85815_5526_1_3048 P C f)

omit hf hc in
theorem ec85815_5526_1_3067 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (C : OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.Setup P) (f : Real), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 459069005434532) ec85815_5526_1_1139 (ec85815_5526_1_2078 P C f)) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg (ec85815_5526_1_189 P C)) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.neg ec85815_5526_1_1139 ec85815_5526_1_567) :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (C : OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.Setup P) (f : Real) ↦ ec85815_5526_1_2084 P C f ec85815_5526_1_567 (ec85815_5526_1_189 P C) (ec85815_5526_1_1822 P C) (ec85815_5526_1_3056 P C f)

omit hf hc in
theorem ec85815_5526_1_3068 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (C : OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.Setup P) (f : Real), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 459069005434532) ec85815_5526_1_1139 (ec85815_5526_1_2078 P C f)) (ec85815_5526_1_189 P C) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.pos ec85815_5526_1_1139 ec85815_5526_1_567) :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (C : OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.Setup P) (f : Real) ↦ ec85815_5526_1_2085 P C f ec85815_5526_1_567 (ec85815_5526_1_189 P C) (ec85815_5526_1_1822 P C) (ec85815_5526_1_3056 P C f)

omit hf hc in
theorem ec85815_5526_1_3069 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (C : OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.Setup P) (f : Real), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 459069005434532) ec85815_5526_1_1139 (ec85815_5526_1_2078 P C f) ec85815_5526_1_567 (ec85815_5526_1_1822 P C) :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (C : OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.Setup P) (f : Real) ↦ ec85815_5526_1_2081 P C f ec85815_5526_1_567 (ec85815_5526_1_189 P C) (ec85815_5526_1_1822 P C) (ec85815_5526_1_3056 P C f)

omit hf hc in
theorem ec85815_5526_1_3079 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (C : OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.Setup P) (f : Real), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 459069005434532) ec85815_5526_1_1139 (ec85815_5526_1_2078 P C f)) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg (ec85815_5526_1_783 P)) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.neg ec85815_5526_1_1139 ec85815_5526_1_553) :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (C : OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.Setup P) (f : Real) ↦ ec85815_5526_1_2084 P C f ec85815_5526_1_553 (ec85815_5526_1_783 P) (ec85815_5526_1_1796 P C) (ec85815_5526_1_3069 P C f)

omit hf hc in
theorem ec85815_5526_1_3080 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (C : OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.Setup P) (f : Real), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 459069005434532) ec85815_5526_1_1139 (ec85815_5526_1_2078 P C f)) (ec85815_5526_1_783 P) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.pos ec85815_5526_1_1139 ec85815_5526_1_553) :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (C : OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.Setup P) (f : Real) ↦ ec85815_5526_1_2085 P C f ec85815_5526_1_553 (ec85815_5526_1_783 P) (ec85815_5526_1_1796 P C) (ec85815_5526_1_3069 P C f)

omit hf hc in
theorem ec85815_5526_1_3081 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (C : OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.Setup P) (f : Real), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 459069005434532) ec85815_5526_1_1139 (ec85815_5526_1_2078 P C f) ec85815_5526_1_553 (ec85815_5526_1_1796 P C) :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (C : OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.Setup P) (f : Real) ↦ ec85815_5526_1_2081 P C f ec85815_5526_1_553 (ec85815_5526_1_783 P) (ec85815_5526_1_1796 P C) (ec85815_5526_1_3069 P C f)

omit hf hc in
theorem ec85815_5526_1_3086 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (C : OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.Setup P) (f : Real), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 459069005434532) ec85815_5526_1_1139 (ec85815_5526_1_2078 P C f)) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg (ec85815_5526_1_937 P C)) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.neg ec85815_5526_1_1139 ec85815_5526_1_518) :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (C : OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.Setup P) (f : Real) ↦ ec85815_5526_1_2084 P C f ec85815_5526_1_518 (ec85815_5526_1_937 P C) (ec85815_5526_1_1728 P) (ec85815_5526_1_3081 P C f)

omit hf hc in
theorem ec85815_5526_1_3087 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (C : OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.Setup P) (f : Real), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 459069005434532) ec85815_5526_1_1139 (ec85815_5526_1_2078 P C f)) (ec85815_5526_1_937 P C) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.pos ec85815_5526_1_1139 ec85815_5526_1_518) :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (C : OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.Setup P) (f : Real) ↦ ec85815_5526_1_2085 P C f ec85815_5526_1_518 (ec85815_5526_1_937 P C) (ec85815_5526_1_1728 P) (ec85815_5526_1_3081 P C f)

omit hf hc in
theorem ec85815_5526_1_3088 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (C : OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.Setup P) (f : Real), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 459069005434532) ec85815_5526_1_1139 (ec85815_5526_1_2078 P C f) ec85815_5526_1_518 (ec85815_5526_1_1728 P) :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (C : OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.Setup P) (f : Real) ↦ ec85815_5526_1_2081 P C f ec85815_5526_1_518 (ec85815_5526_1_937 P C) (ec85815_5526_1_1728 P) (ec85815_5526_1_3081 P C f)

omit hf hc in
theorem ec85815_5526_1_3093 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (C : OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.Setup P) (f : Real), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 459069005434532) ec85815_5526_1_1139 (ec85815_5526_1_2078 P C f) ec85815_5526_1_483 (ec85815_5526_1_1641 P) :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (C : OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.Setup P) (f : Real) ↦ ec85815_5526_1_2081 P C f ec85815_5526_1_483 (ec85815_5526_1_684 P) (ec85815_5526_1_1641 P) (ec85815_5526_1_3088 P C f)

omit hf hc in
theorem ec85815_5526_1_3094 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (C : OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.Setup P) (f : Real), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 459069005434532) ec85815_5526_1_1139 (ec85815_5526_1_2078 P C f)) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg (ec85815_5526_1_684 P)) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.neg ec85815_5526_1_1139 ec85815_5526_1_483) :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (C : OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.Setup P) (f : Real) ↦ ec85815_5526_1_2084 P C f ec85815_5526_1_483 (ec85815_5526_1_684 P) (ec85815_5526_1_1641 P) (ec85815_5526_1_3088 P C f)

omit hf hc in
theorem ec85815_5526_1_3104 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (C : OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.Setup P) (f : Real), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 459069005434532) ec85815_5526_1_1139 (ec85815_5526_1_2078 P C f) ec85815_5526_1_474 (ec85815_5526_1_1524 P) :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (C : OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.Setup P) (f : Real) ↦ ec85815_5526_1_2081 P C f ec85815_5526_1_474 (ec85815_5526_1_705 P) (ec85815_5526_1_1524 P) (ec85815_5526_1_3093 P C f)

omit hf hc in
theorem ec85815_5526_1_3115 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (C : OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.Setup P) (f : Real), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 459069005434532) ec85815_5526_1_1139 (ec85815_5526_1_2078 P C f) ec85815_5526_1_441 (ec85815_5526_1_1452 P) :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (C : OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.Setup P) (f : Real) ↦ ec85815_5526_1_2081 P C f ec85815_5526_1_441 (ec85815_5526_1_103 P) (ec85815_5526_1_1452 P) (ec85815_5526_1_3104 P C f)

omit hf hc in
theorem ec85815_5526_1_3116 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (C : OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.Setup P) (f : Real), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 459069005434532) ec85815_5526_1_1139 (ec85815_5526_1_2078 P C f)) (ec85815_5526_1_103 P) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.pos ec85815_5526_1_1139 ec85815_5526_1_441) :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (C : OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.Setup P) (f : Real) ↦ ec85815_5526_1_2085 P C f ec85815_5526_1_441 (ec85815_5526_1_103 P) (ec85815_5526_1_1452 P) (ec85815_5526_1_3104 P C f)

omit hf hc in
theorem ec85815_5526_1_3123 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (C : OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.Setup P) (f : Real), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 459069005434532) ec85815_5526_1_1139 (ec85815_5526_1_2078 P C f)) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg (ec85815_5526_1_529 P)) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.neg ec85815_5526_1_1139 ec85815_5526_1_411) :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (C : OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.Setup P) (f : Real) ↦ ec85815_5526_1_2084 P C f ec85815_5526_1_411 (ec85815_5526_1_529 P) (ec85815_5526_1_1254 P) (ec85815_5526_1_3115 P C f)

omit hf hc in
theorem ec85815_5526_1_3125 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (C : OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.Setup P) (f : Real), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 459069005434532) ec85815_5526_1_1139 (ec85815_5526_1_2078 P C f) ec85815_5526_1_411 (ec85815_5526_1_1254 P) :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (C : OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.Setup P) (f : Real) ↦ ec85815_5526_1_2081 P C f ec85815_5526_1_411 (ec85815_5526_1_529 P) (ec85815_5526_1_1254 P) (ec85815_5526_1_3115 P C f)

omit hf hc in
theorem ec85815_5526_1_3129 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (C : OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.Setup P) (f : Real), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 459069005434532) ec85815_5526_1_1139 (ec85815_5526_1_2078 P C f)) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg (OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters.X P)) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.neg ec85815_5526_1_1139 ec85815_5526_1_353) :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (C : OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.Setup P) (f : Real) ↦ ec85815_5526_1_2084 P C f ec85815_5526_1_353 (OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters.X P) ec85815_5526_1_1174 (ec85815_5526_1_3125 P C f)

omit hf hc in
theorem ec85815_5526_1_3130 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (C : OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.Setup P) (f : Real), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 459069005434532) ec85815_5526_1_1139 (ec85815_5526_1_2078 P C f)) (OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters.X P) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.pos ec85815_5526_1_1139 ec85815_5526_1_353) :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (C : OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.Setup P) (f : Real) ↦ ec85815_5526_1_2085 P C f ec85815_5526_1_353 (OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters.X P) ec85815_5526_1_1174 (ec85815_5526_1_3125 P C f)

omit hf hc in
theorem ec85815_5526_1_3131 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (C : OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.Setup P) (f : Real), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 459069005434532) ec85815_5526_1_1139 (ec85815_5526_1_2078 P C f) ec85815_5526_1_353 ec85815_5526_1_1174 :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (C : OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.Setup P) (f : Real) ↦ ec85815_5526_1_2081 P C f ec85815_5526_1_353 (OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters.X P) ec85815_5526_1_1174 (ec85815_5526_1_3125 P C f)

omit hf hc in
theorem ec85815_5526_1_3138 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (C : OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.Setup P) (f : Real), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 459069005434532) ec85815_5526_1_1139 (ec85815_5526_1_2078 P C f) ec85815_5526_1_264 ec85815_5526_1_1046 :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (C : OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.Setup P) (f : Real) ↦ ec85815_5526_1_2081 P C f ec85815_5526_1_264 ec85815_5526_1_70 ec85815_5526_1_1046 (ec85815_5526_1_3131 P C f)

omit hf hc in
theorem ec85815_5526_1_3139 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (C : OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.Setup P) (f : Real), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 459069005434532) ec85815_5526_1_1139 (ec85815_5526_1_2078 P C f)) ec85815_5526_1_70 (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.pos ec85815_5526_1_1139 ec85815_5526_1_264) :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (C : OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.Setup P) (f : Real) ↦ ec85815_5526_1_2085 P C f ec85815_5526_1_264 ec85815_5526_1_70 ec85815_5526_1_1046 (ec85815_5526_1_3131 P C f)

omit hf hc in
theorem ec85815_5526_1_3140 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (C : OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.Setup P) (f : Real), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 459069005434532) ec85815_5526_1_1139 (ec85815_5526_1_2078 P C f)) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg ec85815_5526_1_70) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.neg ec85815_5526_1_1139 ec85815_5526_1_264) :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (C : OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.Setup P) (f : Real) ↦ ec85815_5526_1_2084 P C f ec85815_5526_1_264 ec85815_5526_1_70 ec85815_5526_1_1046 (ec85815_5526_1_3131 P C f)

omit hf hc in
theorem ec85815_5526_1_3154 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (C : OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.Setup P) (f : Real), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 459069005434532) ec85815_5526_1_1139 (ec85815_5526_1_2078 P C f) ec85815_5526_1_165 ec85815_5526_1_851 :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (C : OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.Setup P) (f : Real) ↦ ec85815_5526_1_2081 P C f ec85815_5526_1_165 ec85815_5526_1_79 ec85815_5526_1_851 (ec85815_5526_1_3138 P C f)

omit hf hc in
theorem ec85815_5526_1_3155 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (C : OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.Setup P) (f : Real), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 459069005434532) ec85815_5526_1_1139 (ec85815_5526_1_2078 P C f)) ec85815_5526_1_79 (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.pos ec85815_5526_1_1139 ec85815_5526_1_165) :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (C : OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.Setup P) (f : Real) ↦ ec85815_5526_1_2085 P C f ec85815_5526_1_165 ec85815_5526_1_79 ec85815_5526_1_851 (ec85815_5526_1_3138 P C f)

omit hf hc in
theorem ec85815_5526_1_3156 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (C : OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.Setup P) (f : Real), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 459069005434532) ec85815_5526_1_1139 (ec85815_5526_1_2078 P C f)) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg ec85815_5526_1_79) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.neg ec85815_5526_1_1139 ec85815_5526_1_165) :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (C : OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.Setup P) (f : Real) ↦ ec85815_5526_1_2084 P C f ec85815_5526_1_165 ec85815_5526_1_79 ec85815_5526_1_851 (ec85815_5526_1_3138 P C f)

omit hf hc in
theorem ec85815_5526_1_3163 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (C : OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.Setup P) (f : Real), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 459069005434532) ec85815_5526_1_1139 (ec85815_5526_1_2078 P C f)) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg ec85815_5526_1_519) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.neg ec85815_5526_1_1139 ec85815_5526_1_115) :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (C : OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.Setup P) (f : Real) ↦ ec85815_5526_1_2084 P C f ec85815_5526_1_115 ec85815_5526_1_519 ec85815_5526_1_507 (ec85815_5526_1_3154 P C f)

omit hf hc in
theorem ec85815_5526_1_3164 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (C : OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.Setup P) (f : Real), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 459069005434532) ec85815_5526_1_1139 (ec85815_5526_1_2078 P C f) ec85815_5526_1_115 ec85815_5526_1_507 :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (C : OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.Setup P) (f : Real) ↦ ec85815_5526_1_2081 P C f ec85815_5526_1_115 ec85815_5526_1_519 ec85815_5526_1_507 (ec85815_5526_1_3154 P C f)

omit hf hc in
theorem ec85815_5526_1_3176 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (C : OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.Setup P) (f : Real), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 459069005434532) ec85815_5526_1_1139 (ec85815_5526_1_2078 P C f)) ec85815_5526_1_65 (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.pos ec85815_5526_1_1139 ec85815_5526_1_1) :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (C : OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.Setup P) (f : Real) ↦ ec85815_5526_1_2085 P C f ec85815_5526_1_1 ec85815_5526_1_65 ec85815_5526_1_322 (ec85815_5526_1_3164 P C f)

omit hf hc in
theorem ec85815_5526_1_3177 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (C : OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.Setup P) (f : Real), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 459069005434532) ec85815_5526_1_1139 (ec85815_5526_1_2078 P C f) ec85815_5526_1_1 ec85815_5526_1_322 :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (C : OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.Setup P) (f : Real) ↦ ec85815_5526_1_2081 P C f ec85815_5526_1_1 ec85815_5526_1_65 ec85815_5526_1_322 (ec85815_5526_1_3164 P C f)

omit hf hc in
theorem ec85815_5526_1_3178 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (C : OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.Setup P) (f : Real), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 459069005434532) ec85815_5526_1_1139 (ec85815_5526_1_2078 P C f)) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg ec85815_5526_1_65) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.neg ec85815_5526_1_1139 ec85815_5526_1_1) :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (C : OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.Setup P) (f : Real) ↦ ec85815_5526_1_2084 P C f ec85815_5526_1_1 ec85815_5526_1_65 ec85815_5526_1_322 (ec85815_5526_1_3164 P C f)

omit hf hc in
theorem ec85815_5526_1_3192 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (C : OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.Setup P) (f : Real), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 459069005434532) ec85815_5526_1_1139 (ec85815_5526_1_2078 P C f)) ec85815_5526_1_134 (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.pos ec85815_5526_1_1139 (nat_lit 1)) :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (C : OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.Setup P) (f : Real) ↦ ec85815_5526_1_2085 P C f (nat_lit 1) ec85815_5526_1_134 (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.nil (nat_lit 459069005434532)) (ec85815_5526_1_3177 P C f)

end OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport
end
end


