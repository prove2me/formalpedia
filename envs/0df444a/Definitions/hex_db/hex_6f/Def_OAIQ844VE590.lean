-- Prove2me | Definitions.hex_db.hex_6f.Def_OAIQ844VE590
-- name    : OAIQ844VE590
-- status  : Definition
-- author  : @dbenbenn
-- created : 2026-12-17T07:59:35.100477+00:00
-- url     : https://prove2.me/theorems/db6fb21d-9cca-5373-8bf4-cfb80a3e984b
-- title:
--   Definitions bundle OAIQ844VE590 of the split of OpenAI, Vojta's conjecture and strong Bombieri-Lang
-- statement:
--   A definitions bundle of the split of OpenAI's proof of `OAI.NumberTheory.EffectiveVojta.Solvers.solve_correct`, `OAI.NumberTheory.EffectiveVojta.Solvers.prescribed_correct` and `OAI.NumberTheory.EffectiveVojta.Solvers.coverage`, carved from OpenAI's openai/math development (OpenAI, *Vojta's conjecture and strong Bombieri-Lang*, OpenAI Math Release, December 11, 2026, result family 383, [github.com/openai/math](https://github.com/openai/math) at commit 0a7d702, Apache License 2.0) and ported to Lean 4.33.1 and Mathlib 0df444a. The declarations and their proofs are OpenAI's.
--
--   **Contents.** It holds 144 declarations of OpenAI's Lean: 11 definitions and 133 theorems. The definitions and types are `OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.Plan.ec53021_3195_1_175`, `OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.Plan.ec53021_3195_1_258`, `OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.Plan.ec53021_3195_1_329`, `OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.Plan.ec53021_3195_1_365`, `OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.Plan.ec53021_3195_1_428`, `OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.Plan.ec53021_3195_1_443`, `OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.ec53021_1634_1_76`, `OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.ec53021_1634_1_77`, `OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.ec53021_2381_1_63`, `OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.ec53021_2381_1_72`, `OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.ec53021_2381_1_85`.
--
--   **Sources.** They come from these modules of lean/OAI/NumberTheory, in whole or in part: [`EffectiveVojta_Obstruction_NetworkExistence`](https://github.com/openai/math/blob/0a7d702ba75db81ba09de7600adeefcd637588c1/lean/OAI/NumberTheory/EffectiveVojta/Obstruction/NetworkExistence.lean).
--
--   **Imports.** It imports the bundles `OAIQ844VE576`, `OAIQ844VE581`, `OAIQ844VE582` and `OAIQ844VE583` of this split.
--
--   **Imported by** (directly, in this split): the bundle `OAIQ844VE595`.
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
import Definitions.hex_f0.hex_9b.Def_OAIQ844VE576
import Definitions.hex_83.hex_93.Def_OAIQ844VE581
import Definitions.hex_52.hex_41.Def_OAIQ844VE582
import Definitions.hex_ec.hex_1e.Def_OAIQ844VE583

section
-- module Solutions.OAIQ844VE.EffectiveVojta_Obstruction_NetworkExistence
attribute [-instance] _root_.AlgebraicGeometry.AffineSpace.instSmoothOverSchemeInferInstanceOverClass_solutions _root_.AlgebraicGeometry.IsSchemeTheoreticallyDominant.instToImage_solutions _root_.AlgebraicGeometry.Scheme.IdealSheafData.instIsIntegralSubschemeVanishingIdealClosureCarrierCarrierCommRingCatSingletonSet_solutions _root_.AlgebraicGeometry.Scheme.IdealSheafData.instIsReducedSubschemeVanishingIdeal_solutions _root_.AlgebraicGeometry.flat_fromSpecStalk _root_.DualNumber.localRing _root_.OAI.NumberTheory.ABC.Decoder.instFintypeAmbient _root_.OAI.NumberTheory.ABC.Decoder.instFintypeAperture _root_.OAI.NumberTheory.ABC.Scale.instNeZeroNatMstar _root_.OAI.NumberTheory.ABC.Scale.instNeZeroNatN _root_.OAI.NumberTheory.ABC.Scale.instNeZeroNatN_1 _root_.OAI.NumberTheory.Transcendence.Arith.FinPlace.instFintypeAbove _root_.OAI.NumberTheory.Transcendence.Arith.Place.instFintypeAbove _root_.OAI.NumberTheory.Transcendence.Arith.instFintypePPlace _root_.OAI.NumberTheory.Transcendence.Deep.instPreservesLimitsOfShapeArrowLeftFunc_solutions _root_.OAI.NumberTheory.Transcendence.Deep.instPreservesLimitsOfShapeArrowRightFunc_solutions _root_.OAI.NumberTheory.Transcendence.GA.Piece.instMulDeg0 _root_.OAI.NumberTheory.Transcendence.GA.Piece.instNatCastDeg0 _root_.OAI.NumberTheory.Transcendence.GA.Piece.instOneDeg0 _root_.OAI.NumberTheory.Transcendence.GA.Piece.instPowDeg0Nat _root_.OAI.NumberTheory.Transcendence.PrelogSh.instPowOverNat
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

/-!
# Existence of simultaneous transports at the simulation primes

Ordinary box expansion gives a common transport from the initial box
to an intermediate box. From there, expand to the scale of the padding
list, realize the central translation, and return along the translated
expansion. At each helper the second transport agrees with the target
modulo a prime power. Both transports use integer matrices.
-/

noncomputable section

namespace OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport

open OAI.NumberTheory.ABC Decoder Transport Real Filter

attribute [local instance] s_ne_zero

/-! ## Three scales besides those internal to `CentralTransport` -/

variable (P : ProbeParameters)

@[reducible] noncomputable def ec53021_1634_1_76 :
    Nat :=
  Nat.add ec53021_1634_1_42 (nat_lit 0)

@[reducible] noncomputable def ec53021_1634_1_77 :
    Nat :=
  Nat.add (nat_lit 0) ec53021_1634_1_33

theorem ec53021_1634_1_586 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (hub : Real), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 123692951913963068) ec53021_1634_1_211 (ec53021_1634_1_549 P hub)) ec53021_1634_1_20 (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.pos ec53021_1634_1_211 ec53021_1634_1_47) :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (hub : Real) ↦ ec53021_1634_1_550 P hub ec53021_1634_1_47 ec53021_1634_1_20 ec53021_1634_1_131 (ec53021_1634_1_585 P hub)

theorem ec53021_1634_1_588 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (hub : Real), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 123692951913963068) ec53021_1634_1_211 (ec53021_1634_1_549 P hub)) ec53021_1634_1_48 (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.pos ec53021_1634_1_211 ec53021_1634_1_7) :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (hub : Real) ↦ ec53021_1634_1_550 P hub ec53021_1634_1_7 ec53021_1634_1_48 ec53021_1634_1_84 (ec53021_1634_1_587 P hub)

theorem ec53021_1634_1_590 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (hub : Real), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 123692951913963068) ec53021_1634_1_211 (ec53021_1634_1_549 P hub) ec53021_1634_1_211 (ec53021_1634_1_549 P hub) :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (hub : Real) ↦ ec53021_1634_1_551 P hub

theorem ec53021_1634_1_591 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (hub : Real), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 123692951913963068) ec53021_1634_1_211 (ec53021_1634_1_549 P hub) ec53021_1634_1_145 (ec53021_1634_1_419 P) :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (hub : Real) ↦ ec53021_1634_1_574 P hub

theorem ec53021_1634_1_593 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (hub : Real), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 123692951913963068) ec53021_1634_1_211 (ec53021_1634_1_549 P hub) ec53021_1634_1_205 (ec53021_1634_1_466 P) :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (hub : Real) ↦ ec53021_1634_1_566 P hub

theorem ec53021_1634_1_596 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (hub : Real) (d : Nat) (x : Real) (t : OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 123692951913963068) d), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 123692951913963068) ec53021_1634_1_211 (ec53021_1634_1_549 P hub) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 123692951913963068) d) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 123692951913963068) d x t) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 123692951913963068) ec53021_1634_1_211 (ec53021_1634_1_549 P hub)) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg x) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.neg ec53021_1634_1_211 d) :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (hub : Real) ↦ ec53021_1634_1_552 P hub

theorem ec53021_1634_1_601 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (hub : Real), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 123692951913963068) ec53021_1634_1_211 (ec53021_1634_1_549 P hub) ec53021_1634_1_191 (ec53021_1634_1_463 P) :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (hub : Real) ↦ ec53021_1634_1_568 P hub

theorem ec53021_1634_1_606 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (hub : Real), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 123692951913963068) ec53021_1634_1_211 (ec53021_1634_1_549 P hub) ec53021_1634_1_177 (ec53021_1634_1_458 P) :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (hub : Real) ↦ ec53021_1634_1_570 P hub

theorem ec53021_1634_1_609 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (hub : Real), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 123692951913963068) ec53021_1634_1_211 (ec53021_1634_1_549 P hub) ec53021_1634_1_210 (ec53021_1634_1_548 P hub) :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (hub : Real) ↦ ec53021_1634_1_565 P hub

theorem ec53021_1634_1_617 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (hub : Real), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 123692951913963068) ec53021_1634_1_211 (ec53021_1634_1_549 P hub)) ec53021_1634_1_20 (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.pos ec53021_1634_1_211 ec53021_1634_1_47) :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (hub : Real) ↦ ec53021_1634_1_586 P hub

theorem ec53021_1634_1_623 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (hub : Real), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 123692951913963068) ec53021_1634_1_211 (ec53021_1634_1_549 P hub)) ec53021_1634_1_48 (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.pos ec53021_1634_1_211 ec53021_1634_1_7) :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (hub : Real) ↦ ec53021_1634_1_588 P hub

theorem ec53021_1634_1_645 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (hub : Real), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 123692951913963068) ec53021_1634_1_211 (ec53021_1634_1_549 P hub)) ec53021_1634_1_48 (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.pos ec53021_1634_1_211 ec53021_1634_1_7) :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (hub : Real) ↦ ec53021_1634_1_623 P hub

theorem ec53021_1634_1_646 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (hub : Real), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 123692951913963068) ec53021_1634_1_211 (ec53021_1634_1_549 P hub) ec53021_1634_1_107 ec53021_1634_1_335 :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (hub : Real) ↦ ec53021_1634_1_615 P hub

theorem ec53021_1634_1_647 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (hub : Real), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 123692951913963068) ec53021_1634_1_211 (ec53021_1634_1_549 P hub)) ec53021_1634_1_20 (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.pos ec53021_1634_1_211 ec53021_1634_1_47) :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (hub : Real) ↦ ec53021_1634_1_617 P hub

theorem ec53021_1634_1_648 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (hub : Real), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 123692951913963068) ec53021_1634_1_211 (ec53021_1634_1_549 P hub) ec53021_1634_1_177 (ec53021_1634_1_458 P) :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (hub : Real) ↦ ec53021_1634_1_606 P hub

theorem ec53021_1634_1_650 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (hub : Real), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 123692951913963068) ec53021_1634_1_211 (ec53021_1634_1_549 P hub) ec53021_1634_1_145 (ec53021_1634_1_419 P) :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (hub : Real) ↦ ec53021_1634_1_591 P hub

theorem ec53021_1634_1_652 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (hub : Real), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 123692951913963068) ec53021_1634_1_211 (ec53021_1634_1_549 P hub) ec53021_1634_1_210 (ec53021_1634_1_548 P hub) :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (hub : Real) ↦ ec53021_1634_1_609 P hub

theorem ec53021_1634_1_654 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (hub : Real), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 123692951913963068) ec53021_1634_1_211 (ec53021_1634_1_549 P hub) ec53021_1634_1_205 (ec53021_1634_1_466 P) :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (hub : Real) ↦ ec53021_1634_1_593 P hub

theorem ec53021_1634_1_655 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (hub : Real), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 123692951913963068) ec53021_1634_1_211 (ec53021_1634_1_549 P hub) ec53021_1634_1_191 (ec53021_1634_1_463 P) :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (hub : Real) ↦ ec53021_1634_1_601 P hub

theorem ec53021_1634_1_658 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (hub : Real), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 123692951913963068) ec53021_1634_1_211 (ec53021_1634_1_549 P hub) ec53021_1634_1_211 (ec53021_1634_1_549 P hub) :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (hub : Real) ↦ ec53021_1634_1_590 P hub

theorem ec53021_1634_1_659 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (hub : Real) (d : Nat) (x : Real) (t : OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 123692951913963068) d), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 123692951913963068) ec53021_1634_1_211 (ec53021_1634_1_549 P hub) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 123692951913963068) d) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 123692951913963068) d x t) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 123692951913963068) ec53021_1634_1_211 (ec53021_1634_1_549 P hub)) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg x) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.neg ec53021_1634_1_211 d) :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (hub : Real) ↦ ec53021_1634_1_596 P hub

theorem ec53021_1634_1_660 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (hub : Real), @LE.le.{0} Real Real.instLE (ec53021_1634_1_129 P) hub → @LE.le.{0} Real Real.instLE hub (ec53021_1634_1_222 P) → And (@LT.lt.{0} Real Real.instLT ec53021_1634_1_51 hub) (@LE.le.{0} Real Real.instLE hub (ec53021_1634_1_209 P)) :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (hub : Real) (lo : @LE.le.{0} Real Real.instLE (ec53021_1634_1_129 P) hub) (hi : @LE.le.{0} Real Real.instLE hub (ec53021_1634_1_222 P)) ↦ @And.intro (@LT.lt.{0} Real Real.instLT ec53021_1634_1_51 hub) (@LE.le.{0} Real Real.instLE hub (ec53021_1634_1_209 P)) (@Classical.byContradiction (@LT.lt.{0} Real Real.instLT ec53021_1634_1_51 hub) fun (h : Not (@LT.lt.{0} Real Real.instLT ec53021_1634_1_51 hub)) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.finish (nat_lit 4) ec53021_1634_1_16 (ec53021_1634_1_150 P) (Nat.add ec53021_1634_1_76 ec53021_1634_1_77) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.sum (ec53021_1634_1_175 P) ec53021_1634_1_76 ec53021_1634_1_77 Bool.false Bool.true (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.ofLE (ec53021_1634_1_175 P) (ec53021_1634_1_129 P) OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.zero ec53021_1634_1_42 (nat_lit 0) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.atomM (nat_lit 4) ec53021_1634_1_16 (ec53021_1634_1_150 P) (nat_lit 1) (ec53021_1634_1_129 P) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.nil (nat_lit 4)) (ec53021_1634_1_174 P)) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.zeroP (ec53021_1634_1_175 P)) (OAI.NumberTheory.Transcendence.Arith.Scl.chainWW (ec53021_1634_1_129 P) hub OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.zero lo (ec53021_1634_1_75 hub h))) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.ofLT (ec53021_1634_1_175 P) OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.zero (ec53021_1634_1_129 P) (nat_lit 0) ec53021_1634_1_33 (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.zeroM (ec53021_1634_1_175 P)) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.atomP (nat_lit 4) ec53021_1634_1_16 (ec53021_1634_1_150 P) (nat_lit 1) (ec53021_1634_1_129 P) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.nil (nat_lit 4)) (ec53021_1634_1_174 P)) (ec53021_1634_1_474 P))) (@Eq.refl.{1} Bool Bool.true)) (@Classical.byContradiction (@LE.le.{0} Real Real.instLE hub (ec53021_1634_1_209 P)) fun (h : Not (@LE.le.{0} Real Real.instLE hub (ec53021_1634_1_209 P))) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.finish (nat_lit 123692951913963068) ec53021_1634_1_211 (ec53021_1634_1_549 P hub) (Nat.add ec53021_1634_1_475 ec53021_1634_1_477) (ec53021_1634_1_644 P hub ec53021_1634_1_475 ec53021_1634_1_477 Bool.true Bool.true (ec53021_1634_1_644 P hub ec53021_1634_1_461 ec53021_1634_1_468 Bool.true Bool.false (ec53021_1634_1_644 P hub ec53021_1634_1_410 ec53021_1634_1_430 Bool.true Bool.true (ec53021_1634_1_644 P hub ec53021_1634_1_398 ec53021_1634_1_250 Bool.false Bool.true (ec53021_1634_1_630 P hub ec53021_1634_1_396 Bool.false (nat_lit 3199) (ec53021_1634_1_656 P hub (ec53021_1634_1_547 hub) (ec53021_1634_1_231 P) ec53021_1634_1_320 ec53021_1634_1_330 (ec53021_1634_1_659 P hub ec53021_1634_1_205 (ec53021_1634_1_547 hub) (ec53021_1634_1_466 P) (ec53021_1634_1_652 P hub)) (ec53021_1634_1_629 P hub ec53021_1634_1_210 (ec53021_1634_1_231 P) (ec53021_1634_1_649 P hub) (ec53021_1634_1_658 P hub)) (OAI.NumberTheory.Transcendence.Arith.Scl.liftLe Bool.false hub (ec53021_1634_1_222 P) hi (OAI.NumberTheory.Transcendence.Arith.Scl.chainSW OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.zero (ec53021_1634_1_129 P) hub (ec53021_1634_1_474 P) lo)))) (ec53021_1634_1_630 P hub ec53021_1634_1_243 Bool.true (nat_lit 8356297759544466) (ec53021_1634_1_625 P hub OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.zero ec53021_1634_1_48 (nat_lit 0) ec53021_1634_1_228 (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.zeroM (ec53021_1634_1_628 P hub)) (ec53021_1634_1_645 P hub) OAI.NumberTheory.Transcendence.Arith.Scl.Rules.one_rule))) (ec53021_1634_1_644 P hub ec53021_1634_1_344 ec53021_1634_1_417 Bool.true Bool.false (ec53021_1634_1_630 P hub ec53021_1634_1_340 Bool.true (nat_lit 121577471863542) (ec53021_1634_1_625 P hub (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale (nat_lit 69) ec53021_1634_1_48) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale (nat_lit 100) ec53021_1634_1_136) ec53021_1634_1_236 ec53021_1634_1_256 (ec53021_1634_1_653 P hub ec53021_1634_1_48 ec53021_1634_1_224 (nat_lit 69) (ec53021_1634_1_659 P hub ec53021_1634_1_7 ec53021_1634_1_48 ec53021_1634_1_84 (ec53021_1634_1_587 P hub))) (ec53021_1634_1_640 P hub ec53021_1634_1_136 ec53021_1634_1_249 (nat_lit 100) (ec53021_1634_1_629 P hub ec53021_1634_1_65 ec53021_1634_1_136 ec53021_1634_1_178 (ec53021_1634_1_583 P hub))) OAI.NumberTheory.Transcendence.Arith.Scl.Rules.log_two_false.1)) (ec53021_1634_1_644 P hub ec53021_1634_1_357 ec53021_1634_1_365 Bool.false Bool.false (ec53021_1634_1_630 P hub ec53021_1634_1_355 Bool.false (nat_lit 31039999) (ec53021_1634_1_656 P hub (ec53021_1634_1_130 P) (OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters.X P) ec53021_1634_1_264 ec53021_1634_1_271 (ec53021_1634_1_659 P hub ec53021_1634_1_107 (ec53021_1634_1_130 P) ec53021_1634_1_335 (ec53021_1634_1_634 P hub)) (ec53021_1634_1_643 P hub) (ec53021_1634_1_6 P).1)) (ec53021_1634_1_630 P hub ec53021_1634_1_360 Bool.false (nat_lit 2034237439999) (ec53021_1634_1_657 P hub (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale (nat_lit 300) (ec53021_1634_1_40 P)) (ec53021_1634_1_138 P) ec53021_1634_1_284 ec53021_1634_1_274 (ec53021_1634_1_653 P hub (ec53021_1634_1_40 P) ec53021_1634_1_280 (nat_lit 300) (ec53021_1634_1_659 P hub ec53021_1634_1_124 (ec53021_1634_1_40 P) (ec53021_1634_1_401 P) (ec53021_1634_1_575 P hub))) (ec53021_1634_1_629 P hub ec53021_1634_1_115 (ec53021_1634_1_138 P) (ec53021_1634_1_380 P) (ec53021_1634_1_642 P hub)) (ec53021_1634_1_41 P ec53021_1634_1_31 (@Eq.refl.{1} Bool Bool.true)).2.2.1))))) (ec53021_1634_1_644 P hub ec53021_1634_1_437 ec53021_1634_1_453 Bool.false Bool.false (ec53021_1634_1_644 P hub ec53021_1634_1_371 ec53021_1634_1_421 Bool.false Bool.false (ec53021_1634_1_630 P hub ec53021_1634_1_367 Bool.false (nat_lit 3199) (ec53021_1634_1_657 P hub (ec53021_1634_1_165 P) (ec53021_1634_1_181 P) ec53021_1634_1_289 ec53021_1634_1_286 (ec53021_1634_1_659 P hub ec53021_1634_1_145 (ec53021_1634_1_165 P) (ec53021_1634_1_419 P) (ec53021_1634_1_633 P hub)) (ec53021_1634_1_629 P hub ec53021_1634_1_133 (ec53021_1634_1_181 P) (ec53021_1634_1_407 P) (ec53021_1634_1_650 P hub)) (ec53021_1634_1_171 P).2)) (ec53021_1634_1_644 P hub ec53021_1634_1_372 ec53021_1634_1_366 Bool.false Bool.false (ec53021_1634_1_630 P hub ec53021_1634_1_368 Bool.false (nat_lit 3199) (ec53021_1634_1_641 P hub (ec53021_1634_1_142 P) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale (nat_lit 214) (ec53021_1634_1_40 P)) ec53021_1634_1_291 ec53021_1634_1_285 (ec53021_1634_1_659 P hub ec53021_1634_1_149 (ec53021_1634_1_142 P) (ec53021_1634_1_425 P) (ec53021_1634_1_627 P hub)) (ec53021_1634_1_640 P hub (ec53021_1634_1_40 P) ec53021_1634_1_279 (nat_lit 214) (ec53021_1634_1_638 P hub)) (ec53021_1634_1_110 P).2.1)) (ec53021_1634_1_630 P hub ec53021_1634_1_364 Bool.false (nat_lit 3199) (ec53021_1634_1_657 P hub (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale (nat_lit 10000) (OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters.X P)) (ec53021_1634_1_165 P) ec53021_1634_1_277 ec53021_1634_1_288 (ec53021_1634_1_653 P hub (OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters.X P) ec53021_1634_1_267 (nat_lit 10000) (ec53021_1634_1_659 P hub ec53021_1634_1_113 (OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters.X P) (ec53021_1634_1_362 P) (ec53021_1634_1_578 P hub))) (ec53021_1634_1_629 P hub ec53021_1634_1_145 (ec53021_1634_1_165 P) (ec53021_1634_1_419 P) (ec53021_1634_1_633 P hub)) (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.Scale.linear (ec53021_1634_1_165 P) (OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters.X P) Bool.false (nat_lit 10000) (nat_lit 0) (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.Scale.left ec53021_1634_1_120 (OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters.X P) Bool.false (nat_lit 10000) (nat_lit 1) (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.Scale.nat (nat_lit 10000)))))))) (ec53021_1634_1_644 P hub ec53021_1634_1_388 ec53021_1634_1_420 Bool.false Bool.false (ec53021_1634_1_630 P hub ec53021_1634_1_385 Bool.false (nat_lit 3199) (ec53021_1634_1_657 P hub (ec53021_1634_1_182 P) (ec53021_1634_1_190 P) ec53021_1634_1_308 ec53021_1634_1_296 (ec53021_1634_1_659 P hub ec53021_1634_1_188 (ec53021_1634_1_182 P) (ec53021_1634_1_459 P) (ec53021_1634_1_655 P hub)) (ec53021_1634_1_629 P hub ec53021_1634_1_169 (ec53021_1634_1_190 P) (ec53021_1634_1_455 P) (ec53021_1634_1_648 P hub)) (ec53021_1634_1_183 P).2)) (ec53021_1634_1_644 P hub ec53021_1634_1_375 ec53021_1634_1_363 Bool.false Bool.false (ec53021_1634_1_630 P hub ec53021_1634_1_373 Bool.false (nat_lit 3199) (ec53021_1634_1_657 P hub (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg (ec53021_1634_1_28 P)) (ec53021_1634_1_182 P) ec53021_1634_1_276 ec53021_1634_1_307 (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.negM (ec53021_1634_1_628 P hub) (ec53021_1634_1_28 P) ec53021_1634_1_276 (ec53021_1634_1_640 P hub (OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters.X P) ec53021_1634_1_271 (nat_lit 300) (ec53021_1634_1_643 P hub))) (ec53021_1634_1_629 P hub ec53021_1634_1_188 (ec53021_1634_1_182 P) (ec53021_1634_1_459 P) (ec53021_1634_1_655 P hub)) (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.Scale.linear (ec53021_1634_1_182 P) (OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters.X P) Bool.true (nat_lit 300) (nat_lit 0) (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.Scale.left ec53021_1634_1_141 (OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters.X P) Bool.true (nat_lit 300) (nat_lit 1) (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.Scale.negate ec53021_1634_1_126 Bool.false (nat_lit 300) (nat_lit 1) (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.Scale.nat (nat_lit 300))))))) (ec53021_1634_1_630 P hub ec53021_1634_1_359 Bool.false (nat_lit 610271231315199) (ec53021_1634_1_657 P hub ec53021_1634_1_24 ec53021_1634_1_160 ec53021_1634_1_220 ec53021_1634_1_312 (ec53021_1634_1_659 P hub (nat_lit 1) ec53021_1634_1_24 (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.nil (nat_lit 123692951913963068)) (ec53021_1634_1_637 P hub)) (ec53021_1634_1_629 P hub ec53021_1634_1_191 ec53021_1634_1_160 (ec53021_1634_1_463 P) (ec53021_1634_1_632 P hub)) (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.Scale.liftUnit Bool.false ec53021_1634_1_151 Bool.false (nat_lit 1000000) (nat_lit 1) ec53021_1634_1_147))))))) (ec53021_1634_1_644 P hub ec53021_1634_1_464 ec53021_1634_1_469 Bool.false Bool.true (ec53021_1634_1_644 P hub ec53021_1634_1_418 ec53021_1634_1_436 Bool.false Bool.false (ec53021_1634_1_644 P hub ec53021_1634_1_389 ec53021_1634_1_341 Bool.false Bool.false (ec53021_1634_1_630 P hub ec53021_1634_1_386 Bool.false (nat_lit 610271231315199) (ec53021_1634_1_657 P hub (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.add ec53021_1634_1_59 ec53021_1634_1_30) ec53021_1634_1_24 ec53021_1634_1_342 ec53021_1634_1_221 (ec53021_1634_1_626 P hub ec53021_1634_1_59 ec53021_1634_1_30 ec53021_1634_1_247 ec53021_1634_1_253 (ec53021_1634_1_653 P hub ec53021_1634_1_20 ec53021_1634_1_238 (nat_lit 6) (ec53021_1634_1_659 P hub ec53021_1634_1_47 ec53021_1634_1_20 ec53021_1634_1_131 (ec53021_1634_1_585 P hub))) (ec53021_1634_1_659 P hub ec53021_1634_1_85 ec53021_1634_1_30 ec53021_1634_1_278 (ec53021_1634_1_636 P hub))) (ec53021_1634_1_629 P hub (nat_lit 1) ec53021_1634_1_24 (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.nil (nat_lit 123692951913963068)) (ec53021_1634_1_637 P hub)) (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.Scale.Kproduct Bool.false (nat_lit 1000000) (nat_lit 6) (nat_lit 2) (nat_lit 15625) (@Eq.refl.{1} Bool Bool.true) (@Eq.refl.{1} Bool Bool.true)))) (ec53021_1634_1_630 P hub ec53021_1634_1_338 Bool.false (nat_lit 3661627387887999) (ec53021_1634_1_657 P hub ec53021_1634_1_136 ec53021_1634_1_20 ec53021_1634_1_246 ec53021_1634_1_237 (ec53021_1634_1_639 P hub) (ec53021_1634_1_647 P hub) (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.Scale.K2 Bool.false)))) (ec53021_1634_1_644 P hub ec53021_1634_1_353 ec53021_1634_1_423 Bool.false Bool.false (ec53021_1634_1_630 P hub ec53021_1634_1_350 Bool.false (nat_lit 610271231315199) (ec53021_1634_1_657 P hub (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale (nat_lit 6) ec53021_1634_1_25) ec53021_1634_1_30 ec53021_1634_1_265 ec53021_1634_1_252 (ec53021_1634_1_653 P hub ec53021_1634_1_25 ec53021_1634_1_262 (nat_lit 6) (ec53021_1634_1_659 P hub ec53021_1634_1_99 ec53021_1634_1_25 ec53021_1634_1_305 (ec53021_1634_1_646 P hub))) (ec53021_1634_1_629 P hub ec53021_1634_1_85 ec53021_1634_1_30 ec53021_1634_1_278 (ec53021_1634_1_636 P hub)) (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.Scale.Kpower Bool.false (nat_lit 15625) (nat_lit 6) (nat_lit 5) (@Eq.refl.{1} Bool Bool.true)))) (ec53021_1634_1_644 P hub ec53021_1634_1_352 ec53021_1634_1_393 Bool.false Bool.false (ec53021_1634_1_630 P hub ec53021_1634_1_349 Bool.false (nat_lit 14303231983949) (ec53021_1634_1_656 P hub (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale (nat_lit 594) ec53021_1634_1_136) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale (nat_lit 256) ec53021_1634_1_25) ec53021_1634_1_257 ec53021_1634_1_266 (ec53021_1634_1_653 P hub ec53021_1634_1_136 ec53021_1634_1_246 (nat_lit 594) (ec53021_1634_1_639 P hub)) (ec53021_1634_1_640 P hub ec53021_1634_1_25 ec53021_1634_1_259 (nat_lit 256) (ec53021_1634_1_629 P hub ec53021_1634_1_99 ec53021_1634_1_25 ec53021_1634_1_305 (ec53021_1634_1_646 P hub))) (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.Scale.enclose Bool.false (nat_lit 5) (nat_lit 256) (nat_lit 594) (nat_lit 595) (@Eq.refl.{1} Bool Bool.true) (@Eq.refl.{1} Bool Bool.true)).1)) (ec53021_1634_1_630 P hub ec53021_1634_1_392 Bool.false (nat_lit 610271231315199) (ec53021_1634_1_656 P hub ec53021_1634_1_160 (ec53021_1634_1_60 P) ec53021_1634_1_314 ec53021_1634_1_317 (ec53021_1634_1_659 P hub ec53021_1634_1_191 ec53021_1634_1_160 (ec53021_1634_1_463 P) (ec53021_1634_1_632 P hub)) (ec53021_1634_1_629 P hub ec53021_1634_1_196 (ec53021_1634_1_60 P) (ec53021_1634_1_465 P) (ec53021_1634_1_654 P hub)) (OAI.NumberTheory.Transcendence.Arith.Scl.liftLe Bool.false ec53021_1634_1_151 (ec53021_1634_1_46 P) (ec53021_1634_1_163 P) ec53021_1634_1_472)))))) (ec53021_1634_1_644 P hub ec53021_1634_1_456 ec53021_1634_1_462 Bool.true Bool.true (ec53021_1634_1_644 P hub ec53021_1634_1_377 ec53021_1634_1_426 Bool.false Bool.true (ec53021_1634_1_630 P hub ec53021_1634_1_374 Bool.false (nat_lit 3199) (ec53021_1634_1_656 P hub (ec53021_1634_1_181 P) (ec53021_1634_1_29 P) ec53021_1634_1_283 ec53021_1634_1_300 (ec53021_1634_1_659 P hub ec53021_1634_1_133 (ec53021_1634_1_181 P) (ec53021_1634_1_407 P) (ec53021_1634_1_650 P hub)) (ec53021_1634_1_629 P hub ec53021_1634_1_177 (ec53021_1634_1_29 P) (ec53021_1634_1_458 P) (ec53021_1634_1_635 P hub)) (OAI.NumberTheory.Transcendence.Arith.Scl.liftLe Bool.false (ec53021_1634_1_172 P) (OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters.H P) (ec53021_1634_1_17 P) (ec53021_1634_1_173 P)))) (ec53021_1634_1_644 P hub ec53021_1634_1_399 ec53021_1634_1_382 Bool.true Bool.false (ec53021_1634_1_630 P hub ec53021_1634_1_397 Bool.true (nat_lit 31039999) (ec53021_1634_1_625 P hub (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale (nat_lit 65536) (ec53021_1634_1_138 P)) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.add (ec53021_1634_1_130 P) ec53021_1634_1_78) ec53021_1634_1_281 ec53021_1634_1_345 (ec53021_1634_1_653 P hub (ec53021_1634_1_138 P) ec53021_1634_1_273 (nat_lit 65536) (ec53021_1634_1_659 P hub ec53021_1634_1_115 (ec53021_1634_1_138 P) (ec53021_1634_1_380 P) (ec53021_1634_1_642 P hub))) (ec53021_1634_1_651 P hub (ec53021_1634_1_130 P) ec53021_1634_1_78 ec53021_1634_1_263 ec53021_1634_1_235 (ec53021_1634_1_629 P hub ec53021_1634_1_107 (ec53021_1634_1_130 P) ec53021_1634_1_335 (ec53021_1634_1_634 P hub)) (ec53021_1634_1_640 P hub ec53021_1634_1_48 ec53021_1634_1_228 (nat_lit 1048576) (ec53021_1634_1_645 P hub))) ((OAI.NumberTheory.Transcendence.Arith.Scl.Rules.log_rules Bool.false (ec53021_1634_1_130 P)).2.1 (ec53021_1634_1_27 P ec53021_1634_1_31 (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.powEven (nat_lit 150))).1))) (ec53021_1634_1_630 P hub ec53021_1634_1_378 Bool.false (nat_lit 610271231315199) (ec53021_1634_1_656 P hub (ec53021_1634_1_60 P) (ec53021_1634_1_40 P) ec53021_1634_1_316 ec53021_1634_1_279 (ec53021_1634_1_659 P hub ec53021_1634_1_196 (ec53021_1634_1_60 P) (ec53021_1634_1_465 P) (ec53021_1634_1_654 P hub)) (ec53021_1634_1_638 P hub) (OAI.NumberTheory.Transcendence.Arith.Scl.liftLe Bool.false (ec53021_1634_1_46 P) (ec53021_1634_1_0 P) (ec53021_1634_1_8 P) (ec53021_1634_1_473 P)))))) (ec53021_1634_1_644 P hub ec53021_1634_1_391 ec53021_1634_1_454 Bool.true Bool.false (ec53021_1634_1_630 P hub ec53021_1634_1_390 Bool.true (nat_lit 3199) (ec53021_1634_1_625 P hub (ec53021_1634_1_213 P) (ec53021_1634_1_547 hub) ec53021_1634_1_295 ec53021_1634_1_323 (ec53021_1634_1_659 P hub ec53021_1634_1_161 (ec53021_1634_1_213 P) (ec53021_1634_1_431 P) (ec53021_1634_1_631 P hub)) (ec53021_1634_1_629 P hub ec53021_1634_1_205 (ec53021_1634_1_547 hub) (ec53021_1634_1_466 P) (ec53021_1634_1_652 P hub)) (OAI.NumberTheory.Transcendence.Arith.Scl.liftLt Bool.false (ec53021_1634_1_209 P) hub (OAI.NumberTheory.Transcendence.Arith.Scl.Asym.realNLe hub (ec53021_1634_1_209 P) h) (ec53021_1634_1_370 P)))) (ec53021_1634_1_644 P hub ec53021_1634_1_409 ec53021_1634_1_406 Bool.false Bool.false (ec53021_1634_1_630 P hub ec53021_1634_1_408 Bool.false (nat_lit 3199) (ec53021_1634_1_657 P hub (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.add (ec53021_1634_1_190 P) (ec53021_1634_1_29 P)) (ec53021_1634_1_213 P) ec53021_1634_1_383 ec53021_1634_1_293 (ec53021_1634_1_626 P hub (ec53021_1634_1_190 P) (ec53021_1634_1_29 P) ec53021_1634_1_297 ec53021_1634_1_304 (ec53021_1634_1_659 P hub ec53021_1634_1_169 (ec53021_1634_1_190 P) (ec53021_1634_1_455 P) (ec53021_1634_1_648 P hub)) (ec53021_1634_1_659 P hub ec53021_1634_1_177 (ec53021_1634_1_29 P) (ec53021_1634_1_458 P) (ec53021_1634_1_635 P hub))) (ec53021_1634_1_629 P hub ec53021_1634_1_161 (ec53021_1634_1_213 P) (ec53021_1634_1_431 P) (ec53021_1634_1_631 P hub)) ((ec53021_1634_1_195 P).2.2.2.2.2.2.2.2.2.2.1 (ec53021_1634_1_370 P)))) (ec53021_1634_1_630 P hub ec53021_1634_1_404 Bool.false (nat_lit 3199) (ec53021_1634_1_641 P hub (ec53021_1634_1_231 P) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.add (ec53021_1634_1_142 P) ec53021_1634_1_20) ec53021_1634_1_331 ec53021_1634_1_356 (ec53021_1634_1_659 P hub ec53021_1634_1_210 (ec53021_1634_1_231 P) (ec53021_1634_1_649 P hub) (ec53021_1634_1_658 P hub)) (ec53021_1634_1_651 P hub (ec53021_1634_1_142 P) ec53021_1634_1_20 ec53021_1634_1_290 ec53021_1634_1_237 (ec53021_1634_1_629 P hub ec53021_1634_1_149 (ec53021_1634_1_142 P) (ec53021_1634_1_425 P) (ec53021_1634_1_627 P hub)) (ec53021_1634_1_647 P hub)) ((OAI.NumberTheory.Transcendence.Arith.Scl.Rules.Scale.lift Bool.false (ec53021_1634_1_222 P) (ec53021_1634_1_129 P) Bool.false (nat_lit 2) (nat_lit 1) (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.Scale.left ec53021_1634_1_119 (ec53021_1634_1_129 P) Bool.false (nat_lit 2) (nat_lit 1) (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.Scale.nat (nat_lit 2))) (@Eq.refl.{1} Bool Bool.true)).1 (ec53021_1634_1_474 P))))))))) (@Eq.refl.{1} Bool Bool.true))

theorem ec53021_1634_1_661 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (hub : Real), (@Exists.{1} Nat fun (t : Nat) ↦ @Eq.{1} Real hub (ec53021_1634_1_52 P (OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.start P) t)) → And (@LE.le.{0} Real Real.instLE (ec53021_1634_1_129 P) hub) (@LE.le.{0} Real Real.instLE hub (ec53021_1634_1_222 P)) → Nonempty.{1} (OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.Plan P) :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (hub : Real) (grid : @Exists.{1} Nat fun (t : Nat) ↦ @Eq.{1} Real hub (ec53021_1634_1_52 P (OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.start P) t)) (right : And (@LE.le.{0} Real Real.instLE (ec53021_1634_1_129 P) hub) (@LE.le.{0} Real Real.instLE hub (ec53021_1634_1_222 P))) ↦ @And.casesOn.{0} (@LE.le.{0} Real Real.instLE (ec53021_1634_1_129 P) hub) (@LE.le.{0} Real Real.instLE hub (ec53021_1634_1_222 P)) (fun (x : And (@LE.le.{0} Real Real.instLE (ec53021_1634_1_129 P) hub) (@LE.le.{0} Real Real.instLE hub (ec53021_1634_1_222 P))) ↦ Nonempty.{1} (OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.Plan P)) right fun (lo : @LE.le.{0} Real Real.instLE (ec53021_1634_1_129 P) hub) (hi : @LE.le.{0} Real Real.instLE hub (ec53021_1634_1_222 P)) ↦ @Exists.casesOn.{1} Real (fun (v : Real) ↦ And (@Exists.{1} Nat fun (t : Nat) ↦ @Eq.{1} Real v (ec53021_1634_1_52 P hub t)) (And (@LE.le.{0} Real Real.instLE (ec53021_1634_1_137 P) v) (@LE.le.{0} Real Real.instLE v (ec53021_1634_1_226 P)))) (fun (x : @Exists.{1} Real fun (v : Real) ↦ And (@Exists.{1} Nat fun (t : Nat) ↦ @Eq.{1} Real v (ec53021_1634_1_52 P hub t)) (And (@LE.le.{0} Real Real.instLE (ec53021_1634_1_137 P) v) (@LE.le.{0} Real Real.instLE v (ec53021_1634_1_226 P)))) ↦ Nonempty.{1} (OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.Plan P)) (@OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.cross P hub (ec53021_1634_1_137 P) (@And.left (@LT.lt.{0} Real Real.instLT ec53021_1634_1_51 hub) (@LE.le.{0} Real Real.instLE hub (ec53021_1634_1_137 P)) (ec53021_1634_1_660 P hub lo hi)) (@And.right (@LT.lt.{0} Real Real.instLT ec53021_1634_1_51 hub) (@LE.le.{0} Real Real.instLE hub (ec53021_1634_1_137 P)) (ec53021_1634_1_660 P hub lo hi))) fun (pad : Real) (h : And (@Exists.{1} Nat fun (t : Nat) ↦ @Eq.{1} Real pad (ec53021_1634_1_52 P hub t)) (And (@LE.le.{0} Real Real.instLE (ec53021_1634_1_137 P) pad) (@LE.le.{0} Real Real.instLE pad (ec53021_1634_1_226 P)))) ↦ @And.casesOn.{0} (@Exists.{1} Nat fun (t : Nat) ↦ @Eq.{1} Real pad (ec53021_1634_1_52 P hub t)) (And (@LE.le.{0} Real Real.instLE (ec53021_1634_1_137 P) pad) (@LE.le.{0} Real Real.instLE pad (ec53021_1634_1_226 P))) (fun (x : And (@Exists.{1} Nat fun (t : Nat) ↦ @Eq.{1} Real pad (ec53021_1634_1_52 P hub t)) (And (@LE.le.{0} Real Real.instLE (ec53021_1634_1_137 P) pad) (@LE.le.{0} Real Real.instLE pad (ec53021_1634_1_226 P)))) ↦ Nonempty.{1} (OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.Plan P)) h fun (grid' : @Exists.{1} Nat fun (t : Nat) ↦ @Eq.{1} Real pad (ec53021_1634_1_52 P hub t)) (right : And (@LE.le.{0} Real Real.instLE (ec53021_1634_1_137 P) pad) (@LE.le.{0} Real Real.instLE pad (ec53021_1634_1_226 P))) ↦ @And.casesOn.{0} (@LE.le.{0} Real Real.instLE (ec53021_1634_1_137 P) pad) (@LE.le.{0} Real Real.instLE pad (ec53021_1634_1_226 P)) (fun (x : And (@LE.le.{0} Real Real.instLE (ec53021_1634_1_137 P) pad) (@LE.le.{0} Real Real.instLE pad (ec53021_1634_1_226 P))) ↦ Nonempty.{1} (OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.Plan P)) right fun (lo' : @LE.le.{0} Real Real.instLE (ec53021_1634_1_137 P) pad) (hi' : @LE.le.{0} Real Real.instLE pad (ec53021_1634_1_226 P)) ↦ @Nonempty.intro.{1} (OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.Plan P) (@OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.Plan.mk P hub pad grid grid' lo hi lo' hi')

theorem ec53021_1634_1_662 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (hub : Real), And (@Exists.{1} Nat fun (t : Nat) ↦ @Eq.{1} Real hub (ec53021_1634_1_52 P (OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.start P) t)) (And (@LE.le.{0} Real Real.instLE (ec53021_1634_1_129 P) hub) (@LE.le.{0} Real Real.instLE hub (ec53021_1634_1_222 P))) → Nonempty.{1} (OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.Plan P) :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (hub : Real) (h : And (@Exists.{1} Nat fun (t : Nat) ↦ @Eq.{1} Real hub (ec53021_1634_1_52 P (OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.start P) t)) (And (@LE.le.{0} Real Real.instLE (ec53021_1634_1_129 P) hub) (@LE.le.{0} Real Real.instLE hub (ec53021_1634_1_222 P)))) ↦ @And.casesOn.{0} (@Exists.{1} Nat fun (t : Nat) ↦ @Eq.{1} Real hub (ec53021_1634_1_52 P (OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.start P) t)) (And (@LE.le.{0} Real Real.instLE (ec53021_1634_1_129 P) hub) (@LE.le.{0} Real Real.instLE hub (ec53021_1634_1_222 P))) (fun (x : And (@Exists.{1} Nat fun (t : Nat) ↦ @Eq.{1} Real hub (ec53021_1634_1_52 P (OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.start P) t)) (And (@LE.le.{0} Real Real.instLE (ec53021_1634_1_129 P) hub) (@LE.le.{0} Real Real.instLE hub (ec53021_1634_1_222 P)))) ↦ Nonempty.{1} (OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.Plan P)) h (ec53021_1634_1_661 P hub)

set_option maxRecDepth 4000000 in
set_option maxHeartbeats 2000000 in
theorem plan : Nonempty (Plan P) := by
  exact (ec53021_1634_1_546 P (ec53021_1634_1_662 P))

@[reducible] noncomputable def ec53021_2381_1_63 :
    Nat :=
  ec53021_2381_1_39 ec53021_2381_1_10

@[reducible] noncomputable def ec53021_2381_1_72 :
    Nat :=
  Nat.add (nat_lit 0) ec53021_2381_1_63

theorem ec53021_2381_1_83 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters), And (@LT.lt.{0} Real Real.instLT (@OfNat.ofNat.{0} Real (nat_lit 0) (@Zero.toOfNat0.{0} Real Real.instZero)) (ec53021_2381_1_0 P) → @LT.lt.{0} Real Real.instLT (@OfNat.ofNat.{0} Real (nat_lit 0) (@Zero.toOfNat0.{0} Real Real.instZero)) (@HPow.hPow.{0, 0, 0} Real Nat Real (@instHPow.{0, 0} Real Nat (@NPow.toPow.{0} Real (@Monoid.toNPow.{0} Real Real.instMonoid))) (ec53021_2381_1_0 P) ec53021_2381_1_27)) (And (@Eq.{1} Real (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.true (@HPow.hPow.{0, 0, 0} Real Nat Real (@instHPow.{0, 0} Real Nat (@NPow.toPow.{0} Real (@Monoid.toNPow.{0} Real Real.instMonoid))) (ec53021_2381_1_0 P) ec53021_2381_1_27)) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale ec53021_2381_1_27 (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.true (ec53021_2381_1_0 P)))) (@LE.le.{0} Real Real.instLE (@OfNat.ofNat.{0} Real (nat_lit 0) (@Zero.toOfNat0.{0} Real Real.instZero)) (ec53021_2381_1_0 P) → @LE.le.{0} Real Real.instLE (ec53021_2381_1_0 P) (@OfNat.ofNat.{0} Real (nat_lit 0) (@Zero.toOfNat0.{0} Real Real.instZero)) → @Eq.{1} Real (@HPow.hPow.{0, 0, 0} Real Nat Real (@instHPow.{0, 0} Real Nat (@NPow.toPow.{0} Real (@Monoid.toNPow.{0} Real Real.instMonoid))) (ec53021_2381_1_0 P) ec53021_2381_1_27) (@OfNat.ofNat.{0} Real (nat_lit 0) (@Zero.toOfNat0.{0} Real Real.instZero)))) :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) ↦ (ec53021_2381_1_20 P ec53021_2381_1_27 (@Eq.refl.{1} Bool Bool.true)).2

@[reducible] noncomputable def ec53021_2381_1_85 :
    Nat :=
  Nat.mul (Nat.succ (nat_lit 999)) ec53021_2381_1_72

theorem ec53021_2381_1_86 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters), @Eq.{1} Real (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.true (@HPow.hPow.{0, 0, 0} Real Nat Real (@instHPow.{0, 0} Real Nat (@NPow.toPow.{0} Real (@Monoid.toNPow.{0} Real Real.instMonoid))) (ec53021_2381_1_0 P) ec53021_2381_1_22)) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale ec53021_2381_1_22 (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.true (ec53021_2381_1_0 P))) :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) ↦ (ec53021_2381_1_84 P).2.1

theorem ec53021_2381_1_384 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (n : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec53021_2381_1_366 P) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg ec53021_2381_1_14) ec53021_2381_1_190 → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec53021_2381_1_366 P) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale n ec53021_2381_1_14)) (Nat.mul n ec53021_2381_1_190) :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) ↦ ec53021_2381_1_377 P ec53021_2381_1_14 ec53021_2381_1_190

theorem ec53021_2381_1_385 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (n : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec53021_2381_1_366 P) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg ec53021_2381_1_11) ec53021_2381_1_211 → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec53021_2381_1_366 P) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale n ec53021_2381_1_11)) (Nat.mul n ec53021_2381_1_211) :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) ↦ ec53021_2381_1_377 P ec53021_2381_1_11 ec53021_2381_1_211

theorem ec53021_2381_1_414 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 17814448) ec53021_2381_1_123 (ec53021_2381_1_364 P)) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg ec53021_2381_1_11) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.neg ec53021_2381_1_123 ec53021_2381_1_120) :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) ↦ ec53021_2381_1_369 P ec53021_2381_1_120 ec53021_2381_1_11 (ec53021_2381_1_361 P) (ec53021_2381_1_367 P)

theorem ec53021_2381_1_418 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters), @LE.le.{0} Real Real.instLE (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.true (ec53021_2381_1_18 P)) (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.true (ec53021_2381_1_0 P)) :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.liftLe Bool.true (ec53021_2381_1_18 P) (ec53021_2381_1_0 P) (OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters.s_hi P) (ec53021_2381_1_416 P)

theorem ec53021_2381_1_421 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters), @Eq.{1} Real (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.true (ec53021_2381_1_172 P)) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.add (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.true (ec53021_2381_1_103 P)) (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.Scale.K Bool.true (nat_lit 1000) (nat_lit 1))) :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) ↦ (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.Scale.lift Bool.true (ec53021_2381_1_172 P) (ec53021_2381_1_103 P) Bool.false (nat_lit 1000) (nat_lit 1) (ec53021_2381_1_169 P) (@Eq.refl.{1} Bool Bool.true)).1 (ec53021_2381_1_419 P)

theorem ec53021_2381_1_428 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 17814448) ec53021_2381_1_123 (ec53021_2381_1_364 P)) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg ec53021_2381_1_14) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.neg ec53021_2381_1_123 ec53021_2381_1_106) :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) ↦ ec53021_2381_1_369 P ec53021_2381_1_106 ec53021_2381_1_14 (ec53021_2381_1_353 P) (ec53021_2381_1_426 P)

theorem ec53021_2381_1_438 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 17814448) ec53021_2381_1_123 (ec53021_2381_1_364 P)) (ec53021_2381_1_23 P) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.pos ec53021_2381_1_123 ec53021_2381_1_73) :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) ↦ ec53021_2381_1_368 P ec53021_2381_1_73 (ec53021_2381_1_23 P) (ec53021_2381_1_295 P) (ec53021_2381_1_435 P)

theorem ec53021_2381_1_444 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 17814448) ec53021_2381_1_123 (ec53021_2381_1_364 P)) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg ec53021_2381_1_104) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.neg ec53021_2381_1_123 ec53021_2381_1_2) :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) ↦ ec53021_2381_1_369 P ec53021_2381_1_2 ec53021_2381_1_104 ec53021_2381_1_67 (ec53021_2381_1_442 P)

theorem ec53021_2381_1_448 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec53021_2381_1_366 P) ec53021_2381_1_104 ec53021_2381_1_134 → @Eq.{1} Real ec53021_2381_1_104 ec53021_2381_1_32 → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec53021_2381_1_366 P) (Nat.add ec53021_2381_1_130 ec53021_2381_1_134) Bool.false :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) ↦ ec53021_2381_1_375 P ec53021_2381_1_32 ec53021_2381_1_104 ec53021_2381_1_130 ec53021_2381_1_134 (ec53021_2381_1_369 P (nat_lit 1) ec53021_2381_1_32 (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.nil (nat_lit 17814448)) (ec53021_2381_1_445 P))

theorem ec53021_2381_1_449 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec53021_2381_1_366 P) ec53021_2381_1_42 ec53021_2381_1_216 → @LE.le.{0} Real Real.instLE ec53021_2381_1_113 ec53021_2381_1_42 → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec53021_2381_1_366 P) (Nat.add ec53021_2381_1_139 ec53021_2381_1_216) Bool.false :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) ↦ ec53021_2381_1_378 P ec53021_2381_1_113 ec53021_2381_1_42 ec53021_2381_1_139 ec53021_2381_1_216 (ec53021_2381_1_377 P ec53021_2381_1_104 ec53021_2381_1_135 (nat_lit 594) (ec53021_2381_1_444 P))

theorem ec53021_2381_1_453 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters), @LT.lt.{0} Real Real.instLT OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.zero ec53021_2381_1_32 → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec53021_2381_1_366 P) (Nat.add (nat_lit 0) ec53021_2381_1_129) Bool.true :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) ↦ ec53021_2381_1_373 P OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.zero ec53021_2381_1_32 (nat_lit 0) ec53021_2381_1_129 (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.zeroM (ec53021_2381_1_366 P)) (ec53021_2381_1_368 P (nat_lit 1) ec53021_2381_1_32 (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.nil (nat_lit 17814448)) (ec53021_2381_1_445 P))

theorem ec53021_2381_1_454 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec53021_2381_1_366 P) (Nat.add (nat_lit 0) ec53021_2381_1_129) Bool.true :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) ↦ ec53021_2381_1_453 P OAI.NumberTheory.Transcendence.Arith.Scl.Rules.one_rule

theorem ec53021_2381_1_456 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec53021_2381_1_366 P) (Nat.mul (Nat.succ (nat_lit 1634549)) ec53021_2381_1_133) Bool.true :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) ↦ ec53021_2381_1_376 P ec53021_2381_1_133 Bool.true (nat_lit 1634549) (ec53021_2381_1_454 P)

theorem ec53021_2381_1_458 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec53021_2381_1_366 P) ec53021_2381_1_231 Bool.false → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec53021_2381_1_366 P) (Nat.add ec53021_2381_1_141 ec53021_2381_1_231) (Bool.or Bool.true Bool.false) :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) ↦ ec53021_2381_1_371 P ec53021_2381_1_141 ec53021_2381_1_231 Bool.true Bool.false (ec53021_2381_1_456 P)

theorem ec53021_2381_1_462 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec53021_2381_1_366 P) (Nat.add ec53021_2381_1_293 ec53021_2381_1_296) (Bool.or Bool.false Bool.false) :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) ↦ ec53021_2381_1_371 P ec53021_2381_1_293 ec53021_2381_1_296 Bool.false Bool.false (ec53021_2381_1_376 P ec53021_2381_1_290 Bool.false (nat_lit 49151) (ec53021_2381_1_375 P ec53021_2381_1_35 ec53021_2381_1_13 ec53021_2381_1_217 ec53021_2381_1_201 (ec53021_2381_1_385 P (nat_lit 10) (ec53021_2381_1_414 P)) (ec53021_2381_1_368 P ec53021_2381_1_112 ec53021_2381_1_13 (ec53021_2381_1_354 P) (ec53021_2381_1_423 P)) ec53021_2381_1_54)) (ec53021_2381_1_376 P ec53021_2381_1_291 Bool.false (nat_lit 255) (ec53021_2381_1_375 P ec53021_2381_1_37 ec53021_2381_1_16 ec53021_2381_1_220 ec53021_2381_1_208 (ec53021_2381_1_385 P (nat_lit 3) (ec53021_2381_1_414 P)) (ec53021_2381_1_368 P ec53021_2381_1_119 ec53021_2381_1_16 (ec53021_2381_1_357 P) (ec53021_2381_1_415 P)) ec53021_2381_1_55))

theorem ec53021_2381_1_463 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters), @Eq.{1} Real ec53021_2381_1_12 ec53021_2381_1_74 → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec53021_2381_1_366 P) (Nat.add ec53021_2381_1_286 ec53021_2381_1_185) Bool.false :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) ↦ ec53021_2381_1_375 P ec53021_2381_1_74 ec53021_2381_1_12 ec53021_2381_1_286 ec53021_2381_1_185 (ec53021_2381_1_374 P ec53021_2381_1_33 ec53021_2381_1_16 ec53021_2381_1_195 ec53021_2381_1_206 (ec53021_2381_1_384 P (nat_lit 3) (ec53021_2381_1_428 P)) (ec53021_2381_1_369 P ec53021_2381_1_119 ec53021_2381_1_16 (ec53021_2381_1_357 P) (ec53021_2381_1_415 P))) (ec53021_2381_1_368 P ec53021_2381_1_99 ec53021_2381_1_12 (ec53021_2381_1_350 P) (ec53021_2381_1_427 P))

theorem ec53021_2381_1_464 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec53021_2381_1_366 P) (Nat.add ec53021_2381_1_286 ec53021_2381_1_185) Bool.false :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) ↦ ec53021_2381_1_463 P ec53021_2381_1_79

theorem ec53021_2381_1_465 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters), @LE.le.{0} Real Real.instLE ec53021_2381_1_113 ec53021_2381_1_42 → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec53021_2381_1_366 P) (Nat.add ec53021_2381_1_139 ec53021_2381_1_216) Bool.false :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) ↦ ec53021_2381_1_449 P (ec53021_2381_1_372 P ec53021_2381_1_11 ec53021_2381_1_210 (nat_lit 256) (ec53021_2381_1_368 P ec53021_2381_1_120 ec53021_2381_1_11 (ec53021_2381_1_361 P) (ec53021_2381_1_367 P)))

theorem ec53021_2381_1_466 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec53021_2381_1_366 P) (Nat.add ec53021_2381_1_139 ec53021_2381_1_216) Bool.false :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) ↦ ec53021_2381_1_465 P ec53021_2381_1_80

theorem ec53021_2381_1_467 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters), @Eq.{1} Real ec53021_2381_1_147 ec53021_2381_1_17 → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec53021_2381_1_366 P) (Nat.add ec53021_2381_1_177 ec53021_2381_1_160) Bool.false :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) ↦ ec53021_2381_1_375 P ec53021_2381_1_17 ec53021_2381_1_147 ec53021_2381_1_177 ec53021_2381_1_160 (ec53021_2381_1_369 P ec53021_2381_1_91 ec53021_2381_1_17 (ec53021_2381_1_346 P) (ec53021_2381_1_430 P)) (ec53021_2381_1_368 P ec53021_2381_1_81 ec53021_2381_1_147 (ec53021_2381_1_310 P) (ec53021_2381_1_434 P))

theorem ec53021_2381_1_468 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec53021_2381_1_366 P) (Nat.add ec53021_2381_1_177 ec53021_2381_1_160) Bool.false :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) ↦ ec53021_2381_1_467 P ec53021_2381_1_236

theorem ec53021_2381_1_471 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec53021_2381_1_366 P) (Nat.mul (Nat.succ (nat_lit 255)) ec53021_2381_1_321) Bool.false :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) ↦ ec53021_2381_1_376 P ec53021_2381_1_321 Bool.false (nat_lit 255) (ec53021_2381_1_464 P)

theorem ec53021_2381_1_472 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec53021_2381_1_366 P) (Nat.mul (Nat.succ (nat_lit 1922)) ec53021_2381_1_275) Bool.false :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) ↦ ec53021_2381_1_376 P ec53021_2381_1_275 Bool.false (nat_lit 1922) (ec53021_2381_1_466 P)

theorem ec53021_2381_1_473 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec53021_2381_1_366 P) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.add (ec53021_2381_1_109 P) ec53021_2381_1_12)) (Nat.add ec53021_2381_1_153 ec53021_2381_1_186) :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) ↦ ec53021_2381_1_374 P (ec53021_2381_1_109 P) ec53021_2381_1_12 ec53021_2381_1_153 ec53021_2381_1_186 (ec53021_2381_1_369 P ec53021_2381_1_65 (ec53021_2381_1_109 P) (ec53021_2381_1_259 P) (ec53021_2381_1_437 P)) (ec53021_2381_1_369 P ec53021_2381_1_99 ec53021_2381_1_12 (ec53021_2381_1_350 P) (ec53021_2381_1_427 P))

theorem ec53021_2381_1_477 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec53021_2381_1_366 P) (Nat.mul (Nat.succ (nat_lit 49151)) ec53021_2381_1_272) Bool.false :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) ↦ ec53021_2381_1_376 P ec53021_2381_1_272 Bool.false (nat_lit 49151) (ec53021_2381_1_468 P)

theorem ec53021_2381_1_478 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec53021_2381_1_366 P) ec53021_2381_1_268 Bool.false → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec53021_2381_1_366 P) (Nat.add ec53021_2381_1_277 ec53021_2381_1_268) (Bool.or Bool.false Bool.false) :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) ↦ ec53021_2381_1_371 P ec53021_2381_1_277 ec53021_2381_1_268 Bool.false Bool.false (ec53021_2381_1_472 P)

theorem ec53021_2381_1_479 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec53021_2381_1_366 P) ec53021_2381_1_269 Bool.false → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec53021_2381_1_366 P) (Nat.add ec53021_2381_1_322 ec53021_2381_1_269) (Bool.or Bool.false Bool.false) :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) ↦ ec53021_2381_1_371 P ec53021_2381_1_322 ec53021_2381_1_269 Bool.false Bool.false (ec53021_2381_1_471 P)

theorem ec53021_2381_1_480 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec53021_2381_1_366 P) (ec53021_2381_1_181 P) ec53021_2381_1_170 → @Eq.{1} Real (ec53021_2381_1_181 P) (ec53021_2381_1_121 P) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec53021_2381_1_366 P) (Nat.add ec53021_2381_1_270 ec53021_2381_1_170) Bool.false :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) ↦ ec53021_2381_1_375 P (ec53021_2381_1_121 P) (ec53021_2381_1_181 P) ec53021_2381_1_270 ec53021_2381_1_170 (ec53021_2381_1_473 P)

theorem ec53021_2381_1_481 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters), @Eq.{1} Real ec53021_2381_1_14 ec53021_2381_1_104 → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec53021_2381_1_366 P) (Nat.add ec53021_2381_1_135 ec53021_2381_1_189) Bool.false :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) ↦ ec53021_2381_1_375 P ec53021_2381_1_104 ec53021_2381_1_14 ec53021_2381_1_135 ec53021_2381_1_189 (ec53021_2381_1_444 P) (ec53021_2381_1_368 P ec53021_2381_1_106 ec53021_2381_1_14 (ec53021_2381_1_353 P) (ec53021_2381_1_426 P))

theorem ec53021_2381_1_482 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec53021_2381_1_366 P) (Nat.add ec53021_2381_1_135 ec53021_2381_1_189) Bool.false :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) ↦ ec53021_2381_1_481 P (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.Scale.K2 Bool.true)

theorem ec53021_2381_1_483 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters), @Eq.{1} Real ec53021_2381_1_17 ec53021_2381_1_69 → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec53021_2381_1_366 P) (Nat.add ec53021_2381_1_285 ec53021_2381_1_174) Bool.false :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) ↦ ec53021_2381_1_375 P ec53021_2381_1_69 ec53021_2381_1_17 ec53021_2381_1_285 ec53021_2381_1_174 (ec53021_2381_1_374 P ec53021_2381_1_41 ec53021_2381_1_13 ec53021_2381_1_198 ec53021_2381_1_199 (ec53021_2381_1_384 P (nat_lit 10) (ec53021_2381_1_428 P)) (ec53021_2381_1_369 P ec53021_2381_1_112 ec53021_2381_1_13 (ec53021_2381_1_354 P) (ec53021_2381_1_423 P))) (ec53021_2381_1_368 P ec53021_2381_1_91 ec53021_2381_1_17 (ec53021_2381_1_346 P) (ec53021_2381_1_430 P))

theorem ec53021_2381_1_484 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec53021_2381_1_366 P) (Nat.add ec53021_2381_1_285 ec53021_2381_1_174) Bool.false :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) ↦ ec53021_2381_1_483 P ec53021_2381_1_78

theorem ec53021_2381_1_485 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec53021_2381_1_366 P) ec53021_2381_1_320 Bool.false → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec53021_2381_1_366 P) (Nat.add ec53021_2381_1_273 ec53021_2381_1_320) (Bool.or Bool.false Bool.false) :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) ↦ ec53021_2381_1_371 P ec53021_2381_1_273 ec53021_2381_1_320 Bool.false Bool.false (ec53021_2381_1_477 P)

theorem ec53021_2381_1_490 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec53021_2381_1_366 P) (Nat.mul (Nat.succ (nat_lit 492287)) ec53021_2381_1_263) Bool.false :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) ↦ ec53021_2381_1_376 P ec53021_2381_1_263 Bool.false (nat_lit 492287) (ec53021_2381_1_482 P)

theorem ec53021_2381_1_491 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec53021_2381_1_366 P) (Nat.mul (Nat.succ (nat_lit 49151)) ec53021_2381_1_319) Bool.false :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) ↦ ec53021_2381_1_376 P ec53021_2381_1_319 Bool.false (nat_lit 49151) (ec53021_2381_1_484 P)

theorem ec53021_2381_1_492 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters), @LE.le.{0} Real Real.instLE ec53021_2381_1_147 (ec53021_2381_1_23 P) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec53021_2381_1_366 P) (Nat.add ec53021_2381_1_161 ec53021_2381_1_156) Bool.false :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) ↦ ec53021_2381_1_378 P ec53021_2381_1_147 (ec53021_2381_1_23 P) ec53021_2381_1_161 ec53021_2381_1_156 (ec53021_2381_1_369 P ec53021_2381_1_81 ec53021_2381_1_147 (ec53021_2381_1_310 P) (ec53021_2381_1_434 P)) (ec53021_2381_1_438 P)

theorem ec53021_2381_1_498 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters), @LT.lt.{0} Real Real.instLT (ec53021_2381_1_181 P) (ec53021_2381_1_116 P) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec53021_2381_1_366 P) (Nat.add ec53021_2381_1_166 ec53021_2381_1_137) Bool.true :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) ↦ ec53021_2381_1_373 P (ec53021_2381_1_181 P) (ec53021_2381_1_116 P) ec53021_2381_1_166 ec53021_2381_1_137 (ec53021_2381_1_369 P ec53021_2381_1_87 (ec53021_2381_1_181 P) (ec53021_2381_1_335 P) (ec53021_2381_1_433 P)) (ec53021_2381_1_368 P ec53021_2381_1_28 (ec53021_2381_1_116 P) ec53021_2381_1_143 (ec53021_2381_1_441 P))

theorem ec53021_2381_1_499 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec53021_2381_1_366 P) (Nat.add ec53021_2381_1_161 ec53021_2381_1_156) Bool.false :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) ↦ ec53021_2381_1_492 P (ec53021_2381_1_422 P)

theorem ec53021_2381_1_500 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters), @Eq.{1} Real (ec53021_2381_1_109 P) (ec53021_2381_1_48 P) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec53021_2381_1_366 P) (Nat.add ec53021_2381_1_159 ec53021_2381_1_149) Bool.false :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) ↦ ec53021_2381_1_375 P (ec53021_2381_1_48 P) (ec53021_2381_1_109 P) ec53021_2381_1_159 ec53021_2381_1_149 (ec53021_2381_1_377 P (ec53021_2381_1_23 P) ec53021_2381_1_154 (nat_lit 196) (ec53021_2381_1_369 P ec53021_2381_1_73 (ec53021_2381_1_23 P) (ec53021_2381_1_295 P) (ec53021_2381_1_435 P))) (ec53021_2381_1_368 P ec53021_2381_1_65 (ec53021_2381_1_109 P) (ec53021_2381_1_259 P) (ec53021_2381_1_437 P))

theorem ec53021_2381_1_501 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters), @LE.le.{0} Real Real.instLE (ec53021_2381_1_49 P) (ec53021_2381_1_23 P) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec53021_2381_1_366 P) (Nat.add ec53021_2381_1_142 ec53021_2381_1_156) Bool.false :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) ↦ ec53021_2381_1_378 P (ec53021_2381_1_49 P) (ec53021_2381_1_23 P) ec53021_2381_1_142 ec53021_2381_1_156 (ec53021_2381_1_369 P ec53021_2381_1_53 (ec53021_2381_1_49 P) (ec53021_2381_1_232 P) (ec53021_2381_1_439 P)) (ec53021_2381_1_438 P)

theorem ec53021_2381_1_502 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec53021_2381_1_366 P) (Nat.add ec53021_2381_1_159 ec53021_2381_1_149) Bool.false :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) ↦ ec53021_2381_1_500 P (ec53021_2381_1_86 P)

theorem ec53021_2381_1_507 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec53021_2381_1_366 P) (Nat.mul (Nat.succ (nat_lit 49151)) ec53021_2381_1_264) Bool.false :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) ↦ ec53021_2381_1_376 P ec53021_2381_1_264 Bool.false (nat_lit 49151) (ec53021_2381_1_499 P)

theorem ec53021_2381_1_508 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec53021_2381_1_366 P) (Nat.mul (Nat.succ (nat_lit 255)) ec53021_2381_1_257) Bool.false :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) ↦ ec53021_2381_1_376 P ec53021_2381_1_257 Bool.false (nat_lit 255) (ec53021_2381_1_502 P)

theorem ec53021_2381_1_514 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec53021_2381_1_366 P) (Nat.add ec53021_2381_1_142 ec53021_2381_1_156) Bool.false :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) ↦ ec53021_2381_1_501 P (ec53021_2381_1_418 P)

theorem ec53021_2381_1_518 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec53021_2381_1_366 P) (Nat.mul (Nat.succ (nat_lit 1023)) ec53021_2381_1_250) Bool.false :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) ↦ ec53021_2381_1_376 P ec53021_2381_1_250 Bool.false (nat_lit 1023) (ec53021_2381_1_514 P)

theorem ec53021_2381_1_523 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters), @Eq.{1} Real (ec53021_2381_1_116 P) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale (nat_lit 4) (ec53021_2381_1_49 P)) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec53021_2381_1_366 P) (Nat.add ec53021_2381_1_138 ec53021_2381_1_150) Bool.false :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.ofEq (ec53021_2381_1_366 P) (ec53021_2381_1_116 P) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale (nat_lit 4) (ec53021_2381_1_49 P)) ec53021_2381_1_138 ec53021_2381_1_150 (ec53021_2381_1_369 P ec53021_2381_1_28 (ec53021_2381_1_116 P) ec53021_2381_1_143 (ec53021_2381_1_441 P)) (ec53021_2381_1_372 P (ec53021_2381_1_49 P) ec53021_2381_1_145 (nat_lit 4) (ec53021_2381_1_368 P ec53021_2381_1_53 (ec53021_2381_1_49 P) (ec53021_2381_1_232 P) (ec53021_2381_1_439 P)))

theorem ec53021_2381_1_524 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec53021_2381_1_366 P) (Nat.add ec53021_2381_1_138 ec53021_2381_1_150) Bool.false :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) ↦ ec53021_2381_1_523 P (ec53021_2381_1_51 P ec53021_2381_1_19 (@Eq.refl.{1} Bool Bool.true)).2.2.1

theorem ec53021_2381_1_527 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec53021_2381_1_366 P) ec53021_2381_1_314 Bool.false → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec53021_2381_1_366 P) (Nat.add ec53021_2381_1_252 ec53021_2381_1_314) (Bool.or Bool.false Bool.false) :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) ↦ ec53021_2381_1_371 P ec53021_2381_1_252 ec53021_2381_1_314 Bool.false Bool.false (ec53021_2381_1_518 P)

theorem ec53021_2381_1_528 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec53021_2381_1_366 P) (Nat.mul (Nat.succ (nat_lit 255)) ec53021_2381_1_246) Bool.false :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) ↦ ec53021_2381_1_376 P ec53021_2381_1_246 Bool.false (nat_lit 255) (ec53021_2381_1_524 P)

theorem ec53021_2381_1_532 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec53021_2381_1_366 P) ec53021_2381_1_265 Bool.false → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec53021_2381_1_366 P) (Nat.add ec53021_2381_1_249 ec53021_2381_1_265) (Bool.or Bool.false Bool.false) :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) ↦ ec53021_2381_1_371 P ec53021_2381_1_249 ec53021_2381_1_265 Bool.false Bool.false (ec53021_2381_1_528 P)

theorem ec53021_2381_1_533 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters), @Eq.{1} Real (ec53021_2381_1_181 P) (ec53021_2381_1_121 P) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec53021_2381_1_366 P) (Nat.add ec53021_2381_1_270 ec53021_2381_1_170) Bool.false :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) ↦ ec53021_2381_1_480 P (ec53021_2381_1_368 P ec53021_2381_1_87 (ec53021_2381_1_181 P) (ec53021_2381_1_335 P) (ec53021_2381_1_433 P))

theorem ec53021_2381_1_534 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters), @Eq.{1} Real ec53021_2381_1_104 ec53021_2381_1_32 → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec53021_2381_1_366 P) (Nat.add ec53021_2381_1_130 ec53021_2381_1_134) Bool.false :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) ↦ ec53021_2381_1_448 P (ec53021_2381_1_368 P ec53021_2381_1_2 ec53021_2381_1_104 ec53021_2381_1_67 (ec53021_2381_1_442 P))

theorem ec53021_2381_1_535 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec53021_2381_1_366 P) (Nat.add ec53021_2381_1_130 ec53021_2381_1_134) Bool.false :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) ↦ ec53021_2381_1_534 P ec53021_2381_1_131

theorem ec53021_2381_1_543 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec53021_2381_1_366 P) (Nat.mul (Nat.succ (nat_lit 1634549)) ec53021_2381_1_228) Bool.false :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) ↦ ec53021_2381_1_376 P ec53021_2381_1_228 Bool.false (nat_lit 1634549) (ec53021_2381_1_535 P)

theorem ec53021_2381_1_552 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec53021_2381_1_366 P) (Nat.add ec53021_2381_1_270 ec53021_2381_1_170) Bool.false :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) ↦ ec53021_2381_1_533 P (ec53021_2381_1_421 P)

theorem ec53021_2381_1_558 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec53021_2381_1_366 P) (Nat.mul (Nat.succ (nat_lit 255)) ec53021_2381_1_311) Bool.false :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) ↦ ec53021_2381_1_376 P ec53021_2381_1_311 Bool.false (nat_lit 255) (ec53021_2381_1_552 P)

theorem ec53021_2381_1_573 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec53021_2381_1_398 P) (Nat.add ec53021_2381_1_230 ec53021_2381_1_192) Bool.false :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) ↦ ec53021_2381_1_569 P (ec53021_2381_1_418 P)

theorem ec53021_2381_1_578 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec53021_2381_1_398 P) (Nat.mul (Nat.succ (nat_lit 767)) ec53021_2381_1_297) Bool.false :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) ↦ ec53021_2381_1_408 P ec53021_2381_1_297 Bool.false (nat_lit 767) (ec53021_2381_1_573 P)

theorem ec53021_2381_1_580 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec53021_2381_1_398 P) ec53021_2381_1_173 Bool.true → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec53021_2381_1_398 P) (Nat.add ec53021_2381_1_302 ec53021_2381_1_173) (Bool.or Bool.false Bool.true) :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) ↦ ec53021_2381_1_401 P ec53021_2381_1_302 ec53021_2381_1_173 Bool.false Bool.true (ec53021_2381_1_578 P)

theorem ec53021_2381_1_582 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec53021_2381_1_398 P) (Nat.add ec53021_2381_1_224 ec53021_2381_1_197) Bool.false :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) ↦ ec53021_2381_1_581 P (ec53021_2381_1_86 P)

theorem ec53021_2381_1_583 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec53021_2381_1_366 P) (Nat.add ec53021_2381_1_322 ec53021_2381_1_269) (Bool.or Bool.false Bool.false) :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) ↦ ec53021_2381_1_479 P (ec53021_2381_1_490 P)

theorem ec53021_2381_1_584 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec53021_2381_1_366 P) (Nat.add ec53021_2381_1_273 ec53021_2381_1_320) (Bool.or Bool.false Bool.false) :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) ↦ ec53021_2381_1_485 P (ec53021_2381_1_491 P)

theorem ec53021_2381_1_585 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec53021_2381_1_398 P) (Nat.mul (Nat.succ (nat_lit 255)) ec53021_2381_1_294) Bool.false :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) ↦ ec53021_2381_1_408 P ec53021_2381_1_294 Bool.false (nat_lit 255) (ec53021_2381_1_582 P)

theorem ec53021_2381_1_587 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec53021_2381_1_366 P) ec53021_2381_1_342 Bool.false → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec53021_2381_1_366 P) (Nat.add ec53021_2381_1_344 ec53021_2381_1_342) (Bool.or Bool.false Bool.false) :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) ↦ ec53021_2381_1_371 P ec53021_2381_1_344 ec53021_2381_1_342 Bool.false Bool.false (ec53021_2381_1_583 P)

theorem ec53021_2381_1_588 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec53021_2381_1_366 P) (Nat.add ec53021_2381_1_277 ec53021_2381_1_268) (Bool.or Bool.false Bool.false) :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) ↦ ec53021_2381_1_478 P (ec53021_2381_1_507 P)

theorem ec53021_2381_1_589 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec53021_2381_1_366 P) ec53021_2381_1_341 Bool.false → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec53021_2381_1_366 P) (Nat.add ec53021_2381_1_334 ec53021_2381_1_341) (Bool.or Bool.false Bool.false) :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) ↦ ec53021_2381_1_371 P ec53021_2381_1_334 ec53021_2381_1_341 Bool.false Bool.false (ec53021_2381_1_588 P)

theorem ec53021_2381_1_590 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec53021_2381_1_366 P) (Nat.add ec53021_2381_1_141 ec53021_2381_1_231) (Bool.or Bool.true Bool.false) :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) ↦ ec53021_2381_1_458 P (ec53021_2381_1_543 P)

theorem ec53021_2381_1_593 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec53021_2381_1_398 P) (Nat.add ec53021_2381_1_212 ec53021_2381_1_306) Bool.false :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) ↦ ec53021_2381_1_591 P (ec53021_2381_1_421 P)

theorem ec53021_2381_1_594 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec53021_2381_1_398 P) (Nat.mul (Nat.succ (nat_lit 255)) ec53021_2381_1_333) Bool.false :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) ↦ ec53021_2381_1_408 P ec53021_2381_1_333 Bool.false (nat_lit 255) (ec53021_2381_1_593 P)

theorem ec53021_2381_1_596 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec53021_2381_1_398 P) (Nat.add ec53021_2381_1_202 ec53021_2381_1_184) Bool.false :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) ↦ ec53021_2381_1_595 P (ec53021_2381_1_83 P).2.1

theorem ec53021_2381_1_598 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec53021_2381_1_398 P) (Nat.mul (Nat.succ (nat_lit 255)) ec53021_2381_1_279) Bool.false :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) ↦ ec53021_2381_1_408 P ec53021_2381_1_279 Bool.false (nat_lit 255) (ec53021_2381_1_596 P)

theorem ec53021_2381_1_599 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec53021_2381_1_366 P) (Nat.add ec53021_2381_1_249 ec53021_2381_1_265) (Bool.or Bool.false Bool.false) :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) ↦ ec53021_2381_1_532 P (ec53021_2381_1_508 P)

theorem ec53021_2381_1_600 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec53021_2381_1_366 P) ec53021_2381_1_345 Bool.false → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec53021_2381_1_366 P) (Nat.add ec53021_2381_1_323 ec53021_2381_1_345) (Bool.or Bool.false Bool.false) :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) ↦ ec53021_2381_1_371 P ec53021_2381_1_323 ec53021_2381_1_345 Bool.false Bool.false (ec53021_2381_1_599 P)

theorem ec53021_2381_1_604 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec53021_2381_1_398 P) (Nat.add ec53021_2381_1_205 ec53021_2381_1_301) Bool.false :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) ↦ ec53021_2381_1_603 P ((OAI.NumberTheory.Transcendence.Arith.Scl.Rules.Scale.lift Bool.true (ec53021_2381_1_180 P) (ec53021_2381_1_107 P) Bool.false (nat_lit 4) (nat_lit 1) (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.Scale.left ec53021_2381_1_97 (ec53021_2381_1_107 P) Bool.false (nat_lit 4) (nat_lit 1) (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.Scale.nat (nat_lit 4))) (@Eq.refl.{1} Bool Bool.true)).1 ((ec53021_2381_1_90 P).1 (ec53021_2381_1_416 P)))

theorem ec53021_2381_1_606 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec53021_2381_1_366 P) (Nat.add ec53021_2381_1_252 ec53021_2381_1_314) (Bool.or Bool.false Bool.false) :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) ↦ ec53021_2381_1_527 P (ec53021_2381_1_558 P)

theorem ec53021_2381_1_607 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec53021_2381_1_366 P) (Nat.add ec53021_2381_1_344 ec53021_2381_1_342) (Bool.or Bool.false Bool.false) :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) ↦ ec53021_2381_1_587 P (ec53021_2381_1_462 P)

theorem ec53021_2381_1_609 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec53021_2381_1_398 P) (Nat.mul (Nat.succ (nat_lit 255)) ec53021_2381_1_331) Bool.false :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) ↦ ec53021_2381_1_408 P ec53021_2381_1_331 Bool.false (nat_lit 255) (ec53021_2381_1_604 P)

theorem ec53021_2381_1_614 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec53021_2381_1_366 P) ec53021_2381_1_362 Bool.false → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec53021_2381_1_366 P) (Nat.add ec53021_2381_1_382 ec53021_2381_1_362) (Bool.or Bool.false Bool.false) :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) ↦ ec53021_2381_1_371 P ec53021_2381_1_382 ec53021_2381_1_362 Bool.false Bool.false (ec53021_2381_1_607 P)

theorem ec53021_2381_1_618 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec53021_2381_1_398 P) ec53021_2381_1_337 Bool.false → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec53021_2381_1_398 P) (Nat.add ec53021_2381_1_332 ec53021_2381_1_337) (Bool.or Bool.false Bool.false) :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) ↦ ec53021_2381_1_401 P ec53021_2381_1_332 ec53021_2381_1_337 Bool.false Bool.false (ec53021_2381_1_609 P)

theorem ec53021_2381_1_627 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec53021_2381_1_398 P) (Nat.add ec53021_2381_1_302 ec53021_2381_1_173) (Bool.or Bool.false Bool.true) :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) ↦ ec53021_2381_1_580 P (ec53021_2381_1_567 P)

theorem ec53021_2381_1_628 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec53021_2381_1_398 P) (Nat.add ec53021_2381_1_308 ec53021_2381_1_299) (Bool.or Bool.false Bool.false) :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) ↦ ec53021_2381_1_564 P (ec53021_2381_1_585 P)

theorem ec53021_2381_1_629 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec53021_2381_1_398 P) ec53021_2381_1_338 Bool.false → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec53021_2381_1_398 P) (Nat.add ec53021_2381_1_329 ec53021_2381_1_338) (Bool.or Bool.true Bool.false) :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) ↦ ec53021_2381_1_401 P ec53021_2381_1_329 ec53021_2381_1_338 Bool.true Bool.false (ec53021_2381_1_627 P)

theorem ec53021_2381_1_630 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec53021_2381_1_398 P) ec53021_2381_1_379 Bool.false → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec53021_2381_1_398 P) (Nat.add ec53021_2381_1_347 ec53021_2381_1_379) (Bool.or Bool.false Bool.false) :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) ↦ ec53021_2381_1_401 P ec53021_2381_1_347 ec53021_2381_1_379 Bool.false Bool.false (ec53021_2381_1_628 P)

theorem ec53021_2381_1_631 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec53021_2381_1_366 P) (Nat.add ec53021_2381_1_323 ec53021_2381_1_345) (Bool.or Bool.false Bool.false) :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) ↦ ec53021_2381_1_600 P (ec53021_2381_1_584 P)

theorem ec53021_2381_1_634 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec53021_2381_1_366 P) (Nat.add ec53021_2381_1_334 ec53021_2381_1_341) (Bool.or Bool.false Bool.false) :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) ↦ ec53021_2381_1_589 P (ec53021_2381_1_606 P)

theorem ec53021_2381_1_635 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec53021_2381_1_398 P) (Nat.add ec53021_2381_1_332 ec53021_2381_1_337) (Bool.or Bool.false Bool.false) :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) ↦ ec53021_2381_1_618 P (ec53021_2381_1_594 P)

theorem ec53021_2381_1_636 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec53021_2381_1_398 P) (Nat.add ec53021_2381_1_266 ec53021_2381_1_284) (Bool.or Bool.false Bool.false) :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) ↦ ec53021_2381_1_619 P (ec53021_2381_1_598 P)

theorem ec53021_2381_1_637 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec53021_2381_1_366 P) (Nat.add ec53021_2381_1_382 ec53021_2381_1_362) (Bool.or Bool.false Bool.false) :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) ↦ ec53021_2381_1_614 P (ec53021_2381_1_634 P)

theorem ec53021_2381_1_639 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec53021_2381_1_398 P) (Nat.add ec53021_2381_1_347 ec53021_2381_1_379) (Bool.or Bool.false Bool.false) :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) ↦ ec53021_2381_1_630 P (ec53021_2381_1_632 P)

theorem ec53021_2381_1_640 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec53021_2381_1_398 P) (Nat.add ec53021_2381_1_329 ec53021_2381_1_338) (Bool.or Bool.true Bool.false) :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) ↦ ec53021_2381_1_629 P (ec53021_2381_1_636 P)

theorem ec53021_2381_1_641 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec53021_2381_1_398 P) ec53021_2381_1_393 Bool.false → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec53021_2381_1_398 P) (Nat.add ec53021_2381_1_358 ec53021_2381_1_393) (Bool.or Bool.true Bool.false) :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) ↦ ec53021_2381_1_401 P ec53021_2381_1_358 ec53021_2381_1_393 Bool.true Bool.false (ec53021_2381_1_640 P)

theorem ec53021_2381_1_644 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters), Not (@LE.le.{0} Real Real.instLE (ec53021_2381_1_110 P) (ec53021_2381_1_172 P)) → False :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (h : Not (@LE.le.{0} Real Real.instLE (ec53021_2381_1_110 P) (ec53021_2381_1_172 P))) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.finish (nat_lit 17814448) ec53021_2381_1_123 (ec53021_2381_1_364 P) (Nat.add ec53021_2381_1_388 ec53021_2381_1_412) (ec53021_2381_1_371 P ec53021_2381_1_388 ec53021_2381_1_412 Bool.true Bool.false (ec53021_2381_1_371 P ec53021_2381_1_336 ec53021_2381_1_363 Bool.true Bool.false (ec53021_2381_1_371 P ec53021_2381_1_260 ec53021_2381_1_282 Bool.true Bool.true (ec53021_2381_1_376 P ec53021_2381_1_251 Bool.true (nat_lit 255) (ec53021_2381_1_498 P (OAI.NumberTheory.Transcendence.Arith.Scl.liftLt Bool.true (ec53021_2381_1_172 P) (ec53021_2381_1_110 P) (OAI.NumberTheory.Transcendence.Arith.Scl.Asym.realNLe (ec53021_2381_1_110 P) (ec53021_2381_1_172 P) h) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.concludeLT (nat_lit 4004) ec53021_2381_1_21 (ec53021_2381_1_248 P) (Nat.add ec53021_2381_1_85 ec53021_2381_1_101) OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.zero (ec53021_2381_1_172 P) (nat_lit 0) (ec53021_2381_1_36 (nat_lit 1)) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.zeroP (ec53021_2381_1_256 P)) (ec53021_2381_1_255 P (nat_lit 1) (ec53021_2381_1_172 P) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.nil (nat_lit 4004)) (ec53021_2381_1_343 P)) (nat_lit 0) (@Eq.refl.{1} Bool Bool.true) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.sum (ec53021_2381_1_256 P) ec53021_2381_1_85 ec53021_2381_1_101 Bool.true Bool.false (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.mul (ec53021_2381_1_256 P) ec53021_2381_1_72 Bool.true (nat_lit 999) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.ofLT (ec53021_2381_1_256 P) OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.zero (ec53021_2381_1_103 P) (nat_lit 0) ec53021_2381_1_63 (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.zeroM (ec53021_2381_1_256 P)) (ec53021_2381_1_254 P ec53021_2381_1_10 (ec53021_2381_1_103 P) (ec53021_2381_1_191 P) (ec53021_2381_1_258 P)) (ec53021_2381_1_419 P))) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.ofEqRev (ec53021_2381_1_256 P) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale (nat_lit 1000) (ec53021_2381_1_103 P)) (ec53021_2381_1_172 P) ec53021_2381_1_71 ec53021_2381_1_43 (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.scaleM (ec53021_2381_1_256 P) (ec53021_2381_1_103 P) ec53021_2381_1_60 (nat_lit 1000) (ec53021_2381_1_255 P ec53021_2381_1_10 (ec53021_2381_1_103 P) (ec53021_2381_1_191 P) (ec53021_2381_1_258 P))) (ec53021_2381_1_254 P (nat_lit 1) (ec53021_2381_1_172 P) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.nil (nat_lit 4004)) (ec53021_2381_1_343 P)) (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.Scale.linear (ec53021_2381_1_172 P) (ec53021_2381_1_103 P) Bool.false (nat_lit 1000) (nat_lit 0) (ec53021_2381_1_169 P)))))))) (ec53021_2381_1_590 P)) (ec53021_2381_1_631 P)) (ec53021_2381_1_637 P)) (@Eq.refl.{1} Bool Bool.true)

theorem ec53021_2381_1_645 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters), @LE.le.{0} Real Real.instLE (ec53021_2381_1_110 P) (ec53021_2381_1_172 P) :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) ↦ @Classical.byContradiction (@LE.le.{0} Real Real.instLE (ec53021_2381_1_110 P) (ec53021_2381_1_172 P)) (ec53021_2381_1_644 P)

theorem ec53021_2381_1_646 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters), @LE.le.{0} Real Real.instLE (Real.log (@Nat.cast.{0} Real Real.instNatCast (@Fintype.card.{0} (OAI.NumberTheory.ABC.Transport.Box (OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters.s P) (OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.start P)) (@OAI.NumberTheory.ABC.Transport.Box.instFintype (OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters.s P) (OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.start P))))) (@HMul.hMul.{0, 0, 0} Real Real Real (@instHMul.{0} Real Real.instMul) (@HMul.hMul.{0, 0, 0} Real Real Real (@instHMul.{0} Real Real.instMul) (@OfNat.ofNat.{0} Real (nat_lit 4) (@instOfNatAtLeastTwo.{0} Real (nat_lit 4) Real.instNatCast (@Nat.instAtLeastTwoHAddOfNat (@OfNat.ofNat.{0} Nat (nat_lit 3) (instOfNatNat (nat_lit 3))) (@Nat.instNeZeroSucc (@OfNat.ofNat.{0} Nat (nat_lit 2) (instOfNatNat (nat_lit 2))))))) (@HPow.hPow.{0, 0, 0} Real Nat Real (@instHPow.{0, 0} Real Nat (@NPow.toPow.{0} Real (@Monoid.toNPow.{0} Real Real.instMonoid))) (@Nat.cast.{0} Real Real.instNatCast (OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters.s P)) (@OfNat.ofNat.{0} Nat (nat_lit 3) (instOfNatNat (nat_lit 3))))) (OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.start P)) :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) ↦ @OAI.NumberTheory.ABC.Transport.BoxTheorems.log_card OAI.NumberTheory.ABC.Transport.boxTheorems (OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters.s P) (OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.start P) (OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.s_min P) (ec53021_2381_1_645 P)

theorem ec53021_2381_1_647 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters), @LE.le.{0} Real (@Preorder.toLE.{0} Real Real.instPreorder) (ec53021_2381_1_204 P (OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.start P)) (OAI.NumberTheory.ABC.Scale.B (OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters.σ P)) → @LE.le.{0} Real (@Preorder.toLE.{0} Real Real.instPreorder) (Real.log (ec53021_2381_1_7 (@Fintype.card.{0} (OAI.NumberTheory.ABC.Transport.Box (OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters.s P) (OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.start P)) (@OAI.NumberTheory.ABC.Transport.Box.instFintype (OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters.s P) (OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.start P))))) (OAI.NumberTheory.ABC.Scale.B (OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters.σ P)) :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) ↦ @LE.le.trans.{0} Real Real.instPreorder (Real.log (ec53021_2381_1_7 (@Fintype.card.{0} (OAI.NumberTheory.ABC.Transport.Box (OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters.s P) (OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.start P)) (@OAI.NumberTheory.ABC.Transport.Box.instFintype (OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters.s P) (OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.start P))))) (ec53021_2381_1_204 P (OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.start P)) (OAI.NumberTheory.ABC.Scale.B (OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters.σ P)) (ec53021_2381_1_646 P)

theorem ec53021_2381_1_648 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec53021_2381_1_398 P) (Nat.add ec53021_2381_1_358 ec53021_2381_1_393) (Bool.or Bool.true Bool.false) :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) ↦ ec53021_2381_1_641 P (ec53021_2381_1_639 P)

theorem ec53021_2381_1_649 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec53021_2381_1_398 P) ec53021_2381_1_420 Bool.true → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec53021_2381_1_398 P) (Nat.add ec53021_2381_1_413 ec53021_2381_1_420) (Bool.or Bool.true Bool.true) :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) ↦ ec53021_2381_1_401 P ec53021_2381_1_413 ec53021_2381_1_420 Bool.true Bool.true (ec53021_2381_1_648 P)

theorem ec53021_2381_1_651 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters), Not (@LE.le.{0} Real (@Preorder.toLE.{0} Real Real.instPreorder) (ec53021_2381_1_278 P) (ec53021_2381_1_102 P)) → False :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (h : Not (@LE.le.{0} Real (@Preorder.toLE.{0} Real Real.instPreorder) (ec53021_2381_1_278 P) (ec53021_2381_1_102 P))) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.finish (nat_lit 284144) ec53021_2381_1_144 (ec53021_2381_1_394 P) (Nat.add ec53021_2381_1_413 ec53021_2381_1_420) (ec53021_2381_1_649 P (ec53021_2381_1_643 P (ec53021_2381_1_401 P ec53021_2381_1_348 ec53021_2381_1_381 Bool.false Bool.true (ec53021_2381_1_615 P (ec53021_2381_1_408 P ec53021_2381_1_326 Bool.false (nat_lit 255) (ec53021_2381_1_621 P ((OAI.NumberTheory.Transcendence.Arith.Scl.Rules.mul_rules Bool.true (ec53021_2381_1_180 P) (ec53021_2381_1_172 P)).2.2.2.2.2.2.2.2.2.2.1 (OAI.NumberTheory.Transcendence.Arith.Scl.chainWS OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.zero (ec53021_2381_1_102 P) (ec53021_2381_1_278 P) (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.powEvenRules (ec53021_2381_1_0 P) ec53021_2381_1_27 (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.powEven (nat_lit 100))).1 (ec53021_2381_1_650 P h)))))) (ec53021_2381_1_401 P ec53021_2381_1_283 ec53021_2381_1_359 Bool.true Bool.false (ec53021_2381_1_408 P ec53021_2381_1_280 Bool.true (nat_lit 255) (ec53021_2381_1_592 P (OAI.NumberTheory.Transcendence.Arith.Scl.liftLt Bool.true (ec53021_2381_1_102 P) (ec53021_2381_1_278 P) (ec53021_2381_1_650 P h) ((ec53021_2381_1_83 P).1 (ec53021_2381_1_417 P))))) (ec53021_2381_1_635 P))))) (@Eq.refl.{1} Bool Bool.true)

theorem ec53021_2381_1_652 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters), @LE.le.{0} Real (@Preorder.toLE.{0} Real Real.instPreorder) (ec53021_2381_1_278 P) (ec53021_2381_1_102 P) :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) ↦ @Classical.byContradiction (@LE.le.{0} Real (@Preorder.toLE.{0} Real Real.instPreorder) (ec53021_2381_1_278 P) (ec53021_2381_1_102 P)) (ec53021_2381_1_651 P)

set_option maxRecDepth 4000000 in
set_option maxHeartbeats 2000000 in
lemma size_minus :
    log (Fintype.card (Box P.s (start P))) ≤ P.σ.B := by
  exact (ec53021_2381_1_647 P (ec53021_2381_1_652 P))

variable {P} (r : Plan P)

namespace Plan

@[reducible] noncomputable def ec53021_3195_1_175 :
    Nat → Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.pos ec53021_3195_1_141

@[reducible] noncomputable def ec53021_3195_1_258 :
    Nat :=
  ec53021_3195_1_175 (nat_lit 1)

@[reducible] noncomputable def ec53021_3195_1_329 :
    Nat :=
  Nat.add (nat_lit 0) ec53021_3195_1_258

@[reducible] noncomputable def ec53021_3195_1_365 :
    Nat :=
  ec53021_3195_1_175 ec53021_3195_1_20

@[reducible] noncomputable def ec53021_3195_1_428 :
    Nat :=
  ec53021_3195_1_175 ec53021_3195_1_81

@[reducible] noncomputable def ec53021_3195_1_443 :
    Nat :=
  Nat.add (nat_lit 0) ec53021_3195_1_365

theorem ec53021_3195_1_1474 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (r : OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.Plan P) (d : Nat) (x : Real) (t : OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 12) d), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 12) ec53021_3195_1_141 (ec53021_3195_1_1450 P r) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 12) d) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 12) d x t) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 12) ec53021_3195_1_141 (ec53021_3195_1_1450 P r)) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg x) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.neg ec53021_3195_1_141 d) :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (r : OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.Plan P) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.atomM (nat_lit 12) ec53021_3195_1_141 (ec53021_3195_1_1450 P r)

theorem ec53021_3195_1_1479 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (r : OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.Plan P), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec53021_3195_1_1473 P r) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.zero) (@OfNat.ofNat.{0} Nat (nat_lit 0) (instOfNatNat (nat_lit 0))) :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (r : OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.Plan P) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.zeroM (ec53021_3195_1_1473 P r)

theorem ec53021_3195_1_2365 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (r : OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.Plan P) (d : Nat) (x : Real) (t : OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 12) d), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 12) ec53021_3195_1_141 (ec53021_3195_1_1450 P r) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 12) d) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 12) d x t) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 12) ec53021_3195_1_141 (ec53021_3195_1_1450 P r)) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg x) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.neg ec53021_3195_1_141 d) :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (r : OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.Plan P) ↦ ec53021_3195_1_1474 P r

theorem ec53021_3195_1_2370 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (r : OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.Plan P), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec53021_3195_1_1473 P r) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.zero) (@OfNat.ofNat.{0} Nat (nat_lit 0) (instOfNatNat (nat_lit 0))) :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (r : OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.Plan P) ↦ ec53021_3195_1_1479 P r

theorem ec53021_3195_1_2440 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (r : OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.Plan P), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec53021_3195_1_1473 P r) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.zero) (@OfNat.ofNat.{0} Nat (nat_lit 0) (instOfNatNat (nat_lit 0))) :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (r : OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.Plan P) ↦ ec53021_3195_1_2370 P r

theorem ec53021_3195_1_2443 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (r : OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.Plan P) (d : Nat) (x : Real) (t : OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 12) d), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 12) ec53021_3195_1_141 (ec53021_3195_1_1450 P r) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 12) d) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 12) d x t) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 12) ec53021_3195_1_141 (ec53021_3195_1_1450 P r)) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg x) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.neg ec53021_3195_1_141 d) :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (r : OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.Plan P) ↦ ec53021_3195_1_2365 P r

end Plan

/-! ## Assembling on common lists -/

/-! ## Invoking the construction at sufficiently large q -/

end OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport
end
end


