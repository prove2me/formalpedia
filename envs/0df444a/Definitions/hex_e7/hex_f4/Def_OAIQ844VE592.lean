-- Prove2me | Definitions.hex_e7.hex_f4.Def_OAIQ844VE592
-- name    : OAIQ844VE592
-- status  : Definition
-- author  : @dbenbenn
-- created : 2026-12-17T08:55:39.910228+00:00
-- url     : https://prove2.me/theorems/e7f489f0-be67-533a-8f90-f9c4d9065333
-- title:
--   Definitions bundle OAIQ844VE592 of the split of OpenAI, Vojta's conjecture and strong Bombieri-Lang
-- statement:
--   A definitions bundle of the split of OpenAI's proof of `OAI.NumberTheory.EffectiveVojta.Solvers.solve_correct`, `OAI.NumberTheory.EffectiveVojta.Solvers.prescribed_correct` and `OAI.NumberTheory.EffectiveVojta.Solvers.coverage`, carved from OpenAI's openai/math development (OpenAI, *Vojta's conjecture and strong Bombieri-Lang*, OpenAI Math Release, December 11, 2026, result family 383, [github.com/openai/math](https://github.com/openai/math) at commit 0a7d702, Apache License 2.0) and ported to Lean 4.33.1 and Mathlib 0df444a. The declarations and their proofs are OpenAI's.
--
--   **Contents.** It holds 458 declarations of OpenAI's Lean: 139 definitions and 319 theorems. The definitions and types are `OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.Plan.ec53021_3195_1_264`, `OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.Plan.ec53021_3195_1_415`, `OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.Plan.ec53021_3397_1_422`, `OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.Plan.ec53021_3397_1_440`, `OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.Plan.ec53021_3397_1_482`, `OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.Plan.ec53021_3397_1_486`, `OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.Plan.ec53021_3397_1_491`, `OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.Plan.ec53021_3397_1_492`, `OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.Plan.ec53021_3397_1_499`, `OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.Plan.ec53021_3397_1_504`, `OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.Plan.ec53021_3397_1_505`, `OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.Plan.ec53021_3397_1_509`, `OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.Plan.ec53021_3397_1_510`, `OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.Plan.ec53021_3397_1_514`, `OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.Plan.ec53021_3397_1_515`, `OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.Plan.ec53021_3397_1_527`, `OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.Plan.ec53021_3397_1_529`, `OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.Plan.ec53021_3397_1_530`, `OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.Plan.ec53021_3397_1_534`, `OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.Plan.ec53021_3397_1_536`, `OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.Plan.ec53021_3397_1_537`, `OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.Plan.ec53021_3397_1_541`, `OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.Plan.ec53021_3397_1_542`, `OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.Plan.ec53021_3397_1_546`, `OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.Plan.ec53021_3397_1_583`, `OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.Plan.ec53021_3397_1_586`, `OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.Plan.ec53021_3397_1_588`, `OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.Plan.ec53021_3397_1_592`, `OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.Plan.ec53021_3397_1_597`, `OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.Plan.ec53021_3397_1_601`, `OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.Plan.ec53021_3397_1_604`, `OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.Plan.ec53021_3397_1_607`, `OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.Plan.ec53021_3397_1_608`, `OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.Plan.ec53021_3397_1_610`, `OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.Plan.ec53021_3397_1_615`, `OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.Plan.ec53021_3397_1_619`, `OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.Plan.ec53021_3397_1_620`, `OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.Plan.ec53021_3397_1_625`, `OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.Plan.ec53021_3397_1_629`, `OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.Plan.ec53021_3397_1_631` and 99 more.
--
--   **Sources.** They come from these modules of lean/OAI/NumberTheory, in whole or in part: [`EffectiveVojta_Obstruction_NetworkExistence`](https://github.com/openai/math/blob/0a7d702ba75db81ba09de7600adeefcd637588c1/lean/OAI/NumberTheory/EffectiveVojta/Obstruction/NetworkExistence.lean).
--
--   **Imports.** It imports the bundles `OAIQ844VE585`, `OAIQ844VE586`, `OAIQ844VE587` and `OAIQ844VE588` of this split.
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
import Definitions.hex_cf.hex_f9.Def_OAIQ844VE585
import Definitions.hex_1b.hex_02.Def_OAIQ844VE586
import Definitions.hex_f4.hex_d5.Def_OAIQ844VE587
import Definitions.hex_e4.hex_1d.Def_OAIQ844VE588

section
-- module Solutions.OAIQ844VE.EffectiveVojta_Obstruction_NetworkExistence
attribute [-instance] _root_.AlgebraicGeometry.AffineSpace.instSmoothOverSchemeInferInstanceOverClass_solutions _root_.AlgebraicGeometry.IsSchemeTheoreticallyDominant.instToImage_solutions _root_.AlgebraicGeometry.Scheme.IdealSheafData.instIsIntegralSubschemeVanishingIdealClosureCarrierCarrierCommRingCatSingletonSet_solutions _root_.AlgebraicGeometry.Scheme.IdealSheafData.instIsReducedSubschemeVanishingIdeal_solutions _root_.AlgebraicGeometry.flat_fromSpecStalk _root_.DualNumber.localRing _root_.OAI.NumberTheory.Transcendence.Deep.instPreservesLimitsOfShapeArrowLeftFunc_solutions _root_.OAI.NumberTheory.Transcendence.Deep.instPreservesLimitsOfShapeArrowRightFunc_solutions _root_.OAI.NumberTheory.Transcendence.GA.Piece.instMulDeg0 _root_.OAI.NumberTheory.Transcendence.GA.Piece.instNatCastDeg0 _root_.OAI.NumberTheory.Transcendence.GA.Piece.instOneDeg0 _root_.OAI.NumberTheory.Transcendence.GA.Piece.instPowDeg0Nat _root_.OAI.NumberTheory.Transcendence.PrelogSh.instPowOverNat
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

theorem ec53021_2221_1_741 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec53021_2221_1_449 P) (Nat.add ec53021_2221_1_330 ec53021_2221_1_349) (Bool.or Bool.false Bool.false) :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) ↦ ec53021_2221_1_708 P (ec53021_2221_1_684 P)

theorem ec53021_2221_1_750 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec53021_2221_1_449 P) (Nat.add ec53021_2221_1_317 ec53021_2221_1_385) (Bool.or Bool.false Bool.false) :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) ↦ ec53021_2221_1_720 P (ec53021_2221_1_741 P)

theorem ec53021_2221_1_757 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec53021_2221_1_449 P) (Nat.add ec53021_2221_1_401 ec53021_2221_1_395) (Bool.or Bool.false Bool.false) :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) ↦ ec53021_2221_1_748 P (ec53021_2221_1_750 P)

theorem ec53021_2221_1_758 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec53021_2221_1_449 P) (Nat.add ec53021_2221_1_407 ec53021_2221_1_431) (Bool.or Bool.true Bool.false) :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) ↦ ec53021_2221_1_756 P (ec53021_2221_1_757 P)

theorem ec53021_2221_1_759 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec53021_2221_1_449 P) ec53021_2221_1_465 Bool.true → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec53021_2221_1_449 P) (Nat.add ec53021_2221_1_446 ec53021_2221_1_465) (Bool.or Bool.true Bool.true) :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) ↦ ec53021_2221_1_452 P ec53021_2221_1_446 ec53021_2221_1_465 Bool.true Bool.true (ec53021_2221_1_758 P)

theorem ec53021_2221_1_760 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters), Not (@LE.le.{0} Real Real.instLE (ec53021_2221_1_295 P) (ec53021_2221_1_246 P)) → False :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (h : Not (@LE.le.{0} Real Real.instLE (ec53021_2221_1_295 P) (ec53021_2221_1_246 P))) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.finish (nat_lit 91228) ec53021_2221_1_109 (ec53021_2221_1_405 P) (Nat.add ec53021_2221_1_427 ec53021_2221_1_429) (ec53021_2221_1_418 P ec53021_2221_1_427 ec53021_2221_1_429 Bool.true Bool.false (ec53021_2221_1_418 P ec53021_2221_1_381 ec53021_2221_1_398 Bool.true Bool.false (ec53021_2221_1_418 P ec53021_2221_1_340 ec53021_2221_1_315 Bool.false Bool.true (ec53021_2221_1_416 P ec53021_2221_1_334 Bool.false (nat_lit 99) (ec53021_2221_1_581 P (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.compareLe Bool.false Bool.false Bool.false (nat_lit 9) (nat_lit 0) (ec53021_2221_1_230 P) (ec53021_2221_1_187 P) (ec53021_2221_1_471 P) (ec53021_2221_1_673 P (ec53021_2221_1_759 P (ec53021_2221_1_754 P (ec53021_2221_1_452 P ec53021_2221_1_397 ec53021_2221_1_425 Bool.true Bool.true (ec53021_2221_1_697 P (ec53021_2221_1_452 P ec53021_2221_1_335 ec53021_2221_1_347 Bool.true Bool.false (ec53021_2221_1_459 P ec53021_2221_1_326 Bool.true (nat_lit 24) (ec53021_2221_1_696 P (OAI.NumberTheory.Transcendence.Arith.Scl.liftLt Bool.false (ec53021_2221_1_246 P) (ec53021_2221_1_295 P) (OAI.NumberTheory.Transcendence.Arith.Scl.Asym.realNLe (ec53021_2221_1_295 P) (ec53021_2221_1_246 P) h) (ec53021_2221_1_247 P).1))) (ec53021_2221_1_667 P))) (ec53021_2221_1_753 P)))))))) (ec53021_2221_1_622 P)) (ec53021_2221_1_664 P)) (ec53021_2221_1_746 P)) (@Eq.refl.{1} Bool Bool.true)

set_option maxRecDepth 4000000 in
set_option maxHeartbeats 2000000 in
lemma leak_start : leakage P (start P) ≤ exp (-P.σ.lam * P.σ.B) := by
  exact (@Classical.byContradiction (@LE.le Real Real.instLE (ec53021_2221_1_295 P) (ec53021_2221_1_246 P)) (ec53021_2221_1_760 P))

variable {P} (r : Plan P)

namespace Plan

@[reducible] noncomputable def ec53021_3195_1_264 :
    Nat :=
  ec53021_3195_1_172 (nat_lit 1)

@[reducible] noncomputable def ec53021_3195_1_415 :
    Nat :=
  ec53021_3195_1_372 (nat_lit 1)

theorem ec53021_3195_1_1767 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters), @LE.le.{0} Real Real.instLE (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.false ec53021_3195_1_631) (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.false (ec53021_3195_1_91 P)) :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.liftLe Bool.false ec53021_3195_1_631 (ec53021_3195_1_91 P) (ec53021_3195_1_667 P) ec53021_3195_1_1765

@[reducible] noncomputable def ec53021_3397_1_422 :
    Nat :=
  ec53021_3397_1_413 ec53021_3397_1_18

@[reducible] noncomputable def ec53021_3397_1_440 :
    Nat :=
  ec53021_3397_1_414 ec53021_3397_1_53

@[reducible] noncomputable def ec53021_3397_1_482 :
    Nat :=
  ec53021_3397_1_413 ec53021_3397_1_197

@[reducible] noncomputable def ec53021_3397_1_486 :
    Nat :=
  ec53021_3397_1_414 ec53021_3397_1_197

@[reducible] noncomputable def ec53021_3397_1_491 :
    Nat :=
  ec53021_3397_1_413 ec53021_3397_1_211

@[reducible] noncomputable def ec53021_3397_1_492 :
    Nat :=
  ec53021_3397_1_414 ec53021_3397_1_211

@[reducible] noncomputable def ec53021_3397_1_499 :
    Nat :=
  ec53021_3397_1_414 ec53021_3397_1_229

@[reducible] noncomputable def ec53021_3397_1_504 :
    Nat :=
  ec53021_3397_1_413 ec53021_3397_1_237

@[reducible] noncomputable def ec53021_3397_1_505 :
    Nat :=
  Nat.mul (nat_lit 1000) ec53021_3397_1_499

@[reducible] noncomputable def ec53021_3397_1_509 :
    Nat :=
  ec53021_3397_1_413 ec53021_3397_1_254

@[reducible] noncomputable def ec53021_3397_1_510 :
    Nat :=
  ec53021_3397_1_414 ec53021_3397_1_254

@[reducible] noncomputable def ec53021_3397_1_514 :
    Nat :=
  Nat.mul (nat_lit 220) ec53021_3397_1_510

@[reducible] noncomputable def ec53021_3397_1_515 :
    Nat :=
  Nat.mul (nat_lit 10000) ec53021_3397_1_509

@[reducible] noncomputable def ec53021_3397_1_527 :
    Nat :=
  ec53021_3397_1_414 ec53021_3397_1_303

@[reducible] noncomputable def ec53021_3397_1_529 :
    Nat :=
  ec53021_3397_1_413 ec53021_3397_1_318

@[reducible] noncomputable def ec53021_3397_1_530 :
    Nat :=
  ec53021_3397_1_414 ec53021_3397_1_318

@[reducible] noncomputable def ec53021_3397_1_534 :
    Nat :=
  Nat.mul (nat_lit 300) ec53021_3397_1_529

@[reducible] noncomputable def ec53021_3397_1_536 :
    Nat :=
  ec53021_3397_1_414 ec53021_3397_1_330

@[reducible] noncomputable def ec53021_3397_1_537 :
    Nat :=
  Nat.mul (nat_lit 214) ec53021_3397_1_530

@[reducible] noncomputable def ec53021_3397_1_541 :
    Nat :=
  ec53021_3397_1_413 ec53021_3397_1_337

@[reducible] noncomputable def ec53021_3397_1_542 :
    Nat :=
  ec53021_3397_1_414 ec53021_3397_1_337

@[reducible] noncomputable def ec53021_3397_1_546 :
    Nat :=
  ec53021_3397_1_413 ec53021_3397_1_349

@[reducible] noncomputable def ec53021_3397_1_583 :
    Nat :=
  Nat.add ec53021_3397_1_422 ec53021_3397_1_486

@[reducible] noncomputable def ec53021_3397_1_586 :
    Nat :=
  ec53021_3397_1_4 ec53021_3397_1_583

@[reducible] noncomputable def ec53021_3397_1_588 :
    Nat :=
  Nat.add ec53021_3397_1_491 ec53021_3397_1_440

@[reducible] noncomputable def ec53021_3397_1_592 :
    Nat :=
  ec53021_3397_1_4 ec53021_3397_1_588

@[reducible] noncomputable def ec53021_3397_1_597 :
    Nat :=
  Nat.add ec53021_3397_1_482 ec53021_3397_1_505

@[reducible] noncomputable def ec53021_3397_1_601 :
    Nat :=
  ec53021_3397_1_4 ec53021_3397_1_597

@[reducible] noncomputable def ec53021_3397_1_604 :
    Nat :=
  Nat.add ec53021_3397_1_514 ec53021_3397_1_492

@[reducible] noncomputable def ec53021_3397_1_607 :
    Nat :=
  Nat.add ec53021_3397_1_504 ec53021_3397_1_510

@[reducible] noncomputable def ec53021_3397_1_608 :
    Nat :=
  ec53021_3397_1_4 ec53021_3397_1_604

@[reducible] noncomputable def ec53021_3397_1_610 :
    Nat :=
  Nat.mul (Nat.succ (nat_lit 76480511999)) ec53021_3397_1_607

@[reducible] noncomputable def ec53021_3397_1_615 :
    Nat :=
  Nat.add ec53021_3397_1_515 ec53021_3397_1_542

@[reducible] noncomputable def ec53021_3397_1_619 :
    Nat :=
  ec53021_3397_1_4 ec53021_3397_1_615

@[reducible] noncomputable def ec53021_3397_1_620 :
    Nat :=
  Nat.add ec53021_3397_1_534 ec53021_3397_1_527

@[reducible] noncomputable def ec53021_3397_1_625 :
    Nat :=
  Nat.mul (Nat.succ (nat_lit 7012351)) ec53021_3397_1_620

@[reducible] noncomputable def ec53021_3397_1_629 :
    Nat :=
  Nat.add ec53021_3397_1_541 ec53021_3397_1_536

@[reducible] noncomputable def ec53021_3397_1_631 :
    Nat :=
  Nat.add ec53021_3397_1_546 ec53021_3397_1_537

@[reducible] noncomputable def ec53021_3397_1_633 :
    Nat :=
  ec53021_3397_1_4 ec53021_3397_1_629

@[reducible] noncomputable def ec53021_3397_1_635 :
    Nat :=
  ec53021_3397_1_4 ec53021_3397_1_631

@[reducible] noncomputable def ec53021_3397_1_670 :
    Nat :=
  Nat.add ec53021_3397_1_601 ec53021_3397_1_608

@[reducible] noncomputable def ec53021_3397_1_671 :
    Nat :=
  Nat.add ec53021_3397_1_619 ec53021_3397_1_586

@[reducible] noncomputable def ec53021_3397_1_690 :
    Nat :=
  Nat.add ec53021_3397_1_625 ec53021_3397_1_633

@[reducible] noncomputable def ec53021_3397_1_699 :
    Nat :=
  Nat.add ec53021_3397_1_592 ec53021_3397_1_670

@[reducible] noncomputable def ec53021_3397_1_703 :
    Nat :=
  Nat.add ec53021_3397_1_635 ec53021_3397_1_671

@[reducible] noncomputable def ec53021_3397_1_704 :
    Nat :=
  Nat.add ec53021_3397_1_610 ec53021_3397_1_690

@[reducible] noncomputable def ec53021_3397_1_721 :
    Nat :=
  Nat.add ec53021_3397_1_703 ec53021_3397_1_699

theorem ec53021_3397_1_747 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (r : OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.Plan P) (C : OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.Setup P) (i : OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.Label P) (n : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec53021_3397_1_730 P r C i) (OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters.X P) ec53021_3397_1_510 → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec53021_3397_1_730 P r C i) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale n (OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters.X P)) (Nat.mul n ec53021_3397_1_510) :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (r : OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.Plan P) (C : OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.Setup P) (i : OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.Label P) ↦ ec53021_3397_1_741 P r C i (OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters.X P) ec53021_3397_1_510

theorem ec53021_3397_1_776 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec53021_3397_1_679 P) (Nat.mul (Nat.succ (nat_lit 799)) ec53021_3397_1_516) Bool.false :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) ↦ ec53021_3397_1_687 P ec53021_3397_1_516 Bool.false (nat_lit 799) (ec53021_3397_1_683 P (ec53021_3397_1_73 P) (ec53021_3397_1_262 P) ec53021_3397_1_358 ec53021_3397_1_331 (ec53021_3397_1_686 P (ec53021_3397_1_49 P) ec53021_3397_1_352 (nat_lit 300) (ec53021_3397_1_680 P ec53021_3397_1_158 (ec53021_3397_1_49 P) (ec53021_3397_1_565 P) (ec53021_3397_1_761 P))) (ec53021_3397_1_677 P ec53021_3397_1_83 (ec53021_3397_1_262 P) ec53021_3397_1_317 (ec53021_3397_1_766 P)) (ec53021_3397_1_207 P))

theorem ec53021_3397_1_779 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec53021_3397_1_679 P) ec53021_3397_1_618 Bool.false → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec53021_3397_1_679 P) (Nat.add ec53021_3397_1_522 ec53021_3397_1_618) (Bool.or Bool.false Bool.false) :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) ↦ ec53021_3397_1_685 P ec53021_3397_1_522 ec53021_3397_1_618 Bool.false Bool.false (ec53021_3397_1_776 P)

theorem ec53021_3397_1_804 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec53021_3397_1_679 P) (Nat.add ec53021_3397_1_555 ec53021_3397_1_544) (Bool.or Bool.false Bool.false) :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) ↦ ec53021_3397_1_685 P ec53021_3397_1_555 ec53021_3397_1_544 Bool.false Bool.false (ec53021_3397_1_687 P ec53021_3397_1_547 Bool.false (nat_lit 83199) (ec53021_3397_1_682 P ec53021_3397_1_288 (ec53021_3397_1_69 P) ec53021_3397_1_375 ec53021_3397_1_390 (ec53021_3397_1_680 P ec53021_3397_1_228 ec53021_3397_1_288 (ec53021_3397_1_630 P) (ec53021_3397_1_757 P)) (ec53021_3397_1_677 P ec53021_3397_1_240 (ec53021_3397_1_69 P) (ec53021_3397_1_648 P) (ec53021_3397_1_756 P)) (ec53021_3397_1_748 P))) (ec53021_3397_1_687 P ec53021_3397_1_533 Bool.false (nat_lit 83199) (ec53021_3397_1_682 P (ec53021_3397_1_69 P) (ec53021_3397_1_49 P) ec53021_3397_1_392 ec53021_3397_1_345 (ec53021_3397_1_680 P ec53021_3397_1_240 (ec53021_3397_1_69 P) (ec53021_3397_1_648 P) (ec53021_3397_1_756 P)) (ec53021_3397_1_763 P) (ec53021_3397_1_751 P)))

theorem ec53021_3397_1_807 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (r : OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.Plan P) (C : OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.Setup P) (i : OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.Label P), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec53021_3397_1_730 P r C i) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale (nat_lit 214) (ec53021_3397_1_49 P)) ec53021_3397_1_537 → @Eq.{1} Real (ec53021_3397_1_261 P) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale (nat_lit 214) (ec53021_3397_1_49 P)) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec53021_3397_1_730 P r C i) (Nat.add ec53021_3397_1_546 ec53021_3397_1_537) Bool.false :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (r : OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.Plan P) (C : OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.Setup P) (i : OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.Label P) ↦ ec53021_3397_1_740 P r C i (ec53021_3397_1_261 P) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale (nat_lit 214) (ec53021_3397_1_49 P)) ec53021_3397_1_546 ec53021_3397_1_537 (ec53021_3397_1_801 P r C i)

theorem ec53021_3397_1_808 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec53021_3397_1_679 P) ec53021_3397_1_647 Bool.false → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec53021_3397_1_679 P) (Nat.add ec53021_3397_1_638 ec53021_3397_1_647) (Bool.or Bool.false Bool.false) :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) ↦ ec53021_3397_1_685 P ec53021_3397_1_638 ec53021_3397_1_647 Bool.false Bool.false (ec53021_3397_1_804 P)

theorem ec53021_3397_1_816 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec53021_3397_1_679 P) (Nat.add ec53021_3397_1_539 ec53021_3397_1_523) (Bool.or Bool.false Bool.false) :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) ↦ ec53021_3397_1_685 P ec53021_3397_1_539 ec53021_3397_1_523 Bool.false Bool.false (ec53021_3397_1_687 P ec53021_3397_1_532 Bool.false (nat_lit 799) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.ofEq (ec53021_3397_1_679 P) (ec53021_3397_1_259 P) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale (nat_lit 196) (ec53021_3397_1_49 P)) ec53021_3397_1_370 ec53021_3397_1_354 (ec53021_3397_1_680 P ec53021_3397_1_213 (ec53021_3397_1_259 P) (ec53021_3397_1_596 P) (ec53021_3397_1_759 P)) (ec53021_3397_1_689 P (ec53021_3397_1_49 P) ec53021_3397_1_345 (nat_lit 196) (ec53021_3397_1_763 P)) (ec53021_3397_1_48 P ec53021_3397_1_52 (@Eq.refl.{1} Bool Bool.true)).2.2.1)) (ec53021_3397_1_687 P ec53021_3397_1_518 Bool.false (nat_lit 83199) (ec53021_3397_1_683 P ec53021_3397_1_33 ec53021_3397_1_288 ec53021_3397_1_306 ec53021_3397_1_376 (ec53021_3397_1_680 P ec53021_3397_1_5 ec53021_3397_1_33 ec53021_3397_1_151 (ec53021_3397_1_768 P)) (ec53021_3397_1_677 P ec53021_3397_1_228 ec53021_3397_1_288 (ec53021_3397_1_630 P) (ec53021_3397_1_757 P)) ec53021_3397_1_423))

theorem ec53021_3397_1_819 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (r : OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.Plan P) (C : OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.Setup P) (i : OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.Label P), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec53021_3397_1_730 P r C i) (ec53021_3397_1_314 P) ec53021_3397_1_536 → @Eq.{1} Real (ec53021_3397_1_314 P) (ec53021_3397_1_298 P) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec53021_3397_1_730 P r C i) (Nat.add ec53021_3397_1_541 ec53021_3397_1_536) Bool.false :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (r : OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.Plan P) (C : OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.Setup P) (i : OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.Label P) ↦ ec53021_3397_1_735 P r C i (ec53021_3397_1_298 P) (ec53021_3397_1_314 P) ec53021_3397_1_541 ec53021_3397_1_536 (ec53021_3397_1_814 P r C i)

theorem ec53021_3397_1_834 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (r : OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.Plan P) (C : OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.Setup P) (i : OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.Label P), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec53021_3397_1_730 P r C i) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale (nat_lit 300) (ec53021_3397_1_49 P))) (Nat.mul (nat_lit 300) ec53021_3397_1_529) :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (r : OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.Plan P) (C : OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.Setup P) (i : OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.Label P) ↦ ec53021_3397_1_744 P r C i (ec53021_3397_1_49 P) ec53021_3397_1_529 (nat_lit 300) (ec53021_3397_1_828 P r C i)

theorem ec53021_3397_1_835 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (r : OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.Plan P) (C : OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.Setup P) (i : OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.Label P), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec53021_3397_1_730 P r C i) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale (nat_lit 214) (ec53021_3397_1_49 P)) (Nat.mul (nat_lit 214) ec53021_3397_1_530) :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (r : OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.Plan P) (C : OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.Setup P) (i : OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.Label P) ↦ ec53021_3397_1_741 P r C i (ec53021_3397_1_49 P) ec53021_3397_1_530 (nat_lit 214) (ec53021_3397_1_829 P r C i)

theorem ec53021_3397_1_842 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (r : OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.Plan P) (C : OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.Setup P) (i : OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.Label P), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec53021_3397_1_730 P r C i) (ec53021_3397_1_262 P) ec53021_3397_1_527 → @Eq.{1} Real (ec53021_3397_1_262 P) (ec53021_3397_1_73 P) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec53021_3397_1_730 P r C i) (Nat.add ec53021_3397_1_534 ec53021_3397_1_527) Bool.false :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (r : OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.Plan P) (C : OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.Setup P) (i : OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.Label P) ↦ ec53021_3397_1_735 P r C i (ec53021_3397_1_73 P) (ec53021_3397_1_262 P) ec53021_3397_1_534 ec53021_3397_1_527 (ec53021_3397_1_834 P r C i)

theorem ec53021_3397_1_862 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec53021_3397_1_679 P) (Nat.add ec53021_3397_1_522 ec53021_3397_1_618) (Bool.or Bool.false Bool.false) :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) ↦ ec53021_3397_1_779 P (ec53021_3397_1_816 P)

theorem ec53021_3397_1_868 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (r : OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.Plan P) (C : OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.Setup P) (i : OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.Label P), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec53021_3397_1_730 P r C i) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale (nat_lit 10000) (OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters.X P))) (Nat.mul (nat_lit 10000) ec53021_3397_1_509) :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (r : OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.Plan P) (C : OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.Setup P) (i : OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.Label P) ↦ ec53021_3397_1_744 P r C i (OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters.X P) ec53021_3397_1_509 (nat_lit 10000) (ec53021_3397_1_866 P r C i)

theorem ec53021_3397_1_869 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (r : OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.Plan P) (C : OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.Setup P) (i : OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.Label P), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec53021_3397_1_730 P r C i) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale (nat_lit 220) (OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters.X P)) (Nat.mul (nat_lit 220) ec53021_3397_1_510) :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (r : OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.Plan P) (C : OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.Setup P) (i : OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.Label P) ↦ ec53021_3397_1_747 P r C i (nat_lit 220) (ec53021_3397_1_864 P r C i)

theorem ec53021_3397_1_870 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (r : OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.Plan P) (C : OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.Setup P) (i : OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.Label P), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec53021_3397_1_730 P r C i) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale (nat_lit 2) (OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters.X P)) (Nat.mul (nat_lit 2) ec53021_3397_1_510) :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (r : OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.Plan P) (C : OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.Setup P) (i : OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.Label P) ↦ ec53021_3397_1_747 P r C i (nat_lit 2) (ec53021_3397_1_864 P r C i)

theorem ec53021_3397_1_875 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (r : OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.Plan P) (C : OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.Setup P) (i : OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.Label P), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec53021_3397_1_730 P r C i) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg (ec53021_3397_1_25 P))) ec53021_3397_1_514 :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (r : OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.Plan P) (C : OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.Setup P) (i : OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.Label P) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.negM (ec53021_3397_1_730 P r C i) (ec53021_3397_1_25 P) ec53021_3397_1_514 (ec53021_3397_1_869 P r C i)

theorem ec53021_3397_1_876 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (r : OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.Plan P) (C : OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.Setup P) (i : OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.Label P), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec53021_3397_1_730 P r C i) (ec53021_3397_1_298 P) ec53021_3397_1_542 → @Eq.{1} Real (ec53021_3397_1_298 P) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale (nat_lit 10000) (OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters.X P)) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec53021_3397_1_730 P r C i) (Nat.add ec53021_3397_1_515 ec53021_3397_1_542) Bool.false :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (r : OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.Plan P) (C : OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.Setup P) (i : OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.Label P) ↦ ec53021_3397_1_735 P r C i (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale (nat_lit 10000) (OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters.X P)) (ec53021_3397_1_298 P) ec53021_3397_1_515 ec53021_3397_1_542 (ec53021_3397_1_868 P r C i)

theorem ec53021_3397_1_878 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (r : OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.Plan P) (C : OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.Setup P) (i : OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.Label P), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec53021_3397_1_730 P r C i) (OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters.X P) ec53021_3397_1_510 → @LE.le.{0} Real Real.instLE (ec53021_3397_1_251 P) (OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters.X P) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec53021_3397_1_730 P r C i) (Nat.add ec53021_3397_1_504 ec53021_3397_1_510) Bool.false :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (r : OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.Plan P) (C : OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.Setup P) (i : OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.Label P) ↦ ec53021_3397_1_738 P r C i (ec53021_3397_1_251 P) (OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters.X P) ec53021_3397_1_504 ec53021_3397_1_510 (ec53021_3397_1_871 P r C i)

theorem ec53021_3397_1_885 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (r : OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.Plan P) (C : OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.Setup P) (i : OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.Label P), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec53021_3397_1_730 P r C i) (ec53021_3397_1_319 P) ec53021_3397_1_492 → @Eq.{1} Real (ec53021_3397_1_319 P) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg (ec53021_3397_1_25 P)) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec53021_3397_1_730 P r C i) (Nat.add ec53021_3397_1_514 ec53021_3397_1_492) Bool.false :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (r : OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.Plan P) (C : OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.Setup P) (i : OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.Label P) ↦ ec53021_3397_1_735 P r C i (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg (ec53021_3397_1_25 P)) (ec53021_3397_1_319 P) ec53021_3397_1_514 ec53021_3397_1_492 (ec53021_3397_1_875 P r C i)

theorem ec53021_3397_1_887 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (r : OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.Plan P) (C : OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.Setup P) (i : OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.Label P), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec53021_3397_1_730 P r C i) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale (nat_lit 1000) (ec53021_3397_1_250 P)) (Nat.mul (nat_lit 1000) ec53021_3397_1_499) :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (r : OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.Plan P) (C : OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.Setup P) (i : OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.Label P) ↦ ec53021_3397_1_741 P r C i (ec53021_3397_1_250 P) ec53021_3397_1_499 (nat_lit 1000) (ec53021_3397_1_881 P r C i)

theorem ec53021_3397_1_894 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (r : OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.Plan P) (C : OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.Setup P) (i : OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.Label P), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec53021_3397_1_730 P r C i) (ec53021_3397_1_336 P) ec53021_3397_1_440 → @Eq.{1} Real (ec53021_3397_1_336 P) (ec53021_3397_1_319 P) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec53021_3397_1_730 P r C i) (Nat.add ec53021_3397_1_491 ec53021_3397_1_440) Bool.false :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (r : OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.Plan P) (C : OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.Setup P) (i : OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.Label P) ↦ ec53021_3397_1_735 P r C i (ec53021_3397_1_319 P) (ec53021_3397_1_336 P) ec53021_3397_1_491 ec53021_3397_1_440 (ec53021_3397_1_891 P r C i)

theorem ec53021_3397_1_903 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (r : OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.Plan P) (C : OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.Setup P) (i : OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.Label P), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec53021_3397_1_730 P r C i) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale (nat_lit 1000) (ec53021_3397_1_250 P)) ec53021_3397_1_505 → @Eq.{1} Real (ec53021_3397_1_395 P) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale (nat_lit 1000) (ec53021_3397_1_250 P)) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec53021_3397_1_730 P r C i) (Nat.add ec53021_3397_1_482 ec53021_3397_1_505) Bool.false :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (r : OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.Plan P) (C : OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.Setup P) (i : OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.Label P) ↦ ec53021_3397_1_740 P r C i (ec53021_3397_1_395 P) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale (nat_lit 1000) (ec53021_3397_1_250 P)) ec53021_3397_1_482 ec53021_3397_1_505 (ec53021_3397_1_897 P r C i)

theorem ec53021_3397_1_904 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (r : OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.Plan P) (C : OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.Setup P) (i : OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.Label P), @Eq.{1} Real (ec53021_3397_1_314 P) (ec53021_3397_1_298 P) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec53021_3397_1_730 P r C i) (Nat.add ec53021_3397_1_541 ec53021_3397_1_536) Bool.false :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (r : OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.Plan P) (C : OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.Setup P) (i : OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.Label P) ↦ ec53021_3397_1_819 P r C i (ec53021_3397_1_821 P r C i)

theorem ec53021_3397_1_905 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (r : OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.Plan P) (C : OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.Setup P) (i : OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.Label P), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec53021_3397_1_730 P r C i) (Nat.add ec53021_3397_1_541 ec53021_3397_1_536) Bool.false :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (r : OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.Plan P) (C : OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.Setup P) (i : OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.Label P) ↦ ec53021_3397_1_904 P r C i (ec53021_3397_1_300 P).2

theorem ec53021_3397_1_906 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (r : OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.Plan P) (C : OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.Setup P) (i : OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.Label P), @Eq.{1} Real (ec53021_3397_1_261 P) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale (nat_lit 214) (ec53021_3397_1_49 P)) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec53021_3397_1_730 P r C i) (Nat.add ec53021_3397_1_546 ec53021_3397_1_537) Bool.false :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (r : OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.Plan P) (C : OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.Setup P) (i : OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.Label P) ↦ ec53021_3397_1_807 P r C i (ec53021_3397_1_835 P r C i)

theorem ec53021_3397_1_912 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (r : OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.Plan P) (C : OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.Setup P) (i : OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.Label P), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec53021_3397_1_730 P r C i) (Nat.mul (Nat.succ (nat_lit 9830399)) ec53021_3397_1_629) Bool.false :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (r : OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.Plan P) (C : OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.Setup P) (i : OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.Label P) ↦ ec53021_3397_1_736 P r C i ec53021_3397_1_629 Bool.false (nat_lit 9830399) (ec53021_3397_1_905 P r C i)

theorem ec53021_3397_1_934 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (r : OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.Plan P) (C : OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.Setup P) (i : OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.Label P), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec53021_3397_1_730 P r C i) (ec53021_3397_1_395 P) ec53021_3397_1_486 → @Eq.{1} Real (ec53021_3397_1_409 P) (ec53021_3397_1_395 P) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec53021_3397_1_730 P r C i) (Nat.add ec53021_3397_1_422 ec53021_3397_1_486) Bool.false :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (r : OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.Plan P) (C : OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.Setup P) (i : OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.Label P) ↦ ec53021_3397_1_740 P r C i (ec53021_3397_1_409 P) (ec53021_3397_1_395 P) ec53021_3397_1_422 ec53021_3397_1_486 (ec53021_3397_1_930 P r C i)

theorem ec53021_3397_1_939 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (r : OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.Plan P) (C : OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.Setup P) (i : OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.Label P), @Eq.{1} Real (ec53021_3397_1_262 P) (ec53021_3397_1_73 P) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec53021_3397_1_730 P r C i) (Nat.add ec53021_3397_1_534 ec53021_3397_1_527) Bool.false :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (r : OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.Plan P) (C : OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.Setup P) (i : OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.Label P) ↦ ec53021_3397_1_842 P r C i (ec53021_3397_1_839 P r C i)

theorem ec53021_3397_1_940 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (r : OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.Plan P) (C : OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.Setup P) (i : OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.Label P), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec53021_3397_1_730 P r C i) (Nat.add ec53021_3397_1_534 ec53021_3397_1_527) Bool.false :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (r : OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.Plan P) (C : OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.Setup P) (i : OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.Label P) ↦ ec53021_3397_1_939 P r C i (ec53021_3397_1_207 P)

theorem ec53021_3397_1_945 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (r : OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.Plan P) (C : OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.Setup P) (i : OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.Label P), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec53021_3397_1_730 P r C i) (Nat.mul (Nat.succ (nat_lit 7012351)) ec53021_3397_1_620) Bool.false :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (r : OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.Plan P) (C : OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.Setup P) (i : OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.Label P) ↦ ec53021_3397_1_736 P r C i ec53021_3397_1_620 Bool.false (nat_lit 7012351) (ec53021_3397_1_940 P r C i)

theorem ec53021_3397_1_948 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (r : OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.Plan P) (C : OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.Setup P) (i : OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.Label P), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec53021_3397_1_730 P r C i) ec53021_3397_1_633 Bool.false → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec53021_3397_1_730 P r C i) (Nat.add ec53021_3397_1_625 ec53021_3397_1_633) (Bool.or Bool.false Bool.false) :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (r : OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.Plan P) (C : OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.Setup P) (i : OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.Label P) ↦ ec53021_3397_1_739 P r C i ec53021_3397_1_625 ec53021_3397_1_633 Bool.false Bool.false (ec53021_3397_1_945 P r C i)

theorem ec53021_3397_1_949 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (r : OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.Plan P) (C : OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.Setup P) (i : OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.Label P), @Eq.{1} Real (ec53021_3397_1_298 P) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale (nat_lit 10000) (OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters.X P)) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec53021_3397_1_730 P r C i) (Nat.add ec53021_3397_1_515 ec53021_3397_1_542) Bool.false :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (r : OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.Plan P) (C : OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.Setup P) (i : OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.Label P) ↦ ec53021_3397_1_876 P r C i (ec53021_3397_1_813 P r C i)

theorem ec53021_3397_1_950 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (r : OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.Plan P) (C : OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.Setup P) (i : OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.Label P), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec53021_3397_1_730 P r C i) (Nat.add ec53021_3397_1_515 ec53021_3397_1_542) Bool.false :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (r : OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.Plan P) (C : OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.Setup P) (i : OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.Label P) ↦ ec53021_3397_1_949 P r C i (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.Scale.linear (ec53021_3397_1_298 P) (OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters.X P) Bool.false (nat_lit 10000) (nat_lit 0) (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.Scale.left ec53021_3397_1_245 (OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters.X P) Bool.false (nat_lit 10000) (nat_lit 1) (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.Scale.nat (nat_lit 10000))))

theorem ec53021_3397_1_952 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (r : OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.Plan P) (C : OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.Setup P) (i : OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.Label P), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec53021_3397_1_730 P r C i) (Nat.mul (Nat.succ (nat_lit 9830399)) ec53021_3397_1_615) Bool.false :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (r : OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.Plan P) (C : OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.Setup P) (i : OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.Label P) ↦ ec53021_3397_1_736 P r C i ec53021_3397_1_615 Bool.false (nat_lit 9830399) (ec53021_3397_1_950 P r C i)

theorem ec53021_3397_1_953 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (r : OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.Plan P) (C : OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.Setup P) (i : OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.Label P), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec53021_3397_1_730 P r C i) ec53021_3397_1_586 Bool.false → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec53021_3397_1_730 P r C i) (Nat.add ec53021_3397_1_619 ec53021_3397_1_586) (Bool.or Bool.false Bool.false) :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (r : OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.Plan P) (C : OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.Setup P) (i : OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.Label P) ↦ ec53021_3397_1_739 P r C i ec53021_3397_1_619 ec53021_3397_1_586 Bool.false Bool.false (ec53021_3397_1_952 P r C i)

theorem ec53021_3397_1_958 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec53021_3397_1_679 P) (Nat.add ec53021_3397_1_642 ec53021_3397_1_652) (Bool.or Bool.true Bool.false) :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) ↦ ec53021_3397_1_857 P (ec53021_3397_1_862 P)

theorem ec53021_3397_1_959 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec53021_3397_1_679 P) ec53021_3397_1_716 Bool.false → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec53021_3397_1_679 P) (Nat.add ec53021_3397_1_701 ec53021_3397_1_716) (Bool.or Bool.true Bool.false) :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) ↦ ec53021_3397_1_685 P ec53021_3397_1_701 ec53021_3397_1_716 Bool.true Bool.false (ec53021_3397_1_958 P)

theorem ec53021_3397_1_963 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (r : OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.Plan P) (C : OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.Setup P) (i : OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.Label P), @LE.le.{0} Real Real.instLE (ec53021_3397_1_251 P) (OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters.X P) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec53021_3397_1_730 P r C i) (Nat.add ec53021_3397_1_504 ec53021_3397_1_510) Bool.false :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (r : OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.Plan P) (C : OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.Setup P) (i : OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.Label P) ↦ ec53021_3397_1_878 P r C i (ec53021_3397_1_864 P r C i)

theorem ec53021_3397_1_964 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (r : OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.Plan P) (C : OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.Setup P) (i : OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.Label P), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec53021_3397_1_730 P r C i) (Nat.add ec53021_3397_1_504 ec53021_3397_1_510) Bool.false :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (r : OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.Plan P) (C : OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.Setup P) (i : OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.Label P) ↦ ec53021_3397_1_963 P r C i (ec53021_3397_1_22 P)

theorem ec53021_3397_1_966 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (r : OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.Plan P) (C : OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.Setup P) (i : OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.Label P), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec53021_3397_1_730 P r C i) (Nat.mul (Nat.succ (nat_lit 76480511999)) ec53021_3397_1_607) Bool.false :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (r : OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.Plan P) (C : OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.Setup P) (i : OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.Label P) ↦ ec53021_3397_1_736 P r C i ec53021_3397_1_607 Bool.false (nat_lit 76480511999) (ec53021_3397_1_964 P r C i)

theorem ec53021_3397_1_969 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (r : OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.Plan P) (C : OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.Setup P) (i : OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.Label P), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec53021_3397_1_730 P r C i) ec53021_3397_1_690 Bool.false → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec53021_3397_1_730 P r C i) (Nat.add ec53021_3397_1_610 ec53021_3397_1_690) (Bool.or Bool.false Bool.false) :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (r : OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.Plan P) (C : OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.Setup P) (i : OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.Label P) ↦ ec53021_3397_1_739 P r C i ec53021_3397_1_610 ec53021_3397_1_690 Bool.false Bool.false (ec53021_3397_1_966 P r C i)

theorem ec53021_3397_1_973 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (r : OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.Plan P) (C : OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.Setup P) (i : OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.Label P), @Eq.{1} Real (ec53021_3397_1_319 P) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg (ec53021_3397_1_25 P)) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec53021_3397_1_730 P r C i) (Nat.add ec53021_3397_1_514 ec53021_3397_1_492) Bool.false :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (r : OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.Plan P) (C : OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.Setup P) (i : OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.Label P) ↦ ec53021_3397_1_885 P r C i (ec53021_3397_1_889 P r C i)

theorem ec53021_3397_1_975 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (r : OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.Plan P) (C : OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.Setup P) (i : OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.Label P), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec53021_3397_1_730 P r C i) (Nat.add ec53021_3397_1_514 ec53021_3397_1_492) Bool.false :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (r : OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.Plan P) (C : OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.Setup P) (i : OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.Label P) ↦ ec53021_3397_1_973 P r C i (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.Scale.linear (ec53021_3397_1_319 P) (OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters.X P) Bool.true (nat_lit 220) (nat_lit 0) (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.Scale.left ec53021_3397_1_258 (OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters.X P) Bool.true (nat_lit 220) (nat_lit 1) (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.Scale.negate ec53021_3397_1_238 Bool.false (nat_lit 220) (nat_lit 1) (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.Scale.nat (nat_lit 220)))))

theorem ec53021_3397_1_981 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (r : OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.Plan P) (C : OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.Setup P) (i : OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.Label P), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec53021_3397_1_730 P r C i) (Nat.mul (Nat.succ (nat_lit 9830399)) ec53021_3397_1_604) Bool.false :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (r : OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.Plan P) (C : OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.Setup P) (i : OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.Label P) ↦ ec53021_3397_1_736 P r C i ec53021_3397_1_604 Bool.false (nat_lit 9830399) (ec53021_3397_1_975 P r C i)

theorem ec53021_3397_1_983 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (r : OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.Plan P) (C : OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.Setup P) (i : OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.Label P), @Eq.{1} Real (ec53021_3397_1_395 P) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale (nat_lit 1000) (ec53021_3397_1_250 P)) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec53021_3397_1_730 P r C i) (Nat.add ec53021_3397_1_482 ec53021_3397_1_505) Bool.false :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (r : OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.Plan P) (C : OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.Setup P) (i : OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.Label P) ↦ ec53021_3397_1_903 P r C i (ec53021_3397_1_887 P r C i)

theorem ec53021_3397_1_984 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (r : OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.Plan P) (C : OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.Setup P) (i : OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.Label P), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec53021_3397_1_730 P r C i) (Nat.add ec53021_3397_1_482 ec53021_3397_1_505) Bool.false :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (r : OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.Plan P) (C : OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.Setup P) (i : OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.Label P) ↦ ec53021_3397_1_983 P r C i (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.Scale.linear (ec53021_3397_1_395 P) (ec53021_3397_1_250 P) Bool.false (nat_lit 1000) (nat_lit 0) (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.Scale.left ec53021_3397_1_236 (ec53021_3397_1_250 P) Bool.false (nat_lit 1000) (nat_lit 1) (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.Scale.nat (nat_lit 1000))))

theorem ec53021_3397_1_986 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (r : OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.Plan P) (C : OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.Setup P) (i : OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.Label P), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec53021_3397_1_730 P r C i) (Nat.mul (Nat.succ (nat_lit 9830399)) ec53021_3397_1_597) Bool.false :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (r : OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.Plan P) (C : OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.Setup P) (i : OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.Label P) ↦ ec53021_3397_1_736 P r C i ec53021_3397_1_597 Bool.false (nat_lit 9830399) (ec53021_3397_1_984 P r C i)

theorem ec53021_3397_1_988 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (r : OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.Plan P) (C : OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.Setup P) (i : OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.Label P), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec53021_3397_1_730 P r C i) ec53021_3397_1_608 Bool.false → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec53021_3397_1_730 P r C i) (Nat.add ec53021_3397_1_601 ec53021_3397_1_608) (Bool.or Bool.false Bool.false) :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (r : OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.Plan P) (C : OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.Setup P) (i : OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.Label P) ↦ ec53021_3397_1_739 P r C i ec53021_3397_1_601 ec53021_3397_1_608 Bool.false Bool.false (ec53021_3397_1_986 P r C i)

theorem ec53021_3397_1_990 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (r : OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.Plan P) (C : OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.Setup P) (i : OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.Label P), @Eq.{1} Real (ec53021_3397_1_336 P) (ec53021_3397_1_319 P) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec53021_3397_1_730 P r C i) (Nat.add ec53021_3397_1_491 ec53021_3397_1_440) Bool.false :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (r : OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.Plan P) (C : OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.Setup P) (i : OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.Label P) ↦ ec53021_3397_1_894 P r C i (ec53021_3397_1_922 P r C i)

theorem ec53021_3397_1_991 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (r : OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.Plan P) (C : OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.Setup P) (i : OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.Label P), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec53021_3397_1_730 P r C i) (Nat.add ec53021_3397_1_491 ec53021_3397_1_440) Bool.false :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (r : OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.Plan P) (C : OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.Setup P) (i : OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.Label P) ↦ ec53021_3397_1_990 P r C i (ec53021_3397_1_323 P).2

theorem ec53021_3397_1_994 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (r : OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.Plan P) (C : OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.Setup P) (i : OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.Label P), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec53021_3397_1_730 P r C i) (Nat.mul (Nat.succ (nat_lit 9830399)) ec53021_3397_1_588) Bool.false :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (r : OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.Plan P) (C : OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.Setup P) (i : OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.Label P) ↦ ec53021_3397_1_736 P r C i ec53021_3397_1_588 Bool.false (nat_lit 9830399) (ec53021_3397_1_991 P r C i)

theorem ec53021_3397_1_995 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (r : OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.Plan P) (C : OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.Setup P) (i : OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.Label P), @Eq.{1} Real (ec53021_3397_1_409 P) (ec53021_3397_1_395 P) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec53021_3397_1_730 P r C i) (Nat.add ec53021_3397_1_422 ec53021_3397_1_486) Bool.false :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (r : OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.Plan P) (C : OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.Setup P) (i : OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.Label P) ↦ ec53021_3397_1_934 P r C i (ec53021_3397_1_896 P r C i)

theorem ec53021_3397_1_996 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (r : OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.Plan P) (C : OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.Setup P) (i : OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.Label P), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec53021_3397_1_730 P r C i) (Nat.add ec53021_3397_1_422 ec53021_3397_1_486) Bool.false :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (r : OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.Plan P) (C : OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.Setup P) (i : OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.Label P) ↦ ec53021_3397_1_995 P r C i (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.exp_false (ec53021_3397_1_395 P)).2

theorem ec53021_3397_1_997 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (r : OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.Plan P) (C : OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.Setup P) (i : OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.Label P), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec53021_3397_1_730 P r C i) ec53021_3397_1_670 Bool.false → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec53021_3397_1_730 P r C i) (Nat.add ec53021_3397_1_592 ec53021_3397_1_670) (Bool.or Bool.false Bool.false) :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (r : OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.Plan P) (C : OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.Setup P) (i : OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.Label P) ↦ ec53021_3397_1_739 P r C i ec53021_3397_1_592 ec53021_3397_1_670 Bool.false Bool.false (ec53021_3397_1_994 P r C i)

theorem ec53021_3397_1_998 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (r : OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.Plan P) (C : OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.Setup P) (i : OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.Label P), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec53021_3397_1_730 P r C i) (Nat.mul (Nat.succ (nat_lit 9830399)) ec53021_3397_1_583) Bool.false :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (r : OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.Plan P) (C : OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.Setup P) (i : OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.Label P) ↦ ec53021_3397_1_736 P r C i ec53021_3397_1_583 Bool.false (nat_lit 9830399) (ec53021_3397_1_996 P r C i)

theorem ec53021_3397_1_1004 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (r : OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.Plan P) (C : OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.Setup P) (i : OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.Label P), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec53021_3397_1_730 P r C i) (Nat.add ec53021_3397_1_625 ec53021_3397_1_633) (Bool.or Bool.false Bool.false) :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (r : OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.Plan P) (C : OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.Setup P) (i : OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.Label P) ↦ ec53021_3397_1_948 P r C i (ec53021_3397_1_912 P r C i)

theorem ec53021_3397_1_1015 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (r : OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.Plan P) (C : OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.Setup P) (i : OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.Label P), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec53021_3397_1_730 P r C i) (Nat.add ec53021_3397_1_619 ec53021_3397_1_586) (Bool.or Bool.false Bool.false) :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (r : OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.Plan P) (C : OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.Setup P) (i : OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.Label P) ↦ ec53021_3397_1_953 P r C i (ec53021_3397_1_998 P r C i)

theorem ec53021_3397_1_1020 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (r : OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.Plan P) (C : OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.Setup P) (i : OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.Label P), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec53021_3397_1_730 P r C i) (Nat.add ec53021_3397_1_601 ec53021_3397_1_608) (Bool.or Bool.false Bool.false) :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (r : OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.Plan P) (C : OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.Setup P) (i : OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.Label P) ↦ ec53021_3397_1_988 P r C i (ec53021_3397_1_981 P r C i)

theorem ec53021_3397_1_1022 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (r : OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.Plan P) (C : OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.Setup P) (i : OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.Label P), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec53021_3397_1_730 P r C i) (Nat.add ec53021_3397_1_610 ec53021_3397_1_690) (Bool.or Bool.false Bool.false) :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (r : OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.Plan P) (C : OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.Setup P) (i : OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.Label P) ↦ ec53021_3397_1_969 P r C i (ec53021_3397_1_1004 P r C i)

theorem ec53021_3397_1_1026 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (r : OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.Plan P) (C : OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.Setup P) (i : OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.Label P), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec53021_3397_1_730 P r C i) (Nat.add ec53021_3397_1_592 ec53021_3397_1_670) (Bool.or Bool.false Bool.false) :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (r : OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.Plan P) (C : OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.Setup P) (i : OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.Label P) ↦ ec53021_3397_1_997 P r C i (ec53021_3397_1_1020 P r C i)

@[reducible] noncomputable def ec53021_3611_1_131 :
    Nat :=
  Nat.mul (nat_lit 70) ec53021_3611_1_105

@[reducible] noncomputable def ec53021_3611_1_135 :
    Nat :=
  ec53021_3611_1_115 (nat_lit 1)

@[reducible] noncomputable def ec53021_3611_1_156 :
    Nat :=
  ec53021_3611_1_76 ec53021_3611_1_26

@[reducible] noncomputable def ec53021_3611_1_174 :
    Nat :=
  Nat.mul (nat_lit 3519) ec53021_3611_1_135

@[reducible] noncomputable def ec53021_3611_1_196 :
    Nat :=
  ec53021_3611_1_107 ec53021_3611_1_14

@[reducible] noncomputable def ec53021_3611_1_197 :
    Nat :=
  Nat.mul (nat_lit 3519) ec53021_3611_1_146

@[reducible] noncomputable def ec53021_3611_1_204 :
    Nat → Nat :=
  Nat.add ec53021_3611_1_174

@[reducible] noncomputable def ec53021_3611_1_220 :
    Nat :=
  Nat.mul (nat_lit 256) ec53021_3611_1_196

@[reducible] noncomputable def ec53021_3611_1_318 :
    Nat :=
  ec53021_3611_1_204 ec53021_3611_1_220

@[reducible] noncomputable def ec53021_3611_1_321 :
    Nat :=
  ec53021_3611_1_240 ec53021_3611_1_196

@[reducible] noncomputable def ec53021_3611_1_322 :
    Nat :=
  Nat.add ec53021_3611_1_198 ec53021_3611_1_212

@[reducible] noncomputable def ec53021_3611_1_330 :
    Nat :=
  ec53021_3611_1_204 ec53021_3611_1_245

@[reducible] noncomputable def ec53021_3611_1_340 :
    Nat :=
  ec53021_3611_1_22 ec53021_3611_1_322

@[reducible] noncomputable def ec53021_3611_1_341 :
    Nat :=
  ec53021_3611_1_22 ec53021_3611_1_321

@[reducible] noncomputable def ec53021_3611_1_416 :
    Nat :=
  ec53021_3611_1_411 (nat_lit 1)

@[reducible] noncomputable def ec53021_3611_1_432 :
    Nat :=
  ec53021_3611_1_411 ec53021_3611_1_19

@[reducible] noncomputable def ec53021_3611_1_433 :
    Nat :=
  Nat.add (nat_lit 0) ec53021_3611_1_416

@[reducible] noncomputable def ec53021_3611_1_442 :
    Nat :=
  ec53021_3611_1_411 ec53021_3611_1_55

@[reducible] noncomputable def ec53021_3611_1_453 :
    Nat :=
  Nat.mul (Nat.succ (nat_lit 7693568)) ec53021_3611_1_433

theorem ec53021_3611_1_456 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (d : Nat) (x : Real) (t : OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 16124) d), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 16124) ec53021_3611_1_100 (ec53021_3611_1_390 P) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 16124) d) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 16124) d x t) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 16124) ec53021_3611_1_100 (ec53021_3611_1_390 P)) x (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.pos ec53021_3611_1_100 d) :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) ↦ ec53021_3611_1_141 (ec53021_3611_1_390 P)

theorem ec53021_3611_1_459 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 16124) ec53021_3611_1_100 (ec53021_3611_1_390 P) ec53021_3611_1_100 (ec53021_3611_1_390 P) :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) ↦ ec53021_3611_1_150 (ec53021_3611_1_390 P)

theorem ec53021_3611_1_461 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (d : Nat) (x : Real) (t : OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 16124) d), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 16124) ec53021_3611_1_100 (ec53021_3611_1_390 P) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 16124) d) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 16124) d x t) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 16124) ec53021_3611_1_100 (ec53021_3611_1_390 P)) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg x) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.neg ec53021_3611_1_100 d) :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) ↦ ec53021_3611_1_158 (ec53021_3611_1_390 P)

theorem ec53021_3611_1_463 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (d : Nat) (x : Real) (t : OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 16124) d), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 16124) ec53021_3611_1_100 (ec53021_3611_1_390 P) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 16124) d) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 16124) d x t) → @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 16124) ec53021_3611_1_100 (ec53021_3611_1_390 P) d t :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) ↦ ec53021_3611_1_148 (ec53021_3611_1_390 P)

@[reducible] noncomputable def ec53021_3611_1_464 :
    Nat :=
  ec53021_3611_1_411 ec53021_3611_1_96

@[reducible] noncomputable def ec53021_3611_1_485 :
    Nat :=
  ec53021_3611_1_411 ec53021_3611_1_145

@[reducible] noncomputable def ec53021_3611_1_496 :
    Nat :=
  ec53021_3611_1_411 ec53021_3611_1_181

@[reducible] noncomputable def ec53021_3611_1_499 :
    Nat :=
  Nat.mul (nat_lit 100) ec53021_3611_1_485

@[reducible] noncomputable def ec53021_3611_1_509 :
    Nat :=
  ec53021_3611_1_411 ec53021_3611_1_230

@[reducible] noncomputable def ec53021_3611_1_522 :
    Nat :=
  ec53021_3611_1_411 ec53021_3611_1_250

@[reducible] noncomputable def ec53021_3611_1_537 :
    Nat :=
  ec53021_3611_1_411 ec53021_3611_1_264

@[reducible] noncomputable def ec53021_3611_1_541 :
    Nat :=
  Nat.mul (nat_lit 256) ec53021_3611_1_522

@[reducible] noncomputable def ec53021_3611_1_570 :
    Nat :=
  ec53021_3611_1_411 ec53021_3611_1_280

@[reducible] noncomputable def ec53021_3611_1_592 :
    Nat :=
  ec53021_3611_1_411 ec53021_3611_1_290

@[reducible] noncomputable def ec53021_3611_1_599 :
    Nat :=
  ec53021_3611_1_411 ec53021_3611_1_304

@[reducible] noncomputable def ec53021_3611_1_605 :
    Nat :=
  Nat.mul (nat_lit 214) ec53021_3611_1_599

@[reducible] noncomputable def ec53021_3611_1_614 :
    Nat :=
  ec53021_3611_1_411 ec53021_3611_1_316

@[reducible] noncomputable def ec53021_3611_1_622 :
    Nat :=
  ec53021_3611_1_411 ec53021_3611_1_335

theorem ec53021_3611_1_624 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 16124) ec53021_3611_1_100 (ec53021_3611_1_559 P) ec53021_3611_1_100 (ec53021_3611_1_559 P) :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) ↦ ec53021_3611_1_150 (ec53021_3611_1_559 P)

theorem ec53021_3611_1_626 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (d : Nat) (x : Real) (t : OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 16124) d), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 16124) ec53021_3611_1_100 (ec53021_3611_1_559 P) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 16124) d) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 16124) d x t) → @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 16124) ec53021_3611_1_100 (ec53021_3611_1_559 P) d t :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) ↦ ec53021_3611_1_148 (ec53021_3611_1_559 P)

theorem ec53021_3611_1_627 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (d : Nat) (x : Real) (t : OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 16124) d), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 16124) ec53021_3611_1_100 (ec53021_3611_1_559 P) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 16124) d) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 16124) d x t) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 16124) ec53021_3611_1_100 (ec53021_3611_1_559 P)) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg x) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.neg ec53021_3611_1_100 d) :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) ↦ ec53021_3611_1_158 (ec53021_3611_1_559 P)

theorem ec53021_3611_1_628 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (d : Nat) (x : Real) (t : OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 16124) d), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 16124) ec53021_3611_1_100 (ec53021_3611_1_559 P) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 16124) d) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 16124) d x t) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 16124) ec53021_3611_1_100 (ec53021_3611_1_559 P)) x (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.pos ec53021_3611_1_100 d) :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) ↦ ec53021_3611_1_141 (ec53021_3611_1_559 P)

@[reducible] noncomputable def ec53021_3611_1_633 :
    Nat :=
  ec53021_3611_1_411 ec53021_3611_1_345

@[reducible] noncomputable def ec53021_3611_1_639 :
    Nat :=
  ec53021_3611_1_411 ec53021_3611_1_364

@[reducible] noncomputable def ec53021_3611_1_643 :
    Nat :=
  ec53021_3611_1_411 ec53021_3611_1_376

@[reducible] noncomputable def ec53021_3611_1_648 :
    Nat :=
  ec53021_3611_1_411 ec53021_3611_1_391

@[reducible] noncomputable def ec53021_3611_1_681 :
    Nat :=
  Nat.add ec53021_3611_1_424 ec53021_3611_1_499

@[reducible] noncomputable def ec53021_3611_1_685 :
    Nat :=
  Nat.add ec53021_3611_1_498 ec53021_3611_1_432

@[reducible] noncomputable def ec53021_3611_1_692 :
    Nat :=
  ec53021_3611_1_8 ec53021_3611_1_685

@[reducible] noncomputable def ec53021_3611_1_696 :
    Nat :=
  Nat.mul (Nat.succ (nat_lit 111500)) ec53021_3611_1_681

@[reducible] noncomputable def ec53021_3611_1_709 :
    Nat :=
  Nat.add ec53021_3611_1_540 ec53021_3611_1_442

@[reducible] noncomputable def ec53021_3611_1_715 :
    Nat :=
  ec53021_3611_1_23 ec53021_3611_1_709

@[reducible] noncomputable def ec53021_3611_1_718 :
    Nat :=
  Nat.add ec53021_3611_1_588 ec53021_3611_1_464

@[reducible] noncomputable def ec53021_3611_1_719 :
    Nat :=
  Nat.add ec53021_3611_1_497 ec53021_3611_1_541

@[reducible] noncomputable def ec53021_3611_1_722 :
    Nat :=
  Nat.add ec53021_3611_1_426 ec53021_3611_1_622

@[reducible] noncomputable def ec53021_3611_1_723 :
    Nat :=
  Nat.add ec53021_3611_1_538 ec53021_3611_1_509

@[reducible] noncomputable def ec53021_3611_1_724 :
    Nat :=
  Nat.mul (Nat.succ (nat_lit 13049)) ec53021_3611_1_719

@[reducible] noncomputable def ec53021_3611_1_725 :
    Nat :=
  ec53021_3611_1_23 ec53021_3611_1_718

@[reducible] noncomputable def ec53021_3611_1_729 :
    Nat :=
  ec53021_3611_1_8 ec53021_3611_1_723

@[reducible] noncomputable def ec53021_3611_1_730 :
    Nat :=
  ec53021_3611_1_8 ec53021_3611_1_722

@[reducible] noncomputable def ec53021_3611_1_738 :
    Nat :=
  Nat.add ec53021_3611_1_570 ec53021_3611_1_592

@[reducible] noncomputable def ec53021_3611_1_740 :
    Nat :=
  Nat.add ec53021_3611_1_486 ec53021_3611_1_643

@[reducible] noncomputable def ec53021_3611_1_741 :
    Nat :=
  Nat.add ec53021_3611_1_613 ec53021_3611_1_537

theorem ec53021_3611_1_743 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 16124) ec53021_3611_1_100 (ec53021_3611_1_390 P) ec53021_3611_1_47 (ec53021_3611_1_293 P) :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) ↦ ec53021_3611_1_463 P ec53021_3611_1_47 (ec53021_3611_1_102 P) (ec53021_3611_1_293 P) (ec53021_3611_1_459 P)

@[reducible] noncomputable def ec53021_3611_1_745 :
    Nat :=
  Nat.mul (Nat.succ (nat_lit 3372799)) ec53021_3611_1_740

@[reducible] noncomputable def ec53021_3611_1_746 :
    Nat :=
  ec53021_3611_1_23 ec53021_3611_1_741

@[reducible] noncomputable def ec53021_3611_1_751 :
    Nat :=
  ec53021_3611_1_629 ec53021_3611_1_599

@[reducible] noncomputable def ec53021_3611_1_753 :
    Nat :=
  Nat.mul (Nat.succ (nat_lit 550399)) ec53021_3611_1_751

@[reducible] noncomputable def ec53021_3611_1_755 :
    Nat :=
  Nat.add ec53021_3611_1_631 ec53021_3611_1_605

@[reducible] noncomputable def ec53021_3611_1_756 :
    Nat :=
  ec53021_3611_1_23 ec53021_3611_1_755

@[reducible] noncomputable def ec53021_3611_1_762 :
    Nat :=
  Nat.add ec53021_3611_1_633 ec53021_3611_1_643

@[reducible] noncomputable def ec53021_3611_1_765 :
    Nat :=
  ec53021_3611_1_652 ec53021_3611_1_639

@[reducible] noncomputable def ec53021_3611_1_768 :
    Nat :=
  ec53021_3611_1_23 ec53021_3611_1_765

@[reducible] noncomputable def ec53021_3611_1_800 :
    Nat :=
  Nat.add ec53021_3611_1_690 ec53021_3611_1_648

@[reducible] noncomputable def ec53021_3611_1_802 :
    Nat :=
  ec53021_3611_1_23 ec53021_3611_1_800

@[reducible] noncomputable def ec53021_3611_1_808 :
    Nat :=
  Nat.add ec53021_3611_1_750 ec53021_3611_1_496

@[reducible] noncomputable def ec53021_3611_1_809 :
    Nat :=
  Nat.add ec53021_3611_1_753 ec53021_3611_1_453

@[reducible] noncomputable def ec53021_3611_1_811 :
    Nat :=
  ec53021_3611_1_8 ec53021_3611_1_808

theorem ec53021_3611_1_816 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 16124) ec53021_3611_1_100 (ec53021_3611_1_390 P) ec53021_3611_1_14 ec53021_3611_1_178 :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) ↦ ec53021_3611_1_463 P ec53021_3611_1_14 (ec53021_3611_1_54 P) ec53021_3611_1_178 (ec53021_3611_1_743 P)

@[reducible] noncomputable def ec53021_3611_1_818 :
    Nat :=
  Nat.add ec53021_3611_1_470 ec53021_3611_1_762

theorem ec53021_3611_1_819 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 16124) ec53021_3611_1_100 (ec53021_3611_1_559 P) ec53021_3611_1_47 ec53021_3611_1_451 :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) ↦ ec53021_3611_1_626 P ec53021_3611_1_47 (ec53021_3611_1_102 P) ec53021_3611_1_451 (ec53021_3611_1_624 P)

@[reducible] noncomputable def ec53021_3611_1_821 :
    Nat :=
  ec53021_3611_1_23 ec53021_3611_1_818

@[reducible] noncomputable def ec53021_3611_1_823 :
    Nat :=
  Nat.add ec53021_3611_1_647 ec53021_3611_1_738

@[reducible] noncomputable def ec53021_3611_1_825 :
    Nat :=
  ec53021_3611_1_23 ec53021_3611_1_823

@[reducible] noncomputable def ec53021_3611_1_829 :
    Nat :=
  Nat.add ec53021_3611_1_760 ec53021_3611_1_614

@[reducible] noncomputable def ec53021_3611_1_832 :
    Nat :=
  ec53021_3611_1_23 ec53021_3611_1_829

@[reducible] noncomputable def ec53021_3611_1_837 :
    Nat :=
  Nat.add ec53021_3611_1_745 ec53021_3611_1_692

@[reducible] noncomputable def ec53021_3611_1_838 :
    Nat :=
  Nat.add ec53021_3611_1_696 ec53021_3611_1_746

@[reducible] noncomputable def ec53021_3611_1_859 :
    Nat :=
  Nat.add ec53021_3611_1_756 ec53021_3611_1_749

@[reducible] noncomputable def ec53021_3611_1_867 :
    Nat :=
  Nat.add ec53021_3611_1_811 ec53021_3611_1_729

@[reducible] noncomputable def ec53021_3611_1_868 :
    Nat :=
  Nat.add ec53021_3611_1_715 ec53021_3611_1_821

theorem ec53021_3611_1_869 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 16124) ec53021_3611_1_100 (ec53021_3611_1_559 P) ec53021_3611_1_14 ec53021_3611_1_178 :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) ↦ ec53021_3611_1_626 P ec53021_3611_1_14 ec53021_3611_1_334 ec53021_3611_1_178 (ec53021_3611_1_819 P)

@[reducible] noncomputable def ec53021_3611_1_874 :
    Nat :=
  Nat.add ec53021_3611_1_730 ec53021_3611_1_832

@[reducible] noncomputable def ec53021_3611_1_882 :
    Nat :=
  Nat.add ec53021_3611_1_768 ec53021_3611_1_837

@[reducible] noncomputable def ec53021_3611_1_883 :
    Nat :=
  Nat.add ec53021_3611_1_825 ec53021_3611_1_802

@[reducible] noncomputable def ec53021_3611_1_888 :
    Nat :=
  Nat.add ec53021_3611_1_809 ec53021_3611_1_838

@[reducible] noncomputable def ec53021_3611_1_895 :
    Nat :=
  Nat.add ec53021_3611_1_724 ec53021_3611_1_874

@[reducible] noncomputable def ec53021_3611_1_915 :
    Nat :=
  Nat.add ec53021_3611_1_725 ec53021_3611_1_883

@[reducible] noncomputable def ec53021_3611_1_928 :
    Nat :=
  Nat.add ec53021_3611_1_859 ec53021_3611_1_882

@[reducible] noncomputable def ec53021_3611_1_951 :
    Nat :=
  Nat.add ec53021_3611_1_867 ec53021_3611_1_895

@[reducible] noncomputable def ec53021_3611_1_953 :
    Nat :=
  Nat.add ec53021_3611_1_868 ec53021_3611_1_915

@[reducible] noncomputable def ec53021_3611_1_960 :
    Nat :=
  Nat.add ec53021_3611_1_888 ec53021_3611_1_928

theorem ec53021_3611_1_995 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters), @LT.lt.{0} Real Real.instLT OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.zero (OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters.X P) :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.chainSW OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.zero (ec53021_3611_1_286 P) (OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters.X P) (ec53021_3611_1_976 P) (ec53021_3611_1_29 P)

@[reducible] noncomputable def ec53021_3611_1_999 :
    Nat :=
  Nat.add ec53021_3611_1_951 ec53021_3611_1_953

theorem ec53021_3611_1_1032 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (r : OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.Plan P), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec53021_3611_1_937 P r) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.add (ec53021_3611_1_296 P) ec53021_3611_1_43) (Nat.add ec53021_3611_1_633 ec53021_3611_1_643) :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (r : OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.Plan P) ↦ ec53021_3611_1_941 P r (ec53021_3611_1_296 P) ec53021_3611_1_43 ec53021_3611_1_633 ec53021_3611_1_643 (ec53021_3611_1_940 P r ec53021_3611_1_345 (ec53021_3611_1_296 P) (ec53021_3611_1_912 P r) (ec53021_3611_1_1013 P r)) (ec53021_3611_1_1006 P r)

theorem ec53021_3611_1_1036 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (r : OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.Plan P), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec53021_3611_1_900 P r) (Nat.mul (Nat.succ (nat_lit 3199)) ec53021_3611_1_714) Bool.false :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (r : OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.Plan P) ↦ ec53021_3611_1_903 P r ec53021_3611_1_714 Bool.false (nat_lit 3199) (ec53021_3611_1_908 P r (ec53021_3611_1_89 P) (ec53021_3611_1_299 P) ec53021_3611_1_525 ec53021_3611_1_481 (ec53021_3611_1_905 P r (ec53021_3611_1_54 P) ec53021_3611_1_507 (nat_lit 300) (ec53021_3611_1_896 P r ec53021_3611_1_294 (ec53021_3611_1_54 P) (ec53021_3611_1_863 P r) (ec53021_3611_1_1005 P r))) (ec53021_3611_1_897 P r ec53021_3611_1_263 (ec53021_3611_1_299 P) (ec53021_3611_1_831 P) (ec53021_3611_1_1012 P r)) (ec53021_3611_1_243 P))

theorem ec53021_3611_1_1040 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (r : OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.Plan P), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec53021_3611_1_937 P r) (Nat.mul (Nat.succ (nat_lit 6399)) ec53021_3611_1_765) Bool.false :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (r : OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.Plan P) ↦ ec53021_3611_1_949 P r ec53021_3611_1_765 Bool.false (nat_lit 6399) (ec53021_3611_1_942 P r ec53021_3611_1_82 ec53021_3611_1_33 ec53021_3611_1_650 ec53021_3611_1_639 (ec53021_3611_1_1010 P r) (ec53021_3611_1_940 P r ec53021_3611_1_364 ec53021_3611_1_33 (ec53021_3611_1_919 P r) (ec53021_3611_1_1007 P r)) (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.Scale.Kpower Bool.false (nat_lit 64) (nat_lit 6) (nat_lit 2) (@Eq.refl.{1} Bool Bool.true)))

theorem ec53021_3611_1_1042 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (r : OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.Plan P), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec53021_3611_1_937 P r) (ec53021_3611_1_299 P) ec53021_3611_1_537 → @Eq.{1} Real (ec53021_3611_1_299 P) (ec53021_3611_1_89 P) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec53021_3611_1_937 P r) (Nat.add ec53021_3611_1_613 ec53021_3611_1_537) Bool.false :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (r : OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.Plan P) ↦ ec53021_3611_1_942 P r (ec53021_3611_1_89 P) (ec53021_3611_1_299 P) ec53021_3611_1_613 ec53021_3611_1_537 (ec53021_3611_1_945 P r (ec53021_3611_1_54 P) ec53021_3611_1_601 (nat_lit 300) (ec53021_3611_1_936 P r ec53021_3611_1_304 (ec53021_3611_1_54 P) (ec53021_3611_1_875 P r) (ec53021_3611_1_1025 P r)))

theorem ec53021_3611_1_1044 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (r : OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.Plan P), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec53021_3611_1_900 P r) ec53021_3611_1_728 Bool.false → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec53021_3611_1_900 P r) (Nat.add ec53021_3611_1_717 ec53021_3611_1_728) (Bool.or Bool.false Bool.false) :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (r : OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.Plan P) ↦ ec53021_3611_1_906 P r ec53021_3611_1_717 ec53021_3611_1_728 Bool.false Bool.false (ec53021_3611_1_1036 P r)

theorem ec53021_3611_1_1045 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (r : OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.Plan P), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec53021_3611_1_937 P r) (ec53021_3611_1_489 P) ec53021_3611_1_464 → @LE.le.{0} Real Real.instLE (ec53021_3611_1_46 P r) (ec53021_3611_1_489 P) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec53021_3611_1_937 P r) (Nat.add ec53021_3611_1_588 ec53021_3611_1_464) Bool.false :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (r : OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.Plan P) ↦ ec53021_3611_1_950 P r (ec53021_3611_1_46 P r) (ec53021_3611_1_489 P) ec53021_3611_1_588 ec53021_3611_1_464 (ec53021_3611_1_1035 P r)

theorem ec53021_3611_1_1052 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (r : OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.Plan P), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec53021_3611_1_937 P r) ec53021_3611_1_837 Bool.false → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec53021_3611_1_937 P r) (Nat.add ec53021_3611_1_768 ec53021_3611_1_837) (Bool.or Bool.false Bool.false) :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (r : OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.Plan P) ↦ ec53021_3611_1_946 P r ec53021_3611_1_768 ec53021_3611_1_837 Bool.false Bool.false (ec53021_3611_1_1040 P r)

theorem ec53021_3611_1_1058 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (r : OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.Plan P) (C : OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.Setup P) (i : OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.Label P), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 354177486215223391175200) ec53021_3611_1_510 (ec53021_3611_1_971 P r C i)) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg (ec53021_3611_1_52 P r)) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.neg ec53021_3611_1_510 ec53021_3611_1_446) :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (r : OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.Plan P) (C : OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.Setup P) (i : OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.Label P) ↦ ec53021_3611_1_981 P r C i ec53021_3611_1_446 (ec53021_3611_1_52 P r) (ec53021_3611_1_962 P r C i) (ec53021_3611_1_1030 P r C i)

theorem ec53021_3611_1_1059 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (r : OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.Plan P), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec53021_3611_1_937 P r) (ec53021_3611_1_46 P r) ec53021_3611_1_592 → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec53021_3611_1_937 P r) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.add (ec53021_3611_1_401 P) (ec53021_3611_1_46 P r)) (Nat.add ec53021_3611_1_570 ec53021_3611_1_592) :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (r : OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.Plan P) ↦ ec53021_3611_1_941 P r (ec53021_3611_1_401 P) (ec53021_3611_1_46 P r) ec53021_3611_1_570 ec53021_3611_1_592 (ec53021_3611_1_1048 P r)

theorem ec53021_3611_1_1065 :
    OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass ec53021_3611_1_616 (Nat.add ec53021_3611_1_347 ec53021_3611_1_323) (Bool.or Bool.true Bool.false) :=
  ec53021_3611_1_1055 (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.mul ec53021_3611_1_616 ec53021_3611_1_302 Bool.false (nat_lit 255) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.ofEqRev ec53021_3611_1_616 ec53021_3611_1_37 ec53021_3611_1_334 ec53021_3611_1_235 ec53021_3611_1_146 (ec53021_3611_1_604 ec53021_3611_1_47 ec53021_3611_1_37 ec53021_3611_1_448 ec53021_3611_1_612) (ec53021_3611_1_610 (nat_lit 1) ec53021_3611_1_334 (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.nil (nat_lit 16124)) ec53021_3611_1_866) ec53021_3611_1_528))

theorem ec53021_3611_1_1068 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (r : OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.Plan P), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec53021_3611_1_937 P r) (ec53021_3611_1_35 P) ec53021_3611_1_442 → @LE.le.{0} Real Real.instLE (ec53021_3611_1_299 P) (ec53021_3611_1_35 P) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec53021_3611_1_937 P r) (Nat.add ec53021_3611_1_540 ec53021_3611_1_442) Bool.false :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (r : OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.Plan P) ↦ ec53021_3611_1_950 P r (ec53021_3611_1_299 P) (ec53021_3611_1_35 P) ec53021_3611_1_540 ec53021_3611_1_442 (ec53021_3611_1_1062 P r)

theorem ec53021_3611_1_1070 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (r : OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.Plan P), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec53021_3611_1_900 P r) (Nat.add ec53021_3611_1_378 ec53021_3611_1_551) Bool.false :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (r : OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.Plan P) ↦ ec53021_3611_1_1053 P r (ec53021_3611_1_973 P)

theorem ec53021_3611_1_1074 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (r : OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.Plan P), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec53021_3611_1_937 P r) (ec53021_3611_1_375 P) ec53021_3611_1_614 → @Eq.{1} Real (ec53021_3611_1_375 P) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.add (ec53021_3611_1_102 P) ec53021_3611_1_33) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec53021_3611_1_937 P r) (Nat.add ec53021_3611_1_760 ec53021_3611_1_614) Bool.false :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (r : OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.Plan P) ↦ ec53021_3611_1_942 P r (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.add (ec53021_3611_1_102 P) ec53021_3611_1_33) (ec53021_3611_1_375 P) ec53021_3611_1_760 ec53021_3611_1_614 (ec53021_3611_1_1064 P r)

theorem ec53021_3611_1_1077 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (r : OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.Plan P), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec53021_3611_1_900 P r) (Nat.mul (Nat.succ (nat_lit 275199)) ec53021_3611_1_676) Bool.false :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (r : OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.Plan P) ↦ ec53021_3611_1_903 P r ec53021_3611_1_676 Bool.false (nat_lit 275199) (ec53021_3611_1_1070 P r)

theorem ec53021_3611_1_1078 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (r : OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.Plan P) (C : OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.Setup P) (i : OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.Label P), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec53021_3611_1_978 P r C i) (ec53021_3611_1_638 P) ec53021_3611_1_575 → @LE.le.{0} Real Real.instLE (ec53021_3611_1_52 P r) (ec53021_3611_1_638 P) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec53021_3611_1_978 P r C i) (Nat.add ec53021_3611_1_700 ec53021_3611_1_575) Bool.false :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (r : OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.Plan P) (C : OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.Setup P) (i : OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.Label P) ↦ ec53021_3611_1_991 P r C i (ec53021_3611_1_52 P r) (ec53021_3611_1_638 P) ec53021_3611_1_700 ec53021_3611_1_575 (ec53021_3611_1_1058 P r C i)

theorem ec53021_3611_1_1079 :
    @LT.lt.{0} Real Real.instLT ec53021_3611_1_120 ec53021_3611_1_348 :=
  ec53021_3611_1_136 ec53021_3611_1_533 (Nat.add ec53021_3611_1_347 ec53021_3611_1_323) ec53021_3611_1_120 ec53021_3611_1_348 (Nat.mul (nat_lit 3519) ec53021_3611_1_196) (Nat.mul (nat_lit 256) ec53021_3611_1_135) (ec53021_3611_1_618 ec53021_3611_1_69 ec53021_3611_1_196 (nat_lit 3519) (ec53021_3611_1_610 ec53021_3611_1_14 ec53021_3611_1_69 ec53021_3611_1_372 ec53021_3611_1_812)) (ec53021_3611_1_617 ec53021_3611_1_334 ec53021_3611_1_135 (nat_lit 256) (ec53021_3611_1_604 (nat_lit 1) ec53021_3611_1_334 (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.nil (nat_lit 16124)) ec53021_3611_1_866)) (nat_lit 0) (@Eq.refl.{1} Bool Bool.true) ec53021_3611_1_1065

theorem ec53021_3611_1_1080 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (r : OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.Plan P), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec53021_3611_1_937 P r) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale (nat_lit 256) ec53021_3611_1_39) (Nat.mul (nat_lit 256) ec53021_3611_1_522) :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (r : OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.Plan P) ↦ ec53021_3611_1_944 P r ec53021_3611_1_39 ec53021_3611_1_522 (nat_lit 256) (ec53021_3611_1_1071 P r)

theorem ec53021_3611_1_1087 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (r : OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.Plan P), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec53021_3611_1_900 P r) (Nat.add ec53021_3611_1_505 ec53021_3611_1_407) Bool.false :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (r : OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.Plan P) ↦ ec53021_3611_1_1066 P r (ec53021_3611_1_998 P r)

theorem ec53021_3611_1_1089 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (r : OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.Plan P) (C : OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.Setup P) (i : OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.Label P), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 354177486215223391175200) ec53021_3611_1_510 (ec53021_3611_1_971 P r C i)) (ec53021_3611_1_479 P r) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.pos ec53021_3611_1_510 ec53021_3611_1_428) :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (r : OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.Plan P) (C : OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.Setup P) (i : OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.Label P) ↦ ec53021_3611_1_980 P r C i ec53021_3611_1_428 (ec53021_3611_1_479 P r) (ec53021_3611_1_959 P r C i) (ec53021_3611_1_1057 P r C i)

theorem ec53021_3611_1_1091 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (r : OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.Plan P), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec53021_3611_1_937 P r) ec53021_3611_1_42 ec53021_3611_1_509 → @Eq.{1} Real ec53021_3611_1_42 ec53021_3611_1_72 → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec53021_3611_1_937 P r) (Nat.add ec53021_3611_1_538 ec53021_3611_1_509) Bool.false :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (r : OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.Plan P) ↦ ec53021_3611_1_942 P r ec53021_3611_1_72 ec53021_3611_1_42 ec53021_3611_1_538 ec53021_3611_1_509 (ec53021_3611_1_1081 P r)

theorem ec53021_3611_1_1094 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec53021_3611_1_625 P) (Nat.add ec53021_3611_1_174 ec53021_3611_1_220) Bool.true :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.ofLT (ec53021_3611_1_625 P) ec53021_3611_1_120 ec53021_3611_1_348 ec53021_3611_1_174 ec53021_3611_1_220 (ec53021_3611_1_636 P ec53021_3611_1_69 ec53021_3611_1_135 (nat_lit 3519) (ec53021_3611_1_627 P (nat_lit 1) ec53021_3611_1_69 (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.nil (nat_lit 16124)) (ec53021_3611_1_869 P))) (ec53021_3611_1_632 P ec53021_3611_1_334 ec53021_3611_1_196 (nat_lit 256) (ec53021_3611_1_628 P ec53021_3611_1_14 ec53021_3611_1_334 ec53021_3611_1_178 (ec53021_3611_1_819 P))) ec53021_3611_1_1079

theorem ec53021_3611_1_1098 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec53021_3611_1_625 P) ec53021_3611_1_340 Bool.false → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec53021_3611_1_625 P) (Nat.add ec53021_3611_1_318 ec53021_3611_1_340) (Bool.or Bool.true Bool.false) :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.sum (ec53021_3611_1_625 P) ec53021_3611_1_318 ec53021_3611_1_340 Bool.true Bool.false (ec53021_3611_1_1094 P)

theorem ec53021_3611_1_1099 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (r : OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.Plan P), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec53021_3611_1_900 P r) (Nat.mul (Nat.succ (nat_lit 3199)) ec53021_3611_1_672) Bool.false :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (r : OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.Plan P) ↦ ec53021_3611_1_903 P r ec53021_3611_1_672 Bool.false (nat_lit 3199) (ec53021_3611_1_1087 P r)

theorem ec53021_3611_1_1100 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (r : OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.Plan P), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec53021_3611_1_900 P r) (Nat.add ec53021_3611_1_403 ec53021_3611_1_733) Bool.false :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (r : OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.Plan P) ↦ ec53021_3611_1_1075 P r (ec53021_3611_1_1000 P)

theorem ec53021_3611_1_1102 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (r : OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.Plan P), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec53021_3611_1_900 P r) (Nat.add ec53021_3611_1_478 ec53021_3611_1_392) Bool.false :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (r : OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.Plan P) ↦ ec53021_3611_1_1085 P r (ec53021_3611_1_994 P)

theorem ec53021_3611_1_1103 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (r : OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.Plan P), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec53021_3611_1_900 P r) (Nat.mul (Nat.succ (nat_lit 3199)) ec53021_3611_1_770) Bool.false :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (r : OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.Plan P) ↦ ec53021_3611_1_903 P r ec53021_3611_1_770 Bool.false (nat_lit 3199) (ec53021_3611_1_1100 P r)

theorem ec53021_3611_1_1104 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (r : OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.Plan P), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec53021_3611_1_937 P r) ec53021_3611_1_334 ec53021_3611_1_432 → @Eq.{1} Real ec53021_3611_1_334 ec53021_3611_1_37 → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec53021_3611_1_937 P r) (Nat.add ec53021_3611_1_498 ec53021_3611_1_432) Bool.false :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (r : OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.Plan P) ↦ ec53021_3611_1_942 P r ec53021_3611_1_37 ec53021_3611_1_334 ec53021_3611_1_498 ec53021_3611_1_432 (ec53021_3611_1_1095 P r)

theorem ec53021_3611_1_1109 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (r : OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.Plan P), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec53021_3611_1_900 P r) (Nat.mul (Nat.succ (nat_lit 3199)) ec53021_3611_1_667) Bool.false :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (r : OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.Plan P) ↦ ec53021_3611_1_903 P r ec53021_3611_1_667 Bool.false (nat_lit 3199) (ec53021_3611_1_1102 P r)

theorem ec53021_3611_1_1113 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (r : OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.Plan P), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec53021_3611_1_900 P r) ec53021_3611_1_680 Bool.false → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec53021_3611_1_900 P r) (Nat.add ec53021_3611_1_774 ec53021_3611_1_680) (Bool.or Bool.false Bool.false) :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (r : OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.Plan P) ↦ ec53021_3611_1_906 P r ec53021_3611_1_774 ec53021_3611_1_680 Bool.false Bool.false (ec53021_3611_1_1103 P r)

theorem ec53021_3611_1_1116 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (r : OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.Plan P), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec53021_3611_1_937 P r) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale (nat_lit 100) ec53021_3611_1_292) (Nat.mul (nat_lit 100) ec53021_3611_1_485) :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (r : OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.Plan P) ↦ ec53021_3611_1_944 P r ec53021_3611_1_292 ec53021_3611_1_485 (nat_lit 100) (ec53021_3611_1_1106 P r)

theorem ec53021_3611_1_1122 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (r : OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.Plan P), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec53021_3611_1_937 P r) ec53021_3611_1_43 ec53021_3611_1_643 → @Eq.{1} Real ec53021_3611_1_43 ec53021_3611_1_292 → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec53021_3611_1_937 P r) (Nat.add ec53021_3611_1_486 ec53021_3611_1_643) Bool.false :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (r : OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.Plan P) ↦ ec53021_3611_1_942 P r ec53021_3611_1_292 ec53021_3611_1_43 ec53021_3611_1_486 ec53021_3611_1_643 (ec53021_3611_1_1107 P r)

theorem ec53021_3611_1_1123 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (r : OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.Plan P), @Eq.{1} Real (ec53021_3611_1_296 P) (ec53021_3611_1_101 P) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec53021_3611_1_937 P r) (Nat.add ec53021_3611_1_631 ec53021_3611_1_605) Bool.false :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (r : OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.Plan P) ↦ ec53021_3611_1_947 P r (ec53021_3611_1_296 P) (ec53021_3611_1_101 P) ec53021_3611_1_631 ec53021_3611_1_605 (ec53021_3611_1_936 P r ec53021_3611_1_345 (ec53021_3611_1_296 P) (ec53021_3611_1_912 P r) (ec53021_3611_1_1013 P r)) (ec53021_3611_1_944 P r (ec53021_3611_1_54 P) ec53021_3611_1_599 (nat_lit 214) (ec53021_3611_1_1029 P r))

theorem ec53021_3611_1_1124 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (r : OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.Plan P), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec53021_3611_1_937 P r) (Nat.add ec53021_3611_1_631 ec53021_3611_1_605) Bool.false :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (r : OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.Plan P) ↦ ec53021_3611_1_1123 P r (ec53021_3611_1_242 P)

theorem ec53021_3611_1_1128 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (r : OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.Plan P) (C : OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.Setup P) (i : OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.Label P), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 354177486215223391175200) ec53021_3611_1_510 (ec53021_3611_1_971 P r C i)) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg (ec53021_3611_1_386 P)) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.neg ec53021_3611_1_510 ec53021_3611_1_415) :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (r : OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.Plan P) (C : OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.Setup P) (i : OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.Label P) ↦ ec53021_3611_1_981 P r C i ec53021_3611_1_415 (ec53021_3611_1_386 P) (ec53021_3611_1_958 P r C i) (ec53021_3611_1_1088 P r C i)

theorem ec53021_3611_1_1129 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec53021_3611_1_625 P) (Nat.add ec53021_3611_1_318 ec53021_3611_1_340) (Bool.or Bool.true Bool.false) :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) ↦ ec53021_3611_1_1098 P (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.mul (ec53021_3611_1_625 P) ec53021_3611_1_322 Bool.false (nat_lit 255) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.ofLE (ec53021_3611_1_625 P) ec53021_3611_1_334 (ec53021_3611_1_102 P) ec53021_3611_1_198 ec53021_3611_1_212 (ec53021_3611_1_627 P ec53021_3611_1_14 ec53021_3611_1_334 ec53021_3611_1_178 (ec53021_3611_1_819 P)) (ec53021_3611_1_628 P ec53021_3611_1_47 (ec53021_3611_1_102 P) ec53021_3611_1_451 (ec53021_3611_1_624 P)) (ec53021_3611_1_973 P)))

theorem ec53021_3611_1_1130 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (r : OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.Plan P), @LE.le.{0} Real Real.instLE (ec53021_3611_1_102 P) (ec53021_3611_1_54 P) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec53021_3611_1_937 P r) (Nat.add ec53021_3611_1_621 ec53021_3611_1_599) Bool.false :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (r : OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.Plan P) ↦ ec53021_3611_1_950 P r (ec53021_3611_1_102 P) (ec53021_3611_1_54 P) ec53021_3611_1_621 ec53021_3611_1_599 (ec53021_3611_1_1021 P r) (ec53021_3611_1_1029 P r)

theorem ec53021_3611_1_1136 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (r : OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.Plan P), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec53021_3611_1_937 P r) ec53021_3611_1_78 ec53021_3611_1_541 → @LE.le.{0} Real Real.instLE ec53021_3611_1_301 ec53021_3611_1_78 → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec53021_3611_1_937 P r) (Nat.add ec53021_3611_1_497 ec53021_3611_1_541) Bool.false :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (r : OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.Plan P) ↦ ec53021_3611_1_950 P r ec53021_3611_1_301 ec53021_3611_1_78 ec53021_3611_1_497 ec53021_3611_1_541 (ec53021_3611_1_1117 P r)

theorem ec53021_3611_1_1137 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (r : OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.Plan P), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec53021_3611_1_937 P r) (ec53021_3611_1_328 P) ec53021_3611_1_762 → @Eq.{1} Real (ec53021_3611_1_489 P) (ec53021_3611_1_328 P) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec53021_3611_1_937 P r) (Nat.add ec53021_3611_1_470 ec53021_3611_1_762) Bool.false :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (r : OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.Plan P) ↦ ec53021_3611_1_947 P r (ec53021_3611_1_489 P) (ec53021_3611_1_328 P) ec53021_3611_1_470 ec53021_3611_1_762 (ec53021_3611_1_1119 P r)

theorem ec53021_3611_1_1138 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (r : OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.Plan P), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec53021_3611_1_937 P r) (Nat.mul (Nat.succ (nat_lit 6399)) ec53021_3611_1_755) Bool.false :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (r : OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.Plan P) ↦ ec53021_3611_1_949 P r ec53021_3611_1_755 Bool.false (nat_lit 6399) (ec53021_3611_1_1124 P r)

theorem ec53021_3611_1_1140 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters), @LT.lt.{0} Real Real.instLT ec53021_3611_1_120 (ec53021_3611_1_157 P) :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) ↦ ec53021_3611_1_136 (ec53021_3611_1_559 P) (Nat.add ec53021_3611_1_318 ec53021_3611_1_340) ec53021_3611_1_120 (ec53021_3611_1_157 P) ec53021_3611_1_197 (Nat.mul (nat_lit 256) ec53021_3611_1_235) (ec53021_3611_1_632 P ec53021_3611_1_69 ec53021_3611_1_146 (nat_lit 3519) (ec53021_3611_1_628 P (nat_lit 1) ec53021_3611_1_69 (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.nil (nat_lit 16124)) (ec53021_3611_1_869 P))) (ec53021_3611_1_636 P (ec53021_3611_1_102 P) ec53021_3611_1_235 (nat_lit 256) (ec53021_3611_1_627 P ec53021_3611_1_47 (ec53021_3611_1_102 P) ec53021_3611_1_451 (ec53021_3611_1_624 P))) (nat_lit 0) (@Eq.refl.{1} Bool Bool.true) (ec53021_3611_1_1129 P)

theorem ec53021_3611_1_1145 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (r : OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.Plan P), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec53021_3611_1_937 P r) (Nat.add ec53021_3611_1_621 ec53021_3611_1_599) Bool.false :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (r : OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.Plan P) ↦ ec53021_3611_1_1130 P r (ec53021_3611_1_974 P)

theorem ec53021_3611_1_1148 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec53021_3611_1_452 P) (Nat.add ec53021_3611_1_174 ec53021_3611_1_245) Bool.true :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.ofLT (ec53021_3611_1_452 P) ec53021_3611_1_120 (ec53021_3611_1_157 P) ec53021_3611_1_174 ec53021_3611_1_245 (ec53021_3611_1_465 P ec53021_3611_1_69 ec53021_3611_1_135 (nat_lit 3519) (ec53021_3611_1_461 P (nat_lit 1) ec53021_3611_1_69 (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.nil (nat_lit 16124)) (ec53021_3611_1_816 P))) (ec53021_3611_1_468 P (ec53021_3611_1_102 P) ec53021_3611_1_212 (nat_lit 256) (ec53021_3611_1_456 P ec53021_3611_1_47 (ec53021_3611_1_102 P) (ec53021_3611_1_293 P) (ec53021_3611_1_459 P))) (ec53021_3611_1_1140 P)

theorem ec53021_3611_1_1149 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (r : OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.Plan P), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec53021_3611_1_937 P r) ec53021_3611_1_749 Bool.false → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec53021_3611_1_937 P r) (Nat.add ec53021_3611_1_756 ec53021_3611_1_749) (Bool.or Bool.false Bool.false) :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (r : OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.Plan P) ↦ ec53021_3611_1_946 P r ec53021_3611_1_756 ec53021_3611_1_749 Bool.false Bool.false (ec53021_3611_1_1138 P r)

theorem ec53021_3611_1_1150 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (r : OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.Plan P) (C : OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.Setup P) (i : OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.Label P), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec53021_3611_1_978 P r C i) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg (ec53021_3611_1_32 P)) ec53021_3611_1_641 → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec53021_3611_1_978 P r C i) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.add (ec53021_3611_1_386 P) (ec53021_3611_1_32 P))) (Nat.add ec53021_3611_1_682 ec53021_3611_1_641) :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (r : OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.Plan P) (C : OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.Setup P) (i : OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.Label P) ↦ ec53021_3611_1_987 P r C i (ec53021_3611_1_386 P) (ec53021_3611_1_32 P) ec53021_3611_1_682 ec53021_3611_1_641 (ec53021_3611_1_1128 P r C i)

theorem ec53021_3611_1_1151 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec53021_3611_1_452 P) ec53021_3611_1_341 Bool.false → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec53021_3611_1_452 P) (Nat.add ec53021_3611_1_330 ec53021_3611_1_341) (Bool.or Bool.true Bool.false) :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.sum (ec53021_3611_1_452 P) ec53021_3611_1_330 ec53021_3611_1_341 Bool.true Bool.false (ec53021_3611_1_1148 P)

theorem ec53021_3611_1_1154 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (r : OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.Plan P), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec53021_3611_1_937 P r) (ec53021_3611_1_102 P) ec53021_3611_1_622 → @LE.le.{0} Real Real.instLE ec53021_3611_1_334 (ec53021_3611_1_102 P) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec53021_3611_1_937 P r) (Nat.add ec53021_3611_1_426 ec53021_3611_1_622) Bool.false :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (r : OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.Plan P) ↦ ec53021_3611_1_950 P r ec53021_3611_1_334 (ec53021_3611_1_102 P) ec53021_3611_1_426 ec53021_3611_1_622 (ec53021_3611_1_1143 P r)

theorem ec53021_3611_1_1157 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (r : OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.Plan P), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec53021_3611_1_900 P r) (Nat.add ec53021_3611_1_717 ec53021_3611_1_728) (Bool.or Bool.false Bool.false) :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (r : OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.Plan P) ↦ ec53021_3611_1_1044 P r (ec53021_3611_1_903 P r ec53021_3611_1_720 Bool.false (nat_lit 3199) (ec53021_3611_1_902 P r (ec53021_3611_1_296 P) (ec53021_3611_1_101 P) ec53021_3611_1_527 ec53021_3611_1_517 (ec53021_3611_1_896 P r ec53021_3611_1_307 (ec53021_3611_1_296 P) (ec53021_3611_1_870 P r) (ec53021_3611_1_1003 P r)) (ec53021_3611_1_910 P r (ec53021_3611_1_54 P) ec53021_3611_1_511 (nat_lit 214) (ec53021_3611_1_1008 P r)) (ec53021_3611_1_242 P)))

theorem ec53021_3611_1_1161 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (r : OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.Plan P), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec53021_3611_1_937 P r) (Nat.mul (Nat.succ (nat_lit 550399)) ec53021_3611_1_751) Bool.false :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (r : OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.Plan P) ↦ ec53021_3611_1_949 P r ec53021_3611_1_751 Bool.false (nat_lit 550399) (ec53021_3611_1_1145 P r)

theorem ec53021_3611_1_1163 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (r : OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.Plan P), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec53021_3611_1_937 P r) ec53021_3611_1_37 ec53021_3611_1_496 → @Eq.{1} Real ec53021_3611_1_37 ec53021_3611_1_180 → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec53021_3611_1_937 P r) (Nat.add ec53021_3611_1_750 ec53021_3611_1_496) Bool.false :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (r : OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.Plan P) ↦ ec53021_3611_1_942 P r ec53021_3611_1_180 ec53021_3611_1_37 ec53021_3611_1_750 ec53021_3611_1_496 (ec53021_3611_1_1155 P r)

theorem ec53021_3611_1_1164 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (r : OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.Plan P), @Eq.{1} Real ec53021_3611_1_43 ec53021_3611_1_292 → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec53021_3611_1_937 P r) (Nat.add ec53021_3611_1_486 ec53021_3611_1_643) Bool.false :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (r : OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.Plan P) ↦ ec53021_3611_1_1122 P r (ec53021_3611_1_1006 P r)

theorem ec53021_3611_1_1165 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (r : OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.Plan P), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec53021_3611_1_937 P r) (Nat.add ec53021_3611_1_486 ec53021_3611_1_643) Bool.false :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (r : OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.Plan P) ↦ ec53021_3611_1_1164 P r (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.Scale.K2 Bool.false)

theorem ec53021_3611_1_1166 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (r : OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.Plan P), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec53021_3611_1_900 P r) ec53021_3611_1_813 Bool.false → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec53021_3611_1_900 P r) (Nat.add ec53021_3611_1_836 ec53021_3611_1_813) (Bool.or Bool.false Bool.false) :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (r : OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.Plan P) ↦ ec53021_3611_1_906 P r ec53021_3611_1_836 ec53021_3611_1_813 Bool.false Bool.false (ec53021_3611_1_1157 P r)

theorem ec53021_3611_1_1167 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (r : OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.Plan P), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec53021_3611_1_937 P r) ec53021_3611_1_453 Bool.true → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec53021_3611_1_937 P r) (Nat.add ec53021_3611_1_753 ec53021_3611_1_453) (Bool.or Bool.false Bool.true) :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (r : OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.Plan P) ↦ ec53021_3611_1_946 P r ec53021_3611_1_753 ec53021_3611_1_453 Bool.false Bool.true (ec53021_3611_1_1161 P r)

theorem ec53021_3611_1_1168 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (r : OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.Plan P), @LT.lt.{0} Real Real.instLT OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.zero ec53021_3611_1_69 → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec53021_3611_1_937 P r) (Nat.add (nat_lit 0) ec53021_3611_1_416) Bool.true :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (r : OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.Plan P) ↦ ec53021_3611_1_943 P r OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.zero ec53021_3611_1_69 (nat_lit 0) ec53021_3611_1_416 (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.zeroM (ec53021_3611_1_937 P r)) (ec53021_3611_1_1153 P r)

theorem ec53021_3611_1_1169 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (r : OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.Plan P), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec53021_3611_1_937 P r) (Nat.add (nat_lit 0) ec53021_3611_1_416) Bool.true :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (r : OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.Plan P) ↦ ec53021_3611_1_1168 P r OAI.NumberTheory.Transcendence.Arith.Scl.Rules.one_rule

theorem ec53021_3611_1_1172 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (r : OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.Plan P), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec53021_3611_1_937 P r) ec53021_3611_1_309 ec53021_3611_1_499 → @LT.lt.{0} Real Real.instLT ec53021_3611_1_119 ec53021_3611_1_309 → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec53021_3611_1_937 P r) (Nat.add ec53021_3611_1_424 ec53021_3611_1_499) Bool.true :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (r : OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.Plan P) ↦ ec53021_3611_1_943 P r ec53021_3611_1_119 ec53021_3611_1_309 ec53021_3611_1_424 ec53021_3611_1_499 (ec53021_3611_1_1162 P r)

theorem ec53021_3611_1_1173 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec53021_3611_1_452 P) (Nat.add ec53021_3611_1_330 ec53021_3611_1_341) (Bool.or Bool.true Bool.false) :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) ↦ ec53021_3611_1_1151 P (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.mul (ec53021_3611_1_452 P) ec53021_3611_1_321 Bool.false (nat_lit 255) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.ofLE (ec53021_3611_1_452 P) (ec53021_3611_1_102 P) (ec53021_3611_1_54 P) ec53021_3611_1_235 ec53021_3611_1_196 (ec53021_3611_1_461 P ec53021_3611_1_47 (ec53021_3611_1_102 P) (ec53021_3611_1_293 P) (ec53021_3611_1_459 P)) (ec53021_3611_1_456 P ec53021_3611_1_14 (ec53021_3611_1_54 P) ec53021_3611_1_178 (ec53021_3611_1_743 P)) (ec53021_3611_1_974 P)))

theorem ec53021_3611_1_1174 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (r : OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.Plan P), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec53021_3611_1_937 P r) (Nat.mul (Nat.succ (nat_lit 3372799)) ec53021_3611_1_740) Bool.false :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (r : OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.Plan P) ↦ ec53021_3611_1_949 P r ec53021_3611_1_740 Bool.false (nat_lit 3372799) (ec53021_3611_1_1165 P r)

theorem ec53021_3611_1_1176 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (r : OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.Plan P), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec53021_3611_1_937 P r) (Nat.mul (Nat.succ (nat_lit 7693568)) ec53021_3611_1_433) Bool.true :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (r : OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.Plan P) ↦ ec53021_3611_1_949 P r ec53021_3611_1_433 Bool.true (nat_lit 7693568) (ec53021_3611_1_1169 P r)

theorem ec53021_3611_1_1178 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters), @LT.lt.{0} Real Real.instLT ec53021_3611_1_120 (ec53021_3611_1_104 P) :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) ↦ ec53021_3611_1_136 (ec53021_3611_1_390 P) (Nat.add ec53021_3611_1_330 ec53021_3611_1_341) ec53021_3611_1_120 (ec53021_3611_1_104 P) ec53021_3611_1_197 (Nat.mul (nat_lit 256) ec53021_3611_1_198) (ec53021_3611_1_468 P ec53021_3611_1_69 ec53021_3611_1_146 (nat_lit 3519) (ec53021_3611_1_456 P (nat_lit 1) ec53021_3611_1_69 (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.nil (nat_lit 16124)) (ec53021_3611_1_816 P))) (ec53021_3611_1_465 P (ec53021_3611_1_54 P) ec53021_3611_1_198 (nat_lit 256) (ec53021_3611_1_461 P ec53021_3611_1_14 (ec53021_3611_1_54 P) ec53021_3611_1_178 (ec53021_3611_1_743 P))) (nat_lit 0) (@Eq.refl.{1} Bool Bool.true) (ec53021_3611_1_1173 P)

theorem ec53021_3611_1_1182 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (r : OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.Plan P), @Eq.{1} Real (ec53021_3611_1_375 P) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.add (ec53021_3611_1_102 P) ec53021_3611_1_33) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec53021_3611_1_937 P r) (Nat.add ec53021_3611_1_760 ec53021_3611_1_614) Bool.false :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (r : OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.Plan P) ↦ ec53021_3611_1_1074 P r (ec53021_3611_1_940 P r ec53021_3611_1_316 (ec53021_3611_1_375 P) (ec53021_3611_1_880 P r) (ec53021_3611_1_1020 P r))

theorem ec53021_3611_1_1183 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (r : OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.Plan P), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec53021_3611_1_937 P r) ec53021_3611_1_692 Bool.false → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec53021_3611_1_937 P r) (Nat.add ec53021_3611_1_745 ec53021_3611_1_692) (Bool.or Bool.false Bool.false) :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (r : OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.Plan P) ↦ ec53021_3611_1_946 P r ec53021_3611_1_745 ec53021_3611_1_692 Bool.false Bool.false (ec53021_3611_1_1174 P r)

theorem ec53021_3611_1_1184 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec53021_3611_1_591 P) (Nat.add ec53021_3611_1_200 ec53021_3611_1_257) Bool.true :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.ofLT (ec53021_3611_1_591 P) ec53021_3611_1_120 (ec53021_3611_1_104 P) ec53021_3611_1_200 ec53021_3611_1_257 (ec53021_3611_1_597 P ec53021_3611_1_69 ec53021_3611_1_139 (nat_lit 3519) (ec53021_3611_1_587 P (nat_lit 1) ec53021_3611_1_69 (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.nil (nat_lit 4531024)) (ec53021_3611_1_862 P))) (ec53021_3611_1_596 P (ec53021_3611_1_54 P) ec53021_3611_1_221 (nat_lit 256) (ec53021_3611_1_589 P ec53021_3611_1_64 (ec53021_3611_1_54 P) (ec53021_3611_1_410 P) (ec53021_3611_1_583 P))) (ec53021_3611_1_1178 P)

theorem ec53021_3611_1_1185 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (r : OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.Plan P) (C : OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.Setup P) (i : OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.Label P), @Eq.{1} Real (ec53021_3611_1_479 P r) (ec53021_3611_1_469 P r) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec53021_3611_1_978 P r C i) (Nat.add ec53021_3611_1_713 ec53021_3611_1_688) Bool.false :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (r : OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.Plan P) (C : OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.Setup P) (i : OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.Label P) ↦ ec53021_3611_1_984 P r C i (ec53021_3611_1_469 P r) (ec53021_3611_1_479 P r) ec53021_3611_1_713 ec53021_3611_1_688 (ec53021_3611_1_986 P r C i (ec53021_3611_1_460 P r) ec53021_3611_1_713 (ec53021_3611_1_980 P r C i ec53021_3611_1_503 (ec53021_3611_1_460 P r) (ec53021_3611_1_967 P r C i) (ec53021_3611_1_982 P r C i))) (ec53021_3611_1_1089 P r C i)

theorem ec53021_3611_1_1186 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec53021_3611_1_591 P) (Nat.mul (Nat.succ (nat_lit 299)) ec53021_3611_1_326) Bool.true :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) ↦ ec53021_3611_1_595 P ec53021_3611_1_326 Bool.true (nat_lit 299) (ec53021_3611_1_1184 P)

theorem ec53021_3611_1_1187 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec53021_3611_1_591 P) ec53021_3611_1_353 Bool.false → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec53021_3611_1_591 P) (Nat.add ec53021_3611_1_350 ec53021_3611_1_353) (Bool.or Bool.true Bool.false) :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.sum (ec53021_3611_1_591 P) ec53021_3611_1_350 ec53021_3611_1_353 Bool.true Bool.false (ec53021_3611_1_1186 P)

theorem ec53021_3611_1_1188 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (r : OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.Plan P), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec53021_3611_1_937 P r) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.add (ec53021_3611_1_401 P) (ec53021_3611_1_46 P r)) (Nat.add ec53021_3611_1_570 ec53021_3611_1_592) :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (r : OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.Plan P) ↦ ec53021_3611_1_1059 P r (ec53021_3611_1_1033 P r)

theorem ec53021_3611_1_1189 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec53021_3611_1_591 P) (Nat.add ec53021_3611_1_350 ec53021_3611_1_353) (Bool.or Bool.true Bool.false) :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) ↦ ec53021_3611_1_1187 P (ec53021_3611_1_595 P ec53021_3611_1_325 Bool.false (nat_lit 255) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.ofEqRev (ec53021_3611_1_591 P) (ec53021_3611_1_89 P) (ec53021_3611_1_299 P) ec53021_3611_1_255 ec53021_3611_1_184 (ec53021_3611_1_597 P (ec53021_3611_1_54 P) ec53021_3611_1_224 (nat_lit 300) (ec53021_3611_1_587 P ec53021_3611_1_64 (ec53021_3611_1_54 P) (ec53021_3611_1_410 P) (ec53021_3611_1_583 P))) (ec53021_3611_1_589 P ec53021_3611_1_28 (ec53021_3611_1_299 P) ec53021_3611_1_195 (ec53021_3611_1_799 P)) (ec53021_3611_1_243 P)))

theorem ec53021_3611_1_1190 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (r : OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.Plan P), @Eq.{1} Real (ec53021_3611_1_299 P) (ec53021_3611_1_89 P) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec53021_3611_1_937 P r) (Nat.add ec53021_3611_1_613 ec53021_3611_1_537) Bool.false :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (r : OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.Plan P) ↦ ec53021_3611_1_1042 P r (ec53021_3611_1_1061 P r)

theorem ec53021_3611_1_1191 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (r : OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.Plan P), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec53021_3611_1_937 P r) (Nat.add ec53021_3611_1_760 ec53021_3611_1_614) Bool.false :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (r : OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.Plan P) ↦ ec53021_3611_1_1182 P r ((OAI.NumberTheory.Transcendence.Arith.Scl.Rules.Scale.lift Bool.false (ec53021_3611_1_363 P) (ec53021_3611_1_45 P) Bool.false (nat_lit 64) (nat_lit 1) (ec53021_3611_1_351 P) (@Eq.refl.{1} Bool Bool.true)).1 (ec53021_3611_1_972 P))

theorem ec53021_3611_1_1192 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (r : OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.Plan P), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec53021_3611_1_937 P r) (Nat.add ec53021_3611_1_613 ec53021_3611_1_537) Bool.false :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (r : OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.Plan P) ↦ ec53021_3611_1_1190 P r (ec53021_3611_1_243 P)

theorem ec53021_3611_1_1194 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (r : OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.Plan P) (C : OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.Setup P) (i : OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.Label P), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec53021_3611_1_978 P r C i) (Nat.add ec53021_3611_1_713 ec53021_3611_1_688) Bool.false :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (r : OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.Plan P) (C : OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.Setup P) (i : OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.Label P) ↦ ec53021_3611_1_1185 P r C i (OAI.NumberTheory.Transcendence.Arith.Scl.Monomial.Proof.dist (ec53021_3611_1_389 P) (ec53021_3611_1_77 P r) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg (ec53021_3611_1_6 P r)) (ec53021_3611_1_479 P r) (ec53021_3611_1_469 P r) (OAI.NumberTheory.Transcendence.Arith.Scl.Monomial.Proof.join (ec53021_3611_1_439 P (ec53021_3611_1_77 P r)) (ec53021_3611_1_479 P r) (ec53021_3611_1_594 P r) (OAI.NumberTheory.Transcendence.Arith.Scl.Monomial.Proof.merge (ec53021_3611_1_389 P) (ec53021_3611_1_77 P r) (ec53021_3611_1_488 P) (ec53021_3611_1_273 P r) (ec53021_3611_1_594 P r) (ec53021_3611_1_396 P) (ec53021_3611_1_95 P r) (OAI.NumberTheory.Transcendence.Arith.Scl.Monomial.Proof.takeR (ec53021_3611_1_77 P r) (ec53021_3611_1_488 P) ec53021_3611_1_69 (ec53021_3611_1_488 P) (OAI.NumberTheory.Transcendence.Arith.Scl.Monomial.Proof.right (ec53021_3611_1_488 P)))) (OAI.NumberTheory.Transcendence.Arith.Scl.Monomial.Proof.merge (ec53021_3611_1_77 P r) (ec53021_3611_1_389 P) (ec53021_3611_1_273 P r) (ec53021_3611_1_488 P) (ec53021_3611_1_594 P r) (ec53021_3611_1_95 P r) (ec53021_3611_1_396 P) (OAI.NumberTheory.Transcendence.Arith.Scl.Monomial.Proof.takeL (ec53021_3611_1_77 P r) ec53021_3611_1_69 (ec53021_3611_1_488 P) (ec53021_3611_1_488 P) (OAI.NumberTheory.Transcendence.Arith.Scl.Monomial.Proof.left (ec53021_3611_1_488 P))))) (OAI.NumberTheory.Transcendence.Arith.Scl.Monomial.Proof.neg (ec53021_3611_1_389 P) (ec53021_3611_1_6 P r) (ec53021_3611_1_460 P r) (OAI.NumberTheory.Transcendence.Arith.Scl.Monomial.Proof.rfl' (ec53021_3611_1_460 P r))) (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.neg_rule (ec53021_3611_1_6 P r)))

theorem ec53021_3611_1_1201 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters), @LT.lt.{0} Real Real.instLT ec53021_3611_1_125 (ec53021_3611_1_312 P) :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.concludeLT (nat_lit 4531024) ec53021_3611_1_87 (ec53021_3611_1_506 P) (Nat.add ec53021_3611_1_350 ec53021_3611_1_353) ec53021_3611_1_125 (ec53021_3611_1_312 P) (Nat.mul (nat_lit 263925) ec53021_3611_1_132) (Nat.mul (nat_lit 64) ec53021_3611_1_201) (ec53021_3611_1_596 P ec53021_3611_1_69 ec53021_3611_1_132 (nat_lit 263925) (ec53021_3611_1_589 P (nat_lit 1) ec53021_3611_1_69 (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.nil (nat_lit 4531024)) (ec53021_3611_1_862 P))) (ec53021_3611_1_597 P (ec53021_3611_1_299 P) ec53021_3611_1_201 (nat_lit 64) (ec53021_3611_1_587 P ec53021_3611_1_28 (ec53021_3611_1_299 P) ec53021_3611_1_195 (ec53021_3611_1_799 P))) (nat_lit 3) (@Eq.refl.{1} Bool Bool.true) (ec53021_3611_1_1189 P)

theorem ec53021_3611_1_1202 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (r : OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.Plan P), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec53021_3611_1_937 P r) (Nat.mul (Nat.succ (nat_lit 6399)) ec53021_3611_1_741) Bool.false :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (r : OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.Plan P) ↦ ec53021_3611_1_949 P r ec53021_3611_1_741 Bool.false (nat_lit 6399) (ec53021_3611_1_1192 P r)

theorem ec53021_3611_1_1203 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (r : OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.Plan P), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec53021_3611_1_937 P r) (Nat.mul (Nat.succ (nat_lit 6399)) ec53021_3611_1_829) Bool.false :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (r : OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.Plan P) ↦ ec53021_3611_1_949 P r ec53021_3611_1_829 Bool.false (nat_lit 6399) (ec53021_3611_1_1191 P r)

theorem ec53021_3611_1_1204 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (r : OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.Plan P) (C : OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.Setup P) (i : OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.Label P), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec53021_3611_1_978 P r C i) (Nat.mul (Nat.succ (nat_lit 99)) ec53021_3611_1_826) Bool.false :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (r : OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.Plan P) (C : OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.Setup P) (i : OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.Label P) ↦ ec53021_3611_1_988 P r C i ec53021_3611_1_826 Bool.false (nat_lit 99) (ec53021_3611_1_1194 P r C i)

theorem ec53021_3611_1_1205 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (r : OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.Plan P), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec53021_3611_1_900 P r) (Nat.add ec53021_3611_1_727 ec53021_3611_1_671) (Bool.or Bool.false Bool.false) :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (r : OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.Plan P) ↦ ec53021_3611_1_906 P r ec53021_3611_1_727 ec53021_3611_1_671 Bool.false Bool.false (ec53021_3611_1_903 P r ec53021_3611_1_721 Bool.false (nat_lit 275199) (ec53021_3611_1_907 P r (ec53021_3611_1_102 P) (ec53021_3611_1_54 P) ec53021_3611_1_543 ec53021_3611_1_511 (ec53021_3611_1_896 P r ec53021_3611_1_317 (ec53021_3611_1_102 P) (ec53021_3611_1_878 P r) (ec53021_3611_1_969 P r)) (ec53021_3611_1_1008 P r) (ec53021_3611_1_974 P))) (ec53021_3611_1_1109 P r)

theorem ec53021_3611_1_1206 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec53021_3611_1_691 P) (Nat.add ec53021_3611_1_229 ec53021_3611_1_281) Bool.true :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) ↦ ec53021_3611_1_701 P ec53021_3611_1_125 (ec53021_3611_1_312 P) ec53021_3611_1_229 ec53021_3611_1_281 (ec53021_3611_1_703 P ec53021_3611_1_69 ec53021_3611_1_185 (nat_lit 263925) (ec53021_3611_1_698 P (nat_lit 1) ec53021_3611_1_69 (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.nil (nat_lit 10725960)) (ec53021_3611_1_922 P))) (ec53021_3611_1_702 P (ec53021_3611_1_299 P) ec53021_3611_1_266 (nat_lit 64) (ec53021_3611_1_694 P ec53021_3611_1_90 (ec53021_3611_1_299 P) ec53021_3611_1_512 (ec53021_3611_1_695 P))) (ec53021_3611_1_1201 P)

theorem ec53021_3611_1_1207 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec53021_3611_1_691 P) (Nat.mul (Nat.succ (nat_lit 9)) ec53021_3611_1_380) Bool.true :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) ↦ ec53021_3611_1_704 P ec53021_3611_1_380 Bool.true (nat_lit 9) (ec53021_3611_1_1206 P)

theorem ec53021_3611_1_1209 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec53021_3611_1_691 P) ec53021_3611_1_259 Bool.true → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec53021_3611_1_691 P) (Nat.add ec53021_3611_1_400 ec53021_3611_1_259) (Bool.or Bool.true Bool.true) :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) ↦ ec53021_3611_1_705 P ec53021_3611_1_400 ec53021_3611_1_259 Bool.true Bool.true (ec53021_3611_1_1207 P)

theorem ec53021_3611_1_1210 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (r : OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.Plan P), @Eq.{1} Real (ec53021_3611_1_475 P r) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.add (ec53021_3611_1_401 P) (ec53021_3611_1_46 P r)) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec53021_3611_1_937 P r) (Nat.add ec53021_3611_1_647 ec53021_3611_1_738) Bool.false :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (r : OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.Plan P) ↦ ec53021_3611_1_947 P r (ec53021_3611_1_475 P r) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.add (ec53021_3611_1_401 P) (ec53021_3611_1_46 P r)) ec53021_3611_1_647 ec53021_3611_1_738 (ec53021_3611_1_936 P r ec53021_3611_1_391 (ec53021_3611_1_475 P r) (ec53021_3611_1_926 P r) (ec53021_3611_1_939 P r)) (ec53021_3611_1_1188 P r)

theorem ec53021_3611_1_1212 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (r : OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.Plan P), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec53021_3611_1_900 P r) ec53021_3611_1_852 Bool.false → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec53021_3611_1_900 P r) (Nat.add ec53021_3611_1_827 ec53021_3611_1_852) (Bool.or Bool.false Bool.false) :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (r : OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.Plan P) ↦ ec53021_3611_1_906 P r ec53021_3611_1_827 ec53021_3611_1_852 Bool.false Bool.false (ec53021_3611_1_1205 P r)

theorem ec53021_3611_1_1213 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (r : OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.Plan P), @LE.le.{0} Real Real.instLE ec53021_3611_1_334 (ec53021_3611_1_102 P) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec53021_3611_1_937 P r) (Nat.add ec53021_3611_1_426 ec53021_3611_1_622) Bool.false :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (r : OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.Plan P) ↦ ec53021_3611_1_1154 P r (ec53021_3611_1_940 P r ec53021_3611_1_335 (ec53021_3611_1_102 P) (ec53021_3611_1_894 P r) (ec53021_3611_1_1016 P r))

theorem ec53021_3611_1_1217 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec53021_3611_1_691 P) (Nat.add ec53021_3611_1_400 ec53021_3611_1_259) (Bool.or Bool.true Bool.true) :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) ↦ ec53021_3611_1_1209 P (ec53021_3611_1_704 P ec53021_3611_1_231 Bool.true (nat_lit 2610577) (ec53021_3611_1_701 P OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.zero ec53021_3611_1_69 (nat_lit 0) ec53021_3611_1_187 (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.zeroM (ec53021_3611_1_691 P)) (ec53021_3611_1_929 P) OAI.NumberTheory.Transcendence.Arith.Scl.Rules.one_rule))

theorem ec53021_3611_1_1218 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (r : OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.Plan P), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec53021_3611_1_937 P r) (Nat.add ec53021_3611_1_426 ec53021_3611_1_622) Bool.false :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (r : OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.Plan P) ↦ ec53021_3611_1_1213 P r (ec53021_3611_1_973 P)

theorem ec53021_3611_1_1220 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (r : OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.Plan P), @Eq.{1} Real (ec53021_3611_1_489 P) (ec53021_3611_1_328 P) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec53021_3611_1_937 P r) (Nat.add ec53021_3611_1_470 ec53021_3611_1_762) Bool.false :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (r : OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.Plan P) ↦ ec53021_3611_1_1137 P r (ec53021_3611_1_1032 P r)

theorem ec53021_3611_1_1222 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (r : OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.Plan P), @LE.le.{0} Real Real.instLE (ec53021_3611_1_46 P r) (ec53021_3611_1_489 P) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec53021_3611_1_937 P r) (Nat.add ec53021_3611_1_588 ec53021_3611_1_464) Bool.false :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (r : OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.Plan P) ↦ ec53021_3611_1_1045 P r (ec53021_3611_1_1120 P r)

theorem ec53021_3611_1_1223 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (r : OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.Plan P), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec53021_3611_1_900 P r) (Nat.add ec53021_3611_1_693 ec53021_3611_1_686) (Bool.or Bool.false Bool.false) :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (r : OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.Plan P) ↦ ec53021_3611_1_1086 P r (ec53021_3611_1_1077 P r)

theorem ec53021_3611_1_1225 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (r : OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.Plan P) (C : OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.Setup P) (i : OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.Label P), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 354177486215223391175200) ec53021_3611_1_510 (ec53021_3611_1_971 P r C i)) (ec53021_3611_1_74 P C i) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.pos ec53021_3611_1_510 ec53021_3611_1_349) :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (r : OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.Plan P) (C : OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.Setup P) (i : OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.Label P) ↦ ec53021_3611_1_980 P r C i ec53021_3611_1_349 (ec53021_3611_1_74 P C i) (ec53021_3611_1_931 P r C i) (ec53021_3611_1_1214 P r C i)

theorem ec53021_3611_1_1227 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (r : OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.Plan P), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec53021_3611_1_937 P r) (Nat.mul (Nat.succ (nat_lit 556799)) ec53021_3611_1_722) Bool.false :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (r : OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.Plan P) ↦ ec53021_3611_1_949 P r ec53021_3611_1_722 Bool.false (nat_lit 556799) (ec53021_3611_1_1218 P r)

theorem ec53021_3611_1_1230 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (r : OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.Plan P), @Eq.{1} Real ec53021_3611_1_42 ec53021_3611_1_72 → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec53021_3611_1_937 P r) (Nat.add ec53021_3611_1_538 ec53021_3611_1_509) Bool.false :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (r : OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.Plan P) ↦ ec53021_3611_1_1091 P r (ec53021_3611_1_1084 P r)

theorem ec53021_3611_1_1231 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (r : OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.Plan P), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec53021_3611_1_937 P r) (Nat.add ec53021_3611_1_538 ec53021_3611_1_509) Bool.false :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (r : OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.Plan P) ↦ ec53021_3611_1_1230 P r ec53021_3611_1_109

theorem ec53021_3611_1_1232 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (r : OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.Plan P), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec53021_3611_1_937 P r) (Nat.add ec53021_3611_1_588 ec53021_3611_1_464) Bool.false :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (r : OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.Plan P) ↦ ec53021_3611_1_1222 P r (ec53021_3611_1_998 P r)

theorem ec53021_3611_1_1233 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (r : OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.Plan P), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec53021_3611_1_937 P r) ec53021_3611_1_832 Bool.false → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec53021_3611_1_937 P r) (Nat.add ec53021_3611_1_730 ec53021_3611_1_832) (Bool.or Bool.false Bool.false) :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (r : OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.Plan P) ↦ ec53021_3611_1_946 P r ec53021_3611_1_730 ec53021_3611_1_832 Bool.false Bool.false (ec53021_3611_1_1227 P r)

theorem ec53021_3611_1_1234 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (r : OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.Plan P), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec53021_3611_1_937 P r) (Nat.add ec53021_3611_1_470 ec53021_3611_1_762) Bool.false :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (r : OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.Plan P) ↦ ec53021_3611_1_1220 P r (ec53021_3611_1_1000 P)

theorem ec53021_3611_1_1235 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (r : OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.Plan P), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec53021_3611_1_937 P r) (Nat.mul (Nat.succ (nat_lit 556799)) ec53021_3611_1_723) Bool.false :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (r : OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.Plan P) ↦ ec53021_3611_1_949 P r ec53021_3611_1_723 Bool.false (nat_lit 556799) (ec53021_3611_1_1231 P r)

theorem ec53021_3611_1_1237 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (r : OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.Plan P), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec53021_3611_1_937 P r) (Nat.add ec53021_3611_1_647 ec53021_3611_1_738) Bool.false :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (r : OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.Plan P) ↦ ec53021_3611_1_1210 P r ((ec53021_3611_1_418 P r).2.2.2.2.2.2.2.2.2.2.1 ((ec53021_3611_1_418 P r).1 ((ec53021_3611_1_384 P).2.1 (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.concludeLT (nat_lit 260) ec53021_3611_1_48 (ec53021_3611_1_476 P) (Nat.add ec53021_3611_1_206 ec53021_3611_1_283) OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.zero (ec53021_3611_1_363 P) (nat_lit 0) (ec53021_3611_1_79 ec53021_3611_1_1) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.zeroP (ec53021_3611_1_526 P)) (ec53021_3611_1_519 P ec53021_3611_1_1 (ec53021_3611_1_363 P) (ec53021_3611_1_165 P) (ec53021_3611_1_523 P)) (nat_lit 0) (@Eq.refl.{1} Bool Bool.true) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.sum (ec53021_3611_1_526 P) ec53021_3611_1_206 ec53021_3611_1_283 Bool.true Bool.false (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.mul (ec53021_3611_1_526 P) ec53021_3611_1_142 Bool.true (nat_lit 63) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.ofLT (ec53021_3611_1_526 P) OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.zero (ec53021_3611_1_45 P) (nat_lit 0) ec53021_3611_1_103 (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.zeroM (ec53021_3611_1_526 P)) (ec53021_3611_1_518 P (nat_lit 1) (ec53021_3611_1_45 P) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.nil (nat_lit 260)) (ec53021_3611_1_772 P)) (ec53021_3611_1_972 P))) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.ofEqRev (ec53021_3611_1_526 P) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale (nat_lit 64) (ec53021_3611_1_45 P)) (ec53021_3611_1_363 P) ec53021_3611_1_147 ec53021_3611_1_138 (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.scaleM (ec53021_3611_1_526 P) (ec53021_3611_1_45 P) ec53021_3611_1_97 (nat_lit 64) (ec53021_3611_1_519 P (nat_lit 1) (ec53021_3611_1_45 P) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.nil (nat_lit 260)) (ec53021_3611_1_772 P))) (ec53021_3611_1_518 P ec53021_3611_1_1 (ec53021_3611_1_363 P) (ec53021_3611_1_165 P) (ec53021_3611_1_523 P)) (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.Scale.linear (ec53021_3611_1_363 P) (ec53021_3611_1_45 P) Bool.false (nat_lit 64) (nat_lit 0) (ec53021_3611_1_351 P)))))) (ec53021_3611_1_996 P r)))

theorem ec53021_3611_1_1238 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (r : OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.Plan P), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec53021_3611_1_937 P r) (Nat.mul (Nat.succ (nat_lit 6399)) ec53021_3611_1_718) Bool.false :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (r : OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.Plan P) ↦ ec53021_3611_1_949 P r ec53021_3611_1_718 Bool.false (nat_lit 6399) (ec53021_3611_1_1232 P r)

theorem ec53021_3611_1_1239 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (r : OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.Plan P), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec53021_3611_1_937 P r) (Nat.mul (Nat.succ (nat_lit 6399)) ec53021_3611_1_818) Bool.false :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (r : OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.Plan P) ↦ ec53021_3611_1_949 P r ec53021_3611_1_818 Bool.false (nat_lit 6399) (ec53021_3611_1_1234 P r)

theorem ec53021_3611_1_1243 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec53021_3611_1_691 P) (Nat.add ec53021_3611_1_520 ec53021_3611_1_529) (Bool.or Bool.true Bool.true) :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) ↦ ec53021_3611_1_705 P ec53021_3611_1_520 ec53021_3611_1_529 Bool.true Bool.true (ec53021_3611_1_705 P ec53021_3611_1_271 ec53021_3611_1_388 Bool.false Bool.true (ec53021_3611_1_704 P ec53021_3611_1_254 Bool.false (nat_lit 639) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.ofLE (ec53021_3611_1_691 P) ec53021_3611_1_108 OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.zero ec53021_3611_1_216 (nat_lit 0) (ec53021_3611_1_698 P ec53021_3611_1_7 ec53021_3611_1_108 ec53021_3611_1_170 (ec53021_3611_1_893 P)) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.zeroP (ec53021_3611_1_691 P)) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.eqLe ec53021_3611_1_108 OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.zero (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.log_one_rule Bool.false)))) (ec53021_3611_1_704 P ec53021_3611_1_359 Bool.true (nat_lit 4095) (ec53021_3611_1_701 P ec53021_3611_1_306 ec53021_3611_1_111 ec53021_3611_1_261 ec53021_3611_1_228 (ec53021_3611_1_703 P ec53021_3611_1_292 ec53021_3611_1_246 (nat_lit 10) (ec53021_3611_1_698 P ec53021_3611_1_57 ec53021_3611_1_292 ec53021_3611_1_311 (ec53021_3611_1_864 P))) (ec53021_3611_1_702 P ec53021_3611_1_69 ec53021_3611_1_187 (nat_lit 7) (ec53021_3611_1_929 P)) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.concludeLT (nat_lit 680) ec53021_3611_1_53 ec53021_3611_1_404 (Nat.add ec53021_3611_1_186 ec53021_3611_1_131) ec53021_3611_1_306 ec53021_3611_1_111 (Nat.mul (nat_lit 10) ec53021_3611_1_156) (Nat.mul (nat_lit 7) ec53021_3611_1_99) (ec53021_3611_1_472 ec53021_3611_1_292 ec53021_3611_1_156 (nat_lit 10) (ec53021_3611_1_457 ec53021_3611_1_26 ec53021_3611_1_292 ec53021_3611_1_183 ec53021_3611_1_458)) (ec53021_3611_1_471 ec53021_3611_1_69 ec53021_3611_1_99 (nat_lit 7) (ec53021_3611_1_454 (nat_lit 1) ec53021_3611_1_69 (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.nil (nat_lit 680)) ec53021_3611_1_747)) (nat_lit 9) (@Eq.refl.{1} Bool Bool.true) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.ofLT ec53021_3611_1_462 ec53021_3611_1_309 ec53021_3611_1_112 ec53021_3611_1_186 ec53021_3611_1_131 (ec53021_3611_1_471 ec53021_3611_1_292 ec53021_3611_1_149 (nat_lit 100) (ec53021_3611_1_454 ec53021_3611_1_26 ec53021_3611_1_292 ec53021_3611_1_183 ec53021_3611_1_458)) (ec53021_3611_1_472 ec53021_3611_1_69 ec53021_3611_1_105 (nat_lit 70) (ec53021_3611_1_457 (nat_lit 1) ec53021_3611_1_69 (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.nil (nat_lit 680)) ec53021_3611_1_747)) OAI.NumberTheory.Transcendence.Arith.Scl.Rules.log_two_false.2))))) (ec53021_3611_1_1217 P)

theorem ec53021_3611_1_1244 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (r : OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.Plan P), @LE.le.{0} Real Real.instLE (ec53021_3611_1_299 P) (ec53021_3611_1_35 P) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec53021_3611_1_937 P r) (Nat.add ec53021_3611_1_540 ec53021_3611_1_442) Bool.false :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (r : OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.Plan P) ↦ ec53021_3611_1_1068 P r (ec53021_3611_1_1134 P r)

theorem ec53021_3611_1_1246 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (r : OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.Plan P), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec53021_3611_1_937 P r) (Nat.mul (Nat.succ (nat_lit 6399)) ec53021_3611_1_823) Bool.false :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (r : OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.Plan P) ↦ ec53021_3611_1_949 P r ec53021_3611_1_823 Bool.false (nat_lit 6399) (ec53021_3611_1_1237 P r)

theorem ec53021_3611_1_1247 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (r : OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.Plan P), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec53021_3611_1_937 P r) ec53021_3611_1_883 Bool.false → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec53021_3611_1_937 P r) (Nat.add ec53021_3611_1_725 ec53021_3611_1_883) (Bool.or Bool.false Bool.false) :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (r : OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.Plan P) ↦ ec53021_3611_1_946 P r ec53021_3611_1_725 ec53021_3611_1_883 Bool.false Bool.false (ec53021_3611_1_1238 P r)

theorem ec53021_3611_1_1248 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (r : OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.Plan P), @LE.le.{0} Real Real.instLE ec53021_3611_1_301 ec53021_3611_1_78 → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec53021_3611_1_937 P r) (Nat.add ec53021_3611_1_497 ec53021_3611_1_541) Bool.false :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (r : OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.Plan P) ↦ ec53021_3611_1_1136 P r (ec53021_3611_1_1080 P r)

theorem ec53021_3611_1_1249 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (r : OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.Plan P), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec53021_3611_1_937 P r) (Nat.add ec53021_3611_1_497 ec53021_3611_1_541) Bool.false :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (r : OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.Plan P) ↦ ec53021_3611_1_1248 P r ec53021_3611_1_208

theorem ec53021_3611_1_1250 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (r : OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.Plan P), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec53021_3611_1_900 P r) (Nat.add ec53021_3611_1_774 ec53021_3611_1_680) (Bool.or Bool.false Bool.false) :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (r : OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.Plan P) ↦ ec53021_3611_1_1113 P r (ec53021_3611_1_1099 P r)

theorem ec53021_3611_1_1252 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (r : OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.Plan P), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec53021_3611_1_937 P r) (Nat.add ec53021_3611_1_540 ec53021_3611_1_442) Bool.false :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (r : OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.Plan P) ↦ ec53021_3611_1_1244 P r (ec53021_3611_1_994 P)

theorem ec53021_3611_1_1253 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (r : OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.Plan P), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec53021_3611_1_937 P r) ec53021_3611_1_802 Bool.false → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec53021_3611_1_937 P r) (Nat.add ec53021_3611_1_825 ec53021_3611_1_802) (Bool.or Bool.false Bool.false) :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (r : OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.Plan P) ↦ ec53021_3611_1_946 P r ec53021_3611_1_825 ec53021_3611_1_802 Bool.false Bool.false (ec53021_3611_1_1246 P r)

theorem ec53021_3611_1_1254 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (r : OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.Plan P), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec53021_3611_1_937 P r) (Nat.mul (Nat.succ (nat_lit 13049)) ec53021_3611_1_719) Bool.false :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (r : OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.Plan P) ↦ ec53021_3611_1_949 P r ec53021_3611_1_719 Bool.false (nat_lit 13049) (ec53021_3611_1_1249 P r)

theorem ec53021_3611_1_1258 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters), @LT.lt.{0} Real Real.instLT ec53021_3611_1_373 (ec53021_3611_1_299 P) :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.concludeLT (nat_lit 10725960) ec53021_3611_1_159 (ec53021_3611_1_665 P) (Nat.add ec53021_3611_1_520 ec53021_3611_1_529) ec53021_3611_1_373 (ec53021_3611_1_299 P) (Nat.add ec53021_3611_1_225 ec53021_3611_1_267) (ec53021_3611_1_162 ec53021_3611_1_90) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.addP (ec53021_3611_1_691 P) ec53021_3611_1_108 ec53021_3611_1_305 ec53021_3611_1_225 ec53021_3611_1_267 (ec53021_3611_1_694 P ec53021_3611_1_7 ec53021_3611_1_108 ec53021_3611_1_170 (ec53021_3611_1_893 P)) (ec53021_3611_1_702 P ec53021_3611_1_292 ec53021_3611_1_247 (nat_lit 64) (ec53021_3611_1_694 P ec53021_3611_1_57 ec53021_3611_1_292 ec53021_3611_1_311 (ec53021_3611_1_864 P)))) (ec53021_3611_1_698 P ec53021_3611_1_90 (ec53021_3611_1_299 P) ec53021_3611_1_512 (ec53021_3611_1_695 P)) (nat_lit 639) (@Eq.refl.{1} Bool Bool.true) (ec53021_3611_1_1243 P)

theorem ec53021_3611_1_1259 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (r : OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.Plan P), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec53021_3611_1_937 P r) (Nat.mul (Nat.succ (nat_lit 6399)) ec53021_3611_1_709) Bool.false :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (r : OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.Plan P) ↦ ec53021_3611_1_949 P r ec53021_3611_1_709 Bool.false (nat_lit 6399) (ec53021_3611_1_1252 P r)

theorem ec53021_3611_1_1260 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (r : OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.Plan P), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec53021_3611_1_937 P r) ec53021_3611_1_874 Bool.false → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec53021_3611_1_937 P r) (Nat.add ec53021_3611_1_724 ec53021_3611_1_874) (Bool.or Bool.false Bool.false) :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (r : OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.Plan P) ↦ ec53021_3611_1_946 P r ec53021_3611_1_724 ec53021_3611_1_874 Bool.false Bool.false (ec53021_3611_1_1254 P r)

theorem ec53021_3611_1_1261 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (r : OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.Plan P), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec53021_3611_1_937 P r) ec53021_3611_1_821 Bool.false → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec53021_3611_1_937 P r) (Nat.add ec53021_3611_1_715 ec53021_3611_1_821) (Bool.or Bool.false Bool.false) :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (r : OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.Plan P) ↦ ec53021_3611_1_946 P r ec53021_3611_1_715 ec53021_3611_1_821 Bool.false Bool.false (ec53021_3611_1_1259 P r)

theorem ec53021_3611_1_1262 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters), OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.le (ec53021_3611_1_286 P) ec53021_3611_1_121 → False :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.revLe (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.le (ec53021_3611_1_286 P) ec53021_3611_1_121) (ec53021_3611_1_299 P) ec53021_3611_1_373 (ec53021_3611_1_38 (nat_lit 0) (nat_lit 64) (ec53021_3611_1_286 P) ec53021_3611_1_69 (ec53021_3611_1_976 P)) (ec53021_3611_1_1258 P)

theorem ec53021_3611_1_1263 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters), @LT.lt.{0} Real Real.instLT ec53021_3611_1_121 (ec53021_3611_1_286 P) :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.notLe (ec53021_3611_1_286 P) ec53021_3611_1_121 (ec53021_3611_1_1262 P)

theorem ec53021_3611_1_1265 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (r : OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.Plan P), @Eq.{1} Real ec53021_3611_1_334 ec53021_3611_1_37 → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec53021_3611_1_937 P r) (Nat.add ec53021_3611_1_498 ec53021_3611_1_432) Bool.false :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (r : OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.Plan P) ↦ ec53021_3611_1_1104 P r (ec53021_3611_1_1141 P r)

theorem ec53021_3611_1_1266 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (r : OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.Plan P), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec53021_3611_1_937 P r) (Nat.add ec53021_3611_1_498 ec53021_3611_1_432) Bool.false :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (r : OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.Plan P) ↦ ec53021_3611_1_1265 P r ec53021_3611_1_528

theorem ec53021_3611_1_1267 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (r : OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.Plan P) (C : OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.Setup P) (i : OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.Label P), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 354177486215223391175200) ec53021_3611_1_510 (ec53021_3611_1_971 P r C i)) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg (ec53021_3611_1_126 P C)) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.neg ec53021_3611_1_510 ec53021_3611_1_303) :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (r : OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.Plan P) (C : OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.Setup P) (i : OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.Label P) ↦ ec53021_3611_1_981 P r C i ec53021_3611_1_303 (ec53021_3611_1_126 P C) (ec53021_3611_1_911 P r C) (ec53021_3611_1_1256 P r C i)

theorem ec53021_3611_1_1270 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (r : OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.Plan P), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec53021_3611_1_937 P r) (Nat.mul (Nat.succ (nat_lit 556799)) ec53021_3611_1_685) Bool.false :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (r : OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.Plan P) ↦ ec53021_3611_1_949 P r ec53021_3611_1_685 Bool.false (nat_lit 556799) (ec53021_3611_1_1266 P r)

theorem ec53021_3611_1_1272 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (r : OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.Plan P), @Eq.{1} Real ec53021_3611_1_37 ec53021_3611_1_180 → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec53021_3611_1_937 P r) (Nat.add ec53021_3611_1_750 ec53021_3611_1_496) Bool.false :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (r : OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.Plan P) ↦ ec53021_3611_1_1163 P r (ec53021_3611_1_1096 P r)

theorem ec53021_3611_1_1273 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (r : OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.Plan P), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec53021_3611_1_937 P r) (Nat.add ec53021_3611_1_750 ec53021_3611_1_496) Bool.false :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (r : OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.Plan P) ↦ ec53021_3611_1_1272 P r ec53021_3611_1_207

theorem ec53021_3611_1_1275 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (r : OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.Plan P), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec53021_3611_1_937 P r) (ec53021_3611_1_475 P r) ec53021_3611_1_648 → @LE.le.{0} Real Real.instLE (ec53021_3611_1_342 P) (ec53021_3611_1_475 P r) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec53021_3611_1_937 P r) (Nat.add ec53021_3611_1_690 ec53021_3611_1_648) Bool.false :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (r : OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.Plan P) ↦ ec53021_3611_1_950 P r (ec53021_3611_1_342 P) (ec53021_3611_1_475 P r) ec53021_3611_1_690 ec53021_3611_1_648 (ec53021_3611_1_1271 P r)

theorem ec53021_3611_1_1276 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (r : OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.Plan P), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec53021_3611_1_937 P r) (Nat.mul (Nat.succ (nat_lit 556799)) ec53021_3611_1_808) Bool.false :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (r : OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.Plan P) ↦ ec53021_3611_1_949 P r ec53021_3611_1_808 Bool.false (nat_lit 556799) (ec53021_3611_1_1273 P r)

theorem ec53021_3611_1_1278 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (r : OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.Plan P) (C : OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.Setup P) (i : OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.Label P), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 354177486215223391175200) ec53021_3611_1_510 (ec53021_3611_1_971 P r C i)) (ec53021_3611_1_443 P) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.pos ec53021_3611_1_510 ec53021_3611_1_291) :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (r : OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.Plan P) (C : OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.Setup P) (i : OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.Label P) ↦ ec53021_3611_1_980 P r C i ec53021_3611_1_291 (ec53021_3611_1_443 P) (ec53021_3611_1_886 P r C) (ec53021_3611_1_1269 P r C i)

theorem ec53021_3611_1_1279 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (r : OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.Plan P) (C : OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.Setup P) (i : OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.Label P), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 354177486215223391175200) ec53021_3611_1_510 (ec53021_3611_1_971 P r C i)) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg (ec53021_3611_1_443 P)) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.neg ec53021_3611_1_510 ec53021_3611_1_291) :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (r : OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.Plan P) (C : OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.Setup P) (i : OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.Label P) ↦ ec53021_3611_1_981 P r C i ec53021_3611_1_291 (ec53021_3611_1_443 P) (ec53021_3611_1_886 P r C) (ec53021_3611_1_1269 P r C i)

theorem ec53021_3611_1_1280 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (r : OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.Plan P), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec53021_3611_1_937 P r) ec53021_3611_1_729 Bool.false → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec53021_3611_1_937 P r) (Nat.add ec53021_3611_1_811 ec53021_3611_1_729) (Bool.or Bool.false Bool.false) :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (r : OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.Plan P) ↦ ec53021_3611_1_946 P r ec53021_3611_1_811 ec53021_3611_1_729 Bool.false Bool.false (ec53021_3611_1_1276 P r)

theorem ec53021_3611_1_1281 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (r : OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.Plan P), @LT.lt.{0} Real Real.instLT ec53021_3611_1_119 ec53021_3611_1_309 → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec53021_3611_1_937 P r) (Nat.add ec53021_3611_1_424 ec53021_3611_1_499) Bool.true :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (r : OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.Plan P) ↦ ec53021_3611_1_1172 P r (ec53021_3611_1_1116 P r)

theorem ec53021_3611_1_1282 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (r : OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.Plan P), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec53021_3611_1_937 P r) (Nat.add ec53021_3611_1_424 ec53021_3611_1_499) Bool.true :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (r : OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.Plan P) ↦ ec53021_3611_1_1281 P r OAI.NumberTheory.Transcendence.Arith.Scl.Rules.log_two_false.1

theorem ec53021_3611_1_1283 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (r : OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.Plan P) (C : OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.Setup P) (i : OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.Label P), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec53021_3611_1_978 P r C i) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg (ec53021_3611_1_126 P C)) ec53021_3611_1_654 → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec53021_3611_1_978 P r C i) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.add (ec53021_3611_1_443 P) (ec53021_3611_1_126 P C))) (Nat.add ec53021_3611_1_649 ec53021_3611_1_654) :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (r : OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.Plan P) (C : OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.Setup P) (i : OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.Label P) ↦ ec53021_3611_1_987 P r C i (ec53021_3611_1_443 P) (ec53021_3611_1_126 P C) ec53021_3611_1_649 ec53021_3611_1_654 (ec53021_3611_1_1279 P r C i)

theorem ec53021_3611_1_1284 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (r : OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.Plan P) (C : OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.Setup P) (i : OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.Label P), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 354177486215223391175200) ec53021_3611_1_510 (ec53021_3611_1_971 P r C i)) (ec53021_3611_1_556 P C) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.pos ec53021_3611_1_510 ec53021_3611_1_277) :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (r : OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.Plan P) (C : OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.Setup P) (i : OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.Label P) ↦ ec53021_3611_1_980 P r C i ec53021_3611_1_277 (ec53021_3611_1_556 P C) (ec53021_3611_1_872 P r) (ec53021_3611_1_1277 P r C i)

theorem ec53021_3611_1_1286 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (r : OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.Plan P) (C : OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.Setup P) (i : OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.Label P), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 354177486215223391175200) ec53021_3611_1_510 (ec53021_3611_1_971 P r C i)) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg (ec53021_3611_1_556 P C)) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.neg ec53021_3611_1_510 ec53021_3611_1_277) :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (r : OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.Plan P) (C : OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.Setup P) (i : OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.Label P) ↦ ec53021_3611_1_981 P r C i ec53021_3611_1_277 (ec53021_3611_1_556 P C) (ec53021_3611_1_872 P r) (ec53021_3611_1_1277 P r C i)

theorem ec53021_3611_1_1287 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (r : OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.Plan P), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec53021_3611_1_937 P r) (Nat.mul (Nat.succ (nat_lit 111500)) ec53021_3611_1_681) Bool.true :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (r : OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.Plan P) ↦ ec53021_3611_1_949 P r ec53021_3611_1_681 Bool.true (nat_lit 111500) (ec53021_3611_1_1282 P r)

theorem ec53021_3611_1_1288 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (r : OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.Plan P), @LE.le.{0} Real Real.instLE (ec53021_3611_1_342 P) (ec53021_3611_1_475 P r) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec53021_3611_1_937 P r) (Nat.add ec53021_3611_1_690 ec53021_3611_1_648) Bool.false :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (r : OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.Plan P) ↦ ec53021_3611_1_1275 P r (ec53021_3611_1_940 P r ec53021_3611_1_391 (ec53021_3611_1_475 P r) (ec53021_3611_1_926 P r) (ec53021_3611_1_939 P r))

theorem ec53021_3611_1_1289 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (r : OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.Plan P), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec53021_3611_1_937 P r) ec53021_3611_1_746 Bool.false → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec53021_3611_1_937 P r) (Nat.add ec53021_3611_1_696 ec53021_3611_1_746) (Bool.or Bool.true Bool.false) :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (r : OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.Plan P) ↦ ec53021_3611_1_946 P r ec53021_3611_1_696 ec53021_3611_1_746 Bool.true Bool.false (ec53021_3611_1_1287 P r)

theorem ec53021_3611_1_1290 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (r : OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.Plan P) (C : OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.Setup P) (i : OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.Label P), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec53021_3611_1_978 P r C i) (ec53021_3611_1_74 P C i) ec53021_3611_1_663 → @LE.le.{0} Real Real.instLE (ec53021_3611_1_556 P C) (ec53021_3611_1_74 P C i) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec53021_3611_1_978 P r C i) (Nat.add ec53021_3611_1_645 ec53021_3611_1_663) Bool.false :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (r : OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.Plan P) (C : OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.Setup P) (i : OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.Label P) ↦ ec53021_3611_1_991 P r C i (ec53021_3611_1_556 P C) (ec53021_3611_1_74 P C i) ec53021_3611_1_645 ec53021_3611_1_663 (ec53021_3611_1_1286 P r C i)

theorem ec53021_3611_1_1291 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (r : OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.Plan P) (C : OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.Setup P) (i : OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.Label P), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 354177486215223391175200) ec53021_3611_1_510 (ec53021_3611_1_971 P r C i)) (ec53021_3611_1_32 P) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.pos ec53021_3611_1_510 ec53021_3611_1_268) :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (r : OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.Plan P) (C : OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.Setup P) (i : OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.Label P) ↦ ec53021_3611_1_980 P r C i ec53021_3611_1_268 (ec53021_3611_1_32 P) (ec53021_3611_1_865 P r) (ec53021_3611_1_1285 P r C i)

theorem ec53021_3611_1_1293 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (r : OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.Plan P) (C : OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.Setup P) (i : OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.Label P), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 354177486215223391175200) ec53021_3611_1_510 (ec53021_3611_1_971 P r C i)) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg (ec53021_3611_1_32 P)) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.neg ec53021_3611_1_510 ec53021_3611_1_268) :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (r : OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.Plan P) (C : OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.Setup P) (i : OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.Label P) ↦ ec53021_3611_1_981 P r C i ec53021_3611_1_268 (ec53021_3611_1_32 P) (ec53021_3611_1_865 P r) (ec53021_3611_1_1285 P r C i)

theorem ec53021_3611_1_1294 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (r : OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.Plan P), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec53021_3611_1_937 P r) (Nat.add ec53021_3611_1_756 ec53021_3611_1_749) (Bool.or Bool.false Bool.false) :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (r : OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.Plan P) ↦ ec53021_3611_1_1149 P r (ec53021_3611_1_1177 P r)

theorem ec53021_3611_1_1296 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (r : OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.Plan P) (C : OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.Setup P) (i : OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.Label P), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 354177486215223391175200) ec53021_3611_1_510 (ec53021_3611_1_971 P r C i)) (ec53021_3611_1_385 P) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.pos ec53021_3611_1_510 ec53021_3611_1_244) :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (r : OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.Plan P) (C : OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.Setup P) (i : OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.Label P) ↦ ec53021_3611_1_980 P r C i ec53021_3611_1_244 (ec53021_3611_1_385 P) (ec53021_3611_1_843 P r) (ec53021_3611_1_1292 P r C i)

theorem ec53021_3611_1_1298 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (r : OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.Plan P), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec53021_3611_1_937 P r) ec53021_3611_1_882 Bool.false → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec53021_3611_1_937 P r) (Nat.add ec53021_3611_1_859 ec53021_3611_1_882) (Bool.or Bool.false Bool.false) :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (r : OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.Plan P) ↦ ec53021_3611_1_946 P r ec53021_3611_1_859 ec53021_3611_1_882 Bool.false Bool.false (ec53021_3611_1_1294 P r)

theorem ec53021_3611_1_1299 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (r : OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.Plan P), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec53021_3611_1_937 P r) (Nat.add ec53021_3611_1_753 ec53021_3611_1_453) (Bool.or Bool.false Bool.true) :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (r : OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.Plan P) ↦ ec53021_3611_1_1167 P r (ec53021_3611_1_1176 P r)

theorem ec53021_3611_1_1300 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (r : OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.Plan P), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec53021_3611_1_937 P r) ec53021_3611_1_838 Bool.true → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec53021_3611_1_937 P r) (Nat.add ec53021_3611_1_809 ec53021_3611_1_838) (Bool.or Bool.true Bool.true) :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (r : OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.Plan P) ↦ ec53021_3611_1_946 P r ec53021_3611_1_809 ec53021_3611_1_838 Bool.true Bool.true (ec53021_3611_1_1299 P r)

theorem ec53021_3611_1_1301 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (r : OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.Plan P) (C : OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.Setup P) (i : OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.Label P), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec53021_3611_1_978 P r C i) (ec53021_3611_1_32 P) ec53021_3611_1_637 → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec53021_3611_1_978 P r C i) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.add (ec53021_3611_1_385 P) (ec53021_3611_1_32 P)) (Nat.add ec53021_3611_1_630 ec53021_3611_1_637) :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (r : OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.Plan P) (C : OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.Setup P) (i : OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.Label P) ↦ ec53021_3611_1_992 P r C i (ec53021_3611_1_385 P) (ec53021_3611_1_32 P) ec53021_3611_1_630 ec53021_3611_1_637 (ec53021_3611_1_1296 P r C i)

theorem ec53021_3611_1_1303 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (r : OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.Plan P) (C : OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.Setup P) (i : OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.Label P), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 354177486215223391175200) ec53021_3611_1_510 (ec53021_3611_1_971 P r C i)) (ec53021_3611_1_441 P) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.pos ec53021_3611_1_510 ec53021_3611_1_210) :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (r : OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.Plan P) (C : OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.Setup P) (i : OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.Label P) ↦ ec53021_3611_1_980 P r C i ec53021_3611_1_210 (ec53021_3611_1_441 P) (ec53021_3611_1_803 P r) (ec53021_3611_1_1297 P r C i)

theorem ec53021_3611_1_1305 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (r : OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.Plan P) (C : OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.Setup P) (i : OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.Label P), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 354177486215223391175200) ec53021_3611_1_510 (ec53021_3611_1_971 P r C i)) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg (ec53021_3611_1_441 P)) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.neg ec53021_3611_1_510 ec53021_3611_1_210) :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (r : OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.Plan P) (C : OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.Setup P) (i : OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.Label P) ↦ ec53021_3611_1_981 P r C i ec53021_3611_1_210 (ec53021_3611_1_441 P) (ec53021_3611_1_803 P r) (ec53021_3611_1_1297 P r C i)

theorem ec53021_3611_1_1307 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (r : OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.Plan P) (C : OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.Setup P) (i : OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.Label P), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 354177486215223391175200) ec53021_3611_1_510 (ec53021_3611_1_971 P r C i)) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg (ec53021_3611_1_6 P r)) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.neg ec53021_3611_1_510 ec53021_3611_1_173) :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (r : OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.Plan P) (C : OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.Setup P) (i : OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.Label P) ↦ ec53021_3611_1_981 P r C i ec53021_3611_1_173 (ec53021_3611_1_6 P r) (ec53021_3611_1_781 P) (ec53021_3611_1_1304 P r C i)

theorem ec53021_3611_1_1309 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (r : OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.Plan P) (C : OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.Setup P) (i : OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.Label P), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec53021_3611_1_978 P r C i) ec53021_3611_1_43 ec53021_3611_1_711 → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec53021_3611_1_978 P r C i) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.add (ec53021_3611_1_441 P) ec53021_3611_1_43) (Nat.add ec53021_3611_1_620 ec53021_3611_1_711) :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (r : OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.Plan P) (C : OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.Setup P) (i : OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.Label P) ↦ ec53021_3611_1_992 P r C i (ec53021_3611_1_441 P) ec53021_3611_1_43 ec53021_3611_1_620 ec53021_3611_1_711 (ec53021_3611_1_1303 P r C i)

theorem ec53021_3611_1_1310 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (r : OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.Plan P) (C : OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.Setup P) (i : OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.Label P), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec53021_3611_1_978 P r C i) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.add (ec53021_3611_1_385 P) (ec53021_3611_1_32 P)) ec53021_3611_1_761 → @Eq.{1} Real (ec53021_3611_1_441 P) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.add (ec53021_3611_1_385 P) (ec53021_3611_1_32 P)) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec53021_3611_1_978 P r C i) (Nat.add ec53021_3611_1_619 ec53021_3611_1_761) Bool.false :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (r : OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.Plan P) (C : OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.Setup P) (i : OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.Label P) ↦ ec53021_3611_1_989 P r C i (ec53021_3611_1_441 P) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.add (ec53021_3611_1_385 P) (ec53021_3611_1_32 P)) ec53021_3611_1_619 ec53021_3611_1_761 (ec53021_3611_1_1305 P r C i)

theorem ec53021_3611_1_1311 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (r : OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.Plan P), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec53021_3611_1_900 P r) (Nat.add ec53021_3611_1_769 ec53021_3611_1_820) (Bool.or Bool.false Bool.false) :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (r : OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.Plan P) ↦ ec53021_3611_1_1139 P r (ec53021_3611_1_1223 P r)

theorem ec53021_3611_1_1312 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (r : OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.Plan P) (C : OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.Setup P) (i : OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.Label P), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec53021_3611_1_978 P r C i) (ec53021_3611_1_34 P) ec53021_3611_1_607 → @LT.lt.{0} Real Real.instLT (ec53021_3611_1_6 P r) (ec53021_3611_1_34 P) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec53021_3611_1_978 P r C i) (Nat.add ec53021_3611_1_606 ec53021_3611_1_607) Bool.true :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (r : OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.Plan P) (C : OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.Setup P) (i : OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.Label P) ↦ ec53021_3611_1_990 P r C i (ec53021_3611_1_6 P r) (ec53021_3611_1_34 P) ec53021_3611_1_606 ec53021_3611_1_607 (ec53021_3611_1_1307 P r C i)

theorem ec53021_3611_1_1313 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (r : OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.Plan P) (C : OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.Setup P) (i : OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.Label P), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 354177486215223391175200) ec53021_3611_1_510 (ec53021_3611_1_971 P r C i) ec53021_3611_1_155 (ec53021_3611_1_763 P) :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (r : OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.Plan P) (C : OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.Setup P) (i : OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.Label P) ↦ ec53021_3611_1_979 P r C i ec53021_3611_1_155 (OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters.X P) (ec53021_3611_1_763 P) (ec53021_3611_1_1308 P r C i)

theorem ec53021_3611_1_1319 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (r : OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.Plan P), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec53021_3611_1_900 P r) ec53021_3611_1_904 Bool.false → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec53021_3611_1_900 P r) (Nat.add ec53021_3611_1_876 ec53021_3611_1_904) (Bool.or Bool.false Bool.false) :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (r : OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.Plan P) ↦ ec53021_3611_1_906 P r ec53021_3611_1_876 ec53021_3611_1_904 Bool.false Bool.false (ec53021_3611_1_1311 P r)

theorem ec53021_3611_1_1322 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (r : OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.Plan P) (C : OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.Setup P) (i : OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.Label P), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec53021_3611_1_978 P r C i) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale (nat_lit 220) (OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters.X P)) (Nat.mul (nat_lit 220) ec53021_3611_1_598) :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (r : OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.Plan P) (C : OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.Setup P) (i : OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.Label P) ↦ ec53021_3611_1_997 P r C i (nat_lit 220) (ec53021_3611_1_1314 P r C i)

theorem ec53021_3611_1_1324 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (r : OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.Plan P) (C : OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.Setup P) (i : OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.Label P), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 354177486215223391175200) ec53021_3611_1_510 (ec53021_3611_1_971 P r C i)) (ec53021_3611_1_286 P) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.pos ec53021_3611_1_510 ec53021_3611_1_106) :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (r : OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.Plan P) (C : OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.Setup P) (i : OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.Label P) ↦ ec53021_3611_1_980 P r C i ec53021_3611_1_106 (ec53021_3611_1_286 P) (ec53021_3611_1_734 P) (ec53021_3611_1_1313 P r C i)

theorem ec53021_3611_1_1325 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (r : OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.Plan P) (C : OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.Setup P) (i : OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.Label P), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 354177486215223391175200) ec53021_3611_1_510 (ec53021_3611_1_971 P r C i) ec53021_3611_1_106 (ec53021_3611_1_734 P) :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (r : OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.Plan P) (C : OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.Setup P) (i : OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.Label P) ↦ ec53021_3611_1_979 P r C i ec53021_3611_1_106 (ec53021_3611_1_286 P) (ec53021_3611_1_734 P) (ec53021_3611_1_1313 P r C i)

theorem ec53021_3611_1_1329 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (r : OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.Plan P), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec53021_3611_1_900 P r) (Nat.add ec53021_3611_1_836 ec53021_3611_1_813) (Bool.or Bool.false Bool.false) :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (r : OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.Plan P) ↦ ec53021_3611_1_1166 P r (ec53021_3611_1_1219 P r)

theorem ec53021_3611_1_1331 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (r : OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.Plan P) (C : OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.Setup P) (i : OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.Label P), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec53021_3611_1_978 P r C i) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg (ec53021_3611_1_31 P))) ec53021_3611_1_608 :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (r : OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.Plan P) (C : OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.Setup P) (i : OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.Label P) ↦ ec53021_3611_1_986 P r C i (ec53021_3611_1_31 P) ec53021_3611_1_608 (ec53021_3611_1_1322 P r C i)

theorem ec53021_3611_1_1332 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (r : OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.Plan P) (C : OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.Setup P) (i : OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.Label P), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 354177486215223391175200) ec53021_3611_1_510 (ec53021_3611_1_971 P r C i)) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg (ec53021_3611_1_638 P)) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.neg ec53021_3611_1_510 ec53021_3611_1_65) :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (r : OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.Plan P) (C : OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.Setup P) (i : OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.Label P) ↦ ec53021_3611_1_981 P r C i ec53021_3611_1_65 (ec53021_3611_1_638 P) ec53021_3611_1_409 (ec53021_3611_1_1325 P r C i)

theorem ec53021_3611_1_1333 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (r : OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.Plan P) (C : OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.Setup P) (i : OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.Label P), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 354177486215223391175200) ec53021_3611_1_510 (ec53021_3611_1_971 P r C i) ec53021_3611_1_65 ec53021_3611_1_409 :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (r : OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.Plan P) (C : OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.Setup P) (i : OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.Label P) ↦ ec53021_3611_1_979 P r C i ec53021_3611_1_65 (ec53021_3611_1_638 P) ec53021_3611_1_409 (ec53021_3611_1_1325 P r C i)

theorem ec53021_3611_1_1334 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (r : OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.Plan P) (C : OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.Setup P) (i : OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.Label P), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 354177486215223391175200) ec53021_3611_1_510 (ec53021_3611_1_971 P r C i)) (ec53021_3611_1_638 P) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.pos ec53021_3611_1_510 ec53021_3611_1_65) :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (r : OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.Plan P) (C : OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.Setup P) (i : OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.Label P) ↦ ec53021_3611_1_980 P r C i ec53021_3611_1_65 (ec53021_3611_1_638 P) ec53021_3611_1_409 (ec53021_3611_1_1325 P r C i)

theorem ec53021_3611_1_1336 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (r : OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.Plan P) (C : OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.Setup P) (i : OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.Label P), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 354177486215223391175200) ec53021_3611_1_510 (ec53021_3611_1_971 P r C i) ec53021_3611_1_21 ec53021_3611_1_169 :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (r : OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.Plan P) (C : OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.Setup P) (i : OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.Label P) ↦ ec53021_3611_1_979 P r C i ec53021_3611_1_21 ec53021_3611_1_292 ec53021_3611_1_169 (ec53021_3611_1_1333 P r C i)

theorem ec53021_3611_1_1339 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (r : OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.Plan P) (C : OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.Setup P) (i : OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.Label P), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec53021_3611_1_978 P r C i) (ec53021_3611_1_365 P) ec53021_3611_1_707 → @Eq.{1} Real (ec53021_3611_1_365 P) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg (ec53021_3611_1_31 P)) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec53021_3611_1_978 P r C i) (Nat.add ec53021_3611_1_608 ec53021_3611_1_707) Bool.false :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (r : OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.Plan P) (C : OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.Setup P) (i : OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.Label P) ↦ ec53021_3611_1_984 P r C i (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg (ec53021_3611_1_31 P)) (ec53021_3611_1_365 P) ec53021_3611_1_608 ec53021_3611_1_707 (ec53021_3611_1_1331 P r C i)

theorem ec53021_3611_1_1340 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (r : OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.Plan P) (C : OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.Setup P) (i : OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.Label P), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec53021_3611_1_978 P r C i) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.add (ec53021_3611_1_441 P) ec53021_3611_1_43) ec53021_3611_1_798 → @Eq.{1} Real (ec53021_3611_1_638 P) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.add (ec53021_3611_1_441 P) ec53021_3611_1_43) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec53021_3611_1_978 P r C i) (Nat.add ec53021_3611_1_566 ec53021_3611_1_798) Bool.false :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (r : OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.Plan P) (C : OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.Setup P) (i : OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.Label P) ↦ ec53021_3611_1_989 P r C i (ec53021_3611_1_638 P) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.add (ec53021_3611_1_441 P) ec53021_3611_1_43) ec53021_3611_1_566 ec53021_3611_1_798 (ec53021_3611_1_1332 P r C i)

theorem ec53021_3611_1_1341 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (r : OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.Plan P) (C : OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.Setup P) (i : OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.Label P), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec53021_3611_1_978 P r C i) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.add (ec53021_3611_1_441 P) ec53021_3611_1_43) (Nat.add ec53021_3611_1_620 ec53021_3611_1_711) :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (r : OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.Plan P) (C : OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.Setup P) (i : OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.Label P) ↦ ec53021_3611_1_1309 P r C i (ec53021_3611_1_980 P r C i ec53021_3611_1_484 ec53021_3611_1_43 (ec53021_3611_1_965 P r C i) (ec53021_3611_1_1011 P r C i))

theorem ec53021_3611_1_1342 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (r : OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.Plan P) (C : OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.Setup P) (i : OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.Label P), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 354177486215223391175200) ec53021_3611_1_510 (ec53021_3611_1_971 P r C i)) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg ec53021_3611_1_69) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.neg ec53021_3611_1_510 (nat_lit 1)) :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (r : OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.Plan P) (C : OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.Setup P) (i : OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.Label P) ↦ ec53021_3611_1_981 P r C i (nat_lit 1) ec53021_3611_1_69 (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.nil (nat_lit 354177486215223391175200)) (ec53021_3611_1_1336 P r C i)

theorem ec53021_3611_1_1346 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (r : OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.Plan P), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec53021_3611_1_937 P r) (Nat.add ec53021_3611_1_730 ec53021_3611_1_832) (Bool.or Bool.false Bool.false) :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (r : OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.Plan P) ↦ ec53021_3611_1_1233 P r (ec53021_3611_1_1203 P r)

theorem ec53021_3611_1_1348 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (r : OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.Plan P) (C : OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.Setup P) (i : OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.Label P), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec53021_3611_1_978 P r C i) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale (nat_lit 18446744073709551616) ec53021_3611_1_69)) (Nat.mul (nat_lit 18446744073709551616) ec53021_3611_1_524) :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (r : OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.Plan P) (C : OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.Setup P) (i : OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.Label P) ↦ ec53021_3611_1_985 P r C i ec53021_3611_1_69 ec53021_3611_1_524 (nat_lit 18446744073709551616) (ec53021_3611_1_1342 P r C i)

theorem ec53021_3611_1_1352 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (r : OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.Plan P) (C : OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.Setup P) (i : OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.Label P), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec53021_3611_1_978 P r C i) (ec53021_3611_1_286 P) ec53021_3611_1_586 → @LT.lt.{0} Real Real.instLT ec53021_3611_1_121 (ec53021_3611_1_286 P) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec53021_3611_1_978 P r C i) (Nat.add ec53021_3611_1_539 ec53021_3611_1_586) Bool.true :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (r : OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.Plan P) (C : OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.Setup P) (i : OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.Label P) ↦ ec53021_3611_1_990 P r C i ec53021_3611_1_121 (ec53021_3611_1_286 P) ec53021_3611_1_539 ec53021_3611_1_586 (ec53021_3611_1_1348 P r C i)

theorem ec53021_3611_1_1354 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (r : OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.Plan P), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec53021_3611_1_937 P r) (Nat.add ec53021_3611_1_745 ec53021_3611_1_692) (Bool.or Bool.false Bool.false) :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (r : OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.Plan P) ↦ ec53021_3611_1_1183 P r (ec53021_3611_1_1270 P r)

theorem ec53021_3611_1_1357 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (r : OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.Plan P), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec53021_3611_1_900 P r) (Nat.add ec53021_3611_1_827 ec53021_3611_1_852) (Bool.or Bool.false Bool.false) :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (r : OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.Plan P) ↦ ec53021_3611_1_1212 P r (ec53021_3611_1_1250 P r)

theorem ec53021_3611_1_1360 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (r : OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.Plan P) (C : OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.Setup P) (i : OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.Label P), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec53021_3611_1_978 P r C i) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.add (ec53021_3611_1_386 P) (ec53021_3611_1_32 P))) (Nat.add ec53021_3611_1_682 ec53021_3611_1_641) :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (r : OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.Plan P) (C : OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.Setup P) (i : OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.Label P) ↦ ec53021_3611_1_1150 P r C i (ec53021_3611_1_1293 P r C i)

theorem ec53021_3611_1_1363 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (r : OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.Plan P) (C : OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.Setup P) (i : OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.Label P), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec53021_3611_1_978 P r C i) (ec53021_3611_1_443 P) ec53021_3611_1_651 → @Eq.{1} Real (ec53021_3611_1_443 P) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.add (ec53021_3611_1_386 P) (ec53021_3611_1_32 P)) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec53021_3611_1_978 P r C i) (Nat.add ec53021_3611_1_794 ec53021_3611_1_651) Bool.false :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (r : OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.Plan P) (C : OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.Setup P) (i : OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.Label P) ↦ ec53021_3611_1_984 P r C i (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.add (ec53021_3611_1_386 P) (ec53021_3611_1_32 P)) (ec53021_3611_1_443 P) ec53021_3611_1_794 ec53021_3611_1_651 (ec53021_3611_1_1360 P r C i)

theorem ec53021_3611_1_1366 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (r : OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.Plan P) (C : OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.Setup P) (i : OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.Label P), @Eq.{1} Real (ec53021_3611_1_365 P) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg (ec53021_3611_1_31 P)) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec53021_3611_1_978 P r C i) (Nat.add ec53021_3611_1_608 ec53021_3611_1_707) Bool.false :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (r : OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.Plan P) (C : OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.Setup P) (i : OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.Label P) ↦ ec53021_3611_1_1339 P r C i (ec53021_3611_1_980 P r C i ec53021_3611_1_473 (ec53021_3611_1_365 P) (ec53021_3611_1_963 P r C i) (ec53021_3611_1_1018 P r C i))

theorem ec53021_3611_1_1367 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (r : OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.Plan P) (C : OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.Setup P) (i : OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.Label P), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec53021_3611_1_978 P r C i) (Nat.add ec53021_3611_1_608 ec53021_3611_1_707) Bool.false :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (r : OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.Plan P) (C : OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.Setup P) (i : OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.Label P) ↦ ec53021_3611_1_1366 P r C i (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.Scale.linear (ec53021_3611_1_365 P) (OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters.X P) Bool.true (nat_lit 220) (nat_lit 0) (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.Scale.left ec53021_3611_1_295 (OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters.X P) Bool.true (nat_lit 220) (nat_lit 1) (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.Scale.negate ec53021_3611_1_278 Bool.false (nat_lit 220) (nat_lit 1) (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.Scale.nat (nat_lit 220)))))

theorem ec53021_3611_1_1370 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (r : OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.Plan P) (C : OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.Setup P) (i : OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.Label P), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec53021_3611_1_978 P r C i) (Nat.mul (Nat.succ (nat_lit 99)) ec53021_3611_1_793) Bool.false :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (r : OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.Plan P) (C : OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.Setup P) (i : OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.Label P) ↦ ec53021_3611_1_988 P r C i ec53021_3611_1_793 Bool.false (nat_lit 99) (ec53021_3611_1_1367 P r C i)

theorem ec53021_3611_1_1374 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (r : OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.Plan P), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec53021_3611_1_937 P r) (Nat.add ec53021_3611_1_696 ec53021_3611_1_746) (Bool.or Bool.true Bool.false) :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (r : OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.Plan P) ↦ ec53021_3611_1_1289 P r (ec53021_3611_1_1202 P r)

theorem ec53021_3611_1_1375 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (r : OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.Plan P) (C : OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.Setup P) (i : OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.Label P), @LE.le.{0} Real Real.instLE (ec53021_3611_1_52 P r) (ec53021_3611_1_638 P) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec53021_3611_1_978 P r C i) (Nat.add ec53021_3611_1_700 ec53021_3611_1_575) Bool.false :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (r : OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.Plan P) (C : OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.Setup P) (i : OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.Label P) ↦ ec53021_3611_1_1078 P r C i (ec53021_3611_1_1334 P r C i)

theorem ec53021_3611_1_1376 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (r : OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.Plan P) (C : OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.Setup P) (i : OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.Label P), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec53021_3611_1_978 P r C i) (Nat.add ec53021_3611_1_700 ec53021_3611_1_575) Bool.false :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (r : OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.Plan P) (C : OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.Setup P) (i : OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.Label P) ↦ ec53021_3611_1_1375 P r C i (OAI.NumberTheory.Transcendence.Arith.Scl.liftLe Bool.false (ec53021_3611_1_9 P r) (ec53021_3611_1_634 P) (@OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.Plan.pad_hi P r) (ec53021_3611_1_817 P r))

theorem ec53021_3611_1_1377 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (r : OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.Plan P) (C : OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.Setup P) (i : OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.Label P), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec53021_3611_1_978 P r C i) ec53021_3611_1_881 Bool.false → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec53021_3611_1_978 P r C i) (Nat.add ec53021_3611_1_797 ec53021_3611_1_881) (Bool.or Bool.false Bool.false) :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (r : OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.Plan P) (C : OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.Setup P) (i : OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.Label P) ↦ ec53021_3611_1_983 P r C i ec53021_3611_1_797 ec53021_3611_1_881 Bool.false Bool.false (ec53021_3611_1_1370 P r C i)

theorem ec53021_3611_1_1379 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (r : OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.Plan P), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec53021_3611_1_937 P r) (Nat.add ec53021_3611_1_715 ec53021_3611_1_821) (Bool.or Bool.false Bool.false) :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (r : OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.Plan P) ↦ ec53021_3611_1_1261 P r (ec53021_3611_1_1239 P r)

theorem ec53021_3611_1_1380 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (r : OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.Plan P) (C : OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.Setup P) (i : OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.Label P), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec53021_3611_1_978 P r C i) (Nat.mul (Nat.succ (nat_lit 99)) ec53021_3611_1_778) Bool.false :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (r : OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.Plan P) (C : OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.Setup P) (i : OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.Label P) ↦ ec53021_3611_1_988 P r C i ec53021_3611_1_778 Bool.false (nat_lit 99) (ec53021_3611_1_1376 P r C i)

theorem ec53021_3611_1_1381 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (r : OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.Plan P), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec53021_3611_1_937 P r) ec53021_3611_1_915 Bool.false → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec53021_3611_1_937 P r) (Nat.add ec53021_3611_1_868 ec53021_3611_1_915) (Bool.or Bool.false Bool.false) :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (r : OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.Plan P) ↦ ec53021_3611_1_946 P r ec53021_3611_1_868 ec53021_3611_1_915 Bool.false Bool.false (ec53021_3611_1_1379 P r)

theorem ec53021_3611_1_1383 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (r : OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.Plan P), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec53021_3611_1_937 P r) (Nat.add ec53021_3611_1_811 ec53021_3611_1_729) (Bool.or Bool.false Bool.false) :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (r : OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.Plan P) ↦ ec53021_3611_1_1280 P r (ec53021_3611_1_1235 P r)

theorem ec53021_3611_1_1384 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (r : OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.Plan P) (C : OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.Setup P) (i : OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.Label P), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec53021_3611_1_978 P r C i) ec53021_3611_1_887 Bool.false → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec53021_3611_1_978 P r C i) (Nat.add ec53021_3611_1_784 ec53021_3611_1_887) (Bool.or Bool.false Bool.false) :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (r : OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.Plan P) (C : OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.Setup P) (i : OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.Label P) ↦ ec53021_3611_1_983 P r C i ec53021_3611_1_784 ec53021_3611_1_887 Bool.false Bool.false (ec53021_3611_1_1380 P r C i)

theorem ec53021_3611_1_1385 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (r : OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.Plan P) (C : OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.Setup P) (i : OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.Label P), @LE.le.{0} Real Real.instLE (ec53021_3611_1_556 P C) (ec53021_3611_1_74 P C i) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec53021_3611_1_978 P r C i) (Nat.add ec53021_3611_1_645 ec53021_3611_1_663) Bool.false :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (r : OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.Plan P) (C : OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.Setup P) (i : OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.Label P) ↦ ec53021_3611_1_1290 P r C i (ec53021_3611_1_1225 P r C i)

theorem ec53021_3611_1_1388 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (r : OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.Plan P) (C : OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.Setup P) (i : OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.Label P), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec53021_3611_1_978 P r C i) (Nat.add ec53021_3611_1_645 ec53021_3611_1_663) Bool.false :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (r : OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.Plan P) (C : OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.Setup P) (i : OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.Label P) ↦ ec53021_3611_1_1385 P r C i (OAI.NumberTheory.Transcendence.Arith.Scl.liftLe Bool.false (ec53021_3611_1_535 P C) (ec53021_3611_1_30 P C i) (ec53021_3611_1_36 P C i) (ec53021_3611_1_853 P C))

theorem ec53021_3611_1_1389 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (r : OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.Plan P), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec53021_3611_1_937 P r) ec53021_3611_1_895 Bool.false → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec53021_3611_1_937 P r) (Nat.add ec53021_3611_1_867 ec53021_3611_1_895) (Bool.or Bool.false Bool.false) :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (r : OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.Plan P) ↦ ec53021_3611_1_946 P r ec53021_3611_1_867 ec53021_3611_1_895 Bool.false Bool.false (ec53021_3611_1_1383 P r)

theorem ec53021_3611_1_1390 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (r : OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.Plan P), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec53021_3611_1_937 P r) (Nat.add ec53021_3611_1_768 ec53021_3611_1_837) (Bool.or Bool.false Bool.false) :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (r : OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.Plan P) ↦ ec53021_3611_1_1052 P r (ec53021_3611_1_1354 P r)

theorem ec53021_3611_1_1394 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (r : OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.Plan P) (C : OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.Setup P) (i : OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.Label P), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec53021_3611_1_978 P r C i) (Nat.mul (Nat.succ (nat_lit 99)) ec53021_3611_1_776) Bool.false :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (r : OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.Plan P) (C : OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.Setup P) (i : OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.Label P) ↦ ec53021_3611_1_988 P r C i ec53021_3611_1_776 Bool.false (nat_lit 99) (ec53021_3611_1_1388 P r C i)

theorem ec53021_3611_1_1397 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (r : OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.Plan P) (C : OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.Setup P) (i : OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.Label P), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec53021_3611_1_978 P r C i) ec53021_3611_1_841 Bool.false → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec53021_3611_1_978 P r C i) (Nat.add ec53021_3611_1_782 ec53021_3611_1_841) (Bool.or Bool.false Bool.false) :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (r : OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.Plan P) (C : OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.Setup P) (i : OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.Label P) ↦ ec53021_3611_1_983 P r C i ec53021_3611_1_782 ec53021_3611_1_841 Bool.false Bool.false (ec53021_3611_1_1394 P r C i)

theorem ec53021_3611_1_1398 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (r : OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.Plan P) (C : OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.Setup P) (i : OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.Label P), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec53021_3611_1_978 P r C i) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.add (ec53021_3611_1_443 P) (ec53021_3611_1_126 P C))) (Nat.add ec53021_3611_1_649 ec53021_3611_1_654) :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (r : OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.Plan P) (C : OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.Setup P) (i : OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.Label P) ↦ ec53021_3611_1_1283 P r C i (ec53021_3611_1_1267 P r C i)

theorem ec53021_3611_1_1401 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (r : OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.Plan P) (C : OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.Setup P) (i : OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.Label P), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec53021_3611_1_978 P r C i) (ec53021_3611_1_556 P C) ec53021_3611_1_642 → @Eq.{1} Real (ec53021_3611_1_556 P C) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.add (ec53021_3611_1_443 P) (ec53021_3611_1_126 P C)) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec53021_3611_1_978 P r C i) (Nat.add ec53021_3611_1_771 ec53021_3611_1_642) Bool.false :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (r : OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.Plan P) (C : OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.Setup P) (i : OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.Label P) ↦ ec53021_3611_1_984 P r C i (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.add (ec53021_3611_1_443 P) (ec53021_3611_1_126 P C)) (ec53021_3611_1_556 P C) ec53021_3611_1_771 ec53021_3611_1_642 (ec53021_3611_1_1398 P r C i)

theorem ec53021_3611_1_1409 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (r : OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.Plan P) (C : OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.Setup P) (i : OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.Label P), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec53021_3611_1_978 P r C i) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.add (ec53021_3611_1_385 P) (ec53021_3611_1_32 P)) (Nat.add ec53021_3611_1_630 ec53021_3611_1_637) :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (r : OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.Plan P) (C : OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.Setup P) (i : OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.Label P) ↦ ec53021_3611_1_1301 P r C i (ec53021_3611_1_1291 P r C i)

theorem ec53021_3611_1_1410 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (r : OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.Plan P), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec53021_3611_1_937 P r) (Nat.add ec53021_3611_1_724 ec53021_3611_1_874) (Bool.or Bool.false Bool.false) :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (r : OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.Plan P) ↦ ec53021_3611_1_1260 P r (ec53021_3611_1_1346 P r)

theorem ec53021_3611_1_1412 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (r : OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.Plan P) (C : OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.Setup P) (i : OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.Label P), @LT.lt.{0} Real Real.instLT (ec53021_3611_1_6 P r) (ec53021_3611_1_34 P) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec53021_3611_1_978 P r C i) (Nat.add ec53021_3611_1_606 ec53021_3611_1_607) Bool.true :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (r : OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.Plan P) (C : OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.Setup P) (i : OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.Label P) ↦ ec53021_3611_1_1312 P r C i (ec53021_3611_1_1323 P r C i)

theorem ec53021_3611_1_1417 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (r : OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.Plan P), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec53021_3611_1_900 P r) (Nat.add ec53021_3611_1_835 ec53021_3611_1_889) (Bool.or Bool.true Bool.false) :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (r : OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.Plan P) ↦ ec53021_3611_1_1327 P r (ec53021_3611_1_1329 P r)

theorem ec53021_3611_1_1418 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (r : OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.Plan P) (C : OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.Setup P) (i : OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.Label P), @Eq.{1} Real (ec53021_3611_1_443 P) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.add (ec53021_3611_1_386 P) (ec53021_3611_1_32 P)) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec53021_3611_1_978 P r C i) (Nat.add ec53021_3611_1_794 ec53021_3611_1_651) Bool.false :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (r : OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.Plan P) (C : OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.Setup P) (i : OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.Label P) ↦ ec53021_3611_1_1363 P r C i (ec53021_3611_1_1278 P r C i)

theorem ec53021_3611_1_1419 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (r : OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.Plan P) (C : OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.Setup P) (i : OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.Label P), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec53021_3611_1_978 P r C i) (Nat.add ec53021_3611_1_794 ec53021_3611_1_651) Bool.false :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (r : OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.Plan P) (C : OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.Setup P) (i : OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.Label P) ↦ ec53021_3611_1_1418 P r C i ((ec53021_3611_1_398 P).2.2.2.2.2.2.2.2.2.2.1 (ec53021_3611_1_757 P))

theorem ec53021_3611_1_1422 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (r : OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.Plan P), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec53021_3611_1_900 P r) ec53021_3611_1_955 Bool.false → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec53021_3611_1_900 P r) (Nat.add ec53021_3611_1_927 ec53021_3611_1_955) (Bool.or Bool.true Bool.false) :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (r : OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.Plan P) ↦ ec53021_3611_1_906 P r ec53021_3611_1_927 ec53021_3611_1_955 Bool.true Bool.false (ec53021_3611_1_1417 P r)

theorem ec53021_3611_1_1423 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (r : OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.Plan P) (C : OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.Setup P) (i : OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.Label P), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec53021_3611_1_978 P r C i) (Nat.mul (Nat.succ (nat_lit 99)) ec53021_3611_1_845) Bool.false :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (r : OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.Plan P) (C : OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.Setup P) (i : OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.Label P) ↦ ec53021_3611_1_988 P r C i ec53021_3611_1_845 Bool.false (nat_lit 99) (ec53021_3611_1_1419 P r C i)

theorem ec53021_3611_1_1426 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (r : OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.Plan P) (C : OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.Setup P) (i : OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.Label P), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec53021_3611_1_978 P r C i) ec53021_3611_1_842 Bool.false → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec53021_3611_1_978 P r C i) (Nat.add ec53021_3611_1_847 ec53021_3611_1_842) (Bool.or Bool.false Bool.false) :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (r : OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.Plan P) (C : OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.Setup P) (i : OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.Label P) ↦ ec53021_3611_1_983 P r C i ec53021_3611_1_847 ec53021_3611_1_842 Bool.false Bool.false (ec53021_3611_1_1423 P r C i)

theorem ec53021_3611_1_1428 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (r : OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.Plan P) (C : OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.Setup P) (i : OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.Label P), @Eq.{1} Real (ec53021_3611_1_638 P) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.add (ec53021_3611_1_441 P) ec53021_3611_1_43) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec53021_3611_1_978 P r C i) (Nat.add ec53021_3611_1_566 ec53021_3611_1_798) Bool.false :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (r : OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.Plan P) (C : OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.Setup P) (i : OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.Label P) ↦ ec53021_3611_1_1340 P r C i (ec53021_3611_1_1341 P r C i)

theorem ec53021_3611_1_1429 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (r : OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.Plan P) (C : OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.Setup P) (i : OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.Label P), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec53021_3611_1_978 P r C i) (Nat.add ec53021_3611_1_566 ec53021_3611_1_798) Bool.false :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (r : OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.Plan P) (C : OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.Setup P) (i : OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.Label P) ↦ ec53021_3611_1_1428 P r C i ((OAI.NumberTheory.Transcendence.Arith.Scl.Rules.Scale.lift Bool.false (ec53021_3611_1_634 P) (ec53021_3611_1_434 P) Bool.false (nat_lit 2) (nat_lit 1) (ec53021_3611_1_284 (ec53021_3611_1_434 P) Bool.false (nat_lit 2) (nat_lit 1) (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.Scale.nat (nat_lit 2))) (@Eq.refl.{1} Bool Bool.true)).1 (ec53021_3611_1_759 P))

theorem ec53021_3611_1_1430 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (r : OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.Plan P) (C : OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.Setup P) (i : OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.Label P), @LT.lt.{0} Real Real.instLT ec53021_3611_1_121 (ec53021_3611_1_286 P) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec53021_3611_1_978 P r C i) (Nat.add ec53021_3611_1_539 ec53021_3611_1_586) Bool.true :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (r : OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.Plan P) (C : OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.Setup P) (i : OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.Label P) ↦ ec53021_3611_1_1352 P r C i (ec53021_3611_1_1324 P r C i)

theorem ec53021_3611_1_1431 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (r : OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.Plan P) (C : OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.Setup P) (i : OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.Label P), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec53021_3611_1_978 P r C i) (Nat.mul (Nat.succ (nat_lit 99)) ec53021_3611_1_840) Bool.false :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (r : OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.Plan P) (C : OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.Setup P) (i : OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.Label P) ↦ ec53021_3611_1_988 P r C i ec53021_3611_1_840 Bool.false (nat_lit 99) (ec53021_3611_1_1429 P r C i)

theorem ec53021_3611_1_1432 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (r : OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.Plan P), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec53021_3611_1_900 P r) (Nat.add ec53021_3611_1_876 ec53021_3611_1_904) (Bool.or Bool.false Bool.false) :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (r : OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.Plan P) ↦ ec53021_3611_1_1319 P r (ec53021_3611_1_1357 P r)

theorem ec53021_3611_1_1433 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (r : OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.Plan P), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec53021_3611_1_937 P r) (Nat.add ec53021_3611_1_809 ec53021_3611_1_838) (Bool.or Bool.true Bool.true) :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (r : OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.Plan P) ↦ ec53021_3611_1_1300 P r (ec53021_3611_1_1374 P r)

theorem ec53021_3611_1_1434 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (r : OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.Plan P), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec53021_3611_1_937 P r) ec53021_3611_1_928 Bool.false → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec53021_3611_1_937 P r) (Nat.add ec53021_3611_1_888 ec53021_3611_1_928) (Bool.or Bool.true Bool.false) :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (r : OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.Plan P) ↦ ec53021_3611_1_946 P r ec53021_3611_1_888 ec53021_3611_1_928 Bool.true Bool.false (ec53021_3611_1_1433 P r)

theorem ec53021_3611_1_1438 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (r : OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.Plan P), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec53021_3611_1_937 P r) (Nat.add ec53021_3611_1_859 ec53021_3611_1_882) (Bool.or Bool.false Bool.false) :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (r : OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.Plan P) ↦ ec53021_3611_1_1298 P r (ec53021_3611_1_1390 P r)

theorem ec53021_3611_1_1439 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (r : OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.Plan P) (C : OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.Setup P) (i : OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.Label P), @Eq.{1} Real (ec53021_3611_1_556 P C) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.add (ec53021_3611_1_443 P) (ec53021_3611_1_126 P C)) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec53021_3611_1_978 P r C i) (Nat.add ec53021_3611_1_771 ec53021_3611_1_642) Bool.false :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (r : OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.Plan P) (C : OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.Setup P) (i : OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.Label P) ↦ ec53021_3611_1_1401 P r C i (ec53021_3611_1_1284 P r C i)

theorem ec53021_3611_1_1440 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (r : OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.Plan P) (C : OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.Setup P) (i : OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.Label P), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec53021_3611_1_978 P r C i) (Nat.add ec53021_3611_1_771 ec53021_3611_1_642) Bool.false :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (r : OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.Plan P) (C : OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.Setup P) (i : OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.Label P) ↦ ec53021_3611_1_1439 P r C i ((ec53021_3611_1_501 P C).2.2.2.2.2.2.2.2.2.2.1 (ec53021_3611_1_853 P C))

theorem ec53021_3611_1_1441 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (r : OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.Plan P) (C : OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.Setup P) (i : OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.Label P), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec53021_3611_1_978 P r C i) (Nat.mul (Nat.succ (nat_lit 99)) ec53021_3611_1_839) Bool.false :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (r : OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.Plan P) (C : OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.Setup P) (i : OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.Label P) ↦ ec53021_3611_1_988 P r C i ec53021_3611_1_839 Bool.false (nat_lit 99) (ec53021_3611_1_1440 P r C i)

theorem ec53021_3611_1_1443 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (r : OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.Plan P) (C : OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.Setup P) (i : OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.Label P), @Eq.{1} Real (ec53021_3611_1_441 P) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.add (ec53021_3611_1_385 P) (ec53021_3611_1_32 P)) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec53021_3611_1_978 P r C i) (Nat.add ec53021_3611_1_619 ec53021_3611_1_761) Bool.false :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (r : OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.Plan P) (C : OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.Setup P) (i : OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.Label P) ↦ ec53021_3611_1_1310 P r C i (ec53021_3611_1_1409 P r C i)

theorem ec53021_3611_1_1444 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (r : OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.Plan P) (C : OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.Setup P) (i : OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.Label P), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec53021_3611_1_978 P r C i) (Nat.add ec53021_3611_1_619 ec53021_3611_1_761) Bool.false :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (r : OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.Plan P) (C : OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.Setup P) (i : OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.Label P) ↦ ec53021_3611_1_1443 P r C i ((ec53021_3611_1_402 P).2.2.2.2.2.2.2.2.2.2.1 (ec53021_3611_1_759 P))

theorem ec53021_3611_1_1445 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (r : OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.Plan P) (C : OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.Setup P) (i : OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.Label P), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec53021_3611_1_978 P r C i) (Nat.mul (Nat.succ (nat_lit 99)) ec53021_3611_1_833) Bool.false :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (r : OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.Plan P) (C : OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.Setup P) (i : OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.Label P) ↦ ec53021_3611_1_988 P r C i ec53021_3611_1_833 Bool.false (nat_lit 99) (ec53021_3611_1_1444 P r C i)

theorem ec53021_3611_1_1446 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (r : OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.Plan P) (C : OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.Setup P) (i : OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.Label P), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec53021_3611_1_978 P r C i) ec53021_3611_1_914 Bool.false → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec53021_3611_1_978 P r C i) (Nat.add ec53021_3611_1_834 ec53021_3611_1_914) (Bool.or Bool.false Bool.false) :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (r : OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.Plan P) (C : OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.Setup P) (i : OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.Label P) ↦ ec53021_3611_1_983 P r C i ec53021_3611_1_834 ec53021_3611_1_914 Bool.false Bool.false (ec53021_3611_1_1445 P r C i)

theorem ec53021_3611_1_1447 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (r : OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.Plan P) (C : OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.Setup P) (i : OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.Label P), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec53021_3611_1_978 P r C i) (Nat.add ec53021_3611_1_539 ec53021_3611_1_586) Bool.true :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (r : OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.Plan P) (C : OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.Setup P) (i : OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.Label P) ↦ ec53021_3611_1_1430 P r C i (ec53021_3611_1_1263 P)

theorem ec53021_3611_1_1448 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (r : OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.Plan P) (C : OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.Setup P) (i : OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.Label P), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec53021_3611_1_978 P r C i) (Nat.mul (Nat.succ (nat_lit 4799)) ec53021_3611_1_736) Bool.true :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (r : OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.Plan P) (C : OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.Setup P) (i : OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.Label P) ↦ ec53021_3611_1_988 P r C i ec53021_3611_1_736 Bool.true (nat_lit 4799) (ec53021_3611_1_1447 P r C i)

theorem ec53021_3611_1_1449 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (r : OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.Plan P) (C : OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.Setup P) (i : OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.Label P), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec53021_3611_1_978 P r C i) ec53021_3611_1_754 Bool.true → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec53021_3611_1_978 P r C i) (Nat.add ec53021_3611_1_739 ec53021_3611_1_754) (Bool.or Bool.true Bool.true) :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (r : OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.Plan P) (C : OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.Setup P) (i : OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.Label P) ↦ ec53021_3611_1_983 P r C i ec53021_3611_1_739 ec53021_3611_1_754 Bool.true Bool.true (ec53021_3611_1_1448 P r C i)

theorem ec53021_3611_1_1451 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (r : OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.Plan P), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec53021_3611_1_937 P r) (Nat.add ec53021_3611_1_867 ec53021_3611_1_895) (Bool.or Bool.false Bool.false) :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (r : OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.Plan P) ↦ ec53021_3611_1_1389 P r (ec53021_3611_1_1410 P r)

theorem ec53021_3611_1_1452 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (r : OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.Plan P), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec53021_3611_1_937 P r) ec53021_3611_1_953 Bool.false → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec53021_3611_1_937 P r) (Nat.add ec53021_3611_1_951 ec53021_3611_1_953) (Bool.or Bool.false Bool.false) :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (r : OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.Plan P) ↦ ec53021_3611_1_946 P r ec53021_3611_1_951 ec53021_3611_1_953 Bool.false Bool.false (ec53021_3611_1_1451 P r)

theorem ec53021_3611_1_1457 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (r : OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.Plan P) (C : OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.Setup P) (i : OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.Label P), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec53021_3611_1_978 P r C i) (Nat.add ec53021_3611_1_782 ec53021_3611_1_841) (Bool.or Bool.false Bool.false) :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (r : OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.Plan P) (C : OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.Setup P) (i : OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.Label P) ↦ ec53021_3611_1_1397 P r C i (ec53021_3611_1_1441 P r C i)

theorem ec53021_3611_1_1458 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (r : OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.Plan P), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec53021_3611_1_900 P r) (Nat.add ec53021_3611_1_927 ec53021_3611_1_955) (Bool.or Bool.true Bool.false) :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (r : OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.Plan P) ↦ ec53021_3611_1_1422 P r (ec53021_3611_1_1432 P r)

theorem ec53021_3611_1_1459 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (r : OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.Plan P) (C : OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.Setup P) (i : OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.Label P), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec53021_3611_1_978 P r C i) (Nat.add ec53021_3611_1_847 ec53021_3611_1_842) (Bool.or Bool.false Bool.false) :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (r : OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.Plan P) (C : OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.Setup P) (i : OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.Label P) ↦ ec53021_3611_1_1426 P r C i (ec53021_3611_1_1431 P r C i)

theorem ec53021_3611_1_1461 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (r : OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.Plan P), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec53021_3611_1_937 P r) (Nat.add ec53021_3611_1_888 ec53021_3611_1_928) (Bool.or Bool.true Bool.false) :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (r : OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.Plan P) ↦ ec53021_3611_1_1434 P r (ec53021_3611_1_1438 P r)

theorem ec53021_3611_1_1462 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (r : OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.Plan P), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec53021_3611_1_937 P r) ec53021_3611_1_999 Bool.false → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec53021_3611_1_937 P r) (Nat.add ec53021_3611_1_960 ec53021_3611_1_999) (Bool.or Bool.true Bool.false) :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (r : OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.Plan P) ↦ ec53021_3611_1_946 P r ec53021_3611_1_960 ec53021_3611_1_999 Bool.true Bool.false (ec53021_3611_1_1461 P r)

theorem ec53021_3611_1_1463 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (r : OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.Plan P), @LT.lt.{0} Real Real.instLT (ec53021_3611_1_46 P r) (ec53021_3611_1_342 P) :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (r : OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.Plan P) ↦ ec53021_3611_1_1197 P r (ec53021_3611_1_1458 P r)

theorem ec53021_3611_1_1464 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (r : OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.Plan P), OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.le (ec53021_3611_1_34 P) (ec53021_3611_1_6 P r) → False :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (r : OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.Plan P) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.revLe (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.le (ec53021_3611_1_34 P) (ec53021_3611_1_6 P r)) (ec53021_3611_1_342 P) (ec53021_3611_1_46 P r) (ec53021_3611_1_110 P (ec53021_3611_1_6 P r) (ec53021_3611_1_995 P)) (ec53021_3611_1_1463 P r)

theorem ec53021_3611_1_1465 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (r : OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.Plan P), @LT.lt.{0} Real Real.instLT (ec53021_3611_1_6 P r) (ec53021_3611_1_34 P) :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (r : OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.Plan P) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.notLe (ec53021_3611_1_34 P) (ec53021_3611_1_6 P r) (ec53021_3611_1_1464 P r)

theorem ec53021_3611_1_1466 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (r : OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.Plan P) (C : OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.Setup P) (i : OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.Label P), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec53021_3611_1_978 P r C i) (Nat.add ec53021_3611_1_784 ec53021_3611_1_887) (Bool.or Bool.false Bool.false) :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (r : OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.Plan P) (C : OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.Setup P) (i : OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.Label P) ↦ ec53021_3611_1_1384 P r C i (ec53021_3611_1_1457 P r C i)

theorem ec53021_3611_1_1467 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (r : OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.Plan P) (C : OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.Setup P) (i : OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.Label P), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec53021_3611_1_978 P r C i) (Nat.add ec53021_3611_1_606 ec53021_3611_1_607) Bool.true :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (r : OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.Plan P) (C : OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.Setup P) (i : OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.Label P) ↦ ec53021_3611_1_1412 P r C i (ec53021_3611_1_1465 P r)

theorem ec53021_3611_1_1468 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (r : OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.Plan P) (C : OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.Setup P) (i : OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.Label P), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec53021_3611_1_978 P r C i) (Nat.mul (Nat.succ (nat_lit 99)) ec53021_3611_1_752) Bool.true :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (r : OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.Plan P) (C : OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.Setup P) (i : OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.Label P) ↦ ec53021_3611_1_988 P r C i ec53021_3611_1_752 Bool.true (nat_lit 99) (ec53021_3611_1_1467 P r C i)

theorem ec53021_3611_1_1470 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (r : OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.Plan P) (C : OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.Setup P) (i : OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.Label P), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec53021_3611_1_978 P r C i) (Nat.add ec53021_3611_1_834 ec53021_3611_1_914) (Bool.or Bool.false Bool.false) :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (r : OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.Plan P) (C : OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.Setup P) (i : OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.Label P) ↦ ec53021_3611_1_1446 P r C i (ec53021_3611_1_1459 P r C i)

theorem ec53021_3611_1_1471 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (r : OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.Plan P) (C : OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.Setup P) (i : OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.Label P), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec53021_3611_1_978 P r C i) ec53021_3611_1_923 Bool.false → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec53021_3611_1_978 P r C i) (Nat.add ec53021_3611_1_934 ec53021_3611_1_923) (Bool.or Bool.false Bool.false) :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (r : OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.Plan P) (C : OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.Setup P) (i : OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.Label P) ↦ ec53021_3611_1_983 P r C i ec53021_3611_1_934 ec53021_3611_1_923 Bool.false Bool.false (ec53021_3611_1_1470 P r C i)

theorem ec53021_3611_1_1474 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (r : OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.Plan P) (C : OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.Setup P) (i : OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.Label P), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec53021_3611_1_978 P r C i) (Nat.add ec53021_3611_1_739 ec53021_3611_1_754) (Bool.or Bool.true Bool.true) :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (r : OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.Plan P) (C : OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.Setup P) (i : OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.Label P) ↦ ec53021_3611_1_1449 P r C i (ec53021_3611_1_1468 P r C i)

theorem ec53021_3611_1_1475 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (r : OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.Plan P) (C : OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.Setup P) (i : OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.Label P), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec53021_3611_1_978 P r C i) (Nat.add ec53021_3611_1_860 ec53021_3611_1_854) (Bool.or Bool.false Bool.true) :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (r : OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.Plan P) (C : OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.Setup P) (i : OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.Label P) ↦ ec53021_3611_1_1408 P r C i (ec53021_3611_1_1474 P r C i)

theorem ec53021_3611_1_1476 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (r : OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.Plan P) (C : OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.Setup P) (i : OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.Label P), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec53021_3611_1_978 P r C i) (Nat.add ec53021_3611_1_934 ec53021_3611_1_923) (Bool.or Bool.false Bool.false) :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (r : OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.Plan P) (C : OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.Setup P) (i : OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.Label P) ↦ ec53021_3611_1_1471 P r C i (ec53021_3611_1_1466 P r C i)

theorem ec53021_3611_1_1477 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (r : OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.Plan P) (C : OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.Setup P) (i : OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.Label P), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec53021_3611_1_978 P r C i) ec53021_3611_1_964 Bool.true → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec53021_3611_1_978 P r C i) (Nat.add ec53021_3611_1_966 ec53021_3611_1_964) (Bool.or Bool.false Bool.true) :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (r : OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.Plan P) (C : OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.Setup P) (i : OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.Label P) ↦ ec53021_3611_1_983 P r C i ec53021_3611_1_966 ec53021_3611_1_964 Bool.false Bool.true (ec53021_3611_1_1476 P r C i)

end Plan

/-! ## Assembling on common lists -/

/-! ## Invoking the construction at sufficiently large q -/

end OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport
end
end


