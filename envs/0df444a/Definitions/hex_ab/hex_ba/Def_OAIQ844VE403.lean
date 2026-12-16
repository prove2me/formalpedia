-- Prove2me | Definitions.hex_ab.hex_ba.Def_OAIQ844VE403
-- name    : OAIQ844VE403
-- status  : Definition
-- author  : @dbenbenn
-- created : 2026-12-16T22:19:22.897522+00:00
-- url     : https://prove2.me/theorems/abba22cc-3da7-5049-9aca-a996a4f60e6e
-- title:
--   Definitions bundle OAIQ844VE403 of the split of OpenAI, Vojta's conjecture and strong Bombieri-Lang
-- statement:
--   A definitions bundle of the split of OpenAI's proof of `OAI.NumberTheory.EffectiveVojta.Solvers.solve_correct`, `OAI.NumberTheory.EffectiveVojta.Solvers.prescribed_correct` and `OAI.NumberTheory.EffectiveVojta.Solvers.coverage`, carved from OpenAI's openai/math development (OpenAI, *Vojta's conjecture and strong Bombieri-Lang*, OpenAI Math Release, December 11, 2026, result family 383, [github.com/openai/math](https://github.com/openai/math) at commit 0a7d702, Apache License 2.0) and ported to Lean 4.33.1 and Mathlib 0df444a. The declarations and their proofs are OpenAI's.
--
--   **Contents.** It holds 572 declarations of OpenAI's Lean: 505 definitions, 2 inductive types or structures and 65 theorems. The definitions and types are `OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.Admissible`, `OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.Count`, `OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.FitsLabel`, `OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.Pad.enc`, `OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.SamplingPattern`, `OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.ec27420_2864_1_26`, `OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.ec27420_2864_1_32`, `OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.ec27420_2864_1_37`, `OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.ec27420_2864_1_39`, `OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.ec27420_2864_1_4`, `OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.ec27420_2864_1_52`, `OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.ec27420_2864_1_54`, `OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.ec27420_2864_1_59`, `OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.ec69537_1574_1_102`, `OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.ec69537_1574_1_11`, `OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.ec69537_1574_1_114`, `OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.ec69537_1574_1_116`, `OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.ec69537_1574_1_135`, `OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.ec69537_1574_1_138`, `OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.ec69537_1574_1_14`, `OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.ec69537_1574_1_154`, `OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.ec69537_1574_1_168`, `OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.ec69537_1574_1_17`, `OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.ec69537_1574_1_174`, `OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.ec69537_1574_1_188`, `OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.ec69537_1574_1_193`, `OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.ec69537_1574_1_197`, `OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.ec69537_1574_1_2`, `OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.ec69537_1574_1_20`, `OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.ec69537_1574_1_203`, `OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.ec69537_1574_1_207`, `OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.ec69537_1574_1_208`, `OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.ec69537_1574_1_21`, `OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.ec69537_1574_1_210`, `OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.ec69537_1574_1_213`, `OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.ec69537_1574_1_214`, `OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.ec69537_1574_1_216`, `OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.ec69537_1574_1_218`, `OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.ec69537_1574_1_219`, `OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.ec69537_1574_1_224` and 467 more.
--
--   **Sources.** They come from these modules of lean/OAI/NumberTheory, in whole or in part: [`EffectiveVojta_Jacobian_GluingCorrection`](https://github.com/openai/math/blob/0a7d702ba75db81ba09de7600adeefcd637588c1/lean/OAI/NumberTheory/EffectiveVojta/Jacobian/GluingCorrection.lean), [`EffectiveVojta_Obstruction_HermiteCost`](https://github.com/openai/math/blob/0a7d702ba75db81ba09de7600adeefcd637588c1/lean/OAI/NumberTheory/EffectiveVojta/Obstruction/HermiteCost.lean), [`EffectiveVojta_Obstruction_PaddedPath`](https://github.com/openai/math/blob/0a7d702ba75db81ba09de7600adeefcd637588c1/lean/OAI/NumberTheory/EffectiveVojta/Obstruction/PaddedPath.lean), [`EffectiveVojta_Obstruction_Padding`](https://github.com/openai/math/blob/0a7d702ba75db81ba09de7600adeefcd637588c1/lean/OAI/NumberTheory/EffectiveVojta/Obstruction/Padding.lean), [`EffectiveVojta_Obstruction_SmallMasks`](https://github.com/openai/math/blob/0a7d702ba75db81ba09de7600adeefcd637588c1/lean/OAI/NumberTheory/EffectiveVojta/Obstruction/SmallMasks.lean), [`EffectiveVojta_Obstruction_TransportParameters`](https://github.com/openai/math/blob/0a7d702ba75db81ba09de7600adeefcd637588c1/lean/OAI/NumberTheory/EffectiveVojta/Obstruction/TransportParameters.lean).
--
--   **Imports.** It imports the bundles `OAIQ844VE393`, `OAIQ844VE394` and `OAIQ844VE395` of this split.
--
--   **Imported by** (directly, in this split): the bundles `OAIQ844VE407`, `OAIQ844VE408`, `OAIQ844VE409`, `OAIQ844VE410`, `OAIQ844VE411`, `OAIQ844VE412` and `OAIQ844VE413`.
-- source:
--   OpenAI, Vojta's conjecture and strong Bombieri-Lang, OpenAI Math Release, December 11, 2026, https://github.com/openai/math (result family 383; paper: https://github.com/openai/math/blob/0a7d702ba75db81ba09de7600adeefcd637588c1/preprints/Vojtas-conjecture-and-strong-Bombieri-Lang-December-11-2026/paper.pdf; Apache License 2.0); definitions carved from lean/OAI/NumberTheory at commit 0a7d702

import Lean
import Mathlib.Algebra.BigOperators.Fin
import Mathlib.Algebra.Field.ZMod
import Mathlib.Algebra.Group.Pointwise.Set.Basic
import Mathlib.Algebra.Group.Pointwise.Set.ListOfFn
import Mathlib.Algebra.MvPolynomial.Basic
import Mathlib.Algebra.MvPolynomial.CommRing
import Mathlib.Algebra.MvPolynomial.Division
import Mathlib.Algebra.MvPolynomial.Equiv
import Mathlib.Algebra.MvPolynomial.Eval
import Mathlib.Algebra.MvPolynomial.Monad
import Mathlib.Algebra.Order.Archimedean.Real.Basic
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Algebra.Order.BigOperators.Ring.Finset
import Mathlib.Algebra.Polynomial.FieldDivision
import Mathlib.Algebra.Polynomial.Roots
import Mathlib.Algebra.Polynomial.Taylor
import Mathlib.Algebra.Ring.TransferInstance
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
import Mathlib.Analysis.Normed.Unbundled.RingSeminorm
import Mathlib.Analysis.SpecialFunctions.Log.Base
import Mathlib.Analysis.SpecialFunctions.Log.Basic
import Mathlib.Analysis.VonNeumannAlgebra.Basic
import Mathlib.Combinatorics.SimpleGraph.Paths
import Mathlib.Combinatorics.Young.YoungDiagram
import Mathlib.Data.Finsupp.Weight
import Mathlib.Data.List.Nodup
import Mathlib.Data.Matrix.Basic
import Mathlib.Data.Matrix.ColumnRowPartitioned
import Mathlib.Data.Nat.Squarefree
import Mathlib.Data.Real.Basic
import Mathlib.Data.ZMod.Basic
import Mathlib.Data.ZMod.Units
import Mathlib.FieldTheory.Perfect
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
import Mathlib.RingTheory.MvPolynomial.Basic
import Mathlib.RingTheory.Nilpotent.Basic
import Mathlib.RingTheory.Polynomial.Basic
import Mathlib.RingTheory.WittVector.Identities
import Mathlib.RingTheory.WittVector.Teichmuller
import Mathlib.RingTheory.WittVector.Truncated
import Mathlib.Tactic.DeriveFintype
import Mathlib.Tactic.GCongr
import Mathlib.Topology.Algebra.LinearMapCompletion
import Definitions.hex_67.hex_1c.Def_OAIQ844VE393
import Definitions.hex_d3.hex_30.Def_OAIQ844VE394
import Definitions.hex_cf.hex_d2.Def_OAIQ844VE395

section
-- module Solutions.OAIQ844VE.EffectiveVojta_Jacobian_GluingCorrection
attribute [-instance] _root_.AlgebraicGeometry.AffineSpace.instSmoothOverSchemeInferInstanceOverClass_solutions _root_.AlgebraicGeometry.IsSchemeTheoreticallyDominant.instToImage_solutions _root_.AlgebraicGeometry.Scheme.IdealSheafData.instIsIntegralSubschemeVanishingIdealClosureCarrierCarrierCommRingCatSingletonSet_solutions _root_.AlgebraicGeometry.Scheme.IdealSheafData.instIsReducedSubschemeVanishingIdeal_solutions _root_.AlgebraicGeometry.flat_fromSpecStalk _root_.DualNumber.localRing _root_.OAI.NumberTheory.EffectiveVojta.ManySortedModel.Cost.instModuleR _root_.OAI.NumberTheory.EffectiveVojta.ManySortedModel.instCommRingZ _root_.OAI.NumberTheory.EffectiveVojta.ManySortedModel.instCommSemiringN _root_.OAI.NumberTheory.Transcendence.CDGA.instModuleDeg0CarrierECx _root_.OAI.NumberTheory.Transcendence.Deep.instPreservesLimitsOfShapeArrowLeftFunc_solutions _root_.OAI.NumberTheory.Transcendence.Deep.instPreservesLimitsOfShapeArrowRightFunc_solutions _root_.OAI.NumberTheory.Transcendence.GA.Piece.instCommRingDeg0 _root_.OAI.NumberTheory.Transcendence.GA.Piece.instMulDeg0 _root_.OAI.NumberTheory.Transcendence.GA.Piece.instNatCastDeg0 _root_.OAI.NumberTheory.Transcendence.GA.instModuleDeg0Piece
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

/-!
# Correction of jet discrepancies

After digit substitution, split the discrepancy multipliers by the exponent
of the base slot. Adjust the coefficient at the threshold so that the
low-degree part vanishes at the target. Subtract that part times the
corresponding discrepancy factor. On jets the remainder has the full
prescribed factor by the splitting and the two-scale discrepancy identities.

The energy bounds are independent of the digit parameter `K`.
-/

noncomputable section
namespace OAI.NumberTheory.EffectiveVojta.Jacobian.Gluing

open OAI.NumberTheory.ABC.Witt MvPolynomial Filter

variable {B K H : ℝ}

namespace Augmented

variable (a : Augmented B K H) {p : ℕ} [Fact p.Prime]

/-! ## Digit substitution -/

/-! ## Degree and energy bounds -/

variable (g : Scale B K H)
include g

section
variable {f : WP (Option a.ι) a.s (ZMod p)} (hf : Deg (wt p) (B * lastWeight p a.s) f)
include hf

omit hf g [Fact p.Prime] in
theorem ec73929_4268_1_348 :
    ∀ (B K : Real) (d : Nat) (x : Real) (t : OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 48848) d), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 48848) ec73929_4268_1_132 (ec73929_4268_1_346 B K) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 48848) d) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 48848) d x t) → @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 48848) ec73929_4268_1_132 (ec73929_4268_1_346 B K) d t :=
  fun (B K : Real) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.tail (nat_lit 48848) ec73929_4268_1_132 (ec73929_4268_1_346 B K)

omit hf g [Fact p.Prime] in
theorem ec73929_4268_1_349 :
    ∀ (B K : Real) (d : Nat) (x : Real) (t : OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 48848) d), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 48848) ec73929_4268_1_132 (ec73929_4268_1_346 B K) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 48848) d) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 48848) d x t) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 48848) ec73929_4268_1_132 (ec73929_4268_1_346 B K)) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg x) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.neg ec73929_4268_1_132 d) :=
  fun (B K : Real) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.atomM (nat_lit 48848) ec73929_4268_1_132 (ec73929_4268_1_346 B K)

omit hf g [Fact p.Prime] in
theorem ec73929_4268_1_350 :
    ∀ (B K : Real), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 48848) ec73929_4268_1_132 (ec73929_4268_1_346 B K) ec73929_4268_1_132 (ec73929_4268_1_346 B K) :=
  fun (B K : Real) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.full (nat_lit 48848) ec73929_4268_1_132 (ec73929_4268_1_346 B K)

omit hf g [Fact p.Prime] in
theorem ec73929_4268_1_351 :
    ∀ (B K : Real) (d : Nat) (x : Real) (t : OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 48848) d), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 48848) ec73929_4268_1_132 (ec73929_4268_1_346 B K) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 48848) d) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 48848) d x t) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 48848) ec73929_4268_1_132 (ec73929_4268_1_346 B K)) x (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.pos ec73929_4268_1_132 d) :=
  fun (B K : Real) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.atomP (nat_lit 48848) ec73929_4268_1_132 (ec73929_4268_1_346 B K)

omit hf g [Fact p.Prime] in
theorem ec73929_4268_1_370 :
    ∀ (B K : Real), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 48848) ec73929_4268_1_132 (ec73929_4268_1_346 B K) ec73929_4268_1_125 (ec73929_4268_1_344 B K) :=
  fun (B K : Real) ↦ ec73929_4268_1_348 B K ec73929_4268_1_125 ec73929_4268_1_17 (ec73929_4268_1_344 B K) (ec73929_4268_1_350 B K)

omit hf g [Fact p.Prime] in
theorem ec73929_4268_1_379 :
    ∀ (B K : Real), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 48848) ec73929_4268_1_132 (ec73929_4268_1_346 B K) ec73929_4268_1_122 (ec73929_4268_1_328 B K) :=
  fun (B K : Real) ↦ ec73929_4268_1_348 B K ec73929_4268_1_122 ec73929_4268_1_16 (ec73929_4268_1_328 B K) (ec73929_4268_1_370 B K)

omit hf g [Fact p.Prime] in
theorem ec73929_4268_1_381 :
    ∀ (B K : Real), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 48848) ec73929_4268_1_132 (ec73929_4268_1_346 B K) ec73929_4268_1_115 (ec73929_4268_1_326 B K) :=
  fun (B K : Real) ↦ ec73929_4268_1_348 B K ec73929_4268_1_115 ec73929_4268_1_18 (ec73929_4268_1_326 B K) (ec73929_4268_1_379 B K)

omit hf g [Fact p.Prime] in
theorem ec73929_4268_1_384 :
    ∀ (B K : Real), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 48848) ec73929_4268_1_132 (ec73929_4268_1_346 B K) ec73929_4268_1_106 (ec73929_4268_1_323 B K) :=
  fun (B K : Real) ↦ ec73929_4268_1_348 B K ec73929_4268_1_106 ec73929_4268_1_19 (ec73929_4268_1_323 B K) (ec73929_4268_1_381 B K)

omit hf g [Fact p.Prime] in
theorem ec73929_4268_1_387 :
    ∀ (B K : Real), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 48848) ec73929_4268_1_132 (ec73929_4268_1_346 B K) ec73929_4268_1_96 (ec73929_4268_1_318 B K) :=
  fun (B K : Real) ↦ ec73929_4268_1_348 B K ec73929_4268_1_96 ec73929_4268_1_176 (ec73929_4268_1_318 B K) (ec73929_4268_1_384 B K)

omit hf g [Fact p.Prime] in
theorem ec73929_4268_1_389 :
    ∀ (B K : Real), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 48848) ec73929_4268_1_132 (ec73929_4268_1_346 B K) ec73929_4268_1_89 (ec73929_4268_1_306 B K) :=
  fun (B K : Real) ↦ ec73929_4268_1_348 B K ec73929_4268_1_89 (ec73929_4268_1_12 B) (ec73929_4268_1_306 B K) (ec73929_4268_1_387 B K)

omit hf g [Fact p.Prime] in
theorem ec73929_4268_1_394 :
    ∀ (B K : Real), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 48848) ec73929_4268_1_132 (ec73929_4268_1_346 B K) ec73929_4268_1_82 (ec73929_4268_1_297 B K) :=
  fun (B K : Real) ↦ ec73929_4268_1_348 B K ec73929_4268_1_82 (ec73929_4268_1_108 B) (ec73929_4268_1_297 B K) (ec73929_4268_1_389 B K)

omit hf g [Fact p.Prime] in
theorem ec73929_4268_1_396 :
    ∀ (B K : Real), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 48848) ec73929_4268_1_132 (ec73929_4268_1_346 B K) ec73929_4268_1_65 (ec73929_4268_1_287 B K) :=
  fun (B K : Real) ↦ ec73929_4268_1_348 B K ec73929_4268_1_65 (ec73929_4268_1_136 B K) (ec73929_4268_1_287 B K) (ec73929_4268_1_394 B K)

omit hf g [Fact p.Prime] in
theorem ec73929_4268_1_398 :
    ∀ (B K : Real), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 48848) ec73929_4268_1_132 (ec73929_4268_1_346 B K) ec73929_4268_1_57 (ec73929_4268_1_277 B K) :=
  fun (B K : Real) ↦ ec73929_4268_1_348 B K ec73929_4268_1_57 (ec73929_4268_1_15 K) (ec73929_4268_1_277 B K) (ec73929_4268_1_396 B K)

omit hf g [Fact p.Prime] in
theorem ec73929_4268_1_399 :
    ∀ (B K : Real), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 48848) ec73929_4268_1_132 (ec73929_4268_1_346 B K) ec73929_4268_1_43 (ec73929_4268_1_240 B K) :=
  fun (B K : Real) ↦ ec73929_4268_1_348 B K ec73929_4268_1_43 (ec73929_4268_1_109 B) (ec73929_4268_1_240 B K) (ec73929_4268_1_398 B K)

omit hf g [Fact p.Prime] in
theorem ec73929_4268_1_400 :
    ∀ (B K : Real), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 48848) ec73929_4268_1_132 (ec73929_4268_1_346 B K) ec73929_4268_1_28 ec73929_4268_1_171 :=
  fun (B K : Real) ↦ ec73929_4268_1_348 B K ec73929_4268_1_28 (ec73929_4268_1_134 B K) ec73929_4268_1_171 (ec73929_4268_1_399 B K)

omit hf g [Fact p.Prime] in
theorem ec73929_4268_1_402 :
    ∀ (B K : Real), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 48848) ec73929_4268_1_132 (ec73929_4268_1_346 B K) ec73929_4268_1_9 ec73929_4268_1_66 :=
  fun (B K : Real) ↦ ec73929_4268_1_348 B K ec73929_4268_1_9 ec73929_4268_1_111 ec73929_4268_1_66 (ec73929_4268_1_400 B K)

end

/-! ## Single correction -/

/-! ## Correcting -/

omit g [Fact p.Prime] in
theorem ec73929_6895_1_484 :
    ∀ (B K H : Real) (a : OAI.NumberTheory.EffectiveVojta.Jacobian.Gluing.Augmented B K H) (p : Nat) (ec_h0 : Fact (Nat.Prime p)) {p_1 : @OAI.NumberTheory.ABC.Witt.WP.{0, 0} (@OAI.NumberTheory.EffectiveVojta.Jacobian.Gluing.Augmented.Axis B K H a) (ec73929_6895_1_39 B K H a) (ZMod p) (ec73929_6895_1_59 p ec_h0) → Prop} (h : @Exists.{1} (@OAI.NumberTheory.ABC.Witt.WP.{0, 0} (@OAI.NumberTheory.EffectiveVojta.Jacobian.Gluing.Augmented.Axis B K H a) (ec73929_6895_1_39 B K H a) (ZMod p) (ec73929_6895_1_59 p ec_h0)) fun (x : @OAI.NumberTheory.ABC.Witt.WP.{0, 0} (@OAI.NumberTheory.EffectiveVojta.Jacobian.Gluing.Augmented.Axis B K H a) (ec73929_6895_1_39 B K H a) (ZMod p) (ec73929_6895_1_59 p ec_h0)) ↦ p_1 x), p_1 (@Classical.choose.{1} (@OAI.NumberTheory.ABC.Witt.WP.{0, 0} (@OAI.NumberTheory.EffectiveVojta.Jacobian.Gluing.Augmented.Axis B K H a) (ec73929_6895_1_39 B K H a) (ZMod p) (ec73929_6895_1_59 p ec_h0)) p_1 h) :=
  fun (B K H : Real) (a : OAI.NumberTheory.EffectiveVojta.Jacobian.Gluing.Augmented B K H) (p : Nat) (ec_h0 : Fact (Nat.Prime p)) ↦ @ec73929_6895_1_385 B K H a p ec_h0

omit g [Fact p.Prime] in
theorem ec73929_6895_1_486 :
    ∀ (B K H : Real) (a : OAI.NumberTheory.EffectiveVojta.Jacobian.Gluing.Augmented B K H) (p : Nat) (ec_h0 : Fact (Nat.Prime p)), @AddMonoidHomClass.{0, 0, 0} (@AlgHom.{0, 0, 0} (ZMod p) (@OAI.NumberTheory.ABC.Witt.WP.{0, 0} (@OAI.NumberTheory.EffectiveVojta.Jacobian.Gluing.Augmented.Axis B K H a) (ec73929_6895_1_39 B K H a) (ZMod p) (ec73929_6895_1_35 p)) (ZMod p) (ec73929_6895_1_35 p) (ec73929_6895_1_143 B K H a p) (ec73929_6895_1_55 p) (ec73929_6895_1_166 B K H a p) (ec73929_6895_1_54 p)) (@OAI.NumberTheory.ABC.Witt.WP.{0, 0} (@OAI.NumberTheory.EffectiveVojta.Jacobian.Gluing.Augmented.Axis B K H a) (ec73929_6895_1_39 B K H a) (ZMod p) (ec73929_6895_1_35 p)) (ZMod p) (@AddZeroClass.toAddZero.{0} (@OAI.NumberTheory.ABC.Witt.WP.{0, 0} (@OAI.NumberTheory.EffectiveVojta.Jacobian.Gluing.Augmented.Axis B K H a) (ec73929_6895_1_39 B K H a) (ZMod p) (ec73929_6895_1_35 p)) (@AddMonoid.toAddZeroClass.{0} (@OAI.NumberTheory.ABC.Witt.WP.{0, 0} (@OAI.NumberTheory.EffectiveVojta.Jacobian.Gluing.Augmented.Axis B K H a) (ec73929_6895_1_39 B K H a) (ZMod p) (ec73929_6895_1_35 p)) (@AddCommMonoid.toAddMonoid.{0} (@OAI.NumberTheory.ABC.Witt.WP.{0, 0} (@OAI.NumberTheory.EffectiveVojta.Jacobian.Gluing.Augmented.Axis B K H a) (ec73929_6895_1_39 B K H a) (ZMod p) (ec73929_6895_1_35 p)) (@NonUnitalNonAssocSemiring.toAddCommMonoid.{0} (@OAI.NumberTheory.ABC.Witt.WP.{0, 0} (@OAI.NumberTheory.EffectiveVojta.Jacobian.Gluing.Augmented.Axis B K H a) (ec73929_6895_1_39 B K H a) (ZMod p) (ec73929_6895_1_35 p)) (ec73929_6895_1_185 B K H a p))))) (@AddZeroClass.toAddZero.{0} (ZMod p) (@AddMonoid.toAddZeroClass.{0} (ZMod p) (ec73929_6895_1_11 p (@NonUnitalNonAssocSemiring.toAddCommMonoid.{0} (ZMod p) (ec73929_6895_1_88 p ec_h0))))) (ec73929_6895_1_196 B K H a p) :=
  fun (B K H : Real) (a : OAI.NumberTheory.EffectiveVojta.Jacobian.Gluing.Augmented B K H) (p : Nat) (ec_h0 : Fact (Nat.Prime p)) ↦ ec73929_6895_1_387 B K H a p ec_h0

omit g [Fact p.Prime] in
theorem ec73929_6895_1_492 :
    ∀ (B K H : Real) (a : OAI.NumberTheory.EffectiveVojta.Jacobian.Gluing.Augmented B K H) (p : Nat) (ec_h0 : Fact (Nat.Prime p)), @NonUnitalAlgHomClass.{0, 0, 0, 0} (@AlgHom.{0, 0, 0} (ZMod p) (@OAI.NumberTheory.ABC.Witt.WP.{0, 0} (Option.{0} (@OAI.NumberTheory.EffectiveVojta.Jacobian.Gluing.Augmented.ι B K H a)) (ec73929_6895_1_39 B K H a) (ZMod p) (ec73929_6895_1_59 p ec_h0)) (@OAI.NumberTheory.ABC.Witt.WP.{0, 0} (@OAI.NumberTheory.EffectiveVojta.Jacobian.Gluing.Augmented.Axis B K H a) (ec73929_6895_1_39 B K H a) (ZMod p) (ec73929_6895_1_59 p ec_h0)) (ec73929_6895_1_59 p ec_h0) (ec73929_6895_1_155 B K H a p ec_h0) (ec73929_6895_1_151 B K H a p ec_h0) (ec73929_6895_1_181 B K H a p ec_h0) (ec73929_6895_1_178 B K H a p ec_h0)) (ZMod p) (@OAI.NumberTheory.ABC.Witt.WP.{0, 0} (Option.{0} (@OAI.NumberTheory.EffectiveVojta.Jacobian.Gluing.Augmented.ι B K H a)) (ec73929_6895_1_39 B K H a) (ZMod p) (ec73929_6895_1_59 p ec_h0)) (@OAI.NumberTheory.ABC.Witt.WP.{0, 0} (@OAI.NumberTheory.EffectiveVojta.Jacobian.Gluing.Augmented.Axis B K H a) (ec73929_6895_1_39 B K H a) (ZMod p) (ec73929_6895_1_59 p ec_h0)) (@Semiring.toMonoid.{0} (ZMod p) (@CommSemiring.toSemiring.{0} (ZMod p) (ec73929_6895_1_59 p ec_h0))) (@NonAssocSemiring.toNonUnitalNonAssocSemiring.{0} (@OAI.NumberTheory.ABC.Witt.WP.{0, 0} (Option.{0} (@OAI.NumberTheory.EffectiveVojta.Jacobian.Gluing.Augmented.ι B K H a)) (ec73929_6895_1_39 B K H a) (ZMod p) (ec73929_6895_1_59 p ec_h0)) (@Semiring.toNonAssocSemiring.{0} (@OAI.NumberTheory.ABC.Witt.WP.{0, 0} (Option.{0} (@OAI.NumberTheory.EffectiveVojta.Jacobian.Gluing.Augmented.ι B K H a)) (ec73929_6895_1_39 B K H a) (ZMod p) (ec73929_6895_1_59 p ec_h0)) (ec73929_6895_1_155 B K H a p ec_h0))) (@NonAssocSemiring.toNonUnitalNonAssocSemiring.{0} (@OAI.NumberTheory.ABC.Witt.WP.{0, 0} (@OAI.NumberTheory.EffectiveVojta.Jacobian.Gluing.Augmented.Axis B K H a) (ec73929_6895_1_39 B K H a) (ZMod p) (ec73929_6895_1_59 p ec_h0)) (@Semiring.toNonAssocSemiring.{0} (@OAI.NumberTheory.ABC.Witt.WP.{0, 0} (@OAI.NumberTheory.EffectiveVojta.Jacobian.Gluing.Augmented.Axis B K H a) (ec73929_6895_1_39 B K H a) (ZMod p) (ec73929_6895_1_59 p ec_h0)) (ec73929_6895_1_151 B K H a p ec_h0))) (@Module.toDistribMulAction.{0, 0} (ZMod p) (@OAI.NumberTheory.ABC.Witt.WP.{0, 0} (Option.{0} (@OAI.NumberTheory.EffectiveVojta.Jacobian.Gluing.Augmented.ι B K H a)) (ec73929_6895_1_39 B K H a) (ZMod p) (ec73929_6895_1_59 p ec_h0)) (@CommSemiring.toSemiring.{0} (ZMod p) (ec73929_6895_1_59 p ec_h0)) (@Semiring.toAddCommMonoid.{0} (@OAI.NumberTheory.ABC.Witt.WP.{0, 0} (Option.{0} (@OAI.NumberTheory.EffectiveVojta.Jacobian.Gluing.Augmented.ι B K H a)) (ec73929_6895_1_39 B K H a) (ZMod p) (ec73929_6895_1_59 p ec_h0)) (ec73929_6895_1_155 B K H a p ec_h0)) (@Algebra.toModule.{0, 0} (ZMod p) (@OAI.NumberTheory.ABC.Witt.WP.{0, 0} (Option.{0} (@OAI.NumberTheory.EffectiveVojta.Jacobian.Gluing.Augmented.ι B K H a)) (ec73929_6895_1_39 B K H a) (ZMod p) (ec73929_6895_1_59 p ec_h0)) (ec73929_6895_1_59 p ec_h0) (ec73929_6895_1_155 B K H a p ec_h0) (ec73929_6895_1_181 B K H a p ec_h0))) (@Module.toDistribMulAction.{0, 0} (ZMod p) (@OAI.NumberTheory.ABC.Witt.WP.{0, 0} (@OAI.NumberTheory.EffectiveVojta.Jacobian.Gluing.Augmented.Axis B K H a) (ec73929_6895_1_39 B K H a) (ZMod p) (ec73929_6895_1_59 p ec_h0)) (@CommSemiring.toSemiring.{0} (ZMod p) (ec73929_6895_1_59 p ec_h0)) (@Semiring.toAddCommMonoid.{0} (@OAI.NumberTheory.ABC.Witt.WP.{0, 0} (@OAI.NumberTheory.EffectiveVojta.Jacobian.Gluing.Augmented.Axis B K H a) (ec73929_6895_1_39 B K H a) (ZMod p) (ec73929_6895_1_59 p ec_h0)) (ec73929_6895_1_151 B K H a p ec_h0)) (@Algebra.toModule.{0, 0} (ZMod p) (@OAI.NumberTheory.ABC.Witt.WP.{0, 0} (@OAI.NumberTheory.EffectiveVojta.Jacobian.Gluing.Augmented.Axis B K H a) (ec73929_6895_1_39 B K H a) (ZMod p) (ec73929_6895_1_59 p ec_h0)) (ec73929_6895_1_59 p ec_h0) (ec73929_6895_1_151 B K H a p ec_h0) (ec73929_6895_1_178 B K H a p ec_h0))) (ec73929_6895_1_210 B K H a p ec_h0) :=
  fun (B K H : Real) (a : OAI.NumberTheory.EffectiveVojta.Jacobian.Gluing.Augmented B K H) (p : Nat) (ec_h0 : Fact (Nat.Prime p)) ↦ ec73929_6895_1_406 B K H a p ec_h0

omit g [Fact p.Prime] in
theorem ec73929_6895_1_496 :
    ∀ (B K H : Real) (a : OAI.NumberTheory.EffectiveVojta.Jacobian.Gluing.Augmented B K H) (p : Nat) (ec_h0 : Fact (Nat.Prime p)) {p_1 : @OAI.NumberTheory.ABC.Witt.WP.{0, 0} (@OAI.NumberTheory.EffectiveVojta.Jacobian.Gluing.Augmented.Axis B K H a) (ec73929_6895_1_39 B K H a) (ZMod p) (ec73929_6895_1_59 p ec_h0) → Prop} (w : @OAI.NumberTheory.ABC.Witt.WP.{0, 0} (@OAI.NumberTheory.EffectiveVojta.Jacobian.Gluing.Augmented.Axis B K H a) (ec73929_6895_1_39 B K H a) (ZMod p) (ec73929_6895_1_59 p ec_h0)), p_1 w → @Exists.{1} (@OAI.NumberTheory.ABC.Witt.WP.{0, 0} (@OAI.NumberTheory.EffectiveVojta.Jacobian.Gluing.Augmented.Axis B K H a) (ec73929_6895_1_39 B K H a) (ZMod p) (ec73929_6895_1_59 p ec_h0)) p_1 :=
  fun (B K H : Real) (a : OAI.NumberTheory.EffectiveVojta.Jacobian.Gluing.Augmented B K H) (p : Nat) (ec_h0 : Fact (Nat.Prime p)) ↦ @ec73929_6895_1_365 B K H a p ec_h0

omit g [Fact p.Prime] in
theorem ec73929_6895_1_503 :
    ∀ (B K H : Real) (a : OAI.NumberTheory.EffectiveVojta.Jacobian.Gluing.Augmented B K H) (p : Nat) (ec_h0 : Fact (Nat.Prime p)) (I : Type) {p_1 : (I → @OAI.NumberTheory.ABC.Witt.WP.{0, 0} (Option.{0} (@OAI.NumberTheory.EffectiveVojta.Jacobian.Gluing.Augmented.ι B K H a)) (ec73929_6895_1_247 B K H a) (ZMod p) (ec73929_6895_1_235 p ec_h0)) → Prop} {motive : @Exists.{1} (I → @OAI.NumberTheory.ABC.Witt.WP.{0, 0} (Option.{0} (@OAI.NumberTheory.EffectiveVojta.Jacobian.Gluing.Augmented.ι B K H a)) (ec73929_6895_1_247 B K H a) (ZMod p) (ec73929_6895_1_235 p ec_h0)) p_1 → Prop} (t : @Exists.{1} (I → @OAI.NumberTheory.ABC.Witt.WP.{0, 0} (Option.{0} (@OAI.NumberTheory.EffectiveVojta.Jacobian.Gluing.Augmented.ι B K H a)) (ec73929_6895_1_247 B K H a) (ZMod p) (ec73929_6895_1_235 p ec_h0)) p_1), (∀ (w : I → @OAI.NumberTheory.ABC.Witt.WP.{0, 0} (Option.{0} (@OAI.NumberTheory.EffectiveVojta.Jacobian.Gluing.Augmented.ι B K H a)) (ec73929_6895_1_247 B K H a) (ZMod p) (ec73929_6895_1_235 p ec_h0)) (h : p_1 w), motive (@Exists.intro.{1} (I → @OAI.NumberTheory.ABC.Witt.WP.{0, 0} (Option.{0} (@OAI.NumberTheory.EffectiveVojta.Jacobian.Gluing.Augmented.ι B K H a)) (ec73929_6895_1_247 B K H a) (ZMod p) (ec73929_6895_1_235 p ec_h0)) p_1 w h)) → motive t :=
  fun (B K H : Real) (a : OAI.NumberTheory.EffectiveVojta.Jacobian.Gluing.Augmented B K H) (p : Nat) (ec_h0 : Fact (Nat.Prime p)) (I : Type) ↦ @ec73929_6895_1_410 B K H a p ec_h0 I

omit g [Fact p.Prime] in
theorem ec73929_6895_1_539 :
    ∀ (B K H : Real) (a : OAI.NumberTheory.EffectiveVojta.Jacobian.Gluing.Augmented B K H) (p : Nat) {D E : Real} {f : @OAI.NumberTheory.ABC.Witt.WP.{0, 0} (@OAI.NumberTheory.EffectiveVojta.Jacobian.Gluing.Augmented.Axis B K H a) (ec73929_6895_1_39 B K H a) (ZMod p) (@CommRing.toCommSemiring.{0} (ZMod p) (ZMod.commRing p))}, @OAI.NumberTheory.EffectiveVojta.Jacobian.Gluing.DegreeEnergyBounds (ec73929_6895_1_39 B K H a) p (@OAI.NumberTheory.EffectiveVojta.Jacobian.Gluing.Augmented.Axis B K H a) D E f → @OAI.NumberTheory.ABC.Witt.Deg.{0, 0} (Prod.{0, 0} (@OAI.NumberTheory.EffectiveVojta.Jacobian.Gluing.Augmented.Axis B K H a) (Fin (ec73929_6895_1_39 B K H a))) (ZMod p) (@CommRing.toCommSemiring.{0} (ZMod p) (ZMod.commRing p)) (@OAI.NumberTheory.ABC.Witt.energy.{0} (ec73929_6895_1_39 B K H a) (@OAI.NumberTheory.EffectiveVojta.Jacobian.Gluing.Augmented.Axis B K H a) p) (@HMul.hMul.{0, 0, 0} Real Real Real (@instHMul.{0} Real Real.instMul) E (@Nat.cast.{0} Real Real.instNatCast (OAI.NumberTheory.EffectiveVojta.Jacobian.Gluing.lastWeight p (ec73929_6895_1_39 B K H a)))) f :=
  fun (B K H : Real) (a : OAI.NumberTheory.EffectiveVojta.Jacobian.Gluing.Augmented B K H) (p : Nat) ↦ @ec73929_6895_1_453 B K H a p

omit g [Fact p.Prime] in
theorem ec73929_6895_1_545 :
    ∀ (B K H : Real) (a : OAI.NumberTheory.EffectiveVojta.Jacobian.Gluing.Augmented B K H) (p : Nat) {D E D' E' : Real} {f : @OAI.NumberTheory.ABC.Witt.WP.{0, 0} (@OAI.NumberTheory.EffectiveVojta.Jacobian.Gluing.Augmented.Axis B K H a) (ec73929_6895_1_39 B K H a) (ZMod p) (@CommRing.toCommSemiring.{0} (ZMod p) (ZMod.commRing p))}, @OAI.NumberTheory.EffectiveVojta.Jacobian.Gluing.DegreeEnergyBounds (ec73929_6895_1_39 B K H a) p (@OAI.NumberTheory.EffectiveVojta.Jacobian.Gluing.Augmented.Axis B K H a) D E f → @LE.le.{0} Real Real.instLE D D' → @LE.le.{0} Real Real.instLE E E' → @OAI.NumberTheory.EffectiveVojta.Jacobian.Gluing.DegreeEnergyBounds (ec73929_6895_1_39 B K H a) p (@OAI.NumberTheory.EffectiveVojta.Jacobian.Gluing.Augmented.Axis B K H a) D' E' f :=
  fun (B K H : Real) (a : OAI.NumberTheory.EffectiveVojta.Jacobian.Gluing.Augmented B K H) (p : Nat) ↦ @ec73929_6895_1_445 B K H a p

omit g [Fact p.Prime] in
theorem ec73929_6895_1_549 :
    ∀ (B K H : Real) (a : OAI.NumberTheory.EffectiveVojta.Jacobian.Gluing.Augmented B K H) (p : Nat) {D E : Real} {f : @OAI.NumberTheory.ABC.Witt.WP.{0, 0} (@OAI.NumberTheory.EffectiveVojta.Jacobian.Gluing.Augmented.Axis B K H a) (ec73929_6895_1_39 B K H a) (ZMod p) (@CommRing.toCommSemiring.{0} (ZMod p) (ZMod.commRing p))}, @OAI.NumberTheory.EffectiveVojta.Jacobian.Gluing.DegreeEnergyBounds (ec73929_6895_1_39 B K H a) p (@OAI.NumberTheory.EffectiveVojta.Jacobian.Gluing.Augmented.Axis B K H a) D E f → @OAI.NumberTheory.ABC.Witt.Deg.{0, 0} (Prod.{0, 0} (@OAI.NumberTheory.EffectiveVojta.Jacobian.Gluing.Augmented.Axis B K H a) (Fin (ec73929_6895_1_39 B K H a))) (ZMod p) (@CommRing.toCommSemiring.{0} (ZMod p) (ZMod.commRing p)) (@OAI.NumberTheory.ABC.Witt.wt.{0} (ec73929_6895_1_39 B K H a) (@OAI.NumberTheory.EffectiveVojta.Jacobian.Gluing.Augmented.Axis B K H a) p) (@HMul.hMul.{0, 0, 0} Real Real Real (@instHMul.{0} Real Real.instMul) D (@Nat.cast.{0} Real Real.instNatCast (OAI.NumberTheory.EffectiveVojta.Jacobian.Gluing.lastWeight p (ec73929_6895_1_39 B K H a)))) f :=
  fun (B K H : Real) (a : OAI.NumberTheory.EffectiveVojta.Jacobian.Gluing.Augmented B K H) (p : Nat) ↦ @ec73929_6895_1_446 B K H a p

omit g [Fact p.Prime] in
theorem ec73929_6895_1_550 :
    ∀ (B K H : Real) (a : OAI.NumberTheory.EffectiveVojta.Jacobian.Gluing.Augmented B K H) (p : Nat) {a₁ a₂ : @OAI.NumberTheory.ABC.Witt.WP.{0, 0} (@OAI.NumberTheory.EffectiveVojta.Jacobian.Gluing.Augmented.Axis B K H a) (ec73929_6895_1_39 B K H a) (ZMod p) (ec73929_6895_1_35 p)} (f : @OAI.NumberTheory.ABC.Witt.WP.{0, 0} (@OAI.NumberTheory.EffectiveVojta.Jacobian.Gluing.Augmented.Axis B K H a) (ec73929_6895_1_39 B K H a) (ZMod p) (ec73929_6895_1_35 p) → Prop), @Eq.{1} (@OAI.NumberTheory.ABC.Witt.WP.{0, 0} (@OAI.NumberTheory.EffectiveVojta.Jacobian.Gluing.Augmented.Axis B K H a) (ec73929_6895_1_39 B K H a) (ZMod p) (ec73929_6895_1_35 p)) a₁ a₂ → @Eq.{1} Prop (f a₁) (f a₂) :=
  fun (B K H : Real) (a : OAI.NumberTheory.EffectiveVojta.Jacobian.Gluing.Augmented B K H) (p : Nat) ↦ @ec73929_6895_1_457 B K H a p

omit g [Fact p.Prime] in
theorem ec73929_6895_1_553 :
    ∀ (B K H : Real) (a : OAI.NumberTheory.EffectiveVojta.Jacobian.Gluing.Augmented B K H) (p : Nat) {D E : Real} {α : Type} (inst : Fintype.{0} α) {F : α → @OAI.NumberTheory.ABC.Witt.WP.{0, 0} (@OAI.NumberTheory.EffectiveVojta.Jacobian.Gluing.Augmented.Axis B K H a) (ec73929_6895_1_39 B K H a) (ZMod p) (@CommRing.toCommSemiring.{0} (ZMod p) (ZMod.commRing p))}, (∀ (i : α), @OAI.NumberTheory.EffectiveVojta.Jacobian.Gluing.DegreeEnergyBounds (ec73929_6895_1_39 B K H a) p (@OAI.NumberTheory.EffectiveVojta.Jacobian.Gluing.Augmented.Axis B K H a) D E (F i)) → @OAI.NumberTheory.EffectiveVojta.Jacobian.Gluing.DegreeEnergyBounds (ec73929_6895_1_39 B K H a) p (@OAI.NumberTheory.EffectiveVojta.Jacobian.Gluing.Augmented.Axis B K H a) D E (@Finset.sum.{0, 0} α (@OAI.NumberTheory.ABC.Witt.WP.{0, 0} (@OAI.NumberTheory.EffectiveVojta.Jacobian.Gluing.Augmented.Axis B K H a) (ec73929_6895_1_39 B K H a) (ZMod p) (@CommRing.toCommSemiring.{0} (ZMod p) (ZMod.commRing p))) (@AddMonoidAlgebra.instAddCommMonoid.{0, 0} (ZMod p) (@Finsupp.{0, 0} (Prod.{0, 0} (@OAI.NumberTheory.EffectiveVojta.Jacobian.Gluing.Augmented.Axis B K H a) (Fin (ec73929_6895_1_39 B K H a))) Nat (@MulZeroClass.toZero.{0} Nat Nat.instMulZeroClass)) (@CommSemiring.toSemiring.{0} (ZMod p) (@CommRing.toCommSemiring.{0} (ZMod p) (ZMod.commRing p)))) (@Finset.univ.{0} α inst) fun (i : α) ↦ F i) :=
  fun (B K H : Real) (a : OAI.NumberTheory.EffectiveVojta.Jacobian.Gluing.Augmented B K H) (p : Nat) ↦ @ec73929_6895_1_454 B K H a p

omit g [Fact p.Prime] in
theorem ec73929_6895_1_556 :
    ∀ (B K H : Real) (a : OAI.NumberTheory.EffectiveVojta.Jacobian.Gluing.Augmented B K H) (p : Nat) (ec_h0 : Fact (Nat.Prime p)) {a₁ a₂ : @OAI.NumberTheory.ABC.Witt.WP.{0, 0} (@OAI.NumberTheory.EffectiveVojta.Jacobian.Gluing.Augmented.Axis B K H a) (ec73929_6895_1_39 B K H a) (ZMod p) (ec73929_6895_1_59 p ec_h0)} (f : @OAI.NumberTheory.ABC.Witt.WP.{0, 0} (@OAI.NumberTheory.EffectiveVojta.Jacobian.Gluing.Augmented.Axis B K H a) (ec73929_6895_1_39 B K H a) (ZMod p) (ec73929_6895_1_59 p ec_h0) → Prop), @Eq.{1} (@OAI.NumberTheory.ABC.Witt.WP.{0, 0} (@OAI.NumberTheory.EffectiveVojta.Jacobian.Gluing.Augmented.Axis B K H a) (ec73929_6895_1_39 B K H a) (ZMod p) (ec73929_6895_1_59 p ec_h0)) a₁ a₂ → @Eq.{1} Prop (f a₁) (f a₂) :=
  fun (B K H : Real) (a : OAI.NumberTheory.EffectiveVojta.Jacobian.Gluing.Augmented B K H) (p : Nat) (ec_h0 : Fact (Nat.Prime p)) ↦ @ec73929_6895_1_469 B K H a p ec_h0

omit g [Fact p.Prime] in
theorem ec73929_6895_1_565 :
    ∀ (B K H : Real) (a : OAI.NumberTheory.EffectiveVojta.Jacobian.Gluing.Augmented B K H) (p : Nat) (ec_h0 : Fact (Nat.Prime p)), @NonUnitalAlgHomClass.{0, 0, 0, 0} (@AlgHom.{0, 0, 0} (ZMod p) (@OAI.NumberTheory.ABC.Witt.WP.{0, 0} (Option.{0} (@OAI.NumberTheory.EffectiveVojta.Jacobian.Gluing.Augmented.ι B K H a)) (ec73929_6895_1_39 B K H a) (ZMod p) (ec73929_6895_1_59 p ec_h0)) (@OAI.NumberTheory.ABC.Witt.WP.{0, 0} (@OAI.NumberTheory.EffectiveVojta.Jacobian.Gluing.Augmented.Axis B K H a) (ec73929_6895_1_39 B K H a) (ZMod p) (ec73929_6895_1_59 p ec_h0)) (ec73929_6895_1_59 p ec_h0) (ec73929_6895_1_155 B K H a p ec_h0) (ec73929_6895_1_151 B K H a p ec_h0) (ec73929_6895_1_181 B K H a p ec_h0) (ec73929_6895_1_178 B K H a p ec_h0)) (ZMod p) (@OAI.NumberTheory.ABC.Witt.WP.{0, 0} (Option.{0} (@OAI.NumberTheory.EffectiveVojta.Jacobian.Gluing.Augmented.ι B K H a)) (ec73929_6895_1_39 B K H a) (ZMod p) (ec73929_6895_1_59 p ec_h0)) (@OAI.NumberTheory.ABC.Witt.WP.{0, 0} (@OAI.NumberTheory.EffectiveVojta.Jacobian.Gluing.Augmented.Axis B K H a) (ec73929_6895_1_39 B K H a) (ZMod p) (ec73929_6895_1_59 p ec_h0)) (@Semiring.toMonoid.{0} (ZMod p) (@CommSemiring.toSemiring.{0} (ZMod p) (ec73929_6895_1_59 p ec_h0))) (@NonAssocSemiring.toNonUnitalNonAssocSemiring.{0} (@OAI.NumberTheory.ABC.Witt.WP.{0, 0} (Option.{0} (@OAI.NumberTheory.EffectiveVojta.Jacobian.Gluing.Augmented.ι B K H a)) (ec73929_6895_1_39 B K H a) (ZMod p) (ec73929_6895_1_59 p ec_h0)) (@Semiring.toNonAssocSemiring.{0} (@OAI.NumberTheory.ABC.Witt.WP.{0, 0} (Option.{0} (@OAI.NumberTheory.EffectiveVojta.Jacobian.Gluing.Augmented.ι B K H a)) (ec73929_6895_1_39 B K H a) (ZMod p) (ec73929_6895_1_59 p ec_h0)) (ec73929_6895_1_155 B K H a p ec_h0))) (@NonAssocSemiring.toNonUnitalNonAssocSemiring.{0} (@OAI.NumberTheory.ABC.Witt.WP.{0, 0} (@OAI.NumberTheory.EffectiveVojta.Jacobian.Gluing.Augmented.Axis B K H a) (ec73929_6895_1_39 B K H a) (ZMod p) (ec73929_6895_1_59 p ec_h0)) (@Semiring.toNonAssocSemiring.{0} (@OAI.NumberTheory.ABC.Witt.WP.{0, 0} (@OAI.NumberTheory.EffectiveVojta.Jacobian.Gluing.Augmented.Axis B K H a) (ec73929_6895_1_39 B K H a) (ZMod p) (ec73929_6895_1_59 p ec_h0)) (ec73929_6895_1_151 B K H a p ec_h0))) (@Module.toDistribMulAction.{0, 0} (ZMod p) (@OAI.NumberTheory.ABC.Witt.WP.{0, 0} (Option.{0} (@OAI.NumberTheory.EffectiveVojta.Jacobian.Gluing.Augmented.ι B K H a)) (ec73929_6895_1_39 B K H a) (ZMod p) (ec73929_6895_1_59 p ec_h0)) (@CommSemiring.toSemiring.{0} (ZMod p) (ec73929_6895_1_59 p ec_h0)) (@Semiring.toAddCommMonoid.{0} (@OAI.NumberTheory.ABC.Witt.WP.{0, 0} (Option.{0} (@OAI.NumberTheory.EffectiveVojta.Jacobian.Gluing.Augmented.ι B K H a)) (ec73929_6895_1_39 B K H a) (ZMod p) (ec73929_6895_1_59 p ec_h0)) (ec73929_6895_1_155 B K H a p ec_h0)) (@Algebra.toModule.{0, 0} (ZMod p) (@OAI.NumberTheory.ABC.Witt.WP.{0, 0} (Option.{0} (@OAI.NumberTheory.EffectiveVojta.Jacobian.Gluing.Augmented.ι B K H a)) (ec73929_6895_1_39 B K H a) (ZMod p) (ec73929_6895_1_59 p ec_h0)) (ec73929_6895_1_59 p ec_h0) (ec73929_6895_1_155 B K H a p ec_h0) (ec73929_6895_1_181 B K H a p ec_h0))) (@Module.toDistribMulAction.{0, 0} (ZMod p) (@OAI.NumberTheory.ABC.Witt.WP.{0, 0} (@OAI.NumberTheory.EffectiveVojta.Jacobian.Gluing.Augmented.Axis B K H a) (ec73929_6895_1_39 B K H a) (ZMod p) (ec73929_6895_1_59 p ec_h0)) (@CommSemiring.toSemiring.{0} (ZMod p) (ec73929_6895_1_59 p ec_h0)) (@Semiring.toAddCommMonoid.{0} (@OAI.NumberTheory.ABC.Witt.WP.{0, 0} (@OAI.NumberTheory.EffectiveVojta.Jacobian.Gluing.Augmented.Axis B K H a) (ec73929_6895_1_39 B K H a) (ZMod p) (ec73929_6895_1_59 p ec_h0)) (ec73929_6895_1_151 B K H a p ec_h0)) (@Algebra.toModule.{0, 0} (ZMod p) (@OAI.NumberTheory.ABC.Witt.WP.{0, 0} (@OAI.NumberTheory.EffectiveVojta.Jacobian.Gluing.Augmented.Axis B K H a) (ec73929_6895_1_39 B K H a) (ZMod p) (ec73929_6895_1_59 p ec_h0)) (ec73929_6895_1_59 p ec_h0) (ec73929_6895_1_151 B K H a p ec_h0) (ec73929_6895_1_178 B K H a p ec_h0))) (ec73929_6895_1_210 B K H a p ec_h0) :=
  fun (B K H : Real) (a : OAI.NumberTheory.EffectiveVojta.Jacobian.Gluing.Augmented B K H) (p : Nat) (ec_h0 : Fact (Nat.Prime p)) ↦ ec73929_6895_1_492 B K H a p ec_h0

omit g [Fact p.Prime] in
theorem ec73929_6895_1_567 :
    ∀ (B K H : Real) (a : OAI.NumberTheory.EffectiveVojta.Jacobian.Gluing.Augmented B K H) (p : Nat) (ec_h0 : Fact (Nat.Prime p)), @AddMonoidHomClass.{0, 0, 0} (@AlgHom.{0, 0, 0} (ZMod p) (@OAI.NumberTheory.ABC.Witt.WP.{0, 0} (@OAI.NumberTheory.EffectiveVojta.Jacobian.Gluing.Augmented.Axis B K H a) (ec73929_6895_1_39 B K H a) (ZMod p) (ec73929_6895_1_35 p)) (ZMod p) (ec73929_6895_1_35 p) (ec73929_6895_1_143 B K H a p) (ec73929_6895_1_55 p) (ec73929_6895_1_166 B K H a p) (ec73929_6895_1_54 p)) (@OAI.NumberTheory.ABC.Witt.WP.{0, 0} (@OAI.NumberTheory.EffectiveVojta.Jacobian.Gluing.Augmented.Axis B K H a) (ec73929_6895_1_39 B K H a) (ZMod p) (ec73929_6895_1_35 p)) (ZMod p) (@AddZeroClass.toAddZero.{0} (@OAI.NumberTheory.ABC.Witt.WP.{0, 0} (@OAI.NumberTheory.EffectiveVojta.Jacobian.Gluing.Augmented.Axis B K H a) (ec73929_6895_1_39 B K H a) (ZMod p) (ec73929_6895_1_35 p)) (@AddMonoid.toAddZeroClass.{0} (@OAI.NumberTheory.ABC.Witt.WP.{0, 0} (@OAI.NumberTheory.EffectiveVojta.Jacobian.Gluing.Augmented.Axis B K H a) (ec73929_6895_1_39 B K H a) (ZMod p) (ec73929_6895_1_35 p)) (@AddCommMonoid.toAddMonoid.{0} (@OAI.NumberTheory.ABC.Witt.WP.{0, 0} (@OAI.NumberTheory.EffectiveVojta.Jacobian.Gluing.Augmented.Axis B K H a) (ec73929_6895_1_39 B K H a) (ZMod p) (ec73929_6895_1_35 p)) (@NonUnitalNonAssocSemiring.toAddCommMonoid.{0} (@OAI.NumberTheory.ABC.Witt.WP.{0, 0} (@OAI.NumberTheory.EffectiveVojta.Jacobian.Gluing.Augmented.Axis B K H a) (ec73929_6895_1_39 B K H a) (ZMod p) (ec73929_6895_1_35 p)) (ec73929_6895_1_185 B K H a p))))) (@AddZeroClass.toAddZero.{0} (ZMod p) (@AddMonoid.toAddZeroClass.{0} (ZMod p) (ec73929_6895_1_11 p (@NonUnitalNonAssocSemiring.toAddCommMonoid.{0} (ZMod p) (ec73929_6895_1_88 p ec_h0))))) (ec73929_6895_1_196 B K H a p) :=
  fun (B K H : Real) (a : OAI.NumberTheory.EffectiveVojta.Jacobian.Gluing.Augmented B K H) (p : Nat) (ec_h0 : Fact (Nat.Prime p)) ↦ ec73929_6895_1_486 B K H a p ec_h0

omit g [Fact p.Prime] in
theorem ec73929_6895_1_583 :
    ∀ (B K H : Real) (a : OAI.NumberTheory.EffectiveVojta.Jacobian.Gluing.Augmented B K H) (p : Nat) (ec_h0 : Fact (Nat.Prime p)) {p_1 : @OAI.NumberTheory.ABC.Witt.WP.{0, 0} (@OAI.NumberTheory.EffectiveVojta.Jacobian.Gluing.Augmented.Axis B K H a) (ec73929_6895_1_39 B K H a) (ZMod p) (ec73929_6895_1_59 p ec_h0) → Prop} (w : @OAI.NumberTheory.ABC.Witt.WP.{0, 0} (@OAI.NumberTheory.EffectiveVojta.Jacobian.Gluing.Augmented.Axis B K H a) (ec73929_6895_1_39 B K H a) (ZMod p) (ec73929_6895_1_59 p ec_h0)), p_1 w → @Exists.{1} (@OAI.NumberTheory.ABC.Witt.WP.{0, 0} (@OAI.NumberTheory.EffectiveVojta.Jacobian.Gluing.Augmented.Axis B K H a) (ec73929_6895_1_39 B K H a) (ZMod p) (ec73929_6895_1_59 p ec_h0)) p_1 :=
  fun (B K H : Real) (a : OAI.NumberTheory.EffectiveVojta.Jacobian.Gluing.Augmented B K H) (p : Nat) (ec_h0 : Fact (Nat.Prime p)) ↦ @ec73929_6895_1_496 B K H a p ec_h0

omit g [Fact p.Prime] in
theorem ec73929_6895_1_594 :
    ∀ (B K H : Real) (a : OAI.NumberTheory.EffectiveVojta.Jacobian.Gluing.Augmented B K H) (p : Nat) (ec_h0 : Fact (Nat.Prime p)) {p_1 : @OAI.NumberTheory.ABC.Witt.WP.{0, 0} (@OAI.NumberTheory.EffectiveVojta.Jacobian.Gluing.Augmented.Axis B K H a) (ec73929_6895_1_39 B K H a) (ZMod p) (ec73929_6895_1_59 p ec_h0) → Prop} (h : @Exists.{1} (@OAI.NumberTheory.ABC.Witt.WP.{0, 0} (@OAI.NumberTheory.EffectiveVojta.Jacobian.Gluing.Augmented.Axis B K H a) (ec73929_6895_1_39 B K H a) (ZMod p) (ec73929_6895_1_59 p ec_h0)) fun (x : @OAI.NumberTheory.ABC.Witt.WP.{0, 0} (@OAI.NumberTheory.EffectiveVojta.Jacobian.Gluing.Augmented.Axis B K H a) (ec73929_6895_1_39 B K H a) (ZMod p) (ec73929_6895_1_59 p ec_h0)) ↦ p_1 x), p_1 (@Classical.choose.{1} (@OAI.NumberTheory.ABC.Witt.WP.{0, 0} (@OAI.NumberTheory.EffectiveVojta.Jacobian.Gluing.Augmented.Axis B K H a) (ec73929_6895_1_39 B K H a) (ZMod p) (ec73929_6895_1_59 p ec_h0)) p_1 h) :=
  fun (B K H : Real) (a : OAI.NumberTheory.EffectiveVojta.Jacobian.Gluing.Augmented B K H) (p : Nat) (ec_h0 : Fact (Nat.Prime p)) ↦ @ec73929_6895_1_484 B K H a p ec_h0

omit g [Fact p.Prime] in
theorem ec73929_6895_1_595 :
    ∀ (B K H : Real) (a : OAI.NumberTheory.EffectiveVojta.Jacobian.Gluing.Augmented B K H) (p : Nat) (ec_h0 : Fact (Nat.Prime p)) (I : Type) {p_1 : (I → @OAI.NumberTheory.ABC.Witt.WP.{0, 0} (Option.{0} (@OAI.NumberTheory.EffectiveVojta.Jacobian.Gluing.Augmented.ι B K H a)) (ec73929_6895_1_247 B K H a) (ZMod p) (ec73929_6895_1_235 p ec_h0)) → Prop} {motive : @Exists.{1} (I → @OAI.NumberTheory.ABC.Witt.WP.{0, 0} (Option.{0} (@OAI.NumberTheory.EffectiveVojta.Jacobian.Gluing.Augmented.ι B K H a)) (ec73929_6895_1_247 B K H a) (ZMod p) (ec73929_6895_1_235 p ec_h0)) p_1 → Prop} (t : @Exists.{1} (I → @OAI.NumberTheory.ABC.Witt.WP.{0, 0} (Option.{0} (@OAI.NumberTheory.EffectiveVojta.Jacobian.Gluing.Augmented.ι B K H a)) (ec73929_6895_1_247 B K H a) (ZMod p) (ec73929_6895_1_235 p ec_h0)) p_1), (∀ (w : I → @OAI.NumberTheory.ABC.Witt.WP.{0, 0} (Option.{0} (@OAI.NumberTheory.EffectiveVojta.Jacobian.Gluing.Augmented.ι B K H a)) (ec73929_6895_1_247 B K H a) (ZMod p) (ec73929_6895_1_235 p ec_h0)) (h : p_1 w), motive (@Exists.intro.{1} (I → @OAI.NumberTheory.ABC.Witt.WP.{0, 0} (Option.{0} (@OAI.NumberTheory.EffectiveVojta.Jacobian.Gluing.Augmented.ι B K H a)) (ec73929_6895_1_247 B K H a) (ZMod p) (ec73929_6895_1_235 p ec_h0)) p_1 w h)) → motive t :=
  fun (B K H : Real) (a : OAI.NumberTheory.EffectiveVojta.Jacobian.Gluing.Augmented B K H) (p : Nat) (ec_h0 : Fact (Nat.Prime p)) (I : Type) ↦ @ec73929_6895_1_503 B K H a p ec_h0 I

omit g [Fact p.Prime] in
theorem ec73929_6895_1_640 :
    ∀ (B K H : Real) (a : OAI.NumberTheory.EffectiveVojta.Jacobian.Gluing.Augmented B K H) (p : Nat) {D E : Real} {f : @OAI.NumberTheory.ABC.Witt.WP.{0, 0} (@OAI.NumberTheory.EffectiveVojta.Jacobian.Gluing.Augmented.Axis B K H a) (ec73929_6895_1_39 B K H a) (ZMod p) (@CommRing.toCommSemiring.{0} (ZMod p) (ZMod.commRing p))}, @OAI.NumberTheory.EffectiveVojta.Jacobian.Gluing.DegreeEnergyBounds (ec73929_6895_1_39 B K H a) p (@OAI.NumberTheory.EffectiveVojta.Jacobian.Gluing.Augmented.Axis B K H a) D E f → @OAI.NumberTheory.ABC.Witt.Deg.{0, 0} (Prod.{0, 0} (@OAI.NumberTheory.EffectiveVojta.Jacobian.Gluing.Augmented.Axis B K H a) (Fin (ec73929_6895_1_39 B K H a))) (ZMod p) (@CommRing.toCommSemiring.{0} (ZMod p) (ZMod.commRing p)) (@OAI.NumberTheory.ABC.Witt.energy.{0} (ec73929_6895_1_39 B K H a) (@OAI.NumberTheory.EffectiveVojta.Jacobian.Gluing.Augmented.Axis B K H a) p) (@HMul.hMul.{0, 0, 0} Real Real Real (@instHMul.{0} Real Real.instMul) E (@Nat.cast.{0} Real Real.instNatCast (OAI.NumberTheory.EffectiveVojta.Jacobian.Gluing.lastWeight p (ec73929_6895_1_39 B K H a)))) f :=
  fun (B K H : Real) (a : OAI.NumberTheory.EffectiveVojta.Jacobian.Gluing.Augmented B K H) (p : Nat) ↦ @ec73929_6895_1_539 B K H a p

omit g [Fact p.Prime] in
theorem ec73929_6895_1_644 :
    ∀ (B K H : Real) (a : OAI.NumberTheory.EffectiveVojta.Jacobian.Gluing.Augmented B K H) (p : Nat) {D E : Real} {f : @OAI.NumberTheory.ABC.Witt.WP.{0, 0} (@OAI.NumberTheory.EffectiveVojta.Jacobian.Gluing.Augmented.Axis B K H a) (ec73929_6895_1_39 B K H a) (ZMod p) (@CommRing.toCommSemiring.{0} (ZMod p) (ZMod.commRing p))}, @OAI.NumberTheory.EffectiveVojta.Jacobian.Gluing.DegreeEnergyBounds (ec73929_6895_1_39 B K H a) p (@OAI.NumberTheory.EffectiveVojta.Jacobian.Gluing.Augmented.Axis B K H a) D E f → @OAI.NumberTheory.ABC.Witt.Deg.{0, 0} (Prod.{0, 0} (@OAI.NumberTheory.EffectiveVojta.Jacobian.Gluing.Augmented.Axis B K H a) (Fin (ec73929_6895_1_39 B K H a))) (ZMod p) (@CommRing.toCommSemiring.{0} (ZMod p) (ZMod.commRing p)) (@OAI.NumberTheory.ABC.Witt.wt.{0} (ec73929_6895_1_39 B K H a) (@OAI.NumberTheory.EffectiveVojta.Jacobian.Gluing.Augmented.Axis B K H a) p) (@HMul.hMul.{0, 0, 0} Real Real Real (@instHMul.{0} Real Real.instMul) D (@Nat.cast.{0} Real Real.instNatCast (OAI.NumberTheory.EffectiveVojta.Jacobian.Gluing.lastWeight p (ec73929_6895_1_39 B K H a)))) f :=
  fun (B K H : Real) (a : OAI.NumberTheory.EffectiveVojta.Jacobian.Gluing.Augmented B K H) (p : Nat) ↦ @ec73929_6895_1_549 B K H a p

omit g [Fact p.Prime] in
theorem ec73929_6895_1_645 :
    ∀ (B K H : Real) (a : OAI.NumberTheory.EffectiveVojta.Jacobian.Gluing.Augmented B K H) (p : Nat) {D E D' E' : Real} {f : @OAI.NumberTheory.ABC.Witt.WP.{0, 0} (@OAI.NumberTheory.EffectiveVojta.Jacobian.Gluing.Augmented.Axis B K H a) (ec73929_6895_1_39 B K H a) (ZMod p) (@CommRing.toCommSemiring.{0} (ZMod p) (ZMod.commRing p))}, @OAI.NumberTheory.EffectiveVojta.Jacobian.Gluing.DegreeEnergyBounds (ec73929_6895_1_39 B K H a) p (@OAI.NumberTheory.EffectiveVojta.Jacobian.Gluing.Augmented.Axis B K H a) D E f → @LE.le.{0} Real Real.instLE D D' → @LE.le.{0} Real Real.instLE E E' → @OAI.NumberTheory.EffectiveVojta.Jacobian.Gluing.DegreeEnergyBounds (ec73929_6895_1_39 B K H a) p (@OAI.NumberTheory.EffectiveVojta.Jacobian.Gluing.Augmented.Axis B K H a) D' E' f :=
  fun (B K H : Real) (a : OAI.NumberTheory.EffectiveVojta.Jacobian.Gluing.Augmented B K H) (p : Nat) ↦ @ec73929_6895_1_545 B K H a p

omit g [Fact p.Prime] in
theorem ec73929_6895_1_652 :
    ∀ (B K H : Real) (a : OAI.NumberTheory.EffectiveVojta.Jacobian.Gluing.Augmented B K H) (p : Nat) {D E : Real} {α : Type} (inst : Fintype.{0} α) {F : α → @OAI.NumberTheory.ABC.Witt.WP.{0, 0} (@OAI.NumberTheory.EffectiveVojta.Jacobian.Gluing.Augmented.Axis B K H a) (ec73929_6895_1_39 B K H a) (ZMod p) (@CommRing.toCommSemiring.{0} (ZMod p) (ZMod.commRing p))}, (∀ (i : α), @OAI.NumberTheory.EffectiveVojta.Jacobian.Gluing.DegreeEnergyBounds (ec73929_6895_1_39 B K H a) p (@OAI.NumberTheory.EffectiveVojta.Jacobian.Gluing.Augmented.Axis B K H a) D E (F i)) → @OAI.NumberTheory.EffectiveVojta.Jacobian.Gluing.DegreeEnergyBounds (ec73929_6895_1_39 B K H a) p (@OAI.NumberTheory.EffectiveVojta.Jacobian.Gluing.Augmented.Axis B K H a) D E (@Finset.sum.{0, 0} α (@OAI.NumberTheory.ABC.Witt.WP.{0, 0} (@OAI.NumberTheory.EffectiveVojta.Jacobian.Gluing.Augmented.Axis B K H a) (ec73929_6895_1_39 B K H a) (ZMod p) (@CommRing.toCommSemiring.{0} (ZMod p) (ZMod.commRing p))) (@AddMonoidAlgebra.instAddCommMonoid.{0, 0} (ZMod p) (@Finsupp.{0, 0} (Prod.{0, 0} (@OAI.NumberTheory.EffectiveVojta.Jacobian.Gluing.Augmented.Axis B K H a) (Fin (ec73929_6895_1_39 B K H a))) Nat (@MulZeroClass.toZero.{0} Nat Nat.instMulZeroClass)) (@CommSemiring.toSemiring.{0} (ZMod p) (@CommRing.toCommSemiring.{0} (ZMod p) (ZMod.commRing p)))) (@Finset.univ.{0} α inst) fun (i : α) ↦ F i) :=
  fun (B K H : Real) (a : OAI.NumberTheory.EffectiveVojta.Jacobian.Gluing.Augmented B K H) (p : Nat) ↦ @ec73929_6895_1_553 B K H a p

omit g [Fact p.Prime] in
theorem ec73929_6895_1_655 :
    ∀ (B K H : Real) (a : OAI.NumberTheory.EffectiveVojta.Jacobian.Gluing.Augmented B K H) (p : Nat) {a₁ a₂ : @OAI.NumberTheory.ABC.Witt.WP.{0, 0} (@OAI.NumberTheory.EffectiveVojta.Jacobian.Gluing.Augmented.Axis B K H a) (ec73929_6895_1_39 B K H a) (ZMod p) (ec73929_6895_1_35 p)} (f : @OAI.NumberTheory.ABC.Witt.WP.{0, 0} (@OAI.NumberTheory.EffectiveVojta.Jacobian.Gluing.Augmented.Axis B K H a) (ec73929_6895_1_39 B K H a) (ZMod p) (ec73929_6895_1_35 p) → Prop), @Eq.{1} (@OAI.NumberTheory.ABC.Witt.WP.{0, 0} (@OAI.NumberTheory.EffectiveVojta.Jacobian.Gluing.Augmented.Axis B K H a) (ec73929_6895_1_39 B K H a) (ZMod p) (ec73929_6895_1_35 p)) a₁ a₂ → @Eq.{1} Prop (f a₁) (f a₂) :=
  fun (B K H : Real) (a : OAI.NumberTheory.EffectiveVojta.Jacobian.Gluing.Augmented B K H) (p : Nat) ↦ @ec73929_6895_1_550 B K H a p

omit g [Fact p.Prime] in
theorem ec73929_6895_1_664 :
    ∀ (B K H : Real) (a : OAI.NumberTheory.EffectiveVojta.Jacobian.Gluing.Augmented B K H) (p : Nat) (ec_h0 : Fact (Nat.Prime p)) {a₁ a₂ : @OAI.NumberTheory.ABC.Witt.WP.{0, 0} (@OAI.NumberTheory.EffectiveVojta.Jacobian.Gluing.Augmented.Axis B K H a) (ec73929_6895_1_39 B K H a) (ZMod p) (ec73929_6895_1_59 p ec_h0)} (f : @OAI.NumberTheory.ABC.Witt.WP.{0, 0} (@OAI.NumberTheory.EffectiveVojta.Jacobian.Gluing.Augmented.Axis B K H a) (ec73929_6895_1_39 B K H a) (ZMod p) (ec73929_6895_1_59 p ec_h0) → Prop), @Eq.{1} (@OAI.NumberTheory.ABC.Witt.WP.{0, 0} (@OAI.NumberTheory.EffectiveVojta.Jacobian.Gluing.Augmented.Axis B K H a) (ec73929_6895_1_39 B K H a) (ZMod p) (ec73929_6895_1_59 p ec_h0)) a₁ a₂ → @Eq.{1} Prop (f a₁) (f a₂) :=
  fun (B K H : Real) (a : OAI.NumberTheory.EffectiveVojta.Jacobian.Gluing.Augmented B K H) (p : Nat) (ec_h0 : Fact (Nat.Prime p)) ↦ @ec73929_6895_1_556 B K H a p ec_h0

omit g [Fact p.Prime] in
theorem ec73929_6895_1_669 :
    ∀ (B K H : Real) (a : OAI.NumberTheory.EffectiveVojta.Jacobian.Gluing.Augmented B K H) (p : Nat) (ec_h0 : Fact (Nat.Prime p)), @NonUnitalAlgHomClass.{0, 0, 0, 0} (@AlgHom.{0, 0, 0} (ZMod p) (@OAI.NumberTheory.ABC.Witt.WP.{0, 0} (Option.{0} (@OAI.NumberTheory.EffectiveVojta.Jacobian.Gluing.Augmented.ι B K H a)) (ec73929_6895_1_39 B K H a) (ZMod p) (ec73929_6895_1_59 p ec_h0)) (@OAI.NumberTheory.ABC.Witt.WP.{0, 0} (@OAI.NumberTheory.EffectiveVojta.Jacobian.Gluing.Augmented.Axis B K H a) (ec73929_6895_1_39 B K H a) (ZMod p) (ec73929_6895_1_59 p ec_h0)) (ec73929_6895_1_59 p ec_h0) (ec73929_6895_1_155 B K H a p ec_h0) (ec73929_6895_1_151 B K H a p ec_h0) (ec73929_6895_1_181 B K H a p ec_h0) (ec73929_6895_1_178 B K H a p ec_h0)) (ZMod p) (@OAI.NumberTheory.ABC.Witt.WP.{0, 0} (Option.{0} (@OAI.NumberTheory.EffectiveVojta.Jacobian.Gluing.Augmented.ι B K H a)) (ec73929_6895_1_39 B K H a) (ZMod p) (ec73929_6895_1_59 p ec_h0)) (@OAI.NumberTheory.ABC.Witt.WP.{0, 0} (@OAI.NumberTheory.EffectiveVojta.Jacobian.Gluing.Augmented.Axis B K H a) (ec73929_6895_1_39 B K H a) (ZMod p) (ec73929_6895_1_59 p ec_h0)) (@Semiring.toMonoid.{0} (ZMod p) (@CommSemiring.toSemiring.{0} (ZMod p) (ec73929_6895_1_59 p ec_h0))) (@NonAssocSemiring.toNonUnitalNonAssocSemiring.{0} (@OAI.NumberTheory.ABC.Witt.WP.{0, 0} (Option.{0} (@OAI.NumberTheory.EffectiveVojta.Jacobian.Gluing.Augmented.ι B K H a)) (ec73929_6895_1_39 B K H a) (ZMod p) (ec73929_6895_1_59 p ec_h0)) (@Semiring.toNonAssocSemiring.{0} (@OAI.NumberTheory.ABC.Witt.WP.{0, 0} (Option.{0} (@OAI.NumberTheory.EffectiveVojta.Jacobian.Gluing.Augmented.ι B K H a)) (ec73929_6895_1_39 B K H a) (ZMod p) (ec73929_6895_1_59 p ec_h0)) (ec73929_6895_1_155 B K H a p ec_h0))) (@NonAssocSemiring.toNonUnitalNonAssocSemiring.{0} (@OAI.NumberTheory.ABC.Witt.WP.{0, 0} (@OAI.NumberTheory.EffectiveVojta.Jacobian.Gluing.Augmented.Axis B K H a) (ec73929_6895_1_39 B K H a) (ZMod p) (ec73929_6895_1_59 p ec_h0)) (@Semiring.toNonAssocSemiring.{0} (@OAI.NumberTheory.ABC.Witt.WP.{0, 0} (@OAI.NumberTheory.EffectiveVojta.Jacobian.Gluing.Augmented.Axis B K H a) (ec73929_6895_1_39 B K H a) (ZMod p) (ec73929_6895_1_59 p ec_h0)) (ec73929_6895_1_151 B K H a p ec_h0))) (@Module.toDistribMulAction.{0, 0} (ZMod p) (@OAI.NumberTheory.ABC.Witt.WP.{0, 0} (Option.{0} (@OAI.NumberTheory.EffectiveVojta.Jacobian.Gluing.Augmented.ι B K H a)) (ec73929_6895_1_39 B K H a) (ZMod p) (ec73929_6895_1_59 p ec_h0)) (@CommSemiring.toSemiring.{0} (ZMod p) (ec73929_6895_1_59 p ec_h0)) (@Semiring.toAddCommMonoid.{0} (@OAI.NumberTheory.ABC.Witt.WP.{0, 0} (Option.{0} (@OAI.NumberTheory.EffectiveVojta.Jacobian.Gluing.Augmented.ι B K H a)) (ec73929_6895_1_39 B K H a) (ZMod p) (ec73929_6895_1_59 p ec_h0)) (ec73929_6895_1_155 B K H a p ec_h0)) (@Algebra.toModule.{0, 0} (ZMod p) (@OAI.NumberTheory.ABC.Witt.WP.{0, 0} (Option.{0} (@OAI.NumberTheory.EffectiveVojta.Jacobian.Gluing.Augmented.ι B K H a)) (ec73929_6895_1_39 B K H a) (ZMod p) (ec73929_6895_1_59 p ec_h0)) (ec73929_6895_1_59 p ec_h0) (ec73929_6895_1_155 B K H a p ec_h0) (ec73929_6895_1_181 B K H a p ec_h0))) (@Module.toDistribMulAction.{0, 0} (ZMod p) (@OAI.NumberTheory.ABC.Witt.WP.{0, 0} (@OAI.NumberTheory.EffectiveVojta.Jacobian.Gluing.Augmented.Axis B K H a) (ec73929_6895_1_39 B K H a) (ZMod p) (ec73929_6895_1_59 p ec_h0)) (@CommSemiring.toSemiring.{0} (ZMod p) (ec73929_6895_1_59 p ec_h0)) (@Semiring.toAddCommMonoid.{0} (@OAI.NumberTheory.ABC.Witt.WP.{0, 0} (@OAI.NumberTheory.EffectiveVojta.Jacobian.Gluing.Augmented.Axis B K H a) (ec73929_6895_1_39 B K H a) (ZMod p) (ec73929_6895_1_59 p ec_h0)) (ec73929_6895_1_151 B K H a p ec_h0)) (@Algebra.toModule.{0, 0} (ZMod p) (@OAI.NumberTheory.ABC.Witt.WP.{0, 0} (@OAI.NumberTheory.EffectiveVojta.Jacobian.Gluing.Augmented.Axis B K H a) (ec73929_6895_1_39 B K H a) (ZMod p) (ec73929_6895_1_59 p ec_h0)) (ec73929_6895_1_59 p ec_h0) (ec73929_6895_1_151 B K H a p ec_h0) (ec73929_6895_1_178 B K H a p ec_h0))) (ec73929_6895_1_210 B K H a p ec_h0) :=
  fun (B K H : Real) (a : OAI.NumberTheory.EffectiveVojta.Jacobian.Gluing.Augmented B K H) (p : Nat) (ec_h0 : Fact (Nat.Prime p)) ↦ ec73929_6895_1_565 B K H a p ec_h0

omit g [Fact p.Prime] in
theorem ec73929_6895_1_682 :
    ∀ (B K H : Real) (a : OAI.NumberTheory.EffectiveVojta.Jacobian.Gluing.Augmented B K H) (p : Nat) (ec_h0 : Fact (Nat.Prime p)) {p_1 : @OAI.NumberTheory.ABC.Witt.WP.{0, 0} (@OAI.NumberTheory.EffectiveVojta.Jacobian.Gluing.Augmented.Axis B K H a) (ec73929_6895_1_39 B K H a) (ZMod p) (ec73929_6895_1_59 p ec_h0) → Prop} (w : @OAI.NumberTheory.ABC.Witt.WP.{0, 0} (@OAI.NumberTheory.EffectiveVojta.Jacobian.Gluing.Augmented.Axis B K H a) (ec73929_6895_1_39 B K H a) (ZMod p) (ec73929_6895_1_59 p ec_h0)), p_1 w → @Exists.{1} (@OAI.NumberTheory.ABC.Witt.WP.{0, 0} (@OAI.NumberTheory.EffectiveVojta.Jacobian.Gluing.Augmented.Axis B K H a) (ec73929_6895_1_39 B K H a) (ZMod p) (ec73929_6895_1_59 p ec_h0)) p_1 :=
  fun (B K H : Real) (a : OAI.NumberTheory.EffectiveVojta.Jacobian.Gluing.Augmented B K H) (p : Nat) (ec_h0 : Fact (Nat.Prime p)) ↦ @ec73929_6895_1_583 B K H a p ec_h0

omit g [Fact p.Prime] in
theorem ec73929_6895_1_683 :
    ∀ (B K H : Real) (a : OAI.NumberTheory.EffectiveVojta.Jacobian.Gluing.Augmented B K H) (p : Nat) (ec_h0 : Fact (Nat.Prime p)), @AddMonoidHomClass.{0, 0, 0} (@AlgHom.{0, 0, 0} (ZMod p) (@OAI.NumberTheory.ABC.Witt.WP.{0, 0} (@OAI.NumberTheory.EffectiveVojta.Jacobian.Gluing.Augmented.Axis B K H a) (ec73929_6895_1_39 B K H a) (ZMod p) (ec73929_6895_1_35 p)) (ZMod p) (ec73929_6895_1_35 p) (ec73929_6895_1_143 B K H a p) (ec73929_6895_1_55 p) (ec73929_6895_1_166 B K H a p) (ec73929_6895_1_54 p)) (@OAI.NumberTheory.ABC.Witt.WP.{0, 0} (@OAI.NumberTheory.EffectiveVojta.Jacobian.Gluing.Augmented.Axis B K H a) (ec73929_6895_1_39 B K H a) (ZMod p) (ec73929_6895_1_35 p)) (ZMod p) (@AddZeroClass.toAddZero.{0} (@OAI.NumberTheory.ABC.Witt.WP.{0, 0} (@OAI.NumberTheory.EffectiveVojta.Jacobian.Gluing.Augmented.Axis B K H a) (ec73929_6895_1_39 B K H a) (ZMod p) (ec73929_6895_1_35 p)) (@AddMonoid.toAddZeroClass.{0} (@OAI.NumberTheory.ABC.Witt.WP.{0, 0} (@OAI.NumberTheory.EffectiveVojta.Jacobian.Gluing.Augmented.Axis B K H a) (ec73929_6895_1_39 B K H a) (ZMod p) (ec73929_6895_1_35 p)) (@AddCommMonoid.toAddMonoid.{0} (@OAI.NumberTheory.ABC.Witt.WP.{0, 0} (@OAI.NumberTheory.EffectiveVojta.Jacobian.Gluing.Augmented.Axis B K H a) (ec73929_6895_1_39 B K H a) (ZMod p) (ec73929_6895_1_35 p)) (@NonUnitalNonAssocSemiring.toAddCommMonoid.{0} (@OAI.NumberTheory.ABC.Witt.WP.{0, 0} (@OAI.NumberTheory.EffectiveVojta.Jacobian.Gluing.Augmented.Axis B K H a) (ec73929_6895_1_39 B K H a) (ZMod p) (ec73929_6895_1_35 p)) (ec73929_6895_1_185 B K H a p))))) (@AddZeroClass.toAddZero.{0} (ZMod p) (@AddMonoid.toAddZeroClass.{0} (ZMod p) (ec73929_6895_1_11 p (@NonUnitalNonAssocSemiring.toAddCommMonoid.{0} (ZMod p) (ec73929_6895_1_88 p ec_h0))))) (ec73929_6895_1_196 B K H a p) :=
  fun (B K H : Real) (a : OAI.NumberTheory.EffectiveVojta.Jacobian.Gluing.Augmented B K H) (p : Nat) (ec_h0 : Fact (Nat.Prime p)) ↦ ec73929_6895_1_567 B K H a p ec_h0

omit g [Fact p.Prime] in
theorem ec73929_6895_1_693 :
    ∀ (B K H : Real) (a : OAI.NumberTheory.EffectiveVojta.Jacobian.Gluing.Augmented B K H) (p : Nat) (ec_h0 : Fact (Nat.Prime p)) {p_1 : @OAI.NumberTheory.ABC.Witt.WP.{0, 0} (@OAI.NumberTheory.EffectiveVojta.Jacobian.Gluing.Augmented.Axis B K H a) (ec73929_6895_1_39 B K H a) (ZMod p) (ec73929_6895_1_59 p ec_h0) → Prop} (h : @Exists.{1} (@OAI.NumberTheory.ABC.Witt.WP.{0, 0} (@OAI.NumberTheory.EffectiveVojta.Jacobian.Gluing.Augmented.Axis B K H a) (ec73929_6895_1_39 B K H a) (ZMod p) (ec73929_6895_1_59 p ec_h0)) fun (x : @OAI.NumberTheory.ABC.Witt.WP.{0, 0} (@OAI.NumberTheory.EffectiveVojta.Jacobian.Gluing.Augmented.Axis B K H a) (ec73929_6895_1_39 B K H a) (ZMod p) (ec73929_6895_1_59 p ec_h0)) ↦ p_1 x), p_1 (@Classical.choose.{1} (@OAI.NumberTheory.ABC.Witt.WP.{0, 0} (@OAI.NumberTheory.EffectiveVojta.Jacobian.Gluing.Augmented.Axis B K H a) (ec73929_6895_1_39 B K H a) (ZMod p) (ec73929_6895_1_59 p ec_h0)) p_1 h) :=
  fun (B K H : Real) (a : OAI.NumberTheory.EffectiveVojta.Jacobian.Gluing.Augmented B K H) (p : Nat) (ec_h0 : Fact (Nat.Prime p)) ↦ @ec73929_6895_1_594 B K H a p ec_h0

omit g [Fact p.Prime] in
theorem ec73929_6895_1_701 :
    ∀ (B K H : Real) (a : OAI.NumberTheory.EffectiveVojta.Jacobian.Gluing.Augmented B K H) (p : Nat) (ec_h0 : Fact (Nat.Prime p)) (I : Type) {p_1 : (I → @OAI.NumberTheory.ABC.Witt.WP.{0, 0} (Option.{0} (@OAI.NumberTheory.EffectiveVojta.Jacobian.Gluing.Augmented.ι B K H a)) (ec73929_6895_1_247 B K H a) (ZMod p) (ec73929_6895_1_235 p ec_h0)) → Prop} {motive : @Exists.{1} (I → @OAI.NumberTheory.ABC.Witt.WP.{0, 0} (Option.{0} (@OAI.NumberTheory.EffectiveVojta.Jacobian.Gluing.Augmented.ι B K H a)) (ec73929_6895_1_247 B K H a) (ZMod p) (ec73929_6895_1_235 p ec_h0)) p_1 → Prop} (t : @Exists.{1} (I → @OAI.NumberTheory.ABC.Witt.WP.{0, 0} (Option.{0} (@OAI.NumberTheory.EffectiveVojta.Jacobian.Gluing.Augmented.ι B K H a)) (ec73929_6895_1_247 B K H a) (ZMod p) (ec73929_6895_1_235 p ec_h0)) p_1), (∀ (w : I → @OAI.NumberTheory.ABC.Witt.WP.{0, 0} (Option.{0} (@OAI.NumberTheory.EffectiveVojta.Jacobian.Gluing.Augmented.ι B K H a)) (ec73929_6895_1_247 B K H a) (ZMod p) (ec73929_6895_1_235 p ec_h0)) (h : p_1 w), motive (@Exists.intro.{1} (I → @OAI.NumberTheory.ABC.Witt.WP.{0, 0} (Option.{0} (@OAI.NumberTheory.EffectiveVojta.Jacobian.Gluing.Augmented.ι B K H a)) (ec73929_6895_1_247 B K H a) (ZMod p) (ec73929_6895_1_235 p ec_h0)) p_1 w h)) → motive t :=
  fun (B K H : Real) (a : OAI.NumberTheory.EffectiveVojta.Jacobian.Gluing.Augmented B K H) (p : Nat) (ec_h0 : Fact (Nat.Prime p)) (I : Type) ↦ @ec73929_6895_1_595 B K H a p ec_h0 I

omit g [Fact p.Prime] in
theorem ec73929_6895_1_745 :
    ∀ (B K H : Real) (a : OAI.NumberTheory.EffectiveVojta.Jacobian.Gluing.Augmented B K H) (p : Nat) {D E : Real} {α : Type} (inst : Fintype.{0} α) {F : α → @OAI.NumberTheory.ABC.Witt.WP.{0, 0} (@OAI.NumberTheory.EffectiveVojta.Jacobian.Gluing.Augmented.Axis B K H a) (ec73929_6895_1_39 B K H a) (ZMod p) (@CommRing.toCommSemiring.{0} (ZMod p) (ZMod.commRing p))}, (∀ (i : α), @OAI.NumberTheory.EffectiveVojta.Jacobian.Gluing.DegreeEnergyBounds (ec73929_6895_1_39 B K H a) p (@OAI.NumberTheory.EffectiveVojta.Jacobian.Gluing.Augmented.Axis B K H a) D E (F i)) → @OAI.NumberTheory.EffectiveVojta.Jacobian.Gluing.DegreeEnergyBounds (ec73929_6895_1_39 B K H a) p (@OAI.NumberTheory.EffectiveVojta.Jacobian.Gluing.Augmented.Axis B K H a) D E (@Finset.sum.{0, 0} α (@OAI.NumberTheory.ABC.Witt.WP.{0, 0} (@OAI.NumberTheory.EffectiveVojta.Jacobian.Gluing.Augmented.Axis B K H a) (ec73929_6895_1_39 B K H a) (ZMod p) (@CommRing.toCommSemiring.{0} (ZMod p) (ZMod.commRing p))) (@AddMonoidAlgebra.instAddCommMonoid.{0, 0} (ZMod p) (@Finsupp.{0, 0} (Prod.{0, 0} (@OAI.NumberTheory.EffectiveVojta.Jacobian.Gluing.Augmented.Axis B K H a) (Fin (ec73929_6895_1_39 B K H a))) Nat (@MulZeroClass.toZero.{0} Nat Nat.instMulZeroClass)) (@CommSemiring.toSemiring.{0} (ZMod p) (@CommRing.toCommSemiring.{0} (ZMod p) (ZMod.commRing p)))) (@Finset.univ.{0} α inst) fun (i : α) ↦ F i) :=
  fun (B K H : Real) (a : OAI.NumberTheory.EffectiveVojta.Jacobian.Gluing.Augmented B K H) (p : Nat) ↦ @ec73929_6895_1_652 B K H a p

omit g [Fact p.Prime] in
theorem ec73929_6895_1_746 :
    ∀ (B K H : Real) (a : OAI.NumberTheory.EffectiveVojta.Jacobian.Gluing.Augmented B K H) (p : Nat) {D E : Real} {f : @OAI.NumberTheory.ABC.Witt.WP.{0, 0} (@OAI.NumberTheory.EffectiveVojta.Jacobian.Gluing.Augmented.Axis B K H a) (ec73929_6895_1_39 B K H a) (ZMod p) (@CommRing.toCommSemiring.{0} (ZMod p) (ZMod.commRing p))}, @OAI.NumberTheory.EffectiveVojta.Jacobian.Gluing.DegreeEnergyBounds (ec73929_6895_1_39 B K H a) p (@OAI.NumberTheory.EffectiveVojta.Jacobian.Gluing.Augmented.Axis B K H a) D E f → @OAI.NumberTheory.ABC.Witt.Deg.{0, 0} (Prod.{0, 0} (@OAI.NumberTheory.EffectiveVojta.Jacobian.Gluing.Augmented.Axis B K H a) (Fin (ec73929_6895_1_39 B K H a))) (ZMod p) (@CommRing.toCommSemiring.{0} (ZMod p) (ZMod.commRing p)) (@OAI.NumberTheory.ABC.Witt.energy.{0} (ec73929_6895_1_39 B K H a) (@OAI.NumberTheory.EffectiveVojta.Jacobian.Gluing.Augmented.Axis B K H a) p) (@HMul.hMul.{0, 0, 0} Real Real Real (@instHMul.{0} Real Real.instMul) E (@Nat.cast.{0} Real Real.instNatCast (OAI.NumberTheory.EffectiveVojta.Jacobian.Gluing.lastWeight p (ec73929_6895_1_39 B K H a)))) f :=
  fun (B K H : Real) (a : OAI.NumberTheory.EffectiveVojta.Jacobian.Gluing.Augmented B K H) (p : Nat) ↦ @ec73929_6895_1_640 B K H a p

omit g [Fact p.Prime] in
theorem ec73929_6895_1_747 :
    ∀ (B K H : Real) (a : OAI.NumberTheory.EffectiveVojta.Jacobian.Gluing.Augmented B K H) (p : Nat) {a₁ a₂ : @OAI.NumberTheory.ABC.Witt.WP.{0, 0} (@OAI.NumberTheory.EffectiveVojta.Jacobian.Gluing.Augmented.Axis B K H a) (ec73929_6895_1_39 B K H a) (ZMod p) (ec73929_6895_1_35 p)} (f : @OAI.NumberTheory.ABC.Witt.WP.{0, 0} (@OAI.NumberTheory.EffectiveVojta.Jacobian.Gluing.Augmented.Axis B K H a) (ec73929_6895_1_39 B K H a) (ZMod p) (ec73929_6895_1_35 p) → Prop), @Eq.{1} (@OAI.NumberTheory.ABC.Witt.WP.{0, 0} (@OAI.NumberTheory.EffectiveVojta.Jacobian.Gluing.Augmented.Axis B K H a) (ec73929_6895_1_39 B K H a) (ZMod p) (ec73929_6895_1_35 p)) a₁ a₂ → @Eq.{1} Prop (f a₁) (f a₂) :=
  fun (B K H : Real) (a : OAI.NumberTheory.EffectiveVojta.Jacobian.Gluing.Augmented B K H) (p : Nat) ↦ @ec73929_6895_1_655 B K H a p

omit g [Fact p.Prime] in
theorem ec73929_6895_1_750 :
    ∀ (B K H : Real) (a : OAI.NumberTheory.EffectiveVojta.Jacobian.Gluing.Augmented B K H) (p : Nat) {D E D' E' : Real} {f : @OAI.NumberTheory.ABC.Witt.WP.{0, 0} (@OAI.NumberTheory.EffectiveVojta.Jacobian.Gluing.Augmented.Axis B K H a) (ec73929_6895_1_39 B K H a) (ZMod p) (@CommRing.toCommSemiring.{0} (ZMod p) (ZMod.commRing p))}, @OAI.NumberTheory.EffectiveVojta.Jacobian.Gluing.DegreeEnergyBounds (ec73929_6895_1_39 B K H a) p (@OAI.NumberTheory.EffectiveVojta.Jacobian.Gluing.Augmented.Axis B K H a) D E f → @LE.le.{0} Real Real.instLE D D' → @LE.le.{0} Real Real.instLE E E' → @OAI.NumberTheory.EffectiveVojta.Jacobian.Gluing.DegreeEnergyBounds (ec73929_6895_1_39 B K H a) p (@OAI.NumberTheory.EffectiveVojta.Jacobian.Gluing.Augmented.Axis B K H a) D' E' f :=
  fun (B K H : Real) (a : OAI.NumberTheory.EffectiveVojta.Jacobian.Gluing.Augmented B K H) (p : Nat) ↦ @ec73929_6895_1_645 B K H a p

omit g [Fact p.Prime] in
theorem ec73929_6895_1_755 :
    ∀ (B K H : Real) (a : OAI.NumberTheory.EffectiveVojta.Jacobian.Gluing.Augmented B K H) (p : Nat) {D E : Real} {f : @OAI.NumberTheory.ABC.Witt.WP.{0, 0} (@OAI.NumberTheory.EffectiveVojta.Jacobian.Gluing.Augmented.Axis B K H a) (ec73929_6895_1_39 B K H a) (ZMod p) (@CommRing.toCommSemiring.{0} (ZMod p) (ZMod.commRing p))}, @OAI.NumberTheory.EffectiveVojta.Jacobian.Gluing.DegreeEnergyBounds (ec73929_6895_1_39 B K H a) p (@OAI.NumberTheory.EffectiveVojta.Jacobian.Gluing.Augmented.Axis B K H a) D E f → @OAI.NumberTheory.ABC.Witt.Deg.{0, 0} (Prod.{0, 0} (@OAI.NumberTheory.EffectiveVojta.Jacobian.Gluing.Augmented.Axis B K H a) (Fin (ec73929_6895_1_39 B K H a))) (ZMod p) (@CommRing.toCommSemiring.{0} (ZMod p) (ZMod.commRing p)) (@OAI.NumberTheory.ABC.Witt.wt.{0} (ec73929_6895_1_39 B K H a) (@OAI.NumberTheory.EffectiveVojta.Jacobian.Gluing.Augmented.Axis B K H a) p) (@HMul.hMul.{0, 0, 0} Real Real Real (@instHMul.{0} Real Real.instMul) D (@Nat.cast.{0} Real Real.instNatCast (OAI.NumberTheory.EffectiveVojta.Jacobian.Gluing.lastWeight p (ec73929_6895_1_39 B K H a)))) f :=
  fun (B K H : Real) (a : OAI.NumberTheory.EffectiveVojta.Jacobian.Gluing.Augmented B K H) (p : Nat) ↦ @ec73929_6895_1_644 B K H a p

omit g [Fact p.Prime] in
theorem ec73929_6895_1_759 :
    ∀ (B K H : Real) (a : OAI.NumberTheory.EffectiveVojta.Jacobian.Gluing.Augmented B K H) (p : Nat) (ec_h0 : Fact (Nat.Prime p)), @NonUnitalAlgHomClass.{0, 0, 0, 0} (@AlgHom.{0, 0, 0} (ZMod p) (@OAI.NumberTheory.ABC.Witt.WP.{0, 0} (Option.{0} (@OAI.NumberTheory.EffectiveVojta.Jacobian.Gluing.Augmented.ι B K H a)) (ec73929_6895_1_39 B K H a) (ZMod p) (ec73929_6895_1_59 p ec_h0)) (@OAI.NumberTheory.ABC.Witt.WP.{0, 0} (@OAI.NumberTheory.EffectiveVojta.Jacobian.Gluing.Augmented.Axis B K H a) (ec73929_6895_1_39 B K H a) (ZMod p) (ec73929_6895_1_59 p ec_h0)) (ec73929_6895_1_59 p ec_h0) (ec73929_6895_1_155 B K H a p ec_h0) (ec73929_6895_1_151 B K H a p ec_h0) (ec73929_6895_1_181 B K H a p ec_h0) (ec73929_6895_1_178 B K H a p ec_h0)) (ZMod p) (@OAI.NumberTheory.ABC.Witt.WP.{0, 0} (Option.{0} (@OAI.NumberTheory.EffectiveVojta.Jacobian.Gluing.Augmented.ι B K H a)) (ec73929_6895_1_39 B K H a) (ZMod p) (ec73929_6895_1_59 p ec_h0)) (@OAI.NumberTheory.ABC.Witt.WP.{0, 0} (@OAI.NumberTheory.EffectiveVojta.Jacobian.Gluing.Augmented.Axis B K H a) (ec73929_6895_1_39 B K H a) (ZMod p) (ec73929_6895_1_59 p ec_h0)) (@Semiring.toMonoid.{0} (ZMod p) (@CommSemiring.toSemiring.{0} (ZMod p) (ec73929_6895_1_59 p ec_h0))) (@NonAssocSemiring.toNonUnitalNonAssocSemiring.{0} (@OAI.NumberTheory.ABC.Witt.WP.{0, 0} (Option.{0} (@OAI.NumberTheory.EffectiveVojta.Jacobian.Gluing.Augmented.ι B K H a)) (ec73929_6895_1_39 B K H a) (ZMod p) (ec73929_6895_1_59 p ec_h0)) (@Semiring.toNonAssocSemiring.{0} (@OAI.NumberTheory.ABC.Witt.WP.{0, 0} (Option.{0} (@OAI.NumberTheory.EffectiveVojta.Jacobian.Gluing.Augmented.ι B K H a)) (ec73929_6895_1_39 B K H a) (ZMod p) (ec73929_6895_1_59 p ec_h0)) (ec73929_6895_1_155 B K H a p ec_h0))) (@NonAssocSemiring.toNonUnitalNonAssocSemiring.{0} (@OAI.NumberTheory.ABC.Witt.WP.{0, 0} (@OAI.NumberTheory.EffectiveVojta.Jacobian.Gluing.Augmented.Axis B K H a) (ec73929_6895_1_39 B K H a) (ZMod p) (ec73929_6895_1_59 p ec_h0)) (@Semiring.toNonAssocSemiring.{0} (@OAI.NumberTheory.ABC.Witt.WP.{0, 0} (@OAI.NumberTheory.EffectiveVojta.Jacobian.Gluing.Augmented.Axis B K H a) (ec73929_6895_1_39 B K H a) (ZMod p) (ec73929_6895_1_59 p ec_h0)) (ec73929_6895_1_151 B K H a p ec_h0))) (@Module.toDistribMulAction.{0, 0} (ZMod p) (@OAI.NumberTheory.ABC.Witt.WP.{0, 0} (Option.{0} (@OAI.NumberTheory.EffectiveVojta.Jacobian.Gluing.Augmented.ι B K H a)) (ec73929_6895_1_39 B K H a) (ZMod p) (ec73929_6895_1_59 p ec_h0)) (@CommSemiring.toSemiring.{0} (ZMod p) (ec73929_6895_1_59 p ec_h0)) (@Semiring.toAddCommMonoid.{0} (@OAI.NumberTheory.ABC.Witt.WP.{0, 0} (Option.{0} (@OAI.NumberTheory.EffectiveVojta.Jacobian.Gluing.Augmented.ι B K H a)) (ec73929_6895_1_39 B K H a) (ZMod p) (ec73929_6895_1_59 p ec_h0)) (ec73929_6895_1_155 B K H a p ec_h0)) (@Algebra.toModule.{0, 0} (ZMod p) (@OAI.NumberTheory.ABC.Witt.WP.{0, 0} (Option.{0} (@OAI.NumberTheory.EffectiveVojta.Jacobian.Gluing.Augmented.ι B K H a)) (ec73929_6895_1_39 B K H a) (ZMod p) (ec73929_6895_1_59 p ec_h0)) (ec73929_6895_1_59 p ec_h0) (ec73929_6895_1_155 B K H a p ec_h0) (ec73929_6895_1_181 B K H a p ec_h0))) (@Module.toDistribMulAction.{0, 0} (ZMod p) (@OAI.NumberTheory.ABC.Witt.WP.{0, 0} (@OAI.NumberTheory.EffectiveVojta.Jacobian.Gluing.Augmented.Axis B K H a) (ec73929_6895_1_39 B K H a) (ZMod p) (ec73929_6895_1_59 p ec_h0)) (@CommSemiring.toSemiring.{0} (ZMod p) (ec73929_6895_1_59 p ec_h0)) (@Semiring.toAddCommMonoid.{0} (@OAI.NumberTheory.ABC.Witt.WP.{0, 0} (@OAI.NumberTheory.EffectiveVojta.Jacobian.Gluing.Augmented.Axis B K H a) (ec73929_6895_1_39 B K H a) (ZMod p) (ec73929_6895_1_59 p ec_h0)) (ec73929_6895_1_151 B K H a p ec_h0)) (@Algebra.toModule.{0, 0} (ZMod p) (@OAI.NumberTheory.ABC.Witt.WP.{0, 0} (@OAI.NumberTheory.EffectiveVojta.Jacobian.Gluing.Augmented.Axis B K H a) (ec73929_6895_1_39 B K H a) (ZMod p) (ec73929_6895_1_59 p ec_h0)) (ec73929_6895_1_59 p ec_h0) (ec73929_6895_1_151 B K H a p ec_h0) (ec73929_6895_1_178 B K H a p ec_h0))) (ec73929_6895_1_210 B K H a p ec_h0) :=
  fun (B K H : Real) (a : OAI.NumberTheory.EffectiveVojta.Jacobian.Gluing.Augmented B K H) (p : Nat) (ec_h0 : Fact (Nat.Prime p)) ↦ ec73929_6895_1_669 B K H a p ec_h0

omit g [Fact p.Prime] in
theorem ec73929_6895_1_770 :
    ∀ (B K H : Real) (a : OAI.NumberTheory.EffectiveVojta.Jacobian.Gluing.Augmented B K H) (p : Nat) (ec_h0 : Fact (Nat.Prime p)), @AddMonoidHomClass.{0, 0, 0} (@AlgHom.{0, 0, 0} (ZMod p) (@OAI.NumberTheory.ABC.Witt.WP.{0, 0} (@OAI.NumberTheory.EffectiveVojta.Jacobian.Gluing.Augmented.Axis B K H a) (ec73929_6895_1_39 B K H a) (ZMod p) (ec73929_6895_1_35 p)) (ZMod p) (ec73929_6895_1_35 p) (ec73929_6895_1_143 B K H a p) (ec73929_6895_1_55 p) (ec73929_6895_1_166 B K H a p) (ec73929_6895_1_54 p)) (@OAI.NumberTheory.ABC.Witt.WP.{0, 0} (@OAI.NumberTheory.EffectiveVojta.Jacobian.Gluing.Augmented.Axis B K H a) (ec73929_6895_1_39 B K H a) (ZMod p) (ec73929_6895_1_35 p)) (ZMod p) (@AddZeroClass.toAddZero.{0} (@OAI.NumberTheory.ABC.Witt.WP.{0, 0} (@OAI.NumberTheory.EffectiveVojta.Jacobian.Gluing.Augmented.Axis B K H a) (ec73929_6895_1_39 B K H a) (ZMod p) (ec73929_6895_1_35 p)) (@AddMonoid.toAddZeroClass.{0} (@OAI.NumberTheory.ABC.Witt.WP.{0, 0} (@OAI.NumberTheory.EffectiveVojta.Jacobian.Gluing.Augmented.Axis B K H a) (ec73929_6895_1_39 B K H a) (ZMod p) (ec73929_6895_1_35 p)) (@AddCommMonoid.toAddMonoid.{0} (@OAI.NumberTheory.ABC.Witt.WP.{0, 0} (@OAI.NumberTheory.EffectiveVojta.Jacobian.Gluing.Augmented.Axis B K H a) (ec73929_6895_1_39 B K H a) (ZMod p) (ec73929_6895_1_35 p)) (@NonUnitalNonAssocSemiring.toAddCommMonoid.{0} (@OAI.NumberTheory.ABC.Witt.WP.{0, 0} (@OAI.NumberTheory.EffectiveVojta.Jacobian.Gluing.Augmented.Axis B K H a) (ec73929_6895_1_39 B K H a) (ZMod p) (ec73929_6895_1_35 p)) (ec73929_6895_1_185 B K H a p))))) (@AddZeroClass.toAddZero.{0} (ZMod p) (@AddMonoid.toAddZeroClass.{0} (ZMod p) (ec73929_6895_1_11 p (@NonUnitalNonAssocSemiring.toAddCommMonoid.{0} (ZMod p) (ec73929_6895_1_88 p ec_h0))))) (ec73929_6895_1_196 B K H a p) :=
  fun (B K H : Real) (a : OAI.NumberTheory.EffectiveVojta.Jacobian.Gluing.Augmented B K H) (p : Nat) (ec_h0 : Fact (Nat.Prime p)) ↦ ec73929_6895_1_683 B K H a p ec_h0

omit g [Fact p.Prime] in
theorem ec73929_6895_1_773 :
    ∀ (B K H : Real) (a : OAI.NumberTheory.EffectiveVojta.Jacobian.Gluing.Augmented B K H) (p : Nat) (ec_h0 : Fact (Nat.Prime p)) {a₁ a₂ : @OAI.NumberTheory.ABC.Witt.WP.{0, 0} (@OAI.NumberTheory.EffectiveVojta.Jacobian.Gluing.Augmented.Axis B K H a) (ec73929_6895_1_39 B K H a) (ZMod p) (ec73929_6895_1_59 p ec_h0)} (f : @OAI.NumberTheory.ABC.Witt.WP.{0, 0} (@OAI.NumberTheory.EffectiveVojta.Jacobian.Gluing.Augmented.Axis B K H a) (ec73929_6895_1_39 B K H a) (ZMod p) (ec73929_6895_1_59 p ec_h0) → Prop), @Eq.{1} (@OAI.NumberTheory.ABC.Witt.WP.{0, 0} (@OAI.NumberTheory.EffectiveVojta.Jacobian.Gluing.Augmented.Axis B K H a) (ec73929_6895_1_39 B K H a) (ZMod p) (ec73929_6895_1_59 p ec_h0)) a₁ a₂ → @Eq.{1} Prop (f a₁) (f a₂) :=
  fun (B K H : Real) (a : OAI.NumberTheory.EffectiveVojta.Jacobian.Gluing.Augmented B K H) (p : Nat) (ec_h0 : Fact (Nat.Prime p)) ↦ @ec73929_6895_1_664 B K H a p ec_h0

omit g [Fact p.Prime] in
theorem ec73929_6895_1_782 :
    ∀ (B K H : Real) (a : OAI.NumberTheory.EffectiveVojta.Jacobian.Gluing.Augmented B K H) (p : Nat) (ec_h0 : Fact (Nat.Prime p)) {p_1 : @OAI.NumberTheory.ABC.Witt.WP.{0, 0} (@OAI.NumberTheory.EffectiveVojta.Jacobian.Gluing.Augmented.Axis B K H a) (ec73929_6895_1_39 B K H a) (ZMod p) (ec73929_6895_1_59 p ec_h0) → Prop} (w : @OAI.NumberTheory.ABC.Witt.WP.{0, 0} (@OAI.NumberTheory.EffectiveVojta.Jacobian.Gluing.Augmented.Axis B K H a) (ec73929_6895_1_39 B K H a) (ZMod p) (ec73929_6895_1_59 p ec_h0)), p_1 w → @Exists.{1} (@OAI.NumberTheory.ABC.Witt.WP.{0, 0} (@OAI.NumberTheory.EffectiveVojta.Jacobian.Gluing.Augmented.Axis B K H a) (ec73929_6895_1_39 B K H a) (ZMod p) (ec73929_6895_1_59 p ec_h0)) p_1 :=
  fun (B K H : Real) (a : OAI.NumberTheory.EffectiveVojta.Jacobian.Gluing.Augmented B K H) (p : Nat) (ec_h0 : Fact (Nat.Prime p)) ↦ @ec73929_6895_1_682 B K H a p ec_h0

omit g [Fact p.Prime] in
theorem ec73929_6895_1_783 :
    ∀ (B K H : Real) (a : OAI.NumberTheory.EffectiveVojta.Jacobian.Gluing.Augmented B K H) (p : Nat) (ec_h0 : Fact (Nat.Prime p)) {p_1 : @OAI.NumberTheory.ABC.Witt.WP.{0, 0} (@OAI.NumberTheory.EffectiveVojta.Jacobian.Gluing.Augmented.Axis B K H a) (ec73929_6895_1_39 B K H a) (ZMod p) (ec73929_6895_1_59 p ec_h0) → Prop} (h : @Exists.{1} (@OAI.NumberTheory.ABC.Witt.WP.{0, 0} (@OAI.NumberTheory.EffectiveVojta.Jacobian.Gluing.Augmented.Axis B K H a) (ec73929_6895_1_39 B K H a) (ZMod p) (ec73929_6895_1_59 p ec_h0)) fun (x : @OAI.NumberTheory.ABC.Witt.WP.{0, 0} (@OAI.NumberTheory.EffectiveVojta.Jacobian.Gluing.Augmented.Axis B K H a) (ec73929_6895_1_39 B K H a) (ZMod p) (ec73929_6895_1_59 p ec_h0)) ↦ p_1 x), p_1 (@Classical.choose.{1} (@OAI.NumberTheory.ABC.Witt.WP.{0, 0} (@OAI.NumberTheory.EffectiveVojta.Jacobian.Gluing.Augmented.Axis B K H a) (ec73929_6895_1_39 B K H a) (ZMod p) (ec73929_6895_1_59 p ec_h0)) p_1 h) :=
  fun (B K H : Real) (a : OAI.NumberTheory.EffectiveVojta.Jacobian.Gluing.Augmented B K H) (p : Nat) (ec_h0 : Fact (Nat.Prime p)) ↦ @ec73929_6895_1_693 B K H a p ec_h0

omit g [Fact p.Prime] in
theorem ec73929_6895_1_847 :
    ∀ (B K H : Real) (a : OAI.NumberTheory.EffectiveVojta.Jacobian.Gluing.Augmented B K H) (p : Nat) {D E : Real} {f : @OAI.NumberTheory.ABC.Witt.WP.{0, 0} (@OAI.NumberTheory.EffectiveVojta.Jacobian.Gluing.Augmented.Axis B K H a) (ec73929_6895_1_39 B K H a) (ZMod p) (@CommRing.toCommSemiring.{0} (ZMod p) (ZMod.commRing p))}, @OAI.NumberTheory.EffectiveVojta.Jacobian.Gluing.DegreeEnergyBounds (ec73929_6895_1_39 B K H a) p (@OAI.NumberTheory.EffectiveVojta.Jacobian.Gluing.Augmented.Axis B K H a) D E f → @OAI.NumberTheory.ABC.Witt.Deg.{0, 0} (Prod.{0, 0} (@OAI.NumberTheory.EffectiveVojta.Jacobian.Gluing.Augmented.Axis B K H a) (Fin (ec73929_6895_1_39 B K H a))) (ZMod p) (@CommRing.toCommSemiring.{0} (ZMod p) (ZMod.commRing p)) (@OAI.NumberTheory.ABC.Witt.energy.{0} (ec73929_6895_1_39 B K H a) (@OAI.NumberTheory.EffectiveVojta.Jacobian.Gluing.Augmented.Axis B K H a) p) (@HMul.hMul.{0, 0, 0} Real Real Real (@instHMul.{0} Real Real.instMul) E (@Nat.cast.{0} Real Real.instNatCast (OAI.NumberTheory.EffectiveVojta.Jacobian.Gluing.lastWeight p (ec73929_6895_1_39 B K H a)))) f :=
  fun (B K H : Real) (a : OAI.NumberTheory.EffectiveVojta.Jacobian.Gluing.Augmented B K H) (p : Nat) ↦ @ec73929_6895_1_746 B K H a p

omit g [Fact p.Prime] in
theorem ec73929_6895_1_849 :
    ∀ (B K H : Real) (a : OAI.NumberTheory.EffectiveVojta.Jacobian.Gluing.Augmented B K H) (p : Nat) {D E D' E' : Real} {f : @OAI.NumberTheory.ABC.Witt.WP.{0, 0} (@OAI.NumberTheory.EffectiveVojta.Jacobian.Gluing.Augmented.Axis B K H a) (ec73929_6895_1_39 B K H a) (ZMod p) (@CommRing.toCommSemiring.{0} (ZMod p) (ZMod.commRing p))}, @OAI.NumberTheory.EffectiveVojta.Jacobian.Gluing.DegreeEnergyBounds (ec73929_6895_1_39 B K H a) p (@OAI.NumberTheory.EffectiveVojta.Jacobian.Gluing.Augmented.Axis B K H a) D E f → @LE.le.{0} Real Real.instLE D D' → @LE.le.{0} Real Real.instLE E E' → @OAI.NumberTheory.EffectiveVojta.Jacobian.Gluing.DegreeEnergyBounds (ec73929_6895_1_39 B K H a) p (@OAI.NumberTheory.EffectiveVojta.Jacobian.Gluing.Augmented.Axis B K H a) D' E' f :=
  fun (B K H : Real) (a : OAI.NumberTheory.EffectiveVojta.Jacobian.Gluing.Augmented B K H) (p : Nat) ↦ @ec73929_6895_1_750 B K H a p

omit g [Fact p.Prime] in
theorem ec73929_6895_1_854 :
    ∀ (B K H : Real) (a : OAI.NumberTheory.EffectiveVojta.Jacobian.Gluing.Augmented B K H) (p : Nat) {D E : Real} {f : @OAI.NumberTheory.ABC.Witt.WP.{0, 0} (@OAI.NumberTheory.EffectiveVojta.Jacobian.Gluing.Augmented.Axis B K H a) (ec73929_6895_1_39 B K H a) (ZMod p) (@CommRing.toCommSemiring.{0} (ZMod p) (ZMod.commRing p))}, @OAI.NumberTheory.EffectiveVojta.Jacobian.Gluing.DegreeEnergyBounds (ec73929_6895_1_39 B K H a) p (@OAI.NumberTheory.EffectiveVojta.Jacobian.Gluing.Augmented.Axis B K H a) D E f → @OAI.NumberTheory.ABC.Witt.Deg.{0, 0} (Prod.{0, 0} (@OAI.NumberTheory.EffectiveVojta.Jacobian.Gluing.Augmented.Axis B K H a) (Fin (ec73929_6895_1_39 B K H a))) (ZMod p) (@CommRing.toCommSemiring.{0} (ZMod p) (ZMod.commRing p)) (@OAI.NumberTheory.ABC.Witt.wt.{0} (ec73929_6895_1_39 B K H a) (@OAI.NumberTheory.EffectiveVojta.Jacobian.Gluing.Augmented.Axis B K H a) p) (@HMul.hMul.{0, 0, 0} Real Real Real (@instHMul.{0} Real Real.instMul) D (@Nat.cast.{0} Real Real.instNatCast (OAI.NumberTheory.EffectiveVojta.Jacobian.Gluing.lastWeight p (ec73929_6895_1_39 B K H a)))) f :=
  fun (B K H : Real) (a : OAI.NumberTheory.EffectiveVojta.Jacobian.Gluing.Augmented B K H) (p : Nat) ↦ @ec73929_6895_1_755 B K H a p

omit g [Fact p.Prime] in
theorem ec73929_6895_1_859 :
    ∀ (B K H : Real) (a : OAI.NumberTheory.EffectiveVojta.Jacobian.Gluing.Augmented B K H) (p : Nat) {a₁ a₂ : @OAI.NumberTheory.ABC.Witt.WP.{0, 0} (@OAI.NumberTheory.EffectiveVojta.Jacobian.Gluing.Augmented.Axis B K H a) (ec73929_6895_1_39 B K H a) (ZMod p) (ec73929_6895_1_35 p)} (f : @OAI.NumberTheory.ABC.Witt.WP.{0, 0} (@OAI.NumberTheory.EffectiveVojta.Jacobian.Gluing.Augmented.Axis B K H a) (ec73929_6895_1_39 B K H a) (ZMod p) (ec73929_6895_1_35 p) → Prop), @Eq.{1} (@OAI.NumberTheory.ABC.Witt.WP.{0, 0} (@OAI.NumberTheory.EffectiveVojta.Jacobian.Gluing.Augmented.Axis B K H a) (ec73929_6895_1_39 B K H a) (ZMod p) (ec73929_6895_1_35 p)) a₁ a₂ → @Eq.{1} Prop (f a₁) (f a₂) :=
  fun (B K H : Real) (a : OAI.NumberTheory.EffectiveVojta.Jacobian.Gluing.Augmented B K H) (p : Nat) ↦ @ec73929_6895_1_747 B K H a p

omit g [Fact p.Prime] in
theorem ec73929_6895_1_862 :
    ∀ (B K H : Real) (a : OAI.NumberTheory.EffectiveVojta.Jacobian.Gluing.Augmented B K H) (p : Nat) {D E : Real} {α : Type} (inst : Fintype.{0} α) {F : α → @OAI.NumberTheory.ABC.Witt.WP.{0, 0} (@OAI.NumberTheory.EffectiveVojta.Jacobian.Gluing.Augmented.Axis B K H a) (ec73929_6895_1_39 B K H a) (ZMod p) (@CommRing.toCommSemiring.{0} (ZMod p) (ZMod.commRing p))}, (∀ (i : α), @OAI.NumberTheory.EffectiveVojta.Jacobian.Gluing.DegreeEnergyBounds (ec73929_6895_1_39 B K H a) p (@OAI.NumberTheory.EffectiveVojta.Jacobian.Gluing.Augmented.Axis B K H a) D E (F i)) → @OAI.NumberTheory.EffectiveVojta.Jacobian.Gluing.DegreeEnergyBounds (ec73929_6895_1_39 B K H a) p (@OAI.NumberTheory.EffectiveVojta.Jacobian.Gluing.Augmented.Axis B K H a) D E (@Finset.sum.{0, 0} α (@OAI.NumberTheory.ABC.Witt.WP.{0, 0} (@OAI.NumberTheory.EffectiveVojta.Jacobian.Gluing.Augmented.Axis B K H a) (ec73929_6895_1_39 B K H a) (ZMod p) (@CommRing.toCommSemiring.{0} (ZMod p) (ZMod.commRing p))) (@AddMonoidAlgebra.instAddCommMonoid.{0, 0} (ZMod p) (@Finsupp.{0, 0} (Prod.{0, 0} (@OAI.NumberTheory.EffectiveVojta.Jacobian.Gluing.Augmented.Axis B K H a) (Fin (ec73929_6895_1_39 B K H a))) Nat (@MulZeroClass.toZero.{0} Nat Nat.instMulZeroClass)) (@CommSemiring.toSemiring.{0} (ZMod p) (@CommRing.toCommSemiring.{0} (ZMod p) (ZMod.commRing p)))) (@Finset.univ.{0} α inst) fun (i : α) ↦ F i) :=
  fun (B K H : Real) (a : OAI.NumberTheory.EffectiveVojta.Jacobian.Gluing.Augmented B K H) (p : Nat) ↦ @ec73929_6895_1_745 B K H a p

omit g [Fact p.Prime] in
theorem ec73929_6895_1_864 :
    ∀ (B K H : Real) (a : OAI.NumberTheory.EffectiveVojta.Jacobian.Gluing.Augmented B K H) (p : Nat) (ec_h0 : Fact (Nat.Prime p)) {a₁ a₂ : @OAI.NumberTheory.ABC.Witt.WP.{0, 0} (@OAI.NumberTheory.EffectiveVojta.Jacobian.Gluing.Augmented.Axis B K H a) (ec73929_6895_1_39 B K H a) (ZMod p) (ec73929_6895_1_59 p ec_h0)} (f : @OAI.NumberTheory.ABC.Witt.WP.{0, 0} (@OAI.NumberTheory.EffectiveVojta.Jacobian.Gluing.Augmented.Axis B K H a) (ec73929_6895_1_39 B K H a) (ZMod p) (ec73929_6895_1_59 p ec_h0) → Prop), @Eq.{1} (@OAI.NumberTheory.ABC.Witt.WP.{0, 0} (@OAI.NumberTheory.EffectiveVojta.Jacobian.Gluing.Augmented.Axis B K H a) (ec73929_6895_1_39 B K H a) (ZMod p) (ec73929_6895_1_59 p ec_h0)) a₁ a₂ → @Eq.{1} Prop (f a₁) (f a₂) :=
  fun (B K H : Real) (a : OAI.NumberTheory.EffectiveVojta.Jacobian.Gluing.Augmented B K H) (p : Nat) (ec_h0 : Fact (Nat.Prime p)) ↦ @ec73929_6895_1_773 B K H a p ec_h0

omit g [Fact p.Prime] in
theorem ec73929_6895_1_872 :
    ∀ (B K H : Real) (a : OAI.NumberTheory.EffectiveVojta.Jacobian.Gluing.Augmented B K H) (p : Nat) (ec_h0 : Fact (Nat.Prime p)) {p_1 : @OAI.NumberTheory.ABC.Witt.WP.{0, 0} (@OAI.NumberTheory.EffectiveVojta.Jacobian.Gluing.Augmented.Axis B K H a) (ec73929_6895_1_39 B K H a) (ZMod p) (ec73929_6895_1_59 p ec_h0) → Prop} (w : @OAI.NumberTheory.ABC.Witt.WP.{0, 0} (@OAI.NumberTheory.EffectiveVojta.Jacobian.Gluing.Augmented.Axis B K H a) (ec73929_6895_1_39 B K H a) (ZMod p) (ec73929_6895_1_59 p ec_h0)), p_1 w → @Exists.{1} (@OAI.NumberTheory.ABC.Witt.WP.{0, 0} (@OAI.NumberTheory.EffectiveVojta.Jacobian.Gluing.Augmented.Axis B K H a) (ec73929_6895_1_39 B K H a) (ZMod p) (ec73929_6895_1_59 p ec_h0)) p_1 :=
  fun (B K H : Real) (a : OAI.NumberTheory.EffectiveVojta.Jacobian.Gluing.Augmented B K H) (p : Nat) (ec_h0 : Fact (Nat.Prime p)) ↦ @ec73929_6895_1_782 B K H a p ec_h0

omit g [Fact p.Prime] in
theorem ec73929_6895_1_894 :
    ∀ (B K H : Real) (a : OAI.NumberTheory.EffectiveVojta.Jacobian.Gluing.Augmented B K H) (p : Nat) (ec_h0 : Fact (Nat.Prime p)), @NonUnitalAlgHomClass.{0, 0, 0, 0} (@AlgHom.{0, 0, 0} (ZMod p) (@OAI.NumberTheory.ABC.Witt.WP.{0, 0} (Option.{0} (@OAI.NumberTheory.EffectiveVojta.Jacobian.Gluing.Augmented.ι B K H a)) (ec73929_6895_1_39 B K H a) (ZMod p) (ec73929_6895_1_59 p ec_h0)) (@OAI.NumberTheory.ABC.Witt.WP.{0, 0} (@OAI.NumberTheory.EffectiveVojta.Jacobian.Gluing.Augmented.Axis B K H a) (ec73929_6895_1_39 B K H a) (ZMod p) (ec73929_6895_1_59 p ec_h0)) (ec73929_6895_1_59 p ec_h0) (ec73929_6895_1_155 B K H a p ec_h0) (ec73929_6895_1_151 B K H a p ec_h0) (ec73929_6895_1_181 B K H a p ec_h0) (ec73929_6895_1_178 B K H a p ec_h0)) (ZMod p) (@OAI.NumberTheory.ABC.Witt.WP.{0, 0} (Option.{0} (@OAI.NumberTheory.EffectiveVojta.Jacobian.Gluing.Augmented.ι B K H a)) (ec73929_6895_1_39 B K H a) (ZMod p) (ec73929_6895_1_59 p ec_h0)) (@OAI.NumberTheory.ABC.Witt.WP.{0, 0} (@OAI.NumberTheory.EffectiveVojta.Jacobian.Gluing.Augmented.Axis B K H a) (ec73929_6895_1_39 B K H a) (ZMod p) (ec73929_6895_1_59 p ec_h0)) (@Semiring.toMonoid.{0} (ZMod p) (@CommSemiring.toSemiring.{0} (ZMod p) (ec73929_6895_1_59 p ec_h0))) (@NonAssocSemiring.toNonUnitalNonAssocSemiring.{0} (@OAI.NumberTheory.ABC.Witt.WP.{0, 0} (Option.{0} (@OAI.NumberTheory.EffectiveVojta.Jacobian.Gluing.Augmented.ι B K H a)) (ec73929_6895_1_39 B K H a) (ZMod p) (ec73929_6895_1_59 p ec_h0)) (@Semiring.toNonAssocSemiring.{0} (@OAI.NumberTheory.ABC.Witt.WP.{0, 0} (Option.{0} (@OAI.NumberTheory.EffectiveVojta.Jacobian.Gluing.Augmented.ι B K H a)) (ec73929_6895_1_39 B K H a) (ZMod p) (ec73929_6895_1_59 p ec_h0)) (ec73929_6895_1_155 B K H a p ec_h0))) (@NonAssocSemiring.toNonUnitalNonAssocSemiring.{0} (@OAI.NumberTheory.ABC.Witt.WP.{0, 0} (@OAI.NumberTheory.EffectiveVojta.Jacobian.Gluing.Augmented.Axis B K H a) (ec73929_6895_1_39 B K H a) (ZMod p) (ec73929_6895_1_59 p ec_h0)) (@Semiring.toNonAssocSemiring.{0} (@OAI.NumberTheory.ABC.Witt.WP.{0, 0} (@OAI.NumberTheory.EffectiveVojta.Jacobian.Gluing.Augmented.Axis B K H a) (ec73929_6895_1_39 B K H a) (ZMod p) (ec73929_6895_1_59 p ec_h0)) (ec73929_6895_1_151 B K H a p ec_h0))) (@Module.toDistribMulAction.{0, 0} (ZMod p) (@OAI.NumberTheory.ABC.Witt.WP.{0, 0} (Option.{0} (@OAI.NumberTheory.EffectiveVojta.Jacobian.Gluing.Augmented.ι B K H a)) (ec73929_6895_1_39 B K H a) (ZMod p) (ec73929_6895_1_59 p ec_h0)) (@CommSemiring.toSemiring.{0} (ZMod p) (ec73929_6895_1_59 p ec_h0)) (@Semiring.toAddCommMonoid.{0} (@OAI.NumberTheory.ABC.Witt.WP.{0, 0} (Option.{0} (@OAI.NumberTheory.EffectiveVojta.Jacobian.Gluing.Augmented.ι B K H a)) (ec73929_6895_1_39 B K H a) (ZMod p) (ec73929_6895_1_59 p ec_h0)) (ec73929_6895_1_155 B K H a p ec_h0)) (@Algebra.toModule.{0, 0} (ZMod p) (@OAI.NumberTheory.ABC.Witt.WP.{0, 0} (Option.{0} (@OAI.NumberTheory.EffectiveVojta.Jacobian.Gluing.Augmented.ι B K H a)) (ec73929_6895_1_39 B K H a) (ZMod p) (ec73929_6895_1_59 p ec_h0)) (ec73929_6895_1_59 p ec_h0) (ec73929_6895_1_155 B K H a p ec_h0) (ec73929_6895_1_181 B K H a p ec_h0))) (@Module.toDistribMulAction.{0, 0} (ZMod p) (@OAI.NumberTheory.ABC.Witt.WP.{0, 0} (@OAI.NumberTheory.EffectiveVojta.Jacobian.Gluing.Augmented.Axis B K H a) (ec73929_6895_1_39 B K H a) (ZMod p) (ec73929_6895_1_59 p ec_h0)) (@CommSemiring.toSemiring.{0} (ZMod p) (ec73929_6895_1_59 p ec_h0)) (@Semiring.toAddCommMonoid.{0} (@OAI.NumberTheory.ABC.Witt.WP.{0, 0} (@OAI.NumberTheory.EffectiveVojta.Jacobian.Gluing.Augmented.Axis B K H a) (ec73929_6895_1_39 B K H a) (ZMod p) (ec73929_6895_1_59 p ec_h0)) (ec73929_6895_1_151 B K H a p ec_h0)) (@Algebra.toModule.{0, 0} (ZMod p) (@OAI.NumberTheory.ABC.Witt.WP.{0, 0} (@OAI.NumberTheory.EffectiveVojta.Jacobian.Gluing.Augmented.Axis B K H a) (ec73929_6895_1_39 B K H a) (ZMod p) (ec73929_6895_1_59 p ec_h0)) (ec73929_6895_1_59 p ec_h0) (ec73929_6895_1_151 B K H a p ec_h0) (ec73929_6895_1_178 B K H a p ec_h0))) (ec73929_6895_1_210 B K H a p ec_h0) :=
  fun (B K H : Real) (a : OAI.NumberTheory.EffectiveVojta.Jacobian.Gluing.Augmented B K H) (p : Nat) (ec_h0 : Fact (Nat.Prime p)) ↦ ec73929_6895_1_759 B K H a p ec_h0

omit g [Fact p.Prime] in
theorem ec73929_6895_1_896 :
    ∀ (B K H : Real) (a : OAI.NumberTheory.EffectiveVojta.Jacobian.Gluing.Augmented B K H) (p : Nat) (ec_h0 : Fact (Nat.Prime p)), @AddMonoidHomClass.{0, 0, 0} (@AlgHom.{0, 0, 0} (ZMod p) (@OAI.NumberTheory.ABC.Witt.WP.{0, 0} (@OAI.NumberTheory.EffectiveVojta.Jacobian.Gluing.Augmented.Axis B K H a) (ec73929_6895_1_39 B K H a) (ZMod p) (ec73929_6895_1_35 p)) (ZMod p) (ec73929_6895_1_35 p) (ec73929_6895_1_143 B K H a p) (ec73929_6895_1_55 p) (ec73929_6895_1_166 B K H a p) (ec73929_6895_1_54 p)) (@OAI.NumberTheory.ABC.Witt.WP.{0, 0} (@OAI.NumberTheory.EffectiveVojta.Jacobian.Gluing.Augmented.Axis B K H a) (ec73929_6895_1_39 B K H a) (ZMod p) (ec73929_6895_1_35 p)) (ZMod p) (@AddZeroClass.toAddZero.{0} (@OAI.NumberTheory.ABC.Witt.WP.{0, 0} (@OAI.NumberTheory.EffectiveVojta.Jacobian.Gluing.Augmented.Axis B K H a) (ec73929_6895_1_39 B K H a) (ZMod p) (ec73929_6895_1_35 p)) (@AddMonoid.toAddZeroClass.{0} (@OAI.NumberTheory.ABC.Witt.WP.{0, 0} (@OAI.NumberTheory.EffectiveVojta.Jacobian.Gluing.Augmented.Axis B K H a) (ec73929_6895_1_39 B K H a) (ZMod p) (ec73929_6895_1_35 p)) (@AddCommMonoid.toAddMonoid.{0} (@OAI.NumberTheory.ABC.Witt.WP.{0, 0} (@OAI.NumberTheory.EffectiveVojta.Jacobian.Gluing.Augmented.Axis B K H a) (ec73929_6895_1_39 B K H a) (ZMod p) (ec73929_6895_1_35 p)) (@NonUnitalNonAssocSemiring.toAddCommMonoid.{0} (@OAI.NumberTheory.ABC.Witt.WP.{0, 0} (@OAI.NumberTheory.EffectiveVojta.Jacobian.Gluing.Augmented.Axis B K H a) (ec73929_6895_1_39 B K H a) (ZMod p) (ec73929_6895_1_35 p)) (ec73929_6895_1_185 B K H a p))))) (@AddZeroClass.toAddZero.{0} (ZMod p) (@AddMonoid.toAddZeroClass.{0} (ZMod p) (ec73929_6895_1_11 p (@NonUnitalNonAssocSemiring.toAddCommMonoid.{0} (ZMod p) (ec73929_6895_1_88 p ec_h0))))) (ec73929_6895_1_196 B K H a p) :=
  fun (B K H : Real) (a : OAI.NumberTheory.EffectiveVojta.Jacobian.Gluing.Augmented B K H) (p : Nat) (ec_h0 : Fact (Nat.Prime p)) ↦ ec73929_6895_1_770 B K H a p ec_h0

omit g [Fact p.Prime] in
theorem ec73929_6895_1_898 :
    ∀ (B K H : Real) (a : OAI.NumberTheory.EffectiveVojta.Jacobian.Gluing.Augmented B K H) (p : Nat) (ec_h0 : Fact (Nat.Prime p)) {p_1 : @OAI.NumberTheory.ABC.Witt.WP.{0, 0} (@OAI.NumberTheory.EffectiveVojta.Jacobian.Gluing.Augmented.Axis B K H a) (ec73929_6895_1_39 B K H a) (ZMod p) (ec73929_6895_1_59 p ec_h0) → Prop} (h : @Exists.{1} (@OAI.NumberTheory.ABC.Witt.WP.{0, 0} (@OAI.NumberTheory.EffectiveVojta.Jacobian.Gluing.Augmented.Axis B K H a) (ec73929_6895_1_39 B K H a) (ZMod p) (ec73929_6895_1_59 p ec_h0)) fun (x : @OAI.NumberTheory.ABC.Witt.WP.{0, 0} (@OAI.NumberTheory.EffectiveVojta.Jacobian.Gluing.Augmented.Axis B K H a) (ec73929_6895_1_39 B K H a) (ZMod p) (ec73929_6895_1_59 p ec_h0)) ↦ p_1 x), p_1 (@Classical.choose.{1} (@OAI.NumberTheory.ABC.Witt.WP.{0, 0} (@OAI.NumberTheory.EffectiveVojta.Jacobian.Gluing.Augmented.Axis B K H a) (ec73929_6895_1_39 B K H a) (ZMod p) (ec73929_6895_1_59 p ec_h0)) p_1 h) :=
  fun (B K H : Real) (a : OAI.NumberTheory.EffectiveVojta.Jacobian.Gluing.Augmented B K H) (p : Nat) (ec_h0 : Fact (Nat.Prime p)) ↦ @ec73929_6895_1_783 B K H a p ec_h0

end Augmented

end OAI.NumberTheory.EffectiveVojta.Jacobian.Gluing
end
end

section
-- module Solutions.OAIQ844VE.EffectiveVojta_Obstruction_TransportParameters
attribute [-instance] _root_.AlgebraicGeometry.AffineSpace.instSmoothOverSchemeInferInstanceOverClass_solutions _root_.AlgebraicGeometry.IsSchemeTheoreticallyDominant.instToImage_solutions _root_.AlgebraicGeometry.Scheme.IdealSheafData.instIsIntegralSubschemeVanishingIdealClosureCarrierCarrierCommRingCatSingletonSet_solutions _root_.AlgebraicGeometry.Scheme.IdealSheafData.instIsReducedSubschemeVanishingIdeal_solutions _root_.AlgebraicGeometry.flat_fromSpecStalk _root_.DualNumber.localRing _root_.OAI.NumberTheory.Transcendence.Deep.instPreservesLimitsOfShapeArrowLeftFunc_solutions _root_.OAI.NumberTheory.Transcendence.Deep.instPreservesLimitsOfShapeArrowRightFunc_solutions _root_.OAI.NumberTheory.Transcendence.GA.Piece.instNatCastDeg0 _root_.OAI.NumberTheory.Transcendence.GA.Piece.instPowDeg0Nat _root_.OAI.NumberTheory.Transcendence.PrelogSh.instPowOverNat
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

variable {P} {ι : Type} [Fintype ι]

variable {x y z : ι → Mask P} {R S : Matrix ι ι ℤ} {d e : ℝ} {C : Setup P} {i : Label P}

lemma length_bound (P : ProbeParameters) :
    (wordLength P.s : ℝ) ≤ exp ((P.s : ℝ)^2) :=
  boxTheorems.wordLength_le (s_min P)

end OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport
end
end
end

section
-- module Solutions.OAIQ844VE.EffectiveVojta_Obstruction_HermiteCost
attribute [-instance] _root_.AlgebraicGeometry.AffineSpace.instSmoothOverSchemeInferInstanceOverClass_solutions _root_.AlgebraicGeometry.IsSchemeTheoreticallyDominant.instToImage_solutions _root_.AlgebraicGeometry.Scheme.IdealSheafData.instIsIntegralSubschemeVanishingIdealClosureCarrierCarrierCommRingCatSingletonSet_solutions _root_.AlgebraicGeometry.Scheme.IdealSheafData.instIsReducedSubschemeVanishingIdeal_solutions _root_.AlgebraicGeometry.flat_fromSpecStalk _root_.DualNumber.localRing _root_.OAI.NumberTheory.ABC.Scale.instNeZeroNatMstar _root_.OAI.NumberTheory.ABC.Scale.instNeZeroNatN _root_.OAI.NumberTheory.ABC.Scale.instNeZeroNatN_1 _root_.OAI.NumberTheory.EffectiveVojta.ManySortedModel.Cost.instLattice _root_.OAI.NumberTheory.EffectiveVojta.ManySortedModel.instCommRingZ _root_.OAI.NumberTheory.EffectiveVojta.ManySortedModel.instLinearOrderN _root_.OAI.NumberTheory.EffectiveVojta.ManySortedModel.instLinearOrderQ _root_.OAI.NumberTheory.EffectiveVojta.ManySortedModel.instLinearOrderR _root_.OAI.NumberTheory.EffectiveVojta.ManySortedModel.instLinearOrderZ _root_.OAI.NumberTheory.Transcendence.Deep.instPreservesLimitsOfShapeArrowLeftFunc_solutions _root_.OAI.NumberTheory.Transcendence.Deep.instPreservesLimitsOfShapeArrowRightFunc_solutions _root_.OAI.NumberTheory.Transcendence.GA.Piece.instCommRingDeg0 _root_.OAI.NumberTheory.Transcendence.GA.Piece.instIntCastDeg0 _root_.OAI.NumberTheory.Transcendence.GA.Piece.instMulDeg0 _root_.OAI.NumberTheory.Transcendence.GA.Piece.instNatCastDeg0 _root_.OAI.NumberTheory.Transcendence.GA.Piece.instOneDeg0 _root_.OAI.NumberTheory.Transcendence.GA.Piece.instPowDeg0Nat _root_.OAI.NumberTheory.Transcendence.PrelogSh.instPowOverNat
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

variable {P : ProbeParameters}

/-- Sampling pattern and move guarantees. The helper can simulate
a target shift for which it is using a smaller representative, or
(when moving by a shift divisible by its prime) the identity. -/
structure SamplingPattern (C : Setup P) (f : ℝ) where
  J : Type
  [fin : Fintype J]
  [dec : DecidableEq J]
  [nonempty : Nonempty J]
  card : Fintype.card J ≤ C.q ^ 2
  node : J → ℤ
  small (j : J) : |(node j : ℝ)| ≤ exp (3 * P.X)
  mat : ℤ → Matrix J J ℤ
  star (k : Fin P.s) (g : Mask P) (t : ℤ) :
    |(t : ℝ)| ≤ exp (f ^ 100 * P.H) →
      BoundedTransport C P.star
        (fun j => g * simple k (node j))
        (fun j => g * simple k (t + node j)) (mat t) (f ^ 4)
  helper (i : Label P) (hi : i ≠ P.star)
      (k : Fin P.s) (g : Mask P) (t₀ t : ℤ) {R₀ : Matrix J J ℤ} :
    |(t : ℝ)| ≤ exp (span P 360) →
    (P.prime i : ℤ) ∣ t₀ - t →
    (R₀ = mat t₀ ∨ t₀ = 0 ∧ R₀ = 1) →
      ∃ R, BoundedTransport C i
        (fun j => g * simple k (node j))
        (fun j => g * simple k (t + node j)) R (f ^ 4) ∧
      red (C.modulus i) R = red (C.modulus i) R₀

attribute [instance] SamplingPattern.fin SamplingPattern.dec SamplingPattern.nonempty

end

open Hermite Filter

variable {P : ProbeParameters} {C : Setup P} {f : ℝ} {m ν : ℕ}

/-- Coarse slot count ranges. -/
def Count (C : Setup P) (f : ℝ) (m ν : ℕ) : Prop :=
  10 / f ^ 10 ≤ m ∧ (m : ℝ) ≤ 20 / f ^ 10 ∧
  f ^ 5 * C.q / 2 ≤ ν ∧ (ν : ℝ) ≤ f ^ 5 * C.q

@[reducible] noncomputable def ec85815_2805_1_3 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 20022506820730976) (nat_lit 1)

@[reducible] noncomputable def ec85815_2805_1_5 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 4000004) (nat_lit 1)

@[reducible] noncomputable def ec85815_2805_1_7 :
    OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters → Real :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) ↦ OAI.NumberTheory.ABC.Scale.S (OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters.σ P)

@[reducible] noncomputable def ec85815_2805_1_9 :
    (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) → OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.Setup P → Nat :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (C : OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.Setup P) ↦ @OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.Setup.q P C

@[reducible] noncomputable def ec85815_2805_1_18 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 44) (nat_lit 1)

@[reducible] noncomputable def ec85815_2805_1_21 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 12) (nat_lit 1)

@[reducible] noncomputable def ec85815_2805_1_24 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 1312195009781985093353500) (nat_lit 1)

@[reducible] noncomputable def ec85815_2805_1_29 :
    OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters → Real :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.false (OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters.H P)

@[reducible] noncomputable def ec85815_2805_1_30 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 20022506820730976) ec85815_2805_1_3

@[reducible] noncomputable def ec85815_2805_1_31 :
    OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters → Real :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) ↦ ec85815_2805_1_17 (OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters.s P)

@[reducible] noncomputable def ec85815_2805_1_32 :
    OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters → Real :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.false (ec85815_2805_1_7 P)

@[reducible] noncomputable def ec85815_2805_1_35 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 4000004) ec85815_2805_1_5

@[reducible] noncomputable def ec85815_2805_1_36 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 44) ec85815_2805_1_18

@[reducible] noncomputable def ec85815_2805_1_38 :
    OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters → Real :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) ↦ ec85815_2805_1_1 (OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters.X P)

@[reducible] noncomputable def ec85815_2805_1_41 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 12) ec85815_2805_1_21

@[reducible] noncomputable def ec85815_2805_1_42 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 1312195009781985093353500) ec85815_2805_1_24

@[reducible] noncomputable def ec85815_2805_1_46 :
    (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) → OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.Setup P → Real :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (C : OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.Setup P) ↦ ec85815_2805_1_17 (ec85815_2805_1_9 P C)

@[reducible] noncomputable def ec85815_2805_1_58 :
    OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters → Real :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale (nat_lit 230) (ec85815_2805_1_32 P)

@[reducible] noncomputable def ec85815_2805_1_62 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 20022506820730976) ec85815_2805_1_30

@[reducible] noncomputable def ec85815_2805_1_64 :
    OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters → Real :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.false (ec85815_2805_1_31 P)

@[reducible] noncomputable def ec85815_2805_1_65 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 1312195009781985093353500) ec85815_2805_1_42

@[reducible] noncomputable def ec85815_2805_1_66 :
    (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) → OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.Setup P → Real :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (C : OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.Setup P) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.false (ec85815_2805_1_46 P C)

@[reducible] noncomputable def ec85815_2805_1_70 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 1312195009781985093353500) ec85815_2805_1_65

@[reducible] noncomputable def ec85815_2805_1_77 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 20022506820730976) ec85815_2805_1_62

@[reducible] noncomputable def ec85815_2805_1_82 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 1312195009781985093353500) ec85815_2805_1_70

@[reducible] noncomputable def ec85815_2805_1_83 :
    OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 4000004) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 4000004) (nat_lit 1)) :=
  @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 4000004) (nat_lit 1) ec85815_2805_1_52 (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.nil (nat_lit 4000004))

@[reducible] noncomputable def ec85815_2805_1_85 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 20022506820730976) ec85815_2805_1_77

@[reducible] noncomputable def ec85815_2805_1_86 :
    OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 1312195009781985093353500) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 1312195009781985093353500) (nat_lit 1)) :=
  @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 1312195009781985093353500) (nat_lit 1) ec85815_2805_1_52 (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.nil (nat_lit 1312195009781985093353500))

@[reducible] noncomputable def ec85815_2805_1_87 :
    OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 20022506820730976) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 20022506820730976) (nat_lit 1)) :=
  @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 20022506820730976) (nat_lit 1) ec85815_2805_1_52 (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.nil (nat_lit 20022506820730976))

@[reducible] noncomputable def ec85815_2805_1_94 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 20022506820730976) ec85815_2805_1_85

@[reducible] noncomputable def ec85815_2805_1_96 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 1312195009781985093353500) ec85815_2805_1_82

@[reducible] noncomputable def ec85815_2805_1_98 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 20022506820730976) ec85815_2805_1_94

@[reducible] noncomputable def ec85815_2805_1_99 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 1312195009781985093353500) ec85815_2805_1_96

@[reducible] noncomputable def ec85815_2805_1_100 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 20022506820730976) ec85815_2805_1_98

@[reducible] noncomputable def ec85815_2805_1_101 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 1312195009781985093353500) ec85815_2805_1_99

@[reducible] noncomputable def ec85815_2805_1_105 :
    Real :=
  @OfNat.ofNat.{0} Real (nat_lit 10) (@instOfNatAtLeastTwo.{0} Real (nat_lit 10) Real.instNatCast (@Nat.instAtLeastTwoHAddOfNat (@OfNat.ofNat.{0} Nat (nat_lit 9) (instOfNatNat (nat_lit 9))) (@Nat.instNeZeroSucc (@OfNat.ofNat.{0} Nat (nat_lit 8) (instOfNatNat (nat_lit 8))))))

@[reducible] noncomputable def ec85815_2805_1_106 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 1312195009781985093353500) ec85815_2805_1_101

@[reducible] noncomputable def ec85815_2805_1_107 :
    Real :=
  @OfNat.ofNat.{0} Real (nat_lit 2) (@instOfNatAtLeastTwo.{0} Real (nat_lit 2) Real.instNatCast (@Nat.instAtLeastTwoHAddOfNat (@OfNat.ofNat.{0} Nat (nat_lit 1) (instOfNatNat (nat_lit 1))) (@Nat.instNeZeroSucc (@OfNat.ofNat.{0} Nat (nat_lit 0) (instOfNatNat (nat_lit 0))))))

@[reducible] noncomputable def ec85815_2805_1_110 :
    Real :=
  @OfNat.ofNat.{0} Real (nat_lit 20) (@instOfNatAtLeastTwo.{0} Real (nat_lit 20) Real.instNatCast (@Nat.instAtLeastTwoHAddOfNat (@OfNat.ofNat.{0} Nat (nat_lit 19) (instOfNatNat (nat_lit 19))) (@Nat.instNeZeroSucc (@OfNat.ofNat.{0} Nat (nat_lit 18) (instOfNatNat (nat_lit 18))))))

@[reducible] noncomputable def ec85815_2805_1_112 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 20022506820730976) ec85815_2805_1_100

@[reducible] noncomputable def ec85815_2805_1_113 :
    OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters → Real :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) ↦ ec85815_2805_1_88 (OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters.H P) ec85815_2805_1_33

@[reducible] noncomputable def ec85815_2805_1_116 :
    OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters → Real :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) ↦ ec85815_2805_1_88 (ec85815_2805_1_7 P) ec85815_2805_1_40

@[reducible] noncomputable def ec85815_2805_1_118 :
    OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters → Real :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) ↦ Real.exp (ec85815_2805_1_113 P)

@[reducible] noncomputable def ec85815_2805_1_121 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 20022506820730976) ec85815_2805_1_112

@[reducible] noncomputable def ec85815_2805_1_122 :
    Real :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.false ec85815_2805_1_107

@[reducible] noncomputable def ec85815_2805_1_123 :
    OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters → Real :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg (ec85815_2805_1_116 P)

@[reducible] noncomputable def ec85815_2805_1_126 :
    OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters → Real :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.false (ec85815_2805_1_113 P)

@[reducible] noncomputable def ec85815_2805_1_127 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 1312195009781985093353500) ec85815_2805_1_106

@[reducible] noncomputable def ec85815_2805_1_128 :
    Real :=
  ec85815_2805_1_16 ec85815_2805_1_107

@[reducible] noncomputable def ec85815_2805_1_131 :
    OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters → Real :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.false (ec85815_2805_1_116 P)

@[reducible] noncomputable def ec85815_2805_1_132 :
    OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters → Real :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.false (ec85815_2805_1_118 P)

@[reducible] noncomputable def ec85815_2805_1_134 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 20022506820730976) ec85815_2805_1_121

@[reducible] noncomputable def ec85815_2805_1_135 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 1312195009781985093353500) ec85815_2805_1_127

@[reducible] noncomputable def ec85815_2805_1_139 :
    OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters → Real :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) ↦ ec85815_2805_1_1 (ec85815_2805_1_116 P)

@[reducible] noncomputable def ec85815_2805_1_141 :
    OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters → Real :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) ↦ Real.exp (ec85815_2805_1_139 P)

@[reducible] noncomputable def ec85815_2805_1_142 :
    OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters → Real :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale (nat_lit 65536) (ec85815_2805_1_131 P)

@[reducible] noncomputable def ec85815_2805_1_145 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 20022506820730976) ec85815_2805_1_134

@[reducible] noncomputable def ec85815_2805_1_146 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 1312195009781985093353500) ec85815_2805_1_135

@[reducible] noncomputable def ec85815_2805_1_147 :
    Real → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 44) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 44) (nat_lit 1)) :=
  fun (f : Real) ↦ @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 44) (nat_lit 1) (ec85815_2805_1_124 f) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.nil (nat_lit 44))

@[reducible] noncomputable def ec85815_2805_1_148 :
    OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters → Real :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.false (ec85815_2805_1_141 P)

@[reducible] noncomputable def ec85815_2805_1_149 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 20022506820730976) ec85815_2805_1_145

@[reducible] noncomputable def ec85815_2805_1_150 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 1312195009781985093353500) ec85815_2805_1_146

@[reducible] noncomputable def ec85815_2805_1_153 :
    OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters → Real :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) ↦ ec85815_2805_1_60 ec85815_2805_1_109 (OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters.X P)

@[reducible] noncomputable def ec85815_2805_1_154 :
    OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters → Real :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.add (ec85815_2805_1_116 P) ec85815_2805_1_67

@[reducible] noncomputable def ec85815_2805_1_155 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 20022506820730976) ec85815_2805_1_149

@[reducible] noncomputable def ec85815_2805_1_156 :
    OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters → Real :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) ↦ Real.exp (ec85815_2805_1_153 P)

@[reducible] noncomputable def ec85815_2805_1_158 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 1312195009781985093353500) ec85815_2805_1_150

@[reducible] noncomputable def ec85815_2805_1_159 :
    OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters → Real :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.false (ec85815_2805_1_156 P)

@[reducible] noncomputable def ec85815_2805_1_160 :
    (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) → Real → OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.Setup P → Real :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (f : Real) (C : OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.Setup P) ↦ ec85815_2805_1_60 (ec85815_2805_1_103 f) (ec85815_2805_1_46 P C)

@[reducible] noncomputable def ec85815_2805_1_161 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 20022506820730976) ec85815_2805_1_155

@[reducible] noncomputable def ec85815_2805_1_162 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 1312195009781985093353500) ec85815_2805_1_158

@[reducible] noncomputable def ec85815_2805_1_164 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 1312195009781985093353500) ec85815_2805_1_162

@[reducible] noncomputable def ec85815_2805_1_165 :
    (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) → Real → OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.Setup P → Real :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (f : Real) (C : OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.Setup P) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.false (ec85815_2805_1_160 P f C)

@[reducible] noncomputable def ec85815_2805_1_166 :
    OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters → Real :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) ↦ ec85815_2805_1_78 (ec85815_2805_1_38 P) ec85815_2805_1_104

@[reducible] noncomputable def ec85815_2805_1_167 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 20022506820730976) ec85815_2805_1_161

@[reducible] noncomputable def ec85815_2805_1_168 :
    OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters → Real :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) ↦ ec85815_2805_1_60 (ec85815_2805_1_38 P) ec85815_2805_1_130

@[reducible] noncomputable def ec85815_2805_1_170 :
    OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters → Real :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) ↦ Real.exp (ec85815_2805_1_166 P)

@[reducible] noncomputable def ec85815_2805_1_173 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 20022506820730976) ec85815_2805_1_167

@[reducible] noncomputable def ec85815_2805_1_174 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 1312195009781985093353500) ec85815_2805_1_164

@[reducible] noncomputable def ec85815_2805_1_175 :
    OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters → Real :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.false (ec85815_2805_1_170 P)

@[reducible] noncomputable def ec85815_2805_1_176 :
    Real → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 20022506820730976) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 20022506820730976) ec85815_2805_1_3) :=
  fun (f : Real) ↦ @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 20022506820730976) ec85815_2805_1_3 (ec85815_2805_1_117 f) ec85815_2805_1_87

@[reducible] noncomputable def ec85815_2805_1_177 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 20022506820730976) ec85815_2805_1_173

@[reducible] noncomputable def ec85815_2805_1_178 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 1312195009781985093353500) ec85815_2805_1_174

@[reducible] noncomputable def ec85815_2805_1_179 :
    OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 1312195009781985093353500) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 1312195009781985093353500) ec85815_2805_1_24) :=
  @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 1312195009781985093353500) ec85815_2805_1_24 ec85815_2805_1_122 ec85815_2805_1_86

@[reducible] noncomputable def ec85815_2805_1_182 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 20022506820730976) ec85815_2805_1_177

@[reducible] noncomputable def ec85815_2805_1_183 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 1312195009781985093353500) ec85815_2805_1_178

@[reducible] noncomputable def ec85815_2805_1_184 :
    (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) → Real → OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.Setup P → Nat :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (f : Real) (C : OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.Setup P) ↦ @Nat.floor.{0} Real Real.semiring Real.partialOrder ec85815_2805_1_37 (ec85815_2805_1_160 P f C)

@[reducible] noncomputable def ec85815_2805_1_185 :
    (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) → Real → OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.Setup P → Real :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (f : Real) (C : OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.Setup P) ↦ ec85815_2805_1_8 (ec85815_2805_1_160 P f C) ec85815_2805_1_53

@[reducible] noncomputable def ec85815_2805_1_186 :
    OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 4000004) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 4000004) ec85815_2805_1_5) :=
  @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 4000004) ec85815_2805_1_5 ec85815_2805_1_144 ec85815_2805_1_83

@[reducible] noncomputable def ec85815_2805_1_187 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 20022506820730976) ec85815_2805_1_182

@[reducible] noncomputable def ec85815_2805_1_188 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 1312195009781985093353500) ec85815_2805_1_183

@[reducible] noncomputable def ec85815_2805_1_189 :
    (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) → Real → OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.Setup P → Real :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (f : Real) (C : OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.Setup P) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.false (ec85815_2805_1_185 P f C)

@[reducible] noncomputable def ec85815_2805_1_190 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 20022506820730976) ec85815_2805_1_187

@[reducible] noncomputable def ec85815_2805_1_191 :
    (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) → Real → OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.Setup P → Real :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (f : Real) (C : OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.Setup P) ↦ ec85815_2805_1_17 (ec85815_2805_1_184 P f C)

@[reducible] noncomputable def ec85815_2805_1_192 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 1312195009781985093353500) ec85815_2805_1_188

@[reducible] noncomputable def ec85815_2805_1_195 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 1312195009781985093353500) ec85815_2805_1_192

@[reducible] noncomputable def ec85815_2805_1_198 :
    OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 1312195009781985093353500) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 1312195009781985093353500) ec85815_2805_1_42) :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) ↦ @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 1312195009781985093353500) ec85815_2805_1_42 (OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters.X P) ec85815_2805_1_179

@[reducible] noncomputable def ec85815_2805_1_199 :
    Real → Real :=
  fun (f : Real) ↦ ec85815_2805_1_78 ec85815_2805_1_105 (ec85815_2805_1_102 f)

@[reducible] noncomputable def ec85815_2805_1_203 :
    Real → Real :=
  fun (f : Real) ↦ ec85815_2805_1_60 ec85815_2805_1_110 (ec85815_2805_1_124 f)

@[reducible] noncomputable def ec85815_2805_1_204 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 1312195009781985093353500) ec85815_2805_1_195

@[reducible] noncomputable def ec85815_2805_1_207 :
    Real → Real :=
  fun (f : Real) ↦ ec85815_2805_1_60 ec85815_2805_1_105 (ec85815_2805_1_124 f)

@[reducible] noncomputable def ec85815_2805_1_212 :
    OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 4000004) ec85815_2805_1_35 ec85815_2805_1_186

@[reducible] noncomputable def ec85815_2805_1_215 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 1312195009781985093353500) ec85815_2805_1_204

@[reducible] noncomputable def ec85815_2805_1_219 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 1312195009781985093353500) ec85815_2805_1_215

@[reducible] noncomputable def ec85815_2805_1_223 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 1312195009781985093353500) ec85815_2805_1_219

@[reducible] noncomputable def ec85815_2805_1_229 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 1312195009781985093353500) ec85815_2805_1_223

@[reducible] noncomputable def ec85815_2805_1_230 :
    Real → Real :=
  fun (f : Real) ↦ ec85815_2805_1_8 (ec85815_2805_1_199 f) ec85815_2805_1_53

@[reducible] noncomputable def ec85815_2805_1_232 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 1312195009781985093353500) ec85815_2805_1_229

@[reducible] noncomputable def ec85815_2805_1_234 :
    (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) → Real → OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.Setup P → Real :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (f : Real) (C : OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.Setup P) ↦ ec85815_2805_1_78 (ec85815_2805_1_160 P f C) ec85815_2805_1_107

@[reducible] noncomputable def ec85815_2805_1_237 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 1312195009781985093353500) ec85815_2805_1_232

@[reducible] noncomputable def ec85815_2805_1_238 :
    (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) → Real → OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.Setup P → Real :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (f : Real) (C : OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.Setup P) ↦ ec85815_2805_1_60 (ec85815_2805_1_160 P f C) ec85815_2805_1_128

@[reducible] noncomputable def ec85815_2805_1_239 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 1312195009781985093353500) ec85815_2805_1_237

@[reducible] noncomputable def ec85815_2805_1_242 :
    (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) → Real → OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.Setup P → Real :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (f : Real) (C : OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.Setup P) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale (nat_lit 2) (ec85815_2805_1_238 P f C)

@[reducible] noncomputable def ec85815_2805_1_243 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 1312195009781985093353500) ec85815_2805_1_239

@[reducible] noncomputable def ec85815_2805_1_244 :
    Real → Nat :=
  fun (f : Real) ↦ @Nat.ceil.{0} Real Real.semiring (@SemilatticeInf.toPartialOrder.{0} Real (@Lattice.toSemilatticeInf.{0} Real (@DistribLattice.toLattice.{0} Real (@instDistribLatticeOfLinearOrder.{0} Real Real.linearOrder)))) ec85815_2805_1_37 (ec85815_2805_1_199 f)

@[reducible] noncomputable def ec85815_2805_1_247 :
    Real → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 20022506820730976) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 20022506820730976) ec85815_2805_1_30) :=
  fun (f : Real) ↦ @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 20022506820730976) ec85815_2805_1_30 ec85815_2805_1_122 (ec85815_2805_1_176 f)

@[reducible] noncomputable def ec85815_2805_1_248 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 1312195009781985093353500) ec85815_2805_1_243

@[reducible] noncomputable def ec85815_2805_1_249 :
    (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) → Real → OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.Setup P → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 12) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 12) (nat_lit 1)) :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (f : Real) (C : OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.Setup P) ↦ @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 12) (nat_lit 1) (ec85815_2805_1_238 P f C) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.nil (nat_lit 12))

@[reducible] noncomputable def ec85815_2805_1_253 :
    Real → Real :=
  fun (f : Real) ↦ ec85815_2805_1_17 (ec85815_2805_1_244 f)

@[reducible] noncomputable def ec85815_2805_1_286 :
    Real → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 20022506820730976) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 20022506820730976) ec85815_2805_1_62) :=
  fun (f : Real) ↦ @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 20022506820730976) ec85815_2805_1_62 (ec85815_2805_1_2 f) (ec85815_2805_1_247 f)

@[reducible] noncomputable def ec85815_2805_1_294 :
    Real → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 44) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 44) ec85815_2805_1_18) :=
  fun (f : Real) ↦ @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 44) ec85815_2805_1_18 (ec85815_2805_1_207 f) (ec85815_2805_1_147 f)

@[reducible] noncomputable def ec85815_2805_1_313 :
    Real → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env :=
  fun (f : Real) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 44) ec85815_2805_1_36 (ec85815_2805_1_294 f)

@[reducible] noncomputable def ec85815_2805_1_331 :
    (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) → Real → OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.Setup P → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 1312195009781985093353500) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 1312195009781985093353500) ec85815_2805_1_65) :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (f : Real) (C : OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.Setup P) ↦ @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 1312195009781985093353500) ec85815_2805_1_65 (ec85815_2805_1_191 P f C) (ec85815_2805_1_198 P)

@[reducible] noncomputable def ec85815_2805_1_339 :
    (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) → Real → OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.Setup P → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 12) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 12) ec85815_2805_1_21) :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (f : Real) (C : OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.Setup P) ↦ @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 12) ec85815_2805_1_21 (ec85815_2805_1_160 P f C) (ec85815_2805_1_249 P f C)

@[reducible] noncomputable def ec85815_2805_1_352 :
    (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) → Real → OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.Setup P → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (f : Real) (C : OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.Setup P) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 12) ec85815_2805_1_41 (ec85815_2805_1_339 P f C)

@[reducible] noncomputable def ec85815_2805_1_364 :
    Real → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 20022506820730976) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 20022506820730976) ec85815_2805_1_77) :=
  fun (f : Real) ↦ @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 20022506820730976) ec85815_2805_1_77 ec85815_2805_1_151 (ec85815_2805_1_286 f)

@[reducible] noncomputable def ec85815_2805_1_401 :
    OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters → Real → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 20022506820730976) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 20022506820730976) ec85815_2805_1_85) :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (f : Real) ↦ @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 20022506820730976) ec85815_2805_1_85 (ec85815_2805_1_64 P) (ec85815_2805_1_364 f)

@[reducible] noncomputable def ec85815_2805_1_417 :
    OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters → Real → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 20022506820730976) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 20022506820730976) ec85815_2805_1_94) :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (f : Real) ↦ @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 20022506820730976) ec85815_2805_1_94 ec85815_2805_1_27 (ec85815_2805_1_401 P f)

@[reducible] noncomputable def ec85815_2805_1_429 :
    (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) → Real → OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.Setup P → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 1312195009781985093353500) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 1312195009781985093353500) ec85815_2805_1_70) :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (f : Real) (C : OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.Setup P) ↦ @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 1312195009781985093353500) ec85815_2805_1_70 (ec85815_2805_1_238 P f C) (ec85815_2805_1_331 P f C)

@[reducible] noncomputable def ec85815_2805_1_442 :
    (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) → Real → OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.Setup P → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 1312195009781985093353500) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 1312195009781985093353500) ec85815_2805_1_82) :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (f : Real) (C : OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.Setup P) ↦ @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 1312195009781985093353500) ec85815_2805_1_82 (ec85815_2805_1_32 P) (ec85815_2805_1_429 P f C)

@[reducible] noncomputable def ec85815_2805_1_471 :
    OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters → Real → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 20022506820730976) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 20022506820730976) ec85815_2805_1_98) :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (f : Real) ↦ @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 20022506820730976) ec85815_2805_1_98 (ec85815_2805_1_203 f) (ec85815_2805_1_417 P f)

@[reducible] noncomputable def ec85815_2805_1_478 :
    (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) → Real → OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.Setup P → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 1312195009781985093353500) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 1312195009781985093353500) ec85815_2805_1_96) :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (f : Real) (C : OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.Setup P) ↦ @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 1312195009781985093353500) ec85815_2805_1_96 (ec85815_2805_1_159 P) (ec85815_2805_1_442 P f C)

@[reducible] noncomputable def ec85815_2805_1_495 :
    (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) → Real → OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.Setup P → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 1312195009781985093353500) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 1312195009781985093353500) ec85815_2805_1_99) :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (f : Real) (C : OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.Setup P) ↦ @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 1312195009781985093353500) ec85815_2805_1_99 (ec85815_2805_1_153 P) (ec85815_2805_1_478 P f C)

@[reducible] noncomputable def ec85815_2805_1_500 :
    OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters → Real → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 20022506820730976) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 20022506820730976) ec85815_2805_1_100) :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (f : Real) ↦ @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 20022506820730976) ec85815_2805_1_100 (ec85815_2805_1_253 f) (ec85815_2805_1_471 P f)

@[reducible] noncomputable def ec85815_2805_1_503 :
    (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) → Real → OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.Setup P → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 1312195009781985093353500) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 1312195009781985093353500) ec85815_2805_1_101) :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (f : Real) (C : OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.Setup P) ↦ @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 1312195009781985093353500) ec85815_2805_1_101 (ec85815_2805_1_132 P) (ec85815_2805_1_495 P f C)

@[reducible] noncomputable def ec85815_2805_1_504 :
    OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters → Real → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 20022506820730976) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 20022506820730976) ec85815_2805_1_112) :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (f : Real) ↦ @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 20022506820730976) ec85815_2805_1_112 (ec85815_2805_1_32 P) (ec85815_2805_1_500 P f)

@[reducible] noncomputable def ec85815_2805_1_511 :
    OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters → Real → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 20022506820730976) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 20022506820730976) ec85815_2805_1_121) :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (f : Real) ↦ @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 20022506820730976) ec85815_2805_1_121 ec85815_2805_1_28 (ec85815_2805_1_504 P f)

@[reducible] noncomputable def ec85815_2805_1_512 :
    (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) → Real → OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.Setup P → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 1312195009781985093353500) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 1312195009781985093353500) ec85815_2805_1_106) :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (f : Real) (C : OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.Setup P) ↦ @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 1312195009781985093353500) ec85815_2805_1_106 (ec85815_2805_1_113 P) (ec85815_2805_1_503 P f C)

@[reducible] noncomputable def ec85815_2805_1_519 :
    OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters → Real → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 20022506820730976) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 20022506820730976) ec85815_2805_1_134) :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (f : Real) ↦ @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 20022506820730976) ec85815_2805_1_134 ec85815_2805_1_25 (ec85815_2805_1_511 P f)

@[reducible] noncomputable def ec85815_2805_1_522 :
    OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters → Real → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 20022506820730976) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 20022506820730976) ec85815_2805_1_145) :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (f : Real) ↦ @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 20022506820730976) ec85815_2805_1_145 ec85815_2805_1_26 (ec85815_2805_1_519 P f)

@[reducible] noncomputable def ec85815_2805_1_523 :
    (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) → Real → OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.Setup P → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 1312195009781985093353500) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 1312195009781985093353500) ec85815_2805_1_127) :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (f : Real) (C : OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.Setup P) ↦ @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 1312195009781985093353500) ec85815_2805_1_127 (ec85815_2805_1_175 P) (ec85815_2805_1_512 P f C)

@[reducible] noncomputable def ec85815_2805_1_531 :
    OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters → Real → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 20022506820730976) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 20022506820730976) ec85815_2805_1_149) :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (f : Real) ↦ @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 20022506820730976) ec85815_2805_1_149 (ec85815_2805_1_148 P) (ec85815_2805_1_522 P f)

@[reducible] noncomputable def ec85815_2805_1_533 :
    (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) → Real → OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.Setup P → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 1312195009781985093353500) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 1312195009781985093353500) ec85815_2805_1_135) :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (f : Real) (C : OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.Setup P) ↦ @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 1312195009781985093353500) ec85815_2805_1_135 (ec85815_2805_1_168 P) (ec85815_2805_1_523 P f C)

@[reducible] noncomputable def ec85815_2805_1_536 :
    OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters → Real → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 20022506820730976) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 20022506820730976) ec85815_2805_1_155) :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (f : Real) ↦ @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 20022506820730976) ec85815_2805_1_155 (ec85815_2805_1_139 P) (ec85815_2805_1_531 P f)

@[reducible] noncomputable def ec85815_2805_1_537 :
    (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) → Real → OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.Setup P → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 1312195009781985093353500) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 1312195009781985093353500) ec85815_2805_1_146) :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (f : Real) (C : OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.Setup P) ↦ @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 1312195009781985093353500) ec85815_2805_1_146 (ec85815_2805_1_148 P) (ec85815_2805_1_533 P f C)

@[reducible] noncomputable def ec85815_2805_1_541 :
    OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters → Real → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 20022506820730976) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 20022506820730976) ec85815_2805_1_161) :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (f : Real) ↦ @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 20022506820730976) ec85815_2805_1_161 (ec85815_2805_1_124 f) (ec85815_2805_1_536 P f)

@[reducible] noncomputable def ec85815_2805_1_544 :
    (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) → Real → OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.Setup P → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 1312195009781985093353500) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 1312195009781985093353500) ec85815_2805_1_150) :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (f : Real) (C : OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.Setup P) ↦ @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 1312195009781985093353500) ec85815_2805_1_150 (ec85815_2805_1_139 P) (ec85815_2805_1_537 P f C)

@[reducible] noncomputable def ec85815_2805_1_545 :
    (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) → Real → OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.Setup P → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 1312195009781985093353500) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 1312195009781985093353500) ec85815_2805_1_158) :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (f : Real) (C : OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.Setup P) ↦ @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 1312195009781985093353500) ec85815_2805_1_158 (ec85815_2805_1_185 P f C) (ec85815_2805_1_544 P f C)

@[reducible] noncomputable def ec85815_2805_1_546 :
    OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters → Real → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 20022506820730976) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 20022506820730976) ec85815_2805_1_167) :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (f : Real) ↦ @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 20022506820730976) ec85815_2805_1_167 (ec85815_2805_1_207 f) (ec85815_2805_1_541 P f)

@[reducible] noncomputable def ec85815_2805_1_549 :
    (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) → Real → OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.Setup P → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 1312195009781985093353500) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 1312195009781985093353500) ec85815_2805_1_162) :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (f : Real) (C : OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.Setup P) ↦ @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 1312195009781985093353500) ec85815_2805_1_162 (ec85815_2805_1_160 P f C) (ec85815_2805_1_545 P f C)

@[reducible] noncomputable def ec85815_2805_1_550 :
    OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters → Real → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 20022506820730976) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 20022506820730976) ec85815_2805_1_173) :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (f : Real) ↦ @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 20022506820730976) ec85815_2805_1_173 (ec85815_2805_1_230 f) (ec85815_2805_1_546 P f)

@[reducible] noncomputable def ec85815_2805_1_552 :
    (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) → Real → OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.Setup P → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 1312195009781985093353500) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 1312195009781985093353500) ec85815_2805_1_164) :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (f : Real) (C : OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.Setup P) ↦ @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 1312195009781985093353500) ec85815_2805_1_164 (ec85815_2805_1_126 P) (ec85815_2805_1_549 P f C)

@[reducible] noncomputable def ec85815_2805_1_555 :
    OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters → Real → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 20022506820730976) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 20022506820730976) ec85815_2805_1_177) :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (f : Real) ↦ @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 20022506820730976) ec85815_2805_1_177 (ec85815_2805_1_116 P) (ec85815_2805_1_550 P f)

@[reducible] noncomputable def ec85815_2805_1_556 :
    (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) → Real → OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.Setup P → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 1312195009781985093353500) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 1312195009781985093353500) ec85815_2805_1_174) :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (f : Real) (C : OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.Setup P) ↦ @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 1312195009781985093353500) ec85815_2805_1_174 (ec85815_2805_1_29 P) (ec85815_2805_1_552 P f C)

@[reducible] noncomputable def ec85815_2805_1_557 :
    (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) → Real → OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.Setup P → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 1312195009781985093353500) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 1312195009781985093353500) ec85815_2805_1_178) :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (f : Real) (C : OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.Setup P) ↦ @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 1312195009781985093353500) ec85815_2805_1_178 (ec85815_2805_1_38 P) (ec85815_2805_1_556 P f C)

@[reducible] noncomputable def ec85815_2805_1_558 :
    OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters → Real → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 20022506820730976) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 20022506820730976) ec85815_2805_1_182) :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (f : Real) ↦ @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 20022506820730976) ec85815_2805_1_182 (ec85815_2805_1_131 P) (ec85815_2805_1_555 P f)

@[reducible] noncomputable def ec85815_2805_1_560 :
    (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) → Real → OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.Setup P → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 1312195009781985093353500) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 1312195009781985093353500) ec85815_2805_1_183) :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (f : Real) (C : OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.Setup P) ↦ @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 1312195009781985093353500) ec85815_2805_1_183 (ec85815_2805_1_116 P) (ec85815_2805_1_557 P f C)

@[reducible] noncomputable def ec85815_2805_1_563 :
    OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters → Real → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 20022506820730976) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 20022506820730976) ec85815_2805_1_187) :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (f : Real) ↦ @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 20022506820730976) ec85815_2805_1_187 (ec85815_2805_1_133 f) (ec85815_2805_1_558 P f)

@[reducible] noncomputable def ec85815_2805_1_565 :
    (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) → Real → OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.Setup P → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 1312195009781985093353500) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 1312195009781985093353500) ec85815_2805_1_188) :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (f : Real) (C : OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.Setup P) ↦ @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 1312195009781985093353500) ec85815_2805_1_188 (ec85815_2805_1_131 P) (ec85815_2805_1_560 P f C)

@[reducible] noncomputable def ec85815_2805_1_570 :
    OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters → Real → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (f : Real) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 20022506820730976) ec85815_2805_1_190 (ec85815_2805_1_563 P f)

@[reducible] noncomputable def ec85815_2805_1_581 :
    (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) → Real → OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.Setup P → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 1312195009781985093353500) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 1312195009781985093353500) ec85815_2805_1_192) :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (f : Real) (C : OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.Setup P) ↦ @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 1312195009781985093353500) ec85815_2805_1_192 (ec85815_2805_1_165 P f C) (ec85815_2805_1_565 P f C)

@[reducible] noncomputable def ec85815_2805_1_582 :
    (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) → Real → OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.Setup P → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 1312195009781985093353500) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 1312195009781985093353500) ec85815_2805_1_195) :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (f : Real) (C : OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.Setup P) ↦ @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 1312195009781985093353500) ec85815_2805_1_195 (ec85815_2805_1_120 f) (ec85815_2805_1_581 P f C)

@[reducible] noncomputable def ec85815_2805_1_583 :
    (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) → Real → OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.Setup P → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 1312195009781985093353500) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 1312195009781985093353500) ec85815_2805_1_204) :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (f : Real) (C : OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.Setup P) ↦ @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 1312195009781985093353500) ec85815_2805_1_204 (ec85815_2805_1_66 P C) (ec85815_2805_1_582 P f C)

@[reducible] noncomputable def ec85815_2805_1_584 :
    (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) → Real → OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.Setup P → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 1312195009781985093353500) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 1312195009781985093353500) ec85815_2805_1_215) :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (f : Real) (C : OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.Setup P) ↦ @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 1312195009781985093353500) ec85815_2805_1_215 (ec85815_2805_1_2 f) (ec85815_2805_1_583 P f C)

@[reducible] noncomputable def ec85815_2805_1_588 :
    (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) → Real → OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.Setup P → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 1312195009781985093353500) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 1312195009781985093353500) ec85815_2805_1_219) :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (f : Real) (C : OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.Setup P) ↦ @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 1312195009781985093353500) ec85815_2805_1_219 ec85815_2805_1_151 (ec85815_2805_1_584 P f C)

@[reducible] noncomputable def ec85815_2805_1_591 :
    (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) → Real → OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.Setup P → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 1312195009781985093353500) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 1312195009781985093353500) ec85815_2805_1_223) :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (f : Real) (C : OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.Setup P) ↦ @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 1312195009781985093353500) ec85815_2805_1_223 (ec85815_2805_1_64 P) (ec85815_2805_1_588 P f C)

@[reducible] noncomputable def ec85815_2805_1_592 :
    (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) → Real → OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.Setup P → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 1312195009781985093353500) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 1312195009781985093353500) ec85815_2805_1_229) :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (f : Real) (C : OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.Setup P) ↦ @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 1312195009781985093353500) ec85815_2805_1_229 (ec85815_2805_1_189 P f C) (ec85815_2805_1_591 P f C)

@[reducible] noncomputable def ec85815_2805_1_594 :
    (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) → Real → OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.Setup P → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 1312195009781985093353500) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 1312195009781985093353500) ec85815_2805_1_232) :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (f : Real) (C : OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.Setup P) ↦ @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 1312195009781985093353500) ec85815_2805_1_232 ec85815_2805_1_27 (ec85815_2805_1_592 P f C)

@[reducible] noncomputable def ec85815_2805_1_597 :
    (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) → Real → OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.Setup P → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 1312195009781985093353500) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 1312195009781985093353500) ec85815_2805_1_237) :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (f : Real) (C : OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.Setup P) ↦ @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 1312195009781985093353500) ec85815_2805_1_237 ec85815_2805_1_28 (ec85815_2805_1_594 P f C)

@[reducible] noncomputable def ec85815_2805_1_598 :
    (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) → Real → OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.Setup P → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 1312195009781985093353500) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 1312195009781985093353500) ec85815_2805_1_239) :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (f : Real) (C : OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.Setup P) ↦ @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 1312195009781985093353500) ec85815_2805_1_239 ec85815_2805_1_25 (ec85815_2805_1_597 P f C)

@[reducible] noncomputable def ec85815_2805_1_599 :
    (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) → Real → OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.Setup P → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 1312195009781985093353500) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 1312195009781985093353500) ec85815_2805_1_243) :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (f : Real) (C : OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.Setup P) ↦ @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 1312195009781985093353500) ec85815_2805_1_243 ec85815_2805_1_26 (ec85815_2805_1_598 P f C)

@[reducible] noncomputable def ec85815_2805_1_603 :
    (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) → Real → OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.Setup P → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (f : Real) (C : OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.Setup P) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 1312195009781985093353500) ec85815_2805_1_248 (ec85815_2805_1_599 P f C)

@[reducible] noncomputable def ec85815_2805_1_1091 :
    (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) → Real → OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.Setup P → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (f : Real) (C : OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.Setup P) ↦ ec85815_2805_1_352 P f C

@[reducible] noncomputable def ec85815_2805_1_1092 :
    (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) → Real → OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.Setup P → Real :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (f : Real) (C : OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.Setup P) ↦ ec85815_2805_1_238 P f C

@[reducible] noncomputable def ec85815_2805_1_1097 :
    (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) → Real → OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.Setup P → Real :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (f : Real) (C : OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.Setup P) ↦ ec85815_2805_1_160 P f C

@[reducible] noncomputable def ec85815_2805_1_1099 :
    (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) → Real → OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.Setup P → Real :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (f : Real) (C : OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.Setup P) ↦ ec85815_2805_1_191 P f C

@[reducible] noncomputable def ec85815_2805_1_1100 :
    (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) → Real → OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.Setup P → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 12) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 12) (nat_lit 1)) :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (f : Real) (C : OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.Setup P) ↦ ec85815_2805_1_249 P f C

variable (hc : Count C f m ν)
include hc

omit hc in
@[reducible] noncomputable def ec85815_3236_1_9 :
    OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters → Real :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) ↦ OAI.NumberTheory.ABC.Scale.S (OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters.σ P)

omit hc in
@[reducible] noncomputable def ec85815_3236_1_21 :
    Real → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 12) (nat_lit 1) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 12) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 12) (nat_lit 1)) :=
  @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 12) (nat_lit 1)

omit hc in
@[reducible] noncomputable def ec85815_3236_1_28 :
    OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters → Real :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) ↦ OAI.NumberTheory.ABC.Scale.a (OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters.σ P)

omit hc in
@[reducible] noncomputable def ec85815_3236_1_29 :
    (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) → OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.Setup P → Nat :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (C : OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.Setup P) ↦ @OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.Setup.q P C

omit hc in
@[reducible] noncomputable def ec85815_3236_1_32 :
    OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters → Real :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.false (OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters.H P)

omit hc in
@[reducible] noncomputable def ec85815_3236_1_42 :
    OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters → Real :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.false (ec85815_3236_1_9 P)

omit hc in
@[reducible] noncomputable def ec85815_3236_1_58 :
    OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters → Real :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) ↦ ec85815_3236_1_18 (OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters.s P)

omit hc in
@[reducible] noncomputable def ec85815_3236_1_59 :
    OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters → Real :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) ↦ ec85815_3236_1_14 (OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters.X P)

omit hc in
@[reducible] noncomputable def ec85815_3236_1_73 :
    (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) → OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.Setup P → Real :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (C : OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.Setup P) ↦ ec85815_3236_1_18 (ec85815_3236_1_29 P C)

omit hc in
@[reducible] noncomputable def ec85815_3236_1_83 :
    OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters → Real :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale (nat_lit 7) (ec85815_3236_1_42 P)

omit hc in
@[reducible] noncomputable def ec85815_3236_1_94 :
    OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters → Real :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.false (ec85815_3236_1_58 P)

omit hc in
@[reducible] noncomputable def ec85815_3236_1_101 :
    (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) → OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.Setup P → Real :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (C : OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.Setup P) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.false (ec85815_3236_1_73 P C)

omit hc in
@[reducible] noncomputable def ec85815_3236_1_117 :
    OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters → Real :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale (nat_lit 3) (ec85815_3236_1_94 P)

end OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport
end
end

section
-- module Solutions.OAIQ844VE.EffectiveVojta_Obstruction_SmallMasks
attribute [-instance] _root_.AlgebraicGeometry.AffineSpace.instSmoothOverSchemeInferInstanceOverClass_solutions _root_.AlgebraicGeometry.IsSchemeTheoreticallyDominant.instToImage_solutions _root_.AlgebraicGeometry.Scheme.IdealSheafData.instIsIntegralSubschemeVanishingIdealClosureCarrierCarrierCommRingCatSingletonSet_solutions _root_.AlgebraicGeometry.Scheme.IdealSheafData.instIsReducedSubschemeVanishingIdeal_solutions _root_.AlgebraicGeometry.flat_fromSpecStalk _root_.DualNumber.localRing _root_.OAI.NumberTheory.ABC.Scale.instNeZeroNatMstar _root_.OAI.NumberTheory.ABC.Scale.instNeZeroNatN _root_.OAI.NumberTheory.ABC.Scale.instNeZeroNatN_1 _root_.OAI.NumberTheory.EffectiveVojta.ManySortedModel.Cost.instLattice _root_.OAI.NumberTheory.Transcendence.Deep.instPreservesLimitsOfShapeArrowLeftFunc_solutions _root_.OAI.NumberTheory.Transcendence.Deep.instPreservesLimitsOfShapeArrowRightFunc_solutions _root_.OAI.NumberTheory.Transcendence.GA.Piece.instNatCastDeg0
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

@[reducible] noncomputable def ec98142_758_1_21 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 4000004) ec98142_758_1_6

@[reducible] noncomputable def ec98142_758_1_73 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 2040296469844) ec98142_758_1_72

@[reducible] noncomputable def ec98142_758_1_80 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 2040296469844) ec98142_758_1_73

@[reducible] noncomputable def ec98142_758_1_83 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 2040296469844) ec98142_758_1_80

@[reducible] noncomputable def ec98142_758_1_87 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 2040296469844) ec98142_758_1_83

@[reducible] noncomputable def ec98142_758_1_88 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 2040296469844) ec98142_758_1_87

@[reducible] noncomputable def ec98142_758_1_92 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 2040296469844) ec98142_758_1_88

@[reducible] noncomputable def ec98142_758_1_93 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 2040296469844) ec98142_758_1_92

@[reducible] noncomputable def ec98142_758_1_106 :
    OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 4000004) ec98142_758_1_21 ec98142_758_1_91

@[reducible] noncomputable def ec98142_758_1_250 :
    (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) → OAI.NumberTheory.ABC.Transport.Box (OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters.s P) (OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.span P (@OfNat.ofNat.{0} Real (nat_lit 387) (@instOfNatAtLeastTwo.{0} Real (nat_lit 387) Real.instNatCast (@Nat.instAtLeastTwoHAddOfNat (@OfNat.ofNat.{0} Nat (nat_lit 386) (instOfNatNat (nat_lit 386))) (@Nat.instNeZeroSucc (@OfNat.ofNat.{0} Nat (nat_lit 385) (instOfNatNat (nat_lit 385)))))))) → OAI.NumberTheory.ABC.Decoder.Root (OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters.s P) → Int :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (x : OAI.NumberTheory.ABC.Transport.Box (OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters.s P) (OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.span P (@OfNat.ofNat.{0} Real (nat_lit 387) (@instOfNatAtLeastTwo.{0} Real (nat_lit 387) Real.instNatCast (@Nat.instAtLeastTwoHAddOfNat (@OfNat.ofNat.{0} Nat (nat_lit 386) (instOfNatNat (nat_lit 386))) (@Nat.instNeZeroSucc (@OfNat.ofNat.{0} Nat (nat_lit 385) (instOfNatNat (nat_lit 385))))))))) (r : OAI.NumberTheory.ABC.Decoder.Root (OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters.s P)) ↦ @Nat.cast.{0} Int instNatCastInt (ec98142_758_1_247 P x r)

@[reducible] noncomputable def ec98142_758_1_251 :
    (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) → OAI.NumberTheory.ABC.Transport.Box (OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters.s P) (OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.span P (@OfNat.ofNat.{0} Real (nat_lit 387) (@instOfNatAtLeastTwo.{0} Real (nat_lit 387) Real.instNatCast (@Nat.instAtLeastTwoHAddOfNat (@OfNat.ofNat.{0} Nat (nat_lit 386) (instOfNatNat (nat_lit 386))) (@Nat.instNeZeroSucc (@OfNat.ofNat.{0} Nat (nat_lit 385) (instOfNatNat (nat_lit 385)))))))) → OAI.NumberTheory.ABC.Decoder.Root (OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters.s P) → Real :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (x : OAI.NumberTheory.ABC.Transport.Box (OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters.s P) (OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.span P (@OfNat.ofNat.{0} Real (nat_lit 387) (@instOfNatAtLeastTwo.{0} Real (nat_lit 387) Real.instNatCast (@Nat.instAtLeastTwoHAddOfNat (@OfNat.ofNat.{0} Nat (nat_lit 386) (instOfNatNat (nat_lit 386))) (@Nat.instNeZeroSucc (@OfNat.ofNat.{0} Nat (nat_lit 385) (instOfNatNat (nat_lit 385))))))))) (r : OAI.NumberTheory.ABC.Decoder.Root (OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters.s P)) ↦ @Nat.cast.{0} Real (@AddMonoidWithOne.toNatCast.{0} Real ec98142_758_1_22) (ec98142_758_1_247 P x r)

@[reducible] noncomputable def ec98142_758_1_252 :
    (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) → OAI.NumberTheory.ABC.Transport.Box (OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters.s P) (OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.span P (@OfNat.ofNat.{0} Real (nat_lit 387) (@instOfNatAtLeastTwo.{0} Real (nat_lit 387) Real.instNatCast (@Nat.instAtLeastTwoHAddOfNat (@OfNat.ofNat.{0} Nat (nat_lit 386) (instOfNatNat (nat_lit 386))) (@Nat.instNeZeroSucc (@OfNat.ofNat.{0} Nat (nat_lit 385) (instOfNatNat (nat_lit 385)))))))) → OAI.NumberTheory.ABC.Decoder.Root (OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters.s P) → Real :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (x : OAI.NumberTheory.ABC.Transport.Box (OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters.s P) (OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.span P (@OfNat.ofNat.{0} Real (nat_lit 387) (@instOfNatAtLeastTwo.{0} Real (nat_lit 387) Real.instNatCast (@Nat.instAtLeastTwoHAddOfNat (@OfNat.ofNat.{0} Nat (nat_lit 386) (instOfNatNat (nat_lit 386))) (@Nat.instNeZeroSucc (@OfNat.ofNat.{0} Nat (nat_lit 385) (instOfNatNat (nat_lit 385))))))))) (r : OAI.NumberTheory.ABC.Decoder.Root (OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters.s P)) ↦ ec98142_758_1_15 (ec98142_758_1_251 P x r)

@[reducible] noncomputable def ec98142_758_1_253 :
    (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) → OAI.NumberTheory.ABC.Decoder.Root (OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters.s P) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 2040296469844) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 2040296469844) ec98142_758_1_72) :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (r : OAI.NumberTheory.ABC.Decoder.Root (OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters.s P)) ↦ @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 2040296469844) ec98142_758_1_72 (ec98142_758_1_240 P r) (ec98142_758_1_248 P r)

@[reducible] noncomputable def ec98142_758_1_254 :
    (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) → OAI.NumberTheory.ABC.Decoder.Root (OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters.s P) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 2040296469844) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 2040296469844) ec98142_758_1_73) :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (r : OAI.NumberTheory.ABC.Decoder.Root (OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters.s P)) ↦ @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 2040296469844) ec98142_758_1_73 (ec98142_758_1_95 P) (ec98142_758_1_253 P r)

@[reducible] noncomputable def ec98142_758_1_255 :
    (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) → OAI.NumberTheory.ABC.Decoder.Root (OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters.s P) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 2040296469844) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 2040296469844) ec98142_758_1_80) :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (r : OAI.NumberTheory.ABC.Decoder.Root (OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters.s P)) ↦ @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 2040296469844) ec98142_758_1_80 (ec98142_758_1_74 P) (ec98142_758_1_254 P r)

@[reducible] noncomputable def ec98142_758_1_256 :
    (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) → OAI.NumberTheory.ABC.Decoder.Root (OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters.s P) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 2040296469844) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 2040296469844) ec98142_758_1_83) :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (r : OAI.NumberTheory.ABC.Decoder.Root (OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters.s P)) ↦ @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 2040296469844) ec98142_758_1_83 (ec98142_758_1_81 P) (ec98142_758_1_255 P r)

@[reducible] noncomputable def ec98142_758_1_257 :
    (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) → OAI.NumberTheory.ABC.Decoder.Root (OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters.s P) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 2040296469844) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 2040296469844) ec98142_758_1_87) :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (r : OAI.NumberTheory.ABC.Decoder.Root (OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters.s P)) ↦ @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 2040296469844) ec98142_758_1_87 (ec98142_758_1_75 P) (ec98142_758_1_256 P r)

@[reducible] noncomputable def ec98142_758_1_258 :
    (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) → OAI.NumberTheory.ABC.Decoder.Root (OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters.s P) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 2040296469844) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 2040296469844) ec98142_758_1_88) :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (r : OAI.NumberTheory.ABC.Decoder.Root (OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters.s P)) ↦ @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 2040296469844) ec98142_758_1_88 ec98142_758_1_68 (ec98142_758_1_257 P r)

@[reducible] noncomputable def ec98142_758_1_259 :
    (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) → OAI.NumberTheory.ABC.Decoder.Root (OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters.s P) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 2040296469844) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 2040296469844) ec98142_758_1_92) :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (r : OAI.NumberTheory.ABC.Decoder.Root (OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters.s P)) ↦ @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 2040296469844) ec98142_758_1_92 (ec98142_758_1_36 P) (ec98142_758_1_258 P r)

@[reducible] noncomputable def ec98142_758_1_261 :
    (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) → OAI.NumberTheory.ABC.Decoder.Root (OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters.s P) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (r : OAI.NumberTheory.ABC.Decoder.Root (OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters.s P)) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 2040296469844) ec98142_758_1_93 (ec98142_758_1_259 P r)

@[reducible] noncomputable def ec98142_758_1_301 :
    (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) → OAI.NumberTheory.ABC.Decoder.Root (OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters.s P) → Real :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (r : OAI.NumberTheory.ABC.Decoder.Root (OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters.s P)) ↦ ec98142_758_1_240 P r

@[reducible] noncomputable def ec98142_758_1_305 :
    (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) → OAI.NumberTheory.ABC.Decoder.Root (OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters.s P) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 2040296469844) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 2040296469844) ec98142_758_1_83) :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (r : OAI.NumberTheory.ABC.Decoder.Root (OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters.s P)) ↦ ec98142_758_1_256 P r

@[reducible] noncomputable def ec98142_758_1_314 :
    (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) → OAI.NumberTheory.ABC.Decoder.Root (OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters.s P) → Real :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (r : OAI.NumberTheory.ABC.Decoder.Root (OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters.s P)) ↦ ec98142_758_1_238 P r

@[reducible] noncomputable def ec98142_758_1_324 :
    (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) → OAI.NumberTheory.ABC.Decoder.Root (OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters.s P) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 2040296469844) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 2040296469844) ec98142_758_1_72) :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (r : OAI.NumberTheory.ABC.Decoder.Root (OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters.s P)) ↦ ec98142_758_1_253 P r

@[reducible] noncomputable def ec98142_758_1_325 :
    (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) → OAI.NumberTheory.ABC.Decoder.Root (OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters.s P) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (r : OAI.NumberTheory.ABC.Decoder.Root (OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters.s P)) ↦ ec98142_758_1_261 P r

@[reducible] noncomputable def ec98142_758_1_327 :
    (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) → OAI.NumberTheory.ABC.Decoder.Root (OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters.s P) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 2040296469844) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 2040296469844) ec98142_758_1_73) :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (r : OAI.NumberTheory.ABC.Decoder.Root (OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters.s P)) ↦ ec98142_758_1_254 P r

@[reducible] noncomputable def ec98142_758_1_330 :
    (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) → OAI.NumberTheory.ABC.Decoder.Root (OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters.s P) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 2040296469844) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 2040296469844) ec98142_758_1_80) :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (r : OAI.NumberTheory.ABC.Decoder.Root (OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters.s P)) ↦ ec98142_758_1_255 P r

@[reducible] noncomputable def ec98142_758_1_331 :
    (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) → OAI.NumberTheory.ABC.Decoder.Root (OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters.s P) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 2040296469844) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 2040296469844) ec98142_758_1_69) :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (r : OAI.NumberTheory.ABC.Decoder.Root (OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters.s P)) ↦ ec98142_758_1_248 P r

@[reducible] noncomputable def ec98142_758_1_332 :
    (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) → OAI.NumberTheory.ABC.Decoder.Root (OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters.s P) → Real :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (r : OAI.NumberTheory.ABC.Decoder.Root (OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters.s P)) ↦ ec98142_758_1_242 P r

@[reducible] noncomputable def ec98142_758_1_336 :
    (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) → OAI.NumberTheory.ABC.Decoder.Root (OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters.s P) → Real :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (r : OAI.NumberTheory.ABC.Decoder.Root (OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters.s P)) ↦ ec98142_758_1_245 P r

@[reducible] noncomputable def ec98142_1129_1_0 :
    (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) → OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.Label P → Nat :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (i : OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.Label P) ↦ OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters.prime P i

@[reducible] noncomputable def ec98142_1129_1_2 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 850232) (nat_lit 1)

@[reducible] noncomputable def ec98142_1129_1_3 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 32) (nat_lit 1)

@[reducible] noncomputable def ec98142_1129_1_4 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 4000004) (nat_lit 1)

@[reducible] noncomputable def ec98142_1129_1_6 :
    OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters → Real :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) ↦ OAI.NumberTheory.ABC.Scale.S (OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters.σ P)

@[reducible] noncomputable def ec98142_1129_1_8 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 10725960) (nat_lit 1)

@[reducible] noncomputable def ec98142_1129_1_9 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 20309953695738793873570529280) (nat_lit 1)

@[reducible] noncomputable def ec98142_1129_1_10 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 1076) (nat_lit 1)

@[reducible] noncomputable def ec98142_1129_1_12 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 16124) (nat_lit 1)

@[reducible] noncomputable def ec98142_1129_1_15 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 503944) (nat_lit 1)

@[reducible] noncomputable def ec98142_1129_1_16 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 55670000) (nat_lit 1)

@[reducible] noncomputable def ec98142_1129_1_20 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 680) (nat_lit 1)

@[reducible] noncomputable def ec98142_1129_1_21 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 4531024) (nat_lit 1)

@[reducible] noncomputable def ec98142_1129_1_25 :
    OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters → Real :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale (nat_lit 385) (OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters.X P)

@[reducible] noncomputable def ec98142_1129_1_27 :
    OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters → Real :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.false (OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters.H P)

@[reducible] noncomputable def ec98142_1129_1_32 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 20309953695738793873570529280) ec98142_1129_1_9

@[reducible] noncomputable def ec98142_1129_1_33 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 10725960) ec98142_1129_1_8

@[reducible] noncomputable def ec98142_1129_1_34 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 1076) ec98142_1129_1_10

@[reducible] noncomputable def ec98142_1129_1_35 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 503944) ec98142_1129_1_15

@[reducible] noncomputable def ec98142_1129_1_38 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 16124) ec98142_1129_1_12

@[reducible] noncomputable def ec98142_1129_1_39 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 55670000) ec98142_1129_1_16

@[reducible] noncomputable def ec98142_1129_1_41 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 680) ec98142_1129_1_20

@[reducible] noncomputable def ec98142_1129_1_43 :
    Real → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 16124) ec98142_1129_1_12 → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 16124) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 16124) ec98142_1129_1_12) :=
  @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 16124) ec98142_1129_1_12

@[reducible] noncomputable def ec98142_1129_1_44 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 4000004) ec98142_1129_1_4

@[reducible] noncomputable def ec98142_1129_1_46 :
    OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters → Real :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.false (ec98142_1129_1_6 P)

@[reducible] noncomputable def ec98142_1129_1_47 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 4531024) ec98142_1129_1_21

@[reducible] noncomputable def ec98142_1129_1_48 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 32) ec98142_1129_1_3

@[reducible] noncomputable def ec98142_1129_1_49 :
    OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters → Real :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) ↦ ec98142_1129_1_14 (OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters.s P)

@[reducible] noncomputable def ec98142_1129_1_50 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 850232) ec98142_1129_1_2

@[reducible] noncomputable def ec98142_1129_1_58 :
    (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) → OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.Label P → Real :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (i : OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.Label P) ↦ ec98142_1129_1_14 (ec98142_1129_1_0 P i)

@[reducible] noncomputable def ec98142_1129_1_62 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 503944) ec98142_1129_1_35

@[reducible] noncomputable def ec98142_1129_1_63 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 55670000) ec98142_1129_1_39

@[reducible] noncomputable def ec98142_1129_1_64 :
    Real → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 16124) ec98142_1129_1_38 → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 16124) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 16124) ec98142_1129_1_38) :=
  @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 16124) ec98142_1129_1_38

@[reducible] noncomputable def ec98142_1129_1_65 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 850232) ec98142_1129_1_50

@[reducible] noncomputable def ec98142_1129_1_68 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 20309953695738793873570529280) ec98142_1129_1_32

@[reducible] noncomputable def ec98142_1129_1_69 :
    OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters → Real :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale (nat_lit 256) (ec98142_1129_1_46 P)

@[reducible] noncomputable def ec98142_1129_1_70 :
    OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters → Real :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.false (ec98142_1129_1_49 P)

@[reducible] noncomputable def ec98142_1129_1_71 :
    (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) → OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.Label P → Real :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (i : OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.Label P) ↦ Real.log (ec98142_1129_1_58 P i)

@[reducible] noncomputable def ec98142_1129_1_74 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 4531024) ec98142_1129_1_47

@[reducible] noncomputable def ec98142_1129_1_76 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 32) ec98142_1129_1_48

@[reducible] noncomputable def ec98142_1129_1_77 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 1076) ec98142_1129_1_34

@[reducible] noncomputable def ec98142_1129_1_78 :
    OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters → Real :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale (nat_lit 300) (ec98142_1129_1_46 P)

@[reducible] noncomputable def ec98142_1129_1_79 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 10725960) ec98142_1129_1_33

@[reducible] noncomputable def ec98142_1129_1_80 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 16124) ec98142_1129_1_38

@[reducible] noncomputable def ec98142_1129_1_91 :
    (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) → OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.Label P → Real :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (i : OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.Label P) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.false (ec98142_1129_1_58 P i)

@[reducible] noncomputable def ec98142_1129_1_104 :
    OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters → Real :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale (nat_lit 256) (ec98142_1129_1_70 P)

@[reducible] noncomputable def ec98142_1129_1_115 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 20309953695738793873570529280) ec98142_1129_1_68

@[reducible] noncomputable def ec98142_1129_1_116 :
    OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 1076) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 1076) (nat_lit 1)) :=
  @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 1076) (nat_lit 1) ec98142_1129_1_26 (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.nil (nat_lit 1076))

@[reducible] noncomputable def ec98142_1129_1_119 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 55670000) ec98142_1129_1_63

@[reducible] noncomputable def ec98142_1129_1_121 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 10725960) ec98142_1129_1_79

@[reducible] noncomputable def ec98142_1129_1_123 :
    OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 16124) ec98142_1129_1_80 → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 16124) ec98142_1129_1_80

@[reducible] noncomputable def ec98142_1129_1_125 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 32) ec98142_1129_1_76

@[reducible] noncomputable def ec98142_1129_1_132 :
    (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) → OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.Label P → Real :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (i : OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.Label P) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.false (ec98142_1129_1_91 P i)

@[reducible] noncomputable def ec98142_1129_1_138 :
    OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 55670000) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 55670000) (nat_lit 1)) :=
  @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 55670000) (nat_lit 1) ec98142_1129_1_56 (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.nil (nat_lit 55670000))

@[reducible] noncomputable def ec98142_1129_1_139 :
    OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 4531024) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 4531024) (nat_lit 1)) :=
  @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 4531024) (nat_lit 1) ec98142_1129_1_56 (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.nil (nat_lit 4531024))

@[reducible] noncomputable def ec98142_1129_1_140 :
    OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 20309953695738793873570529280) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 20309953695738793873570529280) (nat_lit 1)) :=
  @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 20309953695738793873570529280) (nat_lit 1) ec98142_1129_1_56 (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.nil (nat_lit 20309953695738793873570529280))

@[reducible] noncomputable def ec98142_1129_1_141 :
    OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 10725960) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 10725960) (nat_lit 1)) :=
  @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 10725960) (nat_lit 1) ec98142_1129_1_56 (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.nil (nat_lit 10725960))

@[reducible] noncomputable def ec98142_1129_1_143 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 20309953695738793873570529280) ec98142_1129_1_115

@[reducible] noncomputable def ec98142_1129_1_144 :
    OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 680) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 680) (nat_lit 1)) :=
  @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 680) (nat_lit 1) ec98142_1129_1_56 (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.nil (nat_lit 680))

@[reducible] noncomputable def ec98142_1129_1_149 :
    OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 16124) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 16124) (nat_lit 1)) :=
  @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 16124) (nat_lit 1) ec98142_1129_1_56 (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.nil (nat_lit 16124))

@[reducible] noncomputable def ec98142_1129_1_154 :
    OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 503944) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 503944) (nat_lit 1)) :=
  @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 503944) (nat_lit 1) ec98142_1129_1_56 (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.nil (nat_lit 503944))

@[reducible] noncomputable def ec98142_1129_1_157 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 32) ec98142_1129_1_125

@[reducible] noncomputable def ec98142_1129_1_158 :
    OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 850232) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 850232) (nat_lit 1)) :=
  @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 850232) (nat_lit 1) ec98142_1129_1_56 (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.nil (nat_lit 850232))

@[reducible] noncomputable def ec98142_1129_1_160 :
    OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 4000004) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 4000004) (nat_lit 1)) :=
  @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 4000004) (nat_lit 1) ec98142_1129_1_56 (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.nil (nat_lit 4000004))

@[reducible] noncomputable def ec98142_1129_1_172 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 20309953695738793873570529280) ec98142_1129_1_143

@[reducible] noncomputable def ec98142_1129_1_188 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 32) ec98142_1129_1_157

@[reducible] noncomputable def ec98142_1129_1_198 :
    OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 16124) ec98142_1129_1_38 → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 16124) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 16124) ec98142_1129_1_38) :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) ↦ ec98142_1129_1_64 (ec98142_1129_1_70 P)

@[reducible] noncomputable def ec98142_1129_1_206 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 20309953695738793873570529280) ec98142_1129_1_172

@[reducible] noncomputable def ec98142_1129_1_211 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 32) ec98142_1129_1_188

@[reducible] noncomputable def ec98142_1129_1_220 :
    (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) → OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.Label P → Nat :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (i : OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.Label P) ↦ ec98142_1129_1_167 (ec98142_1129_1_0 P i) (OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters.s P)

@[reducible] noncomputable def ec98142_1129_1_224 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 32) ec98142_1129_1_211

@[reducible] noncomputable def ec98142_1129_1_227 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 20309953695738793873570529280) ec98142_1129_1_206

@[reducible] noncomputable def ec98142_1129_1_231 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 20309953695738793873570529280) ec98142_1129_1_227

@[reducible] noncomputable def ec98142_1129_1_239 :
    (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) → OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.Label P → Real :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (i : OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.Label P) ↦ ec98142_1129_1_66 (ec98142_1129_1_49 P) (ec98142_1129_1_91 P i)

@[reducible] noncomputable def ec98142_1129_1_240 :
    OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 1076) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 1076) ec98142_1129_1_10) :=
  @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 1076) ec98142_1129_1_10 ec98142_1129_1_56 ec98142_1129_1_116

@[reducible] noncomputable def ec98142_1129_1_241 :
    (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) → OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.Label P → Real :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (i : OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.Label P) ↦ ec98142_1129_1_14 (ec98142_1129_1_220 P i)

@[reducible] noncomputable def ec98142_1129_1_242 :
    OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 55670000) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 55670000) ec98142_1129_1_16) :=
  @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 55670000) ec98142_1129_1_16 ec98142_1129_1_26 ec98142_1129_1_138

@[reducible] noncomputable def ec98142_1129_1_243 :
    (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) → OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.Label P → Int :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (i : OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.Label P) ↦ ec98142_1129_1_13 (ec98142_1129_1_220 P i)

@[reducible] noncomputable def ec98142_1129_1_244 :
    (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) → OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.Label P → Real :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (i : OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.Label P) ↦ ec98142_1129_1_168 (ec98142_1129_1_58 P i) (OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters.s P)

@[reducible] noncomputable def ec98142_1129_1_245 :
    OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 850232) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 850232) ec98142_1129_1_2) :=
  @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 850232) ec98142_1129_1_2 ec98142_1129_1_23 ec98142_1129_1_158

@[reducible] noncomputable def ec98142_1129_1_246 :
    OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters → Real :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) ↦ ec98142_1129_1_168 (ec98142_1129_1_6 P) ec98142_1129_1_40

@[reducible] noncomputable def ec98142_1129_1_249 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 20309953695738793873570529280) ec98142_1129_1_231

@[reducible] noncomputable def ec98142_1129_1_250 :
    OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 16124) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 16124) ec98142_1129_1_12) :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) ↦ ec98142_1129_1_43 (ec98142_1129_1_46 P) ec98142_1129_1_149

@[reducible] noncomputable def ec98142_1129_1_252 :
    (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) → OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.Label P → Real :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (i : OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.Label P) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.false (ec98142_1129_1_241 P i)

@[reducible] noncomputable def ec98142_1129_1_253 :
    (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) → OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.Label P → Real :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (i : OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.Label P) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.false (ec98142_1129_1_244 P i)

@[reducible] noncomputable def ec98142_1129_1_254 :
    (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) → OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.Label P → Real :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (i : OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.Label P) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.false (ec98142_1129_1_239 P i)

@[reducible] noncomputable def ec98142_1129_1_256 :
    OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters → Real :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.false (ec98142_1129_1_246 P)

@[reducible] noncomputable def ec98142_1129_1_260 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 20309953695738793873570529280) ec98142_1129_1_249

@[reducible] noncomputable def ec98142_1129_1_264 :
    (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) → OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.Label P → Real :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (i : OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.Label P) ↦ ec98142_1129_1_22 (ec98142_1129_1_243 P i)

@[reducible] noncomputable def ec98142_1129_1_267 :
    OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 10725960) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 10725960) ec98142_1129_1_8) :=
  @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 10725960) ec98142_1129_1_8 ec98142_1129_1_88 ec98142_1129_1_141

@[reducible] noncomputable def ec98142_1129_1_268 :
    OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters → Real :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale (nat_lit 64) (ec98142_1129_1_256 P)

@[reducible] noncomputable def ec98142_1129_1_269 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 20309953695738793873570529280) ec98142_1129_1_260

@[reducible] noncomputable def ec98142_1129_1_274 :
    (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) → OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.Label P → Real :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (i : OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.Label P) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.false (ec98142_1129_1_264 P i)

@[reducible] noncomputable def ec98142_1129_1_285 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 20309953695738793873570529280) ec98142_1129_1_269

@[reducible] noncomputable def ec98142_1129_1_292 :
    OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters → Real :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) ↦ ec98142_1129_1_66 (@OfNat.ofNat.{0} Real (nat_lit 10000) (@instOfNatAtLeastTwo.{0} Real (nat_lit 10000) Real.instNatCast (@Nat.instAtLeastTwoHAddOfNat (@OfNat.ofNat.{0} Nat (nat_lit 9999) (instOfNatNat (nat_lit 9999))) (@Nat.instNeZeroSucc (@OfNat.ofNat.{0} Nat (nat_lit 9998) (instOfNatNat (nat_lit 9998))))))) (OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters.X P)

@[reducible] noncomputable def ec98142_1129_1_293 :
    (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) → OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.Label P → Int → Int :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (i : OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.Label P) (z : Int) ↦ @HMod.hMod.{0, 0, 0} Int Int Int (@instHMod.{0} Int Int.instMod) z (ec98142_1129_1_243 P i)

@[reducible] noncomputable def ec98142_1129_1_301 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 20309953695738793873570529280) ec98142_1129_1_285

@[reducible] noncomputable def ec98142_1129_1_309 :
    OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters → Real :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) ↦ ec98142_1129_1_66 ec98142_1129_1_255 (OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters.X P)

@[reducible] noncomputable def ec98142_1129_1_310 :
    OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters → Real :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) ↦ ec98142_1129_1_66 ec98142_1129_1_257 (OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters.X P)

@[reducible] noncomputable def ec98142_1129_1_312 :
    OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 850232) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 850232) ec98142_1129_1_50) :=
  @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 850232) ec98142_1129_1_50 ec98142_1129_1_28 ec98142_1129_1_245

@[reducible] noncomputable def ec98142_1129_1_313 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 20309953695738793873570529280) ec98142_1129_1_301

@[reducible] noncomputable def ec98142_1129_1_315 :
    OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters → Real :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) ↦ ec98142_1129_1_66 (ec98142_1129_1_11 ec98142_1129_1_236) (OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters.X P)

@[reducible] noncomputable def ec98142_1129_1_316 :
    OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 55670000) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 55670000) ec98142_1129_1_39) :=
  @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 55670000) ec98142_1129_1_39 ec98142_1129_1_23 ec98142_1129_1_242

@[reducible] noncomputable def ec98142_1129_1_317 :
    OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters → Real :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) ↦ Real.exp (ec98142_1129_1_309 P)

@[reducible] noncomputable def ec98142_1129_1_320 :
    (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) → OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.Label P → Int → Int :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (i : OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.Label P) (z : Int) ↦ @abs.{0} Int instLatticeInt Int.instAddGroup (ec98142_1129_1_293 P i z)

@[reducible] noncomputable def ec98142_1129_1_325 :
    OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters → Real :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) ↦ Real.exp (ec98142_1129_1_315 P)

@[reducible] noncomputable def ec98142_1129_1_327 :
    OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters → Real :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) ↦ Real.exp (ec98142_1129_1_310 P)

@[reducible] noncomputable def ec98142_1129_1_333 :
    OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters → Real :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.false (ec98142_1129_1_317 P)

@[reducible] noncomputable def ec98142_1129_1_334 :
    OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters → Real :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.false (ec98142_1129_1_327 P)

@[reducible] noncomputable def ec98142_1129_1_337 :
    (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) → OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.Label P → Int → Real :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (i : OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.Label P) (z : Int) ↦ @abs.{0} Real Real.lattice Real.instAddGroup (ec98142_1129_1_22 (ec98142_1129_1_293 P i z))

@[reducible] noncomputable def ec98142_1129_1_339 :
    OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 16124) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 16124) ec98142_1129_1_38) :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) ↦ ec98142_1129_1_198 P (ec98142_1129_1_250 P)

@[reducible] noncomputable def ec98142_1129_1_341 :
    (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) → OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.Label P → Int → Real :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (i : OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.Label P) (z : Int) ↦ ec98142_1129_1_22 (ec98142_1129_1_320 P i z)

@[reducible] noncomputable def ec98142_1129_1_347 :
    OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 680) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 680) ec98142_1129_1_20) :=
  @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 680) ec98142_1129_1_20 ec98142_1129_1_248 ec98142_1129_1_144

@[reducible] noncomputable def ec98142_1129_1_349 :
    (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) → OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.Label P → Int → Real :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (i : OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.Label P) (z : Int) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.false (ec98142_1129_1_337 P i z)

@[reducible] noncomputable def ec98142_1129_1_351 :
    (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) → OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.Label P → Int → Real :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (i : OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.Label P) (z : Int) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.false (ec98142_1129_1_341 P i z)

@[reducible] noncomputable def ec98142_1129_1_352 :
    OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 503944) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 503944) ec98142_1129_1_15) :=
  @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 503944) ec98142_1129_1_15 ec98142_1129_1_248 ec98142_1129_1_154

@[reducible] noncomputable def ec98142_1129_1_354 :
    OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 4531024) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 4531024) ec98142_1129_1_21) :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) ↦ @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 4531024) ec98142_1129_1_21 (ec98142_1129_1_256 P) ec98142_1129_1_139

@[reducible] noncomputable def ec98142_1129_1_359 :
    OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 850232) ec98142_1129_1_65 ec98142_1129_1_312

@[reducible] noncomputable def ec98142_1129_1_365 :
    OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 4000004) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 4000004) ec98142_1129_1_4) :=
  @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 4000004) ec98142_1129_1_4 ec98142_1129_1_273 ec98142_1129_1_160

@[reducible] noncomputable def ec98142_1129_1_368 :
    OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters → Real :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) ↦ ec98142_1129_1_66 (ec98142_1129_1_327 P) (OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters.H P)

@[reducible] noncomputable def ec98142_1129_1_371 :
    OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters → Real :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) ↦ ec98142_1129_1_66 (ec98142_1129_1_317 P) (OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters.H P)

@[reducible] noncomputable def ec98142_1129_1_374 :
    OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters → Real :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) ↦ Real.exp (ec98142_1129_1_368 P)

@[reducible] noncomputable def ec98142_1129_1_376 :
    OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters → Real :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.false (ec98142_1129_1_368 P)

@[reducible] noncomputable def ec98142_1129_1_378 :
    OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 16124) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 16124) ec98142_1129_1_12) :=
  ec98142_1129_1_43 ec98142_1129_1_279 ec98142_1129_1_149

@[reducible] noncomputable def ec98142_1129_1_380 :
    OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters → Real :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.false (ec98142_1129_1_371 P)

@[reducible] noncomputable def ec98142_1129_1_383 :
    OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 55670000) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 55670000) ec98142_1129_1_63) :=
  @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 55670000) ec98142_1129_1_63 ec98142_1129_1_29 ec98142_1129_1_316

@[reducible] noncomputable def ec98142_1129_1_386 :
    OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters → Real :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.false (ec98142_1129_1_374 P)

@[reducible] noncomputable def ec98142_1129_1_387 :
    OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) ↦ ec98142_1129_1_123 (ec98142_1129_1_339 P)

@[reducible] noncomputable def ec98142_1129_1_391 :
    OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 680) ec98142_1129_1_41 ec98142_1129_1_347

@[reducible] noncomputable def ec98142_1129_1_401 :
    OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 20309953695738793873570529280) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 20309953695738793873570529280) ec98142_1129_1_9) :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) ↦ @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 20309953695738793873570529280) ec98142_1129_1_9 (ec98142_1129_1_309 P) ec98142_1129_1_140

@[reducible] noncomputable def ec98142_1129_1_405 :
    OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 1076) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 1076) ec98142_1129_1_34) :=
  @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 1076) ec98142_1129_1_34 ec98142_1129_1_248 ec98142_1129_1_240

@[reducible] noncomputable def ec98142_1129_1_406 :
    OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 503944) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 503944) ec98142_1129_1_35) :=
  @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 503944) ec98142_1129_1_35 ec98142_1129_1_28 ec98142_1129_1_352

@[reducible] noncomputable def ec98142_1129_1_407 :
    OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 4000004) ec98142_1129_1_44 ec98142_1129_1_365

@[reducible] noncomputable def ec98142_1129_1_411 :
    OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 32) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 32) (nat_lit 1)) :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) ↦ @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 32) (nat_lit 1) (ec98142_1129_1_386 P) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.nil (nat_lit 32))

@[reducible] noncomputable def ec98142_1129_1_413 :
    OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 4531024) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 4531024) ec98142_1129_1_47) :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) ↦ @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 4531024) ec98142_1129_1_47 (ec98142_1129_1_46 P) (ec98142_1129_1_354 P)

@[reducible] noncomputable def ec98142_1129_1_416 :
    OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 10725960) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 10725960) ec98142_1129_1_33) :=
  @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 10725960) ec98142_1129_1_33 ec98142_1129_1_248 ec98142_1129_1_267

@[reducible] noncomputable def ec98142_1129_1_423 :
    OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 16124) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 16124) ec98142_1129_1_38) :=
  ec98142_1129_1_64 ec98142_1129_1_29 ec98142_1129_1_378

@[reducible] noncomputable def ec98142_1129_1_424 :
    OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 55670000) ec98142_1129_1_119 ec98142_1129_1_383

@[reducible] noncomputable def ec98142_1129_1_440 :
    OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 1076) ec98142_1129_1_77 ec98142_1129_1_405

@[reducible] noncomputable def ec98142_1129_1_441 :
    OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 503944) ec98142_1129_1_62 ec98142_1129_1_406

@[reducible] noncomputable def ec98142_1129_1_449 :
    OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 16124) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 16124) ec98142_1129_1_38) :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) ↦ ec98142_1129_1_198 P ec98142_1129_1_378

@[reducible] noncomputable def ec98142_1129_1_460 :
    OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 4531024) ec98142_1129_1_74 (ec98142_1129_1_413 P)

@[reducible] noncomputable def ec98142_1129_1_471 :
    OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env :=
  ec98142_1129_1_123 ec98142_1129_1_423

@[reducible] noncomputable def ec98142_1129_1_481 :
    OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) ↦ ec98142_1129_1_123 (ec98142_1129_1_449 P)

@[reducible] noncomputable def ec98142_1129_1_490 :
    OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 20309953695738793873570529280) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 20309953695738793873570529280) ec98142_1129_1_32) :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) ↦ @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 20309953695738793873570529280) ec98142_1129_1_32 (ec98142_1129_1_246 P) (ec98142_1129_1_401 P)

@[reducible] noncomputable def ec98142_1129_1_496 :
    OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 10725960) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 10725960) ec98142_1129_1_79) :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) ↦ @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 10725960) ec98142_1129_1_79 (ec98142_1129_1_256 P) ec98142_1129_1_416

@[reducible] noncomputable def ec98142_1129_1_497 :
    OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 20309953695738793873570529280) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 20309953695738793873570529280) ec98142_1129_1_68) :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) ↦ @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 20309953695738793873570529280) ec98142_1129_1_68 (OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters.X P) (ec98142_1129_1_490 P)

@[reducible] noncomputable def ec98142_1129_1_507 :
    OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 10725960) ec98142_1129_1_121 (ec98142_1129_1_496 P)

@[reducible] noncomputable def ec98142_1129_1_512 :
    OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 32) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 32) ec98142_1129_1_3) :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) ↦ @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 32) ec98142_1129_1_3 (ec98142_1129_1_368 P) (ec98142_1129_1_411 P)

@[reducible] noncomputable def ec98142_1129_1_537 :
    OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 20309953695738793873570529280) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 20309953695738793873570529280) ec98142_1129_1_115) :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) ↦ @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 20309953695738793873570529280) ec98142_1129_1_115 (ec98142_1129_1_376 P) (ec98142_1129_1_497 P)

@[reducible] noncomputable def ec98142_1129_1_538 :
    (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) → OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.Label P → Int → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 32) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 32) ec98142_1129_1_48) :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (i : OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.Label P) (z : Int) ↦ @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 32) ec98142_1129_1_48 (ec98142_1129_1_349 P i z) (ec98142_1129_1_512 P)

@[reducible] noncomputable def ec98142_1129_1_555 :
    (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) → OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.Label P → Int → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 32) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 32) ec98142_1129_1_76) :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (i : OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.Label P) (z : Int) ↦ @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 32) ec98142_1129_1_76 (ec98142_1129_1_351 P i z) (ec98142_1129_1_538 P i z)

@[reducible] noncomputable def ec98142_1129_1_556 :
    OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 20309953695738793873570529280) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 20309953695738793873570529280) ec98142_1129_1_143) :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) ↦ @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 20309953695738793873570529280) ec98142_1129_1_143 (ec98142_1129_1_334 P) (ec98142_1129_1_537 P)

@[reducible] noncomputable def ec98142_1129_1_561 :
    (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) → OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.Label P → Int → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 32) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 32) ec98142_1129_1_125) :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (i : OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.Label P) (z : Int) ↦ @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 32) ec98142_1129_1_125 (ec98142_1129_1_274 P i) (ec98142_1129_1_555 P i z)

@[reducible] noncomputable def ec98142_1129_1_563 :
    OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 20309953695738793873570529280) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 20309953695738793873570529280) ec98142_1129_1_172) :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) ↦ @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 20309953695738793873570529280) ec98142_1129_1_172 (ec98142_1129_1_310 P) (ec98142_1129_1_556 P)

@[reducible] noncomputable def ec98142_1129_1_568 :
    (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) → OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.Label P → Int → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 32) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 32) ec98142_1129_1_157) :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (i : OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.Label P) (z : Int) ↦ @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 32) ec98142_1129_1_157 (ec98142_1129_1_252 P i) (ec98142_1129_1_561 P i z)

@[reducible] noncomputable def ec98142_1129_1_571 :
    (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) → OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.Label P → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 20309953695738793873570529280) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 20309953695738793873570529280) ec98142_1129_1_206) :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (i : OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.Label P) ↦ @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 20309953695738793873570529280) ec98142_1129_1_206 (ec98142_1129_1_254 P i) (ec98142_1129_1_563 P)

@[reducible] noncomputable def ec98142_1129_1_574 :
    (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) → OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.Label P → Int → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 32) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 32) ec98142_1129_1_188) :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (i : OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.Label P) (z : Int) ↦ @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 32) ec98142_1129_1_188 (ec98142_1129_1_253 P i) (ec98142_1129_1_568 P i z)

@[reducible] noncomputable def ec98142_1129_1_576 :
    (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) → OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.Label P → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 20309953695738793873570529280) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 20309953695738793873570529280) ec98142_1129_1_227) :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (i : OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.Label P) ↦ @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 20309953695738793873570529280) ec98142_1129_1_227 (ec98142_1129_1_70 P) (ec98142_1129_1_571 P i)

@[reducible] noncomputable def ec98142_1129_1_579 :
    (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) → OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.Label P → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 20309953695738793873570529280) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 20309953695738793873570529280) ec98142_1129_1_231) :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (i : OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.Label P) ↦ @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 20309953695738793873570529280) ec98142_1129_1_231 (ec98142_1129_1_132 P i) (ec98142_1129_1_576 P i)

@[reducible] noncomputable def ec98142_1129_1_580 :
    (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) → OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.Label P → Int → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 32) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 32) ec98142_1129_1_211) :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (i : OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.Label P) (z : Int) ↦ @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 32) ec98142_1129_1_211 (ec98142_1129_1_239 P i) (ec98142_1129_1_574 P i z)

@[reducible] noncomputable def ec98142_1129_1_582 :
    (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) → OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.Label P → Int → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (i : OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.Label P) (z : Int) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 32) ec98142_1129_1_224 (ec98142_1129_1_580 P i z)

@[reducible] noncomputable def ec98142_1129_1_589 :
    (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) → OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.Label P → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 20309953695738793873570529280) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 20309953695738793873570529280) ec98142_1129_1_249) :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (i : OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.Label P) ↦ @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 20309953695738793873570529280) ec98142_1129_1_249 (ec98142_1129_1_256 P) (ec98142_1129_1_579 P i)

@[reducible] noncomputable def ec98142_1129_1_592 :
    (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) → OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.Label P → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 20309953695738793873570529280) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 20309953695738793873570529280) ec98142_1129_1_260) :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (i : OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.Label P) ↦ @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 20309953695738793873570529280) ec98142_1129_1_260 (ec98142_1129_1_46 P) (ec98142_1129_1_589 P i)

@[reducible] noncomputable def ec98142_1129_1_594 :
    (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) → OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.Label P → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 20309953695738793873570529280) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 20309953695738793873570529280) ec98142_1129_1_269) :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (i : OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.Label P) ↦ @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 20309953695738793873570529280) ec98142_1129_1_269 (ec98142_1129_1_27 P) (ec98142_1129_1_592 P i)

@[reducible] noncomputable def ec98142_1129_1_597 :
    (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) → OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.Label P → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 20309953695738793873570529280) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 20309953695738793873570529280) ec98142_1129_1_285) :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (i : OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.Label P) ↦ @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 20309953695738793873570529280) ec98142_1129_1_285 (ec98142_1129_1_380 P) (ec98142_1129_1_594 P i)

@[reducible] noncomputable def ec98142_1129_1_600 :
    (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) → OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.Label P → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 20309953695738793873570529280) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 20309953695738793873570529280) ec98142_1129_1_301) :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (i : OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.Label P) ↦ @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 20309953695738793873570529280) ec98142_1129_1_301 (ec98142_1129_1_333 P) (ec98142_1129_1_597 P i)

@[reducible] noncomputable def ec98142_1129_1_604 :
    (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) → OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.Label P → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (i : OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.Label P) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 20309953695738793873570529280) ec98142_1129_1_313 (ec98142_1129_1_600 P i)

@[reducible] noncomputable def ec98142_1129_1_767 :
    (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) → OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.Label P → Int :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (i : OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.Label P) ↦ ec98142_1129_1_243 P i

@[reducible] noncomputable def ec98142_1129_1_768 :
    (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) → OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.Label P → Real :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (i : OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.Label P) ↦ ec98142_1129_1_253 P i

@[reducible] noncomputable def ec98142_1129_1_769 :
    (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) → OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.Label P → Real :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (i : OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.Label P) ↦ ec98142_1129_1_239 P i

@[reducible] noncomputable def ec98142_1129_1_770 :
    (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) → OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.Label P → Real :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (i : OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.Label P) ↦ ec98142_1129_1_274 P i

@[reducible] noncomputable def ec98142_1129_1_771 :
    (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) → OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.Label P → Int → Real :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (i : OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.Label P) (z : Int) ↦ ec98142_1129_1_341 P i z

@[reducible] noncomputable def ec98142_1129_1_772 :
    (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) → OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.Label P → Int → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 32) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 32) ec98142_1129_1_188) :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (i : OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.Label P) (z : Int) ↦ ec98142_1129_1_574 P i z

@[reducible] noncomputable def ec98142_1129_1_773 :
    (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) → OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.Label P → Int → Real :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (i : OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.Label P) (z : Int) ↦ ec98142_1129_1_349 P i z

@[reducible] noncomputable def ec98142_1129_1_777 :
    (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) → OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.Label P → Int → Int :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (i : OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.Label P) (z : Int) ↦ ec98142_1129_1_293 P i z

@[reducible] noncomputable def ec98142_1129_1_778 :
    (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) → OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.Label P → Int → Int :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (i : OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.Label P) (z : Int) ↦ ec98142_1129_1_320 P i z

@[reducible] noncomputable def ec98142_1129_1_779 :
    (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) → OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.Label P → Int → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (i : OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.Label P) (z : Int) ↦ ec98142_1129_1_582 P i z

@[reducible] noncomputable def ec98142_1129_1_780 :
    (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) → OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.Label P → Int → Real :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (i : OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.Label P) (z : Int) ↦ ec98142_1129_1_337 P i z

@[reducible] noncomputable def ec98142_1129_1_782 :
    (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) → OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.Label P → Int → Real :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (i : OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.Label P) (z : Int) ↦ ec98142_1129_1_351 P i z

end OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport
end
end

section
-- module Solutions.OAIQ844VE.EffectiveVojta_Obstruction_Padding
attribute [-instance] _root_.AlgebraicGeometry.AffineSpace.instSmoothOverSchemeInferInstanceOverClass_solutions _root_.AlgebraicGeometry.IsSchemeTheoreticallyDominant.instToImage_solutions _root_.AlgebraicGeometry.Scheme.IdealSheafData.instIsIntegralSubschemeVanishingIdealClosureCarrierCarrierCommRingCatSingletonSet_solutions _root_.AlgebraicGeometry.Scheme.IdealSheafData.instIsReducedSubschemeVanishingIdeal_solutions _root_.AlgebraicGeometry.flat_fromSpecStalk _root_.DualNumber.localRing _root_.OAI.NumberTheory.ABC.Scale.instNeZeroNatMstar _root_.OAI.NumberTheory.ABC.Scale.instNeZeroNatN _root_.OAI.NumberTheory.ABC.Scale.instNeZeroNatN_1 _root_.OAI.NumberTheory.EffectiveVojta.ManySortedModel.instCommRingZ _root_.OAI.NumberTheory.Transcendence.Deep.instPreservesLimitsOfShapeArrowLeftFunc_solutions _root_.OAI.NumberTheory.Transcendence.Deep.instPreservesLimitsOfShapeArrowRightFunc_solutions _root_.OAI.NumberTheory.Transcendence.GA.Piece.instCommRingDeg0 _root_.OAI.NumberTheory.Transcendence.GA.Piece.instMulDeg0 _root_.OAI.NumberTheory.Transcendence.GA.Piece.instNatCastDeg0 _root_.OAI.NumberTheory.Transcendence.GA.Piece.instPowDeg0Nat _root_.OAI.NumberTheory.Transcendence.PrelogSh.instPowOverNat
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

/-- A tiny representative at each replacement scenario. -/
def FitsLabel (x : Label P → Mask P) : Prop :=
  ∀ i, i ≠ P.star → _root_.OAI.NumberTheory.ABC.Effective.Fold.Tiny (span P 380) (x i) ∧
    reduceHom P.s (P.prime i) (x i) = reduceHom P.s (P.prime i) (x P.star)

/-- Use canonical representatives in the replacements. -/
def rep (x : Mask P) (i : Label P) : Mask P :=
  if i = P.star then x else reduce (P.prime i) x

lemma rep_star (x : Mask P) : rep x P.star = x := ite_eq_left rfl

@[reducible] noncomputable def ec69537_1574_1_2 :
    (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) → (ℓ : Nat) → @MonoidHom.{0, 0} (@OAI.NumberTheory.ABC.Decoder.G.{0} (OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters.s P) Int Int.instCommRing) (@OAI.NumberTheory.ABC.Decoder.G.{0} (OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters.s P) (ZMod (@HPow.hPow.{0, 0, 0} Nat Nat Nat (@instHPow.{0, 0} Nat Nat (@NPow.toPow.{0} Nat (@Monoid.toNPow.{0} Nat Nat.instMonoid))) ℓ (OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters.s P))) (ZMod.commRing (@HPow.hPow.{0, 0, 0} Nat Nat Nat (@instHPow.{0, 0} Nat Nat (@NPow.toPow.{0} Nat (@Monoid.toNPow.{0} Nat Nat.instMonoid))) ℓ (OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters.s P)))) (@MulOneClass.toMulOne.{0} (@OAI.NumberTheory.ABC.Decoder.G.{0} (OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters.s P) Int Int.instCommRing) (@Monoid.toMulOneClass.{0} (@OAI.NumberTheory.ABC.Decoder.G.{0} (OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters.s P) Int Int.instCommRing) (@OAI.LinearAlgebra.Unitriangular.instMonoid.{0} Int Int.instCommRing (@HAdd.hAdd.{0, 0, 0} Nat Nat Nat (@instHAdd.{0} Nat instAddNat) (OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters.s P) (@OfNat.ofNat.{0} Nat (nat_lit 1) (instOfNatNat (nat_lit 1))))))) (@MulOneClass.toMulOne.{0} (@OAI.NumberTheory.ABC.Decoder.G.{0} (OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters.s P) (ZMod (@HPow.hPow.{0, 0, 0} Nat Nat Nat (@instHPow.{0, 0} Nat Nat (@NPow.toPow.{0} Nat (@Monoid.toNPow.{0} Nat Nat.instMonoid))) ℓ (OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters.s P))) (ZMod.commRing (@HPow.hPow.{0, 0, 0} Nat Nat Nat (@instHPow.{0, 0} Nat Nat (@NPow.toPow.{0} Nat (@Monoid.toNPow.{0} Nat Nat.instMonoid))) ℓ (OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters.s P)))) (@Monoid.toMulOneClass.{0} (@OAI.NumberTheory.ABC.Decoder.G.{0} (OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters.s P) (ZMod (@HPow.hPow.{0, 0, 0} Nat Nat Nat (@instHPow.{0, 0} Nat Nat (@NPow.toPow.{0} Nat (@Monoid.toNPow.{0} Nat Nat.instMonoid))) ℓ (OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters.s P))) (ZMod.commRing (@HPow.hPow.{0, 0, 0} Nat Nat Nat (@instHPow.{0, 0} Nat Nat (@NPow.toPow.{0} Nat (@Monoid.toNPow.{0} Nat Nat.instMonoid))) ℓ (OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters.s P)))) (@OAI.LinearAlgebra.Unitriangular.instMonoid.{0} (ZMod (@HPow.hPow.{0, 0, 0} Nat Nat Nat (@instHPow.{0, 0} Nat Nat (@NPow.toPow.{0} Nat (@Monoid.toNPow.{0} Nat Nat.instMonoid))) ℓ (OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters.s P))) (ZMod.commRing (@HPow.hPow.{0, 0, 0} Nat Nat Nat (@instHPow.{0, 0} Nat Nat (@NPow.toPow.{0} Nat (@Monoid.toNPow.{0} Nat Nat.instMonoid))) ℓ (OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters.s P))) (@HAdd.hAdd.{0, 0, 0} Nat Nat Nat (@instHAdd.{0} Nat instAddNat) (OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters.s P) (@OfNat.ofNat.{0} Nat (nat_lit 1) (instOfNatNat (nat_lit 1))))))) :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) ↦ OAI.NumberTheory.ABC.Effective.Fold.reduceHom (OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters.s P)

@[reducible] noncomputable def ec69537_1574_1_3 :
    OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters → Real :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) ↦ OAI.NumberTheory.ABC.Scale.S (OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters.σ P)

@[reducible] noncomputable def ec69537_1574_1_4 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 4000004) (nat_lit 1)

@[reducible] noncomputable def ec69537_1574_1_6 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 19924768308) (nat_lit 1)

@[reducible] noncomputable def ec69537_1574_1_7 :
    (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) → OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.Mask P → OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.Label P → OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.Mask P :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (x : OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.Mask P) ↦ @OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.rep P x

@[reducible] noncomputable def ec69537_1574_1_8 :
    OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters → Nat :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) ↦ OAI.NumberTheory.ABC.Scale.N (OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters.σ P)

@[reducible] noncomputable def ec69537_1574_1_9 :
    (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) → (c : Prop) → [h : Decidable c] → OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.Mask P → OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.Mask P → OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.Mask P :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) ↦ @ite.{1} (OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.Mask P)

@[reducible] noncomputable def ec69537_1574_1_11 :
    OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters → (R : Type) → [CommRing.{0} R] → Type :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) ↦ OAI.NumberTheory.ABC.Decoder.G.{0} (OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters.s P)

@[reducible] noncomputable def ec69537_1574_1_14 :
    OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters → Real :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale (nat_lit 380) (OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters.X P)

@[reducible] noncomputable def ec69537_1574_1_17 :
    OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters → Real :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.false (OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters.H P)

@[reducible] noncomputable def ec69537_1574_1_20 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 19924768308) ec69537_1574_1_6

@[reducible] noncomputable def ec69537_1574_1_21 :
    OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters → Real :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) ↦ ec69537_1574_1_1 (OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters.s P)

@[reducible] noncomputable def ec69537_1574_1_23 :
    (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) → OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.Mask P → OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.Mask P :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (x : OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.Mask P) ↦ ec69537_1574_1_7 P x (OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters.star P)

@[reducible] noncomputable def ec69537_1574_1_24 :
    OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters → Real :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.false (ec69537_1574_1_3 P)

@[reducible] noncomputable def ec69537_1574_1_26 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 4000004) ec69537_1574_1_4

@[reducible] noncomputable def ec69537_1574_1_28 :
    (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) → (N : Type) → [MulOne.{0} (@ec69537_1574_1_11 P Int Int.instCommRing)] → [MulOne.{0} N] → Type :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) ↦ MonoidHom.{0, 0} (@ec69537_1574_1_11 P Int Int.instCommRing)

@[reducible] noncomputable def ec69537_1574_1_29 :
    (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) → {N : Type} → [inst : MulOne.{0} (@ec69537_1574_1_11 P Int Int.instCommRing)] → [inst_1 : MulOne.{0} N] → FunLike.{1, 1, 1} (@MonoidHom.{0, 0} (@ec69537_1574_1_11 P Int Int.instCommRing) N inst inst_1) (@ec69537_1574_1_11 P Int Int.instCommRing) N :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) ↦ @MonoidHom.instFunLike.{0, 0} (@ec69537_1574_1_11 P Int Int.instCommRing)

@[reducible] noncomputable def ec69537_1574_1_34 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 19924768308) ec69537_1574_1_20

@[reducible] noncomputable def ec69537_1574_1_36 :
    OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters → Real :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.false (ec69537_1574_1_21 P)

@[reducible] noncomputable def ec69537_1574_1_41 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 19924768308) ec69537_1574_1_34

@[reducible] noncomputable def ec69537_1574_1_43 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 19924768308) ec69537_1574_1_41

@[reducible] noncomputable def ec69537_1574_1_44 :
    OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 19924768308) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 19924768308) (nat_lit 1)) :=
  @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 19924768308) (nat_lit 1) ec69537_1574_1_31 (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.nil (nat_lit 19924768308))

@[reducible] noncomputable def ec69537_1574_1_45 :
    OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 4000004) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 4000004) (nat_lit 1)) :=
  @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 4000004) (nat_lit 1) ec69537_1574_1_31 (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.nil (nat_lit 4000004))

@[reducible] noncomputable def ec69537_1574_1_48 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 19924768308) ec69537_1574_1_43

@[reducible] noncomputable def ec69537_1574_1_49 :
    OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters → Nat :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) ↦ @HAdd.hAdd.{0, 0, 0} Nat Nat Nat (@instHAdd.{0} Nat instAddNat) (OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters.s P) ec69537_1574_1_22

@[reducible] noncomputable def ec69537_1574_1_50 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 19924768308) ec69537_1574_1_48

@[reducible] noncomputable def ec69537_1574_1_51 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 19924768308) ec69537_1574_1_50

@[reducible] noncomputable def ec69537_1574_1_54 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 19924768308) ec69537_1574_1_51

@[reducible] noncomputable def ec69537_1574_1_56 :
    OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters → Real :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) ↦ @HPow.hPow.{0, 0, 0} Real Nat Real (@instHPow.{0, 0} Real Nat (@NPow.toPow.{0} Real (@Monoid.toNPow.{0} Real Real.instMonoid))) (ec69537_1574_1_3 P) ec69537_1574_1_25

@[reducible] noncomputable def ec69537_1574_1_57 :
    OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 19924768308) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 19924768308) ec69537_1574_1_6) :=
  @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 19924768308) ec69537_1574_1_6 ec69537_1574_1_15 ec69537_1574_1_44

@[reducible] noncomputable def ec69537_1574_1_58 :
    OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters → Real :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) ↦ OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.span P ec69537_1574_1_53

@[reducible] noncomputable def ec69537_1574_1_59 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 19924768308) ec69537_1574_1_54

@[reducible] noncomputable def ec69537_1574_1_62 :
    OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters → Real :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.false (ec69537_1574_1_56 P)

@[reducible] noncomputable def ec69537_1574_1_66 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 19924768308) ec69537_1574_1_59

@[reducible] noncomputable def ec69537_1574_1_67 :
    (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) → @OAI.NumberTheory.ABC.Decoder.G.{0} (OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters.s P) Int Int.instCommRing → Prop :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) ↦ @OAI.NumberTheory.ABC.Effective.Fold.Tiny (OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters.s P) (ec69537_1574_1_58 P)

@[reducible] noncomputable def ec69537_1574_1_68 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 19924768308) ec69537_1574_1_66

@[reducible] noncomputable def ec69537_1574_1_71 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 19924768308) ec69537_1574_1_68

@[reducible] noncomputable def ec69537_1574_1_73 :
    OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters → Real :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) ↦ ec69537_1574_1_37 (@OfNat.ofNat.{0} Real (nat_lit 10000) (@instOfNatAtLeastTwo.{0} Real (nat_lit 10000) Real.instNatCast (@Nat.instAtLeastTwoHAddOfNat (@OfNat.ofNat.{0} Nat (nat_lit 9999) (instOfNatNat (nat_lit 9999))) (@Nat.instNeZeroSucc (@OfNat.ofNat.{0} Nat (nat_lit 9998) (instOfNatNat (nat_lit 9998))))))) (OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters.X P)

@[reducible] noncomputable def ec69537_1574_1_74 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 19924768308) ec69537_1574_1_71

@[reducible] noncomputable def ec69537_1574_1_75 :
    (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) → MulOne.{0} (@ec69537_1574_1_11 P Int Int.instCommRing) :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) ↦ @MulOneClass.toMulOne.{0} (@ec69537_1574_1_11 P Int Int.instCommRing) (@Monoid.toMulOneClass.{0} (@ec69537_1574_1_11 P Int Int.instCommRing) (@OAI.LinearAlgebra.Unitriangular.instMonoid.{0} Int Int.instCommRing (ec69537_1574_1_49 P)))

@[reducible] noncomputable def ec69537_1574_1_76 :
    OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters → Real :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) ↦ ec69537_1574_1_37 ec69537_1574_1_64 (OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters.X P)

@[reducible] noncomputable def ec69537_1574_1_77 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 19924768308) ec69537_1574_1_74

@[reducible] noncomputable def ec69537_1574_1_78 :
    OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters → Real :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) ↦ ec69537_1574_1_37 ec69537_1574_1_61 (OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters.X P)

@[reducible] noncomputable def ec69537_1574_1_80 :
    OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters → Real :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) ↦ Real.exp (ec69537_1574_1_78 P)

@[reducible] noncomputable def ec69537_1574_1_82 :
    OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters → Real :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) ↦ Real.exp (ec69537_1574_1_76 P)

@[reducible] noncomputable def ec69537_1574_1_83 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 19924768308) ec69537_1574_1_77

@[reducible] noncomputable def ec69537_1574_1_84 :
    OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters → Real :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.false (ec69537_1574_1_82 P)

@[reducible] noncomputable def ec69537_1574_1_85 :
    OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters → Real :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.false (ec69537_1574_1_80 P)

@[reducible] noncomputable def ec69537_1574_1_86 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 19924768308) ec69537_1574_1_83

@[reducible] noncomputable def ec69537_1574_1_89 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 19924768308) ec69537_1574_1_86

@[reducible] noncomputable def ec69537_1574_1_90 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 19924768308) ec69537_1574_1_89

@[reducible] noncomputable def ec69537_1574_1_91 :
    Nat → Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.pos ec69537_1574_1_90

@[reducible] noncomputable def ec69537_1574_1_92 :
    Nat → Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.neg ec69537_1574_1_90

@[reducible] noncomputable def ec69537_1574_1_93 :
    OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters → Real :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) ↦ ec69537_1574_1_37 (ec69537_1574_1_82 P) (OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters.H P)

@[reducible] noncomputable def ec69537_1574_1_95 :
    OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters → Real :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) ↦ ec69537_1574_1_37 (ec69537_1574_1_80 P) (OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters.H P)

@[reducible] noncomputable def ec69537_1574_1_97 :
    OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 4000004) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 4000004) ec69537_1574_1_4) :=
  @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 4000004) ec69537_1574_1_4 ec69537_1574_1_69 ec69537_1574_1_45

@[reducible] noncomputable def ec69537_1574_1_99 :
    OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters → Real :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.false (ec69537_1574_1_93 P)

@[reducible] noncomputable def ec69537_1574_1_102 :
    OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters → Real :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.false (ec69537_1574_1_95 P)

@[reducible] noncomputable def ec69537_1574_1_114 :
    OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 4000004) ec69537_1574_1_26 ec69537_1574_1_97

@[reducible] noncomputable def ec69537_1574_1_116 :
    OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 19924768308) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 19924768308) ec69537_1574_1_20) :=
  @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 19924768308) ec69537_1574_1_20 ec69537_1574_1_60 ec69537_1574_1_57

@[reducible] noncomputable def ec69537_1574_1_135 :
    Nat :=
  ec69537_1574_1_92 ec69537_1574_1_59

@[reducible] noncomputable def ec69537_1574_1_138 :
    OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 19924768308) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 19924768308) ec69537_1574_1_34) :=
  @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 19924768308) ec69537_1574_1_34 ec69537_1574_1_16 ec69537_1574_1_116

@[reducible] noncomputable def ec69537_1574_1_154 :
    OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 19924768308) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 19924768308) ec69537_1574_1_41) :=
  @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 19924768308) ec69537_1574_1_41 ec69537_1574_1_18 ec69537_1574_1_138

@[reducible] noncomputable def ec69537_1574_1_168 :
    OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 19924768308) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 19924768308) ec69537_1574_1_43) :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) ↦ @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 19924768308) ec69537_1574_1_43 (ec69537_1574_1_56 P) ec69537_1574_1_154

@[reducible] noncomputable def ec69537_1574_1_174 :
    OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 19924768308) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 19924768308) ec69537_1574_1_48) :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) ↦ @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 19924768308) ec69537_1574_1_48 ec69537_1574_1_13 (ec69537_1574_1_168 P)

@[reducible] noncomputable def ec69537_1574_1_188 :
    OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 19924768308) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 19924768308) ec69537_1574_1_50) :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) ↦ @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 19924768308) ec69537_1574_1_50 (OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters.X P) (ec69537_1574_1_174 P)

@[reducible] noncomputable def ec69537_1574_1_193 :
    OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 19924768308) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 19924768308) ec69537_1574_1_51) :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) ↦ @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 19924768308) ec69537_1574_1_51 (ec69537_1574_1_62 P) (ec69537_1574_1_188 P)

@[reducible] noncomputable def ec69537_1574_1_197 :
    OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 19924768308) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 19924768308) ec69537_1574_1_54) :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) ↦ @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 19924768308) ec69537_1574_1_54 (ec69537_1574_1_24 P) (ec69537_1574_1_193 P)

@[reducible] noncomputable def ec69537_1574_1_203 :
    OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 19924768308) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 19924768308) ec69537_1574_1_59) :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) ↦ @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 19924768308) ec69537_1574_1_59 (ec69537_1574_1_99 P) (ec69537_1574_1_197 P)

@[reducible] noncomputable def ec69537_1574_1_207 :
    OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 19924768308) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 19924768308) ec69537_1574_1_66) :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) ↦ @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 19924768308) ec69537_1574_1_66 (ec69537_1574_1_84 P) (ec69537_1574_1_203 P)

@[reducible] noncomputable def ec69537_1574_1_208 :
    OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 19924768308) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 19924768308) ec69537_1574_1_68) :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) ↦ @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 19924768308) ec69537_1574_1_68 (ec69537_1574_1_17 P) (ec69537_1574_1_207 P)

@[reducible] noncomputable def ec69537_1574_1_210 :
    OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 19924768308) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 19924768308) ec69537_1574_1_71) :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) ↦ @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 19924768308) ec69537_1574_1_71 (ec69537_1574_1_102 P) (ec69537_1574_1_208 P)

@[reducible] noncomputable def ec69537_1574_1_213 :
    OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 19924768308) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 19924768308) ec69537_1574_1_74) :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) ↦ @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 19924768308) ec69537_1574_1_74 (ec69537_1574_1_85 P) (ec69537_1574_1_210 P)

@[reducible] noncomputable def ec69537_1574_1_214 :
    OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 19924768308) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 19924768308) ec69537_1574_1_77) :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) ↦ @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 19924768308) ec69537_1574_1_77 (ec69537_1574_1_76 P) (ec69537_1574_1_213 P)

@[reducible] noncomputable def ec69537_1574_1_216 :
    OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 19924768308) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 19924768308) ec69537_1574_1_83) :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) ↦ @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 19924768308) ec69537_1574_1_83 (ec69537_1574_1_78 P) (ec69537_1574_1_214 P)

@[reducible] noncomputable def ec69537_1574_1_218 :
    OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 19924768308) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 19924768308) ec69537_1574_1_86) :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) ↦ @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 19924768308) ec69537_1574_1_86 ec69537_1574_1_70 (ec69537_1574_1_216 P)

@[reducible] noncomputable def ec69537_1574_1_219 :
    OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 19924768308) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 19924768308) ec69537_1574_1_89) :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) ↦ @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 19924768308) ec69537_1574_1_89 (ec69537_1574_1_36 P) (ec69537_1574_1_218 P)

@[reducible] noncomputable def ec69537_1574_1_224 :
    OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 19924768308) ec69537_1574_1_90 (ec69537_1574_1_219 P)

@[reducible] noncomputable def ec69537_1574_1_393 :
    (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) → OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.Mask P → OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.Mask P :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (x : OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.Mask P) ↦ ec69537_1574_1_23 P x

@[reducible] noncomputable def ec69537_1574_1_394 :
    (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) → Fin (ec69537_1574_1_8 P) → Nat :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (i : Fin (ec69537_1574_1_8 P)) ↦ OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters.prime P i

@[reducible] noncomputable def ec69537_1574_1_395 :
    (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) → OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.Mask P → Fin (ec69537_1574_1_8 P) → OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.Mask P :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (x : OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.Mask P) (i : Fin (ec69537_1574_1_8 P)) ↦ ec69537_1574_1_7 P x i

@[reducible] noncomputable def ec69537_1574_1_396 :
    (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) → (i : Fin (ec69537_1574_1_8 P)) → Decidable (@Eq.{1} (Fin (ec69537_1574_1_8 P)) i (OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters.star P)) :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (i : Fin (ec69537_1574_1_8 P)) ↦ instDecidableEqFin (ec69537_1574_1_8 P) i (OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters.star P)

@[reducible] noncomputable def ec69537_1574_1_397 :
    (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) → Fin (ec69537_1574_1_8 P) → Nat :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (i : Fin (ec69537_1574_1_8 P)) ↦ ec69537_1574_1_47 (ec69537_1574_1_394 P i) (OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters.s P)

@[reducible] noncomputable def ec69537_1574_1_398 :
    (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) → (i : Fin (ec69537_1574_1_8 P)) → CommRing.{0} (ZMod (ec69537_1574_1_397 P i)) :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (i : Fin (ec69537_1574_1_8 P)) ↦ ZMod.commRing (ec69537_1574_1_397 P i)

@[reducible] noncomputable def ec69537_1574_1_399 :
    (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) → OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.Mask P → Fin (ec69537_1574_1_8 P) → @OAI.NumberTheory.ABC.Decoder.G.{0} (OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters.s P) Int Int.instCommRing :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (x : OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.Mask P) (i : Fin (ec69537_1574_1_8 P)) ↦ @OAI.NumberTheory.ABC.Effective.Fold.reduce (OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters.s P) (ec69537_1574_1_394 P i) x

@[reducible] noncomputable def ec69537_1574_1_400 :
    (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) → OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.Mask P → Fin (ec69537_1574_1_8 P) → Prop → Prop :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (x : OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.Mask P) (i : Fin (ec69537_1574_1_8 P)) ↦ And (ec69537_1574_1_67 P (ec69537_1574_1_395 P x i))

@[reducible] noncomputable def ec69537_1574_1_401 :
    (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) → (i : Fin (ec69537_1574_1_8 P)) → @ec69537_1574_1_11 P (ZMod (ec69537_1574_1_397 P i)) (ec69537_1574_1_398 P i) → @ec69537_1574_1_11 P (ZMod (ec69537_1574_1_397 P i)) (ec69537_1574_1_398 P i) → Prop :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (i : Fin (ec69537_1574_1_8 P)) ↦ @Eq.{1} (@ec69537_1574_1_11 P (ZMod (ec69537_1574_1_397 P i)) (ec69537_1574_1_398 P i))

@[reducible] noncomputable def ec69537_1574_1_402 :
    (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) → OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.Mask P → Fin (ec69537_1574_1_8 P) → OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.Mask P :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (x : OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.Mask P) (i : Fin (ec69537_1574_1_8 P)) ↦ @ec69537_1574_1_9 P (@Eq.{1} (OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.Label P) i (OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters.star P)) (ec69537_1574_1_396 P i) x (ec69537_1574_1_399 P x i)

@[reducible] noncomputable def ec69537_1574_1_403 :
    (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) → (i : Fin (ec69537_1574_1_8 P)) → MulOne.{0} (@ec69537_1574_1_11 P (ZMod (ec69537_1574_1_397 P i)) (ec69537_1574_1_398 P i)) :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (i : Fin (ec69537_1574_1_8 P)) ↦ @MulOneClass.toMulOne.{0} (@ec69537_1574_1_11 P (ZMod (ec69537_1574_1_397 P i)) (ec69537_1574_1_398 P i)) (@Monoid.toMulOneClass.{0} (@ec69537_1574_1_11 P (ZMod (ec69537_1574_1_397 P i)) (ec69537_1574_1_398 P i)) (@OAI.LinearAlgebra.Unitriangular.instMonoid.{0} (ZMod (ec69537_1574_1_397 P i)) (ec69537_1574_1_398 P i) (ec69537_1574_1_49 P)))

@[reducible] noncomputable def ec69537_1574_1_404 :
    (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) → (i : Fin (ec69537_1574_1_8 P)) → @ec69537_1574_1_11 P Int Int.instCommRing → @ec69537_1574_1_11 P (ZMod (ec69537_1574_1_397 P i)) (ec69537_1574_1_398 P i) :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (i : Fin (ec69537_1574_1_8 P)) ↦ @DFunLike.coe.{1, 1, 1} (@ec69537_1574_1_28 P (@ec69537_1574_1_11 P (ZMod (ec69537_1574_1_397 P i)) (ec69537_1574_1_398 P i)) (ec69537_1574_1_75 P) (ec69537_1574_1_403 P i)) (@ec69537_1574_1_11 P Int Int.instCommRing) (fun (x : @ec69537_1574_1_11 P Int Int.instCommRing) ↦ @ec69537_1574_1_11 P (ZMod (ec69537_1574_1_397 P i)) (ec69537_1574_1_398 P i)) (@ec69537_1574_1_29 P (@ec69537_1574_1_11 P (ZMod (ec69537_1574_1_397 P i)) (ec69537_1574_1_398 P i)) (ec69537_1574_1_75 P) (ec69537_1574_1_403 P i)) (ec69537_1574_1_2 P (ec69537_1574_1_394 P i))

@[reducible] noncomputable def ec69537_1574_1_405 :
    (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) → OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.Mask P → (i : Fin (ec69537_1574_1_8 P)) → @ec69537_1574_1_11 P (ZMod (ec69537_1574_1_397 P i)) (ec69537_1574_1_398 P i) :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (x : OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.Mask P) (i : Fin (ec69537_1574_1_8 P)) ↦ ec69537_1574_1_404 P i x

@[reducible] noncomputable def ec69537_1574_1_406 :
    (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) → OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.Mask P → (i : Fin (ec69537_1574_1_8 P)) → @ec69537_1574_1_11 P (ZMod (ec69537_1574_1_397 P i)) (ec69537_1574_1_398 P i) → Prop :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (x : OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.Mask P) (i : Fin (ec69537_1574_1_8 P)) ↦ ec69537_1574_1_401 P i (ec69537_1574_1_404 P i (ec69537_1574_1_395 P x i))

@[reducible] noncomputable def ec69537_1574_1_407 :
    (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) → OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.Mask P → Fin (ec69537_1574_1_8 P) → OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.Mask P → Prop :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (x : OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.Mask P) (i : Fin (ec69537_1574_1_8 P)) (_a : OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.Mask P) ↦ And (ec69537_1574_1_67 P _a) (ec69537_1574_1_401 P i (ec69537_1574_1_404 P i _a) (ec69537_1574_1_405 P x i))

namespace Pad

variable (b : Pad C L)

/-- The encoding for folding. -/
def enc (i : Label P) (x : Mask P) (j : b.I) : Mask P :=
  b.mask j * rep x i

end Pad
end OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport
end
end
end

section
-- module Solutions.OAIQ844VE.EffectiveVojta_Obstruction_PaddedPath
attribute [-instance] _root_.AlgebraicGeometry.AffineSpace.instSmoothOverSchemeInferInstanceOverClass_solutions _root_.AlgebraicGeometry.IsSchemeTheoreticallyDominant.instToImage_solutions _root_.AlgebraicGeometry.Scheme.IdealSheafData.instIsIntegralSubschemeVanishingIdealClosureCarrierCarrierCommRingCatSingletonSet_solutions _root_.AlgebraicGeometry.Scheme.IdealSheafData.instIsReducedSubschemeVanishingIdeal_solutions _root_.AlgebraicGeometry.flat_fromSpecStalk _root_.DualNumber.localRing _root_.OAI.NumberTheory.ABC.Scale.instNeZeroNatMstar _root_.OAI.NumberTheory.ABC.Scale.instNeZeroNatN _root_.OAI.NumberTheory.ABC.Scale.instNeZeroNatN_1 _root_.OAI.NumberTheory.EffectiveVojta.ManySortedModel.Cost.instLattice _root_.OAI.NumberTheory.Transcendence.Deep.instPreservesLimitsOfShapeArrowLeftFunc_solutions _root_.OAI.NumberTheory.Transcendence.Deep.instPreservesLimitsOfShapeArrowRightFunc_solutions _root_.OAI.NumberTheory.Transcendence.GA.Piece.instIntCastDeg0 _root_.OAI.NumberTheory.Transcendence.GA.Piece.instMulDeg0 _root_.OAI.NumberTheory.Transcendence.GA.Piece.instNatCastDeg0 _root_.OAI.NumberTheory.Transcendence.GA.Piece.instPowDeg0Nat _root_.OAI.NumberTheory.Transcendence.PrelogSh.instPowOverNat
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

/-- The label conditions in one channel. -/
structure Admissible (P : ProbeParameters) (y : Label P → ℤ) : Prop where
  star : |(y P.star : ℝ)| ≤ exp (3 * P.H / P.K)
  small : ∀ i, i ≠ P.star → |(y i : ℝ)| ≤ exp (span P 388)
  cong : ∀ i, i ≠ P.star → (P.prime i : ℤ)^P.s ∣ y P.star - y i

variable (y : Label P → ℤ)

variable (hy : Admissible P y)
include hy

omit hy in
@[reducible] noncomputable def ec27420_2864_1_4 :
    OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters → Real :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) ↦ OAI.NumberTheory.ABC.Scale.S (OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters.σ P)

omit hy in
@[reducible] noncomputable def ec27420_2864_1_26 :
    (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) → (OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.Label P → Int) → Int :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (y : OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.Label P → Int) ↦ y (OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters.star P)

omit hy in
@[reducible] noncomputable def ec27420_2864_1_32 :
    OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters → Real :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale (nat_lit 380) (OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters.X P)

omit hy in
@[reducible] noncomputable def ec27420_2864_1_37 :
    OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters → Real :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.false (OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters.H P)

omit hy in
@[reducible] noncomputable def ec27420_2864_1_39 :
    OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters → Real :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale (nat_lit 388) (OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters.X P)

omit hy in
@[reducible] noncomputable def ec27420_2864_1_52 :
    OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters → Real :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg (ec27420_2864_1_39 P)

omit hy in
@[reducible] noncomputable def ec27420_2864_1_54 :
    OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters → Real :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg (ec27420_2864_1_32 P)

omit hy in
@[reducible] noncomputable def ec27420_2864_1_59 :
    OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters → Real :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.false (ec27420_2864_1_4 P)

end OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport
end
end
end


