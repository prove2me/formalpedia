-- Prove2me | Definitions.hex_5f.hex_26.Def_OAIQ844VE294
-- name    : OAIQ844VE294
-- status  : Definition
-- author  : @dbenbenn
-- created : 2026-12-16T20:13:05.663084+00:00
-- url     : https://prove2.me/theorems/5f262fc0-e11d-5f00-8bb7-80a5fa3ffb88
-- title:
--   Definitions bundle OAIQ844VE294 of the split of OpenAI, Vojta's conjecture and strong Bombieri-Lang
-- statement:
--   A definitions bundle of the split of OpenAI's proof of `OAI.NumberTheory.EffectiveVojta.Solvers.solve_correct`, `OAI.NumberTheory.EffectiveVojta.Solvers.prescribed_correct` and `OAI.NumberTheory.EffectiveVojta.Solvers.coverage`, carved from OpenAI's openai/math development (OpenAI, *Vojta's conjecture and strong Bombieri-Lang*, OpenAI Math Release, December 11, 2026, result family 383, [github.com/openai/math](https://github.com/openai/math) at commit 0a7d702, Apache License 2.0) and ported to Lean 4.33.1 and Mathlib 0df444a. The declarations and their proofs are OpenAI's.
--
--   **Contents.** It holds 68 declarations of OpenAI's Lean: 6 definitions and 62 theorems. The definitions and types are `OAI.NumberTheory.EffectiveVojta.Jacobian.Gluing.Augmented.ec73929_4268_1_65`, `OAI.NumberTheory.EffectiveVojta.Jacobian.Gluing.Augmented.ec73929_4268_1_66`, `OAI.NumberTheory.EffectiveVojta.Jacobian.Gluing.Augmented.ec73929_4268_1_67`, `OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.ec74239_1547_1_225`, `OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.ec74239_1547_1_294`, `OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.ec74239_1547_1_311`.
--
--   **Sources.** They come from these modules of lean/OAI/NumberTheory, in whole or in part: [`EffectiveVojta_Jacobian_GluingCorrection`](https://github.com/openai/math/blob/0a7d702ba75db81ba09de7600adeefcd637588c1/lean/OAI/NumberTheory/EffectiveVojta/Jacobian/GluingCorrection.lean), [`EffectiveVojta_Jacobian_ShortRows`](https://github.com/openai/math/blob/0a7d702ba75db81ba09de7600adeefcd637588c1/lean/OAI/NumberTheory/EffectiveVojta/Jacobian/ShortRows.lean), [`EffectiveVojta_Obstruction_TransportParameters`](https://github.com/openai/math/blob/0a7d702ba75db81ba09de7600adeefcd637588c1/lean/OAI/NumberTheory/EffectiveVojta/Obstruction/TransportParameters.lean).
--
--   **Imports.** It imports the bundles `OAIQ844VE277`, `OAIQ844VE279`, `OAIQ844VE280`, `OAIQ844VE281` and `OAIQ844VE283` of this split.
--
--   **Imported by** (directly, in this split): the bundles `OAIQ844VE302`, `OAIQ844VE305`, `OAIQ844VE306` and `OAIQ844VE307`.
-- source:
--   OpenAI, Vojta's conjecture and strong Bombieri-Lang, OpenAI Math Release, December 11, 2026, https://github.com/openai/math (result family 383; paper: https://github.com/openai/math/blob/0a7d702ba75db81ba09de7600adeefcd637588c1/preprints/Vojtas-conjecture-and-strong-Bombieri-Lang-December-11-2026/paper.pdf; Apache License 2.0); definitions carved from lean/OAI/NumberTheory at commit 0a7d702

import Lean
import Mathlib.Algebra.BigOperators.Fin
import Mathlib.Algebra.Field.ZMod
import Mathlib.Algebra.Group.Pointwise.Set.Basic
import Mathlib.Algebra.Group.Pointwise.Set.ListOfFn
import Mathlib.Algebra.Module.ZLattice.Basic
import Mathlib.Algebra.MvPolynomial.Basic
import Mathlib.Algebra.MvPolynomial.CommRing
import Mathlib.Algebra.MvPolynomial.Degrees
import Mathlib.Algebra.MvPolynomial.Division
import Mathlib.Algebra.MvPolynomial.Equiv
import Mathlib.Algebra.MvPolynomial.Eval
import Mathlib.Algebra.MvPolynomial.Monad
import Mathlib.Algebra.Order.Archimedean.Real.Basic
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Algebra.Order.BigOperators.Ring.Finset
import Mathlib.Algebra.Polynomial.Taylor
import Mathlib.Algebra.Ring.TransferInstance
import Mathlib.Analysis.CStarAlgebra.ContinuousFunctionalCalculus.Order
import Mathlib.Analysis.CStarAlgebra.ContinuousFunctionalCalculus.Range
import Mathlib.Analysis.CStarAlgebra.GelfandNaimarkSegal
import Mathlib.Analysis.CStarAlgebra.Hom
import Mathlib.Analysis.Complex.Circle
import Mathlib.Analysis.Complex.ExponentialBounds
import Mathlib.Analysis.Distribution.SchwartzSpace.Basic
import Mathlib.Analysis.InnerProductSpace.Dual
import Mathlib.Analysis.InnerProductSpace.PiL2
import Mathlib.Analysis.InnerProductSpace.Positive
import Mathlib.Analysis.InnerProductSpace.StarOrder
import Mathlib.Analysis.Matrix.Order
import Mathlib.Analysis.Normed.Algebra.Spectrum
import Mathlib.Analysis.Normed.Ring.Basic
import Mathlib.Analysis.Normed.Unbundled.RingSeminorm
import Mathlib.Analysis.RCLike.Extend
import Mathlib.Analysis.SpecialFunctions.Log.Base
import Mathlib.Analysis.SpecialFunctions.Log.Basic
import Mathlib.Analysis.VonNeumannAlgebra.Basic
import Mathlib.Combinatorics.SimpleGraph.Paths
import Mathlib.Combinatorics.Young.YoungDiagram
import Mathlib.Data.Finsupp.Multiset
import Mathlib.Data.Finsupp.Option
import Mathlib.Data.Finsupp.Weight
import Mathlib.Data.List.Nodup
import Mathlib.Data.Matrix.Basic
import Mathlib.Data.Matrix.ColumnRowPartitioned
import Mathlib.Data.Matrix.Mul
import Mathlib.Data.Nat.Squarefree
import Mathlib.Data.Real.Basic
import Mathlib.Data.Sym.Card
import Mathlib.Data.ZMod.Basic
import Mathlib.FieldTheory.Perfect
import Mathlib.Geometry.Manifold.IsManifold.Basic
import Mathlib.GroupTheory.FreeGroup.Basic
import Mathlib.LinearAlgebra.Dimension.Finrank
import Mathlib.LinearAlgebra.Matrix.Block
import Mathlib.LinearAlgebra.Matrix.Determinant.Basic
import Mathlib.LinearAlgebra.Matrix.GeneralLinearGroup.Defs
import Mathlib.LinearAlgebra.Matrix.Gershgorin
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
import Mathlib.MeasureTheory.Group.GeometryOfNumbers
import Mathlib.MeasureTheory.MeasurableSpace.Constructions
import Mathlib.MeasureTheory.MeasurableSpace.Embedding
import Mathlib.MeasureTheory.Measure.CharacteristicFunction.Basic
import Mathlib.MeasureTheory.Measure.FiniteMeasure
import Mathlib.MeasureTheory.Measure.LevyConvergence
import Mathlib.MeasureTheory.Measure.ProbabilityMeasure
import Mathlib.MeasureTheory.Measure.Typeclasses.Probability
import Mathlib.NumberTheory.Zsqrtd.GaussianInt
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
import Mathlib.RingTheory.WittVector.Identities
import Mathlib.RingTheory.WittVector.Teichmuller
import Mathlib.RingTheory.WittVector.Truncated
import Mathlib.Tactic.DeriveFintype
import Mathlib.Tactic.GCongr
import Mathlib.Topology.Algebra.LinearMapCompletion
import Definitions.hex_f6.hex_9d.Def_OAIQ844VE277
import Definitions.hex_38.hex_e3.Def_OAIQ844VE279
import Definitions.hex_38.hex_e9.Def_OAIQ844VE280
import Definitions.hex_69.hex_84.Def_OAIQ844VE281
import Definitions.hex_b6.hex_9e.Def_OAIQ844VE283

section
-- module Solutions.OAIQ844VE.EffectiveVojta_Jacobian_GluingCorrection
attribute [-instance] _root_.AlgebraicGeometry.AffineSpace.instSmoothOverSchemeInferInstanceOverClass_solutions _root_.AlgebraicGeometry.IsSchemeTheoreticallyDominant.instToImage_solutions _root_.AlgebraicGeometry.Scheme.IdealSheafData.instIsIntegralSubschemeVanishingIdealClosureCarrierCarrierCommRingCatSingletonSet_solutions _root_.AlgebraicGeometry.Scheme.IdealSheafData.instIsReducedSubschemeVanishingIdeal_solutions _root_.AlgebraicGeometry.flat_fromSpecStalk _root_.DualNumber.localRing _root_.OAI.NumberTheory.Transcendence.Deep.instPreservesLimitsOfShapeArrowLeftFunc_solutions _root_.OAI.NumberTheory.Transcendence.Deep.instPreservesLimitsOfShapeArrowRightFunc_solutions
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
@[reducible] noncomputable def ec73929_4268_1_65 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 48848) ec73929_4268_1_57

omit hf g [Fact p.Prime] in
@[reducible] noncomputable def ec73929_4268_1_66 :
    OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 48848) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 48848) (nat_lit 1)) :=
  ec73929_4268_1_3 ec73929_4268_1_35 (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.nil (nat_lit 48848))

omit hf g [Fact p.Prime] in
@[reducible] noncomputable def ec73929_4268_1_67 :
    OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 40000000004) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 40000000004) (nat_lit 1)) :=
  @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 40000000004) (nat_lit 1) ec73929_4268_1_35 (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.nil (nat_lit 40000000004))

end

/-! ## Single correction -/

/-! ## Correcting -/

end Augmented

end OAI.NumberTheory.EffectiveVojta.Jacobian.Gluing
end
end

section
-- module Solutions.OAIQ844VE.EffectiveVojta_Jacobian_ShortRows
attribute [-instance] _root_.AlgebraicGeometry.AffineSpace.instSmoothOverSchemeInferInstanceOverClass_solutions _root_.AlgebraicGeometry.IsSchemeTheoreticallyDominant.instToImage_solutions _root_.AlgebraicGeometry.Scheme.IdealSheafData.instIsIntegralSubschemeVanishingIdealClosureCarrierCarrierCommRingCatSingletonSet_solutions _root_.AlgebraicGeometry.Scheme.IdealSheafData.instIsReducedSubschemeVanishingIdeal_solutions _root_.AlgebraicGeometry.flat_fromSpecStalk _root_.DualNumber.localRing _root_.OAI.NumberTheory.Transcendence.Deep.instPreservesLimitsOfShapeArrowLeftFunc_solutions _root_.OAI.NumberTheory.Transcendence.Deep.instPreservesLimitsOfShapeArrowRightFunc_solutions _root_.OAI.NumberTheory.Transcendence.GA.Piece.instMulDeg0 _root_.OAI.NumberTheory.Transcendence.GA.Piece.instNatCastDeg0 _root_.OAI.NumberTheory.Transcendence.GA.Piece.instOneDeg0
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

/-!
# Augmenting the seed label with short rows

Use all monomials up to the elimination degree bound to index the rows.
Adjoin the digit base `θ` and all row entries to the seed label. Each
monomial value is multiplied by the seed's auxiliary factor `b`, and
the congruences use the modulus `θ^L * d`.

We construct a target and small lifts satisfying these equations. The
bounds on row length give a degree saving relative to `θ^L * d` even
when `b` is large.
-/

noncomputable section
namespace OAI.NumberTheory.EffectiveVojta.Jacobian.Gluing.Preparation

open Real (exp log)
open Fintype (card)
open OAI.NumberTheory.Transcendence.PolyAction

/-! ## Setting -/

variable {A D κ H c B K : ℝ} (S : SeedData A D κ H c)

variable (g : Setup A D κ H c B K)

/-! ## Monomial estimates -/

include g

/-! ## Target -/

omit g in
theorem ec27162_7006_1_2141 :
    ∀ (A D κ H c B K : Real), OAI.NumberTheory.EffectiveVojta.Jacobian.Gluing.Preparation.Setup A D κ H c B K → @LT.lt.{0} Real Real.instLT (@OfNat.ofNat.{0} Real (nat_lit 0) (@Zero.toOfNat0.{0} Real Real.instZero)) (@HMul.hMul.{0, 0, 0} Real Real Real (@instHMul.{0} Real Real.instMul) K B) :=
  fun (A D κ H c B K : Real) (g : OAI.NumberTheory.EffectiveVojta.Jacobian.Gluing.Preparation.Setup A D κ H c B K) ↦ ec27162_7006_1_104 B K (ec27162_7006_1_766 A D κ H c B K g) (ec27162_7006_1_2137 A D κ H c B K g)

omit g in
theorem ec27162_7006_1_2144 :
    ∀ (A D κ H c B K : Real), OAI.NumberTheory.EffectiveVojta.Jacobian.Gluing.Preparation.Setup A D κ H c B K → @Eq.{1} Real (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.false (@HMul.hMul.{0, 0, 0} Real Real Real (@instHMul.{0} Real Real.instMul) K B)) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.add (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.false K) (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.false B)) :=
  fun (A D κ H c B K : Real) (g : OAI.NumberTheory.EffectiveVojta.Jacobian.Gluing.Preparation.Setup A D κ H c B K) ↦ ec27162_7006_1_383 B K (ec27162_7006_1_2141 A D κ H c B K g)

omit g in
theorem ec27162_7006_1_2147 :
    ∀ (A D κ H c B K : Real), OAI.NumberTheory.EffectiveVojta.Jacobian.Gluing.Preparation.Setup A D κ H c B K → @Eq.{1} Real (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.false (ec27162_7006_1_979 B K)) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.add (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.false (ec27162_7006_1_313 B K)) (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.Scale.K Bool.false (nat_lit 1) (nat_lit 10))) :=
  fun (A D κ H c B K : Real) (g : OAI.NumberTheory.EffectiveVojta.Jacobian.Gluing.Preparation.Setup A D κ H c B K) ↦ ec27162_7006_1_1608 B K (ec27162_7006_1_2141 A D κ H c B K g)

omit g in
theorem ec27162_7006_1_2167 :
    ∀ (A D κ H c B K : Real), OAI.NumberTheory.EffectiveVojta.Jacobian.Gluing.Preparation.Setup A D κ H c B K → @LT.lt.{0} Real Real.instLT OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.zero (ec27162_7006_1_979 B K) :=
  fun (A D κ H c B K : Real) (g : OAI.NumberTheory.EffectiveVojta.Jacobian.Gluing.Preparation.Setup A D κ H c B K) ↦ ec27162_7006_1_1959 B K (ec27162_7006_1_1501 B K (ec27162_7006_1_1918 B K (ec27162_7006_1_2141 A D κ H c B K g)) (ec27162_7006_1_2075 B K))

omit g in
theorem ec27162_7006_1_2168 :
    ∀ (A D κ H c B K : Real), OAI.NumberTheory.EffectiveVojta.Jacobian.Gluing.Preparation.Setup A D κ H c B K → @LE.le.{0} Real Real.instLE OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.zero (ec27162_7006_1_979 B K) :=
  fun (A D κ H c B K : Real) (g : OAI.NumberTheory.EffectiveVojta.Jacobian.Gluing.Preparation.Setup A D κ H c B K) ↦ ec27162_7006_1_1012 B K (ec27162_7006_1_2167 A D κ H c B K g)

omit g in
theorem ec27162_7006_1_2169 :
    ∀ (A D κ H c B K : Real), OAI.NumberTheory.EffectiveVojta.Jacobian.Gluing.Preparation.Setup A D κ H c B K → @LT.lt.{0} Real Real.instLT OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.zero (ec27162_7006_1_1129 B K) :=
  fun (A D κ H c B K : Real) (g : OAI.NumberTheory.EffectiveVojta.Jacobian.Gluing.Preparation.Setup A D κ H c B K) ↦ ec27162_7006_1_1478 B K (ec27162_7006_1_2167 A D κ H c B K g) (ec27162_7006_1_981 B K)

omit g in
theorem ec27162_7006_1_2172 :
    ∀ (A D κ H c B K : Real), OAI.NumberTheory.EffectiveVojta.Jacobian.Gluing.Preparation.Setup A D κ H c B K → @LE.le.{0} Real Real.instLE (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.false (@HMul.hMul.{0, 0, 0} Real Real Real (@instHMul.{0} Real Real.instMul) (ec27162_7006_1_1129 B K) (ec27162_7006_1_753 H K))) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.add (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.false (ec27162_7006_1_1129 B K)) (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.false (ec27162_7006_1_753 H K))) :=
  fun (A D κ H c B K : Real) (g : OAI.NumberTheory.EffectiveVojta.Jacobian.Gluing.Preparation.Setup A D κ H c B K) ↦ (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.weak_mul_rules Bool.false (ec27162_7006_1_1129 B K) (ec27162_7006_1_753 H K)).2 ((ec27162_7006_1_1094 B K).2 (ec27162_7006_1_2169 A D κ H c B K g))

omit g in
theorem ec27162_7006_1_2221 :
    ∀ (A D κ H c B K : Real) (S : OAI.NumberTheory.EffectiveVojta.Jacobian.SeedData A D κ H c), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 1051716) ec27162_7006_1_984 (ec27162_7006_1_2084 A D κ H c B K S)) (ec27162_7006_1_151 H) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.pos ec27162_7006_1_984 ec27162_7006_1_851) :=
  fun (A D κ H c B K : Real) (S : OAI.NumberTheory.EffectiveVojta.Jacobian.SeedData A D κ H c) ↦ ec27162_7006_1_2091 A D κ H c B K S ec27162_7006_1_851 (ec27162_7006_1_151 H) (ec27162_7006_1_2051 A D κ H c B K S) (ec27162_7006_1_2209 A D κ H c B K S)

omit g in
theorem ec27162_7006_1_2266 :
    ∀ (A D κ H c B K : Real) (S : OAI.NumberTheory.EffectiveVojta.Jacobian.SeedData A D κ H c), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 1051716) ec27162_7006_1_984 (ec27162_7006_1_2084 A D κ H c B K S)) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg (ec27162_7006_1_1017 B K)) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.neg ec27162_7006_1_984 ec27162_7006_1_824) :=
  fun (A D κ H c B K : Real) (S : OAI.NumberTheory.EffectiveVojta.Jacobian.SeedData A D κ H c) ↦ ec27162_7006_1_2089 A D κ H c B K S ec27162_7006_1_824 (ec27162_7006_1_1017 B K) (ec27162_7006_1_2029 A D κ H c B K S) (ec27162_7006_1_2220 A D κ H c B K S)

omit g in
theorem ec27162_7006_1_2309 :
    ∀ (A D κ H c B K : Real) (S : OAI.NumberTheory.EffectiveVojta.Jacobian.SeedData A D κ H c), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec27162_7006_1_2090 A D κ H c B K S) (ec27162_7006_1_646 B K) ec27162_7006_1_1682 → @Eq.{1} Real (ec27162_7006_1_1017 B K) (ec27162_7006_1_646 B K) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec27162_7006_1_2090 A D κ H c B K S) (Nat.add ec27162_7006_1_1361 ec27162_7006_1_1682) Bool.false :=
  fun (A D κ H c B K : Real) (S : OAI.NumberTheory.EffectiveVojta.Jacobian.SeedData A D κ H c) ↦ ec27162_7006_1_2096 A D κ H c B K S (ec27162_7006_1_1017 B K) (ec27162_7006_1_646 B K) ec27162_7006_1_1361 ec27162_7006_1_1682 (ec27162_7006_1_2266 A D κ H c B K S)

omit g in
theorem ec27162_7006_1_2323 :
    ∀ (A D κ H c B K : Real) (S : OAI.NumberTheory.EffectiveVojta.Jacobian.SeedData A D κ H c), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 1051716) ec27162_7006_1_984 (ec27162_7006_1_2084 A D κ H c B K S)) (ec27162_7006_1_1542 A D κ H c B K S) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.pos ec27162_7006_1_984 ec27162_7006_1_793) :=
  fun (A D κ H c B K : Real) (S : OAI.NumberTheory.EffectiveVojta.Jacobian.SeedData A D κ H c) ↦ ec27162_7006_1_2091 A D κ H c B K S ec27162_7006_1_793 (ec27162_7006_1_1542 A D κ H c B K S) (ec27162_7006_1_1958 A D κ H c B K S) (ec27162_7006_1_2267 A D κ H c B K S)

omit g in
theorem ec27162_7006_1_2325 :
    ∀ (A D κ H c B K : Real) (S : OAI.NumberTheory.EffectiveVojta.Jacobian.SeedData A D κ H c), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 1051716) ec27162_7006_1_984 (ec27162_7006_1_2084 A D κ H c B K S)) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg (ec27162_7006_1_1542 A D κ H c B K S)) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.neg ec27162_7006_1_984 ec27162_7006_1_793) :=
  fun (A D κ H c B K : Real) (S : OAI.NumberTheory.EffectiveVojta.Jacobian.SeedData A D κ H c) ↦ ec27162_7006_1_2089 A D κ H c B K S ec27162_7006_1_793 (ec27162_7006_1_1542 A D κ H c B K S) (ec27162_7006_1_1958 A D κ H c B K S) (ec27162_7006_1_2267 A D κ H c B K S)

omit g in
theorem ec27162_7006_1_2353 :
    ∀ (A D κ H c B K : Real) (S : OAI.NumberTheory.EffectiveVojta.Jacobian.SeedData A D κ H c), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec27162_7006_1_2090 A D κ H c B K S) (ec27162_7006_1_151 H) ec27162_7006_1_1369 → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec27162_7006_1_2090 A D κ H c B K S) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.add (ec27162_7006_1_1542 A D κ H c B K S) (ec27162_7006_1_151 H)) (Nat.add ec27162_7006_1_1352 ec27162_7006_1_1369) :=
  fun (A D κ H c B K : Real) (S : OAI.NumberTheory.EffectiveVojta.Jacobian.SeedData A D κ H c) ↦ ec27162_7006_1_2094 A D κ H c B K S (ec27162_7006_1_1542 A D κ H c B K S) (ec27162_7006_1_151 H) ec27162_7006_1_1352 ec27162_7006_1_1369 (ec27162_7006_1_2323 A D κ H c B K S)

omit g in
theorem ec27162_7006_1_2358 :
    ∀ (A D κ H c B K : Real) (S : OAI.NumberTheory.EffectiveVojta.Jacobian.SeedData A D κ H c), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec27162_7006_1_2090 A D κ H c B K S) (ec27162_7006_1_1547 H B K) ec27162_7006_1_1536 → @LE.le.{0} Real Real.instLE (ec27162_7006_1_1542 A D κ H c B K S) (ec27162_7006_1_1547 H B K) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec27162_7006_1_2090 A D κ H c B K S) (Nat.add ec27162_7006_1_1353 ec27162_7006_1_1536) Bool.false :=
  fun (A D κ H c B K : Real) (S : OAI.NumberTheory.EffectiveVojta.Jacobian.SeedData A D κ H c) ↦ ec27162_7006_1_2100 A D κ H c B K S (ec27162_7006_1_1542 A D κ H c B K S) (ec27162_7006_1_1547 H B K) ec27162_7006_1_1353 ec27162_7006_1_1536 (ec27162_7006_1_2325 A D κ H c B K S)

omit g in
theorem ec27162_7006_1_2361 :
    ∀ (A D κ H c B K : Real) (S : OAI.NumberTheory.EffectiveVojta.Jacobian.SeedData A D κ H c), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 1051716) ec27162_7006_1_984 (ec27162_7006_1_2084 A D κ H c B K S)) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg (ec27162_7006_1_1601 A D κ H c B K S)) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.neg ec27162_7006_1_984 ec27162_7006_1_768) :=
  fun (A D κ H c B K : Real) (S : OAI.NumberTheory.EffectiveVojta.Jacobian.SeedData A D κ H c) ↦ ec27162_7006_1_2089 A D κ H c B K S ec27162_7006_1_768 (ec27162_7006_1_1601 A D κ H c B K S) (ec27162_7006_1_1928 H B K) (ec27162_7006_1_2324 A D κ H c B K S)

omit g in
theorem ec27162_7006_1_2362 :
    ∀ (A D κ H c B K : Real) (S : OAI.NumberTheory.EffectiveVojta.Jacobian.SeedData A D κ H c), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 1051716) ec27162_7006_1_984 (ec27162_7006_1_2084 A D κ H c B K S)) (ec27162_7006_1_1601 A D κ H c B K S) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.pos ec27162_7006_1_984 ec27162_7006_1_768) :=
  fun (A D κ H c B K : Real) (S : OAI.NumberTheory.EffectiveVojta.Jacobian.SeedData A D κ H c) ↦ ec27162_7006_1_2091 A D κ H c B K S ec27162_7006_1_768 (ec27162_7006_1_1601 A D κ H c B K S) (ec27162_7006_1_1928 H B K) (ec27162_7006_1_2324 A D κ H c B K S)

omit g in
theorem ec27162_7006_1_2399 :
    ∀ (A D κ H c B K : Real) (S : OAI.NumberTheory.EffectiveVojta.Jacobian.SeedData A D κ H c), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 1051716) ec27162_7006_1_984 (ec27162_7006_1_2084 A D κ H c B K S) ec27162_7006_1_752 (ec27162_7006_1_1919 H B K) :=
  fun (A D κ H c B K : Real) (S : OAI.NumberTheory.EffectiveVojta.Jacobian.SeedData A D κ H c) ↦ ec27162_7006_1_2092 A D κ H c B K S ec27162_7006_1_752 (ec27162_7006_1_54 B) (ec27162_7006_1_1919 H B K) (ec27162_7006_1_2360 A D κ H c B K S)

omit g in
theorem ec27162_7006_1_2400 :
    ∀ (A D κ H c B K : Real) (S : OAI.NumberTheory.EffectiveVojta.Jacobian.SeedData A D κ H c), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 1051716) ec27162_7006_1_984 (ec27162_7006_1_2084 A D κ H c B K S)) (ec27162_7006_1_54 B) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.pos ec27162_7006_1_984 ec27162_7006_1_752) :=
  fun (A D κ H c B K : Real) (S : OAI.NumberTheory.EffectiveVojta.Jacobian.SeedData A D κ H c) ↦ ec27162_7006_1_2091 A D κ H c B K S ec27162_7006_1_752 (ec27162_7006_1_54 B) (ec27162_7006_1_1919 H B K) (ec27162_7006_1_2360 A D κ H c B K S)

omit g in
theorem ec27162_7006_1_2401 :
    ∀ (A D κ H c B K : Real) (S : OAI.NumberTheory.EffectiveVojta.Jacobian.SeedData A D κ H c), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 1051716) ec27162_7006_1_984 (ec27162_7006_1_2084 A D κ H c B K S)) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg (ec27162_7006_1_54 B)) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.neg ec27162_7006_1_984 ec27162_7006_1_752) :=
  fun (A D κ H c B K : Real) (S : OAI.NumberTheory.EffectiveVojta.Jacobian.SeedData A D κ H c) ↦ ec27162_7006_1_2089 A D κ H c B K S ec27162_7006_1_752 (ec27162_7006_1_54 B) (ec27162_7006_1_1919 H B K) (ec27162_7006_1_2360 A D κ H c B K S)

omit g in
theorem ec27162_7006_1_2405 :
    ∀ (A D κ H c B K : Real) (S : OAI.NumberTheory.EffectiveVojta.Jacobian.SeedData A D κ H c), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec27162_7006_1_2090 A D κ H c B K S) (ec27162_7006_1_1581 A D κ H c B K S) ec27162_7006_1_1677 → @Eq.{1} Real (ec27162_7006_1_1601 A D κ H c B K S) (ec27162_7006_1_1581 A D κ H c B K S) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec27162_7006_1_2090 A D κ H c B K S) (Nat.add ec27162_7006_1_1329 ec27162_7006_1_1677) Bool.false :=
  fun (A D κ H c B K : Real) (S : OAI.NumberTheory.EffectiveVojta.Jacobian.SeedData A D κ H c) ↦ ec27162_7006_1_2096 A D κ H c B K S (ec27162_7006_1_1601 A D κ H c B K S) (ec27162_7006_1_1581 A D κ H c B K S) ec27162_7006_1_1329 ec27162_7006_1_1677 (ec27162_7006_1_2361 A D κ H c B K S)

omit g in
theorem ec27162_7006_1_2427 :
    ∀ (A D κ H c B K : Real) (S : OAI.NumberTheory.EffectiveVojta.Jacobian.SeedData A D κ H c), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec27162_7006_1_2090 A D κ H c B K S) (ec27162_7006_1_1601 A D κ H c B K S) ec27162_7006_1_1328 → @LT.lt.{0} Real Real.instLT (ec27162_7006_1_54 B) (ec27162_7006_1_1601 A D κ H c B K S) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec27162_7006_1_2090 A D κ H c B K S) (Nat.add ec27162_7006_1_1308 ec27162_7006_1_1328) Bool.true :=
  fun (A D κ H c B K : Real) (S : OAI.NumberTheory.EffectiveVojta.Jacobian.SeedData A D κ H c) ↦ ec27162_7006_1_2101 A D κ H c B K S (ec27162_7006_1_54 B) (ec27162_7006_1_1601 A D κ H c B K S) ec27162_7006_1_1308 ec27162_7006_1_1328 (ec27162_7006_1_2401 A D κ H c B K S)

omit g in
theorem ec27162_7006_1_2428 :
    ∀ (A D κ H c B K : Real) (S : OAI.NumberTheory.EffectiveVojta.Jacobian.SeedData A D κ H c), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 1051716) ec27162_7006_1_984 (ec27162_7006_1_2084 A D κ H c B K S) ec27162_7006_1_700 (ec27162_7006_1_1897 H B K) :=
  fun (A D κ H c B K : Real) (S : OAI.NumberTheory.EffectiveVojta.Jacobian.SeedData A D κ H c) ↦ ec27162_7006_1_2092 A D κ H c B K S ec27162_7006_1_700 (ec27162_7006_1_497 B K) (ec27162_7006_1_1897 H B K) (ec27162_7006_1_2399 A D κ H c B K S)

omit g in
theorem ec27162_7006_1_2429 :
    ∀ (A D κ H c B K : Real) (S : OAI.NumberTheory.EffectiveVojta.Jacobian.SeedData A D κ H c), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 1051716) ec27162_7006_1_984 (ec27162_7006_1_2084 A D κ H c B K S)) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg (ec27162_7006_1_497 B K)) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.neg ec27162_7006_1_984 ec27162_7006_1_700) :=
  fun (A D κ H c B K : Real) (S : OAI.NumberTheory.EffectiveVojta.Jacobian.SeedData A D κ H c) ↦ ec27162_7006_1_2089 A D κ H c B K S ec27162_7006_1_700 (ec27162_7006_1_497 B K) (ec27162_7006_1_1897 H B K) (ec27162_7006_1_2399 A D κ H c B K S)

omit g in
theorem ec27162_7006_1_2430 :
    ∀ (A D κ H c B K : Real) (S : OAI.NumberTheory.EffectiveVojta.Jacobian.SeedData A D κ H c), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 1051716) ec27162_7006_1_984 (ec27162_7006_1_2084 A D κ H c B K S)) (ec27162_7006_1_497 B K) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.pos ec27162_7006_1_984 ec27162_7006_1_700) :=
  fun (A D κ H c B K : Real) (S : OAI.NumberTheory.EffectiveVojta.Jacobian.SeedData A D κ H c) ↦ ec27162_7006_1_2091 A D κ H c B K S ec27162_7006_1_700 (ec27162_7006_1_497 B K) (ec27162_7006_1_1897 H B K) (ec27162_7006_1_2399 A D κ H c B K S)

omit g in
theorem ec27162_7006_1_2461 :
    ∀ (A D κ H c B K : Real) (S : OAI.NumberTheory.EffectiveVojta.Jacobian.SeedData A D κ H c), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec27162_7006_1_2090 A D κ H c B K S) ec27162_7006_1_85 ec27162_7006_1_1429 → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec27162_7006_1_2090 A D κ H c B K S) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.add (ec27162_7006_1_497 B K) ec27162_7006_1_85) (Nat.add ec27162_7006_1_1299 ec27162_7006_1_1429) :=
  fun (A D κ H c B K : Real) (S : OAI.NumberTheory.EffectiveVojta.Jacobian.SeedData A D κ H c) ↦ ec27162_7006_1_2094 A D κ H c B K S (ec27162_7006_1_497 B K) ec27162_7006_1_85 ec27162_7006_1_1299 ec27162_7006_1_1429 (ec27162_7006_1_2430 A D κ H c B K S)

omit g in
theorem ec27162_7006_1_2463 :
    ∀ (A D κ H c B K : Real) (S : OAI.NumberTheory.EffectiveVojta.Jacobian.SeedData A D κ H c), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec27162_7006_1_2090 A D κ H c B K S) (ec27162_7006_1_220 B K) ec27162_7006_1_1598 → @Eq.{1} Real (ec27162_7006_1_497 B K) (ec27162_7006_1_220 B K) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec27162_7006_1_2090 A D κ H c B K S) (Nat.add ec27162_7006_1_1301 ec27162_7006_1_1598) Bool.false :=
  fun (A D κ H c B K : Real) (S : OAI.NumberTheory.EffectiveVojta.Jacobian.SeedData A D κ H c) ↦ ec27162_7006_1_2096 A D κ H c B K S (ec27162_7006_1_497 B K) (ec27162_7006_1_220 B K) ec27162_7006_1_1301 ec27162_7006_1_1598 (ec27162_7006_1_2429 A D κ H c B K S)

omit g in
theorem ec27162_7006_1_2464 :
    ∀ (A D κ H c B K : Real) (S : OAI.NumberTheory.EffectiveVojta.Jacobian.SeedData A D κ H c), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 1051716) ec27162_7006_1_984 (ec27162_7006_1_2084 A D κ H c B K S) ec27162_7006_1_658 (ec27162_7006_1_1872 H B K) :=
  fun (A D κ H c B K : Real) (S : OAI.NumberTheory.EffectiveVojta.Jacobian.SeedData A D κ H c) ↦ ec27162_7006_1_2092 A D κ H c B K S ec27162_7006_1_658 (ec27162_7006_1_782 H K) (ec27162_7006_1_1872 H B K) (ec27162_7006_1_2428 A D κ H c B K S)

omit g in
theorem ec27162_7006_1_2465 :
    ∀ (A D κ H c B K : Real) (S : OAI.NumberTheory.EffectiveVojta.Jacobian.SeedData A D κ H c), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 1051716) ec27162_7006_1_984 (ec27162_7006_1_2084 A D κ H c B K S)) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg (ec27162_7006_1_782 H K)) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.neg ec27162_7006_1_984 ec27162_7006_1_658) :=
  fun (A D κ H c B K : Real) (S : OAI.NumberTheory.EffectiveVojta.Jacobian.SeedData A D κ H c) ↦ ec27162_7006_1_2089 A D κ H c B K S ec27162_7006_1_658 (ec27162_7006_1_782 H K) (ec27162_7006_1_1872 H B K) (ec27162_7006_1_2428 A D κ H c B K S)

omit g in
theorem ec27162_7006_1_2466 :
    ∀ (A D κ H c B K : Real) (S : OAI.NumberTheory.EffectiveVojta.Jacobian.SeedData A D κ H c), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 1051716) ec27162_7006_1_984 (ec27162_7006_1_2084 A D κ H c B K S)) (ec27162_7006_1_782 H K) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.pos ec27162_7006_1_984 ec27162_7006_1_658) :=
  fun (A D κ H c B K : Real) (S : OAI.NumberTheory.EffectiveVojta.Jacobian.SeedData A D κ H c) ↦ ec27162_7006_1_2091 A D κ H c B K S ec27162_7006_1_658 (ec27162_7006_1_782 H K) (ec27162_7006_1_1872 H B K) (ec27162_7006_1_2428 A D κ H c B K S)

omit g in
theorem ec27162_7006_1_2491 :
    ∀ (A D κ H c B K : Real) (S : OAI.NumberTheory.EffectiveVojta.Jacobian.SeedData A D κ H c), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 1051716) ec27162_7006_1_984 (ec27162_7006_1_2084 A D κ H c B K S) ec27162_7006_1_618 (ec27162_7006_1_1787 H B K) :=
  fun (A D κ H c B K : Real) (S : OAI.NumberTheory.EffectiveVojta.Jacobian.SeedData A D κ H c) ↦ ec27162_7006_1_2092 A D κ H c B K S ec27162_7006_1_618 (ec27162_7006_1_1151 B K) (ec27162_7006_1_1787 H B K) (ec27162_7006_1_2464 A D κ H c B K S)

omit g in
theorem ec27162_7006_1_2493 :
    ∀ (A D κ H c B K : Real) (S : OAI.NumberTheory.EffectiveVojta.Jacobian.SeedData A D κ H c), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 1051716) ec27162_7006_1_984 (ec27162_7006_1_2084 A D κ H c B K S)) (ec27162_7006_1_1151 B K) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.pos ec27162_7006_1_984 ec27162_7006_1_618) :=
  fun (A D κ H c B K : Real) (S : OAI.NumberTheory.EffectiveVojta.Jacobian.SeedData A D κ H c) ↦ ec27162_7006_1_2091 A D κ H c B K S ec27162_7006_1_618 (ec27162_7006_1_1151 B K) (ec27162_7006_1_1787 H B K) (ec27162_7006_1_2464 A D κ H c B K S)

omit g in
theorem ec27162_7006_1_2500 :
    ∀ (A D κ H c B K : Real) (S : OAI.NumberTheory.EffectiveVojta.Jacobian.SeedData A D κ H c), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec27162_7006_1_2090 A D κ H c B K S) (ec27162_7006_1_782 H K) ec27162_7006_1_1264 → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec27162_7006_1_2090 A D κ H c B K S) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.add (ec27162_7006_1_1151 B K) (ec27162_7006_1_782 H K)) (Nat.add ec27162_7006_1_1205 ec27162_7006_1_1264) :=
  fun (A D κ H c B K : Real) (S : OAI.NumberTheory.EffectiveVojta.Jacobian.SeedData A D κ H c) ↦ ec27162_7006_1_2094 A D κ H c B K S (ec27162_7006_1_1151 B K) (ec27162_7006_1_782 H K) ec27162_7006_1_1205 ec27162_7006_1_1264 (ec27162_7006_1_2493 A D κ H c B K S)

omit g in
theorem ec27162_7006_1_2501 :
    ∀ (A D κ H c B K : Real) (S : OAI.NumberTheory.EffectiveVojta.Jacobian.SeedData A D κ H c), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 1051716) ec27162_7006_1_984 (ec27162_7006_1_2084 A D κ H c B K S) ec27162_7006_1_531 (ec27162_7006_1_1495 K) :=
  fun (A D κ H c B K : Real) (S : OAI.NumberTheory.EffectiveVojta.Jacobian.SeedData A D κ H c) ↦ ec27162_7006_1_2092 A D κ H c B K S ec27162_7006_1_531 (ec27162_7006_1_1445 H B K) (ec27162_7006_1_1495 K) (ec27162_7006_1_2491 A D κ H c B K S)

omit g in
theorem ec27162_7006_1_2502 :
    ∀ (A D κ H c B K : Real) (S : OAI.NumberTheory.EffectiveVojta.Jacobian.SeedData A D κ H c), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 1051716) ec27162_7006_1_984 (ec27162_7006_1_2084 A D κ H c B K S)) (ec27162_7006_1_1445 H B K) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.pos ec27162_7006_1_984 ec27162_7006_1_531) :=
  fun (A D κ H c B K : Real) (S : OAI.NumberTheory.EffectiveVojta.Jacobian.SeedData A D κ H c) ↦ ec27162_7006_1_2091 A D κ H c B K S ec27162_7006_1_531 (ec27162_7006_1_1445 H B K) (ec27162_7006_1_1495 K) (ec27162_7006_1_2491 A D κ H c B K S)

omit g in
theorem ec27162_7006_1_2503 :
    ∀ (A D κ H c B K : Real) (S : OAI.NumberTheory.EffectiveVojta.Jacobian.SeedData A D κ H c), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 1051716) ec27162_7006_1_984 (ec27162_7006_1_2084 A D κ H c B K S)) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg (ec27162_7006_1_1445 H B K)) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.neg ec27162_7006_1_984 ec27162_7006_1_531) :=
  fun (A D κ H c B K : Real) (S : OAI.NumberTheory.EffectiveVojta.Jacobian.SeedData A D κ H c) ↦ ec27162_7006_1_2089 A D κ H c B K S ec27162_7006_1_531 (ec27162_7006_1_1445 H B K) (ec27162_7006_1_1495 K) (ec27162_7006_1_2491 A D κ H c B K S)

omit g in
theorem ec27162_7006_1_2513 :
    ∀ (A D κ H c B K : Real) (S : OAI.NumberTheory.EffectiveVojta.Jacobian.SeedData A D κ H c), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec27162_7006_1_2090 A D κ H c B K S) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.add (ec27162_7006_1_497 B K) ec27162_7006_1_85) (Nat.add ec27162_7006_1_1299 ec27162_7006_1_1429) :=
  fun (A D κ H c B K : Real) (S : OAI.NumberTheory.EffectiveVojta.Jacobian.SeedData A D κ H c) ↦ ec27162_7006_1_2461 A D κ H c B K S (ec27162_7006_1_2091 A D κ H c B K S ec27162_7006_1_965 ec27162_7006_1_85 (ec27162_7006_1_2078 A D κ H c B K S) (ec27162_7006_1_2088 A D κ H c B K S))

omit g in
theorem ec27162_7006_1_2518 :
    ∀ (A D κ H c B K : Real) (S : OAI.NumberTheory.EffectiveVojta.Jacobian.SeedData A D κ H c), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 1051716) ec27162_7006_1_984 (ec27162_7006_1_2084 A D κ H c B K S)) (ec27162_7006_1_47 K) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.pos ec27162_7006_1_984 ec27162_7006_1_433) :=
  fun (A D κ H c B K : Real) (S : OAI.NumberTheory.EffectiveVojta.Jacobian.SeedData A D κ H c) ↦ ec27162_7006_1_2091 A D κ H c B K S ec27162_7006_1_433 (ec27162_7006_1_47 K) ec27162_7006_1_1444 (ec27162_7006_1_2501 A D κ H c B K S)

omit g in
theorem ec27162_7006_1_2519 :
    ∀ (A D κ H c B K : Real) (S : OAI.NumberTheory.EffectiveVojta.Jacobian.SeedData A D κ H c), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 1051716) ec27162_7006_1_984 (ec27162_7006_1_2084 A D κ H c B K S) ec27162_7006_1_433 ec27162_7006_1_1444 :=
  fun (A D κ H c B K : Real) (S : OAI.NumberTheory.EffectiveVojta.Jacobian.SeedData A D κ H c) ↦ ec27162_7006_1_2092 A D κ H c B K S ec27162_7006_1_433 (ec27162_7006_1_47 K) ec27162_7006_1_1444 (ec27162_7006_1_2501 A D κ H c B K S)

omit g in
theorem ec27162_7006_1_2520 :
    ∀ (A D κ H c B K : Real) (S : OAI.NumberTheory.EffectiveVojta.Jacobian.SeedData A D κ H c), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec27162_7006_1_2090 A D κ H c B K S) ec27162_7006_1_770 ec27162_7006_1_1142 → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec27162_7006_1_2090 A D κ H c B K S) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.add (ec27162_7006_1_1445 H B K) ec27162_7006_1_770) (Nat.add ec27162_7006_1_1176 ec27162_7006_1_1142) :=
  fun (A D κ H c B K : Real) (S : OAI.NumberTheory.EffectiveVojta.Jacobian.SeedData A D κ H c) ↦ ec27162_7006_1_2094 A D κ H c B K S (ec27162_7006_1_1445 H B K) ec27162_7006_1_770 ec27162_7006_1_1176 ec27162_7006_1_1142 (ec27162_7006_1_2502 A D κ H c B K S)

omit g in
theorem ec27162_7006_1_2525 :
    ∀ (A D κ H c B K : Real) (S : OAI.NumberTheory.EffectiveVojta.Jacobian.SeedData A D κ H c), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec27162_7006_1_2090 A D κ H c B K S) (ec27162_7006_1_1428 H B K) ec27162_7006_1_1600 → @LE.le.{0} Real Real.instLE (ec27162_7006_1_1445 H B K) (ec27162_7006_1_1428 H B K) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec27162_7006_1_2090 A D κ H c B K S) (Nat.add ec27162_7006_1_1179 ec27162_7006_1_1600) Bool.false :=
  fun (A D κ H c B K : Real) (S : OAI.NumberTheory.EffectiveVojta.Jacobian.SeedData A D κ H c) ↦ ec27162_7006_1_2100 A D κ H c B K S (ec27162_7006_1_1445 H B K) (ec27162_7006_1_1428 H B K) ec27162_7006_1_1179 ec27162_7006_1_1600 (ec27162_7006_1_2503 A D κ H c B K S)

omit g in
theorem ec27162_7006_1_2533 :
    ∀ (A D κ H c B K : Real) (S : OAI.NumberTheory.EffectiveVojta.Jacobian.SeedData A D κ H c), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 1051716) ec27162_7006_1_984 (ec27162_7006_1_2084 A D κ H c B K S) ec27162_7006_1_336 ec27162_7006_1_1350 :=
  fun (A D κ H c B K : Real) (S : OAI.NumberTheory.EffectiveVojta.Jacobian.SeedData A D κ H c) ↦ ec27162_7006_1_2092 A D κ H c B K S ec27162_7006_1_336 ec27162_7006_1_97 ec27162_7006_1_1350 (ec27162_7006_1_2519 A D κ H c B K S)

omit g in
theorem ec27162_7006_1_2536 :
    ∀ (A D κ H c B K : Real) (S : OAI.NumberTheory.EffectiveVojta.Jacobian.SeedData A D κ H c), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec27162_7006_1_2090 A D κ H c B K S) (ec27162_7006_1_54 B) ec27162_7006_1_1312 → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec27162_7006_1_2090 A D κ H c B K S) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.add (ec27162_7006_1_47 K) (ec27162_7006_1_54 B)) (Nat.add ec27162_7006_1_1155 ec27162_7006_1_1312) :=
  fun (A D κ H c B K : Real) (S : OAI.NumberTheory.EffectiveVojta.Jacobian.SeedData A D κ H c) ↦ ec27162_7006_1_2094 A D κ H c B K S (ec27162_7006_1_47 K) (ec27162_7006_1_54 B) ec27162_7006_1_1155 ec27162_7006_1_1312 (ec27162_7006_1_2518 A D κ H c B K S)

omit g in
theorem ec27162_7006_1_2552 :
    ∀ (A D κ H c B K : Real) (S : OAI.NumberTheory.EffectiveVojta.Jacobian.SeedData A D κ H c), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 1051716) ec27162_7006_1_984 (ec27162_7006_1_2084 A D κ H c B K S)) ec27162_7006_1_740 (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.pos ec27162_7006_1_984 ec27162_7006_1_234) :=
  fun (A D κ H c B K : Real) (S : OAI.NumberTheory.EffectiveVojta.Jacobian.SeedData A D κ H c) ↦ ec27162_7006_1_2091 A D κ H c B K S ec27162_7006_1_234 ec27162_7006_1_740 ec27162_7006_1_940 (ec27162_7006_1_2533 A D κ H c B K S)

omit g in
theorem ec27162_7006_1_2554 :
    ∀ (A D κ H c B K : Real) (S : OAI.NumberTheory.EffectiveVojta.Jacobian.SeedData A D κ H c), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec27162_7006_1_2090 A D κ H c B K S) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.add (ec27162_7006_1_1542 A D κ H c B K S) (ec27162_7006_1_151 H)) (Nat.add ec27162_7006_1_1352 ec27162_7006_1_1369) :=
  fun (A D κ H c B K : Real) (S : OAI.NumberTheory.EffectiveVojta.Jacobian.SeedData A D κ H c) ↦ ec27162_7006_1_2353 A D κ H c B K S (ec27162_7006_1_2221 A D κ H c B K S)

omit g in
theorem ec27162_7006_1_2568 :
    ∀ (A D κ H c B K : Real) (S : OAI.NumberTheory.EffectiveVojta.Jacobian.SeedData A D κ H c), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec27162_7006_1_2090 A D κ H c B K S) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale (nat_lit 1) ec27162_7006_1_740) (Nat.mul (nat_lit 1) ec27162_7006_1_1102) :=
  fun (A D κ H c B K : Real) (S : OAI.NumberTheory.EffectiveVojta.Jacobian.SeedData A D κ H c) ↦ ec27162_7006_1_2118 A D κ H c B K S (nat_lit 1) (ec27162_7006_1_2552 A D κ H c B K S)

omit g in
theorem ec27162_7006_1_2666 :
    ∀ (A D κ H c B K : Real) (S : OAI.NumberTheory.EffectiveVojta.Jacobian.SeedData A D κ H c), @LT.lt.{0} Real Real.instLT (ec27162_7006_1_54 B) (ec27162_7006_1_1601 A D κ H c B K S) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec27162_7006_1_2090 A D κ H c B K S) (Nat.add ec27162_7006_1_1308 ec27162_7006_1_1328) Bool.true :=
  fun (A D κ H c B K : Real) (S : OAI.NumberTheory.EffectiveVojta.Jacobian.SeedData A D κ H c) ↦ ec27162_7006_1_2427 A D κ H c B K S (ec27162_7006_1_2362 A D κ H c B K S)

omit g in
theorem ec27162_7006_1_2683 :
    ∀ (A D κ H c B K : Real) (S : OAI.NumberTheory.EffectiveVojta.Jacobian.SeedData A D κ H c), @Eq.{1} Real (ec27162_7006_1_1017 B K) (ec27162_7006_1_646 B K) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec27162_7006_1_2090 A D κ H c B K S) (Nat.add ec27162_7006_1_1361 ec27162_7006_1_1682) Bool.false :=
  fun (A D κ H c B K : Real) (S : OAI.NumberTheory.EffectiveVojta.Jacobian.SeedData A D κ H c) ↦ ec27162_7006_1_2309 A D κ H c B K S (ec27162_7006_1_2513 A D κ H c B K S)

omit g in
theorem ec27162_7006_1_2697 :
    ∀ (A D κ H c B K : Real) (S : OAI.NumberTheory.EffectiveVojta.Jacobian.SeedData A D κ H c), OAI.NumberTheory.EffectiveVojta.Jacobian.Gluing.Preparation.Setup A D κ H c B K → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec27162_7006_1_2090 A D κ H c B K S) (Nat.add ec27162_7006_1_1361 ec27162_7006_1_1682) Bool.false :=
  fun (A D κ H c B K : Real) (S : OAI.NumberTheory.EffectiveVojta.Jacobian.SeedData A D κ H c) (g : OAI.NumberTheory.EffectiveVojta.Jacobian.Gluing.Preparation.Setup A D κ H c B K) ↦ ec27162_7006_1_2683 A D κ H c B K S (ec27162_7006_1_2147 A D κ H c B K g)

omit g in
theorem ec27162_7006_1_2710 :
    ∀ (A D κ H c B K : Real) (S : OAI.NumberTheory.EffectiveVojta.Jacobian.SeedData A D κ H c), OAI.NumberTheory.EffectiveVojta.Jacobian.Gluing.Preparation.Setup A D κ H c B K → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec27162_7006_1_2090 A D κ H c B K S) (Nat.mul (Nat.succ (nat_lit 12799)) ec27162_7006_1_1809) Bool.false :=
  fun (A D κ H c B K : Real) (S : OAI.NumberTheory.EffectiveVojta.Jacobian.SeedData A D κ H c) (g : OAI.NumberTheory.EffectiveVojta.Jacobian.Gluing.Preparation.Setup A D κ H c B K) ↦ ec27162_7006_1_2095 A D κ H c B K S ec27162_7006_1_1809 Bool.false (nat_lit 12799) (ec27162_7006_1_2697 A D κ H c B K S g)

omit g in
theorem ec27162_7006_1_2717 :
    ∀ (A D κ H c B K : Real) (S : OAI.NumberTheory.EffectiveVojta.Jacobian.SeedData A D κ H c), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec27162_7006_1_2090 A D κ H c B K S) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.add (ec27162_7006_1_47 K) (ec27162_7006_1_54 B)) (Nat.add ec27162_7006_1_1155 ec27162_7006_1_1312) :=
  fun (A D κ H c B K : Real) (S : OAI.NumberTheory.EffectiveVojta.Jacobian.SeedData A D κ H c) ↦ ec27162_7006_1_2536 A D κ H c B K S (ec27162_7006_1_2400 A D κ H c B K S)

omit g in
theorem ec27162_7006_1_2719 :
    ∀ (A D κ H c B K : Real) (S : OAI.NumberTheory.EffectiveVojta.Jacobian.SeedData A D κ H c), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec27162_7006_1_2090 A D κ H c B K S) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.add (ec27162_7006_1_1151 B K) (ec27162_7006_1_782 H K)) (Nat.add ec27162_7006_1_1205 ec27162_7006_1_1264) :=
  fun (A D κ H c B K : Real) (S : OAI.NumberTheory.EffectiveVojta.Jacobian.SeedData A D κ H c) ↦ ec27162_7006_1_2500 A D κ H c B K S (ec27162_7006_1_2466 A D κ H c B K S)

omit g in
theorem ec27162_7006_1_2720 :
    ∀ (A D κ H c B K : Real) (S : OAI.NumberTheory.EffectiveVojta.Jacobian.SeedData A D κ H c), @Eq.{1} Real (ec27162_7006_1_1601 A D κ H c B K S) (ec27162_7006_1_1581 A D κ H c B K S) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec27162_7006_1_2090 A D κ H c B K S) (Nat.add ec27162_7006_1_1329 ec27162_7006_1_1677) Bool.false :=
  fun (A D κ H c B K : Real) (S : OAI.NumberTheory.EffectiveVojta.Jacobian.SeedData A D κ H c) ↦ ec27162_7006_1_2405 A D κ H c B K S (ec27162_7006_1_2554 A D κ H c B K S)

omit g in
theorem ec27162_7006_1_2735 :
    ∀ (A D κ H c B K : Real) (S : OAI.NumberTheory.EffectiveVojta.Jacobian.SeedData A D κ H c), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec27162_7006_1_2090 A D κ H c B K S) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.add (ec27162_7006_1_1445 H B K) ec27162_7006_1_770) (Nat.add ec27162_7006_1_1176 ec27162_7006_1_1142) :=
  fun (A D κ H c B K : Real) (S : OAI.NumberTheory.EffectiveVojta.Jacobian.SeedData A D κ H c) ↦ ec27162_7006_1_2520 A D κ H c B K S (ec27162_7006_1_2568 A D κ H c B K S)

omit g in
theorem ec27162_7006_1_2768 :
    ∀ (A D κ H c B K : Real) (S : OAI.NumberTheory.EffectiveVojta.Jacobian.SeedData A D κ H c), @Eq.{1} Real (ec27162_7006_1_497 B K) (ec27162_7006_1_220 B K) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec27162_7006_1_2090 A D κ H c B K S) (Nat.add ec27162_7006_1_1301 ec27162_7006_1_1598) Bool.false :=
  fun (A D κ H c B K : Real) (S : OAI.NumberTheory.EffectiveVojta.Jacobian.SeedData A D κ H c) ↦ ec27162_7006_1_2463 A D κ H c B K S (ec27162_7006_1_2717 A D κ H c B K S)

omit g in
theorem ec27162_7006_1_2777 :
    ∀ (A D κ H c B K : Real) (S : OAI.NumberTheory.EffectiveVojta.Jacobian.SeedData A D κ H c), OAI.NumberTheory.EffectiveVojta.Jacobian.Gluing.Preparation.Setup A D κ H c B K → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec27162_7006_1_2090 A D κ H c B K S) (Nat.add ec27162_7006_1_1301 ec27162_7006_1_1598) Bool.false :=
  fun (A D κ H c B K : Real) (S : OAI.NumberTheory.EffectiveVojta.Jacobian.SeedData A D κ H c) (g : OAI.NumberTheory.EffectiveVojta.Jacobian.Gluing.Preparation.Setup A D κ H c B K) ↦ ec27162_7006_1_2768 A D κ H c B K S (ec27162_7006_1_2144 A D κ H c B K g)

omit g in
theorem ec27162_7006_1_2785 :
    ∀ (A D κ H c B K : Real) (S : OAI.NumberTheory.EffectiveVojta.Jacobian.SeedData A D κ H c), OAI.NumberTheory.EffectiveVojta.Jacobian.Gluing.Preparation.Setup A D κ H c B K → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec27162_7006_1_2090 A D κ H c B K S) (Nat.mul (Nat.succ (nat_lit 12799)) ec27162_7006_1_1747) Bool.false :=
  fun (A D κ H c B K : Real) (S : OAI.NumberTheory.EffectiveVojta.Jacobian.SeedData A D κ H c) (g : OAI.NumberTheory.EffectiveVojta.Jacobian.Gluing.Preparation.Setup A D κ H c B K) ↦ ec27162_7006_1_2095 A D κ H c B K S ec27162_7006_1_1747 Bool.false (nat_lit 12799) (ec27162_7006_1_2777 A D κ H c B K S g)

omit g in
theorem ec27162_7006_1_2791 :
    ∀ (A D κ H c B K : Real) (S : OAI.NumberTheory.EffectiveVojta.Jacobian.SeedData A D κ H c), @LE.le.{0} Real Real.instLE (ec27162_7006_1_1445 H B K) (ec27162_7006_1_1428 H B K) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec27162_7006_1_2090 A D κ H c B K S) (Nat.add ec27162_7006_1_1179 ec27162_7006_1_1600) Bool.false :=
  fun (A D κ H c B K : Real) (S : OAI.NumberTheory.EffectiveVojta.Jacobian.SeedData A D κ H c) ↦ ec27162_7006_1_2525 A D κ H c B K S (ec27162_7006_1_2719 A D κ H c B K S)

omit g in
theorem ec27162_7006_1_2794 :
    ∀ (A D κ H c B K : Real) (S : OAI.NumberTheory.EffectiveVojta.Jacobian.SeedData A D κ H c), @LE.le.{0} Real Real.instLE (ec27162_7006_1_1542 A D κ H c B K S) (ec27162_7006_1_1547 H B K) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec27162_7006_1_2090 A D κ H c B K S) (Nat.add ec27162_7006_1_1353 ec27162_7006_1_1536) Bool.false :=
  fun (A D κ H c B K : Real) (S : OAI.NumberTheory.EffectiveVojta.Jacobian.SeedData A D κ H c) ↦ ec27162_7006_1_2358 A D κ H c B K S (ec27162_7006_1_2735 A D κ H c B K S)

omit g in
theorem ec27162_7006_1_2809 :
    ∀ (A D κ H c B K : Real) (S : OAI.NumberTheory.EffectiveVojta.Jacobian.SeedData A D κ H c), OAI.NumberTheory.EffectiveVojta.Jacobian.Gluing.Preparation.Setup A D κ H c B K → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec27162_7006_1_2090 A D κ H c B K S) (Nat.add ec27162_7006_1_1179 ec27162_7006_1_1600) Bool.false :=
  fun (A D κ H c B K : Real) (S : OAI.NumberTheory.EffectiveVojta.Jacobian.SeedData A D κ H c) (g : OAI.NumberTheory.EffectiveVojta.Jacobian.Gluing.Preparation.Setup A D κ H c B K) ↦ ec27162_7006_1_2791 A D κ H c B K S (ec27162_7006_1_2172 A D κ H c B K g)

omit g in
theorem ec27162_7006_1_2811 :
    ∀ (A D κ H c B K : Real) (S : OAI.NumberTheory.EffectiveVojta.Jacobian.SeedData A D κ H c), OAI.NumberTheory.EffectiveVojta.Jacobian.Gluing.Preparation.Setup A D κ H c B K → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec27162_7006_1_2090 A D κ H c B K S) (Nat.mul (Nat.succ (nat_lit 12799)) ec27162_7006_1_1739) Bool.false :=
  fun (A D κ H c B K : Real) (S : OAI.NumberTheory.EffectiveVojta.Jacobian.SeedData A D κ H c) (g : OAI.NumberTheory.EffectiveVojta.Jacobian.Gluing.Preparation.Setup A D κ H c B K) ↦ ec27162_7006_1_2095 A D κ H c B K S ec27162_7006_1_1739 Bool.false (nat_lit 12799) (ec27162_7006_1_2809 A D κ H c B K S g)

omit g in
theorem ec27162_7006_1_2814 :
    ∀ (A D κ H c B K : Real) (S : OAI.NumberTheory.EffectiveVojta.Jacobian.SeedData A D κ H c), OAI.NumberTheory.EffectiveVojta.Jacobian.Gluing.Preparation.Setup A D κ H c B K → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec27162_7006_1_2090 A D κ H c B K S) ec27162_7006_1_1746 Bool.false → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec27162_7006_1_2090 A D κ H c B K S) (Nat.add ec27162_7006_1_1742 ec27162_7006_1_1746) (Bool.or Bool.false Bool.false) :=
  fun (A D κ H c B K : Real) (S : OAI.NumberTheory.EffectiveVojta.Jacobian.SeedData A D κ H c) (g : OAI.NumberTheory.EffectiveVojta.Jacobian.Gluing.Preparation.Setup A D κ H c B K) ↦ ec27162_7006_1_2098 A D κ H c B K S ec27162_7006_1_1742 ec27162_7006_1_1746 Bool.false Bool.false (ec27162_7006_1_2811 A D κ H c B K S g)

/-! ## Lift -/

end OAI.NumberTheory.EffectiveVojta.Jacobian.Gluing.Preparation
end
end

section
-- module Solutions.OAIQ844VE.EffectiveVojta_Obstruction_TransportParameters
attribute [-instance] _root_.AlgebraicGeometry.AffineSpace.instSmoothOverSchemeInferInstanceOverClass_solutions _root_.AlgebraicGeometry.IsSchemeTheoreticallyDominant.instToImage_solutions _root_.AlgebraicGeometry.Scheme.IdealSheafData.instIsIntegralSubschemeVanishingIdealClosureCarrierCarrierCommRingCatSingletonSet_solutions _root_.AlgebraicGeometry.Scheme.IdealSheafData.instIsReducedSubschemeVanishingIdeal_solutions _root_.AlgebraicGeometry.flat_fromSpecStalk _root_.DualNumber.localRing _root_.OAI.NumberTheory.Transcendence.Deep.instPreservesLimitsOfShapeArrowLeftFunc_solutions _root_.OAI.NumberTheory.Transcendence.Deep.instPreservesLimitsOfShapeArrowRightFunc_solutions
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

@[reducible] noncomputable def ec74239_1547_1_225 :
    Nat :=
  Nat.mul (nat_lit 10) ec74239_1547_1_218

theorem ec74239_1547_1_251 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters), @Eq.{1} Real (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.false (Real.exp (ec74239_1547_1_241 P))) (ec74239_1547_1_241 P) :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) ↦ (ec74239_1547_1_245 P).2

@[reducible] noncomputable def ec74239_1547_1_294 :
    Nat :=
  Nat.add ec74239_1547_1_225 ec74239_1547_1_186

@[reducible] noncomputable def ec74239_1547_1_311 :
    Nat :=
  Nat.mul (Nat.succ (nat_lit 2047)) ec74239_1547_1_294

end OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport
end
end
end


