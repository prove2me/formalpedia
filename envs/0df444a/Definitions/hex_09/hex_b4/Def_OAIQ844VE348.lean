-- Prove2me | Definitions.hex_09.hex_b4.Def_OAIQ844VE348
-- name    : OAIQ844VE348
-- status  : Definition
-- author  : @dbenbenn
-- created : 2026-12-16T21:00:31.242894+00:00
-- url     : https://prove2.me/theorems/09b43079-42c3-53fe-a6d3-b7b8b9dce11b
-- title:
--   Definitions bundle OAIQ844VE348 of the split of OpenAI, Vojta's conjecture and strong Bombieri-Lang
-- statement:
--   A definitions bundle of the split of OpenAI's proof of `OAI.NumberTheory.EffectiveVojta.Solvers.solve_correct`, `OAI.NumberTheory.EffectiveVojta.Solvers.prescribed_correct` and `OAI.NumberTheory.EffectiveVojta.Solvers.coverage`, carved from OpenAI's openai/math development (OpenAI, *Vojta's conjecture and strong Bombieri-Lang*, OpenAI Math Release, December 11, 2026, result family 383, [github.com/openai/math](https://github.com/openai/math) at commit 0a7d702, Apache License 2.0) and ported to Lean 4.33.1 and Mathlib 0df444a. The declarations and their proofs are OpenAI's.
--
--   **Contents.** It holds 118 declarations of OpenAI's Lean: 69 definitions and 49 theorems. The definitions and types are `OAI.NumberTheory.EffectiveVojta.Jacobian.Gluing.Augmented.ec73929_4268_1_219`, `OAI.NumberTheory.EffectiveVojta.Jacobian.Gluing.Augmented.ec73929_4268_1_225`, `OAI.NumberTheory.EffectiveVojta.Jacobian.Gluing.Augmented.ec73929_4268_1_276`, `OAI.NumberTheory.EffectiveVojta.Jacobian.Gluing.Preparation.ec27162_8072_1_1997`, `OAI.NumberTheory.EffectiveVojta.Jacobian.Gluing.Preparation.ec27162_8072_1_2498`, `OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.ec74239_1547_1_313`, `OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.ec74239_1547_1_316`, `OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.ec74239_1547_1_320`, `OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.ec74239_1547_1_321`, `OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.ec74239_1547_1_332`, `OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.ec74239_1547_1_335`, `OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.ec74239_1547_1_338`, `OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.ec74239_1547_1_339`, `OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.ec74239_1547_1_344`, `OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.ec74239_1547_1_346`, `OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.ec74239_1547_1_354`, `OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.ec74239_1547_1_355`, `OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.ec74239_1547_1_363`, `OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.ec74239_1547_1_364`, `OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.ec74239_1547_1_374`, `OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.ec74239_1547_1_377`, `OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.ec74239_1547_1_379`, `OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.ec74239_1547_1_382`, `OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.ec74239_1547_1_389`, `OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.ec74239_1547_1_391`, `OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.ec74239_1547_1_396`, `OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.ec74239_1547_1_397`, `OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.ec74239_1547_1_405`, `OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.ec74239_1547_1_407`, `OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.ec74239_1547_1_410`, `OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.ec74239_1547_1_411`, `OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.ec74239_1547_1_414`, `OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.ec74239_1547_1_448`, `OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.ec74239_1547_1_466`, `OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.ec74239_1547_1_467`, `OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.ec74239_1547_1_476`, `OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.ec74239_1547_1_477`, `OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.ec74239_1547_1_493`, `OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.ec74239_1547_1_498`, `OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.ec74239_1547_1_499` and 29 more.
--
--   **Sources.** They come from these modules of lean/OAI/NumberTheory, in whole or in part: [`EffectiveVojta_Jacobian_GluingCorrection`](https://github.com/openai/math/blob/0a7d702ba75db81ba09de7600adeefcd637588c1/lean/OAI/NumberTheory/EffectiveVojta/Jacobian/GluingCorrection.lean), [`EffectiveVojta_Jacobian_ShortRows`](https://github.com/openai/math/blob/0a7d702ba75db81ba09de7600adeefcd637588c1/lean/OAI/NumberTheory/EffectiveVojta/Jacobian/ShortRows.lean), [`EffectiveVojta_Obstruction_TransportParameters`](https://github.com/openai/math/blob/0a7d702ba75db81ba09de7600adeefcd637588c1/lean/OAI/NumberTheory/EffectiveVojta/Obstruction/TransportParameters.lean).
--
--   **Imports.** It imports the bundles `OAIQ844VE334`, `OAIQ844VE335`, `OAIQ844VE336`, `OAIQ844VE337` and `OAIQ844VE338` of this split.
--
--   **Imported by** (directly, in this split): the bundles `OAIQ844VE359`, `OAIQ844VE360` and `OAIQ844VE361`.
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
import Definitions.hex_50.hex_88.Def_OAIQ844VE334
import Definitions.hex_09.hex_77.Def_OAIQ844VE335
import Definitions.hex_9b.hex_55.Def_OAIQ844VE336
import Definitions.hex_a7.hex_8f.Def_OAIQ844VE337
import Definitions.hex_4f.hex_d0.Def_OAIQ844VE338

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
@[reducible] noncomputable def ec73929_4268_1_219 :
    Nat :=
  Nat.add ec73929_4268_1_95 ec73929_4268_1_165

omit hf g [Fact p.Prime] in
@[reducible] noncomputable def ec73929_4268_1_225 :
    Nat :=
  ec73929_4268_1_10 ec73929_4268_1_219

omit hf g [Fact p.Prime] in
@[reducible] noncomputable def ec73929_4268_1_276 :
    Nat :=
  Nat.add ec73929_4268_1_225 ec73929_4268_1_189

end

/-! ## Single correction -/

/-! ## Correcting -/

end Augmented

end OAI.NumberTheory.EffectiveVojta.Jacobian.Gluing
end
end

section
-- module Solutions.OAIQ844VE.EffectiveVojta_Jacobian_ShortRows
attribute [-instance] _root_.AlgebraicGeometry.AffineSpace.instSmoothOverSchemeInferInstanceOverClass_solutions _root_.AlgebraicGeometry.IsSchemeTheoreticallyDominant.instToImage_solutions _root_.AlgebraicGeometry.Scheme.IdealSheafData.instIsIntegralSubschemeVanishingIdealClosureCarrierCarrierCommRingCatSingletonSet_solutions _root_.AlgebraicGeometry.Scheme.IdealSheafData.instIsReducedSubschemeVanishingIdeal_solutions _root_.AlgebraicGeometry.flat_fromSpecStalk _root_.DualNumber.localRing _root_.OAI.NumberTheory.Transcendence.Deep.instPreservesLimitsOfShapeArrowLeftFunc_solutions _root_.OAI.NumberTheory.Transcendence.Deep.instPreservesLimitsOfShapeArrowRightFunc_solutions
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
@[reducible] noncomputable def ec27162_8072_1_1997 :
    Nat :=
  ec27162_8072_1_1664 ec27162_8072_1_1067

omit g in
@[reducible] noncomputable def ec27162_8072_1_2498 :
    Nat :=
  Nat.add ec27162_8072_1_1997 ec27162_8072_1_2038

omit g in
theorem ec27162_8072_1_2964 :
    ∀ (H B : Real), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 11413922895607785104400) ec27162_8072_1_963 (ec27162_8072_1_2707 H B)) ec27162_8072_1_276 (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.pos ec27162_8072_1_963 (nat_lit 1)) :=
  fun (H B : Real) ↦ ec27162_8072_1_2728 H B (nat_lit 1) ec27162_8072_1_276 (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.nil (nat_lit 11413922895607785104400)) (ec27162_8072_1_2962 H B)

omit g in
theorem ec27162_8072_1_2995 :
    OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass ec27162_8072_1_1849 (Nat.add ec27162_8072_1_1496 ec27162_8072_1_2274) (Bool.or Bool.true Bool.true) :=
  ec27162_8072_1_1895 ec27162_8072_1_1496 ec27162_8072_1_2274 Bool.true Bool.true (ec27162_8072_1_1894 ec27162_8072_1_1428 Bool.true (nat_lit 12799) (ec27162_8072_1_1897 ec27162_8072_1_425 ec27162_8072_1_251 ec27162_8072_1_898 ec27162_8072_1_1137 (ec27162_8072_1_2120 (nat_lit 69) ec27162_8072_1_2797) (ec27162_8072_1_1881 ec27162_8072_1_137 ec27162_8072_1_1090 (nat_lit 100) (ec27162_8072_1_1880 ec27162_8072_1_289 ec27162_8072_1_137 ec27162_8072_1_1382 ec27162_8072_1_1846)) ec27162_8072_1_2960)) (ec27162_8072_1_1895 ec27162_8072_1_1450 ec27162_8072_1_1796 Bool.true Bool.false (ec27162_8072_1_1894 ec27162_8072_1_1394 Bool.true (nat_lit 99) (ec27162_8072_1_1897 ec27162_8072_1_436 ec27162_8072_1_261 ec27162_8072_1_891 ec27162_8072_1_1051 (ec27162_8072_1_2120 (nat_lit 20493) ec27162_8072_1_2797) (ec27162_8072_1_1881 ec27162_8072_1_141 ec27162_8072_1_972 (nat_lit 1280) (ec27162_8072_1_1880 ec27162_8072_1_205 ec27162_8072_1_141 ec27162_8072_1_1165 ec27162_8072_1_2573)) ec27162_8072_1_2973)) (ec27162_8072_1_1894 ec27162_8072_1_1744 Bool.false (nat_lit 127999) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.ofEqRev ec27162_8072_1_1849 ec27162_8072_1_619 ec27162_8072_1_148 ec27162_8072_1_1482 ec27162_8072_1_922 (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.addM ec27162_8072_1_1849 ec27162_8072_1_249 ec27162_8072_1_141 ec27162_8072_1_1138 ec27162_8072_1_1007 (ec27162_8072_1_1890 ec27162_8072_1_137 ec27162_8072_1_1054 (nat_lit 10) (ec27162_8072_1_1873 ec27162_8072_1_289 ec27162_8072_1_137 ec27162_8072_1_1382 ec27162_8072_1_1846)) (ec27162_8072_1_1873 ec27162_8072_1_205 ec27162_8072_1_141 ec27162_8072_1_1165 ec27162_8072_1_2573)) (ec27162_8072_1_1880 ec27162_8072_1_99 ec27162_8072_1_148 ec27162_8072_1_642 ec27162_8072_1_2700) ec27162_8072_1_782)))

omit g in
theorem ec27162_8072_1_3005 :
    ∀ (H B K : Real), @Eq.{1} Real (ec27162_8072_1_266 K) (ec27162_8072_1_155 K) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec27162_8072_1_2804 H B K) (Nat.add ec27162_8072_1_1633 ec27162_8072_1_1707) Bool.false :=
  fun (H B K : Real) ↦ ec27162_8072_1_2812 H B K (ec27162_8072_1_266 K) (ec27162_8072_1_155 K) ec27162_8072_1_1633 ec27162_8072_1_1707 (ec27162_8072_1_2805 H B K ec27162_8072_1_698 (ec27162_8072_1_266 K) (ec27162_8072_1_2300 H K) (ec27162_8072_1_2977 H B K)) (ec27162_8072_1_2805 H B K ec27162_8072_1_1066 (ec27162_8072_1_111 K) (ec27162_8072_1_2578 H B K) (ec27162_8072_1_2970 H B K))

omit g in
theorem ec27162_8072_1_3006 :
    ∀ (H B K : Real), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec27162_8072_1_2804 H B K) (Nat.add ec27162_8072_1_1633 ec27162_8072_1_1707) Bool.false :=
  fun (H B K : Real) ↦ ec27162_8072_1_3005 H B K (ec27162_8072_1_127 K)

omit g in
theorem ec27162_8072_1_3018 :
    @LT.lt.{0} Real Real.instLT ec27162_8072_1_386 ec27162_8072_1_244 :=
  ec27162_8072_1_729 ec27162_8072_1_1666 (Nat.add ec27162_8072_1_1496 ec27162_8072_1_2274) ec27162_8072_1_386 ec27162_8072_1_244 ec27162_8072_1_908 (Nat.mul (nat_lit 256) ec27162_8072_1_878) (ec27162_8072_1_1881 ec27162_8072_1_276 ec27162_8072_1_678 (nat_lit 5865) (ec27162_8072_1_1880 (nat_lit 1) ec27162_8072_1_276 (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.nil (nat_lit 17874000)) ec27162_8072_1_2758)) (ec27162_8072_1_1890 ec27162_8072_1_148 ec27162_8072_1_878 (nat_lit 256) (ec27162_8072_1_1873 ec27162_8072_1_99 ec27162_8072_1_148 ec27162_8072_1_642 ec27162_8072_1_2700)) (nat_lit 499) (@Eq.refl.{1} Bool Bool.true) ec27162_8072_1_2995

omit g in
theorem ec27162_8072_1_3019 :
    ∀ (H B K : Real), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec27162_8072_1_2804 H B K) (Nat.mul (Nat.succ (nat_lit 6399)) ec27162_8072_1_2298) Bool.false :=
  fun (H B K : Real) ↦ ec27162_8072_1_2809 H B K ec27162_8072_1_2298 Bool.false (nat_lit 6399) (ec27162_8072_1_3006 H B K)

omit g in
theorem ec27162_8072_1_3042 :
    OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass ec27162_8072_1_2148 (Nat.add ec27162_8072_1_661 ec27162_8072_1_808) Bool.true :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.ofLT ec27162_8072_1_2148 ec27162_8072_1_386 ec27162_8072_1_244 ec27162_8072_1_661 ec27162_8072_1_808 (ec27162_8072_1_2172 ec27162_8072_1_276 ec27162_8072_1_469 (nat_lit 5865) (ec27162_8072_1_2145 (nat_lit 1) ec27162_8072_1_276 (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.nil (nat_lit 25508)) ec27162_8072_1_2757)) (ec27162_8072_1_2176 ec27162_8072_1_148 ec27162_8072_1_743 (nat_lit 256) (ec27162_8072_1_2147 ec27162_8072_1_16 ec27162_8072_1_148 ec27162_8072_1_606 ec27162_8072_1_2676)) ec27162_8072_1_3018

omit g in
theorem ec27162_8072_1_3045 :
    OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass ec27162_8072_1_1874 (Nat.add ec27162_8072_1_1444 ec27162_8072_1_2303) (Bool.or Bool.true Bool.true) :=
  ec27162_8072_1_1893 ec27162_8072_1_1444 ec27162_8072_1_2303 Bool.true Bool.true (ec27162_8072_1_1898 ec27162_8072_1_1389 Bool.true (nat_lit 511) (ec27162_8072_1_1886 ec27162_8072_1_249 ec27162_8072_1_417 ec27162_8072_1_1076 ec27162_8072_1_883 (ec27162_8072_1_1887 ec27162_8072_1_137 ec27162_8072_1_999 (nat_lit 10) (ec27162_8072_1_1850 ec27162_8072_1_198 ec27162_8072_1_137 ec27162_8072_1_1161 ec27162_8072_1_2575)) (ec27162_8072_1_2129 (nat_lit 7) ec27162_8072_1_2796) ec27162_8072_1_2969)) (ec27162_8072_1_1893 ec27162_8072_1_1495 ec27162_8072_1_1804 Bool.true Bool.false (ec27162_8072_1_1898 ec27162_8072_1_1433 Bool.true (nat_lit 9) (ec27162_8072_1_1886 ec27162_8072_1_243 ec27162_8072_1_383 ec27162_8072_1_1112 ec27162_8072_1_857 (ec27162_8072_1_1887 ec27162_8072_1_144 ec27162_8072_1_1095 (nat_lit 256) (ec27162_8072_1_1850 ec27162_8072_1_310 ec27162_8072_1_144 ec27162_8072_1_1376 ec27162_8072_1_1855)) (ec27162_8072_1_2129 (nat_lit 833) ec27162_8072_1_2796) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.concludeLT (nat_lit 12808) ec27162_8072_1_344 ec27162_8072_1_1366 (Nat.add ec27162_8072_1_1353 ec27162_8072_1_1342) ec27162_8072_1_243 ec27162_8072_1_383 (Nat.mul (nat_lit 256) ec27162_8072_1_605) (Nat.mul (nat_lit 833) ec27162_8072_1_482) (ec27162_8072_1_1610 ec27162_8072_1_144 ec27162_8072_1_605 (nat_lit 256) (ec27162_8072_1_1599 ec27162_8072_1_72 ec27162_8072_1_144 ec27162_8072_1_727 ec27162_8072_1_2407)) (ec27162_8072_1_1612 ec27162_8072_1_276 ec27162_8072_1_482 (nat_lit 833) (ec27162_8072_1_1582 (nat_lit 1) ec27162_8072_1_276 (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.nil (nat_lit 12808)) ec27162_8072_1_2606)) (nat_lit 1) (@Eq.refl.{1} Bool Bool.true) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.sum ec27162_8072_1_1589 ec27162_8072_1_1353 ec27162_8072_1_1342 Bool.true Bool.false (ec27162_8072_1_1621 ec27162_8072_1_1283 Bool.true (nat_lit 1) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.ofLT ec27162_8072_1_1589 ec27162_8072_1_269 ec27162_8072_1_383 ec27162_8072_1_973 ec27162_8072_1_720 (ec27162_8072_1_1612 ec27162_8072_1_147 ec27162_8072_1_869 (nat_lit 512) (ec27162_8072_1_1582 ec27162_8072_1_210 ec27162_8072_1_147 ec27162_8072_1_1159 ec27162_8072_1_1584)) (ec27162_8072_1_1610 ec27162_8072_1_276 ec27162_8072_1_533 (nat_lit 833) (ec27162_8072_1_1599 (nat_lit 1) ec27162_8072_1_276 (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.nil (nat_lit 12808)) ec27162_8072_1_2606)) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.concludeLT (nat_lit 50700) ec27162_8072_1_355 ec27162_8072_1_1735 (Nat.add ec27162_8072_1_1305 ec27162_8072_1_1402) ec27162_8072_1_269 ec27162_8072_1_383 (Nat.mul (nat_lit 512) ec27162_8072_1_864) (Nat.mul (nat_lit 833) ec27162_8072_1_481) (ec27162_8072_1_1944 ec27162_8072_1_147 ec27162_8072_1_864 (nat_lit 512) (ec27162_8072_1_1923 ec27162_8072_1_194 ec27162_8072_1_147 ec27162_8072_1_1509 ec27162_8072_1_1929)) (ec27162_8072_1_1947 ec27162_8072_1_276 ec27162_8072_1_481 (nat_lit 833) (ec27162_8072_1_1912 (nat_lit 1) ec27162_8072_1_276 (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.nil (nat_lit 50700)) ec27162_8072_1_2715)) (nat_lit 4) (@Eq.refl.{1} Bool Bool.true) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.sum ec27162_8072_1_1932 ec27162_8072_1_1305 ec27162_8072_1_1402 Bool.true Bool.false (ec27162_8072_1_1943 ec27162_8072_1_1246 Bool.true (nat_lit 594) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.ofLT ec27162_8072_1_1932 ec27162_8072_1_1197 ec27162_8072_1_417 ec27162_8072_1_927 ec27162_8072_1_730 (ec27162_8072_1_1947 ec27162_8072_1_1179 ec27162_8072_1_735 (nat_lit 10) (ec27162_8072_1_1912 ec27162_8072_1_41 ec27162_8072_1_1179 ec27162_8072_1_656 ec27162_8072_1_2589)) (ec27162_8072_1_1944 ec27162_8072_1_276 ec27162_8072_1_461 (nat_lit 7) (ec27162_8072_1_1923 (nat_lit 1) ec27162_8072_1_276 (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.nil (nat_lit 50700)) ec27162_8072_1_2715)) ec27162_8072_1_2914)) (ec27162_8072_1_1943 ec27162_8072_1_1323 Bool.false (nat_lit 9) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.ofLE ec27162_8072_1_1932 ec27162_8072_1_277 ec27162_8072_1_1223 ec27162_8072_1_983 ec27162_8072_1_826 (ec27162_8072_1_1947 ec27162_8072_1_147 ec27162_8072_1_876 (nat_lit 256) (ec27162_8072_1_1912 ec27162_8072_1_194 ec27162_8072_1_147 ec27162_8072_1_1509 ec27162_8072_1_1929)) (ec27162_8072_1_1944 ec27162_8072_1_1179 ec27162_8072_1_624 (nat_lit 595) (ec27162_8072_1_1923 ec27162_8072_1_41 ec27162_8072_1_1179 ec27162_8072_1_656 ec27162_8072_1_2589)) ec27162_8072_1_800)))))) (ec27162_8072_1_1621 ec27162_8072_1_1297 Bool.false (nat_lit 511) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.ofEq ec27162_8072_1_1589 ec27162_8072_1_144 ec27162_8072_1_247 ec27162_8072_1_617 ec27162_8072_1_993 (ec27162_8072_1_1582 ec27162_8072_1_72 ec27162_8072_1_144 ec27162_8072_1_727 ec27162_8072_1_2407) (ec27162_8072_1_1610 ec27162_8072_1_147 ec27162_8072_1_849 (nat_lit 2) (ec27162_8072_1_1599 ec27162_8072_1_210 ec27162_8072_1_147 ec27162_8072_1_1159 ec27162_8072_1_1584)) ec27162_8072_1_431)))))) (ec27162_8072_1_1898 ec27162_8072_1_1759 Bool.false (nat_lit 2559) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.ofEq ec27162_8072_1_1874 ec27162_8072_1_135 ec27162_8072_1_702 ec27162_8072_1_855 ec27162_8072_1_1458 (ec27162_8072_1_1850 ec27162_8072_1_40 ec27162_8072_1_135 ec27162_8072_1_649 ec27162_8072_1_2698) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.addP ec27162_8072_1_1874 ec27162_8072_1_281 ec27162_8072_1_144 ec27162_8072_1_1052 ec27162_8072_1_1032 (ec27162_8072_1_1891 ec27162_8072_1_137 ec27162_8072_1_992 (nat_lit 2) (ec27162_8072_1_1866 ec27162_8072_1_198 ec27162_8072_1_137 ec27162_8072_1_1161 ec27162_8072_1_2575)) (ec27162_8072_1_1866 ec27162_8072_1_310 ec27162_8072_1_144 ec27162_8072_1_1376 ec27162_8072_1_1855)) ec27162_8072_1_786)))

omit g in
theorem ec27162_8072_1_3046 :
    OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass ec27162_8072_1_2148 ec27162_8072_1_1303 Bool.false → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass ec27162_8072_1_2148 (Nat.add ec27162_8072_1_1239 ec27162_8072_1_1303) (Bool.or Bool.true Bool.false) :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.sum ec27162_8072_1_2148 ec27162_8072_1_1239 ec27162_8072_1_1303 Bool.true Bool.false ec27162_8072_1_3042

omit g in
theorem ec27162_8072_1_3059 :
    OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass ec27162_8072_1_2148 (Nat.add ec27162_8072_1_1239 ec27162_8072_1_1303) (Bool.or Bool.true Bool.false) :=
  ec27162_8072_1_3046 (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.mul ec27162_8072_1_2148 ec27162_8072_1_1253 Bool.false (nat_lit 255) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.ofEqRev ec27162_8072_1_2148 ec27162_8072_1_148 ec27162_8072_1_1536 ec27162_8072_1_716 ec27162_8072_1_918 (ec27162_8072_1_2145 ec27162_8072_1_16 ec27162_8072_1_148 ec27162_8072_1_606 ec27162_8072_1_2676) (ec27162_8072_1_2147 ec27162_8072_1_176 ec27162_8072_1_1536 ec27162_8072_1_1166 ec27162_8072_1_2153) ec27162_8072_1_2100))

omit g in
theorem ec27162_8072_1_3062 :
    @LT.lt.{0} Real Real.instLT ec27162_8072_1_273 ec27162_8072_1_391 :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.concludeLT (nat_lit 88616) ec27162_8072_1_450 ec27162_8072_1_1658 (Nat.add ec27162_8072_1_1444 ec27162_8072_1_2303) ec27162_8072_1_273 ec27162_8072_1_391 (Nat.mul (nat_lit 1280) ec27162_8072_1_880) (Nat.mul (nat_lit 5957) ec27162_8072_1_665) (ec27162_8072_1_1891 ec27162_8072_1_135 ec27162_8072_1_880 (nat_lit 1280) (ec27162_8072_1_1866 ec27162_8072_1_40 ec27162_8072_1_135 ec27162_8072_1_649 ec27162_8072_1_2698)) (ec27162_8072_1_1887 ec27162_8072_1_276 ec27162_8072_1_665 (nat_lit 5957) (ec27162_8072_1_1850 (nat_lit 1) ec27162_8072_1_276 (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.nil (nat_lit 88616)) ec27162_8072_1_2760)) (nat_lit 1) (@Eq.refl.{1} Bool Bool.true) ec27162_8072_1_3045

omit g in
theorem ec27162_8072_1_3072 :
    OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass ec27162_8072_1_1588 (Nat.add ec27162_8072_1_1003 ec27162_8072_1_676) Bool.true :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.ofLT ec27162_8072_1_1588 ec27162_8072_1_273 ec27162_8072_1_391 ec27162_8072_1_1003 ec27162_8072_1_676 (ec27162_8072_1_1608 ec27162_8072_1_135 ec27162_8072_1_805 (nat_lit 1280) (ec27162_8072_1_1595 ec27162_8072_1_228 ec27162_8072_1_135 ec27162_8072_1_1164 ec27162_8072_1_1585)) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.scaleP ec27162_8072_1_1588 ec27162_8072_1_276 ec27162_8072_1_462 (nat_lit 5957) (ec27162_8072_1_1597 (nat_lit 1) ec27162_8072_1_276 (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.nil (nat_lit 34068)) ec27162_8072_1_2607)) ec27162_8072_1_3062

omit g in
theorem ec27162_8072_1_3073 :
    OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass ec27162_8072_1_1588 ec27162_8072_1_1310 Bool.false → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass ec27162_8072_1_1588 (Nat.add ec27162_8072_1_1292 ec27162_8072_1_1310) (Bool.or Bool.true Bool.false) :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.sum ec27162_8072_1_1588 ec27162_8072_1_1292 ec27162_8072_1_1310 Bool.true Bool.false ec27162_8072_1_3072

omit g in
theorem ec27162_8072_1_3075 :
    @LT.lt.{0} Real Real.instLT ec27162_8072_1_386 ec27162_8072_1_1594 :=
  ec27162_8072_1_525 ec27162_8072_1_2043 ec27162_8072_1_1841 ec27162_8072_1_386 ec27162_8072_1_1594 ec27162_8072_1_652 ec27162_8072_1_950 (ec27162_8072_1_2176 ec27162_8072_1_276 ec27162_8072_1_546 (nat_lit 5865) (ec27162_8072_1_2147 (nat_lit 1) ec27162_8072_1_276 (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.nil (nat_lit 25508)) ec27162_8072_1_2757)) (ec27162_8072_1_2172 ec27162_8072_1_1536 ec27162_8072_1_917 (nat_lit 256) (ec27162_8072_1_2145 ec27162_8072_1_176 ec27162_8072_1_1536 ec27162_8072_1_1166 ec27162_8072_1_2153)) (nat_lit 0) (@Eq.refl.{1} Bool Bool.true) ec27162_8072_1_3059

omit g in
theorem ec27162_8072_1_3081 :
    OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass ec27162_8072_1_1588 (Nat.add ec27162_8072_1_1292 ec27162_8072_1_1310) (Bool.or Bool.true Bool.false) :=
  ec27162_8072_1_3073 (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.mul ec27162_8072_1_1588 ec27162_8072_1_1258 Bool.false (nat_lit 1279) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.ofEqRev ec27162_8072_1_1588 ec27162_8072_1_203 ec27162_8072_1_151 ec27162_8072_1_916 ec27162_8072_1_667 (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.negM ec27162_8072_1_1588 ec27162_8072_1_135 ec27162_8072_1_916 (ec27162_8072_1_1597 ec27162_8072_1_228 ec27162_8072_1_135 ec27162_8072_1_1164 ec27162_8072_1_1585)) (ec27162_8072_1_1597 ec27162_8072_1_46 ec27162_8072_1_151 ec27162_8072_1_664 ec27162_8072_1_2406) ec27162_8072_1_85))

omit g in
theorem ec27162_8072_1_3086 :
    @LT.lt.{0} Real Real.instLT ec27162_8072_1_472 ec27162_8072_1_272 :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.concludeLT (nat_lit 34068) ec27162_8072_1_305 ec27162_8072_1_1385 (Nat.add ec27162_8072_1_1292 ec27162_8072_1_1310) ec27162_8072_1_472 ec27162_8072_1_272 (Nat.mul (nat_lit 5957) ec27162_8072_1_473) (Nat.mul (nat_lit 1280) ec27162_8072_1_726) (ec27162_8072_1_1608 ec27162_8072_1_276 ec27162_8072_1_473 (nat_lit 5957) (ec27162_8072_1_1595 (nat_lit 1) ec27162_8072_1_276 (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.nil (nat_lit 34068)) ec27162_8072_1_2607)) (ec27162_8072_1_1608 ec27162_8072_1_151 ec27162_8072_1_726 (nat_lit 1280) (ec27162_8072_1_1595 ec27162_8072_1_46 ec27162_8072_1_151 ec27162_8072_1_664 ec27162_8072_1_2406)) (nat_lit 0) (@Eq.refl.{1} Bool Bool.true) ec27162_8072_1_3081

omit g in
theorem ec27162_8072_1_3088 :
    ∀ (B : Real), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec27162_8072_1_2136 B) (Nat.add ec27162_8072_1_661 ec27162_8072_1_808) Bool.true :=
  fun (B : Real) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.ofLT (ec27162_8072_1_2136 B) ec27162_8072_1_386 ec27162_8072_1_1594 ec27162_8072_1_661 ec27162_8072_1_808 (ec27162_8072_1_2142 B ec27162_8072_1_276 ec27162_8072_1_469 (nat_lit 5865) (ec27162_8072_1_2132 B (nat_lit 1) ec27162_8072_1_276 (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.nil (nat_lit 25508)) (ec27162_8072_1_2773 B))) (ec27162_8072_1_2146 B ec27162_8072_1_1536 ec27162_8072_1_743 (nat_lit 256) (ec27162_8072_1_2117 B ec27162_8072_1_16 ec27162_8072_1_1536 ec27162_8072_1_606 (ec27162_8072_1_2671 B))) ec27162_8072_1_3075

omit g in
theorem ec27162_8072_1_3093 :
    ∀ (B : Real), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec27162_8072_1_2136 B) ec27162_8072_1_1303 Bool.false → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec27162_8072_1_2136 B) (Nat.add ec27162_8072_1_1239 ec27162_8072_1_1303) (Bool.or Bool.true Bool.false) :=
  fun (B : Real) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.sum (ec27162_8072_1_2136 B) ec27162_8072_1_1239 ec27162_8072_1_1303 Bool.true Bool.false (ec27162_8072_1_3088 B)

omit g in
theorem ec27162_8072_1_3098 :
    ∀ (B : Real), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec27162_8072_1_2228 B) (Nat.add ec27162_8072_1_892 ec27162_8072_1_1087) Bool.true :=
  fun (B : Real) ↦ ec27162_8072_1_2246 B ec27162_8072_1_472 ec27162_8072_1_272 ec27162_8072_1_892 ec27162_8072_1_1087 (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.negM (ec27162_8072_1_2228 B) ec27162_8072_1_391 ec27162_8072_1_892 (ec27162_8072_1_2342 B (nat_lit 5957) (ec27162_8072_1_2875 B))) (ec27162_8072_1_2240 B ec27162_8072_1_151 ec27162_8072_1_1010 (nat_lit 1280) (ec27162_8072_1_2223 B ec27162_8072_1_177 ec27162_8072_1_151 (ec27162_8072_1_1725 B) (ec27162_8072_1_2694 B))) ec27162_8072_1_3086

omit g in
theorem ec27162_8072_1_3100 :
    ∀ (B : Real), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec27162_8072_1_2228 B) (Nat.mul (Nat.succ (nat_lit 255)) ec27162_8072_1_1377) Bool.true :=
  fun (B : Real) ↦ ec27162_8072_1_2237 B ec27162_8072_1_1377 Bool.true (nat_lit 255) (ec27162_8072_1_3098 B)

omit g in
theorem ec27162_8072_1_3103 :
    ∀ (B : Real), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec27162_8072_1_2228 B) ec27162_8072_1_1765 Bool.false → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec27162_8072_1_2228 B) (Nat.add ec27162_8072_1_1448 ec27162_8072_1_1765) (Bool.or Bool.true Bool.false) :=
  fun (B : Real) ↦ ec27162_8072_1_2234 B ec27162_8072_1_1448 ec27162_8072_1_1765 Bool.true Bool.false (ec27162_8072_1_3100 B)

omit g in
theorem ec27162_8072_1_3115 :
    ∀ (A D κ H c B K : Real), OAI.NumberTheory.EffectiveVojta.Jacobian.Gluing.Preparation.Setup A D κ H c B K → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec27162_8072_1_2136 B) (Nat.add ec27162_8072_1_1239 ec27162_8072_1_1303) (Bool.or Bool.true Bool.false) :=
  fun (A D κ H c B K : Real) (g : OAI.NumberTheory.EffectiveVojta.Jacobian.Gluing.Preparation.Setup A D κ H c B K) ↦ ec27162_8072_1_3093 B (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.mul (ec27162_8072_1_2136 B) ec27162_8072_1_1253 Bool.false (nat_lit 255) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.ofLE (ec27162_8072_1_2136 B) ec27162_8072_1_1536 (ec27162_8072_1_109 B) ec27162_8072_1_716 ec27162_8072_1_918 (ec27162_8072_1_2132 B ec27162_8072_1_16 ec27162_8072_1_1536 ec27162_8072_1_606 (ec27162_8072_1_2671 B)) (ec27162_8072_1_2117 B ec27162_8072_1_176 (ec27162_8072_1_109 B) ec27162_8072_1_1837 (ec27162_8072_1_2138 B)) (ec27162_8072_1_2945 A D κ H c B K g)))

omit g in
theorem ec27162_8072_1_3122 :
    ∀ (A D κ H c B K : Real), OAI.NumberTheory.EffectiveVojta.Jacobian.Gluing.Preparation.Setup A D κ H c B K → @LT.lt.{0} Real Real.instLT ec27162_8072_1_386 (ec27162_8072_1_178 B) :=
  fun (A D κ H c B K : Real) (g : OAI.NumberTheory.EffectiveVojta.Jacobian.Gluing.Preparation.Setup A D κ H c B K) ↦ ec27162_8072_1_525 (ec27162_8072_1_2030 B) ec27162_8072_1_1841 ec27162_8072_1_386 (ec27162_8072_1_178 B) ec27162_8072_1_652 ec27162_8072_1_950 (ec27162_8072_1_2146 B ec27162_8072_1_276 ec27162_8072_1_546 (nat_lit 5865) (ec27162_8072_1_2117 B (nat_lit 1) ec27162_8072_1_276 (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.nil (nat_lit 25508)) (ec27162_8072_1_2773 B))) (ec27162_8072_1_2142 B (ec27162_8072_1_109 B) ec27162_8072_1_917 (nat_lit 256) (ec27162_8072_1_2132 B ec27162_8072_1_176 (ec27162_8072_1_109 B) ec27162_8072_1_1837 (ec27162_8072_1_2138 B))) (nat_lit 0) (@Eq.refl.{1} Bool Bool.true) (ec27162_8072_1_3115 A D κ H c B K g)

omit g in
theorem ec27162_8072_1_3128 :
    ∀ (A D κ H c B K : Real), OAI.NumberTheory.EffectiveVojta.Jacobian.Gluing.Preparation.Setup A D κ H c B K → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec27162_8072_1_1545 B K) (Nat.add ec27162_8072_1_661 ec27162_8072_1_970) Bool.true :=
  fun (A D κ H c B K : Real) (g : OAI.NumberTheory.EffectiveVojta.Jacobian.Gluing.Preparation.Setup A D κ H c B K) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.ofLT (ec27162_8072_1_1545 B K) ec27162_8072_1_386 (ec27162_8072_1_178 B) ec27162_8072_1_661 ec27162_8072_1_970 (ec27162_8072_1_1565 B K ec27162_8072_1_276 ec27162_8072_1_469 (nat_lit 5865) (ec27162_8072_1_1552 B K (nat_lit 1) ec27162_8072_1_276 (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.nil (nat_lit 25508)) (ec27162_8072_1_2584 B K))) (ec27162_8072_1_1555 B K (ec27162_8072_1_109 B) ec27162_8072_1_918 (nat_lit 256) (ec27162_8072_1_1538 B K ec27162_8072_1_176 (ec27162_8072_1_109 B) (ec27162_8072_1_1119 K) (ec27162_8072_1_1539 B K))) (ec27162_8072_1_3122 A D κ H c B K g)

omit g in
theorem ec27162_8072_1_3130 :
    ∀ (A D κ H c B K : Real), OAI.NumberTheory.EffectiveVojta.Jacobian.Gluing.Preparation.Setup A D κ H c B K → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec27162_8072_1_1545 B K) ec27162_8072_1_1315 Bool.false → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec27162_8072_1_1545 B K) (Nat.add ec27162_8072_1_1285 ec27162_8072_1_1315) (Bool.or Bool.true Bool.false) :=
  fun (A D κ H c B K : Real) (g : OAI.NumberTheory.EffectiveVojta.Jacobian.Gluing.Preparation.Setup A D κ H c B K) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.sum (ec27162_8072_1_1545 B K) ec27162_8072_1_1285 ec27162_8072_1_1315 Bool.true Bool.false (ec27162_8072_1_3128 A D κ H c B K g)

omit g in
theorem ec27162_8072_1_3140 :
    ∀ (A D κ H c B K : Real), OAI.NumberTheory.EffectiveVojta.Jacobian.Gluing.Preparation.Setup A D κ H c B K → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec27162_8072_1_2228 B) (Nat.add ec27162_8072_1_920 ec27162_8072_1_1156) Bool.true :=
  fun (A D κ H c B K : Real) (g : OAI.NumberTheory.EffectiveVojta.Jacobian.Gluing.Preparation.Setup A D κ H c B K) ↦ ec27162_8072_1_2246 B ec27162_8072_1_386 (ec27162_8072_1_178 B) ec27162_8072_1_920 ec27162_8072_1_1156 (ec27162_8072_1_2242 B ec27162_8072_1_276 ec27162_8072_1_725 (nat_lit 5865) (ec27162_8072_1_2224 B (nat_lit 1) ec27162_8072_1_276 (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.nil (nat_lit 33960960)) (ec27162_8072_1_2861 B))) (ec27162_8072_1_2240 B (ec27162_8072_1_109 B) ec27162_8072_1_1040 (nat_lit 256) (ec27162_8072_1_2223 B ec27162_8072_1_306 (ec27162_8072_1_109 B) (ec27162_8072_1_1956 B) (ec27162_8072_1_2226 B))) (ec27162_8072_1_3122 A D κ H c B K g)

omit g in
theorem ec27162_8072_1_3141 :
    ∀ (A D κ H c B K : Real), OAI.NumberTheory.EffectiveVojta.Jacobian.Gluing.Preparation.Setup A D κ H c B K → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec27162_8072_1_2228 B) (Nat.add ec27162_8072_1_1448 ec27162_8072_1_1765) (Bool.or Bool.true Bool.false) :=
  fun (A D κ H c B K : Real) (g : OAI.NumberTheory.EffectiveVojta.Jacobian.Gluing.Preparation.Setup A D κ H c B K) ↦ ec27162_8072_1_3103 B (ec27162_8072_1_2237 B ec27162_8072_1_1699 Bool.false (nat_lit 327679) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.ofEqRev (ec27162_8072_1_2228 B) (ec27162_8072_1_426 B) (ec27162_8072_1_1410 B) ec27162_8072_1_1434 ec27162_8072_1_820 (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.addM (ec27162_8072_1_2228 B) (ec27162_8072_1_109 B) ec27162_8072_1_151 ec27162_8072_1_1088 ec27162_8072_1_1016 (ec27162_8072_1_2224 B ec27162_8072_1_306 (ec27162_8072_1_109 B) (ec27162_8072_1_1956 B) (ec27162_8072_1_2226 B)) (ec27162_8072_1_2224 B ec27162_8072_1_177 ec27162_8072_1_151 (ec27162_8072_1_1725 B) (ec27162_8072_1_2694 B))) (ec27162_8072_1_2223 B ec27162_8072_1_93 (ec27162_8072_1_1410 B) ec27162_8072_1_663 (ec27162_8072_1_2793 B)) (ec27162_8072_1_2951 A D κ H c B K g)))

omit g in
theorem ec27162_8072_1_3142 :
    ∀ (A D κ H c B K : Real), OAI.NumberTheory.EffectiveVojta.Jacobian.Gluing.Preparation.Setup A D κ H c B K → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec27162_8072_1_2228 B) (Nat.mul (Nat.succ (nat_lit 1279)) ec27162_8072_1_1416) Bool.true :=
  fun (A D κ H c B K : Real) (g : OAI.NumberTheory.EffectiveVojta.Jacobian.Gluing.Preparation.Setup A D κ H c B K) ↦ ec27162_8072_1_2237 B ec27162_8072_1_1416 Bool.true (nat_lit 1279) (ec27162_8072_1_3140 A D κ H c B K g)

omit g in
theorem ec27162_8072_1_3145 :
    ∀ (A D κ H c B K : Real), OAI.NumberTheory.EffectiveVojta.Jacobian.Gluing.Preparation.Setup A D κ H c B K → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec27162_8072_1_2228 B) ec27162_8072_1_2254 Bool.true → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec27162_8072_1_2228 B) (Nat.add ec27162_8072_1_1488 ec27162_8072_1_2254) (Bool.or Bool.true Bool.true) :=
  fun (A D κ H c B K : Real) (g : OAI.NumberTheory.EffectiveVojta.Jacobian.Gluing.Preparation.Setup A D κ H c B K) ↦ ec27162_8072_1_2234 B ec27162_8072_1_1488 ec27162_8072_1_2254 Bool.true Bool.true (ec27162_8072_1_3142 A D κ H c B K g)

omit g in
theorem ec27162_8072_1_3158 :
    ∀ (A D κ H c B K : Real), OAI.NumberTheory.EffectiveVojta.Jacobian.Gluing.Preparation.Setup A D κ H c B K → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec27162_8072_1_1545 B K) (Nat.add ec27162_8072_1_1285 ec27162_8072_1_1315) (Bool.or Bool.true Bool.false) :=
  fun (A D κ H c B K : Real) (g : OAI.NumberTheory.EffectiveVojta.Jacobian.Gluing.Preparation.Setup A D κ H c B K) ↦ ec27162_8072_1_3130 A D κ H c B K g (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.mul (ec27162_8072_1_1545 B K) ec27162_8072_1_1260 Bool.false (nat_lit 255) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.ofLE (ec27162_8072_1_1545 B K) (ec27162_8072_1_109 B) (ec27162_8072_1_111 K) ec27162_8072_1_917 ec27162_8072_1_743 (ec27162_8072_1_1552 B K ec27162_8072_1_176 (ec27162_8072_1_109 B) (ec27162_8072_1_1119 K) (ec27162_8072_1_1539 B K)) (ec27162_8072_1_1538 B K ec27162_8072_1_16 (ec27162_8072_1_111 K) ec27162_8072_1_606 (ec27162_8072_1_2377 B K)) (OAI.NumberTheory.Transcendence.Arith.Scl.liftLe Bool.false B K (ec27162_8072_1_822 A D κ H c B K g) (ec27162_8072_1_2946 A D κ H c B K g))))

omit g in
theorem ec27162_8072_1_3166 :
    ∀ (A D κ H c B K : Real), OAI.NumberTheory.EffectiveVojta.Jacobian.Gluing.Preparation.Setup A D κ H c B K → @LT.lt.{0} Real Real.instLT ec27162_8072_1_386 (ec27162_8072_1_237 K) :=
  fun (A D κ H c B K : Real) (g : OAI.NumberTheory.EffectiveVojta.Jacobian.Gluing.Preparation.Setup A D κ H c B K) ↦ ec27162_8072_1_525 (ec27162_8072_1_1325 B K) ec27162_8072_1_1882 ec27162_8072_1_386 (ec27162_8072_1_237 K) ec27162_8072_1_652 ec27162_8072_1_926 (ec27162_8072_1_1555 B K ec27162_8072_1_276 ec27162_8072_1_546 (nat_lit 5865) (ec27162_8072_1_1538 B K (nat_lit 1) ec27162_8072_1_276 (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.nil (nat_lit 25508)) (ec27162_8072_1_2584 B K))) (ec27162_8072_1_1565 B K (ec27162_8072_1_111 K) ec27162_8072_1_716 (nat_lit 256) (ec27162_8072_1_1552 B K ec27162_8072_1_16 (ec27162_8072_1_111 K) ec27162_8072_1_606 (ec27162_8072_1_2377 B K))) (nat_lit 0) (@Eq.refl.{1} Bool Bool.true) (ec27162_8072_1_3158 A D κ H c B K g)

omit g in
theorem ec27162_8072_1_3171 :
    ∀ (A D κ H c B K : Real), OAI.NumberTheory.EffectiveVojta.Jacobian.Gluing.Preparation.Setup A D κ H c B K → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec27162_8072_1_1551 H K) (Nat.add ec27162_8072_1_661 ec27162_8072_1_808) Bool.true :=
  fun (A D κ H c B K : Real) (g : OAI.NumberTheory.EffectiveVojta.Jacobian.Gluing.Preparation.Setup A D κ H c B K) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.ofLT (ec27162_8072_1_1551 H K) ec27162_8072_1_386 (ec27162_8072_1_237 K) ec27162_8072_1_661 ec27162_8072_1_808 (ec27162_8072_1_1574 H K ec27162_8072_1_276 ec27162_8072_1_469 (nat_lit 5865) (ec27162_8072_1_1546 H K (nat_lit 1) ec27162_8072_1_276 (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.nil (nat_lit 25508)) (ec27162_8072_1_2583 H K))) (ec27162_8072_1_1573 H K (ec27162_8072_1_111 K) ec27162_8072_1_743 (nat_lit 256) (ec27162_8072_1_1550 H K ec27162_8072_1_16 (ec27162_8072_1_111 K) ec27162_8072_1_606 (ec27162_8072_1_2373 H K))) (ec27162_8072_1_3166 A D κ H c B K g)

omit g in
theorem ec27162_8072_1_3173 :
    ∀ (A D κ H c B K : Real), OAI.NumberTheory.EffectiveVojta.Jacobian.Gluing.Preparation.Setup A D κ H c B K → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec27162_8072_1_1551 H K) ec27162_8072_1_1303 Bool.false → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec27162_8072_1_1551 H K) (Nat.add ec27162_8072_1_1239 ec27162_8072_1_1303) (Bool.or Bool.true Bool.false) :=
  fun (A D κ H c B K : Real) (g : OAI.NumberTheory.EffectiveVojta.Jacobian.Gluing.Preparation.Setup A D κ H c B K) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.sum (ec27162_8072_1_1551 H K) ec27162_8072_1_1239 ec27162_8072_1_1303 Bool.true Bool.false (ec27162_8072_1_3171 A D κ H c B K g)

omit g in
theorem ec27162_8072_1_3280 :
    ∀ (A D κ H c B K : Real), OAI.NumberTheory.EffectiveVojta.Jacobian.Gluing.Preparation.Setup A D κ H c B K → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec27162_8072_1_2228 B) (Nat.add ec27162_8072_1_1488 ec27162_8072_1_2254) (Bool.or Bool.true Bool.true) :=
  fun (A D κ H c B K : Real) (g : OAI.NumberTheory.EffectiveVojta.Jacobian.Gluing.Preparation.Setup A D κ H c B K) ↦ ec27162_8072_1_3145 A D κ H c B K g (ec27162_8072_1_3141 A D κ H c B K g)

omit g in
theorem ec27162_8072_1_3284 :
    ∀ (A D κ H c B K : Real), OAI.NumberTheory.EffectiveVojta.Jacobian.Gluing.Preparation.Setup A D κ H c B K → @LT.lt.{0} Real Real.instLT ec27162_8072_1_430 (ec27162_8072_1_1454 B) :=
  fun (A D κ H c B K : Real) (g : OAI.NumberTheory.EffectiveVojta.Jacobian.Gluing.Preparation.Setup A D κ H c B K) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.concludeLT (nat_lit 33960960) ec27162_8072_1_526 (ec27162_8072_1_2111 B) (Nat.add ec27162_8072_1_1488 ec27162_8072_1_2254) ec27162_8072_1_430 (ec27162_8072_1_1454 B) (Nat.mul (nat_lit 2921) ec27162_8072_1_636) (Nat.mul (nat_lit 160) ec27162_8072_1_844) (ec27162_8072_1_2342 B (nat_lit 2921) (ec27162_8072_1_2875 B)) (ec27162_8072_1_2242 B (ec27162_8072_1_1410 B) ec27162_8072_1_844 (nat_lit 160) (ec27162_8072_1_2224 B ec27162_8072_1_93 (ec27162_8072_1_1410 B) ec27162_8072_1_663 (ec27162_8072_1_2793 B))) (nat_lit 2047) (@Eq.refl.{1} Bool Bool.true) (ec27162_8072_1_3280 A D κ H c B K g)

omit g in
theorem ec27162_8072_1_3290 :
    ∀ (A D κ H c B K : Real), OAI.NumberTheory.EffectiveVojta.Jacobian.Gluing.Preparation.Setup A D κ H c B K → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec27162_8072_1_2451 H B) (Nat.add ec27162_8072_1_850 ec27162_8072_1_1073) Bool.true :=
  fun (A D κ H c B K : Real) (g : OAI.NumberTheory.EffectiveVojta.Jacobian.Gluing.Preparation.Setup A D κ H c B K) ↦ ec27162_8072_1_2455 H B ec27162_8072_1_430 (ec27162_8072_1_1454 B) ec27162_8072_1_850 ec27162_8072_1_1073 (ec27162_8072_1_2517 H B (nat_lit 2921) (ec27162_8072_1_2906 H B)) (ec27162_8072_1_2458 H B (ec27162_8072_1_1410 B) ec27162_8072_1_1019 (nat_lit 160) (ec27162_8072_1_2447 H B ec27162_8072_1_187 (ec27162_8072_1_1410 B) (ec27162_8072_1_1875 H B) (ec27162_8072_1_2778 H B))) (ec27162_8072_1_3284 A D κ H c B K g)

omit g in
theorem ec27162_8072_1_3292 :
    ∀ (A D κ H c B K : Real), OAI.NumberTheory.EffectiveVojta.Jacobian.Gluing.Preparation.Setup A D κ H c B K → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec27162_8072_1_2451 H B) (Nat.mul (Nat.succ (nat_lit 255)) ec27162_8072_1_1375) Bool.true :=
  fun (A D κ H c B K : Real) (g : OAI.NumberTheory.EffectiveVojta.Jacobian.Gluing.Preparation.Setup A D κ H c B K) ↦ ec27162_8072_1_2457 H B ec27162_8072_1_1375 Bool.true (nat_lit 255) (ec27162_8072_1_3290 A D κ H c B K g)

omit g in
theorem ec27162_8072_1_3294 :
    ∀ (A D κ H c B K : Real), OAI.NumberTheory.EffectiveVojta.Jacobian.Gluing.Preparation.Setup A D κ H c B K → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec27162_8072_1_2451 H B) ec27162_8072_1_2288 Bool.true → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec27162_8072_1_2451 H B) (Nat.add ec27162_8072_1_1449 ec27162_8072_1_2288) (Bool.or Bool.true Bool.true) :=
  fun (A D κ H c B K : Real) (g : OAI.NumberTheory.EffectiveVojta.Jacobian.Gluing.Preparation.Setup A D κ H c B K) ↦ ec27162_8072_1_2460 H B ec27162_8072_1_1449 ec27162_8072_1_2288 Bool.true Bool.true (ec27162_8072_1_3292 A D κ H c B K g)

omit g in
theorem ec27162_8072_1_3408 :
    ∀ (H B : Real), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 43235552526344) ec27162_8072_1_335 (ec27162_8072_1_2431 H B)) ec27162_8072_1_276 (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.pos ec27162_8072_1_335 (nat_lit 1)) :=
  fun (H B : Real) ↦ ec27162_8072_1_2888 H B

omit g in
theorem ec27162_8072_1_3410 :
    ∀ (H B : Real), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 43235552526336) ec27162_8072_1_193 (ec27162_8072_1_1842 H B)) ec27162_8072_1_276 (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.pos ec27162_8072_1_193 (nat_lit 1)) :=
  fun (H B : Real) ↦ ec27162_8072_1_2708 H B

omit g in
theorem ec27162_8072_1_3412 :
    ∀ (H B : Real) (d : Nat) (x : Real) (t : OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 43235556982788) d), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 43235556982788) ec27162_8072_1_365 (ec27162_8072_1_2494 H B) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 43235556982788) d) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 43235556982788) d x t) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 43235556982788) ec27162_8072_1_365 (ec27162_8072_1_2494 H B)) x (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.pos ec27162_8072_1_365 d) :=
  fun (H B : Real) ↦ ec27162_8072_1_2529 H B

omit g in
theorem ec27162_8072_1_3413 :
    ∀ (H B : Real), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 11413922895607785104400) ec27162_8072_1_963 (ec27162_8072_1_2707 H B)) ec27162_8072_1_276 (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.pos ec27162_8072_1_963 (nat_lit 1)) :=
  fun (H B : Real) ↦ ec27162_8072_1_2964 H B

omit g in
theorem ec27162_8072_1_3415 :
    ∀ (H B : Real) (d : Nat) (x : Real) (t : OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 11413922895607785104400) d), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 11413922895607785104400) ec27162_8072_1_963 (ec27162_8072_1_2707 H B) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 11413922895607785104400) d) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 11413922895607785104400) d x t) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 11413922895607785104400) ec27162_8072_1_963 (ec27162_8072_1_2707 H B)) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg x) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.neg ec27162_8072_1_963 d) :=
  fun (H B : Real) ↦ ec27162_8072_1_2726 H B

omit g in
theorem ec27162_8072_1_3423 :
    ∀ (H B : Real) (d : Nat) (x : Real) (t : OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 43235556982788) d), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 43235556982788) ec27162_8072_1_365 (ec27162_8072_1_2494 H B) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 43235556982788) d) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 43235556982788) d x t) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 43235556982788) ec27162_8072_1_365 (ec27162_8072_1_2494 H B)) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg x) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.neg ec27162_8072_1_365 d) :=
  fun (H B : Real) ↦ ec27162_8072_1_2526 H B

omit g in
theorem ec27162_8072_1_3425 :
    ∀ (H B x y : Real) (k l : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec27162_8072_1_2729 H B) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg x) k → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec27162_8072_1_2729 H B) y l → @LT.lt.{0} Real Real.instLT x y → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec27162_8072_1_2729 H B) (Nat.add k l) Bool.true :=
  fun (H B : Real) ↦ ec27162_8072_1_2732 H B

omit g in
theorem ec27162_8072_1_3426 :
    ∀ (H B : Real), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 43235556982788) ec27162_8072_1_365 (ec27162_8072_1_2494 H B)) ec27162_8072_1_276 (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.pos ec27162_8072_1_365 (nat_lit 1)) :=
  fun (H B : Real) ↦ ec27162_8072_1_2897 H B

omit g in
theorem ec27162_8072_1_3427 :
    ∀ (H B : Real) (d : Nat) (x : Real) (t : OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 43235552526344) d), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 43235552526344) ec27162_8072_1_335 (ec27162_8072_1_2431 H B) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 43235552526344) d) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 43235552526344) d x t) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 43235552526344) ec27162_8072_1_335 (ec27162_8072_1_2431 H B)) x (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.pos ec27162_8072_1_335 d) :=
  fun (H B : Real) ↦ ec27162_8072_1_2479 H B

omit g in
theorem ec27162_8072_1_3428 :
    ∀ (H B : Real) (d : Nat) (x : Real) (t : OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 16) d), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 16) ec27162_8072_1_350 (ec27162_8072_1_2428 H B) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 16) d) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 16) d x t) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 16) ec27162_8072_1_350 (ec27162_8072_1_2428 H B)) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg x) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.neg ec27162_8072_1_350 d) :=
  fun (H B : Real) ↦ ec27162_8072_1_2477 H B

omit g in
theorem ec27162_8072_1_3429 :
    ∀ (H B : Real) (k : Nat) (s : Bool) (n : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec27162_8072_1_2729 H B) k s → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec27162_8072_1_2729 H B) (Nat.mul (Nat.succ n) k) s :=
  fun (H B : Real) ↦ ec27162_8072_1_2730 H B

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

@[reducible] noncomputable def ec74239_1547_1_313 :
    Nat :=
  Nat.mul (nat_lit 1048576) ec74239_1547_1_310

@[reducible] noncomputable def ec74239_1547_1_316 :
    Nat :=
  Nat.add (nat_lit 0) ec74239_1547_1_310

@[reducible] noncomputable def ec74239_1547_1_320 :
    Nat :=
  Nat.mul (nat_lit 70) ec74239_1547_1_310

@[reducible] noncomputable def ec74239_1547_1_321 :
    Nat :=
  ec74239_1547_1_303 ec74239_1547_1_14

@[reducible] noncomputable def ec74239_1547_1_332 :
    Nat :=
  ec74239_1547_1_300 ec74239_1547_1_36

@[reducible] noncomputable def ec74239_1547_1_335 :
    Nat :=
  ec74239_1547_1_303 ec74239_1547_1_36

@[reducible] noncomputable def ec74239_1547_1_338 :
    Nat :=
  Nat.mul (nat_lit 100) ec74239_1547_1_321

@[reducible] noncomputable def ec74239_1547_1_339 :
    Nat :=
  Nat.mul (Nat.succ (nat_lit 908638085315152532102618838694952959)) ec74239_1547_1_316

@[reducible] noncomputable def ec74239_1547_1_344 :
    Nat :=
  ec74239_1547_1_300 ec74239_1547_1_70

@[reducible] noncomputable def ec74239_1547_1_346 :
    Nat :=
  ec74239_1547_1_303 ec74239_1547_1_70

@[reducible] noncomputable def ec74239_1547_1_354 :
    Nat :=
  ec74239_1547_1_300 ec74239_1547_1_112

@[reducible] noncomputable def ec74239_1547_1_355 :
    Nat :=
  ec74239_1547_1_303 ec74239_1547_1_112

@[reducible] noncomputable def ec74239_1547_1_363 :
    Nat :=
  ec74239_1547_1_300 ec74239_1547_1_165

@[reducible] noncomputable def ec74239_1547_1_364 :
    Nat :=
  ec74239_1547_1_303 ec74239_1547_1_165

@[reducible] noncomputable def ec74239_1547_1_374 :
    Nat :=
  ec74239_1547_1_300 ec74239_1547_1_182

@[reducible] noncomputable def ec74239_1547_1_377 :
    Nat :=
  ec74239_1547_1_303 ec74239_1547_1_182

@[reducible] noncomputable def ec74239_1547_1_379 :
    Nat :=
  ec74239_1547_1_303 ec74239_1547_1_213

@[reducible] noncomputable def ec74239_1547_1_382 :
    Nat :=
  Nat.mul (nat_lit 65536) ec74239_1547_1_377

@[reducible] noncomputable def ec74239_1547_1_389 :
    Nat :=
  ec74239_1547_1_303 ec74239_1547_1_226

@[reducible] noncomputable def ec74239_1547_1_391 :
    Nat :=
  ec74239_1547_1_300 ec74239_1547_1_226

@[reducible] noncomputable def ec74239_1547_1_396 :
    Nat :=
  Nat.mul (nat_lit 65536) ec74239_1547_1_389

@[reducible] noncomputable def ec74239_1547_1_397 :
    Nat :=
  ec74239_1547_1_300 ec74239_1547_1_233

@[reducible] noncomputable def ec74239_1547_1_405 :
    Nat :=
  ec74239_1547_1_300 ec74239_1547_1_246

@[reducible] noncomputable def ec74239_1547_1_407 :
    Nat :=
  ec74239_1547_1_303 ec74239_1547_1_246

@[reducible] noncomputable def ec74239_1547_1_410 :
    Nat :=
  ec74239_1547_1_300 ec74239_1547_1_254

@[reducible] noncomputable def ec74239_1547_1_411 :
    Nat :=
  Nat.mul (nat_lit 200) ec74239_1547_1_405

@[reducible] noncomputable def ec74239_1547_1_414 :
    Nat :=
  Nat.mul (nat_lit 280) ec74239_1547_1_407

@[reducible] noncomputable def ec74239_1547_1_448 :
    Nat :=
  ec74239_1547_1_303 ec74239_1547_1_278

@[reducible] noncomputable def ec74239_1547_1_466 :
    Nat :=
  ec74239_1547_1_303 ec74239_1547_1_287

@[reducible] noncomputable def ec74239_1547_1_467 :
    Nat :=
  Nat.mul (nat_lit 65536) ec74239_1547_1_448

@[reducible] noncomputable def ec74239_1547_1_476 :
    Nat :=
  Nat.add ec74239_1547_1_332 ec74239_1547_1_313

@[reducible] noncomputable def ec74239_1547_1_477 :
    Nat :=
  Nat.add ec74239_1547_1_338 ec74239_1547_1_320

@[reducible] noncomputable def ec74239_1547_1_493 :
    Nat :=
  Nat.mul (Nat.succ (nat_lit 1605631)) ec74239_1547_1_477

@[reducible] noncomputable def ec74239_1547_1_498 :
    Nat :=
  Nat.add ec74239_1547_1_354 ec74239_1547_1_313

@[reducible] noncomputable def ec74239_1547_1_499 :
    Nat :=
  Nat.add ec74239_1547_1_335 ec74239_1547_1_344

@[reducible] noncomputable def ec74239_1547_1_500 :
    Nat :=
  Nat.add ec74239_1547_1_363 ec74239_1547_1_313

@[reducible] noncomputable def ec74239_1547_1_501 :
    Nat :=
  ec74239_1547_1_18 ec74239_1547_1_499

@[reducible] noncomputable def ec74239_1547_1_510 :
    Nat :=
  Nat.add ec74239_1547_1_355 ec74239_1547_1_363

@[reducible] noncomputable def ec74239_1547_1_514 :
    Nat :=
  ec74239_1547_1_7 ec74239_1547_1_510

@[reducible] noncomputable def ec74239_1547_1_517 :
    Nat :=
  Nat.add ec74239_1547_1_346 ec74239_1547_1_391

@[reducible] noncomputable def ec74239_1547_1_519 :
    Nat :=
  ec74239_1547_1_18 ec74239_1547_1_517

@[reducible] noncomputable def ec74239_1547_1_521 :
    Nat :=
  Nat.add ec74239_1547_1_379 ec74239_1547_1_374

@[reducible] noncomputable def ec74239_1547_1_533 :
    Nat :=
  Nat.mul (Nat.succ (nat_lit 49257369305087999)) ec74239_1547_1_521

@[reducible] noncomputable def ec74239_1547_1_534 :
    Nat :=
  Nat.add ec74239_1547_1_364 ec74239_1547_1_410

@[reducible] noncomputable def ec74239_1547_1_537 :
    Nat :=
  ec74239_1547_1_20 ec74239_1547_1_534

@[reducible] noncomputable def ec74239_1547_1_540 :
    Nat :=
  Nat.add ec74239_1547_1_414 ec74239_1547_1_397

@[reducible] noncomputable def ec74239_1547_1_544 :
    Nat :=
  Nat.mul (Nat.succ (nat_lit 8191999)) ec74239_1547_1_540

@[reducible] noncomputable def ec74239_1547_1_551 :
    Nat :=
  Nat.add ec74239_1547_1_466 ec74239_1547_1_411

@[reducible] noncomputable def ec74239_1547_1_555 :
    Nat :=
  ec74239_1547_1_20 ec74239_1547_1_551

@[reducible] noncomputable def ec74239_1547_1_558 :
    Nat :=
  Nat.add ec74239_1547_1_382 ec74239_1547_1_476

@[reducible] noncomputable def ec74239_1547_1_560 :
    Nat :=
  ec74239_1547_1_18 ec74239_1547_1_558

@[reducible] noncomputable def ec74239_1547_1_563 :
    Nat :=
  Nat.add ec74239_1547_1_396 ec74239_1547_1_498

@[reducible] noncomputable def ec74239_1547_1_564 :
    Nat :=
  ec74239_1547_1_7 ec74239_1547_1_563

@[reducible] noncomputable def ec74239_1547_1_567 :
    Nat :=
  Nat.add ec74239_1547_1_467 ec74239_1547_1_500

@[reducible] noncomputable def ec74239_1547_1_568 :
    Nat :=
  Nat.mul (Nat.succ (nat_lit 174)) ec74239_1547_1_567

@[reducible] noncomputable def ec74239_1547_1_576 :
    Nat :=
  Nat.add ec74239_1547_1_493 ec74239_1547_1_501

@[reducible] noncomputable def ec74239_1547_1_587 :
    Nat :=
  Nat.add ec74239_1547_1_568 ec74239_1547_1_339

@[reducible] noncomputable def ec74239_1547_1_589 :
    Nat :=
  Nat.add ec74239_1547_1_514 ec74239_1547_1_533

@[reducible] noncomputable def ec74239_1547_1_593 :
    Nat :=
  Nat.add ec74239_1547_1_519 ec74239_1547_1_544

@[reducible] noncomputable def ec74239_1547_1_598 :
    Nat :=
  Nat.add ec74239_1547_1_537 ec74239_1547_1_555

@[reducible] noncomputable def ec74239_1547_1_607 :
    Nat :=
  Nat.add ec74239_1547_1_560 ec74239_1547_1_564

@[reducible] noncomputable def ec74239_1547_1_619 :
    Nat :=
  Nat.add ec74239_1547_1_587 ec74239_1547_1_576

@[reducible] noncomputable def ec74239_1547_1_621 :
    Nat :=
  Nat.add ec74239_1547_1_589 ec74239_1547_1_593

@[reducible] noncomputable def ec74239_1547_1_666 :
    Nat :=
  Nat.add ec74239_1547_1_619 ec74239_1547_1_621

end OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport
end
end
end


