-- Prove2me | Definitions.hex_cc.hex_67.Def_OAIQ844VE316
-- name    : OAIQ844VE316
-- status  : Definition
-- author  : @dbenbenn
-- created : 2026-12-16T20:29:06.451382+00:00
-- url     : https://prove2.me/theorems/cc6728a3-28a8-5fd5-b71d-53aa8271786c
-- title:
--   Definitions bundle OAIQ844VE316 of the split of OpenAI, Vojta's conjecture and strong Bombieri-Lang
-- statement:
--   A definitions bundle of the split of OpenAI's proof of `OAI.NumberTheory.EffectiveVojta.Solvers.solve_correct`, `OAI.NumberTheory.EffectiveVojta.Solvers.prescribed_correct` and `OAI.NumberTheory.EffectiveVojta.Solvers.coverage`, carved from OpenAI's openai/math development (OpenAI, *Vojta's conjecture and strong Bombieri-Lang*, OpenAI Math Release, December 11, 2026, result family 383, [github.com/openai/math](https://github.com/openai/math) at commit 0a7d702, Apache License 2.0) and ported to Lean 4.33.1 and Mathlib 0df444a. The declarations and their proofs are OpenAI's.
--
--   **Contents.** It holds 169 declarations of OpenAI's Lean: 118 definitions and 51 theorems. The definitions and types are `OAI.NumberTheory.EffectiveVojta.Jacobian.Gluing.Augmented.ec73929_4268_1_116`, `OAI.NumberTheory.EffectiveVojta.Jacobian.Gluing.Augmented.ec73929_4268_1_86`, `OAI.NumberTheory.EffectiveVojta.Jacobian.Gluing.Augmented.ec73929_4268_1_89`, `OAI.NumberTheory.EffectiveVojta.Jacobian.Gluing.Preparation.ec27162_8072_1_1262`, `OAI.NumberTheory.EffectiveVojta.Jacobian.Gluing.Preparation.ec27162_8072_1_1288`, `OAI.NumberTheory.EffectiveVojta.Jacobian.Gluing.Preparation.ec27162_8072_1_1333`, `OAI.NumberTheory.EffectiveVojta.Jacobian.Gluing.Preparation.ec27162_8072_1_1362`, `OAI.NumberTheory.EffectiveVojta.Jacobian.Gluing.Preparation.ec27162_8072_1_1425`, `OAI.NumberTheory.EffectiveVojta.Jacobian.Gluing.Preparation.ec27162_8072_1_1481`, `OAI.NumberTheory.EffectiveVojta.Jacobian.Gluing.Preparation.ec27162_8072_1_1520`, `OAI.NumberTheory.EffectiveVojta.Jacobian.Gluing.Preparation.ec27162_8072_1_1543`, `OAI.NumberTheory.EffectiveVojta.Jacobian.Gluing.Preparation.ec27162_8072_1_1553`, `OAI.NumberTheory.EffectiveVojta.Jacobian.Gluing.Preparation.ec27162_8072_1_1566`, `OAI.NumberTheory.EffectiveVojta.Jacobian.Gluing.Preparation.ec27162_8072_1_1567`, `OAI.NumberTheory.EffectiveVojta.Jacobian.Gluing.Preparation.ec27162_8072_1_1606`, `OAI.NumberTheory.EffectiveVojta.Jacobian.Gluing.Preparation.ec27162_8072_1_1614`, `OAI.NumberTheory.EffectiveVojta.Jacobian.Gluing.Preparation.ec27162_8072_1_1620`, `OAI.NumberTheory.EffectiveVojta.Jacobian.Gluing.Preparation.ec27162_8072_1_1622`, `OAI.NumberTheory.EffectiveVojta.Jacobian.Gluing.Preparation.ec27162_8072_1_1642`, `OAI.NumberTheory.EffectiveVojta.Jacobian.Gluing.Preparation.ec27162_8072_1_1646`, `OAI.NumberTheory.EffectiveVojta.Jacobian.Gluing.Preparation.ec27162_8072_1_1660`, `OAI.NumberTheory.EffectiveVojta.Jacobian.Gluing.Preparation.ec27162_8072_1_1673`, `OAI.NumberTheory.EffectiveVojta.Jacobian.Gluing.Preparation.ec27162_8072_1_1677`, `OAI.NumberTheory.EffectiveVojta.Jacobian.Gluing.Preparation.ec27162_8072_1_1687`, `OAI.NumberTheory.EffectiveVojta.Jacobian.Gluing.Preparation.ec27162_8072_1_1702`, `OAI.NumberTheory.EffectiveVojta.Jacobian.Gluing.Preparation.ec27162_8072_1_1712`, `OAI.NumberTheory.EffectiveVojta.Jacobian.Gluing.Preparation.ec27162_8072_1_1719`, `OAI.NumberTheory.EffectiveVojta.Jacobian.Gluing.Preparation.ec27162_8072_1_1742`, `OAI.NumberTheory.EffectiveVojta.Jacobian.Gluing.Preparation.ec27162_8072_1_1743`, `OAI.NumberTheory.EffectiveVojta.Jacobian.Gluing.Preparation.ec27162_8072_1_1770`, `OAI.NumberTheory.EffectiveVojta.Jacobian.Gluing.Preparation.ec27162_8072_1_1771`, `OAI.NumberTheory.EffectiveVojta.Jacobian.Gluing.Preparation.ec27162_8072_1_1776`, `OAI.NumberTheory.EffectiveVojta.Jacobian.Gluing.Preparation.ec27162_8072_1_1783`, `OAI.NumberTheory.EffectiveVojta.Jacobian.Gluing.Preparation.ec27162_8072_1_1788`, `OAI.NumberTheory.EffectiveVojta.Jacobian.Gluing.Preparation.ec27162_8072_1_1817`, `OAI.NumberTheory.EffectiveVojta.Jacobian.Gluing.Preparation.ec27162_8072_1_1831`, `OAI.NumberTheory.EffectiveVojta.Jacobian.Gluing.Preparation.ec27162_8072_1_1848`, `OAI.NumberTheory.EffectiveVojta.Jacobian.Gluing.Preparation.ec27162_8072_1_1851`, `OAI.NumberTheory.EffectiveVojta.Jacobian.Gluing.Preparation.ec27162_8072_1_1872`, `OAI.NumberTheory.EffectiveVojta.Jacobian.Gluing.Preparation.ec27162_8072_1_1879` and 78 more.
--
--   **Sources.** They come from these modules of lean/OAI/NumberTheory, in whole or in part: [`EffectiveVojta_Jacobian_GluingCorrection`](https://github.com/openai/math/blob/0a7d702ba75db81ba09de7600adeefcd637588c1/lean/OAI/NumberTheory/EffectiveVojta/Jacobian/GluingCorrection.lean), [`EffectiveVojta_Jacobian_ShortRows`](https://github.com/openai/math/blob/0a7d702ba75db81ba09de7600adeefcd637588c1/lean/OAI/NumberTheory/EffectiveVojta/Jacobian/ShortRows.lean), [`EffectiveVojta_Obstruction_TransportParameters`](https://github.com/openai/math/blob/0a7d702ba75db81ba09de7600adeefcd637588c1/lean/OAI/NumberTheory/EffectiveVojta/Obstruction/TransportParameters.lean).
--
--   **Imports.** It imports the bundles `OAIQ844VE300`, `OAIQ844VE301`, `OAIQ844VE302` and `OAIQ844VE305` of this split.
--
--   **Imported by** (directly, in this split): the bundles `OAIQ844VE334`, `OAIQ844VE335`, `OAIQ844VE336`, `OAIQ844VE338`, `OAIQ844VE339`, `OAIQ844VE340`, `OAIQ844VE341` and `OAIQ844VE342`.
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
import Definitions.hex_e0.hex_42.Def_OAIQ844VE300
import Definitions.hex_76.hex_d2.Def_OAIQ844VE301
import Definitions.hex_3c.hex_9b.Def_OAIQ844VE302
import Definitions.hex_0b.hex_e5.Def_OAIQ844VE305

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
@[reducible] noncomputable def ec73929_4268_1_86 :
    Real → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 48848) ec73929_4268_1_82 → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 48848) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 48848) ec73929_4268_1_82) :=
  @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 48848) ec73929_4268_1_82

omit hf g [Fact p.Prime] in
@[reducible] noncomputable def ec73929_4268_1_89 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 48848) ec73929_4268_1_82

omit hf g [Fact p.Prime] in
@[reducible] noncomputable def ec73929_4268_1_116 :
    Nat :=
  ec73929_4268_1_70 ec73929_4268_1_56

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
@[reducible] noncomputable def ec27162_8072_1_371 :
    Nat → Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.neg ec27162_8072_1_301

omit g in
@[reducible] noncomputable def ec27162_8072_1_603 :
    Nat :=
  ec27162_8072_1_371 ec27162_8072_1_30

omit g in
@[reducible] noncomputable def ec27162_8072_1_1262 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 4255844) ec27162_8072_1_1202

omit g in
@[reducible] noncomputable def ec27162_8072_1_1288 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 4255844) ec27162_8072_1_1262

omit g in
@[reducible] noncomputable def ec27162_8072_1_1333 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 4255844) ec27162_8072_1_1288

omit g in
@[reducible] noncomputable def ec27162_8072_1_1362 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 4255844) ec27162_8072_1_1333

omit g in
@[reducible] noncomputable def ec27162_8072_1_1425 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 4255844) ec27162_8072_1_1362

omit g in
@[reducible] noncomputable def ec27162_8072_1_1481 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 4255844) ec27162_8072_1_1425

omit g in
@[reducible] noncomputable def ec27162_8072_1_1520 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 4255844) ec27162_8072_1_1481

omit g in
@[reducible] noncomputable def ec27162_8072_1_1543 :
    Nat → Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.pos ec27162_8072_1_1520

omit g in
@[reducible] noncomputable def ec27162_8072_1_1553 :
    Nat → Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.neg ec27162_8072_1_1520

omit g in
@[reducible] noncomputable def ec27162_8072_1_1566 :
    Nat :=
  ec27162_8072_1_1543 (nat_lit 1)

omit g in
@[reducible] noncomputable def ec27162_8072_1_1567 :
    Nat :=
  ec27162_8072_1_1553 (nat_lit 1)

omit g in
@[reducible] noncomputable def ec27162_8072_1_1606 :
    Nat :=
  ec27162_8072_1_1543 ec27162_8072_1_5

omit g in
@[reducible] noncomputable def ec27162_8072_1_1614 :
    Nat :=
  Nat.mul (nat_lit 69) ec27162_8072_1_1567

omit g in
@[reducible] noncomputable def ec27162_8072_1_1620 :
    Nat :=
  ec27162_8072_1_1553 ec27162_8072_1_5

omit g in
@[reducible] noncomputable def ec27162_8072_1_1622 :
    Nat :=
  Nat.add (nat_lit 0) ec27162_8072_1_1566

omit g in
@[reducible] noncomputable def ec27162_8072_1_1642 :
    Nat :=
  ec27162_8072_1_1553 ec27162_8072_1_216

omit g in
@[reducible] noncomputable def ec27162_8072_1_1646 :
    Nat :=
  ec27162_8072_1_1543 ec27162_8072_1_216

omit g in
@[reducible] noncomputable def ec27162_8072_1_1660 :
    Nat :=
  Nat.mul (Nat.succ (nat_lit 246260)) ec27162_8072_1_1622

omit g in
theorem ec27162_8072_1_1663 :
    ∀ (d : Nat) (x : Real) (t : OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 680) d), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 680) ec27162_8072_1_220 ec27162_8072_1_1516 (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 680) d) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 680) d x t) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 680) ec27162_8072_1_220 ec27162_8072_1_1516) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg x) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.neg ec27162_8072_1_220 d) :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.atomM (nat_lit 680) ec27162_8072_1_220 ec27162_8072_1_1516

omit g in
theorem ec27162_8072_1_1670 :
    ∀ (x : Real) (k n : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word ec27162_8072_1_1657 x k → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word ec27162_8072_1_1657 (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale n x) (Nat.mul n k) :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.scaleP ec27162_8072_1_1657

omit g in
@[reducible] noncomputable def ec27162_8072_1_1673 :
    Nat :=
  ec27162_8072_1_1553 ec27162_8072_1_294

omit g in
@[reducible] noncomputable def ec27162_8072_1_1677 :
    Nat :=
  Nat.add (nat_lit 0) ec27162_8072_1_1646

omit g in
theorem ec27162_8072_1_1686 :
    ∀ (x : Real) (k n : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word ec27162_8072_1_1657 (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg x) k → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word ec27162_8072_1_1657 (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale n x)) (Nat.mul n k) :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.scaleM ec27162_8072_1_1657

omit g in
@[reducible] noncomputable def ec27162_8072_1_1687 :
    Nat :=
  ec27162_8072_1_1543 ec27162_8072_1_294

omit g in
@[reducible] noncomputable def ec27162_8072_1_1702 :
    Nat :=
  ec27162_8072_1_1543 ec27162_8072_1_470

omit g in
@[reducible] noncomputable def ec27162_8072_1_1712 :
    Nat :=
  ec27162_8072_1_1553 ec27162_8072_1_470

omit g in
@[reducible] noncomputable def ec27162_8072_1_1719 :
    Nat :=
  ec27162_8072_1_100 ec27162_8072_1_1677

omit g in
theorem ec27162_8072_1_1732 :
    ∀ (B : Real) (d : Nat) (x : Real) (t : OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 404) d), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 404) ec27162_8072_1_234 (ec27162_8072_1_1630 B) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 404) d) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 404) d x t) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 404) ec27162_8072_1_234 (ec27162_8072_1_1630 B)) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg x) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.neg ec27162_8072_1_234 d) :=
  fun (B : Real) ↦ ec27162_8072_1_324 (ec27162_8072_1_1630 B)

omit g in
theorem ec27162_8072_1_1734 :
    ∀ (B : Real) (d : Nat) (x : Real) (t : OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 404) d), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 404) ec27162_8072_1_234 (ec27162_8072_1_1630 B) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 404) d) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 404) d x t) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 404) ec27162_8072_1_234 (ec27162_8072_1_1630 B)) x (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.pos ec27162_8072_1_234 d) :=
  fun (B : Real) ↦ ec27162_8072_1_288 (ec27162_8072_1_1630 B)

omit g in
@[reducible] noncomputable def ec27162_8072_1_1742 :
    Nat :=
  ec27162_8072_1_1543 ec27162_8072_1_610

omit g in
@[reducible] noncomputable def ec27162_8072_1_1743 :
    Nat :=
  ec27162_8072_1_1553 ec27162_8072_1_610

omit g in
@[reducible] noncomputable def ec27162_8072_1_1770 :
    Nat :=
  Nat.mul (nat_lit 100) ec27162_8072_1_1742

omit g in
@[reducible] noncomputable def ec27162_8072_1_1771 :
    Nat :=
  Nat.mul (nat_lit 2) ec27162_8072_1_1742

omit g in
@[reducible] noncomputable def ec27162_8072_1_1776 :
    Nat :=
  ec27162_8072_1_1553 ec27162_8072_1_821

omit g in
@[reducible] noncomputable def ec27162_8072_1_1783 :
    Nat :=
  Nat.mul (nat_lit 594) ec27162_8072_1_1743

omit g in
@[reducible] noncomputable def ec27162_8072_1_1788 :
    Nat :=
  ec27162_8072_1_1543 ec27162_8072_1_821

omit g in
@[reducible] noncomputable def ec27162_8072_1_1817 :
    Nat :=
  ec27162_8072_1_1543 ec27162_8072_1_980

omit g in
@[reducible] noncomputable def ec27162_8072_1_1831 :
    Nat :=
  ec27162_8072_1_1553 ec27162_8072_1_980

omit g in
@[reducible] noncomputable def ec27162_8072_1_1848 :
    Nat :=
  Nat.mul (nat_lit 10) ec27162_8072_1_1831

omit g in
@[reducible] noncomputable def ec27162_8072_1_1851 :
    Nat :=
  Nat.mul (nat_lit 1) ec27162_8072_1_1817

omit g in
@[reducible] noncomputable def ec27162_8072_1_1872 :
    Nat :=
  ec27162_8072_1_1543 ec27162_8072_1_1065

omit g in
@[reducible] noncomputable def ec27162_8072_1_1879 :
    Nat :=
  ec27162_8072_1_1553 ec27162_8072_1_1065

omit g in
@[reducible] noncomputable def ec27162_8072_1_1907 :
    Nat :=
  Nat.mul (nat_lit 10) ec27162_8072_1_1879

omit g in
@[reducible] noncomputable def ec27162_8072_1_1911 :
    Nat :=
  ec27162_8072_1_1553 ec27162_8072_1_1126

omit g in
@[reducible] noncomputable def ec27162_8072_1_1918 :
    Nat :=
  Nat.mul (nat_lit 256) ec27162_8072_1_1872

omit g in
@[reducible] noncomputable def ec27162_8072_1_1933 :
    Nat :=
  ec27162_8072_1_1543 ec27162_8072_1_1126

omit g in
theorem ec27162_8072_1_1938 :
    ∀ (x : Real) (k n : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word ec27162_8072_1_1931 x k → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word ec27162_8072_1_1931 (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale n x) (Nat.mul n k) :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.scaleP ec27162_8072_1_1931

omit g in
theorem ec27162_8072_1_1958 :
    ∀ (d : Nat) (x : Real) (t : OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 40000000004) d), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 40000000004) ec27162_8072_1_232 ec27162_8072_1_1800 (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 40000000004) d) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 40000000004) d x t) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 40000000004) ec27162_8072_1_232 ec27162_8072_1_1800) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg x) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.neg ec27162_8072_1_232 d) :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.atomM (nat_lit 40000000004) ec27162_8072_1_232 ec27162_8072_1_1800

omit g in
@[reducible] noncomputable def ec27162_8072_1_1964 :
    Nat :=
  ec27162_8072_1_1543 ec27162_8072_1_1173

omit g in
@[reducible] noncomputable def ec27162_8072_1_1968 :
    Nat :=
  ec27162_8072_1_1553 ec27162_8072_1_1173

omit g in
theorem ec27162_8072_1_1979 :
    ∀ (H B : Real) (d : Nat) (x : Real) (t : OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 1962504) d), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 1962504) ec27162_8072_1_471 (ec27162_8072_1_1755 H B) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 1962504) d) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 1962504) d x t) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 1962504) ec27162_8072_1_471 (ec27162_8072_1_1755 H B)) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg x) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.neg ec27162_8072_1_471 d) :=
  fun (H B : Real) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.atomM (nat_lit 1962504) ec27162_8072_1_471 (ec27162_8072_1_1755 H B)

omit g in
theorem ec27162_8072_1_1984 :
    ∀ (H B : Real) (d : Nat) (x : Real) (t : OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 1962504) d), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 1962504) ec27162_8072_1_471 (ec27162_8072_1_1755 H B) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 1962504) d) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 1962504) d x t) → @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 1962504) ec27162_8072_1_471 (ec27162_8072_1_1755 H B) d t :=
  fun (H B : Real) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.tail (nat_lit 1962504) ec27162_8072_1_471 (ec27162_8072_1_1755 H B)

omit g in
theorem ec27162_8072_1_1985 :
    ∀ (H B : Real), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 1962504) ec27162_8072_1_471 (ec27162_8072_1_1755 H B) ec27162_8072_1_471 (ec27162_8072_1_1755 H B) :=
  fun (H B : Real) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.full (nat_lit 1962504) ec27162_8072_1_471 (ec27162_8072_1_1755 H B)

omit g in
theorem ec27162_8072_1_1992 :
    ∀ (H B x y : Real) (k l : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec27162_8072_1_1978 H B) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg x) k → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec27162_8072_1_1978 H B) y l → @LT.lt.{0} Real Real.instLT x y → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec27162_8072_1_1978 H B) (Nat.add k l) Bool.true :=
  fun (H B : Real) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.ofLT (ec27162_8072_1_1978 H B)

omit g in
theorem ec27162_8072_1_1998 :
    ∀ (H B x : Real) (k n : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec27162_8072_1_1978 H B) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg x) k → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec27162_8072_1_1978 H B) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale n x)) (Nat.mul n k) :=
  fun (H B : Real) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.scaleM (ec27162_8072_1_1978 H B)

omit g in
@[reducible] noncomputable def ec27162_8072_1_1999 :
    Nat :=
  ec27162_8072_1_1543 ec27162_8072_1_1202

omit g in
theorem ec27162_8072_1_2004 :
    ∀ (H B : Real) (k l : Nat) (s t : Bool), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec27162_8072_1_1978 H B) k s → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec27162_8072_1_1978 H B) l t → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec27162_8072_1_1978 H B) (Nat.add k l) (Bool.or s t) :=
  fun (H B : Real) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.sum (ec27162_8072_1_1978 H B)

omit g in
@[reducible] noncomputable def ec27162_8072_1_2007 :
    Nat :=
  ec27162_8072_1_1553 ec27162_8072_1_1202

omit g in
theorem ec27162_8072_1_2017 :
    ∀ (B : Real), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 40000000044) ec27162_8072_1_322 (ec27162_8072_1_1843 B) ec27162_8072_1_322 (ec27162_8072_1_1843 B) :=
  fun (B : Real) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.full (nat_lit 40000000044) ec27162_8072_1_322 (ec27162_8072_1_1843 B)

omit g in
@[reducible] noncomputable def ec27162_8072_1_2021 :
    Nat :=
  ec27162_8072_1_1543 ec27162_8072_1_1262

omit g in
theorem ec27162_8072_1_2022 :
    ∀ (B : Real) (d : Nat) (x : Real) (t : OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 40000000044) d), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 40000000044) ec27162_8072_1_322 (ec27162_8072_1_1843 B) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 40000000044) d) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 40000000044) d x t) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 40000000044) ec27162_8072_1_322 (ec27162_8072_1_1843 B)) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg x) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.neg ec27162_8072_1_322 d) :=
  fun (B : Real) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.atomM (nat_lit 40000000044) ec27162_8072_1_322 (ec27162_8072_1_1843 B)

omit g in
theorem ec27162_8072_1_2028 :
    ∀ (B : Real) (d : Nat) (x : Real) (t : OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 40000000044) d), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 40000000044) ec27162_8072_1_322 (ec27162_8072_1_1843 B) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 40000000044) d) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 40000000044) d x t) → @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 40000000044) ec27162_8072_1_322 (ec27162_8072_1_1843 B) d t :=
  fun (B : Real) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.tail (nat_lit 40000000044) ec27162_8072_1_322 (ec27162_8072_1_1843 B)

omit g in
theorem ec27162_8072_1_2029 :
    ∀ (B : Real) (d : Nat) (x : Real) (t : OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 40000000044) d), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 40000000044) ec27162_8072_1_322 (ec27162_8072_1_1843 B) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 40000000044) d) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 40000000044) d x t) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 40000000044) ec27162_8072_1_322 (ec27162_8072_1_1843 B)) x (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.pos ec27162_8072_1_322 d) :=
  fun (B : Real) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.atomP (nat_lit 40000000044) ec27162_8072_1_322 (ec27162_8072_1_1843 B)

omit g in
theorem ec27162_8072_1_2037 :
    ∀ (B x : Real) (k n : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec27162_8072_1_2019 B) x k → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec27162_8072_1_2019 B) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale n x) (Nat.mul n k) :=
  fun (B : Real) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.scaleP (ec27162_8072_1_2019 B)

omit g in
@[reducible] noncomputable def ec27162_8072_1_2039 :
    Nat :=
  ec27162_8072_1_1553 ec27162_8072_1_1288

omit g in
@[reducible] noncomputable def ec27162_8072_1_2041 :
    Nat :=
  ec27162_8072_1_1543 ec27162_8072_1_1288

omit g in
@[reducible] noncomputable def ec27162_8072_1_2073 :
    Nat :=
  ec27162_8072_1_1543 ec27162_8072_1_1333

omit g in
@[reducible] noncomputable def ec27162_8072_1_2083 :
    Nat :=
  ec27162_8072_1_1553 ec27162_8072_1_1333

omit g in
@[reducible] noncomputable def ec27162_8072_1_2092 :
    Nat :=
  ec27162_8072_1_1553 ec27162_8072_1_1362

omit g in
@[reducible] noncomputable def ec27162_8072_1_2093 :
    Nat :=
  ec27162_8072_1_1543 ec27162_8072_1_1362

omit g in
@[reducible] noncomputable def ec27162_8072_1_2103 :
    Nat :=
  ec27162_8072_1_1543 ec27162_8072_1_1425

omit g in
@[reducible] noncomputable def ec27162_8072_1_2110 :
    Nat :=
  ec27162_8072_1_1553 ec27162_8072_1_1425

omit g in
@[reducible] noncomputable def ec27162_8072_1_2124 :
    Nat :=
  ec27162_8072_1_1543 ec27162_8072_1_1481

omit g in
@[reducible] noncomputable def ec27162_8072_1_2126 :
    Nat :=
  ec27162_8072_1_1553 ec27162_8072_1_1481

omit g in
theorem ec27162_8072_1_2156 :
    ∀ (H : Real), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 335240) ec27162_8072_1_491 (ec27162_8072_1_2031 H) ec27162_8072_1_491 (ec27162_8072_1_2031 H) :=
  fun (H : Real) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.full (nat_lit 335240) ec27162_8072_1_491 (ec27162_8072_1_2031 H)

omit g in
theorem ec27162_8072_1_2164 :
    ∀ (H : Real) (d : Nat) (x : Real) (t : OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 335240) d), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 335240) ec27162_8072_1_491 (ec27162_8072_1_2031 H) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 335240) d) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 335240) d x t) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 335240) ec27162_8072_1_491 (ec27162_8072_1_2031 H)) x (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.pos ec27162_8072_1_491 d) :=
  fun (H : Real) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.atomP (nat_lit 335240) ec27162_8072_1_491 (ec27162_8072_1_2031 H)

omit g in
theorem ec27162_8072_1_2166 :
    ∀ (H : Real) (d : Nat) (x : Real) (t : OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 335240) d), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 335240) ec27162_8072_1_491 (ec27162_8072_1_2031 H) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 335240) d) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 335240) d x t) → @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 335240) ec27162_8072_1_491 (ec27162_8072_1_2031 H) d t :=
  fun (H : Real) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.tail (nat_lit 335240) ec27162_8072_1_491 (ec27162_8072_1_2031 H)

omit g in
theorem ec27162_8072_1_2171 :
    ∀ (H : Real) (d : Nat) (x : Real) (t : OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 335240) d), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 335240) ec27162_8072_1_491 (ec27162_8072_1_2031 H) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 335240) d) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 335240) d x t) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 335240) ec27162_8072_1_491 (ec27162_8072_1_2031 H)) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg x) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.neg ec27162_8072_1_491 d) :=
  fun (H : Real) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.atomM (nat_lit 335240) ec27162_8072_1_491 (ec27162_8072_1_2031 H)

omit g in
theorem ec27162_8072_1_2177 :
    ∀ (H : Real) (k : Nat) (s : Bool) (n : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec27162_8072_1_2160 H) k s → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec27162_8072_1_2160 H) (Nat.mul (Nat.succ n) k) s :=
  fun (H : Real) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.mul (ec27162_8072_1_2160 H)

omit g in
theorem ec27162_8072_1_2178 :
    ∀ (H : Real) (k l : Nat) (s t : Bool), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec27162_8072_1_2160 H) k s → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec27162_8072_1_2160 H) l t → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec27162_8072_1_2160 H) (Nat.add k l) (Bool.or s t) :=
  fun (H : Real) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.sum (ec27162_8072_1_2160 H)

omit g in
theorem ec27162_8072_1_2180 :
    ∀ (H x y : Real) (k l : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec27162_8072_1_2160 H) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg x) k → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec27162_8072_1_2160 H) y l → @LT.lt.{0} Real Real.instLT x y → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec27162_8072_1_2160 H) (Nat.add k l) Bool.true :=
  fun (H : Real) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.ofLT (ec27162_8072_1_2160 H)

omit g in
theorem ec27162_8072_1_2181 :
    ∀ (H x : Real) (k n : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec27162_8072_1_2160 H) x k → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec27162_8072_1_2160 H) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale n x) (Nat.mul n k) :=
  fun (H : Real) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.scaleP (ec27162_8072_1_2160 H)

omit g in
theorem ec27162_8072_1_2182 :
    ∀ (H x : Real) (k n : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec27162_8072_1_2160 H) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg x) k → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec27162_8072_1_2160 H) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale n x)) (Nat.mul n k) :=
  fun (H : Real) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.scaleM (ec27162_8072_1_2160 H)

omit g in
theorem ec27162_8072_1_2188 :
    ∀ (H B : Real) (n : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec27162_8072_1_1978 H B) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg ec27162_8072_1_276) ec27162_8072_1_639 → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec27162_8072_1_1978 H B) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale n ec27162_8072_1_276)) (Nat.mul n ec27162_8072_1_639) :=
  fun (H B : Real) ↦ ec27162_8072_1_1998 H B ec27162_8072_1_276 ec27162_8072_1_639

omit g in
@[reducible] noncomputable def ec27162_8072_1_2209 :
    Nat :=
  Nat.add ec27162_8072_1_1332 ec27162_8072_1_1767

omit g in
@[reducible] noncomputable def ec27162_8072_1_2212 :
    Nat :=
  Nat.add ec27162_8072_1_1359 ec27162_8072_1_1764

omit g in
@[reducible] noncomputable def ec27162_8072_1_2218 :
    Nat :=
  Nat.add ec27162_8072_1_1348 ec27162_8072_1_1760

omit g in
@[reducible] noncomputable def ec27162_8072_1_2235 :
    Nat :=
  Nat.add ec27162_8072_1_1396 ec27162_8072_1_1766

omit g in
theorem ec27162_8072_1_2243 :
    ∀ (H B : Real), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 22356520) ec27162_8072_1_452 (ec27162_8072_1_2115 H B) ec27162_8072_1_452 (ec27162_8072_1_2115 H B) :=
  fun (H B : Real) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.full (nat_lit 22356520) ec27162_8072_1_452 (ec27162_8072_1_2115 H B)

omit g in
theorem ec27162_8072_1_2245 :
    ∀ (H B : Real) (d : Nat) (x : Real) (t : OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 22356520) d), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 22356520) ec27162_8072_1_452 (ec27162_8072_1_2115 H B) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 22356520) d) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 22356520) d x t) → @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 22356520) ec27162_8072_1_452 (ec27162_8072_1_2115 H B) d t :=
  fun (H B : Real) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.tail (nat_lit 22356520) ec27162_8072_1_452 (ec27162_8072_1_2115 H B)

omit g in
@[reducible] noncomputable def ec27162_8072_1_2280 :
    Nat :=
  Nat.add ec27162_8072_1_1451 ec27162_8072_1_1793

omit g in
@[reducible] noncomputable def ec27162_8072_1_2292 :
    Nat :=
  Nat.add ec27162_8072_1_1446 ec27162_8072_1_1807

omit g in
@[reducible] noncomputable def ec27162_8072_1_2315 :
    Nat :=
  Nat.add ec27162_8072_1_1614 ec27162_8072_1_1770

omit g in
@[reducible] noncomputable def ec27162_8072_1_2321 :
    Nat :=
  Nat.add ec27162_8072_1_1642 ec27162_8072_1_1788

omit g in
@[reducible] noncomputable def ec27162_8072_1_2324 :
    Nat :=
  Nat.mul (Nat.succ (nat_lit 3568)) ec27162_8072_1_2315

omit g in
@[reducible] noncomputable def ec27162_8072_1_2327 :
    Nat :=
  Nat.add ec27162_8072_1_1673 ec27162_8072_1_1776

omit g in
@[reducible] noncomputable def ec27162_8072_1_2334 :
    Nat :=
  ec27162_8072_1_100 ec27162_8072_1_2321

omit g in
@[reducible] noncomputable def ec27162_8072_1_2344 :
    Nat :=
  ec27162_8072_1_100 ec27162_8072_1_2327

omit g in
theorem ec27162_8072_1_2346 :
    ∀ (H K : Real), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 45035996273705080) ec27162_8072_1_501 (ec27162_8072_1_2305 H K) ec27162_8072_1_501 (ec27162_8072_1_2305 H K) :=
  fun (H K : Real) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.full (nat_lit 45035996273705080) ec27162_8072_1_501 (ec27162_8072_1_2305 H K)

omit g in
theorem ec27162_8072_1_2347 :
    ∀ (H K : Real), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 18114680) ec27162_8072_1_466 (ec27162_8072_1_2307 H K) ec27162_8072_1_466 (ec27162_8072_1_2307 H K) :=
  fun (H K : Real) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.full (nat_lit 18114680) ec27162_8072_1_466 (ec27162_8072_1_2307 H K)

omit g in
theorem ec27162_8072_1_2356 :
    ∀ (H K : Real) (d : Nat) (x : Real) (t : OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 45035996273705080) d), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 45035996273705080) ec27162_8072_1_501 (ec27162_8072_1_2305 H K) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 45035996273705080) d) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 45035996273705080) d x t) → @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 45035996273705080) ec27162_8072_1_501 (ec27162_8072_1_2305 H K) d t :=
  fun (H K : Real) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.tail (nat_lit 45035996273705080) ec27162_8072_1_501 (ec27162_8072_1_2305 H K)

omit g in
theorem ec27162_8072_1_2360 :
    ∀ (H K : Real) (d : Nat) (x : Real) (t : OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 18114680) d), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 18114680) ec27162_8072_1_466 (ec27162_8072_1_2307 H K) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 18114680) d) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 18114680) d x t) → @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 18114680) ec27162_8072_1_466 (ec27162_8072_1_2307 H K) d t :=
  fun (H K : Real) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.tail (nat_lit 18114680) ec27162_8072_1_466 (ec27162_8072_1_2307 H K)

omit g in
@[reducible] noncomputable def ec27162_8072_1_2376 :
    Nat :=
  Nat.add ec27162_8072_1_1743 ec27162_8072_1_1817

omit g in
@[reducible] noncomputable def ec27162_8072_1_2383 :
    Nat :=
  Nat.add ec27162_8072_1_1911 ec27162_8072_1_1702

omit g in
@[reducible] noncomputable def ec27162_8072_1_2386 :
    Nat :=
  Nat.mul (Nat.succ (nat_lit 115199)) ec27162_8072_1_2376

omit g in
@[reducible] noncomputable def ec27162_8072_1_2399 :
    Nat :=
  ec27162_8072_1_100 ec27162_8072_1_2383

omit g in
@[reducible] noncomputable def ec27162_8072_1_2410 :
    Nat :=
  Nat.add ec27162_8072_1_1783 ec27162_8072_1_1918

omit g in
@[reducible] noncomputable def ec27162_8072_1_2419 :
    Nat :=
  Nat.add ec27162_8072_1_1851 ec27162_8072_1_1872

omit g in
@[reducible] noncomputable def ec27162_8072_1_2432 :
    Nat :=
  Nat.mul (Nat.succ (nat_lit 449)) ec27162_8072_1_2410

omit g in
@[reducible] noncomputable def ec27162_8072_1_2435 :
    Nat :=
  Nat.add ec27162_8072_1_1712 ec27162_8072_1_2039

omit g in
@[reducible] noncomputable def ec27162_8072_1_2448 :
    Nat :=
  Nat.add ec27162_8072_1_2103 ec27162_8072_1_1687

omit g in
@[reducible] noncomputable def ec27162_8072_1_2461 :
    Nat :=
  Nat.add ec27162_8072_1_2007 ec27162_8072_1_1933

omit g in
@[reducible] noncomputable def ec27162_8072_1_2486 :
    Nat :=
  ec27162_8072_1_100 ec27162_8072_1_2461

omit g in
@[reducible] noncomputable def ec27162_8072_1_2490 :
    Nat :=
  Nat.add ec27162_8072_1_1848 ec27162_8072_1_2092

omit g in
@[reducible] noncomputable def ec27162_8072_1_2495 :
    Nat :=
  Nat.add ec27162_8072_1_1968 ec27162_8072_1_2073

omit g in
@[reducible] noncomputable def ec27162_8072_1_2499 :
    Nat :=
  Nat.add ec27162_8072_1_1907 ec27162_8072_1_2093

omit g in
@[reducible] noncomputable def ec27162_8072_1_2506 :
    Nat :=
  ec27162_8072_1_100 ec27162_8072_1_2499

omit g in
@[reducible] noncomputable def ec27162_8072_1_2509 :
    Nat :=
  ec27162_8072_1_100 ec27162_8072_1_2495

omit g in
@[reducible] noncomputable def ec27162_8072_1_2540 :
    Nat :=
  Nat.add ec27162_8072_1_2083 ec27162_8072_1_2110

omit g in
@[reducible] noncomputable def ec27162_8072_1_2542 :
    Nat :=
  Nat.add ec27162_8072_1_2124 ec27162_8072_1_2041

omit g in
@[reducible] noncomputable def ec27162_8072_1_2550 :
    Nat :=
  ec27162_8072_1_100 ec27162_8072_1_2542

omit g in
@[reducible] noncomputable def ec27162_8072_1_2555 :
    Nat :=
  Nat.add ec27162_8072_1_1719 ec27162_8072_1_2324

omit g in
@[reducible] noncomputable def ec27162_8072_1_2577 :
    Nat :=
  Nat.add ec27162_8072_1_2399 ec27162_8072_1_1660

omit g in
@[reducible] noncomputable def ec27162_8072_1_2585 :
    Nat :=
  Nat.add ec27162_8072_1_1620 ec27162_8072_1_2448

omit g in
@[reducible] noncomputable def ec27162_8072_1_2596 :
    Nat :=
  ec27162_8072_1_100 ec27162_8072_1_2585

omit g in
theorem ec27162_8072_1_2604 :
    ∀ (H B : Real), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 1962504) ec27162_8072_1_471 (ec27162_8072_1_1755 H B) ec27162_8072_1_360 (ec27162_8072_1_1522 H B) :=
  fun (H B : Real) ↦ ec27162_8072_1_1984 H B ec27162_8072_1_360 (ec27162_8072_1_109 B) (ec27162_8072_1_1522 H B) (ec27162_8072_1_1985 H B)

omit g in
@[reducible] noncomputable def ec27162_8072_1_2621 :
    Nat :=
  Nat.add ec27162_8072_1_2435 ec27162_8072_1_1964

omit g in
@[reducible] noncomputable def ec27162_8072_1_2630 :
    Nat :=
  ec27162_8072_1_100 ec27162_8072_1_2621

omit g in
theorem ec27162_8072_1_2633 :
    ∀ (B : Real), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 40000000044) ec27162_8072_1_322 (ec27162_8072_1_1843 B) ec27162_8072_1_182 (ec27162_8072_1_1062 B) :=
  fun (B : Real) ↦ ec27162_8072_1_2028 B ec27162_8072_1_182 (ec27162_8072_1_1349 B) (ec27162_8072_1_1062 B) (ec27162_8072_1_2017 B)

omit g in
@[reducible] noncomputable def ec27162_8072_1_2642 :
    Nat :=
  Nat.add ec27162_8072_1_2126 ec27162_8072_1_2419

omit g in
@[reducible] noncomputable def ec27162_8072_1_2648 :
    Nat :=
  Nat.add ec27162_8072_1_2490 ec27162_8072_1_1999

omit g in
@[reducible] noncomputable def ec27162_8072_1_2650 :
    Nat :=
  ec27162_8072_1_100 ec27162_8072_1_2642

omit g in
@[reducible] noncomputable def ec27162_8072_1_2652 :
    Nat :=
  ec27162_8072_1_100 ec27162_8072_1_2648

omit g in
@[reducible] noncomputable def ec27162_8072_1_2661 :
    Nat :=
  Nat.add ec27162_8072_1_2540 ec27162_8072_1_2021

omit g in
@[reducible] noncomputable def ec27162_8072_1_2668 :
    Nat :=
  ec27162_8072_1_100 ec27162_8072_1_2661

omit g in
@[reducible] noncomputable def ec27162_8072_1_2670 :
    Nat :=
  Nat.add ec27162_8072_1_2344 ec27162_8072_1_2386

omit g in
theorem ec27162_8072_1_2677 :
    ∀ (H : Real), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 335240) ec27162_8072_1_491 (ec27162_8072_1_2031 H) ec27162_8072_1_337 ec27162_8072_1_1809 :=
  fun (H : Real) ↦ ec27162_8072_1_2166 H ec27162_8072_1_337 (ec27162_8072_1_108 H) ec27162_8072_1_1809 (ec27162_8072_1_2156 H)

omit g in
@[reducible] noncomputable def ec27162_8072_1_2696 :
    Nat :=
  Nat.add ec27162_8072_1_2432 ec27162_8072_1_2486

omit g in
theorem ec27162_8072_1_2701 :
    ∀ (H B : Real), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 22356520) ec27162_8072_1_452 (ec27162_8072_1_2115 H B) ec27162_8072_1_339 ec27162_8072_1_1791 :=
  fun (H B : Real) ↦ ec27162_8072_1_2245 H B ec27162_8072_1_339 (ec27162_8072_1_706 H B) ec27162_8072_1_1791 (ec27162_8072_1_2243 H B)

omit g in
theorem ec27162_8072_1_2721 :
    ∀ (B : Real), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 40000000044) ec27162_8072_1_322 (ec27162_8072_1_1843 B) ec27162_8072_1_54 ec27162_8072_1_683 :=
  fun (B : Real) ↦ ec27162_8072_1_2028 B ec27162_8072_1_54 B ec27162_8072_1_683 (ec27162_8072_1_2633 B)

omit g in
theorem ec27162_8072_1_2738 :
    ∀ (H B : Real), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 1962504) ec27162_8072_1_471 (ec27162_8072_1_1755 H B) ec27162_8072_1_215 (ec27162_8072_1_1144 H) :=
  fun (H B : Real) ↦ ec27162_8072_1_1984 H B ec27162_8072_1_215 (ec27162_8072_1_706 H B) (ec27162_8072_1_1144 H) (ec27162_8072_1_2604 H B)

omit g in
@[reducible] noncomputable def ec27162_8072_1_2741 :
    Nat :=
  Nat.add ec27162_8072_1_2334 ec27162_8072_1_2630

omit g in
theorem ec27162_8072_1_2750 :
    ∀ (H K : Real), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 45035996273705080) ec27162_8072_1_501 (ec27162_8072_1_2305 H K) ec27162_8072_1_298 (ec27162_8072_1_2067 H K) :=
  fun (H K : Real) ↦ ec27162_8072_1_2356 H K ec27162_8072_1_298 (ec27162_8072_1_943 H K) (ec27162_8072_1_2067 H K) (ec27162_8072_1_2346 H K)

omit g in
theorem ec27162_8072_1_2751 :
    ∀ (H K : Real), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 18114680) ec27162_8072_1_466 (ec27162_8072_1_2307 H K) ec27162_8072_1_299 (ec27162_8072_1_2081 H K) :=
  fun (H K : Real) ↦ ec27162_8072_1_2360 H K ec27162_8072_1_299 (ec27162_8072_1_943 H K) (ec27162_8072_1_2081 H K) (ec27162_8072_1_2347 H K)

omit g in
@[reducible] noncomputable def ec27162_8072_1_2756 :
    Nat :=
  Nat.add ec27162_8072_1_2577 ec27162_8072_1_2555

omit g in
@[reducible] noncomputable def ec27162_8072_1_2763 :
    Nat :=
  Nat.add ec27162_8072_1_2506 ec27162_8072_1_2650

omit g in
@[reducible] noncomputable def ec27162_8072_1_2774 :
    Nat :=
  Nat.add ec27162_8072_1_2652 ec27162_8072_1_2550

omit g in
theorem ec27162_8072_1_2776 :
    ∀ (H : Real), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 335240) ec27162_8072_1_491 (ec27162_8072_1_2031 H) ec27162_8072_1_231 ec27162_8072_1_1236 :=
  fun (H : Real) ↦ ec27162_8072_1_2166 H ec27162_8072_1_231 ec27162_8072_1_1179 ec27162_8072_1_1236 (ec27162_8072_1_2677 H)

omit g in
theorem ec27162_8072_1_2780 :
    ∀ (H B : Real), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 1962504) ec27162_8072_1_471 (ec27162_8072_1_1755 H B) ec27162_8072_1_94 ec27162_8072_1_630 :=
  fun (H B : Real) ↦ ec27162_8072_1_1984 H B ec27162_8072_1_94 (ec27162_8072_1_108 H) ec27162_8072_1_630 (ec27162_8072_1_2738 H B)

omit g in
theorem ec27162_8072_1_2790 :
    ∀ (H B : Real), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 22356520) ec27162_8072_1_452 (ec27162_8072_1_2115 H B) ec27162_8072_1_180 ec27162_8072_1_1232 :=
  fun (H B : Real) ↦ ec27162_8072_1_2245 H B ec27162_8072_1_180 ec27162_8072_1_1179 ec27162_8072_1_1232 (ec27162_8072_1_2701 H B)

omit g in
@[reducible] noncomputable def ec27162_8072_1_2791 :
    Nat :=
  Nat.add ec27162_8072_1_2668 ec27162_8072_1_2596

omit g in
theorem ec27162_8072_1_2828 :
    ∀ (H : Real), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 335240) ec27162_8072_1_491 (ec27162_8072_1_2031 H) ec27162_8072_1_90 ec27162_8072_1_712 :=
  fun (H : Real) ↦ ec27162_8072_1_2166 H ec27162_8072_1_90 ec27162_8072_1_416 ec27162_8072_1_712 (ec27162_8072_1_2776 H)

omit g in
@[reducible] noncomputable def ec27162_8072_1_2831 :
    Nat :=
  Nat.add ec27162_8072_1_2670 ec27162_8072_1_2696

omit g in
theorem ec27162_8072_1_2836 :
    ∀ (H K : Real), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 18114680) ec27162_8072_1_466 (ec27162_8072_1_2307 H K) ec27162_8072_1_185 (ec27162_8072_1_1899 H K) :=
  fun (H K : Real) ↦ ec27162_8072_1_2360 H K ec27162_8072_1_185 ec27162_8072_1_137 (ec27162_8072_1_1899 H K) (ec27162_8072_1_2751 H K)

omit g in
theorem ec27162_8072_1_2837 :
    ∀ (H K : Real), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 45035996273705080) ec27162_8072_1_501 (ec27162_8072_1_2305 H K) ec27162_8072_1_206 (ec27162_8072_1_1889 H K) :=
  fun (H K : Real) ↦ ec27162_8072_1_2356 H K ec27162_8072_1_206 ec27162_8072_1_137 (ec27162_8072_1_1889 H K) (ec27162_8072_1_2750 H K)

omit g in
theorem ec27162_8072_1_2839 :
    ∀ (H B : Real), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 22356520) ec27162_8072_1_452 (ec27162_8072_1_2115 H B) ec27162_8072_1_13 ec27162_8072_1_749 :=
  fun (H B : Real) ↦ ec27162_8072_1_2245 H B ec27162_8072_1_13 ec27162_8072_1_416 ec27162_8072_1_749 (ec27162_8072_1_2790 H B)

omit g in
@[reducible] noncomputable def ec27162_8072_1_2862 :
    Nat :=
  Nat.add ec27162_8072_1_2509 ec27162_8072_1_2791

omit g in
theorem ec27162_8072_1_2879 :
    ∀ (H K : Real), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 45035996273705080) ec27162_8072_1_501 (ec27162_8072_1_2305 H K) ec27162_8072_1_27 ec27162_8072_1_746 :=
  fun (H K : Real) ↦ ec27162_8072_1_2356 H K ec27162_8072_1_27 (ec27162_8072_1_1601 H K) ec27162_8072_1_746 (ec27162_8072_1_2837 H K)

omit g in
theorem ec27162_8072_1_2880 :
    ∀ (H K : Real), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 18114680) ec27162_8072_1_466 (ec27162_8072_1_2307 H K) ec27162_8072_1_9 ec27162_8072_1_687 :=
  fun (H K : Real) ↦ ec27162_8072_1_2360 H K ec27162_8072_1_9 (ec27162_8072_1_1601 H K) ec27162_8072_1_687 (ec27162_8072_1_2836 H K)

omit g in
@[reducible] noncomputable def ec27162_8072_1_2887 :
    Nat :=
  Nat.add ec27162_8072_1_2774 ec27162_8072_1_2763

omit g in
@[reducible] noncomputable def ec27162_8072_1_2898 :
    Nat :=
  Nat.add ec27162_8072_1_2756 ec27162_8072_1_2831

omit g in
@[reducible] noncomputable def ec27162_8072_1_2904 :
    Nat :=
  Nat.add ec27162_8072_1_2741 ec27162_8072_1_2862

omit g in
@[reducible] noncomputable def ec27162_8072_1_2940 :
    Nat :=
  Nat.add ec27162_8072_1_2887 ec27162_8072_1_2904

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

@[reducible] noncomputable def ec74239_1547_1_259 :
    OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters → Real :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.false (ec74239_1547_1_250 P)

end OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport
end
end
end


