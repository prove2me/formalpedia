-- Prove2me | Definitions.hex_15.hex_9b.Def_OAIQ844VE303
-- name    : OAIQ844VE303
-- status  : Definition
-- author  : @dbenbenn
-- created : 2026-12-16T20:21:54.537549+00:00
-- url     : https://prove2.me/theorems/159b6496-0ea1-548a-9eeb-e1bf91e8f7b5
-- title:
--   Definitions bundle OAIQ844VE303 of the split of OpenAI, Vojta's conjecture and strong Bombieri-Lang
-- statement:
--   A definitions bundle of the split of OpenAI's proof of `OAI.NumberTheory.EffectiveVojta.Solvers.solve_correct`, `OAI.NumberTheory.EffectiveVojta.Solvers.prescribed_correct` and `OAI.NumberTheory.EffectiveVojta.Solvers.coverage`, carved from OpenAI's openai/math development (OpenAI, *Vojta's conjecture and strong Bombieri-Lang*, OpenAI Math Release, December 11, 2026, result family 383, [github.com/openai/math](https://github.com/openai/math) at commit 0a7d702, Apache License 2.0) and ported to Lean 4.33.1 and Mathlib 0df444a. The declarations and their proofs are OpenAI's.
--
--   **Contents.** It holds 166 declarations of OpenAI's Lean: 77 definitions and 89 theorems. The definitions and types are `OAI.NumberTheory.EffectiveVojta.Jacobian.Gluing.Augmented.ec73929_4268_1_72`, `OAI.NumberTheory.EffectiveVojta.Jacobian.Gluing.Preparation.ec27162_8072_1_1003`, `OAI.NumberTheory.EffectiveVojta.Jacobian.Gluing.Preparation.ec27162_8072_1_1051`, `OAI.NumberTheory.EffectiveVojta.Jacobian.Gluing.Preparation.ec27162_8072_1_1137`, `OAI.NumberTheory.EffectiveVojta.Jacobian.Gluing.Preparation.ec27162_8072_1_1138`, `OAI.NumberTheory.EffectiveVojta.Jacobian.Gluing.Preparation.ec27162_8072_1_1246`, `OAI.NumberTheory.EffectiveVojta.Jacobian.Gluing.Preparation.ec27162_8072_1_1258`, `OAI.NumberTheory.EffectiveVojta.Jacobian.Gluing.Preparation.ec27162_8072_1_1283`, `OAI.NumberTheory.EffectiveVojta.Jacobian.Gluing.Preparation.ec27162_8072_1_1292`, `OAI.NumberTheory.EffectiveVojta.Jacobian.Gluing.Preparation.ec27162_8072_1_1297`, `OAI.NumberTheory.EffectiveVojta.Jacobian.Gluing.Preparation.ec27162_8072_1_1305`, `OAI.NumberTheory.EffectiveVojta.Jacobian.Gluing.Preparation.ec27162_8072_1_1310`, `OAI.NumberTheory.EffectiveVojta.Jacobian.Gluing.Preparation.ec27162_8072_1_1323`, `OAI.NumberTheory.EffectiveVojta.Jacobian.Gluing.Preparation.ec27162_8072_1_1342`, `OAI.NumberTheory.EffectiveVojta.Jacobian.Gluing.Preparation.ec27162_8072_1_1353`, `OAI.NumberTheory.EffectiveVojta.Jacobian.Gluing.Preparation.ec27162_8072_1_1394`, `OAI.NumberTheory.EffectiveVojta.Jacobian.Gluing.Preparation.ec27162_8072_1_1402`, `OAI.NumberTheory.EffectiveVojta.Jacobian.Gluing.Preparation.ec27162_8072_1_1428`, `OAI.NumberTheory.EffectiveVojta.Jacobian.Gluing.Preparation.ec27162_8072_1_1450`, `OAI.NumberTheory.EffectiveVojta.Jacobian.Gluing.Preparation.ec27162_8072_1_1482`, `OAI.NumberTheory.EffectiveVojta.Jacobian.Gluing.Preparation.ec27162_8072_1_1496`, `OAI.NumberTheory.EffectiveVojta.Jacobian.Gluing.Preparation.ec27162_8072_1_1744`, `OAI.NumberTheory.EffectiveVojta.Jacobian.Gluing.Preparation.ec27162_8072_1_1796`, `OAI.NumberTheory.EffectiveVojta.Jacobian.Gluing.Preparation.ec27162_8072_1_2274`, `OAI.NumberTheory.EffectiveVojta.Jacobian.Gluing.Preparation.ec27162_8072_1_382`, `OAI.NumberTheory.EffectiveVojta.Jacobian.Gluing.Preparation.ec27162_8072_1_410`, `OAI.NumberTheory.EffectiveVojta.Jacobian.Gluing.Preparation.ec27162_8072_1_413`, `OAI.NumberTheory.EffectiveVojta.Jacobian.Gluing.Preparation.ec27162_8072_1_424`, `OAI.NumberTheory.EffectiveVojta.Jacobian.Gluing.Preparation.ec27162_8072_1_438`, `OAI.NumberTheory.EffectiveVojta.Jacobian.Gluing.Preparation.ec27162_8072_1_444`, `OAI.NumberTheory.EffectiveVojta.Jacobian.Gluing.Preparation.ec27162_8072_1_461`, `OAI.NumberTheory.EffectiveVojta.Jacobian.Gluing.Preparation.ec27162_8072_1_462`, `OAI.NumberTheory.EffectiveVojta.Jacobian.Gluing.Preparation.ec27162_8072_1_473`, `OAI.NumberTheory.EffectiveVojta.Jacobian.Gluing.Preparation.ec27162_8072_1_481`, `OAI.NumberTheory.EffectiveVojta.Jacobian.Gluing.Preparation.ec27162_8072_1_482`, `OAI.NumberTheory.EffectiveVojta.Jacobian.Gluing.Preparation.ec27162_8072_1_533`, `OAI.NumberTheory.EffectiveVojta.Jacobian.Gluing.Preparation.ec27162_8072_1_605`, `OAI.NumberTheory.EffectiveVojta.Jacobian.Gluing.Preparation.ec27162_8072_1_617`, `OAI.NumberTheory.EffectiveVojta.Jacobian.Gluing.Preparation.ec27162_8072_1_624`, `OAI.NumberTheory.EffectiveVojta.Jacobian.Gluing.Preparation.ec27162_8072_1_667` and 37 more.
--
--   **Sources.** They come from these modules of lean/OAI/NumberTheory, in whole or in part: [`EffectiveVojta_Jacobian_GluingCorrection`](https://github.com/openai/math/blob/0a7d702ba75db81ba09de7600adeefcd637588c1/lean/OAI/NumberTheory/EffectiveVojta/Jacobian/GluingCorrection.lean), [`EffectiveVojta_Jacobian_ShortRows`](https://github.com/openai/math/blob/0a7d702ba75db81ba09de7600adeefcd637588c1/lean/OAI/NumberTheory/EffectiveVojta/Jacobian/ShortRows.lean), [`EffectiveVojta_Obstruction_TransportParameters`](https://github.com/openai/math/blob/0a7d702ba75db81ba09de7600adeefcd637588c1/lean/OAI/NumberTheory/EffectiveVojta/Obstruction/TransportParameters.lean).
--
--   **Imports.** It imports the bundles `OAIQ844VE290`, `OAIQ844VE291`, `OAIQ844VE292`, `OAIQ844VE293` and `OAIQ844VE296` of this split.
--
--   **Imported by** (directly, in this split): the bundles `OAIQ844VE315`, `OAIQ844VE317`, `OAIQ844VE318`, `OAIQ844VE320`, `OAIQ844VE321`, `OAIQ844VE323`, `OAIQ844VE324`, `OAIQ844VE326` and `OAIQ844VE327`.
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
import Definitions.hex_c1.hex_8c.Def_OAIQ844VE290
import Definitions.hex_51.hex_3a.Def_OAIQ844VE291
import Definitions.hex_6f.hex_d3.Def_OAIQ844VE292
import Definitions.hex_43.hex_0f.Def_OAIQ844VE293
import Definitions.hex_74.hex_52.Def_OAIQ844VE296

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
@[reducible] noncomputable def ec73929_4268_1_72 :
    Nat :=
  Nat.mul (Nat.succ (nat_lit 9999999999)) ec73929_4268_1_52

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
@[reducible] noncomputable def ec27162_8072_1_382 :
    Nat → Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.neg ec27162_8072_1_344

omit g in
@[reducible] noncomputable def ec27162_8072_1_410 :
    Nat → Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.pos ec27162_8072_1_355

omit g in
@[reducible] noncomputable def ec27162_8072_1_413 :
    Nat → Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.neg ec27162_8072_1_355

omit g in
@[reducible] noncomputable def ec27162_8072_1_424 :
    Nat → Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.pos ec27162_8072_1_305

omit g in
@[reducible] noncomputable def ec27162_8072_1_438 :
    Nat → Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.neg ec27162_8072_1_305

omit g in
@[reducible] noncomputable def ec27162_8072_1_444 :
    Nat → Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.pos ec27162_8072_1_344

omit g in
@[reducible] noncomputable def ec27162_8072_1_461 :
    Nat :=
  ec27162_8072_1_410 (nat_lit 1)

omit g in
@[reducible] noncomputable def ec27162_8072_1_462 :
    Nat :=
  ec27162_8072_1_424 (nat_lit 1)

omit g in
@[reducible] noncomputable def ec27162_8072_1_473 :
    Nat :=
  ec27162_8072_1_438 (nat_lit 1)

omit g in
@[reducible] noncomputable def ec27162_8072_1_481 :
    Nat :=
  ec27162_8072_1_413 (nat_lit 1)

omit g in
@[reducible] noncomputable def ec27162_8072_1_482 :
    Nat :=
  ec27162_8072_1_382 (nat_lit 1)

omit g in
@[reducible] noncomputable def ec27162_8072_1_533 :
    Nat :=
  ec27162_8072_1_444 (nat_lit 1)

omit g in
@[reducible] noncomputable def ec27162_8072_1_605 :
    Nat :=
  ec27162_8072_1_444 ec27162_8072_1_72

omit g in
@[reducible] noncomputable def ec27162_8072_1_617 :
    Nat :=
  ec27162_8072_1_382 ec27162_8072_1_72

omit g in
@[reducible] noncomputable def ec27162_8072_1_624 :
    Nat :=
  ec27162_8072_1_410 ec27162_8072_1_41

omit g in
@[reducible] noncomputable def ec27162_8072_1_667 :
    Nat :=
  ec27162_8072_1_424 ec27162_8072_1_46

omit g in
@[reducible] noncomputable def ec27162_8072_1_676 :
    Nat :=
  Nat.mul (nat_lit 5957) ec27162_8072_1_462

omit g in
@[reducible] noncomputable def ec27162_8072_1_720 :
    Nat :=
  Nat.mul (nat_lit 833) ec27162_8072_1_533

omit g in
@[reducible] noncomputable def ec27162_8072_1_726 :
    Nat :=
  ec27162_8072_1_438 ec27162_8072_1_46

omit g in
@[reducible] noncomputable def ec27162_8072_1_730 :
    Nat :=
  Nat.mul (nat_lit 7) ec27162_8072_1_461

omit g in
@[reducible] noncomputable def ec27162_8072_1_735 :
    Nat :=
  ec27162_8072_1_413 ec27162_8072_1_41

omit g in
@[reducible] noncomputable def ec27162_8072_1_805 :
    Nat :=
  ec27162_8072_1_438 ec27162_8072_1_228

omit g in
@[reducible] noncomputable def ec27162_8072_1_826 :
    Nat :=
  Nat.mul (nat_lit 595) ec27162_8072_1_624

omit g in
@[reducible] noncomputable def ec27162_8072_1_849 :
    Nat :=
  ec27162_8072_1_444 ec27162_8072_1_210

omit g in
@[reducible] noncomputable def ec27162_8072_1_864 :
    Nat :=
  ec27162_8072_1_410 ec27162_8072_1_194

omit g in
@[reducible] noncomputable def ec27162_8072_1_869 :
    Nat :=
  ec27162_8072_1_382 ec27162_8072_1_210

omit g in
@[reducible] noncomputable def ec27162_8072_1_876 :
    Nat :=
  ec27162_8072_1_413 ec27162_8072_1_194

omit g in
@[reducible] noncomputable def ec27162_8072_1_916 :
    Nat :=
  ec27162_8072_1_424 ec27162_8072_1_228

omit g in
@[reducible] noncomputable def ec27162_8072_1_927 :
    Nat :=
  Nat.mul (nat_lit 10) ec27162_8072_1_735

omit g in
@[reducible] noncomputable def ec27162_8072_1_950 :
    Nat :=
  Nat.mul (nat_lit 256) ec27162_8072_1_917

omit g in
@[reducible] noncomputable def ec27162_8072_1_973 :
    Nat :=
  Nat.mul (nat_lit 512) ec27162_8072_1_869

omit g in
@[reducible] noncomputable def ec27162_8072_1_983 :
    Nat :=
  Nat.mul (nat_lit 256) ec27162_8072_1_876

omit g in
@[reducible] noncomputable def ec27162_8072_1_993 :
    Nat :=
  Nat.mul (nat_lit 2) ec27162_8072_1_849

omit g in
@[reducible] noncomputable def ec27162_8072_1_1003 :
    Nat :=
  Nat.mul (nat_lit 1280) ec27162_8072_1_805

omit g in
@[reducible] noncomputable def ec27162_8072_1_1051 :
    Nat :=
  Nat.mul (nat_lit 1280) ec27162_8072_1_972

omit g in
@[reducible] noncomputable def ec27162_8072_1_1137 :
    Nat :=
  Nat.mul (nat_lit 100) ec27162_8072_1_1090

omit g in
@[reducible] noncomputable def ec27162_8072_1_1138 :
    Nat :=
  Nat.mul (nat_lit 10) ec27162_8072_1_1054

omit g in
@[reducible] noncomputable def ec27162_8072_1_1246 :
    Nat :=
  Nat.add ec27162_8072_1_927 ec27162_8072_1_730

omit g in
@[reducible] noncomputable def ec27162_8072_1_1258 :
    Nat :=
  Nat.add ec27162_8072_1_916 ec27162_8072_1_667

omit g in
@[reducible] noncomputable def ec27162_8072_1_1283 :
    Nat :=
  Nat.add ec27162_8072_1_973 ec27162_8072_1_720

omit g in
@[reducible] noncomputable def ec27162_8072_1_1292 :
    Nat :=
  Nat.add ec27162_8072_1_1003 ec27162_8072_1_676

omit g in
@[reducible] noncomputable def ec27162_8072_1_1297 :
    Nat :=
  Nat.add ec27162_8072_1_617 ec27162_8072_1_993

omit g in
@[reducible] noncomputable def ec27162_8072_1_1305 :
    Nat :=
  Nat.mul (Nat.succ (nat_lit 594)) ec27162_8072_1_1246

omit g in
@[reducible] noncomputable def ec27162_8072_1_1310 :
    Nat :=
  ec27162_8072_1_3 ec27162_8072_1_1258

omit g in
@[reducible] noncomputable def ec27162_8072_1_1323 :
    Nat :=
  Nat.add ec27162_8072_1_983 ec27162_8072_1_826

omit g in
@[reducible] noncomputable def ec27162_8072_1_1342 :
    Nat :=
  ec27162_8072_1_56 ec27162_8072_1_1297

omit g in
@[reducible] noncomputable def ec27162_8072_1_1353 :
    Nat :=
  Nat.mul (Nat.succ (nat_lit 1)) ec27162_8072_1_1283

omit g in
@[reducible] noncomputable def ec27162_8072_1_1394 :
    Nat :=
  ec27162_8072_1_932 ec27162_8072_1_1051

omit g in
@[reducible] noncomputable def ec27162_8072_1_1402 :
    Nat :=
  ec27162_8072_1_82 ec27162_8072_1_1323

omit g in
@[reducible] noncomputable def ec27162_8072_1_1428 :
    Nat :=
  ec27162_8072_1_947 ec27162_8072_1_1137

omit g in
@[reducible] noncomputable def ec27162_8072_1_1450 :
    Nat :=
  ec27162_8072_1_11 ec27162_8072_1_1394

omit g in
@[reducible] noncomputable def ec27162_8072_1_1482 :
    Nat :=
  Nat.add ec27162_8072_1_1138 ec27162_8072_1_1007

omit g in
theorem ec27162_8072_1_1494 :
    ∀ (H K x : Real) (k n : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec27162_8072_1_1483 H K) x k → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec27162_8072_1_1483 H K) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale n x) (Nat.mul n k) :=
  fun (H K : Real) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.scaleP (ec27162_8072_1_1483 H K)

omit g in
@[reducible] noncomputable def ec27162_8072_1_1496 :
    Nat :=
  ec27162_8072_1_100 ec27162_8072_1_1428

omit g in
theorem ec27162_8072_1_1498 :
    ∀ (H K x : Real) (k n : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec27162_8072_1_1473 H K) x k → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec27162_8072_1_1473 H K) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale n x) (Nat.mul n k) :=
  fun (H K : Real) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.scaleP (ec27162_8072_1_1473 H K)

omit g in
theorem ec27162_8072_1_1533 :
    ∀ (B K : Real) (d : Nat) (x : Real) (t : OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 25508) d), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 25508) ec27162_8072_1_290 (ec27162_8072_1_1325 B K) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 25508) d) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 25508) d x t) → @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 25508) ec27162_8072_1_290 (ec27162_8072_1_1325 B K) d t :=
  fun (B K : Real) ↦ ec27162_8072_1_511 (ec27162_8072_1_1325 B K)

omit g in
theorem ec27162_8072_1_1539 :
    ∀ (B K : Real), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 25508) ec27162_8072_1_290 (ec27162_8072_1_1325 B K) ec27162_8072_1_290 (ec27162_8072_1_1325 B K) :=
  fun (B K : Real) ↦ ec27162_8072_1_486 (ec27162_8072_1_1325 B K)

omit g in
theorem ec27162_8072_1_1565 :
    ∀ (B K x : Real) (k n : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec27162_8072_1_1545 B K) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg x) k → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec27162_8072_1_1545 B K) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale n x)) (Nat.mul n k) :=
  fun (B K : Real) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.scaleM (ec27162_8072_1_1545 B K)

omit g in
theorem ec27162_8072_1_1582 :
    ∀ (d : Nat) (x : Real) (t : OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 12808) d), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 12808) ec27162_8072_1_344 ec27162_8072_1_1366 (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 12808) d) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 12808) d x t) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 12808) ec27162_8072_1_344 ec27162_8072_1_1366) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg x) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.neg ec27162_8072_1_344 d) :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.atomM (nat_lit 12808) ec27162_8072_1_344 ec27162_8072_1_1366

omit g in
theorem ec27162_8072_1_1584 :
    @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 12808) ec27162_8072_1_344 ec27162_8072_1_1366 ec27162_8072_1_344 ec27162_8072_1_1366 :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.full (nat_lit 12808) ec27162_8072_1_344 ec27162_8072_1_1366

omit g in
theorem ec27162_8072_1_1585 :
    @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 34068) ec27162_8072_1_305 ec27162_8072_1_1385 ec27162_8072_1_305 ec27162_8072_1_1385 :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.full (nat_lit 34068) ec27162_8072_1_305 ec27162_8072_1_1385

omit g in
theorem ec27162_8072_1_1592 :
    ∀ (d : Nat) (x : Real) (t : OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 12808) d), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 12808) ec27162_8072_1_344 ec27162_8072_1_1366 (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 12808) d) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 12808) d x t) → @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 12808) ec27162_8072_1_344 ec27162_8072_1_1366 d t :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.tail (nat_lit 12808) ec27162_8072_1_344 ec27162_8072_1_1366

omit g in
theorem ec27162_8072_1_1595 :
    ∀ (d : Nat) (x : Real) (t : OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 34068) d), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 34068) ec27162_8072_1_305 ec27162_8072_1_1385 (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 34068) d) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 34068) d x t) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 34068) ec27162_8072_1_305 ec27162_8072_1_1385) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg x) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.neg ec27162_8072_1_305 d) :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.atomM (nat_lit 34068) ec27162_8072_1_305 ec27162_8072_1_1385

omit g in
theorem ec27162_8072_1_1596 :
    ∀ (d : Nat) (x : Real) (t : OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 34068) d), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 34068) ec27162_8072_1_305 ec27162_8072_1_1385 (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 34068) d) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 34068) d x t) → @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 34068) ec27162_8072_1_305 ec27162_8072_1_1385 d t :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.tail (nat_lit 34068) ec27162_8072_1_305 ec27162_8072_1_1385

omit g in
theorem ec27162_8072_1_1597 :
    ∀ (d : Nat) (x : Real) (t : OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 34068) d), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 34068) ec27162_8072_1_305 ec27162_8072_1_1385 (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 34068) d) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 34068) d x t) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 34068) ec27162_8072_1_305 ec27162_8072_1_1385) x (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.pos ec27162_8072_1_305 d) :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.atomP (nat_lit 34068) ec27162_8072_1_305 ec27162_8072_1_1385

omit g in
theorem ec27162_8072_1_1599 :
    ∀ (d : Nat) (x : Real) (t : OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 12808) d), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 12808) ec27162_8072_1_344 ec27162_8072_1_1366 (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 12808) d) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 12808) d x t) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 12808) ec27162_8072_1_344 ec27162_8072_1_1366) x (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.pos ec27162_8072_1_344 d) :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.atomP (nat_lit 12808) ec27162_8072_1_344 ec27162_8072_1_1366

omit g in
theorem ec27162_8072_1_1608 :
    ∀ (x : Real) (k n : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word ec27162_8072_1_1588 (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg x) k → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word ec27162_8072_1_1588 (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale n x)) (Nat.mul n k) :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.scaleM ec27162_8072_1_1588

omit g in
theorem ec27162_8072_1_1610 :
    ∀ (x : Real) (k n : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word ec27162_8072_1_1589 x k → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word ec27162_8072_1_1589 (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale n x) (Nat.mul n k) :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.scaleP ec27162_8072_1_1589

omit g in
theorem ec27162_8072_1_1612 :
    ∀ (x : Real) (k n : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word ec27162_8072_1_1589 (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg x) k → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word ec27162_8072_1_1589 (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale n x)) (Nat.mul n k) :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.scaleM ec27162_8072_1_1589

omit g in
theorem ec27162_8072_1_1621 :
    ∀ (k : Nat) (s : Bool) (n : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass ec27162_8072_1_1589 k s → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass ec27162_8072_1_1589 (Nat.mul (Nat.succ n) k) s :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.mul ec27162_8072_1_1589

omit g in
theorem ec27162_8072_1_1727 :
    ∀ (B : Real), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 44) ec27162_8072_1_217 (ec27162_8072_1_1607 B) ec27162_8072_1_217 (ec27162_8072_1_1607 B) :=
  fun (B : Real) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.full (nat_lit 44) ec27162_8072_1_217 (ec27162_8072_1_1607 B)

omit g in
@[reducible] noncomputable def ec27162_8072_1_1744 :
    Nat :=
  Nat.add ec27162_8072_1_1482 ec27162_8072_1_922

omit g in
@[reducible] noncomputable def ec27162_8072_1_1796 :
    Nat :=
  ec27162_8072_1_57 ec27162_8072_1_1744

omit g in
theorem ec27162_8072_1_1846 :
    @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 17874000) ec27162_8072_1_490 ec27162_8072_1_1666 ec27162_8072_1_490 ec27162_8072_1_1666 :=
  ec27162_8072_1_750 ec27162_8072_1_1666

omit g in
theorem ec27162_8072_1_1871 :
    ∀ (d : Nat) (x : Real) (t : OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 17874000) d), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 17874000) ec27162_8072_1_490 ec27162_8072_1_1666 (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 17874000) d) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 17874000) d x t) → @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 17874000) ec27162_8072_1_490 ec27162_8072_1_1666 d t :=
  ec27162_8072_1_648 ec27162_8072_1_1666

omit g in
theorem ec27162_8072_1_1906 :
    ∀ (d : Nat) (x : Real) (t : OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 50700) d), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 50700) ec27162_8072_1_355 ec27162_8072_1_1735 (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 50700) d) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 50700) d x t) → @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 50700) ec27162_8072_1_355 ec27162_8072_1_1735 d t :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.tail (nat_lit 50700) ec27162_8072_1_355 ec27162_8072_1_1735

omit g in
theorem ec27162_8072_1_1929 :
    @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 50700) ec27162_8072_1_355 ec27162_8072_1_1735 ec27162_8072_1_355 ec27162_8072_1_1735 :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.full (nat_lit 50700) ec27162_8072_1_355 ec27162_8072_1_1735

omit g in
theorem ec27162_8072_1_2128 :
    ∀ (B : Real) (d : Nat) (x : Real) (t : OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 25508) d), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 25508) ec27162_8072_1_290 (ec27162_8072_1_2030 B) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 25508) d) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 25508) d x t) → @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 25508) ec27162_8072_1_290 (ec27162_8072_1_2030 B) d t :=
  fun (B : Real) ↦ ec27162_8072_1_511 (ec27162_8072_1_2030 B)

omit g in
theorem ec27162_8072_1_2138 :
    ∀ (B : Real), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 25508) ec27162_8072_1_290 (ec27162_8072_1_2030 B) ec27162_8072_1_290 (ec27162_8072_1_2030 B) :=
  fun (B : Real) ↦ ec27162_8072_1_486 (ec27162_8072_1_2030 B)

omit g in
theorem ec27162_8072_1_2151 :
    ∀ (d : Nat) (x : Real) (t : OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 25508) d), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 25508) ec27162_8072_1_290 ec27162_8072_1_2043 (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 25508) d) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 25508) d x t) → @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 25508) ec27162_8072_1_290 ec27162_8072_1_2043 d t :=
  ec27162_8072_1_511 ec27162_8072_1_2043

omit g in
theorem ec27162_8072_1_2153 :
    @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 25508) ec27162_8072_1_290 ec27162_8072_1_2043 ec27162_8072_1_290 ec27162_8072_1_2043 :=
  ec27162_8072_1_486 ec27162_8072_1_2043

omit g in
@[reducible] noncomputable def ec27162_8072_1_2274 :
    Nat :=
  Nat.add ec27162_8072_1_1450 ec27162_8072_1_1796

omit g in
theorem ec27162_8072_1_2377 :
    ∀ (B K : Real), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 25508) ec27162_8072_1_290 (ec27162_8072_1_1325 B K) ec27162_8072_1_176 (ec27162_8072_1_1119 K) :=
  fun (B K : Real) ↦ ec27162_8072_1_1533 B K ec27162_8072_1_176 (ec27162_8072_1_109 B) (ec27162_8072_1_1119 K) (ec27162_8072_1_1539 B K)

omit g in
theorem ec27162_8072_1_2406 :
    @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 34068) ec27162_8072_1_305 ec27162_8072_1_1385 ec27162_8072_1_228 ec27162_8072_1_1164 :=
  ec27162_8072_1_1596 ec27162_8072_1_228 ec27162_8072_1_135 ec27162_8072_1_1164 ec27162_8072_1_1585

omit g in
theorem ec27162_8072_1_2407 :
    @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 12808) ec27162_8072_1_344 ec27162_8072_1_1366 ec27162_8072_1_210 ec27162_8072_1_1159 :=
  ec27162_8072_1_1592 ec27162_8072_1_210 ec27162_8072_1_147 ec27162_8072_1_1159 ec27162_8072_1_1584

omit g in
theorem ec27162_8072_1_2518 :
    ∀ (B : Real), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 44) ec27162_8072_1_217 (ec27162_8072_1_1607 B) ec27162_8072_1_117 (ec27162_8072_1_259 B) :=
  fun (B : Real) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.tail (nat_lit 44) ec27162_8072_1_217 (ec27162_8072_1_1607 B) ec27162_8072_1_117 (ec27162_8072_1_1349 B) (ec27162_8072_1_259 B) (ec27162_8072_1_1727 B)

omit g in
theorem ec27162_8072_1_2573 :
    @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 17874000) ec27162_8072_1_490 ec27162_8072_1_1666 ec27162_8072_1_289 ec27162_8072_1_1382 :=
  ec27162_8072_1_1871 ec27162_8072_1_289 ec27162_8072_1_137 ec27162_8072_1_1382 ec27162_8072_1_1846

omit g in
theorem ec27162_8072_1_2584 :
    ∀ (B K : Real), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 25508) ec27162_8072_1_290 (ec27162_8072_1_1325 B K) ec27162_8072_1_16 ec27162_8072_1_606 :=
  fun (B K : Real) ↦ ec27162_8072_1_1533 B K ec27162_8072_1_16 (ec27162_8072_1_111 K) ec27162_8072_1_606 (ec27162_8072_1_2377 B K)

omit g in
theorem ec27162_8072_1_2589 :
    @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 50700) ec27162_8072_1_355 ec27162_8072_1_1735 ec27162_8072_1_194 ec27162_8072_1_1509 :=
  ec27162_8072_1_1906 ec27162_8072_1_194 ec27162_8072_1_147 ec27162_8072_1_1509 ec27162_8072_1_1929

omit g in
theorem ec27162_8072_1_2606 :
    @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 12808) ec27162_8072_1_344 ec27162_8072_1_1366 ec27162_8072_1_72 ec27162_8072_1_727 :=
  ec27162_8072_1_1592 ec27162_8072_1_72 ec27162_8072_1_144 ec27162_8072_1_727 ec27162_8072_1_2407

omit g in
theorem ec27162_8072_1_2607 :
    @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 34068) ec27162_8072_1_305 ec27162_8072_1_1385 ec27162_8072_1_46 ec27162_8072_1_664 :=
  ec27162_8072_1_1596 ec27162_8072_1_46 ec27162_8072_1_151 ec27162_8072_1_664 ec27162_8072_1_2406

omit g in
theorem ec27162_8072_1_2671 :
    ∀ (B : Real), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 25508) ec27162_8072_1_290 (ec27162_8072_1_2030 B) ec27162_8072_1_176 ec27162_8072_1_1837 :=
  fun (B : Real) ↦ ec27162_8072_1_2128 B ec27162_8072_1_176 (ec27162_8072_1_109 B) ec27162_8072_1_1837 (ec27162_8072_1_2138 B)

omit g in
theorem ec27162_8072_1_2676 :
    @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 25508) ec27162_8072_1_290 ec27162_8072_1_2043 ec27162_8072_1_176 ec27162_8072_1_1166 :=
  ec27162_8072_1_2151 ec27162_8072_1_176 ec27162_8072_1_1536 ec27162_8072_1_1166 ec27162_8072_1_2153

omit g in
theorem ec27162_8072_1_2700 :
    @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 17874000) ec27162_8072_1_490 ec27162_8072_1_1666 ec27162_8072_1_205 ec27162_8072_1_1165 :=
  ec27162_8072_1_1871 ec27162_8072_1_205 ec27162_8072_1_141 ec27162_8072_1_1165 ec27162_8072_1_2573

omit g in
theorem ec27162_8072_1_2715 :
    @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 50700) ec27162_8072_1_355 ec27162_8072_1_1735 ec27162_8072_1_41 ec27162_8072_1_656 :=
  ec27162_8072_1_1906 ec27162_8072_1_41 ec27162_8072_1_1179 ec27162_8072_1_656 ec27162_8072_1_2589

omit g in
theorem ec27162_8072_1_2757 :
    @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 25508) ec27162_8072_1_290 ec27162_8072_1_2043 ec27162_8072_1_16 ec27162_8072_1_606 :=
  ec27162_8072_1_2151 ec27162_8072_1_16 ec27162_8072_1_148 ec27162_8072_1_606 ec27162_8072_1_2676

omit g in
theorem ec27162_8072_1_2758 :
    @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 17874000) ec27162_8072_1_490 ec27162_8072_1_1666 ec27162_8072_1_99 ec27162_8072_1_642 :=
  ec27162_8072_1_1871 ec27162_8072_1_99 ec27162_8072_1_148 ec27162_8072_1_642 ec27162_8072_1_2700

omit g in
theorem ec27162_8072_1_2773 :
    ∀ (B : Real), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 25508) ec27162_8072_1_290 (ec27162_8072_1_2030 B) ec27162_8072_1_16 ec27162_8072_1_606 :=
  fun (B : Real) ↦ ec27162_8072_1_2128 B ec27162_8072_1_16 ec27162_8072_1_1536 ec27162_8072_1_606 (ec27162_8072_1_2671 B)

omit g in
theorem ec27162_8072_1_3473 :
    ∀ (H K : Real), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 18114572) ec27162_8072_1_186 (ec27162_8072_1_1307 H K) ec27162_8072_1_186 (ec27162_8072_1_1307 H K) :=
  fun (H K : Real) ↦ ec27162_8072_1_1461 H K

omit g in
theorem ec27162_8072_1_3563 :
    ∀ (H K x : Real) (k n : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec27162_8072_1_1483 H K) x k → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec27162_8072_1_1483 H K) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale n x) (Nat.mul n k) :=
  fun (H K : Real) ↦ ec27162_8072_1_1494 H K

omit g in
theorem ec27162_8072_1_3599 :
    ∀ (H K : Real), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 45035996273704972) ec27162_8072_1_219 (ec27162_8072_1_1311 H K) ec27162_8072_1_219 (ec27162_8072_1_1311 H K) :=
  fun (H K : Real) ↦ ec27162_8072_1_1468 H K

omit g in
theorem ec27162_8072_1_3619 :
    ∀ (H K x : Real) (k n : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec27162_8072_1_1473 H K) x k → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec27162_8072_1_1473 H K) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale n x) (Nat.mul n k) :=
  fun (H K : Real) ↦ ec27162_8072_1_1498 H K

omit g in
theorem ec27162_8072_1_3737 :
    ∀ (H K : Real), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 45035996273704972) ec27162_8072_1_219 (ec27162_8072_1_1311 H K) ec27162_8072_1_219 (ec27162_8072_1_1311 H K) :=
  fun (H K : Real) ↦ ec27162_8072_1_3599 H K

omit g in
theorem ec27162_8072_1_3783 :
    ∀ (H K x : Real) (k n : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec27162_8072_1_1483 H K) x k → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec27162_8072_1_1483 H K) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale n x) (Nat.mul n k) :=
  fun (H K : Real) ↦ ec27162_8072_1_3563 H K

omit g in
theorem ec27162_8072_1_3871 :
    ∀ (H K x : Real) (k n : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec27162_8072_1_1473 H K) x k → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec27162_8072_1_1473 H K) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale n x) (Nat.mul n k) :=
  fun (H K : Real) ↦ ec27162_8072_1_3619 H K

omit g in
theorem ec27162_8072_1_4003 :
    ∀ (H K : Real), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 45035996273704972) ec27162_8072_1_219 (ec27162_8072_1_1311 H K) ec27162_8072_1_219 (ec27162_8072_1_1311 H K) :=
  fun (H K : Real) ↦ ec27162_8072_1_3737 H K

omit g in
theorem ec27162_8072_1_4020 :
    ∀ (H K x : Real) (k n : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec27162_8072_1_1483 H K) x k → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec27162_8072_1_1483 H K) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale n x) (Nat.mul n k) :=
  fun (H K : Real) ↦ ec27162_8072_1_3783 H K

omit g in
theorem ec27162_8072_1_4127 :
    ∀ (H K x : Real) (k n : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec27162_8072_1_1473 H K) x k → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec27162_8072_1_1473 H K) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale n x) (Nat.mul n k) :=
  fun (H K : Real) ↦ ec27162_8072_1_3871 H K

omit g in
theorem ec27162_8072_1_4463 :
    ∀ (H K : Real), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 45035996273704972) ec27162_8072_1_219 (ec27162_8072_1_1311 H K) ec27162_8072_1_219 (ec27162_8072_1_1311 H K) :=
  fun (H K : Real) ↦ ec27162_8072_1_4003 H K

omit g in
theorem ec27162_8072_1_4473 :
    ∀ (H K x : Real) (k n : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec27162_8072_1_1473 H K) x k → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec27162_8072_1_1473 H K) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale n x) (Nat.mul n k) :=
  fun (H K : Real) ↦ ec27162_8072_1_4127 H K

omit g in
theorem ec27162_8072_1_4504 :
    ∀ (H K x : Real) (k n : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec27162_8072_1_1483 H K) x k → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec27162_8072_1_1483 H K) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale n x) (Nat.mul n k) :=
  fun (H K : Real) ↦ ec27162_8072_1_4020 H K

omit g in
theorem ec27162_8072_1_4694 :
    ∀ (H K x : Real) (k n : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec27162_8072_1_1483 H K) x k → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec27162_8072_1_1483 H K) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale n x) (Nat.mul n k) :=
  fun (H K : Real) ↦ ec27162_8072_1_4504 H K

omit g in
theorem ec27162_8072_1_4751 :
    ∀ (H K x : Real) (k n : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec27162_8072_1_1473 H K) x k → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec27162_8072_1_1473 H K) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale n x) (Nat.mul n k) :=
  fun (H K : Real) ↦ ec27162_8072_1_4473 H K

omit g in
theorem ec27162_8072_1_4813 :
    ∀ (H K : Real), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 45035996273704972) ec27162_8072_1_219 (ec27162_8072_1_1311 H K) ec27162_8072_1_219 (ec27162_8072_1_1311 H K) :=
  fun (H K : Real) ↦ ec27162_8072_1_4463 H K

omit g in
theorem ec27162_8072_1_5001 :
    ∀ (H K x : Real) (k n : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec27162_8072_1_1483 H K) x k → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec27162_8072_1_1483 H K) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale n x) (Nat.mul n k) :=
  fun (H K : Real) ↦ ec27162_8072_1_4694 H K

omit g in
theorem ec27162_8072_1_5140 :
    ∀ (H K x : Real) (k n : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec27162_8072_1_1473 H K) x k → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec27162_8072_1_1473 H K) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale n x) (Nat.mul n k) :=
  fun (H K : Real) ↦ ec27162_8072_1_4751 H K

omit g in
theorem ec27162_8072_1_5145 :
    ∀ (H K : Real), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 45035996273704972) ec27162_8072_1_219 (ec27162_8072_1_1311 H K) ec27162_8072_1_219 (ec27162_8072_1_1311 H K) :=
  fun (H K : Real) ↦ ec27162_8072_1_4813 H K

omit g in
theorem ec27162_8072_1_5312 :
    ∀ (H K : Real), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 45035996273704972) ec27162_8072_1_219 (ec27162_8072_1_1311 H K) ec27162_8072_1_219 (ec27162_8072_1_1311 H K) :=
  fun (H K : Real) ↦ ec27162_8072_1_5145 H K

omit g in
theorem ec27162_8072_1_5449 :
    ∀ (H K x : Real) (k n : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec27162_8072_1_1483 H K) x k → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec27162_8072_1_1483 H K) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale n x) (Nat.mul n k) :=
  fun (H K : Real) ↦ ec27162_8072_1_5001 H K

omit g in
theorem ec27162_8072_1_5459 :
    ∀ (H K x : Real) (k n : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec27162_8072_1_1473 H K) x k → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec27162_8072_1_1473 H K) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale n x) (Nat.mul n k) :=
  fun (H K : Real) ↦ ec27162_8072_1_5140 H K

omit g in
theorem ec27162_8072_1_5628 :
    ∀ (H K x : Real) (k n : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec27162_8072_1_1483 H K) x k → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec27162_8072_1_1483 H K) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale n x) (Nat.mul n k) :=
  fun (H K : Real) ↦ ec27162_8072_1_5449 H K

omit g in
theorem ec27162_8072_1_5633 :
    ∀ (H K : Real), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 45035996273704972) ec27162_8072_1_219 (ec27162_8072_1_1311 H K) ec27162_8072_1_219 (ec27162_8072_1_1311 H K) :=
  fun (H K : Real) ↦ ec27162_8072_1_5312 H K

omit g in
theorem ec27162_8072_1_5720 :
    ∀ (H K x : Real) (k n : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec27162_8072_1_1473 H K) x k → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec27162_8072_1_1473 H K) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale n x) (Nat.mul n k) :=
  fun (H K : Real) ↦ ec27162_8072_1_5459 H K

omit g in
theorem ec27162_8072_1_6077 :
    ∀ (H K x : Real) (k n : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec27162_8072_1_1483 H K) x k → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec27162_8072_1_1483 H K) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale n x) (Nat.mul n k) :=
  fun (H K : Real) ↦ ec27162_8072_1_5628 H K

omit g in
theorem ec27162_8072_1_6101 :
    ∀ (H K : Real), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 45035996273704972) ec27162_8072_1_219 (ec27162_8072_1_1311 H K) ec27162_8072_1_219 (ec27162_8072_1_1311 H K) :=
  fun (H K : Real) ↦ ec27162_8072_1_5633 H K

omit g in
theorem ec27162_8072_1_6113 :
    ∀ (H K x : Real) (k n : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec27162_8072_1_1473 H K) x k → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec27162_8072_1_1473 H K) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale n x) (Nat.mul n k) :=
  fun (H K : Real) ↦ ec27162_8072_1_5720 H K

omit g in
theorem ec27162_8072_1_6204 :
    ∀ (H K : Real), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 45035996273704972) ec27162_8072_1_219 (ec27162_8072_1_1311 H K) ec27162_8072_1_219 (ec27162_8072_1_1311 H K) :=
  fun (H K : Real) ↦ ec27162_8072_1_6101 H K

omit g in
theorem ec27162_8072_1_6212 :
    ∀ (H K x : Real) (k n : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec27162_8072_1_1473 H K) x k → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec27162_8072_1_1473 H K) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale n x) (Nat.mul n k) :=
  fun (H K : Real) ↦ ec27162_8072_1_6113 H K

omit g in
theorem ec27162_8072_1_6289 :
    ∀ (H K x : Real) (k n : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec27162_8072_1_1483 H K) x k → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec27162_8072_1_1483 H K) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale n x) (Nat.mul n k) :=
  fun (H K : Real) ↦ ec27162_8072_1_6077 H K

omit g in
theorem ec27162_8072_1_6401 :
    ∀ (H K x : Real) (k n : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec27162_8072_1_1483 H K) x k → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec27162_8072_1_1483 H K) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale n x) (Nat.mul n k) :=
  fun (H K : Real) ↦ ec27162_8072_1_6289 H K

omit g in
theorem ec27162_8072_1_6429 :
    ∀ (H K : Real), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 45035996273704972) ec27162_8072_1_219 (ec27162_8072_1_1311 H K) ec27162_8072_1_219 (ec27162_8072_1_1311 H K) :=
  fun (H K : Real) ↦ ec27162_8072_1_6204 H K

omit g in
theorem ec27162_8072_1_6522 :
    ∀ (H K x : Real) (k n : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec27162_8072_1_1473 H K) x k → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec27162_8072_1_1473 H K) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale n x) (Nat.mul n k) :=
  fun (H K : Real) ↦ ec27162_8072_1_6212 H K

omit g in
theorem ec27162_8072_1_6647 :
    ∀ (H K x : Real) (k n : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec27162_8072_1_1483 H K) x k → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec27162_8072_1_1483 H K) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale n x) (Nat.mul n k) :=
  fun (H K : Real) ↦ ec27162_8072_1_6401 H K

omit g in
theorem ec27162_8072_1_6660 :
    ∀ (H K x : Real) (k n : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec27162_8072_1_1473 H K) x k → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec27162_8072_1_1473 H K) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale n x) (Nat.mul n k) :=
  fun (H K : Real) ↦ ec27162_8072_1_6522 H K

omit g in
theorem ec27162_8072_1_6692 :
    ∀ (H K : Real), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 45035996273704972) ec27162_8072_1_219 (ec27162_8072_1_1311 H K) ec27162_8072_1_219 (ec27162_8072_1_1311 H K) :=
  fun (H K : Real) ↦ ec27162_8072_1_6429 H K

omit g in
theorem ec27162_8072_1_6812 :
    ∀ (H K : Real), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 45035996273704972) ec27162_8072_1_219 (ec27162_8072_1_1311 H K) ec27162_8072_1_219 (ec27162_8072_1_1311 H K) :=
  fun (H K : Real) ↦ ec27162_8072_1_6692 H K

omit g in
theorem ec27162_8072_1_6891 :
    ∀ (H K x : Real) (k n : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec27162_8072_1_1473 H K) x k → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec27162_8072_1_1473 H K) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale n x) (Nat.mul n k) :=
  fun (H K : Real) ↦ ec27162_8072_1_6660 H K

omit g in
theorem ec27162_8072_1_7023 :
    ∀ (H K : Real), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 45035996273704972) ec27162_8072_1_219 (ec27162_8072_1_1311 H K) ec27162_8072_1_219 (ec27162_8072_1_1311 H K) :=
  fun (H K : Real) ↦ ec27162_8072_1_6812 H K

omit g in
theorem ec27162_8072_1_7051 :
    ∀ (H K x : Real) (k n : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec27162_8072_1_1473 H K) x k → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec27162_8072_1_1473 H K) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale n x) (Nat.mul n k) :=
  fun (H K : Real) ↦ ec27162_8072_1_6891 H K

omit g in
theorem ec27162_8072_1_7257 :
    ∀ (H K x : Real) (k n : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec27162_8072_1_1473 H K) x k → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec27162_8072_1_1473 H K) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale n x) (Nat.mul n k) :=
  fun (H K : Real) ↦ ec27162_8072_1_7051 H K

omit g in
theorem ec27162_8072_1_7270 :
    ∀ (H K : Real), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 45035996273704972) ec27162_8072_1_219 (ec27162_8072_1_1311 H K) ec27162_8072_1_219 (ec27162_8072_1_1311 H K) :=
  fun (H K : Real) ↦ ec27162_8072_1_7023 H K

omit g in
theorem ec27162_8072_1_7444 :
    ∀ (H K x : Real) (k n : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec27162_8072_1_1473 H K) x k → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec27162_8072_1_1473 H K) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale n x) (Nat.mul n k) :=
  fun (H K : Real) ↦ ec27162_8072_1_7257 H K

omit g in
theorem ec27162_8072_1_7481 :
    ∀ (H K : Real), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 45035996273704972) ec27162_8072_1_219 (ec27162_8072_1_1311 H K) ec27162_8072_1_219 (ec27162_8072_1_1311 H K) :=
  fun (H K : Real) ↦ ec27162_8072_1_7270 H K

omit g in
theorem ec27162_8072_1_7545 :
    ∀ (H K : Real), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 45035996273704972) ec27162_8072_1_219 (ec27162_8072_1_1311 H K) ec27162_8072_1_219 (ec27162_8072_1_1311 H K) :=
  fun (H K : Real) ↦ ec27162_8072_1_7481 H K

omit g in
theorem ec27162_8072_1_7555 :
    ∀ (H K x : Real) (k n : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec27162_8072_1_1473 H K) x k → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec27162_8072_1_1473 H K) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale n x) (Nat.mul n k) :=
  fun (H K : Real) ↦ ec27162_8072_1_7444 H K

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

@[reducible] noncomputable def ec74239_1547_1_272 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 8286905786221584896033160831753867264) ec74239_1547_1_269

@[reducible] noncomputable def ec74239_1547_1_285 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 8286905786221584896033160831753867264) ec74239_1547_1_272

@[reducible] noncomputable def ec74239_1547_1_293 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 8286905786221584896033160831753867264) ec74239_1547_1_285

@[reducible] noncomputable def ec74239_1547_1_297 :
    OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 1382920) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 1382920) ec74239_1547_1_44) :=
  @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 1382920) ec74239_1547_1_44 ec74239_1547_1_30 ec74239_1547_1_244

@[reducible] noncomputable def ec74239_1547_1_298 :
    Nat → Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.pos ec74239_1547_1_293

@[reducible] noncomputable def ec74239_1547_1_301 :
    Nat → Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.neg ec74239_1547_1_293

@[reducible] noncomputable def ec74239_1547_1_306 :
    Nat :=
  ec74239_1547_1_301 (nat_lit 1)

@[reducible] noncomputable def ec74239_1547_1_314 :
    Nat :=
  Nat.mul (nat_lit 18446744073709551616) ec74239_1547_1_306

@[reducible] noncomputable def ec74239_1547_1_330 :
    OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 503944) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 503944) ec74239_1547_1_15) :=
  @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 503944) ec74239_1547_1_15 ec74239_1547_1_248 ec74239_1547_1_163

@[reducible] noncomputable def ec74239_1547_1_331 :
    OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 680) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 680) ec74239_1547_1_25) :=
  @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 680) ec74239_1547_1_25 ec74239_1547_1_248 ec74239_1547_1_162

@[reducible] noncomputable def ec74239_1547_1_334 :
    OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 3634552341260610131957063078772735300) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 3634552341260610131957063078772735300) ec74239_1547_1_14) :=
  @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 3634552341260610131957063078772735300) ec74239_1547_1_14 ec74239_1547_1_248 ec74239_1547_1_154

@[reducible] noncomputable def ec74239_1547_1_351 :
    OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 1382920) ec74239_1547_1_71 ec74239_1547_1_297

@[reducible] noncomputable def ec74239_1547_1_366 :
    OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 680) ec74239_1547_1_48 ec74239_1547_1_331

@[reducible] noncomputable def ec74239_1547_1_373 :
    Nat :=
  ec74239_1547_1_298 ec74239_1547_1_185

@[reducible] noncomputable def ec74239_1547_1_404 :
    Nat :=
  ec74239_1547_1_298 ec74239_1547_1_247

@[reducible] noncomputable def ec74239_1547_1_468 :
    Nat :=
  ec74239_1547_1_301 ec74239_1547_1_285

@[reducible] noncomputable def ec74239_1547_1_503 :
    Nat :=
  Nat.add ec74239_1547_1_314 ec74239_1547_1_373

@[reducible] noncomputable def ec74239_1547_1_508 :
    Nat :=
  ec74239_1547_1_3 ec74239_1547_1_503

@[reducible] noncomputable def ec74239_1547_1_549 :
    Nat :=
  Nat.add ec74239_1547_1_468 ec74239_1547_1_404

@[reducible] noncomputable def ec74239_1547_1_553 :
    Nat :=
  ec74239_1547_1_17 ec74239_1547_1_549

end OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport
end
end
end


