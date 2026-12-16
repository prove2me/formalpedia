-- Prove2me | Definitions.hex_e6.hex_55.Def_OAIQ844VE212
-- name    : OAIQ844VE212
-- status  : Definition
-- author  : @dbenbenn
-- created : 2026-12-16T18:42:01.308126+00:00
-- url     : https://prove2.me/theorems/e655f128-2b30-5152-8c0b-1ef7a79e5aa0
-- title:
--   Definitions bundle OAIQ844VE212 of the split of OpenAI, Vojta's conjecture and strong Bombieri-Lang
-- statement:
--   A definitions bundle of the split of OpenAI's proof of `OAI.NumberTheory.EffectiveVojta.Solvers.solve_correct`, `OAI.NumberTheory.EffectiveVojta.Solvers.prescribed_correct` and `OAI.NumberTheory.EffectiveVojta.Solvers.coverage`, carved from OpenAI's openai/math development (OpenAI, *Vojta's conjecture and strong Bombieri-Lang*, OpenAI Math Release, December 11, 2026, result family 383, [github.com/openai/math](https://github.com/openai/math) at commit 0a7d702, Apache License 2.0) and ported to Lean 4.33.1 and Mathlib 0df444a. The declarations and their proofs are OpenAI's.
--
--   **Contents.** It holds 706 declarations of OpenAI's Lean: 417 definitions and 289 theorems. The definitions and types are `OAI.NumberTheory.EffectiveVojta.Jacobian.Gluing.Preparation.ec27162_7006_1_1088`, `OAI.NumberTheory.EffectiveVojta.Jacobian.Gluing.Preparation.ec27162_7006_1_1100`, `OAI.NumberTheory.EffectiveVojta.Jacobian.Gluing.Preparation.ec27162_7006_1_1118`, `OAI.NumberTheory.EffectiveVojta.Jacobian.Gluing.Preparation.ec27162_7006_1_1127`, `OAI.NumberTheory.EffectiveVojta.Jacobian.Gluing.Preparation.ec27162_7006_1_1150`, `OAI.NumberTheory.EffectiveVojta.Jacobian.Gluing.Preparation.ec27162_7006_1_1174`, `OAI.NumberTheory.EffectiveVojta.Jacobian.Gluing.Preparation.ec27162_7006_1_1178`, `OAI.NumberTheory.EffectiveVojta.Jacobian.Gluing.Preparation.ec27162_7006_1_1235`, `OAI.NumberTheory.EffectiveVojta.Jacobian.Gluing.Preparation.ec27162_7006_1_1286`, `OAI.NumberTheory.EffectiveVojta.Jacobian.Gluing.Preparation.ec27162_7006_1_1313`, `OAI.NumberTheory.EffectiveVojta.Jacobian.Gluing.Preparation.ec27162_7006_1_1331`, `OAI.NumberTheory.EffectiveVojta.Jacobian.Gluing.Preparation.ec27162_7006_1_1333`, `OAI.NumberTheory.EffectiveVojta.Jacobian.Gluing.Preparation.ec27162_7006_1_1346`, `OAI.NumberTheory.EffectiveVojta.Jacobian.Gluing.Preparation.ec27162_7006_1_1356`, `OAI.NumberTheory.EffectiveVojta.Jacobian.Gluing.Preparation.ec27162_7006_1_1398`, `OAI.NumberTheory.EffectiveVojta.Jacobian.Gluing.Preparation.ec27162_7006_1_1426`, `OAI.NumberTheory.EffectiveVojta.Jacobian.Gluing.Preparation.ec27162_7006_1_1469`, `OAI.NumberTheory.EffectiveVojta.Jacobian.Gluing.Preparation.ec27162_7006_1_1482`, `OAI.NumberTheory.EffectiveVojta.Jacobian.Gluing.Preparation.ec27162_7006_1_1489`, `OAI.NumberTheory.EffectiveVojta.Jacobian.Gluing.Preparation.ec27162_7006_1_1557`, `OAI.NumberTheory.EffectiveVojta.Jacobian.Gluing.Preparation.ec27162_7006_1_1603`, `OAI.NumberTheory.EffectiveVojta.Jacobian.Gluing.Preparation.ec27162_7006_1_1694`, `OAI.NumberTheory.EffectiveVojta.Jacobian.Gluing.Preparation.ec27162_7006_1_1728`, `OAI.NumberTheory.EffectiveVojta.Jacobian.Gluing.Preparation.ec27162_7006_1_1864`, `OAI.NumberTheory.EffectiveVojta.Jacobian.Gluing.Preparation.ec27162_7006_1_1886`, `OAI.NumberTheory.EffectiveVojta.Jacobian.Gluing.Preparation.ec27162_7006_1_385`, `OAI.NumberTheory.EffectiveVojta.Jacobian.Gluing.Preparation.ec27162_7006_1_396`, `OAI.NumberTheory.EffectiveVojta.Jacobian.Gluing.Preparation.ec27162_7006_1_434`, `OAI.NumberTheory.EffectiveVojta.Jacobian.Gluing.Preparation.ec27162_7006_1_453`, `OAI.NumberTheory.EffectiveVojta.Jacobian.Gluing.Preparation.ec27162_7006_1_565`, `OAI.NumberTheory.EffectiveVojta.Jacobian.Gluing.Preparation.ec27162_7006_1_575`, `OAI.NumberTheory.EffectiveVojta.Jacobian.Gluing.Preparation.ec27162_7006_1_583`, `OAI.NumberTheory.EffectiveVojta.Jacobian.Gluing.Preparation.ec27162_7006_1_589`, `OAI.NumberTheory.EffectiveVojta.Jacobian.Gluing.Preparation.ec27162_7006_1_607`, `OAI.NumberTheory.EffectiveVojta.Jacobian.Gluing.Preparation.ec27162_7006_1_613`, `OAI.NumberTheory.EffectiveVojta.Jacobian.Gluing.Preparation.ec27162_7006_1_617`, `OAI.NumberTheory.EffectiveVojta.Jacobian.Gluing.Preparation.ec27162_7006_1_631`, `OAI.NumberTheory.EffectiveVojta.Jacobian.Gluing.Preparation.ec27162_7006_1_648`, `OAI.NumberTheory.EffectiveVojta.Jacobian.Gluing.Preparation.ec27162_7006_1_674`, `OAI.NumberTheory.EffectiveVojta.Jacobian.Gluing.Preparation.ec27162_7006_1_677` and 377 more.
--
--   **Sources.** They come from these modules of lean/OAI/NumberTheory, in whole or in part: [`EffectiveVojta_Jacobian_ShortRows`](https://github.com/openai/math/blob/0a7d702ba75db81ba09de7600adeefcd637588c1/lean/OAI/NumberTheory/EffectiveVojta/Jacobian/ShortRows.lean), [`EffectiveVojta_Obstruction_CongruentLabels`](https://github.com/openai/math/blob/0a7d702ba75db81ba09de7600adeefcd637588c1/lean/OAI/NumberTheory/EffectiveVojta/Obstruction/CongruentLabels.lean), [`EffectiveVojta_Obstruction_ProbeScales`](https://github.com/openai/math/blob/0a7d702ba75db81ba09de7600adeefcd637588c1/lean/OAI/NumberTheory/EffectiveVojta/Obstruction/ProbeScales.lean), [`EffectiveVojta_Obstruction_TaylorProbes`](https://github.com/openai/math/blob/0a7d702ba75db81ba09de7600adeefcd637588c1/lean/OAI/NumberTheory/EffectiveVojta/Obstruction/TaylorProbes.lean).
--
--   **Imports.** It imports the bundles `OAIQ844VE189`, `OAIQ844VE192`, `OAIQ844VE194`, `OAIQ844VE195`, `OAIQ844VE196`, `OAIQ844VE197`, `OAIQ844VE198` and `OAIQ844VE199` of this split.
--
--   **Imported by** (directly, in this split): the bundles `OAIQ844VE224`, `OAIQ844VE225`, `OAIQ844VE226` and `OAIQ844VE227`.
-- source:
--   OpenAI, Vojta's conjecture and strong Bombieri-Lang, OpenAI Math Release, December 11, 2026, https://github.com/openai/math (result family 383; paper: https://github.com/openai/math/blob/0a7d702ba75db81ba09de7600adeefcd637588c1/preprints/Vojtas-conjecture-and-strong-Bombieri-Lang-December-11-2026/paper.pdf; Apache License 2.0); definitions carved from lean/OAI/NumberTheory at commit 0a7d702

import Lean
import Mathlib.Algebra.BigOperators.Expect
import Mathlib.Algebra.FiniteSupport.Basic
import Mathlib.Algebra.Module.ZLattice.Basic
import Mathlib.Algebra.MvPolynomial.Basic
import Mathlib.Algebra.MvPolynomial.CommRing
import Mathlib.Algebra.MvPolynomial.Degrees
import Mathlib.Algebra.MvPolynomial.Equiv
import Mathlib.Algebra.MvPolynomial.Eval
import Mathlib.Algebra.MvPolynomial.Monad
import Mathlib.Algebra.Order.AbsoluteValue.Basic
import Mathlib.Algebra.Order.Archimedean.Real.Basic
import Mathlib.Algebra.Order.BigOperators.Expect
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Algebra.Order.BigOperators.Ring.Finset
import Mathlib.Algebra.Order.Ring.IsNonarchimedean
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
import Mathlib.Analysis.MeanInequalities
import Mathlib.Analysis.Normed.Algebra.Spectrum
import Mathlib.Analysis.Normed.Field.Instances
import Mathlib.Analysis.Normed.Field.WithAbs
import Mathlib.Analysis.Normed.Module.Completion
import Mathlib.Analysis.Normed.Unbundled.RingSeminorm
import Mathlib.Analysis.RCLike.Extend
import Mathlib.Analysis.SpecialFunctions.Log.Base
import Mathlib.Analysis.SpecialFunctions.Log.Basic
import Mathlib.Analysis.SpecialFunctions.Pow.Real
import Mathlib.Analysis.VonNeumannAlgebra.Basic
import Mathlib.Combinatorics.SimpleGraph.Paths
import Mathlib.Combinatorics.Young.YoungDiagram
import Mathlib.Data.Finsupp.Multiset
import Mathlib.Data.Finsupp.Option
import Mathlib.Data.Finsupp.Weight
import Mathlib.Data.List.Nodup
import Mathlib.Data.Matrix.Mul
import Mathlib.Data.Nat.Choose.Basic
import Mathlib.Data.Nat.Choose.Bounds
import Mathlib.Data.Nat.Squarefree
import Mathlib.Data.Real.Basic
import Mathlib.Data.Set.Card
import Mathlib.Data.Sym.Card
import Mathlib.Geometry.Manifold.IsManifold.Basic
import Mathlib.GroupTheory.FreeGroup.Basic
import Mathlib.GroupTheory.OrderOfElement
import Mathlib.LinearAlgebra.Basis.VectorSpace
import Mathlib.LinearAlgebra.Determinant
import Mathlib.LinearAlgebra.Dual.Lemmas
import Mathlib.LinearAlgebra.FiniteDimensional.Basic
import Mathlib.LinearAlgebra.Matrix.AbsoluteValue
import Mathlib.LinearAlgebra.Matrix.Determinant.Basic
import Mathlib.LinearAlgebra.Matrix.GeneralLinearGroup.Defs
import Mathlib.LinearAlgebra.Matrix.Gershgorin
import Mathlib.LinearAlgebra.TensorProduct.Basic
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
import Mathlib.NumberTheory.Chebyshev
import Mathlib.NumberTheory.ClassNumber.AdmissibleAbs
import Mathlib.NumberTheory.ClassNumber.Finite
import Mathlib.NumberTheory.NumberField.Completion.FinitePlace
import Mathlib.NumberTheory.NumberField.Discriminant.Defs
import Mathlib.NumberTheory.NumberField.InfinitePlace.Embeddings
import Mathlib.NumberTheory.NumberField.InfinitePlace.Ramification
import Mathlib.NumberTheory.NumberField.ProductFormula
import Mathlib.NumberTheory.Padics.Complex
import Mathlib.NumberTheory.Padics.ProperSpace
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
import Mathlib.RingTheory.Ideal.Int
import Mathlib.RingTheory.MvPolynomial.Basic
import Mathlib.RingTheory.RamificationInertia.Inertia
import Mathlib.RingTheory.RamificationInertia.Ramification
import Mathlib.RingTheory.Valuation.Integral
import Mathlib.RingTheory.WittVector.Teichmuller
import Mathlib.RingTheory.WittVector.Truncated
import Mathlib.Tactic.DeriveFintype
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import Mathlib.Topology.Algebra.Group.Units
import Mathlib.Topology.Algebra.LinearMapCompletion
import Definitions.hex_fd.hex_d7.Def_OAIQ844VE189
import Definitions.hex_f9.hex_7b.Def_OAIQ844VE192
import Definitions.hex_de.hex_5d.Def_OAIQ844VE194
import Definitions.hex_2f.hex_ef.Def_OAIQ844VE195
import Definitions.hex_2b.hex_0d.Def_OAIQ844VE196
import Definitions.hex_75.hex_ea.Def_OAIQ844VE197
import Definitions.hex_33.hex_76.Def_OAIQ844VE198
import Definitions.hex_53.hex_ec.Def_OAIQ844VE199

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
@[reducible] noncomputable def ec27162_7006_1_385 :
    Nat → Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.neg ec27162_7006_1_350

omit g in
@[reducible] noncomputable def ec27162_7006_1_396 :
    Nat → Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.pos ec27162_7006_1_350

omit g in
@[reducible] noncomputable def ec27162_7006_1_434 :
    Nat :=
  ec27162_7006_1_385 (nat_lit 1)

omit g in
@[reducible] noncomputable def ec27162_7006_1_453 :
    Nat :=
  ec27162_7006_1_396 (nat_lit 1)

omit g in
@[reducible] noncomputable def ec27162_7006_1_565 :
    Nat :=
  ec27162_7006_1_396 ec27162_7006_1_4

omit g in
@[reducible] noncomputable def ec27162_7006_1_575 :
    Nat :=
  ec27162_7006_1_385 ec27162_7006_1_4

omit g in
@[reducible] noncomputable def ec27162_7006_1_583 :
    Nat :=
  Nat.mul (nat_lit 5865) ec27162_7006_1_434

omit g in
@[reducible] noncomputable def ec27162_7006_1_589 :
    Nat :=
  Nat.mul (nat_lit 7) ec27162_7006_1_453

omit g in
@[reducible] noncomputable def ec27162_7006_1_607 :
    Nat :=
  ec27162_7006_1_385 ec27162_7006_1_145

omit g in
@[reducible] noncomputable def ec27162_7006_1_613 :
    Nat :=
  Nat.mul (nat_lit 10) ec27162_7006_1_575

omit g in
@[reducible] noncomputable def ec27162_7006_1_617 :
    Nat :=
  ec27162_7006_1_396 ec27162_7006_1_145

omit g in
@[reducible] noncomputable def ec27162_7006_1_631 :
    Nat :=
  Nat.mul (nat_lit 1) ec27162_7006_1_565

omit g in
@[reducible] noncomputable def ec27162_7006_1_648 :
    Nat :=
  ec27162_7006_1_396 ec27162_7006_1_201

omit g in
@[reducible] noncomputable def ec27162_7006_1_674 :
    Nat :=
  ec27162_7006_1_385 ec27162_7006_1_201

omit g in
@[reducible] noncomputable def ec27162_7006_1_677 :
    Nat :=
  Nat.mul (nat_lit 256) ec27162_7006_1_617

omit g in
@[reducible] noncomputable def ec27162_7006_1_726 :
    Nat → Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.pos ec27162_7006_1_707

omit g in
@[reducible] noncomputable def ec27162_7006_1_728 :
    Nat → Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.neg ec27162_7006_1_707

omit g in
@[reducible] noncomputable def ec27162_7006_1_747 :
    Nat :=
  ec27162_7006_1_728 (nat_lit 1)

omit g in
@[reducible] noncomputable def ec27162_7006_1_748 :
    Nat :=
  ec27162_7006_1_726 (nat_lit 1)

omit g in
@[reducible] noncomputable def ec27162_7006_1_767 :
    Nat :=
  ec27162_7006_1_728 ec27162_7006_1_68

omit g in
@[reducible] noncomputable def ec27162_7006_1_779 :
    Nat :=
  ec27162_7006_1_726 ec27162_7006_1_68

omit g in
@[reducible] noncomputable def ec27162_7006_1_800 :
    Nat :=
  ec27162_7006_1_728 ec27162_7006_1_119

omit g in
@[reducible] noncomputable def ec27162_7006_1_803 :
    Nat :=
  ec27162_7006_1_726 ec27162_7006_1_119

omit g in
theorem ec27162_7006_1_814 :
    ∀ (H : Real) (d : Nat) (x : Real) (t : OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 8) d), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 8) ec27162_7006_1_131 (ec27162_7006_1_711 H) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 8) d) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 8) d x t) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 8) ec27162_7006_1_131 (ec27162_7006_1_711 H)) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg x) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.neg ec27162_7006_1_131 d) :=
  fun (H : Real) ↦ ec27162_7006_1_227 (ec27162_7006_1_711 H)

omit g in
theorem ec27162_7006_1_815 :
    ∀ (H : Real) (d : Nat) (x : Real) (t : OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 8) d), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 8) ec27162_7006_1_131 (ec27162_7006_1_711 H) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 8) d) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 8) d x t) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 8) ec27162_7006_1_131 (ec27162_7006_1_711 H)) x (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.pos ec27162_7006_1_131 d) :=
  fun (H : Real) ↦ ec27162_7006_1_213 (ec27162_7006_1_711 H)

omit g in
theorem ec27162_7006_1_816 :
    ∀ (H : Real), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 8) ec27162_7006_1_131 (ec27162_7006_1_711 H) ec27162_7006_1_131 (ec27162_7006_1_711 H) :=
  fun (H : Real) ↦ ec27162_7006_1_228 (ec27162_7006_1_711 H)

omit g in
@[reducible] noncomputable def ec27162_7006_1_818 :
    Nat :=
  ec27162_7006_1_726 ec27162_7006_1_216

omit g in
@[reducible] noncomputable def ec27162_7006_1_820 :
    Nat :=
  ec27162_7006_1_728 ec27162_7006_1_216

omit g in
theorem ec27162_7006_1_822 :
    ∀ (H : Real), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec27162_7006_1_813 H) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.zero) (@OfNat.ofNat.{0} Nat (nat_lit 0) (instOfNatNat (nat_lit 0))) :=
  fun (H : Real) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.zeroM (ec27162_7006_1_813 H)

omit g in
@[reducible] noncomputable def ec27162_7006_1_856 :
    Nat :=
  Nat.mul (nat_lit 2) ec27162_7006_1_820

omit g in
@[reducible] noncomputable def ec27162_7006_1_863 :
    Nat :=
  ec27162_7006_1_728 ec27162_7006_1_327

omit g in
@[reducible] noncomputable def ec27162_7006_1_866 :
    Nat :=
  ec27162_7006_1_726 ec27162_7006_1_327

omit g in
@[reducible] noncomputable def ec27162_7006_1_869 :
    Nat :=
  Nat.add ec27162_7006_1_613 ec27162_7006_1_589

omit g in
@[reducible] noncomputable def ec27162_7006_1_877 :
    Nat :=
  ec27162_7006_1_726 ec27162_7006_1_450

omit g in
@[reducible] noncomputable def ec27162_7006_1_879 :
    Nat :=
  ec27162_7006_1_728 ec27162_7006_1_450

omit g in
@[reducible] noncomputable def ec27162_7006_1_883 :
    Nat :=
  Nat.add ec27162_7006_1_583 ec27162_7006_1_677

omit g in
@[reducible] noncomputable def ec27162_7006_1_899 :
    Nat :=
  ec27162_7006_1_30 ec27162_7006_1_869

omit g in
@[reducible] noncomputable def ec27162_7006_1_910 :
    Nat :=
  ec27162_7006_1_728 ec27162_7006_1_527

omit g in
@[reducible] noncomputable def ec27162_7006_1_913 :
    Nat :=
  ec27162_7006_1_726 ec27162_7006_1_527

omit g in
@[reducible] noncomputable def ec27162_7006_1_922 :
    Nat :=
  Nat.add ec27162_7006_1_648 ec27162_7006_1_631

omit g in
@[reducible] noncomputable def ec27162_7006_1_931 :
    Nat :=
  ec27162_7006_1_16 ec27162_7006_1_883

omit g in
@[reducible] noncomputable def ec27162_7006_1_945 :
    Nat :=
  ec27162_7006_1_726 ec27162_7006_1_606

omit g in
@[reducible] noncomputable def ec27162_7006_1_946 :
    Nat :=
  ec27162_7006_1_728 ec27162_7006_1_606

omit g in
@[reducible] noncomputable def ec27162_7006_1_969 :
    Nat :=
  ec27162_7006_1_726 ec27162_7006_1_661

omit g in
@[reducible] noncomputable def ec27162_7006_1_971 :
    Nat :=
  ec27162_7006_1_728 ec27162_7006_1_661

omit g in
theorem ec27162_7006_1_998 :
    ∀ (d : Nat) (x : Real) (t : OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 1382920) d), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 1382920) ec27162_7006_1_236 ec27162_7006_1_886 (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 1382920) d) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 1382920) d x t) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 1382920) ec27162_7006_1_236 ec27162_7006_1_886) x (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.pos ec27162_7006_1_236 d) :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.atomP (nat_lit 1382920) ec27162_7006_1_236 ec27162_7006_1_886

omit g in
theorem ec27162_7006_1_999 :
    ∀ (d : Nat) (x : Real) (t : OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 1382920) d), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 1382920) ec27162_7006_1_236 ec27162_7006_1_886 (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 1382920) d) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 1382920) d x t) → @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 1382920) ec27162_7006_1_236 ec27162_7006_1_886 d t :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.tail (nat_lit 1382920) ec27162_7006_1_236 ec27162_7006_1_886

omit g in
theorem ec27162_7006_1_1001 :
    ∀ (d : Nat) (x : Real) (t : OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 1382920) d), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 1382920) ec27162_7006_1_236 ec27162_7006_1_886 (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 1382920) d) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 1382920) d x t) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 1382920) ec27162_7006_1_236 ec27162_7006_1_886) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg x) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.neg ec27162_7006_1_236 d) :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.atomM (nat_lit 1382920) ec27162_7006_1_236 ec27162_7006_1_886

omit g in
theorem ec27162_7006_1_1021 :
    ∀ (k : Nat) (s : Bool) (n : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass ec27162_7006_1_1002 k s → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass ec27162_7006_1_1002 (Nat.mul (Nat.succ n) k) s :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.mul ec27162_7006_1_1002

omit g in
theorem ec27162_7006_1_1024 :
    ∀ (x : Real) (k n : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word ec27162_7006_1_1002 (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg x) k → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word ec27162_7006_1_1002 (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale n x)) (Nat.mul n k) :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.scaleM ec27162_7006_1_1002

omit g in
theorem ec27162_7006_1_1029 :
    ∀ (x : Real) (k n : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word ec27162_7006_1_1002 x k → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word ec27162_7006_1_1002 (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale n x) (Nat.mul n k) :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.scaleP ec27162_7006_1_1002

omit g in
@[reducible] noncomputable def ec27162_7006_1_1088 :
    Nat :=
  Nat.add ec27162_7006_1_767 ec27162_7006_1_748

omit g in
@[reducible] noncomputable def ec27162_7006_1_1100 :
    Nat :=
  Nat.add ec27162_7006_1_747 ec27162_7006_1_803

omit g in
@[reducible] noncomputable def ec27162_7006_1_1118 :
    Nat :=
  ec27162_7006_1_48 ec27162_7006_1_1088

omit g in
@[reducible] noncomputable def ec27162_7006_1_1127 :
    Nat :=
  Nat.add ec27162_7006_1_607 ec27162_7006_1_922

omit g in
@[reducible] noncomputable def ec27162_7006_1_1150 :
    Nat :=
  ec27162_7006_1_48 ec27162_7006_1_1100

omit g in
@[reducible] noncomputable def ec27162_7006_1_1174 :
    Nat :=
  ec27162_7006_1_58 ec27162_7006_1_1127

omit g in
@[reducible] noncomputable def ec27162_7006_1_1178 :
    Nat :=
  Nat.add ec27162_7006_1_800 ec27162_7006_1_818

omit g in
theorem ec27162_7006_1_1195 :
    ∀ (A D κ H c : Real) (S : OAI.NumberTheory.EffectiveVojta.Jacobian.SeedData A D κ H c), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 8) ec27162_7006_1_131 (ec27162_7006_1_1124 A D κ H c S) ec27162_7006_1_131 (ec27162_7006_1_1124 A D κ H c S) :=
  fun (A D κ H c : Real) (S : OAI.NumberTheory.EffectiveVojta.Jacobian.SeedData A D κ H c) ↦ ec27162_7006_1_228 (ec27162_7006_1_1124 A D κ H c S)

omit g in
theorem ec27162_7006_1_1202 :
    ∀ (A D κ H c : Real) (S : OAI.NumberTheory.EffectiveVojta.Jacobian.SeedData A D κ H c) (d : Nat) (x : Real) (t : OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 8) d), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 8) ec27162_7006_1_131 (ec27162_7006_1_1124 A D κ H c S) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 8) d) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 8) d x t) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 8) ec27162_7006_1_131 (ec27162_7006_1_1124 A D κ H c S)) x (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.pos ec27162_7006_1_131 d) :=
  fun (A D κ H c : Real) (S : OAI.NumberTheory.EffectiveVojta.Jacobian.SeedData A D κ H c) ↦ ec27162_7006_1_213 (ec27162_7006_1_1124 A D κ H c S)

omit g in
theorem ec27162_7006_1_1211 :
    ∀ (A D κ H c : Real) (S : OAI.NumberTheory.EffectiveVojta.Jacobian.SeedData A D κ H c) (d : Nat) (x : Real) (t : OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 8) d), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 8) ec27162_7006_1_131 (ec27162_7006_1_1124 A D κ H c S) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 8) d) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 8) d x t) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 8) ec27162_7006_1_131 (ec27162_7006_1_1124 A D κ H c S)) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg x) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.neg ec27162_7006_1_131 d) :=
  fun (A D κ H c : Real) (S : OAI.NumberTheory.EffectiveVojta.Jacobian.SeedData A D κ H c) ↦ ec27162_7006_1_227 (ec27162_7006_1_1124 A D κ H c S)

omit g in
theorem ec27162_7006_1_1221 :
    ∀ (A D κ H c : Real) (S : OAI.NumberTheory.EffectiveVojta.Jacobian.SeedData A D κ H c) (x y : Real) (k l : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec27162_7006_1_1208 A D κ H c S) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg x) k → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec27162_7006_1_1208 A D κ H c S) y l → @LE.le.{0} Real Real.instLE x y → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec27162_7006_1_1208 A D κ H c S) (Nat.add k l) Bool.false :=
  fun (A D κ H c : Real) (S : OAI.NumberTheory.EffectiveVojta.Jacobian.SeedData A D κ H c) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.ofLE (ec27162_7006_1_1208 A D κ H c S)

omit g in
theorem ec27162_7006_1_1222 :
    ∀ (k : Nat) (s : Bool) (n : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass ec27162_7006_1_1199 k s → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass ec27162_7006_1_1199 (Nat.mul (Nat.succ n) k) s :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.mul ec27162_7006_1_1199

omit g in
theorem ec27162_7006_1_1225 :
    ∀ (x y : Real) (k l : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word ec27162_7006_1_1199 (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg x) k → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word ec27162_7006_1_1199 y l → @LT.lt.{0} Real Real.instLT x y → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass ec27162_7006_1_1199 (Nat.add k l) Bool.true :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.ofLT ec27162_7006_1_1199

omit g in
theorem ec27162_7006_1_1227 :
    ∀ (A D κ H c : Real) (S : OAI.NumberTheory.EffectiveVojta.Jacobian.SeedData A D κ H c), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec27162_7006_1_1208 A D κ H c S) OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.zero (@OfNat.ofNat.{0} Nat (nat_lit 0) (instOfNatNat (nat_lit 0))) :=
  fun (A D κ H c : Real) (S : OAI.NumberTheory.EffectiveVojta.Jacobian.SeedData A D κ H c) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.zeroP (ec27162_7006_1_1208 A D κ H c S)

omit g in
theorem ec27162_7006_1_1232 :
    ∀ (k l : Nat) (s t : Bool), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass ec27162_7006_1_1199 k s → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass ec27162_7006_1_1199 l t → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass ec27162_7006_1_1199 (Nat.add k l) (Bool.or s t) :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.sum ec27162_7006_1_1199

omit g in
@[reducible] noncomputable def ec27162_7006_1_1235 :
    Nat :=
  ec27162_7006_1_48 ec27162_7006_1_1178

omit g in
theorem ec27162_7006_1_1239 :
    ∀ (d : Nat) (x : Real) (t : OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 503944) d), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 503944) ec27162_7006_1_186 ec27162_7006_1_1119 (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 503944) d) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 503944) d x t) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 503944) ec27162_7006_1_186 ec27162_7006_1_1119) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg x) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.neg ec27162_7006_1_186 d) :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.atomM (nat_lit 503944) ec27162_7006_1_186 ec27162_7006_1_1119

omit g in
theorem ec27162_7006_1_1248 :
    ∀ (d : Nat) (x : Real) (t : OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 503944) d), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 503944) ec27162_7006_1_186 ec27162_7006_1_1119 (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 503944) d) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 503944) d x t) → @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 503944) ec27162_7006_1_186 ec27162_7006_1_1119 d t :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.tail (nat_lit 503944) ec27162_7006_1_186 ec27162_7006_1_1119

omit g in
theorem ec27162_7006_1_1250 :
    @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 503944) ec27162_7006_1_186 ec27162_7006_1_1119 ec27162_7006_1_186 ec27162_7006_1_1119 :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.full (nat_lit 503944) ec27162_7006_1_186 ec27162_7006_1_1119

omit g in
theorem ec27162_7006_1_1253 :
    ∀ (d : Nat) (x : Real) (t : OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 503944) d), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 503944) ec27162_7006_1_186 ec27162_7006_1_1119 (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 503944) d) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 503944) d x t) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 503944) ec27162_7006_1_186 ec27162_7006_1_1119) x (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.pos ec27162_7006_1_186 d) :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.atomP (nat_lit 503944) ec27162_7006_1_186 ec27162_7006_1_1119

omit g in
theorem ec27162_7006_1_1265 :
    @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 1076) ec27162_7006_1_197 ec27162_7006_1_1116 ec27162_7006_1_197 ec27162_7006_1_1116 :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.full (nat_lit 1076) ec27162_7006_1_197 ec27162_7006_1_1116

omit g in
theorem ec27162_7006_1_1270 :
    ∀ (d : Nat) (x : Real) (t : OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 1076) d), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 1076) ec27162_7006_1_197 ec27162_7006_1_1116 (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 1076) d) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 1076) d x t) → @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 1076) ec27162_7006_1_197 ec27162_7006_1_1116 d t :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.tail (nat_lit 1076) ec27162_7006_1_197 ec27162_7006_1_1116

omit g in
theorem ec27162_7006_1_1277 :
    ∀ (x : Real) (k n : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word ec27162_7006_1_1238 x k → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word ec27162_7006_1_1238 (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale n x) (Nat.mul n k) :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.scaleP ec27162_7006_1_1238

omit g in
theorem ec27162_7006_1_1280 :
    ∀ (x : Real) (k n : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word ec27162_7006_1_1238 (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg x) k → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word ec27162_7006_1_1238 (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale n x)) (Nat.mul n k) :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.scaleM ec27162_7006_1_1238

omit g in
@[reducible] noncomputable def ec27162_7006_1_1286 :
    Nat :=
  Nat.add ec27162_7006_1_779 ec27162_7006_1_945

omit g in
@[reducible] noncomputable def ec27162_7006_1_1313 :
    Nat :=
  Nat.add ec27162_7006_1_863 ec27162_7006_1_877

omit g in
@[reducible] noncomputable def ec27162_7006_1_1331 :
    Nat :=
  Nat.add ec27162_7006_1_856 ec27162_7006_1_913

omit g in
@[reducible] noncomputable def ec27162_7006_1_1333 :
    Nat :=
  Nat.add ec27162_7006_1_910 ec27162_7006_1_866

omit g in
@[reducible] noncomputable def ec27162_7006_1_1346 :
    Nat :=
  ec27162_7006_1_48 ec27162_7006_1_1313

omit g in
@[reducible] noncomputable def ec27162_7006_1_1356 :
    Nat :=
  ec27162_7006_1_48 ec27162_7006_1_1333

omit g in
theorem ec27162_7006_1_1371 :
    ∀ (H : Real), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 8) ec27162_7006_1_131 (ec27162_7006_1_711 H) ec27162_7006_1_8 (ec27162_7006_1_470 H) :=
  fun (H : Real) ↦ ec27162_7006_1_189 (ec27162_7006_1_711 H) ec27162_7006_1_8 (ec27162_7006_1_56 H) (ec27162_7006_1_470 H) (ec27162_7006_1_816 H)

omit g in
@[reducible] noncomputable def ec27162_7006_1_1398 :
    Nat :=
  Nat.add ec27162_7006_1_946 ec27162_7006_1_969

omit g in
@[reducible] noncomputable def ec27162_7006_1_1426 :
    Nat :=
  ec27162_7006_1_48 ec27162_7006_1_1398

omit g in
@[reducible] noncomputable def ec27162_7006_1_1469 :
    Nat :=
  Nat.add ec27162_7006_1_931 ec27162_7006_1_1174

omit g in
@[reducible] noncomputable def ec27162_7006_1_1482 :
    Nat :=
  Nat.add ec27162_7006_1_879 ec27162_7006_1_1286

omit g in
@[reducible] noncomputable def ec27162_7006_1_1489 :
    Nat :=
  ec27162_7006_1_48 ec27162_7006_1_1482

omit g in
@[reducible] noncomputable def ec27162_7006_1_1557 :
    Nat :=
  Nat.add ec27162_7006_1_1118 ec27162_7006_1_1235

omit g in
theorem ec27162_7006_1_1572 :
    @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 1382920) ec27162_7006_1_236 ec27162_7006_1_886 ec27162_7006_1_127 ec27162_7006_1_731 :=
  ec27162_7006_1_999 ec27162_7006_1_127 ec27162_7006_1_97 ec27162_7006_1_731 ec27162_7006_1_1005

omit g in
@[reducible] noncomputable def ec27162_7006_1_1603 :
    Nat :=
  Nat.add ec27162_7006_1_1150 ec27162_7006_1_1331

omit g in
@[reducible] noncomputable def ec27162_7006_1_1694 :
    Nat :=
  Nat.add ec27162_7006_1_1356 ec27162_7006_1_1426

omit g in
@[reducible] noncomputable def ec27162_7006_1_1728 :
    Nat :=
  Nat.add ec27162_7006_1_1346 ec27162_7006_1_1489

omit g in
theorem ec27162_7006_1_1732 :
    @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 503944) ec27162_7006_1_186 ec27162_7006_1_1119 ec27162_7006_1_147 ec27162_7006_1_730 :=
  ec27162_7006_1_1248 ec27162_7006_1_147 ec27162_7006_1_740 ec27162_7006_1_730 ec27162_7006_1_1250

omit g in
theorem ec27162_7006_1_1733 :
    @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 1076) ec27162_7006_1_197 ec27162_7006_1_1116 ec27162_7006_1_128 ec27162_7006_1_961 :=
  ec27162_7006_1_1270 ec27162_7006_1_128 ec27162_7006_1_89 ec27162_7006_1_961 ec27162_7006_1_1265

omit g in
theorem ec27162_7006_1_1737 :
    @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 1382920) ec27162_7006_1_236 ec27162_7006_1_886 ec27162_7006_1_61 ec27162_7006_1_312 :=
  ec27162_7006_1_999 ec27162_7006_1_61 ec27162_7006_1_157 ec27162_7006_1_312 ec27162_7006_1_1572

omit g in
theorem ec27162_7006_1_1841 :
    @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 503944) ec27162_7006_1_186 ec27162_7006_1_1119 ec27162_7006_1_26 ec27162_7006_1_416 :=
  ec27162_7006_1_1248 ec27162_7006_1_26 ec27162_7006_1_97 ec27162_7006_1_416 ec27162_7006_1_1732

omit g in
@[reducible] noncomputable def ec27162_7006_1_1864 :
    Nat :=
  Nat.add ec27162_7006_1_1557 ec27162_7006_1_1694

omit g in
theorem ec27162_7006_1_1867 :
    @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 1076) ec27162_7006_1_197 ec27162_7006_1_1116 ec27162_7006_1_50 ec27162_7006_1_420 :=
  ec27162_7006_1_1270 ec27162_7006_1_50 ec27162_7006_1_740 ec27162_7006_1_420 ec27162_7006_1_1733

omit g in
@[reducible] noncomputable def ec27162_7006_1_1886 :
    Nat :=
  Nat.add ec27162_7006_1_1728 ec27162_7006_1_1603

/-! ## Lift -/

end OAI.NumberTheory.EffectiveVojta.Jacobian.Gluing.Preparation
end
end

section
-- module Solutions.OAIQ844VE.EffectiveVojta_Obstruction_ProbeScales
attribute [-instance] _root_.AlgebraicGeometry.AffineSpace.instSmoothOverSchemeInferInstanceOverClass_solutions _root_.AlgebraicGeometry.IsSchemeTheoreticallyDominant.instToImage_solutions _root_.AlgebraicGeometry.Scheme.IdealSheafData.instIsIntegralSubschemeVanishingIdealClosureCarrierCarrierCommRingCatSingletonSet_solutions _root_.AlgebraicGeometry.Scheme.IdealSheafData.instIsReducedSubschemeVanishingIdeal_solutions _root_.AlgebraicGeometry.flat_fromSpecStalk _root_.DualNumber.localRing _root_.OAI.NumberTheory.EffectiveVojta.ManySortedModel.instLinearOrderN _root_.OAI.NumberTheory.EffectiveVojta.ManySortedModel.instLinearOrderQ _root_.OAI.NumberTheory.EffectiveVojta.ManySortedModel.instLinearOrderR _root_.OAI.NumberTheory.EffectiveVojta.ManySortedModel.instLinearOrderZ _root_.OAI.NumberTheory.Transcendence.Deep.instPreservesLimitsOfShapeArrowLeftFunc_solutions _root_.OAI.NumberTheory.Transcendence.Deep.instPreservesLimitsOfShapeArrowRightFunc_solutions _root_.OAI.NumberTheory.Transcendence.GA.Piece.instNatCastDeg0 _root_.OAI.NumberTheory.Transcendence.GA.Piece.instOneDeg0
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

/-!
# Parameter choices

From glued data at height `H` with digit width `H/K`, we set up the scale of the
obstruction at a slightly larger height `height = 4 C H`.

We interpose `R = exp exp K` (controls dimension and log norms), and use a very large
power of two `Q` and channel count `n = Q²`. The resulting hierarchy is roughly

`C ≪ K ≪ R ≪ n ≤ size ≪ H`.

In particular there is room for all the simulation primes, with log sizes on a very
small but controlled scale relative to `height`.
-/

section
noncomputable section

namespace OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement

open Real (exp)

variable (g : JetAgreement)

theorem ec26791_2786_1_562 :
    ∀ (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec26791_2786_1_456 g) (Nat.add ec26791_2786_1_340 ec26791_2786_1_362) (Bool.or Bool.false Bool.false) :=
  fun (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) ↦ ec26791_2786_1_465 g ec26791_2786_1_340 ec26791_2786_1_362 Bool.false Bool.false (ec26791_2786_1_461 g ec26791_2786_1_335 Bool.false (nat_lit 12799) (ec26791_2786_1_464 g (ec26791_2786_1_156 g) (ec26791_2786_1_25 g) ec26791_2786_1_216 ec26791_2786_1_236 (ec26791_2786_1_457 g ec26791_2786_1_111 (ec26791_2786_1_156 g) ec26791_2786_1_355 (ec26791_2786_1_528 g)) (ec26791_2786_1_460 g ec26791_2786_1_145 (ec26791_2786_1_25 g) (ec26791_2786_1_417 g) (ec26791_2786_1_518 g)) (OAI.NumberTheory.Transcendence.Arith.Scl.liftLe Bool.true (ec26791_2786_1_137 g) (OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement.K g) (OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement.K_big g) (ec26791_2786_1_521 g)))) (ec26791_2786_1_461 g ec26791_2786_1_356 Bool.false (nat_lit 127) (ec26791_2786_1_464 g (ec26791_2786_1_154 g) (ec26791_2786_1_32 g) ec26791_2786_1_222 ec26791_2786_1_246 (ec26791_2786_1_457 g ec26791_2786_1_134 (ec26791_2786_1_154 g) (ec26791_2786_1_396 g) (ec26791_2786_1_525 g)) (ec26791_2786_1_460 g ec26791_2786_1_160 (ec26791_2786_1_32 g) (ec26791_2786_1_448 g) (ec26791_2786_1_458 g)) (OAI.NumberTheory.Transcendence.Arith.Scl.liftLe Bool.true (ec26791_2786_1_143 g) (OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement.R g) (OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement.R_big g) (ec26791_2786_1_522 g))))

theorem ec26791_2786_1_638 :
    ∀ (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec26791_2786_1_456 g) (Nat.add ec26791_2786_1_408 ec26791_2786_1_415) (Bool.or Bool.false Bool.false) :=
  fun (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) ↦ ec26791_2786_1_581 g (ec26791_2786_1_562 g)

theorem ec26791_2786_1_713 :
    ∀ (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec26791_2786_1_456 g) (Nat.add ec26791_2786_1_442 ec26791_2786_1_470) (Bool.or Bool.false Bool.false) :=
  fun (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) ↦ ec26791_2786_1_671 g (ec26791_2786_1_638 g)

theorem ec26791_2786_1_741 :
    ∀ (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement), Not (@LE.le.{0} Real Real.instLE (OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement.C g) (OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement.R g)) → False :=
  fun (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) (h : Not (@LE.le.{0} Real Real.instLE (OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement.C g) (OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement.R g))) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.finish (nat_lit 462937648) ec26791_2786_1_163 (ec26791_2786_1_452 g) (Nat.add ec26791_2786_1_478 ec26791_2786_1_485) (ec26791_2786_1_465 g ec26791_2786_1_478 ec26791_2786_1_485 Bool.true Bool.false (ec26791_2786_1_465 g ec26791_2786_1_425 ec26791_2786_1_445 Bool.true Bool.false (ec26791_2786_1_465 g ec26791_2786_1_359 ec26791_2786_1_365 Bool.true Bool.true (ec26791_2786_1_461 g ec26791_2786_1_348 Bool.true (nat_lit 127) (ec26791_2786_1_463 g (ec26791_2786_1_32 g) (ec26791_2786_1_29 g) ec26791_2786_1_248 ec26791_2786_1_221 (ec26791_2786_1_457 g ec26791_2786_1_160 (ec26791_2786_1_32 g) (ec26791_2786_1_448 g) (ec26791_2786_1_458 g)) (ec26791_2786_1_527 g) (OAI.NumberTheory.Transcendence.Arith.Scl.liftLt Bool.true (OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement.R g) (OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement.C g) (OAI.NumberTheory.Transcendence.Arith.Scl.Asym.realNLe (OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement.C g) (OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement.R g) h) (OAI.NumberTheory.Transcendence.Arith.Scl.chainSW OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.zero (ec26791_2786_1_143 g) (OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement.R g) (ec26791_2786_1_522 g) (OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement.R_big g))))) (ec26791_2786_1_572 g)) (ec26791_2786_1_600 g)) (ec26791_2786_1_713 g)) (@Eq.refl.{1} Bool Bool.true)

theorem ec26791_2786_1_742 :
    ∀ (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement), @LE.le.{0} Real Real.instLE (OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement.C g) (OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement.R g) :=
  fun (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) ↦ @Classical.byContradiction (@LE.le.{0} Real Real.instLE (OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement.C g) (OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement.R g)) (ec26791_2786_1_741 g)

theorem ec26791_2786_1_743 :
    ∀ (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement), @LE.le.{0} Real Real.instLE ec26791_2786_1_78 (OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement.R g) :=
  fun (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) ↦ ec26791_2786_1_87 (OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement.C g) (OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement.R g) (ec26791_2786_1_87 ec26791_2786_1_205 (OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement.C g) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.eqGe ec26791_2786_1_205 ec26791_2786_1_78 ec26791_2786_1_308) (OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement.hC g)) (ec26791_2786_1_742 g)

theorem ec26791_2786_1_744 :
    ∀ (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement), @LE.le.{0} Real Real.instLE (OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement.R g) (ec26791_2786_1_48 g) → @LE.le.{0} Real Real.instLE ec26791_2786_1_78 (ec26791_2786_1_48 g) :=
  fun (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) ↦ ec26791_2786_1_87 (OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement.R g) (ec26791_2786_1_48 g) (ec26791_2786_1_743 g)

theorem ec26791_2786_1_745 :
    ∀ (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement), @LE.le.{0} Real Real.instLE ec26791_2786_1_78 (ec26791_2786_1_48 g) :=
  fun (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) ↦ ec26791_2786_1_744 g (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.eqGe (ec26791_2786_1_48 g) (OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement.R g) (ec26791_2786_1_22 g))

theorem ec26791_2786_1_746 :
    ∀ (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec26791_2786_1_314 g) (Nat.add ec26791_2786_1_117 ec26791_2786_1_135) Bool.false :=
  fun (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) ↦ ec26791_2786_1_320 g ec26791_2786_1_78 (ec26791_2786_1_48 g) ec26791_2786_1_117 ec26791_2786_1_135 (ec26791_2786_1_319 g ec26791_2786_1_55 ec26791_2786_1_94 (nat_lit 10000000000) (ec26791_2786_1_316 g (nat_lit 1) ec26791_2786_1_55 (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.nil (nat_lit 400000002640)) (ec26791_2786_1_477 g))) (ec26791_2786_1_311 g ec26791_2786_1_71 (ec26791_2786_1_48 g) ec26791_2786_1_255 (ec26791_2786_1_313 g)) (ec26791_2786_1_745 g)

theorem ec26791_2786_1_747 :
    ∀ (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec26791_2786_1_314 g) (Nat.mul (Nat.succ (nat_lit 9)) ec26791_2786_1_189) Bool.false :=
  fun (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) ↦ ec26791_2786_1_322 g ec26791_2786_1_189 Bool.false (nat_lit 9) (ec26791_2786_1_746 g)

theorem ec26791_2786_1_748 :
    ∀ (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec26791_2786_1_314 g) ec26791_2786_1_129 Bool.true → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec26791_2786_1_314 g) (Nat.add ec26791_2786_1_200 ec26791_2786_1_129) (Bool.or Bool.false Bool.true) :=
  fun (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) ↦ ec26791_2786_1_321 g ec26791_2786_1_200 ec26791_2786_1_129 Bool.false Bool.true (ec26791_2786_1_747 g)

theorem ec26791_2786_1_750 :
    ∀ (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement), @LT.lt.{0} Real Real.instLT OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.zero (OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement.R g) :=
  fun (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.chainSW OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.zero (OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement.C g) (OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement.R g) (ec26791_2786_1_520 g) (ec26791_2786_1_742 g)

theorem ec26791_2786_1_751 :
    ∀ (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement), @LE.le.{0} Real Real.instLE OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.zero (OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement.R g) :=
  fun (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.weaken OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.zero (OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement.R g) (ec26791_2786_1_750 g)

theorem ec26791_2786_1_752 :
    ∀ (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement), @Eq.{1} Real (@Max.max.{0} Real Real.instMax (OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement.R g) ec26791_2786_1_58) (OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement.R g) :=
  fun (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) ↦ (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.max_rules (OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement.R g) ec26791_2786_1_58).2.2.2 (ec26791_2786_1_751 g)

theorem ec26791_2786_1_753 :
    ∀ (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement), @LE.le.{0} Real Real.instLE (OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement.R g) (ec26791_2786_1_119 g) → @LT.lt.{0} Real Real.instLT OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.zero (ec26791_2786_1_119 g) :=
  fun (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.chainSW OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.zero (OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement.R g) (ec26791_2786_1_119 g) (ec26791_2786_1_750 g)

theorem ec26791_2786_1_754 :
    ∀ (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement), @LT.lt.{0} Real Real.instLT OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.zero (ec26791_2786_1_119 g) :=
  fun (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) ↦ ec26791_2786_1_753 g (ec26791_2786_1_17 g).1

theorem ec26791_2786_1_755 :
    ∀ (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec26791_2786_1_314 g) (Nat.add ec26791_2786_1_200 ec26791_2786_1_129) (Bool.or Bool.false Bool.true) :=
  fun (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) ↦ ec26791_2786_1_748 g (ec26791_2786_1_322 g ec26791_2786_1_112 Bool.true (nat_lit 99999999551) (ec26791_2786_1_317 g OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.zero ec26791_2786_1_55 (nat_lit 0) ec26791_2786_1_100 (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.zeroM (ec26791_2786_1_314 g)) (ec26791_2786_1_483 g) OAI.NumberTheory.Transcendence.Arith.Scl.Rules.one_rule))

theorem ec26791_2786_1_756 :
    ∀ (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement), @LT.lt.{0} Real Real.instLT ec26791_2786_1_159 ec26791_2786_1_76 → @LT.lt.{0} Real Real.instLT (ec26791_2786_1_195 g) (ec26791_2786_1_130 g) :=
  fun (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Project.posLt (ec26791_2786_1_119 g) ec26791_2786_1_159 ec26791_2786_1_76 (ec26791_2786_1_195 g) (ec26791_2786_1_130 g) (ec26791_2786_1_125 g (nat_lit 10) ec26791_2786_1_149 (ec26791_2786_1_184 g) (OAI.NumberTheory.Transcendence.Arith.Scl.Monomial.Proof.join (ec26791_2786_1_152 g ec26791_2786_1_149) (ec26791_2786_1_184 g) (ec26791_2786_1_267 g) (ec26791_2786_1_451 g) (ec26791_2786_1_451 g))) (ec26791_2786_1_125 g (nat_lit 7) ec26791_2786_1_55 (ec26791_2786_1_119 g) (OAI.NumberTheory.Transcendence.Arith.Scl.Monomial.Proof.join (ec26791_2786_1_167 g) (ec26791_2786_1_119 g) (ec26791_2786_1_167 g) (ec26791_2786_1_127 g ec26791_2786_1_55 (ec26791_2786_1_167 g) ec26791_2786_1_55 (ec26791_2786_1_167 g) (ec26791_2786_1_123 g) (OAI.NumberTheory.Transcendence.Arith.Scl.Monomial.Proof.rfl' ec26791_2786_1_55) (ec26791_2786_1_172 g)) (ec26791_2786_1_123 g))) (ec26791_2786_1_754 g)

theorem ec26791_2786_1_757 :
    ∀ (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement), @LT.lt.{0} Real Real.instLT (ec26791_2786_1_195 g) (ec26791_2786_1_130 g) :=
  fun (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) ↦ ec26791_2786_1_756 g ec26791_2786_1_499

theorem ec26791_2786_1_758 :
    ∀ (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec26791_2786_1_314 g) (Nat.add ec26791_2786_1_262 ec26791_2786_1_253) (Bool.or Bool.true Bool.true) :=
  fun (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) ↦ ec26791_2786_1_321 g ec26791_2786_1_262 ec26791_2786_1_253 Bool.true Bool.true (ec26791_2786_1_321 g ec26791_2786_1_136 ec26791_2786_1_198 Bool.false Bool.true (ec26791_2786_1_322 g ec26791_2786_1_124 Bool.false (nat_lit 9) (ec26791_2786_1_320 g ec26791_2786_1_77 OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.zero ec26791_2786_1_110 (nat_lit 0) (ec26791_2786_1_316 g ec26791_2786_1_10 ec26791_2786_1_77 ec26791_2786_1_95 (ec26791_2786_1_469 g)) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.zeroP (ec26791_2786_1_314 g)) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.eqLe ec26791_2786_1_77 OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.zero (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.log_one_rule Bool.false)))) (ec26791_2786_1_322 g ec26791_2786_1_188 Bool.true (nat_lit 63) (ec26791_2786_1_317 g ec26791_2786_1_159 ec26791_2786_1_76 ec26791_2786_1_131 ec26791_2786_1_114 (ec26791_2786_1_319 g ec26791_2786_1_149 ec26791_2786_1_122 (nat_lit 10) (ec26791_2786_1_316 g ec26791_2786_1_42 ec26791_2786_1_149 ec26791_2786_1_162 (ec26791_2786_1_433 g))) (ec26791_2786_1_323 g ec26791_2786_1_55 ec26791_2786_1_100 (nat_lit 7) (ec26791_2786_1_483 g)) ec26791_2786_1_499))) (ec26791_2786_1_755 g)

theorem ec26791_2786_1_759 :
    ∀ (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement), @LT.lt.{0} Real Real.instLT ec26791_2786_1_190 (ec26791_2786_1_48 g) :=
  fun (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.concludeLT (nat_lit 400000002640) ec26791_2786_1_84 (ec26791_2786_1_286 g) (Nat.add ec26791_2786_1_262 ec26791_2786_1_253) ec26791_2786_1_190 (ec26791_2786_1_48 g) (Nat.add ec26791_2786_1_113 ec26791_2786_1_132) (ec26791_2786_1_92 ec26791_2786_1_71) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.addP (ec26791_2786_1_314 g) ec26791_2786_1_77 ec26791_2786_1_161 ec26791_2786_1_113 ec26791_2786_1_132 (ec26791_2786_1_311 g ec26791_2786_1_10 ec26791_2786_1_77 ec26791_2786_1_95 (ec26791_2786_1_469 g)) (ec26791_2786_1_323 g ec26791_2786_1_149 ec26791_2786_1_121 (nat_lit 64) (ec26791_2786_1_311 g ec26791_2786_1_42 ec26791_2786_1_149 ec26791_2786_1_162 (ec26791_2786_1_433 g)))) (ec26791_2786_1_316 g ec26791_2786_1_71 (ec26791_2786_1_48 g) ec26791_2786_1_255 (ec26791_2786_1_313 g)) (nat_lit 9) (@Eq.refl.{1} Bool Bool.true) (ec26791_2786_1_758 g)

theorem ec26791_2786_1_760 :
    ∀ (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement), OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.le (ec26791_2786_1_3 g) ec26791_2786_1_72 → False :=
  fun (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.revLe (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.le (ec26791_2786_1_3 g) ec26791_2786_1_72) (ec26791_2786_1_48 g) ec26791_2786_1_190 (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.compareLe Bool.false Bool.false Bool.false (nat_lit 0) (nat_lit 64) (ec26791_2786_1_3 g) ec26791_2786_1_55 (ec26791_2786_1_21 g)) (ec26791_2786_1_759 g)

theorem ec26791_2786_1_761 :
    ∀ (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement), @LT.lt.{0} Real Real.instLT ec26791_2786_1_72 (ec26791_2786_1_3 g) :=
  fun (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.notLe (ec26791_2786_1_3 g) ec26791_2786_1_72 (ec26791_2786_1_760 g)

theorem ec26791_2786_1_762 :
    ∀ (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec26791_2786_1_503 g) (Nat.add ec26791_2786_1_357 ec26791_2786_1_360) Bool.true :=
  fun (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) ↦ ec26791_2786_1_555 g (ec26791_2786_1_757 g)

theorem ec26791_2786_1_763 :
    ∀ (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec26791_2786_1_503 g) (Nat.mul (Nat.succ (nat_lit 134217727)) ec26791_2786_1_416) Bool.true :=
  fun (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) ↦ ec26791_2786_1_510 g ec26791_2786_1_416 Bool.true (nat_lit 134217727) (ec26791_2786_1_762 g)

theorem ec26791_2786_1_766 :
    ∀ (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec26791_2786_1_503 g) (Nat.add ec26791_2786_1_270 ec26791_2786_1_272) Bool.false :=
  fun (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) ↦ ec26791_2786_1_710 g (ec26791_2786_1_742 g)

theorem ec26791_2786_1_767 :
    ∀ (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec26791_2786_1_503 g) (Nat.mul (Nat.succ (nat_lit 8191999)) ec26791_2786_1_371) Bool.false :=
  fun (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) ↦ ec26791_2786_1_510 g ec26791_2786_1_371 Bool.false (nat_lit 8191999) (ec26791_2786_1_766 g)

theorem ec26791_2786_1_768 :
    ∀ (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec26791_2786_1_503 g) ec26791_2786_1_447 Bool.false → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec26791_2786_1_503 g) (Nat.add ec26791_2786_1_374 ec26791_2786_1_447) (Bool.or Bool.false Bool.false) :=
  fun (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) ↦ ec26791_2786_1_509 g ec26791_2786_1_374 ec26791_2786_1_447 Bool.false Bool.false (ec26791_2786_1_767 g)

theorem ec26791_2786_1_770 :
    ∀ (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec26791_2786_1_503 g) (Nat.add ec26791_2786_1_247 ec26791_2786_1_272) Bool.false :=
  fun (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) ↦ ec26791_2786_1_715 g (ec26791_2786_1_752 g)

theorem ec26791_2786_1_772 :
    ∀ (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec26791_2786_1_503 g) (Nat.mul (Nat.succ (nat_lit 939524095)) ec26791_2786_1_367) Bool.false :=
  fun (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) ↦ ec26791_2786_1_510 g ec26791_2786_1_367 Bool.false (nat_lit 939524095) (ec26791_2786_1_770 g)

theorem ec26791_2786_1_774 :
    ∀ (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec26791_2786_1_503 g) ec26791_2786_1_404 Bool.true → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec26791_2786_1_503 g) (Nat.add ec26791_2786_1_369 ec26791_2786_1_404) (Bool.or Bool.false Bool.true) :=
  fun (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) ↦ ec26791_2786_1_509 g ec26791_2786_1_369 ec26791_2786_1_404 Bool.false Bool.true (ec26791_2786_1_772 g)

theorem ec26791_2786_1_777 :
    ∀ (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec26791_2786_1_503 g) (Nat.add ec26791_2786_1_374 ec26791_2786_1_447) (Bool.or Bool.false Bool.false) :=
  fun (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) ↦ ec26791_2786_1_768 g (ec26791_2786_1_740 g)

theorem ec26791_2786_1_778 :
    ∀ (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec26791_2786_1_503 g) (Nat.add ec26791_2786_1_369 ec26791_2786_1_404) (Bool.or Bool.false Bool.true) :=
  fun (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) ↦ ec26791_2786_1_774 g (ec26791_2786_1_749 g)

theorem ec26791_2786_1_779 :
    ∀ (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec26791_2786_1_503 g) ec26791_2786_1_473 Bool.false → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec26791_2786_1_503 g) (Nat.add ec26791_2786_1_449 ec26791_2786_1_473) (Bool.or Bool.true Bool.false) :=
  fun (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) ↦ ec26791_2786_1_509 g ec26791_2786_1_449 ec26791_2786_1_473 Bool.true Bool.false (ec26791_2786_1_778 g)

theorem ec26791_2786_1_781 :
    ∀ (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec26791_2786_1_503 g) (Nat.add ec26791_2786_1_449 ec26791_2786_1_473) (Bool.or Bool.true Bool.false) :=
  fun (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) ↦ ec26791_2786_1_779 g (ec26791_2786_1_777 g)

theorem ec26791_2786_1_782 :
    ∀ (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec26791_2786_1_503 g) ec26791_2786_1_498 Bool.false → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec26791_2786_1_503 g) (Nat.add ec26791_2786_1_488 ec26791_2786_1_498) (Bool.or Bool.true Bool.false) :=
  fun (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) ↦ ec26791_2786_1_509 g ec26791_2786_1_488 ec26791_2786_1_498 Bool.true Bool.false (ec26791_2786_1_781 g)

theorem ec26791_2786_1_783 :
    ∀ (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec26791_2786_1_503 g) (Nat.add ec26791_2786_1_488 ec26791_2786_1_498) (Bool.or Bool.true Bool.false) :=
  fun (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) ↦ ec26791_2786_1_782 g (ec26791_2786_1_765 g)

theorem ec26791_2786_1_784 :
    ∀ (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec26791_2786_1_503 g) ec26791_2786_1_524 Bool.true → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec26791_2786_1_503 g) (Nat.add ec26791_2786_1_523 ec26791_2786_1_524) (Bool.or Bool.true Bool.true) :=
  fun (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) ↦ ec26791_2786_1_509 g ec26791_2786_1_523 ec26791_2786_1_524 Bool.true Bool.true (ec26791_2786_1_783 g)

end OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement
end
end
end

section
-- module Solutions.OAIQ844VE.EffectiveVojta_Obstruction_CongruentLabels
attribute [-instance] _root_.AlgebraicGeometry.AffineSpace.instSmoothOverSchemeInferInstanceOverClass_solutions _root_.AlgebraicGeometry.IsSchemeTheoreticallyDominant.instToImage_solutions _root_.AlgebraicGeometry.Scheme.IdealSheafData.instIsIntegralSubschemeVanishingIdealClosureCarrierCarrierCommRingCatSingletonSet_solutions _root_.AlgebraicGeometry.Scheme.IdealSheafData.instIsReducedSubschemeVanishingIdeal_solutions _root_.AlgebraicGeometry.flat_fromSpecStalk _root_.DualNumber.localRing _root_.OAI.NumberTheory.Transcendence.Deep.instPreservesLimitsOfShapeArrowLeftFunc_solutions _root_.OAI.NumberTheory.Transcendence.Deep.instPreservesLimitsOfShapeArrowRightFunc_solutions _root_.OAI.NumberTheory.Transcendence.GA.Piece.instMulDeg0 _root_.OAI.NumberTheory.Transcendence.GA.Piece.instNatCastDeg0 _root_.OAI.NumberTheory.Transcendence.GA.Piece.instOneDeg0
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

/-!
# Choosing helpers

Construction of the fixed inputs for the obstruction. The helpers are chosen only once:
there is no dependence here on the probe degree parameter or on the auxiliary Witt prime.
-/

noncomputable section

namespace OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement

open Real (exp log)

variable (g : JetAgreement)

@[reducible] noncomputable def ec56481_1645_1_70 :
    Nat :=
  ec56481_1645_1_61 (nat_lit 1)

@[reducible] noncomputable def ec56481_1645_1_83 :
    Nat :=
  Nat.add (nat_lit 0) ec56481_1645_1_70

@[reducible] noncomputable def ec56481_1645_1_89 :
    Nat :=
  ec56481_1645_1_81 (nat_lit 1)

@[reducible] noncomputable def ec56481_1645_1_92 :
    Nat :=
  ec56481_1645_1_61 ec56481_1645_1_7

@[reducible] noncomputable def ec56481_1645_1_93 :
    Nat :=
  ec56481_1645_1_80 (nat_lit 1)

@[reducible] noncomputable def ec56481_1645_1_102 :
    Nat :=
  ec56481_1645_1_81 ec56481_1645_1_3

@[reducible] noncomputable def ec56481_1645_1_106 :
    Nat :=
  ec56481_1645_1_80 ec56481_1645_1_3

@[reducible] noncomputable def ec56481_1645_1_113 :
    Nat :=
  Nat.mul (nat_lit 2) ec56481_1645_1_102

@[reducible] noncomputable def ec56481_1645_1_114 :
    Nat :=
  ec56481_1645_1_80 ec56481_1645_1_34

@[reducible] noncomputable def ec56481_1645_1_121 :
    Nat :=
  ec56481_1645_1_80 ec56481_1645_1_54

@[reducible] noncomputable def ec56481_1645_1_124 :
    Nat :=
  ec56481_1645_1_81 ec56481_1645_1_54

@[reducible] noncomputable def ec56481_1645_1_147 :
    Nat :=
  Nat.add ec56481_1645_1_107 ec56481_1645_1_70

@[reducible] noncomputable def ec56481_1645_1_151 :
    Nat :=
  Nat.add ec56481_1645_1_95 ec56481_1645_1_92

@[reducible] noncomputable def ec56481_1645_1_158 :
    Nat :=
  Nat.add ec56481_1645_1_93 ec56481_1645_1_106

@[reducible] noncomputable def ec56481_1645_1_176 :
    Nat :=
  Nat.add ec56481_1645_1_113 ec56481_1645_1_114

@[reducible] noncomputable def ec56481_1645_1_190 :
    Nat :=
  Nat.add ec56481_1645_1_112 ec56481_1645_1_121

@[reducible] noncomputable def ec56481_1645_1_203 :
    Nat :=
  Nat.add ec56481_1645_1_83 ec56481_1645_1_151

@[reducible] noncomputable def ec56481_1645_1_206 :
    Nat :=
  Nat.add ec56481_1645_1_84 ec56481_1645_1_147

@[reducible] noncomputable def ec56481_1645_1_211 :
    Nat :=
  ec56481_1645_1_8 ec56481_1645_1_190

@[reducible] noncomputable def ec56481_1645_1_250 :
    Nat :=
  Nat.add ec56481_1645_1_124 ec56481_1645_1_158

@[reducible] noncomputable def ec56481_1645_1_269 :
    Nat :=
  ec56481_1645_1_8 ec56481_1645_1_250

@[reducible] noncomputable def ec56481_1645_1_395 :
    Nat :=
  Nat.add ec56481_1645_1_269 ec56481_1645_1_176

theorem ec56481_1645_1_686 :
    ∀ (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement), @LT.lt.{0} Real Real.instLT OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.zero (OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement.R g) :=
  fun (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.chainSW OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.zero ec56481_1645_1_214 (OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement.R g) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.concludeLT (nat_lit 40000000004) ec56481_1645_1_35 ec56481_1645_1_311 (Nat.add ec56481_1645_1_99 ec56481_1645_1_130) OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.zero ec56481_1645_1_214 (nat_lit 0) ec56481_1645_1_69 (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.zeroP ec56481_1645_1_342) (ec56481_1645_1_335 ec56481_1645_1_4 ec56481_1645_1_214 ec56481_1645_1_94 ec56481_1645_1_338) (nat_lit 0) (@Eq.refl.{1} Bool Bool.true) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.sum ec56481_1645_1_342 ec56481_1645_1_99 ec56481_1645_1_130 Bool.true Bool.false (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.mul ec56481_1645_1_342 ec56481_1645_1_74 Bool.true (nat_lit 9999999999) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.ofLT ec56481_1645_1_342 OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.zero ec56481_1645_1_41 (nat_lit 0) ec56481_1645_1_49 (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.zeroM ec56481_1645_1_342) (ec56481_1645_1_339 (nat_lit 1) ec56481_1645_1_41 (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.nil (nat_lit 40000000004)) ec56481_1645_1_533) OAI.NumberTheory.Transcendence.Arith.Scl.Rules.one_rule)) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.ofEqRev ec56481_1645_1_342 ec56481_1645_1_65 ec56481_1645_1_214 ec56481_1645_1_75 ec56481_1645_1_71 (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.scaleM ec56481_1645_1_342 ec56481_1645_1_41 ec56481_1645_1_53 (nat_lit 10000000000) (ec56481_1645_1_335 (nat_lit 1) ec56481_1645_1_41 (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.nil (nat_lit 40000000004)) ec56481_1645_1_533)) (ec56481_1645_1_339 ec56481_1645_1_4 ec56481_1645_1_214 ec56481_1645_1_94 ec56481_1645_1_338) ec56481_1645_1_384))) (OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement.R_large g)

theorem ec56481_1645_1_687 :
    ∀ (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement), @LE.le.{0} Real Real.instLE OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.zero (OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement.R g) :=
  fun (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.weaken OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.zero (OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement.R g) (ec56481_1645_1_686 g)

theorem ec56481_1645_1_688 :
    ∀ (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement), @LT.lt.{0} Real Real.instLT (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale (@OfNat.ofNat.{0} Nat (nat_lit 65536) (instOfNatNat (nat_lit 65536))) (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.false (OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement.R g))) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.add (OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement.R g) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale (@OfNat.ofNat.{0} Nat (nat_lit 1048576) (instOfNatNat (nat_lit 1048576))) (@OfNat.ofNat.{0} Real (nat_lit 1) (@One.toOfNat1.{0} Real Real.instOne)))) :=
  fun (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) ↦ (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.log_rules Bool.false (OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement.R g)).2.1 (ec56481_1645_1_687 g)

theorem ec56481_1645_1_708 :
    ∀ (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) (ℓ : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec56481_1645_1_621 g ℓ) ec56481_1645_1_149 ec56481_1645_1_226 → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec56481_1645_1_621 g ℓ) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.add (ec56481_1645_1_122 g ℓ) ec56481_1645_1_149) (Nat.add ec56481_1645_1_262 ec56481_1645_1_226) :=
  fun (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) (ℓ : Nat) ↦ ec56481_1645_1_631 g ℓ (ec56481_1645_1_122 g ℓ) ec56481_1645_1_149 ec56481_1645_1_262 ec56481_1645_1_226 (ec56481_1645_1_622 g ℓ ec56481_1645_1_105 (ec56481_1645_1_122 g ℓ) (ec56481_1645_1_507 g) (ec56481_1645_1_704 g ℓ))

theorem ec56481_1645_1_718 :
    ∀ (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec56481_1645_1_650 g) ec56481_1645_1_471 Bool.false → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec56481_1645_1_650 g) (Nat.add ec56481_1645_1_517 ec56481_1645_1_471) (Bool.or Bool.false Bool.false) :=
  fun (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) ↦ ec56481_1645_1_655 g ec56481_1645_1_517 ec56481_1645_1_471 Bool.false Bool.false (ec56481_1645_1_656 g ec56481_1645_1_512 Bool.false (nat_lit 107374182399) (ec56481_1645_1_657 g (ec56481_1645_1_255 g) (ec56481_1645_1_288 g) ec56481_1645_1_392 ec56481_1645_1_379 (ec56481_1645_1_651 g ec56481_1645_1_215 (ec56481_1645_1_255 g) (ec56481_1645_1_644 g) (ec56481_1645_1_652 g)) (ec56481_1645_1_649 g ec56481_1645_1_200 (ec56481_1645_1_288 g) (ec56481_1645_1_639 g) (ec56481_1645_1_690 g)) (ec56481_1645_1_272 g)))

theorem ec56481_1645_1_726 :
    ∀ (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) (ℓ : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec56481_1645_1_669 g ℓ) (ec56481_1645_1_38 g (ec56481_1645_1_199 g ℓ)) ec56481_1645_1_510 → @Eq.{1} Real (ec56481_1645_1_254 g ℓ) (ec56481_1645_1_38 g (ec56481_1645_1_199 g ℓ)) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec56481_1645_1_669 g ℓ) (Nat.add ec56481_1645_1_375 ec56481_1645_1_510) Bool.false :=
  fun (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) (ℓ : Nat) ↦ ec56481_1645_1_676 g ℓ (ec56481_1645_1_254 g ℓ) (ec56481_1645_1_38 g (ec56481_1645_1_199 g ℓ)) ec56481_1645_1_375 ec56481_1645_1_510 (ec56481_1645_1_666 g ℓ ec56481_1645_1_177 (ec56481_1645_1_254 g ℓ) (ec56481_1645_1_616 g) (ec56481_1645_1_703 g ℓ))

theorem ec56481_1645_1_745 :
    ∀ (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) (ℓ : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 589823002804940700) ec56481_1645_1_179 (ec56481_1645_1_613 g ℓ)) ec56481_1645_1_137 (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.pos ec56481_1645_1_179 ec56481_1645_1_29) :=
  fun (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) (ℓ : Nat) ↦ ec56481_1645_1_622 g ℓ ec56481_1645_1_29 ec56481_1645_1_137 (ec56481_1645_1_276 g) (ec56481_1645_1_735 g ℓ)

theorem ec56481_1645_1_754 :
    ∀ (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) (ℓ : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec56481_1645_1_621 g ℓ) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale (nat_lit 1) ec56481_1645_1_137) (Nat.mul (nat_lit 1) ec56481_1645_1_217) :=
  fun (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) (ℓ : Nat) ↦ ec56481_1645_1_623 g ℓ ec56481_1645_1_137 ec56481_1645_1_217 (nat_lit 1) (ec56481_1645_1_745 g ℓ)

theorem ec56481_1645_1_757 :
    ∀ (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) (ℓ : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 429496704169808872853401500) ec56481_1645_1_235 (ec56481_1645_1_663 g ℓ)) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg (ec56481_1645_1_247 g)) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.neg ec56481_1645_1_235 ec56481_1645_1_166) :=
  fun (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) (ℓ : Nat) ↦ ec56481_1645_1_666 g ℓ ec56481_1645_1_166 (ec56481_1645_1_247 g) (ec56481_1645_1_602 g) (ec56481_1645_1_729 g ℓ)

theorem ec56481_1645_1_773 :
    ∀ (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) (ℓ : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec56481_1645_1_669 g ℓ) (ec56481_1645_1_254 g ℓ) ec56481_1645_1_378 → @LT.lt.{0} Real Real.instLT (ec56481_1645_1_247 g) (ec56481_1645_1_254 g ℓ) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec56481_1645_1_669 g ℓ) (Nat.add ec56481_1645_1_368 ec56481_1645_1_378) Bool.true :=
  fun (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) (ℓ : Nat) ↦ ec56481_1645_1_672 g ℓ (ec56481_1645_1_247 g) (ec56481_1645_1_254 g ℓ) ec56481_1645_1_368 ec56481_1645_1_378 (ec56481_1645_1_757 g ℓ)

theorem ec56481_1645_1_792 :
    ∀ (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) (ℓ : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec56481_1645_1_669 g ℓ) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.add (ec56481_1645_1_22 g) (ec56481_1645_1_199 g ℓ)) (Nat.add ec56481_1645_1_381 ec56481_1645_1_391) :=
  fun (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) (ℓ : Nat) ↦ ec56481_1645_1_678 g ℓ (ec56481_1645_1_22 g) (ec56481_1645_1_199 g ℓ) ec56481_1645_1_381 ec56481_1645_1_391 (ec56481_1645_1_667 g ℓ ec56481_1645_1_189 (ec56481_1645_1_22 g) (ec56481_1645_1_638 g ℓ) (ec56481_1645_1_699 g ℓ)) (ec56481_1645_1_667 g ℓ ec56481_1645_1_207 (ec56481_1645_1_199 g ℓ) (ec56481_1645_1_640 g ℓ) (ec56481_1645_1_695 g ℓ))

theorem ec56481_1645_1_801 :
    ∀ (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) (ℓ : Nat), @LE.le.{0} Real Real.instLE (ec56481_1645_1_64 ℓ) (ec56481_1645_1_244 g) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec56481_1645_1_621 g ℓ) (Nat.add ec56481_1645_1_275 ec56481_1645_1_293) Bool.false :=
  fun (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) (ℓ : Nat) ↦ ec56481_1645_1_627 g ℓ (ec56481_1645_1_64 ℓ) (ec56481_1645_1_244 g) ec56481_1645_1_275 ec56481_1645_1_293 (ec56481_1645_1_618 g ℓ ec56481_1645_1_111 (ec56481_1645_1_64 ℓ) (ec56481_1645_1_540 g ℓ) (ec56481_1645_1_702 g ℓ)) (ec56481_1645_1_622 g ℓ ec56481_1645_1_123 (ec56481_1645_1_244 g) (ec56481_1645_1_552 g ℓ) (ec56481_1645_1_700 g ℓ))

theorem ec56481_1645_1_847 :
    ∀ (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec56481_1645_1_650 g) (Nat.add ec56481_1645_1_344 ec56481_1645_1_389) Bool.false :=
  fun (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) ↦ ec56481_1645_1_846 g (ec56481_1645_1_480 g)

theorem ec56481_1645_1_849 :
    ∀ (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) (ℓ : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec56481_1645_1_621 g ℓ) (Nat.add ec56481_1645_1_236 ec56481_1645_1_248) Bool.false :=
  fun (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) (ℓ : Nat) ↦ ec56481_1645_1_848 g ℓ (OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement.R_size g)

theorem ec56481_1645_1_865 :
    ∀ (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) (ℓ : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec56481_1645_1_621 g ℓ) (Nat.mul (Nat.succ (nat_lit 14745599)) ec56481_1645_1_411) Bool.false :=
  fun (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) (ℓ : Nat) ↦ ec56481_1645_1_625 g ℓ ec56481_1645_1_411 Bool.false (nat_lit 14745599) (ec56481_1645_1_849 g ℓ)

theorem ec56481_1645_1_866 :
    ∀ (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec56481_1645_1_650 g) (Nat.mul (Nat.succ (nat_lit 107374182399)) ec56481_1645_1_493) Bool.false :=
  fun (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) ↦ ec56481_1645_1_656 g ec56481_1645_1_493 Bool.false (nat_lit 107374182399) (ec56481_1645_1_847 g)

theorem ec56481_1645_1_873 :
    ∀ (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) (ℓ : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec56481_1645_1_621 g ℓ) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.add (ec56481_1645_1_122 g ℓ) ec56481_1645_1_149) (Nat.add ec56481_1645_1_262 ec56481_1645_1_226) :=
  fun (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) (ℓ : Nat) ↦ ec56481_1645_1_708 g ℓ (ec56481_1645_1_754 g ℓ)

theorem ec56481_1645_1_876 :
    ∀ (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) (ℓ : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec56481_1645_1_621 g ℓ) (Nat.add ec56481_1645_1_223 ec56481_1645_1_230) Bool.false :=
  fun (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) (ℓ : Nat) ↦ ec56481_1645_1_875 g ℓ (OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement.R_large g)

theorem ec56481_1645_1_880 :
    ∀ (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) (ℓ : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 429496704169808872853401500) ec56481_1645_1_235 (ec56481_1645_1_663 g ℓ)) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg ec56481_1645_1_214) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.neg ec56481_1645_1_235 ec56481_1645_1_90) :=
  fun (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) (ℓ : Nat) ↦ ec56481_1645_1_666 g ℓ ec56481_1645_1_90 ec56481_1645_1_214 (ec56481_1645_1_484 g) (ec56481_1645_1_859 g ℓ)

theorem ec56481_1645_1_881 :
    ∀ (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) (ℓ : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec56481_1645_1_621 g ℓ) (Nat.add ec56481_1645_1_257 ec56481_1645_1_442) Bool.false :=
  fun (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) (ℓ : Nat) ↦ ec56481_1645_1_864 g ℓ ((OAI.NumberTheory.Transcendence.Arith.Scl.Rules.weak_mul_rules Bool.false (OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement.R g) (ec56481_1645_1_44 ℓ)).2 (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.concludeLE (nat_lit 40000000004) ec56481_1645_1_35 (ec56481_1645_1_125 g) (Nat.add ec56481_1645_1_130 ec56481_1645_1_100) ec56481_1645_1_41 (OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement.R g) ec56481_1645_1_49 ec56481_1645_1_69 (ec56481_1645_1_433 g) (ec56481_1645_1_154 g ec56481_1645_1_4 (OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement.R g) ec56481_1645_1_94 (ec56481_1645_1_160 g)) (nat_lit 0) (@Eq.refl.{1} Bool Bool.true) Bool.true (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.sum (ec56481_1645_1_157 g) ec56481_1645_1_130 ec56481_1645_1_100 Bool.false Bool.true (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.ofLE (ec56481_1645_1_157 g) ec56481_1645_1_65 (OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement.R g) ec56481_1645_1_75 ec56481_1645_1_71 (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.scaleM (ec56481_1645_1_157 g) ec56481_1645_1_41 ec56481_1645_1_53 (nat_lit 10000000000) (ec56481_1645_1_154 g (nat_lit 1) ec56481_1645_1_41 (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.nil (nat_lit 40000000004)) (ec56481_1645_1_363 g))) (ec56481_1645_1_155 g ec56481_1645_1_4 (OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement.R g) ec56481_1645_1_94 (ec56481_1645_1_160 g)) (OAI.NumberTheory.Transcendence.Arith.Scl.chainWW ec56481_1645_1_65 ec56481_1645_1_214 (OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement.R g) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.eqGe ec56481_1645_1_214 ec56481_1645_1_65 ec56481_1645_1_384) (OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement.R_large g))) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.mul (ec56481_1645_1_157 g) ec56481_1645_1_74 Bool.true (nat_lit 9999999998) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.ofLT (ec56481_1645_1_157 g) OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.zero ec56481_1645_1_41 (nat_lit 0) ec56481_1645_1_49 (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.zeroM (ec56481_1645_1_157 g)) (ec56481_1645_1_433 g) OAI.NumberTheory.Transcendence.Arith.Scl.Rules.one_rule)))))

theorem ec56481_1645_1_882 :
    ∀ (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec56481_1645_1_650 g) ec56481_1645_1_441 Bool.false → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec56481_1645_1_650 g) (Nat.add ec56481_1645_1_497 ec56481_1645_1_441) (Bool.or Bool.false Bool.false) :=
  fun (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) ↦ ec56481_1645_1_655 g ec56481_1645_1_497 ec56481_1645_1_441 Bool.false Bool.false (ec56481_1645_1_866 g)

theorem ec56481_1645_1_883 :
    ∀ (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) (ℓ : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec56481_1645_1_621 g ℓ) (Nat.mul (Nat.succ (nat_lit 14745574)) ec56481_1645_1_405) Bool.false :=
  fun (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) (ℓ : Nat) ↦ ec56481_1645_1_625 g ℓ ec56481_1645_1_405 Bool.false (nat_lit 14745574) (ec56481_1645_1_876 g ℓ)

theorem ec56481_1645_1_889 :
    ∀ (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) (ℓ : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec56481_1645_1_621 g ℓ) (Nat.mul (Nat.succ (nat_lit 1638399)) ec56481_1645_1_511) Bool.false :=
  fun (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) (ℓ : Nat) ↦ ec56481_1645_1_625 g ℓ ec56481_1645_1_511 Bool.false (nat_lit 1638399) (ec56481_1645_1_881 g ℓ)

theorem ec56481_1645_1_890 :
    ∀ (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) (ℓ : Nat), @LT.lt.{0} Real Real.instLT (ec56481_1645_1_247 g) (ec56481_1645_1_254 g ℓ) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec56481_1645_1_669 g ℓ) (Nat.add ec56481_1645_1_368 ec56481_1645_1_378) Bool.true :=
  fun (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) (ℓ : Nat) ↦ ec56481_1645_1_773 g ℓ (ec56481_1645_1_667 g ℓ ec56481_1645_1_177 (ec56481_1645_1_254 g ℓ) (ec56481_1645_1_616 g) (ec56481_1645_1_703 g ℓ))

theorem ec56481_1645_1_894 :
    ∀ (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) (ℓ : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec56481_1645_1_669 g ℓ) (OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement.R g) ec56481_1645_1_329 → @LE.le.{0} Real Real.instLE ec56481_1645_1_214 (OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement.R g) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec56481_1645_1_669 g ℓ) (Nat.add ec56481_1645_1_313 ec56481_1645_1_329) Bool.false :=
  fun (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) (ℓ : Nat) ↦ ec56481_1645_1_674 g ℓ ec56481_1645_1_214 (OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement.R g) ec56481_1645_1_313 ec56481_1645_1_329 (ec56481_1645_1_880 g ℓ)

theorem ec56481_1645_1_895 :
    ∀ (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) (ℓ : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec56481_1645_1_621 g ℓ) ec56481_1645_1_419 Bool.false → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec56481_1645_1_621 g ℓ) (Nat.add ec56481_1645_1_408 ec56481_1645_1_419) (Bool.or Bool.false Bool.false) :=
  fun (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) (ℓ : Nat) ↦ ec56481_1645_1_626 g ℓ ec56481_1645_1_408 ec56481_1645_1_419 Bool.false Bool.false (ec56481_1645_1_883 g ℓ)

theorem ec56481_1645_1_905 :
    ∀ (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) (ℓ : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 429496704169808872853401500) ec56481_1645_1_235 (ec56481_1645_1_663 g ℓ)) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg ec56481_1645_1_137) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.neg ec56481_1645_1_235 ec56481_1645_1_48) :=
  fun (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) (ℓ : Nat) ↦ ec56481_1645_1_666 g ℓ ec56481_1645_1_48 ec56481_1645_1_137 (ec56481_1645_1_396 g) (ec56481_1645_1_892 g ℓ)

theorem ec56481_1645_1_914 :
    ∀ (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec56481_1645_1_650 g) (Nat.add ec56481_1645_1_359 ec56481_1645_1_355) Bool.false :=
  fun (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) ↦ ec56481_1645_1_913 g (ec56481_1645_1_286 g)

theorem ec56481_1645_1_917 :
    ∀ (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) (ℓ : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec56481_1645_1_669 g ℓ) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale (nat_lit 100) ec56481_1645_1_137)) (Nat.mul (nat_lit 100) ec56481_1645_1_299) :=
  fun (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) (ℓ : Nat) ↦ ec56481_1645_1_673 g ℓ ec56481_1645_1_137 ec56481_1645_1_299 (nat_lit 100) (ec56481_1645_1_905 g ℓ)

theorem ec56481_1645_1_927 :
    ∀ (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec56481_1645_1_650 g) (Nat.mul (Nat.succ (nat_lit 1638399)) ec56481_1645_1_488) Bool.false :=
  fun (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) ↦ ec56481_1645_1_656 g ec56481_1645_1_488 Bool.false (nat_lit 1638399) (ec56481_1645_1_914 g)

theorem ec56481_1645_1_929 :
    ∀ (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) (ℓ : Nat), @Eq.{1} Real (ec56481_1645_1_254 g ℓ) (ec56481_1645_1_38 g (ec56481_1645_1_199 g ℓ)) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec56481_1645_1_669 g ℓ) (Nat.add ec56481_1645_1_375 ec56481_1645_1_510) Bool.false :=
  fun (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) (ℓ : Nat) ↦ ec56481_1645_1_726 g ℓ (ec56481_1645_1_792 g ℓ)

theorem ec56481_1645_1_936 :
    ∀ (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) (ℓ : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec56481_1645_1_669 g ℓ) ec56481_1645_1_63 ec56481_1645_1_267 → @LT.lt.{0} Real Real.instLT ec56481_1645_1_150 ec56481_1645_1_63 → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec56481_1645_1_669 g ℓ) (Nat.add ec56481_1645_1_302 ec56481_1645_1_267) Bool.true :=
  fun (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) (ℓ : Nat) ↦ ec56481_1645_1_672 g ℓ ec56481_1645_1_150 ec56481_1645_1_63 ec56481_1645_1_302 ec56481_1645_1_267 (ec56481_1645_1_917 g ℓ)

theorem ec56481_1645_1_943 :
    ∀ (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec56481_1645_1_650 g) ec56481_1645_1_580 Bool.false → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec56481_1645_1_650 g) (Nat.add ec56481_1645_1_491 ec56481_1645_1_580) (Bool.or Bool.false Bool.false) :=
  fun (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) ↦ ec56481_1645_1_655 g ec56481_1645_1_491 ec56481_1645_1_580 Bool.false Bool.false (ec56481_1645_1_927 g)

theorem ec56481_1645_1_948 :
    ∀ (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) (ℓ : Nat), @LE.le.{0} Real Real.instLE (ec56481_1645_1_247 g) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.add (ec56481_1645_1_122 g ℓ) ec56481_1645_1_149) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec56481_1645_1_621 g ℓ) (Nat.add ec56481_1645_1_320 ec56481_1645_1_410) Bool.false :=
  fun (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) (ℓ : Nat) ↦ ec56481_1645_1_627 g ℓ (ec56481_1645_1_247 g) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.add (ec56481_1645_1_122 g ℓ) ec56481_1645_1_149) ec56481_1645_1_320 ec56481_1645_1_410 (ec56481_1645_1_618 g ℓ ec56481_1645_1_145 (ec56481_1645_1_247 g) (ec56481_1645_1_590 g ℓ) (ec56481_1645_1_693 g ℓ)) (ec56481_1645_1_873 g ℓ)

theorem ec56481_1645_1_952 :
    ∀ (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) (ℓ : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec56481_1645_1_669 g ℓ) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale (nat_lit 70) ec56481_1645_1_41) (Nat.mul (nat_lit 70) ec56481_1645_1_253) :=
  fun (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) (ℓ : Nat) ↦ ec56481_1645_1_681 g ℓ (nat_lit 70) (ec56481_1645_1_946 g ℓ)

theorem ec56481_1645_1_959 :
    ∀ (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) (ℓ : Nat), @LT.lt.{0} Real Real.instLT OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.zero ec56481_1645_1_41 → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec56481_1645_1_669 g ℓ) (Nat.add (nat_lit 0) ec56481_1645_1_253) Bool.true :=
  fun (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) (ℓ : Nat) ↦ ec56481_1645_1_672 g ℓ OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.zero ec56481_1645_1_41 (nat_lit 0) ec56481_1645_1_253 (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.zeroM (ec56481_1645_1_669 g ℓ)) (ec56481_1645_1_946 g ℓ)

theorem ec56481_1645_1_960 :
    ∀ (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) (ℓ : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec56481_1645_1_669 g ℓ) (Nat.add (nat_lit 0) ec56481_1645_1_253) Bool.true :=
  fun (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) (ℓ : Nat) ↦ ec56481_1645_1_959 g ℓ OAI.NumberTheory.Transcendence.Arith.Scl.Rules.one_rule

theorem ec56481_1645_1_963 :
    ∀ (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) (ℓ : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec56481_1645_1_669 g ℓ) (Nat.mul (Nat.succ (nat_lit 107374176010238031985720319)) ec56481_1645_1_266) Bool.true :=
  fun (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) (ℓ : Nat) ↦ ec56481_1645_1_677 g ℓ ec56481_1645_1_266 Bool.true (nat_lit 107374176010238031985720319) (ec56481_1645_1_960 g ℓ)

theorem ec56481_1645_1_964 :
    ∀ (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) (ℓ : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec56481_1645_1_621 g ℓ) (Nat.add ec56481_1645_1_352 ec56481_1645_1_393) Bool.true :=
  fun (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) (ℓ : Nat) ↦ ec56481_1645_1_957 g ℓ (ec56481_1645_1_688 g)

theorem ec56481_1645_1_968 :
    ∀ (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) (ℓ : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec56481_1645_1_621 g ℓ) (Nat.mul (Nat.succ (nat_lit 24)) ec56481_1645_1_495) Bool.true :=
  fun (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) (ℓ : Nat) ↦ ec56481_1645_1_625 g ℓ ec56481_1645_1_495 Bool.true (nat_lit 24) (ec56481_1645_1_964 g ℓ)

theorem ec56481_1645_1_970 :
    ∀ (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec56481_1645_1_650 g) (Nat.add ec56481_1645_1_249 ec56481_1645_1_374) Bool.false :=
  fun (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) ↦ ec56481_1645_1_969 g (ec56481_1645_1_186 g)

theorem ec56481_1645_1_971 :
    ∀ (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) (ℓ : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec56481_1645_1_621 g ℓ) ec56481_1645_1_470 Bool.true → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec56481_1645_1_621 g ℓ) (Nat.add ec56481_1645_1_500 ec56481_1645_1_470) (Bool.or Bool.true Bool.true) :=
  fun (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) (ℓ : Nat) ↦ ec56481_1645_1_626 g ℓ ec56481_1645_1_500 ec56481_1645_1_470 Bool.true Bool.true (ec56481_1645_1_968 g ℓ)

theorem ec56481_1645_1_974 :
    ∀ (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec56481_1645_1_650 g) (Nat.mul (Nat.succ (nat_lit 1638399)) ec56481_1645_1_462) Bool.false :=
  fun (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) ↦ ec56481_1645_1_656 g ec56481_1645_1_462 Bool.false (nat_lit 1638399) (ec56481_1645_1_970 g)

theorem ec56481_1645_1_981 :
    ∀ (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec56481_1645_1_650 g) (Nat.add ec56481_1645_1_312 ec56481_1645_1_334) Bool.false :=
  fun (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) ↦ ec56481_1645_1_979 g (ec56481_1645_1_101 g)

theorem ec56481_1645_1_983 :
    ∀ (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec56481_1645_1_650 g) (Nat.add ec56481_1645_1_319 ec56481_1645_1_332) Bool.false :=
  fun (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) ↦ ec56481_1645_1_982 g (OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement.R_size g)

theorem ec56481_1645_1_984 :
    ∀ (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec56481_1645_1_650 g) (Nat.mul (Nat.succ (nat_lit 1638399)) ec56481_1645_1_459) Bool.false :=
  fun (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) ↦ ec56481_1645_1_656 g ec56481_1645_1_459 Bool.false (nat_lit 1638399) (ec56481_1645_1_981 g)

theorem ec56481_1645_1_985 :
    ∀ (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec56481_1645_1_650 g) (Nat.mul (Nat.succ (nat_lit 10737417601023999)) ec56481_1645_1_460) Bool.false :=
  fun (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) ↦ ec56481_1645_1_656 g ec56481_1645_1_460 Bool.false (nat_lit 10737417601023999) (ec56481_1645_1_983 g)

theorem ec56481_1645_1_989 :
    ∀ (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec56481_1645_1_650 g) ec56481_1645_1_428 Bool.false → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec56481_1645_1_650 g) (Nat.add ec56481_1645_1_463 ec56481_1645_1_428) (Bool.or Bool.false Bool.false) :=
  fun (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) ↦ ec56481_1645_1_655 g ec56481_1645_1_463 ec56481_1645_1_428 Bool.false Bool.false (ec56481_1645_1_985 g)

theorem ec56481_1645_1_990 :
    ∀ (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec56481_1645_1_650 g) ec56481_1645_1_486 Bool.false → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec56481_1645_1_650 g) (Nat.add ec56481_1645_1_464 ec56481_1645_1_486) (Bool.or Bool.false Bool.false) :=
  fun (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) ↦ ec56481_1645_1_655 g ec56481_1645_1_464 ec56481_1645_1_486 Bool.false Bool.false (ec56481_1645_1_984 g)

theorem ec56481_1645_1_996 :
    ∀ (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec56481_1645_1_650 g) (Nat.add ec56481_1645_1_307 ec56481_1645_1_324) Bool.false :=
  fun (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) ↦ ec56481_1645_1_995 g (OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement.R_large g)

theorem ec56481_1645_1_998 :
    ∀ (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec56481_1645_1_650 g) (Nat.mul (Nat.succ (nat_lit 10737417601023974)) ec56481_1645_1_446) Bool.false :=
  fun (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) ↦ ec56481_1645_1_656 g ec56481_1645_1_446 Bool.false (nat_lit 10737417601023974) (ec56481_1645_1_996 g)

theorem ec56481_1645_1_1011 :
    ∀ (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) (ℓ : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec56481_1645_1_669 g ℓ) (Nat.add ec56481_1645_1_330 ec56481_1645_1_336) Bool.false :=
  fun (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) (ℓ : Nat) ↦ ec56481_1645_1_1010 g ℓ (OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement.R_size g)

theorem ec56481_1645_1_1016 :
    ∀ (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) (ℓ : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec56481_1645_1_669 g ℓ) (Nat.mul (Nat.succ (nat_lit 10737417601023999)) ec56481_1645_1_467) Bool.false :=
  fun (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) (ℓ : Nat) ↦ ec56481_1645_1_677 g ℓ ec56481_1645_1_467 Bool.false (nat_lit 10737417601023999) (ec56481_1645_1_1011 g ℓ)

theorem ec56481_1645_1_1018 :
    ∀ (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec56481_1645_1_650 g) (Nat.add ec56481_1645_1_340 ec56481_1645_1_251) Bool.false :=
  fun (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) ↦ ec56481_1645_1_1017 g (ec56481_1645_1_420 g)

theorem ec56481_1645_1_1020 :
    ∀ (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec56481_1645_1_650 g) (Nat.add ec56481_1645_1_517 ec56481_1645_1_471) (Bool.or Bool.false Bool.false) :=
  fun (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) ↦ ec56481_1645_1_718 g (ec56481_1645_1_974 g)

theorem ec56481_1645_1_1021 :
    ∀ (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) (ℓ : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec56481_1645_1_669 g ℓ) ec56481_1645_1_435 Bool.false → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec56481_1645_1_669 g ℓ) (Nat.add ec56481_1645_1_474 ec56481_1645_1_435) (Bool.or Bool.false Bool.false) :=
  fun (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) (ℓ : Nat) ↦ ec56481_1645_1_671 g ℓ ec56481_1645_1_474 ec56481_1645_1_435 Bool.false Bool.false (ec56481_1645_1_1016 g ℓ)

theorem ec56481_1645_1_1025 :
    ∀ (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec56481_1645_1_650 g) (Nat.mul (Nat.succ (nat_lit 1638399)) ec56481_1645_1_438) Bool.false :=
  fun (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) ↦ ec56481_1645_1_656 g ec56481_1645_1_438 Bool.false (nat_lit 1638399) (ec56481_1645_1_1018 g)

theorem ec56481_1645_1_1028 :
    ∀ (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) (ℓ : Nat), @LE.le.{0} Real Real.instLE ec56481_1645_1_214 (OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement.R g) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec56481_1645_1_669 g ℓ) (Nat.add ec56481_1645_1_313 ec56481_1645_1_329) Bool.false :=
  fun (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) (ℓ : Nat) ↦ ec56481_1645_1_894 g ℓ (ec56481_1645_1_840 g ℓ)

theorem ec56481_1645_1_1029 :
    ∀ (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) (ℓ : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec56481_1645_1_669 g ℓ) (Nat.add ec56481_1645_1_313 ec56481_1645_1_329) Bool.false :=
  fun (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) (ℓ : Nat) ↦ ec56481_1645_1_1028 g ℓ (OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement.R_large g)

theorem ec56481_1645_1_1030 :
    ∀ (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec56481_1645_1_650 g) (Nat.add ec56481_1645_1_388 ec56481_1645_1_451) Bool.true :=
  fun (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) ↦ ec56481_1645_1_1027 g (ec56481_1645_1_503 g)

theorem ec56481_1645_1_1032 :
    ∀ (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) (ℓ : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec56481_1645_1_669 g ℓ) (Nat.mul (Nat.succ (nat_lit 10737417601023974)) ec56481_1645_1_456) Bool.false :=
  fun (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) (ℓ : Nat) ↦ ec56481_1645_1_677 g ℓ ec56481_1645_1_456 Bool.false (nat_lit 10737417601023974) (ec56481_1645_1_1029 g ℓ)

theorem ec56481_1645_1_1033 :
    ∀ (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec56481_1645_1_650 g) (Nat.mul (Nat.succ (nat_lit 1638399)) ec56481_1645_1_545) Bool.true :=
  fun (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) ↦ ec56481_1645_1_656 g ec56481_1645_1_545 Bool.true (nat_lit 1638399) (ec56481_1645_1_1030 g)

theorem ec56481_1645_1_1037 :
    ∀ (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) (ℓ : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec56481_1645_1_621 g ℓ) (Nat.add ec56481_1645_1_408 ec56481_1645_1_419) (Bool.or Bool.false Bool.false) :=
  fun (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) (ℓ : Nat) ↦ ec56481_1645_1_895 g ℓ (ec56481_1645_1_865 g ℓ)

theorem ec56481_1645_1_1041 :
    ∀ (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) (ℓ : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec56481_1645_1_621 g ℓ) ec56481_1645_1_548 Bool.false → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec56481_1645_1_621 g ℓ) (Nat.add ec56481_1645_1_537 ec56481_1645_1_548) (Bool.or Bool.false Bool.false) :=
  fun (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) (ℓ : Nat) ↦ ec56481_1645_1_626 g ℓ ec56481_1645_1_537 ec56481_1645_1_548 Bool.false Bool.false (ec56481_1645_1_1037 g ℓ)

theorem ec56481_1645_1_1061 :
    ∀ (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec56481_1645_1_650 g) (Nat.add ec56481_1645_1_380 ec56481_1645_1_431) Bool.true :=
  fun (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) ↦ ec56481_1645_1_1055 g (ec56481_1645_1_688 g)

theorem ec56481_1645_1_1065 :
    ∀ (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec56481_1645_1_650 g) (Nat.mul (Nat.succ (nat_lit 24)) ec56481_1645_1_538) Bool.true :=
  fun (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) ↦ ec56481_1645_1_656 g ec56481_1645_1_538 Bool.true (nat_lit 24) (ec56481_1645_1_1061 g)

theorem ec56481_1645_1_1066 :
    ∀ (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec56481_1645_1_650 g) ec56481_1645_1_271 Bool.true → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec56481_1645_1_650 g) (Nat.add ec56481_1645_1_539 ec56481_1645_1_271) (Bool.or Bool.true Bool.true) :=
  fun (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) ↦ ec56481_1645_1_655 g ec56481_1645_1_539 ec56481_1645_1_271 Bool.true Bool.true (ec56481_1645_1_1065 g)

theorem ec56481_1645_1_1068 :
    ∀ (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) (ℓ : Nat), @LT.lt.{0} Real Real.instLT ec56481_1645_1_150 ec56481_1645_1_63 → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec56481_1645_1_669 g ℓ) (Nat.add ec56481_1645_1_302 ec56481_1645_1_267) Bool.true :=
  fun (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) (ℓ : Nat) ↦ ec56481_1645_1_936 g ℓ (ec56481_1645_1_952 g ℓ)

theorem ec56481_1645_1_1069 :
    ∀ (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) (ℓ : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec56481_1645_1_669 g ℓ) (Nat.add ec56481_1645_1_302 ec56481_1645_1_267) Bool.true :=
  fun (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) (ℓ : Nat) ↦ ec56481_1645_1_1068 g ℓ OAI.NumberTheory.Transcendence.Arith.Scl.Rules.log_two_false.2

theorem ec56481_1645_1_1071 :
    ∀ (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) (ℓ : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec56481_1645_1_669 g ℓ) (Nat.mul (Nat.succ (nat_lit 16383)) ec56481_1645_1_426) Bool.true :=
  fun (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) (ℓ : Nat) ↦ ec56481_1645_1_677 g ℓ ec56481_1645_1_426 Bool.true (nat_lit 16383) (ec56481_1645_1_1069 g ℓ)

theorem ec56481_1645_1_1072 :
    ∀ (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) (ℓ : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec56481_1645_1_669 g ℓ) ec56481_1645_1_461 Bool.false → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec56481_1645_1_669 g ℓ) (Nat.add ec56481_1645_1_434 ec56481_1645_1_461) (Bool.or Bool.true Bool.false) :=
  fun (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) (ℓ : Nat) ↦ ec56481_1645_1_671 g ℓ ec56481_1645_1_434 ec56481_1645_1_461 Bool.true Bool.false (ec56481_1645_1_1071 g ℓ)

theorem ec56481_1645_1_1074 :
    ∀ (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) (ℓ : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec56481_1645_1_669 g ℓ) (Nat.add ec56481_1645_1_390 ec56481_1645_1_437) Bool.true :=
  fun (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) (ℓ : Nat) ↦ ec56481_1645_1_1073 g ℓ (ec56481_1645_1_688 g)

theorem ec56481_1645_1_1079 :
    ∀ (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) (ℓ : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec56481_1645_1_669 g ℓ) (Nat.mul (Nat.succ (nat_lit 24)) ec56481_1645_1_542) Bool.true :=
  fun (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) (ℓ : Nat) ↦ ec56481_1645_1_677 g ℓ ec56481_1645_1_542 Bool.true (nat_lit 24) (ec56481_1645_1_1074 g ℓ)

theorem ec56481_1645_1_1082 :
    ∀ (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) (ℓ : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec56481_1645_1_669 g ℓ) ec56481_1645_1_289 Bool.true → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec56481_1645_1_669 g ℓ) (Nat.add ec56481_1645_1_543 ec56481_1645_1_289) (Bool.or Bool.true Bool.true) :=
  fun (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) (ℓ : Nat) ↦ ec56481_1645_1_671 g ℓ ec56481_1645_1_543 ec56481_1645_1_289 Bool.true Bool.true (ec56481_1645_1_1079 g ℓ)

theorem ec56481_1645_1_1084 :
    ∀ (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec56481_1645_1_650 g) (Nat.add ec56481_1645_1_497 ec56481_1645_1_441) (Bool.or Bool.false Bool.false) :=
  fun (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) ↦ ec56481_1645_1_882 g (ec56481_1645_1_1025 g)

theorem ec56481_1645_1_1086 :
    ∀ (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec56481_1645_1_650 g) ec56481_1645_1_571 Bool.false → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec56481_1645_1_650 g) (Nat.add ec56481_1645_1_573 ec56481_1645_1_571) (Bool.or Bool.false Bool.false) :=
  fun (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) ↦ ec56481_1645_1_655 g ec56481_1645_1_573 ec56481_1645_1_571 Bool.false Bool.false (ec56481_1645_1_1084 g)

theorem ec56481_1645_1_1087 :
    ∀ (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec56481_1645_1_650 g) (Nat.add ec56481_1645_1_491 ec56481_1645_1_580) (Bool.or Bool.false Bool.false) :=
  fun (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) ↦ ec56481_1645_1_943 g (ec56481_1645_1_1020 g)

theorem ec56481_1645_1_1092 :
    ∀ (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) (ℓ : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec56481_1645_1_621 g ℓ) (Nat.add ec56481_1645_1_500 ec56481_1645_1_470) (Bool.or Bool.true Bool.true) :=
  fun (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) (ℓ : Nat) ↦ ec56481_1645_1_971 g ℓ (ec56481_1645_1_1026 g ℓ)

theorem ec56481_1645_1_1094 :
    ∀ (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) (ℓ : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec56481_1645_1_621 g ℓ) ec56481_1645_1_591 Bool.false → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec56481_1645_1_621 g ℓ) (Nat.add ec56481_1645_1_577 ec56481_1645_1_591) (Bool.or Bool.true Bool.false) :=
  fun (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) (ℓ : Nat) ↦ ec56481_1645_1_626 g ℓ ec56481_1645_1_577 ec56481_1645_1_591 Bool.true Bool.false (ec56481_1645_1_1092 g ℓ)

theorem ec56481_1645_1_1099 :
    ∀ (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec56481_1645_1_650 g) (Nat.add ec56481_1645_1_539 ec56481_1645_1_271) (Bool.or Bool.true Bool.true) :=
  fun (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) ↦ ec56481_1645_1_1066 g (ec56481_1645_1_935 g)

theorem ec56481_1645_1_1101 :
    ∀ (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec56481_1645_1_650 g) ec56481_1645_1_553 Bool.true → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec56481_1645_1_650 g) (Nat.add ec56481_1645_1_564 ec56481_1645_1_553) (Bool.or Bool.true Bool.true) :=
  fun (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) ↦ ec56481_1645_1_655 g ec56481_1645_1_564 ec56481_1645_1_553 Bool.true Bool.true (ec56481_1645_1_1099 g)

theorem ec56481_1645_1_1102 :
    ∀ (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec56481_1645_1_650 g) (Nat.add ec56481_1645_1_463 ec56481_1645_1_428) (Bool.or Bool.false Bool.false) :=
  fun (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) ↦ ec56481_1645_1_989 g (ec56481_1645_1_1040 g)

theorem ec56481_1645_1_1104 :
    ∀ (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) (ℓ : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec56481_1645_1_621 g ℓ) (Nat.add ec56481_1645_1_537 ec56481_1645_1_548) (Bool.or Bool.false Bool.false) :=
  fun (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) (ℓ : Nat) ↦ ec56481_1645_1_1041 g ℓ (ec56481_1645_1_992 g ℓ)

theorem ec56481_1645_1_1105 :
    ∀ (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec56481_1645_1_650 g) ec56481_1645_1_596 Bool.false → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec56481_1645_1_650 g) (Nat.add ec56481_1645_1_560 ec56481_1645_1_596) (Bool.or Bool.false Bool.false) :=
  fun (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) ↦ ec56481_1645_1_655 g ec56481_1645_1_560 ec56481_1645_1_596 Bool.false Bool.false (ec56481_1645_1_1102 g)

theorem ec56481_1645_1_1107 :
    ∀ (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec56481_1645_1_650 g) (Nat.add ec56481_1645_1_425 ec56481_1645_1_452) (Bool.or Bool.true Bool.false) :=
  fun (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) ↦ ec56481_1645_1_1054 g (ec56481_1645_1_998 g)

theorem ec56481_1645_1_1108 :
    ∀ (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) (ℓ : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec56481_1645_1_669 g ℓ) (Nat.add ec56481_1645_1_543 ec56481_1645_1_289) (Bool.or Bool.true Bool.true) :=
  fun (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) (ℓ : Nat) ↦ ec56481_1645_1_1082 g ℓ (ec56481_1645_1_963 g ℓ)

theorem ec56481_1645_1_1109 :
    ∀ (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) (ℓ : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec56481_1645_1_669 g ℓ) (Nat.add ec56481_1645_1_474 ec56481_1645_1_435) (Bool.or Bool.false Bool.false) :=
  fun (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) (ℓ : Nat) ↦ ec56481_1645_1_1021 g ℓ (ec56481_1645_1_1064 g ℓ)

theorem ec56481_1645_1_1110 :
    ∀ (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) (ℓ : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec56481_1645_1_669 g ℓ) ec56481_1645_1_559 Bool.true → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec56481_1645_1_669 g ℓ) (Nat.add ec56481_1645_1_567 ec56481_1645_1_559) (Bool.or Bool.true Bool.true) :=
  fun (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) (ℓ : Nat) ↦ ec56481_1645_1_671 g ℓ ec56481_1645_1_567 ec56481_1645_1_559 Bool.true Bool.true (ec56481_1645_1_1108 g ℓ)

theorem ec56481_1645_1_1111 :
    ∀ (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) (ℓ : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec56481_1645_1_669 g ℓ) ec56481_1645_1_599 Bool.false → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec56481_1645_1_669 g ℓ) (Nat.add ec56481_1645_1_563 ec56481_1645_1_599) (Bool.or Bool.false Bool.false) :=
  fun (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) (ℓ : Nat) ↦ ec56481_1645_1_671 g ℓ ec56481_1645_1_563 ec56481_1645_1_599 Bool.false Bool.false (ec56481_1645_1_1109 g ℓ)

theorem ec56481_1645_1_1112 :
    ∀ (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) (ℓ : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec56481_1645_1_669 g ℓ) (Nat.add ec56481_1645_1_434 ec56481_1645_1_461) (Bool.or Bool.true Bool.false) :=
  fun (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) (ℓ : Nat) ↦ ec56481_1645_1_1072 g ℓ (ec56481_1645_1_1032 g ℓ)

theorem ec56481_1645_1_1118 :
    ∀ (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec56481_1645_1_650 g) (Nat.add ec56481_1645_1_560 ec56481_1645_1_596) (Bool.or Bool.false Bool.false) :=
  fun (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) ↦ ec56481_1645_1_1105 g (ec56481_1645_1_1087 g)

theorem ec56481_1645_1_1119 :
    ∀ (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) (ℓ : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec56481_1645_1_621 g ℓ) (Nat.add ec56481_1645_1_577 ec56481_1645_1_591) (Bool.or Bool.true Bool.false) :=
  fun (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) (ℓ : Nat) ↦ ec56481_1645_1_1094 g ℓ (ec56481_1645_1_1104 g ℓ)

theorem ec56481_1645_1_1120 :
    ∀ (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) (ℓ : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec56481_1645_1_621 g ℓ) ec56481_1645_1_680 Bool.false → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec56481_1645_1_621 g ℓ) (Nat.add ec56481_1645_1_633 ec56481_1645_1_680) (Bool.or Bool.true Bool.false) :=
  fun (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) (ℓ : Nat) ↦ ec56481_1645_1_626 g ℓ ec56481_1645_1_633 ec56481_1645_1_680 Bool.true Bool.false (ec56481_1645_1_1119 g ℓ)

theorem ec56481_1645_1_1121 :
    ∀ (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec56481_1645_1_650 g) (Nat.add ec56481_1645_1_564 ec56481_1645_1_553) (Bool.or Bool.true Bool.true) :=
  fun (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) ↦ ec56481_1645_1_1101 g (ec56481_1645_1_1107 g)

theorem ec56481_1645_1_1122 :
    ∀ (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec56481_1645_1_650 g) ec56481_1645_1_632 Bool.false → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec56481_1645_1_650 g) (Nat.add ec56481_1645_1_600 ec56481_1645_1_632) (Bool.or Bool.true Bool.false) :=
  fun (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) ↦ ec56481_1645_1_655 g ec56481_1645_1_600 ec56481_1645_1_632 Bool.true Bool.false (ec56481_1645_1_1121 g)

theorem ec56481_1645_1_1123 :
    ∀ (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) (ℓ : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec56481_1645_1_669 g ℓ) (Nat.add ec56481_1645_1_563 ec56481_1645_1_599) (Bool.or Bool.false Bool.false) :=
  fun (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) (ℓ : Nat) ↦ ec56481_1645_1_1111 g ℓ (ec56481_1645_1_1106 g ℓ)

theorem ec56481_1645_1_1125 :
    ∀ (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) (ℓ : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec56481_1645_1_669 g ℓ) (Nat.add ec56481_1645_1_567 ec56481_1645_1_559) (Bool.or Bool.true Bool.true) :=
  fun (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) (ℓ : Nat) ↦ ec56481_1645_1_1110 g ℓ (ec56481_1645_1_1112 g ℓ)

theorem ec56481_1645_1_1126 :
    ∀ (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) (ℓ : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec56481_1645_1_669 g ℓ) ec56481_1645_1_635 Bool.false → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec56481_1645_1_669 g ℓ) (Nat.add ec56481_1645_1_601 ec56481_1645_1_635) (Bool.or Bool.true Bool.false) :=
  fun (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) (ℓ : Nat) ↦ ec56481_1645_1_671 g ℓ ec56481_1645_1_601 ec56481_1645_1_635 Bool.true Bool.false (ec56481_1645_1_1125 g ℓ)

theorem ec56481_1645_1_1129 :
    ∀ (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec56481_1645_1_650 g) (Nat.add ec56481_1645_1_600 ec56481_1645_1_632) (Bool.or Bool.true Bool.false) :=
  fun (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) ↦ ec56481_1645_1_1122 g (ec56481_1645_1_1118 g)

theorem ec56481_1645_1_1130 :
    ∀ (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec56481_1645_1_650 g) ec56481_1645_1_684 Bool.true → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec56481_1645_1_650 g) (Nat.add ec56481_1645_1_682 ec56481_1645_1_684) (Bool.or Bool.true Bool.true) :=
  fun (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) ↦ ec56481_1645_1_655 g ec56481_1645_1_682 ec56481_1645_1_684 Bool.true Bool.true (ec56481_1645_1_1129 g)

theorem ec56481_1645_1_1132 :
    ∀ (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) (ℓ : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec56481_1645_1_669 g ℓ) (Nat.add ec56481_1645_1_601 ec56481_1645_1_635) (Bool.or Bool.true Bool.false) :=
  fun (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) (ℓ : Nat) ↦ ec56481_1645_1_1126 g ℓ (ec56481_1645_1_1123 g ℓ)

theorem ec56481_1645_1_1133 :
    ∀ (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) (ℓ : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec56481_1645_1_669 g ℓ) ec56481_1645_1_685 Bool.true → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec56481_1645_1_669 g ℓ) (Nat.add ec56481_1645_1_683 ec56481_1645_1_685) (Bool.or Bool.true Bool.true) :=
  fun (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) (ℓ : Nat) ↦ ec56481_1645_1_671 g ℓ ec56481_1645_1_683 ec56481_1645_1_685 Bool.true Bool.true (ec56481_1645_1_1132 g ℓ)

theorem ec56481_1645_1_1150 :
    ∀ (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) (ℓ k : Nat) (s : Bool) (n : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec56481_1645_1_669 g ℓ) k s → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec56481_1645_1_669 g ℓ) (Nat.mul (Nat.succ n) k) s :=
  fun (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) (ℓ : Nat) ↦ ec56481_1645_1_677 g ℓ

theorem ec56481_1645_1_1152 :
    ∀ (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) (ℓ k : Nat) (s : Bool) (n : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec56481_1645_1_621 g ℓ) k s → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec56481_1645_1_621 g ℓ) (Nat.mul (Nat.succ n) k) s :=
  fun (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) (ℓ : Nat) ↦ ec56481_1645_1_625 g ℓ

theorem ec56481_2270_1_143 :
    ∀ (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement), @LT.lt.{0} Real Real.instLT (@OfNat.ofNat.{0} Real (nat_lit 0) (@Zero.toOfNat0.{0} Real Real.instZero)) (@HMul.hMul.{0, 0, 0} Real Real Real (@instHMul.{0} Real Real.instMul) (ec56481_2270_1_94 g) (OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement.height g)) → @Eq.{1} Real (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.false (@HMul.hMul.{0, 0, 0} Real Real Real (@instHMul.{0} Real Real.instMul) (ec56481_2270_1_94 g) (OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement.height g))) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.add (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.false (ec56481_2270_1_94 g)) (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.false (OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement.height g))) :=
  fun (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) ↦ (ec56481_2270_1_118 g).2.2.2.2.2.2.2.2.2.2.1

theorem ec56481_2270_1_352 :
    ∀ (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 101990400020440404400) ec56481_2270_1_78 (ec56481_2270_1_308 g) ec56481_2270_1_56 (ec56481_2270_1_291 g) :=
  fun (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) ↦ ec56481_2270_1_312 g ec56481_2270_1_56 (ec56481_2270_1_14 g) (ec56481_2270_1_291 g) (ec56481_2270_1_351 g)

theorem ec56481_2270_1_354 :
    ∀ (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 101990400020440404400) ec56481_2270_1_78 (ec56481_2270_1_308 g) ec56481_2270_1_53 (ec56481_2270_1_288 g) :=
  fun (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) ↦ ec56481_2270_1_312 g ec56481_2270_1_53 (ec56481_2270_1_104 g) (ec56481_2270_1_288 g) (ec56481_2270_1_352 g)

theorem ec56481_2270_1_356 :
    ∀ (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 101990400020440404400) ec56481_2270_1_78 (ec56481_2270_1_308 g) ec56481_2270_1_51 (ec56481_2270_1_281 g) :=
  fun (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) ↦ ec56481_2270_1_312 g ec56481_2270_1_51 (ec56481_2270_1_145 g) (ec56481_2270_1_281 g) (ec56481_2270_1_354 g)

theorem ec56481_2270_1_358 :
    ∀ (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 101990400020440404400) ec56481_2270_1_78 (ec56481_2270_1_308 g) ec56481_2270_1_46 (ec56481_2270_1_265 g) :=
  fun (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) ↦ ec56481_2270_1_312 g ec56481_2270_1_46 (ec56481_2270_1_156 g) (ec56481_2270_1_265 g) (ec56481_2270_1_356 g)

theorem ec56481_2270_1_360 :
    ∀ (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 101990400020440404400) ec56481_2270_1_78 (ec56481_2270_1_308 g) ec56481_2270_1_45 (ec56481_2270_1_226 g) :=
  fun (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) ↦ ec56481_2270_1_312 g ec56481_2270_1_45 (ec56481_2270_1_164 g) (ec56481_2270_1_226 g) (ec56481_2270_1_358 g)

theorem ec56481_2270_1_361 :
    ∀ (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement), @Eq.{1} Real ec56481_2270_1_24 (ec56481_2270_1_39 ec56481_2270_1_17) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec56481_2270_1_313 g) (Nat.add ec56481_2270_1_176 ec56481_2270_1_254) Bool.false :=
  fun (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) ↦ ec56481_2270_1_318 g ec56481_2270_1_24 (ec56481_2270_1_39 ec56481_2270_1_17) ec56481_2270_1_176 ec56481_2270_1_254 (ec56481_2270_1_314 g ec56481_2270_1_73 ec56481_2270_1_24 (ec56481_2270_1_301 g) (ec56481_2270_1_345 g)) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.addP (ec56481_2270_1_313 g) ec56481_2270_1_36 ec56481_2270_1_17 ec56481_2270_1_185 ec56481_2270_1_182 (ec56481_2270_1_321 g ec56481_2270_1_23 ec56481_2270_1_178 (nat_lit 1) (ec56481_2270_1_315 g ec56481_2270_1_75 ec56481_2270_1_23 (ec56481_2270_1_302 g) (ec56481_2270_1_343 g))) (ec56481_2270_1_315 g ec56481_2270_1_77 ec56481_2270_1_17 (ec56481_2270_1_305 g) (ec56481_2270_1_311 g)))

theorem ec56481_2270_1_362 :
    ∀ (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec56481_2270_1_313 g) (Nat.add ec56481_2270_1_176 ec56481_2270_1_254) Bool.false :=
  fun (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) ↦ ec56481_2270_1_361 g (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.Scale.Kproduct Bool.false (nat_lit 10) (nat_lit 1) (nat_lit 2) (nat_lit 5) (@Eq.refl.{1} Bool Bool.true) (@Eq.refl.{1} Bool Bool.true))

theorem ec56481_2270_1_364 :
    ∀ (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 101990400020440404400) ec56481_2270_1_78 (ec56481_2270_1_308 g)) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg (OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement.size g)) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.neg ec56481_2270_1_78 ec56481_2270_1_37) :=
  fun (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) ↦ ec56481_2270_1_314 g ec56481_2270_1_37 (OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement.size g) ec56481_2270_1_211 (ec56481_2270_1_360 g)

theorem ec56481_2270_1_365 :
    ∀ (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 101990400020440404400) ec56481_2270_1_78 (ec56481_2270_1_308 g) ec56481_2270_1_37 ec56481_2270_1_211 :=
  fun (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) ↦ ec56481_2270_1_312 g ec56481_2270_1_37 (OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement.size g) ec56481_2270_1_211 (ec56481_2270_1_360 g)

theorem ec56481_2270_1_366 :
    ∀ (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 101990400020440404400) ec56481_2270_1_78 (ec56481_2270_1_308 g)) (OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement.size g) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.pos ec56481_2270_1_78 ec56481_2270_1_37) :=
  fun (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) ↦ ec56481_2270_1_315 g ec56481_2270_1_37 (OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement.size g) ec56481_2270_1_211 (ec56481_2270_1_360 g)

theorem ec56481_2270_1_370 :
    ∀ (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec56481_2270_1_313 g) (ec56481_2270_1_14 g) ec56481_2270_1_162 → @LE.le.{0} Real Real.instLE (ec56481_2270_1_164 g) (ec56481_2270_1_14 g) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec56481_2270_1_313 g) (Nat.add ec56481_2270_1_133 ec56481_2270_1_162) Bool.false :=
  fun (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) ↦ ec56481_2270_1_323 g (ec56481_2270_1_164 g) (ec56481_2270_1_14 g) ec56481_2270_1_133 ec56481_2270_1_162 (ec56481_2270_1_314 g ec56481_2270_1_45 (ec56481_2270_1_164 g) (ec56481_2270_1_226 g) (ec56481_2270_1_358 g))

theorem ec56481_2270_1_371 :
    ∀ (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec56481_2270_1_313 g) ec56481_2270_1_273 Bool.false → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec56481_2270_1_313 g) (Nat.add ec56481_2270_1_251 ec56481_2270_1_273) (Bool.or Bool.false Bool.false) :=
  fun (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) ↦ ec56481_2270_1_317 g ec56481_2270_1_251 ec56481_2270_1_273 Bool.false Bool.false (ec56481_2270_1_319 g ec56481_2270_1_249 Bool.false (nat_lit 25599) (ec56481_2270_1_318 g ec56481_2270_1_67 ec56481_2270_1_24 ec56481_2270_1_169 ec56481_2270_1_174 (ec56481_2270_1_314 g ec56481_2270_1_66 ec56481_2270_1_67 (ec56481_2270_1_298 g) (ec56481_2270_1_347 g)) (ec56481_2270_1_315 g ec56481_2270_1_73 ec56481_2270_1_24 (ec56481_2270_1_301 g) (ec56481_2270_1_345 g)) (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.Scale.liftUnit Bool.false ec56481_2270_1_61 Bool.false (nat_lit 10) (nat_lit 1) (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.Scale.nat (nat_lit 10)))))

theorem ec56481_2270_1_372 :
    ∀ (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec56481_2270_1_313 g) (Nat.mul (Nat.succ (nat_lit 25599)) ec56481_2270_1_272) Bool.false :=
  fun (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) ↦ ec56481_2270_1_319 g ec56481_2270_1_272 Bool.false (nat_lit 25599) (ec56481_2270_1_362 g)

theorem ec56481_2270_1_373 :
    ∀ (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec56481_2270_1_313 g) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale (nat_lit 100000) (OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement.size g))) (Nat.mul (nat_lit 100000) ec56481_2270_1_125) :=
  fun (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) ↦ ec56481_2270_1_322 g (OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement.size g) ec56481_2270_1_125 (nat_lit 100000) (ec56481_2270_1_364 g)

theorem ec56481_2270_1_374 :
    ∀ (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec56481_2270_1_313 g) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale (nat_lit 400) (OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement.size g)) (Nat.mul (nat_lit 400) ec56481_2270_1_123) :=
  fun (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) ↦ ec56481_2270_1_321 g (OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement.size g) ec56481_2270_1_123 (nat_lit 400) (ec56481_2270_1_366 g)

theorem ec56481_2270_1_375 :
    ∀ (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 101990400020440404400) ec56481_2270_1_78 (ec56481_2270_1_308 g) ec56481_2270_1_29 ec56481_2270_1_124 :=
  fun (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) ↦ ec56481_2270_1_312 g ec56481_2270_1_29 ec56481_2270_1_115 ec56481_2270_1_124 (ec56481_2270_1_365 g)

theorem ec56481_2270_1_376 :
    ∀ (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 101990400020440404400) ec56481_2270_1_78 (ec56481_2270_1_308 g)) ec56481_2270_1_115 (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.pos ec56481_2270_1_78 ec56481_2270_1_29) :=
  fun (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) ↦ ec56481_2270_1_315 g ec56481_2270_1_29 ec56481_2270_1_115 ec56481_2270_1_124 (ec56481_2270_1_365 g)

theorem ec56481_2270_1_377 :
    ∀ (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 101990400020440404400) ec56481_2270_1_78 (ec56481_2270_1_308 g)) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg ec56481_2270_1_115) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.neg ec56481_2270_1_78 ec56481_2270_1_29) :=
  fun (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) ↦ ec56481_2270_1_314 g ec56481_2270_1_29 ec56481_2270_1_115 ec56481_2270_1_124 (ec56481_2270_1_365 g)

theorem ec56481_2270_1_381 :
    ∀ (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec56481_2270_1_313 g) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg (ec56481_2270_1_25 g))) ec56481_2270_1_134 :=
  fun (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.negM (ec56481_2270_1_313 g) (ec56481_2270_1_25 g) ec56481_2270_1_134 (ec56481_2270_1_374 g)

theorem ec56481_2270_1_382 :
    ∀ (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 101990400020440404400) ec56481_2270_1_78 (ec56481_2270_1_308 g) ec56481_2270_1_2 ec56481_2270_1_47 :=
  fun (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) ↦ ec56481_2270_1_312 g ec56481_2270_1_2 ec56481_2270_1_65 ec56481_2270_1_47 (ec56481_2270_1_375 g)

theorem ec56481_2270_1_383 :
    ∀ (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 101990400020440404400) ec56481_2270_1_78 (ec56481_2270_1_308 g)) ec56481_2270_1_65 (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.pos ec56481_2270_1_78 ec56481_2270_1_2) :=
  fun (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) ↦ ec56481_2270_1_315 g ec56481_2270_1_2 ec56481_2270_1_65 ec56481_2270_1_47 (ec56481_2270_1_375 g)

theorem ec56481_2270_1_384 :
    ∀ (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 101990400020440404400) ec56481_2270_1_78 (ec56481_2270_1_308 g)) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg ec56481_2270_1_65) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.neg ec56481_2270_1_78 ec56481_2270_1_2) :=
  fun (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) ↦ ec56481_2270_1_314 g ec56481_2270_1_2 ec56481_2270_1_65 ec56481_2270_1_47 (ec56481_2270_1_375 g)

theorem ec56481_2270_1_385 :
    ∀ (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec56481_2270_1_313 g) (ec56481_2270_1_156 g) ec56481_2270_1_137 → @Eq.{1} Real (ec56481_2270_1_156 g) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale (nat_lit 100000) (OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement.size g)) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec56481_2270_1_313 g) (Nat.add ec56481_2270_1_132 ec56481_2270_1_137) Bool.false :=
  fun (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) ↦ ec56481_2270_1_320 g (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale (nat_lit 100000) (OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement.size g)) (ec56481_2270_1_156 g) ec56481_2270_1_132 ec56481_2270_1_137 (ec56481_2270_1_373 g)

theorem ec56481_2270_1_386 :
    ∀ (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec56481_2270_1_313 g) (OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement.size g) ec56481_2270_1_123 → @LE.le.{0} Real Real.instLE ec56481_2270_1_115 (OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement.size g) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec56481_2270_1_313 g) (Nat.add ec56481_2270_1_107 ec56481_2270_1_123) Bool.false :=
  fun (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) ↦ ec56481_2270_1_323 g ec56481_2270_1_115 (OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement.size g) ec56481_2270_1_107 ec56481_2270_1_123 (ec56481_2270_1_377 g)

theorem ec56481_2270_1_393 :
    ∀ (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 101990400020440404400) ec56481_2270_1_78 (ec56481_2270_1_308 g)) ec56481_2270_1_35 (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.pos ec56481_2270_1_78 (nat_lit 1)) :=
  fun (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) ↦ ec56481_2270_1_315 g (nat_lit 1) ec56481_2270_1_35 (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.nil (nat_lit 101990400020440404400)) (ec56481_2270_1_382 g)

theorem ec56481_2270_1_394 :
    ∀ (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 101990400020440404400) ec56481_2270_1_78 (ec56481_2270_1_308 g)) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg ec56481_2270_1_35) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.neg ec56481_2270_1_78 (nat_lit 1)) :=
  fun (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) ↦ ec56481_2270_1_314 g (nat_lit 1) ec56481_2270_1_35 (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.nil (nat_lit 101990400020440404400)) (ec56481_2270_1_382 g)

theorem ec56481_2270_1_395 :
    ∀ (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec56481_2270_1_313 g) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale (nat_lit 595) ec56481_2270_1_65) (Nat.mul (nat_lit 595) ec56481_2270_1_97) :=
  fun (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) ↦ ec56481_2270_1_321 g ec56481_2270_1_65 ec56481_2270_1_97 (nat_lit 595) (ec56481_2270_1_383 g)

theorem ec56481_2270_1_396 :
    ∀ (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec56481_2270_1_313 g) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale (nat_lit 100) ec56481_2270_1_65)) (Nat.mul (nat_lit 100) ec56481_2270_1_100) :=
  fun (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) ↦ ec56481_2270_1_322 g ec56481_2270_1_65 ec56481_2270_1_100 (nat_lit 100) (ec56481_2270_1_384 g)

theorem ec56481_2270_1_397 :
    ∀ (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec56481_2270_1_313 g) (ec56481_2270_1_83 g) ec56481_2270_1_165 → @Eq.{1} Real (ec56481_2270_1_83 g) (ec56481_2270_1_33 g) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec56481_2270_1_313 g) (Nat.add ec56481_2270_1_134 ec56481_2270_1_165) Bool.false :=
  fun (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) ↦ ec56481_2270_1_320 g (ec56481_2270_1_33 g) (ec56481_2270_1_83 g) ec56481_2270_1_134 ec56481_2270_1_165 (ec56481_2270_1_381 g)

theorem ec56481_2270_1_399 :
    ∀ (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec56481_2270_1_313 g) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale (nat_lit 10000000000) ec56481_2270_1_35)) (Nat.mul (nat_lit 10000000000) ec56481_2270_1_82) :=
  fun (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) ↦ ec56481_2270_1_322 g ec56481_2270_1_35 ec56481_2270_1_82 (nat_lit 10000000000) (ec56481_2270_1_394 g)

theorem ec56481_2270_1_400 :
    ∀ (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec56481_2270_1_313 g) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale (nat_lit 70) ec56481_2270_1_35) (Nat.mul (nat_lit 70) ec56481_2270_1_84) :=
  fun (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) ↦ ec56481_2270_1_321 g ec56481_2270_1_35 ec56481_2270_1_84 (nat_lit 70) (ec56481_2270_1_393 g)

theorem ec56481_2270_1_404 :
    ∀ (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec56481_2270_1_313 g) ec56481_2270_1_42 ec56481_2270_1_96 → @LT.lt.{0} Real Real.instLT ec56481_2270_1_71 ec56481_2270_1_42 → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec56481_2270_1_313 g) (Nat.add ec56481_2270_1_106 ec56481_2270_1_96) Bool.true :=
  fun (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) ↦ ec56481_2270_1_316 g ec56481_2270_1_71 ec56481_2270_1_42 ec56481_2270_1_106 ec56481_2270_1_96 (ec56481_2270_1_396 g)

theorem ec56481_2270_1_406 :
    ∀ (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement), @LT.lt.{0} Real Real.instLT OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.zero ec56481_2270_1_35 → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec56481_2270_1_313 g) (Nat.add (nat_lit 0) ec56481_2270_1_84) Bool.true :=
  fun (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) ↦ ec56481_2270_1_316 g OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.zero ec56481_2270_1_35 (nat_lit 0) ec56481_2270_1_84 (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.zeroM (ec56481_2270_1_313 g)) (ec56481_2270_1_393 g)

theorem ec56481_2270_1_407 :
    ∀ (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec56481_2270_1_313 g) (Nat.add (nat_lit 0) ec56481_2270_1_84) Bool.true :=
  fun (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) ↦ ec56481_2270_1_406 g OAI.NumberTheory.Transcendence.Arith.Scl.Rules.one_rule

theorem ec56481_2270_1_408 :
    ∀ (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec56481_2270_1_313 g) ec56481_2270_1_115 ec56481_2270_1_105 → @Eq.{1} Real ec56481_2270_1_115 ec56481_2270_1_43 → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec56481_2270_1_313 g) (Nat.add ec56481_2270_1_102 ec56481_2270_1_105) Bool.false :=
  fun (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) ↦ ec56481_2270_1_320 g ec56481_2270_1_43 ec56481_2270_1_115 ec56481_2270_1_102 ec56481_2270_1_105 (ec56481_2270_1_399 g)

theorem ec56481_2270_1_415 :
    ∀ (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement), @LT.lt.{0} Real Real.instLT (ec56481_2270_1_145 g) ec56481_2270_1_67 → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec56481_2270_1_313 g) (Nat.add ec56481_2270_1_150 ec56481_2270_1_172) Bool.true :=
  fun (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) ↦ ec56481_2270_1_316 g (ec56481_2270_1_145 g) ec56481_2270_1_67 ec56481_2270_1_150 ec56481_2270_1_172 (ec56481_2270_1_314 g ec56481_2270_1_51 (ec56481_2270_1_145 g) (ec56481_2270_1_281 g) (ec56481_2270_1_354 g)) (ec56481_2270_1_315 g ec56481_2270_1_66 ec56481_2270_1_67 (ec56481_2270_1_298 g) (ec56481_2270_1_347 g))

theorem ec56481_2270_1_416 :
    ∀ (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement), @Eq.{1} Real (ec56481_2270_1_104 g) (ec56481_2270_1_83 g) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec56481_2270_1_313 g) (Nat.add ec56481_2270_1_167 ec56481_2270_1_155) Bool.false :=
  fun (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) ↦ ec56481_2270_1_320 g (ec56481_2270_1_83 g) (ec56481_2270_1_104 g) ec56481_2270_1_167 ec56481_2270_1_155 (ec56481_2270_1_314 g ec56481_2270_1_58 (ec56481_2270_1_83 g) (ec56481_2270_1_295 g) (ec56481_2270_1_349 g)) (ec56481_2270_1_315 g ec56481_2270_1_53 (ec56481_2270_1_104 g) (ec56481_2270_1_288 g) (ec56481_2270_1_352 g))

theorem ec56481_2270_1_418 :
    ∀ (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec56481_2270_1_313 g) (Nat.add ec56481_2270_1_167 ec56481_2270_1_155) Bool.false :=
  fun (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) ↦ ec56481_2270_1_416 g (ec56481_2270_1_95 g)

theorem ec56481_2270_1_419 :
    ∀ (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec56481_2270_1_313 g) (Nat.mul (Nat.succ (nat_lit 25497599999999940429)) ec56481_2270_1_98) Bool.true :=
  fun (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) ↦ ec56481_2270_1_319 g ec56481_2270_1_98 Bool.true (nat_lit 25497599999999940429) (ec56481_2270_1_407 g)

theorem ec56481_2270_1_425 :
    ∀ (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec56481_2270_1_313 g) (Nat.mul (Nat.succ (nat_lit 25599)) ec56481_2270_1_235) Bool.false :=
  fun (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) ↦ ec56481_2270_1_319 g ec56481_2270_1_235 Bool.false (nat_lit 25599) (ec56481_2270_1_418 g)

theorem ec56481_2270_1_426 :
    ∀ (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec56481_2270_1_313 g) ec56481_2270_1_201 Bool.true → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec56481_2270_1_313 g) (Nat.add ec56481_2270_1_116 ec56481_2270_1_201) (Bool.or Bool.true Bool.true) :=
  fun (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) ↦ ec56481_2270_1_317 g ec56481_2270_1_116 ec56481_2270_1_201 Bool.true Bool.true (ec56481_2270_1_419 g)

theorem ec56481_2270_1_427 :
    ∀ (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec56481_2270_1_313 g) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.add (ec56481_2270_1_104 g) (ec56481_2270_1_14 g))) (Nat.add ec56481_2270_1_153 ec56481_2270_1_163) :=
  fun (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.addM (ec56481_2270_1_313 g) (ec56481_2270_1_104 g) (ec56481_2270_1_14 g) ec56481_2270_1_153 ec56481_2270_1_163 (ec56481_2270_1_314 g ec56481_2270_1_53 (ec56481_2270_1_104 g) (ec56481_2270_1_288 g) (ec56481_2270_1_352 g)) (ec56481_2270_1_314 g ec56481_2270_1_56 (ec56481_2270_1_14 g) (ec56481_2270_1_291 g) (ec56481_2270_1_351 g))

theorem ec56481_2270_1_432 :
    ∀ (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement), @Eq.{1} Real ec56481_2270_1_23 ec56481_2270_1_65 → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec56481_2270_1_313 g) (Nat.add ec56481_2270_1_180 ec56481_2270_1_97) Bool.false :=
  fun (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) ↦ ec56481_2270_1_318 g ec56481_2270_1_23 ec56481_2270_1_65 ec56481_2270_1_180 ec56481_2270_1_97 (ec56481_2270_1_314 g ec56481_2270_1_75 ec56481_2270_1_23 (ec56481_2270_1_302 g) (ec56481_2270_1_343 g)) (ec56481_2270_1_383 g)

theorem ec56481_2270_1_433 :
    ∀ (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec56481_2270_1_313 g) (Nat.add ec56481_2270_1_180 ec56481_2270_1_97) Bool.false :=
  fun (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) ↦ ec56481_2270_1_432 g (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.Scale.K2 Bool.false)

theorem ec56481_2270_1_436 :
    ∀ (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec56481_2270_1_331 g) (Nat.add ec56481_2270_1_171 ec56481_2270_1_175) Bool.false :=
  fun (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) ↦ ec56481_2270_1_435 g (ec56481_2270_1_95 g)

theorem ec56481_2270_1_437 :
    ∀ (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement), @LE.le.{0} Real Real.instLE (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale (nat_lit 256) ec56481_2270_1_17) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale (nat_lit 595) ec56481_2270_1_65) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec56481_2270_1_313 g) (Nat.add ec56481_2270_1_188 ec56481_2270_1_109) Bool.false :=
  fun (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) ↦ ec56481_2270_1_323 g (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale (nat_lit 256) ec56481_2270_1_17) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale (nat_lit 595) ec56481_2270_1_65) ec56481_2270_1_188 ec56481_2270_1_109 (ec56481_2270_1_322 g ec56481_2270_1_17 ec56481_2270_1_183 (nat_lit 256) (ec56481_2270_1_314 g ec56481_2270_1_77 ec56481_2270_1_17 (ec56481_2270_1_305 g) (ec56481_2270_1_311 g))) (ec56481_2270_1_395 g)

theorem ec56481_2270_1_438 :
    ∀ (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec56481_2270_1_313 g) (Nat.add ec56481_2270_1_188 ec56481_2270_1_109) Bool.false :=
  fun (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) ↦ ec56481_2270_1_437 g (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.Scale.enclose Bool.false (nat_lit 5) (nat_lit 256) (nat_lit 594) (nat_lit 595) (@Eq.refl.{1} Bool Bool.true) (@Eq.refl.{1} Bool Bool.true)).2

theorem ec56481_2270_1_439 :
    ∀ (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec56481_2270_1_313 g) ec56481_2270_1_229 Bool.false → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec56481_2270_1_313 g) (Nat.add ec56481_2270_1_241 ec56481_2270_1_229) (Bool.or Bool.false Bool.false) :=
  fun (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) ↦ ec56481_2270_1_317 g ec56481_2270_1_241 ec56481_2270_1_229 Bool.false Bool.false (ec56481_2270_1_425 g)

theorem ec56481_2270_1_440 :
    ∀ (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec56481_2270_1_313 g) (ec56481_2270_1_145 g) ec56481_2270_1_147 → @Eq.{1} Real (ec56481_2270_1_145 g) (ec56481_2270_1_129 g) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec56481_2270_1_313 g) (Nat.add ec56481_2270_1_230 ec56481_2270_1_147) Bool.false :=
  fun (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) ↦ ec56481_2270_1_320 g (ec56481_2270_1_129 g) (ec56481_2270_1_145 g) ec56481_2270_1_230 ec56481_2270_1_147 (ec56481_2270_1_427 g)

theorem ec56481_2270_1_443 :
    ∀ (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec56481_2270_1_313 g) (Nat.mul (Nat.succ (nat_lit 25599)) ec56481_2270_1_218) Bool.false :=
  fun (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) ↦ ec56481_2270_1_319 g ec56481_2270_1_218 Bool.false (nat_lit 25599) (ec56481_2270_1_433 g)

theorem ec56481_2270_1_445 :
    ∀ (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec56481_2270_1_313 g) (Nat.mul (Nat.succ (nat_lit 99)) ec56481_2270_1_236) Bool.false :=
  fun (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) ↦ ec56481_2270_1_319 g ec56481_2270_1_236 Bool.false (nat_lit 99) (ec56481_2270_1_438 g)

theorem ec56481_2270_1_446 :
    ∀ (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec56481_2270_1_331 g) (Nat.mul (Nat.succ (nat_lit 12799)) ec56481_2270_1_248) Bool.false :=
  fun (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) ↦ ec56481_2270_1_340 g ec56481_2270_1_248 Bool.false (nat_lit 12799) (ec56481_2270_1_436 g)

theorem ec56481_2270_1_450 :
    ∀ (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec56481_2270_1_313 g) ec56481_2270_1_222 Bool.false → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec56481_2270_1_313 g) (Nat.add ec56481_2270_1_228 ec56481_2270_1_222) (Bool.or Bool.false Bool.false) :=
  fun (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) ↦ ec56481_2270_1_317 g ec56481_2270_1_228 ec56481_2270_1_222 Bool.false Bool.false (ec56481_2270_1_443 g)

theorem ec56481_2270_1_451 :
    ∀ (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec56481_2270_1_313 g) ec56481_2270_1_253 Bool.true → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec56481_2270_1_313 g) (Nat.add ec56481_2270_1_244 ec56481_2270_1_253) (Bool.or Bool.false Bool.true) :=
  fun (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) ↦ ec56481_2270_1_317 g ec56481_2270_1_244 ec56481_2270_1_253 Bool.false Bool.true (ec56481_2270_1_445 g)

theorem ec56481_2270_1_452 :
    ∀ (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec56481_2270_1_331 g) ec56481_2270_1_243 Bool.false → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec56481_2270_1_331 g) (Nat.add ec56481_2270_1_252 ec56481_2270_1_243) (Bool.or Bool.false Bool.false) :=
  fun (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) ↦ ec56481_2270_1_338 g ec56481_2270_1_252 ec56481_2270_1_243 Bool.false Bool.false (ec56481_2270_1_446 g)

theorem ec56481_2270_1_454 :
    ∀ (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement), @LE.le.{0} Real Real.instLE (ec56481_2270_1_164 g) (ec56481_2270_1_14 g) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec56481_2270_1_313 g) (Nat.add ec56481_2270_1_133 ec56481_2270_1_162) Bool.false :=
  fun (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) ↦ ec56481_2270_1_370 g (ec56481_2270_1_315 g ec56481_2270_1_56 (ec56481_2270_1_14 g) (ec56481_2270_1_291 g) (ec56481_2270_1_351 g))

theorem ec56481_2270_1_458 :
    ∀ (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement), @Eq.{1} Real (ec56481_2270_1_83 g) (ec56481_2270_1_33 g) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec56481_2270_1_313 g) (Nat.add ec56481_2270_1_134 ec56481_2270_1_165) Bool.false :=
  fun (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) ↦ ec56481_2270_1_397 g (ec56481_2270_1_315 g ec56481_2270_1_58 (ec56481_2270_1_83 g) (ec56481_2270_1_295 g) (ec56481_2270_1_349 g))

theorem ec56481_2270_1_459 :
    ∀ (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec56481_2270_1_313 g) (Nat.add ec56481_2270_1_134 ec56481_2270_1_165) Bool.false :=
  fun (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) ↦ ec56481_2270_1_458 g (ec56481_2270_1_223 g)

theorem ec56481_2270_1_465 :
    ∀ (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec56481_2270_1_313 g) (Nat.mul (Nat.succ (nat_lit 25599)) ec56481_2270_1_221) Bool.false :=
  fun (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) ↦ ec56481_2270_1_319 g ec56481_2270_1_221 Bool.false (nat_lit 25599) (ec56481_2270_1_459 g)

theorem ec56481_2270_1_469 :
    ∀ (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement), @Eq.{1} Real (ec56481_2270_1_164 g) (ec56481_2270_1_156 g) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec56481_2270_1_313 g) (Nat.add ec56481_2270_1_135 ec56481_2270_1_131) Bool.false :=
  fun (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) ↦ ec56481_2270_1_320 g (ec56481_2270_1_156 g) (ec56481_2270_1_164 g) ec56481_2270_1_135 ec56481_2270_1_131 (ec56481_2270_1_314 g ec56481_2270_1_46 (ec56481_2270_1_156 g) (ec56481_2270_1_265 g) (ec56481_2270_1_356 g)) (ec56481_2270_1_315 g ec56481_2270_1_45 (ec56481_2270_1_164 g) (ec56481_2270_1_226 g) (ec56481_2270_1_358 g))

theorem ec56481_2270_1_470 :
    ∀ (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec56481_2270_1_313 g) (Nat.add ec56481_2270_1_135 ec56481_2270_1_131) Bool.false :=
  fun (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) ↦ ec56481_2270_1_469 g (ec56481_2270_1_158 g).2

theorem ec56481_2270_1_472 :
    ∀ (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec56481_2270_1_313 g) (Nat.mul (Nat.succ (nat_lit 25599)) ec56481_2270_1_214) Bool.false :=
  fun (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) ↦ ec56481_2270_1_319 g ec56481_2270_1_214 Bool.false (nat_lit 25599) (ec56481_2270_1_470 g)

theorem ec56481_2270_1_475 :
    ∀ (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement), @Eq.{1} Real (ec56481_2270_1_156 g) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale (nat_lit 100000) (OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement.size g)) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec56481_2270_1_313 g) (Nat.add ec56481_2270_1_132 ec56481_2270_1_137) Bool.false :=
  fun (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) ↦ ec56481_2270_1_385 g (ec56481_2270_1_315 g ec56481_2270_1_46 (ec56481_2270_1_156 g) (ec56481_2270_1_265 g) (ec56481_2270_1_356 g))

theorem ec56481_2270_1_476 :
    ∀ (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec56481_2270_1_313 g) (Nat.add ec56481_2270_1_132 ec56481_2270_1_137) Bool.false :=
  fun (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) ↦ ec56481_2270_1_475 g (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.Scale.linear (ec56481_2270_1_156 g) (OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement.size g) Bool.false (nat_lit 100000) (nat_lit 0) (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.Scale.left ec56481_2270_1_114 (OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement.size g) Bool.false (nat_lit 100000) (nat_lit 1) (ec56481_2270_1_64 ec56481_2270_1_31 (nat_lit 10) (nat_lit 1) (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.Scale.nat (nat_lit 10)))))

theorem ec56481_2270_1_477 :
    ∀ (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec56481_2270_1_313 g) ec56481_2270_1_216 Bool.false → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec56481_2270_1_313 g) (Nat.add ec56481_2270_1_215 ec56481_2270_1_216) (Bool.or Bool.false Bool.false) :=
  fun (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) ↦ ec56481_2270_1_317 g ec56481_2270_1_215 ec56481_2270_1_216 Bool.false Bool.false (ec56481_2270_1_472 g)

theorem ec56481_2270_1_481 :
    ∀ (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec56481_2270_1_313 g) (Nat.mul (Nat.succ (nat_lit 25599)) ec56481_2270_1_213) Bool.false :=
  fun (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) ↦ ec56481_2270_1_319 g ec56481_2270_1_213 Bool.false (nat_lit 25599) (ec56481_2270_1_476 g)

theorem ec56481_2270_1_482 :
    ∀ (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec56481_2270_1_313 g) (Nat.add ec56481_2270_1_251 ec56481_2270_1_273) (Bool.or Bool.false Bool.false) :=
  fun (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) ↦ ec56481_2270_1_371 g (ec56481_2270_1_372 g)

theorem ec56481_2270_1_486 :
    ∀ (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement), @LE.le.{0} Real Real.instLE ec56481_2270_1_115 (OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement.size g) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec56481_2270_1_313 g) (Nat.add ec56481_2270_1_107 ec56481_2270_1_123) Bool.false :=
  fun (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) ↦ ec56481_2270_1_386 g (ec56481_2270_1_366 g)

theorem ec56481_2270_1_487 :
    ∀ (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec56481_2270_1_313 g) (Nat.add ec56481_2270_1_107 ec56481_2270_1_123) Bool.false :=
  fun (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) ↦ ec56481_2270_1_486 g (OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement.size_large g)

theorem ec56481_2270_1_490 :
    ∀ (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec56481_2270_1_313 g) (Nat.mul (Nat.succ (nat_lit 2549759999)) ec56481_2270_1_204) Bool.false :=
  fun (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) ↦ ec56481_2270_1_319 g ec56481_2270_1_204 Bool.false (nat_lit 2549759999) (ec56481_2270_1_487 g)

theorem ec56481_2270_1_493 :
    ∀ (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec56481_2270_1_313 g) ec56481_2270_1_200 Bool.false → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec56481_2270_1_313 g) (Nat.add ec56481_2270_1_207 ec56481_2270_1_200) (Bool.or Bool.false Bool.false) :=
  fun (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) ↦ ec56481_2270_1_317 g ec56481_2270_1_207 ec56481_2270_1_200 Bool.false Bool.false (ec56481_2270_1_490 g)

theorem ec56481_2270_1_494 :
    ∀ (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement), @Eq.{1} Real (ec56481_2270_1_145 g) (ec56481_2270_1_129 g) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec56481_2270_1_313 g) (Nat.add ec56481_2270_1_230 ec56481_2270_1_147) Bool.false :=
  fun (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) ↦ ec56481_2270_1_440 g (ec56481_2270_1_315 g ec56481_2270_1_51 (ec56481_2270_1_145 g) (ec56481_2270_1_281 g) (ec56481_2270_1_354 g))

theorem ec56481_2270_1_496 :
    ∀ (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement), @Eq.{1} Real ec56481_2270_1_115 ec56481_2270_1_43 → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec56481_2270_1_313 g) (Nat.add ec56481_2270_1_102 ec56481_2270_1_105) Bool.false :=
  fun (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) ↦ ec56481_2270_1_408 g (ec56481_2270_1_376 g)

theorem ec56481_2270_1_497 :
    ∀ (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec56481_2270_1_313 g) (Nat.add ec56481_2270_1_102 ec56481_2270_1_105) Bool.false :=
  fun (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) ↦ ec56481_2270_1_496 g ec56481_2270_1_205

theorem ec56481_2270_1_501 :
    ∀ (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec56481_2270_1_313 g) (Nat.mul (Nat.succ (nat_lit 2549759999)) ec56481_2270_1_195) Bool.false :=
  fun (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) ↦ ec56481_2270_1_319 g ec56481_2270_1_195 Bool.false (nat_lit 2549759999) (ec56481_2270_1_497 g)

theorem ec56481_2270_1_503 :
    ∀ (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement), @LT.lt.{0} Real Real.instLT ec56481_2270_1_71 ec56481_2270_1_42 → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec56481_2270_1_313 g) (Nat.add ec56481_2270_1_106 ec56481_2270_1_96) Bool.true :=
  fun (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) ↦ ec56481_2270_1_404 g (ec56481_2270_1_400 g)

theorem ec56481_2270_1_504 :
    ∀ (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec56481_2270_1_313 g) (Nat.add ec56481_2270_1_106 ec56481_2270_1_96) Bool.true :=
  fun (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) ↦ ec56481_2270_1_503 g OAI.NumberTheory.Transcendence.Arith.Scl.Rules.log_two_false.2

theorem ec56481_2270_1_505 :
    ∀ (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec56481_2270_1_313 g) (Nat.mul (Nat.succ (nat_lit 850)) ec56481_2270_1_197) Bool.true :=
  fun (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) ↦ ec56481_2270_1_319 g ec56481_2270_1_197 Bool.true (nat_lit 850) (ec56481_2270_1_504 g)

theorem ec56481_2270_1_507 :
    ∀ (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec56481_2270_1_331 g) (Nat.add ec56481_2270_1_119 ec56481_2270_1_130) Bool.false :=
  fun (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) ↦ ec56481_2270_1_506 g (OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement.size_large g)

theorem ec56481_2270_1_508 :
    ∀ (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec56481_2270_1_331 g) (Nat.mul (Nat.succ (nat_lit 12799)) ec56481_2270_1_209) Bool.false :=
  fun (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) ↦ ec56481_2270_1_340 g ec56481_2270_1_209 Bool.false (nat_lit 12799) (ec56481_2270_1_507 g)

theorem ec56481_2270_1_511 :
    ∀ (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec56481_2270_1_331 g) ec56481_2270_1_206 Bool.false → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec56481_2270_1_331 g) (Nat.add ec56481_2270_1_212 ec56481_2270_1_206) (Bool.or Bool.false Bool.false) :=
  fun (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) ↦ ec56481_2270_1_338 g ec56481_2270_1_212 ec56481_2270_1_206 Bool.false Bool.false (ec56481_2270_1_508 g)

theorem ec56481_2270_1_521 :
    ∀ (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec56481_2270_1_313 g) (Nat.add ec56481_2270_1_241 ec56481_2270_1_229) (Bool.or Bool.false Bool.false) :=
  fun (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) ↦ ec56481_2270_1_439 g (ec56481_2270_1_465 g)

theorem ec56481_2270_1_523 :
    ∀ (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec56481_2270_1_313 g) ec56481_2270_1_289 Bool.false → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec56481_2270_1_313 g) (Nat.add ec56481_2270_1_278 ec56481_2270_1_289) (Bool.or Bool.false Bool.false) :=
  fun (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) ↦ ec56481_2270_1_317 g ec56481_2270_1_278 ec56481_2270_1_289 Bool.false Bool.false (ec56481_2270_1_521 g)

theorem ec56481_2270_1_528 :
    ∀ (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec56481_2270_1_331 g) (Nat.add ec56481_2270_1_252 ec56481_2270_1_243) (Bool.or Bool.false Bool.false) :=
  fun (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) ↦ ec56481_2270_1_452 g (ec56481_2270_1_485 g)

theorem ec56481_2270_1_529 :
    ∀ (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec56481_2270_1_331 g) ec56481_2270_1_290 Bool.false → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec56481_2270_1_331 g) (Nat.add ec56481_2270_1_280 ec56481_2270_1_290) (Bool.or Bool.false Bool.false) :=
  fun (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) ↦ ec56481_2270_1_338 g ec56481_2270_1_280 ec56481_2270_1_290 Bool.false Bool.false (ec56481_2270_1_528 g)

theorem ec56481_2270_1_530 :
    ∀ (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec56481_2270_1_313 g) (Nat.add ec56481_2270_1_116 ec56481_2270_1_201) (Bool.or Bool.true Bool.true) :=
  fun (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) ↦ ec56481_2270_1_426 g (ec56481_2270_1_505 g)

theorem ec56481_2270_1_531 :
    ∀ (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec56481_2270_1_313 g) (Nat.add ec56481_2270_1_215 ec56481_2270_1_216) (Bool.or Bool.false Bool.false) :=
  fun (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) ↦ ec56481_2270_1_477 g (ec56481_2270_1_481 g)

theorem ec56481_2270_1_532 :
    ∀ (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec56481_2270_1_313 g) (Nat.add ec56481_2270_1_207 ec56481_2270_1_200) (Bool.or Bool.false Bool.false) :=
  fun (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) ↦ ec56481_2270_1_493 g (ec56481_2270_1_501 g)

theorem ec56481_2270_1_534 :
    ∀ (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec56481_2270_1_313 g) ec56481_2270_1_271 Bool.false → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec56481_2270_1_313 g) (Nat.add ec56481_2270_1_263 ec56481_2270_1_271) (Bool.or Bool.false Bool.false) :=
  fun (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) ↦ ec56481_2270_1_317 g ec56481_2270_1_263 ec56481_2270_1_271 Bool.false Bool.false (ec56481_2270_1_532 g)

theorem ec56481_2270_1_537 :
    ∀ (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec56481_2270_1_313 g) (Nat.add ec56481_2270_1_278 ec56481_2270_1_289) (Bool.or Bool.false Bool.false) :=
  fun (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) ↦ ec56481_2270_1_523 g (ec56481_2270_1_482 g)

theorem ec56481_2270_1_538 :
    ∀ (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec56481_2270_1_313 g) (Nat.add ec56481_2270_1_244 ec56481_2270_1_253) (Bool.or Bool.false Bool.true) :=
  fun (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) ↦ ec56481_2270_1_451 g (ec56481_2270_1_530 g)

theorem ec56481_2270_1_539 :
    ∀ (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec56481_2270_1_313 g) ec56481_2270_1_299 Bool.true → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec56481_2270_1_313 g) (Nat.add ec56481_2270_1_303 ec56481_2270_1_299) (Bool.or Bool.false Bool.true) :=
  fun (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) ↦ ec56481_2270_1_317 g ec56481_2270_1_303 ec56481_2270_1_299 Bool.false Bool.true (ec56481_2270_1_537 g)

theorem ec56481_2270_1_540 :
    ∀ (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec56481_2270_1_313 g) ec56481_2270_1_293 Bool.false → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec56481_2270_1_313 g) (Nat.add ec56481_2270_1_282 ec56481_2270_1_293) (Bool.or Bool.true Bool.false) :=
  fun (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) ↦ ec56481_2270_1_317 g ec56481_2270_1_282 ec56481_2270_1_293 Bool.true Bool.false (ec56481_2270_1_538 g)

theorem ec56481_2270_1_541 :
    ∀ (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec56481_2270_1_331 g) (Nat.add ec56481_2270_1_212 ec56481_2270_1_206) (Bool.or Bool.false Bool.false) :=
  fun (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) ↦ ec56481_2270_1_511 g (ec56481_2270_1_516 g)

theorem ec56481_2270_1_542 :
    ∀ (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec56481_2270_1_331 g) ec56481_2270_1_277 Bool.false → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec56481_2270_1_331 g) (Nat.add ec56481_2270_1_266 ec56481_2270_1_277) (Bool.or Bool.false Bool.false) :=
  fun (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) ↦ ec56481_2270_1_338 g ec56481_2270_1_266 ec56481_2270_1_277 Bool.false Bool.false (ec56481_2270_1_541 g)

theorem ec56481_2270_1_545 :
    ∀ (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec56481_2270_1_331 g) (Nat.add ec56481_2270_1_280 ec56481_2270_1_290) (Bool.or Bool.false Bool.false) :=
  fun (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) ↦ ec56481_2270_1_529 g (ec56481_2270_1_520 g)

theorem ec56481_2270_1_546 :
    ∀ (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec56481_2270_1_331 g) ec56481_2270_1_309 Bool.true → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec56481_2270_1_331 g) (Nat.add ec56481_2270_1_304 ec56481_2270_1_309) (Bool.or Bool.false Bool.true) :=
  fun (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) ↦ ec56481_2270_1_338 g ec56481_2270_1_304 ec56481_2270_1_309 Bool.false Bool.true (ec56481_2270_1_545 g)

theorem ec56481_2270_1_547 :
    ∀ (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec56481_2270_1_313 g) (Nat.add ec56481_2270_1_263 ec56481_2270_1_271) (Bool.or Bool.false Bool.false) :=
  fun (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) ↦ ec56481_2270_1_534 g (ec56481_2270_1_531 g)

theorem ec56481_2270_1_548 :
    ∀ (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec56481_2270_1_331 g) (Nat.add ec56481_2270_1_266 ec56481_2270_1_277) (Bool.or Bool.false Bool.false) :=
  fun (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) ↦ ec56481_2270_1_542 g (ec56481_2270_1_533 g)

theorem ec56481_2270_1_549 :
    ∀ (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec56481_2270_1_313 g) (Nat.add ec56481_2270_1_282 ec56481_2270_1_293) (Bool.or Bool.true Bool.false) :=
  fun (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) ↦ ec56481_2270_1_540 g (ec56481_2270_1_547 g)

theorem ec56481_2270_1_550 :
    ∀ (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec56481_2270_1_313 g) ec56481_2270_1_341 Bool.true → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec56481_2270_1_313 g) (Nat.add ec56481_2270_1_307 ec56481_2270_1_341) (Bool.or Bool.true Bool.true) :=
  fun (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) ↦ ec56481_2270_1_317 g ec56481_2270_1_307 ec56481_2270_1_341 Bool.true Bool.true (ec56481_2270_1_549 g)

theorem ec56481_2270_1_551 :
    ∀ (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec56481_2270_1_331 g) (Nat.add ec56481_2270_1_284 ec56481_2270_1_296) (Bool.or Bool.true Bool.false) :=
  fun (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) ↦ ec56481_2270_1_544 g (ec56481_2270_1_548 g)

theorem ec56481_2270_1_552 :
    ∀ (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec56481_2270_1_331 g) ec56481_2270_1_342 Bool.true → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec56481_2270_1_331 g) (Nat.add ec56481_2270_1_324 ec56481_2270_1_342) (Bool.or Bool.true Bool.true) :=
  fun (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) ↦ ec56481_2270_1_338 g ec56481_2270_1_324 ec56481_2270_1_342 Bool.true Bool.true (ec56481_2270_1_551 g)

theorem ec56481_2270_1_582 :
    ∀ (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) (z : Fin (ec56481_2270_1_6 g) → OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement.σ g → Int) (i : Fin (ec56481_2270_1_6 g)) (t : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement.σ g) {g_1 : Int → Int}, @Eq.{1} (Int → Int) (ec56481_2270_1_581 g z i t) g_1 → ∀ (a : Int), @Eq.{1} Int (ec56481_2270_1_581 g z i t a) (g_1 a) :=
  fun (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) (z : Fin (ec56481_2270_1_6 g) → OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement.σ g → Int) (i : Fin (ec56481_2270_1_6 g)) (t : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement.σ g) ↦ @congrFun'.{1, 1} Int Int (ec56481_2270_1_581 g z i t)

theorem ec56481_2270_1_584 :
    ∀ (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) (z : Fin (ec56481_2270_1_6 g) → OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement.σ g → Int) (i : Fin (ec56481_2270_1_6 g)) (t : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement.σ g) {a₂ : Int} (f : Int → Int → Int), @Eq.{1} Int (ec56481_2270_1_580 g z i t) a₂ → @Eq.{1} (Int → Int) (f (ec56481_2270_1_580 g z i t)) (f a₂) :=
  fun (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) (z : Fin (ec56481_2270_1_6 g) → OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement.σ g → Int) (i : Fin (ec56481_2270_1_6 g)) (t : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement.σ g) ↦ @congrArg.{1, 1} Int (Int → Int) (ec56481_2270_1_580 g z i t)

theorem ec56481_2270_1_585 :
    ∀ (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) (z : Fin (ec56481_2270_1_6 g) → OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement.σ g → Int) (i : Fin (ec56481_2270_1_6 g)) {g_1 : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement.σ g → Int}, @Eq.{1} (OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement.σ g → Int) (ec56481_2270_1_579 g z i) g_1 → ∀ (a : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement.σ g), @Eq.{1} Int (ec56481_2270_1_579 g z i a) (g_1 a) :=
  fun (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) (z : Fin (ec56481_2270_1_6 g) → OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement.σ g → Int) (i : Fin (ec56481_2270_1_6 g)) ↦ @congrFun.{1, 1} (OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement.σ g) (fun (a : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement.σ g) ↦ Int) (ec56481_2270_1_579 g z i)

theorem ec56481_2270_1_586 :
    ∀ (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) (z : Fin (ec56481_2270_1_6 g) → OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement.σ g → Int) (i : Fin (ec56481_2270_1_6 g)) (t : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement.σ g) {a₂ : Int} (f : Int → Prop), @Eq.{1} Int (ec56481_2270_1_583 g z i t) a₂ → @Eq.{1} Prop (f (ec56481_2270_1_583 g z i t)) (f a₂) :=
  fun (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) (z : Fin (ec56481_2270_1_6 g) → OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement.σ g → Int) (i : Fin (ec56481_2270_1_6 g)) (t : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement.σ g) ↦ @ec56481_2270_1_0 (ec56481_2270_1_583 g z i t)

theorem ec56481_2270_1_587 :
    ∀ (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) (f : Fin (ec56481_2270_1_6 g) → Nat) (z : Fin (ec56481_2270_1_6 g) → OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement.σ g → Int) (i : Fin (ec56481_2270_1_6 g)) (t : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement.σ g) {β : Prop}, @Eq.{1} Prop (ec56481_2270_1_576 g f i (ec56481_2270_1_583 g z i t)) β → β → ec56481_2270_1_576 g f i (ec56481_2270_1_583 g z i t) :=
  fun (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) (f : Fin (ec56481_2270_1_6 g) → Nat) (z : Fin (ec56481_2270_1_6 g) → OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement.σ g → Int) (i : Fin (ec56481_2270_1_6 g)) (t : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement.σ g) ↦ @Eq.mpr.{0} (ec56481_2270_1_576 g f i (ec56481_2270_1_583 g z i t))

namespace Labels

variable {g} (v : g.Labels)

section

@[reducible] noncomputable def ec56481_3462_1_12 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 40000000004) ec56481_3462_1_1

@[reducible] noncomputable def ec56481_3462_1_17 :
    Nat → Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.neg ec56481_3462_1_12

@[reducible] noncomputable def ec56481_3462_1_18 :
    Nat → Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.pos ec56481_3462_1_12

@[reducible] noncomputable def ec56481_3462_1_20 :
    Nat :=
  ec56481_3462_1_18 (nat_lit 1)

@[reducible] noncomputable def ec56481_3462_1_22 :
    Nat :=
  ec56481_3462_1_17 (nat_lit 1)

@[reducible] noncomputable def ec56481_3462_1_23 :
    Nat :=
  Nat.mul (nat_lit 10000000000) ec56481_3462_1_22

@[reducible] noncomputable def ec56481_3462_1_25 :
    Nat :=
  ec56481_3462_1_18 ec56481_3462_1_1

@[reducible] noncomputable def ec56481_3462_1_26 :
    Nat :=
  Nat.add (nat_lit 0) ec56481_3462_1_20

@[reducible] noncomputable def ec56481_3462_1_31 :
    Nat :=
  Nat.mul (Nat.succ (nat_lit 9999999999)) ec56481_3462_1_26

@[reducible] noncomputable def ec56481_3462_1_39 :
    Nat :=
  Nat.add ec56481_3462_1_23 ec56481_3462_1_25

@[reducible] noncomputable def ec56481_3462_1_75 :
    OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 40000000004) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 40000000004) ec56481_3462_1_1) :=
  @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 40000000004) ec56481_3462_1_1 ec56481_3462_1_66 ec56481_3462_1_27

@[reducible] noncomputable def ec56481_3462_1_82 :
    OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 40000000004) ec56481_3462_1_12 ec56481_3462_1_75

theorem ec56481_3462_1_83 :
    ∀ (d : Nat) (x : Real) (t : OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 40000000004) d), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 40000000004) ec56481_3462_1_12 ec56481_3462_1_75 (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 40000000004) d) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 40000000004) d x t) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 40000000004) ec56481_3462_1_12 ec56481_3462_1_75) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg x) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.neg ec56481_3462_1_12 d) :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.atomM (nat_lit 40000000004) ec56481_3462_1_12 ec56481_3462_1_75

theorem ec56481_3462_1_84 :
    @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 40000000004) ec56481_3462_1_12 ec56481_3462_1_75 ec56481_3462_1_12 ec56481_3462_1_75 :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.full (nat_lit 40000000004) ec56481_3462_1_12 ec56481_3462_1_75

theorem ec56481_3462_1_85 :
    ∀ (d : Nat) (x : Real) (t : OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 40000000004) d), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 40000000004) ec56481_3462_1_12 ec56481_3462_1_75 (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 40000000004) d) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 40000000004) d x t) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 40000000004) ec56481_3462_1_12 ec56481_3462_1_75) x (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.pos ec56481_3462_1_12 d) :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.atomP (nat_lit 40000000004) ec56481_3462_1_12 ec56481_3462_1_75

@[reducible] noncomputable def ec56481_3462_1_91 :
    OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 139888) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 139888) ec56481_3462_1_13) :=
  fun (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) ↦ @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 139888) ec56481_3462_1_13 (ec56481_3462_1_45 g) ec56481_3462_1_67

theorem ec56481_3462_1_106 :
    @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 40000000004) ec56481_3462_1_12 ec56481_3462_1_75 ec56481_3462_1_1 ec56481_3462_1_27 :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.tail (nat_lit 40000000004) ec56481_3462_1_12 ec56481_3462_1_75 ec56481_3462_1_1 ec56481_3462_1_66 ec56481_3462_1_27 ec56481_3462_1_84

end

end Labels

end OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement
end
end

section
-- module Solutions.OAIQ844VE.EffectiveVojta_Obstruction_TaylorProbes
attribute [-instance] _root_.AlgebraicGeometry.AffineSpace.instSmoothOverSchemeInferInstanceOverClass_solutions _root_.AlgebraicGeometry.IsSchemeTheoreticallyDominant.instToImage_solutions _root_.AlgebraicGeometry.Scheme.IdealSheafData.instIsIntegralSubschemeVanishingIdealClosureCarrierCarrierCommRingCatSingletonSet_solutions _root_.AlgebraicGeometry.Scheme.IdealSheafData.instIsReducedSubschemeVanishingIdeal_solutions _root_.AlgebraicGeometry.flat_fromSpecStalk _root_.DualNumber.localRing _root_.OAI.NumberTheory.ABC.Scale.instNeZeroNatMstar _root_.OAI.NumberTheory.ABC.Scale.instNeZeroNatN _root_.OAI.NumberTheory.ABC.Scale.instNeZeroNatN_1 _root_.OAI.NumberTheory.EffectiveVojta.ManySortedModel.Cost.instIsOrderedAddMonoid _root_.OAI.NumberTheory.EffectiveVojta.ManySortedModel.instCommSemiringN _root_.OAI.NumberTheory.Transcendence.Deep.instPreservesLimitsOfShapeArrowLeftFunc_solutions _root_.OAI.NumberTheory.Transcendence.Deep.instPreservesLimitsOfShapeArrowRightFunc_solutions _root_.OAI.NumberTheory.Transcendence.GA.Piece.instMulDeg0 _root_.OAI.NumberTheory.Transcendence.GA.Piece.instOneDeg0
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

/-!
# Taylor probes

We specialize the integer probes used in the bounded-degree Vojta inequality.
The two blocks have different multipliers and degree bounds. The final
obstruction uses only a subset of the Taylor columns.
-/

section
noncomputable section

namespace OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement

open Real (exp)
open OAI.NumberTheory.Vojta.Geometry.Jacobian.JetObstruction (Plan J)
open OAI.NumberTheory.Transcendence.PolyAction

variable (g : JetAgreement)

lemma rate_nn (a : Bool) : 0 ≤ g.rate a := by
  cases a
  · exact add_nonneg g.low_nn g.margin_pos.le
  · exact g.C_pos.le

/-- There are just two multipliers (`1` and `m₀`). -/
def plan : Plan g.σ Bool where
  q := fun
    | false => 1
    | true => g.m₀
  K a := g.rate a * g.K
  K_nn a := mul_nonneg (g.rate_nn a) g.K_pos.le

variable (T : ℕ)

@[reducible] noncomputable def ec96553_3747_1_28 :
    OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement → Bool → Real :=
  fun (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) (a : Bool) ↦ OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement.rate g a

@[reducible] noncomputable def ec96553_3747_1_29 :
    OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement → Real :=
  fun (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) ↦ OAI.NumberTheory.ABC.Scale.S (OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement.scale g)

@[reducible] noncomputable def ec96553_3747_1_31 :
    OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement → Nat → Nat :=
  fun (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) (T : Nat) ↦ OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement.depth g T

@[reducible] noncomputable def ec96553_3747_1_83 :
    OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement → Real :=
  fun (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.true (OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement.C g)

@[reducible] noncomputable def ec96553_3747_1_91 :
    OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement → Real :=
  fun (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.true (OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement.K g)

@[reducible] noncomputable def ec96553_3747_1_106 :
    OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement → Real :=
  fun (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.true (ec96553_3747_1_29 g)

@[reducible] noncomputable def ec96553_3747_1_127 :
    OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement → Real → Real :=
  fun (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.add (ec96553_3747_1_83 g)

@[reducible] noncomputable def ec96553_3747_1_155 :
    OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement → Real :=
  fun (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale (nat_lit 4) (ec96553_3747_1_83 g)

@[reducible] noncomputable def ec96553_3747_1_159 :
    OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement → Nat → Real :=
  fun (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) (T : Nat) ↦ ec96553_3747_1_57 (ec96553_3747_1_31 g T)

@[reducible] noncomputable def ec96553_3747_1_163 :
    OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement → Real :=
  fun (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale (nat_lit 100) (ec96553_3747_1_83 g)

@[reducible] noncomputable def ec96553_3747_1_170 :
    OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement → Real :=
  fun (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale (nat_lit 3) (ec96553_3747_1_106 g)

@[reducible] noncomputable def ec96553_3747_1_201 :
    OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement → Bool → Real :=
  fun (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) (a : Bool) ↦ @OAI.NumberTheory.Vojta.Geometry.Jacobian.JetObstruction.Plan.K (OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement.σ g) Bool (OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement.plan g) a

@[reducible] noncomputable def ec96553_3747_1_219 :
    OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement → Nat → Real :=
  fun (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) (T : Nat) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale (nat_lit 2) (ec96553_3747_1_159 g T)

@[reducible] noncomputable def ec96553_3747_1_222 :
    OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement → Nat → Real :=
  fun (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) (T : Nat) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.true (ec96553_3747_1_159 g T)

@[reducible] noncomputable def ec96553_3747_1_224 :
    OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement → Nat → Real :=
  fun (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) (T : Nat) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale (nat_lit 8) (ec96553_3747_1_159 g T)

@[reducible] noncomputable def ec96553_3747_1_246 :
    OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement → Real :=
  fun (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) ↦ ec96553_3747_1_127 g ec96553_3747_1_85

@[reducible] noncomputable def ec96553_3747_1_254 :
    OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement → Nat → Real → Real :=
  fun (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) (T : Nat) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.add (ec96553_3747_1_222 g T)

@[reducible] noncomputable def ec96553_3747_1_257 :
    OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement → Real :=
  fun (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) ↦ ec96553_3747_1_127 g (ec96553_3747_1_91 g)

@[reducible] noncomputable def ec96553_3747_1_259 :
    OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement → Real → Real :=
  fun (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) ↦ ec96553_3747_1_184 (OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement.K g)

@[reducible] noncomputable def ec96553_3747_1_279 :
    OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 404) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 404) (nat_lit 1)) :=
  fun (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) ↦ @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 404) (nat_lit 1) (ec96553_3747_1_83 g) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.nil (nat_lit 404))

@[reducible] noncomputable def ec96553_3747_1_280 :
    OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 44) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 44) (nat_lit 1)) :=
  @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 44) (nat_lit 1) ec96553_3747_1_93 (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.nil (nat_lit 44))

@[reducible] noncomputable def ec96553_3747_1_285 :
    OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 9393373408) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 9393373408) (nat_lit 1)) :=
  @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 9393373408) (nat_lit 1) ec96553_3747_1_164 (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.nil (nat_lit 9393373408))

@[reducible] noncomputable def ec96553_3747_1_286 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 4695638028) ec96553_3747_1_249

@[reducible] noncomputable def ec96553_3747_1_289 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 75121819984) ec96553_3747_1_232

@[reducible] noncomputable def ec96553_3747_1_290 :
    OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 40000000004) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 40000000004) (nat_lit 1)) :=
  @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 40000000004) (nat_lit 1) ec96553_3747_1_164 (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.nil (nat_lit 40000000004))

@[reducible] noncomputable def ec96553_3747_1_294 :
    OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement → Nat → Real :=
  fun (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) (T : Nat) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.add (ec96553_3747_1_91 g) (ec96553_3747_1_154 T)

@[reducible] noncomputable def ec96553_3747_1_295 :
    Real → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 18782552352) ec96553_3747_1_248 → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 18782552352) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 18782552352) ec96553_3747_1_248) :=
  @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 18782552352) ec96553_3747_1_248

@[reducible] noncomputable def ec96553_3747_1_296 :
    OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 236048) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 236048) (nat_lit 1)) :=
  @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 236048) (nat_lit 1) ec96553_3747_1_164 (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.nil (nat_lit 236048))

@[reducible] noncomputable def ec96553_3747_1_298 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 5145136) ec96553_3747_1_271

@[reducible] noncomputable def ec96553_3747_1_304 :
    OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 12) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 12) (nat_lit 1)) :=
  ec96553_3747_1_38 ec96553_3747_1_164 (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.nil (nat_lit 12))

@[reducible] noncomputable def ec96553_3747_1_306 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 18782552352) ec96553_3747_1_248

@[reducible] noncomputable def ec96553_3747_1_307 :
    OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement → Real :=
  fun (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) ↦ ec96553_3747_1_184 (OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement.C g) (OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement.K g)

@[reducible] noncomputable def ec96553_3747_1_309 :
    OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement → Nat → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 12) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 12) (nat_lit 1)) :=
  fun (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) (T : Nat) ↦ ec96553_3747_1_38 (ec96553_3747_1_159 g T) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.nil (nat_lit 12))

@[reducible] noncomputable def ec96553_3747_1_310 :
    OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement → Nat → Bool → Nat :=
  fun (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) (T : Nat) (a : Bool) ↦ @OAI.NumberTheory.Vojta.Geometry.Jacobian.JetObstruction.Plan.L (OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement.σ g) Bool (OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement.plan g) T (ec96553_3747_1_31 g T) a

@[reducible] noncomputable def ec96553_3747_1_311 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 18780455104) ec96553_3747_1_240

@[reducible] noncomputable def ec96553_3747_1_317 :
    OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 18782552352) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 18782552352) (nat_lit 1)) :=
  ec96553_3747_1_1 ec96553_3747_1_164 (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.nil (nat_lit 18782552352))

@[reducible] noncomputable def ec96553_3747_1_319 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 4695638036) ec96553_3747_1_252

@[reducible] noncomputable def ec96553_3747_1_320 :
    OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 5145136) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 5145136) (nat_lit 1)) :=
  @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 5145136) (nat_lit 1) ec96553_3747_1_164 (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.nil (nat_lit 5145136))

@[reducible] noncomputable def ec96553_3747_1_322 :
    OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement → Nat → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 36) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 36) (nat_lit 1)) :=
  fun (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) (T : Nat) ↦ @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 36) (nat_lit 1) (ec96553_3747_1_159 g T) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.nil (nat_lit 36))

@[reducible] noncomputable def ec96553_3747_1_336 :
    OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement → Bool → Real :=
  fun (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) (a : Bool) ↦ ec96553_3747_1_184 (ec96553_3747_1_28 g a) (OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement.K g)

@[reducible] noncomputable def ec96553_3747_1_339 :
    OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement → Nat → Real :=
  fun (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) (T : Nat) ↦ ec96553_3747_1_231 (ec96553_3747_1_31 g T)

@[reducible] noncomputable def ec96553_3747_1_340 :
    OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement → Bool → Nat :=
  fun (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) (a : Bool) ↦ @MvPolynomial.totalDegree.{0, 0} Int (OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement.σ g) Int.instCommSemiring (@OAI.NumberTheory.Vojta.Geometry.Jacobian.JetObstruction.Plan.q (OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement.σ g) Bool (OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement.plan g) a)

@[reducible] noncomputable def ec96553_3747_1_354 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 18782552352) ec96553_3747_1_306

@[reducible] noncomputable def ec96553_3747_1_355 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 4695638036) ec96553_3747_1_319

@[reducible] noncomputable def ec96553_3747_1_358 :
    OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement → Real :=
  fun (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.true (ec96553_3747_1_307 g)

@[reducible] noncomputable def ec96553_3747_1_360 :
    Real → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 18782552352) ec96553_3747_1_306 → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 18782552352) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 18782552352) ec96553_3747_1_306) :=
  @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 18782552352) ec96553_3747_1_306

@[reducible] noncomputable def ec96553_3747_1_365 :
    OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement → Nat → Real :=
  fun (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) (T : Nat) ↦ ec96553_3747_1_259 g (ec96553_3747_1_86 T)

@[reducible] noncomputable def ec96553_3747_1_372 :
    OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement → Nat → Real :=
  fun (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) ↦ ec96553_3747_1_333 (OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement.C g)

@[reducible] noncomputable def ec96553_3747_1_384 :
    OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement → Bool → Real :=
  fun (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) (a : Bool) ↦ ec96553_3747_1_57 (ec96553_3747_1_340 g a)

@[reducible] noncomputable def ec96553_3747_1_387 :
    OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement → Real :=
  fun (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) ↦ ec96553_3747_1_259 g ec96553_3747_1_164

@[reducible] noncomputable def ec96553_3747_1_390 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 18782552352) ec96553_3747_1_354

@[reducible] noncomputable def ec96553_3747_1_393 :
    Real → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 18782552352) ec96553_3747_1_354 → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 18782552352) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 18782552352) ec96553_3747_1_354) :=
  @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 18782552352) ec96553_3747_1_354

@[reducible] noncomputable def ec96553_3747_1_395 :
    OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement → Nat → Real :=
  fun (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) (T : Nat) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.true (ec96553_3747_1_365 g T)

@[reducible] noncomputable def ec96553_3747_1_404 :
    OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement → Bool → Real :=
  fun (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) (a : Bool) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.true (ec96553_3747_1_384 g a)

@[reducible] noncomputable def ec96553_3747_1_409 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 18782552352) ec96553_3747_1_390

@[reducible] noncomputable def ec96553_3747_1_417 :
    Real → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 18782552352) ec96553_3747_1_390 → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 18782552352) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 18782552352) ec96553_3747_1_390) :=
  @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 18782552352) ec96553_3747_1_390

@[reducible] noncomputable def ec96553_3747_1_421 :
    OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 12) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 12) (nat_lit 1)) :=
  fun (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) ↦ ec96553_3747_1_38 (ec96553_3747_1_358 g) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.nil (nat_lit 12))

@[reducible] noncomputable def ec96553_3747_1_423 :
    OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 44) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 44) ec96553_3747_1_78) :=
  @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 44) ec96553_3747_1_78 ec96553_3747_1_84 ec96553_3747_1_280

@[reducible] noncomputable def ec96553_3747_1_424 :
    OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 48) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 48) ec96553_3747_1_75) :=
  @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 48) ec96553_3747_1_75 ec96553_3747_1_98 ec96553_3747_1_234

@[reducible] noncomputable def ec96553_3747_1_425 :
    OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement → Nat → Bool → Real :=
  fun (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) (T : Nat) (a : Bool) ↦ ec96553_3747_1_184 (ec96553_3747_1_201 g a) (ec96553_3747_1_86 T)

@[reducible] noncomputable def ec96553_3747_1_437 :
    OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement → Real :=
  fun (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) ↦ ec96553_3747_1_372 g ec96553_3747_1_116

@[reducible] noncomputable def ec96553_3747_1_439 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 18782552352) ec96553_3747_1_409

@[reducible] noncomputable def ec96553_3747_1_443 :
    Real → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 18782552352) ec96553_3747_1_409 → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 18782552352) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 18782552352) ec96553_3747_1_409) :=
  @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 18782552352) ec96553_3747_1_409

@[reducible] noncomputable def ec96553_3747_1_447 :
    OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement → Real :=
  fun (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) ↦ ec96553_3747_1_372 g ec96553_3747_1_109

@[reducible] noncomputable def ec96553_3747_1_450 :
    OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement → Nat → Real → Real :=
  fun (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) (T : Nat) ↦ ec96553_3747_1_184 (ec96553_3747_1_365 g T)

@[reducible] noncomputable def ec96553_3747_1_451 :
    OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement → Nat → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 4695638028) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 4695638028) (nat_lit 1)) :=
  fun (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) (T : Nat) ↦ @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 4695638028) (nat_lit 1) (ec96553_3747_1_395 g T) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.nil (nat_lit 4695638028))

@[reducible] noncomputable def ec96553_3747_1_452 :
    OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement → Nat → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 18782552352) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 18782552352) (nat_lit 1)) :=
  fun (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) (T : Nat) ↦ ec96553_3747_1_1 (ec96553_3747_1_395 g T) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.nil (nat_lit 18782552352))

@[reducible] noncomputable def ec96553_3747_1_453 :
    OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement → Nat → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 4695638036) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 4695638036) (nat_lit 1)) :=
  fun (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) (T : Nat) ↦ @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 4695638036) (nat_lit 1) (ec96553_3747_1_395 g T) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.nil (nat_lit 4695638036))

@[reducible] noncomputable def ec96553_3747_1_454 :
    OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement → Nat → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 75121819984) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 75121819984) (nat_lit 1)) :=
  fun (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) (T : Nat) ↦ @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 75121819984) (nat_lit 1) (ec96553_3747_1_395 g T) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.nil (nat_lit 75121819984))

@[reducible] noncomputable def ec96553_3747_1_457 :
    OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement → Real :=
  fun (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) ↦ ec96553_3747_1_333 (ec96553_3747_1_29 g) ec96553_3747_1_113

@[reducible] noncomputable def ec96553_3747_1_458 :
    OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement → Nat → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 18780455104) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 18780455104) (nat_lit 1)) :=
  fun (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) (T : Nat) ↦ @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 18780455104) (nat_lit 1) (ec96553_3747_1_395 g T) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.nil (nat_lit 18780455104))

@[reducible] noncomputable def ec96553_3747_1_462 :
    OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement → Real :=
  fun (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.true (ec96553_3747_1_437 g)

@[reducible] noncomputable def ec96553_3747_1_464 :
    OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement → Real :=
  fun (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.true (ec96553_3747_1_447 g)

@[reducible] noncomputable def ec96553_3747_1_465 :
    Real → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 18782552352) ec96553_3747_1_439 → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 18782552352) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 18782552352) ec96553_3747_1_439) :=
  @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 18782552352) ec96553_3747_1_439

@[reducible] noncomputable def ec96553_3747_1_466 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 18782552352) ec96553_3747_1_439

@[reducible] noncomputable def ec96553_3747_1_475 :
    OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement → Nat → Real :=
  fun (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) (T : Nat) ↦ ec96553_3747_1_184 ec96553_3747_1_215 (ec96553_3747_1_159 g T)

@[reducible] noncomputable def ec96553_3747_1_477 :
    OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement → Bool → Real → Real :=
  fun (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) (a : Bool) ↦ ec96553_3747_1_184 (ec96553_3747_1_384 g a)

@[reducible] noncomputable def ec96553_3747_1_479 :
    OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement → Real :=
  fun (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.true (ec96553_3747_1_457 g)

@[reducible] noncomputable def ec96553_3747_1_486 :
    Real → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 18782552352) ec96553_3747_1_466 → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 18782552352) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 18782552352) ec96553_3747_1_466) :=
  @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 18782552352) ec96553_3747_1_466

@[reducible] noncomputable def ec96553_3747_1_488 :
    OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement → Real :=
  fun (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg (ec96553_3747_1_479 g)

@[reducible] noncomputable def ec96553_3747_1_493 :
    OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement → Nat → Bool → Real :=
  fun (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) (T : Nat) (a : Bool) ↦ ec96553_3747_1_184 (ec96553_3747_1_336 g a) (ec96553_3747_1_86 T)

@[reducible] noncomputable def ec96553_3747_1_495 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 18782552352) ec96553_3747_1_466

@[reducible] noncomputable def ec96553_3747_1_498 :
    OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement → Real :=
  fun (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) ↦ ec96553_3747_1_55 (ec96553_3747_1_457 g)

@[reducible] noncomputable def ec96553_3747_1_500 :
    OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 9393373408) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 9393373408) ec96553_3747_1_39) :=
  @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 9393373408) ec96553_3747_1_39 ec96553_3747_1_226 ec96553_3747_1_285

@[reducible] noncomputable def ec96553_3747_1_501 :
    OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 18782552352) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 18782552352) ec96553_3747_1_47) :=
  ec96553_3747_1_128 ec96553_3747_1_226 ec96553_3747_1_317

@[reducible] noncomputable def ec96553_3747_1_504 :
    OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 44) ec96553_3747_1_120 ec96553_3747_1_423

@[reducible] noncomputable def ec96553_3747_1_509 :
    Real → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 18782552352) ec96553_3747_1_495 → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 18782552352) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 18782552352) ec96553_3747_1_495) :=
  @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 18782552352) ec96553_3747_1_495

@[reducible] noncomputable def ec96553_3747_1_510 :
    OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement → Real :=
  fun (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.true (ec96553_3747_1_498 g)

@[reducible] noncomputable def ec96553_3747_1_513 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 18782552352) ec96553_3747_1_495

@[reducible] noncomputable def ec96553_3747_1_524 :
    OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement → Nat → Real :=
  fun (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) (T : Nat) ↦ ec96553_3747_1_259 g (ec96553_3747_1_410 T)

@[reducible] noncomputable def ec96553_3747_1_526 :
    OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 3400) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 3400) (nat_lit 1)) :=
  @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 3400) (nat_lit 1) ec96553_3747_1_468 (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.nil (nat_lit 3400))

@[reducible] noncomputable def ec96553_3747_1_530 :
    OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 12) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 12) ec96553_3747_1_16) :=
  fun (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) ↦ ec96553_3747_1_130 (ec96553_3747_1_83 g) (ec96553_3747_1_421 g)

@[reducible] noncomputable def ec96553_3747_1_532 :
    Real → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 18782552352) ec96553_3747_1_513 → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 18782552352) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 18782552352) ec96553_3747_1_513) :=
  @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 18782552352) ec96553_3747_1_513

@[reducible] noncomputable def ec96553_3747_1_537 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 18782552352) ec96553_3747_1_513

@[reducible] noncomputable def ec96553_3747_1_541 :
    OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement → Nat → Bool → Real :=
  fun (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) (T : Nat) (a : Bool) ↦ ec96553_3747_1_477 g a (ec96553_3747_1_159 g T)

@[reducible] noncomputable def ec96553_3747_1_542 :
    OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement → Bool → Real :=
  fun (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) (a : Bool) ↦ ec96553_3747_1_477 g a ec96553_3747_1_164

@[reducible] noncomputable def ec96553_3747_1_543 :
    OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement → Real :=
  fun (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) ↦ ec96553_3747_1_184 ec96553_3747_1_427 (OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement.C g)

@[reducible] noncomputable def ec96553_3747_1_546 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 18782552352) ec96553_3747_1_537

@[reducible] noncomputable def ec96553_3747_1_549 :
    Real → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 18782552352) ec96553_3747_1_537 → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 18782552352) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 18782552352) ec96553_3747_1_537) :=
  @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 18782552352) ec96553_3747_1_537

@[reducible] noncomputable def ec96553_3747_1_555 :
    OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 48) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 48) ec96553_3747_1_119) :=
  @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 48) ec96553_3747_1_119 ec96553_3747_1_93 ec96553_3747_1_424

@[reducible] noncomputable def ec96553_3747_1_557 :
    OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement → Nat → Bool → Real :=
  fun (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) (T : Nat) (a : Bool) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale (nat_lit 2) (ec96553_3747_1_541 g T a)

@[reducible] noncomputable def ec96553_3747_1_558 :
    OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement → Nat → Bool → Real :=
  fun (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) (T : Nat) (a : Bool) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.true (ec96553_3747_1_541 g T a)

@[reducible] noncomputable def ec96553_3747_1_559 :
    OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement → Real :=
  fun (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.true (ec96553_3747_1_543 g)

@[reducible] noncomputable def ec96553_3747_1_561 :
    OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement → Nat → Bool → Real :=
  fun (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) (T : Nat) (a : Bool) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale (nat_lit 8) (ec96553_3747_1_541 g T a)

@[reducible] noncomputable def ec96553_3747_1_562 :
    OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement → Real :=
  fun (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) ↦ ec96553_3747_1_228 (OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement.margin g) ec96553_3747_1_431

@[reducible] noncomputable def ec96553_3747_1_564 :
    OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement → Nat → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 75121819984) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 75121819984) ec96553_3747_1_6) :=
  fun (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) (T : Nat) ↦ @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 75121819984) ec96553_3747_1_6 ec96553_3747_1_164 (ec96553_3747_1_454 g T)

@[reducible] noncomputable def ec96553_3747_1_567 :
    OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement → Nat → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 18782552352) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 18782552352) ec96553_3747_1_47) :=
  fun (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) (T : Nat) ↦ ec96553_3747_1_128 ec96553_3747_1_164 (ec96553_3747_1_452 g T)

@[reducible] noncomputable def ec96553_3747_1_570 :
    OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement → Real :=
  fun (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) ↦ ec96553_3747_1_55 (ec96553_3747_1_543 g)

@[reducible] noncomputable def ec96553_3747_1_571 :
    OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement → Nat → Bool → Real → Real :=
  fun (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) (T : Nat) (a : Bool) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.add (ec96553_3747_1_558 g T a)

@[reducible] noncomputable def ec96553_3747_1_572 :
    OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement → Nat → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 5145136) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 5145136) ec96553_3747_1_21) :=
  fun (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) (T : Nat) ↦ @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 5145136) ec96553_3747_1_21 (ec96553_3747_1_395 g T) ec96553_3747_1_320

@[reducible] noncomputable def ec96553_3747_1_573 :
    OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement → Nat → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 18780455104) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 18780455104) ec96553_3747_1_80) :=
  fun (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) (T : Nat) ↦ @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 18780455104) ec96553_3747_1_80 ec96553_3747_1_164 (ec96553_3747_1_458 g T)

@[reducible] noncomputable def ec96553_3747_1_574 :
    Real → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 18782552352) ec96553_3747_1_546 → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 18782552352) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 18782552352) ec96553_3747_1_546) :=
  @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 18782552352) ec96553_3747_1_546

@[reducible] noncomputable def ec96553_3747_1_576 :
    OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement → Real :=
  fun (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg (ec96553_3747_1_559 g)

@[reducible] noncomputable def ec96553_3747_1_579 :
    OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement → Nat → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 4695638028) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 4695638028) ec96553_3747_1_60) :=
  fun (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) (T : Nat) ↦ @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 4695638028) ec96553_3747_1_60 ec96553_3747_1_164 (ec96553_3747_1_451 g T)

@[reducible] noncomputable def ec96553_3747_1_581 :
    OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement → Nat → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 4695638036) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 4695638036) ec96553_3747_1_72) :=
  fun (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) (T : Nat) ↦ @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 4695638036) ec96553_3747_1_72 ec96553_3747_1_164 (ec96553_3747_1_453 g T)

@[reducible] noncomputable def ec96553_3747_1_582 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 18782552352) ec96553_3747_1_546

@[reducible] noncomputable def ec96553_3747_1_584 :
    OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement → Nat → Bool → Real :=
  fun (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) (T : Nat) (a : Bool) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale (nat_lit 65536) (ec96553_3747_1_558 g T a)

@[reducible] noncomputable def ec96553_3747_1_585 :
    OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement → Nat → Real :=
  fun (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) (T : Nat) ↦ ec96553_3747_1_525 (ec96553_3747_1_159 g T)

@[reducible] noncomputable def ec96553_3747_1_589 :
    Real → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 18782552352) ec96553_3747_1_582 → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 18782552352) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 18782552352) ec96553_3747_1_582) :=
  @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 18782552352) ec96553_3747_1_582

@[reducible] noncomputable def ec96553_3747_1_592 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 18782552352) ec96553_3747_1_582

@[reducible] noncomputable def ec96553_3747_1_593 :
    OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement → Real :=
  fun (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.true (ec96553_3747_1_570 g)

@[reducible] noncomputable def ec96553_3747_1_599 :
    OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 20) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 20) (nat_lit 1)) :=
  fun (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) ↦ @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 20) (nat_lit 1) (ec96553_3747_1_543 g) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.nil (nat_lit 20))

@[reducible] noncomputable def ec96553_3747_1_606 :
    OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement → Nat → Real :=
  fun (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) (T : Nat) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.true (ec96553_3747_1_585 g T)

@[reducible] noncomputable def ec96553_3747_1_609 :
    OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 404) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 404) ec96553_3747_1_7) :=
  fun (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) ↦ @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 404) ec96553_3747_1_7 (ec96553_3747_1_462 g) (ec96553_3747_1_279 g)

@[reducible] noncomputable def ec96553_3747_1_611 :
    OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 3400) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 3400) ec96553_3747_1_46) :=
  @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 3400) ec96553_3747_1_46 ec96553_3747_1_84 ec96553_3747_1_526

@[reducible] noncomputable def ec96553_3747_1_616 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 18782552352) ec96553_3747_1_592

@[reducible] noncomputable def ec96553_3747_1_617 :
    Real → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 18782552352) ec96553_3747_1_592 → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 18782552352) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 18782552352) ec96553_3747_1_592) :=
  @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 18782552352) ec96553_3747_1_592

@[reducible] noncomputable def ec96553_3747_1_620 :
    OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement → Real :=
  fun (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) ↦ ec96553_3747_1_389 (ec96553_3747_1_457 g)

@[reducible] noncomputable def ec96553_3747_1_622 :
    OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement → Real :=
  fun (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) ↦ ec96553_3747_1_350 (ec96553_3747_1_498 g)

@[reducible] noncomputable def ec96553_3747_1_625 :
    OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 236048) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 236048) ec96553_3747_1_44) :=
  @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 236048) ec96553_3747_1_44 ec96553_3747_1_468 ec96553_3747_1_296

@[reducible] noncomputable def ec96553_3747_1_627 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 18782552352) ec96553_3747_1_616

@[reducible] noncomputable def ec96553_3747_1_628 :
    Real → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 18782552352) ec96553_3747_1_616 → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 18782552352) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 18782552352) ec96553_3747_1_616) :=
  @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 18782552352) ec96553_3747_1_616

@[reducible] noncomputable def ec96553_3747_1_629 :
    OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement → Nat → Bool → Real :=
  fun (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) (T : Nat) (a : Bool) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.add (ec96553_3747_1_541 g T a) ec96553_3747_1_217

@[reducible] noncomputable def ec96553_3747_1_639 :
    OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 12) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 12) ec96553_3747_1_105) :=
  fun (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) ↦ ec96553_3747_1_179 (ec96553_3747_1_91 g) (ec96553_3747_1_530 g)

@[reducible] noncomputable def ec96553_3747_1_642 :
    OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement → Real :=
  fun (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.true (ec96553_3747_1_622 g)

@[reducible] noncomputable def ec96553_3747_1_645 :
    OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 48) ec96553_3747_1_207 ec96553_3747_1_555

@[reducible] noncomputable def ec96553_3747_1_646 :
    OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement → Nat → Real → Real :=
  fun (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) (T : Nat) ↦ ec96553_3747_1_184 (ec96553_3747_1_585 g T)

@[reducible] noncomputable def ec96553_3747_1_654 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 18782552352) ec96553_3747_1_627

@[reducible] noncomputable def ec96553_3747_1_657 :
    Real → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 18782552352) ec96553_3747_1_627 → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 18782552352) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 18782552352) ec96553_3747_1_627) :=
  @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 18782552352) ec96553_3747_1_627

@[reducible] noncomputable def ec96553_3747_1_658 :
    OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement → Real :=
  fun (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) ↦ ec96553_3747_1_184 (ec96553_3747_1_562 g) (OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement.K g)

@[reducible] noncomputable def ec96553_3747_1_661 :
    OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 20) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 20) ec96553_3747_1_37) :=
  fun (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) ↦ @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 20) ec96553_3747_1_37 (OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement.C g) (ec96553_3747_1_599 g)

@[reducible] noncomputable def ec96553_3747_1_663 :
    OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement → Bool → Real :=
  fun (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) (a : Bool) ↦ ec96553_3747_1_191 (ec96553_3747_1_28 g a) (ec96553_3747_1_562 g)

@[reducible] noncomputable def ec96553_3747_1_668 :
    Real → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 18782552352) ec96553_3747_1_654 → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 18782552352) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 18782552352) ec96553_3747_1_654) :=
  @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 18782552352) ec96553_3747_1_654

@[reducible] noncomputable def ec96553_3747_1_672 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 18782552352) ec96553_3747_1_654

@[reducible] noncomputable def ec96553_3747_1_673 :
    OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement → Nat → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 4695638036) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 4695638036) ec96553_3747_1_129) :=
  fun (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) (T : Nat) ↦ @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 4695638036) ec96553_3747_1_129 ec96553_3747_1_89 (ec96553_3747_1_581 g T)

@[reducible] noncomputable def ec96553_3747_1_678 :
    OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env :=
  fun (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 404) ec96553_3747_1_137 (ec96553_3747_1_609 g)

@[reducible] noncomputable def ec96553_3747_1_680 :
    OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement → Nat → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 4695638028) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 4695638028) ec96553_3747_1_133) :=
  fun (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) (T : Nat) ↦ @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 4695638028) ec96553_3747_1_133 ec96553_3747_1_89 (ec96553_3747_1_579 g T)

@[reducible] noncomputable def ec96553_3747_1_682 :
    OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 3400) ec96553_3747_1_102 ec96553_3747_1_611

@[reducible] noncomputable def ec96553_3747_1_685 :
    OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement → Nat → Bool → Real :=
  fun (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) (T : Nat) (a : Bool) ↦ ec96553_3747_1_184 (ec96553_3747_1_475 g T) (ec96553_3747_1_384 g a)

@[reducible] noncomputable def ec96553_3747_1_686 :
    OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement → Real :=
  fun (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.add (ec96553_3747_1_642 g) ec96553_3747_1_89

@[reducible] noncomputable def ec96553_3747_1_688 :
    OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement → Real → Real :=
  fun (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) ↦ ec96553_3747_1_357 (ec96553_3747_1_400 (OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement.K g) ec96553_3747_1_331)

@[reducible] noncomputable def ec96553_3747_1_690 :
    OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement → Real → Real :=
  fun (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) ↦ ec96553_3747_1_357 (ec96553_3747_1_400 (OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement.margin g) ec96553_3747_1_331)

@[reducible] noncomputable def ec96553_3747_1_691 :
    OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement → Real :=
  fun (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) ↦ ec96553_3747_1_389 (ec96553_3747_1_543 g)

@[reducible] noncomputable def ec96553_3747_1_695 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 18782552352) ec96553_3747_1_672

@[reducible] noncomputable def ec96553_3747_1_696 :
    Real → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 18782552352) ec96553_3747_1_672 → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 18782552352) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 18782552352) ec96553_3747_1_672) :=
  @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 18782552352) ec96553_3747_1_672

@[reducible] noncomputable def ec96553_3747_1_699 :
    OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement → Real :=
  fun (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) ↦ ec96553_3747_1_350 (ec96553_3747_1_570 g)

@[reducible] noncomputable def ec96553_3747_1_700 :
    OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement → Bool → Real → Real :=
  fun (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) (a : Bool) ↦ ec96553_3747_1_357 (ec96553_3747_1_400 (ec96553_3747_1_28 g a) ec96553_3747_1_331)

@[reducible] noncomputable def ec96553_3747_1_703 :
    OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement → Nat → Real :=
  fun (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) (T : Nat) ↦ ec96553_3747_1_646 g T ec96553_3747_1_164

@[reducible] noncomputable def ec96553_3747_1_706 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 18782552352) ec96553_3747_1_695

@[reducible] noncomputable def ec96553_3747_1_707 :
    Real → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 18782552352) ec96553_3747_1_695 → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 18782552352) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 18782552352) ec96553_3747_1_695) :=
  @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 18782552352) ec96553_3747_1_695

@[reducible] noncomputable def ec96553_3747_1_712 :
    OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement → Nat → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 18780455104) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 18780455104) ec96553_3747_1_115) :=
  fun (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) (T : Nat) ↦ @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 18780455104) ec96553_3747_1_115 ec96553_3747_1_226 (ec96553_3747_1_573 g T)

@[reducible] noncomputable def ec96553_3747_1_713 :
    OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement → Real :=
  fun (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.true (ec96553_3747_1_699 g)

@[reducible] noncomputable def ec96553_3747_1_714 :
    OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement → Nat → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 75121819984) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 75121819984) ec96553_3747_1_103) :=
  fun (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) (T : Nat) ↦ @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 75121819984) ec96553_3747_1_103 ec96553_3747_1_226 (ec96553_3747_1_564 g T)

@[reducible] noncomputable def ec96553_3747_1_716 :
    OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement → Nat → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 18782552352) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 18782552352) ec96553_3747_1_104) :=
  fun (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) (T : Nat) ↦ ec96553_3747_1_187 ec96553_3747_1_226 (ec96553_3747_1_567 g T)

@[reducible] noncomputable def ec96553_3747_1_719 :
    OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env :=
  fun (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) ↦ ec96553_3747_1_265 (ec96553_3747_1_639 g)

@[reducible] noncomputable def ec96553_3747_1_720 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 18782552352) ec96553_3747_1_706

@[reducible] noncomputable def ec96553_3747_1_721 :
    Real → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 18782552352) ec96553_3747_1_706 → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 18782552352) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 18782552352) ec96553_3747_1_706) :=
  @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 18782552352) ec96553_3747_1_706

@[reducible] noncomputable def ec96553_3747_1_725 :
    OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement → Nat → Real → Real :=
  fun (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) (T : Nat) ↦ ec96553_3747_1_357 (ec96553_3747_1_400 (ec96553_3747_1_159 g T) ec96553_3747_1_331)

@[reducible] noncomputable def ec96553_3747_1_732 :
    OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env :=
  fun (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 20) ec96553_3747_1_112 (ec96553_3747_1_661 g)

@[reducible] noncomputable def ec96553_3747_1_740 :
    OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement → Nat → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 12) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 12) ec96553_3747_1_16) :=
  fun (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) (T : Nat) ↦ ec96553_3747_1_130 (ec96553_3747_1_585 g T) (ec96553_3747_1_309 g T)

@[reducible] noncomputable def ec96553_3747_1_746 :
    OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement → Real :=
  fun (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) ↦ ec96553_3747_1_690 g ec96553_3747_1_144

@[reducible] noncomputable def ec96553_3747_1_753 :
    Real → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 18782552352) ec96553_3747_1_720 → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 18782552352) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 18782552352) ec96553_3747_1_720) :=
  @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 18782552352) ec96553_3747_1_720

@[reducible] noncomputable def ec96553_3747_1_755 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 18782552352) ec96553_3747_1_720

@[reducible] noncomputable def ec96553_3747_1_758 :
    OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement → Bool → Real :=
  fun (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) (a : Bool) ↦ ec96553_3747_1_184 (ec96553_3747_1_663 g a) (OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement.K g)

@[reducible] noncomputable def ec96553_3747_1_759 :
    OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement → Nat → Real :=
  fun (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) (T : Nat) ↦ ec96553_3747_1_184 (ec96553_3747_1_658 g) (ec96553_3747_1_86 T)

@[reducible] noncomputable def ec96553_3747_1_762 :
    OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement → Nat → Real :=
  fun (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) (T : Nat) ↦ ec96553_3747_1_450 g T (ec96553_3747_1_570 g)

@[reducible] noncomputable def ec96553_3747_1_763 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 18782552352) ec96553_3747_1_755

@[reducible] noncomputable def ec96553_3747_1_766 :
    OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement → Real :=
  fun (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.add (ec96553_3747_1_713 g) ec96553_3747_1_87

@[reducible] noncomputable def ec96553_3747_1_771 :
    Real → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 18782552352) ec96553_3747_1_755 → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 18782552352) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 18782552352) ec96553_3747_1_755) :=
  @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 18782552352) ec96553_3747_1_755

@[reducible] noncomputable def ec96553_3747_1_778 :
    OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 40000000004) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 40000000004) ec96553_3747_1_24) :=
  @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 40000000004) ec96553_3747_1_24 ec96553_3747_1_623 ec96553_3747_1_290

@[reducible] noncomputable def ec96553_3747_1_779 :
    OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 9393373408) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 9393373408) ec96553_3747_1_114) :=
  @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 9393373408) ec96553_3747_1_114 ec96553_3747_1_468 ec96553_3747_1_500

@[reducible] noncomputable def ec96553_3747_1_780 :
    OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement → Real :=
  fun (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) ↦ ec96553_3747_1_690 g ec96553_3747_1_256

@[reducible] noncomputable def ec96553_3747_1_781 :
    OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement → Nat → Real :=
  fun (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) (T : Nat) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.true (ec96553_3747_1_762 g T)

@[reducible] noncomputable def ec96553_3747_1_784 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 18782552352) ec96553_3747_1_763

@[reducible] noncomputable def ec96553_3747_1_785 :
    Real → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 18782552352) ec96553_3747_1_763 → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 18782552352) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 18782552352) ec96553_3747_1_763) :=
  @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 18782552352) ec96553_3747_1_763

@[reducible] noncomputable def ec96553_3747_1_799 :
    OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement → Nat → Bool → Real :=
  fun (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) (T : Nat) (a : Bool) ↦ ec96553_3747_1_571 g T a ec96553_3747_1_489

@[reducible] noncomputable def ec96553_3747_1_800 :
    OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement → Nat → Bool → Real :=
  fun (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) (T : Nat) (a : Bool) ↦ ec96553_3747_1_646 g T (ec96553_3747_1_384 g a)

@[reducible] noncomputable def ec96553_3747_1_803 :
    OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement → Nat → Bool → Real :=
  fun (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) (T : Nat) (a : Bool) ↦ ec96553_3747_1_571 g T a ec96553_3747_1_497

@[reducible] noncomputable def ec96553_3747_1_809 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 18782552352) ec96553_3747_1_784

@[reducible] noncomputable def ec96553_3747_1_813 :
    OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement → Real :=
  fun (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) ↦ ec96553_3747_1_690 g ec96553_3747_1_328

@[reducible] noncomputable def ec96553_3747_1_817 :
    Real → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 18782552352) ec96553_3747_1_784 → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 18782552352) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 18782552352) ec96553_3747_1_784) :=
  @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 18782552352) ec96553_3747_1_784

@[reducible] noncomputable def ec96553_3747_1_819 :
    OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement → Nat → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env :=
  fun (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) (T : Nat) ↦ ec96553_3747_1_204 (ec96553_3747_1_740 g T)

@[reducible] noncomputable def ec96553_3747_1_823 :
    OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement → Real :=
  fun (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) ↦ ec96553_3747_1_688 g ec96553_3747_1_328

@[reducible] noncomputable def ec96553_3747_1_827 :
    OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement → Bool → Real :=
  fun (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) (a : Bool) ↦ ec96553_3747_1_700 g a ec96553_3747_1_328

@[reducible] noncomputable def ec96553_3747_1_830 :
    OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement → Nat → Bool → Real :=
  fun (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) (T : Nat) (a : Bool) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.true (ec96553_3747_1_800 g T a)

@[reducible] noncomputable def ec96553_3747_1_832 :
    OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement → Bool → Real → Real :=
  fun (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) (a : Bool) ↦ ec96553_3747_1_357 (ec96553_3747_1_400 (ec96553_3747_1_384 g a) ec96553_3747_1_331)

@[reducible] noncomputable def ec96553_3747_1_834 :
    OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement → Nat → Real :=
  fun (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) (T : Nat) ↦ ec96553_3747_1_725 g T ec96553_3747_1_282

@[reducible] noncomputable def ec96553_3747_1_835 :
    Real → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 18782552352) ec96553_3747_1_809 → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 18782552352) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 18782552352) ec96553_3747_1_809) :=
  @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 18782552352) ec96553_3747_1_809

@[reducible] noncomputable def ec96553_3747_1_861 :
    OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement → Nat → Real :=
  fun (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) (T : Nat) ↦ ec96553_3747_1_725 g T ec96553_3747_1_335

@[reducible] noncomputable def ec96553_3747_1_863 :
    OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement → Nat → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 5145136) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 5145136) ec96553_3747_1_131) :=
  fun (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) (T : Nat) ↦ @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 5145136) ec96553_3747_1_131 ec96553_3747_1_468 (ec96553_3747_1_572 g T)

@[reducible] noncomputable def ec96553_3747_1_870 :
    OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement → Nat → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 4695638028) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 4695638028) ec96553_3747_1_195) :=
  fun (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) (T : Nat) ↦ @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 4695638028) ec96553_3747_1_195 ec96553_3747_1_226 (ec96553_3747_1_680 g T)

@[reducible] noncomputable def ec96553_3747_1_879 :
    OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement → Nat → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 4695638036) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 4695638036) ec96553_3747_1_175) :=
  fun (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) (T : Nat) ↦ @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 4695638036) ec96553_3747_1_175 ec96553_3747_1_226 (ec96553_3747_1_673 g T)

@[reducible] noncomputable def ec96553_3747_1_881 :
    OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 40000000004) ec96553_3747_1_136 ec96553_3747_1_778

@[reducible] noncomputable def ec96553_3747_1_884 :
    OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement → Nat → Real :=
  fun (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) (T : Nat) ↦ ec96553_3747_1_725 g T ec96553_3747_1_328

@[reducible] noncomputable def ec96553_3747_1_888 :
    OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement → Nat → Bool → Real :=
  fun (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) (T : Nat) (a : Bool) ↦ ec96553_3747_1_184 (ec96553_3747_1_758 g a) (ec96553_3747_1_86 T)

@[reducible] noncomputable def ec96553_3747_1_907 :
    OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement → Nat → Bool → Real :=
  fun (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) (T : Nat) (a : Bool) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.add (ec96553_3747_1_800 g T a) ec96553_3747_1_164

@[reducible] noncomputable def ec96553_3747_1_908 :
    OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement → Nat → Bool → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 18782552352) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 18782552352) ec96553_3747_1_104) :=
  fun (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) (T : Nat) (a : Bool) ↦ ec96553_3747_1_187 (ec96553_3747_1_558 g T a) ec96553_3747_1_501

@[reducible] noncomputable def ec96553_3747_1_909 :
    OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement → Real :=
  fun (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) ↦ ec96553_3747_1_525 (ec96553_3747_1_620 g)

@[reducible] noncomputable def ec96553_3747_1_916 :
    OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement → Nat → Real :=
  fun (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) (T : Nat) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.add (ec96553_3747_1_395 g T) (ec96553_3747_1_713 g)

@[reducible] noncomputable def ec96553_3747_1_924 :
    OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement → Real :=
  fun (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.true (ec96553_3747_1_909 g)

@[reducible] noncomputable def ec96553_3747_1_947 :
    OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement → Nat → Real :=
  fun (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) (T : Nat) ↦ ec96553_3747_1_450 g T (ec96553_3747_1_699 g)

@[reducible] noncomputable def ec96553_3747_1_976 :
    OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement → Bool → Real :=
  fun (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) (a : Bool) ↦ ec96553_3747_1_832 g a ec96553_3747_1_284

@[reducible] noncomputable def ec96553_3747_1_979 :
    OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement → Nat → Real :=
  fun (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) (T : Nat) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.true (ec96553_3747_1_947 g T)

@[reducible] noncomputable def ec96553_3747_1_980 :
    OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 12) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 12) (nat_lit 1)) :=
  fun (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) ↦ ec96553_3747_1_38 (ec96553_3747_1_909 g) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.nil (nat_lit 12))

@[reducible] noncomputable def ec96553_3747_1_988 :
    OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement → Nat → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 36) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 36) ec96553_3747_1_50) :=
  fun (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) (T : Nat) ↦ @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 36) ec96553_3747_1_50 (ec96553_3747_1_762 g T) (ec96553_3747_1_322 g T)

@[reducible] noncomputable def ec96553_3747_1_997 :
    OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement → Nat → Bool → Real :=
  fun (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) (T : Nat) (a : Bool) ↦ ec96553_3747_1_191 (ec96553_3747_1_800 g T a) ec96553_3747_1_164

@[reducible] noncomputable def ec96553_3747_1_1003 :
    OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement → Nat → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 9393373408) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 9393373408) ec96553_3747_1_178) :=
  fun (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) (T : Nat) ↦ @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 9393373408) ec96553_3747_1_178 (ec96553_3747_1_159 g T) ec96553_3747_1_779

@[reducible] noncomputable def ec96553_3747_1_1010 :
    OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement → Nat → Bool → Real :=
  fun (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) (T : Nat) (a : Bool) ↦ ec96553_3747_1_477 g a (ec96553_3747_1_703 g T)

@[reducible] noncomputable def ec96553_3747_1_1014 :
    OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement → Bool → Real :=
  fun (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) (a : Bool) ↦ ec96553_3747_1_832 g a ec96553_3747_1_335

@[reducible] noncomputable def ec96553_3747_1_1015 :
    OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement → Bool → Real :=
  fun (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) (a : Bool) ↦ ec96553_3747_1_832 g a ec96553_3747_1_328

@[reducible] noncomputable def ec96553_3747_1_1019 :
    OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement → Nat → Bool → Real :=
  fun (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) (T : Nat) (a : Bool) ↦ ec96553_3747_1_191 (ec96553_3747_1_425 g T a) (ec96553_3747_1_685 g T a)

@[reducible] noncomputable def ec96553_3747_1_1024 :
    OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement → Nat → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 12) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 12) (nat_lit 1)) :=
  fun (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) (T : Nat) ↦ ec96553_3747_1_38 (ec96553_3747_1_947 g T) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.nil (nat_lit 12))

@[reducible] noncomputable def ec96553_3747_1_1036 :
    OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement → Bool → Real → Real :=
  fun (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) (a : Bool) ↦ ec96553_3747_1_351 (ec96553_3747_1_827 g a)

@[reducible] noncomputable def ec96553_3747_1_1043 :
    OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement → Nat → Bool → Real :=
  fun (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) (T : Nat) (a : Bool) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.true (ec96553_3747_1_997 g T a)

@[reducible] noncomputable def ec96553_3747_1_1051 :
    OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement → Nat → Bool → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 12) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 12) ec96553_3747_1_16) :=
  fun (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) (T : Nat) (a : Bool) ↦ ec96553_3747_1_130 (ec96553_3747_1_800 g T a) ec96553_3747_1_304

@[reducible] noncomputable def ec96553_3747_1_1052 :
    OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement → Nat → Real :=
  fun (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) (T : Nat) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.add (ec96553_3747_1_924 g) (ec96553_3747_1_154 T)

@[reducible] noncomputable def ec96553_3747_1_1063 :
    OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement → Real :=
  fun (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) ↦ ec96553_3747_1_228 (ec96553_3747_1_691 g) ec96553_3747_1_431

@[reducible] noncomputable def ec96553_3747_1_1082 :
    OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement → Nat → Real → Real :=
  fun (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) (T : Nat) ↦ ec96553_3747_1_351 (ec96553_3747_1_884 g T)

@[reducible] noncomputable def ec96553_3747_1_1084 :
    OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement → Real :=
  fun (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) ↦ ec96553_3747_1_184 (ec96553_3747_1_691 g) ec96553_3747_1_476

@[reducible] noncomputable def ec96553_3747_1_1085 :
    OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement → Nat → Real :=
  fun (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) (T : Nat) ↦ ec96553_3747_1_184 (ec96553_3747_1_909 g) (ec96553_3747_1_86 T)

@[reducible] noncomputable def ec96553_3747_1_1108 :
    OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement → Nat → Bool → Real :=
  fun (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) (T : Nat) (a : Bool) ↦ ec96553_3747_1_191 (ec96553_3747_1_493 g T a) (ec96553_3747_1_685 g T a)

@[reducible] noncomputable def ec96553_3747_1_1111 :
    OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement → Real :=
  fun (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale (nat_lit 2) (ec96553_3747_1_1084 g)

@[reducible] noncomputable def ec96553_3747_1_1112 :
    OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement → Nat → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env :=
  fun (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) (T : Nat) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 36) ec96553_3747_1_118 (ec96553_3747_1_988 g T)

@[reducible] noncomputable def ec96553_3747_1_1113 :
    OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement → Real :=
  fun (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.true (ec96553_3747_1_1084 g)

@[reducible] noncomputable def ec96553_3747_1_1114 :
    OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement → Nat → Real :=
  fun (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) (T : Nat) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.true (ec96553_3747_1_1085 g T)

@[reducible] noncomputable def ec96553_3747_1_1115 :
    OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement → Nat → Bool → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 12) ec96553_3747_1_105 → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 12) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 12) ec96553_3747_1_105) :=
  fun (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) (T : Nat) (a : Bool) ↦ ec96553_3747_1_179 (ec96553_3747_1_997 g T a)

@[reducible] noncomputable def ec96553_3747_1_1118 :
    OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement → Nat → Bool → Real :=
  fun (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) (T : Nat) (a : Bool) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.add (ec96553_3747_1_997 g T a) (ec96553_3747_1_159 g T)

@[reducible] noncomputable def ec96553_3747_1_1153 :
    OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement → Real :=
  fun (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) ↦ ec96553_3747_1_351 (ec96553_3747_1_780 g) ec96553_3747_1_330

@[reducible] noncomputable def ec96553_3747_1_1154 :
    OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement → Nat → Bool → Nat :=
  fun (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) (T : Nat) (a : Bool) ↦ ec96553_3747_1_36 Real.partialOrder ec96553_3747_1_121 (ec96553_3747_1_1019 g T a)

@[reducible] noncomputable def ec96553_3747_1_1159 :
    OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 12) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 12) (nat_lit 1)) :=
  fun (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) ↦ ec96553_3747_1_38 (ec96553_3747_1_1084 g) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.nil (nat_lit 12))

@[reducible] noncomputable def ec96553_3747_1_1170 :
    OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement → Real :=
  fun (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.add (ec96553_3747_1_1113 g) (ec96553_3747_1_91 g)

@[reducible] noncomputable def ec96553_3747_1_1187 :
    OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement → Real :=
  fun (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) ↦ ec96553_3747_1_351 (ec96553_3747_1_813 g) ec96553_3747_1_330

@[reducible] noncomputable def ec96553_3747_1_1188 :
    OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement → Real :=
  fun (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) ↦ ec96553_3747_1_184 (ec96553_3747_1_1063 g) (OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement.K g)

@[reducible] noncomputable def ec96553_3747_1_1190 :
    OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement → Real :=
  fun (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) ↦ ec96553_3747_1_351 (ec96553_3747_1_823 g) ec96553_3747_1_330

@[reducible] noncomputable def ec96553_3747_1_1191 :
    OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement → Nat → Bool → Real :=
  fun (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) (T : Nat) (a : Bool) ↦ ec96553_3747_1_191 (ec96553_3747_1_997 g T a) (ec96553_3747_1_159 g T)

@[reducible] noncomputable def ec96553_3747_1_1202 :
    OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement → Bool → Real :=
  fun (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) (a : Bool) ↦ ec96553_3747_1_1036 g a ec96553_3747_1_330

@[reducible] noncomputable def ec96553_3747_1_1219 :
    OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 236048) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 236048) ec96553_3747_1_101) :=
  @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 236048) ec96553_3747_1_101 ec96553_3747_1_638 ec96553_3747_1_625

@[reducible] noncomputable def ec96553_3747_1_1220 :
    OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement → Nat → Bool → Real :=
  fun (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) (T : Nat) (a : Bool) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.true (ec96553_3747_1_1191 g T a)

@[reducible] noncomputable def ec96553_3747_1_1221 :
    OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement → Real :=
  fun (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.true (ec96553_3747_1_1188 g)

@[reducible] noncomputable def ec96553_3747_1_1250 :
    OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement → Nat → Real :=
  fun (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) (T : Nat) ↦ ec96553_3747_1_1082 g T ec96553_3747_1_330

@[reducible] noncomputable def ec96553_3747_1_1251 :
    OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement → Nat → Real :=
  fun (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) (T : Nat) ↦ ec96553_3747_1_351 (ec96553_3747_1_861 g T) ec96553_3747_1_330

@[reducible] noncomputable def ec96553_3747_1_1254 :
    OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement → Nat → Bool → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 12) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 12) (nat_lit 1)) :=
  fun (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) (T : Nat) (a : Bool) ↦ ec96553_3747_1_38 (ec96553_3747_1_1191 g T a) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.nil (nat_lit 12))

@[reducible] noncomputable def ec96553_3747_1_1259 :
    OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement → Nat → Bool → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 18780455104) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 18780455104) ec96553_3747_1_186) :=
  fun (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) (T : Nat) (a : Bool) ↦ @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 18780455104) ec96553_3747_1_186 (ec96553_3747_1_558 g T a) (ec96553_3747_1_712 g T)

@[reducible] noncomputable def ec96553_3747_1_1265 :
    OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement → Nat → Bool → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 75121819984) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 75121819984) ec96553_3747_1_169) :=
  fun (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) (T : Nat) (a : Bool) ↦ @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 75121819984) ec96553_3747_1_169 (ec96553_3747_1_558 g T a) (ec96553_3747_1_714 g T)

@[reducible] noncomputable def ec96553_3747_1_1269 :
    OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement → Nat → Bool → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 18782552352) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 18782552352) ec96553_3747_1_194) :=
  fun (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) (T : Nat) (a : Bool) ↦ ec96553_3747_1_260 (ec96553_3747_1_558 g T a) (ec96553_3747_1_716 g T)

@[reducible] noncomputable def ec96553_3747_1_1277 :
    OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement → Real :=
  fun (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) ↦ ec96553_3747_1_184 (ec96553_3747_1_1084 g) ec96553_3747_1_164

@[reducible] noncomputable def ec96553_3747_1_1279 :
    OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement → Nat → Bool → Real :=
  fun (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) (T : Nat) (a : Bool) ↦ ec96553_3747_1_231 (ec96553_3747_1_1154 g T a)

@[reducible] noncomputable def ec96553_3747_1_1290 :
    OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement → Nat → Bool → Nat :=
  fun (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) (T : Nat) (a : Bool) ↦ @HAdd.hAdd.{0, 0, 0} Nat Nat Nat (@instHAdd.{0} Nat instAddNat) (ec96553_3747_1_1154 g T a) (ec96553_3747_1_31 g T)

@[reducible] noncomputable def ec96553_3747_1_1322 :
    OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement → Nat → Real :=
  fun (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) (T : Nat) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.add (ec96553_3747_1_1221 g) (ec96553_3747_1_154 T)

@[reducible] noncomputable def ec96553_3747_1_1331 :
    OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement → Nat → Real :=
  fun (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) (T : Nat) ↦ ec96553_3747_1_184 (ec96553_3747_1_1188 g) (ec96553_3747_1_86 T)

@[reducible] noncomputable def ec96553_3747_1_1334 :
    OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement → Nat → Bool → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 18782552352) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 18782552352) ec96553_3747_1_194) :=
  fun (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) (T : Nat) (a : Bool) ↦ ec96553_3747_1_260 ec96553_3747_1_468 (ec96553_3747_1_908 g T a)

@[reducible] noncomputable def ec96553_3747_1_1350 :
    OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement → Bool → Real :=
  fun (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) (a : Bool) ↦ ec96553_3747_1_351 (ec96553_3747_1_1015 g a) ec96553_3747_1_330

@[reducible] noncomputable def ec96553_3747_1_1361 :
    OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement → Nat → Bool → Real :=
  fun (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) (T : Nat) (a : Bool) ↦ ec96553_3747_1_99 (@instHAdd.{0} Real (@Distrib.toAdd.{0} Real (@instDistribOfSemiring.{0} Real Real.semiring))) (ec96553_3747_1_1019 g T a) ec96553_3747_1_374

@[reducible] noncomputable def ec96553_3747_1_1363 :
    OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement → Nat → Real :=
  fun (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) (T : Nat) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale (nat_lit 2) (ec96553_3747_1_1331 g T)

@[reducible] noncomputable def ec96553_3747_1_1365 :
    OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement → Nat → Real :=
  fun (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) (T : Nat) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.true (ec96553_3747_1_1331 g T)

@[reducible] noncomputable def ec96553_3747_1_1368 :
    OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement → Nat → Bool → Real :=
  fun (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) (T : Nat) (a : Bool) ↦ ec96553_3747_1_191 (ec96553_3747_1_1108 g T a) ec96553_3747_1_374

@[reducible] noncomputable def ec96553_3747_1_1370 :
    OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement → Real :=
  fun (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) ↦ ec96553_3747_1_259 g (ec96553_3747_1_1277 g)

@[reducible] noncomputable def ec96553_3747_1_1371 :
    OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement → Nat → Real :=
  fun (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) (T : Nat) ↦ ec96553_3747_1_701 T (ec96553_3747_1_746 g)

@[reducible] noncomputable def ec96553_3747_1_1380 :
    OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement → Real :=
  fun (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) ↦ ec96553_3747_1_688 g (ec96553_3747_1_780 g)

@[reducible] noncomputable def ec96553_3747_1_1387 :
    OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement → Nat → Bool → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 12) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 12) ec96553_3747_1_16) :=
  fun (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) (T : Nat) (a : Bool) ↦ ec96553_3747_1_130 (ec96553_3747_1_159 g T) (ec96553_3747_1_1254 g T a)

@[reducible] noncomputable def ec96553_3747_1_1388 :
    OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement → Nat → Real :=
  fun (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) (T : Nat) ↦ ec96553_3747_1_321 T (ec96553_3747_1_1277 g)

@[reducible] noncomputable def ec96553_3747_1_1405 :
    OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement → Nat → Real :=
  fun (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) (T : Nat) ↦ ec96553_3747_1_701 T (ec96553_3747_1_780 g)

@[reducible] noncomputable def ec96553_3747_1_1411 :
    OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement → Nat → Real :=
  fun (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) (T : Nat) ↦ ec96553_3747_1_688 g (ec96553_3747_1_816 T)

@[reducible] noncomputable def ec96553_3747_1_1414 :
    OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement → Bool → Real :=
  fun (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) (a : Bool) ↦ ec96553_3747_1_700 g a (ec96553_3747_1_823 g)

@[reducible] noncomputable def ec96553_3747_1_1429 :
    OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement → Nat → Real :=
  fun (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) (T : Nat) ↦ ec96553_3747_1_688 g (ec96553_3747_1_844 T)

@[reducible] noncomputable def ec96553_3747_1_1430 :
    OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement → Nat → Bool → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 4695638028) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 4695638028) ec96553_3747_1_249) :=
  fun (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) (T : Nat) (a : Bool) ↦ @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 4695638028) ec96553_3747_1_249 (ec96553_3747_1_558 g T a) (ec96553_3747_1_870 g T)

@[reducible] noncomputable def ec96553_3747_1_1431 :
    OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement → Nat → Bool → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 4695638036) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 4695638036) ec96553_3747_1_252) :=
  fun (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) (T : Nat) (a : Bool) ↦ @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 4695638036) ec96553_3747_1_252 (ec96553_3747_1_558 g T a) (ec96553_3747_1_879 g T)

@[reducible] noncomputable def ec96553_3747_1_1469 :
    OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement → Nat → Real :=
  fun (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) (T : Nat) ↦ ec96553_3747_1_259 g (ec96553_3747_1_1388 g T)

@[reducible] noncomputable def ec96553_3747_1_1486 :
    OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 12) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 12) ec96553_3747_1_16) :=
  fun (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) ↦ ec96553_3747_1_130 (ec96553_3747_1_622 g) (ec96553_3747_1_980 g)

@[reducible] noncomputable def ec96553_3747_1_1496 :
    OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement → Nat → Bool → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 18782552352) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 18782552352) ec96553_3747_1_248) :=
  fun (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) (T : Nat) (a : Bool) ↦ ec96553_3747_1_295 (ec96553_3747_1_159 g T) (ec96553_3747_1_1334 g T a)

@[reducible] noncomputable def ec96553_3747_1_1527 :
    OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement → Bool → Real → Real :=
  fun (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) (a : Bool) ↦ ec96553_3747_1_351 (ec96553_3747_1_1414 g a)

@[reducible] noncomputable def ec96553_3747_1_1531 :
    OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement → Nat → Bool → Real :=
  fun (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) (T : Nat) (a : Bool) ↦ ec96553_3747_1_725 g T (ec96553_3747_1_976 g a)

@[reducible] noncomputable def ec96553_3747_1_1546 :
    OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement → Nat → Bool → Real :=
  fun (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) (T : Nat) (a : Bool) ↦ ec96553_3747_1_191 (ec96553_3747_1_1368 g T a) (ec96553_3747_1_339 g T)

@[reducible] noncomputable def ec96553_3747_1_1550 :
    OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env :=
  fun (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) ↦ ec96553_3747_1_204 (ec96553_3747_1_1486 g)

@[reducible] noncomputable def ec96553_3747_1_1553 :
    OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement → Nat → Bool → Real :=
  fun (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) (T : Nat) (a : Bool) ↦ ec96553_3747_1_420 (ec96553_3747_1_1279 g T a) (ec96553_3747_1_339 g T)

@[reducible] noncomputable def ec96553_3747_1_1561 :
    OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement → Nat → Bool → Real :=
  fun (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) (T : Nat) (a : Bool) ↦ ec96553_3747_1_725 g T (ec96553_3747_1_1014 g a)

@[reducible] noncomputable def ec96553_3747_1_1563 :
    OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement → Nat → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 9393373408) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 9393373408) ec96553_3747_1_233) :=
  fun (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) (T : Nat) ↦ @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 9393373408) ec96553_3747_1_233 ec96553_3747_1_638 (ec96553_3747_1_1003 g T)

@[reducible] noncomputable def ec96553_3747_1_1565 :
    OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement → Nat → Bool → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 18782552352) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 18782552352) ec96553_3747_1_248) :=
  fun (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) (T : Nat) (a : Bool) ↦ ec96553_3747_1_295 ec96553_3747_1_468 (ec96553_3747_1_1269 g T a)

@[reducible] noncomputable def ec96553_3747_1_1569 :
    OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement → Nat → Bool → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 75121819984) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 75121819984) ec96553_3747_1_232) :=
  fun (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) (T : Nat) (a : Bool) ↦ @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 75121819984) ec96553_3747_1_232 ec96553_3747_1_468 (ec96553_3747_1_1265 g T a)

@[reducible] noncomputable def ec96553_3747_1_1572 :
    OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement → Nat → Bool → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 18780455104) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 18780455104) ec96553_3747_1_240) :=
  fun (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) (T : Nat) (a : Bool) ↦ @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 18780455104) ec96553_3747_1_240 ec96553_3747_1_468 (ec96553_3747_1_1259 g T a)

@[reducible] noncomputable def ec96553_3747_1_1585 :
    OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement → Real :=
  fun (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) ↦ ec96553_3747_1_351 (ec96553_3747_1_1380 g) ec96553_3747_1_330

@[reducible] noncomputable def ec96553_3747_1_1587 :
    OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement → Nat → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 5145136) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 5145136) ec96553_3747_1_180) :=
  fun (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) (T : Nat) ↦ @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 5145136) ec96553_3747_1_180 (ec96553_3747_1_781 g T) (ec96553_3747_1_863 g T)

@[reducible] noncomputable def ec96553_3747_1_1593 :
    OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement → Nat → Bool → Real :=
  fun (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) (T : Nat) (a : Bool) ↦ ec96553_3747_1_420 (ec96553_3747_1_1361 g T a) (ec96553_3747_1_339 g T)

@[reducible] noncomputable def ec96553_3747_1_1598 :
    OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement → Bool → Real :=
  fun (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) (a : Bool) ↦ ec96553_3747_1_1527 g a ec96553_3747_1_330

@[reducible] noncomputable def ec96553_3747_1_1601 :
    OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 12) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 12) ec96553_3747_1_16) :=
  fun (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) ↦ ec96553_3747_1_130 (ec96553_3747_1_699 g) (ec96553_3747_1_1159 g)

@[reducible] noncomputable def ec96553_3747_1_1625 :
    OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env :=
  fun (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) ↦ ec96553_3747_1_204 (ec96553_3747_1_1601 g)

@[reducible] noncomputable def ec96553_3747_1_1634 :
    OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement → Nat → Bool → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 4695638028) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 4695638028) ec96553_3747_1_286) :=
  fun (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) (T : Nat) (a : Bool) ↦ @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 4695638028) ec96553_3747_1_286 ec96553_3747_1_468 (ec96553_3747_1_1430 g T a)

@[reducible] noncomputable def ec96553_3747_1_1635 :
    OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement → Nat → Bool → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 4695638036) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 4695638036) ec96553_3747_1_319) :=
  fun (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) (T : Nat) (a : Bool) ↦ @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 4695638036) ec96553_3747_1_319 ec96553_3747_1_468 (ec96553_3747_1_1431 g T a)

@[reducible] noncomputable def ec96553_3747_1_1644 :
    OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement → Nat → Bool → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 75121819984) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 75121819984) ec96553_3747_1_289) :=
  fun (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) (T : Nat) (a : Bool) ↦ @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 75121819984) ec96553_3747_1_289 (ec96553_3747_1_159 g T) (ec96553_3747_1_1569 g T a)

@[reducible] noncomputable def ec96553_3747_1_1650 :
    OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement → Nat → Bool → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 18780455104) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 18780455104) ec96553_3747_1_311) :=
  fun (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) (T : Nat) (a : Bool) ↦ @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 18780455104) ec96553_3747_1_311 (ec96553_3747_1_159 g T) (ec96553_3747_1_1572 g T a)

@[reducible] noncomputable def ec96553_3747_1_1651 :
    OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement → Nat → Bool → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 18782552352) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 18782552352) ec96553_3747_1_306) :=
  fun (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) (T : Nat) (a : Bool) ↦ ec96553_3747_1_360 (ec96553_3747_1_159 g T) (ec96553_3747_1_1565 g T a)

@[reducible] noncomputable def ec96553_3747_1_1653 :
    OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement → Nat → Real :=
  fun (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) (T : Nat) ↦ ec96553_3747_1_688 g (ec96553_3747_1_1371 g T)

@[reducible] noncomputable def ec96553_3747_1_1659 :
    OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement → Nat → Bool → Real :=
  fun (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) (T : Nat) (a : Bool) ↦ ec96553_3747_1_351 (ec96553_3747_1_1531 g T a) ec96553_3747_1_330

@[reducible] noncomputable def ec96553_3747_1_1665 :
    OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement → Nat → Real :=
  fun (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) (T : Nat) ↦ ec96553_3747_1_688 g (ec96553_3747_1_1405 g T)

@[reducible] noncomputable def ec96553_3747_1_1669 :
    OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement → Nat → Bool → Real :=
  fun (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) (T : Nat) (a : Bool) ↦ ec96553_3747_1_351 (ec96553_3747_1_1561 g T a) ec96553_3747_1_330

@[reducible] noncomputable def ec96553_3747_1_1671 :
    OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement → Nat → Bool → Real :=
  fun (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) (T : Nat) (a : Bool) ↦ ec96553_3747_1_700 g a (ec96553_3747_1_1411 g T)

@[reducible] noncomputable def ec96553_3747_1_1679 :
    OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement → Nat → Bool → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 12) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 12) ec96553_3747_1_105) :=
  fun (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) (T : Nat) (a : Bool) ↦ ec96553_3747_1_1115 g T a (ec96553_3747_1_1051 g T a)

@[reducible] noncomputable def ec96553_3747_1_1681 :
    OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement → Nat → Bool → Real :=
  fun (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) (T : Nat) (a : Bool) ↦ ec96553_3747_1_700 g a (ec96553_3747_1_1429 g T)

@[reducible] noncomputable def ec96553_3747_1_1687 :
    OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement → Bool → Real :=
  fun (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) (a : Bool) ↦ ec96553_3747_1_1036 g a (ec96553_3747_1_1153 g)

@[reducible] noncomputable def ec96553_3747_1_1726 :
    OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement → Nat → Real → Real :=
  fun (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) (T : Nat) ↦ ec96553_3747_1_351 (ec96553_3747_1_1665 g T)

@[reducible] noncomputable def ec96553_3747_1_1729 :
    OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement → Nat → Bool → Real :=
  fun (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) (T : Nat) (a : Bool) ↦ ec96553_3747_1_349 (ec96553_3747_1_888 g T a) (ec96553_3747_1_1191 g T a)

@[reducible] noncomputable def ec96553_3747_1_1731 :
    OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement → Nat → Bool → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env :=
  fun (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) (T : Nat) (a : Bool) ↦ ec96553_3747_1_265 (ec96553_3747_1_1679 g T a)

@[reducible] noncomputable def ec96553_3747_1_1752 :
    OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement → Nat → Bool → Real → Real :=
  fun (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) (T : Nat) (a : Bool) ↦ ec96553_3747_1_351 (ec96553_3747_1_1681 g T a)

@[reducible] noncomputable def ec96553_3747_1_1762 :
    OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement → Nat → Bool → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 18782552352) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 18782552352) ec96553_3747_1_306) :=
  fun (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) (T : Nat) (a : Bool) ↦ ec96553_3747_1_360 ec96553_3747_1_638 (ec96553_3747_1_1496 g T a)

@[reducible] noncomputable def ec96553_3747_1_1807 :
    OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement → Nat → Bool → Real :=
  fun (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) (T : Nat) (a : Bool) ↦ ec96553_3747_1_521 (ec96553_3747_1_1669 g T a)

end OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement
end
end
end


