-- Prove2me | Definitions.hex_b7.hex_d5.Def_OAIQ844VE250
-- name    : OAIQ844VE250
-- status  : Definition
-- author  : @dbenbenn
-- created : 2026-12-16T19:13:25.855587+00:00
-- url     : https://prove2.me/theorems/b7d5b8ee-a421-5c0a-9425-30de7cf6ef2f
-- title:
--   Definitions bundle OAIQ844VE250 of the split of OpenAI, Vojta's conjecture and strong Bombieri-Lang
-- statement:
--   A definitions bundle of the split of OpenAI's proof of `OAI.NumberTheory.EffectiveVojta.Solvers.solve_correct`, `OAI.NumberTheory.EffectiveVojta.Solvers.prescribed_correct` and `OAI.NumberTheory.EffectiveVojta.Solvers.coverage`, carved from OpenAI's openai/math development (OpenAI, *Vojta's conjecture and strong Bombieri-Lang*, OpenAI Math Release, December 11, 2026, result family 383, [github.com/openai/math](https://github.com/openai/math) at commit 0a7d702, Apache License 2.0) and ported to Lean 4.33.1 and Mathlib 0df444a. The declarations and their proofs are OpenAI's.
--
--   **Contents.** It holds 105 declarations of OpenAI's Lean: 105 definitions. The definitions and types are `OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.ec97860_945_1_25`, `OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.ec97860_945_1_27`, `OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.ec97860_945_1_28`, `OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.ec97860_945_1_30`, `OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.ec97860_945_1_33`, `OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.ec97860_945_1_34`, `OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.ec97860_945_1_35`, `OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.ec97860_945_1_37`, `OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.ec97860_945_1_47`, `OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.ec97860_945_1_49`, `OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.ec97860_945_1_50`, `OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.ec97860_945_1_52`, `OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.ec97860_945_1_53`, `OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.ec97860_945_1_54`, `OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.ec97860_945_1_60`, `OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.ec97860_945_1_67`, `OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.ec97860_945_1_86`, `OAI.NumberTheory.EffectiveVojta.Jacobian.Gluing.Augmented.ec73929_5836_1_488`, `OAI.NumberTheory.EffectiveVojta.Jacobian.Gluing.Preparation.ec27162_7006_1_1735`, `OAI.NumberTheory.EffectiveVojta.Jacobian.Gluing.Preparation.ec27162_7006_1_1744`, `OAI.NumberTheory.EffectiveVojta.Jacobian.Gluing.Preparation.ec27162_7006_1_1745`, `OAI.NumberTheory.EffectiveVojta.Jacobian.Gluing.Preparation.ec27162_7006_1_1753`, `OAI.NumberTheory.EffectiveVojta.Jacobian.Gluing.Preparation.ec27162_7006_1_1778`, `OAI.NumberTheory.EffectiveVojta.Jacobian.Gluing.Preparation.ec27162_7006_1_1787`, `OAI.NumberTheory.EffectiveVojta.Jacobian.Gluing.Preparation.ec27162_7006_1_1788`, `OAI.NumberTheory.EffectiveVojta.Jacobian.Gluing.Preparation.ec27162_7006_1_1789`, `OAI.NumberTheory.EffectiveVojta.Jacobian.Gluing.Preparation.ec27162_7006_1_1790`, `OAI.NumberTheory.EffectiveVojta.Jacobian.Gluing.Preparation.ec27162_7006_1_1791`, `OAI.NumberTheory.EffectiveVojta.Jacobian.Gluing.Preparation.ec27162_7006_1_1795`, `OAI.NumberTheory.EffectiveVojta.Jacobian.Gluing.Preparation.ec27162_7006_1_1808`, `OAI.NumberTheory.EffectiveVojta.Jacobian.Gluing.Preparation.ec27162_7006_1_1810`, `OAI.NumberTheory.EffectiveVojta.Jacobian.Gluing.Preparation.ec27162_7006_1_1811`, `OAI.NumberTheory.EffectiveVojta.Jacobian.Gluing.Preparation.ec27162_7006_1_1822`, `OAI.NumberTheory.EffectiveVojta.Jacobian.Gluing.Preparation.ec27162_7006_1_1823`, `OAI.NumberTheory.EffectiveVojta.Jacobian.Gluing.Preparation.ec27162_7006_1_1825`, `OAI.NumberTheory.EffectiveVojta.Jacobian.Gluing.Preparation.ec27162_7006_1_1829`, `OAI.NumberTheory.EffectiveVojta.Jacobian.Gluing.Preparation.ec27162_7006_1_1845`, `OAI.NumberTheory.EffectiveVojta.Jacobian.Gluing.Preparation.ec27162_7006_1_1847`, `OAI.NumberTheory.EffectiveVojta.Jacobian.Gluing.Preparation.ec27162_7006_1_1852`, `OAI.NumberTheory.EffectiveVojta.Jacobian.Gluing.Preparation.ec27162_7006_1_1863` and 65 more.
--
--   **Sources.** They come from these modules of lean/OAI/NumberTheory, in whole or in part: [`EffectiveVojta_Jacobian_ChartBound`](https://github.com/openai/math/blob/0a7d702ba75db81ba09de7600adeefcd637588c1/lean/OAI/NumberTheory/EffectiveVojta/Jacobian/ChartBound.lean), [`EffectiveVojta_Jacobian_GluingCorrection`](https://github.com/openai/math/blob/0a7d702ba75db81ba09de7600adeefcd637588c1/lean/OAI/NumberTheory/EffectiveVojta/Jacobian/GluingCorrection.lean), [`EffectiveVojta_Jacobian_ShortRows`](https://github.com/openai/math/blob/0a7d702ba75db81ba09de7600adeefcd637588c1/lean/OAI/NumberTheory/EffectiveVojta/Jacobian/ShortRows.lean), [`EffectiveVojta_Obstruction_TransportParameters`](https://github.com/openai/math/blob/0a7d702ba75db81ba09de7600adeefcd637588c1/lean/OAI/NumberTheory/EffectiveVojta/Obstruction/TransportParameters.lean).
--
--   **Imports.** It imports the bundles `OAIQ844VE234`, `OAIQ844VE235`, `OAIQ844VE236` and `OAIQ844VE237` of this split.
--
--   **Imported by** (directly, in this split): the bundles `OAIQ844VE264`, `OAIQ844VE265`, `OAIQ844VE266` and `OAIQ844VE267`.
-- source:
--   OpenAI, Vojta's conjecture and strong Bombieri-Lang, OpenAI Math Release, December 11, 2026, https://github.com/openai/math (result family 383; paper: https://github.com/openai/math/blob/0a7d702ba75db81ba09de7600adeefcd637588c1/preprints/Vojtas-conjecture-and-strong-Bombieri-Lang-December-11-2026/paper.pdf; Apache License 2.0); definitions carved from lean/OAI/NumberTheory at commit 0a7d702

import Lean
import Mathlib.Algebra.Algebra.Hom.Rat
import Mathlib.Algebra.Algebra.Operations
import Mathlib.Algebra.BigOperators.Expect
import Mathlib.Algebra.BigOperators.Fin
import Mathlib.Algebra.Field.ZMod
import Mathlib.Algebra.FiniteSupport.Basic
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
import Mathlib.Algebra.MvPolynomial.PDeriv
import Mathlib.Algebra.Order.AbsoluteValue.Basic
import Mathlib.Algebra.Order.Archimedean.Real.Basic
import Mathlib.Algebra.Order.BigOperators.Expect
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Algebra.Order.BigOperators.Ring.Finset
import Mathlib.Algebra.Order.Floor.Semiring
import Mathlib.Algebra.Order.Ring.IsNonarchimedean
import Mathlib.Algebra.Polynomial.Taylor
import Mathlib.Algebra.Ring.TransferInstance
import Mathlib.Analysis.CStarAlgebra.ContinuousFunctionalCalculus.Order
import Mathlib.Analysis.CStarAlgebra.ContinuousFunctionalCalculus.Range
import Mathlib.Analysis.CStarAlgebra.GelfandNaimarkSegal
import Mathlib.Analysis.CStarAlgebra.Hom
import Mathlib.Analysis.Complex.Circle
import Mathlib.Analysis.Complex.Exponential
import Mathlib.Analysis.Complex.ExponentialBounds
import Mathlib.Analysis.Complex.Polynomial.Basic
import Mathlib.Analysis.Convex.SpecificFunctions.Basic
import Mathlib.Analysis.Distribution.SchwartzSpace.Basic
import Mathlib.Analysis.InnerProductSpace.Dual
import Mathlib.Analysis.InnerProductSpace.PiL2
import Mathlib.Analysis.InnerProductSpace.Positive
import Mathlib.Analysis.InnerProductSpace.StarOrder
import Mathlib.Analysis.Matrix.Order
import Mathlib.Analysis.Normed.Algebra.Spectrum
import Mathlib.Analysis.Normed.Field.Instances
import Mathlib.Analysis.Normed.Field.WithAbs
import Mathlib.Analysis.Normed.Module.Completion
import Mathlib.Analysis.Normed.Ring.Basic
import Mathlib.Analysis.Normed.Unbundled.RingSeminorm
import Mathlib.Analysis.PSeries
import Mathlib.Analysis.Polynomial.CauchyBound
import Mathlib.Analysis.RCLike.Extend
import Mathlib.Analysis.SpecialFunctions.Exp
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
import Mathlib.Data.Matrix.Basic
import Mathlib.Data.Matrix.ColumnRowPartitioned
import Mathlib.Data.Matrix.Mul
import Mathlib.Data.Nat.Squarefree
import Mathlib.Data.Real.Basic
import Mathlib.Data.Sym.Card
import Mathlib.Data.ZMod.Basic
import Mathlib.Data.ZMod.Units
import Mathlib.FieldTheory.AlgebraicClosure
import Mathlib.FieldTheory.Perfect
import Mathlib.Geometry.Manifold.IsManifold.Basic
import Mathlib.GroupTheory.FreeGroup.Basic
import Mathlib.LinearAlgebra.Basis.VectorSpace
import Mathlib.LinearAlgebra.Determinant
import Mathlib.LinearAlgebra.Dimension.Finrank
import Mathlib.LinearAlgebra.Dual.Lemmas
import Mathlib.LinearAlgebra.FiniteDimensional.Basic
import Mathlib.LinearAlgebra.FiniteDimensional.Lemmas
import Mathlib.LinearAlgebra.Matrix.AbsoluteValue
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
import Mathlib.NumberTheory.ClassNumber.AdmissibleAbs
import Mathlib.NumberTheory.ClassNumber.Finite
import Mathlib.NumberTheory.Harmonic.Bounds
import Mathlib.NumberTheory.Height.NumberField
import Mathlib.NumberTheory.NumberField.Completion.FinitePlace
import Mathlib.NumberTheory.NumberField.Discriminant.Defs
import Mathlib.NumberTheory.NumberField.InfinitePlace.Embeddings
import Mathlib.NumberTheory.NumberField.InfinitePlace.Ramification
import Mathlib.NumberTheory.NumberField.ProductFormula
import Mathlib.NumberTheory.Padics.Complex
import Mathlib.NumberTheory.Padics.ProperSpace
import Mathlib.NumberTheory.Zsqrtd.GaussianInt
import Mathlib.Order.Filter.Basic
import Mathlib.Order.Filter.FilterProduct
import Mathlib.Probability.Distributions.Gaussian.Multivariate
import Mathlib.Probability.HasLaw
import Mathlib.Probability.Kernel.CompProdEqIff
import Mathlib.Probability.Kernel.Composition.AbsolutelyContinuous
import Mathlib.Probability.Kernel.Composition.MeasureComp
import Mathlib.Probability.Kernel.CondDistrib
import Mathlib.Probability.Kernel.Defs
import Mathlib.Probability.Kernel.RadonNikodym
import Mathlib.Probability.Kernel.WithDensity
import Mathlib.RingTheory.Finiteness.Subalgebra
import Mathlib.RingTheory.Ideal.Int
import Mathlib.RingTheory.Ideal.Quotient.Operations
import Mathlib.RingTheory.Kaehler.Basic
import Mathlib.RingTheory.MvPolynomial.Basic
import Mathlib.RingTheory.Nilpotent.Basic
import Mathlib.RingTheory.PrincipalIdealDomain
import Mathlib.RingTheory.RamificationInertia.Inertia
import Mathlib.RingTheory.RamificationInertia.Ramification
import Mathlib.RingTheory.Valuation.Integral
import Mathlib.RingTheory.Valuation.ValuationSubring
import Mathlib.RingTheory.WittVector.Identities
import Mathlib.RingTheory.WittVector.Teichmuller
import Mathlib.RingTheory.WittVector.Truncated
import Mathlib.Tactic.DeriveFintype
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.GCongr
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.ProxyType
import Mathlib.Topology.Algebra.Group.Units
import Mathlib.Topology.Algebra.LinearMapCompletion
import Definitions.hex_5f.hex_e2.Def_OAIQ844VE234
import Definitions.hex_a4.hex_6c.Def_OAIQ844VE235
import Definitions.hex_17.hex_d4.Def_OAIQ844VE236
import Definitions.hex_c2.hex_0b.Def_OAIQ844VE237

section
-- module Solutions.OAIQ844VE.EffectiveVojta_Jacobian_ChartBound
attribute [-instance] _root_.AlgebraicGeometry.AffineSpace.instSmoothOverSchemeInferInstanceOverClass_solutions _root_.AlgebraicGeometry.IsSchemeTheoreticallyDominant.instToImage_solutions _root_.AlgebraicGeometry.Scheme.IdealSheafData.instIsIntegralSubschemeVanishingIdealClosureCarrierCarrierCommRingCatSingletonSet_solutions _root_.AlgebraicGeometry.Scheme.IdealSheafData.instIsReducedSubschemeVanishingIdeal_solutions _root_.AlgebraicGeometry.flat_fromSpecStalk _root_.DualNumber.localRing _root_.OAI.NumberTheory.Transcendence.Deep.instPreservesLimitsOfShapeArrowLeftFunc_solutions _root_.OAI.NumberTheory.Transcendence.Deep.instPreservesLimitsOfShapeArrowRightFunc_solutions
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

/-!
# Integer Jacobian estimate from absence of gluing seeds

A counterexample on a family of charts over the rationals yields a seed
with explicit degree and height bounds.
-/

namespace OAI.NumberTheory.EffectiveVojta.Jacobian.Charts

open OAI.NumberTheory.Vojta.Geometry.Jacobian OAI.NumberTheory.Transcendence.Arith MvPolynomial
open Real (exp)

section
variable {n c H : ℝ}

@[reducible] noncomputable def ec97860_945_1_25 :
    Nat → Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.neg ec97860_945_1_23

@[reducible] noncomputable def ec97860_945_1_27 :
    Nat → Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.pos ec97860_945_1_23

@[reducible] noncomputable def ec97860_945_1_28 :
    Nat → Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.pos ec97860_945_1_16

@[reducible] noncomputable def ec97860_945_1_30 :
    Nat → Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.neg ec97860_945_1_16

@[reducible] noncomputable def ec97860_945_1_33 :
    Nat :=
  ec97860_945_1_28 (nat_lit 1)

@[reducible] noncomputable def ec97860_945_1_34 :
    Nat :=
  ec97860_945_1_30 (nat_lit 1)

@[reducible] noncomputable def ec97860_945_1_35 :
    Nat :=
  ec97860_945_1_25 (nat_lit 1)

@[reducible] noncomputable def ec97860_945_1_37 :
    Nat :=
  ec97860_945_1_27 (nat_lit 1)

@[reducible] noncomputable def ec97860_945_1_47 :
    Nat :=
  ec97860_945_1_25 ec97860_945_1_8

@[reducible] noncomputable def ec97860_945_1_49 :
    Nat :=
  Nat.mul (nat_lit 70) ec97860_945_1_37

@[reducible] noncomputable def ec97860_945_1_50 :
    Nat :=
  ec97860_945_1_28 ec97860_945_1_2

@[reducible] noncomputable def ec97860_945_1_52 :
    Nat :=
  Nat.add (nat_lit 0) ec97860_945_1_33

@[reducible] noncomputable def ec97860_945_1_53 :
    Nat :=
  ec97860_945_1_27 ec97860_945_1_8

@[reducible] noncomputable def ec97860_945_1_54 :
    Nat :=
  Nat.mul (nat_lit 10) ec97860_945_1_34

@[reducible] noncomputable def ec97860_945_1_60 :
    Nat :=
  Nat.mul (nat_lit 100) ec97860_945_1_47

@[reducible] noncomputable def ec97860_945_1_67 :
    Nat :=
  ec97860_945_1_11 ec97860_945_1_52

@[reducible] noncomputable def ec97860_945_1_86 :
    Nat :=
  Nat.add ec97860_945_1_54 ec97860_945_1_50

end

end OAI.NumberTheory.EffectiveVojta.Jacobian.Charts
end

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

/-! ## Single correction -/

omit g [Fact p.Prime] in
@[reducible] noncomputable def ec73929_5836_1_488 :
    (p : Nat) → Fact (Nat.Prime p) → CommSemiring.{0} (ZMod p) :=
  fun (p : Nat) (ec_h0 : Fact (Nat.Prime p)) ↦ ec73929_5836_1_103 p ec_h0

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
@[reducible] noncomputable def ec27162_7006_1_655 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 1102916) ec27162_7006_1_611

omit g in
@[reducible] noncomputable def ec27162_7006_1_703 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 1102916) ec27162_7006_1_655

omit g in
@[reducible] noncomputable def ec27162_7006_1_750 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 1102916) ec27162_7006_1_703

omit g in
@[reducible] noncomputable def ec27162_7006_1_763 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 1102916) ec27162_7006_1_750

omit g in
@[reducible] noncomputable def ec27162_7006_1_792 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 1102916) ec27162_7006_1_763

omit g in
@[reducible] noncomputable def ec27162_7006_1_831 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 1102916) ec27162_7006_1_792

omit g in
@[reducible] noncomputable def ec27162_7006_1_860 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 1102916) ec27162_7006_1_831

omit g in
@[reducible] noncomputable def ec27162_7006_1_881 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 1102916) ec27162_7006_1_860

omit g in
@[reducible] noncomputable def ec27162_7006_1_1735 :
    (A D κ H c : Real) → Real → Real → OAI.NumberTheory.EffectiveVojta.Jacobian.SeedData A D κ H c → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 582760) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 582760) ec27162_7006_1_207) :=
  fun (A D κ H c B K : Real) (S : OAI.NumberTheory.EffectiveVojta.Jacobian.SeedData A D κ H c) ↦ @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 582760) ec27162_7006_1_207 (ec27162_7006_1_1542 A D κ H c B K S) ec27162_7006_1_1170

omit g in
@[reducible] noncomputable def ec27162_7006_1_1744 :
    Real → Real → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 222732412) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 222732412) ec27162_7006_1_587) :=
  fun (B K : Real) ↦ @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 222732412) ec27162_7006_1_587 (ec27162_7006_1_6 K) (ec27162_7006_1_1722 B K)

omit g in
@[reducible] noncomputable def ec27162_7006_1_1745 :
    Real → Real → Real → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 60) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 60) ec27162_7006_1_150) :=
  fun (H B K : Real) ↦ @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 60) ec27162_7006_1_150 (ec27162_7006_1_782 H K) (ec27162_7006_1_1689 H B K)

omit g in
@[reducible] noncomputable def ec27162_7006_1_1753 :
    (A D κ H c : Real) → Real → Real → OAI.NumberTheory.EffectiveVojta.Jacobian.SeedData A D κ H c → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env :=
  fun (A D κ H c B K : Real) (S : OAI.NumberTheory.EffectiveVojta.Jacobian.SeedData A D κ H c) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 582760) ec27162_7006_1_372 (ec27162_7006_1_1735 A D κ H c B K S)

omit g in
@[reducible] noncomputable def ec27162_7006_1_1778 :
    Real → Real → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 2800) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 2800) ec27162_7006_1_526) :=
  fun (H K : Real) ↦ @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 2800) ec27162_7006_1_526 (ec27162_7006_1_515 H K) (ec27162_7006_1_1725 H K)

omit g in
@[reducible] noncomputable def ec27162_7006_1_1787 :
    Real → Real → Real → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 1051716) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 1051716) ec27162_7006_1_531) :=
  fun (H B K : Real) ↦ @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 1051716) ec27162_7006_1_531 (ec27162_7006_1_1445 H B K) (ec27162_7006_1_1495 K)

omit g in
@[reducible] noncomputable def ec27162_7006_1_1788 :
    (A D κ H c : Real) → Real → Real → OAI.NumberTheory.EffectiveVojta.Jacobian.SeedData A D κ H c → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 28) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 28) ec27162_7006_1_51) :=
  fun (A D κ H c B K : Real) (S : OAI.NumberTheory.EffectiveVojta.Jacobian.SeedData A D κ H c) ↦ @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 28) ec27162_7006_1_51 (ec27162_7006_1_1527 A D κ H c B K S) (ec27162_7006_1_1464 H B K)

omit g in
@[reducible] noncomputable def ec27162_7006_1_1789 :
    Real → Real → Real → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 60) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 60) ec27162_7006_1_232) :=
  fun (H B K : Real) ↦ @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 60) ec27162_7006_1_232 (ec27162_7006_1_497 B K) (ec27162_7006_1_1745 H B K)

omit g in
@[reducible] noncomputable def ec27162_7006_1_1790 :
    Real → Real → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 222732412) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 222732412) ec27162_7006_1_620) :=
  fun (B K : Real) ↦ @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 222732412) ec27162_7006_1_620 (ec27162_7006_1_36 B) (ec27162_7006_1_1744 B K)

omit g in
@[reducible] noncomputable def ec27162_7006_1_1791 :
    (A D κ H c : Real) → Real → Real → OAI.NumberTheory.EffectiveVojta.Jacobian.SeedData A D κ H c → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 12) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 12) ec27162_7006_1_27) :=
  fun (A D κ H c B K : Real) (S : OAI.NumberTheory.EffectiveVojta.Jacobian.SeedData A D κ H c) ↦ ec27162_7006_1_143 (ec27162_7006_1_1449 H B K) (ec27162_7006_1_1574 A D κ H c B K S)

omit g in
@[reducible] noncomputable def ec27162_7006_1_1795 :
    Real → Real → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env :=
  fun (H K : Real) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 2800) ec27162_7006_1_609 (ec27162_7006_1_1778 H K)

omit g in
@[reducible] noncomputable def ec27162_7006_1_1808 :
    (A D κ H c : Real) → Real → Real → OAI.NumberTheory.EffectiveVojta.Jacobian.SeedData A D κ H c → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 72) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 72) ec27162_7006_1_327) :=
  fun (A D κ H c B K : Real) (S : OAI.NumberTheory.EffectiveVojta.Jacobian.SeedData A D κ H c) ↦ @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 72) ec27162_7006_1_327 (ec27162_7006_1_1550 A D κ H c B K S) (ec27162_7006_1_1476 A D κ H c S)

omit g in
@[reducible] noncomputable def ec27162_7006_1_1810 :
    (A D κ H c : Real) → Real → Real → OAI.NumberTheory.EffectiveVojta.Jacobian.SeedData A D κ H c → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 28) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 28) ec27162_7006_1_107) :=
  fun (A D κ H c B K : Real) (S : OAI.NumberTheory.EffectiveVojta.Jacobian.SeedData A D κ H c) ↦ @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 28) ec27162_7006_1_107 ec27162_7006_1_287 (ec27162_7006_1_1788 A D κ H c B K S)

omit g in
@[reducible] noncomputable def ec27162_7006_1_1811 :
    Real → Real → Real → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 60) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 60) ec27162_7006_1_303) :=
  fun (H B K : Real) ↦ @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 60) ec27162_7006_1_303 (ec27162_7006_1_54 B) (ec27162_7006_1_1789 H B K)

omit g in
@[reducible] noncomputable def ec27162_7006_1_1822 :
    (A D κ H c : Real) → Real → Real → OAI.NumberTheory.EffectiveVojta.Jacobian.SeedData A D κ H c → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 12) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 12) ec27162_7006_1_117) :=
  fun (A D κ H c B K : Real) (S : OAI.NumberTheory.EffectiveVojta.Jacobian.SeedData A D κ H c) ↦ ec27162_7006_1_199 (ec27162_7006_1_702 A D κ H c S) (ec27162_7006_1_1791 A D κ H c B K S)

omit g in
@[reducible] noncomputable def ec27162_7006_1_1823 :
    (A D κ H c : Real) → Real → Real → OAI.NumberTheory.EffectiveVojta.Jacobian.SeedData A D κ H c → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 653636) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 653636) ec27162_7006_1_563) :=
  fun (A D κ H c B K : Real) (S : OAI.NumberTheory.EffectiveVojta.Jacobian.SeedData A D κ H c) ↦ @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 653636) ec27162_7006_1_563 (ec27162_7006_1_1601 A D κ H c B K S) (ec27162_7006_1_1483 B)

omit g in
@[reducible] noncomputable def ec27162_7006_1_1825 :
    Real → Real → Real → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 1102916) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 1102916) ec27162_7006_1_611) :=
  fun (H B K : Real) ↦ @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 1102916) ec27162_7006_1_611 (ec27162_7006_1_1445 H B K) (ec27162_7006_1_1635 H K)

omit g in
@[reducible] noncomputable def ec27162_7006_1_1829 :
    (A D κ H c : Real) → Real → Real → OAI.NumberTheory.EffectiveVojta.Jacobian.SeedData A D κ H c → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env :=
  fun (A D κ H c B K : Real) (S : OAI.NumberTheory.EffectiveVojta.Jacobian.SeedData A D κ H c) ↦ ec27162_7006_1_365 (ec27162_7006_1_1822 A D κ H c B K S)

omit g in
@[reducible] noncomputable def ec27162_7006_1_1845 :
    (A D κ H c : Real) → Real → Real → OAI.NumberTheory.EffectiveVojta.Jacobian.SeedData A D κ H c → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 265320) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 265320) ec27162_7006_1_201) :=
  fun (A D κ H c B K : Real) (S : OAI.NumberTheory.EffectiveVojta.Jacobian.SeedData A D κ H c) ↦ @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 265320) ec27162_7006_1_201 (ec27162_7006_1_1445 H B K) (ec27162_7006_1_1701 A D κ H c B K S)

omit g in
@[reducible] noncomputable def ec27162_7006_1_1847 :
    (A D κ H c : Real) → Real → Real → OAI.NumberTheory.EffectiveVojta.Jacobian.SeedData A D κ H c → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 26532) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 26532) ec27162_7006_1_121) :=
  fun (A D κ H c B K : Real) (S : OAI.NumberTheory.EffectiveVojta.Jacobian.SeedData A D κ H c) ↦ ec27162_7006_1_212 (ec27162_7006_1_1542 A D κ H c B K S) (ec27162_7006_1_1664 A D κ H c B K S)

omit g in
@[reducible] noncomputable def ec27162_7006_1_1852 :
    (A D κ H c : Real) → Real → Real → OAI.NumberTheory.EffectiveVojta.Jacobian.SeedData A D κ H c → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env :=
  fun (A D κ H c B K : Real) (S : OAI.NumberTheory.EffectiveVojta.Jacobian.SeedData A D κ H c) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 265320) ec27162_7006_1_350 (ec27162_7006_1_1845 A D κ H c B K S)

omit g in
@[reducible] noncomputable def ec27162_7006_1_1863 :
    Real → Real → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 222732412) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 222732412) ec27162_7006_1_663) :=
  fun (B K : Real) ↦ @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 222732412) ec27162_7006_1_663 (ec27162_7006_1_979 B K) (ec27162_7006_1_1790 B K)

omit g in
@[reducible] noncomputable def ec27162_7006_1_1865 :
    Real → Real → Real → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 60) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 60) ec27162_7006_1_428) :=
  fun (H B K : Real) ↦ @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 60) ec27162_7006_1_428 (ec27162_7006_1_906 B) (ec27162_7006_1_1811 H B K)

omit g in
@[reducible] noncomputable def ec27162_7006_1_1869 :
    (A D κ H c : Real) → Real → Real → OAI.NumberTheory.EffectiveVojta.Jacobian.SeedData A D κ H c → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 26532) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 26532) ec27162_7006_1_194) :=
  fun (A D κ H c B K : Real) (S : OAI.NumberTheory.EffectiveVojta.Jacobian.SeedData A D κ H c) ↦ ec27162_7006_1_348 (ec27162_7006_1_151 H) (ec27162_7006_1_1847 A D κ H c B K S)

omit g in
@[reducible] noncomputable def ec27162_7006_1_1872 :
    Real → Real → Real → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 1051716) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 1051716) ec27162_7006_1_618) :=
  fun (H B K : Real) ↦ @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 1051716) ec27162_7006_1_618 (ec27162_7006_1_1151 B K) (ec27162_7006_1_1787 H B K)

omit g in
@[reducible] noncomputable def ec27162_7006_1_1879 :
    (A D κ H c : Real) → Real → Real → OAI.NumberTheory.EffectiveVojta.Jacobian.SeedData A D κ H c → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env :=
  fun (A D κ H c B K : Real) (S : OAI.NumberTheory.EffectiveVojta.Jacobian.SeedData A D κ H c) ↦ ec27162_7006_1_430 (ec27162_7006_1_1869 A D κ H c B K S)

omit g in
@[reducible] noncomputable def ec27162_7006_1_1884 :
    (A D κ H c : Real) → Real → Real → OAI.NumberTheory.EffectiveVojta.Jacobian.SeedData A D κ H c → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 653636) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 653636) ec27162_7006_1_604) :=
  fun (A D κ H c B K : Real) (S : OAI.NumberTheory.EffectiveVojta.Jacobian.SeedData A D κ H c) ↦ @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 653636) ec27162_7006_1_604 (ec27162_7006_1_895 B) (ec27162_7006_1_1823 A D κ H c B K S)

omit g in
@[reducible] noncomputable def ec27162_7006_1_1890 :
    Real → Real → Real → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 1102916) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 1102916) ec27162_7006_1_655) :=
  fun (H B K : Real) ↦ @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 1102916) ec27162_7006_1_655 (ec27162_7006_1_1151 B K) (ec27162_7006_1_1825 H B K)

omit g in
@[reducible] noncomputable def ec27162_7006_1_1891 :
    (A D κ H c : Real) → Real → Real → OAI.NumberTheory.EffectiveVojta.Jacobian.SeedData A D κ H c → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 28) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 28) ec27162_7006_1_253) :=
  fun (A D κ H c B K : Real) (S : OAI.NumberTheory.EffectiveVojta.Jacobian.SeedData A D κ H c) ↦ @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 28) ec27162_7006_1_253 (ec27162_7006_1_1434 H B K) (ec27162_7006_1_1810 A D κ H c B K S)

omit g in
@[reducible] noncomputable def ec27162_7006_1_1897 :
    Real → Real → Real → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 1051716) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 1051716) ec27162_7006_1_658) :=
  fun (H B K : Real) ↦ @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 1051716) ec27162_7006_1_658 (ec27162_7006_1_782 H K) (ec27162_7006_1_1872 H B K)

omit g in
@[reducible] noncomputable def ec27162_7006_1_1899 :
    Real → Real → Real → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 60) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 60) ec27162_7006_1_586) :=
  fun (H B K : Real) ↦ @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 60) ec27162_7006_1_586 (ec27162_7006_1_1017 B K) (ec27162_7006_1_1865 H B K)

omit g in
@[reducible] noncomputable def ec27162_7006_1_1906 :
    Real → Real → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 222732412) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 222732412) ec27162_7006_1_710) :=
  fun (B K : Real) ↦ @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 222732412) ec27162_7006_1_710 (ec27162_7006_1_1093 B K) (ec27162_7006_1_1863 B K)

omit g in
@[reducible] noncomputable def ec27162_7006_1_1910 :
    (A D κ H c : Real) → Real → Real → OAI.NumberTheory.EffectiveVojta.Jacobian.SeedData A D κ H c → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 72) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 72) ec27162_7006_1_450) :=
  fun (A D κ H c B K : Real) (S : OAI.NumberTheory.EffectiveVojta.Jacobian.SeedData A D κ H c) ↦ @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 72) ec27162_7006_1_450 (ec27162_7006_1_1549 A D κ H c B K S) (ec27162_7006_1_1808 A D κ H c B K S)

omit g in
@[reducible] noncomputable def ec27162_7006_1_1919 :
    Real → Real → Real → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 1051716) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 1051716) ec27162_7006_1_700) :=
  fun (H B K : Real) ↦ @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 1051716) ec27162_7006_1_700 (ec27162_7006_1_497 B K) (ec27162_7006_1_1897 H B K)

omit g in
@[reducible] noncomputable def ec27162_7006_1_1920 :
    Real → Real → Real → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 1102916) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 1102916) ec27162_7006_1_703) :=
  fun (H B K : Real) ↦ @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 1102916) ec27162_7006_1_703 (ec27162_7006_1_782 H K) (ec27162_7006_1_1890 H B K)

omit g in
@[reducible] noncomputable def ec27162_7006_1_1928 :
    Real → Real → Real → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 1051716) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 1051716) ec27162_7006_1_752) :=
  fun (H B K : Real) ↦ @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 1051716) ec27162_7006_1_752 (ec27162_7006_1_54 B) (ec27162_7006_1_1919 H B K)

omit g in
@[reducible] noncomputable def ec27162_7006_1_1930 :
    Real → Real → Real → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 1102916) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 1102916) ec27162_7006_1_750) :=
  fun (H B K : Real) ↦ @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 1102916) ec27162_7006_1_750 (ec27162_7006_1_497 B K) (ec27162_7006_1_1920 H B K)

omit g in
@[reducible] noncomputable def ec27162_7006_1_1935 :
    Real → Real → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 222732412) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 222732412) ec27162_7006_1_749) :=
  fun (B K : Real) ↦ @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 222732412) ec27162_7006_1_749 ec27162_7006_1_975 (ec27162_7006_1_1906 B K)

omit g in
@[reducible] noncomputable def ec27162_7006_1_1936 :
    (A D κ H c : Real) → Real → Real → OAI.NumberTheory.EffectiveVojta.Jacobian.SeedData A D κ H c → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 653636) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 653636) ec27162_7006_1_681) :=
  fun (A D κ H c B K : Real) (S : OAI.NumberTheory.EffectiveVojta.Jacobian.SeedData A D κ H c) ↦ @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 653636) ec27162_7006_1_681 (ec27162_7006_1_1542 A D κ H c B K S) (ec27162_7006_1_1884 A D κ H c B K S)

omit g in
@[reducible] noncomputable def ec27162_7006_1_1937 :
    Real → Real → Real → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 1102916) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 1102916) ec27162_7006_1_763) :=
  fun (H B K : Real) ↦ @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 1102916) ec27162_7006_1_763 (ec27162_7006_1_54 B) (ec27162_7006_1_1930 H B K)

omit g in
@[reducible] noncomputable def ec27162_7006_1_1939 :
    (A D κ H c : Real) → Real → Real → OAI.NumberTheory.EffectiveVojta.Jacobian.SeedData A D κ H c → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 28) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 28) ec27162_7006_1_307) :=
  fun (A D κ H c B K : Real) (S : OAI.NumberTheory.EffectiveVojta.Jacobian.SeedData A D κ H c) ↦ @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 28) ec27162_7006_1_307 (ec27162_7006_1_1550 A D κ H c B K S) (ec27162_7006_1_1891 A D κ H c B K S)

omit g in
@[reducible] noncomputable def ec27162_7006_1_1942 :
    (A D κ H c : Real) → Real → Real → OAI.NumberTheory.EffectiveVojta.Jacobian.SeedData A D κ H c → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 653636) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 653636) ec27162_7006_1_709) :=
  fun (A D κ H c B K : Real) (S : OAI.NumberTheory.EffectiveVojta.Jacobian.SeedData A D κ H c) ↦ @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 653636) ec27162_7006_1_709 (ec27162_7006_1_151 H) (ec27162_7006_1_1936 A D κ H c B K S)

omit g in
@[reducible] noncomputable def ec27162_7006_1_1945 :
    (A D κ H c : Real) → Real → Real → OAI.NumberTheory.EffectiveVojta.Jacobian.SeedData A D κ H c → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 60) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 60) ec27162_7006_1_634) :=
  fun (A D κ H c B K : Real) (S : OAI.NumberTheory.EffectiveVojta.Jacobian.SeedData A D κ H c) ↦ @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 60) ec27162_7006_1_634 (ec27162_7006_1_1601 A D κ H c B K S) (ec27162_7006_1_1899 H B K)

omit g in
@[reducible] noncomputable def ec27162_7006_1_1946 :
    (A D κ H c : Real) → Real → Real → OAI.NumberTheory.EffectiveVojta.Jacobian.SeedData A D κ H c → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 72) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 72) ec27162_7006_1_527) :=
  fun (A D κ H c B K : Real) (S : OAI.NumberTheory.EffectiveVojta.Jacobian.SeedData A D κ H c) ↦ @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 72) ec27162_7006_1_527 (ec27162_7006_1_1527 A D κ H c B K S) (ec27162_7006_1_1910 A D κ H c B K S)

omit g in
@[reducible] noncomputable def ec27162_7006_1_1948 :
    (A D κ H c : Real) → Real → Real → OAI.NumberTheory.EffectiveVojta.Jacobian.SeedData A D κ H c → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 653636) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 653636) ec27162_7006_1_733) :=
  fun (A D κ H c B K : Real) (S : OAI.NumberTheory.EffectiveVojta.Jacobian.SeedData A D κ H c) ↦ @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 653636) ec27162_7006_1_733 ec27162_7006_1_89 (ec27162_7006_1_1942 A D κ H c B K S)

omit g in
@[reducible] noncomputable def ec27162_7006_1_1951 :
    Real → Real → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 222732412) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 222732412) ec27162_7006_1_772) :=
  fun (B K : Real) ↦ @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 222732412) ec27162_7006_1_772 (ec27162_7006_1_1153 B K) (ec27162_7006_1_1935 B K)

omit g in
@[reducible] noncomputable def ec27162_7006_1_1955 :
    (A D κ H c : Real) → Real → Real → OAI.NumberTheory.EffectiveVojta.Jacobian.SeedData A D κ H c → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 653636) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 653636) ec27162_7006_1_777) :=
  fun (A D κ H c B K : Real) (S : OAI.NumberTheory.EffectiveVojta.Jacobian.SeedData A D κ H c) ↦ @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 653636) ec27162_7006_1_777 (ec27162_7006_1_451 A H) (ec27162_7006_1_1948 A D κ H c B K S)

omit g in
@[reducible] noncomputable def ec27162_7006_1_1957 :
    Real → Real → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 222732412) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 222732412) ec27162_7006_1_807) :=
  fun (B K : Real) ↦ @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 222732412) ec27162_7006_1_807 ec27162_7006_1_101 (ec27162_7006_1_1951 B K)

omit g in
@[reducible] noncomputable def ec27162_7006_1_1958 :
    (A D κ H c : Real) → Real → Real → OAI.NumberTheory.EffectiveVojta.Jacobian.SeedData A D κ H c → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 1051716) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 1051716) ec27162_7006_1_768) :=
  fun (A D κ H c B K : Real) (S : OAI.NumberTheory.EffectiveVojta.Jacobian.SeedData A D κ H c) ↦ @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 1051716) ec27162_7006_1_768 (ec27162_7006_1_1601 A D κ H c B K S) (ec27162_7006_1_1928 H B K)

omit g in
@[reducible] noncomputable def ec27162_7006_1_1961 :
    (A D κ H c : Real) → Real → Real → OAI.NumberTheory.EffectiveVojta.Jacobian.SeedData A D κ H c → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 28) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 28) ec27162_7006_1_494) :=
  fun (A D κ H c B K : Real) (S : OAI.NumberTheory.EffectiveVojta.Jacobian.SeedData A D κ H c) ↦ @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 28) ec27162_7006_1_494 (ec27162_7006_1_1449 H B K) (ec27162_7006_1_1939 A D κ H c B K S)

omit g in
@[reducible] noncomputable def ec27162_7006_1_1963 :
    (A D κ H c : Real) → Real → Real → OAI.NumberTheory.EffectiveVojta.Jacobian.SeedData A D κ H c → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 653636) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 653636) ec27162_7006_1_805) :=
  fun (A D κ H c B K : Real) (S : OAI.NumberTheory.EffectiveVojta.Jacobian.SeedData A D κ H c) ↦ @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 653636) ec27162_7006_1_805 (ec27162_7006_1_59 A) (ec27162_7006_1_1955 A D κ H c B K S)

omit g in
@[reducible] noncomputable def ec27162_7006_1_1966 :
    Real → Real → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 222732412) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 222732412) ec27162_7006_1_834) :=
  fun (B K : Real) ↦ @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 222732412) ec27162_7006_1_834 ec27162_7006_1_95 (ec27162_7006_1_1957 B K)

omit g in
@[reducible] noncomputable def ec27162_7006_1_1970 :
    (A D κ H c : Real) → Real → Real → OAI.NumberTheory.EffectiveVojta.Jacobian.SeedData A D κ H c → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 72) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 72) ec27162_7006_1_606) :=
  fun (A D κ H c B K : Real) (S : OAI.NumberTheory.EffectiveVojta.Jacobian.SeedData A D κ H c) ↦ @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 72) ec27162_7006_1_606 (ec27162_7006_1_1446 H B K) (ec27162_7006_1_1946 A D κ H c B K S)

omit g in
@[reducible] noncomputable def ec27162_7006_1_1971 :
    (A D κ H c : Real) → Real → Real → OAI.NumberTheory.EffectiveVojta.Jacobian.SeedData A D κ H c → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 28) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 28) ec27162_7006_1_548) :=
  fun (A D κ H c B K : Real) (S : OAI.NumberTheory.EffectiveVojta.Jacobian.SeedData A D κ H c) ↦ @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 28) ec27162_7006_1_548 (ec27162_7006_1_702 A D κ H c S) (ec27162_7006_1_1961 A D κ H c B K S)

omit g in
@[reducible] noncomputable def ec27162_7006_1_1972 :
    (A D κ H c : Real) → Real → Real → OAI.NumberTheory.EffectiveVojta.Jacobian.SeedData A D κ H c → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 1102916) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 1102916) ec27162_7006_1_792) :=
  fun (A D κ H c B K : Real) (S : OAI.NumberTheory.EffectiveVojta.Jacobian.SeedData A D κ H c) ↦ @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 1102916) ec27162_7006_1_792 (ec27162_7006_1_1601 A D κ H c B K S) (ec27162_7006_1_1937 H B K)

omit g in
@[reducible] noncomputable def ec27162_7006_1_1975 :
    (A D κ H c : Real) → Real → Real → OAI.NumberTheory.EffectiveVojta.Jacobian.SeedData A D κ H c → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 653636) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 653636) ec27162_7006_1_827) :=
  fun (A D κ H c B K : Real) (S : OAI.NumberTheory.EffectiveVojta.Jacobian.SeedData A D κ H c) ↦ @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 653636) ec27162_7006_1_827 ec27162_7006_1_94 (ec27162_7006_1_1963 A D κ H c B K S)

omit g in
@[reducible] noncomputable def ec27162_7006_1_1979 :
    Real → Real → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 222732412) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 222732412) ec27162_7006_1_846) :=
  fun (B K : Real) ↦ @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 222732412) ec27162_7006_1_846 ec27162_7006_1_90 (ec27162_7006_1_1966 B K)

omit g in
@[reducible] noncomputable def ec27162_7006_1_1980 :
    (A D κ H c : Real) → Real → Real → OAI.NumberTheory.EffectiveVojta.Jacobian.SeedData A D κ H c → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env :=
  fun (A D κ H c B K : Real) (S : OAI.NumberTheory.EffectiveVojta.Jacobian.SeedData A D κ H c) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 28) ec27162_7006_1_629 (ec27162_7006_1_1971 A D κ H c B K S)

omit g in
@[reducible] noncomputable def ec27162_7006_1_1986 :
    (A D κ H c : Real) → Real → Real → OAI.NumberTheory.EffectiveVojta.Jacobian.SeedData A D κ H c → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 60) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 60) ec27162_7006_1_671) :=
  fun (A D κ H c B K : Real) (S : OAI.NumberTheory.EffectiveVojta.Jacobian.SeedData A D κ H c) ↦ @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 60) ec27162_7006_1_671 (ec27162_7006_1_1542 A D κ H c B K S) (ec27162_7006_1_1945 A D κ H c B K S)

omit g in
@[reducible] noncomputable def ec27162_7006_1_1989 :
    (A D κ H c : Real) → Real → Real → OAI.NumberTheory.EffectiveVojta.Jacobian.SeedData A D κ H c → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 653636) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 653636) ec27162_7006_1_867) :=
  fun (A D κ H c B K : Real) (S : OAI.NumberTheory.EffectiveVojta.Jacobian.SeedData A D κ H c) ↦ @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 653636) ec27162_7006_1_867 (ec27162_7006_1_56 H) (ec27162_7006_1_1975 A D κ H c B K S)

omit g in
@[reducible] noncomputable def ec27162_7006_1_1991 :
    (A D κ H c : Real) → Real → Real → OAI.NumberTheory.EffectiveVojta.Jacobian.SeedData A D κ H c → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 60) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 60) ec27162_7006_1_696) :=
  fun (A D κ H c B K : Real) (S : OAI.NumberTheory.EffectiveVojta.Jacobian.SeedData A D κ H c) ↦ @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 60) ec27162_7006_1_696 (ec27162_7006_1_151 H) (ec27162_7006_1_1986 A D κ H c B K S)

omit g in
@[reducible] noncomputable def ec27162_7006_1_1993 :
    Real → Real → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 222732412) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 222732412) ec27162_7006_1_885) :=
  fun (B K : Real) ↦ @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 222732412) ec27162_7006_1_885 ec27162_7006_1_92 (ec27162_7006_1_1979 B K)

omit g in
@[reducible] noncomputable def ec27162_7006_1_2000 :
    (A D κ H c : Real) → Real → Real → OAI.NumberTheory.EffectiveVojta.Jacobian.SeedData A D κ H c → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env :=
  fun (A D κ H c B K : Real) (S : OAI.NumberTheory.EffectiveVojta.Jacobian.SeedData A D κ H c) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 653636) ec27162_7006_1_890 (ec27162_7006_1_1989 A D κ H c B K S)

omit g in
@[reducible] noncomputable def ec27162_7006_1_2003 :
    (A D κ H c : Real) → Real → Real → OAI.NumberTheory.EffectiveVojta.Jacobian.SeedData A D κ H c → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 60) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 60) ec27162_7006_1_738) :=
  fun (A D κ H c B K : Real) (S : OAI.NumberTheory.EffectiveVojta.Jacobian.SeedData A D κ H c) ↦ @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 60) ec27162_7006_1_738 ec27162_7006_1_85 (ec27162_7006_1_1991 A D κ H c B K S)

omit g in
@[reducible] noncomputable def ec27162_7006_1_2016 :
    Real → Real → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env :=
  fun (B K : Real) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 222732412) ec27162_7006_1_909 (ec27162_7006_1_1993 B K)

omit g in
@[reducible] noncomputable def ec27162_7006_1_2029 :
    (A D κ H c : Real) → Real → Real → OAI.NumberTheory.EffectiveVojta.Jacobian.SeedData A D κ H c → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 1051716) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 1051716) ec27162_7006_1_793) :=
  fun (A D κ H c B K : Real) (S : OAI.NumberTheory.EffectiveVojta.Jacobian.SeedData A D κ H c) ↦ @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 1051716) ec27162_7006_1_793 (ec27162_7006_1_1542 A D κ H c B K S) (ec27162_7006_1_1958 A D κ H c B K S)

omit g in
@[reducible] noncomputable def ec27162_7006_1_2030 :
    (A D κ H c : Real) → Real → Real → OAI.NumberTheory.EffectiveVojta.Jacobian.SeedData A D κ H c → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 72) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 72) ec27162_7006_1_661) :=
  fun (A D κ H c B K : Real) (S : OAI.NumberTheory.EffectiveVojta.Jacobian.SeedData A D κ H c) ↦ @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 72) ec27162_7006_1_661 (ec27162_7006_1_1434 H B K) (ec27162_7006_1_1970 A D κ H c B K S)

omit g in
@[reducible] noncomputable def ec27162_7006_1_2031 :
    (A D κ H c : Real) → Real → Real → OAI.NumberTheory.EffectiveVojta.Jacobian.SeedData A D κ H c → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 60) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 60) ec27162_7006_1_778) :=
  fun (A D κ H c B K : Real) (S : OAI.NumberTheory.EffectiveVojta.Jacobian.SeedData A D κ H c) ↦ @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 60) ec27162_7006_1_778 (ec27162_7006_1_596 H K) (ec27162_7006_1_2003 A D κ H c B K S)

omit g in
@[reducible] noncomputable def ec27162_7006_1_2034 :
    (A D κ H c : Real) → Real → Real → OAI.NumberTheory.EffectiveVojta.Jacobian.SeedData A D κ H c → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env :=
  fun (A D κ H c B K : Real) (S : OAI.NumberTheory.EffectiveVojta.Jacobian.SeedData A D κ H c) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 72) ec27162_7006_1_707 (ec27162_7006_1_2030 A D κ H c B K S)

omit g in
@[reducible] noncomputable def ec27162_7006_1_2044 :
    (A D κ H c : Real) → Real → Real → OAI.NumberTheory.EffectiveVojta.Jacobian.SeedData A D κ H c → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 1102916) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 1102916) ec27162_7006_1_831) :=
  fun (A D κ H c B K : Real) (S : OAI.NumberTheory.EffectiveVojta.Jacobian.SeedData A D κ H c) ↦ @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 1102916) ec27162_7006_1_831 (ec27162_7006_1_1542 A D κ H c B K S) (ec27162_7006_1_1972 A D κ H c B K S)

omit g in
@[reducible] noncomputable def ec27162_7006_1_2048 :
    (A D κ H c : Real) → Real → Real → OAI.NumberTheory.EffectiveVojta.Jacobian.SeedData A D κ H c → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 60) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 60) ec27162_7006_1_787) :=
  fun (A D κ H c B K : Real) (S : OAI.NumberTheory.EffectiveVojta.Jacobian.SeedData A D κ H c) ↦ @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 60) ec27162_7006_1_787 (ec27162_7006_1_56 H) (ec27162_7006_1_2031 A D κ H c B K S)

omit g in
@[reducible] noncomputable def ec27162_7006_1_2051 :
    (A D κ H c : Real) → Real → Real → OAI.NumberTheory.EffectiveVojta.Jacobian.SeedData A D κ H c → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 1051716) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 1051716) ec27162_7006_1_824) :=
  fun (A D κ H c B K : Real) (S : OAI.NumberTheory.EffectiveVojta.Jacobian.SeedData A D κ H c) ↦ @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 1051716) ec27162_7006_1_824 (ec27162_7006_1_1017 B K) (ec27162_7006_1_2029 A D κ H c B K S)

omit g in
@[reducible] noncomputable def ec27162_7006_1_2052 :
    (A D κ H c : Real) → Real → Real → OAI.NumberTheory.EffectiveVojta.Jacobian.SeedData A D κ H c → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 60) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 60) ec27162_7006_1_825) :=
  fun (A D κ H c B K : Real) (S : OAI.NumberTheory.EffectiveVojta.Jacobian.SeedData A D κ H c) ↦ @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 60) ec27162_7006_1_825 (ec27162_7006_1_175 K) (ec27162_7006_1_2048 A D κ H c B K S)

omit g in
@[reducible] noncomputable def ec27162_7006_1_2055 :
    (A D κ H c : Real) → Real → Real → OAI.NumberTheory.EffectiveVojta.Jacobian.SeedData A D κ H c → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 1051716) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 1051716) ec27162_7006_1_851) :=
  fun (A D κ H c B K : Real) (S : OAI.NumberTheory.EffectiveVojta.Jacobian.SeedData A D κ H c) ↦ @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 1051716) ec27162_7006_1_851 (ec27162_7006_1_151 H) (ec27162_7006_1_2051 A D κ H c B K S)

omit g in
@[reducible] noncomputable def ec27162_7006_1_2057 :
    (A D κ H c : Real) → Real → Real → OAI.NumberTheory.EffectiveVojta.Jacobian.SeedData A D κ H c → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 1102916) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 1102916) ec27162_7006_1_860) :=
  fun (A D κ H c B K : Real) (S : OAI.NumberTheory.EffectiveVojta.Jacobian.SeedData A D κ H c) ↦ @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 1102916) ec27162_7006_1_860 (ec27162_7006_1_1017 B K) (ec27162_7006_1_2044 A D κ H c B K S)

omit g in
@[reducible] noncomputable def ec27162_7006_1_2058 :
    (A D κ H c : Real) → Real → Real → OAI.NumberTheory.EffectiveVojta.Jacobian.SeedData A D κ H c → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 60) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 60) ec27162_7006_1_864) :=
  fun (A D κ H c B K : Real) (S : OAI.NumberTheory.EffectiveVojta.Jacobian.SeedData A D κ H c) ↦ @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 60) ec27162_7006_1_864 (ec27162_7006_1_47 K) (ec27162_7006_1_2052 A D κ H c B K S)

omit g in
@[reducible] noncomputable def ec27162_7006_1_2060 :
    (A D κ H c : Real) → Real → Real → OAI.NumberTheory.EffectiveVojta.Jacobian.SeedData A D κ H c → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 1102916) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 1102916) ec27162_7006_1_881) :=
  fun (A D κ H c B K : Real) (S : OAI.NumberTheory.EffectiveVojta.Jacobian.SeedData A D κ H c) ↦ @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 1102916) ec27162_7006_1_881 (ec27162_7006_1_151 H) (ec27162_7006_1_2057 A D κ H c B K S)

omit g in
@[reducible] noncomputable def ec27162_7006_1_2064 :
    (A D κ H c : Real) → Real → Real → OAI.NumberTheory.EffectiveVojta.Jacobian.SeedData A D κ H c → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env :=
  fun (A D κ H c B K : Real) (S : OAI.NumberTheory.EffectiveVojta.Jacobian.SeedData A D κ H c) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 60) ec27162_7006_1_887 (ec27162_7006_1_2058 A D κ H c B K S)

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

@[reducible] noncomputable def ec74239_1547_1_244 :
    OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 1382920) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 1382920) ec74239_1547_1_21) :=
  @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 1382920) ec74239_1547_1_21 ec74239_1547_1_31 ec74239_1547_1_149

end OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport
end
end
end


