-- Prove2me | Definitions.hex_8c.hex_6a.Def_OAIQ844VE224
-- name    : OAIQ844VE224
-- status  : Definition
-- author  : @dbenbenn
-- created : 2026-12-16T18:47:04.740816+00:00
-- url     : https://prove2.me/theorems/8c6a8015-55bc-5861-85ac-08e554d338cf
-- title:
--   Definitions bundle OAIQ844VE224 of the split of OpenAI, Vojta's conjecture and strong Bombieri-Lang
-- statement:
--   A definitions bundle of the split of OpenAI's proof of `OAI.NumberTheory.EffectiveVojta.Solvers.solve_correct`, `OAI.NumberTheory.EffectiveVojta.Solvers.prescribed_correct` and `OAI.NumberTheory.EffectiveVojta.Solvers.coverage`, carved from OpenAI's openai/math development (OpenAI, *Vojta's conjecture and strong Bombieri-Lang*, OpenAI Math Release, December 11, 2026, result family 383, [github.com/openai/math](https://github.com/openai/math) at commit 0a7d702, Apache License 2.0) and ported to Lean 4.33.1 and Mathlib 0df444a. The declarations and their proofs are OpenAI's.
--
--   **Contents.** It holds 364 declarations of OpenAI's Lean: 315 definitions and 49 theorems. The definitions and types are `OAI.NumberTheory.EffectiveVojta.Jacobian.Gluing.Augmented.ec73929_3569_1_102`, `OAI.NumberTheory.EffectiveVojta.Jacobian.Gluing.Augmented.ec73929_3569_1_103`, `OAI.NumberTheory.EffectiveVojta.Jacobian.Gluing.Augmented.ec73929_3569_1_109`, `OAI.NumberTheory.EffectiveVojta.Jacobian.Gluing.Augmented.ec73929_3569_1_120`, `OAI.NumberTheory.EffectiveVojta.Jacobian.Gluing.Augmented.ec73929_3569_1_123`, `OAI.NumberTheory.EffectiveVojta.Jacobian.Gluing.Augmented.ec73929_3569_1_128`, `OAI.NumberTheory.EffectiveVojta.Jacobian.Gluing.Augmented.ec73929_3569_1_135`, `OAI.NumberTheory.EffectiveVojta.Jacobian.Gluing.Augmented.ec73929_3569_1_161`, `OAI.NumberTheory.EffectiveVojta.Jacobian.Gluing.Augmented.ec73929_3569_1_164`, `OAI.NumberTheory.EffectiveVojta.Jacobian.Gluing.Augmented.ec73929_3569_1_192`, `OAI.NumberTheory.EffectiveVojta.Jacobian.Gluing.Augmented.ec73929_3569_1_35`, `OAI.NumberTheory.EffectiveVojta.Jacobian.Gluing.Augmented.ec73929_3569_1_37`, `OAI.NumberTheory.EffectiveVojta.Jacobian.Gluing.Augmented.ec73929_3569_1_39`, `OAI.NumberTheory.EffectiveVojta.Jacobian.Gluing.Augmented.ec73929_3569_1_41`, `OAI.NumberTheory.EffectiveVojta.Jacobian.Gluing.Augmented.ec73929_3569_1_45`, `OAI.NumberTheory.EffectiveVojta.Jacobian.Gluing.Augmented.ec73929_3569_1_50`, `OAI.NumberTheory.EffectiveVojta.Jacobian.Gluing.Augmented.ec73929_3569_1_51`, `OAI.NumberTheory.EffectiveVojta.Jacobian.Gluing.Augmented.ec73929_3569_1_52`, `OAI.NumberTheory.EffectiveVojta.Jacobian.Gluing.Augmented.ec73929_3569_1_53`, `OAI.NumberTheory.EffectiveVojta.Jacobian.Gluing.Augmented.ec73929_3569_1_55`, `OAI.NumberTheory.EffectiveVojta.Jacobian.Gluing.Augmented.ec73929_3569_1_58`, `OAI.NumberTheory.EffectiveVojta.Jacobian.Gluing.Augmented.ec73929_3569_1_60`, `OAI.NumberTheory.EffectiveVojta.Jacobian.Gluing.Augmented.ec73929_3569_1_61`, `OAI.NumberTheory.EffectiveVojta.Jacobian.Gluing.Augmented.ec73929_3569_1_62`, `OAI.NumberTheory.EffectiveVojta.Jacobian.Gluing.Augmented.ec73929_3569_1_64`, `OAI.NumberTheory.EffectiveVojta.Jacobian.Gluing.Augmented.ec73929_3569_1_65`, `OAI.NumberTheory.EffectiveVojta.Jacobian.Gluing.Augmented.ec73929_3569_1_67`, `OAI.NumberTheory.EffectiveVojta.Jacobian.Gluing.Augmented.ec73929_3569_1_73`, `OAI.NumberTheory.EffectiveVojta.Jacobian.Gluing.Augmented.ec73929_3569_1_74`, `OAI.NumberTheory.EffectiveVojta.Jacobian.Gluing.Augmented.ec73929_3569_1_75`, `OAI.NumberTheory.EffectiveVojta.Jacobian.Gluing.Augmented.ec73929_3569_1_82`, `OAI.NumberTheory.EffectiveVojta.Jacobian.Gluing.Augmented.ec73929_3569_1_83`, `OAI.NumberTheory.EffectiveVojta.Jacobian.Gluing.Augmented.ec73929_3569_1_84`, `OAI.NumberTheory.EffectiveVojta.Jacobian.Gluing.Augmented.ec73929_3569_1_85`, `OAI.NumberTheory.EffectiveVojta.Jacobian.Gluing.Augmented.ec73929_3569_1_87`, `OAI.NumberTheory.EffectiveVojta.Jacobian.Gluing.Augmented.ec73929_3569_1_88`, `OAI.NumberTheory.EffectiveVojta.Jacobian.Gluing.Augmented.ec73929_3569_1_89`, `OAI.NumberTheory.EffectiveVojta.Jacobian.Gluing.Augmented.ec73929_3569_1_90`, `OAI.NumberTheory.EffectiveVojta.Jacobian.Gluing.Augmented.ec73929_3569_1_91`, `OAI.NumberTheory.EffectiveVojta.Jacobian.Gluing.Augmented.ec73929_3569_1_96` and 275 more.
--
--   **Sources.** They come from these modules of lean/OAI/NumberTheory, in whole or in part: [`EffectiveVojta_Jacobian_GluingCorrection`](https://github.com/openai/math/blob/0a7d702ba75db81ba09de7600adeefcd637588c1/lean/OAI/NumberTheory/EffectiveVojta/Jacobian/GluingCorrection.lean), [`EffectiveVojta_Jacobian_ShortRows`](https://github.com/openai/math/blob/0a7d702ba75db81ba09de7600adeefcd637588c1/lean/OAI/NumberTheory/EffectiveVojta/Jacobian/ShortRows.lean), [`EffectiveVojta_Obstruction_TaylorProbes`](https://github.com/openai/math/blob/0a7d702ba75db81ba09de7600adeefcd637588c1/lean/OAI/NumberTheory/EffectiveVojta/Obstruction/TaylorProbes.lean), [`EffectiveVojta_Obstruction_TransportParameters`](https://github.com/openai/math/blob/0a7d702ba75db81ba09de7600adeefcd637588c1/lean/OAI/NumberTheory/EffectiveVojta/Obstruction/TransportParameters.lean).
--
--   **Imports.** It imports the bundles `OAIQ844VE208`, `OAIQ844VE210`, `OAIQ844VE211` and `OAIQ844VE212` of this split.
--
--   **Imported by** (directly, in this split): the bundles `OAIQ844VE236`, `OAIQ844VE237`, `OAIQ844VE238`, `OAIQ844VE239` and `OAIQ844VE240`.
-- source:
--   OpenAI, Vojta's conjecture and strong Bombieri-Lang, OpenAI Math Release, December 11, 2026, https://github.com/openai/math (result family 383; paper: https://github.com/openai/math/blob/0a7d702ba75db81ba09de7600adeefcd637588c1/preprints/Vojtas-conjecture-and-strong-Bombieri-Lang-December-11-2026/paper.pdf; Apache License 2.0); definitions carved from lean/OAI/NumberTheory at commit 0a7d702

import Lean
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
import Mathlib.Algebra.Order.AbsoluteValue.Basic
import Mathlib.Algebra.Order.Archimedean.Real.Basic
import Mathlib.Algebra.Order.BigOperators.Expect
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Algebra.Order.BigOperators.Ring.Finset
import Mathlib.Algebra.Order.Ring.IsNonarchimedean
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
import Mathlib.Analysis.Normed.Field.Instances
import Mathlib.Analysis.Normed.Field.WithAbs
import Mathlib.Analysis.Normed.Module.Completion
import Mathlib.Analysis.Normed.Ring.Basic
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
import Mathlib.Data.Matrix.Basic
import Mathlib.Data.Matrix.ColumnRowPartitioned
import Mathlib.Data.Matrix.Mul
import Mathlib.Data.Nat.Choose.Basic
import Mathlib.Data.Nat.Choose.Bounds
import Mathlib.Data.Nat.Squarefree
import Mathlib.Data.Real.Basic
import Mathlib.Data.Sym.Card
import Mathlib.Data.ZMod.Basic
import Mathlib.FieldTheory.Perfect
import Mathlib.Geometry.Manifold.IsManifold.Basic
import Mathlib.GroupTheory.FreeGroup.Basic
import Mathlib.LinearAlgebra.Basis.VectorSpace
import Mathlib.LinearAlgebra.Determinant
import Mathlib.LinearAlgebra.Dimension.Finrank
import Mathlib.LinearAlgebra.Dual.Lemmas
import Mathlib.LinearAlgebra.FiniteDimensional.Basic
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
import Mathlib.RingTheory.Nilpotent.Basic
import Mathlib.RingTheory.RamificationInertia.Inertia
import Mathlib.RingTheory.RamificationInertia.Ramification
import Mathlib.RingTheory.Valuation.Integral
import Mathlib.RingTheory.WittVector.Identities
import Mathlib.RingTheory.WittVector.Teichmuller
import Mathlib.RingTheory.WittVector.Truncated
import Mathlib.Tactic.DeriveFintype
import Mathlib.Tactic.GCongr
import Mathlib.Topology.Algebra.Group.Units
import Mathlib.Topology.Algebra.LinearMapCompletion
import Definitions.hex_43.hex_22.Def_OAIQ844VE208
import Definitions.hex_77.hex_a1.Def_OAIQ844VE210
import Definitions.hex_aa.hex_5d.Def_OAIQ844VE211
import Definitions.hex_e6.hex_55.Def_OAIQ844VE212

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
@[reducible] noncomputable def ec73929_3569_1_35 :
    Nat → Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.pos ec73929_3569_1_22

omit hf g [Fact p.Prime] in
@[reducible] noncomputable def ec73929_3569_1_37 :
    Nat → Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.pos ec73929_3569_1_26

omit hf g [Fact p.Prime] in
@[reducible] noncomputable def ec73929_3569_1_39 :
    Nat → Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.neg ec73929_3569_1_22

omit hf g [Fact p.Prime] in
@[reducible] noncomputable def ec73929_3569_1_41 :
    Nat → Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.neg ec73929_3569_1_26

omit hf g [Fact p.Prime] in
@[reducible] noncomputable def ec73929_3569_1_45 :
    Nat :=
  ec73929_3569_1_41 (nat_lit 1)

omit hf g [Fact p.Prime] in
@[reducible] noncomputable def ec73929_3569_1_50 :
    Nat :=
  ec73929_3569_1_35 (nat_lit 1)

omit hf g [Fact p.Prime] in
@[reducible] noncomputable def ec73929_3569_1_51 :
    Nat :=
  ec73929_3569_1_37 (nat_lit 1)

omit hf g [Fact p.Prime] in
@[reducible] noncomputable def ec73929_3569_1_52 :
    Real → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 12) ec73929_3569_1_22 → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 12) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 12) ec73929_3569_1_22) :=
  @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 12) ec73929_3569_1_22

omit hf g [Fact p.Prime] in
@[reducible] noncomputable def ec73929_3569_1_53 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 12) ec73929_3569_1_22

omit hf g [Fact p.Prime] in
@[reducible] noncomputable def ec73929_3569_1_55 :
    Nat → Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.pos ec73929_3569_1_53

omit hf g [Fact p.Prime] in
@[reducible] noncomputable def ec73929_3569_1_58 :
    Nat → Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.neg ec73929_3569_1_53

omit hf g [Fact p.Prime] in
@[reducible] noncomputable def ec73929_3569_1_60 :
    Nat :=
  Nat.mul (nat_lit 10000000000) ec73929_3569_1_45

omit hf g [Fact p.Prime] in
@[reducible] noncomputable def ec73929_3569_1_61 :
    Nat :=
  Nat.mul (nat_lit 2) ec73929_3569_1_50

omit hf g [Fact p.Prime] in
@[reducible] noncomputable def ec73929_3569_1_62 :
    Nat :=
  ec73929_3569_1_58 (nat_lit 1)

omit hf g [Fact p.Prime] in
theorem ec73929_3569_1_63 :
    ∀ (s : OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 12) ec73929_3569_1_53) (d : Nat) (x : Real) (t : OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 12) d), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 12) ec73929_3569_1_53 s (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 12) d) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 12) d x t) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 12) ec73929_3569_1_53 s) x (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.pos ec73929_3569_1_53 d) :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.atomP (nat_lit 12) ec73929_3569_1_53

omit hf g [Fact p.Prime] in
@[reducible] noncomputable def ec73929_3569_1_64 :
    Nat :=
  ec73929_3569_1_39 ec73929_3569_1_1

omit hf g [Fact p.Prime] in
@[reducible] noncomputable def ec73929_3569_1_65 :
    Nat :=
  ec73929_3569_1_35 ec73929_3569_1_1

omit hf g [Fact p.Prime] in
@[reducible] noncomputable def ec73929_3569_1_67 :
    Nat :=
  Nat.add (nat_lit 0) ec73929_3569_1_51

omit hf g [Fact p.Prime] in
theorem ec73929_3569_1_70 :
    ∀ (s : OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 12) ec73929_3569_1_53) (d : Nat) (x : Real) (t : OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 12) d), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 12) ec73929_3569_1_53 s (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 12) d) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 12) d x t) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 12) ec73929_3569_1_53 s) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg x) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.neg ec73929_3569_1_53 d) :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.atomM (nat_lit 12) ec73929_3569_1_53

omit hf g [Fact p.Prime] in
@[reducible] noncomputable def ec73929_3569_1_73 :
    Nat :=
  ec73929_3569_1_55 (nat_lit 1)

omit hf g [Fact p.Prime] in
@[reducible] noncomputable def ec73929_3569_1_74 :
    Nat :=
  ec73929_3569_1_37 ec73929_3569_1_2

omit hf g [Fact p.Prime] in
@[reducible] noncomputable def ec73929_3569_1_75 :
    OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 12) ec73929_3569_1_53 → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 12) ec73929_3569_1_53

omit hf g [Fact p.Prime] in
theorem ec73929_3569_1_76 :
    ∀ (s : OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 12) ec73929_3569_1_53) (d : Nat) (x : Real) (t : OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 12) d), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 12) ec73929_3569_1_53 s (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 12) d) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 12) d x t) → @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 12) ec73929_3569_1_53 s d t :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.tail (nat_lit 12) ec73929_3569_1_53

omit hf g [Fact p.Prime] in
theorem ec73929_3569_1_77 :
    ∀ (s : OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 12) ec73929_3569_1_53), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 12) ec73929_3569_1_53 s ec73929_3569_1_53 s :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.full (nat_lit 12) ec73929_3569_1_53

omit hf g [Fact p.Prime] in
@[reducible] noncomputable def ec73929_3569_1_82 :
    Nat :=
  ec73929_3569_1_55 ec73929_3569_1_1

omit hf g [Fact p.Prime] in
@[reducible] noncomputable def ec73929_3569_1_83 :
    OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 40000000004) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 40000000004) (nat_lit 1)) :=
  @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 40000000004) (nat_lit 1) ec73929_3569_1_38 (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.nil (nat_lit 40000000004))

omit hf g [Fact p.Prime] in
@[reducible] noncomputable def ec73929_3569_1_84 :
    Nat :=
  Nat.add ec73929_3569_1_73 (nat_lit 0)

omit hf g [Fact p.Prime] in
@[reducible] noncomputable def ec73929_3569_1_85 :
    Nat :=
  Nat.add (nat_lit 0) ec73929_3569_1_65

omit hf g [Fact p.Prime] in
@[reducible] noncomputable def ec73929_3569_1_87 :
    OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 12) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 12) (nat_lit 1)) :=
  ec73929_3569_1_0 ec73929_3569_1_38 (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.nil (nat_lit 12))

omit hf g [Fact p.Prime] in
@[reducible] noncomputable def ec73929_3569_1_88 :
    Nat :=
  ec73929_3569_1_58 ec73929_3569_1_1

omit hf g [Fact p.Prime] in
@[reducible] noncomputable def ec73929_3569_1_89 :
    OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 49360) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 49360) (nat_lit 1)) :=
  @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 49360) (nat_lit 1) ec73929_3569_1_38 (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.nil (nat_lit 49360))

omit hf g [Fact p.Prime] in
@[reducible] noncomputable def ec73929_3569_1_90 :
    OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 4) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 4) (nat_lit 1)) :=
  @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 4) (nat_lit 1) ec73929_3569_1_38 (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.nil (nat_lit 4))

omit hf g [Fact p.Prime] in
@[reducible] noncomputable def ec73929_3569_1_91 :
    Nat :=
  Nat.add (nat_lit 0) ec73929_3569_1_73

omit hf g [Fact p.Prime] in
@[reducible] noncomputable def ec73929_3569_1_96 :
    Nat :=
  Nat.mul (Nat.succ (nat_lit 9999999999)) ec73929_3569_1_67

omit hf g [Fact p.Prime] in
@[reducible] noncomputable def ec73929_3569_1_99 :
    Nat :=
  ec73929_3569_1_55 ec73929_3569_1_22

omit hf g [Fact p.Prime] in
@[reducible] noncomputable def ec73929_3569_1_102 :
    Nat :=
  ec73929_3569_1_58 ec73929_3569_1_22

omit hf g [Fact p.Prime] in
@[reducible] noncomputable def ec73929_3569_1_103 :
    Nat :=
  Nat.add (nat_lit 0) ec73929_3569_1_82

omit hf g [Fact p.Prime] in
theorem ec73929_3569_1_106 :
    ∀ (B K H : Real) (a : OAI.NumberTheory.EffectiveVojta.Jacobian.Gluing.Augmented B K H), @Eq.{1} Real (@HSub.hSub.{0, 0, 0} Real Real Real (@instHSub.{0} Real Real.instSub) (ec73929_3569_1_59 B K H a) ec73929_3569_1_38) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.add (ec73929_3569_1_59 B K H a) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg ec73929_3569_1_38)) :=
  fun (B K H : Real) (a : OAI.NumberTheory.EffectiveVojta.Jacobian.Gluing.Augmented B K H) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Rules.sub_rule (ec73929_3569_1_59 B K H a) ec73929_3569_1_38

omit hf g [Fact p.Prime] in
@[reducible] noncomputable def ec73929_3569_1_109 :
    OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 4) ec73929_3569_1_12 ec73929_3569_1_90

omit hf g [Fact p.Prime] in
theorem ec73929_3569_1_112 :
    @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 4) ec73929_3569_1_12 ec73929_3569_1_90 ec73929_3569_1_12 ec73929_3569_1_90 :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.full (nat_lit 4) ec73929_3569_1_12 ec73929_3569_1_90

omit hf g [Fact p.Prime] in
theorem ec73929_3569_1_113 :
    OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word ec73929_3569_1_109 (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.zero) (@OfNat.ofNat.{0} Nat (nat_lit 0) (instOfNatNat (nat_lit 0))) :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.zeroM ec73929_3569_1_109

omit hf g [Fact p.Prime] in
@[reducible] noncomputable def ec73929_3569_1_120 :
    Nat :=
  Nat.add ec73929_3569_1_60 ec73929_3569_1_74

omit hf g [Fact p.Prime] in
@[reducible] noncomputable def ec73929_3569_1_123 :
    Nat :=
  Nat.add ec73929_3569_1_64 ec73929_3569_1_61

omit hf g [Fact p.Prime] in
@[reducible] noncomputable def ec73929_3569_1_128 :
    Nat :=
  Nat.add ec73929_3569_1_82 ec73929_3569_1_62

omit hf g [Fact p.Prime] in
@[reducible] noncomputable def ec73929_3569_1_135 :
    Nat :=
  Nat.add ec73929_3569_1_99 ec73929_3569_1_62

omit hf g [Fact p.Prime] in
@[reducible] noncomputable def ec73929_3569_1_161 :
    Nat :=
  Nat.add ec73929_3569_1_102 ec73929_3569_1_128

omit hf g [Fact p.Prime] in
@[reducible] noncomputable def ec73929_3569_1_164 :
    Nat :=
  Nat.add ec73929_3569_1_88 ec73929_3569_1_135

omit hf g [Fact p.Prime] in
@[reducible] noncomputable def ec73929_3569_1_192 :
    Nat :=
  Nat.add ec73929_3569_1_103 ec73929_3569_1_164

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
@[reducible] noncomputable def ec27162_7006_1_482 :
    Nat :=
  ec27162_7006_1_387 (nat_lit 1)

omit g in
@[reducible] noncomputable def ec27162_7006_1_523 :
    Nat :=
  ec27162_7006_1_397 ec27162_7006_1_34

omit g in
@[reducible] noncomputable def ec27162_7006_1_538 :
    Nat :=
  Nat.mul (nat_lit 5865) ec27162_7006_1_482

omit g in
@[reducible] noncomputable def ec27162_7006_1_553 :
    Nat :=
  ec27162_7006_1_399 ec27162_7006_1_44

omit g in
@[reducible] noncomputable def ec27162_7006_1_556 :
    Nat :=
  ec27162_7006_1_392 ec27162_7006_1_11

omit g in
@[reducible] noncomputable def ec27162_7006_1_560 :
    Nat :=
  Nat.add (nat_lit 0) ec27162_7006_1_466

omit g in
@[reducible] noncomputable def ec27162_7006_1_610 :
    Nat :=
  ec27162_7006_1_387 ec27162_7006_1_133

omit g in
@[reducible] noncomputable def ec27162_7006_1_612 :
    Nat :=
  Nat.mul (nat_lit 69) ec27162_7006_1_579

omit g in
@[reducible] noncomputable def ec27162_7006_1_619 :
    Nat :=
  Nat.mul (nat_lit 256) ec27162_7006_1_523

omit g in
@[reducible] noncomputable def ec27162_7006_1_627 :
    Nat :=
  ec27162_7006_1_392 ec27162_7006_1_120

omit g in
@[reducible] noncomputable def ec27162_7006_1_647 :
    Nat :=
  Nat.mul (Nat.succ (nat_lit 1305)) ec27162_7006_1_560

omit g in
@[reducible] noncomputable def ec27162_7006_1_652 :
    Nat :=
  ec27162_7006_1_392 ec27162_7006_1_207

omit g in
@[reducible] noncomputable def ec27162_7006_1_656 :
    Nat :=
  ec27162_7006_1_641 (nat_lit 1)

omit g in
@[reducible] noncomputable def ec27162_7006_1_657 :
    Nat :=
  ec27162_7006_1_398 ec27162_7006_1_249

omit g in
@[reducible] noncomputable def ec27162_7006_1_660 :
    Nat :=
  Nat.mul (nat_lit 100) ec27162_7006_1_608

omit g in
@[reducible] noncomputable def ec27162_7006_1_667 :
    Nat :=
  Nat.mul (nat_lit 32) ec27162_7006_1_627

omit g in
@[reducible] noncomputable def ec27162_7006_1_690 :
    Nat :=
  Nat.add (nat_lit 0) ec27162_7006_1_656

omit g in
@[reducible] noncomputable def ec27162_7006_1_698 :
    Nat :=
  Nat.mul (nat_lit 70) ec27162_7006_1_656

omit g in
@[reducible] noncomputable def ec27162_7006_1_701 :
    Nat :=
  ec27162_7006_1_643 ec27162_7006_1_20

omit g in
@[reducible] noncomputable def ec27162_7006_1_712 :
    Nat :=
  Nat.mul (nat_lit 256) ec27162_7006_1_652

omit g in
@[reducible] noncomputable def ec27162_7006_1_742 :
    Nat :=
  Nat.mul (nat_lit 100) ec27162_7006_1_701

omit g in
@[reducible] noncomputable def ec27162_7006_1_745 :
    Nat :=
  ec27162_7006_1_643 ec27162_7006_1_134

omit g in
@[reducible] noncomputable def ec27162_7006_1_758 :
    Nat :=
  Nat.mul (Nat.succ (nat_lit 29)) ec27162_7006_1_690

omit g in
@[reducible] noncomputable def ec27162_7006_1_776 :
    Nat :=
  ec27162_7006_1_643 ec27162_7006_1_237

omit g in
@[reducible] noncomputable def ec27162_7006_1_852 :
    Nat :=
  Nat.add ec27162_7006_1_538 ec27162_7006_1_619

omit g in
@[reducible] noncomputable def ec27162_7006_1_862 :
    Nat :=
  ec27162_7006_1_643 ec27162_7006_1_526

omit g in
@[reducible] noncomputable def ec27162_7006_1_865 :
    Nat :=
  ec27162_7006_1_641 ec27162_7006_1_526

omit g in
@[reducible] noncomputable def ec27162_7006_1_907 :
    Nat :=
  ec27162_7006_1_58 ec27162_7006_1_852

omit g in
@[reducible] noncomputable def ec27162_7006_1_923 :
    Nat :=
  Nat.add ec27162_7006_1_612 ec27162_7006_1_660

omit g in
@[reducible] noncomputable def ec27162_7006_1_949 :
    Nat :=
  ec27162_7006_1_45 ec27162_7006_1_923

omit g in
@[reducible] noncomputable def ec27162_7006_1_1006 :
    Nat → Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.neg ec27162_7006_1_984

omit g in
@[reducible] noncomputable def ec27162_7006_1_1019 :
    Nat → Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.pos ec27162_7006_1_984

omit g in
@[reducible] noncomputable def ec27162_7006_1_1034 :
    Nat :=
  Nat.add ec27162_7006_1_742 ec27162_7006_1_698

omit g in
@[reducible] noncomputable def ec27162_7006_1_1036 :
    Nat :=
  ec27162_7006_1_1019 (nat_lit 1)

omit g in
@[reducible] noncomputable def ec27162_7006_1_1041 :
    Nat :=
  ec27162_7006_1_1006 (nat_lit 1)

omit g in
@[reducible] noncomputable def ec27162_7006_1_1052 :
    Nat :=
  ec27162_7006_1_1019 ec27162_7006_1_46

omit g in
@[reducible] noncomputable def ec27162_7006_1_1055 :
    Nat :=
  Nat.mul (nat_lit 69) ec27162_7006_1_1041

omit g in
@[reducible] noncomputable def ec27162_7006_1_1056 :
    Nat :=
  Nat.add (nat_lit 0) ec27162_7006_1_1036

omit g in
@[reducible] noncomputable def ec27162_7006_1_1061 :
    Nat :=
  ec27162_7006_1_1006 ec27162_7006_1_46

omit g in
@[reducible] noncomputable def ec27162_7006_1_1070 :
    Nat :=
  Nat.add ec27162_7006_1_1061 (nat_lit 0)

omit g in
@[reducible] noncomputable def ec27162_7006_1_1071 :
    Nat :=
  ec27162_7006_1_1019 ec27162_7006_1_141

omit g in
@[reducible] noncomputable def ec27162_7006_1_1084 :
    Nat :=
  ec27162_7006_1_1006 ec27162_7006_1_141

omit g in
@[reducible] noncomputable def ec27162_7006_1_1090 :
    Nat :=
  ec27162_7006_1_12 ec27162_7006_1_1056

omit g in
@[reducible] noncomputable def ec27162_7006_1_1098 :
    Nat :=
  ec27162_7006_1_1006 ec27162_7006_1_234

omit g in
@[reducible] noncomputable def ec27162_7006_1_1102 :
    Nat :=
  ec27162_7006_1_1019 ec27162_7006_1_234

omit g in
@[reducible] noncomputable def ec27162_7006_1_1114 :
    Nat :=
  ec27162_7006_1_45 ec27162_7006_1_1070

omit g in
@[reducible] noncomputable def ec27162_7006_1_1132 :
    Nat :=
  Nat.mul (nat_lit 594) ec27162_7006_1_1098

omit g in
@[reducible] noncomputable def ec27162_7006_1_1137 :
    Nat :=
  ec27162_7006_1_1019 ec27162_7006_1_336

omit g in
@[reducible] noncomputable def ec27162_7006_1_1138 :
    Nat :=
  ec27162_7006_1_1006 ec27162_7006_1_336

omit g in
@[reducible] noncomputable def ec27162_7006_1_1142 :
    Nat :=
  Nat.mul (nat_lit 1) ec27162_7006_1_1102

omit g in
@[reducible] noncomputable def ec27162_7006_1_1143 :
    Nat :=
  Nat.mul (nat_lit 100) ec27162_7006_1_1102

omit g in
@[reducible] noncomputable def ec27162_7006_1_1155 :
    Nat :=
  ec27162_7006_1_1019 ec27162_7006_1_433

omit g in
@[reducible] noncomputable def ec27162_7006_1_1157 :
    Nat :=
  Nat.mul (nat_lit 256) ec27162_7006_1_1137

omit g in
@[reducible] noncomputable def ec27162_7006_1_1159 :
    Nat :=
  ec27162_7006_1_1006 ec27162_7006_1_433

omit g in
@[reducible] noncomputable def ec27162_7006_1_1176 :
    Nat :=
  ec27162_7006_1_1019 ec27162_7006_1_531

omit g in
@[reducible] noncomputable def ec27162_7006_1_1179 :
    Nat :=
  ec27162_7006_1_1006 ec27162_7006_1_531

omit g in
@[reducible] noncomputable def ec27162_7006_1_1189 :
    Nat :=
  Nat.add ec27162_7006_1_776 ec27162_7006_1_865

omit g in
@[reducible] noncomputable def ec27162_7006_1_1205 :
    Nat :=
  ec27162_7006_1_1019 ec27162_7006_1_618

omit g in
@[reducible] noncomputable def ec27162_7006_1_1209 :
    Nat :=
  ec27162_7006_1_1006 ec27162_7006_1_618

omit g in
@[reducible] noncomputable def ec27162_7006_1_1226 :
    Nat :=
  ec27162_7006_1_9 ec27162_7006_1_1189

omit g in
theorem ec27162_7006_1_1258 :
    ∀ (d : Nat) (x : Real) (t : OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 50700) d), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 50700) ec27162_7006_1_246 ec27162_7006_1_1126 (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 50700) d) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 50700) d x t) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 50700) ec27162_7006_1_246 ec27162_7006_1_1126) x (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.pos ec27162_7006_1_246 d) :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.atomP (nat_lit 50700) ec27162_7006_1_246 ec27162_7006_1_1126

omit g in
theorem ec27162_7006_1_1260 :
    ∀ (d : Nat) (x : Real) (t : OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 1076) d), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 1076) ec27162_7006_1_197 ec27162_7006_1_1116 (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 1076) d) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 1076) d x t) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 1076) ec27162_7006_1_197 ec27162_7006_1_1116) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg x) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.neg ec27162_7006_1_197 d) :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.atomM (nat_lit 1076) ec27162_7006_1_197 ec27162_7006_1_1116

omit g in
@[reducible] noncomputable def ec27162_7006_1_1264 :
    Nat :=
  ec27162_7006_1_1019 ec27162_7006_1_658

omit g in
theorem ec27162_7006_1_1268 :
    ∀ (d : Nat) (x : Real) (t : OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 1076) d), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 1076) ec27162_7006_1_197 ec27162_7006_1_1116 (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 1076) d) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 1076) d x t) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 1076) ec27162_7006_1_197 ec27162_7006_1_1116) x (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.pos ec27162_7006_1_197 d) :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.atomP (nat_lit 1076) ec27162_7006_1_197 ec27162_7006_1_1116

omit g in
theorem ec27162_7006_1_1272 :
    ∀ (d : Nat) (x : Real) (t : OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 50700) d), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 50700) ec27162_7006_1_246 ec27162_7006_1_1126 (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 50700) d) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 50700) d x t) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 50700) ec27162_7006_1_246 ec27162_7006_1_1126) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg x) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.neg ec27162_7006_1_246 d) :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.atomM (nat_lit 50700) ec27162_7006_1_246 ec27162_7006_1_1126

omit g in
theorem ec27162_7006_1_1276 :
    ∀ (k : Nat) (s : Bool) (n : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass ec27162_7006_1_1261 k s → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass ec27162_7006_1_1261 (Nat.mul (Nat.succ n) k) s :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.mul ec27162_7006_1_1261

omit g in
theorem ec27162_7006_1_1278 :
    ∀ (x : Real) (k n : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word ec27162_7006_1_1261 (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg x) k → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word ec27162_7006_1_1261 (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale n x)) (Nat.mul n k) :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.scaleM ec27162_7006_1_1261

omit g in
theorem ec27162_7006_1_1279 :
    ∀ (x : Real) (k n : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word ec27162_7006_1_1256 x k → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word ec27162_7006_1_1256 (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale n x) (Nat.mul n k) :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.scaleP ec27162_7006_1_1256

omit g in
theorem ec27162_7006_1_1282 :
    ∀ (k : Nat) (s : Bool) (n : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass ec27162_7006_1_1256 k s → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass ec27162_7006_1_1256 (Nat.mul (Nat.succ n) k) s :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.mul ec27162_7006_1_1256

omit g in
theorem ec27162_7006_1_1284 :
    ∀ (x : Real) (k n : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word ec27162_7006_1_1261 x k → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word ec27162_7006_1_1261 (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale n x) (Nat.mul n k) :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.scaleP ec27162_7006_1_1261

omit g in
theorem ec27162_7006_1_1285 :
    ∀ (x : Real) (k n : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word ec27162_7006_1_1256 (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg x) k → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word ec27162_7006_1_1256 (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale n x)) (Nat.mul n k) :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.scaleM ec27162_7006_1_1256

omit g in
@[reducible] noncomputable def ec27162_7006_1_1299 :
    Nat :=
  ec27162_7006_1_1019 ec27162_7006_1_700

omit g in
@[reducible] noncomputable def ec27162_7006_1_1301 :
    Nat :=
  ec27162_7006_1_1006 ec27162_7006_1_700

omit g in
theorem ec27162_7006_1_1305 :
    ∀ (B K : Real) (d : Nat) (x : Real) (t : OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 26532) d), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 26532) ec27162_7006_1_323 (ec27162_7006_1_1134 B K) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 26532) d) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 26532) d x t) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 26532) ec27162_7006_1_323 (ec27162_7006_1_1134 B K)) x (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.pos ec27162_7006_1_323 d) :=
  fun (B K : Real) ↦ ec27162_7006_1_472 (ec27162_7006_1_1134 B K)

omit g in
theorem ec27162_7006_1_1306 :
    ∀ (B K : Real) (d : Nat) (x : Real) (t : OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 26532) d), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 26532) ec27162_7006_1_323 (ec27162_7006_1_1134 B K) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 26532) d) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 26532) d x t) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 26532) ec27162_7006_1_323 (ec27162_7006_1_1134 B K)) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg x) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.neg ec27162_7006_1_323 d) :=
  fun (B K : Real) ↦ ec27162_7006_1_449 (ec27162_7006_1_1134 B K)

omit g in
@[reducible] noncomputable def ec27162_7006_1_1308 :
    Nat :=
  ec27162_7006_1_1006 ec27162_7006_1_752

omit g in
theorem ec27162_7006_1_1309 :
    ∀ (B K : Real) (k l : Nat) (s t : Bool), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec27162_7006_1_1303 B K) k s → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec27162_7006_1_1303 B K) l t → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec27162_7006_1_1303 B K) (Nat.add k l) (Bool.or s t) :=
  fun (B K : Real) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.sum (ec27162_7006_1_1303 B K)

omit g in
@[reducible] noncomputable def ec27162_7006_1_1312 :
    Nat :=
  ec27162_7006_1_1019 ec27162_7006_1_752

omit g in
theorem ec27162_7006_1_1316 :
    ∀ (B K x : Real) (k n : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec27162_7006_1_1303 B K) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg x) k → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec27162_7006_1_1303 B K) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale n x)) (Nat.mul n k) :=
  fun (B K : Real) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.scaleM (ec27162_7006_1_1303 B K)

omit g in
theorem ec27162_7006_1_1318 :
    ∀ (B K x : Real) (k n : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec27162_7006_1_1303 B K) x k → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec27162_7006_1_1303 B K) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale n x) (Nat.mul n k) :=
  fun (B K : Real) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.scaleP (ec27162_7006_1_1303 B K)

omit g in
theorem ec27162_7006_1_1320 :
    ∀ (B K : Real) (k : Nat) (s : Bool) (n : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec27162_7006_1_1303 B K) k s → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec27162_7006_1_1303 B K) (Nat.mul (Nat.succ n) k) s :=
  fun (B K : Real) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.mul (ec27162_7006_1_1303 B K)

omit g in
@[reducible] noncomputable def ec27162_7006_1_1328 :
    Nat :=
  ec27162_7006_1_1019 ec27162_7006_1_768

omit g in
@[reducible] noncomputable def ec27162_7006_1_1329 :
    Nat :=
  ec27162_7006_1_1006 ec27162_7006_1_768

omit g in
@[reducible] noncomputable def ec27162_7006_1_1352 :
    Nat :=
  ec27162_7006_1_1019 ec27162_7006_1_793

omit g in
@[reducible] noncomputable def ec27162_7006_1_1353 :
    Nat :=
  ec27162_7006_1_1006 ec27162_7006_1_793

omit g in
@[reducible] noncomputable def ec27162_7006_1_1358 :
    Nat :=
  ec27162_7006_1_1019 ec27162_7006_1_824

omit g in
@[reducible] noncomputable def ec27162_7006_1_1361 :
    Nat :=
  ec27162_7006_1_1006 ec27162_7006_1_824

omit g in
theorem ec27162_7006_1_1367 :
    ∀ (B K : Real) (d : Nat) (x : Real) (t : OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 6007316) d), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 6007316) ec27162_7006_1_125 (ec27162_7006_1_1324 B K) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 6007316) d) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 6007316) d x t) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 6007316) ec27162_7006_1_125 (ec27162_7006_1_1324 B K)) x (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.pos ec27162_7006_1_125 d) :=
  fun (B K : Real) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.atomP (nat_lit 6007316) ec27162_7006_1_125 (ec27162_7006_1_1324 B K)

omit g in
@[reducible] noncomputable def ec27162_7006_1_1369 :
    Nat :=
  ec27162_7006_1_1019 ec27162_7006_1_851

omit g in
theorem ec27162_7006_1_1370 :
    ∀ (B K : Real) (d : Nat) (x : Real) (t : OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 6007316) d), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 6007316) ec27162_7006_1_125 (ec27162_7006_1_1324 B K) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 6007316) d) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 6007316) d x t) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 6007316) ec27162_7006_1_125 (ec27162_7006_1_1324 B K)) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg x) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.neg ec27162_7006_1_125 d) :=
  fun (B K : Real) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.atomM (nat_lit 6007316) ec27162_7006_1_125 (ec27162_7006_1_1324 B K)

omit g in
@[reducible] noncomputable def ec27162_7006_1_1372 :
    Nat :=
  ec27162_7006_1_1006 ec27162_7006_1_851

omit g in
theorem ec27162_7006_1_1376 :
    ∀ (B K x y : Real) (k l : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec27162_7006_1_1365 B K) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg x) k → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec27162_7006_1_1365 B K) y l → @LT.lt.{0} Real Real.instLT x y → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec27162_7006_1_1365 B K) (Nat.add k l) Bool.true :=
  fun (B K : Real) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.ofLT (ec27162_7006_1_1365 B K)

omit g in
@[reducible] noncomputable def ec27162_7006_1_1380 :
    Nat :=
  ec27162_7006_1_1019 ec27162_7006_1_884

omit g in
@[reducible] noncomputable def ec27162_7006_1_1383 :
    Nat :=
  ec27162_7006_1_1006 ec27162_7006_1_884

omit g in
theorem ec27162_7006_1_1388 :
    ∀ (B : Real), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 25508) ec27162_7006_1_211 (ec27162_7006_1_1345 B) ec27162_7006_1_211 (ec27162_7006_1_1345 B) :=
  fun (B : Real) ↦ ec27162_7006_1_333 (ec27162_7006_1_1345 B)

omit g in
theorem ec27162_7006_1_1389 :
    ∀ (B : Real) (d : Nat) (x : Real) (t : OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 25508) d), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 25508) ec27162_7006_1_211 (ec27162_7006_1_1345 B) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 25508) d) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 25508) d x t) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 25508) ec27162_7006_1_211 (ec27162_7006_1_1345 B)) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg x) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.neg ec27162_7006_1_211 d) :=
  fun (B : Real) ↦ ec27162_7006_1_322 (ec27162_7006_1_1345 B)

omit g in
theorem ec27162_7006_1_1390 :
    ∀ (B : Real) (d : Nat) (x : Real) (t : OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 25508) d), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 25508) ec27162_7006_1_211 (ec27162_7006_1_1345 B) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 25508) d) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 25508) d x t) → @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 25508) ec27162_7006_1_211 (ec27162_7006_1_1345 B) d t :=
  fun (B : Real) ↦ ec27162_7006_1_339 (ec27162_7006_1_1345 B)

omit g in
@[reducible] noncomputable def ec27162_7006_1_1391 :
    Nat :=
  Nat.add ec27162_7006_1_745 ec27162_7006_1_1162

omit g in
theorem ec27162_7006_1_1392 :
    ∀ (B : Real) (d : Nat) (x : Real) (t : OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 25508) d), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 25508) ec27162_7006_1_211 (ec27162_7006_1_1345 B) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 25508) d) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 25508) d x t) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 25508) ec27162_7006_1_211 (ec27162_7006_1_1345 B)) x (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.pos ec27162_7006_1_211 d) :=
  fun (B : Real) ↦ ec27162_7006_1_299 (ec27162_7006_1_1345 B)

omit g in
@[reducible] noncomputable def ec27162_7006_1_1393 :
    Nat :=
  ec27162_7006_1_1019 ec27162_7006_1_911

omit g in
@[reducible] noncomputable def ec27162_7006_1_1397 :
    Nat :=
  ec27162_7006_1_1006 ec27162_7006_1_911

omit g in
theorem ec27162_7006_1_1400 :
    ∀ (d : Nat) (x : Real) (t : OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 25508) d), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 25508) ec27162_7006_1_211 ec27162_7006_1_1348 (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 25508) d) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 25508) d x t) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 25508) ec27162_7006_1_211 ec27162_7006_1_1348) x (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.pos ec27162_7006_1_211 d) :=
  ec27162_7006_1_299 ec27162_7006_1_1348

omit g in
theorem ec27162_7006_1_1404 :
    @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 25508) ec27162_7006_1_211 ec27162_7006_1_1348 ec27162_7006_1_211 ec27162_7006_1_1348 :=
  ec27162_7006_1_333 ec27162_7006_1_1348

omit g in
theorem ec27162_7006_1_1406 :
    ∀ (d : Nat) (x : Real) (t : OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 25508) d), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 25508) ec27162_7006_1_211 ec27162_7006_1_1348 (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 25508) d) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 25508) d x t) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 25508) ec27162_7006_1_211 ec27162_7006_1_1348) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg x) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.neg ec27162_7006_1_211 d) :=
  ec27162_7006_1_322 ec27162_7006_1_1348

omit g in
theorem ec27162_7006_1_1407 :
    ∀ (B x : Real) (k n : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec27162_7006_1_1395 B) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg x) k → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec27162_7006_1_1395 B) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale n x)) (Nat.mul n k) :=
  fun (B : Real) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.scaleM (ec27162_7006_1_1395 B)

omit g in
theorem ec27162_7006_1_1410 :
    ∀ (d : Nat) (x : Real) (t : OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 25508) d), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 25508) ec27162_7006_1_211 ec27162_7006_1_1348 (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 25508) d) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 25508) d x t) → @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 25508) ec27162_7006_1_211 ec27162_7006_1_1348 d t :=
  ec27162_7006_1_339 ec27162_7006_1_1348

omit g in
theorem ec27162_7006_1_1412 :
    ∀ (B x : Real) (k n : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec27162_7006_1_1395 B) x k → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec27162_7006_1_1395 B) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale n x) (Nat.mul n k) :=
  fun (B : Real) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.scaleP (ec27162_7006_1_1395 B)

omit g in
@[reducible] noncomputable def ec27162_7006_1_1414 :
    Nat :=
  ec27162_7006_1_1019 ec27162_7006_1_934

omit g in
@[reducible] noncomputable def ec27162_7006_1_1416 :
    Nat :=
  Nat.mul (nat_lit 1) ec27162_7006_1_1397

omit g in
theorem ec27162_7006_1_1418 :
    ∀ (x : Real) (k n : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word ec27162_7006_1_1403 (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg x) k → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word ec27162_7006_1_1403 (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale n x)) (Nat.mul n k) :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.scaleM ec27162_7006_1_1403

omit g in
theorem ec27162_7006_1_1419 :
    ∀ (x : Real) (k n : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word ec27162_7006_1_1403 x k → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word ec27162_7006_1_1403 (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale n x) (Nat.mul n k) :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.scaleP ec27162_7006_1_1403

omit g in
theorem ec27162_7006_1_1422 :
    ∀ (n : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word ec27162_7006_1_1199 (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg ec27162_7006_1_157) ec27162_7006_1_579 → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word ec27162_7006_1_1199 (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale n ec27162_7006_1_157)) (Nat.mul n ec27162_7006_1_579) :=
  ec27162_7006_1_1229 ec27162_7006_1_157 ec27162_7006_1_579

omit g in
@[reducible] noncomputable def ec27162_7006_1_1423 :
    Nat :=
  ec27162_7006_1_1006 ec27162_7006_1_934

omit g in
@[reducible] noncomputable def ec27162_7006_1_1427 :
    Nat :=
  ec27162_7006_1_9 ec27162_7006_1_1391

omit g in
@[reducible] noncomputable def ec27162_7006_1_1429 :
    Nat :=
  ec27162_7006_1_1019 ec27162_7006_1_965

omit g in
@[reducible] noncomputable def ec27162_7006_1_1430 :
    Nat :=
  ec27162_7006_1_1006 ec27162_7006_1_965

omit g in
@[reducible] noncomputable def ec27162_7006_1_1443 :
    Nat :=
  Nat.add ec27162_7006_1_758 ec27162_7006_1_1226

omit g in
@[reducible] noncomputable def ec27162_7006_1_1488 :
    Nat :=
  Nat.add ec27162_7006_1_1055 ec27162_7006_1_1143

omit g in
@[reducible] noncomputable def ec27162_7006_1_1497 :
    Nat :=
  ec27162_7006_1_74 ec27162_7006_1_1488

omit g in
theorem ec27162_7006_1_1510 :
    ∀ (B K : Real), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 67921920) ec27162_7006_1_326 (ec27162_7006_1_1472 B K) ec27162_7006_1_326 (ec27162_7006_1_1472 B K) :=
  fun (B K : Real) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.full (nat_lit 67921920) ec27162_7006_1_326 (ec27162_7006_1_1472 B K)

omit g in
theorem ec27162_7006_1_1512 :
    ∀ (B K x : Real) (k n : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec27162_7006_1_1509 B K) x k → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec27162_7006_1_1509 B K) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale n x) (Nat.mul n k) :=
  fun (B K : Real) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.scaleP (ec27162_7006_1_1509 B K)

omit g in
theorem ec27162_7006_1_1513 :
    ∀ (B K : Real) (k : Nat) (s : Bool) (n : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec27162_7006_1_1509 B K) k s → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec27162_7006_1_1509 B K) (Nat.mul (Nat.succ n) k) s :=
  fun (B K : Real) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.mul (ec27162_7006_1_1509 B K)

omit g in
theorem ec27162_7006_1_1514 :
    ∀ (B K x : Real) (k n : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec27162_7006_1_1509 B K) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg x) k → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec27162_7006_1_1509 B K) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale n x)) (Nat.mul n k) :=
  fun (B K : Real) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.scaleM (ec27162_7006_1_1509 B K)

omit g in
theorem ec27162_7006_1_1515 :
    ∀ (B K x y : Real) (k l : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec27162_7006_1_1509 B K) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg x) k → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec27162_7006_1_1509 B K) y l → @LT.lt.{0} Real Real.instLT x y → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec27162_7006_1_1509 B K) (Nat.add k l) Bool.true :=
  fun (B K : Real) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.ofLT (ec27162_7006_1_1509 B K)

omit g in
theorem ec27162_7006_1_1518 :
    ∀ (B K : Real) (k l : Nat) (s t : Bool), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec27162_7006_1_1509 B K) k s → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec27162_7006_1_1509 B K) l t → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec27162_7006_1_1509 B K) (Nat.add k l) (Bool.or s t) :=
  fun (B K : Real) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.sum (ec27162_7006_1_1509 B K)

omit g in
@[reducible] noncomputable def ec27162_7006_1_1525 :
    Nat :=
  Nat.add ec27162_7006_1_1146 ec27162_7006_1_1147

omit g in
@[reducible] noncomputable def ec27162_7006_1_1529 :
    Nat :=
  Nat.add ec27162_7006_1_1132 ec27162_7006_1_1157

omit g in
@[reducible] noncomputable def ec27162_7006_1_1536 :
    Nat :=
  Nat.add ec27162_7006_1_1176 ec27162_7006_1_1142

omit g in
@[reducible] noncomputable def ec27162_7006_1_1551 :
    Nat :=
  ec27162_7006_1_69 ec27162_7006_1_1529

omit g in
@[reducible] noncomputable def ec27162_7006_1_1598 :
    Nat :=
  Nat.add ec27162_7006_1_1155 ec27162_7006_1_1312

omit g in
@[reducible] noncomputable def ec27162_7006_1_1600 :
    Nat :=
  Nat.add ec27162_7006_1_1205 ec27162_7006_1_1264

omit g in
theorem ec27162_7006_1_1614 :
    ∀ (B K : Real) (n : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec27162_7006_1_1509 B K) ec27162_7006_1_157 ec27162_7006_1_499 → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec27162_7006_1_1509 B K) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale n ec27162_7006_1_157) (Nat.mul n ec27162_7006_1_499) :=
  fun (B K : Real) ↦ ec27162_7006_1_1512 B K ec27162_7006_1_157 ec27162_7006_1_499

omit g in
@[reducible] noncomputable def ec27162_7006_1_1626 :
    Nat :=
  Nat.add ec27162_7006_1_1380 ec27162_7006_1_1142

omit g in
@[reducible] noncomputable def ec27162_7006_1_1627 :
    Nat :=
  Nat.add ec27162_7006_1_1034 ec27162_7006_1_1443

omit g in
@[reducible] noncomputable def ec27162_7006_1_1632 :
    Nat :=
  Nat.add ec27162_7006_1_1098 ec27162_7006_1_1393

omit g in
@[reducible] noncomputable def ec27162_7006_1_1634 :
    Nat :=
  Nat.add ec27162_7006_1_1430 ec27162_7006_1_1084

omit g in
@[reducible] noncomputable def ec27162_7006_1_1637 :
    Nat :=
  ec27162_7006_1_45 ec27162_7006_1_1632

omit g in
@[reducible] noncomputable def ec27162_7006_1_1638 :
    Nat :=
  Nat.add ec27162_7006_1_1416 ec27162_7006_1_1138

omit g in
@[reducible] noncomputable def ec27162_7006_1_1639 :
    Nat :=
  Nat.add ec27162_7006_1_1427 ec27162_7006_1_1120

omit g in
@[reducible] noncomputable def ec27162_7006_1_1640 :
    Nat :=
  Nat.add ec27162_7006_1_1308 ec27162_7006_1_1328

omit g in
@[reducible] noncomputable def ec27162_7006_1_1641 :
    Nat :=
  ec27162_7006_1_45 ec27162_7006_1_1634

omit g in
@[reducible] noncomputable def ec27162_7006_1_1646 :
    Nat :=
  Nat.add ec27162_7006_1_1159 ec27162_7006_1_1414

omit g in
@[reducible] noncomputable def ec27162_7006_1_1661 :
    Nat :=
  ec27162_7006_1_45 ec27162_7006_1_1640

omit g in
@[reducible] noncomputable def ec27162_7006_1_1668 :
    Nat :=
  ec27162_7006_1_45 ec27162_7006_1_1646

omit g in
@[reducible] noncomputable def ec27162_7006_1_1677 :
    Nat :=
  Nat.add ec27162_7006_1_1352 ec27162_7006_1_1369

omit g in
@[reducible] noncomputable def ec27162_7006_1_1682 :
    Nat :=
  Nat.add ec27162_7006_1_1299 ec27162_7006_1_1429

omit g in
@[reducible] noncomputable def ec27162_7006_1_1685 :
    Nat :=
  Nat.add ec27162_7006_1_1383 ec27162_7006_1_1358

omit g in
@[reducible] noncomputable def ec27162_7006_1_1690 :
    Nat :=
  ec27162_7006_1_45 ec27162_7006_1_1685

omit g in
@[reducible] noncomputable def ec27162_7006_1_1697 :
    Nat :=
  Nat.add ec27162_7006_1_1114 ec27162_7006_1_1497

omit g in
@[reducible] noncomputable def ec27162_7006_1_1698 :
    Nat :=
  Nat.add ec27162_7006_1_1372 ec27162_7006_1_1423

omit g in
@[reducible] noncomputable def ec27162_7006_1_1706 :
    Nat :=
  ec27162_7006_1_45 ec27162_7006_1_1698

omit g in
theorem ec27162_7006_1_1719 :
    @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 17874000) ec27162_7006_1_321 ec27162_7006_1_1069 ec27162_7006_1_249 ec27162_7006_1_882 :=
  ec27162_7006_1_1198 ec27162_7006_1_249 ec27162_7006_1_103 ec27162_7006_1_882 ec27162_7006_1_1217

omit g in
@[reducible] noncomputable def ec27162_7006_1_1739 :
    Nat :=
  Nat.add ec27162_7006_1_1179 ec27162_7006_1_1600

omit g in
@[reducible] noncomputable def ec27162_7006_1_1741 :
    Nat :=
  Nat.add ec27162_7006_1_1353 ec27162_7006_1_1536

omit g in
@[reducible] noncomputable def ec27162_7006_1_1742 :
    Nat :=
  ec27162_7006_1_45 ec27162_7006_1_1739

omit g in
@[reducible] noncomputable def ec27162_7006_1_1743 :
    Nat :=
  Nat.add ec27162_7006_1_1638 ec27162_7006_1_1071

omit g in
@[reducible] noncomputable def ec27162_7006_1_1746 :
    Nat :=
  ec27162_7006_1_45 ec27162_7006_1_1741

omit g in
@[reducible] noncomputable def ec27162_7006_1_1747 :
    Nat :=
  Nat.add ec27162_7006_1_1301 ec27162_7006_1_1598

omit g in
@[reducible] noncomputable def ec27162_7006_1_1749 :
    Nat :=
  ec27162_7006_1_45 ec27162_7006_1_1743

omit g in
@[reducible] noncomputable def ec27162_7006_1_1762 :
    Nat :=
  ec27162_7006_1_45 ec27162_7006_1_1747

omit g in
@[reducible] noncomputable def ec27162_7006_1_1764 :
    Nat :=
  Nat.add ec27162_7006_1_1209 ec27162_7006_1_1626

omit g in
@[reducible] noncomputable def ec27162_7006_1_1770 :
    Nat :=
  ec27162_7006_1_45 ec27162_7006_1_1764

omit g in
@[reducible] noncomputable def ec27162_7006_1_1784 :
    Nat :=
  Nat.add ec27162_7006_1_1690 ec27162_7006_1_1090

omit g in
@[reducible] noncomputable def ec27162_7006_1_1794 :
    Nat :=
  Nat.add ec27162_7006_1_1329 ec27162_7006_1_1677

omit g in
@[reducible] noncomputable def ec27162_7006_1_1802 :
    Nat :=
  ec27162_7006_1_45 ec27162_7006_1_1794

omit g in
@[reducible] noncomputable def ec27162_7006_1_1809 :
    Nat :=
  Nat.add ec27162_7006_1_1361 ec27162_7006_1_1682

omit g in
@[reducible] noncomputable def ec27162_7006_1_1813 :
    Nat :=
  ec27162_7006_1_45 ec27162_7006_1_1809

omit g in
@[reducible] noncomputable def ec27162_7006_1_1828 :
    Nat :=
  Nat.add ec27162_7006_1_1525 ec27162_7006_1_1639

omit g in
@[reducible] noncomputable def ec27162_7006_1_1840 :
    Nat :=
  Nat.add ec27162_7006_1_1551 ec27162_7006_1_1668

omit g in
theorem ec27162_7006_1_1843 :
    @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 17874000) ec27162_7006_1_321 ec27162_7006_1_1069 ec27162_7006_1_130 ec27162_7006_1_727 :=
  ec27162_7006_1_1198 ec27162_7006_1_130 ec27162_7006_1_89 ec27162_7006_1_727 ec27162_7006_1_1719

omit g in
@[reducible] noncomputable def ec27162_7006_1_1885 :
    Nat :=
  Nat.add ec27162_7006_1_1706 ec27162_7006_1_1637

omit g in
@[reducible] noncomputable def ec27162_7006_1_1896 :
    Nat :=
  Nat.add ec27162_7006_1_1641 ec27162_7006_1_1749

omit g in
@[reducible] noncomputable def ec27162_7006_1_1898 :
    Nat :=
  Nat.add ec27162_7006_1_1661 ec27162_7006_1_1762

omit g in
theorem ec27162_7006_1_1901 :
    @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 17874000) ec27162_7006_1_321 ec27162_7006_1_1069 ec27162_7006_1_44 ec27162_7006_1_371 :=
  ec27162_7006_1_1198 ec27162_7006_1_44 ec27162_7006_1_157 ec27162_7006_1_371 ec27162_7006_1_1843

omit g in
@[reducible] noncomputable def ec27162_7006_1_1921 :
    Nat :=
  Nat.add ec27162_7006_1_1784 ec27162_7006_1_1697

omit g in
@[reducible] noncomputable def ec27162_7006_1_1924 :
    Nat :=
  Nat.add ec27162_7006_1_1742 ec27162_7006_1_1746

omit g in
@[reducible] noncomputable def ec27162_7006_1_1941 :
    Nat :=
  Nat.add ec27162_7006_1_1802 ec27162_7006_1_1813

omit g in
@[reducible] noncomputable def ec27162_7006_1_1968 :
    Nat :=
  Nat.add ec27162_7006_1_1770 ec27162_7006_1_1924

omit g in
@[reducible] noncomputable def ec27162_7006_1_1973 :
    Nat :=
  Nat.add ec27162_7006_1_1840 ec27162_7006_1_1898

omit g in
@[reducible] noncomputable def ec27162_7006_1_1988 :
    Nat :=
  Nat.add ec27162_7006_1_1885 ec27162_7006_1_1896

omit g in
@[reducible] noncomputable def ec27162_7006_1_2080 :
    Nat :=
  Nat.add ec27162_7006_1_1921 ec27162_7006_1_1988

omit g in
@[reducible] noncomputable def ec27162_7006_1_2083 :
    Nat :=
  Nat.add ec27162_7006_1_1941 ec27162_7006_1_1968

omit g in
@[reducible] noncomputable def ec27162_7006_1_2133 :
    Nat :=
  Nat.add ec27162_7006_1_1973 ec27162_7006_1_2083

/-! ## Lift -/

end OAI.NumberTheory.EffectiveVojta.Jacobian.Gluing.Preparation
end
end

section
-- module Solutions.OAIQ844VE.EffectiveVojta_Obstruction_TaylorProbes
attribute [-instance] _root_.AlgebraicGeometry.AffineSpace.instSmoothOverSchemeInferInstanceOverClass_solutions _root_.AlgebraicGeometry.IsSchemeTheoreticallyDominant.instToImage_solutions _root_.AlgebraicGeometry.Scheme.IdealSheafData.instIsIntegralSubschemeVanishingIdealClosureCarrierCarrierCommRingCatSingletonSet_solutions _root_.AlgebraicGeometry.Scheme.IdealSheafData.instIsReducedSubschemeVanishingIdeal_solutions _root_.AlgebraicGeometry.flat_fromSpecStalk _root_.DualNumber.localRing _root_.OAI.NumberTheory.Transcendence.Deep.instPreservesLimitsOfShapeArrowLeftFunc_solutions _root_.OAI.NumberTheory.Transcendence.Deep.instPreservesLimitsOfShapeArrowRightFunc_solutions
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

variable (T : ℕ)

abbrev Row := g.plan.Row T (g.depth T)

end OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement
end
end
end

section
-- module Solutions.OAIQ844VE.EffectiveVojta_Obstruction_TransportParameters
attribute [-instance] _root_.AlgebraicGeometry.AffineSpace.instSmoothOverSchemeInferInstanceOverClass_solutions _root_.AlgebraicGeometry.IsSchemeTheoreticallyDominant.instToImage_solutions _root_.AlgebraicGeometry.Scheme.IdealSheafData.instIsIntegralSubschemeVanishingIdealClosureCarrierCarrierCommRingCatSingletonSet_solutions _root_.AlgebraicGeometry.Scheme.IdealSheafData.instIsReducedSubschemeVanishingIdeal_solutions _root_.AlgebraicGeometry.flat_fromSpecStalk _root_.DualNumber.localRing _root_.OAI.NumberTheory.ABC.Scale.instNeZeroNatMstar _root_.OAI.NumberTheory.ABC.Scale.instNeZeroNatN _root_.OAI.NumberTheory.ABC.Scale.instNeZeroNatN_1 _root_.OAI.NumberTheory.Transcendence.Deep.instPreservesLimitsOfShapeArrowLeftFunc_solutions _root_.OAI.NumberTheory.Transcendence.Deep.instPreservesLimitsOfShapeArrowRightFunc_solutions _root_.OAI.NumberTheory.Transcendence.GA.Piece.instMulDeg0 _root_.OAI.NumberTheory.Transcendence.GA.Piece.instNatCastDeg0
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

@[reducible] noncomputable def ec74239_1292_1_196 :
    OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 20) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 20) ec74239_1292_1_56) :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) ↦ @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 20) ec74239_1292_1_56 (ec74239_1292_1_106 P) (ec74239_1292_1_176 P)

@[reducible] noncomputable def ec74239_1292_1_200 :
    OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 20) ec74239_1292_1_65 (ec74239_1292_1_196 P)

@[reducible] noncomputable def ec74239_1292_1_204 :
    OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 39614078674587999085190971392) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 39614078674587999085190971392) ec74239_1292_1_76) :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) ↦ @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 39614078674587999085190971392) ec74239_1292_1_76 (ec74239_1292_1_119 P) (ec74239_1292_1_194 P)

@[reducible] noncomputable def ec74239_1292_1_211 :
    OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 39614078674587999085190971392) ec74239_1292_1_85 (ec74239_1292_1_204 P)

@[reducible] noncomputable def ec74239_1364_1_2 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 1157392) (nat_lit 1)

@[reducible] noncomputable def ec74239_1364_1_3 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 40000000004) (nat_lit 1)

@[reducible] noncomputable def ec74239_1364_1_4 :
    OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters → Real :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) ↦ OAI.NumberTheory.ABC.Scale.S (OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters.σ P)

@[reducible] noncomputable def ec74239_1364_1_7 :
    OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters → Nat :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) ↦ OAI.NumberTheory.ABC.Scale.n (OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters.σ P)

@[reducible] noncomputable def ec74239_1364_1_12 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 1157392) ec74239_1364_1_2

@[reducible] noncomputable def ec74239_1364_1_14 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 40000000004) ec74239_1364_1_3

@[reducible] noncomputable def ec74239_1364_1_16 :
    OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters → Real :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.true (ec74239_1364_1_4 P)

@[reducible] noncomputable def ec74239_1364_1_19 :
    OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters → Real :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) ↦ @Nat.cast.{0} Real Real.instNatCast (ec74239_1364_1_7 P)

@[reducible] noncomputable def ec74239_1364_1_24 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 1157392) ec74239_1364_1_12

@[reducible] noncomputable def ec74239_1364_1_25 :
    OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters → Real :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.true (ec74239_1364_1_19 P)

@[reducible] noncomputable def ec74239_1364_1_27 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 1157392) ec74239_1364_1_24

@[reducible] noncomputable def ec74239_1364_1_30 :
    OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 1157392) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 1157392) (nat_lit 1)) :=
  @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 1157392) (nat_lit 1) ec74239_1364_1_9 (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.nil (nat_lit 1157392))

@[reducible] noncomputable def ec74239_1364_1_31 :
    OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 40000000004) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 40000000004) (nat_lit 1)) :=
  @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 40000000004) (nat_lit 1) ec74239_1364_1_21 (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.nil (nat_lit 40000000004))

@[reducible] noncomputable def ec74239_1364_1_32 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 1157392) ec74239_1364_1_27

@[reducible] noncomputable def ec74239_1364_1_35 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 1157392) ec74239_1364_1_32

@[reducible] noncomputable def ec74239_1364_1_37 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 1157392) ec74239_1364_1_35

@[reducible] noncomputable def ec74239_1364_1_38 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 1157392) ec74239_1364_1_37

@[reducible] noncomputable def ec74239_1364_1_41 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 1157392) ec74239_1364_1_38

@[reducible] noncomputable def ec74239_1364_1_42 :
    OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 1157392) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 1157392) ec74239_1364_1_2) :=
  @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 1157392) ec74239_1364_1_2 ec74239_1364_1_21 ec74239_1364_1_30

@[reducible] noncomputable def ec74239_1364_1_43 :
    OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters → Real :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) ↦ ec74239_1364_1_34 (ec74239_1364_1_4 P) ec74239_1364_1_15

@[reducible] noncomputable def ec74239_1364_1_44 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 1157392) ec74239_1364_1_41

@[reducible] noncomputable def ec74239_1364_1_46 :
    OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters → Real :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.true (ec74239_1364_1_43 P)

@[reducible] noncomputable def ec74239_1364_1_47 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 1157392) ec74239_1364_1_44

@[reducible] noncomputable def ec74239_1364_1_64 :
    OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 1157392) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 1157392) ec74239_1364_1_12) :=
  @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 1157392) ec74239_1364_1_12 ec74239_1364_1_8 ec74239_1364_1_42

@[reducible] noncomputable def ec74239_1364_1_68 :
    OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters → Real :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) ↦ @HMul.hMul.{0, 0, 0} Real Real Real (@instHMul.{0} Real Real.instMul) (ec74239_1364_1_19 P) (ec74239_1364_1_43 P)

@[reducible] noncomputable def ec74239_1364_1_72 :
    OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters → Real :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.true (ec74239_1364_1_68 P)

@[reducible] noncomputable def ec74239_1364_1_87 :
    OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 40000000004) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 40000000004) ec74239_1364_1_3) :=
  @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 40000000004) ec74239_1364_1_3 ec74239_1364_1_73 ec74239_1364_1_31

@[reducible] noncomputable def ec74239_1364_1_93 :
    OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 40000000004) ec74239_1364_1_14 ec74239_1364_1_87

@[reducible] noncomputable def ec74239_1364_1_95 :
    OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 1157392) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 1157392) ec74239_1364_1_24) :=
  @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 1157392) ec74239_1364_1_24 ec74239_1364_1_45 ec74239_1364_1_64

@[reducible] noncomputable def ec74239_1364_1_112 :
    OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 1157392) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 1157392) ec74239_1364_1_27) :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) ↦ @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 1157392) ec74239_1364_1_27 (ec74239_1364_1_72 P) ec74239_1364_1_95

@[reducible] noncomputable def ec74239_1364_1_116 :
    OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 1157392) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 1157392) ec74239_1364_1_32) :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) ↦ @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 1157392) ec74239_1364_1_32 (ec74239_1364_1_25 P) (ec74239_1364_1_112 P)

@[reducible] noncomputable def ec74239_1364_1_120 :
    OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 1157392) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 1157392) ec74239_1364_1_35) :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) ↦ @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 1157392) ec74239_1364_1_35 (ec74239_1364_1_46 P) (ec74239_1364_1_116 P)

@[reducible] noncomputable def ec74239_1364_1_123 :
    OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 1157392) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 1157392) ec74239_1364_1_37) :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) ↦ @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 1157392) ec74239_1364_1_37 (ec74239_1364_1_16 P) (ec74239_1364_1_120 P)

@[reducible] noncomputable def ec74239_1364_1_126 :
    OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 1157392) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 1157392) ec74239_1364_1_38) :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) ↦ @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 1157392) ec74239_1364_1_38 ec74239_1364_1_76 (ec74239_1364_1_123 P)

@[reducible] noncomputable def ec74239_1364_1_128 :
    OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 1157392) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 1157392) ec74239_1364_1_41) :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) ↦ @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 1157392) ec74239_1364_1_41 ec74239_1364_1_11 (ec74239_1364_1_126 P)

@[reducible] noncomputable def ec74239_1364_1_129 :
    OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 1157392) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 1157392) ec74239_1364_1_44) :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) ↦ @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 1157392) ec74239_1364_1_44 ec74239_1364_1_10 (ec74239_1364_1_128 P)

@[reducible] noncomputable def ec74239_1364_1_132 :
    OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 1157392) ec74239_1364_1_47 (ec74239_1364_1_129 P)

@[reducible] noncomputable def ec74239_1451_1_1 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 240) (nat_lit 1)

@[reducible] noncomputable def ec74239_1451_1_2 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 160) (nat_lit 1)

@[reducible] noncomputable def ec74239_1451_1_3 :
    OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters → Nat :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) ↦ OAI.NumberTheory.ABC.Scale.n (OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters.σ P)

@[reducible] noncomputable def ec74239_1451_1_6 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 9699200) (nat_lit 1)

@[reducible] noncomputable def ec74239_1451_1_7 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 440) (nat_lit 1)

@[reducible] noncomputable def ec74239_1451_1_8 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 680) (nat_lit 1)

@[reducible] noncomputable def ec74239_1451_1_11 :
    OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters → Real :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) ↦ Real.exp (OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters.K P)

@[reducible] noncomputable def ec74239_1451_1_14 :
    OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters → Real :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.false (OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters.X P)

@[reducible] noncomputable def ec74239_1451_1_15 :
    OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters → Real :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.false (OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters.K P)

@[reducible] noncomputable def ec74239_1451_1_16 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 440) ec74239_1451_1_7

@[reducible] noncomputable def ec74239_1451_1_17 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 240) ec74239_1451_1_1

@[reducible] noncomputable def ec74239_1451_1_18 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 680) ec74239_1451_1_8

@[reducible] noncomputable def ec74239_1451_1_19 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 9699200) ec74239_1451_1_6

@[reducible] noncomputable def ec74239_1451_1_20 :
    OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters → Real :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.false (ec74239_1451_1_11 P)

@[reducible] noncomputable def ec74239_1451_1_21 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 160) ec74239_1451_1_2

@[reducible] noncomputable def ec74239_1451_1_23 :
    OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters → Real :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) ↦ @Nat.cast.{0} Real Real.instNatCast (ec74239_1451_1_3 P)

@[reducible] noncomputable def ec74239_1451_1_28 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 240) ec74239_1451_1_17

@[reducible] noncomputable def ec74239_1451_1_29 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 9699200) ec74239_1451_1_19

@[reducible] noncomputable def ec74239_1451_1_31 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 440) ec74239_1451_1_16

@[reducible] noncomputable def ec74239_1451_1_33 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 160) ec74239_1451_1_21

@[reducible] noncomputable def ec74239_1451_1_40 :
    OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters → Real :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.false (ec74239_1451_1_23 P)

@[reducible] noncomputable def ec74239_1451_1_41 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 9699200) ec74239_1451_1_29

@[reducible] noncomputable def ec74239_1451_1_43 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 440) ec74239_1451_1_31

@[reducible] noncomputable def ec74239_1451_1_47 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 160) ec74239_1451_1_33

@[reducible] noncomputable def ec74239_1451_1_48 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 240) ec74239_1451_1_28

@[reducible] noncomputable def ec74239_1451_1_57 :
    OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 440) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 440) (nat_lit 1)) :=
  @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 440) (nat_lit 1) ec74239_1451_1_24 (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.nil (nat_lit 440))

@[reducible] noncomputable def ec74239_1451_1_58 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 9699200) ec74239_1451_1_41

@[reducible] noncomputable def ec74239_1451_1_60 :
    OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 160) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 160) (nat_lit 1)) :=
  @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 160) (nat_lit 1) ec74239_1451_1_24 (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.nil (nat_lit 160))

@[reducible] noncomputable def ec74239_1451_1_61 :
    OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 240) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 240) (nat_lit 1)) :=
  @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 240) (nat_lit 1) ec74239_1451_1_24 (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.nil (nat_lit 240))

@[reducible] noncomputable def ec74239_1451_1_63 :
    OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 9699200) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 9699200) (nat_lit 1)) :=
  @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 9699200) (nat_lit 1) ec74239_1451_1_24 (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.nil (nat_lit 9699200))

@[reducible] noncomputable def ec74239_1451_1_67 :
    OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 680) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 680) (nat_lit 1)) :=
  @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 680) (nat_lit 1) ec74239_1451_1_24 (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.nil (nat_lit 680))

@[reducible] noncomputable def ec74239_1451_1_79 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 9699200) ec74239_1451_1_58

@[reducible] noncomputable def ec74239_1451_1_122 :
    OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 9699200) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 9699200) ec74239_1451_1_6) :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) ↦ @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 9699200) ec74239_1451_1_6 (ec74239_1451_1_11 P) ec74239_1451_1_63

@[reducible] noncomputable def ec74239_1451_1_134 :
    OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 440) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 440) ec74239_1451_1_7) :=
  @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 440) ec74239_1451_1_7 ec74239_1451_1_39 ec74239_1451_1_57

@[reducible] noncomputable def ec74239_1451_1_135 :
    OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 240) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 240) ec74239_1451_1_1) :=
  @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 240) ec74239_1451_1_1 ec74239_1451_1_39 ec74239_1451_1_61

@[reducible] noncomputable def ec74239_1451_1_136 :
    OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 160) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 160) ec74239_1451_1_2) :=
  @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 160) ec74239_1451_1_2 ec74239_1451_1_39 ec74239_1451_1_60

@[reducible] noncomputable def ec74239_1451_1_151 :
    OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 9699200) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 9699200) ec74239_1451_1_19) :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) ↦ @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 9699200) ec74239_1451_1_19 (ec74239_1451_1_23 P) (ec74239_1451_1_122 P)

@[reducible] noncomputable def ec74239_1451_1_159 :
    OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 680) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 680) ec74239_1451_1_8) :=
  @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 680) ec74239_1451_1_8 ec74239_1451_1_127 ec74239_1451_1_67

@[reducible] noncomputable def ec74239_1451_1_164 :
    OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 9699200) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 9699200) ec74239_1451_1_29) :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) ↦ @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 9699200) ec74239_1451_1_29 (OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters.X P) (ec74239_1451_1_151 P)

@[reducible] noncomputable def ec74239_1451_1_167 :
    OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 680) ec74239_1451_1_18 ec74239_1451_1_159

@[reducible] noncomputable def ec74239_1451_1_179 :
    OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 160) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 160) ec74239_1451_1_21) :=
  @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 160) ec74239_1451_1_21 ec74239_1451_1_127 ec74239_1451_1_136

@[reducible] noncomputable def ec74239_1451_1_180 :
    OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 240) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 240) ec74239_1451_1_17) :=
  @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 240) ec74239_1451_1_17 ec74239_1451_1_127 ec74239_1451_1_135

@[reducible] noncomputable def ec74239_1451_1_182 :
    OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 440) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 440) ec74239_1451_1_16) :=
  @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 440) ec74239_1451_1_16 ec74239_1451_1_127 ec74239_1451_1_134

@[reducible] noncomputable def ec74239_1451_1_185 :
    OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 9699200) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 9699200) ec74239_1451_1_41) :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) ↦ @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 9699200) ec74239_1451_1_41 (OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters.K P) (ec74239_1451_1_164 P)

@[reducible] noncomputable def ec74239_1451_1_188 :
    OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 160) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 160) ec74239_1451_1_33) :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) ↦ @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 160) ec74239_1451_1_33 (ec74239_1451_1_15 P) ec74239_1451_1_179

@[reducible] noncomputable def ec74239_1451_1_189 :
    OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 240) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 240) ec74239_1451_1_28) :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) ↦ @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 240) ec74239_1451_1_28 (ec74239_1451_1_15 P) ec74239_1451_1_180

@[reducible] noncomputable def ec74239_1451_1_190 :
    OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 440) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 440) ec74239_1451_1_31) :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) ↦ @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 440) ec74239_1451_1_31 (ec74239_1451_1_20 P) ec74239_1451_1_182

@[reducible] noncomputable def ec74239_1451_1_191 :
    OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 9699200) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 9699200) ec74239_1451_1_58) :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) ↦ @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 9699200) ec74239_1451_1_58 (ec74239_1451_1_20 P) (ec74239_1451_1_185 P)

@[reducible] noncomputable def ec74239_1451_1_192 :
    OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 160) ec74239_1451_1_47 (ec74239_1451_1_188 P)

@[reducible] noncomputable def ec74239_1451_1_197 :
    OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 240) ec74239_1451_1_48 (ec74239_1451_1_189 P)

@[reducible] noncomputable def ec74239_1451_1_209 :
    OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 440) ec74239_1451_1_43 (ec74239_1451_1_190 P)

@[reducible] noncomputable def ec74239_1451_1_221 :
    OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 9699200) ec74239_1451_1_79 (ec74239_1451_1_191 P)

@[reducible] noncomputable def ec74239_1547_1_0 :
    OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters → Real :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) ↦ Real.exp (OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters.K P)

@[reducible] noncomputable def ec74239_1547_1_8 :
    OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters → Real :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) ↦ OAI.NumberTheory.ABC.Scale.S (OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters.σ P)

@[reducible] noncomputable def ec74239_1547_1_11 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 17874000) (nat_lit 1)

@[reducible] noncomputable def ec74239_1547_1_13 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 25508) (nat_lit 1)

@[reducible] noncomputable def ec74239_1547_1_16 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 1076) (nat_lit 1)

@[reducible] noncomputable def ec74239_1547_1_26 :
    OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters → Nat :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) ↦ OAI.NumberTheory.ABC.Scale.n (OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters.σ P)

@[reducible] noncomputable def ec74239_1547_1_33 :
    OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters → Real :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.false (OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters.H P)

@[reducible] noncomputable def ec74239_1547_1_35 :
    Real → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 25508) ec74239_1547_1_13 → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 25508) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 25508) ec74239_1547_1_13) :=
  @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 25508) ec74239_1547_1_13

@[reducible] noncomputable def ec74239_1547_1_38 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 25508) ec74239_1547_1_13

@[reducible] noncomputable def ec74239_1547_1_47 :
    OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters → Real :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.false (ec74239_1547_1_8 P)

@[reducible] noncomputable def ec74239_1547_1_49 :
    OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters → Real :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.false (ec74239_1547_1_0 P)

@[reducible] noncomputable def ec74239_1547_1_63 :
    OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters → Real :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) ↦ @Nat.cast.{0} Real Real.instNatCast (ec74239_1547_1_26 P)

@[reducible] noncomputable def ec74239_1547_1_66 :
    OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters → Real :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale (nat_lit 280) (ec74239_1547_1_47 P)

@[reducible] noncomputable def ec74239_1547_1_67 :
    OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters → Real :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale (nat_lit 256) (ec74239_1547_1_47 P)

@[reducible] noncomputable def ec74239_1547_1_73 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 25508) ec74239_1547_1_38

@[reducible] noncomputable def ec74239_1547_1_74 :
    OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters → Real :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) ↦ Real.exp (ec74239_1547_1_63 P)

@[reducible] noncomputable def ec74239_1547_1_76 :
    OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters → Real :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale (nat_lit 65536) (ec74239_1547_1_49 P)

@[reducible] noncomputable def ec74239_1547_1_85 :
    OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters → Real :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.false (ec74239_1547_1_63 P)

@[reducible] noncomputable def ec74239_1547_1_97 :
    OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters → Real :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) ↦ Real.exp (ec74239_1547_1_74 P)

@[reducible] noncomputable def ec74239_1547_1_127 :
    OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters → Real :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.false (ec74239_1547_1_74 P)

@[reducible] noncomputable def ec74239_1547_1_129 :
    OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 25508) ec74239_1547_1_73 → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 25508) ec74239_1547_1_73

@[reducible] noncomputable def ec74239_1547_1_131 :
    OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 17874000) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 17874000) (nat_lit 1)) :=
  @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 17874000) (nat_lit 1) ec74239_1547_1_32 (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.nil (nat_lit 17874000))

@[reducible] noncomputable def ec74239_1547_1_139 :
    OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters → Real :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.false (ec74239_1547_1_97 P)

@[reducible] noncomputable def ec74239_1547_1_141 :
    OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 6856544) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 6856544) (nat_lit 1)) :=
  @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 6856544) (nat_lit 1) ec74239_1547_1_53 (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.nil (nat_lit 6856544))

@[reducible] noncomputable def ec74239_1547_1_149 :
    OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 1382920) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 1382920) (nat_lit 1)) :=
  @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 1382920) (nat_lit 1) ec74239_1547_1_53 (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.nil (nat_lit 1382920))

@[reducible] noncomputable def ec74239_1547_1_153 :
    OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 40000000004) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 40000000004) (nat_lit 1)) :=
  @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 40000000004) (nat_lit 1) ec74239_1547_1_53 (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.nil (nat_lit 40000000004))

@[reducible] noncomputable def ec74239_1547_1_154 :
    OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 3634552341260610131957063078772735300) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 3634552341260610131957063078772735300) (nat_lit 1)) :=
  @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 3634552341260610131957063078772735300) (nat_lit 1) ec74239_1547_1_53 (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.nil (nat_lit 3634552341260610131957063078772735300))

@[reducible] noncomputable def ec74239_1547_1_155 :
    OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 8295480) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 8295480) (nat_lit 1)) :=
  @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 8295480) (nat_lit 1) ec74239_1547_1_53 (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.nil (nat_lit 8295480))

@[reducible] noncomputable def ec74239_1547_1_156 :
    OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 25508) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 25508) (nat_lit 1)) :=
  @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 25508) (nat_lit 1) ec74239_1547_1_53 (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.nil (nat_lit 25508))

@[reducible] noncomputable def ec74239_1547_1_162 :
    OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 680) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 680) (nat_lit 1)) :=
  @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 680) (nat_lit 1) ec74239_1547_1_53 (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.nil (nat_lit 680))

@[reducible] noncomputable def ec74239_1547_1_163 :
    OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 503944) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 503944) (nat_lit 1)) :=
  @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 503944) (nat_lit 1) ec74239_1547_1_53 (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.nil (nat_lit 503944))

@[reducible] noncomputable def ec74239_1547_1_168 :
    OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 1076) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 1076) (nat_lit 1)) :=
  @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 1076) (nat_lit 1) ec74239_1547_1_53 (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.nil (nat_lit 1076))

@[reducible] noncomputable def ec74239_1547_1_171 :
    OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 8286905786221584896033160831753867264) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 8286905786221584896033160831753867264) (nat_lit 1)) :=
  @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 8286905786221584896033160831753867264) (nat_lit 1) ec74239_1547_1_53 (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.nil (nat_lit 8286905786221584896033160831753867264))

@[reducible] noncomputable def ec74239_1547_1_176 :
    OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters → Real :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.add (ec74239_1547_1_0 P) ec74239_1547_1_88

@[reducible] noncomputable def ec74239_1547_1_219 :
    OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters → Nat → Real :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) ↦ ec74239_1547_1_174 (ec74239_1547_1_8 P)

@[reducible] noncomputable def ec74239_1547_1_239 :
    OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 1076) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 1076) ec74239_1547_1_16) :=
  @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 1076) ec74239_1547_1_16 ec74239_1547_1_29 ec74239_1547_1_168

@[reducible] noncomputable def ec74239_1547_1_240 :
    OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 25508) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 25508) ec74239_1547_1_13) :=
  ec74239_1547_1_35 ec74239_1547_1_32 ec74239_1547_1_156

@[reducible] noncomputable def ec74239_1547_1_241 :
    OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters → Real :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) ↦ ec74239_1547_1_219 P ec74239_1547_1_52

@[reducible] noncomputable def ec74239_1547_1_243 :
    OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters → Real :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) ↦ ec74239_1547_1_219 P ec74239_1547_1_50

end OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport
end
end
end


