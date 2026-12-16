-- Prove2me | Definitions.hex_6f.hex_39.Def_OAIQ845VU003
-- name    : OAIQ845VU003
-- status  : Definition
-- author  : @dbenbenn
-- created : 2026-12-16T05:53:04.207179+00:00
-- url     : https://prove2.me/theorems/6f39374e-3e56-52f1-b31a-b24fa06d3641
-- title:
--   Definitions bundle OAIQ845VU003 of the split of OpenAI, Vojta's conjecture and strong Bombieri-Lang
-- statement:
--   A definitions bundle of the split of OpenAI's proof of `OAI.NumberTheory.Vojta.Unbounded.relative_truncated_height_inequality`, carved from OpenAI's openai/math development (OpenAI, *Vojta's conjecture and strong Bombieri-Lang*, OpenAI Math Release, December 11, 2026, result family 383, [github.com/openai/math](https://github.com/openai/math) at commit 0a7d702, Apache License 2.0) and ported to Lean 4.33.1 and Mathlib 0df444a. The declarations and their proofs are OpenAI's.
--
--   **Contents.** It holds 542 declarations of OpenAI's Lean: 248 definitions, 31 inductive types or structures, 8 instances and 255 theorems. The definitions and types are `OAI.NumberTheory.Transcendence.Spectral.IsPatchClosed`, `OAI.NumberTheory.Transcendence.Spectral.lim`, `OAI.NumberTheory.Transcendence.Spread.RingTower`, `OAI.NumberTheory.Transcendence.Spread.Tower`, `OAI.NumberTheory.Transcendence.Spread.Tower.After`, `OAI.NumberTheory.Transcendence.Spread.Tower.Cartesian`, `OAI.NumberTheory.Transcendence.Spread.Tower.Natural`, `OAI.NumberTheory.Transcendence.Spread.Tower.const`, `OAI.NumberTheory.Transcendence.Spread.Tower.reindex`, `OAI.NumberTheory.Transcendence.Tensor.Diagonal.Bit`, `OAI.NumberTheory.Transcendence.Tensor.Diagonal.BoundCore.G`, `OAI.NumberTheory.Transcendence.Tensor.Diagonal.BoundCore.G.coef`, `OAI.NumberTheory.Transcendence.Tensor.Diagonal.BoundCore.G.mul`, `OAI.NumberTheory.Transcendence.Tensor.Diagonal.BoundCore.G.pow`, `OAI.NumberTheory.Transcendence.Tensor.Diagonal.BoundCore.R`, `OAI.NumberTheory.Transcendence.Tensor.Diagonal.BoundCore.dom`, `OAI.NumberTheory.Transcendence.Tensor.Diagonal.BoundCore.evalBundle`, `OAI.NumberTheory.Transcendence.Tensor.Diagonal.BoundCore.v`, `OAI.NumberTheory.Transcendence.Tensor.Diagonal.Clip`, `OAI.NumberTheory.Transcendence.Tensor.Diagonal.Codec`, `OAI.NumberTheory.Transcendence.Tensor.Diagonal.Codec.Easy`, `OAI.NumberTheory.Transcendence.Tensor.Diagonal.Codec.Emissions`, `OAI.NumberTheory.Transcendence.Tensor.Diagonal.Codec.Emissions.add`, `OAI.NumberTheory.Transcendence.Tensor.Diagonal.Codec.Emissions.idle`, `OAI.NumberTheory.Transcendence.Tensor.Diagonal.Codec.Emissions.mono`, `OAI.NumberTheory.Transcendence.Tensor.Diagonal.Codec.Emissions.reindex`, `OAI.NumberTheory.Transcendence.Tensor.Diagonal.Codec.Emits`, `OAI.NumberTheory.Transcendence.Tensor.Diagonal.Codec.Emits.evalCost`, `OAI.NumberTheory.Transcendence.Tensor.Diagonal.Codec.Emits.zeroCost`, `OAI.NumberTheory.Transcendence.Tensor.Diagonal.Codec.Fast`, `OAI.NumberTheory.Transcendence.Tensor.Diagonal.Codec.bool`, `OAI.NumberTheory.Transcendence.Tensor.Diagonal.Codec.embedFin`, `OAI.NumberTheory.Transcendence.Tensor.Diagonal.Codec.encNat`, `OAI.NumberTheory.Transcendence.Tensor.Diagonal.Codec.equiv`, `OAI.NumberTheory.Transcendence.Tensor.Diagonal.Codec.fin`, `OAI.NumberTheory.Transcendence.Tensor.Diagonal.Codec.intoFin`, `OAI.NumberTheory.Transcendence.Tensor.Diagonal.Codec.len`, `OAI.NumberTheory.Transcendence.Tensor.Diagonal.Codec.ofFn`, `OAI.NumberTheory.Transcendence.Tensor.Diagonal.Codec.option`, `OAI.NumberTheory.Transcendence.Tensor.Diagonal.Codec.order` and 239 more.
--
--   **Sources.** They come from these modules of lean/OAI/NumberTheory, in whole or in part: `Transcendence_Geo_Limit_Base`, `Transcendence_Geo_Limit_Defs`, `Transcendence_Geo_Limit_Examples`, `Transcendence_Geo_Limit_Rings`, `Transcendence_Geo_Spectral_Basic`, `Transcendence_Tensor_Diagonal_BoundCore`, `Transcendence_Tensor_Diagonal_Clip`, `Transcendence_Tensor_Diagonal_DSL`, `Transcendence_Tensor_Diagonal_DSLArithmetic`, `Transcendence_Tensor_Diagonal_DSLGrid`, `Transcendence_Tensor_Diagonal_DSLLift`, `Transcendence_Tensor_Diagonal_DSLLogic`, `Transcendence_Tensor_Diagonal_DSLRealize`, `Transcendence_Tensor_Diagonal_Disk`, `Transcendence_Tensor_Diagonal_DiskBasic`, `Transcendence_Tensor_Diagonal_DiskCable`, `Transcendence_Tensor_Diagonal_DiskEuler`, `Transcendence_Tensor_Diagonal_DiskPanel`, `Transcendence_Tensor_Diagonal_GrammarExpand`, `Transcendence_Tensor_Diagonal_GrammarKnit`, `Transcendence_Tensor_Diagonal_GrammarProject`, `Transcendence_Tensor_Diagonal_GrammarReset`, `Transcendence_Tensor_Diagonal_GrammarSocket`, `Transcendence_Tensor_Diagonal_GrammarStep`, `Transcendence_Tensor_Diagonal_GrammarZipper`, `Transcendence_Tensor_Diagonal_Host`, `Transcendence_Tensor_Diagonal_HostCargo`, `Transcendence_Tensor_Diagonal_HostCodec`, `Transcendence_Tensor_Diagonal_HostNetwork`, `Transcendence_Tensor_Diagonal_HostPacket`, `Transcendence_Tensor_Diagonal_HostSimulate`, `Transcendence_Tensor_Diagonal_HostVerify`, `Transcendence_Tensor_Diagonal_Jobs`, `Transcendence_Tensor_Diagonal_MesoSpec`, `Transcendence_Tensor_Diagonal_Near`, `Transcendence_Tensor_Diagonal_PatchCrossing`, `Transcendence_Tensor_Diagonal_PhaseALoom`, `Transcendence_Tensor_Diagonal_Scale`, `Transcendence_Tensor_Diagonal_SeparatorGraded`, `Transcendence_Tensor_Diagonal_SocketCharge`, `Transcendence_Tensor_Diagonal_Soup`, `Transcendence_Tensor_Diagonal_SoupCalculus`, `Transcendence_Tensor_Diagonal_SoupFast`.
--
--   **Imports.** It imports no bundle or statement, only Mathlib.
--
--   **Imported by** (directly, in this split): the bundles `OAIQ845VU007` and `OAIQ845VU008`; the statements `OAI.NumberTheory.Transcendence.Tensor.Diagonal.Bit.sumElim_s845`, `OAI.NumberTheory.Transcendence.Tensor.Diagonal.Bit.widen_s845`, `OAI.NumberTheory.Transcendence.Tensor.Diagonal.BoundCore.le_of_zeros_s845`, `OAI.NumberTheory.Transcendence.Tensor.Diagonal.Codec.Easy.apply_s845`, `OAI.NumberTheory.Transcendence.Tensor.Diagonal.Codec.Easy.comp_s845`, `OAI.NumberTheory.Transcendence.Tensor.Diagonal.Codec.Easy.eq_const_s845`, `OAI.NumberTheory.Transcendence.Tensor.Diagonal.Codec.Easy.eq_s845`, `OAI.NumberTheory.Transcendence.Tensor.Diagonal.Codec.Easy.gate_digits_s845`, `OAI.NumberTheory.Transcendence.Tensor.Diagonal.Codec.Easy.gate_easy_s845`, `OAI.NumberTheory.Transcendence.Tensor.Diagonal.Codec.Easy.gate_test_s845`, `OAI.NumberTheory.Transcendence.Tensor.Diagonal.Codec.Easy.optionMap_s845`, `OAI.NumberTheory.Transcendence.Tensor.Diagonal.Codec.Easy.order_le_s845`, `OAI.NumberTheory.Transcendence.Tensor.Diagonal.Codec.Easy.order_lt_s845`, `OAI.NumberTheory.Transcendence.Tensor.Diagonal.Codec.Easy.prod_s845`, `OAI.NumberTheory.Transcendence.Tensor.Diagonal.Codec.Easy.some_s845`, `OAI.NumberTheory.Transcendence.Tensor.Diagonal.Codec.Easy.val_s845`, `OAI.NumberTheory.Transcendence.Tensor.Diagonal.Codec.Emits.add_s845`, `OAI.NumberTheory.Transcendence.Tensor.Diagonal.Codec.Emits.bound_two_s845`, `OAI.NumberTheory.Transcendence.Tensor.Diagonal.Codec.Emits.comp_s845`, `OAI.NumberTheory.Transcendence.Tensor.Diagonal.Codec.Emits.congr_s845`, `OAI.NumberTheory.Transcendence.Tensor.Diagonal.Codec.Emits.dense_s845`, `OAI.NumberTheory.Transcendence.Tensor.Diagonal.Codec.Emits.eval_s845`, `OAI.NumberTheory.Transcendence.Tensor.Diagonal.Codec.Emits.ite_s845`, `OAI.NumberTheory.Transcendence.Tensor.Diagonal.Codec.Emits.mono_s845`, `OAI.NumberTheory.Transcendence.Tensor.Diagonal.Codec.Emits.neg_s845`, `OAI.NumberTheory.Transcendence.Tensor.Diagonal.Codec.Emits.optionElim_s845`, `OAI.NumberTheory.Transcendence.Tensor.Diagonal.Codec.Emits.single_s845`, `OAI.NumberTheory.Transcendence.Tensor.Diagonal.Codec.Emits.sumElim_s845`, `OAI.NumberTheory.Transcendence.Tensor.Diagonal.Codec.Emits.sum_s845`, `OAI.NumberTheory.Transcendence.Tensor.Diagonal.Codec.Emits.tag_s845`, `OAI.NumberTheory.Transcendence.Tensor.Diagonal.Codec.Emits.test_zero_s845`, `OAI.NumberTheory.Transcendence.Tensor.Diagonal.Codec.Emits.widen_s845`, `OAI.NumberTheory.Transcendence.Tensor.Diagonal.Codec.Emits.zero_s845`, `OAI.NumberTheory.Transcendence.Tensor.Diagonal.Codec.Fast.subtype_s845`, `OAI.NumberTheory.Transcendence.Tensor.Diagonal.Codec.Fast.widen_s845`, `OAI.NumberTheory.Transcendence.Tensor.Diagonal.Codec.easy_bool_iff_s845`, `OAI.NumberTheory.Transcendence.Tensor.Diagonal.Codec.fast_tiny_s845`, `OAI.NumberTheory.Transcendence.Tensor.Diagonal.Digits.add_s845`, `OAI.NumberTheory.Transcendence.Tensor.Diagonal.Digits.comp_s845`, `OAI.NumberTheory.Transcendence.Tensor.Diagonal.Digits.ite_s845`, `OAI.NumberTheory.Transcendence.Tensor.Diagonal.Digits.mul_s845`, `OAI.NumberTheory.Transcendence.Tensor.Diagonal.Digits.neg_s845`, `OAI.NumberTheory.Transcendence.Tensor.Diagonal.Digits.optionElim_s845`, `OAI.NumberTheory.Transcendence.Tensor.Diagonal.Digits.prod_sign_s845`, `OAI.NumberTheory.Transcendence.Tensor.Diagonal.Host.Cargo.test_step_s845`, `OAI.NumberTheory.Transcendence.Tensor.Diagonal.Host.assemblyStep_s845`, `OAI.NumberTheory.Transcendence.Tensor.Diagonal.Recut.mem_contents_s845`, `OAI.NumberTheory.Transcendence.Tensor.Diagonal.Recut.prod_contents_s845`, `OAI.NumberTheory.Transcendence.Tensor.Diagonal.Recut.total_contents_s845` and `OAI.NumberTheory.Transcendence.Tensor.Diagonal.Test.imp_s845`; the proofs of `OAI.NumberTheory.Transcendence.Tensor.Diagonal.Bit.sumElim_s845`, `OAI.NumberTheory.Transcendence.Tensor.Diagonal.Bit.widen_s845`, `OAI.NumberTheory.Transcendence.Tensor.Diagonal.BoundCore.le_of_zeros_s845`, `OAI.NumberTheory.Transcendence.Tensor.Diagonal.Codec.Easy.apply_s845`, `OAI.NumberTheory.Transcendence.Tensor.Diagonal.Codec.Easy.comp_s845`, `OAI.NumberTheory.Transcendence.Tensor.Diagonal.Codec.Easy.eq_const_s845`, `OAI.NumberTheory.Transcendence.Tensor.Diagonal.Codec.Easy.eq_s845`, `OAI.NumberTheory.Transcendence.Tensor.Diagonal.Codec.Easy.gate_digits_s845`, `OAI.NumberTheory.Transcendence.Tensor.Diagonal.Codec.Easy.gate_easy_s845`, `OAI.NumberTheory.Transcendence.Tensor.Diagonal.Codec.Easy.gate_test_s845`, `OAI.NumberTheory.Transcendence.Tensor.Diagonal.Codec.Easy.optionMap_s845`, `OAI.NumberTheory.Transcendence.Tensor.Diagonal.Codec.Easy.order_le_s845`, `OAI.NumberTheory.Transcendence.Tensor.Diagonal.Codec.Easy.order_lt_s845`, `OAI.NumberTheory.Transcendence.Tensor.Diagonal.Codec.Easy.prod_s845`, `OAI.NumberTheory.Transcendence.Tensor.Diagonal.Codec.Easy.some_s845`, `OAI.NumberTheory.Transcendence.Tensor.Diagonal.Codec.Easy.val_s845`, `OAI.NumberTheory.Transcendence.Tensor.Diagonal.Codec.Emits.add_s845`, `OAI.NumberTheory.Transcendence.Tensor.Diagonal.Codec.Emits.bound_two_s845`, `OAI.NumberTheory.Transcendence.Tensor.Diagonal.Codec.Emits.comp_s845`, `OAI.NumberTheory.Transcendence.Tensor.Diagonal.Codec.Emits.congr_s845`, `OAI.NumberTheory.Transcendence.Tensor.Diagonal.Codec.Emits.dense_s845`, `OAI.NumberTheory.Transcendence.Tensor.Diagonal.Codec.Emits.eval_s845`, `OAI.NumberTheory.Transcendence.Tensor.Diagonal.Codec.Emits.ite_s845`, `OAI.NumberTheory.Transcendence.Tensor.Diagonal.Codec.Emits.mono_s845`, `OAI.NumberTheory.Transcendence.Tensor.Diagonal.Codec.Emits.neg_s845`, `OAI.NumberTheory.Transcendence.Tensor.Diagonal.Codec.Emits.optionElim_s845`, `OAI.NumberTheory.Transcendence.Tensor.Diagonal.Codec.Emits.single_s845`, `OAI.NumberTheory.Transcendence.Tensor.Diagonal.Codec.Emits.sumElim_s845`, `OAI.NumberTheory.Transcendence.Tensor.Diagonal.Codec.Emits.sum_s845`, `OAI.NumberTheory.Transcendence.Tensor.Diagonal.Codec.Emits.tag_s845`, `OAI.NumberTheory.Transcendence.Tensor.Diagonal.Codec.Emits.test_zero_s845`, `OAI.NumberTheory.Transcendence.Tensor.Diagonal.Codec.Emits.widen_s845`, `OAI.NumberTheory.Transcendence.Tensor.Diagonal.Codec.Emits.zero_s845`, `OAI.NumberTheory.Transcendence.Tensor.Diagonal.Codec.Fast.subtype_s845`, `OAI.NumberTheory.Transcendence.Tensor.Diagonal.Codec.Fast.widen_s845`, `OAI.NumberTheory.Transcendence.Tensor.Diagonal.Codec.easy_bool_iff_s845`, `OAI.NumberTheory.Transcendence.Tensor.Diagonal.Codec.fast_tiny_s845`, `OAI.NumberTheory.Transcendence.Tensor.Diagonal.Digits.add_s845`, `OAI.NumberTheory.Transcendence.Tensor.Diagonal.Digits.comp_s845`, `OAI.NumberTheory.Transcendence.Tensor.Diagonal.Digits.ite_s845`, `OAI.NumberTheory.Transcendence.Tensor.Diagonal.Digits.mul_s845`, `OAI.NumberTheory.Transcendence.Tensor.Diagonal.Digits.neg_s845`, `OAI.NumberTheory.Transcendence.Tensor.Diagonal.Digits.optionElim_s845`, `OAI.NumberTheory.Transcendence.Tensor.Diagonal.Digits.prod_sign_s845`, `OAI.NumberTheory.Transcendence.Tensor.Diagonal.Recut.mem_contents_s845`, `OAI.NumberTheory.Transcendence.Tensor.Diagonal.Recut.prod_contents_s845`, `OAI.NumberTheory.Transcendence.Tensor.Diagonal.Recut.total_contents_s845` and `OAI.NumberTheory.Transcendence.Tensor.Diagonal.Test.imp_s845`.
-- source:
--   OpenAI, Vojta's conjecture and strong Bombieri-Lang, OpenAI Math Release, December 11, 2026, https://github.com/openai/math (result family 383; paper: https://github.com/openai/math/blob/0a7d702ba75db81ba09de7600adeefcd637588c1/preprints/Vojtas-conjecture-and-strong-Bombieri-Lang-December-11-2026/paper.pdf; Apache License 2.0); definitions carved from lean/OAI/NumberTheory at commit 0a7d702

import Mathlib.Algebra.BigOperators.Fin
import Mathlib.Algebra.BigOperators.Finprod
import Mathlib.Algebra.BigOperators.Group.Finset.Basic
import Mathlib.Algebra.BigOperators.Intervals
import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Algebra.Category.Grp.Basic
import Mathlib.Algebra.Field.Rat
import Mathlib.Algebra.Module.LinearMap.Defs
import Mathlib.Algebra.Module.Pi
import Mathlib.Algebra.MvPolynomial.Basic
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Algebra.Order.BigOperators.GroupWithZero.Finset
import Mathlib.Algebra.Order.BigOperators.Ring.Finset
import Mathlib.Algebra.Order.Ring.Nat
import Mathlib.Algebra.Ring.Fin
import Mathlib.AlgebraicGeometry.AffineTransitionLimit
import Mathlib.AlgebraicGeometry.Morphisms.Affine
import Mathlib.AlgebraicGeometry.Morphisms.FinitePresentation
import Mathlib.Analysis.CStarAlgebra.ContinuousFunctionalCalculus.Order
import Mathlib.Analysis.CStarAlgebra.ContinuousFunctionalCalculus.Range
import Mathlib.Analysis.CStarAlgebra.GelfandNaimarkSegal
import Mathlib.Analysis.CStarAlgebra.Hom
import Mathlib.Analysis.Complex.Circle
import Mathlib.Analysis.Distribution.SchwartzSpace.Basic
import Mathlib.Analysis.InnerProductSpace.Positive
import Mathlib.Analysis.InnerProductSpace.StarOrder
import Mathlib.Analysis.Matrix.Order
import Mathlib.Analysis.Normed.Algebra.Spectrum
import Mathlib.Analysis.VonNeumannAlgebra.Basic
import Mathlib.CategoryTheory.Filtered.Final
import Mathlib.CategoryTheory.Limits.Comma
import Mathlib.CategoryTheory.MorphismProperty.Limits
import Mathlib.Combinatorics.SimpleGraph.Paths
import Mathlib.Combinatorics.Young.YoungDiagram
import Mathlib.Data.Fin.Tuple.Basic
import Mathlib.Data.Fin.Tuple.Sort
import Mathlib.Data.Fin.VecNotation
import Mathlib.Data.Finite.Prod
import Mathlib.Data.Finite.Sigma
import Mathlib.Data.Finite.Sum
import Mathlib.Data.Fintype.Basic
import Mathlib.Data.Fintype.BigOperators
import Mathlib.Data.Fintype.Powerset
import Mathlib.Data.Int.Bitwise
import Mathlib.Data.Int.Interval
import Mathlib.Data.List.Nodup
import Mathlib.Data.List.OfFn
import Mathlib.Data.Multiset.Fintype
import Mathlib.Data.Nat.Basic
import Mathlib.Data.Nat.Bitwise
import Mathlib.Data.Nat.Factorial.Basic
import Mathlib.Data.Nat.Log
import Mathlib.Data.Nat.Squarefree
import Mathlib.Data.Prod.Lex
import Mathlib.Data.Real.Basic
import Mathlib.Data.Set.Finite.Range
import Mathlib.FieldTheory.IntermediateField.Adjoin.Basic
import Mathlib.FieldTheory.IsAlgClosed.Basic
import Mathlib.Geometry.Manifold.IsManifold.Basic
import Mathlib.GroupTheory.FreeGroup.Basic
import Mathlib.LinearAlgebra.FiniteDimensional.Lemmas
import Mathlib.LinearAlgebra.TensorProduct.Basic
import Mathlib.Logic.Equiv.Fin.Basic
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
import Mathlib.Order.BooleanAlgebra.Basic
import Mathlib.Order.Filter.AtTopBot.Basic
import Mathlib.Order.Filter.AtTopBot.Defs
import Mathlib.Order.MinMax
import Mathlib.Probability.Distributions.Gaussian.Multivariate
import Mathlib.Probability.HasLaw
import Mathlib.Probability.Kernel.CompProdEqIff
import Mathlib.Probability.Kernel.Composition.AbsolutelyContinuous
import Mathlib.Probability.Kernel.Composition.MeasureComp
import Mathlib.Probability.Kernel.CondDistrib
import Mathlib.Probability.Kernel.Defs
import Mathlib.Probability.Kernel.RadonNikodym
import Mathlib.Probability.Kernel.WithDensity
import Mathlib.RingTheory.Algebraic.Basic
import Mathlib.RingTheory.FiniteType
import Mathlib.RingTheory.Localization.Away.Basic
import Mathlib.RingTheory.Valuation.ValuationSubring
import Mathlib.SetTheory.Cardinal.Finite
import Mathlib.SetTheory.Cardinal.NatCard
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring
import Mathlib.Topology.Algebra.LinearMapCompletion
import Mathlib.Topology.Spectral.Basic
import Mathlib.Topology.Spectral.ConstructibleTopology

section
-- module Solutions.OAIQ845VU.Transcendence_Geo_Limit_Defs
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

/-!
# Inverse limits for spreading

A `Tower I` is a diagram of schemes indexed by a preorder, typically with top (apex).
For applications `I` has directed nonempty stages (all indices other than top),
and we take a good tower: qcqs, affine transition maps, apex limiting.
`stages I` is the filter on `I` for "eventually" (tails, *including* apex).
For example take `I = WithTop ℕ`, or one of its tails.

A morphism property `Spreads` if for a cartesian family of fp maps, holding at
the apex implies holding eventually.
-/

section
noncomputable section

open Filter CategoryTheory Limits AlgebraicGeometry

namespace OAI.NumberTheory.Transcendence.Spread

universe u

/-- A diagram of schemes indexed contravariantly by a preorder. -/
structure Tower (I : Type u) [Preorder I] where
  obj : I → Scheme.{u}
  map : ∀ {i j : I}, i ≤ j → (obj j ⟶ obj i)
  map_refl (i : I) : map (le_refl i) = 𝟙 _
  map_comp {i j k : I} (hij : i ≤ j) (hjk : j ≤ k) :
    map hjk ≫ map hij = map (hij.trans hjk)

variable {I J : Type u} [Preorder I] [Preorder J]

namespace Tower

attribute [simp] map_refl
attribute [reassoc (attr := simp)] map_comp

variable (X Y : Tower I) {Z : Tower I}

/-- Precompose. -/
@[implicit_reducible] def reindex (r : J → I) (hr : Monotone r) : Tower J where
  obj j := X.obj (r j)
  map h := X.map (hr h)
  map_refl _ := X.map_refl _
  map_comp _ _ := X.map_comp _ _

@[simp] lemma reindex_obj (r : J → I) (hr : Monotone r) (j : J) :
    (X.reindex r hr).obj j = X.obj (r j) := rfl

@[simp] lemma reindex_map (r : J → I) (hr : Monotone r) {i j} (h : i ≤ j) :
    (X.reindex r hr).map h = X.map (hr h) := rfl

/-- Constant tower. -/
@[implicit_reducible] def const (I : Type u) [Preorder I] (A : Scheme.{u}) : Tower I where
  obj _ := A
  map _ := 𝟙 A
  map_refl _ := rfl
  map_comp _ _ := Category.id_comp _

@[simp] lemma const_obj (A : Scheme.{u}) (i : I) : (const I A).obj i = A := rfl
@[simp] lemma const_map (A : Scheme.{u}) {i j : I} (h : i ≤ j) :
    (const I A).map h = 𝟙 A := rfl

/-- A natural transformation. -/
def Natural (f : ∀ i, X.obj i ⟶ Y.obj i) : Prop :=
  ∀ ⦃i j⦄ (h : i ≤ j), X.map h ≫ f i = f j ≫ Y.map h

/-- A cartesian natural transformation. -/
def Cartesian (f : ∀ i, X.obj i ⟶ Y.obj i) : Prop :=
  ∀ ⦃i j⦄ (h : i ≤ j), IsPullback (X.map h) (f j) (f i) (Y.map h)

section
variable {X Y} {f : ∀ i, X.obj i ⟶ Y.obj i} {g : ∀ i, Y.obj i ⟶ Z.obj i} {i j : I}

@[reassoc] lemma Natural.w (hf : X.Natural Y f) (h : i ≤ j) :
    X.map h ≫ f i = f j ≫ Y.map h := hf h

@[reassoc] lemma Cartesian.w (hf : X.Cartesian Y f) (h : i ≤ j) :
    X.map h ≫ f i = f j ≫ Y.map h := (hf h).w

lemma Cartesian.natural (hf : X.Cartesian Y f) : X.Natural Y f :=
  fun _ _ h ↦ hf.w h

lemma Natural.comp (hf : X.Natural Y f) (hg : Y.Natural Z g) :
    X.Natural Z (fun i => f i ≫ g i) := by
  intro i j h
  rw [hf.w_assoc h, hg.w h, Category.assoc]

lemma Cartesian.comp (hf : X.Cartesian Y f) (hg : Y.Cartesian Z g) :
    X.Cartesian Z (fun i => f i ≫ g i) :=
  fun _ _ h ↦ (hf h).paste_vert (hg h)

lemma Natural.cartesian (hf : X.Natural Y f)
    (hg : Y.Cartesian Z g) (hfg : X.Cartesian Z (fun i => f i ≫ g i)) :
    X.Cartesian Y f :=
  fun _ _ h ↦ (hfg h).of_bot (hf h) (hg h)

lemma Natural.cartesian_of_comp_eq (hf : X.Natural Y f)
    (hg : Y.Cartesian Z g) {a : ∀ i, X.obj i ⟶ Z.obj i} (ha : X.Cartesian Z a)
    (e : ∀ i, f i ≫ g i = a i) :
    X.Cartesian Y f :=
  hf.cartesian hg ((funext e).symm ▸ ha)

lemma cartesian_id (X : Tower I) : X.Cartesian X (fun _ => 𝟙 _) :=
  fun _ _ _ ↦ .of_vert_isIso ⟨by simp⟩

lemma Natural.reindex (hf : X.Natural Y f) (r : J → I) (hr : Monotone r) :
    (X.reindex r hr).Natural (Y.reindex r hr) (fun i => f (r i)) :=
  fun _ _ h ↦ hf (hr h)

lemma Cartesian.reindex (hf : X.Cartesian Y f) (r : J → I) (hr : Monotone r) :
    (X.reindex r hr).Cartesian (Y.reindex r hr) (fun i => f (r i)) :=
  fun _ _ h ↦ hf (hr h)

end

end Tower

end OAI.NumberTheory.Transcendence.Spread
end
end
end

section
-- module Solutions.OAIQ845VU.Transcendence_Geo_Limit_Base
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

/-! # Good towers: reindexing, cartesian change, morphism descent -/

section
noncomputable section
open Filter CategoryTheory Limits AlgebraicGeometry

namespace OAI.NumberTheory.Transcendence.Spread.Tower
universe u
variable {I J : Type u} [Preorder I] [Preorder J] [OrderTop I] [OrderTop J]

variable (X : Tower I)

section

variable {i : I}

/-- Tail of indices including apex. -/
@[ext] structure After (hi : i ≠ ⊤) where
  val : I
  le : i ≤ val

namespace After
variable {hi : i ≠ ⊤}

instance instPreorder : Preorder (After hi) := .lift val

lemma le_iff {a b : After hi} : a ≤ b ↔ a.val ≤ b.val := Iff.rfl

lemma mono : Monotone (val (hi := hi)) := fun _ _ h => h

instance instOrderTop : OrderTop (After hi) where
  top := ⟨⊤, le_top⟩
  le_top _ := le_iff.mpr le_top

instance instOrderBot : OrderBot (After hi) where
  bot := ⟨i, le_rfl⟩
  bot_le a := a.le

@[simp] lemma val_top : (⊤ : After hi).val = ⊤ := rfl
@[simp] lemma val_bot : (⊥ : After hi).val = i := rfl

@[simp] lemma val_eq_top {a : After hi} : a.val = ⊤ ↔ a = ⊤ :=
  ⟨fun h => After.ext h, fun h => congrArg val h⟩

lemma ne {a : After hi} (ha : a ≠ ⊤) : a.val ≠ ⊤ := fun h => ha (After.ext h)

lemma bot_ne : (⊥ : After hi) ≠ ⊤ := fun h => hi (congrArg val h)

end After

end

end OAI.NumberTheory.Transcendence.Spread.Tower
end
end
end

section
-- module Solutions.OAIQ845VU.Transcendence_Geo_Limit_Rings
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

/-! # Direct limits of rings and corresponding towers -/

section
noncomputable section
open Filter CategoryTheory Limits AlgebraicGeometry

namespace OAI.NumberTheory.Transcendence.Spread
universe u
variable {I J : Type u} [Preorder I] [Preorder J]

/-- Covariant system of rings. -/
structure RingTower (I : Type u) [Preorder I] where
  obj : I → CommRingCat.{u}
  map : ∀ {i j : I}, i ≤ j → (obj i ⟶ obj j)
  map_refl (i : I) : map (le_refl i) = 𝟙 _
  map_comp {i j k : I} (hij : i ≤ j) (hjk : j ≤ k) :
    map hij ≫ map hjk = map (hij.trans hjk)

namespace RingTower

attribute [simp] map_refl
attribute [reassoc (attr := simp)] map_comp

variable (R : RingTower I)

@[simp] lemma map_map {i j k : I} (hij : i ≤ j) (hjk : j ≤ k) (x : R.obj i) :
    R.map hjk (R.map hij x) = R.map (hij.trans hjk) x :=
  ConcreteCategory.congr_hom (R.map_comp ..) x

end RingTower

end OAI.NumberTheory.Transcendence.Spread
end
end
end

section
-- module Solutions.OAIQ845VU.Transcendence_Geo_Limit_Examples
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

/-!
# Example towers

* `fg`: algebra as union of finitely generated subalgebras
* `alg`: field extension as union of intermediate fields, finite-dimensional
  in case of an algebraic extension (e.g. algebraic numbers from number fields)
* `localizeAlong`: sequence of localizations away from single elements
* `localize`: localization at a submonoid
* `factorial`: localize away from `n!` (e.g. approximating a number field
  by localizations of the ring of integers)
-/

section
noncomputable section

open CategoryTheory

namespace OAI.NumberTheory.Transcendence.Spread.RingTower

universe u

section Localization
open IsLocalization.Away

variable {R : Type*} [CommRing R]
variable {I : Type u} [Preorder I] (s : I → R)
  (hs : ∀ ⦃i j⦄, i ≤ j → s i ∣ s j)
  (B : I → Type u) [∀ i, CommRing (B i)] [∀ i, Algebra R (B i)]
  [∀ i, IsLocalization.Away (s i) (B i)]
  (A : Type u) [CommRing A] [Algebra R A]
  (hu : ∀ i, IsUnit (algebraMap R A (s i)))

omit [Preorder I] in
lemma isUnit_of_dvd_stage (t : R) {i : I} (h : t ∣ s i) :
    IsUnit (algebraMap R (B i) t) :=
  isUnit_of_dvd_unit (map_dvd _ h) (algebraMap_isUnit _)

end Localization

section Factorial

variable (R : Type) [CommRing R] (K : Type) [Field K] [CharZero K] [Algebra R K]

lemma factorial_unit (n : ℕ) : IsUnit (algebraMap R K (n.factorial : R)) := by
  rw [map_natCast]
  exact isUnit_iff_ne_zero.mpr (Nat.cast_ne_zero.mpr n.factorial_ne_zero)

end Factorial

end OAI.NumberTheory.Transcendence.Spread.RingTower
end
end
end

section
-- module Solutions.OAIQ845VU.Transcendence_Geo_Spectral_Basic
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

/-!
# Spectral spaces via ultrafilters

Helpers for spectral spaces and their inverse limits. In a spectral space each
ultrafilter has a unique limit in the patch (constructible) topology, characterized
by compact opens. Conversely one can show a space is spectral by exhibiting would-be
patch limits satisfying this characterization at least on a subbasis.

This elementwise presentation is also handy to show a patch-closed subset or an
inverse limit is spectral. We offer a basic API for patch-closed sets, always on the
same carrier to limit the amount of type-changing.

We work primarily over spectral spaces (can localize on the base first).
-/

section
noncomputable section

open Topology TopologicalSpace Set Filter

namespace OAI.NumberTheory.Transcendence.Spectral

variable {X Y Z : Type*} [TopologicalSpace X] [TopologicalSpace Y] [TopologicalSpace Z]

theorem compactSpace_constructibleTopology [SpectralSpace X] :
    @CompactSpace X (constructibleTopology X) :=
  @Function.Surjective.compactSpace _ _ _ (constructibleTopology X) _
    (WithTopology.continuous_ofTopology _) compactSpace_withConstructibleTopology
    (WithTopology.ofTopology_surjective _)

/-- Patch-topology limit. -/
def lim (u : Ultrafilter X) : X :=
  @Ultrafilter.lim _ (constructibleTopology X) u

section subbasis

variable {B : Set (Set X)}

theorem le_nhds_iff_subbasis (hB : ‹TopologicalSpace X› = generateFrom B)
    {x : X} {F : Filter X} :
    F ≤ 𝓝 x ↔ ∀ s ∈ B, x ∈ s → s ∈ F := by
  rw [hB, nhds_generateFrom]
  simp only [le_iInf_iff, Set.mem_ofPred_eq, le_principal_iff]
  exact ⟨fun h s hs hx => h s ⟨hx, hs⟩, fun h s ⟨hx, hs⟩ => h s hs hx⟩

theorem specializes_iff_subbasis (hB : ‹TopologicalSpace X› = generateFrom B)
    {x y : X} :
    x ⤳ y ↔ ∀ s ∈ B, y ∈ s → x ∈ s :=
  ⟨fun h s hs => h.mem_open (by rw [hB]; exact isOpen_generateFrom_of_mem hs),
   fun h => (le_nhds_iff_subbasis hB).mpr fun s hs hy =>
    (le_nhds_iff_subbasis hB).mp le_rfl s hs (h s hs hy)⟩

end subbasis

/-! ## Patch-closed sets -/

/-- Closed for the constructible topology. -/
def IsPatchClosed (s : Set X) : Prop := IsClosed[constructibleTopology X] s

theorem isPatchClosed_iInter {ι : Sort*} {s : ι → Set X} (h : ∀ i, IsPatchClosed (s i)) :
    IsPatchClosed (⋂ i, s i) :=
  @isClosed_iInter _ _ (constructibleTopology X) _ h

theorem IsPatchClosed.inter {s t : Set X} (hs : IsPatchClosed s) (ht : IsPatchClosed t) :
    IsPatchClosed (s ∩ t) :=
  @IsClosed.inter _ _ _ (constructibleTopology X) hs ht

theorem IsPatchClosed.union {s t : Set X} (hs : IsPatchClosed s) (ht : IsPatchClosed t) :
    IsPatchClosed (s ∪ t) :=
  @IsClosed.union _ _ _ (constructibleTopology X) hs ht

end OAI.NumberTheory.Transcendence.Spectral
end
end
end

section
-- module Solutions.OAIQ845VU.Transcendence_Tensor_Diagonal_Scale
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

/-!
# Scale book for the modular tensor-network diagonal

One centralized parameter hierarchy. Towers and all budgets are natural
numbers. We are free to take `T` arbitrarily large. A compression will take
`T` rounds; `B i` denotes `2^(i*T)`; `L` is log number of processors;
`N` is number of processors; `n` is slots per cable. Typically a bound
polynomial in `n` is written as a `B` budget with an index somewhat larger
than `peak`, while a "low-degree" polynomial bound in `L` loses very
little on the `peak` scale. The parameters have extreme slack.

Even when using very large *concrete* budget indices in Lean we intend
*symbolic* manipulations (e.g. `B_add`). In particular avoid explicit
`x ^ d` for concrete huge `d`!
-/

section

namespace OAI.NumberTheory.Transcendence.Tensor.Diagonal

/-- Top index of interest (cable volume). -/
def peak : ℕ := 10^1000

/-- Exponent budget to gain by sparsification. -/
def gap : ℕ := 10^900

/-- A faraway constant; convenience for generic order-of-growth estimates. -/
def horizon : ℕ := 10^5000

structure Scale where
  T : ℕ
  B : ℕ → ℕ
  B_eq (i) : B i = 2^(i*T)
  far : ℕ
  far_large : horizon ≤ far
  T_large : far < T
  T_small : T ^ far < B 1

namespace Scale

variable (s : Scale)

abbrev n := s.B peak
abbrev L := s.B 1000000
def N := 2 ^ s.L
abbrev pid := Fin s.L → Bool
abbrev Input := s.pid → Bool
abbrev D := s.N ^ 2

theorem horizon_lt_T : horizon < s.T :=
  s.far_large.trans_lt s.T_large

theorem T_pos : 0 < s.T := Nat.zero_le _ |>.trans_lt s.T_large

theorem B_zero : s.B 0 = 1 := by rw [s.B_eq, Nat.zero_mul, Nat.pow_zero]

theorem B_one : s.B 1 = 2^s.T := by rw [s.B_eq, Nat.one_mul]

theorem B_pos (i : ℕ) : 0 < s.B i := s.B_eq i ▸ Nat.pow_pos (by decide)


theorem B_add (i j : ℕ) : s.B (i+j) = s.B i * s.B j := by
  rw [s.B_eq, s.B_eq i, s.B_eq j, Nat.add_mul, Nat.pow_add]

theorem B_mul (i j : ℕ) : s.B (i*j) = s.B i ^ j := by
  rw [s.B_eq, s.B_eq i, ← Nat.pow_mul, Nat.mul_assoc, Nat.mul_comm j s.T, ← Nat.mul_assoc]

theorem B_strictMono : StrictMono s.B := by
  intro i j h
  rw [s.B_eq i, s.B_eq j]
  exact Nat.pow_lt_pow_right (by decide) ((Nat.mul_lt_mul_right s.T_pos).mpr h)

theorem B_mono : Monotone s.B := s.B_strictMono.monotone

theorem n_pos : 0 < s.n := s.B_pos _

theorem N_pos : 0 < s.N := Nat.pow_pos (by decide)

theorem B_far_lt_N : s.B s.far < s.N := by
  rw [s.B_eq]
  apply Nat.pow_lt_pow_right (by decide)
  calc
    s.far * s.T < s.B 1 * s.B 1 := by
      have ht : s.T < s.B 1 := s.B_one ▸ Nat.lt_two_pow_self
      exact (Nat.mul_le_mul_right s.T s.T_large.le).trans_lt (Nat.mul_self_lt_mul_self ht)
    _ ≤ s.L := by rw [← s.B_add]; exact s.B_mono (by decide)

end Scale
end OAI.NumberTheory.Transcendence.Tensor.Diagonal
end
end

section
-- module Solutions.OAIQ845VU.Transcendence_Tensor_Diagonal_BoundCore
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

/-!
Lemmas for the `diag_bound` tactic. Internal use only.
-/

section

namespace OAI.NumberTheory.Transcendence.Tensor.Diagonal.BoundCore

structure G where
  n : ℕ
  b : ℕ
  t : ℕ
  c : ℕ
deriving BEq, Repr, Inhabited

@[expose]
def dom (a b : G) : Bool :=
  decide (a.c = 0 ∧ b.c > 0 ∨
    b.c > 0 ∧ (
      a.n < b.n ∧ a.b < horizon ∧ a.t < horizon ∧ a.c ≤ horizon ∨
      a.n = b.n ∧ (
        a.b < b.b ∧ a.t < horizon ∧ a.c ≤ horizon ∨
        a.b = b.b ∧ (
          a.t < b.t ∧ a.c ≤ horizon ∨
          a.t = b.t ∧ a.c < b.c))))

noncomputable section

variable (s : Scale)

/-- The monomial denoted by a grade. Irreducible, to prevent attempts
to evaluate enormous powers during definitional equality checks. -/
opaque evalBundle : {f : G → ℕ // ∀ g, f g = g.c * s.T^g.t * s.B g.b * s.N^g.n} :=
  ⟨_, fun _ => rfl⟩

def v (g : G) : ℕ := (evalBundle s).val g

theorem v_eq (g : G) : v s g = g.c * s.T^g.t * s.B g.b * s.N^g.n :=
  (evalBundle s).property g

theorem jump {x y z i j : ℕ} (h : x < z) (hy : 0 < y) (hij : i < j) :
    x * z^i < y * z^j := by
  have hz : 0 < z := Nat.zero_le _ |>.trans_lt h
  calc
    _ < z * z^i := Nat.mul_lt_mul_of_pos_right h (Nat.pow_pos hz)
    _ = z^(i+1) := (pow_succ' ..).symm
    _ ≤ z^j := Nat.pow_le_pow_right hz hij
    _ ≤ _ := Nat.le_mul_of_pos_left _ hy

theorem jumpB {x y i j : ℕ} (h : x < s.B 1) (hy : 0 < y) (hij : i < j) :
    x * s.B i < y * s.B j := by
  convert jump h hy hij using 1 <;> first | (with_reducible_and_instances rfl) | (rw [← s.B_mul, Nat.one_mul])

theorem auxT {t c : ℕ} (ht : t < horizon) (hc : c ≤ horizon) :
    c * s.T^t < s.B 1 := by
  have h := jump (hc.trans_lt s.horizon_lt_T) (Nat.zero_lt_one) (ht.trans_le s.far_large)
  rw [Nat.one_mul] at h
  exact h.trans s.T_small

theorem auxN {t c b : ℕ} (hb : b < horizon) (ht : t < horizon) (hc : c ≤ horizon) :
    c * s.T^t * s.B b < s.N := by
  have h := jumpB s (auxT s ht hc) (Nat.zero_lt_one) (hb.trans_le s.far_large)
  rw [Nat.one_mul] at h
  exact h.trans s.B_far_lt_N

theorem lt_of_dom (a b : G) (h : dom a b = true) : v s a < v s b := by
  rw [v_eq, v_eq]
  have hbn : 0 < s.N ^ b.n := Nat.pow_pos s.N_pos
  have hbb : 0 < s.B b.b := s.B_pos _
  have hbt : 0 < s.T ^ b.t := Nat.pow_pos s.T_pos
  simp only [dom, decide_eq_true_eq] at h
  rcases h with ⟨hac,hbc⟩ | ⟨hbc,h⟩
  · rw [hac, Nat.zero_mul, Nat.zero_mul, Nat.zero_mul]
    exact Nat.mul_pos (Nat.mul_pos (Nat.mul_pos hbc hbt) hbb) hbn
  rcases h with ⟨hn,hb,ht,hc⟩ | ⟨hn,h⟩
  · exact jump (auxN s hb ht hc) (Nat.mul_pos (Nat.mul_pos hbc hbt) hbb) hn
  rw [hn]
  refine Nat.mul_lt_mul_of_pos_right ?_ hbn
  rcases h with ⟨hb,ht,hc⟩ | ⟨hb,h⟩
  · exact jumpB s (auxT s ht hc) (Nat.mul_pos hbc hbt) hb
  rw [hb]
  refine Nat.mul_lt_mul_of_pos_right ?_ hbb
  rcases h with ⟨ht,hc⟩ | ⟨ht,hc⟩
  · exact jump (hc.trans_lt s.horizon_lt_T) hbc ht
  rw [ht]
  exact Nat.mul_lt_mul_of_pos_right hc hbt

theorem v_lit (c : ℕ) : c = v s ⟨0,0,0,c⟩ := by simp [v_eq, s.B_zero]
theorem v_T : s.T = v s ⟨0,0,1,1⟩ := by simp [v_eq, s.B_zero]
theorem v_B (b : ℕ) : s.B b = v s ⟨0,b,0,1⟩ := by simp [v_eq]

@[expose] def G.mul (a b : G) : G :=
  ⟨a.n + b.n, a.b + b.b, a.t + b.t, a.c * b.c⟩

theorem v_mul (a b : G) : v s (a.mul b) = v s a * v s b := by
  simp only [v_eq, G.mul, s.B_add, Nat.pow_add]
  ac_rfl

@[expose] def G.pow (a : G) (k : ℕ) : G :=
  ⟨a.n * k, a.b * k, a.t * k, a.c ^ k⟩

theorem v_pow (a : G) (k : ℕ) : v s (a.pow k) = v s a ^ k := by
  simp only [v_eq, G.pow, s.B_mul, Nat.pow_mul, Nat.mul_pow]

@[expose] def G.coef (a : G) (c : ℕ) : G :=
  ⟨a.n,a.b,a.t,c⟩

theorem v_add (a : G) (p q : ℕ) :
    v s (a.coef (p+q)) = v s (a.coef p) + v s (a.coef q) := by
  simp only [v_eq, G.coef, Nat.add_mul]

@[expose] def R (up : Bool) (x y : ℕ) : Prop :=
  cond up (x ≤ y) (y ≤ x)

theorem R_of_eq (up : Bool) (x y : ℕ) (h : x = y) : R up x y := by
  cases up
  · exact Nat.le_of_eq h.symm
  · exact Nat.le_of_eq h

theorem R_trans (up : Bool) (x y z : ℕ) (h : R up x y) (h' : R up y z) : R up x z := by
  cases up
  · exact Nat.le_trans h' h
  · exact Nat.le_trans h h'

theorem R_mul (up : Bool) (x y : ℕ) (a b : G)
    (h : R up x (v s a)) (h' : R up y (v s b)) :
    R up (x*y) (v s (a.mul b)) := by
  rw [v_mul]
  cases up <;> exact Nat.mul_le_mul h h'

theorem R_pow (up : Bool) (x k : ℕ) (a : G)
    (h : R up x (v s a)) : R up (x^k) (v s (a.pow k)) := by
  rw [v_pow]
  cases up <;> exact Nat.pow_le_pow_left h _

theorem R_add (up : Bool) (x y : ℕ) (a : G) (p q : ℕ)
    (h : R up x (v s (a.coef p))) (h' : R up y (v s (a.coef q))) :
    R up (x+y) (v s (a.coef (p+q))) := by
  rw [v_add]
  cases up <;> exact Nat.add_le_add h h'

theorem R_two (up : Bool) (x y : ℕ) (h : R up x y) : R up (2^x) (2^y) := by
  cases up <;> exact Nat.pow_le_pow_right (by decide) h

theorem L_mul (up : Bool) (x y : ℕ) (a : G) (p q : ℕ)
    (h : R up x (2^(v s (a.coef p)))) (h' : R up y (2^(v s (a.coef q)))) :
    R up (x*y) (2^(v s (a.coef (p+q)))) := by
  rw [v_add, Nat.pow_add]
  cases up <;> exact Nat.mul_le_mul h h'

theorem L_pow (up : Bool) (x y : ℕ) (a b : G)
    (h : R up x (2^(v s a))) (h' : R up y (v s b)) :
    R up (x^y) (2^(v s (a.mul b))) := by
  rw [v_mul, Nat.pow_mul]
  have pos : 0 < 2^v s a := Nat.pow_pos (by decide)
  cases up
  · exact Nat.le_trans (Nat.pow_le_pow_right pos h') (Nat.pow_le_pow_left h _)
  · exact Nat.le_trans (Nat.pow_le_pow_left h _) (Nat.pow_le_pow_right pos h')

/-- Upper log estimate for a sum, with a common grade bound for both summands. -/
theorem L_add (x y p : ℕ) (h : x ≤ 2^p) (h' : y ≤ 2^p) : x+y ≤ 2^(p+1) := by
  rw [Nat.pow_succ, Nat.mul_two]
  exact Nat.add_le_add h h'

theorem L_N : s.N = 2^(v s ⟨0,1000000,0,1⟩) := by
  rw [← v_B]
  rfl

theorem L_B (b : ℕ) : s.B b = 2^(v s ⟨0,0,1,b⟩) := by
  simp [v_eq,s.B_zero]; exact s.B_eq b

theorem L_lit_lo (x z : ℕ)
    (h : decide (2^z ≤ x) = true) : 2^(v s ⟨0,0,0,z⟩) ≤ x := by
  rw [← v_lit]
  exact of_decide_eq_true h

theorem L_lit_hi (x z : ℕ)
    (h : decide (x ≤ 2^z) = true) : x ≤ 2^(v s ⟨0,0,0,z⟩) := by
  rw [← v_lit]
  exact of_decide_eq_true h

theorem two_lt {a b : ℕ} : a < b → 2^a < (2:ℕ)^b := Nat.pow_lt_pow_right (by decide)

end
end OAI.NumberTheory.Transcendence.Tensor.Diagonal.BoundCore
end
end

section
-- module Solutions.OAIQ845VU.Transcendence_Tensor_Diagonal_Near
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

/-!
# Scalar approximation modulo even integers

For the two-phase numerical diagonal in the crossing obstruction.
-/

section
noncomputable section

namespace OAI.NumberTheory.Transcendence.Tensor.Diagonal

/-- Closeness modulo 2 with given absolute error. -/
def Near (ε x y : ℝ) : Prop :=
  ∃ z : ℤ, |x - y - 2*z| ≤ ε

def err (n : ℕ) : ℝ := ((2 : ℝ)^n)⁻¹

@[simp] theorem err_zero : err 0 = 1 := by simp [err]

namespace Near

variable {ε δ x y z : ℝ}

@[symm] theorem symm (h : Near ε x y) : Near ε y x := by
  obtain ⟨i,hi⟩ := h
  refine ⟨-i, ?_⟩
  rw [Int.cast_neg, show y-x-2* -(i:ℝ) = -(x-y-2*i) by linarith, abs_neg]
  exact hi

end Near

end OAI.NumberTheory.Transcendence.Tensor.Diagonal
end
end
end

section
-- module Solutions.OAIQ845VU.Transcendence_Tensor_Diagonal_Clip
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

/-!
# Clipping a product of numerical expansions

Each factor has an exact expansion in short integer terms times powers
of two; exponents near or outside two cutoffs will be exceptional.
We need the exceptional factors to be sparse.

* Preliminary clipping below an input exponent, paid using a bound
  on the **whole** input.
* Truncate away products with too many low terms, paying a small error.
  Here it's crucial that we bound high terms only in aggregate with
  the ordinary terms (by subtraction).
* Clip positive **combined** exponents for free modulo 2.
* Thus even high terms are sparse in each surviving product.

See `clip_prod` and `Clip.high_bound`.
-/

section
noncomputable section
namespace OAI.NumberTheory.Transcendence.Tensor.Diagonal

variable {I : Type} [Fintype I]

open Finset

/-- Keep an expansion term if the input exponent wasn't too deep, not too many
factors are low, and the final exponent is nonpositive. -/
def Clip (B L w N : ℕ) (d : ℤ) (e : I → ℤ) : Prop :=
  -(L : ℤ)*w*N ≤ d ∧ B * #{i | 2*e i ≤ -(L : ℤ)*w} ≤ N ∧ d + ∑ i, e i ≤ 0

end OAI.NumberTheory.Transcendence.Tensor.Diagonal
end
end
end

section
-- module Solutions.OAIQ845VU.Transcendence_Tensor_Diagonal_DSL
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

/-!
# Bit constraints for witness graphs

This file sets up *bookkeeping* of bits needed to construct the little planar
graphs used in diagonalization. We track derived bits semantically (the Boolean
function on an arbitrary type of situations), with an inference rule allowing any
local combination below the width cutoff. Evidence describing one finite derivation
is all that will matter for turning the job into a graph.

This file defines `Makes` (many bits at once), `Bit` / `Test` / `Digits` (cost per
requested bit), and `Codec`, a record of what bits represent a structured value.
For an application, there is no obligation that a derived bit be correct outside
the domain of situations modeled. The separate hypothesis `Codec.Fast` asks for
testing wellformedness, on arbitrary bit strings. No dependence on table sizes
of local combinations, only on their width.

The specific semantic formalism lets the API handle partial functions and promised
inputs directly; existing network libraries about fixed fan-in or explicit addressed
programs would not give the same rules unchanged.
-/

section
noncomputable section

namespace OAI.NumberTheory.Transcendence.Tensor.Diagonal

open scoped Classical

variable {σ α : Type}

abbrev Signals (σ : Type) := Set (σ → Bool)

/-- Available bits (constants are available free of charge). -/
def available (S : Signals σ) : Signals σ :=
  S ∪ Set.range (fun b _ => b)

/-- `Makes w S k D`: derive all bits D from S in at most k steps, combining up to
`max 4 w` bits per step. -/
inductive Makes (w : ℕ) : Signals σ → ℕ → Signals σ → Prop
  | stop {S : Signals σ} {k} {D} (h : D ⊆ available S) : Makes w S k D
  | step {S : Signals σ} {k} {D} {n : ℕ} (hn : n ≤ max 4 w)
      (A : Fin n → σ → Bool) (hA : ∀ i, A i ∈ available S) (f : (Fin n → Bool) → Bool)
      (h : Makes w (insert (fun x => f (A · x)) S) k D) : Makes w S (k+1) D

def Bit (w : ℕ) (S : Signals σ) (k : ℕ) (b : σ → Bool) : Prop := Makes w S k {b}

def Test (w : ℕ) (S : Signals σ) (k : ℕ) (P : σ → Prop) : Prop :=
  Bit w S k (fun x => decide (P x))

def Digits (w : ℕ) (S : Signals σ) (k : ℕ) (z : σ → ℤ) : Prop :=
  ∀ i, Bit w S k (fun x => (z x).testBit i)

/-- Binary presentation of a type of legal labels. -/
structure Codec (α : Type) where
  idx : Type
  [finite : Finite idx]
  val : α → idx → Bool
  inj : Function.Injective val

attribute [instance] Codec.finite

/-- Raw bits. -/
def coords (I : Type) : Signals (I → Bool) :=
  Set.range fun i u => u i

namespace Codec

variable {β : Type} (c : Codec α)

def len : ℕ := Nat.card c.idx

/-- Encoder outputs. -/
def ofFn (x : σ → α) : Signals σ := Set.range fun i s => c.val (x s) i

def src : Signals α := c.ofFn id

/-- Cost per encoded bit of a label-valued function. -/
def Easy (w : ℕ) (S : Signals σ) (k : ℕ) (x : σ → α) : Prop :=
  ∀ i, Bit w S k (fun s => c.val (x s) i)

/-- Recognizable presentation at cost `k` and using at most `k` bits. -/
structure Fast (c : Codec α) (w k : ℕ) : Prop where
  len_le : c.len ≤ k
  test : Test w (coords c.idx) k (fun u => u ∈ Set.range c.val)

/-! ### Codecs -/

def word (I : Type) [Finite I] : Codec (I → Bool) where
  idx := I
  val := id
  inj := Function.injective_id

def bool : Codec Bool where
  idx := Unit
  val b _ := b
  inj _ _ h := congrFun h ()

def restrict (f : β → α) (hf : Function.Injective f) : Codec β where
  idx := c.idx
  val b := c.val (f b)
  inj := c.inj.comp hf

def equiv (e : β ≃ α) : Codec β :=
  c.restrict _ e.injective

def subtype (p : α → Prop) : Codec {a // p a} :=
  c.restrict _ Subtype.val_injective

def prod (d : Codec β) : Codec (α × β) where
  idx := c.idx ⊕ d.idx
  val p := Sum.elim (c.val p.1) (d.val p.2)
  inj _ _ h :=
    Prod.ext
      (c.inj (funext fun i => congrFun h (.inl i)))
      (d.inj (funext fun j => congrFun h (.inr j)))

def pi {I : Type} [Finite I] {A : I → Type} (d : ∀ i, Codec (A i)) :
    Codec (∀ i, A i) where
  idx := Σ i, (d i).idx
  val x ij := (d ij.1).val (x ij.1) ij.2
  inj _ _ h := funext fun i => (d i).inj (funext fun j => congrFun h ⟨i, j⟩)

def option : Codec (Option α) where
  idx := Unit ⊕ c.idx
  val x := Sum.elim (fun _ => x.isSome) (Option.elim x (fun _ => false) c.val)
  inj := by
    intro x y h
    have he : x.isSome = y.isSome := congrFun h (.inl ())
    cases x <;> cases y
    · rfl
    · cases he
    · cases he
    · exact congrArg some (c.inj (funext fun i => congrFun h (.inr i)))

def sum (d : Codec β) : Codec (α ⊕ β) :=
  (c.option.prod d.option).restrict
    (Sum.elim (fun x => (some x, none)) (fun x => (none, some x))) (by
      rintro (x|x) (y|y) <;> simp)

end Codec

theorem finBit_hi {m i : ℕ} (x : Fin m) (hi : Nat.clog 2 m ≤ i) :
    x.val.testBit i = false :=
  Nat.testBit_lt_two_pow (x.isLt.trans_le ((Nat.clog_le_iff_le_pow (by decide)).mp hi))

def Codec.fin (m : ℕ) : Codec (Fin m) where
  idx := Fin (Nat.clog 2 m)
  val x i := x.val.testBit i
  inj x y h := by
    apply Fin.ext
    apply Nat.eq_of_testBit_eq
    intro i
    cases lt_or_ge i (Nat.clog 2 m) with
    | inl hi => exact congrFun h ⟨i, hi⟩
    | inr hi => rw [finBit_hi x hi, finBit_hi y hi]

def Codec.tiny (α : Type) [Finite α] : Codec α :=
  (Codec.fin (Nat.card α)).equiv (Finite.equivFin α)

abbrev Signed (n : ℕ) := {z : ℤ // z.natAbs ≤ 2^n}

theorem testBit_hi {x : ℤ} {n i : ℕ} (hx : x.natAbs ≤ 2^n) (hi : n < i) :
    x.testBit i = decide (x < 0) := by
  have h := hx.trans_lt (Nat.pow_lt_pow_right (by decide) hi)
  cases x with
  | ofNat x =>
    rw [decide_eq_false (not_lt_of_ge (show (0:ℤ) ≤ Int.ofNat x from Int.natCast_nonneg x))]
    exact Nat.testBit_lt_two_pow (show x < 2^i from h)
  | negSucc x =>
    have : x < 2^i := by omega
    simp [Int.testBit, Nat.testBit_lt_two_pow this]

def Codec.signed (n : ℕ) : Codec (Signed n) where
  idx := Fin (n+2)
  val z i := z.val.testBit i
  inj := by
    rintro ⟨x,hx⟩ ⟨y,hy⟩ h
    have eqm (i : ℕ) (hi : i < n+2) : x.testBit i = y.testBit i :=
      congrFun h ⟨i,hi⟩
    have hs : (x < 0) = (y < 0) := by
      have ht := eqm (n+1) (by omega)
      rw [testBit_hi hx (by omega), testBit_hi hy (by omega)] at ht
      simpa using ht
    have eq (i : ℕ) : x.testBit i = y.testBit i := by
      by_cases hi : i < n+2
      · exact eqm _ hi
      rw [testBit_hi hx (by omega), testBit_hi hy (by omega)]
      simp [hs]
    apply Subtype.ext
    change x = y
    cases x <;> cases y
    · exact congrArg _ (Nat.eq_of_testBit_eq eq)
    · rename_i x y; exact False.elim ((not_lt_of_ge (Int.natCast_nonneg x)) (hs.mpr (Int.negSucc_lt_zero _)))
    · rename_i x y; exact False.elim ((not_lt_of_ge (Int.natCast_nonneg y)) (hs.mp (Int.negSucc_lt_zero _)))
    · exact congrArg _ (Nat.eq_of_testBit_eq (fun i => by simpa [Int.testBit] using eq i))

theorem Codec.finite_dom (c : Codec α) : Finite α :=
  Finite.of_injective c.val c.inj

/-! ### Monotonicity and composition -/

variable {S D E : Signals σ} {w k : ℕ}

theorem available_sup (h : S ⊆ available D) : available S ⊆ available D := by
  rintro b (hb|hb)
  · exact h hb
  · exact .inr hb

theorem available_insert (A : Signals σ) (b : σ → Bool) :
    available (insert b A) = insert b (available A) := by
  ext
  simp only [available, Set.mem_union, Set.mem_insert_iff, or_assoc]

namespace Makes

theorem weaken (h : Makes w S k D) {w' k' : ℕ} {S' D' : Signals σ}
    (hw : w ≤ w') (hs : S ⊆ available S') (hk : k ≤ k')
    (hd : D' ⊆ D ∪ available S') : Makes w' S' k' D' := by
  induction h generalizing k' S' with
  | stop hd₀ =>
    exact .stop (hd.trans (Set.union_subset (hd₀.trans (available_sup hs)) (Set.Subset.refl _)))
  | step hn A hA f _ ih =>
    obtain _|k' := k'
    · omega
    apply step (hn.trans (max_le_max le_rfl hw)) A (fun i => available_sup hs (hA i)) f
    apply ih _ (Nat.le_of_succ_le_succ hk)
    · rw [available_insert]
      exact hd.trans (Set.union_subset_union_right _ (Set.subset_insert _ _))
    · rw [available_insert]
      exact Set.insert_subset_insert hs

theorem mono (h : Makes w S k D) {k' : ℕ} (hk : k ≤ k') : Makes w S k' D :=
  h.weaken le_rfl Set.subset_union_left hk Set.subset_union_left

theorem more (h : Makes w S k D) {S' : Signals σ} (hs : S ⊆ S') : Makes w S' k D :=
  h.weaken le_rfl (hs.trans Set.subset_union_left) le_rfl Set.subset_union_left

theorem sub (h : Makes w S k D) (he : E ⊆ D) : Makes w S k E :=
  h.weaken le_rfl Set.subset_union_left le_rfl (he.trans Set.subset_union_left)

theorem keep (h : Makes w S k D) : Makes w S k (S ∪ D) :=
  h.weaken le_rfl Set.subset_union_left le_rfl
    (Set.union_subset (Set.subset_union_left.trans Set.subset_union_right) Set.subset_union_left)

theorem refl : Makes w S k S := .stop Set.subset_union_left

theorem trans {k' : ℕ} (h : Makes w S k D) (g : Makes w D k' E) : Makes w S (k + k') E := by
  induction h with
  | stop hs =>
    exact g.weaken le_rfl hs (Nat.le_add_left ..) Set.subset_union_left
  | step hn A hA f _ ih =>
    rw [Nat.succ_add]
    exact step hn A hA f (ih g)

theorem union (h : Makes w S k D) {k' : ℕ} (g : Makes w S k' E) : Makes w S (k + k') (D ∪ E) :=
  h.keep.trans (((g.more Set.subset_union_left).keep).sub
    (Set.union_subset_union_left _ Set.subset_union_right))

theorem bit (h : Makes w S k D) {b : σ → Bool} (hb : b ∈ D) : Bit w S k b :=
  h.sub (Set.singleton_subset_iff.mpr hb)

end Makes

/-! ### Monotonicity for per-bit forms

For each of `Bit`, `Test`, `Digits`, `Codec.Easy`, the same names:
`mono` in cost, `widen` in gate arity, `more` inputs, `const`, `congr`, `after`
(postcompose a derivation). -/

namespace Bit
variable {b : σ → Bool}

theorem mono (h : Bit w S k b) {k' : ℕ} (hk : k ≤ k') : Bit w S k' b :=
  Makes.mono h hk

theorem const (a : Bool) : Bit w S k (fun _ => a) :=
  Makes.stop (Set.singleton_subset_iff.mpr (.inr ⟨a, rfl⟩))

theorem congr (h : Bit w S k b) {b' : σ → Bool} (he : ∀ s, b s = b' s) :
    Bit w S k b' :=
  (funext he : b = b') ▸ h

theorem after (h : Bit w D k b) {j : ℕ} (g : Makes w S j D) : Bit w S (j+k) b :=
  g.trans h

theorem input (hb : b ∈ S) : Bit w S k b :=
  Makes.refl.bit hb

theorem coord {I : Type} (i : I) : Bit w (coords I) k (fun u => u i) :=
  input ⟨i, rfl⟩

theorem src (c : Codec α) (i : c.idx) : Bit w c.src k (fun a => c.val a i) :=
  input ⟨i, rfl⟩

end Bit

namespace Test
variable {P : σ → Prop}

theorem mono (h : Test w S k P) {k' : ℕ} (hk : k ≤ k') : Test w S k' P :=
  Bit.mono h hk

theorem const (p : Prop) : Test w S k (fun _ => p) := Bit.const _

theorem congr (h : Test w S k P) {Q : σ → Prop} (he : ∀ s, P s ↔ Q s) : Test w S k Q :=
  (funext (fun s => propext (he s)) : P = Q) ▸ h

theorem bit (h : Test w S k P) [DecidablePred P] :
    Bit w S k (fun s => decide (P s)) :=
  Bit.congr h (by intro; exact decide_eq_decide.mpr Iff.rfl)

end Test

theorem Bit.test {b : σ → Bool} (h : Bit w S k b) : Test w S k (fun s => b s = true) :=
  h.congr (by intro s; simp)

namespace Digits
variable {x : σ → ℤ}

theorem mono (h : Digits w S k x) {k' : ℕ} (hk : k ≤ k') : Digits w S k' x :=
  fun i => (h i).mono hk

theorem const (a : ℤ) : Digits w S k (fun _ => a) := fun _ => Bit.const _

end Digits

namespace Codec.Easy
variable {c : Codec α} {x : σ → α}

theorem mono (h : c.Easy w S k x) {k' : ℕ} (hk : k ≤ k') : c.Easy w S k' x :=
  fun i => (h i).mono hk

theorem const (a : α) : c.Easy w S k (fun _ => a) := fun _ => Bit.const _

end Codec.Easy

theorem Codec.Easy.id (c : Codec α) : c.Easy w c.src k id := Bit.src c

namespace Codec.Fast
variable {c : Codec α}

theorem mono (h : c.Fast w k) {k' : ℕ} (hk : k ≤ k') : c.Fast w k' :=
  ⟨h.len_le.trans hk, h.test.mono hk⟩

end Codec.Fast

end OAI.NumberTheory.Transcendence.Tensor.Diagonal
end
end
end

section
-- module Solutions.OAIQ845VU.Transcendence_Tensor_Diagonal_DSLLogic
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

/-!
# Bit bookkeeping: Boolean calculus

This file provides composition rules for `Bit` and `Test`, quantifiers over
a finite type (or finset), and the indexing rules (`pull`, `comp`, `extend`).
Case splits combine potentially partial witnesses (`by_cases`, `cover`).
-/

section
noncomputable section

namespace OAI.NumberTheory.Transcendence.Tensor.Diagonal

open scoped Classical

variable {σ τ α β I : Type}
variable {S : Signals σ} {w k l m : ℕ}

/-! ### Parallel derivations -/

theorem Makes.iUnion [Finite I] {D : I → Signals σ} (h : ∀ i, Makes w S k (D i)) :
    Makes w S (Nat.card I * k) (⋃ i, D i) := by
  let := Fintype.ofFinite I
  have aux (a : Finset I) : Makes w S (a.card * k) (⋃ i ∈ a, D i) := by
    induction a using Finset.induction_on with
    | empty =>
      simp only [Finset.notMem_empty, Set.iUnion_of_empty, Set.iUnion_empty]
      exact Makes.stop (Set.empty_subset _)
    | @insert i a hi ih =>
      rw [Finset.card_insert_of_notMem hi, Nat.add_mul, Nat.one_mul, Nat.add_comm]
      simpa using (h i).union ih
  simpa [Nat.card_eq_fintype_card] using aux Finset.univ

theorem Makes.range [Finite I] {a : I → σ → Bool} (h : ∀ i, Bit w S k (a i)) :
    Makes w S (Nat.card I * k) (Set.range a) := by
  simpa only [Set.iUnion_singleton_eq_range] using Makes.iUnion h

theorem Codec.Easy.make {c : Codec α} {x : σ → α} (h : c.Easy w S k x) :
    Makes w S (c.len * k) (c.ofFn x) :=
  Makes.range h

theorem Makes.gateFin {D : Signals σ} (h : Makes w S k D) {n : ℕ} (hn : n ≤ max 4 w)
    (a : Fin n → σ → Bool) (ha : ∀ i, a i ∈ D) (f : (Fin n → Bool) → Bool) :
    Bit w S (k+1) (fun s => f (a · s)) :=
  h.trans (.step hn a (fun i => .inl (ha i)) f
    (.stop (Set.singleton_subset_iff.mpr (.inl (Set.mem_insert ..)))))

namespace Bit

variable {a b c : σ → Bool}

theorem map (h : Bit w S k a) (f : Bool → Bool) :
    Bit w S (k+1) (fun s => f (a s)) :=
  Makes.gateFin h (n:=1) (by omega) (fun _ => a) (by simp) (fun x => f (x 0))

theorem map₂ (h : Bit w S k a) (g : Bit w S l b) (f : Bool → Bool → Bool) :
    Bit w S (k+l+1) (fun s => f (a s) (b s)) :=
  (Makes.union h g).gateFin (n:=2) (by omega) ![a, b]
    (by simp [Fin.forall_fin_two]) (fun x => f (x 0) (x 1))

theorem map₃ (h : Bit w S k a) (g : Bit w S l b) (i : Bit w S m c)
    (f : Bool → Bool → Bool → Bool) :
    Bit w S (k+l+m+1) (fun s => f (a s) (b s) (c s)) :=
  ((Makes.union h g).union i).gateFin (n:=3) (by omega) ![a, b, c]
    (by simp [Fin.forall_fin_succ]) (fun x => f (x 0) (x 1) (x 2))

theorem not (h : Bit w S k a) : Bit w S (k+1) (fun s => !(a s)) := h.map _

theorem eq (h : Bit w S k a) (g : Bit w S l b) :
    Test w S (k+l+1) (fun s => a s = b s) :=
  (h.map₂ g (· == ·)).test.congr (by simp)

end Bit

namespace Test
variable {P Q : σ → Prop}

theorem map (h : Test w S k P) (f : Prop → Prop) : Test w S (k+1) (fun s => f (P s)) :=
  (h.bit.map (fun b => decide (f (b = true)))).test.congr (by simp)

theorem map₂ (h : Test w S k P) (g : Test w S l Q) (f : Prop → Prop → Prop) :
    Test w S (k+l+1) (fun s => f (P s) (Q s)) :=
  (h.bit.map₂ g.bit (fun b c => decide (f (b = true) (c = true)))).test.congr (by simp)

theorem not (h : Test w S k P) : Test w S (k+1) (fun s => ¬ P s) := h.map _

theorem and (h : Test w S k P) (g : Test w S l Q) :
    Test w S (k+l+1) (fun s => P s ∧ Q s) := h.map₂ g (· ∧ ·)

theorem or (h : Test w S k P) (g : Test w S l Q) :
    Test w S (k+l+1) (fun s => P s ∨ Q s) := h.map₂ g (· ∨ ·)

theorem ball (t : Finset I) {R : I → σ → Prop}
    (h : ∀ i ∈ t, Test w S k (R i)) :
    Test w S (t.card * (k+1)) (fun s => ∀ i ∈ t, R i s) := by
  induction t using Finset.induction_on with
  | empty =>
    simpa using (const True : Test w S 0 _)
  | @insert i t hi ih =>
    have g := (h i (by simp)).and (ih (fun j hj => h j (by simp [hj])))
    refine (g.congr (by simp)).mono ?_
    rw [Finset.card_insert_of_notMem hi, Nat.add_mul, one_mul]
    omega

theorem all [Finite I] {R : I → σ → Prop} (h : ∀ i, Test w S k (R i)) :
    Test w S (Nat.card I * (k+1)) (fun s => ∀ i, R i s) := by
  let := Fintype.ofFinite I
  simpa [Nat.card_eq_fintype_card] using ball Finset.univ (fun i _ => h i)

end Test

/-! ### Change of indexing set -/

/-- Regulations for situations in `σ` reindexed along `f : τ → σ`. -/
def Signals.pull (S : Signals σ) (f : τ → σ) : Signals τ :=
  (fun b => b ∘ f) '' S

theorem Signals.pull_insert (a : σ → Bool) (f : τ → σ) :
    Signals.pull (insert a S) f = insert (a ∘ f) (S.pull f) := Set.image_insert_eq

theorem Signals.available_pull (S : Signals σ) (f : τ → σ) :
    available (S.pull f) = (available S).pull f := by
  unfold pull available
  rw [Set.image_union, ← Set.range_comp]
  rfl

theorem Signals.pull_range (a : I → σ → Bool) (f : τ → σ) :
    Signals.pull (Set.range a) f = Set.range (fun i => a i ∘ f) := by
  unfold pull
  rw [← Set.range_comp]
  rfl

theorem Codec.pull_src (c : Codec σ) (f : τ → σ) :
    c.src.pull f = c.ofFn f := Signals.pull_range ..

theorem Makes.pull {D : Signals σ} (h : Makes w S k D) (f : τ → σ) :
    Makes w (S.pull f) k (D.pull f) := by
  induction h with
  | stop hd =>
    apply stop
    rw [Signals.available_pull]
    exact Set.image_mono hd
  | step hn a ha gate _ ih =>
    rw [Signals.pull_insert] at ih
    refine step hn (fun i => a i ∘ f) ?_ gate ih
    rw [Signals.available_pull]
    exact fun i => ⟨_, ha i, rfl⟩

theorem Bit.pull {b : σ → Bool} (h : Bit w S k b) (f : τ → σ) :
    Bit w (S.pull f) k (fun t => b (f t)) :=
  (Makes.pull h f).bit ⟨b, rfl, rfl⟩

section Comp
variable {c : Codec τ} {y : σ → τ}

/-- Composition. -/
theorem Bit.comp {b : τ → Bool} (h : Bit w c.src k b) (g : c.Easy w S l y) :
    Bit w S (c.len*l + k) (fun s => b (y s)) := by
  have a := h.pull y
  rw [c.pull_src] at a
  exact a.after g.make

theorem Test.comp {P : τ → Prop} (h : Test w c.src k P) (g : c.Easy w S l y) :
    Test w S (c.len*l + k) (fun s => P (y s)) := Bit.comp h g

end Comp

section CompWord
variable [Finite I] {u : σ → I → Bool}

theorem Test.comp_word {P : (I → Bool) → Prop} (h : Test w (coords I) k P)
    (g : ∀ i, Bit w S l (u · i)) :
    Test w S (Nat.card I*l + k) (fun s => P (u s)) :=
  Test.comp (c := Codec.word I) h g

end CompWord

/-- Derivations on an image can be performed without a promise; some
totalization of their promised outputs is obtained. -/
theorem Makes.extend {D : Signals σ} (h : Makes w S k D) {f : σ → τ}
    {T : Signals τ} (hs : S ⊆ T.pull f) :
    ∃ E : Signals τ, Makes w T k E ∧ D ⊆ E.pull f := by
  induction h generalizing T with
  | stop hd =>
    refine ⟨_, stop (Set.Subset.refl _), hd.trans ?_⟩
    rw [← Signals.available_pull]
    exact available_sup (hs.trans Set.subset_union_left)
  | step hn a ha gate _ ih =>
    have hex (i) : a i ∈ (available T).pull f := by
      rw [← Signals.available_pull]
      exact available_sup (hs.trans Set.subset_union_left) (ha i)
    choose b hb he using hex
    rw [← funext he] at ih
    obtain ⟨E, hE, hsub⟩ :=
      ih (T := insert (fun y => gate (b · y)) T)
        (by rw [Signals.pull_insert]; exact Set.insert_subset_insert hs)
    exact ⟨E, step hn b hb gate hE, hsub⟩

theorem Bit.extend {f : τ → σ} {b : τ → Bool} (h : Bit w (S.pull f) k b) :
    ∃ a, Bit w S k a ∧ ∀ t, a (f t) = b t := by
  obtain ⟨_, hE, hsub⟩ := Makes.extend h (Set.Subset.refl _)
  obtain ⟨a, ha, he⟩ := hsub (Set.mem_singleton b)
  exact ⟨a, hE.bit ha, congrFun he⟩

theorem Test.extend {f : τ → σ} {P : τ → Prop} (h : Test w (S.pull f) k P) :
    ∃ Q, Test w S k Q ∧ ∀ t, Q (f t) ↔ P t := by
  obtain ⟨_, ha, he⟩ := h.bit.extend
  exact ⟨_, ha.test, by simp [he]⟩

theorem coords_pull_val (c : Codec α) : (coords c.idx).pull c.val = c.src :=
  Signals.pull_range ..

theorem Test.extend_src {c : Codec α} {P : α → Prop} (h : Test w c.src k P) :
    ∃ Q, Test w (coords c.idx) k Q ∧ ∀ x, Q (c.val x) ↔ P x :=
  Test.extend (by rwa [coords_pull_val])

/-! ### Decisions -/

theorem Bit.ite {P : σ → Prop} [DecidablePred P] {a b : σ → Bool}
    (h : Test w S k P) (g : Bit w S l a) (i : Bit w S m b) :
    Bit w S (k+l+m+1) (fun s => if P s then a s else b s) :=
  (h.bit.map₃ g i (fun d u v => if d then u else v)).congr (by simp)

theorem Test.ite {P : σ → Prop} [DecidablePred P] {A B : σ → Prop}
    (h : Test w S k P) (g : Test w S l A) (i : Test w S m B) :
    Test w S (k+l+m+1) (fun s => if P s then A s else B s) :=
  (Bit.ite h g.bit i.bit).test.congr (by intro s; by_cases t : P s <;> simp [t])

/-! ### Structured labels -/

namespace Codec

variable {c : Codec α} {d : Codec β} {x y : σ → α}

/-- Partial-domain test `R` over a fast codec can be enforced on arbitrary strings. -/
theorem Fast.test_exists (h : c.Fast w k) {R : α → Prop} (g : Test w c.src l R) :
    Test w (coords c.idx) (k+l+1) (fun u => ∃ a, c.val a = u ∧ R a) := by
  obtain ⟨Q,hQ,he⟩ := g.extend_src
  refine (h.test.and hQ).congr ?_
  rintro u
  constructor
  · rintro ⟨⟨a,rfl⟩,ha⟩
    exact ⟨a,rfl,(he a).mp ha⟩
  · rintro ⟨a,rfl,ha⟩
    exact ⟨⟨a,rfl⟩,(he a).mpr ha⟩

theorem Fast.check (h : c.Fast w k) (u : σ → c.idx → Bool)
    (hu : ∀ i, Bit w S l (u · i)) :
    Test w S (c.len*l + k) (fun s => u s ∈ Set.range c.val) :=
  h.test.comp_word hu

theorem Fast.check_input (h : c.Fast w k) (u : σ → c.idx → Bool)
    (hu : ∀ i, Bit w S 0 (u · i)) :
    Test w S k (fun s => u s ∈ Set.range c.val) := by
  simpa using h.check u hu

@[simp] theorem len_word [Finite I] : (word I).len = Nat.card I := rfl

theorem fast_word (I : Type) [Finite I] : (word I).Fast w (Nat.card I) where
  len_le := le_rfl
  test := (Test.const True).congr (fun u => (iff_true_intro ⟨u,rfl⟩).symm)

@[simp] theorem len_bool : bool.len = 1 := by
  change Nat.card Unit = 1
  simp

theorem fast_bool : bool.Fast w 1 where
  len_le := len_bool.le
  test := (Test.const True).congr
    (fun u => (iff_true_intro ⟨u (),funext (by rintro ⟨⟩; rfl)⟩).symm)

/-! ### Repacking -/

@[simp] theorem len_restrict (f : β → α) (hf) : (c.restrict f hf).len = c.len := rfl
@[simp] theorem len_equiv (e : β ≃ α) : (c.equiv e).len = c.len := rfl
@[simp] theorem len_subtype (p : α → Prop) : (c.subtype p).len = c.len := rfl

theorem Fast.restrict (h : c.Fast w k) {f : β → α} {hf : Function.Injective f}
    (g : Test w c.src l (fun x => x ∈ Set.range f)) :
    (c.restrict f hf).Fast w (k+l+1) where
  len_le := h.len_le.trans (by omega)
  test := (h.test_exists g).congr (fun _ =>
    ⟨by rintro ⟨_,ha,⟨b,rfl⟩⟩; exact ⟨b,ha⟩,
      fun ⟨b,hb⟩ => ⟨_,hb,⟨b,rfl⟩⟩⟩)

theorem Fast.equiv (h : c.Fast w k) (e : β ≃ α) : (c.equiv e).Fast w k where
  len_le := h.len_le
  test := h.test.congr (fun _ =>
    ⟨fun ⟨a,ha⟩ => by
      obtain ⟨b,rfl⟩ := e.surjective a
      exact ⟨b,ha⟩,
      fun ⟨b,hb⟩ => ⟨e b,hb⟩⟩)

/-! ### Product -/

@[simp] theorem len_prod : (c.prod d).len = c.len + d.len := by
  change Nat.card (c.idx ⊕ d.idx) = _
  rw [Nat.card_sum]
  rfl

theorem easy_prod_iff {z : σ → α × β} :
    (c.prod d).Easy w S k z ↔
      c.Easy w S k (fun s => (z s).1) ∧ d.Easy w S k (fun s => (z s).2) :=
  ⟨fun h => ⟨fun i => h (.inl i), fun j => h (.inr j)⟩,
    by
      rintro ⟨h,g⟩ (i|j)
      · exact h i
      · exact g j⟩

theorem Easy.fst {z : σ → α × β} (h : (c.prod d).Easy w S k z) :
    c.Easy w S k (fun s => (z s).1) := (easy_prod_iff.mp h).1

theorem Easy.snd {z : σ → α × β} (h : (c.prod d).Easy w S k z) :
    d.Easy w S k (fun s => (z s).2) := (easy_prod_iff.mp h).2

theorem Fast.prod (h : c.Fast w k) (g : d.Fast w l) :
    (c.prod d).Fast w (k+l+1) where
  len_le := by rw [len_prod]; exact (Nat.add_le_add h.len_le g.len_le).trans (by omega)
  test := by
    apply ((h.check_input (fun u i => u (.inl i)) (fun _ => .coord _)).and
      (g.check_input (fun u j => u (.inr j)) (fun _ => .coord _))).congr
    intro u
    constructor
    · rintro ⟨⟨a,ha⟩,⟨b,hb⟩⟩
      refine ⟨(a,b), funext ?_⟩
      rintro (i|j)
      · exact congrFun ha i
      · exact congrFun hb j
    · rintro ⟨⟨a,b⟩,rfl⟩
      exact ⟨⟨a,rfl⟩,⟨b,rfl⟩⟩

/-! ### Array -/

section Pi
variable {A : I → Type} {e : ∀ i, Codec (A i)}

@[simp] theorem len_pi [Fintype I] : (pi e).len = ∑ i, (e i).len := by
  change Nat.card (Σ i, (e i).idx) = _
  rw [Nat.card_sigma]
  rfl

variable [Finite I]

theorem easy_pi_iff {z : σ → ∀ i, A i} :
    (pi e).Easy w S k z ↔ ∀ i, (e i).Easy w S k (fun s => z s i) :=
  ⟨fun h i j => h ⟨i,j⟩, fun h ⟨i,j⟩ => h i j⟩

theorem Fast.pi (h : ∀ i, (e i).Fast w k) :
    (Codec.pi e).Fast w (Nat.card I * (k+1)) where
  len_le := by
    let := Fintype.ofFinite I
    rw [len_pi]
    calc
      _ ≤ ∑ _ : I, (k+1) := Finset.sum_le_sum fun i _ => (h i).len_le.trans (by omega)
      _ = _ := by simp [Nat.card_eq_fintype_card]
  test := by
    apply (Test.all (fun i => (h i).check_input (fun u j => u ⟨i,j⟩)
      (fun _ => .coord _))).congr
    intro u
    constructor
    · intro ha
      choose a he using ha
      exact ⟨a, funext (fun ⟨i,j⟩ => congrFun (he i) j)⟩
    · rintro ⟨a,rfl⟩ i
      exact ⟨a i,rfl⟩

end Pi

/-! ### Option -/

@[simp] theorem len_option : c.option.len = 1 + c.len := by
  change Nat.card (Unit ⊕ c.idx) = _
  simp [Nat.card_sum, len]

theorem Easy.isSome {z : σ → Option α} (h : c.option.Easy w S k z) :
    Bit w S k (fun s => (z s).isSome) := h (.inl ())

/-! ### Tagged sum -/

@[simp] theorem len_sum : (c.sum d).len = (1 + c.len) + (1 + d.len) := by
  show (c.option.prod d.option).len = _
  simp

end Codec

/-! ### Array indexing on derived values -/

end OAI.NumberTheory.Transcendence.Tensor.Diagonal
end
end
end

section
-- module Solutions.OAIQ845VU.Transcendence_Tensor_Diagonal_DSLArithmetic
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

/-!
# Bit bookkeeping: arithmetic

Derived rules for integer-valued and natural-valued signals. Intermediate
`Low` form tracks a shared derivation of a whole low segment. This allows
iterated sums without intermediate size assumptions: only the final result
needs a bound.

Uses `Int.testBit` (rooted in the natural binary API) throughout, with a
ripple step on `Int.bit`; raw finite words and signed values are linked too.
-/

section
noncomputable section

namespace OAI.NumberTheory.Transcendence.Tensor.Diagonal

open scoped Classical

variable {σ τ α β I : Type}
variable {S : Signals σ} {w k l m : ℕ}
 {n : ℕ}

def lowBits (n : ℕ) (x : σ → ℤ) : Signals σ :=
  Set.range (fun i : Fin n => fun s => (x s).testBit i)

/-- One derivation of all the low `n` bits of `x`. -/
def Low (w : ℕ) (S : Signals σ) (k n : ℕ) (x : σ → ℤ) : Prop :=
  Makes w S k (lowBits n x)

namespace Low

variable {x y : σ → ℤ}

theorem mono (h : Low w S k n x) (hk : k ≤ l) : Low w S l n x :=
  Makes.mono h hk

theorem after (h : Low w S k n x) {T : Signals σ} (g : Makes w T l S) :
    Low w T (l+k) n x :=
  Makes.trans g h

theorem congr (h : Low w S k n x) (he : ∀ s, x s = y s) : Low w S k n y :=
  (funext he : x = y) ▸ h

theorem empty : Low w S k 0 x :=
  Makes.stop (by rintro _ ⟨i,_⟩; exact i.elim0)

theorem input (hx : lowBits n x ⊆ S) : Low w S k n x :=
  Makes.stop (hx.trans Set.subset_union_left)

theorem bit (h : Low w S k n x) {i : ℕ} (hi : i < n) :
    Bit w S k (fun s => (x s).testBit i) :=
  Makes.bit h ⟨⟨i,hi⟩,rfl⟩

theorem of_bit (h : ∀ i < n, Bit w S k (fun s => (x s).testBit i)) :
    Low w S (n*k) n x := by
  simpa [Low, lowBits] using Makes.range (fun i : Fin n => h i i.isLt)

theorem cons {a : σ → Bool} (ha : Bit w S l a) (h : Low w S k n x) :
    Low w S (l+k) (n+1) (fun s => Int.bit (a s) (x s)) := by
  apply Makes.sub (Makes.union ha h)
  rintro _ ⟨⟨(_ | i),hi⟩,rfl⟩
  · left; exact Set.mem_singleton_iff.mpr (funext (fun s => Int.testBit_bit_zero ..))
  · right; exact ⟨⟨i,Nat.lt_of_succ_lt_succ hi⟩, funext (fun s => (Int.testBit_bit_succ ..).symm)⟩

theorem bodd (h : Low w S k (n+1) x) :
    Bit w S k (fun s => (x s).bodd) :=
  (h.bit (Nat.zero_lt_succ _)).congr (fun s => by
    simpa only [Int.bit_decomp] using Int.testBit_bit_zero (x s).bodd (x s).div2)

theorem div2 (h : Low w S k (n+1) x) :
    Low w S k n (fun s => (x s).div2) := by
  apply Makes.sub h
  rintro _ ⟨i,rfl⟩
  exact ⟨i.succ, funext (fun s => by
    simpa only [Fin.val_succ, Int.bit_decomp] using Int.testBit_bit_succ i (x s).bodd (x s).div2)⟩

def carry (a b c : Bool) : Bool := (a && b) || ((a || b) && c)
def parity (a b c : Bool) : Bool := xor (xor a b) c

theorem ripple (u v : ℤ) (c : Bool) :
    Int.bit (parity u.bodd v.bodd c)
      (u.div2 + v.div2 + (carry u.bodd v.bodd c).toNat)
    = u + v + c.toNat := by
  have h := Int.bodd_add_div2 u
  have g := Int.bodd_add_div2 v
  cases hu : u.bodd <;> cases hv : v.bodd <;> cases c <;>
    simp [hu, hv, Int.bit_val, parity, carry] at * <;> omega

theorem add_carry (h : Low w S k n x) (g : Low w S l n y)
    {a : σ → Bool} (ha : Bit w S m a) :
    Low w S (k+l+m+2*n) n (fun s => x s + y s + (a s).toNat) := by
  induction n generalizing S k l m x y a with
  | zero => exact empty
  | succ n ih =>
    let T := lowBits (n+1) x ∪ lowBits (n+1) y ∪ {a}
    have h' : Low w T 0 (n+1) x :=
      input (Set.subset_union_left.trans Set.subset_union_left)
    have g' : Low w T 0 (n+1) y :=
      input (Set.subset_union_right.trans Set.subset_union_left)
    have ha' : Bit w T 0 a := .input (.inr (Set.mem_singleton _))
    apply after _ ((Makes.union h g).union ha)
    exact ((cons (h'.bodd.map₃ g'.bodd ha' parity)
      (ih h'.div2 g'.div2 (h'.bodd.map₃ g'.bodd ha' carry))).congr
        (fun _ => ripple ..)).mono (by omega)

theorem lnot (h : Low w S k n x) :
    Low w S (k+n) n (fun s => (x s).lnot) := by
  have h' : Low w (lowBits n x) 0 n x := input Set.Subset.rfl
  apply after _ h
  exact (of_bit (fun _ hi => (h'.bit hi).not.congr
    (fun _ => (Int.testBit_lnot ..).symm))).mono (by omega)

theorem sub (h : Low w S k n x) (g : Low w S l n y) :
    Low w S (k+l+3*n) n (fun s => x s - y s) :=
  ((h.add_carry g.lnot (.const (k:=0) true)).congr
    (by intro s; cases y s <;> simp [Int.lnot] <;> omega)).mono (by omega)

end Low

/-! ### Signed arithmetic -/

namespace Digits

variable {x y : σ → ℤ}

theorem low (h : Digits w S k x) (n : ℕ) : Low w S (n*k) n x :=
  .of_bit (fun i _ => h i)

theorem of_small (h : ∀ i < n+2, Bit w S k (fun s => (x s).testBit i))
    (hx : ∀ s, (x s).natAbs ≤ 2^n) : Digits w S k x := by
  intro i
  by_cases hi : i < n+2
  · exact h i hi
  apply (h (n+1) (by omega)).congr
  intro s
  rw [testBit_hi (hx s) (by omega), testBit_hi (hx s) (by omega)]

theorem of_low (h : Low w S k (n+2) x) (hx : ∀ s, (x s).natAbs ≤ 2^n) :
    Digits w S k x :=
  of_small (fun _ => h.bit) hx

theorem sub (h : Digits w S k x) (g : Digits w S l y) (n : ℕ)
    (bd : ∀ s, (x s - y s).natAbs ≤ 2^n) :
    Digits w S ((n+2)*(k+l+3)) (fun s => x s - y s) := by
  rw [Nat.mul_add, Nat.mul_add _ k l, Nat.mul_comm (n+2) (3)]
  exact of_low ((h.low _).sub (g.low _)) bd

theorem sign_test (h : Digits w S k x) (n : ℕ) (hx : ∀ s, (x s).natAbs ≤ 2^n) :
    Test w S k (fun s => x s < 0) :=
  (h (n+1)).test.congr (fun s => by rw [testBit_hi (hx s) (by omega)]; simp)

theorem lt (h : Digits w S k x) (g : Digits w S l y) (n : ℕ)
    (hx : ∀ s, (x s).natAbs ≤ 2^n) (hy : ∀ s, (y s).natAbs ≤ 2^n) :
    Test w S ((n+3)*(k+l+3)) (fun s => x s < y s) := by
  have bd (s) : (x s - y s).natAbs ≤ 2^(n+1) :=
    (Int.natAbs_sub_le ..).trans ((Nat.add_le_add (hx s) (hy s)).trans (by rw [pow_succ]; omega))
  exact ((h.sub g _ bd).sign_test _ bd).congr (fun _ => sub_neg)

theorem le (h : Digits w S k x) (g : Digits w S l y) (n : ℕ)
    (hx : ∀ s, (x s).natAbs ≤ 2^n) (hy : ∀ s, (y s).natAbs ≤ 2^n) :
    Test w S ((n+3)*(k+l+3)+1) (fun s => x s ≤ y s) := by
  rw [Nat.add_comm k l]
  exact (g.lt h n hy hx).not.congr (fun _ => not_lt)

end Digits

namespace Codec

@[simp] theorem len_signed (n : ℕ) : (signed n).len = n+2 := by
  change Nat.card (Fin _) = _
  simp

end Codec

/-! ### Naturals -/

/-- Specialization of `Digits` to naturals. -/
def NDigits (w : ℕ) (S : Signals σ) (k : ℕ) (x : σ → ℕ) : Prop :=
  Digits w S k (fun s => x s)

namespace NDigits

variable {x y : σ → ℕ}

theorem cast (h : NDigits w S k x) : Digits w S k (fun s => x s) := h

theorem testBit (h : NDigits w S k x) (i : ℕ) : Bit w S k (fun s => (x s).testBit i) := h i

theorem const (a : ℕ) : NDigits w S k (fun _ => a) := Digits.const _

theorem lt (h : NDigits w S k x) (g : NDigits w S l y) (n : ℕ)
    (hx : ∀ s, x s ≤ 2^n) (hy : ∀ s, y s ≤ 2^n) :
    Test w S ((n+3)*(k+l+3)) (fun s => x s < y s) := by
  simpa using h.cast.lt g.cast n (by simpa) (by simpa)

theorem le (h : NDigits w S k x) (g : NDigits w S l y) (n : ℕ)
    (hx : ∀ s, x s ≤ 2^n) (hy : ∀ s, y s ≤ 2^n) :
    Test w S ((n+3)*(k+l+3)+1) (fun s => x s ≤ y s) := by
  simpa using h.cast.le g.cast n (by simpa) (by simpa)

end NDigits

/-! ### Unsigned words -/

namespace Codec

@[simp] theorem len_fin (m : ℕ) : (fin m).len = Nat.clog 2 m := by
  change Nat.card (Fin _) = _
  simp

@[simp] theorem len_tiny (α : Type) [Finite α] : (tiny α).len = Nat.clog 2 (Nat.card α) :=
  len_fin _

end Codec

theorem testBit_ofBits_fin (u : Fin n → Bool) (i : Fin n) :
    (Nat.ofBits u).testBit i = u i := by
  simp [i.isLt]

theorem NDigits.ofBits_iff {a : σ → Fin n → Bool} :
    NDigits w S k (fun s => Nat.ofBits (a s)) ↔
    ∀ i, Bit w S k (a · i) := by
  refine ⟨fun h i => (h.testBit i.val).congr (fun _ => testBit_ofBits_fin ..), fun h i => ?_⟩
  change Bit w S k (fun s => (Nat.ofBits (a s)).testBit i)
  simp only [Nat.testBit_ofBits]
  by_cases hi : i < n
  · simpa [hi] using h ⟨i,hi⟩
  · simpa [hi] using (Bit.const false : Bit w S k _)

namespace Codec

theorem ofBits_fin_val (x : Fin m) :
    Nat.ofBits (n:=Nat.clog 2 m) ((fin m).val x) = x.val :=
  (Nat.ofBits_testBit ..).trans
    (Nat.mod_eq_of_lt (x.isLt.trans_le (Nat.le_pow_clog (by decide) m)))

theorem range_fin (u : Fin (Nat.clog 2 m) → Bool) :
    u ∈ Set.range (fin m).val ↔ Nat.ofBits u < m :=
  ⟨by rintro ⟨x,rfl⟩; rw [ofBits_fin_val]; exact x.isLt,
    fun h => ⟨⟨_,h⟩,funext (testBit_ofBits_fin u)⟩⟩

theorem fast_fin (m : ℕ) : (fin m).Fast w ((Nat.clog 2 m + 3)*3) where
  len_le := by rw [len_fin]; omega
  test := by
    have hu : NDigits w (coords (Fin (Nat.clog 2 m))) 0 Nat.ofBits :=
      NDigits.ofBits_iff.mpr (fun i => .coord i)
    exact (hu.lt (.const (k:=0) m) (Nat.clog 2 m)
      (fun u => (Nat.ofBits_lt_two_pow u).le)
      (fun _ => Nat.le_pow_clog (by decide) m)).congr (fun u => (range_fin u).symm)

/-! ### Signed words -/

theorem range_signed (u : Fin (n+2) → Bool) :
    u ∈ Set.range (signed n).val ↔
      Nat.ofBits u ≤ 2^n ∨ Nat.ofBits (fun i => !(u i)) < 2^n := by
  have h : (2:ℕ)^n < 2^(n+2) := Nat.pow_lt_pow_right (by decide) (by omega)
  constructor
  · rintro ⟨⟨(a|a),ha⟩,rfl⟩
    · left
      change Nat.ofBits (fun i : Fin (n+2) => a.testBit i) ≤ _
      rw [Nat.ofBits_testBit, Nat.mod_eq_of_lt ((show a ≤ 2^n from ha).trans_lt h)]
      exact ha
    · right
      have ha' : a < 2^n := ha
      change Nat.ofBits (fun i : Fin (n+2) => !!(a.testBit i)) < _
      simp only [Bool.not_not, Nat.ofBits_testBit, Nat.mod_eq_of_lt (ha'.trans h)]
      exact ha'
  · rintro (hu|hu)
    · exact ⟨⟨Nat.ofBits u,hu⟩,funext (testBit_ofBits_fin u)⟩
    · refine ⟨⟨.negSucc (Nat.ofBits (fun i => !(u i))),hu⟩, funext ?_⟩
      intro (i : Fin (n+2))
      change (!(Nat.ofBits (fun j => !(u j))).testBit i) = u i
      rw [testBit_ofBits_fin, Bool.not_not]

theorem fast_signed (n : ℕ) : (signed n).Fast w (7*n+37) where
  len_le := by rw [len_signed]; omega
  test := by
    have hu : NDigits w (coords (Fin (n+2))) 0 Nat.ofBits :=
      NDigits.ofBits_iff.mpr (fun i => .coord i)
    have hv : NDigits w (coords (Fin (n+2))) 1 (fun u => Nat.ofBits (fun i => !(u i))) :=
      NDigits.ofBits_iff.mpr (fun i => (Bit.coord (k:=0) i).not)
    have h : (2:ℕ)^n ≤ 2^(n+2) := Nat.pow_le_pow_right (by decide) (by omega)
    have hy := hu.le (.const (k:=0) (2^n)) (n+2)
      (fun _ => (Nat.ofBits_lt_two_pow _).le) (fun _ => h)
    have hn := hv.lt (.const (k:=0) (2^n)) (n+2)
      (fun _ => (Nat.ofBits_lt_two_pow _).le) (fun _ => h)
    exact ((hy.or hn).congr (fun u => (range_signed u).symm)).mono (by omega)

/-! ### Packing and ordering -/

variable (c : Codec α)

def pos : c.idx ≃ Fin c.len := Finite.equivFin _

def encNat : α ↪ Fin (2^c.len) where
  toFun a := ⟨Nat.ofBits (fun i => c.val a (c.pos.symm i)), Nat.ofBits_lt_two_pow _⟩
  inj' a b e := by
    apply c.inj
    funext i
    have h :
        Nat.ofBits (fun i => c.val a (c.pos.symm i)) =
        Nat.ofBits (fun i => c.val b (c.pos.symm i)) := congrArg Fin.val e
    have h' := congrArg (Nat.testBit · (c.pos i)) h
    simpa only [testBit_ofBits_fin, Equiv.symm_apply_apply] using h'

def embedFin (hm : 2^c.len ≤ m) : α ↪ Fin m :=
  c.encNat.trans (Fin.castLEEmb hm)

abbrev order : LinearOrder α := LinearOrder.lift' c.encNat c.encNat.injective

end Codec

end OAI.NumberTheory.Transcendence.Tensor.Diagonal
end
end
end

section
-- module Solutions.OAIQ845VU.Transcendence_Tensor_Diagonal_DSLRealize
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

/-!
# Bit bookkeeping: exposing bounded local equations

To turn the witness bits into a graph, expose a derivation as a finite
family of (possibly wide) local constraints with unique solution at
each given input.
-/

section
noncomputable section

namespace OAI.NumberTheory.Transcendence.Tensor.Diagonal

open scoped Classical

variable {σ τ α β I : Type}
variable {S : Signals σ} {w k l m : ℕ}

variable {J : Type}

/-! ### Grid constraints

For the Slab construction we turn the finite system of constraints into
a horizontal/vertical word system, still with unique trace. Each row carries
one bit (like the horizontal lines of a crossover grid), and each column,
a word. Consistency tests can happen at every intersection.

Compare `OAI/LinearAlgebra/SpectralBooks/GridPin`, e.g. GridPinTables,
for crossings carrying bits and implementing bipartite constraints/relations
for independent sets. We use the same layout with wider alphabets, and split
off this description layer from geometry.
-/

variable {b n : ℕ}

/-- Horizontal line bits parametrize the witnesses injectively. Vertical
lines carry words so that the intersection conditions suffice to enforce
everything. The weight can be read on any vertical line and the jth label
bit on the jth vertical line. -/
structure RealizationLoom {α : Type} {b : ℕ} (lab : α → Fin b → Bool)
    (wt : α → ℤ) (n m : ℕ) where
  le : b ≤ m+1
  Word : Type
  [finite : Finite Word]
  ok : Fin (n+1) → Fin (m+1) → Bool → Word → Prop
  bit : Word → Bool
  score : Word → ℤ
  small : ∀ v, (score v).natAbs ≤ 1
  row : α → Fin (n+1) → Bool
  col : α → Fin (m+1) → Word
  inj : Function.Injective row
  valid : ∀ a i j, ok i j (row a i) (col a j)
  onto : ∀ u v, (∀ i j, ok i j (u i) (v j)) → ∃ a, row a = u ∧ col a = v
  score_col : ∀ a j, score (col a j) = wt a
  bit_col : ∀ a j, bit (col a (Fin.castLE le j)) = lab a j

attribute [instance] RealizationLoom.finite

end OAI.NumberTheory.Transcendence.Tensor.Diagonal
end
end
end

section
-- module Solutions.OAIQ845VU.Transcendence_Tensor_Diagonal_Disk
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

/-!
# Disk identity and genus control in port maps

We adapt the rotation-system argument used in
*Exponential approximate stabilizer rank and Pauli tests for product states*
(especially diagonal-compression and diagonal-assembly; cf. `OAI/LinearAlgebra/SpectralBooks`
for related earlier planar maps). For patch replacement and meso-cutting we
need an embedding/genus invariant with concise composition and verification.
Here instead of defining surfaces, we directly keep track of the intersection
pairing on flows. In these definitions the vertex type is intended to be finite.

Assign to darts vectors in a rational plane, summing to zero at each vertex
and canceling across each internal edge. At each vertex the four vectors,
taken in *port order*, form a closed polygon. For a map in an oriented disk,
the sum of their signed areas equals that of the polygon traced out by the
exposed vectors in boundary order. We take that as the disk condition.

The disk condition on a connected map can be certified locally via the
usual face count; and we can preserve it when replacing a patch by another
disk (in some appropriate boundary order). When we instead glue disks along
many cables, each cable contributes one degree of freedom potentially
violating the disk condition; we can still deduce a sparsity bound on minors.
These results are proved separately.
-/

section
noncomputable section
namespace OAI.NumberTheory.Transcendence.Tensor.Diagonal.Map

variable {V : Type}

abbrev Plane := ℚ × ℚ

def wedge (x y : Plane) : ℚ := x.1 * y.2 - x.2 * y.1

/-- Twice the signed area, starting from the origin. -/
def area : List Plane → ℚ
  | [] => 0
  | p :: l => area l + wedge p l.sum

end OAI.NumberTheory.Transcendence.Tensor.Diagonal.Map
end
end
end

section
-- module Solutions.OAIQ845VU.Transcendence_Tensor_Diagonal_DiskBasic
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

/-!
# Elementary disk calculus and joining port maps
-/

section
noncomputable section
namespace OAI.NumberTheory.Transcendence.Tensor.Diagonal.Map

/-! ## Signed area -/

section Area

variable (x y z : Plane)

@[simp] theorem wedge_zero : wedge x 0 = 0 := by simp [wedge]
@[simp] theorem zero_wedge : wedge 0 x = 0 := by simp [wedge]
@[simp] theorem wedge_self : wedge x x = 0 := by simp [wedge, mul_comm]
@[simp] theorem wedge_neg : wedge x (-y) = -wedge x y := by simp [wedge] <;> ring
@[simp] theorem neg_wedge : wedge (-x) y = -wedge x y := by simp [wedge] <;> ring
theorem wedge_flip : wedge y x = -wedge x y := by unfold wedge; ring
theorem wedge_add : wedge x (y + z) = wedge x y + wedge x z := by simp [wedge] <;> ring
theorem add_wedge : wedge (x + y) z = wedge x z + wedge y z := by simp [wedge] <;> ring

variable (a b : List Plane)

@[simp] theorem area_nil : area [] = 0 := rfl
theorem area_cons : area (x::a) = area a + wedge x a.sum := rfl
@[simp] theorem area_singleton : area [x] = 0 := by simp [area_cons]
@[simp] theorem area_cons_zero : area (0::a) = area a := by simp [area_cons]

theorem area_append :
    area (a ++ b) = area a + area b + wedge a.sum b.sum := by
  induction a with
  | nil => simp
  | cons _ _ ih =>
    simp only [List.cons_append, area_cons, ih, List.sum_append, wedge_add,
      List.sum_cons, add_wedge]
    ring


theorem area_append_closed (h : a.sum + b.sum = 0) :
    area (a ++ b) = area a + area b := by
  rw [area_append]
  simp [eq_neg_of_add_eq_zero_left h]

@[simp] theorem area_reverse : area a.reverse = -area a := by
  induction a with
  | nil => simp
  | cons _ _ ih =>
    rw [List.reverse_cons, area_append, ih, area_singleton, area_cons,
      List.sum_reverse, List.sum_singleton, wedge_flip]
    ring

theorem sum_map_neg : (a.map (-·)).sum = -a.sum := by
  induction a with
  | nil => simp
  | cons _ _ ih => simp [ih, add_comm]

@[simp] theorem area_map_neg : area (a.map (-·)) = area a := by
  induction a with
  | nil => simp
  | cons _ _ ih =>
    rw [List.map_cons, area_cons, ih, area_cons, sum_map_neg]
    simp

@[simp] theorem area_append_zero : area (a ++ 0::b) = area (a ++ b) := by
  simp [area_append]

@[simp] theorem area_concat_zero : area (a ++ [0]) = area a := by simp [area_append]

@[simp] theorem area_replicate_zero (n : ℕ) : area (List.replicate n 0) = 0 := by
  induction n with
  | zero => rfl
  | succ n ih => simpa [List.replicate_succ] using ih

end Area

/-! ## Flow identities -/

/-! ## Change of names -/

/-! ## Join

Given a family of maps with marked stubs, and a wiring of those stubs (an
involution of the combined stub set, again with fixed points allowed), join
the maps to a single map by connecting as indicated. -/

section Join

variable {I : Type}
  {V B : I → Type}
  (φ : Sigma B → Sigma B)
  (hinv : Function.Involutive φ)

def WiringReach : I → I → Prop :=
  Relation.ReflTransGen fun i j => ∃ s, (φ ⟨i,s⟩).1 = j

end Join

end OAI.NumberTheory.Transcendence.Tensor.Diagonal.Map
end
end
end

section
-- module Solutions.OAIQ845VU.Transcendence_Tensor_Diagonal_GrammarSocket
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

/-!
# Soup calculus for the tensor-network diagonal

We work with multisets ("soups") of local records with sockets. A soup
balances if the multiset of sockets is invariant under swap; this is
an additive constraint. A soup can be replayed by arranging its records
on a port graph respecting matches. In our applications, local certificates
imply injective sockets in every such arrangement.

This file gives:

* a presentation calculus via `Multiset.tab`, for working with multisets
  as families up to unique or nonunique reindexing;
* the equivalence of balancing and realizability;
* local environments as sockets.
-/

section

noncomputable section

namespace OAI.NumberTheory.Transcendence.Tensor.Diagonal

abbrev Socket (K : Type*) := K × K

variable {K K' X : Type*} {V W : Type}

/-- Swap-invariance of a multiset of sockets. -/
def InBal (s : Multiset (Socket K)) : Prop := s.map Prod.swap = s

@[simp] theorem inBal_zero : InBal (0 : Multiset (Socket K)) := rfl

theorem InBal.map {s : Multiset (Socket K)} (hs : InBal s)
    (f : Socket K → Socket K') (hf : ∀ k, f (Prod.swap k) = (f k).swap) :
    InBal (s.map f) := by
  have : Prod.swap ∘ f = f ∘ Prod.swap := funext fun k => (hf k).symm
  rw [InBal, Multiset.map_map, this, ← Multiset.map_map, hs]

theorem inBal_map {s : Multiset (Socket K)}
    (f : Socket K → Socket K') (hf : ∀ k, f (Prod.swap k) = (f k).swap)
    (hi : Function.Injective f) :
    InBal (s.map f) ↔ InBal s := by
  refine ⟨fun h => ?_, fun h => h.map f hf⟩
  have : Prod.swap ∘ f = f ∘ Prod.swap := funext fun k => (hf k).symm
  rw [InBal, Multiset.map_map, this, ← Multiset.map_map] at h
  exact Multiset.map_injective hi h

theorem InBal.filter {s : Multiset (Socket K)} (hs : InBal s)
    (p : Socket K → Prop) [DecidablePred p] (hp : ∀ k, p k.swap ↔ p k) :
    InBal (s.filter p) := by
  rw [InBal]
  symm
  calc s.filter p
    _ = (s.map Prod.swap).filter p := by rw [hs]
    _ = _ := by
      rw [Multiset.filter_map]
      exact congrArg _ (Multiset.filter_congr (p := p ∘ Prod.swap) (q := p) (fun k _ => hp k))

theorem inBal_count [DecidableEq K] {s : Multiset (Socket K)} :
    InBal s ↔ ∀ k, s.count k.swap = s.count k := by
  rw [InBal, Multiset.ext]
  have H (k : Socket K) := Multiset.count_map_eq_count' Prod.swap s Prod.swap_injective k.swap
  simp only [Prod.swap_swap] at H
  simp_rw [H]

end OAI.NumberTheory.Transcendence.Tensor.Diagonal
end
end
end

section
-- module Solutions.OAIQ845VU.Transcendence_Tensor_Diagonal_GrammarKnit
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

/-!
# A language of local rules generating disk maps

We call it a "knit." It will let us work with sums of many graphs
at once, with all data and consistency checks stored locally. We do
not form a quotient by graph isomorphism: everything starts with
multisets.

See `Spec` for its use.
-/

section

noncomputable section

namespace OAI.NumberTheory.Transcendence.Tensor.Diagonal

/-- Public acceptance conditions with an exponent coordinate. -/
structure CostGate (D : Type) where
  slope : D → ℤ
  limit : D → ℤ
  τ : D

namespace CostGate

variable {D : Type}

def Accept (C : CostGate D) (j : ℤ) (cost : D → ℤ) : Prop :=
  ∀ d, cost d + C.slope d * j ≤ C.limit d

def exponent (C : CostGate D) (j : ℤ) (cost : D → ℤ) : ℤ :=
  j + cost C.τ

end CostGate

end OAI.NumberTheory.Transcendence.Tensor.Diagonal
end
end
end

section
-- module Solutions.OAIQ845VU.Transcendence_Tensor_Diagonal_PatchCrossing
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

/-! # The crossing rule

Interface from tree-like spectral comparison to the diagonal argument.
`CrossingRule` would asymptotically resolve a pair of crossing wires to
non-crossing wires, preserving maximum port load, up to modular and absolute
error. `NoCrossing` asserts the failure of that rule.

This four-terminal replacement is the modular analogue of the one in
Section "The four-point condition and planar tree decompositions" of
OpenAI, *Exponential approximate stabilizer rank and Pauli tests for
product states*. For the modular wire comparison cf. the Wire Templates
lemma and its use in OpenAI, *Robust Euclidean Tensor Costs and Coefficient
Lower Bounds for Arithmetic Circuits*.
-/

section

noncomputable section

open Filter

namespace OAI.NumberTheory.Transcendence.Tensor.Diagonal

namespace Crossing

/-- Colors of a wire of bit width `w`. -/
abbrev Label (w : ℕ) := Fin (2 ^ w)

/-- A local array at one terminal, meeting internal wires of widths `u` and `v`. -/
abbrev Table (w u v : ℕ) := Label w → Label u → Label v → ℤ

/-- One summand of a wire replacement. -/
structure Term (w : ℕ) where
  u : ℕ
  v : ℕ
  width : u + v ≤ w
  t₁ : Table w u v
  t₂ : Table w u v
  t₃ : Table w u v
  t₄ : Table w u v
  e : ℤ

/-- Contract around the square 1-2-3-4. -/
def Term.contract {w} (t : Term w) (x₁ x₂ x₃ x₄ : Label w) : ℤ :=
  ∑ i, ∑ j, ∑ a, ∑ b,
    t.t₁ x₁ i b * t.t₂ x₂ i a * t.t₃ x₃ j a * t.t₄ x₄ j b

/-- Exponential bound with rate `C` on the heights used in this replacement. -/
def Term.Small {w} (t : Term w) (C : ℕ) : Prop :=
  |t.e| ≤ (C * w : ℕ) ∧
  (∀ x i a, |t.t₁ x i a| ≤ 2 ^ (C * w)) ∧
  (∀ x i a, |t.t₂ x i a| ≤ 2 ^ (C * w)) ∧
  (∀ x i a, |t.t₃ x i a| ≤ 2 ^ (C * w)) ∧
  (∀ x i a, |t.t₄ x i a| ≤ 2 ^ (C * w))

end Crossing

open Crossing

/-- Asymptotically at all widths, one can resolve a crossing at any
precision rate `A` and (positive) term count exponent `1/D`. The height
rate `C` is allowed to depend on both. -/
def CrossingRule : Prop :=
  ∀ A D : ℕ, 0 < D → ∃ C : ℕ, ∀ᶠ w : ℕ in atTop,
    ∃ (r : ℕ) (t : Fin r → Term w),
      r ≤ 2 ^ (w / D) ∧
      (∀ i, (t i).Small C) ∧
      ∀ x₁ x₂ x₃ x₄ : Label w, ∃ z : ℤ,
        |(if x₁ = x₃ ∧ x₂ = x₄ then (1 : ℝ) else 0)
         - (∑ i, (2 : ℝ) ^ (t i).e * ↑((t i).contract x₁ x₂ x₃ x₄))
         - 2 ^ (A * w) * z| ≤ (2 ^ (A * w))⁻¹

end OAI.NumberTheory.Transcendence.Tensor.Diagonal
end
end
end

section
-- module Solutions.OAIQ845VU.Transcendence_Tensor_Diagonal_DSLGrid
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

noncomputable section

namespace OAI.NumberTheory.Transcendence.Tensor.Diagonal

open scoped Classical

namespace LoomGrid

variable {n m b : ℕ}

abbrev V (n m : ℕ) := Fin (n+1) × Fin (m+1)

/-! ### Disk calculation by sweeping rows -/

/-! ### Installing a loom -/

variable {α : Type} {lab : α → Fin b → Bool} {wt : α → ℤ}
  (L : RealizationLoom lab wt n m)

def name {X : Type} [Finite X] (x : X) : ℕ := Finite.equivFin X x

end LoomGrid

end OAI.NumberTheory.Transcendence.Tensor.Diagonal
end
end

section
-- module Solutions.OAIQ845VU.Transcendence_Tensor_Diagonal_DSLLift
attribute [-simp] _root_.OAI.NumberTheory.Transcendence.Tensor.Diagonal.Codec.len_fin _root_.OAI.NumberTheory.Transcendence.Tensor.Diagonal.Codec.len_signed _root_.OAI.NumberTheory.Transcendence.Tensor.Diagonal.Codec.len_tiny
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

/-! # Lifting predicates

Two facts for our local checking budgets:

* Image labels under efficiently encodable/decodable maps are efficiently
  testable. Can extend integer outputs by zero outside.
* Lift a test to pairwise projections with unique helper columns.
  With enough helper columns, validity **and** helper data are forced
  just from pairwise agreement with valid inputs. This is used to encode
  advice so that potential challenges are indexable by short strings.

As above, bit costs depend on arities, not the number of possible
functions at a given arity.
-/

section
noncomputable section
namespace OAI.NumberTheory.Transcendence.Tensor.Diagonal

variable {σ α β : Type} {w k : ℕ}

/-! ## Testing images -/

namespace Codec

variable {c : Codec α} {d : Codec β} {f : α → β} {p q : ℕ}

/-! ### Wiring into a larger word -/

variable {I : Type}

/-- Zero-padded wiring. -/
def patch (c : Codec α) (e : c.idx ↪ I) (x : α) : I → Bool :=
  Function.extend e (c.val x) (fun _ => false)

def intoFin (c : Codec α) {n : ℕ} (h : c.len ≤ n) : c.idx ↪ Fin n :=
  (Finite.equivFin c.idx).toEmbedding.trans (Fin.castLEEmb h)

end Codec

/-! ## Pairwise projections -/

/--
Take a table of columns, one row per accepted input, in some alphabet. Each column is a
function of input. Pairwise agreement for the offered row `x`: in each pair of columns
it agrees with some accepted row. We want to force it to actually be accepted.
-/
def JointPairs {I A : Type} (R : σ → Prop) (table : σ → I → A) (x : I → A) : Prop :=
  ∀ i j, ∃ t, R t ∧ table t i = x i ∧ table t j = x j

namespace JointPairs

/-! Argument: one helper column records the inputs of each gate. If each individual
input has a column forcing correctness, pairwise agreement forces the entire tuple
correct, and this column in turn forces correctness of this gate's output.

Convenient invariant for induction: a pairwise-intersecting family of nonempty sets
of inputs. (Think: inputs accepted and agreeing in one specified column, a set for
each column.) The value of each forced signal is known on one such set.
-/

variable {S D : Signals σ} {q : ℕ}

abbrev Script (k q : ℕ) := Fin k → Fin q → Bool

/-- Augment the input columns (bits, viewed as repeated words) with helper columns. -/
def view (c : Codec σ) (x : σ) (y : Script k q) : c.idx ⊕ Fin k → Fin q → Bool :=
  Sum.elim (fun i _ => c.val x i) y

/-! ### Short-address challenges -/

section

open Codec

abbrev scriptCodec (k q : ℕ) : Codec (Script k q) := pi fun _ => word _

def count (c : Codec σ) (k : ℕ) := Nat.card ((c.idx ⊕ Fin k) × (c.idx ⊕ Fin k))

theorem count_eq (c : Codec σ) (k : ℕ) : count c k = (c.len + k) ^ 2 := by
  simp [count, Nat.card_prod, Nat.card_sum, len, pow_two]

def width (c : Codec σ) (k q : ℕ) := Nat.clog 2 (count c k) + (q + q)

def pair (c : Codec σ) (k : ℕ) :
    Fin (count c k) ≃ (c.idx ⊕ Fin k) × (c.idx ⊕ Fin k) :=
  (Finite.equivFin _).symm

abbrev queryCodec (c : Codec σ) (k q : ℕ) :=
  (fin (count c k)).prod ((word (Fin q)).prod (word (Fin q)))

theorem len_query (c : Codec σ) (k q : ℕ) : (queryCodec c k q).len = width c k q := by
  have e (m) : (fin m).len = Nat.clog 2 m := Nat.card_fin _
  simp [queryCodec, e, width]

variable {c : Codec σ} {n : ℕ}

/-- The tests: one short-address request per pair of columns. -/
@[no_expose] def request (hn : width c k q ≤ n) (x : σ) (y : Script k q)
    (i : Fin (count c k)) : Fin n → Bool :=
  (queryCodec c k q).patch ((queryCodec c k q).intoFin ((len_query ..).le.trans hn))
    (i, view c x y (pair c k i).1, view c x y (pair c k i).2)

end
end JointPairs
end OAI.NumberTheory.Transcendence.Tensor.Diagonal
end
end
end

section
-- module Solutions.OAIQ845VU.Transcendence_Tensor_Diagonal_Soup
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

/-!
# The two description formats for scalar expressions in the diagonal

* `Host`: contraction with a uniform tensor at each processor of
  a hypercube, thick cable on each edge, with a weighted sum over "pins".
* `Soup`: weighted enumeration of multisets of rows subject to
  additive global constraints, called "charges". (For instance,
  balancing message sends/receives.)

Both compute a scalar given the same external `Input`. This file
defines the formats and their semantics; complexity constraints on
formats are given separately.
-/

section
noncomputable section

namespace OAI.NumberTheory.Transcendence.Tensor.Diagonal

/-- See file header. -/
structure Soup (s : Scale) where
  Row : Type
  Coord : Type
  Key : Type
  [row_fin : Finite Row]
  [coord_fin : Finite Coord]
  [coord_ne : Nonempty Coord]
  [key_fin : Finite Key]
  /-- Sparse charges emitted by each row -/
  charge : Row → Coord → ℤ
  /-- Sparse charges emitted by the input -/
  extCharge : s.pid → Bool → Coord → ℤ
  /-- Threshold a total charge must not exceed (0 or 1) -/
  threshold : Coord → Bool
  exp : Row → ℤ
  weight : Row → ℤ
  weight_bound : ∀ r, |weight r| ≤ 1
  cap : ℕ
  /-- Grouping key (not needed to define soup value) -/
  key : Row → Key

namespace Soup

attribute [instance] row_fin coord_fin coord_ne key_fin

variable {s : Scale} (S : Soup s)

def charges (m : Multiset S.Row) : S.Coord → ℤ :=
  (m.map S.charge).sum
def exponent (m : Multiset S.Row) : ℤ := (m.map S.exp).sum
def weights (m : Multiset S.Row) : ℤ := (m.map S.weight).prod

structure Valid (x : s.Input) (m : Multiset S.Row) : Prop where
  size : m.card ≤ S.cap
  lo : -(s.D : ℤ) ≤ S.exponent m
  hi : S.exponent m ≤ 0
  charges : ∀ c, S.charges m c + ∑ p, S.extCharge p (x p) c ≤ (S.threshold c).toNat

abbrev Config (x : s.Input) := {m // S.Valid x m}

def term (m : Multiset S.Row) : ℝ :=
  (2 : ℝ) ^ (S.exponent m) * S.weights m

def val (x : s.Input) : ℝ := ∑ᶠ m : S.Config x, S.term m.val

open Classical in
def group (m : Multiset S.Row) (k : S.Key) : Multiset S.Row :=
  m.filter (fun r => S.key r = k)

open Classical in
/--
Group sparsity counts the nonempty groups plus, in each group, the number
of coordinates with nonzero net charge (from the group's rows).
-/
def sparsity (m : Multiset S.Row) : ℕ :=
  ∑ᶠ k, ((if S.group m k = 0 then 0 else 1) +
    Nat.card {c // S.charges (S.group m k) c ≠ 0})

structure SmallA : Prop where
  cap : S.cap ≤ s.N * s.B (peak + 10^20)
  sparse : ∀ x m, S.Valid x m → S.sparsity m ≤ s.N * s.B (peak-gap)
  group : ∀ x m, S.Valid x m → ∀ k, (S.group m k).card ≤ s.B (10^950)

/-- Final size budget is below host bandwidth even allowing large overheads. -/
def SmallB : Prop := S.cap ≤ s.N * s.B (peak - gap/10)

end Soup

namespace Scale

variable (s : Scale)

abbrev Pin := Fin (s.D+1)

abbrev Cables := Fin s.L → Fin s.n → Bool

/-- Flip pid in one hypercube dimension. -/
def neighbor (p : s.pid) (i : Fin s.L) : s.pid :=
  fun j => if j = i then !(p j) else p j

theorem neighbor_neighbor (p : s.pid) (i : Fin s.L) :
    s.neighbor (s.neighbor p i) i = p := by
  funext j
  by_cases h : j = i <;> simp [neighbor, h]

/-- Each cable is shared by its two processors in reverse order. -/
def Paired (c : s.pid → s.Cables) : Prop :=
  ∀ p i j, c p i j = c (s.neighbor p i) i j.rev

abbrev Wiring := {c : s.pid → s.Cables // s.Paired c}

end Scale

/-- See file header. -/
abbrev Host (s : Scale) := s.pid → Bool → s.Pin → s.Cables → ℤ

namespace Host

variable {s : Scale} (F : Host s)

def pinCounts (x : s.Input) (i : s.Pin) : ℤ :=
  ∑ᶠ c : s.Wiring, ∏ p, F p (x p) i (c.val p)

def val (x : s.Input) : ℝ :=
  ∑ i : s.Pin, (2 : ℝ) ^ (-(i.val : ℤ)) * F.pinCounts x i

end Host
end OAI.NumberTheory.Transcendence.Tensor.Diagonal
end
end
end

section
-- module Solutions.OAIQ845VU.Transcendence_Tensor_Diagonal_DiskCable
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

/-!
# Cable assemblies

Genus control when gluing panels along the cables of the host architecture
(processors at vertices of the hypercube).
-/

section
noncomputable section
namespace OAI.NumberTheory.Transcendence.Tensor.Diagonal.Scale
open Map

variable (s : Scale)


def cableTerm (a : ℕ) (i : Fin s.L) (j : Fin s.n) : Fin (a + s.L*s.n) :=
  Fin.natAdd a (finProdFinEquiv (i,j))

theorem cableTerm_injective (a : ℕ) :
    Function.Injective (Function.uncurry (s.cableTerm a)) :=
  (Fin.natAdd_injective ..).comp finProdFinEquiv.injective

def cableFlip (x : Σ _p : s.pid, Fin s.L × Fin s.n) : Σ _p : s.pid, Fin s.L × Fin s.n :=
  ⟨s.neighbor x.1 x.2.1, x.2.1, x.2.2.rev⟩

theorem cableFlip_involutive : Function.Involutive s.cableFlip := by
  intro x
  simp [cableFlip,neighbor_neighbor]


/-! A block of vectors summed over the entire width of a cable contributes
one linear test (on the horizontal component of the flow). With those
tests zero, the area decouples into contributions from the individual
cables, which cancel between the two ends. -/

end OAI.NumberTheory.Transcendence.Tensor.Diagonal.Scale
end
end
end

section
-- module Solutions.OAIQ845VU.Transcendence_Tensor_Diagonal_DiskEuler
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

/-!
# Euler certificate of the disk identity

The cut faces are the orbits of the corner permutation, with breaks at
the boundary stubs. We show that for connected maps with nonempty boundary
the disk identity is characterized by:

* a dimension count on the space of cut-face potentials (Euler formula),
* an order condition on the cut faces running along the boundary.

This is a discrete Stokes argument using duality: disk is equivalent to
the possibility of integrating every flow into cut-face potentials
with prescribed boundary traces.
-/

section
noncomputable section
namespace OAI.NumberTheory.Transcendence.Tensor.Diagonal.Map.Euler

open Function Module
open scoped Classical

section Prefix

variable {n : ℕ}

theorem cycle_induction [NeZero n] {P : Fin n → Prop} (base : P 0)
    (step : ∀ i, P i → P (i+1)) (i : Fin n) : P i := by
  obtain _|n := n
  · exact Fin.elim0 i
  exact Fin.induction base (fun j => by simpa [Fin.coeSucc_eq_succ] using step j.castSucc) i

end Prefix

variable {V : Type}

namespace Net

variable {b : ℕ}

def single {α : Type} (a : α) (i : α) : ℚ :=
  if i = a then 1 else 0

theorem dot_single {α : Type} [Fintype α] (a : α) (w : α → ℚ) :
    ∑ i, w i * single a i = w a := by simp [single]

end Net

/-! ## Certifying cut-face roots

For a permutation of a finite set, with marked places to cut after, assign
labels canonically determining whether each node is the root of its run
(last element for a chain, minimum key for a cycle). Label also carries
the mark at the end of the run, if any. The check is local along the permutation.
-/

end OAI.NumberTheory.Transcendence.Tensor.Diagonal.Map.Euler
end
end
end

section
-- module Solutions.OAIQ845VU.Transcendence_Tensor_Diagonal_DiskPanel
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

/-!
# Panel checker

Use canonical names (rooted at terminal zero), the Euler certificate, and
two sums for the Euler relation. All the checks are radius-one.
-/

noncomputable section
namespace OAI.NumberTheory.Transcendence.Tensor.Diagonal

open Map Map.Euler Function

namespace PanelChecker

open scoped Classical
variable {M b : ℕ} {V : Type}

variable [NeZero b]

def root (t : Option (Fin b)) := decide (t = some 0)

end PanelChecker

end OAI.NumberTheory.Transcendence.Tensor.Diagonal
end
end

section
-- module Solutions.OAIQ845VU.Transcendence_Tensor_Diagonal_GrammarProject
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

/-!
# Projections of soup languages

A projection is a map forgetting some of the information on a record. It
maps balanced configurations upstairs to balanced configurations downstairs.
Fibers can therefore be studied over one fixed panel. An equivalence criterion
is unique liftability, which simplifies annotation by deterministic certificates.
We apply this in particular to "decks": knits with an extra layer of
numerical states.
-/

section

noncomputable section

namespace OAI.NumberTheory.Transcendence.Tensor.Diagonal

variable {b : ℕ} {D : Type}

/-! ## Economical coding of sockets -/

/-! ## Numerical layers -/

/-! ## Disintegration over projected configurations -/

open Classical

variable {I : Type} [Fintype I]

variable {X Y : I → Type} [∀ i, Fintype (X i)] [∀ i, Fintype (Y i)]

def CostGate.coeff (C : CostGate D) (j : ℤ) (q : D → ℤ) : ℝ :=
  if C.Accept j q then 2 ^ (C.exponent j q) else 0

end OAI.NumberTheory.Transcendence.Tensor.Diagonal
end
end
end

section
-- module Solutions.OAIQ845VU.Transcendence_Tensor_Diagonal_GrammarZipper
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

/-!
# Programming assemblies of windows

We have a collection of connected windows with sockets on their boundaries.
We want to assemble windows (allowing repeated copies) subject to boundary
balance. This can itself be done in a soup language. Turn each window into
many records (one per vertex); we program the sockets so that every window
necessarily appears as a unit.

We prove:

* Pack the records of given window types, with multiplicity; if boundary balance
  holds, choose a wiring on boundaries, glue, and match all sockets.
* Conversely every balanced multiset is of this form.
* If moreover one doesn't repeat a window type, and boundary sockets are
  injective, then so are all sockets.

We also factor a configuration's numerical weight over a glued family.

These are abstract formulations of the "zipper" for diagonal compression.
See `Replace` for application to windows substituting for others in a disk.
-/

section

noncomputable section

namespace OAI.NumberTheory.Transcendence.Tensor.Diagonal

open Function

variable {K X V W I : Type} {b : ℕ}

namespace Window

variable {k : I → ℕ}

/-- Type of stubs, given family of window arities. -/
abbrev Stubs (k : I → ℕ) := (i : I) × Fin (k i)

end Window

/-! ### Factorization of numerical values -/

/-! ### Terminal and cost statistics on assemblies -/

variable {Y D : Type}

/-- Multiset of observations at terminals. -/
def observations (terminal : X → Option (Fin b)) (bit : X → Bool) (m : Multiset X) :
    Multiset (Fin b × Bool) :=
  m.bind fun r => (terminal r).elim 0 fun i => {(i,bit r)}

section
variable (t : X → Option (Fin b)) (β : X → Bool)

theorem mem_observations (m : Multiset X) (i : Fin b) (y : Bool) :
    (i,y) ∈ observations t β m ↔ ∃ r ∈ m, t r = some i ∧ β r = y := by
  rw [observations, Multiset.mem_bind]
  refine exists_congr fun r => and_congr_right fun _ => ?_
  cases (t r) <;> simp [@eq_comm _ i, @eq_comm _ y]

theorem observations_eq_zero (m : Multiset X) :
    observations t β m = 0 ↔ ∀ r ∈ m, t r = none := by
  rw [Multiset.eq_zero_iff_forall_notMem]
  constructor
  · intro h r hr
    cases he : t r with
    | none => rfl
    | some i => exact (h _ ((mem_observations ..).mpr ⟨r,hr,he,rfl⟩)).elim
  · rintro h ⟨i,y⟩ hi
    obtain ⟨r,hr,he,_⟩ := (mem_observations ..).mp hi
    rw [h r hr] at he
    cases he

theorem count_observations (m : Multiset X) (i : Fin b) :
    ((observations t β m).map Prod.fst).count i = (m.map t).count (some i) := by
  induction m using Multiset.induction_on with
  | empty => simp [observations]
  | cons r m ih =>
    unfold observations at ih ⊢
    rw [Multiset.cons_bind, Multiset.map_add, Multiset.count_add, ih]
    cases he : t r <;> simp [he, Multiset.count_cons, Multiset.count_singleton, add_comm]

theorem observations_map (m : Multiset Y) (f : Y → X) :
    observations t β (m.map f) = observations (t ∘ f) (β ∘ f) m := by
  rw [observations, Multiset.bind_map]
  rfl

theorem observations_bind (m : Multiset Y) (f : Y → Multiset X) :
    observations t β (m.bind f) = m.bind (fun y => observations t β (f y)) :=
  Multiset.bind_assoc ..

end

/-! ### Counting soups and tuples of soups -/

namespace Grammar

theorem finite_card_list [Finite X] {f : Y → List X} (hf : Injective f)
    {n : ℕ} (hn : ∀ y, (f y).length ≤ n) :
    Finite Y ∧ Nat.card Y ≤ (Nat.card X + 1)^n := by
  let read (y : Y) (i : Fin n) := (f y)[i.val]?
  have hi : Injective read := by
    intro y z h
    apply hf
    refine List.ext_getElem? fun i => ?_
    by_cases he : i < n
    · exact congrFun h ⟨i,he⟩
    · simp [List.getElem?_eq_none ((hn y).trans (not_lt.mp he)),
        List.getElem?_eq_none ((hn z).trans (not_lt.mp he))]
  exact ⟨Finite.of_injective _ hi, by simpa [Nat.card_fun] using Nat.card_le_card_of_injective _ hi⟩

theorem finite_card_soup [Finite X] {f : Y → Multiset X} (hf : Injective f)
    {n : ℕ} (hn : ∀ y, (f y).card ≤ n) :
    Finite Y ∧ Nat.card Y ≤ (Nat.card X + 1)^n := by
  have inj : Injective (Multiset.toList (α := X)) :=
    LeftInverse.injective (g := (↑·)) (fun _ => by simp)
  exact finite_card_list (inj.comp hf) fun y => by simpa using hn y

end Grammar

end OAI.NumberTheory.Transcendence.Tensor.Diagonal
end
end
end

section
-- module Solutions.OAIQ845VU.Transcendence_Tensor_Diagonal_GrammarReset
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

/-!
# Resetting a grammar

Introduce the quantitative invariants for a single grammar and the operation at
the start of each round. Most information is **demoted** to numerical state. We
retain only the "metadata" (structural parameters like temperature and additive
statistics like exponent) on the structural layer and add the local certificates
there. This keeps the structural layer extremely small: the *whole-part descriptions*
for surgery are then affordable.

The precise statement uses a `Kit.Refines` map from the new kit to the old one,
so this operation is exact. On the structural level we may have introduced
configurations with no numerical states, and for later surgery it's crucial to
certify *even those* as good panels with small cuts.

We also give initialization from a slab here.
-/

section

noncomputable section

namespace OAI.NumberTheory.Transcendence.Tensor.Diagonal.Grammar

open Function

variable {b : ℕ} {D : Type} {rate K w Z n : ℕ}

/-- Label cost ceiling for planning the reset. Here `n` controls both panel size
and number of terminals; `e` is a separator label exponent and `d` is the
number of charge dimensions. -/
def overhead (K e n Z d : ℕ) : ℕ :=
  let prof := (n+1) * (2 * ((K+1) * (2*Z+1)^d))
  let label := prof * ((n+n+2)^1000 * (n+2)^e)
  (label * (label * 4)^4 + 2)^K

section

variable [NeZero b]

namespace Reset

/-- Structural data retained from the record. -/
abbrev Profile (b : ℕ) (D : Type) (K Z : ℕ) :=
  Option (Fin b) × Bool × Fin (K+1) × (D → (Finset.Icc (-(Z:ℤ)) (Z:ℤ)))

end Reset
end

/-! ## Initialization -/

/-! ## Accounting across bundles -/

end OAI.NumberTheory.Transcendence.Tensor.Diagonal.Grammar
end
end
end

section
-- module Solutions.OAIQ845VU.Transcendence_Tensor_Diagonal_GrammarExpand
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

/-!
# The catalog for a compression round

Let the width parameter be `w`, and write `W = 2*w` for the patch width.

* Parts touching a terminal or having any positive temperature are left
  geometrically alone. They cool by one degree, with zero exponent increment.
* All others use the patch expansion. Deposit heat on the alternatives
  near either extreme of the exponent window. The logarithmic state
  count at temperature `h` stays within a bound linear in `(h+1)*w`.
* Introduce four new charges: volume before replacement, negative previous
  exponent coordinate, scaled low count, and new exponent. On accepted inputs
  of bounded volume the new gate then implements exactly the `Clip` filter.
* The volume accounting ensures shrinkage, to be applied when the high and
  low tails are sparse.

Here we set this up and check all the local bounds. Global (bundle) estimates
are handled separately.
-/

section

noncomputable section

namespace OAI.NumberTheory.Transcendence.Tensor.Diagonal.Grammar

/-- Fixed parameters across all rounds. `K` is both part cap
and maximal temperature. `a` is the targeted volume shrink factor.
`M` comes from the patch rule. -/
structure Params where
  a : ℕ
  K : ℕ
  M : ℕ
  apos : 0 < a
  kpos : 0 < K

/-- Patch width. -/
def patchBits (w : ℕ) := 2*w

namespace Params

variable (p : Params)

/-- Cut parameter. -/
def rate := 12*p.a

/-- Volume contribution of a record will be `q` to the power of its temperature. -/
def q := 4*p.a*(p.K+1)

/-- Damage allowance for a high or low alternative. -/
def damage := 48*p.a*p.K * p.q^p.K

/-- Density denominator for each exceptional tail. -/
def B := 2*p.damage

/-- Wide state-count and message budget multiplier. -/
def F := 1000*(p.K+1)

/-- Factor cost multiplier including slack for unions over configurations
and boundary data. -/
def C := p.F*(12*p.K) + 2*p.F + 4

/-- Low patch window. -/
def L := max (8*p.B*(p.C+2)) (2*p.M+1)

/-- High patch window. -/
def H := 2*p.B*p.L

/-- Common wide bit bound. -/
def bits (w : ℕ) := p.F * patchBits w

def low (w : ℕ) (e : ℤ) : ℕ :=
  if 2*e ≤ -(p.L:ℤ) * patchBits w then 1 else 0

def high (w : ℕ) (e : ℤ) : ℕ :=
  if 2*(p.B:ℤ)*p.L*patchBits w ≤ e then 1 else 0

end Params

/-! ## Gate extension -/

variable {D : Type}

inductive Field4
  | vol | neg | low | exponent
  deriving DecidableEq

instance instFintypeField4 : Fintype Field4 :=
  ⟨{.vol, .neg, .low, .exponent}, fun x => by cases x <;> simp⟩

abbrev Extended (D : Type) := D ⊕ Field4

def four (old : D → ℤ) (v n l e : ℤ) : Extended D → ℤ
  | .inl d => old d
  | .inr .vol => v
  | .inr .neg => n
  | .inr .low => l
  | .inr .exponent => e

namespace Params

variable (p : Params)

/-- Budget paid for exponent depth in this round. -/
def depth (w N : ℕ) := 2*p.L * patchBits w * N

/-! ## Single-window bounds -/

variable {b : ℕ}
  {w Z n : ℕ}

/-! ## Catalog assembly -/

/-! ## Updating local invariants -/

/-- Enough charge headroom on the old side to cleanly state the update. -/
def buffer (w : ℕ) := p.K*p.q^p.K + p.B + (p.H+p.M)*patchBits w

/-! ## Joint use of local bounds -/

end Params

end OAI.NumberTheory.Transcendence.Tensor.Diagonal.Grammar
end
end
end

section
-- module Solutions.OAIQ845VU.Transcendence_Tensor_Diagonal_GrammarStep
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

/-!
# A round on a bundle

All slabs use the same public gate and parameters. We analyze the catalog
outputs jointly; the volume filter in the new gate ensures we come from
old accepted structural configurations within the volume bound. In going
forward we can restrict to those inputs because any nonzero contribution
comes from a lift, on which the old volume bound is assumed. Even at
zero input weight (e.g. empty numerical lift), the clipped evaluation
holds for the whole fiber.

This file is also where we pay for unions over all data and configurations.
Finally we give the schedule for iterating, verify all asymptotic
inequalities, and assemble the compressor.
-/

section

noncomputable section

namespace OAI.NumberTheory.Transcendence.Tensor.Diagonal.Grammar

/-! ## The round schedule -/

namespace Params

variable (p : Params)

def dim (r : ℕ) := 1 + 4*r

/-! ## Iteration

All schedules depend only on parameters and round. We iterate simultaneously
over a library of slabs, but require the inequalities for *any* bundle from
that library.
-/

/-! ## Comparing costs at large scales -/

open Filter

end Params
end OAI.NumberTheory.Transcendence.Tensor.Diagonal.Grammar
end
end
end

section
-- module Solutions.OAIQ845VU.Transcendence_Tensor_Diagonal_SoupFast
attribute [-simp] _root_.OAI.NumberTheory.Transcendence.Tensor.Diagonal.Codec.len_equiv _root_.OAI.NumberTheory.Transcendence.Tensor.Diagonal.Codec.len_option _root_.OAI.NumberTheory.Transcendence.Tensor.Diagonal.Codec.len_pi _root_.OAI.NumberTheory.Transcendence.Tensor.Diagonal.Codec.len_prod _root_.OAI.NumberTheory.Transcendence.Tensor.Diagonal.Codec.len_restrict _root_.OAI.NumberTheory.Transcendence.Tensor.Diagonal.Codec.len_subtype _root_.OAI.NumberTheory.Transcendence.Tensor.Diagonal.Codec.len_sum
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

/-!
# Bit-complexity requirements on a Soup and Phase B specification

These are *local* formats. For example the number of charge coordinates
can be extremely large: we only require that all the *nonzero* charges at
an individual row can be specified together, through a sparse array with
correct sum. We also specify recognizers for the row, key, and coordinate
alphabets. This means the same object can be used:

* by a hypercube Host, where rows are densely packed across processors and
  checking the constraints involves sorting by coordinate;
* to synthesize a planar tensor evaluating a bounded-volume subsum, where
  brute force checks (e.g., visiting a coordinate once for each appearance)
  are also allowed;
* internally, transferring constraints to a new Soup through the recut.

We include the elementary calculus so across these uses the sparsity
and bit costs have the same definitions.
-/

section
noncomputable section

namespace OAI.NumberTheory.Transcendence.Tensor.Diagonal

open Classical

/-- A point mass in a charge vector. -/
def postAt {C : Type*} (c : C) (z : ℤ) : C → ℤ :=
  fun x => if x = c then z else 0

theorem postAt_apply {C : Type*} (a b : C) (z : ℤ) :
    postAt a z b = if b = a then z else 0 := rfl

@[simp] theorem postAt_zero {C : Type*} (a : C) : postAt a 0 = 0 := by
  ext; simp [postAt]

namespace Codec

variable {C : Type} {σ : Type}

/--
A sparse charge-vector expression, with fixed arity. `dst` and `amount`
use a per-coordinate, per-bit cost as usual. `I` is a parameter so when
needed we can normalize it (see `Emits.pad`).
-/
structure Emissions (c : Codec C) (w : ℕ) (S : Signals σ) (k : ℕ)
    (charge : σ → C → ℤ) (I : Type) [Fintype I] where
  dst : I → σ → C
  amount : I → σ → ℤ
  dst_easy : ∀ i, c.Easy w S k (dst i)
  amount_easy : ∀ i, Digits w S k (amount i)
  small : ∀ i x, (amount i x).natAbs ≤ 2 ^ k
  spec : ∀ x, charge x = ∑ i, postAt (dst i x) (amount i x)

/-- Can emit sparse charges at cost budget `k`. -/
def Emits (c : Codec C) (w : ℕ) (S : Signals σ) (k : ℕ)
    (charge : σ → C → ℤ) : Prop :=
  ∃ (I : Type) (_ : Fintype I), Fintype.card I ≤ k ∧
    Nonempty (c.Emissions w S k charge I)

end Codec

namespace Soup

variable {s : Scale}

/-- pid and its associated input bit. -/
def inputCodec (s : Scale) : Codec (s.pid × Bool) :=
  (Codec.word (Fin s.L)).prod Codec.bool

/-- Local description of a Soup. -/
structure FastData (A : Soup s) (w k : ℕ) where
  row : Codec A.Row
  key : Codec A.Key
  coord : Codec A.Coord
  row_fast : row.Fast w k
  key_fast : key.Fast w k
  coord_fast : coord.Fast w k
  key_easy : key.Easy w row.src k A.key
  threshold_easy : Bit w coord.src k A.threshold
  weight_easy : Digits w row.src k A.weight
  exp_small : ∀ r, (A.exp r).natAbs ≤ 2 ^ k
  exp_easy : Digits w row.src k A.exp
  charge_emits : coord.Emits w row.src k A.charge
  ext_emits : coord.Emits w (inputCodec s).src k (fun p => A.extCharge p.1 p.2)

def Fast (A : Soup s) (w k : ℕ) : Prop := Nonempty (A.FastData w k)

def FastA (A : Soup s) : Prop := A.Fast (s.B 1000) (s.B (10^200))

def FastB (A : Soup s) : Prop := A.Fast (s.B 30000) (s.B (10^600))

end Soup

/--
At all sufficiently large scales, any Soup meeting the phase-A
volume, key-sparsity and local complexity requirements can be
simultaneously approximated (mod 2) at every input by one meeting
the phase-B requirements.
-/
def PhaseB : Prop :=
  ∃ T : ℕ, ∀ s : Scale, T ≤ s.T →
    ∀ A : Soup s, A.SmallA → A.FastA →
      ∃ B : Soup s, B.SmallB ∧ B.FastB ∧ ∀ x, Near (1/4) (A.val x) (B.val x)

/-! ## Emission calculus -/

namespace Codec

variable {σ C : Type} {c : Codec C} {S : Signals σ}
  {w k : ℕ} {q : σ → C → ℤ}


namespace Emissions

variable {I : Type} [Fintype I]

/-- Increasing cost budget. -/
def mono (r : c.Emissions w S k q I) {k'} (h : k ≤ k') :
    c.Emissions w S k' q I where
  dst := r.dst
  amount := r.amount
  dst_easy i := (r.dst_easy i).mono h
  amount_easy i := (r.amount_easy i).mono h
  small i x := (r.small i x).trans (Nat.pow_le_pow_right (by decide) h)
  spec := r.spec

/-- Empty activity on arbitrary index set (if there is a destination). -/
def idle (a : C) : c.Emissions w S k (fun _ => 0) I where
  dst _ _ := a
  amount _ _ := 0
  dst_easy _ := .const _
  amount_easy _ := .const _
  small _ _ := Nat.zero_le _
  spec _ := by simp

/-- Concatenate emissions without changing the per-slot cost. -/
def add (r : c.Emissions w S k q I)
    {J : Type} [Fintype J] {q'} (r' : c.Emissions w S k q' J) :
    c.Emissions w S k (fun x => q x + q' x) (I ⊕ J) where
  dst := Sum.elim r.dst r'.dst
  amount := Sum.elim r.amount r'.amount
  dst_easy
    | .inl i => r.dst_easy i
    | .inr j => r'.dst_easy j
  amount_easy
    | .inl i => r.amount_easy i
    | .inr j => r'.amount_easy j
  small
    | .inl i => r.small i
    | .inr j => r'.small j
  spec x := by
    rw [Fintype.sum_sum_type]
    exact congrArg₂ (· + ·) (r.spec x) (r'.spec x)

def reindex (r : c.Emissions w S k q I) {J : Type} [Fintype J] (e : J ≃ I) :
    c.Emissions w S k q J where
  dst j := r.dst (e j)
  amount j := r.amount (e j)
  dst_easy j := r.dst_easy (e j)
  amount_easy j := r.amount_easy (e j)
  small j := r.small (e j)
  spec x := (r.spec x).trans
    (e.sum_comp (fun i => postAt (r.dst i x) (r.amount i x))).symm

end Emissions

namespace Emits

/-- Uniform arity (add amount-zero slots if necessary). -/
theorem pad [Nonempty C] (h : c.Emits w S k q) :
    Nonempty (c.Emissions w S k q (Fin k)) := by
  obtain ⟨I,_,hI,⟨r⟩⟩ := h
  let e : Fin k ≃ I ⊕ Fin (k - Fintype.card I) :=
    Fintype.equivOfCardEq (by simp [Nat.add_sub_of_le hI])
  let r' := (r.add (Emissions.idle (Classical.ofNonempty (α := C)))).reindex e
  simpa using Nonempty.intro r'

end Emits
end Codec

end OAI.NumberTheory.Transcendence.Tensor.Diagonal
end
end
end

section
-- module Solutions.OAIQ845VU.Transcendence_Tensor_Diagonal_Host
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

/-!
# The diagonal host (specification)

Ultimately any simple host would be compressible by a soup (given the
contradiction hypothesis of the tensor lower bound). Here we specify the
converse half of the diagonal: a single host universal enough to simulate
any such soup, and add one. More precisely given a soup there are input
bits (encoding local challenge tables for this soup) such that the host
has the same value plus one — where the soup is run on **the very same input**.

Construction outline:

* The host checks assignments of packed slots to processors.
* Additive charges check not only the simulated soup conditions but also
  permission for slot data according to the input bits. All these conditions
  are checked by distributed sorting.
* Permission tables will suffice: we can translate each simulated soup
  into a suitable table, using the local bit budget to keep the table index short.

This is a variant of the linked-processor universal simulation in the
stabilizer-rank reference. We go directly by local checking of trace
data (no general machine model).
-/

section
noncomputable section
namespace OAI.NumberTheory.Transcendence.Tensor.Diagonal

namespace Scale
open Codec
variable (s : Scale)

/-- Information supplied to a local tensor in addition to incident cables. -/
abbrev Header := s.pid × Bool × s.Pin

abbrev Invoc := s.Header × s.Cables

abbrev pidCodec : Codec s.pid := word _
abbrev pinCodec : Codec s.Pin := fin _
abbrev headerCodec : Codec s.Header := s.pidCodec.prod (bool.prod s.pinCodec)
abbrev cablesCodec : Codec s.Cables := pi (fun _ => word _)
abbrev invocCodec : Codec s.Invoc := s.headerCodec.prod s.cablesCodec

end Scale

namespace Host

variable {s : Scale}

/-- Uncurried. -/
def run (F : Host s) : s.Invoc → ℤ
  | ((p, b, i), c) => F p b i c

/-- Local tensors are simple deterministic bounded signed tables. -/
structure Fast (F : Host s) : Prop where
  bound (p b i c) : |F p b i c| ≤ 1
  digits : Digits (s.B 50) s.invocCodec.src (s.B (10^1200)) F.run

end Host

/-- Diagonalizing host specification. -/
def HostDiagonal : Prop :=
  ∀ s : Scale, ∃ F : Host s, F.Fast ∧
    ∀ S : Soup s, S.SmallB → S.FastB → ∃ x, F.val x = 1 + S.val x

end OAI.NumberTheory.Transcendence.Tensor.Diagonal
end
end
end

section
-- module Solutions.OAIQ845VU.Transcendence_Tensor_Diagonal_HostNetwork
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

/-!
# Distributed verification of traces

We are constructing the diagonalizing host. The state guessed at each
processor will include blocks of records; the global specifications
include sorting and scanning copies of the distributed records. We need
the host tensors to check these specs from data in their immediate
neighborhoods, at bounded costs, and with unique trace witnesses.

Here we formalize this for **networks**. Each layer is given by
an update rule on each entry which can peek at the partner (index
toggling one bit). Records are distributed in blocks at processors
of the hypercube, so layer correctness is checkable locally.

Our networks:

* distributed Batcher sorting from the VP vs VNP release;
* cyclic shift to access predecessor (so we can verify a recurrence
  in a scan of the array).

Thus the traces and their verification can be very simple: logarithmic
or squared-logarithmic layers and direct checks of each update.
-/

section
noncomputable section
namespace OAI.NumberTheory.Transcendence.Tensor.Diagonal.Host

open Codec
variable {s : Scale} {α : Type} {b h : ℕ}

/-! ## Layout -/

abbrev Pos (b : ℕ) := Fin (2 ^ b)

abbrev Block (h : ℕ) (α : Type) := Pos h → α

abbrev blockCodec (h : ℕ) (c : Codec α) : Codec (Block h α) :=
  pi fun _ => c

theorem testBit_hi (i : Pos b) {j : ℕ} (hj : b ≤ j) : i.val.testBit j = false :=
  Nat.testBit_lt_two_pow (i.isLt.trans_le <| Nat.pow_le_pow_right (by decide) hj)

theorem pos_ext {i i' : Pos b} (e : ∀ j, j < b → i.val.testBit j = i'.val.testBit j) : i = i' :=
  Fin.ext (Nat.eq_of_testBit_eq (fun j => (lt_or_ge j b).elim (e j)
    fun hj => by rw [testBit_hi i hj, testBit_hi i' hj]))

def bitEquiv (b : ℕ) : Pos b ≃ (Fin b → Bool) :=
  Equiv.ofBijective (fun i j => i.val.testBit j.val)
    ((Fintype.bijective_iff_injective_and_card _).mpr
      ⟨fun _ _ e => pos_ext (fun j hj => congrFun e ⟨j, hj⟩), by simp [Pos]⟩)

def site (s : Scale) : s.pid ≃ Pos s.L := (bitEquiv _).symm

def slot (s : Scale) (h : ℕ) : (s.pid × Pos h) ≃ Pos (s.L+h) :=
  (((site s).prodCongr (.refl _)).trans finProdFinEquiv).trans (finCongr (pow_add ..).symm)

def flatten (s : Scale) (h : ℕ) : (s.pid → Block h α) ≃ Block (s.L+h) α :=
  (Equiv.curry ..).symm.trans ((slot s h).arrowCongr (.refl _))

variable {σ : Type} {w k : ℕ} {S : Signals σ}

abbrev Dir (s : Scale) := Option (Fin s.L)

/-- Direction `none` looks at own processor. -/
def look (p : s.pid) : Dir s → s.pid := fun d => Option.elim d p (s.neighbor p)

abbrev star (x : s.pid → α) (p : s.pid) : Dir s → α := x ∘ look p

theorem fast_pi_fin {c : Codec α} (n : ℕ) (h : c.Fast w k) :
    (pi (fun _ : Fin n => c)).Fast w (n * (k+1)) := by
  simpa only [Nat.card_fin] using Fast.pi (fun _ : Fin n => h)

/-! ## Networks -/

/-! ## Sorting -/

/-! ## Cyclic shift -/

/-- Predecessor with wraparound. -/
def prev {n : ℕ} (i : Fin n) : Fin n :=
  ⟨if i.val = 0 then n - 1 else i.val - 1, by split <;> omega⟩

namespace Shift

open Classical

/-- A borrow enters bit `j` when all lower bits are zero. -/
def Owe (x j : ℕ) : Prop := ∀ t < j, x.testBit t = false

def source (t : ℕ) (i : Pos b) : Pos b :=
  (bitEquiv b).symm fun j => i.val.testBit j.val ^^ decide (j.val < t ∧ Owe i j.val)

theorem source_test (t : ℕ) (i : Pos b) {j : ℕ} (hj : j < b) :
    (source t i).val.testBit j = (i.val.testBit j ^^ decide (j < t ∧ Owe i j)) :=
  congrFun ((bitEquiv b).apply_symm_apply _) ⟨j, hj⟩

theorem source_zero (i : Pos b) : source 0 i = i := by
  apply pos_ext; intro j hj
  simp [source_test _ _ hj]

end Shift

open Shift

end OAI.NumberTheory.Transcendence.Tensor.Diagonal.Host
end
end
end

section
-- module Solutions.OAIQ845VU.Transcendence_Tensor_Diagonal_HostCargo
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

/-!
# Distributed cargo check

Each site fields a block of letters: signed amounts addressed to named
addresses. A global condition ("fit") asks, for each address, that the
total addressed to it is at most its threshold (0 or 1).

Certificate: traces. Sort all letters by address. For each segment of
equal-address letters, take the running sum (the certificate includes
these accumulator values). Shift a copy of this array by one to enable
local checking of

* correspondence with the sorted array;
* accumulator recurrence, including resets;
* bound at each segment end.

We prove this works with unique witnesses, a small enough certificate,
and a cheap local predicate. Later this will check global additive conditions
in the signed count computed by our host.
-/

section
noncomputable section
namespace OAI.NumberTheory.Transcendence.Tensor.Diagonal.Host

set_option exponentiation.threshold 6000

open Codec
variable (s : Scale)

/-- Bit length for amounts and labels. -/
def span := s.B (10^610)

/-- Log letters per site. -/
def ch := (peak-gap/20) * s.T

theorem pow_ch : 2 ^ ch s = s.B (peak-gap/20) := (s.B_eq _).symm

abbrev Label := Fin (span s) → Bool
abbrev labelCodec : Codec (Label s) := word _

/-- Address used to model a soup coordinate; includes threshold. -/
abbrev Box := Bool × Label s
abbrev boxCodec : Codec (Box s) := bool.prod (labelCodec s)

/-- Address space; besides boxes, three specials (cardinality
and two directions of exponent) and a space for permission requests. -/
abbrev Addr := Box s ⊕ (Fin 3 ⊕ s.pid)
abbrev addrCodec : Codec (Addr s) := (boxCodec s).sum ((fin 3).sum s.pidCodec)

abbrev Amt := Signed (span s)
abbrev amtCodec : Codec (Amt s) := signed _

structure Letter where
  addr : Addr s
  amt : Amt s

def letterEquiv : Letter s ≃ Addr s × Amt s where
  toFun l := (l.addr, l.amt)
  invFun p := ⟨p.1, p.2⟩
  left_inv _ := rfl
  right_inv _ := rfl

abbrev letterCodec := ((addrCodec s).prod (amtCodec s)).equiv (letterEquiv s)

variable {s}

def threshold : Addr s → Bool
  | .inl p => p.1
  | .inr _ => false

def limit (d : Addr s) : ℤ := (threshold d).toNat

def charge (l : Letter s) (d : Addr s) : ℤ :=
  postAt l.addr l.amt.val d

/-- Our global condition on a collection of letter blocks. -/
def Fits (x : s.pid → Block (ch s) (Letter s)) : Prop :=
  ∀ d, ∑ p, ∑ i, charge (x p i) d ≤ limit d

namespace Letter

def rank (l : Letter s) :=
  toLex ((addrCodec s).encNat l.addr, (amtCodec s).encNat l.amt)

instance instLinearOrder : LinearOrder (Letter s) :=
  LinearOrder.lift' rank (fun _ _ h =>
    let h1 := Prod.mk.inj (toLex.injective h)
    (letterEquiv s).injective <| Prod.ext
      ((addrCodec s).encNat.injective h1.1)
      ((amtCodec s).encNat.injective h1.2))

end Letter

instance instFiniteLetter (s : Scale) : Finite (Letter s) := (letterCodec s).finite_dom


namespace Cargo

abbrev b (s : Scale) := s.L + ch s
def accBits (s : Scale) := b s + span s
abbrev Acc (s : Scale) := Signed (accBits s)
abbrev accCodec (s : Scale) : Codec (Acc s) := signed _

abbrev Bundle (s : Scale) := Letter s × Acc s
abbrev bundleCodec (s : Scale) : Codec (Bundle s) := (letterCodec s).prod (accCodec s)

/-- New segment? -/
def Cut (i : Pos (b s)) (l m : Letter s) : Prop :=
  i.val = 0 ∨ l.addr ≠ m.addr

open Classical

/-- The accumulator recurrence plus the test at segment end. -/
def Step (i : Pos (b s)) (curr before : Bundle s) : Prop :=
  curr.2.val = curr.1.amt.val + (if Cut i curr.1 before.1 then 0 else before.2.val) ∧
    (Cut i curr.1 before.1 → before.2.val ≤ limit before.1.addr)

section Running
variable (a : Block (b s) (Letter s))

/-- Correct accumulator value on a sorted array. -/
def running (i : Pos (b s)) : Acc s :=
  ⟨∑ j, if j ≤ i then charge (a j) (a i).addr else 0, by
    apply (Int.natAbs_sum_le ..).trans
    apply (Finset.sum_le_sum (g := fun _ => 2 ^ span s) _).trans
    · simp [Pos, accBits, pow_add]
    · intro j _
      rw [charge, postAt_apply]
      split_ifs
      · exact (a j).amt.property
      all_goals exact Nat.zero_le _⟩

end Running

/-! ## Certificate -/

abbrev CargoBlock (s : Scale) := Block (ch s) (Letter s)
abbrev AccBlock (s : Scale) := Block (ch s) (Acc s)

end Cargo

/-! ## Complexity -/

theorem fast_word_fin (w n : ℕ) : (word (Fin n)).Fast w n := by
  simpa only [Nat.card_fin] using fast_word (Fin n) (w := w)

section

variable (s) (w : ℕ)

theorem fast_label : (labelCodec s).Fast w (span s) :=
  fast_word_fin ..

set_option maxRecDepth 4000000 in
theorem fast_box : (boxCodec s).Fast w (s.B (10^611)) :=
  (fast_bool.prod (fast_label s w)).mono ((@Nat.le_trans (@HAdd.hAdd Nat Nat Nat (@instHAdd Nat instAddNat) (@HAdd.hAdd Nat Nat Nat (@instHAdd Nat instAddNat) (@OfNat.ofNat Nat (nat_lit 1) (instOfNatNat (nat_lit 1))) (OAI.NumberTheory.Transcendence.Tensor.Diagonal.Host.span s)) (@OfNat.ofNat Nat (nat_lit 1) (instOfNatNat (nat_lit 1)))) (OAI.NumberTheory.Transcendence.Tensor.Diagonal.BoundCore.v s (OAI.NumberTheory.Transcendence.Tensor.Diagonal.BoundCore.G.mk (nat_lit 0) (nat_lit 10000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000) (nat_lit 0) (nat_lit 3))) (OAI.NumberTheory.Transcendence.Tensor.Diagonal.Scale.B s (@HPow.hPow Nat Nat Nat (@instHPow Nat Nat (@NPow.toPow Nat (@Monoid.toNPow Nat Nat.instMonoid))) (@OfNat.ofNat Nat (nat_lit 10) (instOfNatNat (nat_lit 10))) (@OfNat.ofNat Nat (nat_lit 611) (instOfNatNat (nat_lit 611))))) (OAI.NumberTheory.Transcendence.Tensor.Diagonal.BoundCore.R_add s Bool.true (@HAdd.hAdd Nat Nat Nat (@instHAdd Nat instAddNat) (@OfNat.ofNat Nat (nat_lit 1) (instOfNatNat (nat_lit 1))) (OAI.NumberTheory.Transcendence.Tensor.Diagonal.Host.span s)) (@OfNat.ofNat Nat (nat_lit 1) (instOfNatNat (nat_lit 1))) (OAI.NumberTheory.Transcendence.Tensor.Diagonal.BoundCore.G.mk (nat_lit 0) (nat_lit 10000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000) (nat_lit 0) (nat_lit 2)) (nat_lit 2) (nat_lit 1) (OAI.NumberTheory.Transcendence.Tensor.Diagonal.BoundCore.R_add s Bool.true (@OfNat.ofNat Nat (nat_lit 1) (instOfNatNat (nat_lit 1))) (OAI.NumberTheory.Transcendence.Tensor.Diagonal.Host.span s) (OAI.NumberTheory.Transcendence.Tensor.Diagonal.BoundCore.G.mk (nat_lit 0) (nat_lit 10000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000) (nat_lit 0) (nat_lit 1)) (nat_lit 1) (nat_lit 1) (OAI.NumberTheory.Transcendence.Tensor.Diagonal.BoundCore.R_trans Bool.true (@OfNat.ofNat Nat (nat_lit 1) (instOfNatNat (nat_lit 1))) (OAI.NumberTheory.Transcendence.Tensor.Diagonal.BoundCore.v s (OAI.NumberTheory.Transcendence.Tensor.Diagonal.BoundCore.G.mk (nat_lit 0) (nat_lit 0) (nat_lit 0) (nat_lit 1))) (OAI.NumberTheory.Transcendence.Tensor.Diagonal.BoundCore.v s (OAI.NumberTheory.Transcendence.Tensor.Diagonal.BoundCore.G.mk (nat_lit 0) (nat_lit 10000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000) (nat_lit 0) (nat_lit 1))) (OAI.NumberTheory.Transcendence.Tensor.Diagonal.BoundCore.R_of_eq Bool.true (@OfNat.ofNat Nat (nat_lit 1) (instOfNatNat (nat_lit 1))) (OAI.NumberTheory.Transcendence.Tensor.Diagonal.BoundCore.v s (OAI.NumberTheory.Transcendence.Tensor.Diagonal.BoundCore.G.mk (nat_lit 0) (nat_lit 0) (nat_lit 0) (nat_lit 1))) (OAI.NumberTheory.Transcendence.Tensor.Diagonal.BoundCore.v_lit s (nat_lit 1))) (@Nat.le_of_lt (OAI.NumberTheory.Transcendence.Tensor.Diagonal.BoundCore.v s (OAI.NumberTheory.Transcendence.Tensor.Diagonal.BoundCore.G.mk (nat_lit 0) (nat_lit 0) (nat_lit 0) (nat_lit 1))) (OAI.NumberTheory.Transcendence.Tensor.Diagonal.BoundCore.v s (OAI.NumberTheory.Transcendence.Tensor.Diagonal.BoundCore.G.mk (nat_lit 0) (nat_lit 10000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000) (nat_lit 0) (nat_lit 1))) (OAI.NumberTheory.Transcendence.Tensor.Diagonal.BoundCore.lt_of_dom s (OAI.NumberTheory.Transcendence.Tensor.Diagonal.BoundCore.G.mk (nat_lit 0) (nat_lit 0) (nat_lit 0) (nat_lit 1)) (OAI.NumberTheory.Transcendence.Tensor.Diagonal.BoundCore.G.mk (nat_lit 0) (nat_lit 10000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000) (nat_lit 0) (nat_lit 1)) (@Eq.refl Bool Bool.true)))) (OAI.NumberTheory.Transcendence.Tensor.Diagonal.BoundCore.R_of_eq Bool.true (OAI.NumberTheory.Transcendence.Tensor.Diagonal.Scale.B s (@HPow.hPow Nat Nat Nat (@instHPow Nat Nat (@NPow.toPow Nat (@Monoid.toNPow Nat Nat.instMonoid))) (@OfNat.ofNat Nat (nat_lit 10) (instOfNatNat (nat_lit 10))) (@OfNat.ofNat Nat (nat_lit 610) (instOfNatNat (nat_lit 610))))) (OAI.NumberTheory.Transcendence.Tensor.Diagonal.BoundCore.v s (OAI.NumberTheory.Transcendence.Tensor.Diagonal.BoundCore.G.mk (nat_lit 0) (nat_lit 10000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000) (nat_lit 0) (nat_lit 1))) (OAI.NumberTheory.Transcendence.Tensor.Diagonal.BoundCore.v_B s (nat_lit 10000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000)))) (OAI.NumberTheory.Transcendence.Tensor.Diagonal.BoundCore.R_trans Bool.true (@OfNat.ofNat Nat (nat_lit 1) (instOfNatNat (nat_lit 1))) (OAI.NumberTheory.Transcendence.Tensor.Diagonal.BoundCore.v s (OAI.NumberTheory.Transcendence.Tensor.Diagonal.BoundCore.G.mk (nat_lit 0) (nat_lit 0) (nat_lit 0) (nat_lit 1))) (OAI.NumberTheory.Transcendence.Tensor.Diagonal.BoundCore.v s (OAI.NumberTheory.Transcendence.Tensor.Diagonal.BoundCore.G.mk (nat_lit 0) (nat_lit 10000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000) (nat_lit 0) (nat_lit 1))) (OAI.NumberTheory.Transcendence.Tensor.Diagonal.BoundCore.R_of_eq Bool.true (@OfNat.ofNat Nat (nat_lit 1) (instOfNatNat (nat_lit 1))) (OAI.NumberTheory.Transcendence.Tensor.Diagonal.BoundCore.v s (OAI.NumberTheory.Transcendence.Tensor.Diagonal.BoundCore.G.mk (nat_lit 0) (nat_lit 0) (nat_lit 0) (nat_lit 1))) (OAI.NumberTheory.Transcendence.Tensor.Diagonal.BoundCore.v_lit s (nat_lit 1))) (@Nat.le_of_lt (OAI.NumberTheory.Transcendence.Tensor.Diagonal.BoundCore.v s (OAI.NumberTheory.Transcendence.Tensor.Diagonal.BoundCore.G.mk (nat_lit 0) (nat_lit 0) (nat_lit 0) (nat_lit 1))) (OAI.NumberTheory.Transcendence.Tensor.Diagonal.BoundCore.v s (OAI.NumberTheory.Transcendence.Tensor.Diagonal.BoundCore.G.mk (nat_lit 0) (nat_lit 10000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000) (nat_lit 0) (nat_lit 1))) (OAI.NumberTheory.Transcendence.Tensor.Diagonal.BoundCore.lt_of_dom s (OAI.NumberTheory.Transcendence.Tensor.Diagonal.BoundCore.G.mk (nat_lit 0) (nat_lit 0) (nat_lit 0) (nat_lit 1)) (OAI.NumberTheory.Transcendence.Tensor.Diagonal.BoundCore.G.mk (nat_lit 0) (nat_lit 10000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000) (nat_lit 0) (nat_lit 1)) (@Eq.refl Bool Bool.true))))) (@Nat.le_trans (OAI.NumberTheory.Transcendence.Tensor.Diagonal.BoundCore.v s (OAI.NumberTheory.Transcendence.Tensor.Diagonal.BoundCore.G.mk (nat_lit 0) (nat_lit 10000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000) (nat_lit 0) (nat_lit 3))) (OAI.NumberTheory.Transcendence.Tensor.Diagonal.BoundCore.v s (OAI.NumberTheory.Transcendence.Tensor.Diagonal.BoundCore.G.mk (nat_lit 0) (nat_lit 100000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000) (nat_lit 0) (nat_lit 1))) (OAI.NumberTheory.Transcendence.Tensor.Diagonal.Scale.B s (@HPow.hPow Nat Nat Nat (@instHPow Nat Nat (@NPow.toPow Nat (@Monoid.toNPow Nat Nat.instMonoid))) (@OfNat.ofNat Nat (nat_lit 10) (instOfNatNat (nat_lit 10))) (@OfNat.ofNat Nat (nat_lit 611) (instOfNatNat (nat_lit 611))))) (@Nat.le_of_lt (OAI.NumberTheory.Transcendence.Tensor.Diagonal.BoundCore.v s (OAI.NumberTheory.Transcendence.Tensor.Diagonal.BoundCore.G.mk (nat_lit 0) (nat_lit 10000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000) (nat_lit 0) (nat_lit 3))) (OAI.NumberTheory.Transcendence.Tensor.Diagonal.BoundCore.v s (OAI.NumberTheory.Transcendence.Tensor.Diagonal.BoundCore.G.mk (nat_lit 0) (nat_lit 100000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000) (nat_lit 0) (nat_lit 1))) (OAI.NumberTheory.Transcendence.Tensor.Diagonal.BoundCore.lt_of_dom s (OAI.NumberTheory.Transcendence.Tensor.Diagonal.BoundCore.G.mk (nat_lit 0) (nat_lit 10000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000) (nat_lit 0) (nat_lit 3)) (OAI.NumberTheory.Transcendence.Tensor.Diagonal.BoundCore.G.mk (nat_lit 0) (nat_lit 100000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000) (nat_lit 0) (nat_lit 1)) (@Eq.refl Bool Bool.true))) (OAI.NumberTheory.Transcendence.Tensor.Diagonal.BoundCore.R_of_eq Bool.false (OAI.NumberTheory.Transcendence.Tensor.Diagonal.Scale.B s (@HPow.hPow Nat Nat Nat (@instHPow Nat Nat (@NPow.toPow Nat (@Monoid.toNPow Nat Nat.instMonoid))) (@OfNat.ofNat Nat (nat_lit 10) (instOfNatNat (nat_lit 10))) (@OfNat.ofNat Nat (nat_lit 611) (instOfNatNat (nat_lit 611))))) (OAI.NumberTheory.Transcendence.Tensor.Diagonal.BoundCore.v s (OAI.NumberTheory.Transcendence.Tensor.Diagonal.BoundCore.G.mk (nat_lit 0) (nat_lit 100000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000) (nat_lit 0) (nat_lit 1))) (OAI.NumberTheory.Transcendence.Tensor.Diagonal.BoundCore.v_B s (nat_lit 100000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000))))))

set_option maxRecDepth 4000000 in
theorem fast_amt : (amtCodec s).Fast w (s.B (10^612)) :=
  (fast_signed (span s)).mono ((@Nat.le_trans (@HAdd.hAdd Nat Nat Nat (@instHAdd Nat instAddNat) (@HMul.hMul Nat Nat Nat (@instHMul Nat instMulNat) (@OfNat.ofNat Nat (nat_lit 7) (instOfNatNat (nat_lit 7))) (OAI.NumberTheory.Transcendence.Tensor.Diagonal.Host.span s)) (@OfNat.ofNat Nat (nat_lit 37) (instOfNatNat (nat_lit 37)))) (OAI.NumberTheory.Transcendence.Tensor.Diagonal.BoundCore.v s (OAI.NumberTheory.Transcendence.Tensor.Diagonal.BoundCore.G.mk (nat_lit 0) (nat_lit 10000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000) (nat_lit 0) (nat_lit 8))) (OAI.NumberTheory.Transcendence.Tensor.Diagonal.Scale.B s (@HPow.hPow Nat Nat Nat (@instHPow Nat Nat (@NPow.toPow Nat (@Monoid.toNPow Nat Nat.instMonoid))) (@OfNat.ofNat Nat (nat_lit 10) (instOfNatNat (nat_lit 10))) (@OfNat.ofNat Nat (nat_lit 612) (instOfNatNat (nat_lit 612))))) (OAI.NumberTheory.Transcendence.Tensor.Diagonal.BoundCore.R_add s Bool.true (@HMul.hMul Nat Nat Nat (@instHMul Nat instMulNat) (@OfNat.ofNat Nat (nat_lit 7) (instOfNatNat (nat_lit 7))) (OAI.NumberTheory.Transcendence.Tensor.Diagonal.Host.span s)) (@OfNat.ofNat Nat (nat_lit 37) (instOfNatNat (nat_lit 37))) (OAI.NumberTheory.Transcendence.Tensor.Diagonal.BoundCore.G.mk (nat_lit 0) (nat_lit 10000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000) (nat_lit 0) (nat_lit 7)) (nat_lit 7) (nat_lit 1) (OAI.NumberTheory.Transcendence.Tensor.Diagonal.BoundCore.R_mul s Bool.true (@OfNat.ofNat Nat (nat_lit 7) (instOfNatNat (nat_lit 7))) (OAI.NumberTheory.Transcendence.Tensor.Diagonal.Host.span s) (OAI.NumberTheory.Transcendence.Tensor.Diagonal.BoundCore.G.mk (nat_lit 0) (nat_lit 0) (nat_lit 0) (nat_lit 7)) (OAI.NumberTheory.Transcendence.Tensor.Diagonal.BoundCore.G.mk (nat_lit 0) (nat_lit 10000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000) (nat_lit 0) (nat_lit 1)) (OAI.NumberTheory.Transcendence.Tensor.Diagonal.BoundCore.R_of_eq Bool.true (@OfNat.ofNat Nat (nat_lit 7) (instOfNatNat (nat_lit 7))) (OAI.NumberTheory.Transcendence.Tensor.Diagonal.BoundCore.v s (OAI.NumberTheory.Transcendence.Tensor.Diagonal.BoundCore.G.mk (nat_lit 0) (nat_lit 0) (nat_lit 0) (nat_lit 7))) (OAI.NumberTheory.Transcendence.Tensor.Diagonal.BoundCore.v_lit s (nat_lit 7))) (OAI.NumberTheory.Transcendence.Tensor.Diagonal.BoundCore.R_of_eq Bool.true (OAI.NumberTheory.Transcendence.Tensor.Diagonal.Scale.B s (@HPow.hPow Nat Nat Nat (@instHPow Nat Nat (@NPow.toPow Nat (@Monoid.toNPow Nat Nat.instMonoid))) (@OfNat.ofNat Nat (nat_lit 10) (instOfNatNat (nat_lit 10))) (@OfNat.ofNat Nat (nat_lit 610) (instOfNatNat (nat_lit 610))))) (OAI.NumberTheory.Transcendence.Tensor.Diagonal.BoundCore.v s (OAI.NumberTheory.Transcendence.Tensor.Diagonal.BoundCore.G.mk (nat_lit 0) (nat_lit 10000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000) (nat_lit 0) (nat_lit 1))) (OAI.NumberTheory.Transcendence.Tensor.Diagonal.BoundCore.v_B s (nat_lit 10000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000)))) (OAI.NumberTheory.Transcendence.Tensor.Diagonal.BoundCore.R_trans Bool.true (@OfNat.ofNat Nat (nat_lit 37) (instOfNatNat (nat_lit 37))) (OAI.NumberTheory.Transcendence.Tensor.Diagonal.BoundCore.v s (OAI.NumberTheory.Transcendence.Tensor.Diagonal.BoundCore.G.mk (nat_lit 0) (nat_lit 0) (nat_lit 0) (nat_lit 37))) (OAI.NumberTheory.Transcendence.Tensor.Diagonal.BoundCore.v s (OAI.NumberTheory.Transcendence.Tensor.Diagonal.BoundCore.G.mk (nat_lit 0) (nat_lit 10000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000) (nat_lit 0) (nat_lit 1))) (OAI.NumberTheory.Transcendence.Tensor.Diagonal.BoundCore.R_of_eq Bool.true (@OfNat.ofNat Nat (nat_lit 37) (instOfNatNat (nat_lit 37))) (OAI.NumberTheory.Transcendence.Tensor.Diagonal.BoundCore.v s (OAI.NumberTheory.Transcendence.Tensor.Diagonal.BoundCore.G.mk (nat_lit 0) (nat_lit 0) (nat_lit 0) (nat_lit 37))) (OAI.NumberTheory.Transcendence.Tensor.Diagonal.BoundCore.v_lit s (nat_lit 37))) (@Nat.le_of_lt (OAI.NumberTheory.Transcendence.Tensor.Diagonal.BoundCore.v s (OAI.NumberTheory.Transcendence.Tensor.Diagonal.BoundCore.G.mk (nat_lit 0) (nat_lit 0) (nat_lit 0) (nat_lit 37))) (OAI.NumberTheory.Transcendence.Tensor.Diagonal.BoundCore.v s (OAI.NumberTheory.Transcendence.Tensor.Diagonal.BoundCore.G.mk (nat_lit 0) (nat_lit 10000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000) (nat_lit 0) (nat_lit 1))) (OAI.NumberTheory.Transcendence.Tensor.Diagonal.BoundCore.lt_of_dom s (OAI.NumberTheory.Transcendence.Tensor.Diagonal.BoundCore.G.mk (nat_lit 0) (nat_lit 0) (nat_lit 0) (nat_lit 37)) (OAI.NumberTheory.Transcendence.Tensor.Diagonal.BoundCore.G.mk (nat_lit 0) (nat_lit 10000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000) (nat_lit 0) (nat_lit 1)) (@Eq.refl Bool Bool.true))))) (@Nat.le_trans (OAI.NumberTheory.Transcendence.Tensor.Diagonal.BoundCore.v s (OAI.NumberTheory.Transcendence.Tensor.Diagonal.BoundCore.G.mk (nat_lit 0) (nat_lit 10000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000) (nat_lit 0) (nat_lit 8))) (OAI.NumberTheory.Transcendence.Tensor.Diagonal.BoundCore.v s (OAI.NumberTheory.Transcendence.Tensor.Diagonal.BoundCore.G.mk (nat_lit 0) (nat_lit 1000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000) (nat_lit 0) (nat_lit 1))) (OAI.NumberTheory.Transcendence.Tensor.Diagonal.Scale.B s (@HPow.hPow Nat Nat Nat (@instHPow Nat Nat (@NPow.toPow Nat (@Monoid.toNPow Nat Nat.instMonoid))) (@OfNat.ofNat Nat (nat_lit 10) (instOfNatNat (nat_lit 10))) (@OfNat.ofNat Nat (nat_lit 612) (instOfNatNat (nat_lit 612))))) (@Nat.le_of_lt (OAI.NumberTheory.Transcendence.Tensor.Diagonal.BoundCore.v s (OAI.NumberTheory.Transcendence.Tensor.Diagonal.BoundCore.G.mk (nat_lit 0) (nat_lit 10000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000) (nat_lit 0) (nat_lit 8))) (OAI.NumberTheory.Transcendence.Tensor.Diagonal.BoundCore.v s (OAI.NumberTheory.Transcendence.Tensor.Diagonal.BoundCore.G.mk (nat_lit 0) (nat_lit 1000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000) (nat_lit 0) (nat_lit 1))) (OAI.NumberTheory.Transcendence.Tensor.Diagonal.BoundCore.lt_of_dom s (OAI.NumberTheory.Transcendence.Tensor.Diagonal.BoundCore.G.mk (nat_lit 0) (nat_lit 10000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000) (nat_lit 0) (nat_lit 8)) (OAI.NumberTheory.Transcendence.Tensor.Diagonal.BoundCore.G.mk (nat_lit 0) (nat_lit 1000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000) (nat_lit 0) (nat_lit 1)) (@Eq.refl Bool Bool.true))) (OAI.NumberTheory.Transcendence.Tensor.Diagonal.BoundCore.R_of_eq Bool.false (OAI.NumberTheory.Transcendence.Tensor.Diagonal.Scale.B s (@HPow.hPow Nat Nat Nat (@instHPow Nat Nat (@NPow.toPow Nat (@Monoid.toNPow Nat Nat.instMonoid))) (@OfNat.ofNat Nat (nat_lit 10) (instOfNatNat (nat_lit 10))) (@OfNat.ofNat Nat (nat_lit 612) (instOfNatNat (nat_lit 612))))) (OAI.NumberTheory.Transcendence.Tensor.Diagonal.BoundCore.v s (OAI.NumberTheory.Transcendence.Tensor.Diagonal.BoundCore.G.mk (nat_lit 0) (nat_lit 1000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000) (nat_lit 0) (nat_lit 1))) (OAI.NumberTheory.Transcendence.Tensor.Diagonal.BoundCore.v_B s (nat_lit 1000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000))))))

namespace Cargo

set_option maxRecDepth 4000000 in
theorem fast_acc : (accCodec s).Fast w (s.B (10^613)) :=
  (fast_signed (accBits s)).mono ((@Nat.le_trans (@HAdd.hAdd Nat Nat Nat (@instHAdd Nat instAddNat) (@HMul.hMul Nat Nat Nat (@instHMul Nat instMulNat) (@OfNat.ofNat Nat (nat_lit 7) (instOfNatNat (nat_lit 7))) (OAI.NumberTheory.Transcendence.Tensor.Diagonal.Host.Cargo.accBits s)) (@OfNat.ofNat Nat (nat_lit 37) (instOfNatNat (nat_lit 37)))) (OAI.NumberTheory.Transcendence.Tensor.Diagonal.BoundCore.v s (OAI.NumberTheory.Transcendence.Tensor.Diagonal.BoundCore.G.mk (nat_lit 0) (nat_lit 10000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000) (nat_lit 0) (nat_lit 15))) (OAI.NumberTheory.Transcendence.Tensor.Diagonal.Scale.B s (@HPow.hPow Nat Nat Nat (@instHPow Nat Nat (@NPow.toPow Nat (@Monoid.toNPow Nat Nat.instMonoid))) (@OfNat.ofNat Nat (nat_lit 10) (instOfNatNat (nat_lit 10))) (@OfNat.ofNat Nat (nat_lit 613) (instOfNatNat (nat_lit 613))))) (OAI.NumberTheory.Transcendence.Tensor.Diagonal.BoundCore.R_add s Bool.true (@HMul.hMul Nat Nat Nat
    (@instHMul Nat instMulNat) (@OfNat.ofNat Nat (nat_lit 7) (instOfNatNat (nat_lit 7))) (OAI.NumberTheory.Transcendence.Tensor.Diagonal.Host.Cargo.accBits s)) (@OfNat.ofNat Nat (nat_lit 37) (instOfNatNat (nat_lit 37))) (OAI.NumberTheory.Transcendence.Tensor.Diagonal.BoundCore.G.mk (nat_lit 0) (nat_lit 10000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000) (nat_lit 0) (nat_lit 14)) (nat_lit 14) (nat_lit 1) (OAI.NumberTheory.Transcendence.Tensor.Diagonal.BoundCore.R_mul s Bool.true (@OfNat.ofNat Nat (nat_lit 7) (instOfNatNat (nat_lit 7))) (OAI.NumberTheory.Transcendence.Tensor.Diagonal.Host.Cargo.accBits s) (OAI.NumberTheory.Transcendence.Tensor.Diagonal.BoundCore.G.mk (nat_lit 0) (nat_lit 0) (nat_lit 0) (nat_lit 7)) (OAI.NumberTheory.Transcendence.Tensor.Diagonal.BoundCore.G.mk (nat_lit 0) (nat_lit 10000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000)
    (nat_lit 0) (nat_lit 2)) (OAI.NumberTheory.Transcendence.Tensor.Diagonal.BoundCore.R_of_eq Bool.true (@OfNat.ofNat Nat (nat_lit 7) (instOfNatNat (nat_lit 7))) (OAI.NumberTheory.Transcendence.Tensor.Diagonal.BoundCore.v s (OAI.NumberTheory.Transcendence.Tensor.Diagonal.BoundCore.G.mk (nat_lit 0) (nat_lit 0) (nat_lit 0) (nat_lit 7))) (OAI.NumberTheory.Transcendence.Tensor.Diagonal.BoundCore.v_lit s (nat_lit 7))) (OAI.NumberTheory.Transcendence.Tensor.Diagonal.BoundCore.R_add s Bool.true (OAI.NumberTheory.Transcendence.Tensor.Diagonal.Host.Cargo.b s) (OAI.NumberTheory.Transcendence.Tensor.Diagonal.Host.span s) (OAI.NumberTheory.Transcendence.Tensor.Diagonal.BoundCore.G.mk (nat_lit 0) (nat_lit 10000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000) (nat_lit 0) (nat_lit 1)) (nat_lit 1) (nat_lit 1) (OAI.NumberTheory.Transcendence.Tensor.Diagonal.BoundCore.R_trans Bool.true (OAI.NumberTheory.Transcendence.Tensor.Diagonal.Host.Cargo.b s)
    (OAI.NumberTheory.Transcendence.Tensor.Diagonal.BoundCore.v s (OAI.NumberTheory.Transcendence.Tensor.Diagonal.BoundCore.G.mk (nat_lit 0) (nat_lit 1000000) (nat_lit 0) (nat_lit 2))) (OAI.NumberTheory.Transcendence.Tensor.Diagonal.BoundCore.v s (OAI.NumberTheory.Transcendence.Tensor.Diagonal.BoundCore.G.mk (nat_lit 0) (nat_lit 10000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000) (nat_lit 0) (nat_lit 1))) (OAI.NumberTheory.Transcendence.Tensor.Diagonal.BoundCore.R_add s Bool.true (OAI.NumberTheory.Transcendence.Tensor.Diagonal.Scale.L s) (OAI.NumberTheory.Transcendence.Tensor.Diagonal.Host.ch s) (OAI.NumberTheory.Transcendence.Tensor.Diagonal.BoundCore.G.mk (nat_lit 0) (nat_lit 1000000) (nat_lit 0) (nat_lit 1)) (nat_lit 1) (nat_lit 1) (OAI.NumberTheory.Transcendence.Tensor.Diagonal.BoundCore.R_of_eq Bool.true (OAI.NumberTheory.Transcendence.Tensor.Diagonal.Scale.B s (@OfNat.ofNat Nat (nat_lit 1000000) (instOfNatNat (nat_lit 1000000))))
    (OAI.NumberTheory.Transcendence.Tensor.Diagonal.BoundCore.v s (OAI.NumberTheory.Transcendence.Tensor.Diagonal.BoundCore.G.mk (nat_lit 0) (nat_lit 1000000) (nat_lit 0) (nat_lit 1))) (OAI.NumberTheory.Transcendence.Tensor.Diagonal.BoundCore.v_B s (nat_lit 1000000))) (OAI.NumberTheory.Transcendence.Tensor.Diagonal.BoundCore.R_trans Bool.true (OAI.NumberTheory.Transcendence.Tensor.Diagonal.Host.ch s) (OAI.NumberTheory.Transcendence.Tensor.Diagonal.BoundCore.v s (OAI.NumberTheory.Transcendence.Tensor.Diagonal.BoundCore.G.mk (nat_lit 0) (nat_lit 0) (nat_lit 1) (nat_lit 9999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999950000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000)))
    (OAI.NumberTheory.Transcendence.Tensor.Diagonal.BoundCore.v s (OAI.NumberTheory.Transcendence.Tensor.Diagonal.BoundCore.G.mk (nat_lit 0) (nat_lit 1000000) (nat_lit 0) (nat_lit 1))) (OAI.NumberTheory.Transcendence.Tensor.Diagonal.BoundCore.R_mul s Bool.true (@HSub.hSub Nat Nat Nat (@instHSub Nat instSubNat) OAI.NumberTheory.Transcendence.Tensor.Diagonal.peak (@HDiv.hDiv Nat Nat Nat (@instHDiv Nat Nat.instDiv) OAI.NumberTheory.Transcendence.Tensor.Diagonal.gap (@OfNat.ofNat Nat (nat_lit 20) (instOfNatNat (nat_lit 20))))) (OAI.NumberTheory.Transcendence.Tensor.Diagonal.Scale.T s) (OAI.NumberTheory.Transcendence.Tensor.Diagonal.BoundCore.G.mk (nat_lit 0) (nat_lit 0) (nat_lit 0) (nat_lit 9999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999950000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000))
    (OAI.NumberTheory.Transcendence.Tensor.Diagonal.BoundCore.G.mk (nat_lit 0) (nat_lit 0) (nat_lit 1) (nat_lit 1)) (OAI.NumberTheory.Transcendence.Tensor.Diagonal.BoundCore.R_of_eq Bool.true (@HSub.hSub Nat Nat Nat (@instHSub Nat instSubNat) OAI.NumberTheory.Transcendence.Tensor.Diagonal.peak (@HDiv.hDiv Nat Nat Nat (@instHDiv Nat Nat.instDiv) OAI.NumberTheory.Transcendence.Tensor.Diagonal.gap (@OfNat.ofNat Nat (nat_lit 20) (instOfNatNat (nat_lit 20))))) (OAI.NumberTheory.Transcendence.Tensor.Diagonal.BoundCore.v s (OAI.NumberTheory.Transcendence.Tensor.Diagonal.BoundCore.G.mk (nat_lit 0) (nat_lit 0) (nat_lit 0) (nat_lit 9999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999950000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000)))
    (OAI.NumberTheory.Transcendence.Tensor.Diagonal.BoundCore.v_lit s (nat_lit 9999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999950000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000))) (OAI.NumberTheory.Transcendence.Tensor.Diagonal.BoundCore.R_of_eq Bool.true (OAI.NumberTheory.Transcendence.Tensor.Diagonal.Scale.T s) (OAI.NumberTheory.Transcendence.Tensor.Diagonal.BoundCore.v s (OAI.NumberTheory.Transcendence.Tensor.Diagonal.BoundCore.G.mk (nat_lit 0) (nat_lit 0) (nat_lit 1) (nat_lit 1))) (OAI.NumberTheory.Transcendence.Tensor.Diagonal.BoundCore.v_T s))) (@Nat.le_of_lt (OAI.NumberTheory.Transcendence.Tensor.Diagonal.BoundCore.v s
    (OAI.NumberTheory.Transcendence.Tensor.Diagonal.BoundCore.G.mk (nat_lit 0) (nat_lit 0) (nat_lit 1) (nat_lit 9999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999950000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000))) (OAI.NumberTheory.Transcendence.Tensor.Diagonal.BoundCore.v s (OAI.NumberTheory.Transcendence.Tensor.Diagonal.BoundCore.G.mk (nat_lit 0) (nat_lit 1000000) (nat_lit 0) (nat_lit 1))) (OAI.NumberTheory.Transcendence.Tensor.Diagonal.BoundCore.lt_of_dom s (OAI.NumberTheory.Transcendence.Tensor.Diagonal.BoundCore.G.mk (nat_lit 0) (nat_lit 0) (nat_lit 1) (nat_lit 9999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999950000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000))
    (OAI.NumberTheory.Transcendence.Tensor.Diagonal.BoundCore.G.mk (nat_lit 0) (nat_lit 1000000) (nat_lit 0) (nat_lit 1)) (@Eq.refl Bool Bool.true))))) (@Nat.le_of_lt (OAI.NumberTheory.Transcendence.Tensor.Diagonal.BoundCore.v s (OAI.NumberTheory.Transcendence.Tensor.Diagonal.BoundCore.G.mk (nat_lit 0) (nat_lit 1000000) (nat_lit 0) (nat_lit 2))) (OAI.NumberTheory.Transcendence.Tensor.Diagonal.BoundCore.v s (OAI.NumberTheory.Transcendence.Tensor.Diagonal.BoundCore.G.mk (nat_lit 0) (nat_lit 10000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000) (nat_lit 0) (nat_lit 1))) (OAI.NumberTheory.Transcendence.Tensor.Diagonal.BoundCore.lt_of_dom s (OAI.NumberTheory.Transcendence.Tensor.Diagonal.BoundCore.G.mk (nat_lit 0) (nat_lit 1000000) (nat_lit 0) (nat_lit 2)) (OAI.NumberTheory.Transcendence.Tensor.Diagonal.BoundCore.G.mk (nat_lit 0) (nat_lit 10000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000)
    (nat_lit 0) (nat_lit 1)) (@Eq.refl Bool Bool.true)))) (OAI.NumberTheory.Transcendence.Tensor.Diagonal.BoundCore.R_of_eq Bool.true (OAI.NumberTheory.Transcendence.Tensor.Diagonal.Scale.B s (@HPow.hPow Nat Nat Nat (@instHPow Nat Nat (@NPow.toPow Nat (@Monoid.toNPow Nat Nat.instMonoid))) (@OfNat.ofNat Nat (nat_lit 10) (instOfNatNat (nat_lit 10))) (@OfNat.ofNat Nat (nat_lit 610) (instOfNatNat (nat_lit 610))))) (OAI.NumberTheory.Transcendence.Tensor.Diagonal.BoundCore.v s (OAI.NumberTheory.Transcendence.Tensor.Diagonal.BoundCore.G.mk (nat_lit 0) (nat_lit 10000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000) (nat_lit 0) (nat_lit 1))) (OAI.NumberTheory.Transcendence.Tensor.Diagonal.BoundCore.v_B s (nat_lit 10000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000)))))
    (OAI.NumberTheory.Transcendence.Tensor.Diagonal.BoundCore.R_trans Bool.true (@OfNat.ofNat Nat (nat_lit 37) (instOfNatNat (nat_lit 37))) (OAI.NumberTheory.Transcendence.Tensor.Diagonal.BoundCore.v s (OAI.NumberTheory.Transcendence.Tensor.Diagonal.BoundCore.G.mk (nat_lit 0) (nat_lit 0) (nat_lit 0) (nat_lit 37))) (OAI.NumberTheory.Transcendence.Tensor.Diagonal.BoundCore.v s (OAI.NumberTheory.Transcendence.Tensor.Diagonal.BoundCore.G.mk (nat_lit 0) (nat_lit 10000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000) (nat_lit 0) (nat_lit 1))) (OAI.NumberTheory.Transcendence.Tensor.Diagonal.BoundCore.R_of_eq Bool.true (@OfNat.ofNat Nat (nat_lit 37) (instOfNatNat (nat_lit 37))) (OAI.NumberTheory.Transcendence.Tensor.Diagonal.BoundCore.v s (OAI.NumberTheory.Transcendence.Tensor.Diagonal.BoundCore.G.mk (nat_lit 0) (nat_lit 0) (nat_lit 0) (nat_lit 37))) (OAI.NumberTheory.Transcendence.Tensor.Diagonal.BoundCore.v_lit s (nat_lit 37))) (@Nat.le_of_lt
    (OAI.NumberTheory.Transcendence.Tensor.Diagonal.BoundCore.v s (OAI.NumberTheory.Transcendence.Tensor.Diagonal.BoundCore.G.mk (nat_lit 0) (nat_lit 0) (nat_lit 0) (nat_lit 37))) (OAI.NumberTheory.Transcendence.Tensor.Diagonal.BoundCore.v s (OAI.NumberTheory.Transcendence.Tensor.Diagonal.BoundCore.G.mk (nat_lit 0) (nat_lit 10000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000) (nat_lit 0) (nat_lit 1))) (OAI.NumberTheory.Transcendence.Tensor.Diagonal.BoundCore.lt_of_dom s (OAI.NumberTheory.Transcendence.Tensor.Diagonal.BoundCore.G.mk (nat_lit 0) (nat_lit 0) (nat_lit 0) (nat_lit 37)) (OAI.NumberTheory.Transcendence.Tensor.Diagonal.BoundCore.G.mk (nat_lit 0) (nat_lit 10000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000)
    (nat_lit 0) (nat_lit 1)) (@Eq.refl Bool Bool.true))))) (@Nat.le_trans (OAI.NumberTheory.Transcendence.Tensor.Diagonal.BoundCore.v s (OAI.NumberTheory.Transcendence.Tensor.Diagonal.BoundCore.G.mk (nat_lit 0) (nat_lit 10000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000) (nat_lit 0) (nat_lit 15))) (OAI.NumberTheory.Transcendence.Tensor.Diagonal.BoundCore.v s (OAI.NumberTheory.Transcendence.Tensor.Diagonal.BoundCore.G.mk (nat_lit 0) (nat_lit 10000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000)
    (nat_lit 0) (nat_lit 1))) (OAI.NumberTheory.Transcendence.Tensor.Diagonal.Scale.B s (@HPow.hPow Nat Nat Nat (@instHPow Nat Nat (@NPow.toPow Nat (@Monoid.toNPow Nat Nat.instMonoid))) (@OfNat.ofNat Nat (nat_lit 10) (instOfNatNat (nat_lit 10))) (@OfNat.ofNat Nat (nat_lit 613) (instOfNatNat (nat_lit 613))))) (@Nat.le_of_lt (OAI.NumberTheory.Transcendence.Tensor.Diagonal.BoundCore.v s (OAI.NumberTheory.Transcendence.Tensor.Diagonal.BoundCore.G.mk (nat_lit 0) (nat_lit 10000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000) (nat_lit 0) (nat_lit 15))) (OAI.NumberTheory.Transcendence.Tensor.Diagonal.BoundCore.v s (OAI.NumberTheory.Transcendence.Tensor.Diagonal.BoundCore.G.mk (nat_lit 0) (nat_lit 10000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000)
    (nat_lit 0) (nat_lit 1))) (OAI.NumberTheory.Transcendence.Tensor.Diagonal.BoundCore.lt_of_dom s (OAI.NumberTheory.Transcendence.Tensor.Diagonal.BoundCore.G.mk (nat_lit 0) (nat_lit 10000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000) (nat_lit 0) (nat_lit 15)) (OAI.NumberTheory.Transcendence.Tensor.Diagonal.BoundCore.G.mk (nat_lit 0) (nat_lit 10000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000)
    (nat_lit 0) (nat_lit 1)) (@Eq.refl Bool Bool.true))) (OAI.NumberTheory.Transcendence.Tensor.Diagonal.BoundCore.R_of_eq Bool.false (OAI.NumberTheory.Transcendence.Tensor.Diagonal.Scale.B s (@HPow.hPow Nat Nat Nat (@instHPow Nat Nat (@NPow.toPow Nat (@Monoid.toNPow Nat Nat.instMonoid))) (@OfNat.ofNat Nat (nat_lit 10) (instOfNatNat (nat_lit 10))) (@OfNat.ofNat Nat (nat_lit 613) (instOfNatNat (nat_lit 613))))) (OAI.NumberTheory.Transcendence.Tensor.Diagonal.BoundCore.v s (OAI.NumberTheory.Transcendence.Tensor.Diagonal.BoundCore.G.mk (nat_lit 0) (nat_lit 10000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000) (nat_lit 0) (nat_lit 1))) (OAI.NumberTheory.Transcendence.Tensor.Diagonal.BoundCore.v_B s (nat_lit 10000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000))))))

end Cargo
end

end OAI.NumberTheory.Transcendence.Tensor.Diagonal.Host
end
end
end

section
-- module Solutions.OAIQ845VU.Transcendence_Tensor_Diagonal_HostCodec
attribute [-instance] _root_.OAI.NumberTheory.Transcendence.Tensor.Diagonal.Host.Letter.instLinearOrder _root_.OAI.NumberTheory.Transcendence.Tensor.Diagonal.Host.instFiniteLetter
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

/-!
# Host codec bounds

-/

section
noncomputable section

namespace OAI.NumberTheory.Transcendence.Tensor.Diagonal

namespace Scale

open Codec

set_option exponentiation.threshold 6000

variable (s : Scale) {w : ℕ}

theorem pin_len : s.pinCodec.len ≤ 2*s.L+1 := by
  rw [pinCodec, len_fin, Nat.clog_le_iff_le_pow (by decide)]
  rw [D, N, ← pow_mul, Nat.mul_comm s.L]
  exact Nat.pow_lt_pow_right (by decide) (Nat.lt_succ_self _)

theorem fast_pidCodec : s.pidCodec.Fast w s.L :=
  (fast_word _).mono (by rw [Nat.card_fin])

set_option maxRecDepth 4000000 in
theorem fast_pinCodec : s.pinCodec.Fast w (s.B (10^8)) := by
  have h := s.pin_len
  rw [pinCodec, len_fin] at h
  exact (fast_fin _).mono ((@Nat.le_trans (@HMul.hMul Nat Nat Nat (@instHMul Nat instMulNat) (@HAdd.hAdd Nat Nat Nat (@instHAdd Nat instAddNat) (Nat.clog (@OfNat.ofNat Nat (nat_lit 2) (instOfNatNat (nat_lit 2))) (@HAdd.hAdd Nat Nat Nat (@instHAdd Nat instAddNat) (OAI.NumberTheory.Transcendence.Tensor.Diagonal.Scale.D s) (@OfNat.ofNat Nat (nat_lit 1) (instOfNatNat (nat_lit 1))))) (@OfNat.ofNat Nat (nat_lit 3) (instOfNatNat (nat_lit 3)))) (@OfNat.ofNat Nat (nat_lit 3) (instOfNatNat (nat_lit 3)))) (OAI.NumberTheory.Transcendence.Tensor.Diagonal.BoundCore.v s (OAI.NumberTheory.Transcendence.Tensor.Diagonal.BoundCore.G.mk (nat_lit 0) (nat_lit 1000000) (nat_lit 0) (nat_lit 12))) (OAI.NumberTheory.Transcendence.Tensor.Diagonal.Scale.B s (@HPow.hPow Nat Nat Nat (@instHPow Nat Nat (@NPow.toPow Nat (@Monoid.toNPow Nat Nat.instMonoid))) (@OfNat.ofNat Nat (nat_lit 10) (instOfNatNat (nat_lit 10))) (@OfNat.ofNat Nat (nat_lit 8) (instOfNatNat (nat_lit 8))))) (OAI.NumberTheory.Transcendence.Tensor.Diagonal.BoundCore.R_mul s Bool.true (@HAdd.hAdd Nat Nat Nat (@instHAdd Nat instAddNat) (Nat.clog (@OfNat.ofNat Nat (nat_lit 2) (instOfNatNat (nat_lit 2))) (@HAdd.hAdd Nat Nat Nat (@instHAdd Nat instAddNat) (OAI.NumberTheory.Transcendence.Tensor.Diagonal.Scale.D s) (@OfNat.ofNat Nat (nat_lit 1) (instOfNatNat (nat_lit 1))))) (@OfNat.ofNat Nat (nat_lit 3) (instOfNatNat (nat_lit 3)))) (@OfNat.ofNat Nat (nat_lit 3) (instOfNatNat (nat_lit 3))) (OAI.NumberTheory.Transcendence.Tensor.Diagonal.BoundCore.G.mk (nat_lit 0) (nat_lit 1000000) (nat_lit 0) (nat_lit 4)) (OAI.NumberTheory.Transcendence.Tensor.Diagonal.BoundCore.G.mk (nat_lit 0) (nat_lit 0) (nat_lit 0) (nat_lit 3)) (OAI.NumberTheory.Transcendence.Tensor.Diagonal.BoundCore.R_add s Bool.true (Nat.clog (@OfNat.ofNat Nat (nat_lit 2) (instOfNatNat (nat_lit 2))) (@HAdd.hAdd Nat Nat Nat (@instHAdd Nat instAddNat) (OAI.NumberTheory.Transcendence.Tensor.Diagonal.Scale.D s) (@OfNat.ofNat Nat (nat_lit 1) (instOfNatNat (nat_lit 1))))) (@OfNat.ofNat Nat (nat_lit 3) (instOfNatNat (nat_lit 3))) (OAI.NumberTheory.Transcendence.Tensor.Diagonal.BoundCore.G.mk (nat_lit 0) (nat_lit 1000000) (nat_lit 0) (nat_lit 3)) (nat_lit 3) (nat_lit 1) (OAI.NumberTheory.Transcendence.Tensor.Diagonal.BoundCore.R_trans Bool.true (Nat.clog (@OfNat.ofNat Nat (nat_lit 2) (instOfNatNat (nat_lit 2))) (@HAdd.hAdd Nat Nat Nat (@instHAdd Nat instAddNat) (OAI.NumberTheory.Transcendence.Tensor.Diagonal.Scale.D s) (@OfNat.ofNat Nat (nat_lit 1) (instOfNatNat (nat_lit 1))))) (@HAdd.hAdd Nat Nat Nat (@instHAdd Nat instAddNat) (@HMul.hMul Nat Nat Nat (@instHMul Nat instMulNat) (@OfNat.ofNat Nat (nat_lit 2) (instOfNatNat (nat_lit 2))) (OAI.NumberTheory.Transcendence.Tensor.Diagonal.Scale.L s)) (@OfNat.ofNat Nat (nat_lit 1) (instOfNatNat (nat_lit 1)))) (OAI.NumberTheory.Transcendence.Tensor.Diagonal.BoundCore.v s (OAI.NumberTheory.Transcendence.Tensor.Diagonal.BoundCore.G.mk (nat_lit 0) (nat_lit 1000000) (nat_lit 0) (nat_lit 3))) h (OAI.NumberTheory.Transcendence.Tensor.Diagonal.BoundCore.R_add s Bool.true (@HMul.hMul Nat Nat Nat (@instHMul Nat instMulNat) (@OfNat.ofNat Nat (nat_lit 2) (instOfNatNat (nat_lit 2))) (OAI.NumberTheory.Transcendence.Tensor.Diagonal.Scale.L s)) (@OfNat.ofNat Nat (nat_lit 1) (instOfNatNat (nat_lit 1))) (OAI.NumberTheory.Transcendence.Tensor.Diagonal.BoundCore.G.mk (nat_lit 0) (nat_lit 1000000) (nat_lit 0) (nat_lit 2)) (nat_lit 2) (nat_lit 1) (OAI.NumberTheory.Transcendence.Tensor.Diagonal.BoundCore.R_mul s Bool.true (@OfNat.ofNat Nat (nat_lit 2) (instOfNatNat (nat_lit 2))) (OAI.NumberTheory.Transcendence.Tensor.Diagonal.Scale.L s) (OAI.NumberTheory.Transcendence.Tensor.Diagonal.BoundCore.G.mk (nat_lit 0) (nat_lit 0) (nat_lit 0) (nat_lit 2)) (OAI.NumberTheory.Transcendence.Tensor.Diagonal.BoundCore.G.mk (nat_lit 0) (nat_lit 1000000) (nat_lit 0) (nat_lit 1)) (OAI.NumberTheory.Transcendence.Tensor.Diagonal.BoundCore.R_of_eq Bool.true (@OfNat.ofNat Nat (nat_lit 2) (instOfNatNat (nat_lit 2))) (OAI.NumberTheory.Transcendence.Tensor.Diagonal.BoundCore.v s (OAI.NumberTheory.Transcendence.Tensor.Diagonal.BoundCore.G.mk (nat_lit 0) (nat_lit 0) (nat_lit 0) (nat_lit 2))) (OAI.NumberTheory.Transcendence.Tensor.Diagonal.BoundCore.v_lit s (nat_lit 2))) (OAI.NumberTheory.Transcendence.Tensor.Diagonal.BoundCore.R_of_eq Bool.true (OAI.NumberTheory.Transcendence.Tensor.Diagonal.Scale.B s (@OfNat.ofNat Nat (nat_lit 1000000) (instOfNatNat (nat_lit 1000000)))) (OAI.NumberTheory.Transcendence.Tensor.Diagonal.BoundCore.v s (OAI.NumberTheory.Transcendence.Tensor.Diagonal.BoundCore.G.mk (nat_lit 0) (nat_lit 1000000) (nat_lit 0) (nat_lit 1))) (OAI.NumberTheory.Transcendence.Tensor.Diagonal.BoundCore.v_B s (nat_lit 1000000)))) (OAI.NumberTheory.Transcendence.Tensor.Diagonal.BoundCore.R_trans Bool.true (@OfNat.ofNat Nat (nat_lit 1) (instOfNatNat (nat_lit 1))) (OAI.NumberTheory.Transcendence.Tensor.Diagonal.BoundCore.v s (OAI.NumberTheory.Transcendence.Tensor.Diagonal.BoundCore.G.mk (nat_lit 0) (nat_lit 0) (nat_lit 0) (nat_lit 1))) (OAI.NumberTheory.Transcendence.Tensor.Diagonal.BoundCore.v s (OAI.NumberTheory.Transcendence.Tensor.Diagonal.BoundCore.G.mk (nat_lit 0) (nat_lit 1000000) (nat_lit 0) (nat_lit 1))) (OAI.NumberTheory.Transcendence.Tensor.Diagonal.BoundCore.R_of_eq Bool.true (@OfNat.ofNat Nat (nat_lit 1) (instOfNatNat (nat_lit 1))) (OAI.NumberTheory.Transcendence.Tensor.Diagonal.BoundCore.v s (OAI.NumberTheory.Transcendence.Tensor.Diagonal.BoundCore.G.mk (nat_lit 0) (nat_lit 0) (nat_lit 0) (nat_lit 1))) (OAI.NumberTheory.Transcendence.Tensor.Diagonal.BoundCore.v_lit s (nat_lit 1))) (@Nat.le_of_lt (OAI.NumberTheory.Transcendence.Tensor.Diagonal.BoundCore.v s (OAI.NumberTheory.Transcendence.Tensor.Diagonal.BoundCore.G.mk (nat_lit 0) (nat_lit 0) (nat_lit 0) (nat_lit 1))) (OAI.NumberTheory.Transcendence.Tensor.Diagonal.BoundCore.v s (OAI.NumberTheory.Transcendence.Tensor.Diagonal.BoundCore.G.mk (nat_lit 0) (nat_lit 1000000) (nat_lit 0) (nat_lit 1))) (OAI.NumberTheory.Transcendence.Tensor.Diagonal.BoundCore.lt_of_dom s (OAI.NumberTheory.Transcendence.Tensor.Diagonal.BoundCore.G.mk (nat_lit 0) (nat_lit 0) (nat_lit 0) (nat_lit 1)) (OAI.NumberTheory.Transcendence.Tensor.Diagonal.BoundCore.G.mk (nat_lit 0) (nat_lit 1000000) (nat_lit 0) (nat_lit 1)) (@Eq.refl Bool Bool.true)))))) (OAI.NumberTheory.Transcendence.Tensor.Diagonal.BoundCore.R_trans Bool.true (@OfNat.ofNat Nat (nat_lit 3) (instOfNatNat (nat_lit 3))) (OAI.NumberTheory.Transcendence.Tensor.Diagonal.BoundCore.v s (OAI.NumberTheory.Transcendence.Tensor.Diagonal.BoundCore.G.mk (nat_lit 0) (nat_lit 0) (nat_lit 0) (nat_lit 3))) (OAI.NumberTheory.Transcendence.Tensor.Diagonal.BoundCore.v s (OAI.NumberTheory.Transcendence.Tensor.Diagonal.BoundCore.G.mk (nat_lit 0) (nat_lit 1000000) (nat_lit 0) (nat_lit 1))) (OAI.NumberTheory.Transcendence.Tensor.Diagonal.BoundCore.R_of_eq Bool.true (@OfNat.ofNat Nat (nat_lit 3) (instOfNatNat (nat_lit 3))) (OAI.NumberTheory.Transcendence.Tensor.Diagonal.BoundCore.v s (OAI.NumberTheory.Transcendence.Tensor.Diagonal.BoundCore.G.mk (nat_lit 0) (nat_lit 0) (nat_lit 0) (nat_lit 3))) (OAI.NumberTheory.Transcendence.Tensor.Diagonal.BoundCore.v_lit s (nat_lit 3))) (@Nat.le_of_lt (OAI.NumberTheory.Transcendence.Tensor.Diagonal.BoundCore.v s (OAI.NumberTheory.Transcendence.Tensor.Diagonal.BoundCore.G.mk (nat_lit 0) (nat_lit 0) (nat_lit 0) (nat_lit 3))) (OAI.NumberTheory.Transcendence.Tensor.Diagonal.BoundCore.v s (OAI.NumberTheory.Transcendence.Tensor.Diagonal.BoundCore.G.mk (nat_lit 0) (nat_lit 1000000) (nat_lit 0) (nat_lit 1))) (OAI.NumberTheory.Transcendence.Tensor.Diagonal.BoundCore.lt_of_dom s (OAI.NumberTheory.Transcendence.Tensor.Diagonal.BoundCore.G.mk (nat_lit 0) (nat_lit 0) (nat_lit 0) (nat_lit 3)) (OAI.NumberTheory.Transcendence.Tensor.Diagonal.BoundCore.G.mk (nat_lit 0) (nat_lit 1000000) (nat_lit 0) (nat_lit 1)) (@Eq.refl Bool Bool.true))))) (OAI.NumberTheory.Transcendence.Tensor.Diagonal.BoundCore.R_of_eq Bool.true (@OfNat.ofNat Nat (nat_lit 3) (instOfNatNat (nat_lit 3))) (OAI.NumberTheory.Transcendence.Tensor.Diagonal.BoundCore.v s (OAI.NumberTheory.Transcendence.Tensor.Diagonal.BoundCore.G.mk (nat_lit 0) (nat_lit 0) (nat_lit 0) (nat_lit 3))) (OAI.NumberTheory.Transcendence.Tensor.Diagonal.BoundCore.v_lit s (nat_lit 3)))) (@Nat.le_trans (OAI.NumberTheory.Transcendence.Tensor.Diagonal.BoundCore.v s (OAI.NumberTheory.Transcendence.Tensor.Diagonal.BoundCore.G.mk (nat_lit 0) (nat_lit 1000000) (nat_lit 0) (nat_lit 12))) (OAI.NumberTheory.Transcendence.Tensor.Diagonal.BoundCore.v s (OAI.NumberTheory.Transcendence.Tensor.Diagonal.BoundCore.G.mk (nat_lit 0) (nat_lit 100000000) (nat_lit 0) (nat_lit 1))) (OAI.NumberTheory.Transcendence.Tensor.Diagonal.Scale.B s (@HPow.hPow Nat Nat Nat (@instHPow Nat Nat (@NPow.toPow Nat (@Monoid.toNPow Nat Nat.instMonoid))) (@OfNat.ofNat Nat (nat_lit 10) (instOfNatNat (nat_lit 10))) (@OfNat.ofNat Nat (nat_lit 8) (instOfNatNat (nat_lit 8))))) (@Nat.le_of_lt (OAI.NumberTheory.Transcendence.Tensor.Diagonal.BoundCore.v s (OAI.NumberTheory.Transcendence.Tensor.Diagonal.BoundCore.G.mk (nat_lit 0) (nat_lit 1000000) (nat_lit 0) (nat_lit 12))) (OAI.NumberTheory.Transcendence.Tensor.Diagonal.BoundCore.v s (OAI.NumberTheory.Transcendence.Tensor.Diagonal.BoundCore.G.mk (nat_lit 0) (nat_lit 100000000) (nat_lit 0) (nat_lit 1))) (OAI.NumberTheory.Transcendence.Tensor.Diagonal.BoundCore.lt_of_dom s (OAI.NumberTheory.Transcendence.Tensor.Diagonal.BoundCore.G.mk (nat_lit 0) (nat_lit 1000000) (nat_lit 0) (nat_lit 12)) (OAI.NumberTheory.Transcendence.Tensor.Diagonal.BoundCore.G.mk (nat_lit 0) (nat_lit 100000000) (nat_lit 0) (nat_lit 1)) (@Eq.refl Bool Bool.true))) (OAI.NumberTheory.Transcendence.Tensor.Diagonal.BoundCore.R_of_eq Bool.false (OAI.NumberTheory.Transcendence.Tensor.Diagonal.Scale.B s (@HPow.hPow Nat Nat Nat (@instHPow Nat Nat (@NPow.toPow Nat (@Monoid.toNPow Nat Nat.instMonoid))) (@OfNat.ofNat Nat (nat_lit 10) (instOfNatNat (nat_lit 10))) (@OfNat.ofNat Nat (nat_lit 8) (instOfNatNat (nat_lit 8))))) (OAI.NumberTheory.Transcendence.Tensor.Diagonal.BoundCore.v s (OAI.NumberTheory.Transcendence.Tensor.Diagonal.BoundCore.G.mk (nat_lit 0) (nat_lit 100000000) (nat_lit 0) (nat_lit 1))) (OAI.NumberTheory.Transcendence.Tensor.Diagonal.BoundCore.v_B s (nat_lit 100000000))))))

set_option maxRecDepth 4000000 in
theorem fast_headerCodec : s.headerCodec.Fast w (s.B (10^9)) :=
  (s.fast_pidCodec.prod (fast_bool.prod s.fast_pinCodec)).mono ((@Nat.le_trans (@HAdd.hAdd Nat Nat Nat (@instHAdd Nat instAddNat) (@HAdd.hAdd Nat Nat Nat (@instHAdd Nat instAddNat) (OAI.NumberTheory.Transcendence.Tensor.Diagonal.Scale.L s) (@HAdd.hAdd Nat Nat Nat (@instHAdd Nat instAddNat) (@HAdd.hAdd Nat Nat Nat (@instHAdd Nat instAddNat) (@OfNat.ofNat Nat (nat_lit 1) (instOfNatNat (nat_lit 1))) (OAI.NumberTheory.Transcendence.Tensor.Diagonal.Scale.B s (@HPow.hPow Nat Nat Nat (@instHPow Nat Nat (@NPow.toPow Nat (@Monoid.toNPow Nat Nat.instMonoid))) (@OfNat.ofNat Nat (nat_lit 10) (instOfNatNat (nat_lit 10))) (@OfNat.ofNat Nat (nat_lit 8) (instOfNatNat (nat_lit 8)))))) (@OfNat.ofNat Nat (nat_lit 1) (instOfNatNat (nat_lit 1))))) (@OfNat.ofNat Nat (nat_lit 1) (instOfNatNat (nat_lit 1)))) (OAI.NumberTheory.Transcendence.Tensor.Diagonal.BoundCore.v s (OAI.NumberTheory.Transcendence.Tensor.Diagonal.BoundCore.G.mk (nat_lit 0) (nat_lit 100000000) (nat_lit 0) (nat_lit 5))) (OAI.NumberTheory.Transcendence.Tensor.Diagonal.Scale.B s (@HPow.hPow Nat Nat Nat (@instHPow Nat Nat (@NPow.toPow Nat (@Monoid.toNPow Nat Nat.instMonoid))) (@OfNat.ofNat Nat (nat_lit 10) (instOfNatNat (nat_lit 10))) (@OfNat.ofNat Nat (nat_lit 9) (instOfNatNat (nat_lit 9))))) (OAI.NumberTheory.Transcendence.Tensor.Diagonal.BoundCore.R_add s Bool.true (@HAdd.hAdd Nat Nat Nat (@instHAdd Nat instAddNat) (OAI.NumberTheory.Transcendence.Tensor.Diagonal.Scale.L s) (@HAdd.hAdd Nat Nat Nat (@instHAdd Nat instAddNat) (@HAdd.hAdd Nat Nat Nat (@instHAdd Nat instAddNat) (@OfNat.ofNat Nat (nat_lit 1) (instOfNatNat (nat_lit 1))) (OAI.NumberTheory.Transcendence.Tensor.Diagonal.Scale.B s (@HPow.hPow Nat Nat Nat (@instHPow Nat Nat (@NPow.toPow Nat (@Monoid.toNPow Nat Nat.instMonoid))) (@OfNat.ofNat Nat (nat_lit 10) (instOfNatNat (nat_lit 10))) (@OfNat.ofNat Nat (nat_lit 8) (instOfNatNat (nat_lit 8)))))) (@OfNat.ofNat Nat (nat_lit 1) (instOfNatNat (nat_lit 1))))) (@OfNat.ofNat Nat (nat_lit 1) (instOfNatNat (nat_lit 1))) (OAI.NumberTheory.Transcendence.Tensor.Diagonal.BoundCore.G.mk (nat_lit 0) (nat_lit 100000000) (nat_lit 0) (nat_lit 4)) (nat_lit 4) (nat_lit 1) (OAI.NumberTheory.Transcendence.Tensor.Diagonal.BoundCore.R_add s Bool.true (OAI.NumberTheory.Transcendence.Tensor.Diagonal.Scale.L s) (@HAdd.hAdd Nat Nat Nat (@instHAdd Nat instAddNat) (@HAdd.hAdd Nat Nat Nat (@instHAdd Nat instAddNat) (@OfNat.ofNat Nat (nat_lit 1) (instOfNatNat (nat_lit 1))) (OAI.NumberTheory.Transcendence.Tensor.Diagonal.Scale.B s (@HPow.hPow Nat Nat Nat (@instHPow Nat Nat (@NPow.toPow Nat (@Monoid.toNPow Nat Nat.instMonoid))) (@OfNat.ofNat Nat (nat_lit 10) (instOfNatNat (nat_lit 10))) (@OfNat.ofNat Nat (nat_lit 8) (instOfNatNat (nat_lit 8)))))) (@OfNat.ofNat Nat (nat_lit 1) (instOfNatNat (nat_lit 1)))) (OAI.NumberTheory.Transcendence.Tensor.Diagonal.BoundCore.G.mk (nat_lit 0) (nat_lit 100000000) (nat_lit 0) (nat_lit 1)) (nat_lit 1) (nat_lit 3) (OAI.NumberTheory.Transcendence.Tensor.Diagonal.BoundCore.R_trans Bool.true (OAI.NumberTheory.Transcendence.Tensor.Diagonal.Scale.L s) (OAI.NumberTheory.Transcendence.Tensor.Diagonal.BoundCore.v s (OAI.NumberTheory.Transcendence.Tensor.Diagonal.BoundCore.G.mk (nat_lit 0) (nat_lit 1000000) (nat_lit 0) (nat_lit 1))) (OAI.NumberTheory.Transcendence.Tensor.Diagonal.BoundCore.v s (OAI.NumberTheory.Transcendence.Tensor.Diagonal.BoundCore.G.mk (nat_lit 0) (nat_lit 100000000) (nat_lit 0) (nat_lit 1))) (OAI.NumberTheory.Transcendence.Tensor.Diagonal.BoundCore.R_of_eq Bool.true (OAI.NumberTheory.Transcendence.Tensor.Diagonal.Scale.B s (@OfNat.ofNat Nat (nat_lit 1000000) (instOfNatNat (nat_lit 1000000)))) (OAI.NumberTheory.Transcendence.Tensor.Diagonal.BoundCore.v s (OAI.NumberTheory.Transcendence.Tensor.Diagonal.BoundCore.G.mk (nat_lit 0) (nat_lit 1000000) (nat_lit 0) (nat_lit 1))) (OAI.NumberTheory.Transcendence.Tensor.Diagonal.BoundCore.v_B s (nat_lit 1000000))) (@Nat.le_of_lt (OAI.NumberTheory.Transcendence.Tensor.Diagonal.BoundCore.v s (OAI.NumberTheory.Transcendence.Tensor.Diagonal.BoundCore.G.mk (nat_lit 0) (nat_lit 1000000) (nat_lit 0) (nat_lit 1))) (OAI.NumberTheory.Transcendence.Tensor.Diagonal.BoundCore.v s (OAI.NumberTheory.Transcendence.Tensor.Diagonal.BoundCore.G.mk (nat_lit 0) (nat_lit 100000000) (nat_lit 0) (nat_lit 1))) (OAI.NumberTheory.Transcendence.Tensor.Diagonal.BoundCore.lt_of_dom s (OAI.NumberTheory.Transcendence.Tensor.Diagonal.BoundCore.G.mk (nat_lit 0) (nat_lit 1000000) (nat_lit 0) (nat_lit 1)) (OAI.NumberTheory.Transcendence.Tensor.Diagonal.BoundCore.G.mk (nat_lit 0) (nat_lit 100000000) (nat_lit 0) (nat_lit 1)) (@Eq.refl Bool Bool.true)))) (OAI.NumberTheory.Transcendence.Tensor.Diagonal.BoundCore.R_add s Bool.true (@HAdd.hAdd Nat Nat Nat (@instHAdd Nat instAddNat) (@OfNat.ofNat Nat (nat_lit 1) (instOfNatNat (nat_lit 1))) (OAI.NumberTheory.Transcendence.Tensor.Diagonal.Scale.B s (@HPow.hPow Nat Nat Nat (@instHPow Nat Nat (@NPow.toPow Nat (@Monoid.toNPow Nat Nat.instMonoid))) (@OfNat.ofNat Nat (nat_lit 10) (instOfNatNat (nat_lit 10))) (@OfNat.ofNat Nat (nat_lit 8) (instOfNatNat (nat_lit 8)))))) (@OfNat.ofNat Nat (nat_lit 1) (instOfNatNat (nat_lit 1))) (OAI.NumberTheory.Transcendence.Tensor.Diagonal.BoundCore.G.mk (nat_lit 0) (nat_lit 100000000) (nat_lit 0) (nat_lit 2)) (nat_lit 2) (nat_lit 1) (OAI.NumberTheory.Transcendence.Tensor.Diagonal.BoundCore.R_add s Bool.true (@OfNat.ofNat Nat (nat_lit 1) (instOfNatNat (nat_lit 1))) (OAI.NumberTheory.Transcendence.Tensor.Diagonal.Scale.B s (@HPow.hPow Nat Nat Nat (@instHPow Nat Nat (@NPow.toPow Nat (@Monoid.toNPow Nat Nat.instMonoid))) (@OfNat.ofNat Nat (nat_lit 10) (instOfNatNat (nat_lit 10))) (@OfNat.ofNat Nat (nat_lit 8) (instOfNatNat (nat_lit 8))))) (OAI.NumberTheory.Transcendence.Tensor.Diagonal.BoundCore.G.mk (nat_lit 0) (nat_lit 100000000) (nat_lit 0) (nat_lit 1)) (nat_lit 1) (nat_lit 1) (OAI.NumberTheory.Transcendence.Tensor.Diagonal.BoundCore.R_trans Bool.true (@OfNat.ofNat Nat (nat_lit 1) (instOfNatNat (nat_lit 1))) (OAI.NumberTheory.Transcendence.Tensor.Diagonal.BoundCore.v s (OAI.NumberTheory.Transcendence.Tensor.Diagonal.BoundCore.G.mk (nat_lit 0) (nat_lit 0) (nat_lit 0) (nat_lit 1))) (OAI.NumberTheory.Transcendence.Tensor.Diagonal.BoundCore.v s (OAI.NumberTheory.Transcendence.Tensor.Diagonal.BoundCore.G.mk (nat_lit 0) (nat_lit 100000000) (nat_lit 0) (nat_lit 1))) (OAI.NumberTheory.Transcendence.Tensor.Diagonal.BoundCore.R_of_eq Bool.true (@OfNat.ofNat Nat (nat_lit 1) (instOfNatNat (nat_lit 1))) (OAI.NumberTheory.Transcendence.Tensor.Diagonal.BoundCore.v s (OAI.NumberTheory.Transcendence.Tensor.Diagonal.BoundCore.G.mk (nat_lit 0) (nat_lit 0) (nat_lit 0) (nat_lit 1))) (OAI.NumberTheory.Transcendence.Tensor.Diagonal.BoundCore.v_lit s (nat_lit 1))) (@Nat.le_of_lt (OAI.NumberTheory.Transcendence.Tensor.Diagonal.BoundCore.v s (OAI.NumberTheory.Transcendence.Tensor.Diagonal.BoundCore.G.mk (nat_lit 0) (nat_lit 0) (nat_lit 0) (nat_lit 1))) (OAI.NumberTheory.Transcendence.Tensor.Diagonal.BoundCore.v s (OAI.NumberTheory.Transcendence.Tensor.Diagonal.BoundCore.G.mk (nat_lit 0) (nat_lit 100000000) (nat_lit 0) (nat_lit 1))) (OAI.NumberTheory.Transcendence.Tensor.Diagonal.BoundCore.lt_of_dom s (OAI.NumberTheory.Transcendence.Tensor.Diagonal.BoundCore.G.mk (nat_lit 0) (nat_lit 0) (nat_lit 0) (nat_lit 1)) (OAI.NumberTheory.Transcendence.Tensor.Diagonal.BoundCore.G.mk (nat_lit 0) (nat_lit 100000000) (nat_lit 0) (nat_lit 1)) (@Eq.refl Bool Bool.true)))) (OAI.NumberTheory.Transcendence.Tensor.Diagonal.BoundCore.R_of_eq Bool.true (OAI.NumberTheory.Transcendence.Tensor.Diagonal.Scale.B s (@HPow.hPow Nat Nat Nat (@instHPow Nat Nat (@NPow.toPow Nat (@Monoid.toNPow Nat Nat.instMonoid))) (@OfNat.ofNat Nat (nat_lit 10) (instOfNatNat (nat_lit 10))) (@OfNat.ofNat Nat (nat_lit 8) (instOfNatNat (nat_lit 8))))) (OAI.NumberTheory.Transcendence.Tensor.Diagonal.BoundCore.v s (OAI.NumberTheory.Transcendence.Tensor.Diagonal.BoundCore.G.mk (nat_lit 0) (nat_lit 100000000) (nat_lit 0) (nat_lit 1))) (OAI.NumberTheory.Transcendence.Tensor.Diagonal.BoundCore.v_B s (nat_lit 100000000)))) (OAI.NumberTheory.Transcendence.Tensor.Diagonal.BoundCore.R_trans Bool.true (@OfNat.ofNat Nat (nat_lit 1) (instOfNatNat (nat_lit 1))) (OAI.NumberTheory.Transcendence.Tensor.Diagonal.BoundCore.v s (OAI.NumberTheory.Transcendence.Tensor.Diagonal.BoundCore.G.mk (nat_lit 0) (nat_lit 0) (nat_lit 0) (nat_lit 1))) (OAI.NumberTheory.Transcendence.Tensor.Diagonal.BoundCore.v s (OAI.NumberTheory.Transcendence.Tensor.Diagonal.BoundCore.G.mk (nat_lit 0) (nat_lit 100000000) (nat_lit 0) (nat_lit 1))) (OAI.NumberTheory.Transcendence.Tensor.Diagonal.BoundCore.R_of_eq Bool.true (@OfNat.ofNat Nat (nat_lit 1) (instOfNatNat (nat_lit 1))) (OAI.NumberTheory.Transcendence.Tensor.Diagonal.BoundCore.v s (OAI.NumberTheory.Transcendence.Tensor.Diagonal.BoundCore.G.mk (nat_lit 0) (nat_lit 0) (nat_lit 0) (nat_lit 1))) (OAI.NumberTheory.Transcendence.Tensor.Diagonal.BoundCore.v_lit s (nat_lit 1))) (@Nat.le_of_lt (OAI.NumberTheory.Transcendence.Tensor.Diagonal.BoundCore.v s (OAI.NumberTheory.Transcendence.Tensor.Diagonal.BoundCore.G.mk (nat_lit 0) (nat_lit 0) (nat_lit 0) (nat_lit 1))) (OAI.NumberTheory.Transcendence.Tensor.Diagonal.BoundCore.v s (OAI.NumberTheory.Transcendence.Tensor.Diagonal.BoundCore.G.mk (nat_lit 0) (nat_lit 100000000) (nat_lit 0) (nat_lit 1))) (OAI.NumberTheory.Transcendence.Tensor.Diagonal.BoundCore.lt_of_dom s (OAI.NumberTheory.Transcendence.Tensor.Diagonal.BoundCore.G.mk (nat_lit 0) (nat_lit 0) (nat_lit 0) (nat_lit 1)) (OAI.NumberTheory.Transcendence.Tensor.Diagonal.BoundCore.G.mk (nat_lit 0) (nat_lit 100000000) (nat_lit 0) (nat_lit 1)) (@Eq.refl Bool Bool.true)))))) (OAI.NumberTheory.Transcendence.Tensor.Diagonal.BoundCore.R_trans Bool.true (@OfNat.ofNat Nat (nat_lit 1) (instOfNatNat (nat_lit 1))) (OAI.NumberTheory.Transcendence.Tensor.Diagonal.BoundCore.v s (OAI.NumberTheory.Transcendence.Tensor.Diagonal.BoundCore.G.mk (nat_lit 0) (nat_lit 0) (nat_lit 0) (nat_lit 1))) (OAI.NumberTheory.Transcendence.Tensor.Diagonal.BoundCore.v s (OAI.NumberTheory.Transcendence.Tensor.Diagonal.BoundCore.G.mk (nat_lit 0) (nat_lit 100000000) (nat_lit 0) (nat_lit 1))) (OAI.NumberTheory.Transcendence.Tensor.Diagonal.BoundCore.R_of_eq Bool.true (@OfNat.ofNat Nat (nat_lit 1) (instOfNatNat (nat_lit 1))) (OAI.NumberTheory.Transcendence.Tensor.Diagonal.BoundCore.v s (OAI.NumberTheory.Transcendence.Tensor.Diagonal.BoundCore.G.mk (nat_lit 0) (nat_lit 0) (nat_lit 0) (nat_lit 1))) (OAI.NumberTheory.Transcendence.Tensor.Diagonal.BoundCore.v_lit s (nat_lit 1))) (@Nat.le_of_lt (OAI.NumberTheory.Transcendence.Tensor.Diagonal.BoundCore.v s (OAI.NumberTheory.Transcendence.Tensor.Diagonal.BoundCore.G.mk (nat_lit 0) (nat_lit 0) (nat_lit 0) (nat_lit 1))) (OAI.NumberTheory.Transcendence.Tensor.Diagonal.BoundCore.v s (OAI.NumberTheory.Transcendence.Tensor.Diagonal.BoundCore.G.mk (nat_lit 0) (nat_lit 100000000) (nat_lit 0) (nat_lit 1))) (OAI.NumberTheory.Transcendence.Tensor.Diagonal.BoundCore.lt_of_dom s (OAI.NumberTheory.Transcendence.Tensor.Diagonal.BoundCore.G.mk (nat_lit 0) (nat_lit 0) (nat_lit 0) (nat_lit 1)) (OAI.NumberTheory.Transcendence.Tensor.Diagonal.BoundCore.G.mk (nat_lit 0) (nat_lit 100000000) (nat_lit 0) (nat_lit 1)) (@Eq.refl Bool Bool.true))))) (@Nat.le_trans (OAI.NumberTheory.Transcendence.Tensor.Diagonal.BoundCore.v s (OAI.NumberTheory.Transcendence.Tensor.Diagonal.BoundCore.G.mk (nat_lit 0) (nat_lit 100000000) (nat_lit 0) (nat_lit 5))) (OAI.NumberTheory.Transcendence.Tensor.Diagonal.BoundCore.v s (OAI.NumberTheory.Transcendence.Tensor.Diagonal.BoundCore.G.mk (nat_lit 0) (nat_lit 1000000000) (nat_lit 0) (nat_lit 1))) (OAI.NumberTheory.Transcendence.Tensor.Diagonal.Scale.B s (@HPow.hPow Nat Nat Nat (@instHPow Nat Nat (@NPow.toPow Nat (@Monoid.toNPow Nat Nat.instMonoid))) (@OfNat.ofNat Nat (nat_lit 10) (instOfNatNat (nat_lit 10))) (@OfNat.ofNat Nat (nat_lit 9) (instOfNatNat (nat_lit 9))))) (@Nat.le_of_lt (OAI.NumberTheory.Transcendence.Tensor.Diagonal.BoundCore.v s (OAI.NumberTheory.Transcendence.Tensor.Diagonal.BoundCore.G.mk (nat_lit 0) (nat_lit 100000000) (nat_lit 0) (nat_lit 5))) (OAI.NumberTheory.Transcendence.Tensor.Diagonal.BoundCore.v s (OAI.NumberTheory.Transcendence.Tensor.Diagonal.BoundCore.G.mk (nat_lit 0) (nat_lit 1000000000) (nat_lit 0) (nat_lit 1))) (OAI.NumberTheory.Transcendence.Tensor.Diagonal.BoundCore.lt_of_dom s (OAI.NumberTheory.Transcendence.Tensor.Diagonal.BoundCore.G.mk (nat_lit 0) (nat_lit 100000000) (nat_lit 0) (nat_lit 5)) (OAI.NumberTheory.Transcendence.Tensor.Diagonal.BoundCore.G.mk (nat_lit 0) (nat_lit 1000000000) (nat_lit 0) (nat_lit 1)) (@Eq.refl Bool Bool.true))) (OAI.NumberTheory.Transcendence.Tensor.Diagonal.BoundCore.R_of_eq Bool.false (OAI.NumberTheory.Transcendence.Tensor.Diagonal.Scale.B s (@HPow.hPow Nat Nat Nat (@instHPow Nat Nat (@NPow.toPow Nat (@Monoid.toNPow Nat Nat.instMonoid))) (@OfNat.ofNat Nat (nat_lit 10) (instOfNatNat (nat_lit 10))) (@OfNat.ofNat Nat (nat_lit 9) (instOfNatNat (nat_lit 9))))) (OAI.NumberTheory.Transcendence.Tensor.Diagonal.BoundCore.v s (OAI.NumberTheory.Transcendence.Tensor.Diagonal.BoundCore.G.mk (nat_lit 0) (nat_lit 1000000000) (nat_lit 0) (nat_lit 1))) (OAI.NumberTheory.Transcendence.Tensor.Diagonal.BoundCore.v_B s (nat_lit 1000000000))))))

end Scale

end OAI.NumberTheory.Transcendence.Tensor.Diagonal
end
end
end

section
-- module Solutions.OAIQ845VU.Transcendence_Tensor_Diagonal_HostPacket
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

/-!
# Packets and plans

We define a universal signed count for the diagonalizing host.

* A packet will, in a simulation, stand for a row of the simulated soup,
  or blank, or an exterior contribution (the use of an input bit in the soup).
  Accordingly it can carry a label, a weight, three special amounts and an
  array of contributions to the charges.
* A plan is one site's block of ordinary packets, with one additional exterior
  packet. In the count we sum over assignments of plans to sites. We ask
  that the distributed array of ordinary packets be sorted (thus summing
  effectively over multisets) and that the special and charge totals satisfy
  the constraints at their addresses.
* Additionally we require that each packet be **permitted**, according
  to the input bits (which will describe the soup). By the pair lifting
  identity this looks like:
   - The packet consists of the data listed above (the payload), and a script.
   - There is a list of requests depending on this packet and (if exterior)
     the actual site's input data. The requests ask that specific input bits
     be true. The packet is permitted if all its requests are honored.
   - For a given soup we will choose input bits such that the permitted
     packets are in bijection with the options in the simulation.
* Here we also show that all these checks on plans except the sorting amount
  to **one cargo check** on blocks of letters computed cheaply by the sites.
  To incorporate requests, use additive scores on input bits.
-/

section
noncomputable section
namespace OAI.NumberTheory.Transcendence.Tensor.Diagonal.Host

set_option exponentiation.threshold 6000

open Codec

variable (s : Scale)

/-- Weight in -1, 0, 1. -/
abbrev Weight := Signed 0

/-- Fixed arity of charge contributions per packet. -/
abbrev arity := s.B (10^600)
abbrev Notes := Fin (arity s) → Box s × Amt s
abbrev notesCodec : Codec (Notes s) :=
  pi fun _ => (boxCodec s).prod (amtCodec s)

structure Payload where
  label : Label s
  wt : Weight
  special : Fin 3 → Amt s
  notes : Notes s

def payloadEquiv : Payload s ≃ Label s × Weight × (Fin 3 → Amt s) × Notes s where
  toFun a := (a.label, a.wt, a.special, a.notes)
  invFun t := ⟨t.1, t.2.1, t.2.2.1, t.2.2.2⟩
  left_inv _ := rfl
  right_inv _ := rfl

abbrev payloadCodec : Codec (Payload s) :=
  ((labelCodec s).prod ((signed 0).prod
    ((pi fun _ => amtCodec s).prod (notesCodec s)))).equiv (payloadEquiv s)

/-- Data to be tested by permissions. -/
abbrev Data := Option s.Header × Payload s

abbrev dataCodec : Codec (Data s) :=
  s.headerCodec.option.prod (payloadCodec s)

/-- Test cost (also length of script). -/
abbrev testBudget := s.B (10^700)

/-- Width for the permission test. -/
abbrev arityGate := s.B 30000

abbrev Script := JointPairs.Script (testBudget s) (arityGate s)
abbrev scriptCodec : Codec (Script s) := JointPairs.scriptCodec _ _

structure Packet where
  body : Payload s
  script : Script s

def packetEquiv : Packet s ≃ Payload s × Script s where
  toFun u := (u.body, u.script)
  invFun t := ⟨t.1, t.2⟩
  left_inv _ := rfl
  right_inv _ := rfl

abbrev packetCodec : Codec (Packet s) :=
  ((payloadCodec s).prod (scriptCodec s)).equiv (packetEquiv s)

instance instFinitePacket : Finite (Packet s) := (packetCodec s).finite_dom
instance instLinearOrderPacket : LinearOrder (Packet s) := (packetCodec s).order

set_option maxRecDepth 4000000 in
theorem fast_payload (w : ℕ) : (payloadCodec s).Fast w (s.B (10^615)) :=
  let hn := fast_pi_fin (arity s) ((fast_box s w).prod (fast_amt s w))
  let hh := (fast_label s w).prod ((fast_signed 0).prod ((fast_pi_fin 3 (fast_amt s w)).prod hn))
  (hh.equiv (payloadEquiv s)).mono ((@Nat.le_trans (@HAdd.hAdd Nat Nat Nat (@instHAdd Nat instAddNat) (@HAdd.hAdd Nat Nat Nat (@instHAdd Nat instAddNat) (OAI.NumberTheory.Transcendence.Tensor.Diagonal.Host.span s) (@HAdd.hAdd Nat Nat Nat (@instHAdd Nat instAddNat) (@HAdd.hAdd Nat Nat Nat (@instHAdd Nat instAddNat) (@HAdd.hAdd Nat Nat Nat (@instHAdd Nat instAddNat) (@HMul.hMul Nat Nat Nat (@instHMul Nat instMulNat) (@OfNat.ofNat Nat (nat_lit 7) (instOfNatNat (nat_lit 7))) (@OfNat.ofNat Nat (nat_lit 0) (instOfNatNat (nat_lit 0)))) (@OfNat.ofNat Nat (nat_lit 37) (instOfNatNat (nat_lit 37)))) (@HAdd.hAdd Nat Nat Nat (@instHAdd Nat instAddNat) (@HAdd.hAdd Nat Nat Nat (@instHAdd Nat instAddNat) (@HMul.hMul Nat Nat Nat (@instHMul Nat instMulNat) (@OfNat.ofNat Nat (nat_lit 3) (instOfNatNat (nat_lit 3))) (@HAdd.hAdd Nat Nat Nat (@instHAdd Nat instAddNat) (OAI.NumberTheory.Transcendence.Tensor.Diagonal.Scale.B s (@HPow.hPow Nat Nat Nat (@instHPow Nat Nat (@NPow.toPow Nat (@Monoid.toNPow Nat Nat.instMonoid))) (@OfNat.ofNat Nat (nat_lit 10) (instOfNatNat (nat_lit 10))) (@OfNat.ofNat Nat (nat_lit 612) (instOfNatNat (nat_lit 612))))) (@OfNat.ofNat Nat (nat_lit 1) (instOfNatNat (nat_lit 1))))) (@HMul.hMul Nat Nat Nat (@instHMul Nat instMulNat) (OAI.NumberTheory.Transcendence.Tensor.Diagonal.Host.arity s) (@HAdd.hAdd Nat Nat Nat (@instHAdd Nat instAddNat) (@HAdd.hAdd Nat Nat Nat (@instHAdd Nat instAddNat) (@HAdd.hAdd Nat Nat Nat (@instHAdd Nat instAddNat) (OAI.NumberTheory.Transcendence.Tensor.Diagonal.Scale.B s
    (@HPow.hPow Nat Nat Nat (@instHPow Nat Nat (@NPow.toPow Nat (@Monoid.toNPow Nat Nat.instMonoid))) (@OfNat.ofNat Nat (nat_lit 10) (instOfNatNat (nat_lit 10))) (@OfNat.ofNat Nat (nat_lit 611) (instOfNatNat (nat_lit 611))))) (OAI.NumberTheory.Transcendence.Tensor.Diagonal.Scale.B s (@HPow.hPow Nat Nat Nat (@instHPow Nat Nat (@NPow.toPow Nat (@Monoid.toNPow Nat Nat.instMonoid))) (@OfNat.ofNat Nat (nat_lit 10) (instOfNatNat (nat_lit 10))) (@OfNat.ofNat Nat (nat_lit 612) (instOfNatNat (nat_lit 612)))))) (@OfNat.ofNat Nat (nat_lit 1) (instOfNatNat (nat_lit 1)))) (@OfNat.ofNat Nat (nat_lit 1) (instOfNatNat (nat_lit 1)))))) (@OfNat.ofNat Nat (nat_lit 1) (instOfNatNat (nat_lit 1))))) (@OfNat.ofNat Nat (nat_lit 1) (instOfNatNat (nat_lit 1))))) (@OfNat.ofNat Nat (nat_lit 1) (instOfNatNat (nat_lit 1)))) (OAI.NumberTheory.Transcendence.Tensor.Diagonal.BoundCore.v s (OAI.NumberTheory.Transcendence.Tensor.Diagonal.BoundCore.G.mk (nat_lit 0) (nat_lit 1000000000001000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000)
    (nat_lit 0) (nat_lit 10))) (OAI.NumberTheory.Transcendence.Tensor.Diagonal.Scale.B s (@HPow.hPow Nat Nat Nat (@instHPow Nat Nat (@NPow.toPow Nat (@Monoid.toNPow Nat Nat.instMonoid))) (@OfNat.ofNat Nat (nat_lit 10) (instOfNatNat (nat_lit 10))) (@OfNat.ofNat Nat (nat_lit 615) (instOfNatNat (nat_lit 615))))) (OAI.NumberTheory.Transcendence.Tensor.Diagonal.BoundCore.R_add s Bool.true (@HAdd.hAdd Nat Nat Nat (@instHAdd Nat instAddNat) (OAI.NumberTheory.Transcendence.Tensor.Diagonal.Host.span s) (@HAdd.hAdd Nat Nat Nat (@instHAdd Nat instAddNat) (@HAdd.hAdd Nat Nat Nat (@instHAdd Nat instAddNat) (@HAdd.hAdd Nat Nat Nat (@instHAdd Nat instAddNat) (@HMul.hMul Nat Nat Nat (@instHMul Nat instMulNat) (@OfNat.ofNat Nat (nat_lit 7) (instOfNatNat (nat_lit 7))) (@OfNat.ofNat Nat (nat_lit 0) (instOfNatNat (nat_lit 0)))) (@OfNat.ofNat Nat (nat_lit 37) (instOfNatNat (nat_lit 37)))) (@HAdd.hAdd Nat Nat Nat (@instHAdd Nat instAddNat) (@HAdd.hAdd Nat Nat Nat (@instHAdd Nat instAddNat) (@HMul.hMul Nat Nat Nat (@instHMul Nat instMulNat) (@OfNat.ofNat Nat (nat_lit 3) (instOfNatNat (nat_lit 3))) (@HAdd.hAdd Nat Nat Nat (@instHAdd Nat instAddNat) (OAI.NumberTheory.Transcendence.Tensor.Diagonal.Scale.B s (@HPow.hPow Nat Nat Nat (@instHPow Nat Nat (@NPow.toPow Nat (@Monoid.toNPow Nat Nat.instMonoid))) (@OfNat.ofNat Nat (nat_lit 10) (instOfNatNat (nat_lit 10))) (@OfNat.ofNat Nat (nat_lit 612) (instOfNatNat (nat_lit 612))))) (@OfNat.ofNat Nat (nat_lit 1) (instOfNatNat (nat_lit 1))))) (@HMul.hMul Nat Nat Nat
    (@instHMul Nat instMulNat) (OAI.NumberTheory.Transcendence.Tensor.Diagonal.Host.arity s) (@HAdd.hAdd Nat Nat Nat (@instHAdd Nat instAddNat) (@HAdd.hAdd Nat Nat Nat (@instHAdd Nat instAddNat) (@HAdd.hAdd Nat Nat Nat (@instHAdd Nat instAddNat) (OAI.NumberTheory.Transcendence.Tensor.Diagonal.Scale.B s (@HPow.hPow Nat Nat Nat (@instHPow Nat Nat (@NPow.toPow Nat (@Monoid.toNPow Nat Nat.instMonoid))) (@OfNat.ofNat Nat (nat_lit 10) (instOfNatNat (nat_lit 10))) (@OfNat.ofNat Nat (nat_lit 611) (instOfNatNat (nat_lit 611))))) (OAI.NumberTheory.Transcendence.Tensor.Diagonal.Scale.B s (@HPow.hPow Nat Nat Nat (@instHPow Nat Nat (@NPow.toPow Nat (@Monoid.toNPow Nat Nat.instMonoid))) (@OfNat.ofNat Nat (nat_lit 10) (instOfNatNat (nat_lit 10))) (@OfNat.ofNat Nat (nat_lit 612) (instOfNatNat (nat_lit 612)))))) (@OfNat.ofNat Nat (nat_lit 1) (instOfNatNat (nat_lit 1)))) (@OfNat.ofNat Nat (nat_lit 1) (instOfNatNat (nat_lit 1)))))) (@OfNat.ofNat Nat (nat_lit 1) (instOfNatNat (nat_lit 1))))) (@OfNat.ofNat Nat (nat_lit 1) (instOfNatNat (nat_lit 1))))) (@OfNat.ofNat Nat (nat_lit 1) (instOfNatNat (nat_lit 1))) (OAI.NumberTheory.Transcendence.Tensor.Diagonal.BoundCore.G.mk (nat_lit 0) (nat_lit 1000000000001000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000)
    (nat_lit 0) (nat_lit 9)) (nat_lit 9) (nat_lit 1) (OAI.NumberTheory.Transcendence.Tensor.Diagonal.BoundCore.R_add s Bool.true (OAI.NumberTheory.Transcendence.Tensor.Diagonal.Host.span s) (@HAdd.hAdd Nat Nat Nat (@instHAdd Nat instAddNat) (@HAdd.hAdd Nat Nat Nat (@instHAdd Nat instAddNat) (@HAdd.hAdd Nat Nat Nat (@instHAdd Nat instAddNat) (@HMul.hMul Nat Nat Nat (@instHMul Nat instMulNat) (@OfNat.ofNat Nat (nat_lit 7) (instOfNatNat (nat_lit 7))) (@OfNat.ofNat Nat (nat_lit 0) (instOfNatNat (nat_lit 0)))) (@OfNat.ofNat Nat (nat_lit 37) (instOfNatNat (nat_lit 37)))) (@HAdd.hAdd Nat Nat Nat (@instHAdd Nat instAddNat) (@HAdd.hAdd Nat Nat Nat (@instHAdd Nat instAddNat) (@HMul.hMul Nat Nat Nat (@instHMul Nat instMulNat) (@OfNat.ofNat Nat (nat_lit 3) (instOfNatNat (nat_lit 3))) (@HAdd.hAdd Nat Nat Nat (@instHAdd Nat instAddNat) (OAI.NumberTheory.Transcendence.Tensor.Diagonal.Scale.B s (@HPow.hPow Nat Nat Nat (@instHPow Nat Nat (@NPow.toPow Nat (@Monoid.toNPow Nat Nat.instMonoid))) (@OfNat.ofNat Nat (nat_lit 10) (instOfNatNat (nat_lit 10))) (@OfNat.ofNat Nat (nat_lit 612) (instOfNatNat (nat_lit 612))))) (@OfNat.ofNat Nat (nat_lit 1) (instOfNatNat (nat_lit 1))))) (@HMul.hMul Nat Nat Nat (@instHMul Nat instMulNat) (OAI.NumberTheory.Transcendence.Tensor.Diagonal.Host.arity s) (@HAdd.hAdd Nat Nat Nat (@instHAdd Nat instAddNat) (@HAdd.hAdd Nat Nat Nat (@instHAdd Nat instAddNat) (@HAdd.hAdd Nat Nat Nat (@instHAdd Nat instAddNat) (OAI.NumberTheory.Transcendence.Tensor.Diagonal.Scale.B s (@HPow.hPow Nat Nat Nat
    (@instHPow Nat Nat (@NPow.toPow Nat (@Monoid.toNPow Nat Nat.instMonoid))) (@OfNat.ofNat Nat (nat_lit 10) (instOfNatNat (nat_lit 10))) (@OfNat.ofNat Nat (nat_lit 611) (instOfNatNat (nat_lit 611))))) (OAI.NumberTheory.Transcendence.Tensor.Diagonal.Scale.B s (@HPow.hPow Nat Nat Nat (@instHPow Nat Nat (@NPow.toPow Nat (@Monoid.toNPow Nat Nat.instMonoid))) (@OfNat.ofNat Nat (nat_lit 10) (instOfNatNat (nat_lit 10))) (@OfNat.ofNat Nat (nat_lit 612) (instOfNatNat (nat_lit 612)))))) (@OfNat.ofNat Nat (nat_lit 1) (instOfNatNat (nat_lit 1)))) (@OfNat.ofNat Nat (nat_lit 1) (instOfNatNat (nat_lit 1)))))) (@OfNat.ofNat Nat (nat_lit 1) (instOfNatNat (nat_lit 1))))) (@OfNat.ofNat Nat (nat_lit 1) (instOfNatNat (nat_lit 1)))) (OAI.NumberTheory.Transcendence.Tensor.Diagonal.BoundCore.G.mk (nat_lit 0) (nat_lit 1000000000001000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000) (nat_lit 0) (nat_lit 1)) (nat_lit 1) (nat_lit 8) (OAI.NumberTheory.Transcendence.Tensor.Diagonal.BoundCore.R_trans Bool.true
    (OAI.NumberTheory.Transcendence.Tensor.Diagonal.Host.span s) (OAI.NumberTheory.Transcendence.Tensor.Diagonal.BoundCore.v s (OAI.NumberTheory.Transcendence.Tensor.Diagonal.BoundCore.G.mk (nat_lit 0) (nat_lit 10000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000) (nat_lit 0) (nat_lit 1))) (OAI.NumberTheory.Transcendence.Tensor.Diagonal.BoundCore.v s (OAI.NumberTheory.Transcendence.Tensor.Diagonal.BoundCore.G.mk (nat_lit 0) (nat_lit 1000000000001000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000)
    (nat_lit 0) (nat_lit 1))) (OAI.NumberTheory.Transcendence.Tensor.Diagonal.BoundCore.R_of_eq Bool.true (OAI.NumberTheory.Transcendence.Tensor.Diagonal.Scale.B s (@HPow.hPow Nat Nat Nat (@instHPow Nat Nat (@NPow.toPow Nat (@Monoid.toNPow Nat Nat.instMonoid))) (@OfNat.ofNat Nat (nat_lit 10) (instOfNatNat (nat_lit 10))) (@OfNat.ofNat Nat (nat_lit 610) (instOfNatNat (nat_lit 610))))) (OAI.NumberTheory.Transcendence.Tensor.Diagonal.BoundCore.v s (OAI.NumberTheory.Transcendence.Tensor.Diagonal.BoundCore.G.mk (nat_lit 0) (nat_lit 10000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000) (nat_lit 0) (nat_lit 1))) (OAI.NumberTheory.Transcendence.Tensor.Diagonal.BoundCore.v_B s (nat_lit 10000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000)))
    (@Nat.le_of_lt (OAI.NumberTheory.Transcendence.Tensor.Diagonal.BoundCore.v s (OAI.NumberTheory.Transcendence.Tensor.Diagonal.BoundCore.G.mk (nat_lit 0) (nat_lit 10000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000) (nat_lit 0) (nat_lit 1))) (OAI.NumberTheory.Transcendence.Tensor.Diagonal.BoundCore.v s (OAI.NumberTheory.Transcendence.Tensor.Diagonal.BoundCore.G.mk (nat_lit 0) (nat_lit 1000000000001000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000)
    (nat_lit 0) (nat_lit 1))) (OAI.NumberTheory.Transcendence.Tensor.Diagonal.BoundCore.lt_of_dom s (OAI.NumberTheory.Transcendence.Tensor.Diagonal.BoundCore.G.mk (nat_lit 0) (nat_lit 10000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000) (nat_lit 0) (nat_lit 1)) (OAI.NumberTheory.Transcendence.Tensor.Diagonal.BoundCore.G.mk (nat_lit 0) (nat_lit 1000000000001000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000)
    (nat_lit 0) (nat_lit 1)) (@Eq.refl Bool Bool.true)))) (OAI.NumberTheory.Transcendence.Tensor.Diagonal.BoundCore.R_add s Bool.true (@HAdd.hAdd Nat Nat Nat (@instHAdd Nat instAddNat) (@HAdd.hAdd Nat Nat Nat (@instHAdd Nat instAddNat) (@HMul.hMul Nat Nat Nat (@instHMul Nat instMulNat) (@OfNat.ofNat Nat (nat_lit 7) (instOfNatNat (nat_lit 7))) (@OfNat.ofNat Nat (nat_lit 0) (instOfNatNat (nat_lit 0)))) (@OfNat.ofNat Nat (nat_lit 37) (instOfNatNat (nat_lit 37)))) (@HAdd.hAdd Nat Nat Nat (@instHAdd Nat instAddNat) (@HAdd.hAdd Nat Nat Nat (@instHAdd Nat instAddNat) (@HMul.hMul Nat Nat Nat (@instHMul Nat instMulNat) (@OfNat.ofNat Nat (nat_lit 3) (instOfNatNat (nat_lit 3))) (@HAdd.hAdd Nat Nat Nat (@instHAdd Nat instAddNat) (OAI.NumberTheory.Transcendence.Tensor.Diagonal.Scale.B s (@HPow.hPow Nat Nat Nat (@instHPow Nat Nat (@NPow.toPow Nat (@Monoid.toNPow Nat Nat.instMonoid))) (@OfNat.ofNat Nat (nat_lit 10) (instOfNatNat (nat_lit 10))) (@OfNat.ofNat Nat (nat_lit 612) (instOfNatNat (nat_lit 612))))) (@OfNat.ofNat Nat (nat_lit 1) (instOfNatNat (nat_lit 1))))) (@HMul.hMul Nat Nat Nat (@instHMul Nat instMulNat) (OAI.NumberTheory.Transcendence.Tensor.Diagonal.Host.arity s) (@HAdd.hAdd Nat Nat Nat (@instHAdd Nat instAddNat) (@HAdd.hAdd Nat Nat Nat (@instHAdd Nat instAddNat) (@HAdd.hAdd Nat Nat Nat (@instHAdd Nat instAddNat) (OAI.NumberTheory.Transcendence.Tensor.Diagonal.Scale.B s (@HPow.hPow Nat Nat Nat (@instHPow Nat Nat (@NPow.toPow Nat (@Monoid.toNPow Nat Nat.instMonoid))) (@OfNat.ofNat Nat
    (nat_lit 10) (instOfNatNat (nat_lit 10))) (@OfNat.ofNat Nat (nat_lit 611) (instOfNatNat (nat_lit 611))))) (OAI.NumberTheory.Transcendence.Tensor.Diagonal.Scale.B s (@HPow.hPow Nat Nat Nat (@instHPow Nat Nat (@NPow.toPow Nat (@Monoid.toNPow Nat Nat.instMonoid))) (@OfNat.ofNat Nat (nat_lit 10) (instOfNatNat (nat_lit 10))) (@OfNat.ofNat Nat (nat_lit 612) (instOfNatNat (nat_lit 612)))))) (@OfNat.ofNat Nat (nat_lit 1) (instOfNatNat (nat_lit 1)))) (@OfNat.ofNat Nat (nat_lit 1) (instOfNatNat (nat_lit 1)))))) (@OfNat.ofNat Nat (nat_lit 1) (instOfNatNat (nat_lit 1))))) (@OfNat.ofNat Nat (nat_lit 1) (instOfNatNat (nat_lit 1))) (OAI.NumberTheory.Transcendence.Tensor.Diagonal.BoundCore.G.mk (nat_lit 0) (nat_lit 1000000000001000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000) (nat_lit 0) (nat_lit 7)) (nat_lit 7) (nat_lit 1) (OAI.NumberTheory.Transcendence.Tensor.Diagonal.BoundCore.R_add s Bool.true (@HAdd.hAdd Nat Nat Nat (@instHAdd Nat instAddNat) (@HMul.hMul Nat Nat Nat
    (@instHMul Nat instMulNat) (@OfNat.ofNat Nat (nat_lit 7) (instOfNatNat (nat_lit 7))) (@OfNat.ofNat Nat (nat_lit 0) (instOfNatNat (nat_lit 0)))) (@OfNat.ofNat Nat (nat_lit 37) (instOfNatNat (nat_lit 37)))) (@HAdd.hAdd Nat Nat Nat (@instHAdd Nat instAddNat) (@HAdd.hAdd Nat Nat Nat (@instHAdd Nat instAddNat) (@HMul.hMul Nat Nat Nat (@instHMul Nat instMulNat) (@OfNat.ofNat Nat (nat_lit 3) (instOfNatNat (nat_lit 3))) (@HAdd.hAdd Nat Nat Nat (@instHAdd Nat instAddNat) (OAI.NumberTheory.Transcendence.Tensor.Diagonal.Scale.B s (@HPow.hPow Nat Nat Nat (@instHPow Nat Nat (@NPow.toPow Nat (@Monoid.toNPow Nat Nat.instMonoid))) (@OfNat.ofNat Nat (nat_lit 10) (instOfNatNat (nat_lit 10))) (@OfNat.ofNat Nat (nat_lit 612) (instOfNatNat (nat_lit 612))))) (@OfNat.ofNat Nat (nat_lit 1) (instOfNatNat (nat_lit 1))))) (@HMul.hMul Nat Nat Nat (@instHMul Nat instMulNat) (OAI.NumberTheory.Transcendence.Tensor.Diagonal.Host.arity s) (@HAdd.hAdd Nat Nat Nat (@instHAdd Nat instAddNat) (@HAdd.hAdd Nat Nat Nat (@instHAdd Nat instAddNat) (@HAdd.hAdd Nat Nat Nat (@instHAdd Nat instAddNat) (OAI.NumberTheory.Transcendence.Tensor.Diagonal.Scale.B s (@HPow.hPow Nat Nat Nat (@instHPow Nat Nat (@NPow.toPow Nat (@Monoid.toNPow Nat Nat.instMonoid))) (@OfNat.ofNat Nat (nat_lit 10) (instOfNatNat (nat_lit 10))) (@OfNat.ofNat Nat (nat_lit 611) (instOfNatNat (nat_lit 611))))) (OAI.NumberTheory.Transcendence.Tensor.Diagonal.Scale.B s (@HPow.hPow Nat Nat Nat (@instHPow Nat Nat (@NPow.toPow Nat (@Monoid.toNPow Nat Nat.instMonoid)))
    (@OfNat.ofNat Nat (nat_lit 10) (instOfNatNat (nat_lit 10))) (@OfNat.ofNat Nat (nat_lit 612) (instOfNatNat (nat_lit 612)))))) (@OfNat.ofNat Nat (nat_lit 1) (instOfNatNat (nat_lit 1)))) (@OfNat.ofNat Nat (nat_lit 1) (instOfNatNat (nat_lit 1)))))) (@OfNat.ofNat Nat (nat_lit 1) (instOfNatNat (nat_lit 1)))) (OAI.NumberTheory.Transcendence.Tensor.Diagonal.BoundCore.G.mk (nat_lit 0) (nat_lit 1000000000001000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000) (nat_lit 0) (nat_lit 1)) (nat_lit 1) (nat_lit 6) (OAI.NumberTheory.Transcendence.Tensor.Diagonal.BoundCore.R_trans Bool.true (@HAdd.hAdd Nat Nat Nat (@instHAdd Nat instAddNat) (@HMul.hMul Nat Nat Nat (@instHMul Nat instMulNat) (@OfNat.ofNat Nat (nat_lit 7) (instOfNatNat (nat_lit 7))) (@OfNat.ofNat Nat (nat_lit 0) (instOfNatNat (nat_lit 0)))) (@OfNat.ofNat Nat (nat_lit 37) (instOfNatNat (nat_lit 37)))) (OAI.NumberTheory.Transcendence.Tensor.Diagonal.BoundCore.v s (OAI.NumberTheory.Transcendence.Tensor.Diagonal.BoundCore.G.mk
    (nat_lit 0) (nat_lit 0) (nat_lit 0) (nat_lit 37))) (OAI.NumberTheory.Transcendence.Tensor.Diagonal.BoundCore.v s (OAI.NumberTheory.Transcendence.Tensor.Diagonal.BoundCore.G.mk (nat_lit 0) (nat_lit 1000000000001000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000) (nat_lit 0) (nat_lit 1))) (OAI.NumberTheory.Transcendence.Tensor.Diagonal.BoundCore.R_add s Bool.true (@HMul.hMul Nat Nat Nat (@instHMul Nat instMulNat) (@OfNat.ofNat Nat (nat_lit 7) (instOfNatNat (nat_lit 7))) (@OfNat.ofNat Nat (nat_lit 0) (instOfNatNat (nat_lit 0)))) (@OfNat.ofNat Nat (nat_lit 37) (instOfNatNat (nat_lit 37))) (OAI.NumberTheory.Transcendence.Tensor.Diagonal.BoundCore.G.mk (nat_lit 0) (nat_lit 0) (nat_lit 0) (nat_lit 0)) (nat_lit 0) (nat_lit 37) (OAI.NumberTheory.Transcendence.Tensor.Diagonal.BoundCore.R_mul s Bool.true (@OfNat.ofNat Nat (nat_lit 7) (instOfNatNat (nat_lit 7))) (@OfNat.ofNat Nat (nat_lit 0) (instOfNatNat (nat_lit 0))) (OAI.NumberTheory.Transcendence.Tensor.Diagonal.BoundCore.G.mk
    (nat_lit 0) (nat_lit 0) (nat_lit 0) (nat_lit 7)) (OAI.NumberTheory.Transcendence.Tensor.Diagonal.BoundCore.G.mk (nat_lit 0) (nat_lit 0) (nat_lit 0) (nat_lit 0)) (OAI.NumberTheory.Transcendence.Tensor.Diagonal.BoundCore.R_of_eq Bool.true (@OfNat.ofNat Nat (nat_lit 7) (instOfNatNat (nat_lit 7))) (OAI.NumberTheory.Transcendence.Tensor.Diagonal.BoundCore.v s (OAI.NumberTheory.Transcendence.Tensor.Diagonal.BoundCore.G.mk (nat_lit 0) (nat_lit 0) (nat_lit 0) (nat_lit 7))) (OAI.NumberTheory.Transcendence.Tensor.Diagonal.BoundCore.v_lit s (nat_lit 7))) (OAI.NumberTheory.Transcendence.Tensor.Diagonal.BoundCore.R_of_eq Bool.true (@OfNat.ofNat Nat (nat_lit 0) (instOfNatNat (nat_lit 0))) (OAI.NumberTheory.Transcendence.Tensor.Diagonal.BoundCore.v s (OAI.NumberTheory.Transcendence.Tensor.Diagonal.BoundCore.G.mk (nat_lit 0) (nat_lit 0) (nat_lit 0) (nat_lit 0))) (OAI.NumberTheory.Transcendence.Tensor.Diagonal.BoundCore.v_lit s (nat_lit 0)))) (OAI.NumberTheory.Transcendence.Tensor.Diagonal.BoundCore.R_of_eq Bool.true (@OfNat.ofNat Nat (nat_lit 37) (instOfNatNat (nat_lit 37))) (OAI.NumberTheory.Transcendence.Tensor.Diagonal.BoundCore.v s (OAI.NumberTheory.Transcendence.Tensor.Diagonal.BoundCore.G.mk (nat_lit 0) (nat_lit 0) (nat_lit 0) (nat_lit 37))) (OAI.NumberTheory.Transcendence.Tensor.Diagonal.BoundCore.v_lit s (nat_lit 37)))) (@Nat.le_of_lt (OAI.NumberTheory.Transcendence.Tensor.Diagonal.BoundCore.v s (OAI.NumberTheory.Transcendence.Tensor.Diagonal.BoundCore.G.mk (nat_lit 0) (nat_lit 0) (nat_lit 0)
    (nat_lit 37))) (OAI.NumberTheory.Transcendence.Tensor.Diagonal.BoundCore.v s (OAI.NumberTheory.Transcendence.Tensor.Diagonal.BoundCore.G.mk (nat_lit 0) (nat_lit 1000000000001000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000) (nat_lit 0) (nat_lit 1))) (OAI.NumberTheory.Transcendence.Tensor.Diagonal.BoundCore.lt_of_dom s (OAI.NumberTheory.Transcendence.Tensor.Diagonal.BoundCore.G.mk (nat_lit 0) (nat_lit 0) (nat_lit 0) (nat_lit 37)) (OAI.NumberTheory.Transcendence.Tensor.Diagonal.BoundCore.G.mk (nat_lit 0) (nat_lit 1000000000001000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000)
    (nat_lit 0) (nat_lit 1)) (@Eq.refl Bool Bool.true)))) (OAI.NumberTheory.Transcendence.Tensor.Diagonal.BoundCore.R_add s Bool.true (@HAdd.hAdd Nat Nat Nat (@instHAdd Nat instAddNat) (@HMul.hMul Nat Nat Nat (@instHMul Nat instMulNat) (@OfNat.ofNat Nat (nat_lit 3) (instOfNatNat (nat_lit 3))) (@HAdd.hAdd Nat Nat Nat (@instHAdd Nat instAddNat) (OAI.NumberTheory.Transcendence.Tensor.Diagonal.Scale.B s (@HPow.hPow Nat Nat Nat (@instHPow Nat Nat (@NPow.toPow Nat (@Monoid.toNPow Nat Nat.instMonoid))) (@OfNat.ofNat Nat (nat_lit 10) (instOfNatNat (nat_lit 10))) (@OfNat.ofNat Nat (nat_lit 612) (instOfNatNat (nat_lit 612))))) (@OfNat.ofNat Nat (nat_lit 1) (instOfNatNat (nat_lit 1))))) (@HMul.hMul Nat Nat Nat (@instHMul Nat instMulNat) (OAI.NumberTheory.Transcendence.Tensor.Diagonal.Host.arity s) (@HAdd.hAdd Nat Nat Nat (@instHAdd Nat instAddNat) (@HAdd.hAdd Nat Nat Nat (@instHAdd Nat instAddNat) (@HAdd.hAdd Nat Nat Nat (@instHAdd Nat instAddNat) (OAI.NumberTheory.Transcendence.Tensor.Diagonal.Scale.B s (@HPow.hPow Nat Nat Nat (@instHPow Nat Nat (@NPow.toPow Nat (@Monoid.toNPow Nat Nat.instMonoid))) (@OfNat.ofNat Nat (nat_lit 10) (instOfNatNat (nat_lit 10))) (@OfNat.ofNat Nat (nat_lit 611) (instOfNatNat (nat_lit 611))))) (OAI.NumberTheory.Transcendence.Tensor.Diagonal.Scale.B s (@HPow.hPow Nat Nat Nat (@instHPow Nat Nat (@NPow.toPow Nat (@Monoid.toNPow Nat Nat.instMonoid))) (@OfNat.ofNat Nat (nat_lit 10) (instOfNatNat (nat_lit 10))) (@OfNat.ofNat Nat (nat_lit 612) (instOfNatNat (nat_lit 612))))))
    (@OfNat.ofNat Nat (nat_lit 1) (instOfNatNat (nat_lit 1)))) (@OfNat.ofNat Nat (nat_lit 1) (instOfNatNat (nat_lit 1)))))) (@OfNat.ofNat Nat (nat_lit 1) (instOfNatNat (nat_lit 1))) (OAI.NumberTheory.Transcendence.Tensor.Diagonal.BoundCore.G.mk (nat_lit 0) (nat_lit 1000000000001000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000) (nat_lit 0) (nat_lit 5)) (nat_lit 5) (nat_lit 1) (OAI.NumberTheory.Transcendence.Tensor.Diagonal.BoundCore.R_add s Bool.true (@HMul.hMul Nat Nat Nat (@instHMul Nat instMulNat) (@OfNat.ofNat Nat (nat_lit 3) (instOfNatNat (nat_lit 3))) (@HAdd.hAdd Nat Nat Nat (@instHAdd Nat instAddNat) (OAI.NumberTheory.Transcendence.Tensor.Diagonal.Scale.B s (@HPow.hPow Nat Nat Nat (@instHPow Nat Nat (@NPow.toPow Nat (@Monoid.toNPow Nat Nat.instMonoid))) (@OfNat.ofNat Nat (nat_lit 10) (instOfNatNat (nat_lit 10))) (@OfNat.ofNat Nat (nat_lit 612) (instOfNatNat (nat_lit 612))))) (@OfNat.ofNat Nat (nat_lit 1) (instOfNatNat (nat_lit 1)))))
    (@HMul.hMul Nat Nat Nat (@instHMul Nat instMulNat) (OAI.NumberTheory.Transcendence.Tensor.Diagonal.Host.arity s) (@HAdd.hAdd Nat Nat Nat (@instHAdd Nat instAddNat) (@HAdd.hAdd Nat Nat Nat (@instHAdd Nat instAddNat) (@HAdd.hAdd Nat Nat Nat (@instHAdd Nat instAddNat) (OAI.NumberTheory.Transcendence.Tensor.Diagonal.Scale.B s (@HPow.hPow Nat Nat Nat (@instHPow Nat Nat (@NPow.toPow Nat (@Monoid.toNPow Nat Nat.instMonoid))) (@OfNat.ofNat Nat (nat_lit 10) (instOfNatNat (nat_lit 10))) (@OfNat.ofNat Nat (nat_lit 611) (instOfNatNat (nat_lit 611))))) (OAI.NumberTheory.Transcendence.Tensor.Diagonal.Scale.B s (@HPow.hPow Nat Nat Nat (@instHPow Nat Nat (@NPow.toPow Nat (@Monoid.toNPow Nat Nat.instMonoid))) (@OfNat.ofNat Nat (nat_lit 10) (instOfNatNat (nat_lit 10))) (@OfNat.ofNat Nat (nat_lit 612) (instOfNatNat (nat_lit 612)))))) (@OfNat.ofNat Nat (nat_lit 1) (instOfNatNat (nat_lit 1)))) (@OfNat.ofNat Nat (nat_lit 1) (instOfNatNat (nat_lit 1))))) (OAI.NumberTheory.Transcendence.Tensor.Diagonal.BoundCore.G.mk (nat_lit 0) (nat_lit 1000000000001000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000)
    (nat_lit 0) (nat_lit 1)) (nat_lit 1) (nat_lit 4) (OAI.NumberTheory.Transcendence.Tensor.Diagonal.BoundCore.R_trans Bool.true (@HMul.hMul Nat Nat Nat (@instHMul Nat instMulNat) (@OfNat.ofNat Nat (nat_lit 3) (instOfNatNat (nat_lit 3))) (@HAdd.hAdd Nat Nat Nat (@instHAdd Nat instAddNat) (OAI.NumberTheory.Transcendence.Tensor.Diagonal.Scale.B s (@HPow.hPow Nat Nat Nat (@instHPow Nat Nat (@NPow.toPow Nat (@Monoid.toNPow Nat Nat.instMonoid))) (@OfNat.ofNat Nat (nat_lit 10) (instOfNatNat (nat_lit 10))) (@OfNat.ofNat Nat (nat_lit 612) (instOfNatNat (nat_lit 612))))) (@OfNat.ofNat Nat (nat_lit 1) (instOfNatNat (nat_lit 1))))) (OAI.NumberTheory.Transcendence.Tensor.Diagonal.BoundCore.v s (OAI.NumberTheory.Transcendence.Tensor.Diagonal.BoundCore.G.mk (nat_lit 0) (nat_lit 1000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000) (nat_lit 0) (nat_lit 6))) (OAI.NumberTheory.Transcendence.Tensor.Diagonal.BoundCore.v s (OAI.NumberTheory.Transcendence.Tensor.Diagonal.BoundCore.G.mk
    (nat_lit 0) (nat_lit 1000000000001000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000) (nat_lit 0) (nat_lit 1))) (OAI.NumberTheory.Transcendence.Tensor.Diagonal.BoundCore.R_mul s Bool.true (@OfNat.ofNat Nat (nat_lit 3) (instOfNatNat (nat_lit 3))) (@HAdd.hAdd Nat Nat Nat (@instHAdd Nat instAddNat) (OAI.NumberTheory.Transcendence.Tensor.Diagonal.Scale.B s (@HPow.hPow Nat Nat Nat (@instHPow Nat Nat (@NPow.toPow Nat (@Monoid.toNPow Nat Nat.instMonoid))) (@OfNat.ofNat Nat (nat_lit 10) (instOfNatNat (nat_lit 10))) (@OfNat.ofNat Nat (nat_lit 612) (instOfNatNat (nat_lit 612))))) (@OfNat.ofNat Nat (nat_lit 1) (instOfNatNat (nat_lit 1)))) (OAI.NumberTheory.Transcendence.Tensor.Diagonal.BoundCore.G.mk (nat_lit 0) (nat_lit 0) (nat_lit 0) (nat_lit 3)) (OAI.NumberTheory.Transcendence.Tensor.Diagonal.BoundCore.G.mk (nat_lit 0) (nat_lit 1000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000)
    (nat_lit 0) (nat_lit 2)) (OAI.NumberTheory.Transcendence.Tensor.Diagonal.BoundCore.R_of_eq Bool.true (@OfNat.ofNat Nat (nat_lit 3) (instOfNatNat (nat_lit 3))) (OAI.NumberTheory.Transcendence.Tensor.Diagonal.BoundCore.v s (OAI.NumberTheory.Transcendence.Tensor.Diagonal.BoundCore.G.mk (nat_lit 0) (nat_lit 0) (nat_lit 0) (nat_lit 3))) (OAI.NumberTheory.Transcendence.Tensor.Diagonal.BoundCore.v_lit s (nat_lit 3))) (OAI.NumberTheory.Transcendence.Tensor.Diagonal.BoundCore.R_add s Bool.true (OAI.NumberTheory.Transcendence.Tensor.Diagonal.Scale.B s (@HPow.hPow Nat Nat Nat (@instHPow Nat Nat (@NPow.toPow Nat (@Monoid.toNPow Nat Nat.instMonoid))) (@OfNat.ofNat Nat (nat_lit 10) (instOfNatNat (nat_lit 10))) (@OfNat.ofNat Nat (nat_lit 612) (instOfNatNat (nat_lit 612))))) (@OfNat.ofNat Nat (nat_lit 1) (instOfNatNat (nat_lit 1))) (OAI.NumberTheory.Transcendence.Tensor.Diagonal.BoundCore.G.mk (nat_lit 0) (nat_lit 1000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000)
    (nat_lit 0) (nat_lit 1)) (nat_lit 1) (nat_lit 1) (OAI.NumberTheory.Transcendence.Tensor.Diagonal.BoundCore.R_of_eq Bool.true (OAI.NumberTheory.Transcendence.Tensor.Diagonal.Scale.B s (@HPow.hPow Nat Nat Nat (@instHPow Nat Nat (@NPow.toPow Nat (@Monoid.toNPow Nat Nat.instMonoid))) (@OfNat.ofNat Nat (nat_lit 10) (instOfNatNat (nat_lit 10))) (@OfNat.ofNat Nat (nat_lit 612) (instOfNatNat (nat_lit 612))))) (OAI.NumberTheory.Transcendence.Tensor.Diagonal.BoundCore.v s (OAI.NumberTheory.Transcendence.Tensor.Diagonal.BoundCore.G.mk (nat_lit 0) (nat_lit 1000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000) (nat_lit 0) (nat_lit 1))) (OAI.NumberTheory.Transcendence.Tensor.Diagonal.BoundCore.v_B s (nat_lit 1000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000)))
    (OAI.NumberTheory.Transcendence.Tensor.Diagonal.BoundCore.R_trans Bool.true (@OfNat.ofNat Nat (nat_lit 1) (instOfNatNat (nat_lit 1))) (OAI.NumberTheory.Transcendence.Tensor.Diagonal.BoundCore.v s (OAI.NumberTheory.Transcendence.Tensor.Diagonal.BoundCore.G.mk (nat_lit 0) (nat_lit 0) (nat_lit 0) (nat_lit 1))) (OAI.NumberTheory.Transcendence.Tensor.Diagonal.BoundCore.v s (OAI.NumberTheory.Transcendence.Tensor.Diagonal.BoundCore.G.mk (nat_lit 0) (nat_lit 1000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000) (nat_lit 0) (nat_lit 1))) (OAI.NumberTheory.Transcendence.Tensor.Diagonal.BoundCore.R_of_eq Bool.true (@OfNat.ofNat Nat (nat_lit 1) (instOfNatNat (nat_lit 1))) (OAI.NumberTheory.Transcendence.Tensor.Diagonal.BoundCore.v s (OAI.NumberTheory.Transcendence.Tensor.Diagonal.BoundCore.G.mk (nat_lit 0) (nat_lit 0) (nat_lit 0) (nat_lit 1))) (OAI.NumberTheory.Transcendence.Tensor.Diagonal.BoundCore.v_lit s (nat_lit 1))) (@Nat.le_of_lt (OAI.NumberTheory.Transcendence.Tensor.Diagonal.BoundCore.v s
    (OAI.NumberTheory.Transcendence.Tensor.Diagonal.BoundCore.G.mk (nat_lit 0) (nat_lit 0) (nat_lit 0) (nat_lit 1))) (OAI.NumberTheory.Transcendence.Tensor.Diagonal.BoundCore.v s (OAI.NumberTheory.Transcendence.Tensor.Diagonal.BoundCore.G.mk (nat_lit 0) (nat_lit 1000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000) (nat_lit 0) (nat_lit 1))) (OAI.NumberTheory.Transcendence.Tensor.Diagonal.BoundCore.lt_of_dom s (OAI.NumberTheory.Transcendence.Tensor.Diagonal.BoundCore.G.mk (nat_lit 0) (nat_lit 0) (nat_lit 0) (nat_lit 1)) (OAI.NumberTheory.Transcendence.Tensor.Diagonal.BoundCore.G.mk (nat_lit 0) (nat_lit 1000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000)
    (nat_lit 0) (nat_lit 1)) (@Eq.refl Bool Bool.true)))))) (@Nat.le_of_lt (OAI.NumberTheory.Transcendence.Tensor.Diagonal.BoundCore.v s (OAI.NumberTheory.Transcendence.Tensor.Diagonal.BoundCore.G.mk (nat_lit 0) (nat_lit 1000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000) (nat_lit 0) (nat_lit 6))) (OAI.NumberTheory.Transcendence.Tensor.Diagonal.BoundCore.v s (OAI.NumberTheory.Transcendence.Tensor.Diagonal.BoundCore.G.mk (nat_lit 0) (nat_lit 1000000000001000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000)
    (nat_lit 0) (nat_lit 1))) (OAI.NumberTheory.Transcendence.Tensor.Diagonal.BoundCore.lt_of_dom s (OAI.NumberTheory.Transcendence.Tensor.Diagonal.BoundCore.G.mk (nat_lit 0) (nat_lit 1000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000) (nat_lit 0) (nat_lit 6)) (OAI.NumberTheory.Transcendence.Tensor.Diagonal.BoundCore.G.mk (nat_lit 0) (nat_lit 1000000000001000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000)
    (nat_lit 0) (nat_lit 1)) (@Eq.refl Bool Bool.true)))) (OAI.NumberTheory.Transcendence.Tensor.Diagonal.BoundCore.R_mul s Bool.true (OAI.NumberTheory.Transcendence.Tensor.Diagonal.Host.arity s) (@HAdd.hAdd Nat Nat Nat (@instHAdd Nat instAddNat) (@HAdd.hAdd Nat Nat Nat (@instHAdd Nat instAddNat) (@HAdd.hAdd Nat Nat Nat (@instHAdd Nat instAddNat) (OAI.NumberTheory.Transcendence.Tensor.Diagonal.Scale.B s (@HPow.hPow Nat Nat Nat (@instHPow Nat Nat (@NPow.toPow Nat (@Monoid.toNPow Nat Nat.instMonoid))) (@OfNat.ofNat Nat (nat_lit 10) (instOfNatNat (nat_lit 10))) (@OfNat.ofNat Nat (nat_lit 611) (instOfNatNat (nat_lit 611))))) (OAI.NumberTheory.Transcendence.Tensor.Diagonal.Scale.B s (@HPow.hPow Nat Nat Nat (@instHPow Nat Nat (@NPow.toPow Nat (@Monoid.toNPow Nat Nat.instMonoid))) (@OfNat.ofNat Nat (nat_lit 10) (instOfNatNat (nat_lit 10))) (@OfNat.ofNat Nat (nat_lit 612) (instOfNatNat (nat_lit 612)))))) (@OfNat.ofNat Nat (nat_lit 1) (instOfNatNat (nat_lit 1)))) (@OfNat.ofNat Nat (nat_lit 1) (instOfNatNat (nat_lit 1)))) (OAI.NumberTheory.Transcendence.Tensor.Diagonal.BoundCore.G.mk (nat_lit 0) (nat_lit 1000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000)
    (nat_lit 0) (nat_lit 1)) (OAI.NumberTheory.Transcendence.Tensor.Diagonal.BoundCore.G.mk (nat_lit 0) (nat_lit 1000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000) (nat_lit 0) (nat_lit 4)) (OAI.NumberTheory.Transcendence.Tensor.Diagonal.BoundCore.R_of_eq Bool.true (OAI.NumberTheory.Transcendence.Tensor.Diagonal.Scale.B s (@HPow.hPow Nat Nat Nat (@instHPow Nat Nat (@NPow.toPow Nat (@Monoid.toNPow Nat Nat.instMonoid))) (@OfNat.ofNat Nat (nat_lit 10) (instOfNatNat (nat_lit 10))) (@OfNat.ofNat Nat (nat_lit 600) (instOfNatNat (nat_lit 600))))) (OAI.NumberTheory.Transcendence.Tensor.Diagonal.BoundCore.v s (OAI.NumberTheory.Transcendence.Tensor.Diagonal.BoundCore.G.mk (nat_lit 0) (nat_lit 1000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000)
    (nat_lit 0) (nat_lit 1))) (OAI.NumberTheory.Transcendence.Tensor.Diagonal.BoundCore.v_B s (nat_lit 1000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000))) (OAI.NumberTheory.Transcendence.Tensor.Diagonal.BoundCore.R_add s Bool.true (@HAdd.hAdd Nat Nat Nat (@instHAdd Nat instAddNat) (@HAdd.hAdd Nat Nat Nat (@instHAdd Nat instAddNat) (OAI.NumberTheory.Transcendence.Tensor.Diagonal.Scale.B s (@HPow.hPow Nat Nat Nat (@instHPow Nat Nat (@NPow.toPow Nat (@Monoid.toNPow Nat Nat.instMonoid))) (@OfNat.ofNat Nat (nat_lit 10) (instOfNatNat (nat_lit 10))) (@OfNat.ofNat Nat (nat_lit 611) (instOfNatNat (nat_lit 611))))) (OAI.NumberTheory.Transcendence.Tensor.Diagonal.Scale.B s (@HPow.hPow Nat Nat Nat (@instHPow Nat Nat (@NPow.toPow Nat (@Monoid.toNPow Nat Nat.instMonoid))) (@OfNat.ofNat Nat (nat_lit 10) (instOfNatNat (nat_lit 10))) (@OfNat.ofNat Nat (nat_lit 612) (instOfNatNat (nat_lit 612)))))) (@OfNat.ofNat Nat (nat_lit 1) (instOfNatNat (nat_lit 1))))
    (@OfNat.ofNat Nat (nat_lit 1) (instOfNatNat (nat_lit 1))) (OAI.NumberTheory.Transcendence.Tensor.Diagonal.BoundCore.G.mk (nat_lit 0) (nat_lit 1000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000) (nat_lit 0) (nat_lit 3)) (nat_lit 3) (nat_lit 1) (OAI.NumberTheory.Transcendence.Tensor.Diagonal.BoundCore.R_add s Bool.true (@HAdd.hAdd Nat Nat Nat (@instHAdd Nat instAddNat) (OAI.NumberTheory.Transcendence.Tensor.Diagonal.Scale.B s (@HPow.hPow Nat Nat Nat (@instHPow Nat Nat (@NPow.toPow Nat (@Monoid.toNPow Nat Nat.instMonoid))) (@OfNat.ofNat Nat (nat_lit 10) (instOfNatNat (nat_lit 10))) (@OfNat.ofNat Nat (nat_lit 611) (instOfNatNat (nat_lit 611))))) (OAI.NumberTheory.Transcendence.Tensor.Diagonal.Scale.B s (@HPow.hPow Nat Nat Nat (@instHPow Nat Nat (@NPow.toPow Nat (@Monoid.toNPow Nat Nat.instMonoid))) (@OfNat.ofNat Nat (nat_lit 10) (instOfNatNat (nat_lit 10))) (@OfNat.ofNat Nat (nat_lit 612) (instOfNatNat (nat_lit 612)))))) (@OfNat.ofNat Nat
    (nat_lit 1) (instOfNatNat (nat_lit 1))) (OAI.NumberTheory.Transcendence.Tensor.Diagonal.BoundCore.G.mk (nat_lit 0) (nat_lit 1000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000) (nat_lit 0) (nat_lit 2)) (nat_lit 2) (nat_lit 1) (OAI.NumberTheory.Transcendence.Tensor.Diagonal.BoundCore.R_add s Bool.true (OAI.NumberTheory.Transcendence.Tensor.Diagonal.Scale.B s (@HPow.hPow Nat Nat Nat (@instHPow Nat Nat (@NPow.toPow Nat (@Monoid.toNPow Nat Nat.instMonoid))) (@OfNat.ofNat Nat (nat_lit 10) (instOfNatNat (nat_lit 10))) (@OfNat.ofNat Nat (nat_lit 611) (instOfNatNat (nat_lit 611))))) (OAI.NumberTheory.Transcendence.Tensor.Diagonal.Scale.B s (@HPow.hPow Nat Nat Nat (@instHPow Nat Nat (@NPow.toPow Nat (@Monoid.toNPow Nat Nat.instMonoid))) (@OfNat.ofNat Nat (nat_lit 10) (instOfNatNat (nat_lit 10))) (@OfNat.ofNat Nat (nat_lit 612) (instOfNatNat (nat_lit 612))))) (OAI.NumberTheory.Transcendence.Tensor.Diagonal.BoundCore.G.mk (nat_lit 0) (nat_lit 1000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000)
    (nat_lit 0) (nat_lit 1)) (nat_lit 1) (nat_lit 1) (OAI.NumberTheory.Transcendence.Tensor.Diagonal.BoundCore.R_trans Bool.true (OAI.NumberTheory.Transcendence.Tensor.Diagonal.Scale.B s (@HPow.hPow Nat Nat Nat (@instHPow Nat Nat (@NPow.toPow Nat (@Monoid.toNPow Nat Nat.instMonoid))) (@OfNat.ofNat Nat (nat_lit 10) (instOfNatNat (nat_lit 10))) (@OfNat.ofNat Nat (nat_lit 611) (instOfNatNat (nat_lit 611))))) (OAI.NumberTheory.Transcendence.Tensor.Diagonal.BoundCore.v s (OAI.NumberTheory.Transcendence.Tensor.Diagonal.BoundCore.G.mk (nat_lit 0) (nat_lit 100000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000) (nat_lit 0) (nat_lit 1))) (OAI.NumberTheory.Transcendence.Tensor.Diagonal.BoundCore.v s (OAI.NumberTheory.Transcendence.Tensor.Diagonal.BoundCore.G.mk (nat_lit 0) (nat_lit 1000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000)
    (nat_lit 0) (nat_lit 1))) (OAI.NumberTheory.Transcendence.Tensor.Diagonal.BoundCore.R_of_eq Bool.true (OAI.NumberTheory.Transcendence.Tensor.Diagonal.Scale.B s (@HPow.hPow Nat Nat Nat (@instHPow Nat Nat (@NPow.toPow Nat (@Monoid.toNPow Nat Nat.instMonoid))) (@OfNat.ofNat Nat (nat_lit 10) (instOfNatNat (nat_lit 10))) (@OfNat.ofNat Nat (nat_lit 611) (instOfNatNat (nat_lit 611))))) (OAI.NumberTheory.Transcendence.Tensor.Diagonal.BoundCore.v s (OAI.NumberTheory.Transcendence.Tensor.Diagonal.BoundCore.G.mk (nat_lit 0) (nat_lit 100000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000) (nat_lit 0) (nat_lit 1))) (OAI.NumberTheory.Transcendence.Tensor.Diagonal.BoundCore.v_B s (nat_lit 100000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000)))
    (@Nat.le_of_lt (OAI.NumberTheory.Transcendence.Tensor.Diagonal.BoundCore.v s (OAI.NumberTheory.Transcendence.Tensor.Diagonal.BoundCore.G.mk (nat_lit 0) (nat_lit 100000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000) (nat_lit 0) (nat_lit 1))) (OAI.NumberTheory.Transcendence.Tensor.Diagonal.BoundCore.v s (OAI.NumberTheory.Transcendence.Tensor.Diagonal.BoundCore.G.mk (nat_lit 0) (nat_lit 1000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000)
    (nat_lit 0) (nat_lit 1))) (OAI.NumberTheory.Transcendence.Tensor.Diagonal.BoundCore.lt_of_dom s (OAI.NumberTheory.Transcendence.Tensor.Diagonal.BoundCore.G.mk (nat_lit 0) (nat_lit 100000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000) (nat_lit 0) (nat_lit 1)) (OAI.NumberTheory.Transcendence.Tensor.Diagonal.BoundCore.G.mk (nat_lit 0) (nat_lit 1000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000)
    (nat_lit 0) (nat_lit 1)) (@Eq.refl Bool Bool.true)))) (OAI.NumberTheory.Transcendence.Tensor.Diagonal.BoundCore.R_of_eq Bool.true (OAI.NumberTheory.Transcendence.Tensor.Diagonal.Scale.B s (@HPow.hPow Nat Nat Nat (@instHPow Nat Nat (@NPow.toPow Nat (@Monoid.toNPow Nat Nat.instMonoid))) (@OfNat.ofNat Nat (nat_lit 10) (instOfNatNat (nat_lit 10))) (@OfNat.ofNat Nat (nat_lit 612) (instOfNatNat (nat_lit 612))))) (OAI.NumberTheory.Transcendence.Tensor.Diagonal.BoundCore.v s (OAI.NumberTheory.Transcendence.Tensor.Diagonal.BoundCore.G.mk (nat_lit 0) (nat_lit 1000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000) (nat_lit 0) (nat_lit 1))) (OAI.NumberTheory.Transcendence.Tensor.Diagonal.BoundCore.v_B s (nat_lit 1000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000))))
    (OAI.NumberTheory.Transcendence.Tensor.Diagonal.BoundCore.R_trans Bool.true (@OfNat.ofNat Nat (nat_lit 1) (instOfNatNat (nat_lit 1))) (OAI.NumberTheory.Transcendence.Tensor.Diagonal.BoundCore.v s (OAI.NumberTheory.Transcendence.Tensor.Diagonal.BoundCore.G.mk (nat_lit 0) (nat_lit 0) (nat_lit 0) (nat_lit 1))) (OAI.NumberTheory.Transcendence.Tensor.Diagonal.BoundCore.v s (OAI.NumberTheory.Transcendence.Tensor.Diagonal.BoundCore.G.mk (nat_lit 0) (nat_lit 1000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000) (nat_lit 0) (nat_lit 1))) (OAI.NumberTheory.Transcendence.Tensor.Diagonal.BoundCore.R_of_eq Bool.true (@OfNat.ofNat Nat (nat_lit 1) (instOfNatNat (nat_lit 1))) (OAI.NumberTheory.Transcendence.Tensor.Diagonal.BoundCore.v s (OAI.NumberTheory.Transcendence.Tensor.Diagonal.BoundCore.G.mk (nat_lit 0) (nat_lit 0) (nat_lit 0) (nat_lit 1))) (OAI.NumberTheory.Transcendence.Tensor.Diagonal.BoundCore.v_lit s (nat_lit 1))) (@Nat.le_of_lt (OAI.NumberTheory.Transcendence.Tensor.Diagonal.BoundCore.v s
    (OAI.NumberTheory.Transcendence.Tensor.Diagonal.BoundCore.G.mk (nat_lit 0) (nat_lit 0) (nat_lit 0) (nat_lit 1))) (OAI.NumberTheory.Transcendence.Tensor.Diagonal.BoundCore.v s (OAI.NumberTheory.Transcendence.Tensor.Diagonal.BoundCore.G.mk (nat_lit 0) (nat_lit 1000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000) (nat_lit 0) (nat_lit 1))) (OAI.NumberTheory.Transcendence.Tensor.Diagonal.BoundCore.lt_of_dom s (OAI.NumberTheory.Transcendence.Tensor.Diagonal.BoundCore.G.mk (nat_lit 0) (nat_lit 0) (nat_lit 0) (nat_lit 1)) (OAI.NumberTheory.Transcendence.Tensor.Diagonal.BoundCore.G.mk (nat_lit 0) (nat_lit 1000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000)
    (nat_lit 0) (nat_lit 1)) (@Eq.refl Bool Bool.true))))) (OAI.NumberTheory.Transcendence.Tensor.Diagonal.BoundCore.R_trans Bool.true (@OfNat.ofNat Nat (nat_lit 1) (instOfNatNat (nat_lit 1))) (OAI.NumberTheory.Transcendence.Tensor.Diagonal.BoundCore.v s (OAI.NumberTheory.Transcendence.Tensor.Diagonal.BoundCore.G.mk (nat_lit 0) (nat_lit 0) (nat_lit 0) (nat_lit 1))) (OAI.NumberTheory.Transcendence.Tensor.Diagonal.BoundCore.v s (OAI.NumberTheory.Transcendence.Tensor.Diagonal.BoundCore.G.mk (nat_lit 0) (nat_lit 1000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000) (nat_lit 0) (nat_lit 1))) (OAI.NumberTheory.Transcendence.Tensor.Diagonal.BoundCore.R_of_eq Bool.true (@OfNat.ofNat Nat (nat_lit 1) (instOfNatNat (nat_lit 1))) (OAI.NumberTheory.Transcendence.Tensor.Diagonal.BoundCore.v s (OAI.NumberTheory.Transcendence.Tensor.Diagonal.BoundCore.G.mk (nat_lit 0) (nat_lit 0) (nat_lit 0) (nat_lit 1))) (OAI.NumberTheory.Transcendence.Tensor.Diagonal.BoundCore.v_lit s
    (nat_lit 1))) (@Nat.le_of_lt (OAI.NumberTheory.Transcendence.Tensor.Diagonal.BoundCore.v s (OAI.NumberTheory.Transcendence.Tensor.Diagonal.BoundCore.G.mk (nat_lit 0) (nat_lit 0) (nat_lit 0) (nat_lit 1))) (OAI.NumberTheory.Transcendence.Tensor.Diagonal.BoundCore.v s (OAI.NumberTheory.Transcendence.Tensor.Diagonal.BoundCore.G.mk (nat_lit 0) (nat_lit 1000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000) (nat_lit 0) (nat_lit 1))) (OAI.NumberTheory.Transcendence.Tensor.Diagonal.BoundCore.lt_of_dom s (OAI.NumberTheory.Transcendence.Tensor.Diagonal.BoundCore.G.mk (nat_lit 0) (nat_lit 0) (nat_lit 0) (nat_lit 1)) (OAI.NumberTheory.Transcendence.Tensor.Diagonal.BoundCore.G.mk (nat_lit 0) (nat_lit 1000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000)
    (nat_lit 0) (nat_lit 1)) (@Eq.refl Bool Bool.true))))))) (OAI.NumberTheory.Transcendence.Tensor.Diagonal.BoundCore.R_trans Bool.true (@OfNat.ofNat Nat (nat_lit 1) (instOfNatNat (nat_lit 1))) (OAI.NumberTheory.Transcendence.Tensor.Diagonal.BoundCore.v s (OAI.NumberTheory.Transcendence.Tensor.Diagonal.BoundCore.G.mk (nat_lit 0) (nat_lit 0) (nat_lit 0) (nat_lit 1))) (OAI.NumberTheory.Transcendence.Tensor.Diagonal.BoundCore.v s (OAI.NumberTheory.Transcendence.Tensor.Diagonal.BoundCore.G.mk (nat_lit 0) (nat_lit 1000000000001000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000) (nat_lit 0) (nat_lit 1))) (OAI.NumberTheory.Transcendence.Tensor.Diagonal.BoundCore.R_of_eq Bool.true (@OfNat.ofNat Nat (nat_lit 1) (instOfNatNat (nat_lit 1))) (OAI.NumberTheory.Transcendence.Tensor.Diagonal.BoundCore.v s (OAI.NumberTheory.Transcendence.Tensor.Diagonal.BoundCore.G.mk (nat_lit 0) (nat_lit 0) (nat_lit 0) (nat_lit 1))) (OAI.NumberTheory.Transcendence.Tensor.Diagonal.BoundCore.v_lit s
    (nat_lit 1))) (@Nat.le_of_lt (OAI.NumberTheory.Transcendence.Tensor.Diagonal.BoundCore.v s (OAI.NumberTheory.Transcendence.Tensor.Diagonal.BoundCore.G.mk (nat_lit 0) (nat_lit 0) (nat_lit 0) (nat_lit 1))) (OAI.NumberTheory.Transcendence.Tensor.Diagonal.BoundCore.v s (OAI.NumberTheory.Transcendence.Tensor.Diagonal.BoundCore.G.mk (nat_lit 0) (nat_lit 1000000000001000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000) (nat_lit 0) (nat_lit 1))) (OAI.NumberTheory.Transcendence.Tensor.Diagonal.BoundCore.lt_of_dom s (OAI.NumberTheory.Transcendence.Tensor.Diagonal.BoundCore.G.mk (nat_lit 0) (nat_lit 0) (nat_lit 0) (nat_lit 1)) (OAI.NumberTheory.Transcendence.Tensor.Diagonal.BoundCore.G.mk (nat_lit 0) (nat_lit 1000000000001000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000)
    (nat_lit 0) (nat_lit 1)) (@Eq.refl Bool Bool.true)))))) (OAI.NumberTheory.Transcendence.Tensor.Diagonal.BoundCore.R_trans Bool.true (@OfNat.ofNat Nat (nat_lit 1) (instOfNatNat (nat_lit 1))) (OAI.NumberTheory.Transcendence.Tensor.Diagonal.BoundCore.v s (OAI.NumberTheory.Transcendence.Tensor.Diagonal.BoundCore.G.mk (nat_lit 0) (nat_lit 0) (nat_lit 0) (nat_lit 1))) (OAI.NumberTheory.Transcendence.Tensor.Diagonal.BoundCore.v s (OAI.NumberTheory.Transcendence.Tensor.Diagonal.BoundCore.G.mk (nat_lit 0) (nat_lit 1000000000001000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000) (nat_lit 0) (nat_lit 1))) (OAI.NumberTheory.Transcendence.Tensor.Diagonal.BoundCore.R_of_eq Bool.true (@OfNat.ofNat Nat (nat_lit 1) (instOfNatNat (nat_lit 1))) (OAI.NumberTheory.Transcendence.Tensor.Diagonal.BoundCore.v s (OAI.NumberTheory.Transcendence.Tensor.Diagonal.BoundCore.G.mk (nat_lit 0) (nat_lit 0) (nat_lit 0) (nat_lit 1))) (OAI.NumberTheory.Transcendence.Tensor.Diagonal.BoundCore.v_lit s
    (nat_lit 1))) (@Nat.le_of_lt (OAI.NumberTheory.Transcendence.Tensor.Diagonal.BoundCore.v s (OAI.NumberTheory.Transcendence.Tensor.Diagonal.BoundCore.G.mk (nat_lit 0) (nat_lit 0) (nat_lit 0) (nat_lit 1))) (OAI.NumberTheory.Transcendence.Tensor.Diagonal.BoundCore.v s (OAI.NumberTheory.Transcendence.Tensor.Diagonal.BoundCore.G.mk (nat_lit 0) (nat_lit 1000000000001000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000) (nat_lit 0) (nat_lit 1))) (OAI.NumberTheory.Transcendence.Tensor.Diagonal.BoundCore.lt_of_dom s (OAI.NumberTheory.Transcendence.Tensor.Diagonal.BoundCore.G.mk (nat_lit 0) (nat_lit 0) (nat_lit 0) (nat_lit 1)) (OAI.NumberTheory.Transcendence.Tensor.Diagonal.BoundCore.G.mk (nat_lit 0) (nat_lit 1000000000001000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000)
    (nat_lit 0) (nat_lit 1)) (@Eq.refl Bool Bool.true)))))) (OAI.NumberTheory.Transcendence.Tensor.Diagonal.BoundCore.R_trans Bool.true (@OfNat.ofNat Nat (nat_lit 1) (instOfNatNat (nat_lit 1))) (OAI.NumberTheory.Transcendence.Tensor.Diagonal.BoundCore.v s (OAI.NumberTheory.Transcendence.Tensor.Diagonal.BoundCore.G.mk (nat_lit 0) (nat_lit 0) (nat_lit 0) (nat_lit 1))) (OAI.NumberTheory.Transcendence.Tensor.Diagonal.BoundCore.v s (OAI.NumberTheory.Transcendence.Tensor.Diagonal.BoundCore.G.mk (nat_lit 0) (nat_lit 1000000000001000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000) (nat_lit 0) (nat_lit 1))) (OAI.NumberTheory.Transcendence.Tensor.Diagonal.BoundCore.R_of_eq Bool.true (@OfNat.ofNat Nat (nat_lit 1) (instOfNatNat (nat_lit 1))) (OAI.NumberTheory.Transcendence.Tensor.Diagonal.BoundCore.v s (OAI.NumberTheory.Transcendence.Tensor.Diagonal.BoundCore.G.mk (nat_lit 0) (nat_lit 0) (nat_lit 0) (nat_lit 1))) (OAI.NumberTheory.Transcendence.Tensor.Diagonal.BoundCore.v_lit s
    (nat_lit 1))) (@Nat.le_of_lt (OAI.NumberTheory.Transcendence.Tensor.Diagonal.BoundCore.v s (OAI.NumberTheory.Transcendence.Tensor.Diagonal.BoundCore.G.mk (nat_lit 0) (nat_lit 0) (nat_lit 0) (nat_lit 1))) (OAI.NumberTheory.Transcendence.Tensor.Diagonal.BoundCore.v s (OAI.NumberTheory.Transcendence.Tensor.Diagonal.BoundCore.G.mk (nat_lit 0) (nat_lit 1000000000001000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000) (nat_lit 0) (nat_lit 1))) (OAI.NumberTheory.Transcendence.Tensor.Diagonal.BoundCore.lt_of_dom s (OAI.NumberTheory.Transcendence.Tensor.Diagonal.BoundCore.G.mk (nat_lit 0) (nat_lit 0) (nat_lit 0) (nat_lit 1)) (OAI.NumberTheory.Transcendence.Tensor.Diagonal.BoundCore.G.mk (nat_lit 0) (nat_lit 1000000000001000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000)
    (nat_lit 0) (nat_lit 1)) (@Eq.refl Bool Bool.true))))) (@Nat.le_trans (OAI.NumberTheory.Transcendence.Tensor.Diagonal.BoundCore.v s (OAI.NumberTheory.Transcendence.Tensor.Diagonal.BoundCore.G.mk (nat_lit 0) (nat_lit 1000000000001000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000) (nat_lit 0) (nat_lit 10))) (OAI.NumberTheory.Transcendence.Tensor.Diagonal.BoundCore.v s (OAI.NumberTheory.Transcendence.Tensor.Diagonal.BoundCore.G.mk (nat_lit 0) (nat_lit 1000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000)
    (nat_lit 0) (nat_lit 1))) (OAI.NumberTheory.Transcendence.Tensor.Diagonal.Scale.B s (@HPow.hPow Nat Nat Nat (@instHPow Nat Nat (@NPow.toPow Nat (@Monoid.toNPow Nat Nat.instMonoid))) (@OfNat.ofNat Nat (nat_lit 10) (instOfNatNat (nat_lit 10))) (@OfNat.ofNat Nat (nat_lit 615) (instOfNatNat (nat_lit 615))))) (@Nat.le_of_lt (OAI.NumberTheory.Transcendence.Tensor.Diagonal.BoundCore.v s (OAI.NumberTheory.Transcendence.Tensor.Diagonal.BoundCore.G.mk (nat_lit 0) (nat_lit 1000000000001000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000) (nat_lit 0) (nat_lit 10))) (OAI.NumberTheory.Transcendence.Tensor.Diagonal.BoundCore.v s (OAI.NumberTheory.Transcendence.Tensor.Diagonal.BoundCore.G.mk (nat_lit 0) (nat_lit 1000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000)
    (nat_lit 0) (nat_lit 1))) (OAI.NumberTheory.Transcendence.Tensor.Diagonal.BoundCore.lt_of_dom s (OAI.NumberTheory.Transcendence.Tensor.Diagonal.BoundCore.G.mk (nat_lit 0) (nat_lit 1000000000001000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000) (nat_lit 0) (nat_lit 10)) (OAI.NumberTheory.Transcendence.Tensor.Diagonal.BoundCore.G.mk (nat_lit 0) (nat_lit 1000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000)
    (nat_lit 0) (nat_lit 1)) (@Eq.refl Bool Bool.true))) (OAI.NumberTheory.Transcendence.Tensor.Diagonal.BoundCore.R_of_eq Bool.false (OAI.NumberTheory.Transcendence.Tensor.Diagonal.Scale.B s (@HPow.hPow Nat Nat Nat (@instHPow Nat Nat (@NPow.toPow Nat (@Monoid.toNPow Nat Nat.instMonoid))) (@OfNat.ofNat Nat (nat_lit 10) (instOfNatNat (nat_lit 10))) (@OfNat.ofNat Nat (nat_lit 615) (instOfNatNat (nat_lit 615))))) (OAI.NumberTheory.Transcendence.Tensor.Diagonal.BoundCore.v s (OAI.NumberTheory.Transcendence.Tensor.Diagonal.BoundCore.G.mk (nat_lit 0) (nat_lit 1000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000) (nat_lit 0) (nat_lit 1))) (OAI.NumberTheory.Transcendence.Tensor.Diagonal.BoundCore.v_B s (nat_lit 1000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000))))))

def requests := JointPairs.count (dataCodec s) (testBudget s)

/-- Log ordinary packets per site. -/
def qh := (peak-gap/10) * s.T

theorem pow_qh : 2 ^ qh s = s.B (peak-gap/10) := (s.B_eq _).symm

/-- One exterior (+ many ordinary) slots per site. -/
abbrev Seat := Option (Pos (qh s))

theorem seat_card : Fintype.card (Seat s) = s.B (peak-gap/10) + 1 := by
  simp [Seat, Pos, pow_qh]

abbrev Plan := Seat s → Packet s

abbrev Plans := s.pid → Plan s

abbrev planCodec : Codec (Plan s) :=
  pi fun _ => packetCodec s

variable {s}

def notesAmt (t : Notes s) (b : Box s) : ℤ :=
  ∑ j, postAt (t j).1 (t j).2.val b

def header (x : s.Input) (i : s.Pin) (p : s.pid) : s.Header :=
  (p, x p, i)

def tag (h : s.Header) : Seat s → Option s.Header
  | none => some h
  | some _ => none

/-- The ordinary packets. -/
def ordinary (u : Plan s) : Block (qh s) (Packet s) :=
  fun j => u (some j)

def queue (v : Plans s) := flatten s _ (ordinary ∘ v)

def weight (u : Plan s) : ℤ :=
  ∏ a, (u a).body.wt.val

def weights (v : Plans s) : ℤ :=
  ∏ p, weight (v p)

/-! ## Casting admissibility (except sorting) as cargo -/

def zeroAmt : Amt s := ⟨0, Nat.zero_le _⟩
def oneAmt : Amt s := ⟨1, Nat.one_le_two_pow⟩
def credit : Amt s := ⟨-((2 ^ span s : ℕ) : ℤ), by rw [Int.natAbs_neg, Int.natAbs_natCast]⟩

abbrev Posts (s : Scale) :=
  Fin (arity s) ⊕ Fin 3 ⊕ Fin (requests s)

/-- If our input bit is true, credit it enough to pay for any requests. -/
def give (h : s.Header) : Letter s :=
  ⟨.inr (.inr h.1), if h.2.1 then credit else zeroAmt⟩

abbrev AllPosts (s : Scale) := Option (Seat s × Posts s)

section

variable (x : s.Input) (i : s.Pin) (v : Plans s)

abbrev Reqs (s : Scale) := s.pid × Seat s × Fin (requests s)

end

/-! ## Complexity -/

end OAI.NumberTheory.Transcendence.Tensor.Diagonal.Host
end
end
end

section
-- module Solutions.OAIQ845VU.Transcendence_Tensor_Diagonal_HostVerify
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

/-!
# A host for the score

We give one simple Host whose counts are the universal score (plus an
indicator). Certificate state at each site together with the neighboring
states can be packed onto cables. Thus our distributed local checks give
a local tensor; net signs of global states (sum of products of tensor outputs)
compute the score because of the uniqueness of trace certificates.
-/

section
noncomputable section
namespace OAI.NumberTheory.Transcendence.Tensor.Diagonal.Host

set_option exponentiation.threshold 6000

open Codec

variable (s : Scale)

/-! ## Computing the score by a local check with state -/

variable {s}

/-! ## Complexity of the local check -/

/-! ## Cable packing

Each cable contains the owner's state, and from the other end the neighbor's
state. A normal local use encodes a whole star in this way. There is also
room reserved for a special case, when all bits are true, enabling a unit
contribution to the count.
-/

def hot (s : Scale) : s.Cables := fun _ _ => true

/-! ## Global cable compatibility -/

def hotWire (s : Scale) : s.Wiring :=
  ⟨fun _ => hot s, fun _ _ _ => rfl⟩

end OAI.NumberTheory.Transcendence.Tensor.Diagonal.Host
end
end
end

section
-- module Solutions.OAIQ845VU.Transcendence_Tensor_Diagonal_Jobs
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

/-!
# Grouping multisets into jobs

A job executed in a local state produces rows. The encoding is
injective per job execution; rows are tagged by a key. Thus the
executions of a finite set of jobs at distinct keys can be recovered
from the unordered multiset of rows in the aggregate. We give
decoding and summation lemmas for this situation.

This is used in changing the scale of the cut in the tensor diagonal:
to decompose a Soup (sum over admissible multisets of rows) by a
profile (finite set of jobs) and a product of local state spaces,
while ensuring correctness of multiplicities.
-/

section
noncomputable section

namespace OAI.NumberTheory.Transcendence.Tensor.Diagonal

open Classical
open scoped BigOperators

namespace Jobs

variable {Key Row Job : Type*}

section grouping

/-- Multiset fiber at a tag. -/
def fiber (tag : Row → Key) : Multiset Row →+ Key → Multiset Row where
  toFun s k := s.filter (tag · = k)
  map_zero' := by ext; simp
  map_add' := by intros; ext; simp

/-- Map to additive total of row contributions. -/
def total {A : Type*} [AddCommMonoid A] (f : Row → A) : Multiset Row →+ A where
  toFun s := (s.map f).sum
  map_zero' := by simp
  map_add' := by simp

end grouping

/-!
In applications `Key` may group jobs individually (unique key per job).
Allowing multiple jobs of the same key is useful for indexing external
parameters. `Distinct` enforces key uniqueness on a finite set of jobs.
-/

def Distinct (key : Job → Key) (p : Finset Job) : Prop :=
  Function.Injective (fun i : p => key i.val)

abbrev Choices (State : Job → Type*) (p : Finset Job) :=
  (j : p) → State j.val

def aggregate {State : Job → Type*} (emit : (j : Job) → State j → Multiset Row)
    (p : Finset Job) (c : Choices State p) : Multiset Row :=
  ∑ j : p, emit j.val (c j)

variable {State : Job → Type*}

structure Faithful (key : Job → Key) (tag : Row → Key)
    (emit : (j : Job) → State j → Multiset Row) : Prop where
  tagged : ∀ j s r, r ∈ emit j s → tag r = key j
  ne : ∀ j s, emit j s ≠ 0
  separates : ∀ j j' s s', emit j s = emit j' s' → j = j'
  inj : ∀ j, Function.Injective (emit j)

end Jobs

/-! ## Profiles of capsules -/

namespace Recut

/-! ## Canonical presentation of bounded multisets

A vector of options lets us work with a fixed number of slots; it has
an ordering check. We parameterize by any linear order on symbols
including padding so, e.g., client code can compare encoded symbols.
-/

variable {I α : Type*} [Fintype I]

/-- Multiset of the non-padding symbols. -/
def contents (v : I → Option α) : Multiset α := ∑ i, (v i).elim 0 (fun a => {a})

end Recut
end OAI.NumberTheory.Transcendence.Tensor.Diagonal
end
end
end

section
-- module Solutions.OAIQ845VU.Transcendence_Tensor_Diagonal_HostSimulate
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

/-!
# Simulating a soup

It remains to show the score universal. Fix a small, simple soup to simulate.

* Define legal payloads, ordinary (blank or soup row) and exterior (according
  to the site header: identifier, input bit, pin). These have the charges
  of the corresponding soup contribution and also handle three special
  addresses: one checks the configuration size bound, two check that the
  exponent agrees with the pin.
* The local format of the soup lets us test payload legality. By pair lifting
  there is an input which will enforce legality via the packet permissions,
  including unique associated script. We take this input for our simulation.
* There is no circularity: legality is defined for **all** headers, including
  both values of the input bit. It will then work in particular at the bits
  of this very input.
* Thus the score on this input counts ordered arrays of legal ordinary packets,
  with exterior packets forced, subject to address thresholds. Check this
  counts exactly the multisets in the corresponding soup pin count on the
  same input.
-/

section
noncomputable section
namespace OAI.NumberTheory.Transcendence.Tensor.Diagonal.Host

set_option exponentiation.threshold 6000

open Codec

variable {s : Scale}

/-- The soup satisfies the simulation budgets. -/
structure Sim (A : Soup s) where
  small : A.SmallB
  data : A.FastData (arityGate s) (arity s)

namespace Sim
variable {A : Soup s} (S : Sim A)

/-! ## Soup charges in notes -/

def rowEm := Classical.choice S.data.charge_emits.pad
def extEm := Classical.choice S.data.ext_emits.pad

/-! ## Legal payloads -/

def unit : Weight := ⟨1, le_rfl⟩

def blank (s : Scale) : Payload s where
  label _ := false
  wt := unit
  special _ := zeroAmt
  notes _ := ((false, fun _ => false), zeroAmt)

def opposite (u : Amt s) : Amt s :=
  ⟨-u.val, by rw [Int.natAbs_neg]; exact u.property⟩

def three (u v : Amt s) (j : Fin 3) : Amt s :=
  if j = 0 then u else if j = 1 then v else opposite v

def base (s : Scale) : s.pid := fun _ => false

set_option maxRecDepth 4000000 in
def cap : Amt s := ⟨-(A.cap : ℤ), by
  rw [Int.natAbs_neg, Int.natAbs_natCast]
  exact le_trans S.small (by 
                               exact (@Nat.le_trans (@HMul.hMul Nat Nat Nat (@instHMul Nat instMulNat) (OAI.NumberTheory.Transcendence.Tensor.Diagonal.Scale.N s) (OAI.NumberTheory.Transcendence.Tensor.Diagonal.Scale.B s (@HSub.hSub Nat Nat Nat (@instHSub Nat instSubNat) OAI.NumberTheory.Transcendence.Tensor.Diagonal.peak (@HDiv.hDiv Nat Nat Nat (@instHDiv Nat Nat.instDiv) OAI.NumberTheory.Transcendence.Tensor.Diagonal.gap (@OfNat.ofNat Nat (nat_lit 10) (instOfNatNat (nat_lit 10))))))) (Nat.pow (nat_lit 2) (OAI.NumberTheory.Transcendence.Tensor.Diagonal.BoundCore.v s (OAI.NumberTheory.Transcendence.Tensor.Diagonal.BoundCore.G.mk (nat_lit 0) (nat_lit 1000000) (nat_lit 0) (nat_lit 2)))) (@HPow.hPow Nat Nat Nat (@instHPow Nat Nat (@NPow.toPow Nat (@Monoid.toNPow Nat Nat.instMonoid))) (@OfNat.ofNat Nat (nat_lit 2) (instOfNatNat (nat_lit 2))) (OAI.NumberTheory.Transcendence.Tensor.Diagonal.Host.span s)) (OAI.NumberTheory.Transcendence.Tensor.Diagonal.BoundCore.L_mul s Bool.true (OAI.NumberTheory.Transcendence.Tensor.Diagonal.Scale.N s) (OAI.NumberTheory.Transcendence.Tensor.Diagonal.Scale.B s (@HSub.hSub Nat Nat Nat (@instHSub Nat instSubNat) OAI.NumberTheory.Transcendence.Tensor.Diagonal.peak (@HDiv.hDiv Nat Nat Nat (@instHDiv Nat Nat.instDiv) OAI.NumberTheory.Transcendence.Tensor.Diagonal.gap (@OfNat.ofNat Nat (nat_lit 10) (instOfNatNat (nat_lit 10)))))) (OAI.NumberTheory.Transcendence.Tensor.Diagonal.BoundCore.G.mk (nat_lit 0) (nat_lit 1000000) (nat_lit 0) (nat_lit 1)) (nat_lit 1) (nat_lit 1) (OAI.NumberTheory.Transcendence.Tensor.Diagonal.BoundCore.R_of_eq Bool.true (OAI.NumberTheory.Transcendence.Tensor.Diagonal.Scale.N s) (Nat.pow (nat_lit 2) (OAI.NumberTheory.Transcendence.Tensor.Diagonal.BoundCore.v s (OAI.NumberTheory.Transcendence.Tensor.Diagonal.BoundCore.G.mk (nat_lit 0) (nat_lit 1000000) (nat_lit 0) (nat_lit 1)))) (OAI.NumberTheory.Transcendence.Tensor.Diagonal.BoundCore.L_N s)) (OAI.NumberTheory.Transcendence.Tensor.Diagonal.BoundCore.R_trans Bool.true (OAI.NumberTheory.Transcendence.Tensor.Diagonal.Scale.B s (@HSub.hSub Nat Nat Nat (@instHSub Nat instSubNat) OAI.NumberTheory.Transcendence.Tensor.Diagonal.peak (@HDiv.hDiv Nat Nat Nat (@instHDiv Nat Nat.instDiv) OAI.NumberTheory.Transcendence.Tensor.Diagonal.gap (@OfNat.ofNat Nat (nat_lit 10) (instOfNatNat (nat_lit 10)))))) (Nat.pow (nat_lit 2) (OAI.NumberTheory.Transcendence.Tensor.Diagonal.BoundCore.v s (OAI.NumberTheory.Transcendence.Tensor.Diagonal.BoundCore.G.mk (nat_lit 0) (nat_lit 0) (nat_lit 1) (nat_lit 9999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999900000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000)))) (Nat.pow (nat_lit 2) (OAI.NumberTheory.Transcendence.Tensor.Diagonal.BoundCore.v s (OAI.NumberTheory.Transcendence.Tensor.Diagonal.BoundCore.G.mk (nat_lit 0) (nat_lit 1000000) (nat_lit 0) (nat_lit 1)))) (OAI.NumberTheory.Transcendence.Tensor.Diagonal.BoundCore.R_of_eq Bool.true (OAI.NumberTheory.Transcendence.Tensor.Diagonal.Scale.B s (@HSub.hSub Nat Nat Nat (@instHSub Nat instSubNat) OAI.NumberTheory.Transcendence.Tensor.Diagonal.peak (@HDiv.hDiv Nat Nat Nat (@instHDiv Nat Nat.instDiv) OAI.NumberTheory.Transcendence.Tensor.Diagonal.gap (@OfNat.ofNat Nat (nat_lit 10) (instOfNatNat (nat_lit 10)))))) (Nat.pow (nat_lit 2) (OAI.NumberTheory.Transcendence.Tensor.Diagonal.BoundCore.v s (OAI.NumberTheory.Transcendence.Tensor.Diagonal.BoundCore.G.mk (nat_lit 0) (nat_lit 0) (nat_lit 1) (nat_lit 9999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999900000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000)))) (OAI.NumberTheory.Transcendence.Tensor.Diagonal.BoundCore.L_B s (nat_lit 9999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999900000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000))) (@Nat.le_of_lt (Nat.pow (nat_lit 2) (OAI.NumberTheory.Transcendence.Tensor.Diagonal.BoundCore.v s (OAI.NumberTheory.Transcendence.Tensor.Diagonal.BoundCore.G.mk (nat_lit 0) (nat_lit 0) (nat_lit 1) (nat_lit 9999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999900000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000)))) (Nat.pow (nat_lit 2) (OAI.NumberTheory.Transcendence.Tensor.Diagonal.BoundCore.v s (OAI.NumberTheory.Transcendence.Tensor.Diagonal.BoundCore.G.mk (nat_lit 0) (nat_lit 1000000) (nat_lit 0) (nat_lit 1)))) (@OAI.NumberTheory.Transcendence.Tensor.Diagonal.BoundCore.two_lt (OAI.NumberTheory.Transcendence.Tensor.Diagonal.BoundCore.v s (OAI.NumberTheory.Transcendence.Tensor.Diagonal.BoundCore.G.mk (nat_lit 0) (nat_lit 0) (nat_lit 1) (nat_lit 9999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999900000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000))) (OAI.NumberTheory.Transcendence.Tensor.Diagonal.BoundCore.v s (OAI.NumberTheory.Transcendence.Tensor.Diagonal.BoundCore.G.mk (nat_lit 0) (nat_lit 1000000) (nat_lit 0) (nat_lit 1))) (OAI.NumberTheory.Transcendence.Tensor.Diagonal.BoundCore.lt_of_dom s (OAI.NumberTheory.Transcendence.Tensor.Diagonal.BoundCore.G.mk (nat_lit 0) (nat_lit 0) (nat_lit 1) (nat_lit 9999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999900000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000)) (OAI.NumberTheory.Transcendence.Tensor.Diagonal.BoundCore.G.mk (nat_lit 0) (nat_lit 1000000) (nat_lit 0) (nat_lit 1)) (@Eq.refl Bool Bool.true)))))) (@Nat.le_trans (Nat.pow (nat_lit 2) (OAI.NumberTheory.Transcendence.Tensor.Diagonal.BoundCore.v s (OAI.NumberTheory.Transcendence.Tensor.Diagonal.BoundCore.G.mk (nat_lit 0) (nat_lit 1000000) (nat_lit 0) (nat_lit 2)))) (Nat.pow (nat_lit 2) (OAI.NumberTheory.Transcendence.Tensor.Diagonal.BoundCore.v s (OAI.NumberTheory.Transcendence.Tensor.Diagonal.BoundCore.G.mk (nat_lit 0) (nat_lit 10000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000) (nat_lit 0) (nat_lit 1)))) (@HPow.hPow Nat Nat Nat (@instHPow Nat Nat (@NPow.toPow Nat (@Monoid.toNPow Nat Nat.instMonoid))) (@OfNat.ofNat Nat (nat_lit 2) (instOfNatNat (nat_lit 2))) (OAI.NumberTheory.Transcendence.Tensor.Diagonal.Host.span s)) (@Nat.le_of_lt (Nat.pow (nat_lit 2) (OAI.NumberTheory.Transcendence.Tensor.Diagonal.BoundCore.v s (OAI.NumberTheory.Transcendence.Tensor.Diagonal.BoundCore.G.mk (nat_lit 0) (nat_lit 1000000) (nat_lit 0) (nat_lit 2)))) (Nat.pow (nat_lit 2) (OAI.NumberTheory.Transcendence.Tensor.Diagonal.BoundCore.v s (OAI.NumberTheory.Transcendence.Tensor.Diagonal.BoundCore.G.mk (nat_lit 0) (nat_lit 10000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000) (nat_lit 0) (nat_lit 1)))) (@OAI.NumberTheory.Transcendence.Tensor.Diagonal.BoundCore.two_lt (OAI.NumberTheory.Transcendence.Tensor.Diagonal.BoundCore.v s (OAI.NumberTheory.Transcendence.Tensor.Diagonal.BoundCore.G.mk (nat_lit 0) (nat_lit 1000000) (nat_lit 0) (nat_lit 2))) (OAI.NumberTheory.Transcendence.Tensor.Diagonal.BoundCore.v s (OAI.NumberTheory.Transcendence.Tensor.Diagonal.BoundCore.G.mk (nat_lit 0) (nat_lit 10000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000) (nat_lit 0) (nat_lit 1))) (OAI.NumberTheory.Transcendence.Tensor.Diagonal.BoundCore.lt_of_dom s (OAI.NumberTheory.Transcendence.Tensor.Diagonal.BoundCore.G.mk (nat_lit 0) (nat_lit 1000000) (nat_lit 0) (nat_lit 2)) (OAI.NumberTheory.Transcendence.Tensor.Diagonal.BoundCore.G.mk (nat_lit 0) (nat_lit 10000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000) (nat_lit 0) (nat_lit 1)) (@Eq.refl Bool Bool.true)))) (OAI.NumberTheory.Transcendence.Tensor.Diagonal.BoundCore.L_pow s Bool.false (@OfNat.ofNat Nat (nat_lit 2) (instOfNatNat (nat_lit 2))) (OAI.NumberTheory.Transcendence.Tensor.Diagonal.Host.span s) (OAI.NumberTheory.Transcendence.Tensor.Diagonal.BoundCore.G.mk (nat_lit 0) (nat_lit 0) (nat_lit 0) (nat_lit 1)) (OAI.NumberTheory.Transcendence.Tensor.Diagonal.BoundCore.G.mk (nat_lit 0) (nat_lit 10000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000) (nat_lit 0) (nat_lit 1)) (OAI.NumberTheory.Transcendence.Tensor.Diagonal.BoundCore.L_lit_lo s (nat_lit 2) (nat_lit 1) (@Eq.refl Bool Bool.true)) (OAI.NumberTheory.Transcendence.Tensor.Diagonal.BoundCore.R_of_eq Bool.false (OAI.NumberTheory.Transcendence.Tensor.Diagonal.Scale.B s (@HPow.hPow Nat Nat Nat (@instHPow Nat Nat (@NPow.toPow Nat (@Monoid.toNPow Nat Nat.instMonoid))) (@OfNat.ofNat Nat (nat_lit 10) (instOfNatNat (nat_lit 10))) (@OfNat.ofNat Nat (nat_lit 610) (instOfNatNat (nat_lit 610))))) (OAI.NumberTheory.Transcendence.Tensor.Diagonal.BoundCore.v s (OAI.NumberTheory.Transcendence.Tensor.Diagonal.BoundCore.G.mk (nat_lit 0) (nat_lit 10000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000) (nat_lit 0) (nat_lit 1))) (OAI.NumberTheory.Transcendence.Tensor.Diagonal.BoundCore.v_B s (nat_lit 10000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000)))))))⟩

/-! ## Complexity -/

/-! ## Input and packet correspondence -/

namespace Session

variable {S}

abbrev Tape (A : Soup s) := Block (s.L + qh s) (Option A.Row)

open Recut

/-! ## Checking the count -/

/-! ## Matching counts -/

end Session
end Sim

end OAI.NumberTheory.Transcendence.Tensor.Diagonal.Host
end
end
end

section
-- module Solutions.OAIQ845VU.Transcendence_Tensor_Diagonal_MesoSpec
attribute [-instance] _root_.OAI.NumberTheory.Transcendence.Tensor.Diagonal.Host.Letter.instLinearOrder _root_.OAI.NumberTheory.Transcendence.Tensor.Diagonal.Host.instFiniteLetter _root_.OAI.NumberTheory.Transcendence.Tensor.Diagonal.Host.instFinitePacket _root_.OAI.NumberTheory.Transcendence.Tensor.Diagonal.Host.instLinearOrderPacket
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

/-!
# Local certification of a mesoscopic partition

After the first compression in the diagonal argument the graph summed over
is large, with low but nonzero genus (coming from hypercube wiring by
cables). Here we want a certificate as in the bounded-scale separator, now
with the test and key functions themselves of low bit complexity.

-/

section
noncomputable section

namespace OAI.NumberTheory.Transcendence.Tensor.Diagonal

/-! ### Environment codec -/

/-! ### Specification -/

namespace Scale

/-- Name space. -/
abbrev mesoNames (s : Scale) := 2 ^ s.B (10^20)
/-- Shrink goal. -/
abbrev mesoShrink (s : Scale) := s.B (2*gap)
/-- Block size cap. -/
abbrev mesoSize (s : Scale) := s.B (10^950)
/-- Bit budget for the scheme. -/
abbrev mesoBudget (s : Scale) := s.B (10^100)
/-- Bit-combination width for Phase A certificates. -/
abbrev mesoWidth (s : Scale) := s.B 1000

end Scale

end OAI.NumberTheory.Transcendence.Tensor.Diagonal
end
end
end

section
-- module Solutions.OAIQ845VU.Transcendence_Tensor_Diagonal_SocketCharge
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

/-!
# Socket balance by soup charges

-/

section
noncomputable section

namespace OAI.NumberTheory.Transcendence.Tensor.Diagonal

open Classical

variable {K X : Type}

def pulse (k : Socket K) : Socket K → ℤ :=
  postAt k 1 + postAt k.swap (-1)

theorem sum_pulse [DecidableEq K] (s : Multiset (Socket K)) (k : Socket K) :
    (s.map pulse).sum k = (s.count k : ℤ) - s.count k.swap := by
  induction s using Multiset.induction_on with
  | empty => simp
  | cons j s ih =>
    rw [Multiset.map_cons, Multiset.sum_cons, Pi.add_apply, ih,
      Multiset.count_cons, Multiset.count_cons]
    have h : k = j.swap ↔ k.swap = j := by
      rw [← Prod.swap_injective.eq_iff, Prod.swap_swap]
    simp only [pulse, Pi.add_apply, postAt_apply, h]
    split_ifs <;> omega

variable {c : Codec K} {w : ℕ} {S : Signals X} {k : ℕ}

/-! ## Sparsity across groups -/

theorem sum_filter_post {Y M : Type*} [AddCommMonoid M] (m : Multiset Y)
    (p : Y → Prop) [DecidablePred p] (f : Y → M) :
    ((m.filter p).map f).sum = (m.map (fun y => if p y then f y else 0)).sum := by
  induction m using Multiset.induction_on with
  | empty => simp
  | cons y m ih =>
    by_cases h : p y <;> simp [h, ih]

end OAI.NumberTheory.Transcendence.Tensor.Diagonal
end
end
end

section
-- module Solutions.OAIQ845VU.Transcendence_Tensor_Diagonal_PhaseALoom
attribute [-instance] _root_.OAI.NumberTheory.Transcendence.Tensor.Diagonal.Host.Letter.instLinearOrder _root_.OAI.NumberTheory.Transcendence.Tensor.Diagonal.Host.instFiniteLetter _root_.OAI.NumberTheory.Transcendence.Tensor.Diagonal.Host.instFinitePacket _root_.OAI.NumberTheory.Transcendence.Tensor.Diagonal.Host.instLinearOrderPacket
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

/-!
# From map sums to a multiset format

We use an intermediate between the host evaluated by compressed slabs
and the phase-A sparse soup to which we'll reduce it. It keeps the
structure of the maps but is still evaluated entirely on multisets. It
will let us handle all of the mechanics around mesoscopic separators
and certifying them independently of the host.

* A loom specifies a sum over multisets of vertex labels which *can be*
  woven into a map passing radius-one checks. There are some additional
  additive constraints: in particular some of the vertices are marked
  to represent inputs and all inputs must be represented once.
* Regularity condition: each valid multiset can in fact be woven uniquely,
  all vertex labels distinct and a minor sparsity bound holds on the map.
* Then we can add partition certificates (labeling each vertex also with
  peer environment), and re-express in soup format. This file handles
  semantics, using essential uniqueness to preserve the sum exactly.
  We also deduce sparsity; complexity is handled separately.

-/

section
noncomputable section

namespace OAI.NumberTheory.Transcendence.Tensor.Diagonal

open Classical

abbrev Scale.loomCap (s : Scale) := s.N * s.B (peak + 10^20)

end OAI.NumberTheory.Transcendence.Tensor.Diagonal
end
end
end

section
-- module Solutions.OAIQ845VU.Transcendence_Tensor_Diagonal_SeparatorGraded
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

/-!
# DSL bookkeeping with coarse grades

Take a sequence of fuel budgets, growing by (at least) a fixed power per
grade. We can infer the cost grade of a DSL expression as we build it up,
and typically only have to insert explicit budget proofs at the leaves,
or when changing grades. Thread width bounds along (for codec lengths, and
bit widths of quantities).
-/

section
noncomputable section
namespace OAI.NumberTheory.Transcendence.Tensor.Diagonal

namespace Graded

structure Budget where
  w : ℕ
  fuel : ℕ → ℕ
  big (n : ℕ) : 4096 ≤ fuel n
  pow (n : ℕ) : fuel n ^ 32 ≤ fuel (n+1)

/-- Current inputs. -/
structure Source (σ : Type) where
  b : Budget
  inputs : Signals σ

variable {σ α β I : Type}

structure Recognize (b : Budget) (n : ℕ) (c : Codec α) : Prop where
  fast : c.Fast b.w (b.fuel n)

structure Access (S : Source σ) (n : ℕ) (c : Codec α) (x : σ → α) : Prop where
  len : c.len ≤ S.b.fuel n
  easy : c.Easy S.b.w S.inputs (S.b.fuel n) x

structure Query (S : Source σ) (n : ℕ) (P : σ → Prop) : Prop where
  test : Test S.b.w S.inputs (S.b.fuel n) P

structure Amount (S : Source σ) (n : ℕ) (x : σ → ℕ) : Prop where
  bound : ∀ s, x s ≤ 2 ^ S.b.fuel n
  digits : Digits S.b.w S.inputs (S.b.fuel n) (fun s => (x s : ℤ))

variable {b : Budget} {S : Source σ} {n m l : ℕ}
variable {c : Codec α} {d : Codec β} {e : Codec I}

variable {P Q : σ → Prop}

class Numeric : Prop where
  fin (b : Budget) (k : ℕ) (hk : k ≤ 2 ^ b.fuel 0) :
    Recognize b 1 (Codec.fin k)
  val {σ : Type} {S : Source σ} {n k : ℕ} {x : σ → Fin k} (h : Access S n (Codec.fin k) x) :
    Amount S n (fun s => (x s).val)
  add {σ : Type} {S : Source σ} {n : ℕ} {x y : σ → ℕ} (h : Amount S n x) (g : Amount S n y) :
    Amount S (n+1) (fun s => x s + y s)
  scale {σ : Type} {S : Source σ} {n : ℕ} {x : σ → ℕ} (h : Amount S n x) {k : ℕ} (hk : k ≤ 2 ^ S.b.fuel 0) :
    Amount S (n+1) (fun s => k * x s)
  lt {σ : Type} {S : Source σ} {n : ℕ} {x y : σ → ℕ} (h : Amount S n x) (g : Amount S n y) :
    Query S (n+1) (fun s => x s < y s)
  le {σ : Type} {S : Source σ} {n : ℕ} {x y : σ → ℕ} (h : Amount S n x) (g : Amount S n y) :
    Query S (n+1) (fun s => x s ≤ y s)
  eq {σ : Type} {S : Source σ} {n : ℕ} {x y : σ → ℕ} (h : Amount S n x) (g : Amount S n y) :
    Query S (n+1) (fun s => x s = y s)

end Graded
end OAI.NumberTheory.Transcendence.Tensor.Diagonal
end
end
end

section
-- module Solutions.OAIQ845VU.Transcendence_Tensor_Diagonal_SoupCalculus
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

/-!
# More emission calculus

Derived costs for:
* case splits,
* addressing,
* testing a whole sparse image is zero.

See `SoupFast`. As in `DSL`, correctness is required only for signals
on the state type. These lemmas are especially for use in the
second cut in the tensor diagonal; near-linear costs are not needed.
-/

section
noncomputable section

namespace OAI.NumberTheory.Transcendence.Tensor.Diagonal

open Classical

variable {σ τ C : Type} {S : Signals σ}
variable {w k l m : ℕ}

namespace Codec.Emits

variable {c : Codec C} {q : σ → C → ℤ}

def evalCost (n k l : ℕ) := k * ((k+k+2) * (n*(l+k+2) + k + 3))

def zeroCost (n k : ℕ) := k * ((k+k+2) * (evalCost n k k + 2) + 1)

end Codec.Emits

/-! ### Case splits on tagged codecs -/

end OAI.NumberTheory.Transcendence.Tensor.Diagonal
end
end
end


