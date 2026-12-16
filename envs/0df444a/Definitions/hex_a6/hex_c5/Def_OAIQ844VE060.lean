-- Prove2me | Definitions.hex_a6.hex_c5.Def_OAIQ844VE060
-- name    : OAIQ844VE060
-- status  : Definition
-- author  : @dbenbenn
-- created : 2026-12-16T17:07:01.839993+00:00
-- url     : https://prove2.me/theorems/a6c5e16f-49ce-5cd2-8f39-4b6e821ee540
-- title:
--   Definitions bundle OAIQ844VE060 of the split of OpenAI, Vojta's conjecture and strong Bombieri-Lang
-- statement:
--   A definitions bundle of the split of OpenAI's proof of `OAI.NumberTheory.EffectiveVojta.Solvers.solve_correct`, `OAI.NumberTheory.EffectiveVojta.Solvers.prescribed_correct` and `OAI.NumberTheory.EffectiveVojta.Solvers.coverage`, carved from OpenAI's openai/math development (OpenAI, *Vojta's conjecture and strong Bombieri-Lang*, OpenAI Math Release, December 11, 2026, result family 383, [github.com/openai/math](https://github.com/openai/math) at commit 0a7d702, Apache License 2.0) and ported to Lean 4.33.1 and Mathlib 0df444a. The declarations and their proofs are OpenAI's.
--
--   **Contents.** It holds 449 declarations of OpenAI's Lean: 304 definitions, 3 inductive types or structures and 142 theorems. The definitions and types are `OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.ec70422_1298_1_196`, `OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.ec70422_1298_1_247`, `OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.ec70422_1298_1_373`, `OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.ec70422_1298_1_385`, `OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.ec70422_1298_1_418`, `OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.ec70422_1298_1_421`, `OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.ec70422_1298_1_423`, `OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.ec70422_1298_1_424`, `OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.ec70422_1298_1_425`, `OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.ec70422_1298_1_429`, `OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.ec70422_1298_1_431`, `OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.ec70422_1298_1_434`, `OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.ec70422_1298_1_498`, `OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.ec70422_1298_1_53`, `OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.ec70422_1298_1_68`, `OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.ec70422_1298_1_71`, `OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.ec70422_1298_1_735`, `OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.ec70422_1298_1_76`, `OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.ec70422_1298_1_77`, `OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.ec70422_1298_1_780`, `OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.ec70422_1298_1_789`, `OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.ec70422_1298_1_79`, `OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.ec70422_1298_1_83`, `OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.ec70422_1298_1_87`, `OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.ec70422_1298_1_89`, `OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.ec76064_2162_1_1290`, `OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.ec76064_2162_1_1387`, `OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.ec76064_2162_1_1428`, `OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.ec76064_2162_1_1494`, `OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.ec76064_2162_1_2695`, `OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.ec76064_2162_1_2706`, `OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.ec76064_2162_1_2760`, `OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.ec76064_2162_1_2763`, `OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.ec76064_2162_1_2772`, `OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.ec76064_2162_1_2773`, `OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.ec76064_2162_1_2785`, `OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.ec76064_2162_1_2788`, `OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.ec76064_2162_1_2801`, `OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.ec76064_2162_1_2805`, `OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.ec76064_2162_1_2809` and 267 more.
--
--   **Sources.** They come from these modules of lean/OAI/NumberTheory, in whole or in part: `EffectiveVojta_Jacobian_AugmentedDiscrepancy`, `EffectiveVojta_Jacobian_ChartBound`, `EffectiveVojta_Jacobian_ChartCertificate`, `EffectiveVojta_Jacobian_ChartComplexity`, `EffectiveVojta_Jacobian_DerivativeIdealFiltration`, `EffectiveVojta_Jacobian_TargetDigits`, `EffectiveVojta_Jacobian_WittLengthThreshold`, `EffectiveVojta_ManySortedModel_SolutionSearch`, `Vojta_Geometry_JetCounting_MonomialCosts`, `Vojta_Geometry_WittDifferential`, `Vojta_Geometry_WittTransition_Filtration`, `Vojta_Geometry_WittTransition_ImplicitCoordinates`, `Vojta_Geometry_WittTransition_ImplicitCriterion`, `Vojta_Geometry_WittTransition_RationalChart`, `Vojta_Geometry_WittTransition_UnipotentSubstitution`, `Vojta_Geometry_WittTransition_UniversalIdentity`.
--
--   **Imports.** It imports the bundles `OAIQ844VE023`, `OAIQ844VE027`, `OAIQ844VE028`, `OAIQ844VE029`, `OAIQ844VE030`, `OAIQ844VE031` and `OAIQ844VE032` of this split.
--
--   **Imported by** (directly, in this split): the bundles `OAIQ844VE085`, `OAIQ844VE088`, `OAIQ844VE089`, `OAIQ844VE090`, `OAIQ844VE091` and `OAIQ844VE099`.
-- source:
--   OpenAI, Vojta's conjecture and strong Bombieri-Lang, OpenAI Math Release, December 11, 2026, https://github.com/openai/math (result family 383; paper: https://github.com/openai/math/blob/0a7d702ba75db81ba09de7600adeefcd637588c1/preprints/Vojtas-conjecture-and-strong-Bombieri-Lang-December-11-2026/paper.pdf; Apache License 2.0); definitions carved from lean/OAI/NumberTheory at commit 0a7d702

import Lean
import Mathlib.Algebra.Algebra.Hom.Rat
import Mathlib.Algebra.Algebra.Operations
import Mathlib.Algebra.BigOperators.Expect
import Mathlib.Algebra.FiniteSupport.Basic
import Mathlib.Algebra.MvPolynomial.Basic
import Mathlib.Algebra.MvPolynomial.CommRing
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
import Mathlib.Analysis.InnerProductSpace.Positive
import Mathlib.Analysis.InnerProductSpace.StarOrder
import Mathlib.Analysis.Matrix.Order
import Mathlib.Analysis.Normed.Algebra.Spectrum
import Mathlib.Analysis.Normed.Field.Instances
import Mathlib.Analysis.Normed.Field.WithAbs
import Mathlib.Analysis.Normed.Module.Completion
import Mathlib.Analysis.Normed.Unbundled.RingSeminorm
import Mathlib.Analysis.PSeries
import Mathlib.Analysis.Polynomial.CauchyBound
import Mathlib.Analysis.SpecialFunctions.Exp
import Mathlib.Analysis.SpecialFunctions.Log.Base
import Mathlib.Analysis.SpecialFunctions.Log.Basic
import Mathlib.Analysis.SpecialFunctions.Pow.Real
import Mathlib.Analysis.VonNeumannAlgebra.Basic
import Mathlib.Combinatorics.SimpleGraph.Paths
import Mathlib.Combinatorics.Young.YoungDiagram
import Mathlib.Computability.Partrec
import Mathlib.Data.Finsupp.Weight
import Mathlib.Data.List.Nodup
import Mathlib.Data.Nat.Basic
import Mathlib.Data.Nat.Pairing
import Mathlib.Data.Nat.Squarefree
import Mathlib.Data.Real.Basic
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
import Mathlib.LinearAlgebra.Matrix.Determinant.Basic
import Mathlib.LinearAlgebra.Matrix.Kronecker
import Mathlib.LinearAlgebra.Matrix.Rank
import Mathlib.LinearAlgebra.Matrix.Transvection
import Mathlib.LinearAlgebra.TensorProduct.Basic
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
import Mathlib.RingTheory.MvPolynomial.Expand
import Mathlib.RingTheory.Nilpotent.Basic
import Mathlib.RingTheory.PrincipalIdealDomain
import Mathlib.RingTheory.RamificationInertia.Inertia
import Mathlib.RingTheory.RamificationInertia.Ramification
import Mathlib.RingTheory.Valuation.Integral
import Mathlib.RingTheory.Valuation.ValuationSubring
import Mathlib.RingTheory.WittVector.Identities
import Mathlib.RingTheory.WittVector.Teichmuller
import Mathlib.RingTheory.WittVector.Truncated
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.ProxyType
import Mathlib.Topology.Algebra.Group.Units
import Mathlib.Topology.Algebra.LinearMapCompletion
import Definitions.hex_6f.hex_3b.Def_OAIQ844VE023
import Definitions.hex_a4.hex_37.Def_OAIQ844VE027
import Definitions.hex_0c.hex_9c.Def_OAIQ844VE028
import Definitions.hex_70.hex_1f.Def_OAIQ844VE029
import Definitions.hex_7e.hex_c1.Def_OAIQ844VE030
import Definitions.hex_17.hex_d9.Def_OAIQ844VE031
import Definitions.hex_ae.hex_ab.Def_OAIQ844VE032

section
-- module Solutions.OAIQ844VE.EffectiveVojta_Jacobian_AugmentedDiscrepancy
attribute [-instance] _root_.AlgebraicGeometry.AffineSpace.instSmoothOverSchemeInferInstanceOverClass_solutions _root_.AlgebraicGeometry.IsSchemeTheoreticallyDominant.instToImage_solutions _root_.AlgebraicGeometry.Scheme.IdealSheafData.instIsIntegralSubschemeVanishingIdealClosureCarrierCarrierCommRingCatSingletonSet_solutions _root_.AlgebraicGeometry.Scheme.IdealSheafData.instIsReducedSubschemeVanishingIdeal_solutions _root_.AlgebraicGeometry.flat_fromSpecStalk _root_.OAI.NumberTheory.EffectiveVojta.ManySortedModel.instCommRingZ _root_.OAI.NumberTheory.EffectiveVojta.ManySortedModel.instCommSemiringN _root_.OAI.NumberTheory.EffectiveVojta.ManySortedModel.instFieldQ _root_.OAI.NumberTheory.Transcendence.GA.Exterior.instAlgebraDeg0 _root_.OAI.NumberTheory.Transcendence.GA.Piece.instCommRingDeg0 _root_.OAI.NumberTheory.Transcendence.GA.Piece.instIntCastDeg0 _root_.OAI.NumberTheory.Transcendence.GA.Piece.instMulDeg0 _root_.OAI.NumberTheory.Transcendence.GA.Piece.instNatCastDeg0 _root_.OAI.NumberTheory.Transcendence.GA.Piece.instOneDeg0 _root_.OAI.NumberTheory.Transcendence.GA.Piece.instPowDeg0Nat _root_.OAI.NumberTheory.Transcendence.GA.instAlgebraDeg0Carrier
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

/-!
# Two-scale discrepancy on jets

Adjoining short rows to a seed gives a polynomial `V` of low weighted degree
that is nonzero at the target. On jets, the difference between `V` and a
multiple of the larger prescribed factor is a combination of terms of low
weighted degree divisible on jets by a smaller factor.

The additional coordinate indexed by `none` gives the digit base `θ`.
-/

section
noncomputable section
namespace OAI.NumberTheory.EffectiveVojta.Jacobian.Gluing

open OAI.NumberTheory.ABC.Witt Filter MvPolynomial
open Real (exp log)

variable {ι : Type}

/-- Existence of polynomial data with controlled discrepancy, at one prime.

The smaller prescribed factor is `d`, the larger `θ^L*d`, both evaluated on `basePower`.
The discrepancy on jets is `∑ Mᵢ Yᵢ`, where `Yᵢ` have the smaller factor on jets. -/
def HasDiscrepancy (p s : ℕ) [Fact p.Prime] [NeZero s]
    (B T H : ℝ) (d : ι) (L : ℕ)
    (z₀ : Option ι → ℤ) (S : Finset (Option ι → ℤ)) : Prop :=
  let h := sizes H z₀
  let smaller := basePower p s (some d)
  let larger := basePower p s none ^ L * smaller
  ∃ (I : Type) (_ : Fintype I) (V W' : WP (Option ι) s (ZMod p))
      (M Y Z : I → WP (Option ι) s (ZMod p)),
    Deg (wt p) (B * lastWeight p s) V ∧
    Deg (wt p) (B * lastWeight p s) W' ∧
    (∀ i, Deg (wt p) (B * lastWeight p s) (M i)) ∧
    (∀ i, Deg (wt p) (B * lastWeight p s) (Y i)) ∧
    (∀ i, Deg (wt p) (B * lastWeight p s) (Z i)) ∧
    Deg (scaledWt p h) ((T - 1 / B) * lastWeight p s) V ∧
    (∀ i, Deg (scaledWt p h) ((h (some d) - 1 / B) * lastWeight p s) (Y i)) ∧
    waeval (center p s z₀) V ≠ 0 ∧
    ∀ z ∈ S,
      Jet (center p s z) ((lastWeight p s : ℝ) / 2) V (larger * W' + ∑ i, M i * Y i) ∧
      ∀ i, Jet (center p s z) ((lastWeight p s : ℝ) / 2) (Y i) (smaller * Z i)

/-- Intermediate data leading to the one-target obstruction.
The digit base, indexed by `none`, is already part of the label. -/
structure Augmented (B K H : ℝ) where
  s : ℕ
  [nz : NeZero s]
  hs : 10 ^ 6 ≤ s
  hs' : s ≤ B
  ι : Type
  [fin : Fintype ι]
  card : Fintype.card ι ≤ B
  label : (Option ι → ℤ) → Prop
  z₀ : Option ι → ℤ
  good : label z₀
  small : ∀ i, |(z₀ i : ℝ)| ≤ exp (B * H)
  base : (z₀ none : ℝ) ∈ Set.Icc (exp (H / K)) (2 * exp (H / K))
  d : ι
  L : ℕ
  T : ℝ
  hT : 1 ≤ T
  hT' : T ≤ B
  value : |(↑(z₀ none ^ L * z₀ (some d)) : ℝ)| = exp (T * H)
  e : ℤ
  e_ne : e ≠ 0
  e_le : |(e : ℝ)| ≤ exp (B * H)
  lift : ∀ ℓ : ℕ, ℓ.Prime → ¬ (ℓ : ℤ) ∣ e →
    ∃ z, label z ∧ (∀ i, z i ≡ z₀ i [ZMOD (ℓ : ℤ) ^ s]) ∧
      ∀ i, |(z i : ℝ)| ≤ exp (K ^ 2 * liftBound K H ℓ)
  jets : ∀ S : Finset (Option ι → ℤ), (∀ z ∈ S, label z) →
    ∃ᶠ p : ℕ in atTop, ∃ _ : Fact p.Prime, HasDiscrepancy p s B T H d L z₀ S

attribute [instance] Augmented.fin Augmented.nz

/-! ## Sizes and scales -/

end OAI.NumberTheory.EffectiveVojta.Jacobian.Gluing
end
end
end

section
-- module Solutions.OAIQ844VE.Vojta_Geometry_JetCounting_MonomialCosts
attribute [-instance] _root_.AlgebraicGeometry.AffineSpace.instSmoothOverSchemeInferInstanceOverClass_solutions _root_.AlgebraicGeometry.IsSchemeTheoreticallyDominant.instToImage_solutions _root_.AlgebraicGeometry.Scheme.IdealSheafData.instIsIntegralSubschemeVanishingIdealClosureCarrierCarrierCommRingCatSingletonSet_solutions _root_.AlgebraicGeometry.Scheme.IdealSheafData.instIsReducedSubschemeVanishingIdeal_solutions _root_.AlgebraicGeometry.flat_fromSpecStalk _root_.OAI.NumberTheory.EffectiveVojta.ManySortedModel.instCommSemiringN _root_.OAI.NumberTheory.Transcendence.GA.Piece.instMulDeg0 _root_.OAI.NumberTheory.Transcendence.GA.Piece.instNatCastDeg0 _root_.OAI.NumberTheory.Transcendence.GA.Piece.instOneDeg0 _root_.OAI.NumberTheory.Transcendence.GA.Piece.instPowDeg0Nat _root_.OAI.NumberTheory.Transcendence.GA.instModuleDeg0Piece
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

/-! Basic coefficient-cost API. -/

section
namespace OAI.NumberTheory.Vojta.Geometry.Jacobian.Count

variable {k : Type} [Field k] {R : Type} [CommRing R] [Algebra k R]
variable {S S' : Finset R} {r s : ℝ} {x y : R}

lemma algebraMap_mem_cost (hr : 0 ≤ r) (a : k) :
    algebraMap k R a ∈ cost k S r :=
  one_le_cost hr (Submodule.algebraMap_mem _)

lemma cost_mul_le : cost k S r * cost k S s ≤ cost k S (r + s) := by
  rcases lt_or_ge r 0 with hr | hr
  · rw [cost_eq_bot hr, Submodule.bot_mul]; exact bot_le
  rcases lt_or_ge s 0 with hs | hs
  · rw [cost_eq_bot hs, Submodule.mul_bot]; exact bot_le
  rw [cost_eq_pow hr, cost_eq_pow hs, ← pow_add, cost_eq_pow (add_nonneg hr hs)]
  refine pow_le_pow_right' ?_ (Nat.le_floor ?_)
  · exact Submodule.one_le.mpr (Submodule.subset_span (Set.mem_insert _ _))
  · rw [Nat.cast_add]
    exact add_le_add (Nat.floor_le hr) (Nat.floor_le hs)

lemma mul_mem_cost (hx : x ∈ cost k S r) (hy : y ∈ cost k S s) :
    x * y ∈ cost k S (r + s) :=
  cost_mul_le (Submodule.mul_mem_mul hx hy)

lemma pow_mem_cost (hx : x ∈ cost k S r) (n : ℕ) : x ^ n ∈ cost k S (n * r) := by
  induction n with
  | zero =>
    rw [pow_zero, Nat.cast_zero, zero_mul]
    exact one_mem_cost le_rfl
  | succ n ih =>
    rw [pow_succ, Nat.cast_succ, add_mul, one_mul]
    exact mul_mem_cost ih hx

lemma prod_mem_cost {ι : Type*} {t : Finset ι} {w : ι → ℝ} {f : ι → R}
    (hf : ∀ i ∈ t, f i ∈ cost k S (w i)) : ∏ i ∈ t, f i ∈ cost k S (∑ i ∈ t, w i) := by
  classical
  induction t using Finset.induction_on with
  | empty =>
    rw [Finset.prod_empty, Finset.sum_empty]
    exact one_mem_cost le_rfl
  | @insert a t ha ih =>
    rw [Finset.prod_insert ha, Finset.sum_insert ha]
    exact mul_mem_cost (hf _ (Finset.mem_insert_self _ _))
      (ih fun i hi => hf i (Finset.mem_insert_of_mem hi))

end OAI.NumberTheory.Vojta.Geometry.Jacobian.Count
end
end

section
-- module Solutions.OAIQ844VE.Vojta_Geometry_WittTransition_ImplicitCriterion
attribute [-instance] _root_.AlgebraicGeometry.AffineSpace.instSmoothOverSchemeInferInstanceOverClass_solutions _root_.AlgebraicGeometry.IsSchemeTheoreticallyDominant.instToImage_solutions _root_.AlgebraicGeometry.Scheme.IdealSheafData.instIsIntegralSubschemeVanishingIdealClosureCarrierCarrierCommRingCatSingletonSet_solutions _root_.AlgebraicGeometry.Scheme.IdealSheafData.instIsReducedSubschemeVanishingIdeal_solutions _root_.AlgebraicGeometry.flat_fromSpecStalk _root_.OAI.NumberTheory.EffectiveVojta.ManySortedModel.instCommRingZ _root_.OAI.NumberTheory.EffectiveVojta.ManySortedModel.instCommSemiringN _root_.OAI.NumberTheory.Transcendence.GA.Exterior.instAlgebraDeg0 _root_.OAI.NumberTheory.Transcendence.GA.Piece.instCommRingDeg0 _root_.OAI.NumberTheory.Transcendence.GA.Piece.instMulDeg0 _root_.OAI.NumberTheory.Transcendence.GA.Piece.instNatCastDeg0 _root_.OAI.NumberTheory.Transcendence.GA.Piece.instOneDeg0 _root_.OAI.NumberTheory.Transcendence.GA.Piece.instPowDeg0Nat _root_.OAI.NumberTheory.Transcendence.GA.instAlgebraDeg0Carrier _root_.OAI.NumberTheory.Transcendence.GA.instModuleDeg0Piece
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

/-!
# Transition lemma for implicit Witt coordinates: interface

This step cost-controls the coordinate changes, notably the lower-slot remainders;
it provides paths to be used with `LongJets`. We use an implicit polynomial format in
order to share the construction between rational Jacobians and log canonical geometry.
-/

section
noncomputable section

namespace OAI.NumberTheory.Vojta.Geometry.Jacobian
open MvPolynomial OAI.NumberTheory.ABC.Witt OAI.NumberTheory.Vojta.Geometry.Jacobian.Count

variable (k : Type) [Field k] {R : Type} [CommRing R] [Algebra k R]
  {I : Type} [Fintype I] [DecidableEq I]

/-- Desired output for an array of new positive-slot coordinates u, with linearized
matrix M. -/
def AdmitsPath (S : Finset R) {m : ℕ} (p D : ℕ) (H : ℝ) (len : ℕ)
    (u : I × Fin m → PosPoly I m R) (M : Matrix I I R) : Prop :=
  ∃ path : List (Module.End R (PosPoly I m R)),
    path.length ≤ len ∧
    (∀ t ∈ path, Move k S p D H t) ∧
    ∀ f, aeval u f = C (M.det ^ D) * path.prod f

/--
* k₀: ground field, R coefficient algebra (contains variable base slots);
* z indexed by J: list of Witt vectors satisfying the polynomial equations F;
* base c and selected tuples x y (each indexed by I);
* the positive slots for x are free variables;
* a differential identity says dz_j is a linear combination (row B_j)
  of dz_{x_i}, modulo the equations;
* the output positive slots for y may include scaling by rows with factors g;
* a factorization of the scaled Jacobian into elementary matrices is supplied;
* b bounds data costs (measured in S).

Conclusion: path realizing the substitution, with controlled costs.
-/
def ImplicitWittTransition : Prop :=
  ∀ {I J A : Type} [Fintype I] [DecidableEq I] [Fintype J] [DecidableEq J] [Fintype A]
    {p m : ℕ} [Fact p.Prime]
    {k₀ R : Type} [Field k₀] [CommRing R] [CharP R p] [Algebra k₀ R]
    (S : Finset R) (b : ℝ) (_ : 1 ≤ b)
    (F : A → MvPolynomial J (W p (m + 1) k₀)) (_ : ∀ a, (F a).totalDegree ≤ b)
    (c : J → R) (_ : ∀ j, c j ∈ cost k₀ S b)
    (x y : I → J)
    (z : J → W p (m + 1) (PosPoly I m R))
    (_ : ∀ a, eval₂Hom (W.map (C.comp (algebraMap k₀ R))) z (F a) = 0)
    (_ : ∀ j, W.base (z j) = C (c j))
    (_ : ∀ i n, (z (x i)).slot n.succ = X (i, n))
    (B : J → I → R) (_ : ∀ j i, B j i ∈ cost k₀ S b)
    (L : J → A → R) (_ : ∀ j a, L j a ∈ cost k₀ S b)
    (_ : ∀ j t, (∑ a, L j a *
        eval₂Hom ((algebraMap k₀ R).comp W.base) c (pderiv t (F a))) =
      (if t = j then (1 : R) else 0) - ∑ i, if t = x i then B j i else 0)
    (g : I → R) (_ : ∀ i, g i ∈ cost k₀ S b)
    (M : Matrix I I R) (_ : ∀ i j, M i j = g i * B (y i) j)
    (N : Matrix I I R) (_ : M*N = 1) (_ : ∀ i j, N i j ∈ cost k₀ S b)
    (ls : List (Matrix I I R)) (_ : ls.prod = M) (_ : ∀ G ∈ ls, SmallMatrix k₀ S b G)
    (D : ℕ),
    AdmitsPath k₀ S p D (moveCost b) (ls.length + 1)
      (fun (i, n) => C (g i ^ (p ^ (n.val + 1))) * (z (y i)).slot n.succ) M

end OAI.NumberTheory.Vojta.Geometry.Jacobian
end
end
end

section
-- module Solutions.OAIQ844VE.EffectiveVojta_Jacobian_ChartComplexity
attribute [-instance] _root_.AlgebraicGeometry.AffineSpace.instSmoothOverSchemeInferInstanceOverClass_solutions _root_.AlgebraicGeometry.IsSchemeTheoreticallyDominant.instToImage_solutions _root_.AlgebraicGeometry.Scheme.IdealSheafData.instIsIntegralSubschemeVanishingIdealClosureCarrierCarrierCommRingCatSingletonSet_solutions _root_.AlgebraicGeometry.Scheme.IdealSheafData.instIsReducedSubschemeVanishingIdeal_solutions _root_.AlgebraicGeometry.flat_fromSpecStalk _root_.OAI.NumberTheory.EffectiveVojta.ManySortedModel.instCommRingZ _root_.OAI.NumberTheory.EffectiveVojta.ManySortedModel.instCommSemiringN _root_.OAI.NumberTheory.Transcendence.Arith.instCharZeroClosureAt _root_.OAI.NumberTheory.Transcendence.GA.Exterior.instAlgebraDeg0 _root_.OAI.NumberTheory.Transcendence.GA.Piece.instCommRingDeg0 _root_.OAI.NumberTheory.Transcendence.GA.Piece.instMulDeg0 _root_.OAI.NumberTheory.Transcendence.GA.Piece.instNatCastDeg0 _root_.OAI.NumberTheory.Transcendence.GA.Piece.instOneDeg0 _root_.OAI.NumberTheory.Transcendence.GA.Piece.instPowDeg0Nat _root_.OAI.NumberTheory.Transcendence.GA.instAlgebraDeg0Carrier _root_.OAI.NumberTheory.Transcendence.GA.instModuleDeg0Piece
attribute [-simp] _root_.DualNumber.fst_self_algebraMap _root_.DualNumber.snd_self_algebraMap _root_.Finsupp.degree_sumElim _root_.MvPolynomial.coeff_monomial_apply _root_.MvPolynomial.coeff_zero_apply
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

/-!
# Chart generators of bounded degree

Gaussian elimination gives short factorizations into elementary matrices.
Each step contributes at most two fractional generators and increases
the bound on numerator and denominator degrees by a factor of three.
The product of the denominators clears the whole family of generators.
-/

namespace OAI.NumberTheory.EffectiveVojta.Jacobian.Charts

open OAI.NumberTheory.Vojta.Geometry.Jacobian Count Transition
open MvPolynomial

variable {I k K : Type} [Field k] [Field K] [Algebra k K]
  {u : MvPolynomial I k →ₐ[k] K} {d e : ℕ}

/-! ## Low-degree fractions -/

/-! ## Bounded generators -/

variable {c c' : ℕ} {b : ℝ}

variable [Fintype I] [DecidableEq I]

/-! ## Degree growth under elementary row operations -/

/-! ## Putting the charts together -/

variable {n : ℕ}

lemma hasBoundedGenerators_of_chart {Z : MvPolynomial I ℤ} {N : I → MvPolynomial I ℤ}
    (hi : Fintype.card I ≤ n) (dz : Z.totalDegree ≤ n) (dn : ∀ i, (N i).totalDegree ≤ n)
    (hz : integral u Z ≠ 0) (hj : integral u (clearedJacobian Z N) ≠ 0) (hb : 1 ≤ b) :
    HasBoundedGenerators u (fractionDegreeBound n) (4 * (n + 1) ^ 2)
      (fun G => ∃ m, m + 1 ≤ generatorBound n ∧ GoodChart Z N k (integral u) G b m) := by
  let q := (integral u Z)⁻¹
  let M := jac Z N (integral u) q
  have hd : M.det ≠ 0 := by
    rw [det_jac]
    exact mul_ne_zero (pow_ne_zero _ (inv_ne_zero hz)) hj
  have hc : BoundedFraction u n q := (BoundedFraction.int dz).inv hz
  have hM : BoundedEntries u (4 * n + 1) M := by
    intro i j
    rw [show M i j = q ^ 2 * integral u (Z * pderiv j (N i) - N i * pderiv j Z) from rfl, sq]
    have he := (degree_clearedEntry Z (N i) j).trans (Nat.add_le_add dz (dn i))
    exact ((hc.mul hc).mul (BoundedFraction.int he)).mono (by omega)
  -- Base data at the starting degree
  have hq := (hc.mono (show n ≤ 4 * n + 1 by omega)).hasBoundedGenerators hb
  have hx i : BoundedFraction u (4 * n + 1) (integral u (X i)) := BoundedFraction.int (by simp)
  have hy i : BoundedFraction u (4 * n + 1) (integral u (N i) * q) :=
    ((BoundedFraction.int (dn i)).mul hc).mono (by omega)
  have hx' := HasBoundedGenerators.family (fun i => (hx i).hasBoundedGenerators hb)
  have hy' := HasBoundedGenerators.family (fun i => (hy i).hasBoundedGenerators hb)
  have hM' := HasBoundedGenerators.family (fun i =>
    HasBoundedGenerators.family (fun j => (hM i j).hasBoundedGenerators hb))
  have hbase := hq.and (hx'.and (hy'.and hM'))
  -- A factorization and the inverse matrix at the final degree
  obtain ⟨m, hm, _, B, ls, he, hB, hlen, hl, hbuy⟩ :=
    (BoundedRowReduction.forward hd hb).reach (BoundedRowReduction.start hM)
  have hB' := HasBoundedGenerators.family (fun i =>
    HasBoundedGenerators.family (fun j => (hB i j).hasBoundedGenerators hb))
  -- Number of generators and degree accounting
  have hm' : m + 1 ≤ (n + 1) ^ 2 := by
    calc
      _ ≤ n * (2 + n) + 1 := Nat.add_le_add_right (hm.trans (by gcongr)) _
      _ = _ := by ring
  have hsmall : 4 * n + 1 ≤ 3 ^ m * (4 * n + 1) :=
    Nat.le_mul_of_pos_left _ (by positivity)
  have hd' : 3 ^ m * (4 * n + 1) ≤ fractionDegreeBound n := by
    unfold fractionDegreeBound
    gcongr <;> omega
  have hall := (hbase.relax hsmall le_rfl).and (hB'.and hbuy)
  refine (hall.relax hd' ?_).imp ?_
  · linarith only [hi, hm', Nat.mul_le_mul hi hi, Nat.zero_le n]
  · rintro G ⟨⟨pq, px, py, pM⟩, pB, pls⟩
    rw [mul_one] at hl
    exact ⟨m, hm'.trans (square_le_generatorBound _), q, mul_inv_cancel₀ hz, pq, px, py, pM,
      ⟨B, mul_eq_one_comm.mp he, pB⟩, ls, hlen, hl, pls⟩

open Filter

end OAI.NumberTheory.EffectiveVojta.Jacobian.Charts
end

section
-- module Solutions.OAIQ844VE.EffectiveVojta_Jacobian_WittLengthThreshold
attribute [-instance] _root_.AlgebraicGeometry.AffineSpace.instSmoothOverSchemeInferInstanceOverClass_solutions _root_.AlgebraicGeometry.IsSchemeTheoreticallyDominant.instToImage_solutions _root_.AlgebraicGeometry.Scheme.IdealSheafData.instIsIntegralSubschemeVanishingIdealClosureCarrierCarrierCommRingCatSingletonSet_solutions _root_.AlgebraicGeometry.Scheme.IdealSheafData.instIsReducedSubschemeVanishingIdeal_solutions _root_.AlgebraicGeometry.flat_fromSpecStalk _root_.OAI.NumberTheory.Transcendence.GA.Piece.instMulDeg0 _root_.OAI.NumberTheory.Transcendence.GA.Piece.instOneDeg0
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

/-!
# An explicit length threshold for the positive-slot argument

We make the parameter choices in the slot-counting argument explicit.
For complexity B (generator and path count/length, move cost,
dimension), choose K ≥ exp(B⁸) and aim at error 1/K.
A length parameter m ≥ exp(K²⁰) suffices.

A logarithmic lower bound on the harmonic sum gives concentration
even after weighting deviations exponentially.
-/

namespace OAI.NumberTheory.EffectiveVojta.Jacobian.Charts

open OAI.NumberTheory.Vojta.Geometry.Jacobian.Count Real

variable {I : Type} [Fintype I] {m p L : ℕ} {B H K : ℝ}

omit [Fintype I] in
theorem ec76064_2162_1_21 :
    @Eq.{1} Real (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.Scale.K Bool.true (@OfNat.ofNat.{0} Nat (nat_lit 1) (instOfNatNat (nat_lit 1))) (nat_lit 2)) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.Scale.K Bool.true (nat_lit 2) (@OfNat.ofNat.{0} Nat (nat_lit 1) (instOfNatNat (nat_lit 1))))) :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Rules.Scale.Kinv Bool.true (nat_lit 2)

omit [Fintype I] in
theorem ec76064_2162_1_31 :
    ∀ (R y : Real), And (@LT.lt.{0} Real Real.instLT (@OfNat.ofNat.{0} Real (nat_lit 0) (@Zero.toOfNat0.{0} Real Real.instZero)) R → @LT.lt.{0} Real Real.instLT (@OfNat.ofNat.{0} Real (nat_lit 0) (@Zero.toOfNat0.{0} Real Real.instZero)) y → @LT.lt.{0} Real Real.instLT (@OfNat.ofNat.{0} Real (nat_lit 0) (@Zero.toOfNat0.{0} Real Real.instZero)) (@HMul.hMul.{0, 0, 0} Real Real Real (@instHMul.{0} Real Real.instMul) R y)) (And (@LT.lt.{0} Real Real.instLT (@OfNat.ofNat.{0} Real (nat_lit 0) (@Zero.toOfNat0.{0} Real Real.instZero)) R → @LT.lt.{0} Real Real.instLT y (@OfNat.ofNat.{0} Real (nat_lit 0) (@Zero.toOfNat0.{0} Real Real.instZero)) → @LT.lt.{0} Real Real.instLT (@HMul.hMul.{0, 0, 0} Real Real Real (@instHMul.{0} Real Real.instMul) R y) (@OfNat.ofNat.{0} Real (nat_lit 0) (@Zero.toOfNat0.{0} Real Real.instZero))) (And (@LT.lt.{0} Real Real.instLT R (@OfNat.ofNat.{0} Real (nat_lit 0) (@Zero.toOfNat0.{0} Real Real.instZero)) → @LT.lt.{0} Real Real.instLT (@OfNat.ofNat.{0} Real (nat_lit 0) (@Zero.toOfNat0.{0} Real Real.instZero)) y → @LT.lt.{0} Real Real.instLT (@HMul.hMul.{0, 0, 0} Real Real Real (@instHMul.{0} Real Real.instMul) R y) (@OfNat.ofNat.{0} Real (nat_lit 0) (@Zero.toOfNat0.{0} Real Real.instZero))) (And (@LT.lt.{0} Real Real.instLT R (@OfNat.ofNat.{0} Real (nat_lit 0) (@Zero.toOfNat0.{0} Real Real.instZero)) → @LT.lt.{0} Real Real.instLT y (@OfNat.ofNat.{0} Real (nat_lit 0) (@Zero.toOfNat0.{0} Real Real.instZero)) → @LT.lt.{0} Real Real.instLT (@OfNat.ofNat.{0} Real (nat_lit 0) (@Zero.toOfNat0.{0} Real Real.instZero)) (@HMul.hMul.{0, 0, 0} Real Real Real (@instHMul.{0} Real Real.instMul) R y)) (And (@LE.le.{0} Real Real.instLE (@OfNat.ofNat.{0} Real (nat_lit 0) (@Zero.toOfNat0.{0} Real Real.instZero)) R → @LE.le.{0} Real Real.instLE (@OfNat.ofNat.{0} Real (nat_lit 0) (@Zero.toOfNat0.{0} Real Real.instZero)) y → @LE.le.{0} Real Real.instLE (@OfNat.ofNat.{0} Real (nat_lit 0) (@Zero.toOfNat0.{0} Real Real.instZero)) (@HMul.hMul.{0, 0, 0} Real Real Real (@instHMul.{0} Real Real.instMul) R y)) (And (@LE.le.{0} Real Real.instLE (@OfNat.ofNat.{0} Real (nat_lit 0) (@Zero.toOfNat0.{0} Real Real.instZero)) R → @LE.le.{0} Real Real.instLE y (@OfNat.ofNat.{0} Real (nat_lit 0) (@Zero.toOfNat0.{0} Real Real.instZero)) → @LE.le.{0} Real Real.instLE (@HMul.hMul.{0, 0, 0} Real Real Real (@instHMul.{0} Real Real.instMul) R y) (@OfNat.ofNat.{0} Real (nat_lit 0) (@Zero.toOfNat0.{0} Real Real.instZero))) (And (@LE.le.{0} Real Real.instLE R (@OfNat.ofNat.{0} Real (nat_lit 0) (@Zero.toOfNat0.{0} Real Real.instZero)) → @LE.le.{0} Real Real.instLE (@OfNat.ofNat.{0} Real (nat_lit 0) (@Zero.toOfNat0.{0} Real Real.instZero)) y → @LE.le.{0} Real Real.instLE (@HMul.hMul.{0, 0, 0} Real Real Real (@instHMul.{0} Real Real.instMul) R y) (@OfNat.ofNat.{0} Real (nat_lit 0) (@Zero.toOfNat0.{0} Real Real.instZero))) (And (@LE.le.{0} Real Real.instLE R (@OfNat.ofNat.{0} Real (nat_lit 0) (@Zero.toOfNat0.{0} Real Real.instZero)) → @LE.le.{0} Real Real.instLE y (@OfNat.ofNat.{0} Real (nat_lit 0) (@Zero.toOfNat0.{0} Real Real.instZero)) → @LE.le.{0} Real Real.instLE (@OfNat.ofNat.{0} Real (nat_lit 0) (@Zero.toOfNat0.{0} Real Real.instZero)) (@HMul.hMul.{0, 0, 0} Real Real Real (@instHMul.{0} Real Real.instMul) R y)) (And (@LE.le.{0} Real Real.instLE (@OfNat.ofNat.{0} Real (nat_lit 0) (@Zero.toOfNat0.{0} Real Real.instZero)) R → @LE.le.{0} Real Real.instLE R (@OfNat.ofNat.{0} Real (nat_lit 0) (@Zero.toOfNat0.{0} Real Real.instZero)) → @Eq.{1} Real (@HMul.hMul.{0, 0, 0} Real Real Real (@instHMul.{0} Real Real.instMul) R y) (@OfNat.ofNat.{0} Real (nat_lit 0) (@Zero.toOfNat0.{0} Real Real.instZero))) (And (@LE.le.{0} Real Real.instLE (@OfNat.ofNat.{0} Real (nat_lit 0) (@Zero.toOfNat0.{0} Real Real.instZero)) y → @LE.le.{0} Real Real.instLE y (@OfNat.ofNat.{0} Real (nat_lit 0) (@Zero.toOfNat0.{0} Real Real.instZero)) → @Eq.{1} Real (@HMul.hMul.{0, 0, 0} Real Real Real (@instHMul.{0} Real Real.instMul) R y) (@OfNat.ofNat.{0} Real (nat_lit 0) (@Zero.toOfNat0.{0} Real Real.instZero))) (And (@LT.lt.{0} Real Real.instLT (@OfNat.ofNat.{0} Real (nat_lit 0) (@Zero.toOfNat0.{0} Real Real.instZero)) (@HMul.hMul.{0, 0, 0} Real Real Real (@instHMul.{0} Real Real.instMul) R y) → @Eq.{1} Real (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.true (@HMul.hMul.{0, 0, 0} Real Real Real (@instHMul.{0} Real Real.instMul) R y)) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.add (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.true R) (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.true y))) (@LT.lt.{0} Real Real.instLT (@HMul.hMul.{0, 0, 0} Real Real Real (@instHMul.{0} Real Real.instMul) R y) (@OfNat.ofNat.{0} Real (nat_lit 0) (@Zero.toOfNat0.{0} Real Real.instZero)) → @Eq.{1} Real (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.true (@HMul.hMul.{0, 0, 0} Real Real Real (@instHMul.{0} Real Real.instMul) R y)) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.add (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.true R) (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.true y))))))))))))) :=
  fun (R : Real) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Rules.mul_rules Bool.true R

omit [Fintype I] in
theorem ec76064_2162_1_145 :
    ∀ (x y : Real), @LT.lt.{0} Real Real.instLT (@OfNat.ofNat.{0} Real (nat_lit 0) (@Zero.toOfNat0.{0} Real Real.instZero)) (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.sgn Bool.false x) → @LE.le.{0} Real Real.instLE (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.swell (nat_lit 0) (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.sgn Bool.false x)) (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.swell (nat_lit 1) (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.sgn Bool.false y)) → @LE.le.{0} Real Real.instLE (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.amount Bool.true (nat_lit 0) x) (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.amount Bool.true (nat_lit 1) y) :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Rules.compareLe Bool.true Bool.false Bool.false (nat_lit 0) (nat_lit 1)

omit [Fintype I] in
theorem ec76064_2162_1_222 :
    ∀ (R : Real), @Eq.{1} Real (@HAdd.hAdd.{0, 0, 0} Real Real Real (@instHAdd.{0} Real Real.instAdd) R ec76064_2162_1_150) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.add R ec76064_2162_1_150) :=
  fun (R : Real) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Rules.add_rule R ec76064_2162_1_150

omit [Fintype I] in
theorem ec76064_2162_1_241 :
    ∀ (M : Real), @Eq.{1} Real (@HAdd.hAdd.{0, 0, 0} Real Real Real (@instHAdd.{0} Real Real.instAdd) M ec76064_2162_1_150) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.add M ec76064_2162_1_150) :=
  fun (M : Real) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Rules.add_rule M ec76064_2162_1_150

omit [Fintype I] in
@[reducible] noncomputable def ec76064_2162_1_581 :
    Real → Real :=
  fun (R : Real) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale (nat_lit 16) (ec76064_2162_1_540 R)

omit [Fintype I] in
theorem ec76064_2162_1_611 :
    ∀ (M y : Real), @LT.lt.{0} Real Real.instLT (@OfNat.ofNat.{0} Real (nat_lit 0) (@Zero.toOfNat0.{0} Real Real.instZero)) (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.sgn Bool.false (ec76064_2162_1_490 M)) → @LE.le.{0} Real Real.instLE (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.swell (nat_lit 0) (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.sgn Bool.false (ec76064_2162_1_490 M))) (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.swell (nat_lit 1) (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.sgn Bool.false y)) → @LE.le.{0} Real Real.instLE (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.amount Bool.true (nat_lit 0) (ec76064_2162_1_490 M)) (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.amount Bool.true (nat_lit 1) y) :=
  fun (M : Real) ↦ ec76064_2162_1_145 (ec76064_2162_1_490 M)

omit [Fintype I] in
@[reducible] noncomputable def ec76064_2162_1_650 :
    Real → Real :=
  fun (K : Real) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale (nat_lit 16) (ec76064_2162_1_613 K)

omit [Fintype I] in
@[reducible] noncomputable def ec76064_2162_1_669 :
    Real :=
  OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale (nat_lit 1) ec76064_2162_1_634

omit [Fintype I] in
@[reducible] noncomputable def ec76064_2162_1_702 :
    Real → Real :=
  fun (K : Real) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale (nat_lit 16) (ec76064_2162_1_660 K)

omit [Fintype I] in
@[reducible] noncomputable def ec76064_2162_1_726 :
    Real → Real :=
  fun (M : Real) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.add (ec76064_2162_1_43 M) ec76064_2162_1_669

omit [Fintype I] in
@[reducible] noncomputable def ec76064_2162_1_780 :
    Real :=
  OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.add ec76064_2162_1_251 ec76064_2162_1_669

omit [Fintype I] in
theorem ec76064_2162_1_846 :
    ∀ (c : Real), @LE.le.{0} Real Real.instLE OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.zero ec76064_2162_1_819 → @LT.lt.{0} Real Real.instLT ec76064_2162_1_819 c → @LT.lt.{0} Real Real.instLT OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.zero c :=
  OAI.NumberTheory.Transcendence.Arith.Scl.chainWS OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.zero ec76064_2162_1_819

omit [Fintype I] in
@[reducible] noncomputable def ec76064_2162_1_892 :
    Real → Real :=
  fun (R : Real) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.add (ec76064_2162_1_540 R) ec76064_2162_1_669

omit [Fintype I] in
theorem ec76064_2162_1_1048 :
    ∀ (K b R : Real), @Eq.{1} Real (@HSub.hSub.{0, 0, 0} Real Real Real (@instHSub.{0} Real Real.instSub) (ec76064_2162_1_1029 K b R) R) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.add (ec76064_2162_1_1029 K b R) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg R)) :=
  fun (K b R : Real) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Rules.sub_rule (ec76064_2162_1_1029 K b R) R

omit [Fintype I] in
theorem ec76064_2162_1_1190 :
    OAI.NumberTheory.Transcendence.Arith.Scl.Rules.Scale (@HMul.hMul.{0, 0, 0} Real Real Real (@instHMul.{0} Real Real.instMul) ec76064_2162_1_150 ec76064_2162_1_648) (@OfNat.ofNat.{0} Real (nat_lit 1) (@One.toOfNat1.{0} Real Real.instOne)) (@bne.{0} Bool (@instBEqOfDecidableEq.{0} Bool instDecidableEqBool) Bool.false Bool.false) (@HMul.hMul.{0, 0, 0} Nat Nat Nat (@instHMul.{0} Nat instMulNat) (nat_lit 1) (nat_lit 1)) (@HMul.hMul.{0, 0, 0} Nat Nat Nat (@instHMul.{0} Nat instMulNat) (nat_lit 1) (nat_lit 2)) :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Rules.Scale.mul ec76064_2162_1_150 ec76064_2162_1_648 Bool.false (nat_lit 1) (nat_lit 1) Bool.false (nat_lit 1) (nat_lit 2) OAI.NumberTheory.Transcendence.Arith.Scl.Rules.Scale.one (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.Scale.inv ec76064_2162_1_596 Bool.false (nat_lit 2) (nat_lit 1) (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.Scale.nat (nat_lit 2)))

omit [Fintype I] in
theorem ec76064_2162_1_1218 :
    ∀ (K b R : Real), @Eq.{1} Real (@HAdd.hAdd.{0, 0, 0} Real Real Real (@instHAdd.{0} Real Real.instAdd) (ec76064_2162_1_1029 K b R) (ec76064_2162_1_491 R)) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.add (ec76064_2162_1_1029 K b R) (ec76064_2162_1_491 R)) :=
  fun (K b R : Real) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Rules.add_rule (ec76064_2162_1_1029 K b R) (ec76064_2162_1_491 R)

omit [Fintype I] in
@[reducible] noncomputable def ec76064_2162_1_1290 :
    Real → Real → Real → Real :=
  fun (K b R : Real) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale (nat_lit 16) (ec76064_2162_1_1276 K b R)

omit [Fintype I] in
theorem ec76064_2162_1_1299 :
    ∀ (K b R : Real), And (@LE.le.{0} Real Real.instLE R (@OfNat.ofNat.{0} Real (nat_lit 0) (@Zero.toOfNat0.{0} Real Real.instZero)) → @LE.le.{0} Real Real.instLE (@OfNat.ofNat.{0} Real (nat_lit 0) (@Zero.toOfNat0.{0} Real Real.instZero)) (ec76064_2162_1_1256 K b) → @LE.le.{0} Real Real.instLE (@HMul.hMul.{0, 0, 0} Real Real Real (@instHMul.{0} Real Real.instMul) R (ec76064_2162_1_1256 K b)) (@OfNat.ofNat.{0} Real (nat_lit 0) (@Zero.toOfNat0.{0} Real Real.instZero))) (And (@LE.le.{0} Real Real.instLE R (@OfNat.ofNat.{0} Real (nat_lit 0) (@Zero.toOfNat0.{0} Real Real.instZero)) → @LE.le.{0} Real Real.instLE (ec76064_2162_1_1256 K b) (@OfNat.ofNat.{0} Real (nat_lit 0) (@Zero.toOfNat0.{0} Real Real.instZero)) → @LE.le.{0} Real Real.instLE (@OfNat.ofNat.{0} Real (nat_lit 0) (@Zero.toOfNat0.{0} Real Real.instZero)) (@HMul.hMul.{0, 0, 0} Real Real Real (@instHMul.{0} Real Real.instMul) R (ec76064_2162_1_1256 K b))) (And (@LE.le.{0} Real Real.instLE (@OfNat.ofNat.{0} Real (nat_lit 0) (@Zero.toOfNat0.{0} Real Real.instZero)) R → @LE.le.{0} Real Real.instLE R (@OfNat.ofNat.{0} Real (nat_lit 0) (@Zero.toOfNat0.{0} Real Real.instZero)) → @Eq.{1} Real (@HMul.hMul.{0, 0, 0} Real Real Real (@instHMul.{0} Real Real.instMul) R (ec76064_2162_1_1256 K b)) (@OfNat.ofNat.{0} Real (nat_lit 0) (@Zero.toOfNat0.{0} Real Real.instZero))) (And (@LE.le.{0} Real Real.instLE (@OfNat.ofNat.{0} Real (nat_lit 0) (@Zero.toOfNat0.{0} Real Real.instZero)) (ec76064_2162_1_1256 K b) → @LE.le.{0} Real Real.instLE (ec76064_2162_1_1256 K b) (@OfNat.ofNat.{0} Real (nat_lit 0) (@Zero.toOfNat0.{0} Real Real.instZero)) → @Eq.{1} Real (@HMul.hMul.{0, 0, 0} Real Real Real (@instHMul.{0} Real Real.instMul) R (ec76064_2162_1_1256 K b)) (@OfNat.ofNat.{0} Real (nat_lit 0) (@Zero.toOfNat0.{0} Real Real.instZero))) (And (@LT.lt.{0} Real Real.instLT (@OfNat.ofNat.{0} Real (nat_lit 0) (@Zero.toOfNat0.{0} Real Real.instZero)) (@HMul.hMul.{0, 0, 0} Real Real Real (@instHMul.{0} Real Real.instMul) R (ec76064_2162_1_1256 K b)) → @Eq.{1} Real (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.true (@HMul.hMul.{0, 0, 0} Real Real Real (@instHMul.{0} Real Real.instMul) R (ec76064_2162_1_1256 K b))) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.add (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.true R) (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.true (ec76064_2162_1_1256 K b)))) (@LT.lt.{0} Real Real.instLT (@HMul.hMul.{0, 0, 0} Real Real Real (@instHMul.{0} Real Real.instMul) R (ec76064_2162_1_1256 K b)) (@OfNat.ofNat.{0} Real (nat_lit 0) (@Zero.toOfNat0.{0} Real Real.instZero)) → @Eq.{1} Real (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.true (@HMul.hMul.{0, 0, 0} Real Real Real (@instHMul.{0} Real Real.instMul) R (ec76064_2162_1_1256 K b))) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.add (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.true R) (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.true (ec76064_2162_1_1256 K b)))))))) :=
  fun (K b R : Real) ↦ (ec76064_2162_1_31 R (ec76064_2162_1_1256 K b)).2.2.2.2.2.2

omit [Fintype I] in
theorem ec76064_2162_1_1346 :
    ∀ (K b R M : Real), And (@LT.lt.{0} Real Real.instLT (@OfNat.ofNat.{0} Real (nat_lit 0) (@Zero.toOfNat0.{0} Real Real.instZero)) (ec76064_2162_1_490 M) → @LT.lt.{0} Real Real.instLT (@OfNat.ofNat.{0} Real (nat_lit 0) (@Zero.toOfNat0.{0} Real Real.instZero)) (ec76064_2162_1_1255 K b R) → @LT.lt.{0} Real Real.instLT (@OfNat.ofNat.{0} Real (nat_lit 0) (@Zero.toOfNat0.{0} Real Real.instZero)) (@HMul.hMul.{0, 0, 0} Real Real Real (@instHMul.{0} Real Real.instMul) (ec76064_2162_1_490 M) (ec76064_2162_1_1255 K b R))) (And (@LT.lt.{0} Real Real.instLT (@OfNat.ofNat.{0} Real (nat_lit 0) (@Zero.toOfNat0.{0} Real Real.instZero)) (ec76064_2162_1_490 M) → @LT.lt.{0} Real Real.instLT (ec76064_2162_1_1255 K b R) (@OfNat.ofNat.{0} Real (nat_lit 0) (@Zero.toOfNat0.{0} Real Real.instZero)) → @LT.lt.{0} Real Real.instLT (@HMul.hMul.{0, 0, 0} Real Real Real (@instHMul.{0} Real Real.instMul) (ec76064_2162_1_490 M) (ec76064_2162_1_1255 K b R)) (@OfNat.ofNat.{0} Real (nat_lit 0) (@Zero.toOfNat0.{0} Real Real.instZero))) (And (@LT.lt.{0} Real Real.instLT (ec76064_2162_1_490 M) (@OfNat.ofNat.{0} Real (nat_lit 0) (@Zero.toOfNat0.{0} Real Real.instZero)) → @LT.lt.{0} Real Real.instLT (@OfNat.ofNat.{0} Real (nat_lit 0) (@Zero.toOfNat0.{0} Real Real.instZero)) (ec76064_2162_1_1255 K b R) → @LT.lt.{0} Real Real.instLT (@HMul.hMul.{0, 0, 0} Real Real Real (@instHMul.{0} Real Real.instMul) (ec76064_2162_1_490 M) (ec76064_2162_1_1255 K b R)) (@OfNat.ofNat.{0} Real (nat_lit 0) (@Zero.toOfNat0.{0} Real Real.instZero))) (And (@LT.lt.{0} Real Real.instLT (ec76064_2162_1_490 M) (@OfNat.ofNat.{0} Real (nat_lit 0) (@Zero.toOfNat0.{0} Real Real.instZero)) → @LT.lt.{0} Real Real.instLT (ec76064_2162_1_1255 K b R) (@OfNat.ofNat.{0} Real (nat_lit 0) (@Zero.toOfNat0.{0} Real Real.instZero)) → @LT.lt.{0} Real Real.instLT (@OfNat.ofNat.{0} Real (nat_lit 0) (@Zero.toOfNat0.{0} Real Real.instZero)) (@HMul.hMul.{0, 0, 0} Real Real Real (@instHMul.{0} Real Real.instMul) (ec76064_2162_1_490 M) (ec76064_2162_1_1255 K b R))) (And (@LE.le.{0} Real Real.instLE (@OfNat.ofNat.{0} Real (nat_lit 0) (@Zero.toOfNat0.{0} Real Real.instZero)) (ec76064_2162_1_490 M) → @LE.le.{0} Real Real.instLE (@OfNat.ofNat.{0} Real (nat_lit 0) (@Zero.toOfNat0.{0} Real Real.instZero)) (ec76064_2162_1_1255 K b R) → @LE.le.{0} Real Real.instLE (@OfNat.ofNat.{0} Real (nat_lit 0) (@Zero.toOfNat0.{0} Real Real.instZero)) (@HMul.hMul.{0, 0, 0} Real Real Real (@instHMul.{0} Real Real.instMul) (ec76064_2162_1_490 M) (ec76064_2162_1_1255 K b R))) (And (@LE.le.{0} Real Real.instLE (@OfNat.ofNat.{0} Real (nat_lit 0) (@Zero.toOfNat0.{0} Real Real.instZero)) (ec76064_2162_1_490 M) → @LE.le.{0} Real Real.instLE (ec76064_2162_1_1255 K b R) (@OfNat.ofNat.{0} Real (nat_lit 0) (@Zero.toOfNat0.{0} Real Real.instZero)) → @LE.le.{0} Real Real.instLE (@HMul.hMul.{0, 0, 0} Real Real Real (@instHMul.{0} Real Real.instMul) (ec76064_2162_1_490 M) (ec76064_2162_1_1255 K b R)) (@OfNat.ofNat.{0} Real (nat_lit 0) (@Zero.toOfNat0.{0} Real Real.instZero))) (And (@LE.le.{0} Real Real.instLE (ec76064_2162_1_490 M) (@OfNat.ofNat.{0} Real (nat_lit 0) (@Zero.toOfNat0.{0} Real Real.instZero)) → @LE.le.{0} Real Real.instLE (@OfNat.ofNat.{0} Real (nat_lit 0) (@Zero.toOfNat0.{0} Real Real.instZero)) (ec76064_2162_1_1255 K b R) → @LE.le.{0} Real Real.instLE (@HMul.hMul.{0, 0, 0} Real Real Real (@instHMul.{0} Real Real.instMul) (ec76064_2162_1_490 M) (ec76064_2162_1_1255 K b R)) (@OfNat.ofNat.{0} Real (nat_lit 0) (@Zero.toOfNat0.{0} Real Real.instZero))) (And (@LE.le.{0} Real Real.instLE (ec76064_2162_1_490 M) (@OfNat.ofNat.{0} Real (nat_lit 0) (@Zero.toOfNat0.{0} Real Real.instZero)) → @LE.le.{0} Real Real.instLE (ec76064_2162_1_1255 K b R) (@OfNat.ofNat.{0} Real (nat_lit 0) (@Zero.toOfNat0.{0} Real Real.instZero)) → @LE.le.{0} Real Real.instLE (@OfNat.ofNat.{0} Real (nat_lit 0) (@Zero.toOfNat0.{0} Real Real.instZero)) (@HMul.hMul.{0, 0, 0} Real Real Real (@instHMul.{0} Real Real.instMul) (ec76064_2162_1_490 M) (ec76064_2162_1_1255 K b R))) (And (@LE.le.{0} Real Real.instLE (@OfNat.ofNat.{0} Real (nat_lit 0) (@Zero.toOfNat0.{0} Real Real.instZero)) (ec76064_2162_1_490 M) → @LE.le.{0} Real Real.instLE (ec76064_2162_1_490 M) (@OfNat.ofNat.{0} Real (nat_lit 0) (@Zero.toOfNat0.{0} Real Real.instZero)) → @Eq.{1} Real (@HMul.hMul.{0, 0, 0} Real Real Real (@instHMul.{0} Real Real.instMul) (ec76064_2162_1_490 M) (ec76064_2162_1_1255 K b R)) (@OfNat.ofNat.{0} Real (nat_lit 0) (@Zero.toOfNat0.{0} Real Real.instZero))) (And (@LE.le.{0} Real Real.instLE (@OfNat.ofNat.{0} Real (nat_lit 0) (@Zero.toOfNat0.{0} Real Real.instZero)) (ec76064_2162_1_1255 K b R) → @LE.le.{0} Real Real.instLE (ec76064_2162_1_1255 K b R) (@OfNat.ofNat.{0} Real (nat_lit 0) (@Zero.toOfNat0.{0} Real Real.instZero)) → @Eq.{1} Real (@HMul.hMul.{0, 0, 0} Real Real Real (@instHMul.{0} Real Real.instMul) (ec76064_2162_1_490 M) (ec76064_2162_1_1255 K b R)) (@OfNat.ofNat.{0} Real (nat_lit 0) (@Zero.toOfNat0.{0} Real Real.instZero))) (And (@LT.lt.{0} Real Real.instLT (@OfNat.ofNat.{0} Real (nat_lit 0) (@Zero.toOfNat0.{0} Real Real.instZero)) (@HMul.hMul.{0, 0, 0} Real Real Real (@instHMul.{0} Real Real.instMul) (ec76064_2162_1_490 M) (ec76064_2162_1_1255 K b R)) → @Eq.{1} Real (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.true (@HMul.hMul.{0, 0, 0} Real Real Real (@instHMul.{0} Real Real.instMul) (ec76064_2162_1_490 M) (ec76064_2162_1_1255 K b R))) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.add (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.true (ec76064_2162_1_490 M)) (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.true (ec76064_2162_1_1255 K b R)))) (@LT.lt.{0} Real Real.instLT (@HMul.hMul.{0, 0, 0} Real Real Real (@instHMul.{0} Real Real.instMul) (ec76064_2162_1_490 M) (ec76064_2162_1_1255 K b R)) (@OfNat.ofNat.{0} Real (nat_lit 0) (@Zero.toOfNat0.{0} Real Real.instZero)) → @Eq.{1} Real (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.true (@HMul.hMul.{0, 0, 0} Real Real Real (@instHMul.{0} Real Real.instMul) (ec76064_2162_1_490 M) (ec76064_2162_1_1255 K b R))) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.add (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.true (ec76064_2162_1_490 M)) (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.true (ec76064_2162_1_1255 K b R)))))))))))))) :=
  fun (K b R M : Real) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Rules.mul_rules Bool.true (ec76064_2162_1_490 M) (ec76064_2162_1_1255 K b R)

omit [Fintype I] in
@[reducible] noncomputable def ec76064_2162_1_1387 :
    Real → Real → Real → Real → Real :=
  fun (K b R M : Real) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale (nat_lit 16) (ec76064_2162_1_1379 K b R M)

omit [Fintype I] in
theorem ec76064_2162_1_1398 :
    @Eq.{1} Real (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.true ec76064_2162_1_819) (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.Scale.K Bool.true (nat_lit 1) (nat_lit 2)) :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Rules.Scale.liftUnit Bool.true ec76064_2162_1_819 Bool.false (nat_lit 1) (nat_lit 2) ec76064_2162_1_1190

omit [Fintype I] in
theorem ec76064_2162_1_1411 :
    @Eq.{1} Real (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.Scale.coeff (@HAdd.hAdd.{0, 0, 0} Nat Nat Nat (@instHAdd.{0} Nat instAddNat) (nat_lit 1) (@OfNat.ofNat.{0} Nat (nat_lit 1) (instOfNatNat (nat_lit 1)))) ec76064_2162_1_819) (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.sgn Bool.false (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.Scale.coeff (nat_lit 1) ec76064_2162_1_150)) :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Rules.Scale.linear ec76064_2162_1_819 ec76064_2162_1_150 Bool.false (nat_lit 1) (nat_lit 1) ec76064_2162_1_1190

omit [Fintype I] in
@[reducible] noncomputable def ec76064_2162_1_1428 :
    Real → Real → Real → Real :=
  fun (K b R : Real) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.add (ec76064_2162_1_1276 K b R) (ec76064_2162_1_827 K)

omit [Fintype I] in
theorem ec76064_2162_1_1488 :
    ∀ (K b R M : Real), And (@LE.le.{0} Real Real.instLE (ec76064_2162_1_1430 K b R) (@OfNat.ofNat.{0} Real (nat_lit 0) (@Zero.toOfNat0.{0} Real Real.instZero)) → @LE.le.{0} Real Real.instLE (@OfNat.ofNat.{0} Real (nat_lit 0) (@Zero.toOfNat0.{0} Real Real.instZero)) (ec76064_2162_1_490 M) → @LE.le.{0} Real Real.instLE (@HMul.hMul.{0, 0, 0} Real Real Real (@instHMul.{0} Real Real.instMul) (ec76064_2162_1_1430 K b R) (ec76064_2162_1_490 M)) (@OfNat.ofNat.{0} Real (nat_lit 0) (@Zero.toOfNat0.{0} Real Real.instZero))) (And (@LE.le.{0} Real Real.instLE (ec76064_2162_1_1430 K b R) (@OfNat.ofNat.{0} Real (nat_lit 0) (@Zero.toOfNat0.{0} Real Real.instZero)) → @LE.le.{0} Real Real.instLE (ec76064_2162_1_490 M) (@OfNat.ofNat.{0} Real (nat_lit 0) (@Zero.toOfNat0.{0} Real Real.instZero)) → @LE.le.{0} Real Real.instLE (@OfNat.ofNat.{0} Real (nat_lit 0) (@Zero.toOfNat0.{0} Real Real.instZero)) (@HMul.hMul.{0, 0, 0} Real Real Real (@instHMul.{0} Real Real.instMul) (ec76064_2162_1_1430 K b R) (ec76064_2162_1_490 M))) (And (@LE.le.{0} Real Real.instLE (@OfNat.ofNat.{0} Real (nat_lit 0) (@Zero.toOfNat0.{0} Real Real.instZero)) (ec76064_2162_1_1430 K b R) → @LE.le.{0} Real Real.instLE (ec76064_2162_1_1430 K b R) (@OfNat.ofNat.{0} Real (nat_lit 0) (@Zero.toOfNat0.{0} Real Real.instZero)) → @Eq.{1} Real (@HMul.hMul.{0, 0, 0} Real Real Real (@instHMul.{0} Real Real.instMul) (ec76064_2162_1_1430 K b R) (ec76064_2162_1_490 M)) (@OfNat.ofNat.{0} Real (nat_lit 0) (@Zero.toOfNat0.{0} Real Real.instZero))) (And (@LE.le.{0} Real Real.instLE (@OfNat.ofNat.{0} Real (nat_lit 0) (@Zero.toOfNat0.{0} Real Real.instZero)) (ec76064_2162_1_490 M) → @LE.le.{0} Real Real.instLE (ec76064_2162_1_490 M) (@OfNat.ofNat.{0} Real (nat_lit 0) (@Zero.toOfNat0.{0} Real Real.instZero)) → @Eq.{1} Real (@HMul.hMul.{0, 0, 0} Real Real Real (@instHMul.{0} Real Real.instMul) (ec76064_2162_1_1430 K b R) (ec76064_2162_1_490 M)) (@OfNat.ofNat.{0} Real (nat_lit 0) (@Zero.toOfNat0.{0} Real Real.instZero))) (And (@LT.lt.{0} Real Real.instLT (@OfNat.ofNat.{0} Real (nat_lit 0) (@Zero.toOfNat0.{0} Real Real.instZero)) (@HMul.hMul.{0, 0, 0} Real Real Real (@instHMul.{0} Real Real.instMul) (ec76064_2162_1_1430 K b R) (ec76064_2162_1_490 M)) → @Eq.{1} Real (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.true (@HMul.hMul.{0, 0, 0} Real Real Real (@instHMul.{0} Real Real.instMul) (ec76064_2162_1_1430 K b R) (ec76064_2162_1_490 M))) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.add (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.true (ec76064_2162_1_1430 K b R)) (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.true (ec76064_2162_1_490 M)))) (@LT.lt.{0} Real Real.instLT (@HMul.hMul.{0, 0, 0} Real Real Real (@instHMul.{0} Real Real.instMul) (ec76064_2162_1_1430 K b R) (ec76064_2162_1_490 M)) (@OfNat.ofNat.{0} Real (nat_lit 0) (@Zero.toOfNat0.{0} Real Real.instZero)) → @Eq.{1} Real (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.true (@HMul.hMul.{0, 0, 0} Real Real Real (@instHMul.{0} Real Real.instMul) (ec76064_2162_1_1430 K b R) (ec76064_2162_1_490 M))) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.add (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.true (ec76064_2162_1_1430 K b R)) (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.true (ec76064_2162_1_490 M)))))))) :=
  fun (K b R M : Real) ↦ (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.mul_rules Bool.true (ec76064_2162_1_1430 K b R) (ec76064_2162_1_490 M)).2.2.2.2.2.2

omit [Fintype I] in
@[reducible] noncomputable def ec76064_2162_1_1494 :
    Real → Real → Real → Real → Real :=
  fun (K b R M : Real) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.add (ec76064_2162_1_1437 K b R) (ec76064_2162_1_546 M)

omit [Fintype I] in
@[reducible] noncomputable def ec76064_2162_1_2695 :
    Real → Real → Real :=
  fun (K b : Real) ↦ ec76064_2162_1_1256 K b

omit [Fintype I] in
@[reducible] noncomputable def ec76064_2162_1_2706 :
    Real → Real → Real → Real :=
  fun (K b R : Real) ↦ ec76064_2162_1_1312 K b R

omit [Fintype I] in
theorem ec76064_2162_1_2710 :
    ∀ (K b R : Real), And (@LE.le.{0} Real Real.instLE R (@OfNat.ofNat.{0} Real (nat_lit 0) (@Zero.toOfNat0.{0} Real Real.instZero)) → @LE.le.{0} Real Real.instLE (@OfNat.ofNat.{0} Real (nat_lit 0) (@Zero.toOfNat0.{0} Real Real.instZero)) (ec76064_2162_1_1256 K b) → @LE.le.{0} Real Real.instLE (@HMul.hMul.{0, 0, 0} Real Real Real (@instHMul.{0} Real Real.instMul) R (ec76064_2162_1_1256 K b)) (@OfNat.ofNat.{0} Real (nat_lit 0) (@Zero.toOfNat0.{0} Real Real.instZero))) (And (@LE.le.{0} Real Real.instLE R (@OfNat.ofNat.{0} Real (nat_lit 0) (@Zero.toOfNat0.{0} Real Real.instZero)) → @LE.le.{0} Real Real.instLE (ec76064_2162_1_1256 K b) (@OfNat.ofNat.{0} Real (nat_lit 0) (@Zero.toOfNat0.{0} Real Real.instZero)) → @LE.le.{0} Real Real.instLE (@OfNat.ofNat.{0} Real (nat_lit 0) (@Zero.toOfNat0.{0} Real Real.instZero)) (@HMul.hMul.{0, 0, 0} Real Real Real (@instHMul.{0} Real Real.instMul) R (ec76064_2162_1_1256 K b))) (And (@LE.le.{0} Real Real.instLE (@OfNat.ofNat.{0} Real (nat_lit 0) (@Zero.toOfNat0.{0} Real Real.instZero)) R → @LE.le.{0} Real Real.instLE R (@OfNat.ofNat.{0} Real (nat_lit 0) (@Zero.toOfNat0.{0} Real Real.instZero)) → @Eq.{1} Real (@HMul.hMul.{0, 0, 0} Real Real Real (@instHMul.{0} Real Real.instMul) R (ec76064_2162_1_1256 K b)) (@OfNat.ofNat.{0} Real (nat_lit 0) (@Zero.toOfNat0.{0} Real Real.instZero))) (And (@LE.le.{0} Real Real.instLE (@OfNat.ofNat.{0} Real (nat_lit 0) (@Zero.toOfNat0.{0} Real Real.instZero)) (ec76064_2162_1_1256 K b) → @LE.le.{0} Real Real.instLE (ec76064_2162_1_1256 K b) (@OfNat.ofNat.{0} Real (nat_lit 0) (@Zero.toOfNat0.{0} Real Real.instZero)) → @Eq.{1} Real (@HMul.hMul.{0, 0, 0} Real Real Real (@instHMul.{0} Real Real.instMul) R (ec76064_2162_1_1256 K b)) (@OfNat.ofNat.{0} Real (nat_lit 0) (@Zero.toOfNat0.{0} Real Real.instZero))) (And (@LT.lt.{0} Real Real.instLT (@OfNat.ofNat.{0} Real (nat_lit 0) (@Zero.toOfNat0.{0} Real Real.instZero)) (@HMul.hMul.{0, 0, 0} Real Real Real (@instHMul.{0} Real Real.instMul) R (ec76064_2162_1_1256 K b)) → @Eq.{1} Real (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.true (@HMul.hMul.{0, 0, 0} Real Real Real (@instHMul.{0} Real Real.instMul) R (ec76064_2162_1_1256 K b))) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.add (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.true R) (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.true (ec76064_2162_1_1256 K b)))) (@LT.lt.{0} Real Real.instLT (@HMul.hMul.{0, 0, 0} Real Real Real (@instHMul.{0} Real Real.instMul) R (ec76064_2162_1_1256 K b)) (@OfNat.ofNat.{0} Real (nat_lit 0) (@Zero.toOfNat0.{0} Real Real.instZero)) → @Eq.{1} Real (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.true (@HMul.hMul.{0, 0, 0} Real Real Real (@instHMul.{0} Real Real.instMul) R (ec76064_2162_1_1256 K b))) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.add (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.true R) (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.true (ec76064_2162_1_1256 K b)))))))) :=
  fun (K b R : Real) ↦ ec76064_2162_1_1299 K b R

omit [Fintype I] in
@[reducible] noncomputable def ec76064_2162_1_2760 :
    Real → Real → Real → Real :=
  fun (K b R : Real) ↦ ec76064_2162_1_1290 K b R

omit [Fintype I] in
@[reducible] noncomputable def ec76064_2162_1_2763 :
    Real → Real → Real → Real :=
  fun (K b R : Real) ↦ ec76064_2162_1_1276 K b R

omit [Fintype I] in
@[reducible] noncomputable def ec76064_2162_1_2772 :
    Real → Real → Real → Real → Real :=
  fun (K b R M : Real) ↦ ec76064_2162_1_1387 K b R M

omit [Fintype I] in
@[reducible] noncomputable def ec76064_2162_1_2773 :
    Real → Real → Real → Real → Real :=
  fun (K b R M : Real) ↦ ec76064_2162_1_1379 K b R M

omit [Fintype I] in
@[reducible] noncomputable def ec76064_2162_1_2785 :
    Real → Real → Real → Real → Real :=
  fun (K b R M : Real) ↦ ec76064_2162_1_1465 K b R M

omit [Fintype I] in
@[reducible] noncomputable def ec76064_2162_1_2788 :
    Real → Real → Real → Real → Real :=
  fun (K b R M : Real) ↦ ec76064_2162_1_1511 K b R M

omit [Fintype I] in
theorem ec76064_2162_1_2794 :
    ∀ (K b R M : Real), And (@LE.le.{0} Real Real.instLE (ec76064_2162_1_1430 K b R) (@OfNat.ofNat.{0} Real (nat_lit 0) (@Zero.toOfNat0.{0} Real Real.instZero)) → @LE.le.{0} Real Real.instLE (@OfNat.ofNat.{0} Real (nat_lit 0) (@Zero.toOfNat0.{0} Real Real.instZero)) (ec76064_2162_1_490 M) → @LE.le.{0} Real Real.instLE (@HMul.hMul.{0, 0, 0} Real Real Real (@instHMul.{0} Real Real.instMul) (ec76064_2162_1_1430 K b R) (ec76064_2162_1_490 M)) (@OfNat.ofNat.{0} Real (nat_lit 0) (@Zero.toOfNat0.{0} Real Real.instZero))) (And (@LE.le.{0} Real Real.instLE (ec76064_2162_1_1430 K b R) (@OfNat.ofNat.{0} Real (nat_lit 0) (@Zero.toOfNat0.{0} Real Real.instZero)) → @LE.le.{0} Real Real.instLE (ec76064_2162_1_490 M) (@OfNat.ofNat.{0} Real (nat_lit 0) (@Zero.toOfNat0.{0} Real Real.instZero)) → @LE.le.{0} Real Real.instLE (@OfNat.ofNat.{0} Real (nat_lit 0) (@Zero.toOfNat0.{0} Real Real.instZero)) (@HMul.hMul.{0, 0, 0} Real Real Real (@instHMul.{0} Real Real.instMul) (ec76064_2162_1_1430 K b R) (ec76064_2162_1_490 M))) (And (@LE.le.{0} Real Real.instLE (@OfNat.ofNat.{0} Real (nat_lit 0) (@Zero.toOfNat0.{0} Real Real.instZero)) (ec76064_2162_1_1430 K b R) → @LE.le.{0} Real Real.instLE (ec76064_2162_1_1430 K b R) (@OfNat.ofNat.{0} Real (nat_lit 0) (@Zero.toOfNat0.{0} Real Real.instZero)) → @Eq.{1} Real (@HMul.hMul.{0, 0, 0} Real Real Real (@instHMul.{0} Real Real.instMul) (ec76064_2162_1_1430 K b R) (ec76064_2162_1_490 M)) (@OfNat.ofNat.{0} Real (nat_lit 0) (@Zero.toOfNat0.{0} Real Real.instZero))) (And (@LE.le.{0} Real Real.instLE (@OfNat.ofNat.{0} Real (nat_lit 0) (@Zero.toOfNat0.{0} Real Real.instZero)) (ec76064_2162_1_490 M) → @LE.le.{0} Real Real.instLE (ec76064_2162_1_490 M) (@OfNat.ofNat.{0} Real (nat_lit 0) (@Zero.toOfNat0.{0} Real Real.instZero)) → @Eq.{1} Real (@HMul.hMul.{0, 0, 0} Real Real Real (@instHMul.{0} Real Real.instMul) (ec76064_2162_1_1430 K b R) (ec76064_2162_1_490 M)) (@OfNat.ofNat.{0} Real (nat_lit 0) (@Zero.toOfNat0.{0} Real Real.instZero))) (And (@LT.lt.{0} Real Real.instLT (@OfNat.ofNat.{0} Real (nat_lit 0) (@Zero.toOfNat0.{0} Real Real.instZero)) (@HMul.hMul.{0, 0, 0} Real Real Real (@instHMul.{0} Real Real.instMul) (ec76064_2162_1_1430 K b R) (ec76064_2162_1_490 M)) → @Eq.{1} Real (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.true (@HMul.hMul.{0, 0, 0} Real Real Real (@instHMul.{0} Real Real.instMul) (ec76064_2162_1_1430 K b R) (ec76064_2162_1_490 M))) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.add (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.true (ec76064_2162_1_1430 K b R)) (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.true (ec76064_2162_1_490 M)))) (@LT.lt.{0} Real Real.instLT (@HMul.hMul.{0, 0, 0} Real Real Real (@instHMul.{0} Real Real.instMul) (ec76064_2162_1_1430 K b R) (ec76064_2162_1_490 M)) (@OfNat.ofNat.{0} Real (nat_lit 0) (@Zero.toOfNat0.{0} Real Real.instZero)) → @Eq.{1} Real (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.true (@HMul.hMul.{0, 0, 0} Real Real Real (@instHMul.{0} Real Real.instMul) (ec76064_2162_1_1430 K b R) (ec76064_2162_1_490 M))) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.add (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.true (ec76064_2162_1_1430 K b R)) (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.true (ec76064_2162_1_490 M)))))))) :=
  fun (K b R M : Real) ↦ ec76064_2162_1_1488 K b R M

omit [Fintype I] in
@[reducible] noncomputable def ec76064_2162_1_2801 :
    Real → Real → Real → Real :=
  fun (K b R : Real) ↦ ec76064_2162_1_2760 K b R

omit [Fintype I] in
@[reducible] noncomputable def ec76064_2162_1_2805 :
    Real → Real → Real → Real :=
  fun (K b R : Real) ↦ ec76064_2162_1_2763 K b R

omit [Fintype I] in
@[reducible] noncomputable def ec76064_2162_1_2809 :
    Real → Real → Real → Real → Real :=
  fun (K b R M : Real) ↦ ec76064_2162_1_2788 K b R M

omit [Fintype I] in
@[reducible] noncomputable def ec76064_2162_1_2815 :
    Real → Real → Real → Real → Real :=
  fun (K b R M : Real) ↦ ec76064_2162_1_2772 K b R M

omit [Fintype I] in
@[reducible] noncomputable def ec76064_2162_1_2819 :
    Real → Real → Real → Real → Real :=
  fun (K b R M : Real) ↦ ec76064_2162_1_2785 K b R M

omit [Fintype I] in
@[reducible] noncomputable def ec76064_2162_1_2827 :
    Real → Real → Real → Real → Real :=
  fun (K b R M : Real) ↦ ec76064_2162_1_2773 K b R M

omit [Fintype I] in
theorem ec76064_4235_1_9 :
    ∀ (K : Real), And (@Eq.{1} Real (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.true (@Inv.inv.{0} Real Real.instInv K)) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.true K))) (And (@LT.lt.{0} Real Real.instLT (@OfNat.ofNat.{0} Real (nat_lit 0) (@Zero.toOfNat0.{0} Real Real.instZero)) K → @LT.lt.{0} Real Real.instLT (@OfNat.ofNat.{0} Real (nat_lit 0) (@Zero.toOfNat0.{0} Real Real.instZero)) (@Inv.inv.{0} Real Real.instInv K)) (And (@LT.lt.{0} Real Real.instLT K (@OfNat.ofNat.{0} Real (nat_lit 0) (@Zero.toOfNat0.{0} Real Real.instZero)) → @LT.lt.{0} Real Real.instLT (@Inv.inv.{0} Real Real.instInv K) (@OfNat.ofNat.{0} Real (nat_lit 0) (@Zero.toOfNat0.{0} Real Real.instZero))) (And (@LE.le.{0} Real Real.instLE (@OfNat.ofNat.{0} Real (nat_lit 0) (@Zero.toOfNat0.{0} Real Real.instZero)) K → @LE.le.{0} Real Real.instLE (@OfNat.ofNat.{0} Real (nat_lit 0) (@Zero.toOfNat0.{0} Real Real.instZero)) (@Inv.inv.{0} Real Real.instInv K)) (@LE.le.{0} Real Real.instLE K (@OfNat.ofNat.{0} Real (nat_lit 0) (@Zero.toOfNat0.{0} Real Real.instZero)) → @LE.le.{0} Real Real.instLE (@Inv.inv.{0} Real Real.instInv K) (@OfNat.ofNat.{0} Real (nat_lit 0) (@Zero.toOfNat0.{0} Real Real.instZero)))))) :=
  fun (K : Real) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Rules.inv_rules Bool.true K

omit [Fintype I] in
theorem ec76064_4235_1_30 :
    ∀ (K : Real), @Eq.{1} Real (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.true (@Inv.inv.{0} Real Real.instInv K)) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.true K)) :=
  fun (K : Real) ↦ (ec76064_4235_1_9 K).1

omit [Fintype I] in
@[reducible] noncomputable def ec76064_4235_1_37 :
    Real → Real :=
  fun (K : Real) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg (ec76064_4235_1_11 K)

omit [Fintype I] in
@[reducible] noncomputable def ec76064_4235_1_73 :
    Real :=
  OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale (nat_lit 1) ec76064_4235_1_36

omit [Fintype I] in
@[reducible] noncomputable def ec76064_4235_1_697 :
    Nat → Real → Real :=
  fun (L : Nat) (K : Real) ↦ ec76064_4235_1_319 L K

end OAI.NumberTheory.EffectiveVojta.Jacobian.Charts
end

section
-- module Solutions.OAIQ844VE.Vojta_Geometry_WittDifferential
attribute [-instance] _root_.AlgebraicGeometry.AffineSpace.instSmoothOverSchemeInferInstanceOverClass_solutions _root_.AlgebraicGeometry.IsSchemeTheoreticallyDominant.instToImage_solutions _root_.AlgebraicGeometry.Scheme.IdealSheafData.instIsIntegralSubschemeVanishingIdealClosureCarrierCarrierCommRingCatSingletonSet_solutions _root_.AlgebraicGeometry.Scheme.IdealSheafData.instIsReducedSubschemeVanishingIdeal_solutions _root_.AlgebraicGeometry.flat_fromSpecStalk _root_.OAI.NumberTheory.EffectiveVojta.ManySortedModel.instCommRingZ _root_.OAI.NumberTheory.EffectiveVojta.ManySortedModel.instCommSemiringN _root_.OAI.NumberTheory.Transcendence.GA.Exterior.instAlgebraDeg0 _root_.OAI.NumberTheory.Transcendence.GA.Piece.instCommRingDeg0 _root_.OAI.NumberTheory.Transcendence.GA.Piece.instMulDeg0 _root_.OAI.NumberTheory.Transcendence.GA.Piece.instOneDeg0 _root_.OAI.NumberTheory.Transcendence.GA.Piece.instPowDeg0Nat _root_.OAI.NumberTheory.Transcendence.GA.instAlgebraDeg0Carrier _root_.OAI.NumberTheory.Transcendence.GA.instModuleDeg0Piece
attribute [-simp] _root_.DualNumber.fst_self_algebraMap _root_.DualNumber.snd_self_algebraMap _root_.Finsupp.degree_sumElim _root_.MvPolynomial.coeff_monomial_apply _root_.MvPolynomial.coeff_zero_apply _root_.OAI.NumberTheory.ABC.Decoder.NormalForm.N_cell _root_.OAI.NumberTheory.ABC.Decoder.NormalForm.N_mul_N _root_.OAI.NumberTheory.ABC.Decoder.NormalForm.cell_coords_N _root_.OAI.NumberTheory.ABC.Decoder.NormalForm.slot_hi _root_.OAI.NumberTheory.ABC.Decoder.NormalForm.slot_lo _root_.OAI.NumberTheory.ABC.Witt.Jet.refl _root_.OAI.NumberTheory.ABC.Witt.W.algHom_map_C _root_.OAI.NumberTheory.ABC.Witt.W.base_map _root_.OAI.NumberTheory.ABC.Witt.W.map_id _root_.OAI.NumberTheory.ABC.Witt.W.map_teich _root_.OAI.NumberTheory.ABC.Witt.WDeg.zero _root_.OAI.NumberTheory.ABC.Witt.WEnergy.zero _root_.OAI.NumberTheory.ABC.Witt.WHomog.zero _root_.OAI.NumberTheory.ABC.Witt.WLow.zero _root_.OAI.NumberTheory.ABC.Witt.base_wx _root_.OAI.NumberTheory.ABC.Witt.constantCoeff_shift _root_.OAI.NumberTheory.ABC.Witt.expandW_C _root_.OAI.NumberTheory.ABC.Witt.expandW_X _root_.OAI.NumberTheory.ABC.Witt.map_map_map_C _root_.OAI.NumberTheory.ABC.Witt.map_map_wx _root_.OAI.NumberTheory.ABC.Witt.map_shift_wx _root_.OAI.NumberTheory.ABC.Witt.map_waeval_wx _root_.OAI.NumberTheory.ABC.Witt.shift_C _root_.OAI.NumberTheory.ABC.Witt.shift_neg_shift _root_.OAI.NumberTheory.ABC.Witt.shift_shift_neg _root_.OAI.NumberTheory.ABC.Witt.shift_zero _root_.OAI.NumberTheory.ABC.Witt.slot_wx _root_.OAI.NumberTheory.ABC.Witt.waeval_C _root_.OAI.NumberTheory.ABC.Witt.waeval_X _root_.OAI.NumberTheory.ABC.Witt.waeval_zero _root_.OAI.NumberTheory.ABC.Witt.waeval_zero'
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

/-!
# Two Witt lemmas for A and DenseOpen

* Witt vectors of a subring, as a subring.
* For polynomial evaluation, the new slot at positive index j contributes
  via the differential with a Frobenius twist; the residual is what one
  gets by setting slots from j on to zero in the inputs.
-/

section
noncomputable section

namespace OAI.NumberTheory.Vojta.Geometry.WittDifferential
open MvPolynomial OAI.NumberTheory.ABC.Witt

variable {p s : ℕ} [Fact p.Prime] [NeZero s]
variable {R A : Type*} [CommRing R] [CommRing A] {σ : Type*}

/-! ## New slot acts by differential -/

section
variable [CharP R p]

theorem slot_mul_starts {j : Fin s} (x y : W p s R) (hx : x.Starts j.val) :
    (x*y).slot j = W.base y ^ (p ^ j.val) * x.slot j := by
  have hy : W.Starts 1 (y - W.teich (W.base y)) := W.starts_one_iff.mpr (by simp)
  have hs := hx.mul hy
  rw [← W.slot_teich_mul,
    show x*y = W.teich (W.base y) * x + x*(y-W.teich (W.base y)) by ring,
    W.slot_add_of_starts _ _ (hs.mono (Nat.le_succ _)), hs _ (Nat.lt_succ_self _), add_zero]

theorem symbol_aux [Fintype σ] (φ : A →+* W p s R) (j : Fin s) (hj : 0 < j.val)
    (x y : σ → W p s R) (h : ∀ i, (x i - y i).Starts j.val) (f : MvPolynomial σ A) :
    (eval₂Hom φ x f - eval₂Hom φ y f).Starts j.val ∧
      (eval₂Hom φ x f - eval₂Hom φ y f).slot j =
      ∑ i, iterateFrobenius R p j.val (W.base (eval₂Hom φ x (pderiv i f))) *
        (x i - y i).slot j := by
  classical
  induction f using MvPolynomial.induction_on with
  | C a => simp [W.Starts.zero]
  | add f g hf hg =>
    rw [map_add, map_add, add_sub_add_comm]
    refine ⟨hf.1.add hg.1, ?_⟩
    rw [W.slot_add_of_starts _ _ hg.1, hf.2, hg.2]
    simp only [map_add, add_mul, Finset.sum_add_distrib]
  | mul_X f k hf =>
    have hxy : W.base (x k) = W.base (y k) :=
      sub_eq_zero.mp (by rw [← map_sub]; exact h k 0 hj)
    rw [map_mul, map_mul, eval₂Hom_X', eval₂Hom_X',
      show eval₂Hom φ x f * x k - eval₂Hom φ y f * y k =
        (eval₂Hom φ x f - eval₂Hom φ y f) * y k + (x k-y k) * eval₂Hom φ x f by ring]
    refine ⟨(hf.1.mul_right _).add ((h k).mul_right _), ?_⟩
    rw [W.slot_add_of_starts _ _ ((h k).mul_right _), slot_mul_starts _ _ hf.1,
      slot_mul_starts _ _ (h k), hf.2, Finset.mul_sum]
    simp only [pderiv_mul, pderiv_X, map_add, map_mul, eval₂Hom_X', add_mul, Finset.sum_add_distrib]

    congr 1
    · rw [← hxy]
      exact Finset.sum_congr rfl fun _ _ => by rw [← iterateFrobenius_def]; ring
    · rw [Finset.sum_eq_single k]
      · simp [iterateFrobenius_def]
      · intro i _ ne; simp [Ne.symm ne]
      · simp

theorem symbol_cut [Fintype σ] (φ : A →+* W p s R) (j : Fin s) (hj : 0 < j.val)
    (x : σ → W p s R) (f : MvPolynomial σ A) :
    (eval₂Hom φ (fun i => cut j (x i)) f).slot j =
    (eval₂Hom φ x f).slot j -
      ∑ i, iterateFrobenius R p j.val (W.base (eval₂Hom φ x (pderiv i f))) * (x i).slot j := by
  have hsplit (i : σ) : x i - cut j (x i) =
      W.mk (fun k => if k.val < j.val then 0 else (x i).slot k) := by
    rw [sub_eq_iff_eq_add]
    ext k
    rw [W.slot_add_of_disjoint]
    · by_cases h : k < j <;> simp [cut, h]
    · intro l
      by_cases h : l < j <;> simp [cut, h]
  have hs := symbol_aux φ j hj x (fun i => cut j (x i)) (fun i => by
    rw [hsplit]
    exact fun k hk => ite_eq_left hk) f
  rw [eq_sub_iff_add_eq]
  calc
    _ = (eval₂Hom φ (fun i => cut j (x i)) f).slot j +
        (eval₂Hom φ x f - eval₂Hom φ (fun i => cut j (x i)) f).slot j := by
      simp only [hs.2, hsplit, lt_self_iff_false, ↓reduceIte]
    _ = _ := by rw [← W.slot_add_of_starts _ _ hs.1, add_sub_cancel]

end
end OAI.NumberTheory.Vojta.Geometry.WittDifferential
end
end
end

section
-- module Solutions.OAIQ844VE.Vojta_Geometry_WittTransition_Filtration
attribute [-instance] _root_.AlgebraicGeometry.AffineSpace.instSmoothOverSchemeInferInstanceOverClass_solutions _root_.AlgebraicGeometry.IsSchemeTheoreticallyDominant.instToImage_solutions _root_.AlgebraicGeometry.Scheme.IdealSheafData.instIsIntegralSubschemeVanishingIdealClosureCarrierCarrierCommRingCatSingletonSet_solutions _root_.AlgebraicGeometry.Scheme.IdealSheafData.instIsReducedSubschemeVanishingIdeal_solutions _root_.AlgebraicGeometry.flat_fromSpecStalk _root_.OAI.NumberTheory.EffectiveVojta.ManySortedModel.instCommRingZ _root_.OAI.NumberTheory.EffectiveVojta.ManySortedModel.instCommSemiringN _root_.OAI.NumberTheory.Transcendence.GA.Piece.instCommRingDeg0 _root_.OAI.NumberTheory.Transcendence.GA.Piece.instMulDeg0 _root_.OAI.NumberTheory.Transcendence.GA.Piece.instNatCastDeg0 _root_.OAI.NumberTheory.Transcendence.GA.Piece.instOneDeg0 _root_.OAI.NumberTheory.Transcendence.GA.Piece.instPowDeg0Nat _root_.OAI.NumberTheory.Transcendence.GA.instSMulDeg0Piece
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

section
noncomputable section

namespace OAI.NumberTheory.Vojta.Geometry.Jacobian
open MvPolynomial OAI.NumberTheory.ABC.Witt

namespace EnergyFiltration
variable {R A σ ι : Type*} [CommRing R] [CommRing A] (F : EnergyFiltration R) {d e : ℝ}

/-! ## Witt extension -/

section
open AddMonoidAlgebra

variable {p s : ℕ} [Fact p.Prime]

theorem witt_rees {x : W p s R} :
    (∀ j : Fin s, F.has (d * p ^ j.val) (x.slot j)) ↔
    W.teich (single d (1 : R)) * W.map (singleZeroRingHom (M := ℝ)) x ∈
      (W.map F.rees.subtype).range := by
  rw [WittDifferential.witt_mem]
  refine forall_congr' fun j => ?_
  rw [W.slot_teich_mul, single_pow, one_pow, W.slot_map]
  change _ ↔ single _ 1 * single 0 _ ∈ _
  rw [single_mul_single, add_zero, one_mul, nsmul_eq_mul, Nat.cast_pow, mul_comm _ d]
  exact (F.single_rees _).symm

end

variable {p s : ℕ} [Fact p.Prime]

open AddMonoidAlgebra in
theorem witt_allowance {x : W p s R} (a : Allowance) :
    (∀ j : Fin s, F.has ((d + a.val j.val) * p ^ j.val) (x.slot j)) ↔
    ∀ i : Fin s, W.teich (single (d + a.val i.val) (1 : R)) *
      W.map (singleZeroRingHom (M := ℝ)) (W.trunc (t := i.val + 1) i.isLt x) ∈
        (W.map F.rees.subtype).range := by
  simp only [← witt_rees, W.slot_trunc]
  constructor
  · intro h i j
    refine F.weaken (h _) ?_
    rw [Fin.val_castLE]
    have : a.val j.val ≤ a.val i.val := a.mono (Nat.le_of_lt_succ j.isLt)
    gcongr
  · intro h j; exact h j (Fin.last _)


theorem witt_sum {a : Allowance} {x : ι → W p s R} {u : Finset ι}
    (h : ∀ b ∈ u, ∀ j : Fin s, F.has ((d + a.val j.val) * p ^ j.val) ((x b).slot j)) :
    ∀ j : Fin s, F.has ((d + a.val j.val) * p ^ j.val) ((∑ b ∈ u, x b).slot j) := by
  simp only [witt_allowance] at h ⊢
  intro i
  rw [map_sum, map_sum, Finset.mul_sum]
  exact sum_mem fun b hb => h b hb i

end EnergyFiltration
end OAI.NumberTheory.Vojta.Geometry.Jacobian
end
end
end

section
-- module Solutions.OAIQ844VE.Vojta_Geometry_WittTransition_UnipotentSubstitution
attribute [-instance] _root_.AlgebraicGeometry.AffineSpace.instSmoothOverSchemeInferInstanceOverClass_solutions _root_.AlgebraicGeometry.IsSchemeTheoreticallyDominant.instToImage_solutions _root_.AlgebraicGeometry.Scheme.IdealSheafData.instIsIntegralSubschemeVanishingIdealClosureCarrierCarrierCommRingCatSingletonSet_solutions _root_.AlgebraicGeometry.Scheme.IdealSheafData.instIsReducedSubschemeVanishingIdeal_solutions _root_.AlgebraicGeometry.flat_fromSpecStalk _root_.OAI.NumberTheory.EffectiveVojta.ManySortedModel.instCommRingZ _root_.OAI.NumberTheory.EffectiveVojta.ManySortedModel.instCommSemiringN _root_.OAI.NumberTheory.Transcendence.Arith.instCharZeroClosureAt _root_.OAI.NumberTheory.Transcendence.GA.Exterior.instAlgebraDeg0 _root_.OAI.NumberTheory.Transcendence.GA.Piece.instCommRingDeg0 _root_.OAI.NumberTheory.Transcendence.GA.Piece.instIntCastDeg0 _root_.OAI.NumberTheory.Transcendence.GA.Piece.instMulDeg0 _root_.OAI.NumberTheory.Transcendence.GA.Piece.instNatCastDeg0 _root_.OAI.NumberTheory.Transcendence.GA.Piece.instOneDeg0 _root_.OAI.NumberTheory.Transcendence.GA.Piece.instPowDeg0Nat _root_.OAI.NumberTheory.Transcendence.GA.instAlgebraDeg0Carrier _root_.OAI.NumberTheory.Transcendence.GA.instModuleDeg0Piece _root_.OAI.NumberTheory.Transcendence.GA.instSMulDeg0Piece
attribute [-simp] _root_.DualNumber.fst_self_algebraMap _root_.DualNumber.snd_self_algebraMap _root_.Finsupp.degree_sumElim _root_.MvPolynomial.coeff_monomial_apply _root_.MvPolynomial.coeff_zero_apply
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

/-!
# Elementary moves for unipotent substitutions and linear changes
-/

section
noncomputable section

namespace OAI.NumberTheory.Vojta.Geometry.Jacobian
open MvPolynomial OAI.NumberTheory.Vojta.Geometry.Jacobian.Count

variable (k : Type) [Field k] {R : Type} [CommRing R] [Algebra k R]
    (S : Finset R) {σ I : Type} {p m : ℕ}

/-- Cost filtration. -/
def costFil : EnergyFiltration R where
  has d x := x ∈ cost k S d
  zero := Submodule.zero_mem _
  weaken h le := cost_mono le h
  add := Submodule.add_mem _
  neg := Submodule.neg_mem _
  one := one_mem_cost le_rfl
  mul := mul_mem_cost

section
variable (w : σ → ℝ) (u : σ → MvPolynomial σ R)
local notation "F" => EnergyFiltration.poly (costFil k S) w

lemma subst_monomial_cost (hu : ∀ i, (F).has (w i) (u i)) (e : σ →₀ ℕ) :
    (F).has (Finsupp.weight w e) (aeval (R := R) u (monomial e 1)) := by
  induction e using exps_induction with
  | zero => simpa using (F).one
  | step e i ih =>
    rw [monomial_succ, map_mul, aeval_X, map_add]
    exact (F).mul ih (by simpa [Finsupp.weight_apply] using hu i)

lemma subst_diff (hu : ∀ i, (F).has (w i - 1) (u i - X i)) (e : σ →₀ ℕ) :
    (F).has (Finsupp.weight w e - 1) (aeval (R := R) u (monomial e 1) - monomial e 1) := by
  have hu' (i) : (F).has (w i) (u i) := by
    rw [← sub_add_cancel (u i) (X i)]
    exact (F).add ((F).weaken (hu i) (by linarith)) ((costFil k S).poly_X _ _)
  induction e using exps_induction with
  | zero =>
    rw [monomial_zero', C_1, map_one, sub_self]
    exact (F).zero
  | step e i ih =>
    rw [monomial_succ, map_mul, aeval_X, map_add]
    have h := subst_monomial_cost k S w u hu' e
    rw [show Finsupp.weight w (Finsupp.single i 1) = w i by simp [Finsupp.weight_apply],
      ← sub_add_sub_cancel _ (aeval (R := R) u (monomial e 1) * (X i : MvPolynomial _ R)),
      ← mul_sub, ← sub_mul]
    exact (F).add ((F).weaken ((F).mul h (hu i)) (by linarith))
      ((F).weaken ((F).mul ih ((costFil k S).poly_X _ _)) (by linarith))

lemma subst_injective (hu : ∀ i, (F).has (w i - 1) (u i - X i)) :
    Function.Injective (aeval (R := R) u) := by
  apply (injective_iff_map_eq_zero _).mpr
  intro f hf
  by_contra hn
  classical
  obtain ⟨m, hm, hmax⟩ := f.support.exists_max_image (Finsupp.weight w)
    (Finset.nonempty_iff_ne_empty.mpr (by simpa))
  have h : (aeval u f - f).coeff m = 0 := by
    rw [f.as_sum, map_sum, ← Finset.sum_sub_distrib, coeff_sum]
    refine Finset.sum_eq_zero fun e he => ?_
    have hb := subst_diff k S w u hu e m
    change _ ∈ cost k S _ at hb
    rw [cost_eq_bot, Submodule.mem_bot] at hb
    swap
    · linarith [hmax e he]
    rw [show monomial e (f.coeff e) = f.coeff e • monomial e (1 : R) by
        rw [← map_smul, smul_eq_mul, mul_one],
      map_smul, ← smul_sub, coeff_smul, hb, smul_zero]
  rw [hf, zero_sub, MvPolynomial.coeff_neg, neg_eq_zero] at h
  exact mem_support_iff.mp hm h

end

lemma move_nonlinear [Fintype I] (D H : ℝ) (hH : 0 < H)
    (u : I × Fin m → PosPoly I m R)
    (hu : ∀ i, ((costFil k S).poly (price p H)).has (price p H i - 1) (u i - X i)) :
    Move k S p D H (aeval u).toLinearMap := by
  have hc (e f : Exps I m) : (aeval u (monomial e (1 : R))).coeff f ∈
      cost k S (H * (shiftEn p e - shiftEn p f)) := by
    let F := (costFil k S).poly (price (I := I) (m := m) p H)
    have hx (i) : F.has (price p H i) (u i) := by
      rw [← sub_add_cancel (u i) (X i)]
      exact F.add (F.weaken (hu i) (by linarith)) ((costFil k S).poly_X _ _)

    have hb := subst_monomial_cost k S _ u hx e f
    rw [price_weight, price_weight, ← mul_sub] at hb
    exact hb
  refine ⟨subst_injective k S _ u hu, ?_, ?_⟩
  · intro e f hf
    by_contra! he
    have := hc e f
    rw [cost_eq_bot (mul_neg_of_pos_of_neg hH (by linarith)), Submodule.mem_bot] at this
    exact mem_support_iff.mp hf this
  · intro e f
    refine cost_mono ?_ (hc e f)
    gcongr; linarith [dev_nn p D e, dev_nn p D f]

variable (p) [Fact p.Prime] [CharP R p] [Fintype I]

variable [DecidableEq I]

lemma move_shear (D H : ℝ) (hH : 0 ≤ H)
    (i j : I) (hij : i ≠ j) (x : R) (hx : x ∈ cost k S H) :
    Move k S p D H
      (aeval (mix (m := m) p (Matrix.transvection i j x) X)).toLinearMap := by
  let M := Matrix.transvection i j x
  refine ⟨mix_injective p M (by rw [Matrix.det_transvection_of_ne _ _ hij]; exact isUnit_one),
    mix_energy p M, ?_⟩
  intro e f
  change (aeval (mix p M X) (monomial e (1 : R))).coeff f ∈ _
  by_cases hn : f ∈ (aeval (mix p M X) (monomial e (1 : R))).support
  swap
  · rw [mem_support_iff, not_not] at hn
    rw [hn]; exact Submodule.zero_mem _
  -- Single row tracks powers of x
  let w (s : I × Fin m) := H * (if s.1 = i then (p : ℝ) ^ (s.2.val + 1) else 0)
  have ww (g) : Finsupp.weight w g = H * rowWt p i g := by
    simp only [rowWt, w, Finsupp.weight_apply, Finsupp.sum, nsmul_eq_mul, Finset.mul_sum]
    exact Finset.sum_congr rfl fun s _ => by split_ifs <;> ring
  let F := (costFil k S).poly w
  have hu (s) : F.has (w s) (mix p M X s) := by
    have hrep : mix p M X s =
        (X s : PosPoly I m R) +
        ∑ a, C (iterateFrobenius R p (s.2.val + 1)
          ((Matrix.single i j x : Matrix I I R) s.1 a)) * X (a, s.2) := by
      simp [mix, M, Matrix.transvection, Matrix.one_apply, add_mul, Finset.sum_add_distrib]

    rw [hrep]
    refine F.add ((costFil k S).poly_X _ _) (F.sum fun a _ => ?_)
    rw [Matrix.single, Matrix.of_apply]
    split
    next he =>
      rw [iterateFrobenius_def]
      exact F.weaken
        (F.mul ((costFil k S).poly_C _ (pow_mem_cost hx _)) ((costFil k S).poly_X _ _))
        (by simp [w, ←he.1, ←he.2, Ne.symm hij, mul_comm])
    · rw [map_zero, map_zero, zero_mul]; exact F.zero
  have h := subst_monomial_cost k S w _ hu e f
  rw [ww, ww, ← mul_sub] at h
  have hd (g) : |rowWt p i g - D| ≤ dev p D (m := m) g :=
    Finset.single_le_sum (f := fun j => |rowWt p j g - D|)
      (fun _ _ => abs_nonneg _) (Finset.mem_univ i)
  refine cost_mono ?_ h
  exact mul_le_mul_of_nonneg_left (by
    linarith only [(abs_le.mp (hd e)).2, (abs_le.mp (hd f)).1, mix_energy p M e f hn]) hH

variable (d : I → Rˣ)

lemma path_diag (D : ℕ) (H : ℝ) (hH : 0 ≤ H)
    (hd : ∀ i, (d i : R) ∈ cost k S H ∧ ((d i)⁻¹ : Rˣ).val ∈ cost k S H) :
    AdmitsPath k S p D H 1
      (mix (m := m) p (Matrix.diagonal (fun i => (d i : R))) X)
      (Matrix.diagonal (fun i => (d i : R))) := by
  let M := Matrix.diagonal (fun i => (d i : R))
  let u := ∏ i, d i
  have he : M.det = (u : R) := by simp [M, u, Units.coe_prod]
  let v : R := ((u ^ D)⁻¹ : Rˣ).val
  let t : Module.End R (PosPoly I m R) := v • (aeval (mix p M X)).toLinearMap
  have htrep (f : PosPoly I m R) : aeval (mix p M X) f = C (M.det ^ D) * t f := by
    rw [he, ← smul_eq_C_mul]
    dsimp [t]
    rw [smul_smul, show (u : R) ^ D * v = 1 from Units.mul_inv (u ^ D), one_smul]
  refine ⟨[t], le_rfl, ?_, by simpa only [List.prod_singleton] using htrep⟩
  simp only [List.mem_singleton, forall_eq]
  have htmon (e : Exps I m) :
      t (monomial e 1) = monomial e (((∏ i, d i ^ (zrow p i e - D)) : Rˣ) : R) := by
    change v • aeval (mix p M X) (monomial e (1 : R)) = _
    rw [diag_monomial, ← map_smul, smul_eq_mul, mul_comm]
    simp only [v, u, zpow_sub, zpow_natCast, Finset.prod_mul_distrib, ← Finset.prod_pow,
      Finset.prod_inv_distrib, Units.val_mul]

  classical
  constructor
  · intro f g h
    exact mix_injective p M (by rw [he]; exact u.isUnit)
      (by rw [htrep f, h, ← htrep g])
  · intro e f hf
    rw [mem_support_iff, htmon, coeff_monomial] at hf
    split at hf
    · subst f; exact le_rfl
    · exact (hf rfl).elim
  · intro e f
    rw [htmon, coeff_monomial]
    split
    swap
    · exact Submodule.zero_mem _
    subst f
    have hz (i) (z : ℤ) :
        ((d i ^ z : Rˣ) : R) ∈ cost k S (H * |(z : ℝ)|) := by
      rw [mul_comm]
      cases z with
      | ofNat n => simpa using pow_mem_cost (hd i).1 n
      | negSucc n =>
        rw [show (Int.negSucc n : ℝ) = -((n+1 : ℕ) : ℝ) by simp, abs_neg,
          abs_of_nonneg (Nat.cast_nonneg _)]
        simpa [zpow_negSucc, ← inv_pow] using pow_mem_cost (hd i).2 (n+1)
    refine cost_mono (show H * dev p D e ≤ _ from ?_) ?_
    · rw [sub_self, add_zero]
      exact mul_le_mul_of_nonneg_left (le_add_of_nonneg_right (dev_nn p D e)) hH
    · rw [dev, Finset.mul_sum, Units.coe_prod]
      exact prod_mem_cost fun i _ => by
        simpa only [Int.cast_sub, Int.cast_natCast, zrow_cast]
          using hz i (zrow p i e - D)

lemma path_comp (D : ℕ) (H : ℝ) (n l : ℕ) (M N : Matrix I I R)
    (u : I × Fin m → PosPoly I m R)
    (hM : AdmitsPath k S p D H n (mix (m := m) p M X) M)
    (hN : AdmitsPath k S p D H l u N) :
    AdmitsPath k S p D H (n+l) (mix p M u) (M*N) := by
  obtain ⟨q, hq, mq, eq⟩ := hM
  obtain ⟨r, hr, mr, er⟩ := hN
  refine ⟨r ++ q, by rw [List.length_append]; omega, ?_, ?_⟩
  · intro t ht; exact (List.mem_append.mp ht).elim (mr _) (mq _)
  · intro f
    rw [mix_aeval, eq, map_mul, aeval_C, er, Matrix.det_mul, mul_pow, map_mul,
      List.prod_append, Module.End.mul_apply, mul_assoc]
    rfl

/-- If u−X has strictly lower filtered degree and M is a product of small matrices, we get
a path realizing `mix M u`. -/
lemma path_of_unitriangular (D : ℕ) (b H : ℝ) (hH : 0 < H) (hb : b ≤ H)
    (u : I × Fin m → PosPoly I m R)
    (hu : ∀ i, ((costFil k S).poly (price p H)).has (price p H i - 1) (u i - X i))
    (ls : List (Matrix I I R)) (hl : ∀ G ∈ ls, SmallMatrix k S b G) :
    AdmitsPath k S p D H (ls.length+1) (mix p ls.prod u) ls.prod := by
  induction ls with
  | nil =>
    rw [List.prod_nil, mix_one]
    refine ⟨[(aeval u).toLinearMap], le_rfl, ?_, ?_⟩
    · simpa using move_nonlinear k S D H hH u hu
    · simp
  | cons G ls ih =>
    simp only [List.prod_cons, List.length_cons, mix_mul]
    rw [show ls.length + 1 + 1 = 1 + (ls.length + 1) by omega]
    simp only [List.forall_mem_cons] at hl
    refine path_comp k S p D H _ _ _ _ _ ?_ (ih hl.2)
    rcases hl.1 with ⟨d, rfl, hd⟩ | ⟨i, j, x, hij, rfl, hx⟩
    · exact path_diag k S p d D H hH.le fun i =>
        ⟨cost_mono hb (hd i).1, cost_mono hb (hd i).2⟩
    · refine ⟨[(aeval (mix p (Matrix.transvection i j x) X)).toLinearMap], le_rfl, ?_, ?_⟩
      · simpa using move_shear k S p D H hH.le i j hij x (cost_mono hb hx)
      · simp [Matrix.det_transvection_of_ne _ _ hij]

end OAI.NumberTheory.Vojta.Geometry.Jacobian
end
end
end

section
-- module Solutions.OAIQ844VE.Vojta_Geometry_WittTransition_ImplicitCoordinates
attribute [-instance] _root_.AlgebraicGeometry.AffineSpace.instSmoothOverSchemeInferInstanceOverClass_solutions _root_.AlgebraicGeometry.IsSchemeTheoreticallyDominant.instToImage_solutions _root_.AlgebraicGeometry.Scheme.IdealSheafData.instIsIntegralSubschemeVanishingIdealClosureCarrierCarrierCommRingCatSingletonSet_solutions _root_.AlgebraicGeometry.Scheme.IdealSheafData.instIsReducedSubschemeVanishingIdeal_solutions _root_.AlgebraicGeometry.flat_fromSpecStalk _root_.OAI.NumberTheory.EffectiveVojta.ManySortedModel.instCommRingZ _root_.OAI.NumberTheory.EffectiveVojta.ManySortedModel.instCommSemiringN _root_.OAI.NumberTheory.Transcendence.Arith.instCharZeroClosureAt _root_.OAI.NumberTheory.Transcendence.GA.Piece.instCommRingDeg0 _root_.OAI.NumberTheory.Transcendence.GA.Piece.instMulDeg0 _root_.OAI.NumberTheory.Transcendence.GA.Piece.instNatCastDeg0 _root_.OAI.NumberTheory.Transcendence.GA.Piece.instOneDeg0 _root_.OAI.NumberTheory.Transcendence.GA.Piece.instPowDeg0Nat _root_.OAI.NumberTheory.Transcendence.GA.instModuleDeg0Piece
attribute [-simp] _root_.DualNumber.fst_self_algebraMap _root_.DualNumber.snd_self_algebraMap _root_.Finsupp.degree_sumElim _root_.MvPolynomial.coeff_monomial_apply _root_.MvPolynomial.coeff_zero_apply
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

/-!
# Proof of the implicit transition lemma

Residual estimate applied to defining equations gives slot bounds inductively
and then strict bounds upon removing the leading linear action. Absorbing the
linear action (split into elementary matrices) yields the path.

See also the two modules for the estimates and moves separately.
-/

noncomputable section

namespace OAI.NumberTheory.Vojta.Geometry.Jacobian
open MvPolynomial OAI.NumberTheory.Vojta.Geometry.Jacobian.Count OAI.NumberTheory.ABC.Witt

/-! ## Linear combination of the residuals -/


variable {I J A R P C₀ : Type} [Fintype I] [Fintype J] [DecidableEq J] [Fintype A]
    [CommRing R] [CommRing P] [CommRing C₀] {p m : ℕ} [Fact p.Prime]
    [CharP P p]

section

variable {k : Type} [Field k] [Algebra k R] [CharP R p]

/-! Turning a strict error bound into a path (undo the linear part, restore it
via elementary moves). -/

lemma undo [DecidableEq I] (S : Finset R) (b : ℝ) (hb : 1 ≤ b) (D : ℕ)
    (M : Matrix I I R) (ls : List (Matrix I I R))
    (hls : ls.prod = M) (hl : ∀ G ∈ ls, SmallMatrix k S b G)
    (N : Matrix I I R) (inv : M*N = 1) (hN : ∀ i j, N i j ∈ cost k S b)
    (v : I × Fin m → PosPoly I m R)
    (herr : ∀ i n, ((costFil k S).poly (price p (moveCost b))).has
      (price p (moveCost b) (i, n) - 2*b*(p : ℝ)^(n.val+1))
      (v (i, n) - mix p M X (i, n))) :
    AdmitsPath k S p D (moveCost b) (ls.length+1) v M := by
  let H := (costFil k S).poly (price (I := I) (m := m) p (moveCost b))
  have err (s : I × Fin m) :
      H.has (price p (moveCost b) s - 1) (mix p N v s - X s) := by
    have xm : mix p N (mix p M X) s = X s := by
      rw [← mix_mul, mul_eq_one_comm.mp inv, mix_one]
    rw [← xm]
    rw [mix, mix, ← Finset.sum_sub_distrib]
    refine H.sum fun j _ => ?_
    rw [← mul_sub]
    refine H.weaken (H.mul
      ((costFil k S).poly_C _ (pow_mem_cost (hN s.1 j) (p ^ (s.2.val+1))))
      (herr j s.2)) ?_
    have hp : 1 ≤ (p : ℝ) := by exact_mod_cast (Fact.out : p.Prime).one_lt.le
    have h : 1 ≤ b * (p : ℝ)^(s.2.val+1) :=
      one_le_mul_of_one_le_of_one_le hb (one_le_pow₀ hp)
    dsimp [price]
    push_cast
    linarith only [h]
  have mc : b ≤ moveCost b := by unfold moveCost; nlinarith
  have path := path_of_unitriangular k S p D b (moveCost b) (by linarith) mc
    (mix p N v) err ls hl
  rw [hls, ← mix_mul, inv, mix_one] at path
  exact path

end

end OAI.NumberTheory.Vojta.Geometry.Jacobian
end
end

section
-- module Solutions.OAIQ844VE.Vojta_Geometry_WittTransition_UniversalIdentity
attribute [-instance] _root_.AlgebraicGeometry.AffineSpace.instSmoothOverSchemeInferInstanceOverClass_solutions _root_.AlgebraicGeometry.IsSchemeTheoreticallyDominant.instToImage_solutions _root_.AlgebraicGeometry.Scheme.IdealSheafData.instIsIntegralSubschemeVanishingIdealClosureCarrierCarrierCommRingCatSingletonSet_solutions _root_.AlgebraicGeometry.Scheme.IdealSheafData.instIsReducedSubschemeVanishingIdeal_solutions _root_.AlgebraicGeometry.flat_fromSpecStalk _root_.OAI.NumberTheory.ABC.Decoder.instFintypeAmbient _root_.OAI.NumberTheory.ABC.Decoder.instFintypeAperture _root_.OAI.NumberTheory.EffectiveVojta.ManySortedModel.instCommRingZ _root_.OAI.NumberTheory.EffectiveVojta.ManySortedModel.instCommSemiringN _root_.OAI.NumberTheory.EffectiveVojta.ManySortedModel.instFieldQ _root_.OAI.NumberTheory.Transcendence.Arith.instCharZeroClosureAt _root_.OAI.NumberTheory.Transcendence.GA.Exterior.instAlgebraDeg0 _root_.OAI.NumberTheory.Transcendence.GA.Piece.instCommRingDeg0 _root_.OAI.NumberTheory.Transcendence.GA.Piece.instMulDeg0 _root_.OAI.NumberTheory.Transcendence.GA.Piece.instNatCastDeg0 _root_.OAI.NumberTheory.Transcendence.GA.Piece.instOneDeg0 _root_.OAI.NumberTheory.Transcendence.GA.Piece.instPowDeg0Nat _root_.OAI.NumberTheory.Transcendence.GA.instAlgebraDeg0Carrier _root_.OAI.NumberTheory.Transcendence.GA.instModuleDeg0Piece
attribute [-simp] _root_.DualNumber.fst_self_algebraMap _root_.DualNumber.snd_self_algebraMap _root_.Finsupp.degree_sumElim _root_.MvPolynomial.coeff_monomial_apply _root_.MvPolynomial.coeff_zero_apply _root_.OAI.NumberTheory.ABC.Decoder.NormalForm.N_cell _root_.OAI.NumberTheory.ABC.Decoder.NormalForm.N_mul_N _root_.OAI.NumberTheory.ABC.Decoder.NormalForm.cell_coords_N _root_.OAI.NumberTheory.ABC.Decoder.NormalForm.slot_hi _root_.OAI.NumberTheory.ABC.Decoder.NormalForm.slot_lo _root_.OAI.NumberTheory.ABC.Witt.Jet.refl _root_.OAI.NumberTheory.ABC.Witt.W.algHom_map_C _root_.OAI.NumberTheory.ABC.Witt.W.base_map _root_.OAI.NumberTheory.ABC.Witt.W.map_id _root_.OAI.NumberTheory.ABC.Witt.W.map_teich _root_.OAI.NumberTheory.ABC.Witt.WDeg.zero _root_.OAI.NumberTheory.ABC.Witt.WEnergy.zero _root_.OAI.NumberTheory.ABC.Witt.WHomog.zero _root_.OAI.NumberTheory.ABC.Witt.WLow.zero _root_.OAI.NumberTheory.ABC.Witt.base_wx _root_.OAI.NumberTheory.ABC.Witt.constantCoeff_invDeriv _root_.OAI.NumberTheory.ABC.Witt.constantCoeff_shift _root_.OAI.NumberTheory.ABC.Witt.expandW_C _root_.OAI.NumberTheory.ABC.Witt.expandW_X _root_.OAI.NumberTheory.ABC.Witt.invDeriv_zero _root_.OAI.NumberTheory.ABC.Witt.map_map_map_C _root_.OAI.NumberTheory.ABC.Witt.map_map_wx _root_.OAI.NumberTheory.ABC.Witt.map_shift_wx _root_.OAI.NumberTheory.ABC.Witt.map_waeval_wx _root_.OAI.NumberTheory.ABC.Witt.mem_invSupport_iff _root_.OAI.NumberTheory.ABC.Witt.shift_C _root_.OAI.NumberTheory.ABC.Witt.shift_neg_shift _root_.OAI.NumberTheory.ABC.Witt.shift_shift_neg _root_.OAI.NumberTheory.ABC.Witt.shift_zero _root_.OAI.NumberTheory.ABC.Witt.slot_wx _root_.OAI.NumberTheory.ABC.Witt.waeval_C _root_.OAI.NumberTheory.ABC.Witt.waeval_X _root_.OAI.NumberTheory.ABC.Witt.waeval_wx _root_.OAI.NumberTheory.ABC.Witt.waeval_zero _root_.OAI.NumberTheory.ABC.Witt.waeval_zero'
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

/-!
# Generic equality to universal equality

A polynomial identity on the Witt vectors x, N(x)/Z(x), valid for symbolic slots over
the field of rational functions of the base slots, specializes whenever Z(x)
is invertible, even when some other denominators used in its derivation are not.
To see this just work universally over the localization at Z.

This file also derives paths in generic coordinates from the implicit lemma.
-/

noncomputable section
namespace OAI.NumberTheory.Vojta.Geometry.Jacobian.Transition
open MvPolynomial OAI.NumberTheory.ABC.Witt

variable {I : Type} {p m : ℕ} [Fact p.Prime]

variable {R S : Type} [CommRing R] [CommRing S]

variable (Z : MvPolynomial I ℤ) (N : I → MvPolynomial I ℤ)

lemma map_diff [Fintype I] [DecidableEq I] [Algebra (ZMod p) R]
    [Algebra (ZMod p) S] [CharP S p]
    (φ : R →+* S) (D : ℕ) (F : WP I (m+1) (ZMod p)) (G : WP (I ⊕ I) (m+1) (ZMod p))
    {x y : I → W p (m+1) R} (h : OnGraph Z N x y)
    {x' y' : I → W p (m+1) S} (h' : OnGraph Z N x' y')
    (hx : ∀ i, W.map φ (x i) = x' i) :
    φ (diff Z N D F G x y) = diff Z N D F G x' y' := by
  have hh (P : MvPolynomial I ℤ) : W.map φ (aeval x P) = aeval x' P :=
    int_eval x (W.map φ) (aeval x').toRingHom (by simpa using hx) P
  have hy i : W.map φ (y i) = y' i := by
    apply ((W.isUnit_iff _).mpr h'.1).mul_right_inj.mp
    rw [← h'.2, ← hh, ← map_mul, ← h.2, hh]
  have hh' (P : MvPolynomial I ℤ) :
      φ (W.base (aeval x P)) = W.base (aeval x' P) := by
    rw [← hh]
    rfl
  unfold diff
  rw [map_sub, map_mul, map_mul, map_pow, map_pow, hh', hh',
    map_waeval _ _ _ hx, map_waeval _ (Sum.elim x' y')]
  exact fun j => by cases j with
    | inl i => exact hx i
    | inr i => exact hy i

section symbolic

variable [Algebra (ZMod p) R] (u : MvPolynomial I (ZMod p) →ₐ[ZMod p] R)

lemma symbolic_graph [CharP R p] (h : IsUnit (integral u Z)) (m : ℕ) :
    ∃ y, OnGraph Z N (symbolic u m) y := by
  have h' : IsUnit (W.base (aeval (symbolic u m) Z)) := by
    rw [symbolic_base_eval]
    exact h.map C
  obtain ⟨a, ha⟩ := isUnit_iff_exists_inv.mp ((W.isUnit_iff _).mpr h')
  exact ⟨fun i => a * aeval (symbolic u m) (N i), h',
    fun i => by rw [← mul_assoc, ha, one_mul]⟩

variable [Fintype I] [DecidableEq I] [Algebra (ZMod p) S]
  (D : ℕ) (F : WP I (m+1) (ZMod p)) (G : WP (I ⊕ I) (m+1) (ZMod p))
  {y : I → W p (m+1) (PosPoly I m R)}
  (hy : OnGraph Z N (symbolic u m) y)
include hy

lemma diff_descend [CharP R p] (v : MvPolynomial I (ZMod p) →ₐ[ZMod p] S)
    {ys : I → W p (m+1) (PosPoly I m S)} (hs : OnGraph Z N (symbolic v m) ys)
    (φ : S →+* R) (hi : Function.Injective φ) (h : ∀ P, φ (v P) = u P)
    (h0 : diff Z N D F G (symbolic u m) y = 0) :
    diff Z N D F G (symbolic v m) ys = 0 := by
  apply map_injective φ hi
  rw [map_zero, map_diff Z N _ D F G hs hy, h0]
  apply symbolic_ext
  · simp [h, symbolic_base]
  · simp [symbolic_slot]

lemma diff_specialize [CharP S p]
    {x' y' : I → W p (m+1) S} (hs : OnGraph Z N x' y')
    (φ : R →+* S) (h : ∀ i, φ (u (X i)) = W.base (x' i))
    (h0 : diff Z N D F G (symbolic u m) y = 0) :
    diff Z N D F G x' y' = 0 := by
  let ψ : PosPoly I m R →+* S := eval₂Hom φ (fun j => (x' j.1).slot j.2.succ)
  rw [← map_diff Z N ψ D F G hy hs, h0, map_zero]
  exact symbolic_ext _ _ _ (by simpa [ψ]) (by simp [ψ])

/-- It suffices to establish the identity at the generic tuple. -/
lemma diff_universal [CharP S p] [CharP R p] [Nontrivial R]
    (hu : Function.Injective u) (hzu : IsUnit (integral u Z))
    {x' y' : I → W p (m+1) S} (hs : OnGraph Z N x' y')
    (h0 : diff Z N D F G (symbolic u m) y = 0) :
    diff Z N D F G x' y' = 0 := by
  let w : MvPolynomial I (ZMod p) →ₐ[ZMod p] S := aeval (fun i => W.base (x' i))
  have hw : W.base (aeval x' Z) = integral w Z :=
    int_eval _ _ _ (by simp [integral_X, w]) _
  have hzw : IsUnit (integral w Z) := hw ▸ hs.1
  let z := map (Int.castRingHom (ZMod p)) Z
  let T := Localization.Away z
  let v := IsScalarTower.toAlgHom (ZMod p) (MvPolynomial I (ZMod p)) T
  have hzv : IsUnit (integral v Z) := IsLocalization.Away.algebraMap_isUnit z
  let ι : T →+* R := IsLocalization.Away.lift z (g := u.toRingHom) hzu
  let φ : T →+* S := IsLocalization.Away.lift z (g := w.toRingHom) hzw
  have hi P : ι (v P) = u P := IsLocalization.Away.lift_eq ..
  have hf P : φ (v P) = w P := IsLocalization.Away.lift_eq ..
  have inj : Function.Injective ι := by
    apply IsLocalization.injective_of_map_algebraMap_zero (M := Submonoid.powers z)
    intro P hP
    change ι (v P) = 0 at hP
    rw [hi, ← map_zero u] at hP
    rw [hu hP, map_zero]
  have : Nontrivial T := ι.domain_nontrivial
  have : CharP T p := CharP.of_ringHom_of_ne_zero
    (algebraMap (ZMod p) T) p (Fact.out (p := p.Prime)).ne_zero
  obtain ⟨yT, hT⟩ := symbolic_graph Z N v hzv m
  apply diff_specialize Z N v D F G hT hs φ (by simp [hf, w])
  exact diff_descend Z N u D F G hy v hT ι inj hi h0

end symbolic

open OAI.NumberTheory.Vojta.Geometry.Jacobian.Count

variable [DecidableEq I]

variable [Fintype I]

variable [CharP R p] [Algebra (ZMod p) R]

/-- Path for the chart, writing out the determinant twist. -/
lemma path (h : ImplicitWittTransition)
    (u : MvPolynomial I (ZMod p) →ₐ[ZMod p] R)
    (G : Finset R) (b : ℝ) (hb : 1 ≤ b)
    (hd : ∀ a, (equations Z N a).totalDegree ≤ b) (l : ℕ)
    (hg : GoodChart Z N (ZMod p) (integral u) G b l)
    (m D : ℕ) :
    ∃ ls : List (Module.End R (PosPoly I m R)), ls.length ≤ l + 1 ∧
      (∀ t ∈ ls, Move (ZMod p) G p D (moveCost b) t) ∧ IsUnit (integral u Z) ∧
      ∃ y, OnGraph Z N (symbolic u m) y ∧
        ∀ g, C (integral u Z) ^ (2 * Fintype.card I * D) * aeval (positive y) g =
          C (integral u (clearedJacobian Z N)) ^ D * ls.prod g := by
  let f := integral u
  obtain ⟨q, hq, hqc, hx, hY, hM, ⟨B, hm, hB⟩, ls, hl, hp, hs⟩ := hg
  have hz : IsUnit (integral u Z) := isUnit_iff_exists_inv.mpr ⟨q, hq⟩
  obtain ⟨y, hy⟩ := symbolic_graph Z N u hz m
  let M := jac Z N f q
  let F (a) := map (Int.castRingHom (W p (m+1) (ZMod p))) (equations Z N a)
  let z := Sum.elim (symbolic u m) y
  have hu : positive y = fun (i, n) => C ((1 : R) ^ (p ^ (n.val + 1))) *
      (z (Sum.inr i)).slot n.succ := by
    funext ⟨i, n⟩
    simp [positive, z]
  have one : (1 : R) ∈ cost (ZMod p) G b := one_mem_cost (zero_le_one.trans hb)
  have H : AdmitsPath (ZMod p) G p D (moveCost b) (l+1) (positive y) M := by
    rw [hu, ← hl]
    refine h G b hb F ?_ (clift N f q) ?_ Sum.inl Sum.inr z ?_ ?_
      (fun i n => symbolic_slot u i n)
      (Blift M) ?_ (Llift q) ?_ ?_ (fun _ => 1) (fun _ => one)
      M (fun i j => (one_mul _).symm) B hm hB ls hp hs D
    · exact fun i => (Nat.cast_le.mpr (map_totalDegree_le _ _)).trans (hd i)
    · rintro (i|i)
      · exact hx i
      · exact hY i
    · intro i
      dsimp only [F]
      rw [int_eval_map, equations, map_sub, map_mul, aeval_rename, aeval_rename, aeval_X]
      exact sub_eq_zero.mpr (hy.2 i).symm
    · rintro (i|i)
      · rw [clift, Sum.elim_inl]
        dsimp only [f]
        rw [integral_X]
        rfl
      · change W.base (y i) = C (integral u (N i) * q)
        have hh := congrArg W.base (hy.2 i)
        rw [map_mul, symbolic_base_eval, symbolic_base_eval] at hh
        rw [map_mul, hh, mul_right_comm, ← map_mul, hq, map_one, one_mul]
    · rintro (i|i) j
      · rw [Blift, Sum.elim_inl]
        split
        · exact one
        · exact Submodule.zero_mem _
      · exact hM _ _
    · rintro (i|i) j
      · exact Submodule.zero_mem _
      · rw [Llift, Sum.elim_inr]
        split
        · exact hqc
        · exact Submodule.zero_mem _
    · intro j t
      simp only [F, pderiv_map, int_eval_map]
      exact jacobian Z N f q hq j t
  obtain ⟨path, hlen, moves, eval⟩ := H
  refine ⟨path, hlen, moves, hz, y, hy, ?_⟩
  have eq : (integral u Z) ^ (2 * Fintype.card I) * M.det = integral u (clearedJacobian Z N) := by
    dsimp only [M, f]
    rw [det_jac, ← mul_assoc, ← mul_pow, hq, one_pow, one_mul]
  intro g
  rw [eval, ← mul_assoc, ← map_pow, ← map_mul, pow_mul _ _ D, ← mul_pow, eq, map_pow]

end OAI.NumberTheory.Vojta.Geometry.Jacobian.Transition
end
end

section
-- module Solutions.OAIQ844VE.Vojta_Geometry_WittTransition_RationalChart
attribute [-instance] _root_.AlgebraicGeometry.AffineSpace.instSmoothOverSchemeInferInstanceOverClass_solutions _root_.AlgebraicGeometry.IsSchemeTheoreticallyDominant.instToImage_solutions _root_.AlgebraicGeometry.Scheme.IdealSheafData.instIsIntegralSubschemeVanishingIdealClosureCarrierCarrierCommRingCatSingletonSet_solutions _root_.AlgebraicGeometry.Scheme.IdealSheafData.instIsReducedSubschemeVanishingIdeal_solutions _root_.AlgebraicGeometry.flat_fromSpecStalk _root_.OAI.NumberTheory.EffectiveVojta.ManySortedModel.instCommRingZ _root_.OAI.NumberTheory.EffectiveVojta.ManySortedModel.instCommSemiringN _root_.OAI.NumberTheory.EffectiveVojta.ManySortedModel.instFieldQ _root_.OAI.NumberTheory.Transcendence.GA.Exterior.instAlgebraDeg0 _root_.OAI.NumberTheory.Transcendence.GA.Piece.instCommRingDeg0 _root_.OAI.NumberTheory.Transcendence.GA.Piece.instMulDeg0 _root_.OAI.NumberTheory.Transcendence.GA.Piece.instNatCastDeg0 _root_.OAI.NumberTheory.Transcendence.GA.Piece.instOneDeg0 _root_.OAI.NumberTheory.Transcendence.GA.Piece.instPowDeg0Nat _root_.OAI.NumberTheory.Transcendence.GA.instAlgebraDeg0Carrier _root_.OAI.NumberTheory.Transcendence.GA.instModuleDeg0Piece _root_.OAI.NumberTheory.Transcendence.GA.instSMulDeg0Piece
attribute [-simp] _root_.DualNumber.fst_self_algebraMap _root_.DualNumber.snd_self_algebraMap _root_.Finsupp.degree_sumElim _root_.MvPolynomial.coeff_monomial_apply _root_.MvPolynomial.coeff_zero_apply _root_.OAI.NumberTheory.ABC.Decoder.NormalForm.N_cell _root_.OAI.NumberTheory.ABC.Decoder.NormalForm.N_mul_N _root_.OAI.NumberTheory.ABC.Decoder.NormalForm.cell_coords_N _root_.OAI.NumberTheory.ABC.Decoder.NormalForm.slot_hi _root_.OAI.NumberTheory.ABC.Decoder.NormalForm.slot_lo _root_.OAI.NumberTheory.ABC.Witt.Jet.refl _root_.OAI.NumberTheory.ABC.Witt.W.algHom_map_C _root_.OAI.NumberTheory.ABC.Witt.W.base_map _root_.OAI.NumberTheory.ABC.Witt.W.map_id _root_.OAI.NumberTheory.ABC.Witt.W.map_teich _root_.OAI.NumberTheory.ABC.Witt.WDeg.zero _root_.OAI.NumberTheory.ABC.Witt.WEnergy.zero _root_.OAI.NumberTheory.ABC.Witt.WHomog.zero _root_.OAI.NumberTheory.ABC.Witt.WLow.zero _root_.OAI.NumberTheory.ABC.Witt.base_wx _root_.OAI.NumberTheory.ABC.Witt.constantCoeff_invDeriv _root_.OAI.NumberTheory.ABC.Witt.constantCoeff_shift _root_.OAI.NumberTheory.ABC.Witt.expandW_C _root_.OAI.NumberTheory.ABC.Witt.expandW_X _root_.OAI.NumberTheory.ABC.Witt.invDeriv_zero _root_.OAI.NumberTheory.ABC.Witt.map_map_map_C _root_.OAI.NumberTheory.ABC.Witt.map_map_wx _root_.OAI.NumberTheory.ABC.Witt.map_shift_wx _root_.OAI.NumberTheory.ABC.Witt.map_waeval_wx _root_.OAI.NumberTheory.ABC.Witt.mem_invSupport_iff _root_.OAI.NumberTheory.ABC.Witt.shift_C _root_.OAI.NumberTheory.ABC.Witt.shift_neg_shift _root_.OAI.NumberTheory.ABC.Witt.shift_shift_neg _root_.OAI.NumberTheory.ABC.Witt.shift_zero _root_.OAI.NumberTheory.ABC.Witt.slot_wx _root_.OAI.NumberTheory.ABC.Witt.waeval_C _root_.OAI.NumberTheory.ABC.Witt.waeval_X _root_.OAI.NumberTheory.ABC.Witt.waeval_wx _root_.OAI.NumberTheory.ABC.Witt.waeval_zero _root_.OAI.NumberTheory.ABC.Witt.waeval_zero'
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

/-!
# Rational chart certificate from transitions and concentration

Here we obtain `RationalCertificate` by feeding the transition paths into
`LongJets`. In particular we have to descend from positive-slot polynomials with
coefficient fractions (the output of the concentration theorem) to full slot polynomials
with the requisite weighted degrees. This is straightforward after clearing denominators,
which only charges the base degrees.
-/

noncomputable section
namespace OAI.NumberTheory.Vojta.Geometry.Jacobian
open MvPolynomial OAI.NumberTheory.ABC.Witt OAI.NumberTheory.Vojta.Geometry.Jacobian.Count Transition

variable {I : Type} [Fintype I] {m p : ℕ}

variable [Fact p.Prime] {R : Type} [Field R] [Algebra (ZMod p) R]
  {G : Finset R} {D ε : ℝ}

lemma present
    (u : MvPolynomial I (ZMod p) →ₐ[ZMod p] R)
    (d : ℕ) (q : R)
    (hq : ∀ a ∈ cost (ZMod p) G (ε * D), ∃ P, u P = q * a ∧
      (P.totalDegree : ℝ) ≤ d * (ε * D))
    (g : PosPoly I m R) (hg : Typical (ZMod p) G p D ε g)
    {J : Type} (x y : I → J) (z : J → W p (m+1) (PosPoly I m R))
    (hz : ∀ i, W.base (z (x i)) = C (u (X i))) :
    ∃ F : WP J (m+1) (ZMod p),
      (∀ k ∈ F.vars, k.2 = 0 ∨ k.1 ∈ Set.range y) ∧
      waeval z F = C q * aeval (positive (z ∘ y)) g ∧
      ∀ (v : J → ℝ) (_ : ∀ j, 0 ≤ v j) (c : ℝ) (_ : 0 ≤ c) (_ : ∀ i, v (x i) ≤ c),
        Deg (scaledWt p v) (c * (d * (ε * D)) +
          (∑ i, v (y i)) * ((1 + ε) * D)) F := by
  choose P hP hd using fun e => hq _ (hg.coeff_mem e)
  let xb (i) : J × Fin (m+1) := (x i, 0)
  let yp (j : I × Fin m) : J × Fin (m+1) := (y j.1, j.2.succ)
  refine ⟨∑ e ∈ g.support, rename xb (P e) * rename yp (monomial e 1), ?_, ?_, ?_⟩
  · classical
    intro k hk
    obtain ⟨e, _, he⟩ := Finset.mem_biUnion.mp (vars_sum_subset _ _ hk)
    rcases Finset.mem_union.mp (vars_mul _ _ he) with h|h
    · obtain ⟨_, _, rfl⟩ := mem_vars_rename _ _ h
      exact Or.inl rfl
    · obtain ⟨j, _, rfl⟩ := mem_vars_rename _ _ h
      exact Or.inr ⟨j.1, rfl⟩
  · conv_rhs => rw [g.as_sum, map_sum, Finset.mul_sum]
    rw [map_sum]
    apply Finset.sum_congr rfl
    intro e _
    have base : (waeval z).comp (rename xb) =
        (IsScalarTower.toAlgHom (ZMod p) R (PosPoly I m R)).comp u :=
      MvPolynomial.algHom_ext fun i => by
        rw [AlgHom.comp_apply, rename_X, waeval, aeval_X]
        exact hz i
    have he : waeval z (rename xb (P e)) = C (u (P e)) :=
      DFunLike.congr_fun base (P e)
    rw [map_mul, he, hP, map_mul, waeval, aeval_rename, aeval_monomial, aeval_monomial,
      map_one, one_mul, mul_assoc]
    rfl
  · intro v hv c hc hx
    apply Deg.sum
    intro e he
    apply Deg.mul
    · exact (((Deg.total _).mono (hd e)).scaled hc).rename
        (by simpa [xb, scaledWt, wt] using hx)
    · let w (j : I × Fin m) := v (y j.1) * (p : ℝ) ^ (j.2.val + 1)
      refine (Deg.monomial (w := w) ?_).rename (fun _ => le_refl _)
      rw [show Finsupp.weight w e = _ from decompose_weight (v ∘ y) e, Finset.sum_mul]
      apply Finset.sum_le_sum
      intro i _
      apply mul_le_mul_of_nonneg_left _ (hv _)
      linarith [(abs_le.mp (hg.wt e he i)).2]

end OAI.NumberTheory.Vojta.Geometry.Jacobian
end
end

section
-- module Solutions.OAIQ844VE.EffectiveVojta_Jacobian_ChartCertificate
attribute [-instance] _root_.AlgebraicGeometry.AffineSpace.instSmoothOverSchemeInferInstanceOverClass_solutions _root_.AlgebraicGeometry.IsSchemeTheoreticallyDominant.instToImage_solutions _root_.AlgebraicGeometry.Scheme.IdealSheafData.instIsIntegralSubschemeVanishingIdealClosureCarrierCarrierCommRingCatSingletonSet_solutions _root_.AlgebraicGeometry.Scheme.IdealSheafData.instIsReducedSubschemeVanishingIdeal_solutions _root_.AlgebraicGeometry.flat_fromSpecStalk _root_.OAI.NumberTheory.Transcendence.GA.Piece.instMulDeg0 _root_.OAI.NumberTheory.Transcendence.GA.Piece.instNatCastDeg0 _root_.OAI.NumberTheory.Transcendence.GA.Piece.instOneDeg0 _root_.OAI.NumberTheory.Transcendence.GA.Piece.instPowDeg0Nat
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

/-!
# Rational chart polynomial with explicit thresholds

The bounds on the degrees and numbers of chart generators combine
with the explicit threshold on Witt length to produce a polynomial
admitting representatives on all charts.
-/

namespace OAI.NumberTheory.EffectiveVojta.Jacobian.Charts

open OAI.NumberTheory.Vojta.Geometry.Jacobian Count Transition
open MvPolynomial Filter Real

theorem ec70422_944_1_5 :
    ∀ (x : Real), And (@LT.lt.{0} Real Real.instLT (@OfNat.ofNat.{0} Real (nat_lit 0) (@Zero.toOfNat0.{0} Real Real.instZero)) (Real.exp (Real.exp x))) (@Eq.{1} Real (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.false (Real.exp (Real.exp x))) (Real.exp x)) :=
  fun (x : Real) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Rules.exp_false (Real.exp x)

theorem ec70422_944_1_20 :
    ∀ (n : Nat) (x y : Real), @LT.lt.{0} Real Real.instLT (@OfNat.ofNat.{0} Real (nat_lit 0) (@Zero.toOfNat0.{0} Real Real.instZero)) (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.sgn Bool.false x) → @LE.le.{0} Real Real.instLE (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.swell (nat_lit 0) (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.sgn Bool.false x)) (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.swell n (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.sgn Bool.false y)) → @LE.le.{0} Real Real.instLE (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.amount Bool.false (nat_lit 0) x) (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.amount Bool.false n y) :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Rules.compareLe Bool.false Bool.false Bool.false (nat_lit 0)

variable {n K : ℝ} {m : ℕ} {I : Type} [Fintype I]

omit [Fintype I] in
theorem ec70422_1298_1_46 :
    ∀ (n : Nat) (x y : Real), @LT.lt.{0} Real Real.instLT (@OfNat.ofNat.{0} Real (nat_lit 0) (@Zero.toOfNat0.{0} Real Real.instZero)) (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.sgn Bool.false x) → @LE.le.{0} Real Real.instLE (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.swell (nat_lit 0) (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.sgn Bool.false x)) (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.swell n (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.sgn Bool.false y)) → @LE.le.{0} Real Real.instLE (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.amount Bool.false (nat_lit 0) x) (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.amount Bool.false n y) :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Rules.compareLe Bool.false Bool.false Bool.false (nat_lit 0)

omit [Fintype I] in
@[reducible] noncomputable def ec70422_1298_1_53 :
    Real → Real :=
  fun (n : Real) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale (nat_lit 8) (ec70422_1298_1_4 n)

omit [Fintype I] in
@[reducible] noncomputable def ec70422_1298_1_68 :
    Real → Real :=
  fun (n : Real) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale (nat_lit 512) (ec70422_1298_1_4 n)

omit [Fintype I] in
@[reducible] noncomputable def ec70422_1298_1_71 :
    Real :=
  OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale (nat_lit 1280) ec70422_1298_1_33

omit [Fintype I] in
@[reducible] noncomputable def ec70422_1298_1_76 :
    Real :=
  OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale (nat_lit 100) ec70422_1298_1_37

omit [Fintype I] in
@[reducible] noncomputable def ec70422_1298_1_77 :
    Real :=
  OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale (nat_lit 512) ec70422_1298_1_34

omit [Fintype I] in
@[reducible] noncomputable def ec70422_1298_1_79 :
    Real :=
  OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale (nat_lit 256) ec70422_1298_1_36

omit [Fintype I] in
@[reducible] noncomputable def ec70422_1298_1_83 :
    Real :=
  OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale (nat_lit 1) ec70422_1298_1_37

omit [Fintype I] in
@[reducible] noncomputable def ec70422_1298_1_87 :
    Real :=
  OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale (nat_lit 256) ec70422_1298_1_33

omit [Fintype I] in
@[reducible] noncomputable def ec70422_1298_1_89 :
    Real :=
  OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale (nat_lit 12800) ec70422_1298_1_36

omit [Fintype I] in
theorem ec70422_1298_1_90 :
    ∀ (x y : Real), @LT.lt.{0} Real Real.instLT (@OfNat.ofNat.{0} Real (nat_lit 0) (@Zero.toOfNat0.{0} Real Real.instZero)) (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.sgn Bool.false x) → @LE.le.{0} Real Real.instLE (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.swell (nat_lit 0) (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.sgn Bool.false x)) (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.swell (nat_lit 1) (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.sgn Bool.false y)) → @LE.le.{0} Real Real.instLE (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.amount Bool.false (nat_lit 0) x) (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.amount Bool.false (nat_lit 1) y) :=
  ec70422_1298_1_46 (nat_lit 1)

omit [Fintype I] in
@[reducible] noncomputable def ec70422_1298_1_196 :
    Real → Real :=
  OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.add ec70422_1298_1_125

omit [Fintype I] in
theorem ec70422_1298_1_241 :
    ∀ (y a b c : Real), @Eq.{1} Real ec70422_1298_1_223 a → @Eq.{1} Real y b → @Eq.{1} Real (@HMul.hMul.{0, 0, 0} Real Real Real (@instHMul.{0} Real Real.instMul) a b) c → @Eq.{1} Real (@HMul.hMul.{0, 0, 0} Real Real Real (@instHMul.{0} Real Real.instMul) ec70422_1298_1_223 y) c :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Monomial.Proof.merge ec70422_1298_1_223

omit [Fintype I] in
@[reducible] noncomputable def ec70422_1298_1_247 :
    Real :=
  OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.add ec70422_1298_1_83 ec70422_1298_1_36

omit [Fintype I] in
theorem ec70422_1298_1_288 :
    @Eq.{1} Real ec70422_1298_1_223 (@HMul.hMul.{0, 0, 0} Real Real Real (@instHMul.{0} Real Real.instMul) ec70422_1298_1_223 (@OfNat.ofNat.{0} Real (nat_lit 1) (@One.toOfNat1.{0} Real Real.instOne))) :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Monomial.Proof.single ec70422_1298_1_223

omit [Fintype I] in
theorem ec70422_1298_1_298 :
    And (@LE.le.{0} Real Real.instLE (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale (nat_lit 405) (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.false (@OfNat.ofNat.{0} Real (nat_lit 2) (@instOfNatAtLeastTwo.{0} Real (nat_lit 2) Real.instNatCast (@Nat.instAtLeastTwoHAddOfNat (@OfNat.ofNat.{0} Nat (nat_lit 1) (instOfNatNat (nat_lit 1))) (@Nat.instNeZeroSucc (@OfNat.ofNat.{0} Nat (nat_lit 0) (instOfNatNat (nat_lit 0))))))))) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale (nat_lit 256) (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.Scale.K Bool.false (nat_lit 3) (@OfNat.ofNat.{0} Nat (nat_lit 1) (instOfNatNat (nat_lit 1)))))) (@LE.le.{0} Real Real.instLE (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale (nat_lit 256) (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.Scale.K Bool.false (nat_lit 3) (@OfNat.ofNat.{0} Nat (nat_lit 1) (instOfNatNat (nat_lit 1))))) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale (nat_lit 406) (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.false (@OfNat.ofNat.{0} Real (nat_lit 2) (@instOfNatAtLeastTwo.{0} Real (nat_lit 2) Real.instNatCast (@Nat.instAtLeastTwoHAddOfNat (@OfNat.ofNat.{0} Nat (nat_lit 1) (instOfNatNat (nat_lit 1))) (@Nat.instNeZeroSucc (@OfNat.ofNat.{0} Nat (nat_lit 0) (instOfNatNat (nat_lit 0)))))))))) :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Rules.Scale.enclose Bool.false (nat_lit 3) (nat_lit 256) (nat_lit 405) (nat_lit 406) (@Eq.refl.{1} Bool Bool.true) (@Eq.refl.{1} Bool Bool.true)

omit [Fintype I] in
theorem ec70422_1298_1_305 :
    @LE.le.{0} Real Real.instLE (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale (nat_lit 594) (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.false (@OfNat.ofNat.{0} Real (nat_lit 2) (@instOfNatAtLeastTwo.{0} Real (nat_lit 2) Real.instNatCast (@Nat.instAtLeastTwoHAddOfNat (@OfNat.ofNat.{0} Nat (nat_lit 1) (instOfNatNat (nat_lit 1))) (@Nat.instNeZeroSucc (@OfNat.ofNat.{0} Nat (nat_lit 0) (instOfNatNat (nat_lit 0))))))))) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale (nat_lit 256) (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.Scale.K Bool.false (nat_lit 5) (@OfNat.ofNat.{0} Nat (nat_lit 1) (instOfNatNat (nat_lit 1))))) :=
  (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.Scale.enclose Bool.false (nat_lit 5) (nat_lit 256) (nat_lit 594) (nat_lit 595) (@Eq.refl.{1} Bool Bool.true) (@Eq.refl.{1} Bool Bool.true)).1

omit [Fintype I] in
theorem ec70422_1298_1_372 :
    ∀ (n : Real), @Eq.{1} Real (@Nat.cast.{0} Real Real.instNatCast (@HAdd.hAdd.{0, 0, 0} Nat Nat Nat (@instHAdd.{0} Nat instAddNat) (ec70422_1298_1_227 n) ec70422_1298_1_66)) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.add (@Nat.cast.{0} Real Real.instNatCast (ec70422_1298_1_227 n)) (@Nat.cast.{0} Real Real.instNatCast ec70422_1298_1_66)) :=
  fun (n : Real) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Rules.nat_add (ec70422_1298_1_227 n) ec70422_1298_1_66

omit [Fintype I] in
@[reducible] noncomputable def ec70422_1298_1_373 :
    Real → Real → Real :=
  fun (n : Real) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.add (ec70422_1298_1_359 n)

omit [Fintype I] in
@[reducible] noncomputable def ec70422_1298_1_385 :
    Real → Real :=
  ec70422_1298_1_114 ec70422_1298_1_223

omit [Fintype I] in
theorem ec70422_1298_1_392 :
    ∀ (n : Real), And (@LT.lt.{0} Real Real.instLT (@OfNat.ofNat.{0} Real (nat_lit 0) (@Zero.toOfNat0.{0} Real Real.instZero)) (Real.exp (ec70422_1298_1_388 n))) (@Eq.{1} Real (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.false (Real.exp (ec70422_1298_1_388 n))) (ec70422_1298_1_388 n)) :=
  fun (n : Real) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Rules.exp_false (ec70422_1298_1_388 n)

omit [Fintype I] in
theorem ec70422_1298_1_399 :
    ∀ (n : Real), @LT.lt.{0} Real Real.instLT (@OfNat.ofNat.{0} Real (nat_lit 0) (@Zero.toOfNat0.{0} Real Real.instZero)) (Real.exp (ec70422_1298_1_388 n)) :=
  fun (n : Real) ↦ (ec70422_1298_1_392 n).1

omit [Fintype I] in
@[reducible] noncomputable def ec70422_1298_1_418 :
    Real → Real :=
  fun (n : Real) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale (nat_lit 64) (ec70422_1298_1_402 n)

omit [Fintype I] in
@[reducible] noncomputable def ec70422_1298_1_421 :
    Real :=
  ec70422_1298_1_385 ec70422_1298_1_69

omit [Fintype I] in
@[reducible] noncomputable def ec70422_1298_1_423 :
    Real :=
  OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale (nat_lit 100) ec70422_1298_1_408

omit [Fintype I] in
@[reducible] noncomputable def ec70422_1298_1_424 :
    Real :=
  OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale (nat_lit 594) ec70422_1298_1_408

omit [Fintype I] in
@[reducible] noncomputable def ec70422_1298_1_425 :
    Real :=
  OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale (nat_lit 1) ec70422_1298_1_408

omit [Fintype I] in
@[reducible] noncomputable def ec70422_1298_1_429 :
    Real :=
  OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale (nat_lit 10) ec70422_1298_1_408

omit [Fintype I] in
@[reducible] noncomputable def ec70422_1298_1_431 :
    Real :=
  OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale (nat_lit 26) ec70422_1298_1_408

omit [Fintype I] in
@[reducible] noncomputable def ec70422_1298_1_434 :
    Real :=
  OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale (nat_lit 512) ec70422_1298_1_411

omit [Fintype I] in
theorem ec70422_1298_1_452 :
    @Eq.{1} Real (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.false ec70422_1298_1_390) (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.Scale.K Bool.false (nat_lit 10) (nat_lit 1)) :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Rules.Scale.liftUnit Bool.false ec70422_1298_1_390 Bool.false (nat_lit 10) (nat_lit 1) (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.Scale.nat (nat_lit 10))

omit [Fintype I] in
theorem ec70422_1298_1_471 :
    ∀ (n : Real), @Eq.{1} Real (@Nat.cast.{0} Real Real.instNatCast (@HAdd.hAdd.{0, 0, 0} Nat Nat Nat (@instHAdd.{0} Nat instAddNat) (ec70422_1298_1_415 n) ec70422_1298_1_66)) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.add (@Nat.cast.{0} Real Real.instNatCast (ec70422_1298_1_415 n)) (@Nat.cast.{0} Real Real.instNatCast ec70422_1298_1_66)) :=
  fun (n : Real) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Rules.nat_add (ec70422_1298_1_415 n) ec70422_1298_1_66

omit [Fintype I] in
theorem ec70422_1298_1_495 :
    @Eq.{1} Real (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.Scale.coeff (@HAdd.hAdd.{0, 0, 0} Nat Nat Nat (@instHAdd.{0} Nat instAddNat) (nat_lit 0) (@OfNat.ofNat.{0} Nat (nat_lit 1) (instOfNatNat (nat_lit 1)))) ec70422_1298_1_390) (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.sgn Bool.false (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.Scale.coeff (nat_lit 10) ec70422_1298_1_69)) :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Rules.Scale.linear ec70422_1298_1_390 ec70422_1298_1_69 Bool.false (nat_lit 10) (nat_lit 0) (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.Scale.nat (nat_lit 10))

omit [Fintype I] in
theorem ec70422_1298_1_496 :
    ∀ (n : Real), OAI.NumberTheory.Transcendence.Arith.Scl.Rules.Scale (@HMul.hMul.{0, 0, 0} Real Real Real (@instHMul.{0} Real Real.instMul) ec70422_1298_1_144 (ec70422_1298_1_323 n)) (ec70422_1298_1_323 n) Bool.false (nat_lit 4) (nat_lit 1) :=
  fun (n : Real) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Rules.Scale.left ec70422_1298_1_144 (ec70422_1298_1_323 n) Bool.false (nat_lit 4) (nat_lit 1) (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.Scale.nat ec70422_1298_1_65)

omit [Fintype I] in
@[reducible] noncomputable def ec70422_1298_1_498 :
    Real :=
  ec70422_1298_1_196 ec70422_1298_1_431

omit [Fintype I] in
theorem ec70422_1298_1_621 :
    ∀ (n : Real), And (@LT.lt.{0} Real Real.instLT (@OfNat.ofNat.{0} Real (nat_lit 0) (@Zero.toOfNat0.{0} Real Real.instZero)) (ec70422_1298_1_567 n) → @LT.lt.{0} Real Real.instLT (@OfNat.ofNat.{0} Real (nat_lit 0) (@Zero.toOfNat0.{0} Real Real.instZero)) ec70422_1298_1_33 → @LT.lt.{0} Real Real.instLT (@OfNat.ofNat.{0} Real (nat_lit 0) (@Zero.toOfNat0.{0} Real Real.instZero)) (@HMul.hMul.{0, 0, 0} Real Real Real (@instHMul.{0} Real Real.instMul) (ec70422_1298_1_567 n) ec70422_1298_1_33)) (And (@LT.lt.{0} Real Real.instLT (@OfNat.ofNat.{0} Real (nat_lit 0) (@Zero.toOfNat0.{0} Real Real.instZero)) (ec70422_1298_1_567 n) → @LT.lt.{0} Real Real.instLT ec70422_1298_1_33 (@OfNat.ofNat.{0} Real (nat_lit 0) (@Zero.toOfNat0.{0} Real Real.instZero)) → @LT.lt.{0} Real Real.instLT (@HMul.hMul.{0, 0, 0} Real Real Real (@instHMul.{0} Real Real.instMul) (ec70422_1298_1_567 n) ec70422_1298_1_33) (@OfNat.ofNat.{0} Real (nat_lit 0) (@Zero.toOfNat0.{0} Real Real.instZero))) (And (@LT.lt.{0} Real Real.instLT (ec70422_1298_1_567 n) (@OfNat.ofNat.{0} Real (nat_lit 0) (@Zero.toOfNat0.{0} Real Real.instZero)) → @LT.lt.{0} Real Real.instLT (@OfNat.ofNat.{0} Real (nat_lit 0) (@Zero.toOfNat0.{0} Real Real.instZero)) ec70422_1298_1_33 → @LT.lt.{0} Real Real.instLT (@HMul.hMul.{0, 0, 0} Real Real Real (@instHMul.{0} Real Real.instMul) (ec70422_1298_1_567 n) ec70422_1298_1_33) (@OfNat.ofNat.{0} Real (nat_lit 0) (@Zero.toOfNat0.{0} Real Real.instZero))) (And (@LT.lt.{0} Real Real.instLT (ec70422_1298_1_567 n) (@OfNat.ofNat.{0} Real (nat_lit 0) (@Zero.toOfNat0.{0} Real Real.instZero)) → @LT.lt.{0} Real Real.instLT ec70422_1298_1_33 (@OfNat.ofNat.{0} Real (nat_lit 0) (@Zero.toOfNat0.{0} Real Real.instZero)) → @LT.lt.{0} Real Real.instLT (@OfNat.ofNat.{0} Real (nat_lit 0) (@Zero.toOfNat0.{0} Real Real.instZero)) (@HMul.hMul.{0, 0, 0} Real Real Real (@instHMul.{0} Real Real.instMul) (ec70422_1298_1_567 n) ec70422_1298_1_33)) (And (@LE.le.{0} Real Real.instLE (@OfNat.ofNat.{0} Real (nat_lit 0) (@Zero.toOfNat0.{0} Real Real.instZero)) (ec70422_1298_1_567 n) → @LE.le.{0} Real Real.instLE (@OfNat.ofNat.{0} Real (nat_lit 0) (@Zero.toOfNat0.{0} Real Real.instZero)) ec70422_1298_1_33 → @LE.le.{0} Real Real.instLE (@OfNat.ofNat.{0} Real (nat_lit 0) (@Zero.toOfNat0.{0} Real Real.instZero)) (@HMul.hMul.{0, 0, 0} Real Real Real (@instHMul.{0} Real Real.instMul) (ec70422_1298_1_567 n) ec70422_1298_1_33)) (And (@LE.le.{0} Real Real.instLE (@OfNat.ofNat.{0} Real (nat_lit 0) (@Zero.toOfNat0.{0} Real Real.instZero)) (ec70422_1298_1_567 n) → @LE.le.{0} Real Real.instLE ec70422_1298_1_33 (@OfNat.ofNat.{0} Real (nat_lit 0) (@Zero.toOfNat0.{0} Real Real.instZero)) → @LE.le.{0} Real Real.instLE (@HMul.hMul.{0, 0, 0} Real Real Real (@instHMul.{0} Real Real.instMul) (ec70422_1298_1_567 n) ec70422_1298_1_33) (@OfNat.ofNat.{0} Real (nat_lit 0) (@Zero.toOfNat0.{0} Real Real.instZero))) (And (@LE.le.{0} Real Real.instLE (ec70422_1298_1_567 n) (@OfNat.ofNat.{0} Real (nat_lit 0) (@Zero.toOfNat0.{0} Real Real.instZero)) → @LE.le.{0} Real Real.instLE (@OfNat.ofNat.{0} Real (nat_lit 0) (@Zero.toOfNat0.{0} Real Real.instZero)) ec70422_1298_1_33 → @LE.le.{0} Real Real.instLE (@HMul.hMul.{0, 0, 0} Real Real Real (@instHMul.{0} Real Real.instMul) (ec70422_1298_1_567 n) ec70422_1298_1_33) (@OfNat.ofNat.{0} Real (nat_lit 0) (@Zero.toOfNat0.{0} Real Real.instZero))) (And (@LE.le.{0} Real Real.instLE (ec70422_1298_1_567 n) (@OfNat.ofNat.{0} Real (nat_lit 0) (@Zero.toOfNat0.{0} Real Real.instZero)) → @LE.le.{0} Real Real.instLE ec70422_1298_1_33 (@OfNat.ofNat.{0} Real (nat_lit 0) (@Zero.toOfNat0.{0} Real Real.instZero)) → @LE.le.{0} Real Real.instLE (@OfNat.ofNat.{0} Real (nat_lit 0) (@Zero.toOfNat0.{0} Real Real.instZero)) (@HMul.hMul.{0, 0, 0} Real Real Real (@instHMul.{0} Real Real.instMul) (ec70422_1298_1_567 n) ec70422_1298_1_33)) (And (@LE.le.{0} Real Real.instLE (@OfNat.ofNat.{0} Real (nat_lit 0) (@Zero.toOfNat0.{0} Real Real.instZero)) (ec70422_1298_1_567 n) → @LE.le.{0} Real Real.instLE (ec70422_1298_1_567 n) (@OfNat.ofNat.{0} Real (nat_lit 0) (@Zero.toOfNat0.{0} Real Real.instZero)) → @Eq.{1} Real (@HMul.hMul.{0, 0, 0} Real Real Real (@instHMul.{0} Real Real.instMul) (ec70422_1298_1_567 n) ec70422_1298_1_33) (@OfNat.ofNat.{0} Real (nat_lit 0) (@Zero.toOfNat0.{0} Real Real.instZero))) (And (@LE.le.{0} Real Real.instLE (@OfNat.ofNat.{0} Real (nat_lit 0) (@Zero.toOfNat0.{0} Real Real.instZero)) ec70422_1298_1_33 → @LE.le.{0} Real Real.instLE ec70422_1298_1_33 (@OfNat.ofNat.{0} Real (nat_lit 0) (@Zero.toOfNat0.{0} Real Real.instZero)) → @Eq.{1} Real (@HMul.hMul.{0, 0, 0} Real Real Real (@instHMul.{0} Real Real.instMul) (ec70422_1298_1_567 n) ec70422_1298_1_33) (@OfNat.ofNat.{0} Real (nat_lit 0) (@Zero.toOfNat0.{0} Real Real.instZero))) (And (@LT.lt.{0} Real Real.instLT (@OfNat.ofNat.{0} Real (nat_lit 0) (@Zero.toOfNat0.{0} Real Real.instZero)) (@HMul.hMul.{0, 0, 0} Real Real Real (@instHMul.{0} Real Real.instMul) (ec70422_1298_1_567 n) ec70422_1298_1_33) → @Eq.{1} Real (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.false (@HMul.hMul.{0, 0, 0} Real Real Real (@instHMul.{0} Real Real.instMul) (ec70422_1298_1_567 n) ec70422_1298_1_33)) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.add (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.false (ec70422_1298_1_567 n)) (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.false ec70422_1298_1_33))) (@LT.lt.{0} Real Real.instLT (@HMul.hMul.{0, 0, 0} Real Real Real (@instHMul.{0} Real Real.instMul) (ec70422_1298_1_567 n) ec70422_1298_1_33) (@OfNat.ofNat.{0} Real (nat_lit 0) (@Zero.toOfNat0.{0} Real Real.instZero)) → @Eq.{1} Real (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.false (@HMul.hMul.{0, 0, 0} Real Real Real (@instHMul.{0} Real Real.instMul) (ec70422_1298_1_567 n) ec70422_1298_1_33)) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.add (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.false (ec70422_1298_1_567 n)) (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.false ec70422_1298_1_33))))))))))))) :=
  fun (n : Real) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Rules.mul_rules Bool.false (ec70422_1298_1_567 n) ec70422_1298_1_33

omit [Fintype I] in
@[reducible] noncomputable def ec70422_1298_1_735 :
    Real → Real :=
  fun (n : Real) ↦ ec70422_1298_1_385 (ec70422_1298_1_567 n)

omit [Fintype I] in
@[reducible] noncomputable def ec70422_1298_1_780 :
    Real → Real :=
  fun (n : Real) ↦ ec70422_1298_1_629 n ec70422_1298_1_421

omit [Fintype I] in
@[reducible] noncomputable def ec70422_1298_1_789 :
    Real → Real :=
  fun (n : Real) ↦ ec70422_1298_1_385 (ec70422_1298_1_663 n)

omit [Fintype I] in
theorem ec70422_1298_1_897 :
    ∀ (n : Real), And (@LE.le.{0} Real Real.instLE (ec70422_1298_1_723 n) (@OfNat.ofNat.{0} Real (nat_lit 0) (@Zero.toOfNat0.{0} Real Real.instZero)) → @LE.le.{0} Real Real.instLE (@OfNat.ofNat.{0} Real (nat_lit 0) (@Zero.toOfNat0.{0} Real Real.instZero)) (ec70422_1298_1_733 n) → @LE.le.{0} Real Real.instLE (@HMul.hMul.{0, 0, 0} Real Real Real (@instHMul.{0} Real Real.instMul) (ec70422_1298_1_723 n) (ec70422_1298_1_733 n)) (@OfNat.ofNat.{0} Real (nat_lit 0) (@Zero.toOfNat0.{0} Real Real.instZero))) (And (@LE.le.{0} Real Real.instLE (ec70422_1298_1_723 n) (@OfNat.ofNat.{0} Real (nat_lit 0) (@Zero.toOfNat0.{0} Real Real.instZero)) → @LE.le.{0} Real Real.instLE (ec70422_1298_1_733 n) (@OfNat.ofNat.{0} Real (nat_lit 0) (@Zero.toOfNat0.{0} Real Real.instZero)) → @LE.le.{0} Real Real.instLE (@OfNat.ofNat.{0} Real (nat_lit 0) (@Zero.toOfNat0.{0} Real Real.instZero)) (@HMul.hMul.{0, 0, 0} Real Real Real (@instHMul.{0} Real Real.instMul) (ec70422_1298_1_723 n) (ec70422_1298_1_733 n))) (And (@LE.le.{0} Real Real.instLE (@OfNat.ofNat.{0} Real (nat_lit 0) (@Zero.toOfNat0.{0} Real Real.instZero)) (ec70422_1298_1_723 n) → @LE.le.{0} Real Real.instLE (ec70422_1298_1_723 n) (@OfNat.ofNat.{0} Real (nat_lit 0) (@Zero.toOfNat0.{0} Real Real.instZero)) → @Eq.{1} Real (@HMul.hMul.{0, 0, 0} Real Real Real (@instHMul.{0} Real Real.instMul) (ec70422_1298_1_723 n) (ec70422_1298_1_733 n)) (@OfNat.ofNat.{0} Real (nat_lit 0) (@Zero.toOfNat0.{0} Real Real.instZero))) (And (@LE.le.{0} Real Real.instLE (@OfNat.ofNat.{0} Real (nat_lit 0) (@Zero.toOfNat0.{0} Real Real.instZero)) (ec70422_1298_1_733 n) → @LE.le.{0} Real Real.instLE (ec70422_1298_1_733 n) (@OfNat.ofNat.{0} Real (nat_lit 0) (@Zero.toOfNat0.{0} Real Real.instZero)) → @Eq.{1} Real (@HMul.hMul.{0, 0, 0} Real Real Real (@instHMul.{0} Real Real.instMul) (ec70422_1298_1_723 n) (ec70422_1298_1_733 n)) (@OfNat.ofNat.{0} Real (nat_lit 0) (@Zero.toOfNat0.{0} Real Real.instZero))) (And (@LT.lt.{0} Real Real.instLT (@OfNat.ofNat.{0} Real (nat_lit 0) (@Zero.toOfNat0.{0} Real Real.instZero)) (@HMul.hMul.{0, 0, 0} Real Real Real (@instHMul.{0} Real Real.instMul) (ec70422_1298_1_723 n) (ec70422_1298_1_733 n)) → @Eq.{1} Real (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.false (@HMul.hMul.{0, 0, 0} Real Real Real (@instHMul.{0} Real Real.instMul) (ec70422_1298_1_723 n) (ec70422_1298_1_733 n))) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.add (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.false (ec70422_1298_1_723 n)) (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.false (ec70422_1298_1_733 n)))) (@LT.lt.{0} Real Real.instLT (@HMul.hMul.{0, 0, 0} Real Real Real (@instHMul.{0} Real Real.instMul) (ec70422_1298_1_723 n) (ec70422_1298_1_733 n)) (@OfNat.ofNat.{0} Real (nat_lit 0) (@Zero.toOfNat0.{0} Real Real.instZero)) → @Eq.{1} Real (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.false (@HMul.hMul.{0, 0, 0} Real Real Real (@instHMul.{0} Real Real.instMul) (ec70422_1298_1_723 n) (ec70422_1298_1_733 n))) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.add (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.false (ec70422_1298_1_723 n)) (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.false (ec70422_1298_1_733 n)))))))) :=
  fun (n : Real) ↦ (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.mul_rules Bool.false (ec70422_1298_1_723 n) (ec70422_1298_1_733 n)).2.2.2.2.2.2

omit [Fintype I] in
theorem ec70422_1298_1_1438 :
    ∀ (n : Real), Not (@LE.le.{0} Real Real.instLE (ec70422_1298_1_893 n) (ec70422_1298_1_393 n)) → @LT.lt.{0} Real Real.instLT OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.zero (ec70422_1298_1_904 n) :=
  fun (n : Real) (h : Not (@LE.le.{0} Real Real.instLE (ec70422_1298_1_893 n) (ec70422_1298_1_393 n))) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.chainSW OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.zero (ec70422_1298_1_903 n) (ec70422_1298_1_904 n) (OAI.NumberTheory.Transcendence.Arith.Scl.chainSW OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.zero (ec70422_1298_1_896 n) (ec70422_1298_1_903 n) (OAI.NumberTheory.Transcendence.Arith.Scl.chainSW OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.zero (ec70422_1298_1_893 n) (ec70422_1298_1_896 n) (OAI.NumberTheory.Transcendence.Arith.Scl.chainWS OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.zero (ec70422_1298_1_393 n) (ec70422_1298_1_893 n) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.weaken OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.zero (ec70422_1298_1_393 n) (ec70422_1298_1_399 n)) (ec70422_1298_1_1437 n h)) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.eqLe (ec70422_1298_1_893 n) (ec70422_1298_1_896 n) (ec70422_1298_1_877 n))) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.eqLe (ec70422_1298_1_896 n) (ec70422_1298_1_903 n) (ec70422_1298_1_1055 n))) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.eqLe (ec70422_1298_1_903 n) (ec70422_1298_1_904 n) (ec70422_1298_1_1094 n))

omit [Fintype I] in
theorem ec70422_1646_1_3 :
    ∀ (K : Real), And (@Eq.{1} Real (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.false (@Inv.inv.{0} Real Real.instInv K)) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.false K))) (And (@LT.lt.{0} Real Real.instLT (@OfNat.ofNat.{0} Real (nat_lit 0) (@Zero.toOfNat0.{0} Real Real.instZero)) K → @LT.lt.{0} Real Real.instLT (@OfNat.ofNat.{0} Real (nat_lit 0) (@Zero.toOfNat0.{0} Real Real.instZero)) (@Inv.inv.{0} Real Real.instInv K)) (And (@LT.lt.{0} Real Real.instLT K (@OfNat.ofNat.{0} Real (nat_lit 0) (@Zero.toOfNat0.{0} Real Real.instZero)) → @LT.lt.{0} Real Real.instLT (@Inv.inv.{0} Real Real.instInv K) (@OfNat.ofNat.{0} Real (nat_lit 0) (@Zero.toOfNat0.{0} Real Real.instZero))) (And (@LE.le.{0} Real Real.instLE (@OfNat.ofNat.{0} Real (nat_lit 0) (@Zero.toOfNat0.{0} Real Real.instZero)) K → @LE.le.{0} Real Real.instLE (@OfNat.ofNat.{0} Real (nat_lit 0) (@Zero.toOfNat0.{0} Real Real.instZero)) (@Inv.inv.{0} Real Real.instInv K)) (@LE.le.{0} Real Real.instLE K (@OfNat.ofNat.{0} Real (nat_lit 0) (@Zero.toOfNat0.{0} Real Real.instZero)) → @LE.le.{0} Real Real.instLE (@Inv.inv.{0} Real Real.instInv K) (@OfNat.ofNat.{0} Real (nat_lit 0) (@Zero.toOfNat0.{0} Real Real.instZero)))))) :=
  fun (K : Real) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Rules.inv_rules Bool.false K

omit [Fintype I] in
theorem ec70422_1646_1_41 :
    ∀ (K : Real), @Eq.{1} Real (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.false (@Inv.inv.{0} Real Real.instInv K)) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.false K)) :=
  fun (K : Real) ↦ (ec70422_1646_1_3 K).1

omit [Fintype I] in
theorem ec70422_1646_1_45 :
    ∀ (K : Real), @LT.lt.{0} Real Real.instLT (@OfNat.ofNat.{0} Real (nat_lit 0) (@Zero.toOfNat0.{0} Real Real.instZero)) K → @LT.lt.{0} Real Real.instLT (@OfNat.ofNat.{0} Real (nat_lit 0) (@Zero.toOfNat0.{0} Real Real.instZero)) (@Inv.inv.{0} Real Real.instInv K) :=
  fun (K : Real) ↦ (ec70422_1646_1_3 K).2.1

omit [Fintype I] in
theorem ec70422_1646_1_58 :
    ∀ (n : Nat) (x y : Real), @LT.lt.{0} Real Real.instLT (@OfNat.ofNat.{0} Real (nat_lit 0) (@Zero.toOfNat0.{0} Real Real.instZero)) (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.sgn Bool.false x) → @LE.le.{0} Real Real.instLE (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.swell (nat_lit 0) (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.sgn Bool.false x)) (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.swell n (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.sgn Bool.false y)) → @LE.le.{0} Real Real.instLE (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.amount Bool.false (nat_lit 0) x) (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.amount Bool.false n y) :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Rules.compareLe Bool.false Bool.false Bool.false (nat_lit 0)

omit [Fintype I] in
theorem ec70422_1646_1_91 :
    ∀ (x y : Real), @LT.lt.{0} Real Real.instLT (@OfNat.ofNat.{0} Real (nat_lit 0) (@Zero.toOfNat0.{0} Real Real.instZero)) (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.sgn Bool.false x) → @LE.le.{0} Real Real.instLE (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.swell (nat_lit 0) (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.sgn Bool.false x)) (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.swell (nat_lit 1) (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.sgn Bool.false y)) → @LE.le.{0} Real Real.instLE (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.amount Bool.false (nat_lit 0) x) (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.amount Bool.false (nat_lit 1) y) :=
  ec70422_1646_1_58 (nat_lit 1)

omit [Fintype I] in
theorem ec70422_1646_1_103 :
    ∀ (y : Real) (s : Bool) (n d : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Rules.Scale ec70422_1646_1_89 (@OfNat.ofNat.{0} Real (nat_lit 1) (@One.toOfNat1.{0} Real Real.instOne)) s n d → OAI.NumberTheory.Transcendence.Arith.Scl.Rules.Scale (@HMul.hMul.{0, 0, 0} Real Real Real (@instHMul.{0} Real Real.instMul) ec70422_1646_1_89 y) y s n d :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Rules.Scale.left ec70422_1646_1_89

omit [Fintype I] in
theorem ec70422_1646_1_262 :
    @LE.le.{0} Real Real.instLE (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale (nat_lit 594) (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.false (@OfNat.ofNat.{0} Real (nat_lit 2) (@instOfNatAtLeastTwo.{0} Real (nat_lit 2) Real.instNatCast (@Nat.instAtLeastTwoHAddOfNat (@OfNat.ofNat.{0} Nat (nat_lit 1) (instOfNatNat (nat_lit 1))) (@Nat.instNeZeroSucc (@OfNat.ofNat.{0} Nat (nat_lit 0) (instOfNatNat (nat_lit 0))))))))) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale (nat_lit 256) (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.Scale.K Bool.false (nat_lit 5) (@OfNat.ofNat.{0} Nat (nat_lit 1) (instOfNatNat (nat_lit 1))))) :=
  (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.Scale.enclose Bool.false (nat_lit 5) (nat_lit 256) (nat_lit 594) (nat_lit 595) (@Eq.refl.{1} Bool Bool.true) (@Eq.refl.{1} Bool Bool.true)).1

omit [Fintype I] in
theorem ec70422_1646_1_347 :
    ∀ (n : Real), And (@LT.lt.{0} Real Real.instLT (@OfNat.ofNat.{0} Real (nat_lit 0) (@Zero.toOfNat0.{0} Real Real.instZero)) (Real.exp (ec70422_1646_1_340 n))) (@Eq.{1} Real (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.false (Real.exp (ec70422_1646_1_340 n))) (ec70422_1646_1_340 n)) :=
  fun (n : Real) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Rules.exp_false (ec70422_1646_1_340 n)

omit [Fintype I] in
theorem ec70422_1646_1_365 :
    ∀ (n : Real), @Eq.{1} Real (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.false (Real.exp (ec70422_1646_1_340 n))) (ec70422_1646_1_340 n) :=
  fun (n : Real) ↦ (ec70422_1646_1_347 n).2

omit [Fintype I] in
theorem ec70422_1646_1_366 :
    ∀ (n : Real), @LT.lt.{0} Real Real.instLT (@OfNat.ofNat.{0} Real (nat_lit 0) (@Zero.toOfNat0.{0} Real Real.instZero)) (Real.exp (ec70422_1646_1_340 n)) :=
  fun (n : Real) ↦ (ec70422_1646_1_347 n).1

omit [Fintype I] in
theorem ec70422_1646_1_367 :
    ∀ (n : Real), @Eq.{1} Real (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.false (Real.exp (ec70422_1646_1_344 n))) (ec70422_1646_1_344 n) :=
  fun (n : Real) ↦ (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.exp_false (ec70422_1646_1_344 n)).2

omit [Fintype I] in
theorem ec70422_1646_1_368 :
    ∀ (n : Real), And (@Eq.{1} Real (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.false (@Inv.inv.{0} Real Real.instInv (ec70422_1646_1_342 n))) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.false (ec70422_1646_1_342 n)))) (And (@LT.lt.{0} Real Real.instLT (@OfNat.ofNat.{0} Real (nat_lit 0) (@Zero.toOfNat0.{0} Real Real.instZero)) (ec70422_1646_1_342 n) → @LT.lt.{0} Real Real.instLT (@OfNat.ofNat.{0} Real (nat_lit 0) (@Zero.toOfNat0.{0} Real Real.instZero)) (@Inv.inv.{0} Real Real.instInv (ec70422_1646_1_342 n))) (And (@LT.lt.{0} Real Real.instLT (ec70422_1646_1_342 n) (@OfNat.ofNat.{0} Real (nat_lit 0) (@Zero.toOfNat0.{0} Real Real.instZero)) → @LT.lt.{0} Real Real.instLT (@Inv.inv.{0} Real Real.instInv (ec70422_1646_1_342 n)) (@OfNat.ofNat.{0} Real (nat_lit 0) (@Zero.toOfNat0.{0} Real Real.instZero))) (And (@LE.le.{0} Real Real.instLE (@OfNat.ofNat.{0} Real (nat_lit 0) (@Zero.toOfNat0.{0} Real Real.instZero)) (ec70422_1646_1_342 n) → @LE.le.{0} Real Real.instLE (@OfNat.ofNat.{0} Real (nat_lit 0) (@Zero.toOfNat0.{0} Real Real.instZero)) (@Inv.inv.{0} Real Real.instInv (ec70422_1646_1_342 n))) (@LE.le.{0} Real Real.instLE (ec70422_1646_1_342 n) (@OfNat.ofNat.{0} Real (nat_lit 0) (@Zero.toOfNat0.{0} Real Real.instZero)) → @LE.le.{0} Real Real.instLE (@Inv.inv.{0} Real Real.instInv (ec70422_1646_1_342 n)) (@OfNat.ofNat.{0} Real (nat_lit 0) (@Zero.toOfNat0.{0} Real Real.instZero)))))) :=
  fun (n : Real) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Rules.inv_rules Bool.false (ec70422_1646_1_342 n)

omit [Fintype I] in
theorem ec70422_1646_1_376 :
    ∀ (n : Real), And (@LT.lt.{0} Real Real.instLT (@OfNat.ofNat.{0} Real (nat_lit 0) (@Zero.toOfNat0.{0} Real Real.instZero)) (ec70422_1646_1_342 n) → @LT.lt.{0} Real Real.instLT (@OfNat.ofNat.{0} Real (nat_lit 0) (@Zero.toOfNat0.{0} Real Real.instZero)) (@Inv.inv.{0} Real Real.instInv (ec70422_1646_1_342 n))) (And (@LT.lt.{0} Real Real.instLT (ec70422_1646_1_342 n) (@OfNat.ofNat.{0} Real (nat_lit 0) (@Zero.toOfNat0.{0} Real Real.instZero)) → @LT.lt.{0} Real Real.instLT (@Inv.inv.{0} Real Real.instInv (ec70422_1646_1_342 n)) (@OfNat.ofNat.{0} Real (nat_lit 0) (@Zero.toOfNat0.{0} Real Real.instZero))) (And (@LE.le.{0} Real Real.instLE (@OfNat.ofNat.{0} Real (nat_lit 0) (@Zero.toOfNat0.{0} Real Real.instZero)) (ec70422_1646_1_342 n) → @LE.le.{0} Real Real.instLE (@OfNat.ofNat.{0} Real (nat_lit 0) (@Zero.toOfNat0.{0} Real Real.instZero)) (@Inv.inv.{0} Real Real.instInv (ec70422_1646_1_342 n))) (@LE.le.{0} Real Real.instLE (ec70422_1646_1_342 n) (@OfNat.ofNat.{0} Real (nat_lit 0) (@Zero.toOfNat0.{0} Real Real.instZero)) → @LE.le.{0} Real Real.instLE (@Inv.inv.{0} Real Real.instInv (ec70422_1646_1_342 n)) (@OfNat.ofNat.{0} Real (nat_lit 0) (@Zero.toOfNat0.{0} Real Real.instZero))))) :=
  fun (n : Real) ↦ (ec70422_1646_1_368 n).2

omit [Fintype I] in
theorem ec70422_1646_1_377 :
    ∀ (n : Real), @Eq.{1} Real (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.false (@Inv.inv.{0} Real Real.instInv (ec70422_1646_1_342 n))) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.false (ec70422_1646_1_342 n))) :=
  fun (n : Real) ↦ (ec70422_1646_1_368 n).1

omit [Fintype I] in
theorem ec70422_1646_1_603 :
    ∀ (n : Real) (I : Type) (ec_h0 : Fintype.{0} I), @Eq.{1} Real (@HAdd.hAdd.{0, 0, 0} Real Real Real (@instHAdd.{0} Real Real.instAdd) (ec70422_1646_1_496 n) (ec70422_1646_1_81 I ec_h0)) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.add (ec70422_1646_1_496 n) (ec70422_1646_1_81 I ec_h0)) :=
  fun (n : Real) (I : Type) (ec_h0 : Fintype.{0} I) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Rules.add_rule (ec70422_1646_1_496 n) (ec70422_1646_1_81 I ec_h0)

omit [Fintype I] in
theorem ec70422_1646_1_615 :
    ∀ (K : Real), @Eq.{1} Real (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.Scale.coeff (@HAdd.hAdd.{0, 0, 0} Nat Nat Nat (@instHAdd.{0} Nat instAddNat) (nat_lit 0) (@OfNat.ofNat.{0} Nat (nat_lit 1) (instOfNatNat (nat_lit 1)))) (ec70422_1646_1_334 K)) (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.sgn Bool.false (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.Scale.coeff (nat_lit 1) (ec70422_1646_1_47 K))) :=
  fun (K : Real) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Rules.Scale.linear (ec70422_1646_1_334 K) (ec70422_1646_1_47 K) Bool.false (nat_lit 1) (nat_lit 0) (ec70422_1646_1_103 (ec70422_1646_1_47 K) Bool.false (nat_lit 1) (nat_lit 1) OAI.NumberTheory.Transcendence.Arith.Scl.Rules.Scale.one)

omit [Fintype I] in
theorem ec70422_1646_1_625 :
    ∀ (n K : Real), And (@LT.lt.{0} Real Real.instLT (@OfNat.ofNat.{0} Real (nat_lit 0) (@Zero.toOfNat0.{0} Real Real.instZero)) (ec70422_1646_1_47 K) → @LT.lt.{0} Real Real.instLT (@OfNat.ofNat.{0} Real (nat_lit 0) (@Zero.toOfNat0.{0} Real Real.instZero)) (ec70422_1646_1_552 n) → @LT.lt.{0} Real Real.instLT (@OfNat.ofNat.{0} Real (nat_lit 0) (@Zero.toOfNat0.{0} Real Real.instZero)) (@HMul.hMul.{0, 0, 0} Real Real Real (@instHMul.{0} Real Real.instMul) (ec70422_1646_1_47 K) (ec70422_1646_1_552 n))) (And (@LT.lt.{0} Real Real.instLT (@OfNat.ofNat.{0} Real (nat_lit 0) (@Zero.toOfNat0.{0} Real Real.instZero)) (ec70422_1646_1_47 K) → @LT.lt.{0} Real Real.instLT (ec70422_1646_1_552 n) (@OfNat.ofNat.{0} Real (nat_lit 0) (@Zero.toOfNat0.{0} Real Real.instZero)) → @LT.lt.{0} Real Real.instLT (@HMul.hMul.{0, 0, 0} Real Real Real (@instHMul.{0} Real Real.instMul) (ec70422_1646_1_47 K) (ec70422_1646_1_552 n)) (@OfNat.ofNat.{0} Real (nat_lit 0) (@Zero.toOfNat0.{0} Real Real.instZero))) (And (@LT.lt.{0} Real Real.instLT (ec70422_1646_1_47 K) (@OfNat.ofNat.{0} Real (nat_lit 0) (@Zero.toOfNat0.{0} Real Real.instZero)) → @LT.lt.{0} Real Real.instLT (@OfNat.ofNat.{0} Real (nat_lit 0) (@Zero.toOfNat0.{0} Real Real.instZero)) (ec70422_1646_1_552 n) → @LT.lt.{0} Real Real.instLT (@HMul.hMul.{0, 0, 0} Real Real Real (@instHMul.{0} Real Real.instMul) (ec70422_1646_1_47 K) (ec70422_1646_1_552 n)) (@OfNat.ofNat.{0} Real (nat_lit 0) (@Zero.toOfNat0.{0} Real Real.instZero))) (And (@LT.lt.{0} Real Real.instLT (ec70422_1646_1_47 K) (@OfNat.ofNat.{0} Real (nat_lit 0) (@Zero.toOfNat0.{0} Real Real.instZero)) → @LT.lt.{0} Real Real.instLT (ec70422_1646_1_552 n) (@OfNat.ofNat.{0} Real (nat_lit 0) (@Zero.toOfNat0.{0} Real Real.instZero)) → @LT.lt.{0} Real Real.instLT (@OfNat.ofNat.{0} Real (nat_lit 0) (@Zero.toOfNat0.{0} Real Real.instZero)) (@HMul.hMul.{0, 0, 0} Real Real Real (@instHMul.{0} Real Real.instMul) (ec70422_1646_1_47 K) (ec70422_1646_1_552 n))) (And (@LE.le.{0} Real Real.instLE (@OfNat.ofNat.{0} Real (nat_lit 0) (@Zero.toOfNat0.{0} Real Real.instZero)) (ec70422_1646_1_47 K) → @LE.le.{0} Real Real.instLE (@OfNat.ofNat.{0} Real (nat_lit 0) (@Zero.toOfNat0.{0} Real Real.instZero)) (ec70422_1646_1_552 n) → @LE.le.{0} Real Real.instLE (@OfNat.ofNat.{0} Real (nat_lit 0) (@Zero.toOfNat0.{0} Real Real.instZero)) (@HMul.hMul.{0, 0, 0} Real Real Real (@instHMul.{0} Real Real.instMul) (ec70422_1646_1_47 K) (ec70422_1646_1_552 n))) (And (@LE.le.{0} Real Real.instLE (@OfNat.ofNat.{0} Real (nat_lit 0) (@Zero.toOfNat0.{0} Real Real.instZero)) (ec70422_1646_1_47 K) → @LE.le.{0} Real Real.instLE (ec70422_1646_1_552 n) (@OfNat.ofNat.{0} Real (nat_lit 0) (@Zero.toOfNat0.{0} Real Real.instZero)) → @LE.le.{0} Real Real.instLE (@HMul.hMul.{0, 0, 0} Real Real Real (@instHMul.{0} Real Real.instMul) (ec70422_1646_1_47 K) (ec70422_1646_1_552 n)) (@OfNat.ofNat.{0} Real (nat_lit 0) (@Zero.toOfNat0.{0} Real Real.instZero))) (And (@LE.le.{0} Real Real.instLE (ec70422_1646_1_47 K) (@OfNat.ofNat.{0} Real (nat_lit 0) (@Zero.toOfNat0.{0} Real Real.instZero)) → @LE.le.{0} Real Real.instLE (@OfNat.ofNat.{0} Real (nat_lit 0) (@Zero.toOfNat0.{0} Real Real.instZero)) (ec70422_1646_1_552 n) → @LE.le.{0} Real Real.instLE (@HMul.hMul.{0, 0, 0} Real Real Real (@instHMul.{0} Real Real.instMul) (ec70422_1646_1_47 K) (ec70422_1646_1_552 n)) (@OfNat.ofNat.{0} Real (nat_lit 0) (@Zero.toOfNat0.{0} Real Real.instZero))) (And (@LE.le.{0} Real Real.instLE (ec70422_1646_1_47 K) (@OfNat.ofNat.{0} Real (nat_lit 0) (@Zero.toOfNat0.{0} Real Real.instZero)) → @LE.le.{0} Real Real.instLE (ec70422_1646_1_552 n) (@OfNat.ofNat.{0} Real (nat_lit 0) (@Zero.toOfNat0.{0} Real Real.instZero)) → @LE.le.{0} Real Real.instLE (@OfNat.ofNat.{0} Real (nat_lit 0) (@Zero.toOfNat0.{0} Real Real.instZero)) (@HMul.hMul.{0, 0, 0} Real Real Real (@instHMul.{0} Real Real.instMul) (ec70422_1646_1_47 K) (ec70422_1646_1_552 n))) (And (@LE.le.{0} Real Real.instLE (@OfNat.ofNat.{0} Real (nat_lit 0) (@Zero.toOfNat0.{0} Real Real.instZero)) (ec70422_1646_1_47 K) → @LE.le.{0} Real Real.instLE (ec70422_1646_1_47 K) (@OfNat.ofNat.{0} Real (nat_lit 0) (@Zero.toOfNat0.{0} Real Real.instZero)) → @Eq.{1} Real (@HMul.hMul.{0, 0, 0} Real Real Real (@instHMul.{0} Real Real.instMul) (ec70422_1646_1_47 K) (ec70422_1646_1_552 n)) (@OfNat.ofNat.{0} Real (nat_lit 0) (@Zero.toOfNat0.{0} Real Real.instZero))) (And (@LE.le.{0} Real Real.instLE (@OfNat.ofNat.{0} Real (nat_lit 0) (@Zero.toOfNat0.{0} Real Real.instZero)) (ec70422_1646_1_552 n) → @LE.le.{0} Real Real.instLE (ec70422_1646_1_552 n) (@OfNat.ofNat.{0} Real (nat_lit 0) (@Zero.toOfNat0.{0} Real Real.instZero)) → @Eq.{1} Real (@HMul.hMul.{0, 0, 0} Real Real Real (@instHMul.{0} Real Real.instMul) (ec70422_1646_1_47 K) (ec70422_1646_1_552 n)) (@OfNat.ofNat.{0} Real (nat_lit 0) (@Zero.toOfNat0.{0} Real Real.instZero))) (And (@LT.lt.{0} Real Real.instLT (@OfNat.ofNat.{0} Real (nat_lit 0) (@Zero.toOfNat0.{0} Real Real.instZero)) (@HMul.hMul.{0, 0, 0} Real Real Real (@instHMul.{0} Real Real.instMul) (ec70422_1646_1_47 K) (ec70422_1646_1_552 n)) → @Eq.{1} Real (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.false (@HMul.hMul.{0, 0, 0} Real Real Real (@instHMul.{0} Real Real.instMul) (ec70422_1646_1_47 K) (ec70422_1646_1_552 n))) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.add (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.false (ec70422_1646_1_47 K)) (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.false (ec70422_1646_1_552 n)))) (@LT.lt.{0} Real Real.instLT (@HMul.hMul.{0, 0, 0} Real Real Real (@instHMul.{0} Real Real.instMul) (ec70422_1646_1_47 K) (ec70422_1646_1_552 n)) (@OfNat.ofNat.{0} Real (nat_lit 0) (@Zero.toOfNat0.{0} Real Real.instZero)) → @Eq.{1} Real (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.false (@HMul.hMul.{0, 0, 0} Real Real Real (@instHMul.{0} Real Real.instMul) (ec70422_1646_1_47 K) (ec70422_1646_1_552 n))) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.add (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.false (ec70422_1646_1_47 K)) (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.false (ec70422_1646_1_552 n)))))))))))))) :=
  fun (n K : Real) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Rules.mul_rules Bool.false (ec70422_1646_1_47 K) (ec70422_1646_1_552 n)

omit [Fintype I] in
theorem ec70422_1646_1_637 :
    ∀ (n K : Real), @LE.le.{0} Real Real.instLE (Real.exp (@HPow.hPow.{0, 0, 0} Real Nat Real (@instHPow.{0, 0} Real Nat (@NPow.toPow.{0} Real (@Monoid.toNPow.{0} Real Real.instMonoid))) n (@OfNat.ofNat.{0} Nat (nat_lit 64) (instOfNatNat (nat_lit 64))))) K → @LT.lt.{0} Real Real.instLT OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.zero K :=
  fun (n K : Real) (hK : @LE.le.{0} Real Real.instLE (Real.exp (@HPow.hPow.{0, 0, 0} Real Nat Real (@instHPow.{0, 0} Real Nat (@NPow.toPow.{0} Real (@Monoid.toNPow.{0} Real Real.instMonoid))) n (@OfNat.ofNat.{0} Nat (nat_lit 64) (instOfNatNat (nat_lit 64))))) K) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.chainSW OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.zero (ec70422_1646_1_354 n) K (ec70422_1646_1_366 n) hK

omit [Fintype I] in
theorem ec70422_1646_1_638 :
    ∀ (n K : Real), @LE.le.{0} Real Real.instLE (Real.exp (@HPow.hPow.{0, 0, 0} Real Nat Real (@instHPow.{0, 0} Real Nat (@NPow.toPow.{0} Real (@Monoid.toNPow.{0} Real Real.instMonoid))) n (@OfNat.ofNat.{0} Nat (nat_lit 64) (instOfNatNat (nat_lit 64))))) K → @LE.le.{0} Real Real.instLE (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.false (ec70422_1646_1_354 n)) (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.false K) :=
  fun (n K : Real) (hK : @LE.le.{0} Real Real.instLE (Real.exp (@HPow.hPow.{0, 0, 0} Real Nat Real (@instHPow.{0, 0} Real Nat (@NPow.toPow.{0} Real (@Monoid.toNPow.{0} Real Real.instMonoid))) n (@OfNat.ofNat.{0} Nat (nat_lit 64) (instOfNatNat (nat_lit 64))))) K) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.liftLe Bool.false (ec70422_1646_1_354 n) K hK (ec70422_1646_1_366 n)

omit [Fintype I] in
theorem ec70422_1646_1_684 :
    ∀ (n : Real) (I : Type) (ec_h0 : Fintype.{0} I) (y : Real), And (@LT.lt.{0} Real Real.instLT (@OfNat.ofNat.{0} Real (nat_lit 0) (@Zero.toOfNat0.{0} Real Real.instZero)) (ec70422_1646_1_666 n I ec_h0) → @LT.lt.{0} Real Real.instLT (@OfNat.ofNat.{0} Real (nat_lit 0) (@Zero.toOfNat0.{0} Real Real.instZero)) y → @LT.lt.{0} Real Real.instLT (@OfNat.ofNat.{0} Real (nat_lit 0) (@Zero.toOfNat0.{0} Real Real.instZero)) (@HMul.hMul.{0, 0, 0} Real Real Real (@instHMul.{0} Real Real.instMul) (ec70422_1646_1_666 n I ec_h0) y)) (And (@LT.lt.{0} Real Real.instLT (@OfNat.ofNat.{0} Real (nat_lit 0) (@Zero.toOfNat0.{0} Real Real.instZero)) (ec70422_1646_1_666 n I ec_h0) → @LT.lt.{0} Real Real.instLT y (@OfNat.ofNat.{0} Real (nat_lit 0) (@Zero.toOfNat0.{0} Real Real.instZero)) → @LT.lt.{0} Real Real.instLT (@HMul.hMul.{0, 0, 0} Real Real Real (@instHMul.{0} Real Real.instMul) (ec70422_1646_1_666 n I ec_h0) y) (@OfNat.ofNat.{0} Real (nat_lit 0) (@Zero.toOfNat0.{0} Real Real.instZero))) (And (@LT.lt.{0} Real Real.instLT (ec70422_1646_1_666 n I ec_h0) (@OfNat.ofNat.{0} Real (nat_lit 0) (@Zero.toOfNat0.{0} Real Real.instZero)) → @LT.lt.{0} Real Real.instLT (@OfNat.ofNat.{0} Real (nat_lit 0) (@Zero.toOfNat0.{0} Real Real.instZero)) y → @LT.lt.{0} Real Real.instLT (@HMul.hMul.{0, 0, 0} Real Real Real (@instHMul.{0} Real Real.instMul) (ec70422_1646_1_666 n I ec_h0) y) (@OfNat.ofNat.{0} Real (nat_lit 0) (@Zero.toOfNat0.{0} Real Real.instZero))) (And (@LT.lt.{0} Real Real.instLT (ec70422_1646_1_666 n I ec_h0) (@OfNat.ofNat.{0} Real (nat_lit 0) (@Zero.toOfNat0.{0} Real Real.instZero)) → @LT.lt.{0} Real Real.instLT y (@OfNat.ofNat.{0} Real (nat_lit 0) (@Zero.toOfNat0.{0} Real Real.instZero)) → @LT.lt.{0} Real Real.instLT (@OfNat.ofNat.{0} Real (nat_lit 0) (@Zero.toOfNat0.{0} Real Real.instZero)) (@HMul.hMul.{0, 0, 0} Real Real Real (@instHMul.{0} Real Real.instMul) (ec70422_1646_1_666 n I ec_h0) y)) (And (@LE.le.{0} Real Real.instLE (@OfNat.ofNat.{0} Real (nat_lit 0) (@Zero.toOfNat0.{0} Real Real.instZero)) (ec70422_1646_1_666 n I ec_h0) → @LE.le.{0} Real Real.instLE (@OfNat.ofNat.{0} Real (nat_lit 0) (@Zero.toOfNat0.{0} Real Real.instZero)) y → @LE.le.{0} Real Real.instLE (@OfNat.ofNat.{0} Real (nat_lit 0) (@Zero.toOfNat0.{0} Real Real.instZero)) (@HMul.hMul.{0, 0, 0} Real Real Real (@instHMul.{0} Real Real.instMul) (ec70422_1646_1_666 n I ec_h0) y)) (And (@LE.le.{0} Real Real.instLE (@OfNat.ofNat.{0} Real (nat_lit 0) (@Zero.toOfNat0.{0} Real Real.instZero)) (ec70422_1646_1_666 n I ec_h0) → @LE.le.{0} Real Real.instLE y (@OfNat.ofNat.{0} Real (nat_lit 0) (@Zero.toOfNat0.{0} Real Real.instZero)) → @LE.le.{0} Real Real.instLE (@HMul.hMul.{0, 0, 0} Real Real Real (@instHMul.{0} Real Real.instMul) (ec70422_1646_1_666 n I ec_h0) y) (@OfNat.ofNat.{0} Real (nat_lit 0) (@Zero.toOfNat0.{0} Real Real.instZero))) (And (@LE.le.{0} Real Real.instLE (ec70422_1646_1_666 n I ec_h0) (@OfNat.ofNat.{0} Real (nat_lit 0) (@Zero.toOfNat0.{0} Real Real.instZero)) → @LE.le.{0} Real Real.instLE (@OfNat.ofNat.{0} Real (nat_lit 0) (@Zero.toOfNat0.{0} Real Real.instZero)) y → @LE.le.{0} Real Real.instLE (@HMul.hMul.{0, 0, 0} Real Real Real (@instHMul.{0} Real Real.instMul) (ec70422_1646_1_666 n I ec_h0) y) (@OfNat.ofNat.{0} Real (nat_lit 0) (@Zero.toOfNat0.{0} Real Real.instZero))) (And (@LE.le.{0} Real Real.instLE (ec70422_1646_1_666 n I ec_h0) (@OfNat.ofNat.{0} Real (nat_lit 0) (@Zero.toOfNat0.{0} Real Real.instZero)) → @LE.le.{0} Real Real.instLE y (@OfNat.ofNat.{0} Real (nat_lit 0) (@Zero.toOfNat0.{0} Real Real.instZero)) → @LE.le.{0} Real Real.instLE (@OfNat.ofNat.{0} Real (nat_lit 0) (@Zero.toOfNat0.{0} Real Real.instZero)) (@HMul.hMul.{0, 0, 0} Real Real Real (@instHMul.{0} Real Real.instMul) (ec70422_1646_1_666 n I ec_h0) y)) (And (@LE.le.{0} Real Real.instLE (@OfNat.ofNat.{0} Real (nat_lit 0) (@Zero.toOfNat0.{0} Real Real.instZero)) (ec70422_1646_1_666 n I ec_h0) → @LE.le.{0} Real Real.instLE (ec70422_1646_1_666 n I ec_h0) (@OfNat.ofNat.{0} Real (nat_lit 0) (@Zero.toOfNat0.{0} Real Real.instZero)) → @Eq.{1} Real (@HMul.hMul.{0, 0, 0} Real Real Real (@instHMul.{0} Real Real.instMul) (ec70422_1646_1_666 n I ec_h0) y) (@OfNat.ofNat.{0} Real (nat_lit 0) (@Zero.toOfNat0.{0} Real Real.instZero))) (And (@LE.le.{0} Real Real.instLE (@OfNat.ofNat.{0} Real (nat_lit 0) (@Zero.toOfNat0.{0} Real Real.instZero)) y → @LE.le.{0} Real Real.instLE y (@OfNat.ofNat.{0} Real (nat_lit 0) (@Zero.toOfNat0.{0} Real Real.instZero)) → @Eq.{1} Real (@HMul.hMul.{0, 0, 0} Real Real Real (@instHMul.{0} Real Real.instMul) (ec70422_1646_1_666 n I ec_h0) y) (@OfNat.ofNat.{0} Real (nat_lit 0) (@Zero.toOfNat0.{0} Real Real.instZero))) (And (@LT.lt.{0} Real Real.instLT (@OfNat.ofNat.{0} Real (nat_lit 0) (@Zero.toOfNat0.{0} Real Real.instZero)) (@HMul.hMul.{0, 0, 0} Real Real Real (@instHMul.{0} Real Real.instMul) (ec70422_1646_1_666 n I ec_h0) y) → @Eq.{1} Real (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.false (@HMul.hMul.{0, 0, 0} Real Real Real (@instHMul.{0} Real Real.instMul) (ec70422_1646_1_666 n I ec_h0) y)) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.add (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.false (ec70422_1646_1_666 n I ec_h0)) (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.false y))) (@LT.lt.{0} Real Real.instLT (@HMul.hMul.{0, 0, 0} Real Real Real (@instHMul.{0} Real Real.instMul) (ec70422_1646_1_666 n I ec_h0) y) (@OfNat.ofNat.{0} Real (nat_lit 0) (@Zero.toOfNat0.{0} Real Real.instZero)) → @Eq.{1} Real (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.false (@HMul.hMul.{0, 0, 0} Real Real Real (@instHMul.{0} Real Real.instMul) (ec70422_1646_1_666 n I ec_h0) y)) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.add (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.false (ec70422_1646_1_666 n I ec_h0)) (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.false y))))))))))))) :=
  fun (n : Real) (I : Type) (ec_h0 : Fintype.{0} I) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Rules.mul_rules Bool.false (ec70422_1646_1_666 n I ec_h0)

omit [Fintype I] in
theorem ec70422_1646_1_745 :
    ∀ (n K : Real), And (@LE.le.{0} Real Real.instLE (ec70422_1646_1_496 n) (@OfNat.ofNat.{0} Real (nat_lit 0) (@Zero.toOfNat0.{0} Real Real.instZero)) → @LE.le.{0} Real Real.instLE (@OfNat.ofNat.{0} Real (nat_lit 0) (@Zero.toOfNat0.{0} Real Real.instZero)) (ec70422_1646_1_324 K) → @LE.le.{0} Real Real.instLE (@HMul.hMul.{0, 0, 0} Real Real Real (@instHMul.{0} Real Real.instMul) (ec70422_1646_1_496 n) (ec70422_1646_1_324 K)) (@OfNat.ofNat.{0} Real (nat_lit 0) (@Zero.toOfNat0.{0} Real Real.instZero))) (And (@LE.le.{0} Real Real.instLE (ec70422_1646_1_496 n) (@OfNat.ofNat.{0} Real (nat_lit 0) (@Zero.toOfNat0.{0} Real Real.instZero)) → @LE.le.{0} Real Real.instLE (ec70422_1646_1_324 K) (@OfNat.ofNat.{0} Real (nat_lit 0) (@Zero.toOfNat0.{0} Real Real.instZero)) → @LE.le.{0} Real Real.instLE (@OfNat.ofNat.{0} Real (nat_lit 0) (@Zero.toOfNat0.{0} Real Real.instZero)) (@HMul.hMul.{0, 0, 0} Real Real Real (@instHMul.{0} Real Real.instMul) (ec70422_1646_1_496 n) (ec70422_1646_1_324 K))) (And (@LE.le.{0} Real Real.instLE (@OfNat.ofNat.{0} Real (nat_lit 0) (@Zero.toOfNat0.{0} Real Real.instZero)) (ec70422_1646_1_496 n) → @LE.le.{0} Real Real.instLE (ec70422_1646_1_496 n) (@OfNat.ofNat.{0} Real (nat_lit 0) (@Zero.toOfNat0.{0} Real Real.instZero)) → @Eq.{1} Real (@HMul.hMul.{0, 0, 0} Real Real Real (@instHMul.{0} Real Real.instMul) (ec70422_1646_1_496 n) (ec70422_1646_1_324 K)) (@OfNat.ofNat.{0} Real (nat_lit 0) (@Zero.toOfNat0.{0} Real Real.instZero))) (And (@LE.le.{0} Real Real.instLE (@OfNat.ofNat.{0} Real (nat_lit 0) (@Zero.toOfNat0.{0} Real Real.instZero)) (ec70422_1646_1_324 K) → @LE.le.{0} Real Real.instLE (ec70422_1646_1_324 K) (@OfNat.ofNat.{0} Real (nat_lit 0) (@Zero.toOfNat0.{0} Real Real.instZero)) → @Eq.{1} Real (@HMul.hMul.{0, 0, 0} Real Real Real (@instHMul.{0} Real Real.instMul) (ec70422_1646_1_496 n) (ec70422_1646_1_324 K)) (@OfNat.ofNat.{0} Real (nat_lit 0) (@Zero.toOfNat0.{0} Real Real.instZero))) (And (@LT.lt.{0} Real Real.instLT (@OfNat.ofNat.{0} Real (nat_lit 0) (@Zero.toOfNat0.{0} Real Real.instZero)) (@HMul.hMul.{0, 0, 0} Real Real Real (@instHMul.{0} Real Real.instMul) (ec70422_1646_1_496 n) (ec70422_1646_1_324 K)) → @Eq.{1} Real (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.false (@HMul.hMul.{0, 0, 0} Real Real Real (@instHMul.{0} Real Real.instMul) (ec70422_1646_1_496 n) (ec70422_1646_1_324 K))) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.add (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.false (ec70422_1646_1_496 n)) (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.false (ec70422_1646_1_324 K)))) (@LT.lt.{0} Real Real.instLT (@HMul.hMul.{0, 0, 0} Real Real Real (@instHMul.{0} Real Real.instMul) (ec70422_1646_1_496 n) (ec70422_1646_1_324 K)) (@OfNat.ofNat.{0} Real (nat_lit 0) (@Zero.toOfNat0.{0} Real Real.instZero)) → @Eq.{1} Real (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.false (@HMul.hMul.{0, 0, 0} Real Real Real (@instHMul.{0} Real Real.instMul) (ec70422_1646_1_496 n) (ec70422_1646_1_324 K))) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.add (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.false (ec70422_1646_1_496 n)) (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.false (ec70422_1646_1_324 K)))))))) :=
  fun (n K : Real) ↦ (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.mul_rules Bool.false (ec70422_1646_1_496 n) (ec70422_1646_1_324 K)).2.2.2.2.2.2

omit [Fintype I] in
theorem ec70422_1646_1_839 :
    ∀ (K : Real), @LE.le.{0} Real Real.instLE (ec70422_1646_1_47 K) (ec70422_1646_1_334 K) :=
  fun (K : Real) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.eqGe (ec70422_1646_1_334 K) (ec70422_1646_1_47 K) (ec70422_1646_1_615 K)

omit [Fintype I] in
theorem ec70422_1646_1_841 :
    ∀ (K : Real), @Eq.{1} Real (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.false (ec70422_1646_1_334 K)) (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.false (ec70422_1646_1_47 K)) :=
  fun (K : Real) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Rules.compareEq Bool.false (ec70422_1646_1_334 K) (ec70422_1646_1_47 K) (ec70422_1646_1_615 K)

omit [Fintype I] in
theorem ec70422_1646_1_851 :
    ∀ (n K : Real) (I : Type) (ec_h0 : Fintype.{0} I), And (@LE.le.{0} Real Real.instLE (@OfNat.ofNat.{0} Real (nat_lit 0) (@Zero.toOfNat0.{0} Real Real.instZero)) (ec70422_1646_1_666 n I ec_h0) → @LE.le.{0} Real Real.instLE (ec70422_1646_1_324 K) (@OfNat.ofNat.{0} Real (nat_lit 0) (@Zero.toOfNat0.{0} Real Real.instZero)) → @LE.le.{0} Real Real.instLE (@HMul.hMul.{0, 0, 0} Real Real Real (@instHMul.{0} Real Real.instMul) (ec70422_1646_1_666 n I ec_h0) (ec70422_1646_1_324 K)) (@OfNat.ofNat.{0} Real (nat_lit 0) (@Zero.toOfNat0.{0} Real Real.instZero))) (And (@LE.le.{0} Real Real.instLE (ec70422_1646_1_666 n I ec_h0) (@OfNat.ofNat.{0} Real (nat_lit 0) (@Zero.toOfNat0.{0} Real Real.instZero)) → @LE.le.{0} Real Real.instLE (@OfNat.ofNat.{0} Real (nat_lit 0) (@Zero.toOfNat0.{0} Real Real.instZero)) (ec70422_1646_1_324 K) → @LE.le.{0} Real Real.instLE (@HMul.hMul.{0, 0, 0} Real Real Real (@instHMul.{0} Real Real.instMul) (ec70422_1646_1_666 n I ec_h0) (ec70422_1646_1_324 K)) (@OfNat.ofNat.{0} Real (nat_lit 0) (@Zero.toOfNat0.{0} Real Real.instZero))) (And (@LE.le.{0} Real Real.instLE (ec70422_1646_1_666 n I ec_h0) (@OfNat.ofNat.{0} Real (nat_lit 0) (@Zero.toOfNat0.{0} Real Real.instZero)) → @LE.le.{0} Real Real.instLE (ec70422_1646_1_324 K) (@OfNat.ofNat.{0} Real (nat_lit 0) (@Zero.toOfNat0.{0} Real Real.instZero)) → @LE.le.{0} Real Real.instLE (@OfNat.ofNat.{0} Real (nat_lit 0) (@Zero.toOfNat0.{0} Real Real.instZero)) (@HMul.hMul.{0, 0, 0} Real Real Real (@instHMul.{0} Real Real.instMul) (ec70422_1646_1_666 n I ec_h0) (ec70422_1646_1_324 K))) (And (@LE.le.{0} Real Real.instLE (@OfNat.ofNat.{0} Real (nat_lit 0) (@Zero.toOfNat0.{0} Real Real.instZero)) (ec70422_1646_1_666 n I ec_h0) → @LE.le.{0} Real Real.instLE (ec70422_1646_1_666 n I ec_h0) (@OfNat.ofNat.{0} Real (nat_lit 0) (@Zero.toOfNat0.{0} Real Real.instZero)) → @Eq.{1} Real (@HMul.hMul.{0, 0, 0} Real Real Real (@instHMul.{0} Real Real.instMul) (ec70422_1646_1_666 n I ec_h0) (ec70422_1646_1_324 K)) (@OfNat.ofNat.{0} Real (nat_lit 0) (@Zero.toOfNat0.{0} Real Real.instZero))) (And (@LE.le.{0} Real Real.instLE (@OfNat.ofNat.{0} Real (nat_lit 0) (@Zero.toOfNat0.{0} Real Real.instZero)) (ec70422_1646_1_324 K) → @LE.le.{0} Real Real.instLE (ec70422_1646_1_324 K) (@OfNat.ofNat.{0} Real (nat_lit 0) (@Zero.toOfNat0.{0} Real Real.instZero)) → @Eq.{1} Real (@HMul.hMul.{0, 0, 0} Real Real Real (@instHMul.{0} Real Real.instMul) (ec70422_1646_1_666 n I ec_h0) (ec70422_1646_1_324 K)) (@OfNat.ofNat.{0} Real (nat_lit 0) (@Zero.toOfNat0.{0} Real Real.instZero))) (And (@LT.lt.{0} Real Real.instLT (@OfNat.ofNat.{0} Real (nat_lit 0) (@Zero.toOfNat0.{0} Real Real.instZero)) (@HMul.hMul.{0, 0, 0} Real Real Real (@instHMul.{0} Real Real.instMul) (ec70422_1646_1_666 n I ec_h0) (ec70422_1646_1_324 K)) → @Eq.{1} Real (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.false (@HMul.hMul.{0, 0, 0} Real Real Real (@instHMul.{0} Real Real.instMul) (ec70422_1646_1_666 n I ec_h0) (ec70422_1646_1_324 K))) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.add (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.false (ec70422_1646_1_666 n I ec_h0)) (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.false (ec70422_1646_1_324 K)))) (@LT.lt.{0} Real Real.instLT (@HMul.hMul.{0, 0, 0} Real Real Real (@instHMul.{0} Real Real.instMul) (ec70422_1646_1_666 n I ec_h0) (ec70422_1646_1_324 K)) (@OfNat.ofNat.{0} Real (nat_lit 0) (@Zero.toOfNat0.{0} Real Real.instZero)) → @Eq.{1} Real (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.false (@HMul.hMul.{0, 0, 0} Real Real Real (@instHMul.{0} Real Real.instMul) (ec70422_1646_1_666 n I ec_h0) (ec70422_1646_1_324 K))) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.add (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.false (ec70422_1646_1_666 n I ec_h0)) (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.false (ec70422_1646_1_324 K))))))))) :=
  fun (n K : Real) (I : Type) (ec_h0 : Fintype.{0} I) ↦ (ec70422_1646_1_684 n I ec_h0 (ec70422_1646_1_324 K)).2.2.2.2.2

omit [Fintype I] in
theorem ec70422_1646_1_852 :
    ∀ (n K : Real) (I : Type) (ec_h0 : Fintype.{0} I), And (@LE.le.{0} Real Real.instLE (ec70422_1646_1_666 n I ec_h0) (@OfNat.ofNat.{0} Real (nat_lit 0) (@Zero.toOfNat0.{0} Real Real.instZero)) → @LE.le.{0} Real Real.instLE (@OfNat.ofNat.{0} Real (nat_lit 0) (@Zero.toOfNat0.{0} Real Real.instZero)) (ec70422_1646_1_324 K) → @LE.le.{0} Real Real.instLE (@HMul.hMul.{0, 0, 0} Real Real Real (@instHMul.{0} Real Real.instMul) (ec70422_1646_1_666 n I ec_h0) (ec70422_1646_1_324 K)) (@OfNat.ofNat.{0} Real (nat_lit 0) (@Zero.toOfNat0.{0} Real Real.instZero))) (And (@LE.le.{0} Real Real.instLE (ec70422_1646_1_666 n I ec_h0) (@OfNat.ofNat.{0} Real (nat_lit 0) (@Zero.toOfNat0.{0} Real Real.instZero)) → @LE.le.{0} Real Real.instLE (ec70422_1646_1_324 K) (@OfNat.ofNat.{0} Real (nat_lit 0) (@Zero.toOfNat0.{0} Real Real.instZero)) → @LE.le.{0} Real Real.instLE (@OfNat.ofNat.{0} Real (nat_lit 0) (@Zero.toOfNat0.{0} Real Real.instZero)) (@HMul.hMul.{0, 0, 0} Real Real Real (@instHMul.{0} Real Real.instMul) (ec70422_1646_1_666 n I ec_h0) (ec70422_1646_1_324 K))) (And (@LE.le.{0} Real Real.instLE (@OfNat.ofNat.{0} Real (nat_lit 0) (@Zero.toOfNat0.{0} Real Real.instZero)) (ec70422_1646_1_666 n I ec_h0) → @LE.le.{0} Real Real.instLE (ec70422_1646_1_666 n I ec_h0) (@OfNat.ofNat.{0} Real (nat_lit 0) (@Zero.toOfNat0.{0} Real Real.instZero)) → @Eq.{1} Real (@HMul.hMul.{0, 0, 0} Real Real Real (@instHMul.{0} Real Real.instMul) (ec70422_1646_1_666 n I ec_h0) (ec70422_1646_1_324 K)) (@OfNat.ofNat.{0} Real (nat_lit 0) (@Zero.toOfNat0.{0} Real Real.instZero))) (And (@LE.le.{0} Real Real.instLE (@OfNat.ofNat.{0} Real (nat_lit 0) (@Zero.toOfNat0.{0} Real Real.instZero)) (ec70422_1646_1_324 K) → @LE.le.{0} Real Real.instLE (ec70422_1646_1_324 K) (@OfNat.ofNat.{0} Real (nat_lit 0) (@Zero.toOfNat0.{0} Real Real.instZero)) → @Eq.{1} Real (@HMul.hMul.{0, 0, 0} Real Real Real (@instHMul.{0} Real Real.instMul) (ec70422_1646_1_666 n I ec_h0) (ec70422_1646_1_324 K)) (@OfNat.ofNat.{0} Real (nat_lit 0) (@Zero.toOfNat0.{0} Real Real.instZero))) (And (@LT.lt.{0} Real Real.instLT (@OfNat.ofNat.{0} Real (nat_lit 0) (@Zero.toOfNat0.{0} Real Real.instZero)) (@HMul.hMul.{0, 0, 0} Real Real Real (@instHMul.{0} Real Real.instMul) (ec70422_1646_1_666 n I ec_h0) (ec70422_1646_1_324 K)) → @Eq.{1} Real (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.false (@HMul.hMul.{0, 0, 0} Real Real Real (@instHMul.{0} Real Real.instMul) (ec70422_1646_1_666 n I ec_h0) (ec70422_1646_1_324 K))) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.add (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.false (ec70422_1646_1_666 n I ec_h0)) (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.false (ec70422_1646_1_324 K)))) (@LT.lt.{0} Real Real.instLT (@HMul.hMul.{0, 0, 0} Real Real Real (@instHMul.{0} Real Real.instMul) (ec70422_1646_1_666 n I ec_h0) (ec70422_1646_1_324 K)) (@OfNat.ofNat.{0} Real (nat_lit 0) (@Zero.toOfNat0.{0} Real Real.instZero)) → @Eq.{1} Real (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.false (@HMul.hMul.{0, 0, 0} Real Real Real (@instHMul.{0} Real Real.instMul) (ec70422_1646_1_666 n I ec_h0) (ec70422_1646_1_324 K))) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.add (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.false (ec70422_1646_1_666 n I ec_h0)) (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.false (ec70422_1646_1_324 K)))))))) :=
  fun (n K : Real) (I : Type) (ec_h0 : Fintype.{0} I) ↦ (ec70422_1646_1_851 n K I ec_h0).2

omit [Fintype I] in
theorem ec70422_1646_1_919 :
    ∀ (n : Real), @Eq.{1} Real (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.Scale.coeff (@HAdd.hAdd.{0, 0, 0} Nat Nat Nat (@instHAdd.{0} Nat instAddNat) (nat_lit 0) (@OfNat.ofNat.{0} Nat (nat_lit 1) (instOfNatNat (nat_lit 1)))) (ec70422_1646_1_527 n)) (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.sgn Bool.false (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.Scale.coeff (nat_lit 1) (ec70422_1646_1_385 n))) :=
  fun (n : Real) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Rules.Scale.linear (ec70422_1646_1_527 n) (ec70422_1646_1_385 n) Bool.false (nat_lit 1) (nat_lit 0) (ec70422_1646_1_103 (ec70422_1646_1_385 n) Bool.false (nat_lit 1) (nat_lit 1) OAI.NumberTheory.Transcendence.Arith.Scl.Rules.Scale.one)

omit [Fintype I] in
theorem ec70422_1646_1_1046 :
    ∀ (n : Real), @LE.le.{0} Real Real.instLE (ec70422_1646_1_385 n) (ec70422_1646_1_527 n) :=
  fun (n : Real) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.eqGe (ec70422_1646_1_527 n) (ec70422_1646_1_385 n) (ec70422_1646_1_919 n)

omit [Fintype I] in
theorem ec70422_1646_1_1047 :
    ∀ (n : Real), @Eq.{1} Real (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.false (ec70422_1646_1_527 n)) (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.false (ec70422_1646_1_385 n)) :=
  fun (n : Real) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Rules.compareEq Bool.false (ec70422_1646_1_527 n) (ec70422_1646_1_385 n) (ec70422_1646_1_919 n)

omit [Fintype I] in
theorem ec70422_1646_1_1294 :
    ∀ (n K : Real) (I : Type) (ec_h0 : Fintype.{0} I), @Eq.{1} Real (ec70422_1646_1_854 n K I ec_h0) (ec70422_1646_1_773 n K I ec_h0) :=
  fun (n K : Real) (I : Type) (ec_h0 : Fintype.{0} I) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Monomial.Proof.dist (ec70422_1646_1_666 n I ec_h0) (ec70422_1646_1_334 K) (ec70422_1646_1_47 K) (ec70422_1646_1_854 n K I ec_h0) (ec70422_1646_1_773 n K I ec_h0) (OAI.NumberTheory.Transcendence.Arith.Scl.Monomial.Proof.join (ec70422_1646_1_731 n I ec_h0 (ec70422_1646_1_334 K)) (ec70422_1646_1_854 n K I ec_h0) (ec70422_1646_1_893 n K I ec_h0) (ec70422_1646_1_1179 n K I ec_h0) (ec70422_1646_1_1179 n K I ec_h0)) (OAI.NumberTheory.Transcendence.Arith.Scl.Monomial.Proof.rfl' (ec70422_1646_1_773 n K I ec_h0)) (ec70422_1646_1_615 K)

omit [Fintype I] in
theorem ec70422_1646_1_1764 :
    ∀ (n K : Real), And (@LE.le.{0} Real Real.instLE (ec70422_1646_1_496 n) (@OfNat.ofNat.{0} Real (nat_lit 0) (@Zero.toOfNat0.{0} Real Real.instZero)) → @LE.le.{0} Real Real.instLE (@OfNat.ofNat.{0} Real (nat_lit 0) (@Zero.toOfNat0.{0} Real Real.instZero)) (ec70422_1646_1_324 K) → @LE.le.{0} Real Real.instLE (@HMul.hMul.{0, 0, 0} Real Real Real (@instHMul.{0} Real Real.instMul) (ec70422_1646_1_496 n) (ec70422_1646_1_324 K)) (@OfNat.ofNat.{0} Real (nat_lit 0) (@Zero.toOfNat0.{0} Real Real.instZero))) (And (@LE.le.{0} Real Real.instLE (ec70422_1646_1_496 n) (@OfNat.ofNat.{0} Real (nat_lit 0) (@Zero.toOfNat0.{0} Real Real.instZero)) → @LE.le.{0} Real Real.instLE (ec70422_1646_1_324 K) (@OfNat.ofNat.{0} Real (nat_lit 0) (@Zero.toOfNat0.{0} Real Real.instZero)) → @LE.le.{0} Real Real.instLE (@OfNat.ofNat.{0} Real (nat_lit 0) (@Zero.toOfNat0.{0} Real Real.instZero)) (@HMul.hMul.{0, 0, 0} Real Real Real (@instHMul.{0} Real Real.instMul) (ec70422_1646_1_496 n) (ec70422_1646_1_324 K))) (And (@LE.le.{0} Real Real.instLE (@OfNat.ofNat.{0} Real (nat_lit 0) (@Zero.toOfNat0.{0} Real Real.instZero)) (ec70422_1646_1_496 n) → @LE.le.{0} Real Real.instLE (ec70422_1646_1_496 n) (@OfNat.ofNat.{0} Real (nat_lit 0) (@Zero.toOfNat0.{0} Real Real.instZero)) → @Eq.{1} Real (@HMul.hMul.{0, 0, 0} Real Real Real (@instHMul.{0} Real Real.instMul) (ec70422_1646_1_496 n) (ec70422_1646_1_324 K)) (@OfNat.ofNat.{0} Real (nat_lit 0) (@Zero.toOfNat0.{0} Real Real.instZero))) (And (@LE.le.{0} Real Real.instLE (@OfNat.ofNat.{0} Real (nat_lit 0) (@Zero.toOfNat0.{0} Real Real.instZero)) (ec70422_1646_1_324 K) → @LE.le.{0} Real Real.instLE (ec70422_1646_1_324 K) (@OfNat.ofNat.{0} Real (nat_lit 0) (@Zero.toOfNat0.{0} Real Real.instZero)) → @Eq.{1} Real (@HMul.hMul.{0, 0, 0} Real Real Real (@instHMul.{0} Real Real.instMul) (ec70422_1646_1_496 n) (ec70422_1646_1_324 K)) (@OfNat.ofNat.{0} Real (nat_lit 0) (@Zero.toOfNat0.{0} Real Real.instZero))) (And (@LT.lt.{0} Real Real.instLT (@OfNat.ofNat.{0} Real (nat_lit 0) (@Zero.toOfNat0.{0} Real Real.instZero)) (@HMul.hMul.{0, 0, 0} Real Real Real (@instHMul.{0} Real Real.instMul) (ec70422_1646_1_496 n) (ec70422_1646_1_324 K)) → @Eq.{1} Real (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.false (@HMul.hMul.{0, 0, 0} Real Real Real (@instHMul.{0} Real Real.instMul) (ec70422_1646_1_496 n) (ec70422_1646_1_324 K))) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.add (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.false (ec70422_1646_1_496 n)) (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.false (ec70422_1646_1_324 K)))) (@LT.lt.{0} Real Real.instLT (@HMul.hMul.{0, 0, 0} Real Real Real (@instHMul.{0} Real Real.instMul) (ec70422_1646_1_496 n) (ec70422_1646_1_324 K)) (@OfNat.ofNat.{0} Real (nat_lit 0) (@Zero.toOfNat0.{0} Real Real.instZero)) → @Eq.{1} Real (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.false (@HMul.hMul.{0, 0, 0} Real Real Real (@instHMul.{0} Real Real.instMul) (ec70422_1646_1_496 n) (ec70422_1646_1_324 K))) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.add (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.false (ec70422_1646_1_496 n)) (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.false (ec70422_1646_1_324 K)))))))) :=
  fun (n K : Real) ↦ ec70422_1646_1_745 n K

omit [Fintype I] in
theorem ec70422_1646_1_1769 :
    ∀ (n K : Real), Not (@LE.le.{0} Real Real.instLE (ec70422_1646_1_763 n K) (ec70422_1646_1_502 n)) → @LT.lt.{0} Real Real.instLT OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.zero (ec70422_1646_1_1767 n K) :=
  fun (n K : Real) (h : Not (@LE.le.{0} Real Real.instLE (ec70422_1646_1_763 n K) (ec70422_1646_1_502 n))) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.chainWS OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.zero (ec70422_1646_1_527 n) (ec70422_1646_1_1767 n K) (OAI.NumberTheory.Transcendence.Arith.Scl.chainWW OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.zero (ec70422_1646_1_385 n) (ec70422_1646_1_527 n) ((ec70422_1646_1_376 n).2.2.1 (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.powEvenRules n ec70422_1646_1_72 (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.powEven (nat_lit 3))).1) (ec70422_1646_1_1046 n)) (ec70422_1646_1_1768 n K h)

omit [Fintype I] in
theorem ec70422_1646_1_1774 :
    ∀ (n K : Real), And (@LT.lt.{0} Real Real.instLT (@OfNat.ofNat.{0} Real (nat_lit 0) (@Zero.toOfNat0.{0} Real Real.instZero)) (ec70422_1646_1_47 K) → @LT.lt.{0} Real Real.instLT (@OfNat.ofNat.{0} Real (nat_lit 0) (@Zero.toOfNat0.{0} Real Real.instZero)) (ec70422_1646_1_552 n) → @LT.lt.{0} Real Real.instLT (@OfNat.ofNat.{0} Real (nat_lit 0) (@Zero.toOfNat0.{0} Real Real.instZero)) (@HMul.hMul.{0, 0, 0} Real Real Real (@instHMul.{0} Real Real.instMul) (ec70422_1646_1_47 K) (ec70422_1646_1_552 n))) (And (@LT.lt.{0} Real Real.instLT (@OfNat.ofNat.{0} Real (nat_lit 0) (@Zero.toOfNat0.{0} Real Real.instZero)) (ec70422_1646_1_47 K) → @LT.lt.{0} Real Real.instLT (ec70422_1646_1_552 n) (@OfNat.ofNat.{0} Real (nat_lit 0) (@Zero.toOfNat0.{0} Real Real.instZero)) → @LT.lt.{0} Real Real.instLT (@HMul.hMul.{0, 0, 0} Real Real Real (@instHMul.{0} Real Real.instMul) (ec70422_1646_1_47 K) (ec70422_1646_1_552 n)) (@OfNat.ofNat.{0} Real (nat_lit 0) (@Zero.toOfNat0.{0} Real Real.instZero))) (And (@LT.lt.{0} Real Real.instLT (ec70422_1646_1_47 K) (@OfNat.ofNat.{0} Real (nat_lit 0) (@Zero.toOfNat0.{0} Real Real.instZero)) → @LT.lt.{0} Real Real.instLT (@OfNat.ofNat.{0} Real (nat_lit 0) (@Zero.toOfNat0.{0} Real Real.instZero)) (ec70422_1646_1_552 n) → @LT.lt.{0} Real Real.instLT (@HMul.hMul.{0, 0, 0} Real Real Real (@instHMul.{0} Real Real.instMul) (ec70422_1646_1_47 K) (ec70422_1646_1_552 n)) (@OfNat.ofNat.{0} Real (nat_lit 0) (@Zero.toOfNat0.{0} Real Real.instZero))) (And (@LT.lt.{0} Real Real.instLT (ec70422_1646_1_47 K) (@OfNat.ofNat.{0} Real (nat_lit 0) (@Zero.toOfNat0.{0} Real Real.instZero)) → @LT.lt.{0} Real Real.instLT (ec70422_1646_1_552 n) (@OfNat.ofNat.{0} Real (nat_lit 0) (@Zero.toOfNat0.{0} Real Real.instZero)) → @LT.lt.{0} Real Real.instLT (@OfNat.ofNat.{0} Real (nat_lit 0) (@Zero.toOfNat0.{0} Real Real.instZero)) (@HMul.hMul.{0, 0, 0} Real Real Real (@instHMul.{0} Real Real.instMul) (ec70422_1646_1_47 K) (ec70422_1646_1_552 n))) (And (@LE.le.{0} Real Real.instLE (@OfNat.ofNat.{0} Real (nat_lit 0) (@Zero.toOfNat0.{0} Real Real.instZero)) (ec70422_1646_1_47 K) → @LE.le.{0} Real Real.instLE (@OfNat.ofNat.{0} Real (nat_lit 0) (@Zero.toOfNat0.{0} Real Real.instZero)) (ec70422_1646_1_552 n) → @LE.le.{0} Real Real.instLE (@OfNat.ofNat.{0} Real (nat_lit 0) (@Zero.toOfNat0.{0} Real Real.instZero)) (@HMul.hMul.{0, 0, 0} Real Real Real (@instHMul.{0} Real Real.instMul) (ec70422_1646_1_47 K) (ec70422_1646_1_552 n))) (And (@LE.le.{0} Real Real.instLE (@OfNat.ofNat.{0} Real (nat_lit 0) (@Zero.toOfNat0.{0} Real Real.instZero)) (ec70422_1646_1_47 K) → @LE.le.{0} Real Real.instLE (ec70422_1646_1_552 n) (@OfNat.ofNat.{0} Real (nat_lit 0) (@Zero.toOfNat0.{0} Real Real.instZero)) → @LE.le.{0} Real Real.instLE (@HMul.hMul.{0, 0, 0} Real Real Real (@instHMul.{0} Real Real.instMul) (ec70422_1646_1_47 K) (ec70422_1646_1_552 n)) (@OfNat.ofNat.{0} Real (nat_lit 0) (@Zero.toOfNat0.{0} Real Real.instZero))) (And (@LE.le.{0} Real Real.instLE (ec70422_1646_1_47 K) (@OfNat.ofNat.{0} Real (nat_lit 0) (@Zero.toOfNat0.{0} Real Real.instZero)) → @LE.le.{0} Real Real.instLE (@OfNat.ofNat.{0} Real (nat_lit 0) (@Zero.toOfNat0.{0} Real Real.instZero)) (ec70422_1646_1_552 n) → @LE.le.{0} Real Real.instLE (@HMul.hMul.{0, 0, 0} Real Real Real (@instHMul.{0} Real Real.instMul) (ec70422_1646_1_47 K) (ec70422_1646_1_552 n)) (@OfNat.ofNat.{0} Real (nat_lit 0) (@Zero.toOfNat0.{0} Real Real.instZero))) (And (@LE.le.{0} Real Real.instLE (ec70422_1646_1_47 K) (@OfNat.ofNat.{0} Real (nat_lit 0) (@Zero.toOfNat0.{0} Real Real.instZero)) → @LE.le.{0} Real Real.instLE (ec70422_1646_1_552 n) (@OfNat.ofNat.{0} Real (nat_lit 0) (@Zero.toOfNat0.{0} Real Real.instZero)) → @LE.le.{0} Real Real.instLE (@OfNat.ofNat.{0} Real (nat_lit 0) (@Zero.toOfNat0.{0} Real Real.instZero)) (@HMul.hMul.{0, 0, 0} Real Real Real (@instHMul.{0} Real Real.instMul) (ec70422_1646_1_47 K) (ec70422_1646_1_552 n))) (And (@LE.le.{0} Real Real.instLE (@OfNat.ofNat.{0} Real (nat_lit 0) (@Zero.toOfNat0.{0} Real Real.instZero)) (ec70422_1646_1_47 K) → @LE.le.{0} Real Real.instLE (ec70422_1646_1_47 K) (@OfNat.ofNat.{0} Real (nat_lit 0) (@Zero.toOfNat0.{0} Real Real.instZero)) → @Eq.{1} Real (@HMul.hMul.{0, 0, 0} Real Real Real (@instHMul.{0} Real Real.instMul) (ec70422_1646_1_47 K) (ec70422_1646_1_552 n)) (@OfNat.ofNat.{0} Real (nat_lit 0) (@Zero.toOfNat0.{0} Real Real.instZero))) (And (@LE.le.{0} Real Real.instLE (@OfNat.ofNat.{0} Real (nat_lit 0) (@Zero.toOfNat0.{0} Real Real.instZero)) (ec70422_1646_1_552 n) → @LE.le.{0} Real Real.instLE (ec70422_1646_1_552 n) (@OfNat.ofNat.{0} Real (nat_lit 0) (@Zero.toOfNat0.{0} Real Real.instZero)) → @Eq.{1} Real (@HMul.hMul.{0, 0, 0} Real Real Real (@instHMul.{0} Real Real.instMul) (ec70422_1646_1_47 K) (ec70422_1646_1_552 n)) (@OfNat.ofNat.{0} Real (nat_lit 0) (@Zero.toOfNat0.{0} Real Real.instZero))) (And (@LT.lt.{0} Real Real.instLT (@OfNat.ofNat.{0} Real (nat_lit 0) (@Zero.toOfNat0.{0} Real Real.instZero)) (@HMul.hMul.{0, 0, 0} Real Real Real (@instHMul.{0} Real Real.instMul) (ec70422_1646_1_47 K) (ec70422_1646_1_552 n)) → @Eq.{1} Real (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.false (@HMul.hMul.{0, 0, 0} Real Real Real (@instHMul.{0} Real Real.instMul) (ec70422_1646_1_47 K) (ec70422_1646_1_552 n))) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.add (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.false (ec70422_1646_1_47 K)) (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.false (ec70422_1646_1_552 n)))) (@LT.lt.{0} Real Real.instLT (@HMul.hMul.{0, 0, 0} Real Real Real (@instHMul.{0} Real Real.instMul) (ec70422_1646_1_47 K) (ec70422_1646_1_552 n)) (@OfNat.ofNat.{0} Real (nat_lit 0) (@Zero.toOfNat0.{0} Real Real.instZero)) → @Eq.{1} Real (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.false (@HMul.hMul.{0, 0, 0} Real Real Real (@instHMul.{0} Real Real.instMul) (ec70422_1646_1_47 K) (ec70422_1646_1_552 n))) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.add (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.false (ec70422_1646_1_47 K)) (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.false (ec70422_1646_1_552 n)))))))))))))) :=
  fun (n K : Real) ↦ ec70422_1646_1_625 n K

omit [Fintype I] in
theorem ec70422_1646_1_1802 :
    ∀ (n K : Real) (I : Type) (ec_h0 : Fintype.{0} I), And (@LE.le.{0} Real Real.instLE (ec70422_1646_1_666 n I ec_h0) (@OfNat.ofNat.{0} Real (nat_lit 0) (@Zero.toOfNat0.{0} Real Real.instZero)) → @LE.le.{0} Real Real.instLE (@OfNat.ofNat.{0} Real (nat_lit 0) (@Zero.toOfNat0.{0} Real Real.instZero)) (ec70422_1646_1_324 K) → @LE.le.{0} Real Real.instLE (@HMul.hMul.{0, 0, 0} Real Real Real (@instHMul.{0} Real Real.instMul) (ec70422_1646_1_666 n I ec_h0) (ec70422_1646_1_324 K)) (@OfNat.ofNat.{0} Real (nat_lit 0) (@Zero.toOfNat0.{0} Real Real.instZero))) (And (@LE.le.{0} Real Real.instLE (ec70422_1646_1_666 n I ec_h0) (@OfNat.ofNat.{0} Real (nat_lit 0) (@Zero.toOfNat0.{0} Real Real.instZero)) → @LE.le.{0} Real Real.instLE (ec70422_1646_1_324 K) (@OfNat.ofNat.{0} Real (nat_lit 0) (@Zero.toOfNat0.{0} Real Real.instZero)) → @LE.le.{0} Real Real.instLE (@OfNat.ofNat.{0} Real (nat_lit 0) (@Zero.toOfNat0.{0} Real Real.instZero)) (@HMul.hMul.{0, 0, 0} Real Real Real (@instHMul.{0} Real Real.instMul) (ec70422_1646_1_666 n I ec_h0) (ec70422_1646_1_324 K))) (And (@LE.le.{0} Real Real.instLE (@OfNat.ofNat.{0} Real (nat_lit 0) (@Zero.toOfNat0.{0} Real Real.instZero)) (ec70422_1646_1_666 n I ec_h0) → @LE.le.{0} Real Real.instLE (ec70422_1646_1_666 n I ec_h0) (@OfNat.ofNat.{0} Real (nat_lit 0) (@Zero.toOfNat0.{0} Real Real.instZero)) → @Eq.{1} Real (@HMul.hMul.{0, 0, 0} Real Real Real (@instHMul.{0} Real Real.instMul) (ec70422_1646_1_666 n I ec_h0) (ec70422_1646_1_324 K)) (@OfNat.ofNat.{0} Real (nat_lit 0) (@Zero.toOfNat0.{0} Real Real.instZero))) (And (@LE.le.{0} Real Real.instLE (@OfNat.ofNat.{0} Real (nat_lit 0) (@Zero.toOfNat0.{0} Real Real.instZero)) (ec70422_1646_1_324 K) → @LE.le.{0} Real Real.instLE (ec70422_1646_1_324 K) (@OfNat.ofNat.{0} Real (nat_lit 0) (@Zero.toOfNat0.{0} Real Real.instZero)) → @Eq.{1} Real (@HMul.hMul.{0, 0, 0} Real Real Real (@instHMul.{0} Real Real.instMul) (ec70422_1646_1_666 n I ec_h0) (ec70422_1646_1_324 K)) (@OfNat.ofNat.{0} Real (nat_lit 0) (@Zero.toOfNat0.{0} Real Real.instZero))) (And (@LT.lt.{0} Real Real.instLT (@OfNat.ofNat.{0} Real (nat_lit 0) (@Zero.toOfNat0.{0} Real Real.instZero)) (@HMul.hMul.{0, 0, 0} Real Real Real (@instHMul.{0} Real Real.instMul) (ec70422_1646_1_666 n I ec_h0) (ec70422_1646_1_324 K)) → @Eq.{1} Real (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.false (@HMul.hMul.{0, 0, 0} Real Real Real (@instHMul.{0} Real Real.instMul) (ec70422_1646_1_666 n I ec_h0) (ec70422_1646_1_324 K))) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.add (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.false (ec70422_1646_1_666 n I ec_h0)) (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.false (ec70422_1646_1_324 K)))) (@LT.lt.{0} Real Real.instLT (@HMul.hMul.{0, 0, 0} Real Real Real (@instHMul.{0} Real Real.instMul) (ec70422_1646_1_666 n I ec_h0) (ec70422_1646_1_324 K)) (@OfNat.ofNat.{0} Real (nat_lit 0) (@Zero.toOfNat0.{0} Real Real.instZero)) → @Eq.{1} Real (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.false (@HMul.hMul.{0, 0, 0} Real Real Real (@instHMul.{0} Real Real.instMul) (ec70422_1646_1_666 n I ec_h0) (ec70422_1646_1_324 K))) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.add (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.false (ec70422_1646_1_666 n I ec_h0)) (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.false (ec70422_1646_1_324 K)))))))) :=
  fun (n K : Real) (I : Type) (ec_h0 : Fintype.{0} I) ↦ ec70422_1646_1_852 n K I ec_h0

omit [Fintype I] in
theorem ec70422_1646_1_1815 :
    ∀ (n K : Real) (I : Type) (ec_h0 : Fintype.{0} I), Not (@LE.le.{0} Real Real.instLE (ec70422_1646_1_854 n K I ec_h0) ec70422_1646_1_89) → @Eq.{1} Real (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.false (@HMul.hMul.{0, 0, 0} Real Real Real (@instHMul.{0} Real Real.instMul) (ec70422_1646_1_666 n I ec_h0) (ec70422_1646_1_324 K))) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.add (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.false (ec70422_1646_1_666 n I ec_h0)) (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.false (ec70422_1646_1_324 K))) :=
  fun (n K : Real) (I : Type) (ec_h0 : Fintype.{0} I) (h : Not (@LE.le.{0} Real Real.instLE (ec70422_1646_1_854 n K I ec_h0) ec70422_1646_1_89)) ↦ (ec70422_1646_1_1802 n K I ec_h0).2.2.2.2.1 (ec70422_1646_1_1813 n K I ec_h0 h)

omit [Fintype I] in
theorem ec70422_1646_1_1816 :
    ∀ (n K : Real) (I : Type) (ec_h0 : Fintype.{0} I), Not (@LE.le.{0} Real Real.instLE (ec70422_1646_1_854 n K I ec_h0) ec70422_1646_1_89) → @LT.lt.{0} Real Real.instLT OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.zero (ec70422_1646_1_1811 n K I ec_h0) :=
  fun (n K : Real) (I : Type) (ec_h0 : Fintype.{0} I) (h : Not (@LE.le.{0} Real Real.instLE (ec70422_1646_1_854 n K I ec_h0) ec70422_1646_1_89)) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.chainSW OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.zero (ec70422_1646_1_1794 n K I ec_h0) (ec70422_1646_1_1811 n K I ec_h0) (ec70422_1646_1_1813 n K I ec_h0 h) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.eqLe (ec70422_1646_1_1794 n K I ec_h0) (ec70422_1646_1_1811 n K I ec_h0) (ec70422_1646_1_1294 n K I ec_h0))

omit [Fintype I] in
theorem ec70422_1919_1_74 :
    ∀ (n : Real), And (@LT.lt.{0} Real Real.instLT (@OfNat.ofNat.{0} Real (nat_lit 0) (@Zero.toOfNat0.{0} Real Real.instZero)) n → @LT.lt.{0} Real Real.instLT (@OfNat.ofNat.{0} Real (nat_lit 0) (@Zero.toOfNat0.{0} Real Real.instZero)) n → @LT.lt.{0} Real Real.instLT (@OfNat.ofNat.{0} Real (nat_lit 0) (@Zero.toOfNat0.{0} Real Real.instZero)) (@HMul.hMul.{0, 0, 0} Real Real Real (@instHMul.{0} Real Real.instMul) n n)) (And (@LT.lt.{0} Real Real.instLT (@OfNat.ofNat.{0} Real (nat_lit 0) (@Zero.toOfNat0.{0} Real Real.instZero)) n → @LT.lt.{0} Real Real.instLT n (@OfNat.ofNat.{0} Real (nat_lit 0) (@Zero.toOfNat0.{0} Real Real.instZero)) → @LT.lt.{0} Real Real.instLT (@HMul.hMul.{0, 0, 0} Real Real Real (@instHMul.{0} Real Real.instMul) n n) (@OfNat.ofNat.{0} Real (nat_lit 0) (@Zero.toOfNat0.{0} Real Real.instZero))) (And (@LT.lt.{0} Real Real.instLT n (@OfNat.ofNat.{0} Real (nat_lit 0) (@Zero.toOfNat0.{0} Real Real.instZero)) → @LT.lt.{0} Real Real.instLT (@OfNat.ofNat.{0} Real (nat_lit 0) (@Zero.toOfNat0.{0} Real Real.instZero)) n → @LT.lt.{0} Real Real.instLT (@HMul.hMul.{0, 0, 0} Real Real Real (@instHMul.{0} Real Real.instMul) n n) (@OfNat.ofNat.{0} Real (nat_lit 0) (@Zero.toOfNat0.{0} Real Real.instZero))) (And (@LT.lt.{0} Real Real.instLT n (@OfNat.ofNat.{0} Real (nat_lit 0) (@Zero.toOfNat0.{0} Real Real.instZero)) → @LT.lt.{0} Real Real.instLT n (@OfNat.ofNat.{0} Real (nat_lit 0) (@Zero.toOfNat0.{0} Real Real.instZero)) → @LT.lt.{0} Real Real.instLT (@OfNat.ofNat.{0} Real (nat_lit 0) (@Zero.toOfNat0.{0} Real Real.instZero)) (@HMul.hMul.{0, 0, 0} Real Real Real (@instHMul.{0} Real Real.instMul) n n)) (And (@LE.le.{0} Real Real.instLE (@OfNat.ofNat.{0} Real (nat_lit 0) (@Zero.toOfNat0.{0} Real Real.instZero)) n → @LE.le.{0} Real Real.instLE (@OfNat.ofNat.{0} Real (nat_lit 0) (@Zero.toOfNat0.{0} Real Real.instZero)) n → @LE.le.{0} Real Real.instLE (@OfNat.ofNat.{0} Real (nat_lit 0) (@Zero.toOfNat0.{0} Real Real.instZero)) (@HMul.hMul.{0, 0, 0} Real Real Real (@instHMul.{0} Real Real.instMul) n n)) (And (@LE.le.{0} Real Real.instLE (@OfNat.ofNat.{0} Real (nat_lit 0) (@Zero.toOfNat0.{0} Real Real.instZero)) n → @LE.le.{0} Real Real.instLE n (@OfNat.ofNat.{0} Real (nat_lit 0) (@Zero.toOfNat0.{0} Real Real.instZero)) → @LE.le.{0} Real Real.instLE (@HMul.hMul.{0, 0, 0} Real Real Real (@instHMul.{0} Real Real.instMul) n n) (@OfNat.ofNat.{0} Real (nat_lit 0) (@Zero.toOfNat0.{0} Real Real.instZero))) (And (@LE.le.{0} Real Real.instLE n (@OfNat.ofNat.{0} Real (nat_lit 0) (@Zero.toOfNat0.{0} Real Real.instZero)) → @LE.le.{0} Real Real.instLE (@OfNat.ofNat.{0} Real (nat_lit 0) (@Zero.toOfNat0.{0} Real Real.instZero)) n → @LE.le.{0} Real Real.instLE (@HMul.hMul.{0, 0, 0} Real Real Real (@instHMul.{0} Real Real.instMul) n n) (@OfNat.ofNat.{0} Real (nat_lit 0) (@Zero.toOfNat0.{0} Real Real.instZero))) (And (@LE.le.{0} Real Real.instLE n (@OfNat.ofNat.{0} Real (nat_lit 0) (@Zero.toOfNat0.{0} Real Real.instZero)) → @LE.le.{0} Real Real.instLE n (@OfNat.ofNat.{0} Real (nat_lit 0) (@Zero.toOfNat0.{0} Real Real.instZero)) → @LE.le.{0} Real Real.instLE (@OfNat.ofNat.{0} Real (nat_lit 0) (@Zero.toOfNat0.{0} Real Real.instZero)) (@HMul.hMul.{0, 0, 0} Real Real Real (@instHMul.{0} Real Real.instMul) n n)) (And (@LE.le.{0} Real Real.instLE (@OfNat.ofNat.{0} Real (nat_lit 0) (@Zero.toOfNat0.{0} Real Real.instZero)) n → @LE.le.{0} Real Real.instLE n (@OfNat.ofNat.{0} Real (nat_lit 0) (@Zero.toOfNat0.{0} Real Real.instZero)) → @Eq.{1} Real (@HMul.hMul.{0, 0, 0} Real Real Real (@instHMul.{0} Real Real.instMul) n n) (@OfNat.ofNat.{0} Real (nat_lit 0) (@Zero.toOfNat0.{0} Real Real.instZero))) (And (@LE.le.{0} Real Real.instLE (@OfNat.ofNat.{0} Real (nat_lit 0) (@Zero.toOfNat0.{0} Real Real.instZero)) n → @LE.le.{0} Real Real.instLE n (@OfNat.ofNat.{0} Real (nat_lit 0) (@Zero.toOfNat0.{0} Real Real.instZero)) → @Eq.{1} Real (@HMul.hMul.{0, 0, 0} Real Real Real (@instHMul.{0} Real Real.instMul) n n) (@OfNat.ofNat.{0} Real (nat_lit 0) (@Zero.toOfNat0.{0} Real Real.instZero))) (And (@LT.lt.{0} Real Real.instLT (@OfNat.ofNat.{0} Real (nat_lit 0) (@Zero.toOfNat0.{0} Real Real.instZero)) (@HMul.hMul.{0, 0, 0} Real Real Real (@instHMul.{0} Real Real.instMul) n n) → @Eq.{1} Real (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.true (@HMul.hMul.{0, 0, 0} Real Real Real (@instHMul.{0} Real Real.instMul) n n)) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.add (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.true n) (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.true n))) (@LT.lt.{0} Real Real.instLT (@HMul.hMul.{0, 0, 0} Real Real Real (@instHMul.{0} Real Real.instMul) n n) (@OfNat.ofNat.{0} Real (nat_lit 0) (@Zero.toOfNat0.{0} Real Real.instZero)) → @Eq.{1} Real (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.true (@HMul.hMul.{0, 0, 0} Real Real Real (@instHMul.{0} Real Real.instMul) n n)) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.add (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.true n) (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.true n))))))))))))) :=
  fun (n : Real) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Rules.mul_rules Bool.true n n

omit [Fintype I] in
theorem ec70422_1919_1_106 :
    ∀ (n : Nat) (x y : Real), @LT.lt.{0} Real Real.instLT (@OfNat.ofNat.{0} Real (nat_lit 0) (@Zero.toOfNat0.{0} Real Real.instZero)) (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.sgn Bool.false x) → @LE.le.{0} Real Real.instLE (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.swell (nat_lit 0) (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.sgn Bool.false x)) (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.swell n (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.sgn Bool.false y)) → @LE.le.{0} Real Real.instLE (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.amount Bool.true (nat_lit 0) x) (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.amount Bool.true n y) :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Rules.compareLe Bool.true Bool.false Bool.false (nat_lit 0)

omit [Fintype I] in
theorem ec70422_1919_1_183 :
    ∀ (n : Real), @Eq.{1} Real (@HAdd.hAdd.{0, 0, 0} Real Real Real (@instHAdd.{0} Real Real.instAdd) n ec70422_1919_1_125) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.add n ec70422_1919_1_125) :=
  fun (n : Real) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Rules.add_rule n ec70422_1919_1_125

omit [Fintype I] in
theorem ec70422_1919_1_377 :
    @LE.le.{0} Real Real.instLE (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale (nat_lit 594) (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.true (@OfNat.ofNat.{0} Real (nat_lit 2) (@instOfNatAtLeastTwo.{0} Real (nat_lit 2) Real.instNatCast (@Nat.instAtLeastTwoHAddOfNat (@OfNat.ofNat.{0} Nat (nat_lit 1) (instOfNatNat (nat_lit 1))) (@Nat.instNeZeroSucc (@OfNat.ofNat.{0} Nat (nat_lit 0) (instOfNatNat (nat_lit 0))))))))) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale (nat_lit 256) (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.Scale.K Bool.true (nat_lit 5) (@OfNat.ofNat.{0} Nat (nat_lit 1) (instOfNatNat (nat_lit 1))))) :=
  (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.Scale.enclose Bool.true (nat_lit 5) (nat_lit 256) (nat_lit 594) (nat_lit 595) (@Eq.refl.{1} Bool Bool.true) (@Eq.refl.{1} Bool Bool.true)).1

omit [Fintype I] in
theorem ec70422_1919_1_489 :
    ∀ (n : Real), And (@LT.lt.{0} Real Real.instLT (@OfNat.ofNat.{0} Real (nat_lit 0) (@Zero.toOfNat0.{0} Real Real.instZero)) (Real.exp (ec70422_1919_1_484 n))) (@Eq.{1} Real (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.false (Real.exp (ec70422_1919_1_484 n))) (ec70422_1919_1_484 n)) :=
  fun (n : Real) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Rules.exp_false (ec70422_1919_1_484 n)

end OAI.NumberTheory.EffectiveVojta.Jacobian.Charts
end

section
-- module Solutions.OAIQ844VE.EffectiveVojta_Jacobian_ChartBound
attribute [-instance] _root_.AlgebraicGeometry.AffineSpace.instSmoothOverSchemeInferInstanceOverClass_solutions _root_.AlgebraicGeometry.IsSchemeTheoreticallyDominant.instToImage_solutions _root_.AlgebraicGeometry.Scheme.IdealSheafData.instIsIntegralSubschemeVanishingIdealClosureCarrierCarrierCommRingCatSingletonSet_solutions _root_.AlgebraicGeometry.Scheme.IdealSheafData.instIsReducedSubschemeVanishingIdeal_solutions _root_.AlgebraicGeometry.flat_fromSpecStalk _root_.OAI.NumberTheory.Transcendence.GA.Piece.instNatCastDeg0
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

theorem ec97860_945_1_10 :
    ∀ (n : Real), And (@LT.lt.{0} Real Real.instLT (@OfNat.ofNat.{0} Real (nat_lit 0) (@Zero.toOfNat0.{0} Real Real.instZero)) (Real.exp (Real.exp n))) (@Eq.{1} Real (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.false (Real.exp (Real.exp n))) (Real.exp n)) :=
  fun (n : Real) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Rules.exp_false (Real.exp n)

theorem ec97860_945_1_14 :
    ∀ (n : Real), And (@LT.lt.{0} Real Real.instLT (@OfNat.ofNat.{0} Real (nat_lit 0) (@Zero.toOfNat0.{0} Real Real.instZero)) (Real.exp (ec97860_945_1_6 n))) (@Eq.{1} Real (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.false (Real.exp (ec97860_945_1_6 n))) (ec97860_945_1_6 n)) :=
  fun (n : Real) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Rules.exp_false (ec97860_945_1_6 n)

theorem ec97860_945_1_22 :
    ∀ (n : Real), And (@LT.lt.{0} Real Real.instLT (@OfNat.ofNat.{0} Real (nat_lit 0) (@Zero.toOfNat0.{0} Real Real.instZero)) (Real.exp (ec97860_945_1_15 n))) (@Eq.{1} Real (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.false (Real.exp (ec97860_945_1_15 n))) (ec97860_945_1_15 n)) :=
  fun (n : Real) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Rules.exp_false (ec97860_945_1_15 n)

theorem ec97860_945_1_24 :
    ∀ (n : Real), And (@LT.lt.{0} Real Real.instLT (@OfNat.ofNat.{0} Real (nat_lit 0) (@Zero.toOfNat0.{0} Real Real.instZero)) (Real.exp (ec97860_945_1_21 n))) (@Eq.{1} Real (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.false (Real.exp (ec97860_945_1_21 n))) (ec97860_945_1_21 n)) :=
  fun (n : Real) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Rules.exp_false (ec97860_945_1_21 n)

theorem ec97860_945_1_40 :
    ∀ (n : Real), And (@LT.lt.{0} Real Real.instLT (@OfNat.ofNat.{0} Real (nat_lit 0) (@Zero.toOfNat0.{0} Real Real.instZero)) (Real.exp (ec97860_945_1_31 n))) (@Eq.{1} Real (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.false (Real.exp (ec97860_945_1_31 n))) (ec97860_945_1_31 n)) :=
  fun (n : Real) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Rules.exp_false (ec97860_945_1_31 n)

theorem ec97860_1489_1_39 :
    ∀ (n c : Real), @Eq.{1} Real (@HAdd.hAdd.{0, 0, 0} Real Real Real (@instHAdd.{0} Real Real.instAdd) n c) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.add n c) :=
  fun (n c : Real) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Rules.add_rule n c

theorem ec97860_1489_1_60 :
    ∀ (n : Nat) (x y : Real), @LT.lt.{0} Real Real.instLT (@OfNat.ofNat.{0} Real (nat_lit 0) (@Zero.toOfNat0.{0} Real Real.instZero)) (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.sgn Bool.false x) → @LE.le.{0} Real Real.instLE (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.swell (nat_lit 0) (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.sgn Bool.false x)) (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.swell n (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.sgn Bool.false y)) → @LE.le.{0} Real Real.instLE (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.amount Bool.false (nat_lit 0) x) (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.amount Bool.false n y) :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Rules.compareLe Bool.false Bool.false Bool.false (nat_lit 0)

theorem ec97860_1489_1_248 :
    @LE.le.{0} Real Real.instLE ec97860_1489_1_134 OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.zero :=
  OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.eqLe ec97860_1489_1_134 OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.zero (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.log_one_rule Bool.false)

theorem ec97860_1489_1_339 :
    ∀ (n c : Real), And (@LT.lt.{0} Real Real.instLT (@OfNat.ofNat.{0} Real (nat_lit 0) (@Zero.toOfNat0.{0} Real Real.instZero)) (Real.exp (ec97860_1489_1_328 n c))) (@Eq.{1} Real (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.false (Real.exp (ec97860_1489_1_328 n c))) (ec97860_1489_1_328 n c)) :=
  fun (n c : Real) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Rules.exp_false (ec97860_1489_1_328 n c)

theorem ec97860_1489_1_346 :
    ∀ (n c : Real), @LT.lt.{0} Real Real.instLT (@OfNat.ofNat.{0} Real (nat_lit 0) (@Zero.toOfNat0.{0} Real Real.instZero)) (Real.exp (ec97860_1489_1_328 n c)) :=
  fun (n c : Real) ↦ (ec97860_1489_1_339 n c).1

theorem ec97860_1489_1_347 :
    ∀ (n c : Real), @Eq.{1} Real (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.false (Real.exp (ec97860_1489_1_328 n c))) (ec97860_1489_1_328 n c) :=
  fun (n c : Real) ↦ (ec97860_1489_1_339 n c).2

theorem ec97860_1489_1_355 :
    ∀ (n c : Real), And (@LT.lt.{0} Real Real.instLT (@OfNat.ofNat.{0} Real (nat_lit 0) (@Zero.toOfNat0.{0} Real Real.instZero)) (Real.exp (ec97860_1489_1_340 n c))) (@Eq.{1} Real (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.false (Real.exp (ec97860_1489_1_340 n c))) (ec97860_1489_1_340 n c)) :=
  fun (n c : Real) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Rules.exp_false (ec97860_1489_1_340 n c)

theorem ec97860_1489_1_361 :
    ∀ (n c : Real), @LT.lt.{0} Real Real.instLT (@OfNat.ofNat.{0} Real (nat_lit 0) (@Zero.toOfNat0.{0} Real Real.instZero)) (Real.exp (ec97860_1489_1_340 n c)) :=
  fun (n c : Real) ↦ (ec97860_1489_1_355 n c).1

theorem ec97860_1489_1_362 :
    ∀ (n c : Real), @Eq.{1} Real (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.false (Real.exp (ec97860_1489_1_340 n c))) (ec97860_1489_1_340 n c) :=
  fun (n c : Real) ↦ (ec97860_1489_1_355 n c).2

theorem ec97860_1489_1_1009 :
    ∀ (n c : Real), @LT.lt.{0} Real Real.instLT (@OfNat.ofNat.{0} Real (nat_lit 0) (@Zero.toOfNat0.{0} Real Real.instZero)) (Real.exp (ec97860_1489_1_340 n c)) :=
  fun (n c : Real) ↦ ec97860_1489_1_361 n c

variable {I A : Type} [Fintype I] [DecidableEq I] [Fintype A] {C : Frame I A}

omit [Fintype I] [DecidableEq I] [Fintype A] in
theorem ec97860_2686_1_149 :
    ∀ (n : Nat) (x y : Real), @LT.lt.{0} Real Real.instLT (@OfNat.ofNat.{0} Real (nat_lit 0) (@Zero.toOfNat0.{0} Real Real.instZero)) (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.sgn Bool.false x) → @LE.le.{0} Real Real.instLE (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.swell (nat_lit 0) (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.sgn Bool.false x)) (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.swell n (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.sgn Bool.false y)) → @LE.le.{0} Real Real.instLE (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.amount Bool.true (nat_lit 0) x) (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.amount Bool.true n y) :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Rules.compareLe Bool.true Bool.false Bool.false (nat_lit 0)

omit [Fintype I] [DecidableEq I] [Fintype A] in
theorem ec97860_2686_1_159 :
    ∀ (x y : Real), @LT.lt.{0} Real Real.instLT (@OfNat.ofNat.{0} Real (nat_lit 0) (@Zero.toOfNat0.{0} Real Real.instZero)) (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.sgn Bool.false x) → @LE.le.{0} Real Real.instLE (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.swell (nat_lit 0) (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.sgn Bool.false x)) (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.swell (nat_lit 1) (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.sgn Bool.false y)) → @LE.le.{0} Real Real.instLE (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.amount Bool.true (nat_lit 0) x) (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.amount Bool.true (nat_lit 1) y) :=
  ec97860_2686_1_149 (nat_lit 1)

omit [Fintype I] [DecidableEq I] [Fintype A] in
theorem ec97860_2686_1_554 :
    And (@LE.le.{0} Real Real.instLE (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale (nat_lit 594) (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.true (@OfNat.ofNat.{0} Real (nat_lit 2) (@instOfNatAtLeastTwo.{0} Real (nat_lit 2) Real.instNatCast (@Nat.instAtLeastTwoHAddOfNat (@OfNat.ofNat.{0} Nat (nat_lit 1) (instOfNatNat (nat_lit 1))) (@Nat.instNeZeroSucc (@OfNat.ofNat.{0} Nat (nat_lit 0) (instOfNatNat (nat_lit 0))))))))) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale (nat_lit 256) (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.Scale.K Bool.true (nat_lit 5) (@OfNat.ofNat.{0} Nat (nat_lit 1) (instOfNatNat (nat_lit 1)))))) (@LE.le.{0} Real Real.instLE (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale (nat_lit 256) (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.Scale.K Bool.true (nat_lit 5) (@OfNat.ofNat.{0} Nat (nat_lit 1) (instOfNatNat (nat_lit 1))))) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale (nat_lit 595) (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.true (@OfNat.ofNat.{0} Real (nat_lit 2) (@instOfNatAtLeastTwo.{0} Real (nat_lit 2) Real.instNatCast (@Nat.instAtLeastTwoHAddOfNat (@OfNat.ofNat.{0} Nat (nat_lit 1) (instOfNatNat (nat_lit 1))) (@Nat.instNeZeroSucc (@OfNat.ofNat.{0} Nat (nat_lit 0) (instOfNatNat (nat_lit 0)))))))))) :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Rules.Scale.enclose Bool.true (nat_lit 5) (nat_lit 256) (nat_lit 594) (nat_lit 595) (@Eq.refl.{1} Bool Bool.true) (@Eq.refl.{1} Bool Bool.true)

omit [Fintype I] [DecidableEq I] [Fintype A] in
theorem ec97860_2686_1_563 :
    @LE.le.{0} Real Real.instLE (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale (nat_lit 594) (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.true (@OfNat.ofNat.{0} Real (nat_lit 2) (@instOfNatAtLeastTwo.{0} Real (nat_lit 2) Real.instNatCast (@Nat.instAtLeastTwoHAddOfNat (@OfNat.ofNat.{0} Nat (nat_lit 1) (instOfNatNat (nat_lit 1))) (@Nat.instNeZeroSucc (@OfNat.ofNat.{0} Nat (nat_lit 0) (instOfNatNat (nat_lit 0))))))))) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale (nat_lit 256) (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.Scale.K Bool.true (nat_lit 5) (@OfNat.ofNat.{0} Nat (nat_lit 1) (instOfNatNat (nat_lit 1))))) :=
  ec97860_2686_1_554.1

omit [Fintype I] [DecidableEq I] [Fintype A] in
theorem ec97860_2686_1_728 :
    ∀ (I A : Type) (ec_h0 : Fintype.{0} I) (ec_h2 : Fintype.{0} A), @Eq.{1} Real (@Nat.cast.{0} Real Real.instNatCast (@HAdd.hAdd.{0, 0, 0} Nat Nat Nat (@instHAdd.{0} Nat instAddNat) (ec97860_2686_1_31 I ec_h0) (ec97860_2686_1_613 I A ec_h0 ec_h2))) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.add (@Nat.cast.{0} Real Real.instNatCast (ec97860_2686_1_31 I ec_h0)) (@Nat.cast.{0} Real Real.instNatCast (ec97860_2686_1_613 I A ec_h0 ec_h2))) :=
  fun (I A : Type) (ec_h0 : Fintype.{0} I) (ec_h2 : Fintype.{0} A) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Rules.nat_add (ec97860_2686_1_31 I ec_h0) (ec97860_2686_1_613 I A ec_h0 ec_h2)

omit [Fintype I] [DecidableEq I] [Fintype A] in
theorem ec97860_2686_1_921 :
    ∀ (I A : Type) (ec_h0 : Fintype.{0} I) (ec_h2 : Fintype.{0} A), @Eq.{1} Real (@Nat.cast.{0} Real Real.instNatCast (@HAdd.hAdd.{0, 0, 0} Nat Nat Nat (@instHAdd.{0} Nat instAddNat) (ec97860_2686_1_825 I A ec_h0 ec_h2) (ec97860_2686_1_78 A ec_h2))) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.add (@Nat.cast.{0} Real Real.instNatCast (ec97860_2686_1_825 I A ec_h0 ec_h2)) (@Nat.cast.{0} Real Real.instNatCast (ec97860_2686_1_78 A ec_h2))) :=
  fun (I A : Type) (ec_h0 : Fintype.{0} I) (ec_h2 : Fintype.{0} A) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Rules.nat_add (ec97860_2686_1_825 I A ec_h0 ec_h2) (ec97860_2686_1_78 A ec_h2)

omit [Fintype I] [DecidableEq I] [Fintype A] in
theorem ec97860_2686_1_1161 :
    ∀ (I A : Type) (ec_h0 : Fintype.{0} I) (ec_h2 : Fintype.{0} A), @Eq.{1} Real (@Nat.cast.{0} Real Real.instNatCast (@HAdd.hAdd.{0, 0, 0} Nat Nat Nat (@instHAdd.{0} Nat instAddNat) (ec97860_2686_1_1050 I A ec_h0 ec_h2) ec97860_2686_1_116)) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.add (@Nat.cast.{0} Real Real.instNatCast (ec97860_2686_1_1050 I A ec_h0 ec_h2)) (@Nat.cast.{0} Real Real.instNatCast ec97860_2686_1_116)) :=
  fun (I A : Type) (ec_h0 : Fintype.{0} I) (ec_h2 : Fintype.{0} A) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Rules.nat_add (ec97860_2686_1_1050 I A ec_h0 ec_h2) ec97860_2686_1_116

omit [Fintype I] [DecidableEq I] [Fintype A] in
theorem ec97860_2686_1_2624 :
    ∀ (I A : Type) (ec_h0 : Fintype.{0} I) (ec_h2 : Fintype.{0} A), @Eq.{1} Real (@Nat.cast.{0} Real Real.instNatCast (@HAdd.hAdd.{0, 0, 0} Nat Nat Nat (@instHAdd.{0} Nat instAddNat) (ec97860_2686_1_1050 I A ec_h0 ec_h2) ec97860_2686_1_116)) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.add (@Nat.cast.{0} Real Real.instNatCast (ec97860_2686_1_1050 I A ec_h0 ec_h2)) (@Nat.cast.{0} Real Real.instNatCast ec97860_2686_1_116)) :=
  fun (I A : Type) (ec_h0 : Fintype.{0} I) (ec_h2 : Fintype.{0} A) ↦ ec97860_2686_1_1161 I A ec_h0 ec_h2

end

end OAI.NumberTheory.EffectiveVojta.Jacobian.Charts
end

section
-- module Solutions.OAIQ844VE.EffectiveVojta_Jacobian_DerivativeIdealFiltration
attribute [-instance] _root_.AlgebraicGeometry.AffineSpace.instSmoothOverSchemeInferInstanceOverClass_solutions _root_.AlgebraicGeometry.IsSchemeTheoreticallyDominant.instToImage_solutions _root_.AlgebraicGeometry.Scheme.IdealSheafData.instIsIntegralSubschemeVanishingIdealClosureCarrierCarrierCommRingCatSingletonSet_solutions _root_.AlgebraicGeometry.Scheme.IdealSheafData.instIsReducedSubschemeVanishingIdeal_solutions _root_.AlgebraicGeometry.flat_fromSpecStalk _root_.OAI.NumberTheory.EffectiveVojta.ManySortedModel.instCommRingZ _root_.OAI.NumberTheory.EffectiveVojta.ManySortedModel.instCommSemiringN _root_.OAI.NumberTheory.Transcendence.GA.Exterior.instAlgebraDeg0 _root_.OAI.NumberTheory.Transcendence.GA.Piece.instCommRingDeg0 _root_.OAI.NumberTheory.Transcendence.GA.Piece.instMulDeg0 _root_.OAI.NumberTheory.Transcendence.GA.Piece.instNatCastDeg0 _root_.OAI.NumberTheory.Transcendence.GA.Piece.instOneDeg0 _root_.OAI.NumberTheory.Transcendence.GA.Piece.instPowDeg0Nat _root_.OAI.NumberTheory.Transcendence.GA.instAlgebraDeg0Carrier _root_.OAI.NumberTheory.Transcendence.GA.instModuleDeg0Piece _root_.OAI.NumberTheory.Transcendence.GA.instSMulDeg0Piece
attribute [-simp] _root_.DualNumber.fst_self_algebraMap _root_.DualNumber.snd_self_algebraMap _root_.OAI.NumberTheory.ABC.Witt.Jet.refl
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

/-!
# Filtration by certified membership in a derivative ideal

Fix a polynomial `F` and generate an ideal by selected invariant derivatives
of `F`. At degree bound `d`, index `r` and Frobenius power `q`, we require
that for every multi-index `m` of weight below `r`, the polynomial
`(invDeriv p m f) ^ q` belong to the ideal with multiplier degrees at most `q * d`.

Certificates compose under products and determinants. Differentiation lowers
the index by the derivative weight, and taking a Frobenius root replaces
`q` by `p * q`.
-/

noncomputable section
namespace OAI.NumberTheory.EffectiveVojta.Jacobian.Elimination

open OAI.NumberTheory.ABC.Witt MvPolynomial

variable {σ K : Type*} [Field K] {p s : ℕ} [Fact p.Prime]
variable {F f g : WP σ s K} {d d' r r' : ℝ} {e : ℕ}

variable (p) in
/-- Indices of the nonzero derivatives generating the ideal. -/
@[expose] def derivativeIndices (F : WP σ s K) : Finset (σ × Fin s →₀ ℕ) :=
  (invSupport p F).filter fun m => Finsupp.weight (wt p) m ≤ (p : ℝ) ^ (s - 1) / 4

variable (p) in
/-- Ideal membership with a multiplier degree bound. -/
@[expose] def IdealRep (F : WP σ s K) (d : ℝ) (g : WP σ s K) : Prop :=
  ∃ R : (σ × Fin s →₀ ℕ) → WP σ s K,
    (∀ m, Deg (wt p) d (R m)) ∧ g = ∑ m ∈ derivativeIndices p F, R m * invDeriv p m F

variable (p) in
/-- The invariant. Here `q = p ^ e`, and derivative means invariant
derivative (translation in Witt addition and extracting a coefficient
in the increment). -/
structure DerivativeCertificate (F : WP σ s K) (e : ℕ) (d r : ℝ) (f : WP σ s K) : Prop where
  /-- Degree bound. -/
  deg : Deg (wt p) d f
  /-- Index bound via certificates of ideal membership, with controlled
  degrees of the multipliers. -/
  rep : ∀ m, Finsupp.weight (wt p) m < r →
    IdealRep p F ((p : ℝ) ^ e * d) (invDeriv p m f ^ p ^ e)

namespace IdealRep

theorem zero : IdealRep p F d 0 :=
  ⟨fun _ => 0, fun _ => Deg.zero, by simp⟩

theorem mono (hg : IdealRep p F d g) (hd : d ≤ d') : IdealRep p F d' g := by
  obtain ⟨R, hR, eq⟩ := hg
  exact ⟨R, fun m => (hR m).mono hd, eq⟩

theorem sum {ι : Type*} {t : Finset ι} {a : ι → WP σ s K}
    (ha : ∀ i ∈ t, IdealRep p F d (a i)) :
    IdealRep p F d (∑ i ∈ t, a i) := by
  choose! R hdeg heq using ha
  refine ⟨fun m => ∑ i ∈ t, R i m, fun m => Deg.sum fun i hi => hdeg i hi m, ?_⟩
  rw [Finset.sum_congr rfl heq, Finset.sum_comm]
  simp_rw [Finset.sum_mul]

theorem mul (hf : IdealRep p F d f) (hg : Deg (wt p) d' g) :
    IdealRep p F (d + d') (f * g) := by
  obtain ⟨R, hdeg, heq⟩ := hf
  refine ⟨fun m => R m * g, fun m => (hdeg m).mul hg, ?_⟩
  rw [heq, Finset.sum_mul]
  exact Finset.sum_congr rfl fun _ _ => mul_right_comm _ _ _

theorem C_mul (hf : IdealRep p F d f) (c : K) :
    IdealRep p F d (C c * f) := by
  rw [mul_comm]
  simpa only [add_zero] using hf.mul (g := C c) (Deg.C le_rfl)

end IdealRep

namespace DerivativeCertificate

/-- Starting point for the invariant. -/
theorem initial (hd : 0 ≤ d) (hF : Deg (wt p) d F) :
    DerivativeCertificate p F 0 d ((p : ℝ) ^ (s - 1) / 4) F := by
  classical
  refine ⟨hF, fun m hm => ?_⟩
  rw [pow_zero, one_mul, pow_zero, pow_one]
  by_cases h : invDeriv p m F = 0
  · rw [h]
    exact IdealRep.zero
  have hm' : m ∈ derivativeIndices p F := Finset.mem_filter.mpr ⟨mem_invSupport_iff.mpr h, hm.le⟩
  refine ⟨fun n => if n = m then 1 else 0, fun n => ?_, by simp [ite_mul, hm']⟩
  dsimp only
  split
  · exact Deg.one hd
  · exact Deg.zero

/-- Weakening both bounds. -/
theorem mono (hf : DerivativeCertificate p F e d r f) (hd : d ≤ d') (hr : r' ≤ r) :
    DerivativeCertificate p F e d' r' f :=
  ⟨hf.deg.mono hd, fun m hm => (hf.rep m (hm.trans_le hr)).mono (by gcongr)⟩

theorem index_zero (hf : Deg (wt p) d f) :
    DerivativeCertificate p F e d 0 f :=
  ⟨hf, fun m hm => ((weight_nonneg (wt_nonneg p) m).not_gt hm).elim⟩

/-! ## Products and determinants -/

variable [CharP K p]

theorem sum {ι : Type*} {t : Finset ι} {a : ι → WP σ s K}
    (ha : ∀ i ∈ t, DerivativeCertificate p F e d r (a i)) :
    DerivativeCertificate p F e d r (∑ i ∈ t, a i) := by
  refine ⟨Deg.sum (fun i hi => (ha i hi).deg), fun m hm => ?_⟩
  rw [map_sum, sum_pow_char_pow]
  exact IdealRep.sum fun i hi => (ha i hi).rep m hm

/-! ## Differentiation and root -/

omit [CharP K p] in
/-- Composing invariant derivatives gives a linear combination of them.
To see this on the `k`-th coefficient, move the coefficient to the inside
by commutation and use linearity. -/
theorem compose (m n : σ × Fin s →₀ ℕ) :
    invDeriv p m (invDeriv p n f) =
      ∑ t ∈ invSupport p f,
        coeff m (invDeriv p n (monomial t (1 : K))) • invDeriv p t f := by
  classical
  ext k
  change coeff k _ = coeff k _
  rw [coeff_invDeriv_comm, invDeriv_comm]
  have expand : invDeriv p k f = ∑ t ∈ invSupport p f,
      coeff k (invDeriv p t f) • monomial t (1 : K) := by
    ext t
    change coeff t _ = coeff t _
    rw [coeff_invDeriv_comm, coeff_sum_apply]
    by_cases h : invDeriv p t f = 0 <;> simp [mul_ite, h]
  rw [expand, map_sum, coeff_sum_apply, coeff_sum_apply]
  refine Finset.sum_congr rfl fun t _ => ?_
  rw [map_smul, coeff_smul_apply, coeff_smul_apply, smul_eq_mul, smul_eq_mul, mul_comm]

theorem frobenius_derivative (m : σ × Fin s →₀ ℕ) :
    invDeriv p (p • m) (f ^ p) = invDeriv p m f ^ p := by
  rw [invDeriv_apply, invDeriv_apply, map_pow, map_pow, ← map_frobenius_expand,
    coeff_map_apply, frobenius_def]
  congr 1
  exact coeff_expand_smul _ (Fact.out (p := p.Prime)).ne_zero _ _

/-- Taking a p-th root. Divide the bounds by `p`, while changing the
certified power from `p ^ e` to `p ^ (e + 1)`. -/
theorem root (hf : DerivativeCertificate p F e (p * d) (p * r) (f ^ p)) :
    DerivativeCertificate p F (e + 1) d r f := by
  have hp : 0 < (p : ℝ) := by exact_mod_cast (Fact.out (p := p.Prime)).pos
  refine ⟨hf.deg.of_frobenius, fun m hm => ?_⟩
  rw [pow_succ, mul_assoc, pow_succ', pow_mul, ← frobenius_derivative]
  apply hf.rep
  rw [map_nsmul, nsmul_eq_mul]
  gcongr

end DerivativeCertificate
end OAI.NumberTheory.EffectiveVojta.Jacobian.Elimination
end
end

section
-- module Solutions.OAIQ844VE.EffectiveVojta_Jacobian_TargetDigits
attribute [-instance] _root_.AlgebraicGeometry.AffineSpace.instSmoothOverSchemeInferInstanceOverClass_solutions _root_.AlgebraicGeometry.IsSchemeTheoreticallyDominant.instToImage_solutions _root_.AlgebraicGeometry.Scheme.IdealSheafData.instIsIntegralSubschemeVanishingIdealClosureCarrierCarrierCommRingCatSingletonSet_solutions _root_.AlgebraicGeometry.Scheme.IdealSheafData.instIsReducedSubschemeVanishingIdeal_solutions _root_.AlgebraicGeometry.flat_fromSpecStalk _root_.OAI.NumberTheory.ABC.Decoder.instFintypeAmbient _root_.OAI.NumberTheory.ABC.Decoder.instFintypeAperture _root_.OAI.NumberTheory.EffectiveVojta.ManySortedModel.instCommRingZ _root_.OAI.NumberTheory.EffectiveVojta.ManySortedModel.instCommSemiringN _root_.OAI.NumberTheory.Transcendence.GA.Piece.instCommRingDeg0 _root_.OAI.NumberTheory.Transcendence.GA.Piece.instIntCastDeg0 _root_.OAI.NumberTheory.Transcendence.GA.Piece.instMulDeg0 _root_.OAI.NumberTheory.Transcendence.GA.Piece.instNatCastDeg0 _root_.OAI.NumberTheory.Transcendence.GA.Piece.instOneDeg0 _root_.OAI.NumberTheory.Transcendence.GA.Piece.instPowDeg0Nat
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

/-!
# Signed digits for the target

The digit base `θ` is itself a coordinate. We record degree bounds both
including and excluding this coordinate. Adjusting the units digit gives
exact equality on lifts.

The signed representation adapts `OAI.NumberTheory.ABC.Rational.ProbesDigits`
and uses the decoding and degree estimates of the bounded-degree Jacobian argument.
-/

noncomputable section
namespace OAI.NumberTheory.EffectiveVojta.Jacobian.Gluing

open OAI.NumberTheory.ABC.Witt MvPolynomial OAI.NumberTheory.ABC.Rational.Probes
open scoped OAI.NumberTheory.Transcendence.MvPolynomialNorm
open Real (exp log)

namespace Augmented

variable {B K H : ℝ} (a : Augmented B K H)

section

def size (i : Option a.ι) : ℝ := sizes H a.z₀ i

def len (i : a.ι) : ℕ := ⌊K * a.size (some i)⌋₊ + 1

/-- Indices for the signed digits and the base. -/
abbrev Axis := Option ((i : a.ι) × Fin (a.len i))

def code (i : Option a.ι) : MvPolynomial a.Axis ℤ :=
  i.elim (X none) (fun j => Digits.poly none (fun k => some ⟨j, k⟩))

/-- The prescribed multiplier for the glued pair. -/
def mult : MvPolynomial a.Axis ℤ := X none ^ a.L * a.code (some a.d)

end

lemma base_pos : (0 : ℝ) < a.z₀ none :=
  (Real.exp_pos _).trans_le a.base.1

lemma away_code (i : Option a.ι) : Deg away 1 (a.code i) := by
  cases i with
  | none => exact Deg.X zero_le_one
  | some i =>
    simp only [code, Option.elim_some, Digits.poly]
    refine Deg.sum fun k _ => ?_
    rw [← add_zero (1 : ℝ)]
    refine (Deg.X le_rfl).mul (((Deg.X le_rfl).pow _).mono ?_)
    exact (mul_zero _).le

/-! ## Bounds -/

variable (g : Scale B K H)
include g

omit g in
@[reducible] noncomputable def ec48127_4474_1_34 :
    (B K H : Real) → OAI.NumberTheory.EffectiveVojta.Jacobian.Gluing.Augmented B K H → Nat :=
  fun (B K H : Real) (a : OAI.NumberTheory.EffectiveVojta.Jacobian.Gluing.Augmented B K H) ↦ @OAI.NumberTheory.EffectiveVojta.Jacobian.Gluing.Augmented.L B K H a

omit g in
@[reducible] noncomputable def ec48127_4474_1_41 :
    (B K H : Real) → (a : OAI.NumberTheory.EffectiveVojta.Jacobian.Gluing.Augmented B K H) → @MvPolynomial.{0, 0} (@OAI.NumberTheory.EffectiveVojta.Jacobian.Gluing.Augmented.Axis B K H a) Int Int.instCommSemiring :=
  fun (B K H : Real) (a : OAI.NumberTheory.EffectiveVojta.Jacobian.Gluing.Augmented B K H) ↦ @OAI.NumberTheory.EffectiveVojta.Jacobian.Gluing.Augmented.mult B K H a

omit g in
@[reducible] noncomputable def ec48127_4474_1_43 :
    (B K H : Real) → OAI.NumberTheory.EffectiveVojta.Jacobian.Gluing.Augmented B K H → Real :=
  fun (B K H : Real) (a : OAI.NumberTheory.EffectiveVojta.Jacobian.Gluing.Augmented B K H) ↦ @OAI.NumberTheory.EffectiveVojta.Jacobian.Gluing.Augmented.T B K H a

omit g in
@[reducible] noncomputable def ec48127_4474_1_80 :
    (B K H : Real) → OAI.NumberTheory.EffectiveVojta.Jacobian.Gluing.Augmented B K H → Real :=
  fun (B K H : Real) (a : OAI.NumberTheory.EffectiveVojta.Jacobian.Gluing.Augmented B K H) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.true (ec48127_4474_1_43 B K H a)

omit g in
@[reducible] noncomputable def ec48127_4474_1_103 :
    (B K H : Real) → (a : OAI.NumberTheory.EffectiveVojta.Jacobian.Gluing.Augmented B K H) → @MvPolynomial.{0, 0} (@OAI.NumberTheory.EffectiveVojta.Jacobian.Gluing.Augmented.Axis B K H a) Int Int.instCommSemiring → Nat :=
  fun (B K H : Real) (a : OAI.NumberTheory.EffectiveVojta.Jacobian.Gluing.Augmented B K H) ↦ @MvPolynomial.totalDegree.{0, 0} Int (@OAI.NumberTheory.EffectiveVojta.Jacobian.Gluing.Augmented.Axis B K H a) Int.instCommSemiring

omit g in
@[reducible] noncomputable def ec48127_4474_1_156 :
    (B K H : Real) → (a : OAI.NumberTheory.EffectiveVojta.Jacobian.Gluing.Augmented B K H) → Option.{0} (@OAI.NumberTheory.EffectiveVojta.Jacobian.Gluing.Augmented.ι B K H a) :=
  fun (B K H : Real) (a : OAI.NumberTheory.EffectiveVojta.Jacobian.Gluing.Augmented B K H) ↦ @Option.some.{0} (@OAI.NumberTheory.EffectiveVojta.Jacobian.Gluing.Augmented.ι B K H a) (@OAI.NumberTheory.EffectiveVojta.Jacobian.Gluing.Augmented.d B K H a)

omit g in
@[reducible] noncomputable def ec48127_4474_1_207 :
    (B K H : Real) → OAI.NumberTheory.EffectiveVojta.Jacobian.Gluing.Augmented B K H → Real :=
  fun (B K H : Real) (a : OAI.NumberTheory.EffectiveVojta.Jacobian.Gluing.Augmented B K H) ↦ ec48127_4474_1_88 K (ec48127_4474_1_43 B K H a)

omit g in
@[reducible] noncomputable def ec48127_4474_1_216 :
    (B K H : Real) → OAI.NumberTheory.EffectiveVojta.Jacobian.Gluing.Augmented B K H → Real :=
  fun (B K H : Real) (a : OAI.NumberTheory.EffectiveVojta.Jacobian.Gluing.Augmented B K H) ↦ ec48127_4474_1_138 (ec48127_4474_1_34 B K H a)

omit g in
@[reducible] noncomputable def ec48127_4474_1_224 :
    (B K H : Real) → OAI.NumberTheory.EffectiveVojta.Jacobian.Gluing.Augmented B K H → Real :=
  fun (B K H : Real) (a : OAI.NumberTheory.EffectiveVojta.Jacobian.Gluing.Augmented B K H) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.true (ec48127_4474_1_207 B K H a)

omit g in
@[reducible] noncomputable def ec48127_4474_1_232 :
    (B K H : Real) → (a : OAI.NumberTheory.EffectiveVojta.Jacobian.Gluing.Augmented B K H) → @MvPolynomial.{0, 0} (@OAI.NumberTheory.EffectiveVojta.Jacobian.Gluing.Augmented.Axis B K H a) Int Int.instCommSemiring :=
  fun (B K H : Real) (a : OAI.NumberTheory.EffectiveVojta.Jacobian.Gluing.Augmented B K H) ↦ @OAI.NumberTheory.EffectiveVojta.Jacobian.Gluing.Augmented.code B K H a (ec48127_4474_1_156 B K H a)

omit g in
@[reducible] noncomputable def ec48127_4474_1_244 :
    (B K H : Real) → (a : OAI.NumberTheory.EffectiveVojta.Jacobian.Gluing.Augmented B K H) → Option.{0} (@Sigma.{0, 0} (@OAI.NumberTheory.EffectiveVojta.Jacobian.Gluing.Augmented.ι B K H a) fun (i : @OAI.NumberTheory.EffectiveVojta.Jacobian.Gluing.Augmented.ι B K H a) ↦ Fin (@OAI.NumberTheory.EffectiveVojta.Jacobian.Gluing.Augmented.len B K H a i)) :=
  fun (B K H : Real) (a : OAI.NumberTheory.EffectiveVojta.Jacobian.Gluing.Augmented B K H) ↦ @Option.none.{0} (@Sigma.{0, 0} (@OAI.NumberTheory.EffectiveVojta.Jacobian.Gluing.Augmented.ι B K H a) fun (i : @OAI.NumberTheory.EffectiveVojta.Jacobian.Gluing.Augmented.ι B K H a) ↦ Fin (@OAI.NumberTheory.EffectiveVojta.Jacobian.Gluing.Augmented.len B K H a i))

omit g in
@[reducible] noncomputable def ec48127_4474_1_248 :
    (B K H : Real) → OAI.NumberTheory.EffectiveVojta.Jacobian.Gluing.Augmented B K H → Real :=
  fun (B K H : Real) (a : OAI.NumberTheory.EffectiveVojta.Jacobian.Gluing.Augmented B K H) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.add (ec48127_4474_1_207 B K H a) ec48127_4474_1_59

omit g in
@[reducible] noncomputable def ec48127_4474_1_257 :
    (B K H : Real) → OAI.NumberTheory.EffectiveVojta.Jacobian.Gluing.Augmented B K H → Real → Real :=
  fun (B K H : Real) (a : OAI.NumberTheory.EffectiveVojta.Jacobian.Gluing.Augmented B K H) ↦ ec48127_4474_1_79 (ec48127_4474_1_216 B K H a)

omit g in
@[reducible] noncomputable def ec48127_4474_1_264 :
    (B K H : Real) → OAI.NumberTheory.EffectiveVojta.Jacobian.Gluing.Augmented B K H → Real → Real :=
  fun (B K H : Real) (a : OAI.NumberTheory.EffectiveVojta.Jacobian.Gluing.Augmented B K H) ↦ ec48127_4474_1_137 (ec48127_4474_1_216 B K H a)

omit g in
@[reducible] noncomputable def ec48127_4474_1_272 :
    (B K H : Real) → OAI.NumberTheory.EffectiveVojta.Jacobian.Gluing.Augmented B K H → Nat :=
  fun (B K H : Real) (a : OAI.NumberTheory.EffectiveVojta.Jacobian.Gluing.Augmented B K H) ↦ ec48127_4474_1_103 B K H a (ec48127_4474_1_232 B K H a)

omit g in
@[reducible] noncomputable def ec48127_4474_1_273 :
    (B K H : Real) → OAI.NumberTheory.EffectiveVojta.Jacobian.Gluing.Augmented B K H → Real :=
  fun (B K H : Real) (a : OAI.NumberTheory.EffectiveVojta.Jacobian.Gluing.Augmented B K H) ↦ ec48127_4474_1_88 K (@OAI.NumberTheory.EffectiveVojta.Jacobian.Gluing.Augmented.size B K H a (ec48127_4474_1_156 B K H a))

omit g in
@[reducible] noncomputable def ec48127_4474_1_279 :
    (B K H : Real) → OAI.NumberTheory.EffectiveVojta.Jacobian.Gluing.Augmented B K H → Real :=
  fun (B K H : Real) (a : OAI.NumberTheory.EffectiveVojta.Jacobian.Gluing.Augmented B K H) ↦ ec48127_4474_1_79 (ec48127_4474_1_207 B K H a) ec48127_4474_1_59

omit g in
@[reducible] noncomputable def ec48127_4474_1_280 :
    (B K H : Real) → OAI.NumberTheory.EffectiveVojta.Jacobian.Gluing.Augmented B K H → Real :=
  fun (B K H : Real) (a : OAI.NumberTheory.EffectiveVojta.Jacobian.Gluing.Augmented B K H) ↦ ec48127_4474_1_16 (ec48127_4474_1_272 B K H a)

omit g in
@[reducible] noncomputable def ec48127_4474_1_291 :
    (B K H : Real) → OAI.NumberTheory.EffectiveVojta.Jacobian.Gluing.Augmented B K H → Real :=
  fun (B K H : Real) (a : OAI.NumberTheory.EffectiveVojta.Jacobian.Gluing.Augmented B K H) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.true (ec48127_4474_1_279 B K H a)

omit g in
@[reducible] noncomputable def ec48127_4474_1_295 :
    (B K H : Real) → OAI.NumberTheory.EffectiveVojta.Jacobian.Gluing.Augmented B K H → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 21917696) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 21917696) ec48127_4474_1_19) :=
  fun (B K H : Real) (a : OAI.NumberTheory.EffectiveVojta.Jacobian.Gluing.Augmented B K H) ↦ @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 21917696) ec48127_4474_1_19 (ec48127_4474_1_207 B K H a) ec48127_4474_1_183

omit g in
@[reducible] noncomputable def ec48127_4474_1_308 :
    OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 17512) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 17512) ec48127_4474_1_46) :=
  @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 17512) ec48127_4474_1_46 ec48127_4474_1_27 ec48127_4474_1_251

omit g in
@[reducible] noncomputable def ec48127_4474_1_310 :
    OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 11572) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 11572) ec48127_4474_1_45) :=
  @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 11572) ec48127_4474_1_45 ec48127_4474_1_29 ec48127_4474_1_253

omit g in
@[reducible] noncomputable def ec48127_4474_1_324 :
    (B K H : Real) → OAI.NumberTheory.EffectiveVojta.Jacobian.Gluing.Augmented B K H → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env :=
  fun (B K H : Real) (a : OAI.NumberTheory.EffectiveVojta.Jacobian.Gluing.Augmented B K H) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 21917696) ec48127_4474_1_53 (ec48127_4474_1_295 B K H a)

omit g in
@[reducible] noncomputable def ec48127_4474_1_326 :
    Real → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 26524) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 26524) ec48127_4474_1_22) :=
  fun (B : Real) ↦ @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 26524) ec48127_4474_1_22 (ec48127_4474_1_250 B) ec48127_4474_1_152

omit g in
@[reducible] noncomputable def ec48127_4474_1_332 :
    (B K H : Real) → OAI.NumberTheory.EffectiveVojta.Jacobian.Gluing.Augmented B K H → Real :=
  fun (B K H : Real) (a : OAI.NumberTheory.EffectiveVojta.Jacobian.Gluing.Augmented B K H) ↦ ec48127_4474_1_79 (ec48127_4474_1_273 B K H a) ec48127_4474_1_59

omit g in
@[reducible] noncomputable def ec48127_4474_1_333 :
    OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 47824) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 47824) ec48127_4474_1_10) :=
  @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 47824) ec48127_4474_1_10 ec48127_4474_1_258 ec48127_4474_1_155

omit g in
@[reducible] noncomputable def ec48127_4474_1_336 :
    OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 5776) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 5776) ec48127_4474_1_2) :=
  @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 5776) ec48127_4474_1_2 ec48127_4474_1_258 ec48127_4474_1_179

omit g in
@[reducible] noncomputable def ec48127_4474_1_338 :
    (B K H : Real) → OAI.NumberTheory.EffectiveVojta.Jacobian.Gluing.Augmented B K H → Real :=
  fun (B K H : Real) (a : OAI.NumberTheory.EffectiveVojta.Jacobian.Gluing.Augmented B K H) ↦ ec48127_4474_1_79 (ec48127_4474_1_16 (ec48127_4474_1_34 B K H a)) (ec48127_4474_1_273 B K H a)

omit g in
@[reducible] noncomputable def ec48127_4474_1_347 :
    OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 17512) ec48127_4474_1_73 ec48127_4474_1_308

omit g in
@[reducible] noncomputable def ec48127_4474_1_353 :
    (B K H : Real) → OAI.NumberTheory.EffectiveVojta.Jacobian.Gluing.Augmented B K H → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 21917704) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 21917704) ec48127_4474_1_1) :=
  fun (B K H : Real) (a : OAI.NumberTheory.EffectiveVojta.Jacobian.Gluing.Augmented B K H) ↦ @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 21917704) ec48127_4474_1_1 (ec48127_4474_1_279 B K H a) ec48127_4474_1_161

omit g in
@[reducible] noncomputable def ec48127_4474_1_354 :
    Real → Real → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 1687945472) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 1687945472) ec48127_4474_1_15) :=
  fun (B K : Real) ↦ @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 1687945472) ec48127_4474_1_15 (ec48127_4474_1_278 B K) ec48127_4474_1_148

omit g in
@[reducible] noncomputable def ec48127_4474_1_355 :
    (B K H : Real) → OAI.NumberTheory.EffectiveVojta.Jacobian.Gluing.Augmented B K H → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 16) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 16) ec48127_4474_1_9) :=
  fun (B K H : Real) (a : OAI.NumberTheory.EffectiveVojta.Jacobian.Gluing.Augmented B K H) ↦ @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 16) ec48127_4474_1_9 (ec48127_4474_1_279 B K H a) ec48127_4474_1_165

omit g in
@[reducible] noncomputable def ec48127_4474_1_360 :
    OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 11572) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 11572) ec48127_4474_1_67) :=
  @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 11572) ec48127_4474_1_67 ec48127_4474_1_25 ec48127_4474_1_310

omit g in
@[reducible] noncomputable def ec48127_4474_1_361 :
    Real → Real → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 26268) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 26268) ec48127_4474_1_23) :=
  fun (B K : Real) ↦ @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 26268) ec48127_4474_1_23 (ec48127_4474_1_289 B K) ec48127_4474_1_173

omit g in
@[reducible] noncomputable def ec48127_4474_1_363 :
    (B K H : Real) → OAI.NumberTheory.EffectiveVojta.Jacobian.Gluing.Augmented B K H → Real :=
  fun (B K H : Real) (a : OAI.NumberTheory.EffectiveVojta.Jacobian.Gluing.Augmented B K H) ↦ ec48127_4474_1_138 (ec48127_4474_1_83 (ec48127_4474_1_34 B K H a) (ec48127_4474_1_272 B K H a))

omit g in
@[reducible] noncomputable def ec48127_4474_1_365 :
    Real → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 26524) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 26524) ec48127_4474_1_52) :=
  fun (B : Real) ↦ @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 26524) ec48127_4474_1_52 (ec48127_4474_1_6 B) (ec48127_4474_1_326 B)

omit g in
@[reducible] noncomputable def ec48127_4474_1_370 :
    OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 5776) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 5776) ec48127_4474_1_51) :=
  @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 5776) ec48127_4474_1_51 ec48127_4474_1_27 ec48127_4474_1_336

omit g in
@[reducible] noncomputable def ec48127_4474_1_378 :
    OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 40000000004) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 40000000004) ec48127_4474_1_5) :=
  @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 40000000004) ec48127_4474_1_5 ec48127_4474_1_330 ec48127_4474_1_180

omit g in
@[reducible] noncomputable def ec48127_4474_1_381 :
    OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 9012) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 9012) ec48127_4474_1_0) :=
  @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 9012) ec48127_4474_1_0 ec48127_4474_1_337 ec48127_4474_1_172

omit g in
@[reducible] noncomputable def ec48127_4474_1_388 :
    Real → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env :=
  fun (B : Real) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 26524) ec48127_4474_1_68 (ec48127_4474_1_365 B)

omit g in
@[reducible] noncomputable def ec48127_4474_1_390 :
    OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 11572) ec48127_4474_1_136 ec48127_4474_1_360

omit g in
@[reducible] noncomputable def ec48127_4474_1_407 :
    OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 5776) ec48127_4474_1_69 ec48127_4474_1_370

omit g in
@[reducible] noncomputable def ec48127_4474_1_412 :
    (B K H : Real) → OAI.NumberTheory.EffectiveVojta.Jacobian.Gluing.Augmented B K H → Real :=
  fun (B K H : Real) (a : OAI.NumberTheory.EffectiveVojta.Jacobian.Gluing.Augmented B K H) ↦ ec48127_4474_1_257 B K H a (ec48127_4474_1_332 B K H a)

omit g in
@[reducible] noncomputable def ec48127_4474_1_419 :
    OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 40000000004) ec48127_4474_1_48 ec48127_4474_1_378

omit g in
@[reducible] noncomputable def ec48127_4474_1_422 :
    (B K H : Real) → OAI.NumberTheory.EffectiveVojta.Jacobian.Gluing.Augmented B K H → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 16) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 16) ec48127_4474_1_44) :=
  fun (B K H : Real) (a : OAI.NumberTheory.EffectiveVojta.Jacobian.Gluing.Augmented B K H) ↦ @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 16) ec48127_4474_1_44 (ec48127_4474_1_207 B K H a) (ec48127_4474_1_355 B K H a)

omit g in
@[reducible] noncomputable def ec48127_4474_1_423 :
    (B K H : Real) → OAI.NumberTheory.EffectiveVojta.Jacobian.Gluing.Augmented B K H → Real :=
  fun (B K H : Real) (a : OAI.NumberTheory.EffectiveVojta.Jacobian.Gluing.Augmented B K H) ↦ ec48127_4474_1_137 (ec48127_4474_1_264 B K H a (ec48127_4474_1_273 B K H a)) ec48127_4474_1_59

omit g in
@[reducible] noncomputable def ec48127_4474_1_424 :
    (B K H : Real) → OAI.NumberTheory.EffectiveVojta.Jacobian.Gluing.Augmented B K H → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 21917704) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 21917704) ec48127_4474_1_47) :=
  fun (B K H : Real) (a : OAI.NumberTheory.EffectiveVojta.Jacobian.Gluing.Augmented B K H) ↦ @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 21917704) ec48127_4474_1_47 (ec48127_4474_1_207 B K H a) (ec48127_4474_1_353 B K H a)

omit g in
@[reducible] noncomputable def ec48127_4474_1_425 :
    (B K H : Real) → OAI.NumberTheory.EffectiveVojta.Jacobian.Gluing.Augmented B K H → Real :=
  fun (B K H : Real) (a : OAI.NumberTheory.EffectiveVojta.Jacobian.Gluing.Augmented B K H) ↦ ec48127_4474_1_264 B K H a (ec48127_4474_1_137 (ec48127_4474_1_273 B K H a) ec48127_4474_1_59)

omit g in
@[reducible] noncomputable def ec48127_4474_1_426 :
    (B K H : Real) → OAI.NumberTheory.EffectiveVojta.Jacobian.Gluing.Augmented B K H → Real :=
  fun (B K H : Real) (a : OAI.NumberTheory.EffectiveVojta.Jacobian.Gluing.Augmented B K H) ↦ ec48127_4474_1_28 (@instHAdd.{0} Real (@AddSemigroup.toAdd.{0} Real (@AddMonoid.toAddSemigroup.{0} Real (@AddMonoidWithOne.toAddMonoid.{0} Real ec48127_4474_1_42)))) (ec48127_4474_1_216 B K H a) (ec48127_4474_1_138 (ec48127_4474_1_272 B K H a))

omit g in
@[reducible] noncomputable def ec48127_4474_1_427 :
    Real → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 9012) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 9012) ec48127_4474_1_30) :=
  fun (B : Real) ↦ ec48127_4474_1_66 (ec48127_4474_1_6 B) ec48127_4474_1_381

omit g in
@[reducible] noncomputable def ec48127_4474_1_429 :
    OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 9012) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 9012) ec48127_4474_1_30) :=
  ec48127_4474_1_66 ec48127_4474_1_26 ec48127_4474_1_381

omit g in
@[reducible] noncomputable def ec48127_4474_1_436 :
    (B K H : Real) → OAI.NumberTheory.EffectiveVojta.Jacobian.Gluing.Augmented B K H → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env :=
  fun (B K H : Real) (a : OAI.NumberTheory.EffectiveVojta.Jacobian.Gluing.Augmented B K H) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 16) ec48127_4474_1_82 (ec48127_4474_1_422 B K H a)

omit g in
@[reducible] noncomputable def ec48127_4474_1_437 :
    Real → Real → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 26268) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 26268) ec48127_4474_1_31) :=
  fun (B K : Real) ↦ @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 26268) ec48127_4474_1_31 (ec48127_4474_1_250 B) (ec48127_4474_1_361 B K)

omit g in
@[reducible] noncomputable def ec48127_4474_1_439 :
    (B K H : Real) → OAI.NumberTheory.EffectiveVojta.Jacobian.Gluing.Augmented B K H → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env :=
  fun (B K H : Real) (a : OAI.NumberTheory.EffectiveVojta.Jacobian.Gluing.Augmented B K H) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 21917704) ec48127_4474_1_70 (ec48127_4474_1_424 B K H a)

omit g in
@[reducible] noncomputable def ec48127_4474_1_443 :
    Real → Real → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 47824) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 47824) ec48127_4474_1_36) :=
  fun (B K : Real) ↦ @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 47824) ec48127_4474_1_36 (ec48127_4474_1_289 B K) ec48127_4474_1_333

omit g in
@[reducible] noncomputable def ec48127_4474_1_447 :
    Real → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env :=
  fun (B : Real) ↦ ec48127_4474_1_115 (ec48127_4474_1_427 B)

omit g in
@[reducible] noncomputable def ec48127_4474_1_454 :
    OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env :=
  ec48127_4474_1_115 ec48127_4474_1_429

omit g in
@[reducible] noncomputable def ec48127_4474_1_460 :
    Real → Real → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 1687945472) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 1687945472) ec48127_4474_1_33) :=
  fun (B K : Real) ↦ @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 1687945472) ec48127_4474_1_33 (ec48127_4474_1_289 B K) (ec48127_4474_1_354 B K)

omit g in
@[reducible] noncomputable def ec48127_4474_1_464 :
    Real → Real → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 26268) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 26268) ec48127_4474_1_75) :=
  fun (B K : Real) ↦ @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 26268) ec48127_4474_1_75 (ec48127_4474_1_8 K) (ec48127_4474_1_437 B K)

omit g in
@[reducible] noncomputable def ec48127_4474_1_473 :
    Real → Real → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env :=
  fun (B K : Real) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 1687945472) ec48127_4474_1_76 (ec48127_4474_1_460 B K)

omit g in
@[reducible] noncomputable def ec48127_4474_1_487 :
    Real → Real → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env :=
  fun (B K : Real) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 26268) ec48127_4474_1_121 (ec48127_4474_1_464 B K)

omit g in
@[reducible] noncomputable def ec48127_4474_1_499 :
    Real → Real → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 47824) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 47824) ec48127_4474_1_81) :=
  fun (B K : Real) ↦ @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 47824) ec48127_4474_1_81 (ec48127_4474_1_250 B) (ec48127_4474_1_443 B K)

omit g in
@[reducible] noncomputable def ec48127_4474_1_507 :
    Real → Real → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 47824) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 47824) ec48127_4474_1_126) :=
  fun (B K : Real) ↦ @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 47824) ec48127_4474_1_126 (ec48127_4474_1_8 K) (ec48127_4474_1_499 B K)

omit g in
@[reducible] noncomputable def ec48127_4474_1_512 :
    Real → Real → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 47824) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 47824) ec48127_4474_1_149) :=
  fun (B K : Real) ↦ @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 47824) ec48127_4474_1_149 (ec48127_4474_1_6 B) (ec48127_4474_1_507 B K)

omit g in
@[reducible] noncomputable def ec48127_4474_1_519 :
    (B K H : Real) → OAI.NumberTheory.EffectiveVojta.Jacobian.Gluing.Augmented B K H → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 47824) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 47824) ec48127_4474_1_193) :=
  fun (B K H : Real) (a : OAI.NumberTheory.EffectiveVojta.Jacobian.Gluing.Augmented B K H) ↦ @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 47824) ec48127_4474_1_193 (ec48127_4474_1_224 B K H a) (ec48127_4474_1_512 B K)

omit g in
@[reducible] noncomputable def ec48127_4474_1_524 :
    (B K H : Real) → OAI.NumberTheory.EffectiveVojta.Jacobian.Gluing.Augmented B K H → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 47824) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 47824) ec48127_4474_1_227) :=
  fun (B K H : Real) (a : OAI.NumberTheory.EffectiveVojta.Jacobian.Gluing.Augmented B K H) ↦ @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 47824) ec48127_4474_1_227 (ec48127_4474_1_80 B K H a) (ec48127_4474_1_519 B K H a)

omit g in
@[reducible] noncomputable def ec48127_4474_1_536 :
    (B K H : Real) → (a : OAI.NumberTheory.EffectiveVojta.Jacobian.Gluing.Augmented B K H) → @MvPolynomial.{0, 0} (Option.{0} (@Sigma.{0, 0} (@OAI.NumberTheory.EffectiveVojta.Jacobian.Gluing.Augmented.ι B K H a) fun (i : @OAI.NumberTheory.EffectiveVojta.Jacobian.Gluing.Augmented.ι B K H a) ↦ Fin (@OAI.NumberTheory.EffectiveVojta.Jacobian.Gluing.Augmented.len B K H a i))) Int Int.instCommSemiring :=
  fun (B K H : Real) (a : OAI.NumberTheory.EffectiveVojta.Jacobian.Gluing.Augmented B K H) ↦ @HPow.hPow.{0, 0, 0} (@MvPolynomial.{0, 0} (Option.{0} (@Sigma.{0, 0} (@OAI.NumberTheory.EffectiveVojta.Jacobian.Gluing.Augmented.ι B K H a) fun (i : @OAI.NumberTheory.EffectiveVojta.Jacobian.Gluing.Augmented.ι B K H a) ↦ Fin (@OAI.NumberTheory.EffectiveVojta.Jacobian.Gluing.Augmented.len B K H a i))) Int Int.instCommSemiring) Nat (@MvPolynomial.{0, 0} (Option.{0} (@Sigma.{0, 0} (@OAI.NumberTheory.EffectiveVojta.Jacobian.Gluing.Augmented.ι B K H a) fun (i : @OAI.NumberTheory.EffectiveVojta.Jacobian.Gluing.Augmented.ι B K H a) ↦ Fin (@OAI.NumberTheory.EffectiveVojta.Jacobian.Gluing.Augmented.len B K H a i))) Int Int.instCommSemiring) (@instHPow.{0, 0} (@MvPolynomial.{0, 0} (Option.{0} (@Sigma.{0, 0} (@OAI.NumberTheory.EffectiveVojta.Jacobian.Gluing.Augmented.ι B K H a) fun (i : @OAI.NumberTheory.EffectiveVojta.Jacobian.Gluing.Augmented.ι B K H a) ↦ Fin (@OAI.NumberTheory.EffectiveVojta.Jacobian.Gluing.Augmented.len B K H a i))) Int Int.instCommSemiring) Nat (@NPow.toPow.{0} (@MvPolynomial.{0, 0} (Option.{0} (@Sigma.{0, 0} (@OAI.NumberTheory.EffectiveVojta.Jacobian.Gluing.Augmented.ι B K H a) fun (i : @OAI.NumberTheory.EffectiveVojta.Jacobian.Gluing.Augmented.ι B K H a) ↦ Fin (@OAI.NumberTheory.EffectiveVojta.Jacobian.Gluing.Augmented.len B K H a i))) Int Int.instCommSemiring) (@Monoid.toNPow.{0} (@MvPolynomial.{0, 0} (Option.{0} (@Sigma.{0, 0} (@OAI.NumberTheory.EffectiveVojta.Jacobian.Gluing.Augmented.ι B K H a) fun (i : @OAI.NumberTheory.EffectiveVojta.Jacobian.Gluing.Augmented.ι B K H a) ↦ Fin (@OAI.NumberTheory.EffectiveVojta.Jacobian.Gluing.Augmented.len B K H a i))) Int Int.instCommSemiring) (@Semiring.toMonoid.{0} (@MvPolynomial.{0, 0} (Option.{0} (@Sigma.{0, 0} (@OAI.NumberTheory.EffectiveVojta.Jacobian.Gluing.Augmented.ι B K H a) fun (i : @OAI.NumberTheory.EffectiveVojta.Jacobian.Gluing.Augmented.ι B K H a) ↦ Fin (@OAI.NumberTheory.EffectiveVojta.Jacobian.Gluing.Augmented.len B K H a i))) Int Int.instCommSemiring) (@AddMonoidAlgebra.semiring.{0, 0} Int (@Finsupp.{0, 0} (Option.{0} (@Sigma.{0, 0} (@OAI.NumberTheory.EffectiveVojta.Jacobian.Gluing.Augmented.ι B K H a) fun (i : @OAI.NumberTheory.EffectiveVojta.Jacobian.Gluing.Augmented.ι B K H a) ↦ Fin (@OAI.NumberTheory.EffectiveVojta.Jacobian.Gluing.Augmented.len B K H a i))) Nat ec48127_4474_1_13) ec48127_4474_1_21 (@Finsupp.instAddMonoid.{0, 0} (Option.{0} (@Sigma.{0, 0} (@OAI.NumberTheory.EffectiveVojta.Jacobian.Gluing.Augmented.ι B K H a) fun (i : @OAI.NumberTheory.EffectiveVojta.Jacobian.Gluing.Augmented.ι B K H a) ↦ Fin (@OAI.NumberTheory.EffectiveVojta.Jacobian.Gluing.Augmented.len B K H a i))) Nat Nat.instAddMonoid)))))) (@MvPolynomial.X.{0, 0} Int (Option.{0} (@Sigma.{0, 0} (@OAI.NumberTheory.EffectiveVojta.Jacobian.Gluing.Augmented.ι B K H a) fun (i : @OAI.NumberTheory.EffectiveVojta.Jacobian.Gluing.Augmented.ι B K H a) ↦ Fin (@OAI.NumberTheory.EffectiveVojta.Jacobian.Gluing.Augmented.len B K H a i))) Int.instCommSemiring (ec48127_4474_1_244 B K H a)) (ec48127_4474_1_34 B K H a)

omit g in
@[reducible] noncomputable def ec48127_4474_1_537 :
    (B K H : Real) → OAI.NumberTheory.EffectiveVojta.Jacobian.Gluing.Augmented B K H → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 47824) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 47824) ec48127_4474_1_239) :=
  fun (B K H : Real) (a : OAI.NumberTheory.EffectiveVojta.Jacobian.Gluing.Augmented B K H) ↦ @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 47824) ec48127_4474_1_239 ec48127_4474_1_337 (ec48127_4474_1_524 B K H a)

omit g in
@[reducible] noncomputable def ec48127_4474_1_544 :
    (B K H : Real) → OAI.NumberTheory.EffectiveVojta.Jacobian.Gluing.Augmented B K H → Nat :=
  fun (B K H : Real) (a : OAI.NumberTheory.EffectiveVojta.Jacobian.Gluing.Augmented B K H) ↦ ec48127_4474_1_83 (ec48127_4474_1_103 B K H a (ec48127_4474_1_536 B K H a)) (ec48127_4474_1_272 B K H a)

omit g in
@[reducible] noncomputable def ec48127_4474_1_545 :
    (B K H : Real) → OAI.NumberTheory.EffectiveVojta.Jacobian.Gluing.Augmented B K H → Real :=
  fun (B K H : Real) (a : OAI.NumberTheory.EffectiveVojta.Jacobian.Gluing.Augmented B K H) ↦ ec48127_4474_1_138 (ec48127_4474_1_544 B K H a)

omit g in
@[reducible] noncomputable def ec48127_4474_1_546 :
    (B K H : Real) → OAI.NumberTheory.EffectiveVojta.Jacobian.Gluing.Augmented B K H → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 47824) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 47824) ec48127_4474_1_247) :=
  fun (B K H : Real) (a : OAI.NumberTheory.EffectiveVojta.Jacobian.Gluing.Augmented B K H) ↦ @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 47824) ec48127_4474_1_247 (ec48127_4474_1_291 B K H a) (ec48127_4474_1_537 B K H a)

omit g in
@[reducible] noncomputable def ec48127_4474_1_551 :
    (B K H : Real) → OAI.NumberTheory.EffectiveVojta.Jacobian.Gluing.Augmented B K H → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 47824) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 47824) ec48127_4474_1_255) :=
  fun (B K H : Real) (a : OAI.NumberTheory.EffectiveVojta.Jacobian.Gluing.Augmented B K H) ↦ @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 47824) ec48127_4474_1_255 ec48127_4474_1_26 (ec48127_4474_1_546 B K H a)

omit g in
@[reducible] noncomputable def ec48127_4474_1_552 :
    (B K H : Real) → OAI.NumberTheory.EffectiveVojta.Jacobian.Gluing.Augmented B K H → Nat :=
  fun (B K H : Real) (a : OAI.NumberTheory.EffectiveVojta.Jacobian.Gluing.Augmented B K H) ↦ ec48127_4474_1_103 B K H a (@HMul.hMul.{0, 0, 0} (@MvPolynomial.{0, 0} (@OAI.NumberTheory.EffectiveVojta.Jacobian.Gluing.Augmented.Axis B K H a) Int Int.instCommSemiring) (@MvPolynomial.{0, 0} (@OAI.NumberTheory.EffectiveVojta.Jacobian.Gluing.Augmented.Axis B K H a) Int Int.instCommSemiring) (@MvPolynomial.{0, 0} (@OAI.NumberTheory.EffectiveVojta.Jacobian.Gluing.Augmented.Axis B K H a) Int Int.instCommSemiring) (@instHMul.{0} (@MvPolynomial.{0, 0} (@OAI.NumberTheory.EffectiveVojta.Jacobian.Gluing.Augmented.Axis B K H a) Int Int.instCommSemiring) (@AddMonoidAlgebra.instMul.{0, 0} Int (@Finsupp.{0, 0} (@OAI.NumberTheory.EffectiveVojta.Jacobian.Gluing.Augmented.Axis B K H a) Nat ec48127_4474_1_13) ec48127_4474_1_21 (@Finsupp.instAdd.{0, 0} (@OAI.NumberTheory.EffectiveVojta.Jacobian.Gluing.Augmented.Axis B K H a) Nat ec48127_4474_1_18))) (ec48127_4474_1_536 B K H a) (ec48127_4474_1_232 B K H a))

omit g in
@[reducible] noncomputable def ec48127_4474_1_553 :
    (B K H : Real) → OAI.NumberTheory.EffectiveVojta.Jacobian.Gluing.Augmented B K H → Real :=
  fun (B K H : Real) (a : OAI.NumberTheory.EffectiveVojta.Jacobian.Gluing.Augmented B K H) ↦ ec48127_4474_1_138 (ec48127_4474_1_552 B K H a)

omit g in
@[reducible] noncomputable def ec48127_4474_1_556 :
    (B K H : Real) → OAI.NumberTheory.EffectiveVojta.Jacobian.Gluing.Augmented B K H → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 47824) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 47824) ec48127_4474_1_262) :=
  fun (B K H : Real) (a : OAI.NumberTheory.EffectiveVojta.Jacobian.Gluing.Augmented B K H) ↦ @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 47824) ec48127_4474_1_262 ec48127_4474_1_29 (ec48127_4474_1_551 B K H a)

omit g in
@[reducible] noncomputable def ec48127_4474_1_557 :
    (B K H : Real) → (a : OAI.NumberTheory.EffectiveVojta.Jacobian.Gluing.Augmented B K H) → @MvPolynomial.{0, 0} (@OAI.NumberTheory.EffectiveVojta.Jacobian.Gluing.Augmented.Axis B K H a) Int Int.instCommSemiring :=
  fun (B K H : Real) (a : OAI.NumberTheory.EffectiveVojta.Jacobian.Gluing.Augmented B K H) ↦ @HMul.hMul.{0, 0, 0} (@MvPolynomial.{0, 0} (Option.{0} (@Sigma.{0, 0} (@OAI.NumberTheory.EffectiveVojta.Jacobian.Gluing.Augmented.ι B K H a) fun (i : @OAI.NumberTheory.EffectiveVojta.Jacobian.Gluing.Augmented.ι B K H a) ↦ Fin (@OAI.NumberTheory.EffectiveVojta.Jacobian.Gluing.Augmented.len B K H a i))) Int Int.instCommSemiring) (@MvPolynomial.{0, 0} (@OAI.NumberTheory.EffectiveVojta.Jacobian.Gluing.Augmented.Axis B K H a) Int Int.instCommSemiring) (@MvPolynomial.{0, 0} (@OAI.NumberTheory.EffectiveVojta.Jacobian.Gluing.Augmented.Axis B K H a) Int Int.instCommSemiring) (@instHMul.{0} (@MvPolynomial.{0, 0} (Option.{0} (@Sigma.{0, 0} (@OAI.NumberTheory.EffectiveVojta.Jacobian.Gluing.Augmented.ι B K H a) fun (i : @OAI.NumberTheory.EffectiveVojta.Jacobian.Gluing.Augmented.ι B K H a) ↦ Fin (@OAI.NumberTheory.EffectiveVojta.Jacobian.Gluing.Augmented.len B K H a i))) Int Int.instCommSemiring) (@AddMonoidAlgebra.instMul.{0, 0} Int (@Finsupp.{0, 0} (Option.{0} (@Sigma.{0, 0} (@OAI.NumberTheory.EffectiveVojta.Jacobian.Gluing.Augmented.ι B K H a) fun (i : @OAI.NumberTheory.EffectiveVojta.Jacobian.Gluing.Augmented.ι B K H a) ↦ Fin (@OAI.NumberTheory.EffectiveVojta.Jacobian.Gluing.Augmented.len B K H a i))) Nat ec48127_4474_1_13) ec48127_4474_1_21 (@Finsupp.instAdd.{0, 0} (Option.{0} (@Sigma.{0, 0} (@OAI.NumberTheory.EffectiveVojta.Jacobian.Gluing.Augmented.ι B K H a) fun (i : @OAI.NumberTheory.EffectiveVojta.Jacobian.Gluing.Augmented.ι B K H a) ↦ Fin (@OAI.NumberTheory.EffectiveVojta.Jacobian.Gluing.Augmented.len B K H a i))) Nat ec48127_4474_1_18))) (ec48127_4474_1_536 B K H a) (ec48127_4474_1_232 B K H a)

omit g in
@[reducible] noncomputable def ec48127_4474_1_560 :
    (B K H : Real) → OAI.NumberTheory.EffectiveVojta.Jacobian.Gluing.Augmented B K H → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 47824) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 47824) ec48127_4474_1_276) :=
  fun (B K H : Real) (a : OAI.NumberTheory.EffectiveVojta.Jacobian.Gluing.Augmented B K H) ↦ @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 47824) ec48127_4474_1_276 ec48127_4474_1_25 (ec48127_4474_1_556 B K H a)

omit g in
@[reducible] noncomputable def ec48127_4474_1_562 :
    (B K H : Real) → OAI.NumberTheory.EffectiveVojta.Jacobian.Gluing.Augmented B K H → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 47824) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 47824) ec48127_4474_1_283) :=
  fun (B K H : Real) (a : OAI.NumberTheory.EffectiveVojta.Jacobian.Gluing.Augmented B K H) ↦ @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 47824) ec48127_4474_1_283 ec48127_4474_1_27 (ec48127_4474_1_560 B K H a)

omit g in
@[reducible] noncomputable def ec48127_4474_1_567 :
    (B K H : Real) → OAI.NumberTheory.EffectiveVojta.Jacobian.Gluing.Augmented B K H → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env :=
  fun (B K H : Real) (a : OAI.NumberTheory.EffectiveVojta.Jacobian.Gluing.Augmented B K H) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 47824) ec48127_4474_1_293 (ec48127_4474_1_562 B K H a)

omit g in
@[reducible] noncomputable def ec48127_4474_1_675 :
    (B K H : Real) → OAI.NumberTheory.EffectiveVojta.Jacobian.Gluing.Augmented B K H → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 21917704) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 21917704) ec48127_4474_1_1) :=
  fun (B K H : Real) (a : OAI.NumberTheory.EffectiveVojta.Jacobian.Gluing.Augmented B K H) ↦ ec48127_4474_1_353 B K H a

omit g in
@[reducible] noncomputable def ec48127_4474_1_676 :
    (B K H : Real) → OAI.NumberTheory.EffectiveVojta.Jacobian.Gluing.Augmented B K H → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 21917696) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 21917696) ec48127_4474_1_19) :=
  fun (B K H : Real) (a : OAI.NumberTheory.EffectiveVojta.Jacobian.Gluing.Augmented B K H) ↦ ec48127_4474_1_295 B K H a

omit g in
@[reducible] noncomputable def ec48127_4474_1_677 :
    (B K H : Real) → OAI.NumberTheory.EffectiveVojta.Jacobian.Gluing.Augmented B K H → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env :=
  fun (B K H : Real) (a : OAI.NumberTheory.EffectiveVojta.Jacobian.Gluing.Augmented B K H) ↦ ec48127_4474_1_439 B K H a

omit g in
@[reducible] noncomputable def ec48127_4474_1_678 :
    (B K H : Real) → OAI.NumberTheory.EffectiveVojta.Jacobian.Gluing.Augmented B K H → Real :=
  fun (B K H : Real) (a : OAI.NumberTheory.EffectiveVojta.Jacobian.Gluing.Augmented B K H) ↦ ec48127_4474_1_207 B K H a

omit g in
@[reducible] noncomputable def ec48127_4474_1_686 :
    (B K H : Real) → OAI.NumberTheory.EffectiveVojta.Jacobian.Gluing.Augmented B K H → Real :=
  fun (B K H : Real) (a : OAI.NumberTheory.EffectiveVojta.Jacobian.Gluing.Augmented B K H) ↦ ec48127_4474_1_279 B K H a

omit g in
@[reducible] noncomputable def ec48127_4474_1_689 :
    (B K H : Real) → OAI.NumberTheory.EffectiveVojta.Jacobian.Gluing.Augmented B K H → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env :=
  fun (B K H : Real) (a : OAI.NumberTheory.EffectiveVojta.Jacobian.Gluing.Augmented B K H) ↦ ec48127_4474_1_324 B K H a

omit g in
@[reducible] noncomputable def ec48127_4474_1_692 :
    (B K H : Real) → OAI.NumberTheory.EffectiveVojta.Jacobian.Gluing.Augmented B K H → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env :=
  fun (B K H : Real) (a : OAI.NumberTheory.EffectiveVojta.Jacobian.Gluing.Augmented B K H) ↦ ec48127_4474_1_436 B K H a

omit g in
@[reducible] noncomputable def ec48127_4474_1_693 :
    (B K H : Real) → OAI.NumberTheory.EffectiveVojta.Jacobian.Gluing.Augmented B K H → Real :=
  fun (B K H : Real) (a : OAI.NumberTheory.EffectiveVojta.Jacobian.Gluing.Augmented B K H) ↦ ec48127_4474_1_43 B K H a

omit g in
@[reducible] noncomputable def ec48127_4474_1_694 :
    (B K H : Real) → OAI.NumberTheory.EffectiveVojta.Jacobian.Gluing.Augmented B K H → Real :=
  fun (B K H : Real) (a : OAI.NumberTheory.EffectiveVojta.Jacobian.Gluing.Augmented B K H) ↦ ec48127_4474_1_248 B K H a

omit g in
@[reducible] noncomputable def ec48127_4810_1_0 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 16) (nat_lit 1)

omit g in
@[reducible] noncomputable def ec48127_4810_1_4 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 2621440000262148) (nat_lit 1)

omit g in
@[reducible] noncomputable def ec48127_4810_1_5 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 40000000004) (nat_lit 1)

omit g in
@[reducible] noncomputable def ec48127_4810_1_6 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 11258999050411566608416768) (nat_lit 1)

omit g in
@[reducible] noncomputable def ec48127_4810_1_10 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 259614842926739536780266446431846400) (nat_lit 1)

omit g in
@[reducible] noncomputable def ec48127_4810_1_12 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 11258999050411566608416776) (nat_lit 1)

omit g in
@[reducible] noncomputable def ec48127_4810_1_14 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 680) (nat_lit 1)

omit g in
@[reducible] noncomputable def ec48127_4810_1_15 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 11258999050411566612873220) (nat_lit 1)

omit g in
@[reducible] noncomputable def ec48127_4810_1_16 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 400000002640) (nat_lit 1)

omit g in
@[reducible] noncomputable def ec48127_4810_1_19 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 171798691565122355204) (nat_lit 1)

omit g in
@[reducible] noncomputable def ec48127_4810_1_32 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 400000002640) ec48127_4810_1_16

omit g in
@[reducible] noncomputable def ec48127_4810_1_33 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 2621440000262148) ec48127_4810_1_4

omit g in
@[reducible] noncomputable def ec48127_4810_1_34 :
    (B K H : Real) → OAI.NumberTheory.EffectiveVojta.Jacobian.Gluing.Augmented B K H → Nat :=
  fun (B K H : Real) (a : OAI.NumberTheory.EffectiveVojta.Jacobian.Gluing.Augmented B K H) ↦ @OAI.NumberTheory.EffectiveVojta.Jacobian.Gluing.Augmented.L B K H a

omit g in
@[reducible] noncomputable def ec48127_4810_1_36 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 16) ec48127_4810_1_0

omit g in
@[reducible] noncomputable def ec48127_4810_1_37 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 680) ec48127_4810_1_14

omit g in
@[reducible] noncomputable def ec48127_4810_1_39 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 171798691565122355204) ec48127_4810_1_19

omit g in
@[reducible] noncomputable def ec48127_4810_1_41 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 11258999050411566608416768) ec48127_4810_1_6

omit g in
@[reducible] noncomputable def ec48127_4810_1_43 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 40000000004) ec48127_4810_1_5

omit g in
@[reducible] noncomputable def ec48127_4810_1_45 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 11258999050411566608416776) ec48127_4810_1_12

omit g in
@[reducible] noncomputable def ec48127_4810_1_46 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 11258999050411566612873220) ec48127_4810_1_15

omit g in
@[reducible] noncomputable def ec48127_4810_1_47 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 259614842926739536780266446431846400) ec48127_4810_1_10

omit g in
@[reducible] noncomputable def ec48127_4810_1_58 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 400000002640) ec48127_4810_1_32

omit g in
@[reducible] noncomputable def ec48127_4810_1_61 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 2621440000262148) ec48127_4810_1_33

omit g in
@[reducible] noncomputable def ec48127_4810_1_64 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 16) ec48127_4810_1_36

omit g in
@[reducible] noncomputable def ec48127_4810_1_68 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 259614842926739536780266446431846400) ec48127_4810_1_47

omit g in
@[reducible] noncomputable def ec48127_4810_1_70 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 11258999050411566612873220) ec48127_4810_1_46

omit g in
@[reducible] noncomputable def ec48127_4810_1_72 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 171798691565122355204) ec48127_4810_1_39

omit g in
@[reducible] noncomputable def ec48127_4810_1_73 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 11258999050411566608416776) ec48127_4810_1_45

omit g in
@[reducible] noncomputable def ec48127_4810_1_97 :
    (B K H : Real) → (a : OAI.NumberTheory.EffectiveVojta.Jacobian.Gluing.Augmented B K H) → Norm.{0} (@MvPolynomial.{0, 0} (@OAI.NumberTheory.EffectiveVojta.Jacobian.Gluing.Augmented.Axis B K H a) Int Int.instCommSemiring) → @MvPolynomial.{0, 0} (@OAI.NumberTheory.EffectiveVojta.Jacobian.Gluing.Augmented.Axis B K H a) Int Int.instCommSemiring → Real :=
  fun (B K H : Real) (a : OAI.NumberTheory.EffectiveVojta.Jacobian.Gluing.Augmented B K H) ↦ @Norm.norm.{0} (@MvPolynomial.{0, 0} (@OAI.NumberTheory.EffectiveVojta.Jacobian.Gluing.Augmented.Axis B K H a) Int Int.instCommSemiring)

omit g in
@[reducible] noncomputable def ec48127_4810_1_102 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 400000002640) ec48127_4810_1_58

omit g in
@[reducible] noncomputable def ec48127_4810_1_117 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 259614842926739536780266446431846400) ec48127_4810_1_68

omit g in
@[reducible] noncomputable def ec48127_4810_1_119 :
    (B K H : Real) → (a : OAI.NumberTheory.EffectiveVojta.Jacobian.Gluing.Augmented B K H) → SeminormedCommRing.{0} (@MvPolynomial.{0, 0} (@OAI.NumberTheory.EffectiveVojta.Jacobian.Gluing.Augmented.Axis B K H a) Int (@CommRing.toCommSemiring.{0} Int (@SeminormedCommRing.toCommRing.{0} Int ec48127_4810_1_1))) :=
  fun (B K H : Real) (a : OAI.NumberTheory.EffectiveVojta.Jacobian.Gluing.Augmented B K H) ↦ @OAI.NumberTheory.Transcendence.MvPolynomialNorm.instSeminormedCommRingMvPolynomial_solutions.{0, 0} (@OAI.NumberTheory.EffectiveVojta.Jacobian.Gluing.Augmented.Axis B K H a) Int ec48127_4810_1_1

omit g in
@[reducible] noncomputable def ec48127_4810_1_125 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 259614842926739536780266446431846400) ec48127_4810_1_117

omit g in
@[reducible] noncomputable def ec48127_4810_1_126 :
    OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 40000000004) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 40000000004) (nat_lit 1)) :=
  @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 40000000004) (nat_lit 1) ec48127_4810_1_53 (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.nil (nat_lit 40000000004))

omit g in
@[reducible] noncomputable def ec48127_4810_1_128 :
    OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 259614842926739536780266446431846400) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 259614842926739536780266446431846400) (nat_lit 1)) :=
  @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 259614842926739536780266446431846400) (nat_lit 1) ec48127_4810_1_53 (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.nil (nat_lit 259614842926739536780266446431846400))

omit g in
@[reducible] noncomputable def ec48127_4810_1_130 :
    OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 11258999050411566608416768) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 11258999050411566608416768) (nat_lit 1)) :=
  @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 11258999050411566608416768) (nat_lit 1) ec48127_4810_1_53 (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.nil (nat_lit 11258999050411566608416768))

omit g in
@[reducible] noncomputable def ec48127_4810_1_138 :
    OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 11258999050411566612873220) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 11258999050411566612873220) (nat_lit 1)) :=
  @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 11258999050411566612873220) (nat_lit 1) ec48127_4810_1_53 (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.nil (nat_lit 11258999050411566612873220))

omit g in
@[reducible] noncomputable def ec48127_4810_1_139 :
    OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 400000002640) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 400000002640) (nat_lit 1)) :=
  @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 400000002640) (nat_lit 1) ec48127_4810_1_53 (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.nil (nat_lit 400000002640))

omit g in
@[reducible] noncomputable def ec48127_4810_1_141 :
    OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 16) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 16) (nat_lit 1)) :=
  @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 16) (nat_lit 1) ec48127_4810_1_53 (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.nil (nat_lit 16))

omit g in
@[reducible] noncomputable def ec48127_4810_1_142 :
    OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 171798691565122355204) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 171798691565122355204) (nat_lit 1)) :=
  @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 171798691565122355204) (nat_lit 1) ec48127_4810_1_53 (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.nil (nat_lit 171798691565122355204))

omit g in
@[reducible] noncomputable def ec48127_4810_1_143 :
    OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 11258999050411566608416776) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 11258999050411566608416776) (nat_lit 1)) :=
  @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 11258999050411566608416776) (nat_lit 1) ec48127_4810_1_53 (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.nil (nat_lit 11258999050411566608416776))

omit g in
@[reducible] noncomputable def ec48127_4810_1_145 :
    OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 2621440000262148) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 2621440000262148) (nat_lit 1)) :=
  @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 2621440000262148) (nat_lit 1) ec48127_4810_1_53 (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.nil (nat_lit 2621440000262148))

omit g in
@[reducible] noncomputable def ec48127_4810_1_151 :
    (B K H : Real) → (a : OAI.NumberTheory.EffectiveVojta.Jacobian.Gluing.Augmented B K H) → Option.{0} (@OAI.NumberTheory.EffectiveVojta.Jacobian.Gluing.Augmented.ι B K H a) :=
  fun (B K H : Real) (a : OAI.NumberTheory.EffectiveVojta.Jacobian.Gluing.Augmented B K H) ↦ @Option.some.{0} (@OAI.NumberTheory.EffectiveVojta.Jacobian.Gluing.Augmented.ι B K H a) (@OAI.NumberTheory.EffectiveVojta.Jacobian.Gluing.Augmented.d B K H a)

omit g in
@[reducible] noncomputable def ec48127_4810_1_153 :
    OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 680) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 680) (nat_lit 1)) :=
  @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 680) (nat_lit 1) ec48127_4810_1_53 (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.nil (nat_lit 680))

omit g in
@[reducible] noncomputable def ec48127_4810_1_162 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 259614842926739536780266446431846400) ec48127_4810_1_125

omit g in
@[reducible] noncomputable def ec48127_4810_1_177 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 259614842926739536780266446431846400) ec48127_4810_1_162

omit g in
@[reducible] noncomputable def ec48127_4810_1_183 :
    (B K H : Real) → (a : OAI.NumberTheory.EffectiveVojta.Jacobian.Gluing.Augmented B K H) → @MvPolynomial.{0, 0} (@OAI.NumberTheory.EffectiveVojta.Jacobian.Gluing.Augmented.Axis B K H a) Int Int.instCommSemiring :=
  fun (B K H : Real) (a : OAI.NumberTheory.EffectiveVojta.Jacobian.Gluing.Augmented B K H) ↦ @OAI.NumberTheory.EffectiveVojta.Jacobian.Gluing.Augmented.code B K H a (ec48127_4810_1_151 B K H a)

omit g in
@[reducible] noncomputable def ec48127_4810_1_186 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 259614842926739536780266446431846400) ec48127_4810_1_177

omit g in
@[reducible] noncomputable def ec48127_4810_1_188 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 259614842926739536780266446431846400) ec48127_4810_1_186

omit g in
@[reducible] noncomputable def ec48127_4810_1_189 :
    (B K H : Real) → (a : OAI.NumberTheory.EffectiveVojta.Jacobian.Gluing.Augmented B K H) → Option.{0} (@Sigma.{0, 0} (@OAI.NumberTheory.EffectiveVojta.Jacobian.Gluing.Augmented.ι B K H a) fun (i : @OAI.NumberTheory.EffectiveVojta.Jacobian.Gluing.Augmented.ι B K H a) ↦ Fin (@OAI.NumberTheory.EffectiveVojta.Jacobian.Gluing.Augmented.len B K H a i)) :=
  fun (B K H : Real) (a : OAI.NumberTheory.EffectiveVojta.Jacobian.Gluing.Augmented B K H) ↦ @Option.none.{0} (@Sigma.{0, 0} (@OAI.NumberTheory.EffectiveVojta.Jacobian.Gluing.Augmented.ι B K H a) fun (i : @OAI.NumberTheory.EffectiveVojta.Jacobian.Gluing.Augmented.ι B K H a) ↦ Fin (@OAI.NumberTheory.EffectiveVojta.Jacobian.Gluing.Augmented.len B K H a i))

omit g in
@[reducible] noncomputable def ec48127_4810_1_190 :
    Real → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 171798691565122355204) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 171798691565122355204) ec48127_4810_1_19) :=
  fun (K : Real) ↦ @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 171798691565122355204) ec48127_4810_1_19 (ec48127_4810_1_9 K) ec48127_4810_1_142

omit g in
@[reducible] noncomputable def ec48127_4810_1_195 :
    (B K H : Real) → (a : OAI.NumberTheory.EffectiveVojta.Jacobian.Gluing.Augmented B K H) → SeminormedRing.{0} (@MvPolynomial.{0, 0} (@OAI.NumberTheory.EffectiveVojta.Jacobian.Gluing.Augmented.Axis B K H a) Int Int.instCommSemiring) :=
  fun (B K H : Real) (a : OAI.NumberTheory.EffectiveVojta.Jacobian.Gluing.Augmented B K H) ↦ @SeminormedCommRing.toSeminormedRing.{0} (@MvPolynomial.{0, 0} (@OAI.NumberTheory.EffectiveVojta.Jacobian.Gluing.Augmented.Axis B K H a) Int Int.instCommSemiring) (ec48127_4810_1_119 B K H a)

omit g in
@[reducible] noncomputable def ec48127_4810_1_197 :
    Real → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 400000002640) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 400000002640) ec48127_4810_1_16) :=
  fun (K : Real) ↦ @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 400000002640) ec48127_4810_1_16 (ec48127_4810_1_25 K) ec48127_4810_1_139

omit g in
@[reducible] noncomputable def ec48127_4810_1_199 :
    Real → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 2621440000262148) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 2621440000262148) ec48127_4810_1_4) :=
  fun (K : Real) ↦ @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 2621440000262148) ec48127_4810_1_4 (ec48127_4810_1_25 K) ec48127_4810_1_145

omit g in
@[reducible] noncomputable def ec48127_4810_1_200 :
    (B K H : Real) → (a : OAI.NumberTheory.EffectiveVojta.Jacobian.Gluing.Augmented B K H) → (inst : CommSemiring.{0} Int) → Option.{0} (@Sigma.{0, 0} (@OAI.NumberTheory.EffectiveVojta.Jacobian.Gluing.Augmented.ι B K H a) fun (i : @OAI.NumberTheory.EffectiveVojta.Jacobian.Gluing.Augmented.ι B K H a) ↦ Fin (@OAI.NumberTheory.EffectiveVojta.Jacobian.Gluing.Augmented.len B K H a i)) → @MvPolynomial.{0, 0} (Option.{0} (@Sigma.{0, 0} (@OAI.NumberTheory.EffectiveVojta.Jacobian.Gluing.Augmented.ι B K H a) fun (i : @OAI.NumberTheory.EffectiveVojta.Jacobian.Gluing.Augmented.ι B K H a) ↦ Fin (@OAI.NumberTheory.EffectiveVojta.Jacobian.Gluing.Augmented.len B K H a i))) Int inst :=
  fun (B K H : Real) (a : OAI.NumberTheory.EffectiveVojta.Jacobian.Gluing.Augmented B K H) ↦ @MvPolynomial.X.{0, 0} Int (Option.{0} (@Sigma.{0, 0} (@OAI.NumberTheory.EffectiveVojta.Jacobian.Gluing.Augmented.ι B K H a) fun (i : @OAI.NumberTheory.EffectiveVojta.Jacobian.Gluing.Augmented.ι B K H a) ↦ Fin (@OAI.NumberTheory.EffectiveVojta.Jacobian.Gluing.Augmented.len B K H a i)))

omit g in
@[reducible] noncomputable def ec48127_4810_1_201 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 259614842926739536780266446431846400) ec48127_4810_1_188

omit g in
@[reducible] noncomputable def ec48127_4810_1_211 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 259614842926739536780266446431846400) ec48127_4810_1_201

omit g in
@[reducible] noncomputable def ec48127_4810_1_219 :
    Real → Real → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 11258999050411566608416768) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 11258999050411566608416768) ec48127_4810_1_6) :=
  fun (B K : Real) ↦ @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 11258999050411566608416768) ec48127_4810_1_6 (ec48127_4810_1_109 B K) ec48127_4810_1_130

omit g in
@[reducible] noncomputable def ec48127_4810_1_220 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 259614842926739536780266446431846400) ec48127_4810_1_211

omit g in
@[reducible] noncomputable def ec48127_4810_1_224 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 259614842926739536780266446431846400) ec48127_4810_1_220

omit g in
@[reducible] noncomputable def ec48127_4810_1_228 :
    (B K H : Real) → (a : OAI.NumberTheory.EffectiveVojta.Jacobian.Gluing.Augmented B K H) → NonUnitalSeminormedRing.{0} (@MvPolynomial.{0, 0} (@OAI.NumberTheory.EffectiveVojta.Jacobian.Gluing.Augmented.Axis B K H a) Int Int.instCommSemiring) :=
  fun (B K H : Real) (a : OAI.NumberTheory.EffectiveVojta.Jacobian.Gluing.Augmented B K H) ↦ @NonUnitalSeminormedCommRing.toNonUnitalSeminormedRing.{0} (@MvPolynomial.{0, 0} (@OAI.NumberTheory.EffectiveVojta.Jacobian.Gluing.Augmented.Axis B K H a) Int Int.instCommSemiring) (@SeminormedCommRing.toNonUnitalSeminormedCommRing.{0} (@MvPolynomial.{0, 0} (@OAI.NumberTheory.EffectiveVojta.Jacobian.Gluing.Augmented.Axis B K H a) Int Int.instCommSemiring) (ec48127_4810_1_119 B K H a))

omit g in
@[reducible] noncomputable def ec48127_4810_1_232 :
    Real → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 2621440000262148) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 2621440000262148) ec48127_4810_1_33) :=
  fun (K : Real) ↦ @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 2621440000262148) ec48127_4810_1_33 (Real.exp K) (ec48127_4810_1_199 K)

omit g in
@[reducible] noncomputable def ec48127_4810_1_240 :
    Real → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 171798691565122355204) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 171798691565122355204) ec48127_4810_1_39) :=
  fun (K : Real) ↦ @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 171798691565122355204) ec48127_4810_1_39 (ec48127_4810_1_40 K) (ec48127_4810_1_190 K)

omit g in
@[reducible] noncomputable def ec48127_4810_1_244 :
    Real → Real → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env :=
  fun (B K : Real) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 11258999050411566608416768) ec48127_4810_1_41 (ec48127_4810_1_219 B K)

omit g in
@[reducible] noncomputable def ec48127_4810_1_257 :
    Real → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 400000002640) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 400000002640) ec48127_4810_1_32) :=
  fun (K : Real) ↦ @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 400000002640) ec48127_4810_1_32 ec48127_4810_1_76 (ec48127_4810_1_197 K)

omit g in
@[reducible] noncomputable def ec48127_4810_1_261 :
    (B K H : Real) → (a : OAI.NumberTheory.EffectiveVojta.Jacobian.Gluing.Augmented B K H) → @MvPolynomial.{0, 0} (@OAI.NumberTheory.EffectiveVojta.Jacobian.Gluing.Augmented.Axis B K H a) Int Int.instCommSemiring → Real :=
  fun (B K H : Real) (a : OAI.NumberTheory.EffectiveVojta.Jacobian.Gluing.Augmented B K H) ↦ ec48127_4810_1_97 B K H a (@SeminormedRing.toNorm.{0} (@MvPolynomial.{0, 0} (@OAI.NumberTheory.EffectiveVojta.Jacobian.Gluing.Augmented.Axis B K H a) Int Int.instCommSemiring) (ec48127_4810_1_195 B K H a))

omit g in
@[reducible] noncomputable def ec48127_4810_1_262 :
    OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 259614842926739536780266446431846400) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 259614842926739536780266446431846400) ec48127_4810_1_10) :=
  @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 259614842926739536780266446431846400) ec48127_4810_1_10 ec48127_4810_1_202 ec48127_4810_1_128

omit g in
@[reducible] noncomputable def ec48127_4810_1_263 :
    OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 680) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 680) ec48127_4810_1_14) :=
  @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 680) ec48127_4810_1_14 ec48127_4810_1_202 ec48127_4810_1_153

omit g in
@[reducible] noncomputable def ec48127_4810_1_265 :
    Real → Real → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 16) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 16) ec48127_4810_1_0) :=
  fun (B K : Real) ↦ @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 16) ec48127_4810_1_0 (ec48127_4810_1_203 B K) ec48127_4810_1_141

omit g in
@[reducible] noncomputable def ec48127_4810_1_270 :
    Real → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env :=
  fun (K : Real) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 2621440000262148) ec48127_4810_1_61 (ec48127_4810_1_232 K)

omit g in
@[reducible] noncomputable def ec48127_4810_1_271 :
    Real → Real → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 11258999050411566608416776) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 11258999050411566608416776) ec48127_4810_1_12) :=
  fun (B K : Real) ↦ @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 11258999050411566608416776) ec48127_4810_1_12 (ec48127_4810_1_203 B K) ec48127_4810_1_143

omit g in
@[reducible] noncomputable def ec48127_4810_1_279 :
    Real → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env :=
  fun (K : Real) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 171798691565122355204) ec48127_4810_1_72 (ec48127_4810_1_240 K)

omit g in
@[reducible] noncomputable def ec48127_4810_1_282 :
    Real → Real → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 11258999050411566612873220) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 11258999050411566612873220) ec48127_4810_1_15) :=
  fun (B K : Real) ↦ @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 11258999050411566612873220) ec48127_4810_1_15 (ec48127_4810_1_216 B K) ec48127_4810_1_138

omit g in
@[reducible] noncomputable def ec48127_4810_1_287 :
    (B K H : Real) → (a : OAI.NumberTheory.EffectiveVojta.Jacobian.Gluing.Augmented B K H) → @MvPolynomial.{0, 0} (Option.{0} (@Sigma.{0, 0} (@OAI.NumberTheory.EffectiveVojta.Jacobian.Gluing.Augmented.ι B K H a) fun (i : @OAI.NumberTheory.EffectiveVojta.Jacobian.Gluing.Augmented.ι B K H a) ↦ Fin (@OAI.NumberTheory.EffectiveVojta.Jacobian.Gluing.Augmented.len B K H a i))) Int Int.instCommSemiring :=
  fun (B K H : Real) (a : OAI.NumberTheory.EffectiveVojta.Jacobian.Gluing.Augmented B K H) ↦ ec48127_4810_1_200 B K H a Int.instCommSemiring (ec48127_4810_1_189 B K H a)

omit g in
@[reducible] noncomputable def ec48127_4810_1_292 :
    OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 680) ec48127_4810_1_37 ec48127_4810_1_263

omit g in
@[reducible] noncomputable def ec48127_4810_1_299 :
    Real → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 259614842926739536780266446431846400) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 259614842926739536780266446431846400) ec48127_4810_1_47) :=
  fun (B : Real) ↦ @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 259614842926739536780266446431846400) ec48127_4810_1_47 B ec48127_4810_1_262

omit g in
@[reducible] noncomputable def ec48127_4810_1_301 :
    (B K H : Real) → (a : OAI.NumberTheory.EffectiveVojta.Jacobian.Gluing.Augmented B K H) → @MvPolynomial.{0, 0} (@OAI.NumberTheory.EffectiveVojta.Jacobian.Gluing.Augmented.Axis B K H a) Int Int.instCommSemiring → Real :=
  fun (B K H : Real) (a : OAI.NumberTheory.EffectiveVojta.Jacobian.Gluing.Augmented B K H) ↦ ec48127_4810_1_97 B K H a (@NonUnitalSeminormedRing.toNorm.{0} (@MvPolynomial.{0, 0} (@OAI.NumberTheory.EffectiveVojta.Jacobian.Gluing.Augmented.Axis B K H a) Int Int.instCommSemiring) (ec48127_4810_1_228 B K H a))

omit g in
@[reducible] noncomputable def ec48127_4810_1_308 :
    (B K H : Real) → OAI.NumberTheory.EffectiveVojta.Jacobian.Gluing.Augmented B K H → Real :=
  fun (B K H : Real) (a : OAI.NumberTheory.EffectiveVojta.Jacobian.Gluing.Augmented B K H) ↦ ec48127_4810_1_97 B K H a (@NormedRing.toNorm.{0} (@MvPolynomial.{0, 0} (@OAI.NumberTheory.EffectiveVojta.Jacobian.Gluing.Augmented.Axis B K H a) Int Int.instCommSemiring) (@NormedCommRing.toNormedRing.{0} (@MvPolynomial.{0, 0} (@OAI.NumberTheory.EffectiveVojta.Jacobian.Gluing.Augmented.Axis B K H a) Int Int.instCommSemiring) (@OAI.NumberTheory.Transcendence.MvPolynomialNorm.instNormedCommRingMvPolynomial_solutions.{0, 0} (@OAI.NumberTheory.EffectiveVojta.Jacobian.Gluing.Augmented.Axis B K H a) Int Int.instNormedCommRing))) (ec48127_4810_1_183 B K H a)

omit g in
@[reducible] noncomputable def ec48127_4810_1_312 :
    OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 40000000004) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 40000000004) ec48127_4810_1_5) :=
  @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 40000000004) ec48127_4810_1_5 ec48127_4810_1_259 ec48127_4810_1_126

omit g in
@[reducible] noncomputable def ec48127_4810_1_316 :
    Real → Real → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 16) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 16) ec48127_4810_1_36) :=
  fun (B K : Real) ↦ @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 16) ec48127_4810_1_36 (ec48127_4810_1_109 B K) (ec48127_4810_1_265 B K)

omit g in
@[reducible] noncomputable def ec48127_4810_1_317 :
    Real → Real → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 11258999050411566608416776) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 11258999050411566608416776) ec48127_4810_1_45) :=
  fun (B K : Real) ↦ @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 11258999050411566608416776) ec48127_4810_1_45 (ec48127_4810_1_109 B K) (ec48127_4810_1_271 B K)

omit g in
@[reducible] noncomputable def ec48127_4810_1_319 :
    Real → Real → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 259614842926739536780266446431846400) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 259614842926739536780266446431846400) ec48127_4810_1_68) :=
  fun (B K : Real) ↦ @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 259614842926739536780266446431846400) ec48127_4810_1_68 K (ec48127_4810_1_299 B)

omit g in
@[reducible] noncomputable def ec48127_4810_1_324 :
    OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 40000000004) ec48127_4810_1_43 ec48127_4810_1_312

omit g in
@[reducible] noncomputable def ec48127_4810_1_328 :
    Real → Real → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env :=
  fun (B K : Real) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 11258999050411566608416776) ec48127_4810_1_73 (ec48127_4810_1_317 B K)

omit g in
@[reducible] noncomputable def ec48127_4810_1_335 :
    Real → Real → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env :=
  fun (B K : Real) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 16) ec48127_4810_1_64 (ec48127_4810_1_316 B K)

omit g in
@[reducible] noncomputable def ec48127_4810_1_338 :
    Real → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 400000002640) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 400000002640) ec48127_4810_1_58) :=
  fun (K : Real) ↦ @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 400000002640) ec48127_4810_1_58 ec48127_4810_1_202 (ec48127_4810_1_257 K)

omit g in
@[reducible] noncomputable def ec48127_4810_1_343 :
    Real → Real → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 11258999050411566612873220) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 11258999050411566612873220) ec48127_4810_1_46) :=
  fun (B K : Real) ↦ @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 11258999050411566612873220) ec48127_4810_1_46 (ec48127_4810_1_203 B K) (ec48127_4810_1_282 B K)

omit g in
@[reducible] noncomputable def ec48127_4810_1_346 :
    Real → Real → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 259614842926739536780266446431846400) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 259614842926739536780266446431846400) ec48127_4810_1_117) :=
  fun (B K : Real) ↦ @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 259614842926739536780266446431846400) ec48127_4810_1_117 (ec48127_4810_1_54 K) (ec48127_4810_1_319 B K)

omit g in
@[reducible] noncomputable def ec48127_4810_1_350 :
    Real → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env :=
  fun (K : Real) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 400000002640) ec48127_4810_1_102 (ec48127_4810_1_338 K)

omit g in
@[reducible] noncomputable def ec48127_4810_1_366 :
    Real → Real → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env :=
  fun (B K : Real) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 11258999050411566612873220) ec48127_4810_1_70 (ec48127_4810_1_343 B K)

omit g in
@[reducible] noncomputable def ec48127_4810_1_367 :
    (B K H : Real) → OAI.NumberTheory.EffectiveVojta.Jacobian.Gluing.Augmented B K H → Real :=
  fun (B K H : Real) (a : OAI.NumberTheory.EffectiveVojta.Jacobian.Gluing.Augmented B K H) ↦ ec48127_4810_1_261 B K H a (ec48127_4810_1_287 B K H a)

omit g in
@[reducible] noncomputable def ec48127_4810_1_376 :
    Real → Real → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 259614842926739536780266446431846400) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 259614842926739536780266446431846400) ec48127_4810_1_125) :=
  fun (B K : Real) ↦ @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 259614842926739536780266446431846400) ec48127_4810_1_125 (ec48127_4810_1_9 K) (ec48127_4810_1_346 B K)

omit g in
@[reducible] noncomputable def ec48127_4810_1_382 :
    (B K H : Real) → OAI.NumberTheory.EffectiveVojta.Jacobian.Gluing.Augmented B K H → Real :=
  fun (B K H : Real) (a : OAI.NumberTheory.EffectiveVojta.Jacobian.Gluing.Augmented B K H) ↦ ec48127_4810_1_159 (ec48127_4810_1_367 B K H a) (ec48127_4810_1_34 B K H a)

omit g in
@[reducible] noncomputable def ec48127_4810_1_386 :
    Real → Real → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 259614842926739536780266446431846400) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 259614842926739536780266446431846400) ec48127_4810_1_162) :=
  fun (B K : Real) ↦ @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 259614842926739536780266446431846400) ec48127_4810_1_162 (ec48127_4810_1_40 K) (ec48127_4810_1_376 B K)

omit g in
@[reducible] noncomputable def ec48127_4810_1_395 :
    (B K H : Real) → OAI.NumberTheory.EffectiveVojta.Jacobian.Gluing.Augmented B K H → Real :=
  fun (B K H : Real) (a : OAI.NumberTheory.EffectiveVojta.Jacobian.Gluing.Augmented B K H) ↦ ec48127_4810_1_66 (ec48127_4810_1_382 B K H a) (ec48127_4810_1_203 B K)

omit g in
@[reducible] noncomputable def ec48127_4810_1_396 :
    Real → Real → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 259614842926739536780266446431846400) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 259614842926739536780266446431846400) ec48127_4810_1_177) :=
  fun (B K : Real) ↦ @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 259614842926739536780266446431846400) ec48127_4810_1_177 (Real.exp K) (ec48127_4810_1_386 B K)

omit g in
@[reducible] noncomputable def ec48127_4810_1_405 :
    Real → Real → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 259614842926739536780266446431846400) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 259614842926739536780266446431846400) ec48127_4810_1_186) :=
  fun (B K : Real) ↦ @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 259614842926739536780266446431846400) ec48127_4810_1_186 (ec48127_4810_1_137 B K) (ec48127_4810_1_396 B K)

omit g in
@[reducible] noncomputable def ec48127_4810_1_409 :
    (B K H : Real) → OAI.NumberTheory.EffectiveVojta.Jacobian.Gluing.Augmented B K H → Real :=
  fun (B K H : Real) (a : OAI.NumberTheory.EffectiveVojta.Jacobian.Gluing.Augmented B K H) ↦ ec48127_4810_1_261 B K H a (@HPow.hPow.{0, 0, 0} (@MvPolynomial.{0, 0} (@OAI.NumberTheory.EffectiveVojta.Jacobian.Gluing.Augmented.Axis B K H a) Int Int.instCommSemiring) Nat (@MvPolynomial.{0, 0} (@OAI.NumberTheory.EffectiveVojta.Jacobian.Gluing.Augmented.Axis B K H a) Int Int.instCommSemiring) (@instHPow.{0, 0} (@MvPolynomial.{0, 0} (@OAI.NumberTheory.EffectiveVojta.Jacobian.Gluing.Augmented.Axis B K H a) Int Int.instCommSemiring) Nat (@NPow.toPow.{0} (@MvPolynomial.{0, 0} (@OAI.NumberTheory.EffectiveVojta.Jacobian.Gluing.Augmented.Axis B K H a) Int Int.instCommSemiring) (@Monoid.toNPow.{0} (@MvPolynomial.{0, 0} (@OAI.NumberTheory.EffectiveVojta.Jacobian.Gluing.Augmented.Axis B K H a) Int Int.instCommSemiring) (@Semiring.toMonoid.{0} (@MvPolynomial.{0, 0} (@OAI.NumberTheory.EffectiveVojta.Jacobian.Gluing.Augmented.Axis B K H a) Int Int.instCommSemiring) (@Ring.toSemiring.{0} (@MvPolynomial.{0, 0} (@OAI.NumberTheory.EffectiveVojta.Jacobian.Gluing.Augmented.Axis B K H a) Int Int.instCommSemiring) (@SeminormedRing.toRing.{0} (@MvPolynomial.{0, 0} (@OAI.NumberTheory.EffectiveVojta.Jacobian.Gluing.Augmented.Axis B K H a) Int Int.instCommSemiring) (ec48127_4810_1_195 B K H a))))))) (ec48127_4810_1_287 B K H a) (ec48127_4810_1_34 B K H a))

omit g in
@[reducible] noncomputable def ec48127_4810_1_414 :
    Real → Real → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 259614842926739536780266446431846400) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 259614842926739536780266446431846400) ec48127_4810_1_188) :=
  fun (B K : Real) ↦ @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 259614842926739536780266446431846400) ec48127_4810_1_188 (ec48127_4810_1_21 K) (ec48127_4810_1_405 B K)

omit g in
@[reducible] noncomputable def ec48127_4810_1_416 :
    Real → Real → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 259614842926739536780266446431846400) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 259614842926739536780266446431846400) ec48127_4810_1_201) :=
  fun (B K : Real) ↦ @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 259614842926739536780266446431846400) ec48127_4810_1_201 (ec48127_4810_1_13 B) (ec48127_4810_1_414 B K)

omit g in
@[reducible] noncomputable def ec48127_4810_1_423 :
    Real → Real → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 259614842926739536780266446431846400) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 259614842926739536780266446431846400) ec48127_4810_1_211) :=
  fun (B K : Real) ↦ @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 259614842926739536780266446431846400) ec48127_4810_1_211 (ec48127_4810_1_25 K) (ec48127_4810_1_416 B K)

omit g in
@[reducible] noncomputable def ec48127_4810_1_424 :
    (B K H : Real) → (a : OAI.NumberTheory.EffectiveVojta.Jacobian.Gluing.Augmented B K H) → @MvPolynomial.{0, 0} (Option.{0} (@Sigma.{0, 0} (@OAI.NumberTheory.EffectiveVojta.Jacobian.Gluing.Augmented.ι B K H a) fun (i : @OAI.NumberTheory.EffectiveVojta.Jacobian.Gluing.Augmented.ι B K H a) ↦ Fin (@OAI.NumberTheory.EffectiveVojta.Jacobian.Gluing.Augmented.len B K H a i))) Int Int.instCommSemiring :=
  fun (B K H : Real) (a : OAI.NumberTheory.EffectiveVojta.Jacobian.Gluing.Augmented B K H) ↦ @HPow.hPow.{0, 0, 0} (@MvPolynomial.{0, 0} (Option.{0} (@Sigma.{0, 0} (@OAI.NumberTheory.EffectiveVojta.Jacobian.Gluing.Augmented.ι B K H a) fun (i : @OAI.NumberTheory.EffectiveVojta.Jacobian.Gluing.Augmented.ι B K H a) ↦ Fin (@OAI.NumberTheory.EffectiveVojta.Jacobian.Gluing.Augmented.len B K H a i))) Int Int.instCommSemiring) Nat (@MvPolynomial.{0, 0} (Option.{0} (@Sigma.{0, 0} (@OAI.NumberTheory.EffectiveVojta.Jacobian.Gluing.Augmented.ι B K H a) fun (i : @OAI.NumberTheory.EffectiveVojta.Jacobian.Gluing.Augmented.ι B K H a) ↦ Fin (@OAI.NumberTheory.EffectiveVojta.Jacobian.Gluing.Augmented.len B K H a i))) Int Int.instCommSemiring) (@instHPow.{0, 0} (@MvPolynomial.{0, 0} (Option.{0} (@Sigma.{0, 0} (@OAI.NumberTheory.EffectiveVojta.Jacobian.Gluing.Augmented.ι B K H a) fun (i : @OAI.NumberTheory.EffectiveVojta.Jacobian.Gluing.Augmented.ι B K H a) ↦ Fin (@OAI.NumberTheory.EffectiveVojta.Jacobian.Gluing.Augmented.len B K H a i))) Int Int.instCommSemiring) Nat (@NPow.toPow.{0} (@MvPolynomial.{0, 0} (Option.{0} (@Sigma.{0, 0} (@OAI.NumberTheory.EffectiveVojta.Jacobian.Gluing.Augmented.ι B K H a) fun (i : @OAI.NumberTheory.EffectiveVojta.Jacobian.Gluing.Augmented.ι B K H a) ↦ Fin (@OAI.NumberTheory.EffectiveVojta.Jacobian.Gluing.Augmented.len B K H a i))) Int Int.instCommSemiring) (@Monoid.toNPow.{0} (@MvPolynomial.{0, 0} (Option.{0} (@Sigma.{0, 0} (@OAI.NumberTheory.EffectiveVojta.Jacobian.Gluing.Augmented.ι B K H a) fun (i : @OAI.NumberTheory.EffectiveVojta.Jacobian.Gluing.Augmented.ι B K H a) ↦ Fin (@OAI.NumberTheory.EffectiveVojta.Jacobian.Gluing.Augmented.len B K H a i))) Int Int.instCommSemiring) (@Semiring.toMonoid.{0} (@MvPolynomial.{0, 0} (Option.{0} (@Sigma.{0, 0} (@OAI.NumberTheory.EffectiveVojta.Jacobian.Gluing.Augmented.ι B K H a) fun (i : @OAI.NumberTheory.EffectiveVojta.Jacobian.Gluing.Augmented.ι B K H a) ↦ Fin (@OAI.NumberTheory.EffectiveVojta.Jacobian.Gluing.Augmented.len B K H a i))) Int Int.instCommSemiring) (@AddMonoidAlgebra.semiring.{0, 0} Int (@Finsupp.{0, 0} (Option.{0} (@Sigma.{0, 0} (@OAI.NumberTheory.EffectiveVojta.Jacobian.Gluing.Augmented.ι B K H a) fun (i : @OAI.NumberTheory.EffectiveVojta.Jacobian.Gluing.Augmented.ι B K H a) ↦ Fin (@OAI.NumberTheory.EffectiveVojta.Jacobian.Gluing.Augmented.len B K H a i))) Nat (@MulZeroClass.toZero.{0} Nat Nat.instMulZeroClass)) (@CommSemiring.toSemiring.{0} Int Int.instCommSemiring) (@Finsupp.instAddMonoid.{0, 0} (Option.{0} (@Sigma.{0, 0} (@OAI.NumberTheory.EffectiveVojta.Jacobian.Gluing.Augmented.ι B K H a) fun (i : @OAI.NumberTheory.EffectiveVojta.Jacobian.Gluing.Augmented.ι B K H a) ↦ Fin (@OAI.NumberTheory.EffectiveVojta.Jacobian.Gluing.Augmented.len B K H a i))) Nat Nat.instAddMonoid)))))) (ec48127_4810_1_287 B K H a) (ec48127_4810_1_34 B K H a)

omit g in
@[reducible] noncomputable def ec48127_4810_1_429 :
    Real → Real → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 259614842926739536780266446431846400) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 259614842926739536780266446431846400) ec48127_4810_1_220) :=
  fun (B K : Real) ↦ @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 259614842926739536780266446431846400) ec48127_4810_1_220 (ec48127_4810_1_216 B K) (ec48127_4810_1_423 B K)

omit g in
@[reducible] noncomputable def ec48127_4810_1_434 :
    Real → Real → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env :=
  fun (B K : Real) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 259614842926739536780266446431846400) ec48127_4810_1_224 (ec48127_4810_1_429 B K)

omit g in
@[reducible] noncomputable def ec48127_4810_1_518 :
    Real → Real → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env :=
  fun (B K : Real) ↦ ec48127_4810_1_328 B K

omit g in
@[reducible] noncomputable def ec48127_4810_1_520 :
    Real → Real → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 11258999050411566608416776) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 11258999050411566608416776) ec48127_4810_1_12) :=
  fun (B K : Real) ↦ ec48127_4810_1_271 B K

omit g in
@[reducible] noncomputable def ec48127_4810_1_527 :
    Real → Real → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env :=
  fun (B K : Real) ↦ ec48127_4810_1_366 B K

omit g in
@[reducible] noncomputable def ec48127_4810_1_530 :
    Real → Real → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env :=
  fun (B K : Real) ↦ ec48127_4810_1_335 B K

omit g in
@[reducible] noncomputable def ec48127_4810_1_532 :
    Real → Real → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env :=
  fun (B K : Real) ↦ ec48127_4810_1_244 B K

omit g in
@[reducible] noncomputable def ec48127_4810_1_537 :
    Real → Real → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 11258999050411566612873220) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 11258999050411566612873220) ec48127_4810_1_15) :=
  fun (B K : Real) ↦ ec48127_4810_1_282 B K

omit g in
@[reducible] noncomputable def ec48127_5092_1_10 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 16) (nat_lit 1)

omit g in
@[reducible] noncomputable def ec48127_5092_1_16 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 25508) (nat_lit 1)

omit g in
@[reducible] noncomputable def ec48127_5092_1_19 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 2621440000262148) (nat_lit 1)

omit g in
@[reducible] noncomputable def ec48127_5092_1_49 :
    (B K H : Real) → (a : OAI.NumberTheory.EffectiveVojta.Jacobian.Gluing.Augmented B K H) → Fintype.{0} (@OAI.NumberTheory.EffectiveVojta.Jacobian.Gluing.Augmented.ι B K H a) :=
  fun (B K H : Real) (a : OAI.NumberTheory.EffectiveVojta.Jacobian.Gluing.Augmented B K H) ↦ @OAI.NumberTheory.EffectiveVojta.Jacobian.Gluing.Augmented.fin B K H a

omit g in
@[reducible] noncomputable def ec48127_5092_1_50 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 16) ec48127_5092_1_10

omit g in
@[reducible] noncomputable def ec48127_5092_1_56 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 25508) ec48127_5092_1_16

omit g in
@[reducible] noncomputable def ec48127_5092_1_57 :
    Real → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 25508) ec48127_5092_1_16 → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 25508) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 25508) ec48127_5092_1_16) :=
  @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 25508) ec48127_5092_1_16

omit g in
@[reducible] noncomputable def ec48127_5092_1_72 :
    Real → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 16) ec48127_5092_1_10 → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 16) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 16) ec48127_5092_1_10) :=
  @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 16) ec48127_5092_1_10

omit g in
@[reducible] noncomputable def ec48127_5092_1_75 :
    (B K H : Real) → (a : OAI.NumberTheory.EffectiveVojta.Jacobian.Gluing.Augmented B K H) → @OAI.NumberTheory.EffectiveVojta.Jacobian.Gluing.Augmented.ι B K H a → Nat :=
  fun (B K H : Real) (a : OAI.NumberTheory.EffectiveVojta.Jacobian.Gluing.Augmented B K H) ↦ @OAI.NumberTheory.EffectiveVojta.Jacobian.Gluing.Augmented.len B K H a

omit g in
@[reducible] noncomputable def ec48127_5092_1_80 :
    (B K H : Real) → (a : OAI.NumberTheory.EffectiveVojta.Jacobian.Gluing.Augmented B K H) → {M : Type} → AddCommMonoid.{0} M → Finset.{0} (@OAI.NumberTheory.EffectiveVojta.Jacobian.Gluing.Augmented.ι B K H a) → (@OAI.NumberTheory.EffectiveVojta.Jacobian.Gluing.Augmented.ι B K H a → M) → M :=
  fun (B K H : Real) (a : OAI.NumberTheory.EffectiveVojta.Jacobian.Gluing.Augmented B K H) ↦ @Finset.sum.{0, 0} (@OAI.NumberTheory.EffectiveVojta.Jacobian.Gluing.Augmented.ι B K H a)

omit g in
@[reducible] noncomputable def ec48127_5092_1_111 :
    Real → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 16) ec48127_5092_1_50 → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 16) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 16) ec48127_5092_1_50) :=
  @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 16) ec48127_5092_1_50

omit g in
@[reducible] noncomputable def ec48127_5092_1_116 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 25508) ec48127_5092_1_56

omit g in
@[reducible] noncomputable def ec48127_5092_1_120 :
    (B K H : Real) → (a : OAI.NumberTheory.EffectiveVojta.Jacobian.Gluing.Augmented B K H) → AddCommMonoid.{0} Real → Finset.{0} (@OAI.NumberTheory.EffectiveVojta.Jacobian.Gluing.Augmented.ι B K H a) → (@OAI.NumberTheory.EffectiveVojta.Jacobian.Gluing.Augmented.ι B K H a → Real) → Real :=
  fun (B K H : Real) (a : OAI.NumberTheory.EffectiveVojta.Jacobian.Gluing.Augmented B K H) ↦ @ec48127_5092_1_80 B K H a Real

omit g in
@[reducible] noncomputable def ec48127_5092_1_121 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 16) ec48127_5092_1_50

omit g in
@[reducible] noncomputable def ec48127_5092_1_125 :
    Real → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 25508) ec48127_5092_1_56 → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 25508) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 25508) ec48127_5092_1_56) :=
  @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 25508) ec48127_5092_1_56

omit g in
@[reducible] noncomputable def ec48127_5092_1_161 :
    OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 25508) ec48127_5092_1_116 → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 25508) ec48127_5092_1_116

omit g in
@[reducible] noncomputable def ec48127_5092_1_184 :
    OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 16) ec48127_5092_1_121 → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 16) ec48127_5092_1_121

omit g in
@[reducible] noncomputable def ec48127_5092_1_224 :
    OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 17874000) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 17874000) (nat_lit 1)) :=
  @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 17874000) (nat_lit 1) ec48127_5092_1_84 (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.nil (nat_lit 17874000))

omit g in
@[reducible] noncomputable def ec48127_5092_1_231 :
    OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 25508) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 25508) (nat_lit 1)) :=
  @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 25508) (nat_lit 1) ec48127_5092_1_84 (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.nil (nat_lit 25508))

omit g in
@[reducible] noncomputable def ec48127_5092_1_233 :
    OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 12) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 12) (nat_lit 1)) :=
  @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 12) (nat_lit 1) ec48127_5092_1_84 (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.nil (nat_lit 12))

omit g in
@[reducible] noncomputable def ec48127_5092_1_237 :
    OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 7922816245892410541966052556800) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 7922816245892410541966052556800) (nat_lit 1)) :=
  @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 7922816245892410541966052556800) (nat_lit 1) ec48127_5092_1_84 (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.nil (nat_lit 7922816245892410541966052556800))

omit g in
@[reducible] noncomputable def ec48127_5092_1_240 :
    (B K H : Real) → (a : OAI.NumberTheory.EffectiveVojta.Jacobian.Gluing.Augmented B K H) → Finset.{0} (@OAI.NumberTheory.EffectiveVojta.Jacobian.Gluing.Augmented.ι B K H a) :=
  fun (B K H : Real) (a : OAI.NumberTheory.EffectiveVojta.Jacobian.Gluing.Augmented B K H) ↦ @Finset.univ.{0} (@OAI.NumberTheory.EffectiveVojta.Jacobian.Gluing.Augmented.ι B K H a) (ec48127_5092_1_49 B K H a)

omit g in
@[reducible] noncomputable def ec48127_5092_1_241 :
    OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 171798691565117898760) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 171798691565117898760) (nat_lit 1)) :=
  @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 171798691565117898760) (nat_lit 1) ec48127_5092_1_84 (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.nil (nat_lit 171798691565117898760))

omit g in
@[reducible] noncomputable def ec48127_5092_1_243 :
    OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 1571029504) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 1571029504) (nat_lit 1)) :=
  @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 1571029504) (nat_lit 1) ec48127_5092_1_84 (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.nil (nat_lit 1571029504))

omit g in
@[reducible] noncomputable def ec48127_5092_1_248 :
    OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 1076) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 1076) (nat_lit 1)) :=
  @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 1076) (nat_lit 1) ec48127_5092_1_84 (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.nil (nat_lit 1076))

omit g in
@[reducible] noncomputable def ec48127_5092_1_253 :
    OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 503944) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 503944) (nat_lit 1)) :=
  @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 503944) (nat_lit 1) ec48127_5092_1_84 (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.nil (nat_lit 503944))

omit g in
@[reducible] noncomputable def ec48127_5092_1_255 :
    OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 400000002640) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 400000002640) (nat_lit 1)) :=
  @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 400000002640) (nat_lit 1) ec48127_5092_1_84 (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.nil (nat_lit 400000002640))

omit g in
@[reducible] noncomputable def ec48127_5092_1_257 :
    OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 171798691565122355204) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 171798691565122355204) (nat_lit 1)) :=
  @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 171798691565122355204) (nat_lit 1) ec48127_5092_1_84 (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.nil (nat_lit 171798691565122355204))

omit g in
@[reducible] noncomputable def ec48127_5092_1_258 :
    OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 12797952) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 12797952) (nat_lit 1)) :=
  @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 12797952) (nat_lit 1) ec48127_5092_1_84 (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.nil (nat_lit 12797952))

omit g in
@[reducible] noncomputable def ec48127_5092_1_263 :
    (B K H : Real) → OAI.NumberTheory.EffectiveVojta.Jacobian.Gluing.Augmented B K H → Nat :=
  fun (B K H : Real) (a : OAI.NumberTheory.EffectiveVojta.Jacobian.Gluing.Augmented B K H) ↦ @Fintype.card.{0} (@OAI.NumberTheory.EffectiveVojta.Jacobian.Gluing.Augmented.ι B K H a) (ec48127_5092_1_49 B K H a)

omit g in
@[reducible] noncomputable def ec48127_5092_1_264 :
    OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 1382920) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 1382920) (nat_lit 1)) :=
  @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 1382920) (nat_lit 1) ec48127_5092_1_84 (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.nil (nat_lit 1382920))

omit g in
@[reducible] noncomputable def ec48127_5092_1_267 :
    OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 7817220) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 7817220) (nat_lit 1)) :=
  @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 7817220) (nat_lit 1) ec48127_5092_1_84 (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.nil (nat_lit 7817220))

omit g in
@[reducible] noncomputable def ec48127_5092_1_268 :
    OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 680) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 680) (nat_lit 1)) :=
  @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 680) (nat_lit 1) ec48127_5092_1_84 (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.nil (nat_lit 680))

omit g in
@[reducible] noncomputable def ec48127_5092_1_274 :
    OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 16) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 16) (nat_lit 1)) :=
  @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 16) (nat_lit 1) ec48127_5092_1_84 (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.nil (nat_lit 16))

omit g in
@[reducible] noncomputable def ec48127_5092_1_275 :
    OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 40000000004) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 40000000004) (nat_lit 1)) :=
  @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 40000000004) (nat_lit 1) ec48127_5092_1_84 (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.nil (nat_lit 40000000004))

omit g in
@[reducible] noncomputable def ec48127_5092_1_277 :
    OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 2621440000262148) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 2621440000262148) (nat_lit 1)) :=
  @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 2621440000262148) (nat_lit 1) ec48127_5092_1_84 (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.nil (nat_lit 2621440000262148))

omit g in
@[reducible] noncomputable def ec48127_5092_1_281 :
    OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 171798691565117898752) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 171798691565117898752) (nat_lit 1)) :=
  @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 171798691565117898752) (nat_lit 1) ec48127_5092_1_84 (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.nil (nat_lit 171798691565117898752))

omit g in
@[reducible] noncomputable def ec48127_5092_1_287 :
    (B K H : Real) → (a : OAI.NumberTheory.EffectiveVojta.Jacobian.Gluing.Augmented B K H) → (i : @OAI.NumberTheory.EffectiveVojta.Jacobian.Gluing.Augmented.ι B K H a) → Fintype.{0} (Fin (ec48127_5092_1_75 B K H a i)) :=
  fun (B K H : Real) (a : OAI.NumberTheory.EffectiveVojta.Jacobian.Gluing.Augmented B K H) (i : @OAI.NumberTheory.EffectiveVojta.Jacobian.Gluing.Augmented.ι B K H a) ↦ Fin.fintype (ec48127_5092_1_75 B K H a i)

omit g in
@[reducible] noncomputable def ec48127_5092_1_328 :
    (B K H : Real) → (a : OAI.NumberTheory.EffectiveVojta.Jacobian.Gluing.Augmented B K H) → @OAI.NumberTheory.EffectiveVojta.Jacobian.Gluing.Augmented.ι B K H a → Real :=
  fun (B K H : Real) (a : OAI.NumberTheory.EffectiveVojta.Jacobian.Gluing.Augmented B K H) (i : @OAI.NumberTheory.EffectiveVojta.Jacobian.Gluing.Augmented.ι B K H a) ↦ ec48127_5092_1_23 (ec48127_5092_1_75 B K H a i)

omit g in
@[reducible] noncomputable def ec48127_5092_1_331 :
    (B K H : Real) → OAI.NumberTheory.EffectiveVojta.Jacobian.Gluing.Augmented B K H → Real :=
  fun (B K H : Real) (a : OAI.NumberTheory.EffectiveVojta.Jacobian.Gluing.Augmented B K H) ↦ ec48127_5092_1_23 (ec48127_5092_1_263 B K H a)

omit g in
@[reducible] noncomputable def ec48127_5092_1_348 :
    (B K H : Real) → OAI.NumberTheory.EffectiveVojta.Jacobian.Gluing.Augmented B K H → Real :=
  fun (B K H : Real) (a : OAI.NumberTheory.EffectiveVojta.Jacobian.Gluing.Augmented B K H) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.false (ec48127_5092_1_331 B K H a)

omit g in
@[reducible] noncomputable def ec48127_5092_1_353 :
    (B K H : Real) → OAI.NumberTheory.EffectiveVojta.Jacobian.Gluing.Augmented B K H → Nat :=
  fun (B K H : Real) (a : OAI.NumberTheory.EffectiveVojta.Jacobian.Gluing.Augmented B K H) ↦ @Finset.card.{0} (@OAI.NumberTheory.EffectiveVojta.Jacobian.Gluing.Augmented.ι B K H a) (ec48127_5092_1_240 B K H a)

/-! ## Target -/

/-! ## Lift -/

end Augmented

end OAI.NumberTheory.EffectiveVojta.Jacobian.Gluing
end
end

section
-- module Solutions.OAIQ844VE.EffectiveVojta_ManySortedModel_SolutionSearch
attribute [-instance] _root_.AlgebraicGeometry.AffineSpace.instSmoothOverSchemeInferInstanceOverClass_solutions _root_.AlgebraicGeometry.IsSchemeTheoreticallyDominant.instToImage_solutions _root_.AlgebraicGeometry.Scheme.IdealSheafData.instIsIntegralSubschemeVanishingIdealClosureCarrierCarrierCommRingCatSingletonSet_solutions _root_.AlgebraicGeometry.Scheme.IdealSheafData.instIsReducedSubschemeVanishingIdeal_solutions _root_.AlgebraicGeometry.flat_fromSpecStalk
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

/-!
# Uniform search through outputs and certification stages

For fixed first-order theory, query and clock, `Config.step` decodes a
candidate and a stage and applies `HerbrandSearch.check`. `Config.solve`
returns the candidate at the first successful step.
-/

section

namespace OAI.NumberTheory.EffectiveVojta.ManySortedModel

open HerbrandSearch Encodable

structure Config where
  clock : Clock
  theory : Fm
  query : Fm

end OAI.NumberTheory.EffectiveVojta.ManySortedModel
end
end


