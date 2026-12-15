-- Prove2me | solution 1 for OAI.NumberTheory.Transcendence.PadicLogarithms.LocalLaw.assemblyStep
-- status  : ACCEPTED   (prove)
-- author  : @dbenbenn
-- created : 2026-12-15T14:41:04.30491+00:00
-- url     : https://prove2.me/submissions/945dae22-d49b-4f6d-9b1e-ca408808606c

import Mathlib.Algebra.Algebra.Hom.Rat
import Mathlib.Algebra.BigOperators.Expect
import Mathlib.Algebra.Category.Grp.Injective
import Mathlib.Algebra.FiniteSupport.Basic
import Mathlib.Algebra.MvPolynomial.Basic
import Mathlib.Algebra.MvPolynomial.CommRing
import Mathlib.Algebra.MvPolynomial.Degrees
import Mathlib.Algebra.MvPolynomial.Eval
import Mathlib.Algebra.MvPolynomial.Funext
import Mathlib.Algebra.MvPolynomial.Monad
import Mathlib.Algebra.Order.BigOperators.Expect
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Algebra.Order.BigOperators.Ring.Finset
import Mathlib.Analysis.CStarAlgebra.ContinuousFunctionalCalculus.Order
import Mathlib.Analysis.CStarAlgebra.ContinuousFunctionalCalculus.Range
import Mathlib.Analysis.CStarAlgebra.GelfandNaimarkSegal
import Mathlib.Analysis.CStarAlgebra.Hom
import Mathlib.Analysis.Complex.Circle
import Mathlib.Analysis.Complex.Polynomial.Basic
import Mathlib.Analysis.Distribution.SchwartzSpace.Basic
import Mathlib.Analysis.InnerProductSpace.Positive
import Mathlib.Analysis.InnerProductSpace.StarOrder
import Mathlib.Analysis.Matrix.Order
import Mathlib.Analysis.Normed.Algebra.Exponential
import Mathlib.Analysis.Normed.Algebra.Spectrum
import Mathlib.Analysis.Normed.Field.Instances
import Mathlib.Analysis.Normed.Field.WithAbs
import Mathlib.Analysis.Normed.Group.Tannery
import Mathlib.Analysis.Normed.Group.Ultra
import Mathlib.Analysis.Normed.Module.Completion
import Mathlib.Analysis.Normed.Module.FiniteDimension
import Mathlib.Analysis.SpecialFunctions.Complex.CircleAddChar
import Mathlib.Analysis.SpecialFunctions.Complex.Log
import Mathlib.Analysis.SpecialFunctions.Log.Basic
import Mathlib.Analysis.SpecialFunctions.Pow.Real
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Basic
import Mathlib.Analysis.SpecificLimits.Normed
import Mathlib.Analysis.VonNeumannAlgebra.Basic
import Mathlib.Combinatorics.Nullstellensatz
import Mathlib.Combinatorics.SimpleGraph.Paths
import Mathlib.Combinatorics.Young.YoungDiagram
import Mathlib.Data.Finsupp.Interval
import Mathlib.Data.Finsupp.Weight
import Mathlib.Data.Int.Interval
import Mathlib.Data.List.Nodup
import Mathlib.Data.Matrix.ColumnRowPartitioned
import Mathlib.Data.Matrix.Mul
import Mathlib.Data.Nat.Choose.Basic
import Mathlib.Data.Nat.Choose.Bounds
import Mathlib.Data.Nat.Squarefree
import Mathlib.FieldTheory.AlgebraicClosure
import Mathlib.FieldTheory.Galois.Infinite
import Mathlib.FieldTheory.Galois.Profinite
import Mathlib.FieldTheory.IsAlgClosed.Basic
import Mathlib.FieldTheory.Minpoly.IsConjRoot
import Mathlib.Geometry.Manifold.IsManifold.Basic
import Mathlib.GroupTheory.FiniteAbelian.Duality
import Mathlib.GroupTheory.FreeGroup.Basic
import Mathlib.LinearAlgebra.Basis.VectorSpace
import Mathlib.LinearAlgebra.Matrix.GeneralLinearGroup.Basic
import Mathlib.LinearAlgebra.Matrix.GeneralLinearGroup.Defs
import Mathlib.LinearAlgebra.Matrix.Kronecker
import Mathlib.LinearAlgebra.Matrix.Rank
import Mathlib.LinearAlgebra.Matrix.ToLinearEquiv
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
import Mathlib.MeasureTheory.Measure.Haar.Basic
import Mathlib.MeasureTheory.Measure.LevyConvergence
import Mathlib.MeasureTheory.Measure.ProbabilityMeasure
import Mathlib.MeasureTheory.Measure.Real
import Mathlib.MeasureTheory.Measure.Typeclasses.Probability
import Mathlib.NumberTheory.ClassNumber.AdmissibleAbs
import Mathlib.NumberTheory.ClassNumber.Finite
import Mathlib.NumberTheory.Cyclotomic.CyclotomicCharacter
import Mathlib.NumberTheory.Height.NumberField
import Mathlib.NumberTheory.NumberField.Basic
import Mathlib.NumberTheory.NumberField.Completion.FinitePlace
import Mathlib.NumberTheory.NumberField.InfinitePlace.Embeddings
import Mathlib.NumberTheory.NumberField.InfinitePlace.Ramification
import Mathlib.NumberTheory.NumberField.ProductFormula
import Mathlib.NumberTheory.Padics.Complex
import Mathlib.NumberTheory.Padics.ProperSpace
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
import Mathlib.RingTheory.Polynomial.Cyclotomic.Roots
import Mathlib.RingTheory.RamificationInertia.Inertia
import Mathlib.RingTheory.RamificationInertia.Ramification
import Mathlib.RingTheory.RootsOfUnity.AlgebraicallyClosed
import Mathlib.RingTheory.Valuation.Integral
import Mathlib.Tactic.IrreducibleDef
import Mathlib.Topology.Algebra.Group.Units
import Mathlib.Topology.Algebra.LinearMapCompletion
import Mathlib.Topology.Instances.Matrix
import Mathlib.Topology.Instances.ZMod
import Mathlib.Topology.LocallyConstant.Basic
import Definitions.hex_d8.hex_57.Def_PadicLogarithms
import Definitions.hex_9b.hex_0b.Def_OAIQ840LP009

section
-- module Solutions.OAIQ840LP.Transcendence_Arith_Adelic_Defs
attribute [-instance] _root_.OAI.NumberTheory.Transcendence.Arith.Dioph.isAlgebraic_algebraicClosure_rat _root_.OAI.NumberTheory.Transcendence.Arith.PPlace.instNonempty _root_.OAI.NumberTheory.Transcendence.Arith.instFintypePPlace _root_.OAI.NumberTheory.Transcendence.Mobile.Layout.instNonemptyCarry _root_.OAI.NumberTheory.Transcendence.Tensor.Layout.instNonemptyLeg _root_.OAI.NumberTheory.Transcendence.numberField_bot _root_.OAI.NumberTheory.Transcendence.numberField_map _root_.OAI.NumberTheory.Transcendence.numberField_qPart _root_.OAI.NumberTheory.Transcendence.numberField_sup _root_.OAI.NumberTheory.Transcendence.zhatFact
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

/-!
# Adelic averaging by embeddings

For algebraic K/ℚ, `Emb K` indexes places with multiplicities: all embeddings at
infinity and at each rational prime. We use embeddings rather than places so one
may work in a fixed normed, algebraically closed field (`closureAt`; also its completion
`completedAt`) for each rational place. In particular finite restriction only
needs counting embeddings.

`Emb.mean K` integrates real place costs with the usual height normalization,
without having to keep track of number field of definition. It is positive on data
dominated by a summable function downstairs on places of ℚ (`Emb.light`).
We only need finite additivity and agreement on number fields.
We use no σ-additivity, to allow arbitrary bounded functions on embeddings over
a rational place without measurability hypotheses. Nor do we assume any Galois
invariance on such arbitrary functions.
-/

noncomputable section

namespace OAI.NumberTheory.Transcendence.Arith

section

attribute [local instance] primes_fact

section
variable (p : Option Nat.Primes)

lemma completedAt.isUltrametricDist {p : Option Nat.Primes} (h : p ≠ none) :
    IsUltrametricDist (completedAt p) := by
  cases p with
  | none => exact (h rfl).elim
  | some _ => infer_instance

end

namespace Emb

variable {K L : Type*} [Field K] [Field L] (v : Emb K)

lemma arch_nonneg {c : ℝ} (h : 0 ≤ c) : 0 ≤ v.arch c := by
  unfold arch
  split
  · exact h
  · exact le_rfl

end Emb

end

namespace Emb

/-! ## A linear summation functional -/

open Filter Topology

section
variable {ι : Type*} (l : Filter ι) [l.NeBot]

lemma limLinear_eq {f : ι → ℝ} {x : ℝ} (h : Tendsto f l (𝓝 x)) : limLinear l f = x :=
  (exists_limLinear l).choose_spec _ _ h

lemma limLinear_mem (U : Ultrafilter ι) {f : ι → ℝ} {S : Set ℝ} (hS : IsCompact S)
    (h : ∀ i, f i ∈ S) : limLinear (U : Filter ι) f ∈ S := by
  obtain ⟨x, hx, ht⟩ := hS.ultrafilter_le_nhds' (U.map f)
    (show ∀ᶠ i in (U : Filter ι), f i ∈ S from .of_forall h)
  rw [limLinear_eq _ (x := x) ht]
  exact hx

end

/-! ## Restricting embeddings -/

open scoped BigOperators

/-! ## Local mean via finite subextensions -/

variable (K : Type*) [Field K] [CharZero K]

namespace Stage

variable {K}

variable [Algebra.IsAlgebraic ℚ K]
variable (s : Stage K) {A : Type*} [Field A] [IsAlgClosed A]

variable [CharZero A]

lemma approx_mem_Icc {f : (K →+* A) → ℝ} {a b : ℝ}
    (h : ∀ σ, f σ ∈ Set.Icc a b) : s.approx f ∈ Set.Icc a b :=
  ⟨Finset.le_expect Finset.univ_nonempty (fun _ _ ↦ (h _).1),
   Finset.expect_le Finset.univ_nonempty (fun _ _ ↦ (h _).2)⟩

end Stage

variable [Algebra.IsAlgebraic ℚ K]

variable {K} {p : Option Nat.Primes}

lemma localMean_mem_Icc {f : (K →+* closureAt p) → ℝ} {a b : ℝ}
    (h : ∀ σ, f σ ∈ Set.Icc a b) : localMean K p f ∈ Set.Icc a b :=
  limLinear_mem _ isCompact_Icc (fun s : Stage K ↦ s.approx_mem_Icc h)

/-! ## Global mean -/

lemma contribution_apply (p : Option Nat.Primes) (f : Emb K → ℝ) :
    contribution p f = localMean K p (fun σ ↦ f ⟨p, σ⟩) := rfl

lemma mean_eq_of_hasSum {f : Emb K → ℝ} {x : ℝ}
    (h : HasSum (fun p ↦ contribution p f) x) : mean K f = x := by
  rw [mean, LinearMap.comp_apply]
  apply limLinear_eq
  exact (show Tendsto (fun s : Finset _ ↦ ∑ p ∈ s, contribution p f) atTop (𝓝 x)
    from h).congr (fun s ↦ (LinearMap.sum_apply ..).symm)

end Emb
end OAI.NumberTheory.Transcendence.Arith
end
end

section
-- module Solutions.OAIQ840LP.Transcendence_Arith_Adelic_Basic
attribute [-instance] _root_.OAI.NumberTheory.Transcendence.Arith.Dioph.isAlgebraic_algebraicClosure_rat _root_.OAI.NumberTheory.Transcendence.numberField_bot _root_.OAI.NumberTheory.Transcendence.numberField_map _root_.OAI.NumberTheory.Transcendence.numberField_sup _root_.OAI.NumberTheory.Transcendence.zhatFact
attribute [-simp] _root_.MvPolynomial.coeff_monomial_apply _root_.MvPolynomial.coeff_zero_apply _root_.OAI.NumberTheory.Transcendence.Arith.Emb.base_galois _root_.OAI.NumberTheory.Transcendence.Arith.Emb.base_place _root_.OAI.NumberTheory.Transcendence.Arith.Emb.logs_zero _root_.OAI.NumberTheory.Transcendence.Arith.Emb.place_abv
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

/-!
# Basic properties of adèlic embeddings and mean

* `light` calculus: the class of place costs dominated by summable functions of
  the place downstairs.
* `light.hasSum`: the global mean is the sum of local means on that class.
* `mean_mono`: monotonicity on that class.
* `mean_arch` and more generally mean of costs supported at one rational place.
* `mean_comap`: mean of a restriction from a number field.
-/

section
noncomputable section

namespace OAI.NumberTheory.Transcendence.Arith.Emb

variable {K L : Type*} [Field K] [Field L]

/-! ## Domination -/

section

variable {ι : Type*} {f g : Emb K → ℝ}

lemma light_of_supported (p : Option Nat.Primes) (c : ℝ) (hb : ∀ v, |f v| ≤ c)
    (h : ∀ v, v.base ≠ p → f v = 0) : light f := by
  refine ⟨(fun q ↦ if q = p then c else 0), ?_, ?_⟩
  · exact (hasSum_single p (fun q hq ↦ ite_eq_right hq)).summable
  · intro v
    beta_reduce
    split
    · exact hb v
    · rename_i hv
      rw [h v hv, abs_zero]

lemma light_arch (c : ℝ) : light (fun v : Emb K ↦ v.arch c) := by
  refine light_of_supported none |c| ?_ (fun _ h ↦ ite_eq_right h)
  intro v
  unfold arch
  split
  · exact le_rfl
  · simp

end

/-! ## Positivity of the mean -/

section

variable [CharZero K] [Algebra.IsAlgebraic ℚ K] {p : Option Nat.Primes}

section

variable {f g : (K →+* closureAt p) → ℝ}

@[simp] lemma localMean_const (a : ℝ) : localMean K p (fun _ ↦ a) = a :=
  let h := localMean_mem_Icc (p := p) (K := K) (f := fun _ ↦ a) (fun _ ↦ ⟨le_rfl, le_rfl⟩)
  le_antisymm h.2 h.1

end

variable {f g : Emb K → ℝ}

lemma mean_eq_of_supported (p : Option Nat.Primes) (h : ∀ v, v.base ≠ p → f v = 0) :
    mean K f = localMean K p (fun σ ↦ f ⟨p, σ⟩) := by
  rw [← contribution_apply]
  refine mean_eq_of_hasSum (hasSum_single p (fun q hq ↦ ?_))
  rw [contribution_apply, show (fun σ ↦ f ⟨q, σ⟩) = 0 from funext (fun _ ↦ h _ hq), map_zero]

@[simp] lemma mean_arch (c : ℝ) : mean K (fun v ↦ v.arch c) = c := by
  rw [mean_eq_of_supported (f := fun v : Emb K ↦ v.arch c) none (fun _ h ↦ ite_eq_right h)]
  exact localMean_const c

/-! Linearity lemmas in lambda style -/

end

/-! ## Embeddings specified into completed fields -/

end OAI.NumberTheory.Transcendence.Arith.Emb
end
end
end

section
-- module Solutions.OAIQ840LP.Transcendence_Arith_AlgHeight_Int
attribute [-instance] _root_.OAI.NumberTheory.Transcendence.Arith.Dioph.isAlgebraic_algebraicClosure_rat _root_.OAI.NumberTheory.Transcendence.Arith.PPlace.instNonempty _root_.OAI.NumberTheory.Transcendence.Arith.instCharZeroClosureAt _root_.OAI.NumberTheory.Transcendence.Arith.instCharZeroCompletedAt _root_.OAI.NumberTheory.Transcendence.Mobile.Layout.instNonemptyCarry _root_.OAI.NumberTheory.Transcendence.Tensor.Layout.instNonemptyLeg _root_.OAI.NumberTheory.Transcendence.numberField_bot _root_.OAI.NumberTheory.Transcendence.numberField_map _root_.OAI.NumberTheory.Transcendence.numberField_sup _root_.OAI.NumberTheory.Transcendence.zhatFact
attribute [-simp] _root_.MvPolynomial.coeff_monomial_apply _root_.MvPolynomial.coeff_zero_apply
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

/-!
# Affine height of integer entries
-/

section
noncomputable section
set_option autoImplicit false

namespace OAI.NumberTheory.Transcendence.Arith

open Real NumberField

variable {ι : Type*}

private theorem logHeight_intCast {F : Type*} [Field F] [NumberField F]
    (x : ι → ℤ) (i : ι) (hi : x i = 1) :
    Height.logHeight (fun j => (x j : F)) =
      Module.finrank ℚ F * log (⨆ j, ‖x j‖) := by
  have hx : (fun j => (x j : F)) ≠ 0 := by intro h; simpa [hi] using congrFun h i
  have : Nonempty ι := ⟨i⟩
  have hna (v : FinitePlace F) : (⨆ j, v (x j : F)) = 1 := by
    have hv : IsNonarchimedean (v ·) := FinitePlace.add_le v
    have hb (j : ι) : v (x j : F) ≤ 1 := by
      have hnat : ∀ n : ℕ, v (n : F) ≤ 1 := fun n => by
        induction n with
        | zero => simp
        | succ n ih =>
          push_cast
          exact (hv _ _).trans (max_le ih (by simp))
      obtain ⟨a, h | h⟩ := Int.eq_nat_or_neg (x j) <;> simp [h, hnat]
    refine le_antisymm (ciSup_le hb) ?_
    have H : BddAbove (Set.range (fun j => v (x j : F))) :=
      ⟨1, by rintro _ ⟨j, rfl⟩; exact hb j⟩
    simpa [hi] using le_ciSup H i
  rw [Height.logHeight_eq_log_mulHeight, NumberField.mulHeight_eq hx]
  rw [finprod_eq_one_of_forall_eq_one hna, mul_one]
  simp only [InfinitePlace.map_intCast, Finset.prod_pow_eq_pow_sum,
    InfinitePlace.sum_mult_eq, Real.log_pow]

variable (K : Type*) [Field K] [CharZero K]

private lemma adjoin_intCast (x : ι → ℤ) :
    IntermediateField.adjoin ℚ (Set.range fun j => (x j : K)) = ⊥ := by
  rw [eq_bot_iff, IntermediateField.adjoin_le_iff]
  rintro _ ⟨j, rfl⟩
  exact IntermediateField.intCast_mem _ _

theorem jointDegree_intCast (x : ι → ℤ) : jointDegree (fun j => (x j : K)) = 1 := by
  rw [jointDegree, adjoin_intCast, IntermediateField.finrank_bot]

theorem projectiveHeight_intCast_of_one {x : ι → ℤ} (hx : (Set.range x).Finite)
    (i : ι) (hi : x i = 1) :
    projectiveHeight (fun j => (x j : K)) = log (⨆ j, ‖x j‖) := by
  let F := IntermediateField.adjoin ℚ (Set.range fun j => (x j : K))
  have fd : FiniteDimensional ℚ F := by unfold F; rw [adjoin_intCast]; infer_instance
  have : NumberField F := @NumberField.mk _ _ _ fd
  rw [projectiveHeight]
  have hx' : (Set.range fun j => (x j : K)).Finite := by
    simpa [← Set.range_comp] using! hx.image (Int.cast : ℤ → K)
  rw [dite_eq_left ⟨hx', this⟩, jointDegree_intCast]
  change Height.logHeight (fun j => (x j : F)) / _ = _
  have hf : Module.finrank ℚ F = 1 := jointDegree_intCast K x
  rw [logHeight_intCast x i hi, hf, Nat.cast_one, div_one, one_mul]

theorem affineHeight_intCast {x : ι → ℤ} (hx : (Set.range x).Finite) :
    affineHeight (fun i => (x i : K)) = log (max 1 (⨆ i, ‖x i‖)) := by
  let y (i : Option ι) := i.elim 1 x
  have hy : (Set.range y).Finite :=
    (hx.insert 1).subset (by rintro _ ⟨(_|i), rfl⟩; exact .inl rfl; exact .inr ⟨_, rfl⟩)
  rw [affineHeight, show (fun i : Option ι => i.elim 1 (fun j => (x j : K))) =
    (fun i => (y i : K)) by ext (_|i) <;> simp [y]]
  rw [projectiveHeight_intCast_of_one K hy none rfl]
  congr 1
  have hx' : BddAbove (Set.range fun i => ‖x i‖) := by
    simpa only [← Set.range_comp] using! (hx.image norm).bddAbove
  have hy' : BddAbove (Set.range fun i => ‖y i‖) := by
    simpa only [← Set.range_comp] using! (hy.image norm).bddAbove
  have h1 : (1 : ℝ) ≤ ⨆ i, ‖y i‖ := by simpa [y] using le_ciSup hy' none
  refine le_antisymm (ciSup_le ?_)
    (max_le h1 (Real.iSup_le (fun i => le_ciSup hy' (some i)) (zero_le_one.trans h1)))
  rintro (_|i)
  · simp [y]
  exact (le_ciSup hx' i).trans (le_max_right ..)

theorem affineHeight_intCast_le {x : ι → ℤ} {H : ℝ} (hH : 0 ≤ H)
    (hx : ∀ i, ‖x i‖ ≤ exp H) : affineHeight (fun i => (x i : K)) ≤ H := by
  have hf : (Set.range x).Finite :=
    (isCompact_closedBall (0 : ℤ) (exp H)).finite_of_discrete.subset (by
      rintro _ ⟨i, rfl⟩; simpa using hx i)
  rw [affineHeight_intCast K hf, Real.log_le_iff_le_exp (by positivity)]
  exact max_le (Real.one_le_exp hH) (Real.iSup_le hx (exp_pos _).le)

end OAI.NumberTheory.Transcendence.Arith
end
end
end

section
-- module Solutions.OAIQ840LP.Transcendence_Arith_Galois
attribute [-instance] _root_.OAI.NumberTheory.Transcendence.Arith.Dioph.isAlgebraic_algebraicClosure_rat _root_.OAI.NumberTheory.Transcendence.Arith.Emb.Stage.instNumberFieldSubtypeMemIntermediateFieldRatField _root_.OAI.NumberTheory.Transcendence.Arith.instCharZeroClosureAt _root_.OAI.NumberTheory.Transcendence.Arith.instCharZeroCompletedAt _root_.OAI.NumberTheory.Transcendence.Arith.instIsProbabilityMeasureGQHaarGQ _root_.OAI.NumberTheory.Transcendence.Arith.instNormedAlgebraClosureAtCompletedAt _root_.OAI.NumberTheory.Transcendence.zhatFact
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

/-!
# Absolute Galois groups

`GQ` is the Galois group of the algebraic numbers inside `ℂ`, with its Krull topology.
`GK K` is the subgroup fixing the algebraic numbers in a field `K` inside `ℂ`.

This file provides a few reusable lemmas about the topology and a convenience API for the
interaction between `IntermediateField ℚ ℂ` and `IntermediateField ℚ qbar`.

For the `.instances` diamond between the `Algebra ℚ _` instances on intermediate fields,
`attribute [local implicit_reducible] RingHom.codRestrict Rat.castHom` may help.
-/

section
noncomputable section

open IntermediateField Filter
open scoped Topology

set_option backward.isDefEq.respectTransparency false

namespace OAI.NumberTheory.Transcendence

/-! ### The Krull topology -/

section Krull

variable {F E : Type*} [Field F] [Field E] [Algebra F E]

theorem eventually_krull_apply_eq {x : E} (hx : IsAlgebraic F x)
    (g : Gal(E/F)) : ∀ᶠ h : Gal(E/F) in 𝓝 g, h x = g x := by
  let L := adjoin F {x}
  have : FiniteDimensional F L := adjoin.finiteDimensional hx.isIntegral
  have ht : Tendsto (fun h => g⁻¹ * h) (𝓝 g) (𝓝 1) := by
    simpa only [inv_mul_cancel] using
      (continuous_id'.const_mul g⁻¹).tendsto g
  filter_upwards [ht.eventually (L.fixingSubgroup_isOpen.mem_nhds (L.fixingSubgroup.one_mem))]
    with h hh
  have hfix : g.symm (h x) = x :=
    (L.mem_fixingSubgroup_iff _).mp hh x (mem_adjoin_simple_self F x)
  exact g.symm.injective (by rw [hfix, g.symm_apply_apply])

end Krull

/-! ### Global groups -/

variable (K : IntermediateField ℚ ℂ)

/-! ### Number fields inside `ℂ` -/

section Finite

variable [NumberField K]

theorem isOpen_GK : IsOpen (GK K : Set GQ) := fixingSubgroup_isOpen _

theorem index_GK : (GK K).index = Module.finrank ℚ K :=
  ((equivQPart K).toLinearEquiv.finrank_eq.trans
    (IntermediateField.finrank_eq_fixingSubgroup_index qbar (qPart K))).symm

instance finiteIndex_GK : (GK K).FiniteIndex where
  index_ne_zero := by rw [index_GK]; exact Module.finrank_pos.ne'

end Finite

/-- Every open subgroup is some `GK`. -/
theorem exists_GK_eq (U : Subgroup GQ) (h : IsOpen (U : Set GQ)) :
    ∃ L : IntermediateField ℚ ℂ, NumberField L ∧ GK L = U := by
  let L := fixedField U
  have he : L.fixingSubgroup = U :=
    InfiniteGalois.fixingSubgroup_fixedField ⟨U, U.isClosed_of_isOpen h⟩
  have hf : FiniteDimensional ℚ L :=
    (InfiniteGalois.isOpen_iff_finite L).mp (by rw [he]; exact h)
  have : NumberField L := NumberField.of_module_finite ℚ _
  exact ⟨L.map qbar.val, inferInstance, (GK_map L).trans he⟩

end OAI.NumberTheory.Transcendence
end
end
end

section
-- module Solutions.OAIQ840LP.Transcendence_Arith_Often
attribute [-instance] _root_.OAI.NumberTheory.Transcendence.Arith.Dioph.isAlgebraic_algebraicClosure_rat _root_.OAI.NumberTheory.Transcendence.Arith.instCharZeroClosureAt _root_.OAI.NumberTheory.Transcendence.Arith.instCharZeroCompletedAt _root_.OAI.NumberTheory.Transcendence.Arith.instNormedAlgebraClosureAtCompletedAt _root_.OAI.NumberTheory.Transcendence.zhatFact
attribute [-simp] _root_.MvPolynomial.coeff_monomial_apply _root_.MvPolynomial.coeff_zero_apply _root_.OAI.NumberTheory.Transcendence.Arith.Emb.base_galois _root_.OAI.NumberTheory.Transcendence.Mobile.family_label _root_.OAI.NumberTheory.Transcendence.PadicLogarithms.LogData.alpha_ne_zero _root_.OAI.NumberTheory.Transcendence.PadicLogarithms.LogData.gal_alpha _root_.OAI.NumberTheory.Transcendence.PadicLogarithms.LogData.kum_level_zero _root_.OAI.NumberTheory.Transcendence.PadicLogarithms.LogData.kum_one _root_.OAI.NumberTheory.Transcendence.PadicLogarithms.LogData.root_ne_zero _root_.OAI.NumberTheory.Transcendence.PadicLogarithms.LogData.root_pow _root_.OAI.NumberTheory.Transcendence.PadicLogarithms.LogData.zero_alpha _root_.OAI.NumberTheory.Transcendence.PadicLogarithms.LogData.zero_kum _root_.OAI.NumberTheory.Transcendence.PadicLogarithms.LogData.zero_root _root_.OAI.NumberTheory.Transcendence.PadicLogarithms.Torus.zero_alpha _root_.OAI.NumberTheory.Transcendence.PadicLogarithms.Torus.zero_beta _root_.OAI.NumberTheory.Transcendence.mem_logSpace _root_.OAI.NumberTheory.Transcendence.tateChar_ne_zero _root_.OAI.NumberTheory.Transcendence.tateChar_one _root_.OAI.NumberTheory.Transcendence.tateChar_pow _root_.OAI.NumberTheory.Transcendence.tateRoot_ne_zero _root_.OAI.NumberTheory.Transcendence.tateRoot_pow
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

/-!
# Positive proportions of Galois conjugates

`Often δ P` says that a property holds for all members of some clopen set of the
absolute Galois group of Haar mass at least `δ`. This formulation (as opposed to
requiring only an outer measure bound) facilitates product formula arguments with
arbitrary extensions of averaging on cylinders.
-/

section
noncomputable section
namespace OAI.NumberTheory.Transcendence.Arith

open MeasureTheory


open scoped Often

namespace Often

variable {δ δ' : ℝ} {P P' : GQ → Prop}

lemma mono (h : Often δ P) (hδ : δ' ≤ δ) (hp : ∀ g, P g → P' g) : Often δ' P' :=
  let ⟨s, hs, hle, h⟩ := h
  ⟨s, hs, hδ.trans hle, fun g hg => hp g (h g hg)⟩

lemma mass_subgroup (H : Subgroup GQ) (hH : IsOpen (H : Set GQ)) :
    haarGQ.real H = (H.index : ℝ)⁻¹ := by
  have : H.FiniteIndex := by
    obtain ⟨K, _, rfl⟩ := exists_GK_eq H hH
    first | (set_option synthInstance.maxHeartbeats 20000 in infer_instance) | exact Measure.isProbabilityMeasure_map (by first | fun_prop | assumption | (apply Measurable.aemeasurable; solve_by_elim) | (apply Continuous.aemeasurable; solve_by_elim) | (apply MeasureTheory.MeasurePreserving.aemeasurable; solve_by_elim) | (apply MeasureTheory.Measure.QuasiMeasurePreserving.aemeasurable; solve_by_elim) | exact (continuous_eval_const _).aemeasurable | (apply Measurable.aemeasurable; measurability) | measurability)
  apply eq_inv_of_mul_eq_one_right
  simpa [Measure.real_def] using congrArg ENNReal.toReal
    (MeasureTheory.Subgroup.index_mul_measure H hH.measurableSet haarGQ)

lemma subgroup (H : Subgroup GQ) (hH : IsOpen (H : Set GQ)) :
    Often ((H.index : ℝ)⁻¹) (· ∈ H) :=
  ⟨H, ⟨H.isClosed_of_isOpen hH, hH⟩, (mass_subgroup H hH).ge, fun _ => id⟩

lemma fixing (K : IntermediateField ℚ ℂ) [NumberField K] :
    Often ((Module.finrank ℚ K : ℝ)⁻¹) (· ∈ GK K) := by
  rw [← index_GK]
  exact subgroup _ (isOpen_GK K)

end Often

end OAI.NumberTheory.Transcendence.Arith
end
end
end

section
-- module Solutions.OAIQ840LP.Transcendence_MatrixApprox_Basic
attribute [-instance] _root_.OAI.NumberTheory.Transcendence.Arith.Dioph.isAlgebraic_algebraicClosure_rat _root_.OAI.NumberTheory.Transcendence.numberField_bot _root_.OAI.NumberTheory.Transcendence.numberField_map _root_.OAI.NumberTheory.Transcendence.numberField_sup _root_.OAI.NumberTheory.Transcendence.zhatFact
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

/-!
# Elementary matrix-approximation lemmas

See `Near.mul` for a product rule that only needs norm bounds on
one side of both approximations, e.g., `A` and `B` but not `A'` or `B'`.
-/

section

noncomputable section

namespace OAI.NumberTheory.Transcendence.MatrixApprox

open Matrix
open Real (exp log)

variable {m n p q ι K : Type*} {r s a b : ℝ} {A A' B B' : Matrix m n K}

section small

variable [NormedField K]

namespace MatSmall

theorem mono (h : MatSmall a A) (hab : a ≤ b) : MatSmall b A :=
  fun i j => (h i j).trans (Real.exp_le_exp.mpr hab)

theorem mul [Fintype n] {B : Matrix n p K}
    (h : MatSmall a A) (h' : MatSmall b B) :
    MatSmall (a+b + log (Fintype.card n)) (A*B) := by
  intro i j; rw [Matrix.mul_apply]
  exact norm_sum_le_exp (fun k => norm_mul_le_exp (h i k) (h' k j))

end MatSmall
end small

end OAI.NumberTheory.Transcendence.MatrixApprox
end
end
end

section
-- module Solutions.OAIQ840LP.Transcendence_Mobile_Graph
attribute [-instance] _root_.OAI.NumberTheory.Transcendence.Arith.Dioph.isAlgebraic_algebraicClosure_rat _root_.OAI.NumberTheory.Transcendence.Arith.instCharZeroClosureAt _root_.OAI.NumberTheory.Transcendence.Arith.instCharZeroCompletedAt _root_.OAI.NumberTheory.Transcendence.Arith.instFintypePPlace _root_.OAI.NumberTheory.Transcendence.Mobile.Layout.deg_pos _root_.OAI.NumberTheory.Transcendence.Mobile.Layout.instCoeConfig _root_.OAI.NumberTheory.Transcendence.Mobile.Layout.instNeZeroNatN _root_.OAI.NumberTheory.Transcendence.Mobile.Layout.k_pos _root_.OAI.NumberTheory.Transcendence.zhatFact
attribute [-simp] _root_.OAI.NumberTheory.Transcendence.Arith.Emb.base_galois _root_.OAI.NumberTheory.Transcendence.Mobile.Layout.Alignment.aff_dress _root_.OAI.NumberTheory.Transcendence.Mobile.Layout.Alignment.change_fst _root_.OAI.NumberTheory.Transcendence.Mobile.Layout.Alignment.change_snd _root_.OAI.NumberTheory.Transcendence.Mobile.Layout.Alignment.perm_dress _root_.OAI.NumberTheory.Transcendence.Mobile.Layout.reduce_vals _root_.OAI.NumberTheory.Transcendence.PadicLogarithms.LogData.alpha_ne_zero _root_.OAI.NumberTheory.Transcendence.PadicLogarithms.LogData.gal_alpha _root_.OAI.NumberTheory.Transcendence.PadicLogarithms.LogData.kum_level_zero _root_.OAI.NumberTheory.Transcendence.PadicLogarithms.LogData.kum_one _root_.OAI.NumberTheory.Transcendence.PadicLogarithms.LogData.root_ne_zero _root_.OAI.NumberTheory.Transcendence.PadicLogarithms.LogData.root_pow _root_.OAI.NumberTheory.Transcendence.PadicLogarithms.LogData.zero_alpha _root_.OAI.NumberTheory.Transcendence.PadicLogarithms.LogData.zero_kum _root_.OAI.NumberTheory.Transcendence.PadicLogarithms.LogData.zero_root _root_.OAI.NumberTheory.Transcendence.PadicLogarithms.Torus.zero_alpha _root_.OAI.NumberTheory.Transcendence.PadicLogarithms.Torus.zero_beta _root_.OAI.NumberTheory.Transcendence.mem_logSpace _root_.OAI.NumberTheory.Transcendence.tateChar_ne_zero _root_.OAI.NumberTheory.Transcendence.tateChar_one _root_.OAI.NumberTheory.Transcendence.tateChar_pow _root_.OAI.NumberTheory.Transcendence.tateRoot_ne_zero _root_.OAI.NumberTheory.Transcendence.tateRoot_pow
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

/-!
# Hyperplane samples

A family of sample data for the mobile sensor. At each label we want to
allow the full range of de Rham inputs in a hyperplane kernel. The
hyperplane can itself be parametrized, but by common parameters across
all samples (useful in the p-adic application).

`graph` is the simpler case of a single hyperplane. The main result
`exists_good_graph` says good sample behavior follows from having enough
torsion labels transverse (in an archimedean sense) to this hyperplane.
The proof transports a grid by elementary linear algebra. All size
assumptions are explicit.
-/

section
noncomputable section

namespace OAI.NumberTheory.Transcendence.Mobile

open Matrix MatrixApprox
open MvPolynomial (C X eval₂Hom)
open Real (exp log)

variable {B : Type} [Fintype B]

section Skew

variable {R S : Type*} [CommRing R] [CommRing S]

theorem dotProduct_skew (f x y : B → R) : f ⬝ᵥ skew f x y = 0 := by
  rw [skew, dotProduct_sub, dotProduct_smul, dotProduct_smul, smul_eq_mul,
      smul_eq_mul, mul_comm, sub_self]

theorem map_skew (σ : R →+* S) (f x y : B → R) :
    σ ∘ (skew f x y) = skew (σ ∘ f) (σ ∘ x) (σ ∘ y) := by
  funext i
  simp [skew, dotProduct]

theorem exists_skew_eq {K : Type*} [Field K] {f : B → K} (hf : f ≠ 0)
    {v : B → K} (hv : f ⬝ᵥ v = 0) : ∃ x y, skew f x y = v := by
  classical
  obtain ⟨i, hi : f i ≠ 0⟩ := Function.ne_iff.mp hf
  exact ⟨Pi.single i (f i)⁻¹, v, by simp [skew, hi, hv]⟩

end Skew
section Norm

variable {K : Type} [NormedField K] {r s : ℝ}

theorem norm_dot_le_exp {x y : B → K} (hx : ∀ i, ‖x i‖ ≤ exp r)
    (hy : ∀ i, ‖y i‖ ≤ exp s) :
    ‖x ⬝ᵥ y‖ ≤ exp (r + s + log (Fintype.card B)) :=
  norm_sum_le_exp fun i => norm_mul_le_exp (hx i) (hy i)

theorem norm_sub_le_exp {x y : K} (hx : ‖x‖ ≤ exp r) (hy : ‖y‖ ≤ exp s) :
    ‖x - y‖ ≤ exp (max r s + 1) :=
  sub_eq_add_neg x y ▸ norm_add_le_exp hx (by simpa only [norm_neg] using hy)

private theorem norm_mul_of_unit {x y : K} (hx : ‖x‖ ≤ exp r)
    (hy : ‖y‖ ≤ 1) : ‖x * y‖ ≤ exp r := by
  rw [norm_mul]
  exact (mul_le_of_le_one_right (norm_nonneg x) hy).trans hx

theorem norm_skew {f x y : B → K} (hf : ∀ i, ‖f i‖ ≤ exp r)
    (hx : UnitBound x) (hy : UnitBound y) (i : B) :
    ‖skew f x y i‖ ≤ exp (r + log (Fintype.card B) + 1) := by
  have h {z : B → K} (hz : UnitBound z) :=
    norm_sum_le_exp fun i => norm_mul_of_unit (hf i) (hz i)
  simpa only [max_self] using!
    norm_sub_le_exp (norm_mul_of_unit (h hx) (hy i)) (norm_mul_of_unit (h hy) (hx i))

theorem norm_skew_ultra [IsUltrametricDist K] {f x y : B → K}
    (hf : ∀ i, ‖f i‖ ≤ exp r) (hx : UnitBound x) (hy : UnitBound y) (i : B) :
    ‖skew f x y i‖ ≤ exp r := by
  have h {z : B → K} (hz : UnitBound z) : ‖f ⬝ᵥ z‖ ≤ exp r :=
    IsUltrametricDist.norm_sum_le_of_forall_le_of_nonneg (Real.exp_pos _).le fun i _ =>
      norm_mul_of_unit (hf i) (hz i)
  rw [skew, Pi.sub_apply, sub_eq_add_neg]
  refine (IsUltrametricDist.norm_add_le_max ..).trans ?_
  rw [norm_neg]
  exact max_le (norm_mul_of_unit (h hx) (hy i)) (norm_mul_of_unit (h hy) (hx i))

end Norm

variable {τ : Type} [Fintype τ]

variable {c : Config} {l : Labels B c}

section Formula
variable {F : Matrix τ B qbar} {K : Type} [Field K]
variable (σ : qbar →+* K)

private theorem family_apply (u : (family c F l).Param → K) (s : Sample B c) :
    (family c F l).atPlace σ u s =
      skew ((fun i => u (Sum.inl i)) ᵥ* F.map σ)
        (fun i => u (Sum.inr (s, false, i))) (fun i => u (Sum.inr (s, true, i))) := by
  change τ ⊕ (Sample B c × Bool × B) → K at u
  change eval₂Hom σ u ∘ skew _ _ _ = _
  rw [map_skew]
  congr 1 <;> funext i <;>
    simp only [Function.comp_apply, vecMul, dotProduct, map_apply, map_sum, map_mul,
      MvPolynomial.eval₂Hom_X', MvPolynomial.eval₂Hom_C]

theorem family_surj (l : Labels B c)
    {t : τ → K} (ht : t ᵥ* F.map σ ≠ 0) {v : Sample B c → B → K}
    (hv : ∀ s, (t ᵥ* F.map σ) ⬝ᵥ v s = 0) :
    ∃ u, (family c F l).atPlace σ u = v := by
  choose x y h using fun s => exists_skew_eq ht (hv s)
  use Sum.elim t (fun i => cond i.2.1 (y i.1 i.2.2) (x i.1 i.2.2))
  funext s
  erw [family_apply]
  exact h s

end Formula

section Size
variable {F : Matrix τ B qbar} {K : Type} [NormedField K]
variable (σ : qbar →+* K)
variable {u : (family c F l).Param → K} {r : ℝ}

theorem family_bound (hF : ∀ i j, ‖σ (F i j)‖ ≤ exp r) (hu : UnitBound u)
    (s : Sample B c) (j : B) :
    ‖(family c F l).atPlace σ u s j‖ ≤
      exp (r + log (Fintype.card τ) + log (Fintype.card B) + 1) := by
  rw [family_apply]
  refine norm_skew ?_ (fun i => hu _) (fun i => hu _) _
  intro i
  rw [vecMul, dotProduct_comm]
  exact norm_sum_le_exp fun j => norm_mul_of_unit (hF _ _) (hu _)

theorem family_bound_ultra [IsUltrametricDist K]
    (hF : ∀ i j, ‖σ (F i j)‖ ≤ exp r) (hu : UnitBound u)
    (s : Sample B c) (j : B) :
    ‖(family c F l).atPlace σ u s j‖ ≤ exp r := by
  rw [family_apply]
  refine norm_skew_ultra ?_ (fun i => hu _) (fun i => hu _) _
  intro i
  rw [vecMul, dotProduct_comm]
  exact IsUltrametricDist.norm_sum_le_of_forall_le_of_nonneg (Real.exp_pos _).le fun j _ =>
    norm_mul_of_unit (hF _ _) (hu _)

end Size

variable {f : B → qbar}

section Graph
variable {K : Type} [Field K]
variable (σ : qbar →+* K)

omit [Fintype B] in
theorem postcomp_ne_zero (hf : f ≠ 0) : σ ∘ f ≠ 0 := by
  obtain ⟨i, hi⟩ := Function.ne_iff.mp hf
  exact Function.ne_iff.mpr ⟨i, (map_ne_zero σ).mpr hi⟩

theorem graph_surj (l : Labels B c) (hf : f ≠ 0) {v : Sample B c → B → K}
    (hv : ∀ s, (σ ∘ f) ⬝ᵥ v s = 0) :
    ∃ u, (graph c f l).atPlace σ u = v := by
  have e : (1 : Unit → K) ᵥ* (replicateRow Unit f).map σ = σ ∘ f := by
    ext; simp [vecMul, dotProduct]
  refine family_surj (t := 1) σ l ?_ ?_
  · exact e ▸ postcomp_ne_zero σ hf
  · exact e ▸ hv

end Graph

variable [DecidableEq B]

theorem P_sumPoint (P : GL B ℂ) (n : ℕ) (z : B → ℂ) (x : B → ℤ) :
    P.val *ᵥ SumPoint P n z x = z + P.val *ᵥ frac n x := by
  rw [SumPoint, mulVec_add, mulVec_mulVec, Units.mul_inv, one_mulVec]

private theorem reflection {f : B → ℂ} (hf : f ≠ 0) :
    ∃ (i : B) (T : GL B ℂ), GLBound 0 T ∧
      ∀ v, f ⬝ᵥ v = (-f i) * (T.val *ᵥ v) i := by
  obtain ⟨k, hk⟩ := Function.ne_iff.mp hf
  have : Nonempty B := ⟨k⟩
  obtain ⟨i, -, hi⟩ :=
    Finset.exists_max_image Finset.univ (fun i => ‖f i‖) Finset.univ_nonempty
  simp only [Finset.mem_univ, true_implies] at hi
  have hpos : 0 < ‖f i‖ := (norm_pos_iff.mpr (show f k ≠ 0 from hk)).trans_le (hi k)
  have hn := norm_pos_iff.mp hpos
  let g := (-f i)⁻¹ • f
  have he : g i = -1 := by simp [g, hn]
  let T := updateRow 1 i g
  have ht (x) : T *ᵥ x = x + Pi.single i (g ⬝ᵥ x - x i) := by
    unfold T
    rw [updateRow_mulVec, one_mulVec]
    ext j
    by_cases h : j = i <;> simp [h]
  have ht2 : T * T = 1 := by
    apply mulVec_injective
    funext x
    rw [← mulVec_mulVec, one_mulVec]
    unfold T at ht ⊢
    rw [updateRow_mulVec, one_mulVec, ht, dotProduct_add, dotProduct_single, he]
    ext j
    by_cases h : j = i <;> simp [h]
  have hb : MatSmall 0 T := by
    intro j k
    unfold T
    rw [Real.exp_zero]
    rcases eq_or_ne j i with rfl|h
    · rw [updateRow_self]
      simp only [g, Pi.smul_apply, smul_eq_mul, norm_div, norm_neg, ← div_eq_inv_mul]
      exact (div_le_one hpos).mpr (hi k)
    · rw [updateRow_ne h, Matrix.one_apply]
      split <;> simp
  refine ⟨i, ⟨T, T, ht2, ht2⟩, ⟨hb, hb⟩, fun v => ?_⟩
  change _ = (-f i) * (T i ⬝ᵥ v)
  unfold T g
  rw [updateRow_self, smul_dotProduct, smul_eq_mul, mul_inv_cancel_left₀ (neg_ne_zero.mpr hn)]

theorem Samples.GridAligned.good {z : Samples B c} {P : GL B ℂ}
    (h : z.GridAligned P c.s c.ℓ) : z.Good P := by
  obtain ⟨u, x, M, g, h1, h2, h3, h4, h5, h6, h7⟩ := h
  exact ⟨u, x, M.val, g, h1, h2, h3, h4.1, h5, h6, h7⟩

/--
If torsion fractions can take sufficiently separated values under
the form, graph samples can give good interpolation. Indeed after
applying `P`, one can set all but one of the coordinates independently
(and with size control); in place of that last coordinate read a
normalized version of the form.
-/
theorem exists_good_graph {R r U : ℝ} {P : GL B ℂ}
    (hr : r ≤ R) (hR : 1 ≤ R) (hb : log (Fintype.card B) ≤ R)
    (hell : 10 * R ≤ c.ℓ)
    (hP : GLBound R P)
    (hf : f ≠ 0) (hfr : ∀ i, ‖refHom (f i)‖ ≤ exp R)
    (x : Fin (c.D B) → B → ℤ) (hx : ∀ j i, ‖frac c.n (x j) i‖ ≤ exp r)
    (hsep : ∀ j k, j ≠ k → exp (R - U) ≤
      ‖(refHom ∘ f) ⬝ᵥ (P.val *ᵥ frac c.n (x j)) -
       (refHom ∘ f) ⬝ᵥ (P.val *ᵥ frac c.n (x k))‖) :
    ∃ l : Labels B c,
      (∀ s, ∃ j, l s = reduce c.n (x j)) ∧ (graph c f l).GridAligned P r U := by
  obtain ⟨i, T, hT, ht⟩ := reflection (postcomp_ne_zero refHom hf)
  let z j := P.val *ᵥ frac c.n (x j)
  let a j := (T.val *ᵥ z j) i
  let grid (s : Sample B c) (k : B) := a (s k)
  let v s := (T⁻¹).val *ᵥ grid s - z (s i)
  have hv (s) : (refHom ∘ f) ⬝ᵥ v s = 0 := by
    rw [ht]
    simp [v, mulVec_sub, grid, a]
  have hz j k : ‖z j k‖ ≤ exp (3 * R) :=
    (norm_dot_le_exp (hP.1 k) (hx j)).trans (Real.exp_le_exp.mpr (by linarith only [hr, hb]))
  have ha j : ‖a j‖ ≤ exp (4 * R) :=
    (norm_dot_le_exp (hT.1 i) (hz j)).trans (Real.exp_le_exp.mpr (by linarith only [hb]))
  let l (s : Sample B c) := reduce c.n (x (s i))
  obtain ⟨u, hu⟩ := graph_surj refHom l hf hv
  refine ⟨l, (fun s => ⟨s i, rfl⟩), u, (fun s => x (s i)), T * P, (fun _ => a),
    ?_, (fun _ => rfl), (fun s => hx (s i)), ?_, ?_, ?_, ?_⟩
  · intro s k
    rw [hu]
    have h : ‖((T⁻¹).val *ᵥ grid s) k‖ ≤ exp (5 * R) :=
      (norm_dot_le_exp (y := grid s) (hT.2 k) (fun i => ha _)).trans
        (Real.exp_le_exp.mpr (by linarith only [hb]))
    refine (norm_sub_le_exp h (hz _ _)).trans (Real.exp_le_exp.mpr ?_)
    rw [max_eq_left (by linarith only [hR])]
    linarith only [hR, hell]
  · constructor
    · exact (MatSmall.mul hT.1 hP.1).mono (by linarith only [hR, hb, hell])
    · rw [_root_.mul_inv_rev]
      exact (MatSmall.mul hP.2 hT.2).mono (by linarith only [hR, hb, hell])
  · intro s k
    rw [hu, Units.val_mul, ← mulVec_mulVec, P_sumPoint]
    change (T.val *ᵥ (v s + z (s i))) k = _
    simp [v, grid]
  · intro _ j
    exact (ha _).trans (Real.exp_le_exp.mpr (by linarith only [hR, hell]))
  · intro _ j k hj
    have h := hsep j k hj
    rw [ht, ht, ← mul_sub, norm_mul, norm_neg, sub_eq_add_neg R, Real.exp_add] at h
    exact le_of_mul_le_mul_left (h.trans
      (mul_le_mul_of_nonneg_right (hfr i) (norm_nonneg _))) (Real.exp_pos _)

end OAI.NumberTheory.Transcendence.Mobile
end
end
end

section
-- module Solutions.OAIQ840LP.Transcendence_PadicLogarithms_AffRep
attribute [-instance] _root_.OAI.NumberTheory.Transcendence.Arith.Dioph.isAlgebraic_algebraicClosure_rat _root_.OAI.NumberTheory.Transcendence.numberField_bot _root_.OAI.NumberTheory.Transcendence.numberField_map _root_.OAI.NumberTheory.Transcendence.numberField_sup _root_.OAI.NumberTheory.Transcendence.zhatFact
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

/-!
# Affine representation with probes

Interface used on both sides of the logarithm argument: the mobile system works for
any representation of this type; the application uses a particular one containing
all multinomial coordinates in a box of bounded degree.
-/

section
noncomputable section
set_option autoImplicit false

namespace OAI.NumberTheory.Transcendence.PadicLogarithms

open scoped Matrix

namespace AffRep

variable {I B : Type} [Fintype B] [DecidableEq B] (A : AffRep I B)
variable {R S : Type} [CommRing R] [CommRing S]

lemma inv_gl (c : Rˣ) (a : I → R) :
    (A.gl c a)⁻¹ = A.gl c⁻¹ (-((↑(c⁻¹) : R) • a)) :=
  Units.ext rfl

lemma map_gl (f : R →+* S) (c : Rˣ) (a : I → R) :
    Matrix.GeneralLinearGroup.map f (A.gl c a) =
      A.gl (Units.map f.toMonoidHom c) (fun i => f (a i)) :=
  Units.ext (A.map_mat f c a)

end AffRep

end OAI.NumberTheory.Transcendence.PadicLogarithms
end
end
end

section
-- module Solutions.OAIQ840LP.Transcendence_PadicLogarithms_Log_Series
attribute [-instance] _root_.OAI.NumberTheory.Transcendence.Arith.Dioph.isAlgebraic_algebraicClosure_rat _root_.OAI.NumberTheory.Transcendence.numberField_bot _root_.OAI.NumberTheory.Transcendence.numberField_map _root_.OAI.NumberTheory.Transcendence.numberField_sup _root_.OAI.NumberTheory.Transcendence.zhatFact
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

/-!
# The local logarithm via a limit of powers

On the open unit disc around 1 the logarithm series equals the limit
of (x^(p^n) - 1) / p^n as n tends to infinity. We prove this directly
by the binomial formula and dominated convergence. This also makes
the homomorphism property transparent.
-/

noncomputable section
namespace PadicComplex

open Topology Filter

namespace LogTheory
variable (p : ℕ) [hp : Fact p.Prime] (K : Type*) [NormedField K]
  [NormedAlgebra ℚ_[p] K]
include p

lemma norm_p : ‖(p : K)‖ = (p : ℝ)⁻¹ := by
  rw [← map_natCast (algebraMap ℚ_[p] K), norm_algebraMap', Padic.norm_p]

end LogTheory
end PadicComplex
end
end

section
-- module Solutions.OAIQ840LP.Transcendence_PadicLogarithms_Log_Basic
attribute [-instance] _root_.OAI.NumberTheory.Transcendence.Arith.Dioph.isAlgebraic_algebraicClosure_rat _root_.OAI.NumberTheory.Transcendence.numberField_bot _root_.OAI.NumberTheory.Transcendence.numberField_map _root_.OAI.NumberTheory.Transcendence.numberField_sup _root_.OAI.NumberTheory.Transcendence.zhatFact
attribute [-simp] _root_.MvPolynomial.coeff_monomial_apply _root_.MvPolynomial.coeff_zero_apply
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

/-!
# Existence and uniqueness of the logarithm

The local logarithm extends by Baer's criterion; uniqueness in Cp
uses approximation by balanced powers.
-/

noncomputable section
namespace PadicComplex
open LogTheory

variable {K : Type*} [NormedField K]

namespace IsLog

variable {p : ℕ} {f : K → K} (hf : IsLog p f)
include hf

lemma one : f 1 = 0 := by
  simpa using (hf.mul (one_ne_zero : (1 : K) ≠ 0) one_ne_zero)

lemma pow (x : K) (n : ℕ) : f (x^n) = n * f x := by
  induction n with
  | zero => simp [hf.one]
  | succ n ih =>
    by_cases hx : x = 0
    · simp [hx, hf.at_zero]
    rw [pow_succ, hf.mul (pow_ne_zero _ hx) hx, ih, Nat.cast_succ, add_mul, one_mul]

lemma inv (x : K) : f x⁻¹ = -f x := by
  by_cases hx : x = 0
  · simp [hx, hf.at_zero]
  rw [eq_neg_iff_add_eq_zero, ← hf.mul (inv_ne_zero hx) hx, inv_mul_cancel₀ hx, hf.one]

end IsLog

end PadicComplex

open PadicComplex PadicComplex.LogTheory
end
end

section
-- module Solutions.OAIQ840LP.Transcendence_PadicLogarithms_Log_Exp
attribute [-instance] _root_.OAI.NumberTheory.Transcendence.Arith.Dioph.isAlgebraic_algebraicClosure_rat _root_.OAI.NumberTheory.Transcendence.Arith.PPlace.instNonempty _root_.OAI.NumberTheory.Transcendence.Arith.instCharZeroClosureAt _root_.OAI.NumberTheory.Transcendence.Arith.instCharZeroCompletedAt _root_.OAI.NumberTheory.Transcendence.Arith.instCompleteSpaceCompletedAt _root_.OAI.NumberTheory.Transcendence.Arith.instFintypePPlace _root_.OAI.NumberTheory.Transcendence.Arith.instNontriviallyNormedFieldClosureAt _root_.OAI.NumberTheory.Transcendence.Arith.instNontriviallyNormedFieldCompletedAt _root_.OAI.NumberTheory.Transcendence.Arith.instNormedAlgebraClosureAtCompletedAt _root_.OAI.NumberTheory.Transcendence.Mobile.Layout.instNonemptyCarry _root_.OAI.NumberTheory.Transcendence.Tensor.Layout.instNonemptyLeg _root_.OAI.NumberTheory.Transcendence.numberField_bot _root_.OAI.NumberTheory.Transcendence.numberField_map _root_.OAI.NumberTheory.Transcendence.numberField_sup _root_.OAI.NumberTheory.Transcendence.zhatFact
attribute [-simp] _root_.MvPolynomial.coeff_monomial_apply _root_.MvPolynomial.coeff_zero_apply
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

/-!
# Exponential and logarithm

We verify the exponential series' exact convergence disc
(Cp, and normed extensions of Qp), and prove norm estimates
and the inverse relationship between exponential and logarithm.
-/

noncomputable section

namespace PadicComplex

open Filter NormedSpace Topology

variable (p : ℕ) [hp : Fact p.Prime]

include hp in
private lemma p_real : 1 < (p : ℝ) := by exact_mod_cast hp.out.one_lt

lemma expRadius_pos : 0 < expRadius p :=
  Real.rpow_pos_of_pos (zero_lt_one.trans (p_real p)) _

lemma expRadius_lt_one : expRadius p < 1 :=
  Real.rpow_lt_one_of_one_lt_of_neg (p_real p)
    (div_neg_of_neg_of_pos (by norm_num) (sub_pos.mpr (p_real p)))

lemma expRadius_pow : expRadius p ^ (p-1) = (p : ℝ)⁻¹ := by
  rw [expRadius, ← Real.rpow_mul_natCast (by positivity), Nat.cast_sub hp.out.one_le,
    Nat.cast_one, div_mul_cancel₀ _ (sub_pos.mpr (p_real p)).ne', Real.rpow_neg_one]

lemma inv_p_le_expRadius : (p : ℝ)⁻¹ ≤ expRadius p := by
  rw [← expRadius_pow]
  exact pow_le_of_le_one (expRadius_pos p).le (expRadius_lt_one p).le
    (Nat.sub_pos_of_lt hp.out.one_lt).ne'

namespace LogTheory
variable (K : Type*) [NormedField K] [NormedAlgebra ℚ_[p] K]

private lemma norm_factorial (n : ℕ) :
    ‖(n.factorial : K)‖ = expRadius p ^ ((p-1) * padicValNat p n.factorial) := by
  rw [norm_natCast p K n.factorial_pos, pow_mul, expRadius_pow, inv_pow]

lemma le_norm_factorial (n : ℕ) :
    expRadius p ^ (n-1) ≤ ‖(n.factorial : K)‖ := by
  obtain rfl | hn := eq_or_ne n 0
  · simp
  rw [norm_factorial p]
  exact pow_le_pow_of_le_one (expRadius_pos p).le (expRadius_lt_one p).le
    (Nat.le_sub_one_of_lt (sub_one_mul_padicValNat_factorial_lt_of_ne_zero p hn))

lemma le_radius :
    ENNReal.ofReal (expRadius p) ≤ (expSeries ℚ_[p] K).radius := by
  change ((expRadius p).toNNReal : ENNReal) ≤ _
  refine FormalMultilinearSeries.le_radius_of_bound _ 1 fun n => ?_
  rw [expSeries_eq_ofScalars, FormalMultilinearSeries.ofScalars_norm, norm_inv,
    Real.coe_toNNReal _ (expRadius_pos p).le, ← div_eq_inv_mul]
  have hp' := expRadius_pos p
  exact div_le_one_of_le₀
    ((pow_le_pow_of_le_one hp'.le (expRadius_lt_one p).le
      (Nat.sub_le n 1)).trans (le_norm_factorial p _ n))
    (norm_nonneg _)

variable {p K}

lemma mem_exp_ball {x : K} (hx : ‖x‖ < expRadius p) :
    x ∈ Metric.eball 0 (expSeries ℚ_[p] K).radius := by
  rw [Metric.mem_eball, edist_dist, dist_zero_right]
  exact lt_of_lt_of_le ((ENNReal.ofReal_lt_ofReal_iff (expRadius_pos p)).mpr hx)
    (le_radius p K)

variable [CompleteSpace K]

lemma hasSum_exp {x : K} (hx : ‖x‖ < expRadius p) :
    HasSum (fun n : ℕ => x^n / (n.factorial : K)) (exp x) :=
  expSeries_div_hasSum_exp_of_mem_ball _ x (mem_exp_ball hx)

lemma exp_add {x y : K} (hx : ‖x‖ < expRadius p) (hy : ‖y‖ < expRadius p) :
    exp (x+y) = exp x * exp y :=
  exp_add_of_mem_ball (mem_exp_ball hx) (mem_exp_ball hy)
variable [IsUltrametricDist K]

omit [CompleteSpace K] [NormedAlgebra ℚ_[p] K] hp in
private lemma nat_mul_close {x : K} (hx : ‖x‖ < expRadius p) (m : ℕ) :
    ‖(m : K)*x‖ < expRadius p := by
  rw [norm_mul]
  exact (mul_le_of_le_one_left (norm_nonneg x)
    (IsUltrametricDist.norm_natCast_le_one K m)).trans_lt hx

lemma exp_nat_mul {x : K} (hx : ‖x‖ < expRadius p) (m : ℕ) :
    exp ((m : K)*x) = exp x ^ m := by
  induction m with
  | zero => simp
  | succ m ih =>
    rw [Nat.cast_succ, add_mul, one_mul, exp_add (nat_mul_close hx m) hx, ih, pow_succ]

section
omit [CompleteSpace K] [NormedAlgebra ℚ_[p] K]

lemma norm_hasSum_le {f : ℕ → K} {y : K} (hf : HasSum f y)
    {r : ℝ} (hr : 0 ≤ r) (hb : ∀ n, ‖f n‖ ≤ r) : ‖y‖ ≤ r := by
  refine le_of_tendsto' hf.tendsto_sum_nat.norm fun n => ?_
  induction n with
  | zero => simpa
  | succ n ih =>
    rw [Finset.sum_range_succ]
    exact (IsUltrametricDist.norm_add_le_max ..).trans (max_le ih (hb n))

omit [IsUltrametricDist K] in
private lemma error_le {x : K} (hx : ‖x‖ < expRadius p)
    (n : ℕ) {d : K} (hd : expRadius p ^ (n+1) ≤ ‖d‖) :
    ‖x‖^(n+2) / ‖d‖ ≤ ‖x‖^2 / expRadius p := by
  have hp' := expRadius_pos p
  rw [div_le_div_iff₀ ((pow_pos hp' _).trans_le hd) hp', pow_add, mul_comm (‖x‖^n), mul_assoc]
  refine mul_le_mul_of_nonneg_left (le_trans ?_ hd) (sq_nonneg _)
  rw [pow_succ]
  gcongr

private lemma norm_of_quadratic {x z : K} (hx : ‖x‖ < expRadius p)
    (hz : ‖z-x‖ ≤ ‖x‖^2 / expRadius p) : ‖z‖ = ‖x‖ := by
  by_cases h : x = 0
  · simpa [h] using hz
  refine norm_eq_of_sub_lt (hz.trans_lt ?_)
  rw [div_lt_iff₀ (expRadius_pos p), sq]
  gcongr
end

lemma norm_exp_error {x : K} (hx : ‖x‖ < expRadius p) :
    ‖exp x - 1 - x‖ ≤ ‖x‖^2 / expRadius p := by
  have h0 := LogTheory.hasSum_exp hx
  have h := (hasSum_nat_add_iff' (f := fun n => x^n / (n.factorial : K)) 2).mpr h0
  simp [Finset.sum_range_succ, ← sub_sub] at h
  refine norm_hasSum_le h (div_nonneg (sq_nonneg _) (expRadius_pos p).le) fun n => ?_
  rw [norm_div, norm_pow]
  exact error_le hx n (le_norm_factorial p K (n+2))

lemma norm_exp_sub_one {x : K} (hx : ‖x‖ < expRadius p) :
    ‖exp x - 1‖ = ‖x‖ :=
  norm_of_quadratic hx (norm_exp_error hx)

section
omit [CompleteSpace K]
variable {f : K → K}

lemma norm_log_error (hf : IsLog p f) {x : K} (hx : ‖x‖ < expRadius p) :
    ‖f (1+x) - x‖ ≤ ‖x‖^2 / expRadius p := by
  have h := (hasSum_nat_add_iff' 1).mpr (hf.series (hx.trans (expRadius_lt_one p)))
  simp only [Finset.sum_range_one, pow_zero, zero_add, pow_one, one_mul, Nat.cast_zero,
    div_one] at h
  refine norm_hasSum_le h (div_nonneg (sq_nonneg _) (expRadius_pos p).le) fun n => ?_
  rw [norm_div, norm_mul, norm_pow, norm_neg, norm_one, one_pow, one_mul, norm_pow,
    ← Nat.cast_add_one]
  refine error_le hx n ((le_norm_factorial p K (n+2)).trans ?_)
  rw [Nat.factorial_succ, Nat.cast_mul, norm_mul]
  exact mul_le_of_le_one_right (norm_nonneg _) (IsUltrametricDist.norm_natCast_le_one _ _)

lemma norm_log (hf : IsLog p f) {x : K} (hx : ‖x-1‖ < expRadius p) :
    ‖f x‖ = ‖x-1‖ := by
  simpa only [add_sub_cancel] using norm_of_quadratic hx (norm_log_error hf hx)

lemma norm_log_sub_log (hf : IsLog p f) {x y : K}
    (hx : ‖x-1‖ < expRadius p) (hy : ‖y-1‖ < expRadius p) :
    ‖f x - f y‖ = ‖x-y‖ := by
  have h := expRadius_lt_one p
  have hy' := close_inv h.le hy
  rw [sub_eq_add_neg, ← hf.inv, ← hf.mul (close_ne (hx.trans h)) (close_ne (hy'.trans h)),
    norm_log hf (close_mul h.le hx hy'), ← div_eq_mul_inv,
    div_sub_one (close_ne (hy.trans h)), norm_div, close_norm (hy.trans h), div_one]
end

variable {f : K → K}

private lemma norm_log_exp_error (hf : IsLog p f) {x : K} (hx : ‖x‖ < expRadius p) :
    ‖f (exp x) - x‖ ≤ ‖x‖^2 / expRadius p := by
  have he := norm_exp_sub_one hx
  have h := norm_log_error hf (he.trans_lt hx)
  rw [add_sub_cancel, he] at h
  rw [← sub_add_sub_cancel (f (exp x)) (exp x - 1) x]
  exact (IsUltrametricDist.norm_add_le_max ..).trans (max_le h (norm_exp_error hx))

/-- Invert the series: the error bound at p^n ⋅ x divided by ‖p^n‖ tends to zero. -/
lemma log_exp (hf : IsLog p f) {x : K} (hx : ‖x‖ < expRadius p) :
    f (exp x) = x := by
  have lim := (tendsto_pow_p p K).norm.mul_const (‖x‖^2 / expRadius p)
  rw [norm_zero, zero_mul] at lim
  apply sub_eq_zero.mp
  apply norm_le_zero_iff.mp
  refine ge_of_tendsto' lim fun n => ?_
  have h := norm_log_exp_error hf (nat_mul_close hx (p^n))
  rw [exp_nat_mul hx, hf.pow, ← mul_sub, Nat.cast_pow, norm_mul, norm_mul,
    mul_pow, mul_div_assoc, sq, mul_assoc] at h
  refine le_of_mul_le_mul_left h ?_
  rw [norm_pow, norm_p]
  have := hp.out.pos
  positivity

lemma exp_log (hf : IsLog p f) {x : K} (hx : ‖x-1‖ < expRadius p) :
    exp (f x) = x := by
  have h := (norm_log hf hx).trans_lt hx
  have := norm_log_sub_log hf ((norm_exp_sub_one h).trans_lt h) hx
  rw [log_exp hf h, sub_self, norm_zero, eq_comm, norm_eq_zero, sub_eq_zero] at this
  exact this

end LogTheory

variable {p}

lemma exp_log {x : ℂ_[p]} (hx : ‖x-1‖ < expRadius p) : exp (log x) = x :=
  LogTheory.exp_log (isLog p) hx

lemma norm_log {x : ℂ_[p]} (hx : ‖x-1‖ < expRadius p) : ‖log x‖ = ‖x-1‖ :=
  LogTheory.norm_log (isLog p) hx

lemma exp_ne_zero {x : ℂ_[p]} (hx : ‖x‖ < expRadius p) : exp x ≠ 0 :=
  LogTheory.close_ne ((LogTheory.norm_exp_sub_one hx).trans_lt (hx.trans (expRadius_lt_one p)))

end PadicComplex
end
end

section
-- module Solutions.OAIQ840LP.Transcendence_PadicLogarithms_PolyRep
attribute [-instance] _root_.OAI.NumberTheory.Transcendence.Arith.Dioph.isAlgebraic_algebraicClosure_rat _root_.OAI.NumberTheory.Transcendence.Arith.instFintypePPlace _root_.OAI.NumberTheory.Transcendence.numberField_bot _root_.OAI.NumberTheory.Transcendence.numberField_map _root_.OAI.NumberTheory.Transcendence.numberField_sup _root_.OAI.NumberTheory.Transcendence.zhatFact
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

/-!
# Box of monomials representation

This is a cyclic (also dual-cyclic) variant of the total-degree representation on
monomials (`OAI.NumberTheory.Transcendence.PolyAction`). We need the box instead of a total-degree
truncation to probe all coordinates with a **single** top entry. We also twist by
a character to make this top entry weight zero.
-/

section
noncomputable section
set_option autoImplicit false

namespace OAI.NumberTheory.Transcendence.PadicLogarithms

open scoped Matrix
open MvPolynomial

variable {I : Type}

namespace Box

variable {d : I →₀ ℕ}

variable {R S : Type} [CommRing R] [CommRing S]

lemma raw_const (a : I → R) (x : Box d → R) :
    raw d 0 a *ᵥ x = x 0 • pt d a := by
  rw [show raw d 0 a = raw d 0 a * raw d 0 0 by simp [mul_raw],
    ← Matrix.mulVec_mulVec]
  have h : raw d 0 0 *ᵥ x = x 0 • pt d 0 := by
    ext u
    rw [raw_diag, Matrix.mulVec_diagonal]
    by_cases hu : u = 0
    · simp [hu]
    have : u.val.degree ≠ 0 := fun h => hu (Box.ext ((Finsupp.degree_eq_zero_iff _).mp h))
    simp [hu, zero_pow this]
  rw [h, Matrix.mulVec_smul, raw_mulVec_pt, zero_smul, add_zero]

lemma eq_zero_of_pt [IsDomain R] [Infinite R] {v : Box d → R}
    (h : ∀ x, v ⬝ᵥ pt d x = 0) : v = 0 := by
  have hp : poly v = 0 := MvPolynomial.funext fun x => by rw [eval_poly, h, map_zero]
  ext u; rw [← coeff_poly v u, hp, coeff_zero_apply, Pi.zero_apply]

variable [Finite I]

lemma mat_eq (c : Rˣ) (a : I → R) :
    (rep d).mat c a = (↑(c⁻¹) : R) ^ d.degree • raw d (c : R) a := rfl

lemma raw_eq (c : Rˣ) (a : I → R) :
    raw d (c : R) a = (c : R) ^ d.degree • (rep d).mat c a := by
  rw [mat_eq, smul_smul, ← mul_pow, Units.mul_inv, one_pow, one_smul]

lemma mat_mulVec_origin (c : Rˣ) (a : I → R) :
    (rep d).mat c a *ᵥ Pi.single 0 1 = (↑(c⁻¹) : R) ^ d.degree • pt d a := by
  rw [mat_eq, Matrix.smul_mulVec, ← pt_zero, raw_mulVec_pt, smul_zero, add_zero]

lemma poly_coeff_cube {k : ℕ} {f : MvPolynomial I R} (hf : f.totalDegree ≤ k) :
    poly (fun u : Box (cube I k) => coeff u.val f) = f := by
  apply poly_coeff
  intro m hm
  by_contra h
  apply hm
  intro i
  rw [cube_apply]
  exact (Finsupp.le_degree i m).trans ((le_totalDegree (mem_support_iff.mpr h)).trans hf)

omit [Finite I] in
lemma map_dot_raw (f : R →+* S) (v w : Box d → R) (c : R) (a : I → R) :
    f (v ⬝ᵥ raw d c a *ᵥ w) =
      (fun i => f (v i)) ⬝ᵥ raw d (f c) (fun i => f (a i)) *ᵥ (fun i => f (w i)) := by
  rw [RingHom.map_dotProduct, ← map_raw]
  congr 1
  exact _root_.funext (f.map_mulVec _ _)

omit [Finite I] in
lemma dot_raw_eq_zero [IsDomain R] {v w : Box d → R}
    {s t : Set R} (hs : s.Infinite) (ht : t.Infinite)
    (h : ∀ c ∈ s, ∀ a, (∀ i, a i ∈ t) → v ⬝ᵥ raw d c a *ᵥ w = 0)
    (c : R) (a : I → R) : v ⬝ᵥ raw d c a *ᵥ w = 0 := by
  let p : MvPolynomial (Option I) R :=
    (fun i => C (v i)) ⬝ᵥ raw d (X none) (fun i => X (some i)) *ᵥ (fun i => C (w i))
  have he (x : Option I → R) :
      eval x p = v ⬝ᵥ raw d (x none) (fun i => x (some i)) *ᵥ w := by simp [p, map_dot_raw]
  have hp : p = 0 := by
    apply MvPolynomial.funext_set (Option.elim · s (fun _ => t)) (by rintro (_|i); exact hs; exact ht)
    intro x hx
    rw [he, map_zero]
    exact h _ (hx none (Set.mem_univ _)) _ fun i => hx (some i) (Set.mem_univ _)
  simpa only [hp, map_zero] using! (he (Option.elim · c a)).symm

end Box
end OAI.NumberTheory.Transcendence.PadicLogarithms
end
end
end

section
-- module Solutions.OAIQ840LP.Transcendence_PadicLogarithms_Kummer
attribute [-instance] _root_.OAI.NumberTheory.Transcendence.Arith.Dioph.isAlgebraic_algebraicClosure_rat _root_.OAI.NumberTheory.Transcendence.Arith.PPlace.instNonempty _root_.OAI.NumberTheory.Transcendence.Arith.instCharZeroClosureAt _root_.OAI.NumberTheory.Transcendence.Arith.instCharZeroCompletedAt _root_.OAI.NumberTheory.Transcendence.Arith.instFintypePPlace _root_.OAI.NumberTheory.Transcendence.Mobile.Layout.instNonemptyCarry _root_.OAI.NumberTheory.Transcendence.Tensor.Diagonal.instFiniteSigned _root_.OAI.NumberTheory.Transcendence.Tensor.Layout.instNonemptyLeg _root_.OAI.NumberTheory.Transcendence.numberField_bot _root_.OAI.NumberTheory.Transcendence.numberField_map _root_.OAI.NumberTheory.Transcendence.numberField_sup _root_.OAI.NumberTheory.Transcendence.zhatFact
attribute [-simp] _root_.MvPolynomial.coeff_monomial_apply _root_.MvPolynomial.coeff_zero_apply
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

/-!
# A finite-level Kummer bound

We need uniform openness of Kummer+cyclotomic image attached to a multiplicatively
independent tuple `a` in a number field. We give the two parts separately:
`cyclotomic` and `kummer`. The latter says that, among automorphisms fixing roots
of unity, all `D`-th power translations of chosen N-th roots are realized, for
a fixed positive `D` independent of the level N. This will suffice in particular
for Zariski density on the Betti side. `joint` combines the two.
-/

section
noncomputable section
set_option autoImplicit false

namespace OAI.NumberTheory.Transcendence.PadicLogarithms.Kummer

variable (F L : Type*) [Field F] [NumberField F] [Field L] [Algebra F L] [IsAlgClosure F L]

/-- A uniform way to return to a number field's Galois group. -/
theorem pow_factorial_fixed [CharZero L] (σ : Gal(L/ℚ)) (x : F) :
    (σ ^ (Module.finrank ℚ F).factorial) (algebraMap F L x) = algebraMap F L x := by
  classical
  have : IsAlgClosed L := IsAlgClosure.isAlgClosed F
  let ρ : Gal(L/ℚ) →* Equiv.Perm (F →ₐ[ℚ] L) :=
    { toFun := AlgEquiv.arrowCongr 1
      map_one' := by ext; rfl
      map_mul' := by intros; ext; rfl }
  have h : ρ (σ ^ (Module.finrank ℚ F).factorial) = 1 := by
    rw [map_pow, ← AlgHom.card ℚ F L, ← Fintype.card_perm]
    apply pow_card_eq_one
  exact congrArg (fun f => f (IsScalarTower.toAlgHom ℚ F L) x) h

/-- The cyclotomic image contains all `[F:ℚ]!`-th powers. -/
theorem cyclotomic {n c : ℕ} (hn : 0 < n) (hc : c.Coprime n) :
    ∃ σ : Gal(L/F), ∀ z : L, z ^ n = 1 → σ z = z ^ (c ^ (Module.finrank ℚ F).factorial) := by
  have : CharZero L := Algebra.charZero_of_charZero F L
  have : IsAlgClosed L := IsAlgClosure.isAlgClosed F
  have : IsAlgClosure ℚ L := IsAlgClosure.ofAlgebraic ℚ F L
  have : NeZero n := ⟨hn.ne'⟩
  obtain ⟨ζ, hζ⟩ := HasEnoughRootsOfUnity.exists_primitiveRoot L n
  have h : IsConjRoot ℚ (ζ ^ c) ζ := by
    rw [isConjRoot_def, ← Polynomial.cyclotomic_eq_minpoly_rat hζ hn,
      Polynomial.cyclotomic_eq_minpoly_rat (hζ.pow_of_coprime c hc) hn]
  obtain ⟨σ, hσ⟩ := h.exists_algEquiv
  refine ⟨{ (σ ^ (Module.finrank ℚ F).factorial).toRingEquiv with
    commutes' := pow_factorial_fixed F L σ }, fun z hz => ?_⟩
  change (σ ^ (Module.finrank ℚ F).factorial) z = _
  obtain ⟨i, -, rfl⟩ := hζ.eq_pow_of_pow_eq_one hz
  suffices ∀ d : ℕ, (σ ^ d) ζ = ζ ^ (c ^ d) from by
    rw [map_pow, this, pow_right_comm]
  intro d
  induction d with
  | zero => simp
  | succ d ih => rw [pow_succ, AlgEquiv.mul_apply, hσ, map_pow, ih, ← pow_mul, pow_succ]

/-- A central element factor: choose c acting as 3 on the two-primary roots
and as 2 on the odd part. -/
private lemma central_factor (d : ℕ) (hd : 0 < d) :
    ∃ B > 0, ∀ n : ℕ, 0 < n → ∃ c r : ℕ, c.Coprime n ∧ c ^ d * r ≡ r + B [MOD n] := by
  obtain ⟨A, hA⟩ := Nat.exists_eq_add_of_le (show 2 ≤ 2 ^ d from
    Nat.le_self_pow hd.ne' _)
  obtain ⟨C, hC⟩ := Nat.exists_eq_add_of_le (show 3 ≤ 3 ^ d from
    Nat.le_self_pow hd.ne' _)
  refine ⟨(1+A)*(2+C), by positivity, fun n hn => ?_⟩
  obtain ⟨k, m, hm, rfl⟩ := Nat.exists_eq_two_pow_mul_odd hn.ne'
  have co := hm.coprime_two_left.pow_left k
  obtain ⟨c, hc, hc'⟩ := Nat.chineseRemainder co 3 2
  obtain ⟨r, hr, hr'⟩ := Nat.chineseRemainder co (1+A) (2+C)
  refine ⟨c, r, ?_, (Nat.modEq_and_modEq_iff_modEq_mul co).mp ⟨?_, ?_⟩⟩
  · apply Nat.Coprime.mul_right
    · rw [Nat.Coprime, hc.gcd_eq]
      exact Nat.Coprime.pow_right _ (by decide : Nat.Coprime 3 2)
    · rw [Nat.Coprime, hc'.gcd_eq]
      exact hm.coprime_two_left
  · apply ((hc.pow d).mul hr).trans
    convert hr.symm.add_right ((1+A)*(2+C)) using 1
    all_goals try with_reducible_and_instances rfl
    rw [hC]; ring
  · apply ((hc'.pow d).mul hr').trans
    convert hr'.symm.add_right ((1+A)*(2+C)) using 1
    all_goals try with_reducible_and_instances rfl
    rw [hA]; ring

/-- The central-element argument killing abelian cohomology up to bounded torsion.
If y = a^(1/n) has abelian conjugation, use an appropriate conjugate σ y
to eliminate the cocycle explicitly. -/
private lemma descend_power :
    ∃ B > 0, ∀ (n : ℕ), 0 < n → ∀ (y : L) (a : F), y ≠ 0 → y ^ n = algebraMap F L a →
      (∀ σ τ : Gal(L/F), τ (σ y) = σ (τ y)) → ∃ x : F, x ^ n = a ^ B := by
  let d := (Module.finrank ℚ F).factorial
  obtain ⟨B, hB, h⟩ := central_factor d (Nat.factorial_pos _)
  refine ⟨B, hB, fun n hn y a hy ya hcomm => ?_⟩
  obtain ⟨c, r, hc, hcr⟩ := h n hn
  obtain ⟨σ, hσ⟩ := cyclotomic F L hn hc
  have hy' : ∀ τ : Gal(L/F), (τ y) ^ n = y ^ n := fun τ => by
    rw [← map_pow, ya, τ.commutes]
  have fixed : y ^ (r+B) / (σ y) ^ r ∈ Set.range (algebraMap F L) := by
    apply (InfiniteGalois.mem_range_algebraMap_iff_fixed _).mpr
    intro τ
    have hz : (τ y / y) ^ n = 1 := by
      rw [div_pow, hy', div_self (pow_ne_zero _ hy)]
    have ratio : (τ y / y) ^ (r+B) = (σ (τ y) / σ y) ^ r := by
      rw [← map_div₀, hσ _ hz, ← pow_mul, pow_eq_pow_mod _ hz,
        pow_eq_pow_mod (_ * r) hz, show c ^ d * r % n = (r+B) % n from hcr]
    rw [map_div₀, map_pow, map_pow, hcomm]
    rw [div_pow, div_pow] at ratio
    rw [div_eq_div_iff (by simp [hy]) (by simp [hy])] at ratio ⊢
    exact ratio.trans (mul_comm _ _)
  obtain ⟨x, hx⟩ := fixed
  refine ⟨x, (algebraMap F L).injective ?_⟩
  rw [map_pow, hx, div_pow, map_pow, ← ya, pow_right_comm y, pow_right_comm (σ y), hy',
    pow_add, mul_div_cancel_left₀ _ (pow_ne_zero _ (pow_ne_zero _ hy))]

open Height

variable {F} {ι : Type*} [Fintype ι]

/-- Bounded radicals in the field itself, via Northcott. -/
private lemma denominator (a : ι → F) (ha : ∀ i, a i ≠ 0)
    (hi : ∀ e : ι → ℤ, ∏ i, a i ^ e i = 1 → e = 0) (B : ℕ) (hB : 0 < B) :
    ∃ D > 0, ∀ (x : F) (n : ℕ), 0 < n → ∀ e : ι → ℕ, (∀ i, e i < n) →
      x ^ n = (∏ i, a i ^ e i) ^ B → ∀ i, n ∣ e i * D := by
  have one_x (x : F) : ∃ d > 0, ∀ n : ℕ, 0 < n → ∀ e : ι → ℕ,
      x ^ n = (∏ i, a i ^ e i) ^ B → ∀ i, n ∣ e i * d := by
    by_cases h : ∃ d > 0, ∃ e : ι → ℕ, x ^ d = (∏ i, a i ^ e i) ^ B
    · obtain ⟨d, hd, f, hf⟩ := h
      refine ⟨d, hd, fun n _ e he i => ⟨f i, ?_⟩⟩
      have hz : (fun j => (↑(e j * B * d) : ℤ) - ↑(f j * B * n)) = 0 := by
        apply hi
        simp only [zpow_sub₀ (ha _), zpow_natCast, pow_mul, Finset.prod_div_distrib,
          Finset.prod_pow]
        have hne : (∏ j, a j ^ f j) ≠ 0 :=
          Finset.prod_ne_zero_iff.mpr fun j _ => pow_ne_zero _ (ha j)
        rw [← he, pow_right_comm x, hf, div_self (pow_ne_zero _ (pow_ne_zero _ hne))]
      have hz' := Int.ofNat_inj.mp (sub_eq_zero.mp (congrFun hz i))
      rw [mul_right_comm (e i), mul_right_comm (f i)] at hz'
      rw [mul_right_cancel₀ hB.ne' hz', mul_comm]
    · exact ⟨1, Nat.zero_lt_one, fun n hn e he => (h ⟨n, hn, e, he⟩).elim⟩
  choose d hd hd' using one_x
  let C : ℝ := B * ∑ i, logHeight₁ (a i)
  have fin := NumberField.finite_setOfPred_logHeight₁_le F C
  refine ⟨∏ x ∈ fin.toFinset, d x, Finset.prod_pos fun x _ => hd x,
    fun x n hn e he eq i => ?_⟩
  refine (hd' x n hn e eq i).trans
    (mul_dvd_mul_left _ (Finset.dvd_prod_of_mem d (a := x) ?_))
  rw [fin.mem_toFinset]
  change logHeight₁ x ≤ B * ∑ i, logHeight₁ (a i)
  apply le_of_mul_le_mul_left _ (show (0:ℝ) < n by positivity)
  rw [← logHeight₁_pow, eq, logHeight₁_pow, mul_left_comm (n:ℝ), Finset.mul_sum]
  apply mul_le_mul_of_nonneg_left _ (by positivity)
  refine (logHeight₁_prod_le _ _).trans ?_
  refine Finset.sum_le_sum fun j _ => ?_
  rw [logHeight₁_pow]
  exact mul_le_mul_of_nonneg_right (by exact_mod_cast (he j).le) (zero_le_logHeight₁ _)

private lemma root_character [CharZero L] [IsAlgClosed L] {n : ℕ} [NeZero n]
    (φ : (ι → rootsOfUnity n L) →* L) :
    ∃ e : ι → ℕ, (∀ i, e i < n) ∧ ∀ y, φ y = ∏ i, ((y i).val : L) ^ e i := by
  classical
  obtain ⟨ζ, hζ⟩ := HasEnoughRootsOfUnity.exists_primitiveRoot L n
  let z := rootsOfUnity.mkOfPowEq ζ hζ.pow_eq_one
  have zn : z ^ n = 1 :=
    rootsOfUnity.coe_injective ((rootsOfUnity.coe_pow z n).trans hζ.pow_eq_one)
  have hn (i : ι) : φ (Pi.mulSingle i z) ^ n = 1 := by
    rw [← map_pow, ← Pi.mulSingle_pow, zn, Pi.mulSingle_one, map_one]
  choose e he he' using fun i => hζ.eq_pow_of_pow_eq_one (hn i)
  refine ⟨e, he, fun y => ?_⟩
  calc
    _ = φ (∏ i : ι, Pi.mulSingle i (y i)) := by
      congr 1
      funext i
      rw [Finset.prod_apply, Finset.prod_pi_mulSingle, ite_eq_left (Finset.mem_univ _)]
    _ = _ := by
      rw [map_prod]
      refine Finset.prod_congr rfl fun i _ => ?_
      obtain ⟨k, -, hk⟩ := hζ.eq_pow_of_pow_eq_one ((mem_rootsOfUnity' _ _).mp (y i).2)
      have h : z ^ k = y i :=
        rootsOfUnity.coe_injective ((rootsOfUnity.coe_pow z k).trans hk)
      rw [← h, Pi.mulSingle_pow, map_pow, ← he', rootsOfUnity.coe_pow, pow_right_comm]
      rfl

omit [NumberField F] [IsAlgClosure F L] in
private lemma rootFix_commute (y : L) (h : ∀ σ : rootFix F L, σ.val y = y)
    (σ τ : Gal(L/F)) : τ (σ y) = σ (τ y) := by
  have hm : (σ * τ).symm * (τ * σ) ∈ rootFix F L := by
    intro n hn z hz
    rw [AlgEquiv.mul_apply, AlgEquiv.symm_apply_eq, AlgEquiv.mul_apply, AlgEquiv.mul_apply]
    have : NeZero n := ⟨hn.ne'⟩
    obtain ⟨a, ha⟩ : ∃ a : ℕ, σ z = z ^ a :=
      map_rootsOfUnity_eq_pow_self σ (rootsOfUnity.mkOfPowEq z hz)
    obtain ⟨b, hb⟩ : ∃ b : ℕ, τ z = z ^ b :=
      map_rootsOfUnity_eq_pow_self τ (rootsOfUnity.mkOfPowEq z hz)
    rw [ha, hb, map_pow, map_pow, ha, hb, pow_right_comm]
  exact (σ * τ).symm_apply_eq.mp (h ⟨_, hm⟩)

omit [NumberField F] [IsAlgClosure F L] [Fintype ι] in
private lemma kummer_hom (a : ι → F) (b : ι → L) {n : ℕ} [NeZero n] (hb : ∀ i, b i ≠ 0)
    (hb' : ∀ i, b i ^ n = algebraMap F L (a i)) :
    ∃ κ : rootFix F L →* (ι → rootsOfUnity n L),
      ∀ σ i, ((κ σ i).val : L) = σ.val (b i) / b i := by
  have h (σ : rootFix F L) (i : ι) : (σ.val (b i) / b i) ^ n = 1 := by
    have hfix : (σ.val (b i)) ^ n = b i ^ n := by rw [← map_pow, hb', σ.val.commutes]
    rw [div_pow, hfix, div_self (pow_ne_zero _ (hb _))]
  refine ⟨{ toFun := fun σ i => rootsOfUnity.mkOfPowEq _ (h σ i)
            map_one' := ?_
            map_mul' := ?_ }, fun _ _ => rfl⟩
  · exact funext fun i => rootsOfUnity.coe_injective (div_self (hb i))
  · intro σ τ
    funext i
    apply rootsOfUnity.coe_injective
    change σ.val (τ.val (b i)) / b i = (σ.val (b i) / b i) * (τ.val (b i) / b i)
    rw [mul_comm, ← σ.property n (NeZero.pos n) _ (h τ i), map_div₀,
      div_mul_div_cancel₀ (by simp [hb])]

/-- Kummer openness. For a multiplicatively independent tuple `a` in a number field,
there is a fixed positive `D` such that for every `n > 0`, chosen nth roots `b i`
can be sent to `b i * (y i)^D` simultaneously for any nth roots of unity `y i`,
by an automorphism fixing the field and all roots of unity. -/
theorem kummer (a : ι → F) (ha : ∀ i, a i ≠ 0)
    (hi : ∀ e : ι → ℤ, ∏ i, a i ^ e i = 1 → e = 0) :
    ∃ D > 0, ∀ n : ℕ, 0 < n → ∀ b : ι → L, (∀ i, b i ^ n = algebraMap F L (a i)) →
      ∀ y : ι → L, (∀ i, y i ^ n = 1) →
        ∃ σ : Gal(L/F), (∀ i, σ (b i) = b i * y i ^ D) ∧
          (∀ m : ℕ, 0 < m → ∀ z : L, z ^ m = 1 → σ z = z) := by
  have : IsAlgClosed L := IsAlgClosure.isAlgClosed F
  have : CharZero L := Algebra.charZero_of_charZero F L
  obtain ⟨B, hB, hdesc⟩ := descend_power F L
  obtain ⟨D, hD, hden⟩ := denominator a ha hi B hB
  refine ⟨D, hD, fun n hn b hb y hy => ?_⟩
  have : NeZero n := ⟨hn.ne'⟩
  have hb0 (i : ι) : b i ≠ 0 := by
    intro h
    simpa [h, zero_pow hn.ne', ha] using (hb i).symm
  obtain ⟨κ, hκ⟩ := kummer_hom L a b hb0 hb
  let v : ι → rootsOfUnity n L := fun i => rootsOfUnity.mkOfPowEq _ (hy i)
  suffices v ^ D ∈ κ.range by
    obtain ⟨σ, hσ⟩ := this
    refine ⟨σ.val, fun i => ?_, σ.property⟩
    rw [mul_comm, ← div_eq_iff (hb0 i), ← hκ, hσ, Pi.pow_apply, rootsOfUnity.coe_pow]
    rfl
  -- Dualize the range problem.
  apply (CommGroup.forall_monoidHom_apply_eq_one_iff L _ _).mp
  intro φ hφ
  obtain ⟨e, he, he'⟩ := root_character L ((Units.coeHom L).comp φ)
  change ∀ z, (φ z : L) = ∏ i, ((z i).val : L) ^ e i at he'
  -- The radical with these exponents is fixed over the cyclotomic tower.
  let u := ∏ i, b i ^ e i
  have hu : u ≠ 0 := Finset.prod_ne_zero_iff.mpr fun i _ => pow_ne_zero _ (hb0 i)
  have hun : u ^ n = algebraMap F L (∏ i, a i ^ e i) := by
    rw [map_prod, ← Finset.prod_pow]
    exact Finset.prod_congr rfl fun i _ => by rw [pow_right_comm, hb, map_pow]
  have fixed (σ : rootFix F L) : σ.val u = u := by
    have h := (he' (κ σ)).symm
    simp only [hκ, div_pow, ← map_pow, Finset.prod_div_distrib, ← map_prod] at h
    rw [hφ (κ σ) ⟨_, rfl⟩] at h
    exact (div_eq_one_iff_eq hu).mp h
  obtain ⟨x, hx⟩ := hdesc n hn u _ hu hun (rootFix_commute L u fixed)
  -- Descending and using the denominator bound forces n ∣ D * e i.
  apply Units.ext
  rw [he', Units.val_one]
  apply Finset.prod_eq_one
  intro i _
  obtain ⟨k, hk⟩ := hden x n hn e he hx i
  rw [Pi.pow_apply, rootsOfUnity.coe_pow, ← pow_mul, mul_comm, hk, pow_mul]
  change ((y i) ^ n) ^ k = 1
  rw [hy, one_pow]

omit [NumberField F] [IsAlgClosure F L] in
private lemma pow_fix_roots (a : ι → F) {d : ℕ} (hd : 0 < d) :
    ∃ m > 0, ∀ (σ : Gal(L/F)) (i : ι) (x : L),
      x ^ d = algebraMap F L (a i) → (σ ^ m) x = x := by
  classical
  let s : Set L := {x | ∃ i, x ^ d = algebraMap F L (a i)}
  have fs : s.Finite := by
    simp only [s, Set.ofPred_exists]
    refine Set.finite_iUnion fun i => ?_
    apply (Polynomial.nthRoots d (algebraMap F L (a i))).toFinset.finite_toSet.subset
    intro x hx
    simpa [Polynomial.mem_nthRoots hd] using hx
  have : Finite s := fs
  have inv (σ : Gal(L/F)) (x : L) : x ∈ s ↔ σ.toEquiv x ∈ s := by
    refine exists_congr fun i => ?_
    change _ ↔ σ x ^ d = _
    rw [← map_pow]
    exact σ.injective.eq_iff.symm.trans (by rw [σ.commutes])
  let ρ : Gal(L/F) →* Equiv.Perm s :=
    { toFun := fun σ => σ.toEquiv.subtypeEquiv (inv σ)
      map_one' := by ext; rfl
      map_mul' := by intros; ext; rfl }
  let m := Nat.card (Equiv.Perm s)
  refine ⟨m, Nat.card_pos, fun σ i x h => ?_⟩
  have e : ρ (σ ^ m) = 1 := (map_pow _ _ _).trans pow_card_eq_one'
  exact congrArg (fun p : Equiv.Perm s => (p ⟨x, i, h⟩).val) e

/-- Joint Kummer and cyclotomic conclusion: one can prescribe translations and homothety,
up to uniform powers. -/
theorem joint (a : ι → F) (ha : ∀ i, a i ≠ 0)
    (hi : ∀ e : ι → ℤ, ∏ i, a i ^ e i = 1 → e = 0) :
    ∃ D > 0, ∃ E > 0, ∀ n : ℕ, 0 < n → ∀ b : ι → L, (∀ i, b i ^ n = algebraMap F L (a i)) →
      ∀ y : ι → L, (∀ i, y i ^ n = 1) → ∀ c : ℕ, c.Coprime n →
        ∃ σ : Gal(L/F), (∀ i, σ (b i) = b i * y i ^ D) ∧
          (∀ z : L, z ^ n = 1 → σ z = z ^ (c ^ E)) := by
  obtain ⟨D, hD, h⟩ := kummer L a ha hi
  obtain ⟨m, hm, hm'⟩ := pow_fix_roots L a hD
  let d := (Module.finrank ℚ F).factorial
  refine ⟨D, hD, d*m, Nat.mul_pos (Nat.factorial_pos _) hm,
    fun n hn b hb y hy c hc => ?_⟩
  obtain ⟨σ, hσ⟩ := cyclotomic F L hn hc
  let τ := σ ^ m
  have : IsAlgClosed L := IsAlgClosure.isAlgClosed F
  choose x hx using fun i => IsAlgClosed.exists_pow_nat_eq (b i) hD
  have bx (i : ι) : b i ≠ 0 := by
    intro he
    simpa [he, zero_pow hn.ne', ha] using (hb i).symm
  have hy' (i : ι) : (x i / τ (x i) * y i) ^ n = 1 := by
    have hxn : (x i ^ n) ^ D = algebraMap F L (a i) := by rw [pow_right_comm, hx, hb]
    have h0 : x i ^ n ≠ 0 := by
      intro he
      simpa [he, zero_pow hD.ne', ha] using hxn.symm
    rw [mul_pow, hy, mul_one, div_pow, ← map_pow, show τ (x i ^ n) = _ from hm' σ i _ hxn,
      div_self h0]
  obtain ⟨ρ, hρ, hρ'⟩ := h n hn (fun i => τ (b i))
    (fun i => by rw [← map_pow, hb, τ.commutes]) _ hy'
  refine ⟨ρ * τ, fun i => ?_, fun z hz => ?_⟩
  · rw [AlgEquiv.mul_apply, hρ, mul_pow, div_pow, ← map_pow, hx, ← mul_assoc,
      mul_div_cancel₀ _ (by simp [bx])]
  · rw [AlgEquiv.mul_apply, hρ' n hn _ (by rw [← map_pow, hz, map_one]), pow_mul]
    suffices ∀ t : ℕ, (σ ^ t) z = z ^ ((c ^ d) ^ t) from this _
    intro t
    induction t with
    | zero => simp
    | succ t ih =>
      rw [pow_succ, AlgEquiv.mul_apply, hσ z hz, map_pow, ih, ← pow_mul, pow_succ]

end OAI.NumberTheory.Transcendence.PadicLogarithms.Kummer
end
end
end

section
-- module Solutions.OAIQ840LP.Transcendence_Shared_ModCyc
attribute [-instance] _root_.OAI.NumberTheory.Transcendence.Arith.Dioph.isAlgebraic_algebraicClosure_rat _root_.OAI.NumberTheory.Transcendence.Arith.instCharZeroClosureAt _root_.OAI.NumberTheory.Transcendence.Arith.instCharZeroCompletedAt _root_.OAI.NumberTheory.Transcendence.Arith.instIsProbabilityMeasureGQHaarGQ _root_.OAI.NumberTheory.Transcendence.zhatFact
attribute [-simp] _root_.MvPolynomial.coeff_monomial_apply _root_.MvPolynomial.coeff_zero_apply _root_.OAI.NumberTheory.Transcendence.Arith.Emb.base_galois _root_.OAI.NumberTheory.Transcendence.Mobile.family_label _root_.OAI.NumberTheory.Transcendence.PadicLogarithms.LogData.alpha_ne_zero _root_.OAI.NumberTheory.Transcendence.PadicLogarithms.LogData.gal_alpha _root_.OAI.NumberTheory.Transcendence.PadicLogarithms.LogData.kum_level_zero _root_.OAI.NumberTheory.Transcendence.PadicLogarithms.LogData.kum_one _root_.OAI.NumberTheory.Transcendence.PadicLogarithms.LogData.root_ne_zero _root_.OAI.NumberTheory.Transcendence.PadicLogarithms.LogData.root_pow _root_.OAI.NumberTheory.Transcendence.PadicLogarithms.LogData.zero_alpha _root_.OAI.NumberTheory.Transcendence.PadicLogarithms.LogData.zero_kum _root_.OAI.NumberTheory.Transcendence.PadicLogarithms.LogData.zero_root _root_.OAI.NumberTheory.Transcendence.PadicLogarithms.Torus.zero_alpha _root_.OAI.NumberTheory.Transcendence.PadicLogarithms.Torus.zero_beta _root_.OAI.NumberTheory.Transcendence.mem_logSpace
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

/-!
# Finite cyclotomic characters

We package standard roots of unity `tateRoot n` and additive characters `tateChar n` in
the field `qbar`, and the finite cyclotomic character `modCyc n` of `GQ`.
At n=0 the definitions give the trivial roots and characters.
-/

section
noncomputable section
set_option autoImplicit false

namespace OAI.NumberTheory.Transcendence

open Complex
open scoped Real

theorem tateRoot_pow_div {n m : ℕ} [NeZero n] (h : m ∣ n) :
    tateRoot n ^ (n / m) = tateRoot m := by
  apply Subtype.ext
  change (tateRoot n : ℂ) ^ (n / m) = _
  rw [coe_tateRoot, coe_tateRoot, ← Complex.exp_nat_mul, Nat.cast_div h]
  have hn : (n : ℂ) ≠ 0 := by exact_mod_cast NeZero.ne n
  congr 1
  field_simp
  exact_mod_cast (ne_zero_of_dvd_ne_zero (NeZero.ne n) h)

theorem tateChar_pow_div {n m : ℕ} [NeZero n] (h : m ∣ n) (a : ZMod n) :
    tateChar n a ^ (n / m) = tateChar m (a.cast : ZMod m) := by
  rw [← ZMod.natCast_zmod_val a, ZMod.cast_natCast h,
    tateChar_natCast, pow_right_comm, tateRoot_pow_div h, tateChar_natCast]

theorem gal_tateRoot (σ : GQ) (n : ℕ) :
    σ (tateRoot n) = tateChar n (modCyc n σ).val := by
  simpa using gal_tateChar σ (1 : ZMod n)

theorem cast_modCyc {n m : ℕ} [NeZero n] (h : m ∣ n) (σ : GQ) :
    ((modCyc n σ).val.cast : ZMod m) = (modCyc m σ).val := by
  have : NeZero m := ⟨ne_zero_of_dvd_ne_zero (NeZero.ne n) h⟩
  apply injective_tateChar
  rw [← tateChar_pow_div h, ← gal_tateRoot, ← gal_tateRoot, ← map_pow, tateRoot_pow_div h]

theorem isLocallyConstant_modCyc (n : ℕ) : IsLocallyConstant (modCyc n) := by
  rw [IsLocallyConstant.iff_eventually_eq]
  intro σ
  by_cases h : n = 0
  · subst n
    simp [modCyc]
  have : NeZero n := ⟨h⟩
  filter_upwards [eventually_krull_apply_eq
    (Algebra.IsAlgebraic.isAlgebraic (tateRoot n)) σ] with τ hτ
  exact Units.ext (injective_tateChar _ (by rwa [← gal_tateRoot, ← gal_tateRoot]))

end OAI.NumberTheory.Transcendence
end
end
end

section
-- module Solutions.OAIQ840LP.Transcendence_PadicLogarithms_LogData
attribute [-instance] _root_.IntermediateField.instIsAlgClosedSubtypeMemAcl _root_.OAI.NumberTheory.Transcendence.Arith.Dioph.isAlgebraic_algebraicClosure_rat _root_.OAI.NumberTheory.Transcendence.Arith.Emb.Stage.instNumberFieldSubtypeMemIntermediateFieldRatField _root_.OAI.NumberTheory.Transcendence.Arith.instCharZeroClosureAt _root_.OAI.NumberTheory.Transcendence.Arith.instCharZeroCompletedAt _root_.OAI.NumberTheory.Transcendence.Arith.instIsAlgClosedClosureAt _root_.OAI.NumberTheory.Transcendence.Arith.instIsAlgClosedCompletedAt _root_.OAI.NumberTheory.Transcendence.Arith.instIsProbabilityMeasureGQHaarGQ _root_.OAI.NumberTheory.Transcendence.Arith.instNormedAlgebraClosureAtCompletedAt _root_.OAI.NumberTheory.Transcendence.zhatFact
attribute [-simp] _root_.MvPolynomial.coeff_monomial_apply _root_.MvPolynomial.coeff_zero_apply _root_.OAI.NumberTheory.Transcendence.Arith.Emb.base_galois _root_.OAI.NumberTheory.Transcendence.Mobile.family_label _root_.OAI.NumberTheory.Transcendence.PadicLogarithms.Torus.zero_alpha _root_.OAI.NumberTheory.Transcendence.PadicLogarithms.Torus.zero_beta
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

/-!
# Kummer cocycles of logarithms

We bundle logarithms of tuples of algebraic numbers; attach Kummer cocycles at each
finite level, with compatibility across levels; deduce joint openness in the independent,
finite, number field case (`LogData.exists_gal`).
-/

section
noncomputable section
set_option autoImplicit false

namespace OAI.NumberTheory.Transcendence.PadicLogarithms


namespace LogData

variable {K : IntermediateField ℚ ℂ} {I : Type*} (L : LogData K I)

theorem root_pow_div {n m : ℕ} [NeZero n] (h : m ∣ n) (i : I) :
    L.root n i ^ (n / m) = L.root m i := by
  apply Subtype.ext
  change (L.root n i : ℂ) ^ (n / m) = _
  have hn : (n : ℂ) ≠ 0 := by exact_mod_cast NeZero.ne n
  have hm : (m : ℂ) ≠ 0 := by exact_mod_cast ne_zero_of_dvd_ne_zero (NeZero.ne n) h
  rw [coe_root, coe_root, ← Complex.exp_nat_mul, Nat.cast_div h hm]
  congr 1
  field_simp

theorem cast_kum {n m : ℕ} [NeZero n] (h : m ∣ n) (σ : GK K) (i : I) :
    (L.kum n σ i).cast = L.kum m σ i := by
  have : NeZero m := ⟨ne_zero_of_dvd_ne_zero (NeZero.ne n) h⟩
  symm
  rw [kum_eq_iff, ← tateChar_pow_div h, ← L.root_pow_div h i,
      map_pow, gal_root, mul_pow]

theorem isLocallyConstant_kum [Finite I] (n : ℕ) : IsLocallyConstant (L.kum n) := by
  rw [IsLocallyConstant.iff_eventually_eq]
  intro σ
  by_cases h : n = 0
  · subst n; simp
  have : NeZero n := ⟨h⟩
  simp only [funext_iff, Filter.eventually_all]
  intro i
  filter_upwards [(continuous_subtype_val.tendsto σ).eventually (eventually_krull_apply_eq
      (Algebra.IsAlgebraic.isAlgebraic (L.root n i)) (σ : GQ))] with τ hτ
  exact (L.kum_eq_iff τ i _).mpr (hτ.trans (L.gal_root _ σ i))

/-- Finite-level Kummer-cyclotomic openness, uniform in the level. -/
theorem exists_gal [NumberField K] [Fintype I]
    (hi : ∀ e : I → ℤ, ∏ i, L.alpha i ^ e i = 1 → e = 0) :
    ∃ D > (0 : ℕ), ∃ E > (0 : ℕ),
      ∀ (n : ℕ), 0 < n → ∀ (b : I → ZMod n) (c : (ZMod n)ˣ),
        ∃ σ : GK K, L.kum n σ = D • b ∧ modCyc n σ = c ^ E := by
  have : IsAlgClosure (qPart K) qbar := ⟨inferInstance, inferInstance⟩
  let a : I → qPart K := fun i => ⟨_, L.mem i⟩
  have ha (i : I) : a i ≠ 0 := fun h => L.alpha_ne_zero i (congrArg Subtype.val h)
  have hi' : ∀ e : I → ℤ, ∏ i, a i ^ e i = 1 → e = 0 := by
    intro e he
    apply hi
    simpa only [map_prod, map_zpow₀, map_one] using! congrArg (qPart K).val he
  obtain ⟨D, hD, E, hE, h⟩ := Kummer.joint qbar a ha hi'
  refine ⟨D, hD, E, hE, fun n hn b c => ?_⟩
  have : NeZero n := ⟨hn.ne'⟩
  obtain ⟨σ, hσ, hσ'⟩ := h n hn (L.root n) (fun i => L.root_pow n i)
    (fun i => tateChar n (b i)) (fun i => tateChar_pow _) _ (ZMod.val_coe_unit_coprime c)
  have hs : σ.restrictScalars ℚ ∈ GK K := (mem_GK K).mpr fun x hx => σ.commutes ⟨x, hx⟩
  refine ⟨⟨_, hs⟩, funext fun i => ?_, ?_⟩
  · rw [kum_eq_iff, Pi.smul_apply, AddChar.map_nsmul_eq_pow]
    exact hσ i
  · apply Units.ext
    apply injective_tateChar
    rw [← gal_tateRoot]
    refine (hσ' _ (tateRoot_pow n)).trans ?_
    rw [← tateChar_natCast, Nat.cast_pow, ZMod.natCast_zmod_val]
    rfl

end LogData
end OAI.NumberTheory.Transcendence.PadicLogarithms
end
end
end

section
-- module Solutions.OAIQ840LP.Transcendence_PadicLogarithms_TorusData
attribute [-instance] _root_.OAI.NumberTheory.Transcendence.Arith.Dioph.isAlgebraic_algebraicClosure_rat _root_.OAI.NumberTheory.Transcendence.Arith.instCharZeroClosureAt _root_.OAI.NumberTheory.Transcendence.Arith.instCharZeroCompletedAt _root_.OAI.NumberTheory.Transcendence.Arith.instIsProbabilityMeasureGQHaarGQ _root_.OAI.NumberTheory.Transcendence.zhatFact
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

/-!
# Period, finite-level Galois and splitting data

The period matrix is in the direction from the Betti to de Rham vectors.
Under a finite-place embedding compatible with small p-adic logarithms, we compare
with the split data in which the torus points are all 1.
-/

section
noncomputable section
set_option autoImplicit false

namespace OAI.NumberTheory.Transcendence.PadicLogarithms

open Matrix

variable {K : IntermediateField ℚ ℂ} {I B : Type}

namespace AffRep

variable [Fintype B] [DecidableEq B] (A : AffRep I B) (L : LogData K I)

theorem gal_apply (n : ℕ) (σ : GK K) :
    A.gal L n σ = A.gl (modCyc n σ) (L.kum n σ) := rfl

theorem isLocallyConstant_gal [Finite I] (n : ℕ) :
    IsLocallyConstant (A.gal L n) := by
  have h := L.isLocallyConstant_kum n
  have h' := isLocallyConstant_modCyc n
  rw [IsLocallyConstant.iff_eventually_eq] at *
  intro σ
  filter_upwards [h σ, (continuous_subtype_val.tendsto σ).eventually (h' σ)] with τ hτ hτ'
  rw [gal_apply, gal_apply, hτ, hτ']

theorem map_gal {n m : ℕ} [NeZero n] (h : m ∣ n) (σ : GK K) :
    GeneralLinearGroup.map (ZMod.castHom h (ZMod m)) (A.gal L n σ) = A.gal L m σ := by
  rw [gal_apply, gal_apply, map_gl]
  congr 1
  · exact Units.ext (cast_modCyc h _)
  · exact funext fun _ => L.cast_kum h _ _

end AffRep

end OAI.NumberTheory.Transcendence.PadicLogarithms
end
end
end

section
-- module Solutions.OAIQ840LP.Transcendence_PadicLogarithms_Trial
attribute [-instance] _root_.OAI.NumberTheory.Transcendence.Arith.Dioph.isAlgebraic_algebraicClosure_rat _root_.OAI.NumberTheory.Transcendence.Arith.PPlace.instNonempty _root_.OAI.NumberTheory.Transcendence.Arith.instCharZeroClosureAt _root_.OAI.NumberTheory.Transcendence.Arith.instCharZeroCompletedAt _root_.OAI.NumberTheory.Transcendence.Arith.instCompleteSpaceCompletedAt _root_.OAI.NumberTheory.Transcendence.Arith.instFintypePPlace _root_.OAI.NumberTheory.Transcendence.Arith.instIsAlgClosedClosureAt _root_.OAI.NumberTheory.Transcendence.Arith.instIsAlgClosedCompletedAt _root_.OAI.NumberTheory.Transcendence.Arith.instNormedAlgebraClosureAtCompletedAt _root_.OAI.NumberTheory.Transcendence.Mobile.Layout.instNonemptyCarry _root_.OAI.NumberTheory.Transcendence.Tensor.Diagonal.instFiniteSigned _root_.OAI.NumberTheory.Transcendence.Tensor.Layout.instNonemptyLeg _root_.OAI.NumberTheory.Transcendence.zhatFact
attribute [-simp] _root_.OAI.NumberTheory.Transcendence.Arith.Emb.base_galois _root_.OAI.NumberTheory.Transcendence.Mobile.family_label _root_.OAI.NumberTheory.Transcendence.PadicLogarithms.Torus.zero_alpha _root_.OAI.NumberTheory.Transcendence.PadicLogarithms.Torus.zero_beta
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

/-!
# Setup of a hypothetical counterexample

We reduce the local law to excluding a single kind of configuration. It includes
a sequence of bad polynomials. We will use these as de Rham rows on the monomial
representation; they almost kill the evaluation vector at the p-adic log.

Convenient harmless features: row zeroes in the constant coordinate (multiply
by a variable); and a height budget tending to infinity so all constants can
be absorbed into it.
-/

section
noncomputable section
set_option autoImplicit false

namespace OAI.NumberTheory.Transcendence.PadicLogarithms

open Filter
open Real (exp)
open Box

variable {I : Type} [Fintype I]

namespace Trial

variable {p : ℕ} [hp : Fact p.Prime] {K : IntermediateField ℚ ℂ} {d : I →₀ ℕ}
variable (T : Trial p K d)

lemma row_apply (R : Type) [CommRing R] (m : ℕ) (i : Box d) :
    T.row R m i = T.f m i := rfl

lemma map_row {R S : Type} [CommRing R] [CommRing S] (f : R →+* S) (m : ℕ) (i : Box d) :
    f (T.row R m i) = T.row S m i := by simp [row_apply]

lemma row_ne (R : Type) [CommRing R] [CharZero R] (m : ℕ) : T.row R m ≠ 0 := by
  intro h
  apply T.f_ne
  ext i; simpa [row_apply] using congrFun h i

@[simp] lemma row_zero (R : Type) [CommRing R] (m : ℕ) : T.row R m 0 = 0 := by
  simp [row_apply, f_zero]

include hp in
private lemma radius_le : ((p : ℝ)^4)⁻¹ ≤ PadicComplex.expRadius p := by
  refine le_trans ?_ (PadicComplex.inv_p_le_expRadius p)
  have : 1 < (p : ℝ) := by exact_mod_cast hp.out.one_lt
  exact inv_anti₀ (by positivity) (le_self_pow₀ this.le (by decide))

lemma norm_z_lt_one (i : I) : ‖T.z i‖ < 1 :=
  (T.small i).trans (radius_le.trans_lt (PadicComplex.expRadius_lt_one p))

lemma exists_split (n : ℕ) (hn : n.Coprime p) :
    ∃ S : T.logData.Split p n, S.tau = T.tau ∧ S.ell = T.z := by
  have : NeZero n := by
    refine ⟨fun h => ?_⟩
    subst n; exact hp.out.ne_one (by simpa using hn)
  have hnorm : ‖(n : ℂ_[p])‖ = 1 := by
    rw [← map_natCast (algebraMap ℚ_[p] ℂ_[p]), norm_algebraMap',
      Padic.norm_natCast_eq_one_iff]
    exact hn.symm
  suffices h : ∀ i, ∃ s, T.tau (T.logData.root n i) =
      NormedSpace.exp (T.z i / n) * T.tau (tateChar n s) by
    choose shift hs using h
    exact ⟨⟨_, _, shift, T.small, T.exp_z, hs, hn⟩, rfl, rfl⟩
  intro i
  have hi : ‖T.z i / (n : ℂ_[p])‖ < PadicComplex.expRadius p := by
    rw [norm_div, hnorm, div_one]; exact (T.small i).trans_le radius_le
  have h : (T.tau (T.logData.root n i) / NormedSpace.exp (T.z i / n)) ^ n = 1 := by
    rw [div_pow, ← PadicComplex.LogTheory.exp_nat_mul hi, ← map_pow,
      mul_div_cancel₀ _ (by exact_mod_cast NeZero.ne n), LogData.root_pow, exp_z]
    simp
  obtain ⟨s, -, hs⟩ := ((isPrimitiveRoot_tateRoot n).map_of_injective
    T.tau.injective).eq_pow_of_pow_eq_one h
  exact ⟨s, by rw [tateChar_natCast, map_pow, hs,
    mul_div_cancel₀ _ (PadicComplex.exp_ne_zero hi)]⟩

private lemma exists_log (a : I → ℂ_[p]) (ha : ∀ i, IsAlgebraic ℚ (a i)) (hn : ∀ i, a i ≠ 0) :
    ∃ (K : IntermediateField ℚ ℂ), NumberField K ∧
      ∃ (L : LogData K I) (tau : qbar →+* ℂ_[p]), ∀ i, tau (L.alpha i) = a i := by
  let F := algebraicClosure ℚ ℂ_[p]
  have : IsAlgClosure ℚ F := algebraicClosure.isAlgClosure ..
  let e := IsAlgClosure.equiv ℚ qbar F
  let tau := (F.val.comp e.toAlgHom).toRingHom
  let α (i : I) := e.symm ⟨_, mem_algebraicClosure_iff.mpr (ha i)⟩
  have he (i : I) : tau (α i) = a i :=
    congrArg Subtype.val (e.apply_symm_apply _)
  let K := IntermediateField.adjoin ℚ (Set.range (fun i => (α i : ℂ)))
  have hK : FiniteDimensional ℚ K := by
    apply IntermediateField.finiteDimensional_adjoin
    rintro _ ⟨i, rfl⟩
    exact (α i).property
  refine ⟨K, @NumberField.mk _ _ _ hK, ⟨α, ?_, fun i => Complex.log (α i), ?_⟩, tau, he⟩
  · exact fun i => IntermediateField.subset_adjoin _ _ ⟨i, rfl⟩
  · intro i; refine Complex.exp_log fun h => hn i ?_
    have : α i = 0 := Subtype.ext h
    rw [← he, this, map_zero]

open MvPolynomial

private lemma bad_step [Nonempty I] (z : I → ℂ_[p]) (hz : ∀ i, ‖z i‖ ≤ 1) (k : ℕ)
    (h : ∀ C : ℝ, 0 < C → ∃ H : ℝ, 2 ≤ H ∧ ∃ A : MvPolynomial I ℤ, A ≠ 0 ∧
      A.totalDegree ≤ k ∧ (∀ m, ‖A.coeff m‖ ≤ H) ∧ ‖aeval z A‖ < H ^ (-C))
    (r : ℝ) (hr : 0 < r) :
    ∃ b : ℝ, r ≤ b ∧ ∃ f : Box (cube I (k+1)) → ℤ, f ≠ 0 ∧ f 0 = 0 ∧
      (∀ u, ‖f u‖ ≤ exp b) ∧ ‖(fun i => (f i : ℂ_[p])) ⬝ᵥ pt _ z‖ ≤ exp (-(r*b)) := by
  classical
  let s := 1 + r / Real.log 2
  have h2 : 0 < Real.log 2 := Real.log_pos (by norm_num)
  have hs : 1 ≤ s := le_add_of_nonneg_right (by positivity)
  obtain ⟨H, hH, A, hA, hd, ha, hv⟩ := h (r * s) (by positivity)
  have hH' : 0 < H := by linarith
  have hl := Real.log_le_log (by norm_num) hH
  let i : I := Classical.ofNonempty
  have hdeg : totalDegree (X i * A) ≤ k + 1 := by
    refine (totalDegree_mul ..).trans ?_
    rw [totalDegree_X, add_comm]
    omega
  let f (u : Box (cube I (k+1))) := coeff u.val (X i * A)
  have hf : poly f = X i * A := poly_coeff_cube hdeg
  refine ⟨s * Real.log H, ?_, f, ?_, ?_, ?_, ?_⟩
  · refine le_trans ?_ (mul_le_mul_of_nonneg_left hl (by positivity : 0 ≤ s))
    unfold s; rw [add_mul, div_mul_cancel₀ _ h2.ne']
    linarith
  · intro h0
    apply mul_ne_zero (X_ne_zero i) hA
    rw [← hf, h0]
    simp [poly]
  · simp [f, coeff_X_mul_apply]
  · intro u
    have : H ≤ exp (s * Real.log H) := by
      rw [← Real.log_le_iff_le_exp hH']
      exact le_mul_of_one_le_left (by linarith) hs
    unfold f; rw [coeff_X_mul_apply]
    split
    · exact (ha _).trans this
    · rw [norm_zero]; positivity
  · have he : aeval z (poly f) = (fun i => (f i : ℂ_[p])) ⬝ᵥ pt _ z := by
      simpa using! eval₂Hom_poly f (algebraMap ℤ ℂ_[p]) z
    rw [← he, hf, map_mul, aeval_X, norm_mul]
    refine (mul_le_of_le_one_left (norm_nonneg _) (hz i)).trans (hv.le.trans ?_)
    rw [Real.rpow_def_of_pos hH', mul_comm, neg_mul, mul_assoc]

end Trial

theorem localLaw_of_no_trial
    (h : ∀ (p : ℕ) [Fact p.Prime] (K : IntermediateField ℚ ℂ) [NumberField K]
        (I : Type) [Fintype I] [DecidableEq I] (d : I →₀ ℕ) [Nontrivial (Box d)],
        Trial p K d → False) :
    LocalLaw := by
  intro p hp s hs a ha hsmall hind k _
  by_contra! hbad
  have hrad i := (hsmall i).trans_le Trial.radius_le
  have hn (i) : a i ≠ 0 := by
    have := (hrad i).trans (PadicComplex.expRadius_lt_one p)
    intro he; simp [he] at this
  obtain ⟨K, hK, L, tau, he⟩ := Trial.exists_log a ha hn
  let z := PadicComplex.log ∘ a
  have hz (i) : ‖z i‖ < ((p : ℝ) ^ 4)⁻¹ :=
    (PadicComplex.norm_log (hrad i)).trans_lt (hsmall i)
  have hz' (i) : ‖z i‖ ≤ 1 :=
    (hz i).le.trans (Trial.radius_le.trans (PadicComplex.expRadius_lt_one p).le)
  have : NeZero s := ⟨hs.ne'⟩
  choose b hb f hf hf0 hfbd hv using
    (fun m : ℕ => Trial.bad_step z hz' k hbad (m+1) (by positivity))
  have hlim : Tendsto (fun m : ℕ => (m : ℝ) + 1) atTop atTop :=
    tendsto_atTop_mono (fun _ => le_add_of_nonneg_right zero_le_one) tendsto_natCast_atTop_atTop
  refine h p K _ (cube _ (k+1)) ⟨L, ?_, z, tau, hz, ?_, b, tendsto_atTop_mono hb hlim,
    f, hf, hf0, hfbd, ?_⟩
  · intro e heq
    apply hind
    simpa only [map_prod, map_zpow₀, he, map_one] using congrArg tau heq
  · intro i; rw [he]; exact PadicComplex.exp_log (hrad i)
  · intro C
    filter_upwards [hlim.eventually (eventually_ge_atTop C)] with m hm
    exact (hv m).trans (Real.exp_le_exp.mpr (neg_le_neg (mul_le_mul_of_nonneg_right hm
      (le_trans (by positivity) (hb m)))))

end OAI.NumberTheory.Transcendence.PadicLogarithms
end
end
end

section
-- module Solutions.OAIQ840LP.Transcendence_PadicLogarithms_Horizontal
attribute [-instance] _root_.OAI.NumberTheory.Transcendence.Arith.Dioph.isAlgebraic_algebraicClosure_rat _root_.OAI.NumberTheory.Transcendence.Arith.instCharZeroClosureAt _root_.OAI.NumberTheory.Transcendence.Arith.instCharZeroCompletedAt _root_.OAI.NumberTheory.Transcendence.Arith.instFintypePPlace _root_.OAI.NumberTheory.Transcendence.Tensor.Diagonal.instFiniteSigned _root_.OAI.NumberTheory.Transcendence.zhatFact
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

/-!
# Horizontal directions

For a hypothetical trial sequence we define a submodule W of the Betti lattice:
those vectors whose periods are always very nearly killed by the de Rham rows.
The rigidity argument will imply a certain invariance (`Stable`) of this lattice.
From it we derive

* W is exactly killed by all these rows in the tail (ultrafilter sense),
* the constant coordinate vanishes everywhere on W,
* the augmented lattice W' (adding the constant direction) has useful stability properties.

We need W at the good evaluation to get many separated planes;
we need W' at terminal evaluations to get few planes. The transition to W'
can be made after a local bridge: after p-adic splitting change of coordinates,
our row already very nearly kills W'. The stability of W' is what ensures that
on return to archimedean places we won't lose this gain.
-/

section
noncomputable section
set_option autoImplicit false

namespace OAI.NumberTheory.Transcendence.PadicLogarithms

open Filter Matrix Box
open Real (exp)

section Cast

variable {A B : Type}

variable (R : Type) [CommRing R]

lemma ivec_apply (v : B → ℤ) (i : B) : ivec R v i = v i := rfl

lemma ivec_int (v : B → ℤ) : ivec ℤ v = v := by ext; simp [ivec_apply]

lemma ivec_single [DecidableEq B] (i : B) (x : ℤ) :
    ivec R (Pi.single i x) = Pi.single i (x : R) := by
  ext j
  by_cases h : j = i <;> simp [ivec_apply, h]

lemma ivec_dot [Fintype B] (x y : B → ℤ) :
    ivec R x ⬝ᵥ ivec R y = (x ⬝ᵥ y : ℤ) := by
  simp [ivec_apply, dotProduct]

lemma ivec_mulVec [Fintype B] (M : Matrix A B ℤ) (x : B → ℤ) :
    ivec R (M *ᵥ x) = M.map (Int.castRingHom R) *ᵥ ivec R x :=
  funext ((Int.castRingHom R).map_mulVec M x)

variable {R} [Fintype B]

lemma kills_ivec (W : Submodule ℤ (B → ℤ)) (f : B → ℤ)
    (h : ∀ x ∈ W, f ⬝ᵥ x = 0) : Kills W (ivec R f) :=
  fun x hx => by rw [ivec_dot, h x hx, Int.cast_zero]

end Cast

namespace Trial

variable {p : ℕ} [Fact p.Prime] {K : IntermediateField ℚ ℂ}
  {I : Type} [Fintype I] {d : I →₀ ℕ}
variable (T : Trial p K d)

lemma mem_W (x : Box d → ℤ) : x ∈ T.W ↔
    ∀ C, ∀ᶠ m in tail, ‖T.row ℂ m ⬝ᵥ T.P.val *ᵥ ivec ℂ x‖ ≤ exp (-(C*T.b m)) := Iff.rfl

lemma separation {x : Box d → ℤ} (hx : x ∉ T.W) :
    ∃ C, ∀ᶠ m in tail, exp (-(C*T.b m)) ≤ ‖T.row ℂ m ⬝ᵥ T.P.val *ᵥ ivec ℂ x‖ := by
  rw [mem_W, not_forall] at hx
  obtain ⟨C, h⟩ := hx
  unfold tail at h
  exact ⟨C, (Ultrafilter.eventually_not.mpr h).mono fun m hm => (not_le.mp hm).le⟩

variable {T} {R : Type} [CommRing R] [IsDomain R] [CharZero R]

lemma Stable.kills_raw (h : T.Stable) {f : Box d → R} (hf : Kills T.W f)
    (c : R) (a : I → R) : Kills T.W (f ᵥ* raw d c a) := by
  obtain ⟨s, t, hs, ht, hw⟩ := h
  intro x hx
  rw [← dotProduct_mulVec]
  have hi : Function.Injective (Int.castRingHom R) := Int.cast_injective
  refine dot_raw_eq_zero (hs.image hi.injOn) (ht.image hi.injOn) ?_ c a
  rintro _ ⟨c, hc, rfl⟩ a ha
  choose b hb hb' using ha
  rw [← funext hb', ← map_raw, ← ivec_mulVec]
  exact hf _ (hw c hc b hb x hx)

lemma Stable.kills_mat (h : T.Stable) {f : Box d → R} (hf : Kills T.W f)
    (c : Rˣ) (a : I → R) : Kills T.W (f ᵥ* (rep d).mat c a) := by
  intro x hx
  rw [mat_eq, vecMul_smul, smul_dotProduct, h.kills_raw hf _ _ _ hx, smul_zero]

private lemma Stable.inverse_mem (h : T.Stable) {x : Box d → ℤ} (hx : x ∈ T.W) :
    (T.P⁻¹).val *ᵥ ivec ℂ x ∈ T.horizontal := by
  rw [← Subspace.forall_mem_dualAnnihilator_apply_eq_zero_iff]
  intro f hf
  obtain ⟨v, rfl⟩ := (dotProductEquiv ℂ (Box d)).surjective f
  have hv : Kills T.W v := fun y hy => (Submodule.mem_dualAnnihilator _).mp hf _ hy
  change v ⬝ᵥ _ = 0
  rw [dotProduct_mulVec, P, AffRep.period, AffRep.inv_gl, AffRep.val_gl]
  exact h.kills_mat hv _ _ _ hx

private lemma Stable.eventually_dot_eq_zero (h : T.Stable) {x : Box d → ℤ} (hx : x ∈ T.W) :
    ∀ᶠ m in tail, T.f m ⬝ᵥ x = 0 := by
  filter_upwards [h.inverse_mem hx 1, T.tail_b.eventually (eventually_gt_atTop 0)] with m hm hb
  rw [mulVec_mulVec, Units.mul_inv, one_mulVec, show T.row ℂ m = ivec ℂ (T.f m) by rfl,
    ivec_dot, one_mul, Complex.norm_intCast] at hm
  have hlt := hm.trans_lt (Real.exp_lt_one_iff.mpr (neg_neg_of_pos hb))
  by_contra hn
  apply hlt.not_ge
  exact_mod_cast Int.one_le_abs hn

lemma Stable.eventually_kills (h : T.Stable) :
    ∀ᶠ m in tail, ∀ x ∈ T.W, T.f m ⬝ᵥ x = 0 := by
  obtain ⟨s, hs⟩ := isNoetherian_def.mp inferInstance T.W
  have : ∀ᶠ m in tail, ∀ x : s, T.f m ⬝ᵥ x.val = 0 :=
    eventually_all.mpr fun x =>
      h.eventually_dot_eq_zero (hs ▸ Submodule.subset_span x.property)
  filter_upwards [this] with m hm
  rw [← hs]
  change Submodule.span ℤ _ ≤ LinearMap.ker (dotProductEquiv ℤ (Box d) (T.f m))
  exact Submodule.span_le.mpr fun x hx => hm ⟨x, hx⟩

lemma Stable.zero_coord (h : T.Stable) {x : Box d → ℤ} (hx : x ∈ T.W) : x 0 = 0 := by
  obtain ⟨m, hm⟩ := h.eventually_kills.exists
  have hf : Kills T.W (T.f m) := fun y hy => by rw [ivec_int]; exact hm _ hy
  by_contra hn
  apply T.f_ne m
  apply eq_zero_of_pt
  intro a
  have := h.kills_raw hf 0 a x hx
  rw [ivec_int, ← dotProduct_mulVec, raw_const, dotProduct_smul, smul_eq_mul] at this
  exact (mul_eq_zero.mp this).resolve_left hn

variable (T)

lemma mem_W' (x : Box d → ℤ) : x ∈ T.W' ↔ x - Pi.single 0 (x 0) ∈ T.W := Iff.rfl

lemma single_mem_W' (a : ℤ) : Pi.single 0 a ∈ T.W' := by simp [mem_W']

variable {T}

lemma Stable.W_le_W' (h : T.Stable) : T.W ≤ T.W' := by
  intro x hx
  simpa [mem_W', h.zero_coord hx] using hx

omit [IsDomain R] [CharZero R] in
lemma Stable.kills_W'_iff (h : T.Stable) (f : Box d → R) :
    Kills T.W' f ↔ Kills T.W f ∧ f 0 = 0 := by
  constructor
  · intro hf
    exact ⟨fun x hx => hf _ (h.W_le_W' hx),
      by simpa [ivec_single] using hf _ (T.single_mem_W' 1)⟩
  · rintro ⟨hf, h0⟩ x hx
    simpa [ivec_single, h0] using hf _ ((T.mem_W' x).mp hx)

omit [IsDomain R] [CharZero R] in
lemma Stable.kills_W'_zap (h : T.Stable) {f : Box d → R} (hf : Kills T.W f) :
    Kills T.W' (f - Pi.single 0 (f 0)) := by
  rw [h.kills_W'_iff]
  refine ⟨fun x hx => ?_, by simp⟩
  rw [sub_dotProduct, hf x hx, single_dotProduct, ivec_apply, h.zero_coord hx]
  simp

lemma Stable.kills_W'_mat (h : T.Stable) {f : Box d → R}
    (hf : Kills T.W' f) (c : Rˣ) :
    Kills T.W' (f ᵥ* (rep d).mat c 0) := by
  rw [h.kills_W'_iff] at *
  refine ⟨h.kills_mat hf.1 _ _, ?_⟩
  rw [mat_eq, raw_diag, vecMul_smul, Pi.smul_apply, vecMul_diagonal, hf.2, zero_mul, smul_zero]

lemma Stable.exists_nonzero_kills (h : T.Stable) :
    ∃ f : Box d → ℂ, f ≠ 0 ∧ Kills T.W' f := by
  obtain ⟨m, hm⟩ := h.eventually_kills.exists
  exact ⟨T.row ℂ m, T.row_ne ℂ m, (h.kills_W'_iff _).mpr
    ⟨kills_ivec _ _ hm, T.row_zero _ _⟩⟩

variable (T)

lemma free_W' : Module.Free ℤ ((Box d → ℤ) ⧸ T.W') := by
  let f := (T.horizontal.mkQ.toAddMonoidHom.comp
    ((ivec ℂ).comp zap.toAddMonoidHom)).toIntLinearMap
  have hf : T.W' = LinearMap.ker f := by
    ext x
    exact (Submodule.Quotient.mk_eq_zero T.horizontal (x := ivec ℂ (zap x))).symm
  rw [hf]
  have : Module.IsTorsionFree ℤ ((Box d → ℂ) ⧸ T.horizontal) := Module.IsTorsionFree.trans ℂ
  have : Module.Free ℤ (LinearMap.range f) := Module.free_of_finite_type_torsion_free'
  exact Module.Free.of_equiv f.quotKerEquivRange.symm

end Trial

section Frame

variable {B : Type} [Fintype B] [DecidableEq B] {W : Submodule ℤ (B → ℤ)} {r : ℕ}

lemma Frame.exists_of_free (W : Submodule ℤ (B → ℤ)) [Module.Free ℤ ((B → ℤ) ⧸ W)] :
    ∃ r, Nonempty (Frame W r) := by
  have : Module.Finite ℤ ((B → ℤ) ⧸ W) := Module.Finite.of_surjective W.mkQ W.mkQ_surjective
  let e := (Module.finBasis ℤ ((B → ℤ) ⧸ W)).equivFun
  let f := e.toLinearMap.comp W.mkQ
  obtain ⟨g, hg⟩ := Module.projective_lifting_property f LinearMap.id
    (e.surjective.comp W.mkQ_surjective)
  refine ⟨_, ⟨LinearMap.toMatrix' f, LinearMap.toMatrix' g, ?_, ?_⟩⟩
  · rw [← LinearMap.toMatrix'_comp, hg, LinearMap.toMatrix'_id]
  · intro x
    rw [LinearMap.toMatrix'_mulVec]
    change e (Submodule.Quotient.mk x) = 0 ↔ _
    rw [map_eq_zero_iff _ e.injective, Submodule.Quotient.mk_eq_zero]

variable (F : Frame W r) {R : Type} [CommRing R]

omit [DecidableEq B] in
lemma Frame.kills (κ : Fin r → R) :
    Kills W (κ ᵥ* F.proj.map (Int.castRingHom R)) := by
  intro x hx
  rw [← dotProduct_mulVec, ← ivec_mulVec, (F.ker x).mpr hx, map_zero, dotProduct_zero]

lemma Frame.factor {f : B → R} (hf : Kills W f) :
    ∃ κ, f = κ ᵥ* F.proj.map (Int.castRingHom R) := by
  use f ᵥ* F.lift.map (Int.castRingHom R)
  have h (x : B → ℤ) := hf (x - F.lift *ᵥ (F.proj *ᵥ x)) ((F.ker _).mp (by
    rw [mulVec_sub, mulVec_mulVec, F.proj_lift, one_mulVec, sub_self]))
  ext i
  specialize h (Pi.single i 1)
  rw [map_sub, ivec_mulVec, ivec_mulVec, ivec_single, dotProduct_sub, dotProduct_mulVec,
    dotProduct_mulVec] at h
  simpa [sub_eq_zero] using h

end Frame

lemma Trial.exists_frame {p : ℕ} [Fact p.Prime] {K : IntermediateField ℚ ℂ}
    {I : Type} [Fintype I] {d : I →₀ ℕ} (T : Trial p K d) :
    ∃ r, Nonempty (Frame T.W' r) :=
  have := T.free_W'
  Frame.exists_of_free T.W'

end OAI.NumberTheory.Transcendence.PadicLogarithms
end
end
end

section
-- module Solutions.OAIQ840LP.Transcendence_PadicLogarithms_SplitDrop
attribute [-instance] _root_.OAI.NumberTheory.Transcendence.Arith.Dioph.isAlgebraic_algebraicClosure_rat _root_.OAI.NumberTheory.Transcendence.Arith.PPlace.instNonempty _root_.OAI.NumberTheory.Transcendence.Arith.instFintypePPlace _root_.OAI.NumberTheory.Transcendence.Mobile.Layout.deg_pos _root_.OAI.NumberTheory.Transcendence.Mobile.Layout.instCoeConfig _root_.OAI.NumberTheory.Transcendence.Mobile.Layout.instNeZeroNatN _root_.OAI.NumberTheory.Transcendence.Mobile.Layout.instNonemptyCarry _root_.OAI.NumberTheory.Transcendence.Mobile.Layout.k_pos _root_.OAI.NumberTheory.Transcendence.Tensor.Diagonal.instFiniteSigned _root_.OAI.NumberTheory.Transcendence.Tensor.Layout.instNonemptyLeg _root_.OAI.NumberTheory.Transcendence.zhatFact
attribute [-simp] _root_.OAI.NumberTheory.Transcendence.Arith.Emb.base_galois _root_.OAI.NumberTheory.Transcendence.Arith.Emb.base_place _root_.OAI.NumberTheory.Transcendence.Arith.Emb.logs_zero _root_.OAI.NumberTheory.Transcendence.Arith.Emb.place_abv _root_.OAI.NumberTheory.Transcendence.Mobile.Layout.Alignment.aff_dress _root_.OAI.NumberTheory.Transcendence.Mobile.Layout.Alignment.change_fst _root_.OAI.NumberTheory.Transcendence.Mobile.Layout.Alignment.change_snd _root_.OAI.NumberTheory.Transcendence.Mobile.Layout.Alignment.perm_dress _root_.OAI.NumberTheory.Transcendence.Mobile.Layout.reduce_vals _root_.OAI.NumberTheory.Transcendence.PadicLogarithms.Torus.zero_alpha _root_.OAI.NumberTheory.Transcendence.PadicLogarithms.Torus.zero_beta
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

/-!
# The drop after splitting

Here we use the **p-adic** smallness of the values in the trial.

* The graph samples belong to a hyperplane, varying the point of the hyperplane
  independently at each sample.
* Good grid: detect order n^(r+1) different hyperplanes using stability and the
  definition of W. Here r is the rank of the quotient by W'.
* Over p, apply the splitting bridge and choose new hyperplane samples to fit
  the de Rham change, up to a tiny error. The new hyperplanes must contain W'.
* Terminal: for the new hyperplane samples we can only detect order n^r different
  hyperplanes.

This produces an impossible drop at the mobile sensor.
-/

noncomputable section
set_option autoImplicit false

namespace OAI.NumberTheory.Transcendence.PadicLogarithms.Trial

open Mobile Filter Matrix Box
open Arith
open Real (exp log)

/-! ## Uniformity conventions and bounds -/

section Helpers

variable {A B : Type} [Fintype A] [Fintype B]

private lemma mulVec_bound (M : Matrix A B ℤ) {x : B → ℤ} {R : ℝ} (hR : 0 ≤ R)
    (hx : ∀ i, ‖x i‖ ≤ R) (i : A) :
    ‖(M *ᵥ x) i‖ ≤ stretch M * R := by
  change ‖∑ j, M i j * x j‖ ≤ _
  calc
    _ ≤ ∑ j, ‖M i j‖ * R := norm_sum_le_of_le _ fun j _ => by
      rw [norm_mul]
      exact mul_le_mul_of_nonneg_left (hx _) (norm_nonneg _)
    _ ≤ _ := by
      rw [← Finset.sum_mul]
      exact mul_le_mul_of_nonneg_right
        (Finset.single_le_sum (f := fun i => ∑ j, ‖M i j‖)
          (by intros; positivity) (Finset.mem_univ i)) hR

omit [Fintype B] in
private lemma frac_eq (n : ℕ) (x : B → ℤ) :
    frac n x = (n : ℂ)⁻¹ • ivec ℂ x :=
  funext fun _ => div_eq_inv_mul ..

omit [Fintype B] in
private lemma frac_le {n : ℕ} (hn : 0 < n) {x : B → ℤ} {i : B} {R : ℝ}
    (hx : ‖x i‖ ≤ R * n) : ‖frac n x i‖ ≤ R := by
  simpa only [frac, norm_div, Complex.norm_intCast, Complex.norm_natCast,
    div_le_iff₀ (show (0 : ℝ) < n by positivity)] using! hx

private lemma eventually_all_le {X : Type} {L : Filter X} {g : X → ℝ}
    (hg : Tendsto g L atTop) (f : B → ℝ) :
    ∀ᶠ x in L, ∀ i, f i ≤ g x :=
  eventually_all.mpr fun _ => hg.eventually (eventually_ge_atTop _)

private lemma series_valid {c : Config} (M : Matrix A B ℤ) (l : Labels B c)
    {b : ℝ} (hb : ∀ i j, ‖M i j‖ ≤ exp b) (h0 : 0 ≤ c.ℓ)
    (hℓ : b + log (Fintype.card A) + log (Fintype.card B) + 1 ≤ c.ℓ) :
    (series M l).Valid := by
  refine ⟨_, Emb.light_arch c.ℓ, fun v => v.arch_nonneg h0, (Emb.mean_arch _).le, ?_⟩
  intro v u hu s i
  unfold Emb.arch
  split
  · refine (family_bound v.cHom ?_ hu s i).trans (Real.exp_le_exp.mpr hℓ)
    intro i j
    rw [map_apply, Int.coe_castRingHom, map_intCast]
    apply le_trans _ (hb i j)
    simpa using (norm_zsmul_le (M i j) (1 : completedAt v.base))

  · rename_i hv
    have := completedAt.isUltrametricDist hv
    refine family_bound_ultra v.cHom ?_ hu s i
    intro i j
    rw [map_apply, Int.coe_castRingHom, map_intCast, Real.exp_zero]
    exact IsUltrametricDist.norm_intCast_le_one _ _

/-- Specialization of family_apply from Mobile.Graph. -/
private lemma series_apply {R : Type} [Field R] {c : Config}
    (M : Matrix A B ℤ) (l : Labels B c) (σ : qbar →+* R)
    (u : A ⊕ (Sample B c × Bool × B) → R) (s : Sample B c) :
    (series M l).atPlace σ u s =
      skew ((fun i => u (Sum.inl i)) ᵥ* M.map (Int.castRingHom R))
        (fun i => u (Sum.inr (s, false, i))) (fun i => u (Sum.inr (s, true, i))) := by
  change MvPolynomial.eval₂Hom σ u ∘ skew _ _ _ = _
  rw [map_skew]
  congr 1 <;> funext i <;>
    simp only [Function.comp_apply, vecMul, dotProduct, map_apply, map_sum, map_mul,
      MvPolynomial.eval₂Hom_X', Int.coe_castRingHom, map_intCast]

end Helpers

variable {p : ℕ} [Fact p.Prime] {K : IntermediateField ℚ ℂ}
  {I : Type} [Fintype I] {d : I →₀ ℕ} {T : Trial p K d}
  {r : ℕ} (F : Frame T.W' r) {c : Config}

/-! ## Terminal planes -/

section Lift

variable {n : ℕ} [NeZero n]

private lemma reduce_stdLift {B : Type} (x : B → ZMod n) :
    ivec (ZMod n) (stdLift x) = x := by ext; simp [ivec_apply, stdLift]

private lemma stdLift_bound {B : Type} (x : B → ZMod n) (i : B) :
    ‖stdLift x i‖ ≤ n := by
  unfold stdLift
  generalize hy : (x i).val = y
  simpa using (Nat.cast_le (α := ℝ)).mpr (hy ▸ (x i).val_lt.le : y ≤ n)

private lemma reduce_corrected (x : Box d → ZMod n) :
    reduce n (corrected F x) = x := by
  change ivec (ZMod n) _ = _
  rw [corrected, sub_mulVec, one_mulVec, ← mulVec_mulVec, map_add, map_sub, ivec_mulVec,
      ivec_mulVec, ivec_mulVec, reduce_stdLift, reduce_stdLift]
  exact sub_add_cancel _ _

omit [NeZero n] in
private lemma proj_corrected (x : Box d → ZMod n) :
    F.proj *ᵥ corrected F x = stdLift (projectMod F x) := by
  rw [corrected, mulVec_add, mulVec_mulVec, Matrix.mul_sub, ← Matrix.mul_assoc, mulVec_mulVec,
    F.proj_lift]
  simp

private lemma frac_corrected (x : Box d → ZMod n) (i : Box d) :
    ‖frac n (corrected F x) i‖ ≤ terminalCost F := by
  apply frac_le (NeZero.pos n)
  rw [corrected, Pi.add_apply, terminalCost, add_mul]
  exact (norm_add_le ..).trans (add_le_add (mulVec_bound _ (by positivity) (stdLift_bound _) _)
    (mulVec_bound _ (by positivity) (stdLift_bound _) _))

end Lift

/-- Every terminal specialization gives points on at most n^r planes.
Pick a row after specialization (with fallback if zero), then observe its
pullback factors through the rank-r projection by stability. Corrected lifts
of the labels give exact control of the projection, hence the count. -/
private lemma terminal (h : T.Stable) (hn : 0 < c.n) (hs : terminalCost F ≤ exp c.frameBound)
    (hr : (c.n : ℝ)^r ≤ c.planeCount) (l : Labels (Box d) c)
    (σ : GQ) (g : GL (Box d) (ZMod c.n)) :
    Terminal (series F.proj l) ((rep d).period (LogData.zero K I)) σ g := by
  intro u _
  have : NeZero c.n := ⟨hn.ne'⟩
  let P := (rep d).period (LogData.zero K I)
  obtain ⟨f, hf, hfW, hf0⟩ : ∃ f, f ≠ 0 ∧ Kills T.W' f ∧
      ∀ s, f ⬝ᵥ (series F.proj l).atPlace (conjHom σ) u s = 0 := by
    by_cases hz : (fun i => u (Sum.inl i)) ᵥ* F.proj.map (Int.castRingHom ℂ) = 0
    · obtain ⟨f, hf, hfW⟩ := h.exists_nonzero_kills
      exact ⟨f, hf, hfW, fun s => by erw [series_apply, hz]; simp [skew]⟩
    · exact ⟨_, hz, F.kills _, fun s => by erw [series_apply]; exact dotProduct_skew ..⟩
  obtain ⟨κ, hκ⟩ : ∃ κ, f ᵥ* P.val = κ ᵥ* F.proj.map (Int.castRingHom ℂ) :=
    F.factor (h.kills_W'_mat hfW tatePeriodUnit)
  let vals (x : Fin r → ZMod c.n) := (c.n : ℂ)⁻¹ • (κ ⬝ᵥ ivec ℂ (stdLift x))
  let y s := g.val *ᵥ l s
  refine ⟨fun s => corrected F (y s), f ᵥ* P.val, Finset.univ.image vals,
    fun s => reduce_corrected F _, fun s i => (frac_corrected F _ _).trans hs, ?_, ?_, ?_⟩
  · intro he
    apply hf
    rw [← vecMul_one f, ← P.mul_inv, ← vecMul_vecMul, he, zero_vecMul]
  · refine (Nat.cast_le.mpr Finset.card_image_le).trans ?_
    simpa using hr
  · intro s
    rw [← dotProduct_mulVec, P_sumPoint, dotProduct_add, hf0, zero_add,
      dotProduct_mulVec, hκ, frac_eq, dotProduct_smul, ← dotProduct_mulVec, ← ivec_mulVec,
      proj_corrected]
    exact Finset.mem_image_of_mem vals (Finset.mem_univ _)

/-! ## Sample bridge -/

private lemma D_bound {x : Box d → ℂ_[p]} (hx : UnitBound x) :
    UnitBound (T.D.val *ᵥ x) := by
  intro i
  change ‖∑ j, _‖ ≤ 1
  refine IsUltrametricDist.norm_sum_le_of_forall_le_of_nonneg zero_le_one fun j _ => ?_
  change ‖(rep d).mat 1 (-T.z) i j * x j‖ ≤ 1
  rw [mat_eq, inv_one, Units.val_one, one_pow, one_smul, raw_apply, one_pow, mul_one, norm_mul]
  refine (mul_le_of_le_one_left (norm_nonneg _) ?_).trans (hx j)
  rw [norm_mul]
  refine (mul_le_of_le_one_left (norm_nonneg _)
    (IsUltrametricDist.norm_natCast_le_one _ _)).trans ?_
  rw [Finsupp.prod, norm_prod]
  apply Finset.prod_le_one (fun _ _ => norm_nonneg _)
  intro a _
  rw [norm_pow, Pi.neg_apply, norm_neg]
  exact pow_le_one₀ (norm_nonneg _) (T.norm_z_lt_one a).le

private lemma start_apply (m : ℕ) (l : Labels (Box d) c) (σ : qbar →+* ℂ_[p])
    (u : (T.start m l).Param → ℂ_[p]) (s : Sample (Box d) c) :
    (T.start m l).atPlace σ u s =
      skew (u (Sum.inl ()) • T.row ℂ_[p] m)
        (fun i => u (Sum.inr (s, false, i))) (fun i => u (Sum.inr (s, true, i))) := by
  refine (series_apply (replicateRow Unit (T.f m)) l σ u s).trans ?_
  congr 1
  ext i
  simp [vecMul, dotProduct, row_apply]

private lemma skew_sub {B R : Type} [Fintype B] [CommRing R] (f g x y : B → R) :
    skew f x y - skew g x y = skew (f - g) x y := by
  simp only [skew, sub_dotProduct, sub_smul]; abel

private lemma skew_GL {B R : Type} [Fintype B] [DecidableEq B] [CommRing R]
    (D : GL B R) (f x y : B → R) :
    D.val *ᵥ skew f x y = skew (f ᵥ* (D⁻¹).val) (D.val *ᵥ x) (D.val *ᵥ y) := by
  simp [skew, mulVec_sub, dotProduct_mulVec, vecMul_vecMul, mulVec_smul]

/-- Match samples after splitting: in the skew parametrization, transport both
vector parameters and change the row contragrediently, then remove its constant
entry. Stability puts the result in the terminal series. The error from removing
the constant entry is tiny precisely because the polynomial value is tiny. -/
private lemma bridge (h : T.Stable) (m : ℕ) (H : ℝ)
    (hW : Kills T.W (T.row ℂ_[p] m))
    (ht : ‖T.row ℂ_[p] m ⬝ᵥ pt d T.z‖ ≤ exp (-c.stepPrec H))
    (l : Labels (Box d) c) (σ τ : qbar →+* ℂ_[p]) (g : GL (Box d) (ZMod c.n)) :
    SampleBridge (T.start m l) (series F.proj (fun s => g.val *ᵥ l s)) σ τ T.D g H := by
  refine ⟨fun _ => rfl, ?_⟩
  intro u hu
  let a := u (Sum.inl ())
  let f := (a • T.row ℂ_[p] m) ᵥ* (T.D⁻¹).val
  have hd : (T.D⁻¹).val = (rep d).mat 1 T.z := by simp [D, AffRep.inv_gl]
  have hf : Kills T.W f := by
    unfold f
    rw [hd]
    apply h.kills_mat
    intro x hx
    rw [smul_dotProduct, hW x hx, smul_zero]
  have herr : ‖f 0‖ ≤ exp (-c.stepPrec H) := by
    rw [← mul_one (f 0), ← dotProduct_single]
    unfold f
    rw [hd, ← dotProduct_mulVec, mat_mulVec_origin, inv_one, Units.val_one, one_pow,
      one_smul, smul_dotProduct, norm_smul]
    exact (mul_le_of_le_one_left (norm_nonneg _) (hu _)).trans ht
  obtain ⟨κ, hκ⟩ := F.factor (h.kills_W'_zap hf)
  let v (s : Sample (Box d) c) (b : Bool) := T.D.val *ᵥ (fun i => u (Sum.inr (s,b,i)))
  refine ⟨Sum.elim κ (fun t => v t.1 t.2.1 t.2.2), fun s i => ?_⟩
  rw [series_apply, start_apply, skew_GL]
  change ‖(skew (κ ᵥ* _) (v s false) (v s true) - skew f (v s false) (v s true)) i‖ ≤ _
  rw [skew_sub, ← hκ, sub_right_comm, sub_self, zero_sub]
  have hv (b : Bool) : UnitBound (v s b) := D_bound (fun _ => hu _)
  refine norm_skew_ultra ?_ (hv _) (hv _) _
  intro j
  by_cases hj : j = 0
  · simpa [hj] using herr
  · simp [hj] <;> positivity

private lemma collapse [NumberField K] (h : T.Stable)
    (hn : 0 < c.n) (hs : terminalCost F ≤ exp c.frameBound)
    (hr : (c.n : ℝ)^r ≤ c.planeCount) (hcp : c.n.Coprime p)
    (hmass : c.mass ≤ (Module.finrank ℚ K : ℝ)⁻¹)
    (valid_end : ∀ l : Labels (Box d) c, (series F.proj l).Valid)
    {J : Type} [Fintype J] [DecidableEq J]
    {w w' : World (Box d) c J}
    (hw : Torus.Ready (rep d) T.logData w)
    (hw' : Torus.Ready (rep d) (LogData.zero K I) w')
    (hb : Torus.Splits (rep d) T.logData w w')
    (m : ℕ) (hW : Kills T.W (T.row ℂ_[p] m))
    (ht : ‖T.row ℂ_[p] m ⬝ᵥ pt d T.z‖ ≤ exp (-c.stepPrec w.H))
    (l : Labels (Box d) c) (valid_start : (T.start m l).Valid) :
    Collapse w (T.start m l) 1 := by
  have hterm (l' : Labels (Box d) c) : Collapse w' (series F.proj l') 0 := by
    rw [Collapse]
    refine ⟨hw'.valid, valid_end _, hw'.localizes, (Often.fixing K).mono hmass fun σ hσ => ?_⟩
    refine ⟨_, hw'.remarks ⟨σ, hσ⟩, ?_⟩
    rw [hw'.period]
    exact terminal F h hn hs hr l' _ _
  obtain ⟨S, -, hell⟩ := T.exists_split c.n hcp
  rw [Collapse]
  refine ⟨hw.valid, valid_start, .inr ⟨p, inferInstance, S.tau, ?_⟩⟩
  refine (Often.fixing K).mono hmass fun σ hσ => ?_
  have hb' := hb p S ⟨σ, hσ⟩
  rw [hell] at hb'
  exact ⟨_, _, ⟨_, _, _, hb', bridge F h m _ hW ht l _ _ _⟩, hterm _⟩

/-! ## Good grid -/

private lemma card_grid (n r : ℕ) : Fintype.card (Grid n r) = n ^ (r+1) := by
  simp [Grid, pow_succ']

private lemma offset_bound {n : ℕ} (hn : 0 < n) (x : Grid n r) (i : Box d) :
    ‖frac n (offset F x) i‖ ≤ 1 + stretch F.lift := by
  have hv (v : Fin n) : ‖(v.val : ℤ)‖ ≤ n := by simp
  apply frac_le hn
  rw [offset, Pi.add_apply, add_mul, one_mul]
  refine (norm_add_le ..).trans (add_le_add ?_ (mulVec_bound _ (by positivity) (fun _ => hv _) _))
  by_cases hi : i = 0
  · simp [hi]
  · simp [hi]

private lemma proj_offset {n : ℕ} (x : Grid n r) :
    F.proj *ᵥ offset F x = fun i => ((x.2 i).val : ℤ) := by
  rw [offset, mulVec_add, mulVec_mulVec, F.proj_lift, one_mulVec,
    (F.ker _).mpr (T.single_mem_W' _), zero_add]

private lemma offset_sep {n : ℕ} (h : T.Stable) {x y : Grid n r} (hne : x ≠ y) :
    offset F x - offset F y ∉ T.W := by
  intro hxy
  have hp := (F.ker _).mpr (h.W_le_W' hxy)
  rw [mulVec_sub, proj_offset, proj_offset, sub_eq_zero] at hp
  have hv : x.2 = y.2 := by
    funext i; exact Fin.ext (Int.ofNat_inj.mp (congrFun hp i))
  have h0 := h.zero_coord hxy
  rw [offset, offset, hv, add_sub_add_right_eq_sub] at h0
  simp [sub_eq_zero] at h0
  exact hne (Prod.ext (Fin.ext h0) hv)

private lemma read_sep_one {n : ℕ} (hn : 0 < n) (h : T.Stable) {x y : Grid n r} (hne : x ≠ y) :
    ∃ C, ∀ᶠ m in tail,
      exp (-(C*T.b m)) ≤ ‖readAt F n m x - readAt F n m y‖ := by
  obtain ⟨C, hC⟩ := T.separation (offset_sep F h hne)
  use C + 1
  filter_upwards [hC, (Real.tendsto_exp_atTop.comp T.tail_b).eventually
    (eventually_ge_atTop (n : ℝ))] with m hm hn'
  rw [readAt, readAt, ← dotProduct_sub, ← mulVec_sub, frac_eq, frac_eq, ← smul_sub,
    ← map_sub, mulVec_smul, dotProduct_smul, norm_smul, norm_inv, Complex.norm_natCast]
  have hi := inv_anti₀ (by positivity) (show (n : ℝ) ≤ exp (T.b m) from hn')
  rw [add_mul, one_mul, neg_add_rev, Real.exp_add, Real.exp_neg (T.b m)]
  exact mul_le_mul hi hm (Real.exp_pos _).le (by positivity)

/-- Their period readings are separated on the tail,
with a rate possibly depending on n. -/
private lemma read_sep {n : ℕ} (hn : 0 < n) (h : T.Stable) :
    ∀ᶠ C : ℝ in atTop, ∀ᶠ m in tail,
      ∀ x y : Grid n r, x ≠ y →
        exp (T.b m - C*T.b m) ≤ ‖readAt F n m x - readAt F n m y‖ := by
  simp only [eventually_all]
  intro x y hne
  obtain ⟨c, hc⟩ := read_sep_one F hn h hne
  filter_upwards [eventually_ge_atTop (c+1)] with C hC
  filter_upwards [hc, T.tail_b.eventually (eventually_ge_atTop 0)] with m hm hb
  refine (Real.exp_le_exp.mpr ?_).trans hm
  linarith only [mul_le_mul_of_nonneg_right hC hb]

private lemma good (m : ℕ)
    (hn : 0 < c.n)
    (hs : 1 + stretch F.lift ≤ exp c.s)
    (hD : c.D (Box d) ≤ c.n ^ (r+1))
    (hP : GLBound c.s T.P)
    (hb : 1 ≤ T.b m) (hsb : (c.s : ℝ) ≤ T.b m)
    (hcard : log (Fintype.card (Box d)) ≤ T.b m)
    (hell : 10 * T.b m ≤ c.ℓ)
    (hsep : ∀ x y : Grid c.n r, x ≠ y →
      exp (T.b m - c.ℓ) ≤ ‖readAt F c.n m x - readAt F c.n m y‖) :
    ∃ l : Labels (Box d) c, (T.start m l).Good T.P ∧ (T.start m l).Valid := by
  obtain ⟨e⟩ : Nonempty (Fin (c.D (Box d)) ↪ Grid c.n r) :=
    Function.Embedding.nonempty_of_card_le (by rw [card_grid, Fintype.card_fin]; exact hD)
  have hm := Real.exp_le_exp.mpr hsb
  have hPb : GLBound (T.b m) T.P :=
    ⟨fun i j => (hP.1 i j).trans hm, fun i j => (hP.2 i j).trans hm⟩
  have hf : ∀ i, ‖refHom (T.row qbar m i)‖ ≤ exp (T.b m) := by
    intro i; rw [map_row, row_apply, Complex.norm_intCast]; exact T.f_bound _ _
  have heq : refHom ∘ T.row qbar m = T.row ℂ m := funext (T.map_row refHom m)
  obtain ⟨l, -, hl⟩ := exists_good_graph (U := c.ℓ) hsb hb hcard hell hPb (T.row_ne _ _) hf
    (offset F ∘ e) (fun j i => (offset_bound F hn _ i).trans hs)
    (fun j k hjk => by rw [heq]; exact hsep _ _ (e.injective.ne hjk))
  refine ⟨l, hl.good, series_valid (replicateRow Unit (T.f m)) l (fun _ => T.f_bound m)
    (by linarith only [hb, hell]) ?_⟩
  simp; linarith only [hb, hell, hcard]

/-! ## Choosing the scales -/

/-- We can fit k strictly between n^r and n^(r+1):
choose n=m^2, k=m^(2r+1), m close enough to exp(s^1000)
while prime to p. -/
private lemma levels_exist (p b r : ℕ) [hp : Fact p.Prime] :
    ∀ᶠ s in atTop, ∃ k n, Levels p b r s k n := by
  obtain ⟨z, hz⟩ := exists_nat_gt (exp 1)
  let q := p*z+1
  have hq : 0 < q := Nat.succ_pos _
  have hp2 : 1 ≤ log (q : ℝ) := by
    rw [Real.le_log_iff_exp_le (by positivity)]
    exact hz.le.trans (Nat.cast_le.mpr ((Nat.le_mul_of_pos_left z hp.out.pos).trans (Nat.le_succ _)))
  filter_upwards [eventually_ge_atTop (2*r+1), eventually_ge_atTop (200*b),
    (tendsto_natCast_atTop_atTop (R := ℝ)).eventually
      ((Real.tendsto_exp_div_pow_atTop 1000).eventually
        (eventually_ge_atTop ((2*r+2)* log (q : ℝ))))] with s hs hsb he
  have hs' : (2:ℝ)*r+1 ≤ s := by exact_mod_cast hs
  have hs1 : 1 ≤ (s:ℝ) := by linarith only [hs', Nat.cast_nonneg (α := ℝ) r]
  let m := q^(s^1000)
  have hm : (1 : ℝ) ≤ m := by exact_mod_cast (show 1 ≤ m by exact pow_pos hq _)
  have hmpos : (0 : ℝ) < m := by positivity
  have hl : log (m : ℝ) = (s : ℝ)^1000 * log (q : ℝ) := by simp [m, Real.log_pow]
  have hx : exp ((s : ℝ)^1000) ≤ m := by
    rw [← Real.le_log_iff_exp_le hmpos, hl]
    exact le_mul_of_one_le_right (by positivity) hp2
  have hlog (j : ℕ) (hj : (j : ℝ) ≤ 2*r+2) : log (↑(m^j) : ℝ) ≤ exp s := by
    rw [Nat.cast_pow, Real.log_pow]
    refine (mul_le_mul_of_nonneg_right hj (Real.log_nonneg hm)).trans ?_
    rw [hl, mul_comm ((s : ℝ)^1000), ← mul_assoc]
    exact (le_div_iff₀ (by positivity)).mp he
  have hc : m.Coprime p := by
    apply Nat.Coprime.pow_left
    simp [q]
  clear_value m
  refine ⟨m^(2*r+1), m^2, ?_, ?_, ?_, ?_, ?_,
    hlog 2 (by push_cast; linarith only [Nat.cast_nonneg (α := ℝ) r]),
    hlog _ (by push_cast; linarith only)⟩
  · rw [← pow_mul, show 2*(r+1) = (2*r+1)+1 by omega, pow_succ' m (2*r+1)]
    apply Nat.mul_le_mul_right
    refine hsb.trans (Nat.cast_le (α := ℝ) |>.mp ?_)
    exact (le_self_pow₀ hs1 (by decide : (1000:ℕ) ≠ 0)).trans
      ((le_add_of_nonneg_right zero_le_one).trans ((Real.add_one_le_exp _).trans hx))
  · rw [Nat.cast_pow, Nat.cast_pow, ← pow_mul, ← Real.rpow_natCast_mul hmpos.le, ← Real.rpow_natCast]
    refine Real.rpow_le_rpow_of_exponent_le hm ?_
    push_cast
    rw [mul_sub, mul_one, ← div_eq_mul_inv]
    linarith only [show ((2:ℝ)*r+1)/s ≤ 1 from (div_le_one (by positivity)).mpr hs']
  · exact hc.pow_left _
  · rw [Nat.cast_pow]
    refine le_trans ?_ (hx.trans (le_self_pow₀ hm (by decide)))
    exact Real.exp_le_exp.mpr (pow_le_pow_right₀ hs1 (by decide))
  · rw [Nat.cast_pow]
    exact hx.trans (le_self_pow₀ hm (by omega))

private lemma valid_end (s k n : ℕ) :
    ∀ᶠ ℓ in atTop, ∀ l : Labels (Box d) {s,k,n,ℓ}, (series F.proj l).Valid := by
  obtain ⟨b, hb⟩ := (eventually_all_le Real.tendsto_exp_atTop
    (fun x : Fin r × Box d => ‖F.proj x.1 x.2‖)).exists
  filter_upwards [eventually_ge_atTop 0,
    eventually_ge_atTop (b + log (Fintype.card (Fin r)) + log (Fintype.card (Box d)) + 1)] with
    ℓ h0 hℓ l
  exact series_valid _ _ (fun i j => hb (i,j)) h0 hℓ

private lemma false_of_stable [NumberField K] (h : T.Stable)
    (torus : Torus.Spec) (mobile : MobilePrinciple) : False := by
  obtain ⟨r, ⟨F⟩⟩ := T.exists_frame
  obtain ⟨s₁, hs₁⟩ := torus K _ _ (rep d) T.logData
  obtain ⟨s₂, hs₂⟩ := mobile
  let b := Fintype.card (Box d)
  have nat : Tendsto (fun s : ℕ => (s : ℝ)) atTop atTop := tendsto_natCast_atTop_atTop
  have hmass : ∀ᶠ s : ℕ in atTop,
      exp (-((s:ℝ)^2)) ≤ (Module.finrank ℚ K : ℝ)⁻¹ := by
    have : 0 < Module.finrank ℚ K := Module.finrank_pos
    exact (Real.tendsto_exp_neg_atTop_nhds_zero.comp
      ((tendsto_pow_atTop (by decide : 2 ≠ 0)).comp nat))
        (Iic_mem_nhds (by positivity : 0 < (Module.finrank ℚ K : ℝ)⁻¹))
  suffices ∀ᶠ _ : ℕ in atTop, False from this.exists.choose_spec
  filter_upwards [eventually_ge_atTop s₁, eventually_ge_atTop s₂, eventually_ge_atTop b,
    (Real.tendsto_exp_atTop.comp nat).eventually (eventually_ge_atTop (1 + stretch F.lift)),
    (Real.tendsto_exp_atTop.comp ((tendsto_pow_atTop (by decide : 200 ≠ 0)).comp nat)).eventually
      (eventually_ge_atTop (terminalCost F)), hmass, levels_exist p b r]
    with s htor hmob hdim hoff hcost hmass' lev
  obtain ⟨k, n, H⟩ := lev
  have hn := (Real.exp_pos _).trans_le H.minN
  have hn' : 0 < n := Nat.cast_pos.mp hn
  obtain ⟨C, hsep, hC⟩ := ((read_sep F hn' h).and (eventually_ge_atTop 10)).exists
  have hel : Tendsto (fun m => C*T.b m) tail atTop :=
    T.tail_b.const_mul_atTop (lt_of_lt_of_le (by norm_num) hC)
  let prec := exp ((s:ℝ)^10) * (exp ((s:ℝ)^40) * ((k:ℝ)^1000 * C))
  suffices ∀ᶠ _ in tail, False from this.exists.choose_spec
  filter_upwards [hsep, (T.tiny prec).filter_mono tail_le, h.eventually_kills,
    T.tail_b.eventually (eventually_ge_atTop 1),
    T.tail_b.eventually (eventually_ge_atTop (s : ℝ)),
    T.tail_b.eventually (eventually_ge_atTop (log (b:ℝ))),
    hel.eventually (eventually_ge_atTop (log n)),
    hel.eventually (eventually_ge_atTop ((k:ℝ)^(b+10))),
    hel.eventually (valid_end F s k n),
    hel.eventually (hs₁ s htor k n H.logN H.logK)]
    with m hm ht hW hb hsb hcard hlog hk hend hworld
  let c : Config := {s, k, n, ℓ := C*T.b m}
  have hc : c.Valid (Box d) :=
    ⟨Fintype.card_pos, hdim, H.minK, H.minN, (Real.log_le_iff_le_exp hn).mp hlog, hk⟩
  obtain ⟨J, _, _, _, hJ, w, w', hw, hw', hbridge⟩ := hworld hc
  have hP : w.P false = T.P := hw.period
  obtain ⟨l, hl, hl'⟩ := good F (c := c) m hn' hoff H.many
    (hP ▸ hw.valid.P_bound false) hb hsb hcard
    (mul_le_mul_of_nonneg_right hC (by positivity)) hm
  refine hs₂ _ c hmob hc J hJ w (T.start m l) hw.good (hP.symm ▸ hl) 1 ?_ ?_
  · rw [Nat.cast_one, Config.maxDepth]; exact Real.one_le_exp (by positivity)
  refine collapse (c := c) F h hn' hcost H.few H.coprime hmass' hend hw hw' hbridge m
    (kills_ivec _ _ hW) (ht.trans ?_) l hl'
  rw [Real.exp_le_exp, neg_le_neg_iff]
  rw [Config.stepPrec]
  refine (mul_le_mul_of_nonneg_left hw.height (Real.exp_pos _).le).trans ?_
  rw [Config.goodPrec]
  unfold prec
  rw [mul_assoc _ _ (T.b m), mul_assoc _ _ (T.b m), mul_assoc _ _ (T.b m)]

end OAI.NumberTheory.Transcendence.PadicLogarithms.Trial

namespace OAI.NumberTheory.Transcendence.PadicLogarithms

theorem Trial.Stable.impossible {p : ℕ} [Fact p.Prime] {K : IntermediateField ℚ ℂ}
    [NumberField K] {I : Type} [Fintype I] {d : I →₀ ℕ} {T : Trial p K d}
    (h : T.Stable) (torus : Torus.Spec) (mobile : Mobile.MobilePrinciple) : False :=
  Trial.false_of_stable h torus mobile

end OAI.NumberTheory.Transcendence.PadicLogarithms
end
end

section
-- module Solutions.OAIQ840LP.Transcendence_PadicLogarithms_Proof
attribute [-instance] _root_.OAI.NumberTheory.Transcendence.Arith.Dioph.isAlgebraic_algebraicClosure_rat _root_.OAI.NumberTheory.Transcendence.Mobile.Layout.k_pos _root_.OAI.NumberTheory.Transcendence.Tensor.Diagonal.instFiniteSigned _root_.OAI.NumberTheory.Transcendence.Tensor.Layout.instNonemptyLeg _root_.OAI.NumberTheory.Transcendence.zhatFact
attribute [-simp] _root_.OAI.NumberTheory.Transcendence.Arith.Emb.base_galois _root_.OAI.NumberTheory.Transcendence.PadicLogarithms.Torus.zero_alpha _root_.OAI.NumberTheory.Transcendence.PadicLogarithms.Torus.zero_beta
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

/-! # The logarithm estimate

Assembly of the local law. Here is a summary (the strategy also draws
on the sensor method for Mumford–Tate groups from paper 1):

* Reduce failure to a trial, which in particular has a sequence of
  de Rham rows of value super-small against the monomial vector of
  local logarithms (`Trial`).
* The torus construction supplies worlds for this monomial
  representation (`Torus.Spec` with `Box.rep`).
* In this file: apply archimedean rigidity to these worlds, deriving
  Galois-induced stability of the lattice W of horizontal directions.
  Use Kummer theory to get sufficiently many affine actions under
  which W is stable.
* Such stability is impossible, by `SplitDrop`. Roughly: the worlds
  see the full codimension of W in archimedean separated readings,
  but at p they can bridge to split worlds where one dimension has
  effectively disappeared. This disparity is forbidden by the mobile
  sensor principle.
-/

noncomputable section
set_option autoImplicit false

namespace OAI.NumberTheory.Transcendence.PadicLogarithms

open Trial Box
open Arith Mobile MixedTate.Kalman LoopD
open Matrix Filter
open Real (exp)

variable {p : ℕ} [Fact p.Prime] {K : IntermediateField ℚ ℂ}
  {I : Type} [Fintype I] {d : I →₀ ℕ} (T : Trial p K d)

variable [NumberField K]

/-- Obtain rigidity for this representation. -/
private lemma eventually_rigid
    (torus : Torus.Spec) (law : WorldLaw) (scale : WorldScales) (ctrl : ControlLaw) :
    ∀ᶠ s : ℕ in atTop,
      ((2:ℝ)^s * (alphabet s:ℝ)^100 ≤ level s two) ∧
      ∀ᶠ B : ℝ in atTop, Rigid s two K T.P (gal T s) B := by
  obtain ⟨s₀, hs₀⟩ := torus K _ _ (rep d) T.logData
  filter_upwards [law, scale, ctrl, eventually_ge_atTop s₀,
    eventually_ge_atTop two.val, eventually_ge_atTop (Fintype.card (Box d))]
    with s law scale ctrl hs ht hd
  have sc := scale two ht 1 le_rfl (Box d) hd
  refine ⟨sc.fixed_lift, ?_⟩
  have hov : Tendsto (overhead s) atTop atTop := by
    rw [show overhead s = (fun b => exp ((s:ℝ)^25000) * b) by funext; rw [overhead_def]]
    exact (tendsto_id.const_mul_atTop (Real.exp_pos ((s:ℝ)^25000)))
  filter_upwards [eventually_ge_atTop 1, hov.eventually
    (hs₀ s hs _ _ sc.log_level sc.log_alphabet)] with B hB wh
  have sc := scale two ht B hB (Box d) hd
  change (cfg s two B).Valid _ → Torus.HasWorlds _ _ (cfg s two B) at wh
  obtain ⟨J, _, _, _, hJ, w, w', hw, -⟩ := wh sc.valid
  have wp : w.P false = T.P := hw.period
  rw [← wp]
  refine ctrl two K _ _ _ ((rep d).isLocallyConstant_gal _ _).continuous B ?_
  exact law two B K _ J w (gal T s)
    ⟨hJ, hw.valid, hw.height.trans sc.cap_margin, hw.localizes, hw.remarks⟩ hw.good

/-- A fixed Betti vector reachable from W at all levels is in W. -/
private lemma of_reachable
    (torus : Torus.Spec) (law : WorldLaw) (scale : WorldScales) (ctrl : ControlLaw)
    (x y : Box d → ℤ) (hx : x ∈ T.W)
    (hr : ∀ s, ivec _ y ∈ reachable s two K (gal T s) x) : y ∈ T.W := by
  by_contra hy
  obtain ⟨C, hsep⟩ := T.separation hy
  let C' := max 1 C
  have lim : Tendsto (fun m => C' * T.b m) tail atTop :=
    T.tail_b.const_mul_atTop (by unfold C'; positivity)
  have e : Tendsto (fun s : ℕ => (2:ℝ)^s) atTop atTop :=
    tendsto_pow_atTop_atTop_of_one_lt (by norm_num)
  suffices ∀ᶠ _ : ℕ in atTop, False from this.exists.choose_spec
  filter_upwards [eventually_rigid T torus law scale ctrl,
    eventually_ge_atTop two.val, eventually_ge_atTop (Fintype.card (Box d) ^ 2),
    (tendsto_pow_atTop_atTop_of_one_lt (by decide : 1 < (2 : ℕ))).eventually
      (eventually_ge_atTop (Module.finrank ℚ K)),
    eventually_all.mpr (fun i => e.eventually (eventually_ge_atTop ‖x i‖)),
    eventually_all.mpr (fun i => e.eventually (eventually_ge_atTop ‖y i‖))]
    with s rigid tp dim deg xshort yshort
  suffices ∀ᶠ _ in tail, False from this.exists.choose_spec
  filter_upwards [lim.eventually rigid.2,
    T.tail_b.eventually (eventually_ge_atTop 1),
    (T.mem_W x).mp hx (precision s * C'), hsep]
    with m rigid' hb tiny sep
  have bB : T.b m ≤ C' * T.b m := le_mul_of_one_le_left (by positivity) (le_max_left _ _)
  have map : (fun i => (T.row qbar m i : ℂ)) = T.row ℂ m :=
    funext (T.map_row qbar.val.toRingHom m)
  refine rigid' (T.row qbar m) x y
    ⟨dim, tp, deg, hb.trans bB, ?_, ?_, xshort, ?_, ?_, ?_⟩ (hr s)
  · intro i
    rw [congrFun map i, T.row_apply]
    exact K.intCast_mem _
  · exact (affineHeight_intCast_le qbar (by positivity) (T.f_bound m)).trans bB
  · rw [map, ← mul_assoc]
    exact tiny
  · intro i
    exact (mul_le_mul_of_nonneg_right (yshort i) (by positivity)).trans rigid.1
  · rw [map]
    refine le_trans (Real.exp_le_exp.mpr (neg_le_neg ?_)) sep
    exact mul_le_mul_of_nonneg_right (le_max_right _ _) (by positivity)

/-- Kummer produces a dense set of stable transformations. -/
private lemma stable
    (torus : Torus.Spec) (law : WorldLaw) (scale : WorldScales) (ctrl : ControlLaw) :
    T.Stable := by
  obtain ⟨D, hD, E, hE, kum⟩ := T.logData.exists_gal T.independent
  refine ⟨Set.range (fun j : ℕ => (↑(2*j+1) : ℤ) ^ E),
    Set.range (fun x : ℤ => D * x), ?_, ?_, ?_⟩
  · apply Set.infinite_range_of_injective
    apply StrictMono.injective
    intro x y h
    exact pow_left_strictMonoOn₀ hE.ne' (by simp; omega) (by simp; omega) (by omega)
  · exact Set.infinite_range_of_injective (mul_right_injective₀ (by positivity))
  rintro _ ⟨j, rfl⟩ a ha x hx
  choose b hb using ha
  refine of_reachable T torus law scale ctrl x _ hx fun s => ?_
  let n := primary s two
  let c : (ZMod n)ˣ := ZMod.unitOfCoprime (2*j+1)
    ((Nat.coprime_two_right.mpr ⟨j, rfl⟩).pow_right _)
  obtain ⟨σ, ha', hc⟩ := kum n (NeZero.pos _) (ivec _ b) c
  have hg : ((gal T s σ).val.map (project s two)) =
      (rep d).mat (c ^ E) (D • ivec (ZMod n) b) := by
    have he := (rep d).map_gal T.logData (primary_dvd_level s two) σ
    rw [AffRep.gal_apply (n := primary s two), ha', hc] at he
    exact congrArg Units.val he
  have cc : (Int.castRingHom (ZMod n)) ((↑(2*j+1) : ℤ)^E) = (c ^ E : (ZMod n)ˣ) := by
    rw [map_pow, Units.val_pow_eq_pow_val]
    dsimp only [c]
    erw [ZMod.coe_unitOfCoprime]
    simp
  have ab : (fun i => Int.castRingHom (ZMod n) (a i)) = D • ivec _ b := by
    funext i
    rw [← hb]
    simp [ivec_apply]
  rw [ivec_mulVec, map_raw, cc, ab, raw_eq, ← hg, smul_mulVec]
  exact Submodule.smul_mem _ _ (Submodule.subset_span ⟨σ, rfl⟩)

theorem LocalLaw.assemblyStep_oai
    (torus : Torus.Spec) (mobile : MobilePrinciple)
    (law : WorldLaw) (scale : WorldScales) (ctrl : ControlLaw) :
    LocalLaw := by
  apply localLaw_of_no_trial
  intro p _ K _ I _ _ d _ T
  exact (stable T torus law scale ctrl).impossible torus mobile

end OAI.NumberTheory.Transcendence.PadicLogarithms
end
end

theorem solution : type_of% @OAI.NumberTheory.Transcendence.PadicLogarithms.LocalLaw.assemblyStep_oai := @OAI.NumberTheory.Transcendence.PadicLogarithms.LocalLaw.assemblyStep_oai
