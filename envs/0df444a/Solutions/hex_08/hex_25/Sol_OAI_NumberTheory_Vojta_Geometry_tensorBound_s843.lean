-- Prove2me | solution 1 for OAI.NumberTheory.Vojta.Geometry.tensorBound_s843
-- status  : ACCEPTED   (prove)
-- author  : @dbenbenn
-- created : 2026-12-16T00:02:27.984556+00:00
-- url     : https://prove2.me/submissions/b7d001f1-448a-466b-842f-d48adf474441

import Mathlib.Algebra.Category.Grp.Injective
import Mathlib.Algebra.CharP.Algebra
import Mathlib.Algebra.Exact.Basic
import Mathlib.Algebra.MvPolynomial.Basic
import Mathlib.Algebra.Order.AbsoluteValue.Basic
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Algebra.Order.BigOperators.Ring.Finset
import Mathlib.Algebra.Order.Ring.IsNonarchimedean
import Mathlib.Algebra.TrivSqZeroExt.Ideal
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
import Mathlib.Analysis.Normed.Field.Ultra
import Mathlib.Analysis.Normed.Ring.Lemmas
import Mathlib.Analysis.SpecialFunctions.Log.Basic
import Mathlib.Analysis.VonNeumannAlgebra.Basic
import Mathlib.Combinatorics.SimpleGraph.Paths
import Mathlib.Combinatorics.Young.YoungDiagram
import Mathlib.Data.List.Nodup
import Mathlib.Data.Nat.Squarefree
import Mathlib.Data.Real.Basic
import Mathlib.FieldTheory.IntermediateField.Adjoin.Basic
import Mathlib.FieldTheory.IntermediateField.Adjoin.Defs
import Mathlib.FieldTheory.IntermediateField.Basic
import Mathlib.FieldTheory.LinearDisjoint
import Mathlib.FieldTheory.RatFunc.AsPolynomial
import Mathlib.Geometry.Manifold.IsManifold.Basic
import Mathlib.GroupTheory.FreeGroup.Basic
import Mathlib.LinearAlgebra.Determinant
import Mathlib.LinearAlgebra.Dual.Lemmas
import Mathlib.LinearAlgebra.FiniteDimensional.Defs
import Mathlib.LinearAlgebra.Matrix.AbsoluteValue
import Mathlib.LinearAlgebra.Matrix.Determinant.Basic
import Mathlib.LinearAlgebra.TensorProduct.Basic
import Mathlib.LinearAlgebra.TensorProduct.Basis
import Mathlib.MeasureTheory.Constructions.BorelSpace.Complex
import Mathlib.MeasureTheory.Function.AbsolutelyContinuous
import Mathlib.MeasureTheory.Function.ConvergenceInDistribution
import Mathlib.MeasureTheory.Function.JacobianOneDim
import Mathlib.MeasureTheory.Function.UniformIntegrable
import Mathlib.MeasureTheory.Integral.Bochner.Basic
import Mathlib.MeasureTheory.MeasurableSpace.Constructions
import Mathlib.MeasureTheory.MeasurableSpace.Embedding
import Mathlib.MeasureTheory.Measure.CharacteristicFunction.Basic
import Mathlib.MeasureTheory.Measure.FiniteMeasure
import Mathlib.MeasureTheory.Measure.LevyConvergence
import Mathlib.MeasureTheory.Measure.ProbabilityMeasure
import Mathlib.MeasureTheory.Measure.Typeclasses.Probability
import Mathlib.Probability.Distributions.Gaussian.Multivariate
import Mathlib.Probability.HasLaw
import Mathlib.Probability.Kernel.CompProdEqIff
import Mathlib.Probability.Kernel.Composition.AbsolutelyContinuous
import Mathlib.Probability.Kernel.Composition.MeasureComp
import Mathlib.Probability.Kernel.CondDistrib
import Mathlib.Probability.Kernel.Defs
import Mathlib.Probability.Kernel.RadonNikodym
import Mathlib.Probability.Kernel.WithDensity
import Mathlib.RingTheory.Algebraic.Defs
import Mathlib.RingTheory.AlgebraicIndependent.AlgebraicClosure
import Mathlib.RingTheory.AlgebraicIndependent.Basic
import Mathlib.RingTheory.AlgebraicIndependent.TranscendenceBasis
import Mathlib.RingTheory.Derivation.Basic
import Mathlib.RingTheory.Derivation.Lie
import Mathlib.RingTheory.Kaehler.Basic
import Mathlib.RingTheory.Polynomial.GaussNorm
import Mathlib.RingTheory.Smooth.Field
import Mathlib.RingTheory.Valuation.ExtendToLocalization
import Mathlib.RingTheory.Valuation.ValuationSubring
import Mathlib.Topology.Algebra.LinearMapCompletion
import Definitions.hex_37.hex_94.Def_OAIQ843VT018

section
-- module Solutions.OAIQ843VT.Transcendence_Arith_Gauge_Basic
attribute [-instance] _root_.AlgebraicGeometry.AffineSpace.instSmoothOverSchemeInferInstanceOverClass_solutions _root_.AlgebraicGeometry.IsSchemeTheoreticallyDominant.instToImage_solutions _root_.AlgebraicGeometry.Scheme.IdealSheafData.instIsReducedSubschemeVanishingIdeal_solutions _root_.AlgebraicGeometry.flat_fromSpecStalk _root_.DualNumber.localRing _root_.OAI.NumberTheory.ABC.Decoder.instNonemptyAmbient _root_.OAI.NumberTheory.Transcendence.Arith.Gauge.instSystemPlace _root_.OAI.NumberTheory.Transcendence.Arith.PPlace.instNonempty _root_.OAI.NumberTheory.Transcendence.Arith.instCharZeroClosureAt _root_.OAI.NumberTheory.Transcendence.CDGA.instModuleDeg0CarrierECx _root_.OAI.NumberTheory.Transcendence.Deep.instPreservesLimitsOfShapeArrowLeftFunc_solutions _root_.OAI.NumberTheory.Transcendence.Deep.instPreservesLimitsOfShapeArrowRightFunc_solutions _root_.OAI.NumberTheory.Transcendence.GA.Piece.instCommRingDeg0 _root_.OAI.NumberTheory.Transcendence.GA.Piece.instMulDeg0 _root_.OAI.NumberTheory.Transcendence.GA.Piece.instNatCastDeg0 _root_.OAI.NumberTheory.Transcendence.GA.Piece.instOneDeg0 _root_.OAI.NumberTheory.Transcendence.GA.instModuleDeg0Piece _root_.OAI.NumberTheory.Transcendence.GA.instSMulDeg0Piece _root_.OAI.NumberTheory.Transcendence.Tensor.Layout.instNonemptyLeg _root_.OAI.NumberTheory.Vojta.Geometry.UltrametricSeminorm.instSystemSpot
attribute [-simp] _root_.AlgebraicGeometry.Scheme.IdealSheafData.comap_mul _root_.AlgebraicGeometry.Scheme.IdealSheafData.comap_pow _root_.AlgebraicGeometry.Scheme.IdealSheafData.comap_prod _root_.DualNumber.fst_self_algebraMap _root_.DualNumber.snd_self_algebraMap _root_.Finsupp.degree_sumElim _root_.MvPolynomial.coeff_monomial_apply _root_.MvPolynomial.coeff_zero_apply _root_.OAI.NumberTheory.Transcendence.Arith.Gauge.abv_place _root_.OAI.NumberTheory.Transcendence.Arith.Gauge.frameCost_self _root_.OAI.NumberTheory.Transcendence.Arith.Gauge.isArch_place _root_.OAI.NumberTheory.Transcendence.Cx.Semi.len_mk
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false
/-!
# Basic gauge calculus
-/

section
noncomputable section

namespace OAI.NumberTheory.Transcendence.Arith.Gauge

open Real
open Module (Basis finrank)
open scoped Classical TensorProduct

variable {P K : Type*} [Field K] [System P K]
variable {V W : Type*} [AddCommGroup V] [Module K V] [AddCommGroup W] [Module K W]
variable {ι : Type*}

/-! ## Archimedean losses -/

lemma arch_eq {v : P} (h : IsArch v) (c : ℝ) : arch v c = c := ite_eq_left h

lemma arch_eq_zero {v : P} (h : ¬IsArch v) (c : ℝ) : arch v c = 0 := ite_eq_right h

lemma arch_const_mul (v : P) (a b : ℝ) : arch v (a * b) = a * arch v b := by
  by_cases h : IsArch v <;> simp [arch, h]

/-! ## Light functions -/

export Laws (light_arch light_log mean_mono mean_arch mean_mul mean_add product_formula)

/-! ## Local seminorms -/

theorem isSeminorm_abv (v : P) : IsSeminorm v (abv v) where
  nonneg := (abv v).nonneg
  add_le := (abv v).add_le
  smul := map_mul (abv v)
  nonarch := System.nonarch v

variable {v : P}

namespace IsSeminorm

variable {g : V → ℝ} (hg : IsSeminorm v g)
include hg

theorem map_zero : g 0 = 0 := by simpa using hg.smul 0 0

theorem comp (f : W →ₗ[K] V) : IsSeminorm v (fun x => g (f x)) where
  nonneg _ := hg.nonneg _
  add_le x y := by rw [map_add]; exact hg.add_le ..
  smul a x := by rw [map_smul, hg.smul]
  nonarch hv x y := by simp only [map_add]; exact hg.nonarch hv _ _

theorem sum_le (s : Finset ι) (f : ι → V) :
    g (∑ i ∈ s, f i) ≤ ∑ i ∈ s, g (f i) := by
  induction s using Finset.induction_on with
  | empty => simp [hg.map_zero]
  | insert a s ha ih =>
    rw [Finset.sum_insert ha, Finset.sum_insert ha]
    exact (hg.add_le ..).trans (add_le_add le_rfl ih)

theorem sum_bound_nonarch (hv : ¬IsArch v) {s : Finset ι} {f : ι → V}
    {C : ℝ} (hC : 0 ≤ C) (h : ∀ i ∈ s, g (f i) ≤ C) : g (∑ i ∈ s, f i) ≤ C := by
  rcases s.eq_empty_or_nonempty with rfl | hs
  · simpa [hg.map_zero] using hC
  exact ((hg.nonarch hv).apply_sum_le_sup hs).trans (Finset.sup'_le _ _ h)

theorem sum_bound {s : Finset ι} {f : ι → V}
    {C : ℝ} (hC : 0 ≤ C) (h : ∀ i ∈ s, g (f i) ≤ C) :
    g (∑ i ∈ s, f i) ≤ exp (arch v (log s.card)) * C := by
  by_cases hv : IsArch v
  · refine (hg.sum_le ..).trans ((Finset.sum_le_card_nsmul _ _ _ h).trans ?_)
    rw [arch_eq hv, nsmul_eq_mul]
    exact mul_le_mul_of_nonneg_right (le_exp_log _) hC
  · simpa only [arch_eq_zero hv, exp_zero, one_mul] using hg.sum_bound_nonarch hv hC h

theorem sum_bound' [Fintype ι] {f : ι → V} {C : ℝ} (hC : 0 ≤ C)
    (h : ∀ i, g (f i) ≤ C) :
    g (∑ i, f i) ≤ exp (arch v (log (Fintype.card ι))) * C :=
  hg.sum_bound hC (fun i _ => h i)

end IsSeminorm

/-! ## Local gauges -/

namespace IsGauge

variable {g : V → ℝ} (hg : IsGauge v g)
include hg

theorem zero_iff (x : V) : g x = 0 ↔ x = 0 := by
  refine ⟨fun h => ?_, by rintro rfl; exact hg.map_zero⟩
  by_contra hx
  obtain ⟨f, hf⟩ := Module.Projective.exists_dual_eq_one K hx
  obtain ⟨C, hc⟩ := hg.bound f
  specialize hc x
  norm_num [h, hf] at hc

theorem pos {x : V} (hx : x ≠ 0) : 0 < g x :=
  (hg.nonneg _).lt_of_ne' ((hg.zero_iff _).not.mpr hx)

theorem bound_exp (f : V →ₗ[K] K) : ∃ c : ℝ, ∀ x, abv v (f x) ≤ exp c * g x := by
  obtain ⟨C, h⟩ := hg.bound f
  exact ⟨log C, fun x => (h x).trans (mul_le_mul_of_nonneg_right (le_exp_log _) (hg.nonneg _))⟩

theorem bound_finite [Finite ι] (f : ι → V →ₗ[K] K) :
    ∃ c : ℝ, ∀ x i, abv v (f i x) ≤ exp c * g x := by
  choose c h using fun i => hg.bound_exp (f i)
  obtain ⟨d, hd⟩ := (Set.finite_range c).bddAbove
  exact ⟨d, fun x i => (h i x).trans (mul_le_mul_of_nonneg_right
    (exp_le_exp.mpr <| hd <| Set.mem_range_self i) (hg.nonneg _))⟩

theorem comp {f : W →ₗ[K] V} (hf : Function.Injective f) :
    IsGauge v (fun x => g (f x)) := by
  obtain ⟨r, hr⟩ := f.exists_leftInverse_of_injective (LinearMap.ker_eq_bot.mpr hf)
  refine ⟨hg.toIsSeminorm.comp _, fun l => ?_⟩
  obtain ⟨C, h⟩ := hg.bound (l.comp r)
  refine ⟨C, fun x => ?_⟩
  have hr' : r (f x) = x := LinearMap.congr_fun hr x
  simpa only [LinearMap.comp_apply, hr'] using h (f x)

end IsGauge

/-! ## Global gauges -/

/-! ## Sup and test gauges -/

/-! ## Estimates via a basis -/

theorem IsSeminorm.le_of_basis [Finite ι] {g : V → ℝ} (hg : IsSeminorm v g)
    (b : Basis ι K V) {x : V} {C : ℝ} (hC : 0 ≤ C)
    (h : ∀ i, abv v (b.repr x i) * g (b i) ≤ C) :
    g x ≤ exp (arch v (log (finrank K V))) * C := by
  cases nonempty_fintype ι
  rw [← b.sum_repr x, Module.finrank_eq_card_basis b]
  exact hg.sum_bound' hC (fun i => by rw [hg.smul]; exact h i)

theorem IsGauge.lower_basis [Finite ι] {g : V → ℝ} (hg : IsGauge v g) (b : Basis ι K V) :
    ∃ c : ℝ, ∀ x i, abv v (b.repr x i) ≤ exp c * g x :=
  hg.bound_finite b.coord

end OAI.NumberTheory.Transcendence.Arith.Gauge
end
end
end

section
-- module Solutions.OAIQ843VT.Transcendence_Arith_Gauge_Det
attribute [-instance] _root_.AlgebraicGeometry.AffineSpace.instSmoothOverSchemeInferInstanceOverClass_solutions _root_.AlgebraicGeometry.IsSchemeTheoreticallyDominant.instToImage_solutions _root_.AlgebraicGeometry.Scheme.IdealSheafData.instIsReducedSubschemeVanishingIdeal_solutions _root_.AlgebraicGeometry.flat_fromSpecStalk _root_.DualNumber.localRing _root_.OAI.NumberTheory.ABC.Decoder.instFintypeAmbient _root_.OAI.NumberTheory.ABC.Decoder.instFintypeAperture _root_.OAI.NumberTheory.Transcendence.Arith.FinPlace.instFintypeAbove _root_.OAI.NumberTheory.Transcendence.Arith.Gauge.instSystemPlace _root_.OAI.NumberTheory.Transcendence.Arith.Place.instFintypeAbove _root_.OAI.NumberTheory.Transcendence.Arith.instCharZeroClosureAt _root_.OAI.NumberTheory.Transcendence.Arith.instFintypePPlace _root_.OAI.NumberTheory.Transcendence.CDGA.instModuleDeg0CarrierECx _root_.OAI.NumberTheory.Transcendence.Deep.instPreservesLimitsOfShapeArrowLeftFunc_solutions _root_.OAI.NumberTheory.Transcendence.Deep.instPreservesLimitsOfShapeArrowRightFunc_solutions _root_.OAI.NumberTheory.Transcendence.Diff.instAlgebraDeg0Cdga _root_.OAI.NumberTheory.Transcendence.GA.Exterior.instAlgebraDeg0 _root_.OAI.NumberTheory.Transcendence.GA.Piece.instCommRingDeg0 _root_.OAI.NumberTheory.Transcendence.GA.Piece.instMulDeg0 _root_.OAI.NumberTheory.Transcendence.GA.Piece.instNatCastDeg0 _root_.OAI.NumberTheory.Transcendence.GA.Piece.instOneDeg0 _root_.OAI.NumberTheory.Transcendence.GA.Piece.instPowDeg0Nat _root_.OAI.NumberTheory.Transcendence.GA.instAlgebraDeg0Carrier _root_.OAI.NumberTheory.Transcendence.GA.instModuleDeg0Piece _root_.OAI.NumberTheory.Transcendence.GA.instSMulDeg0Piece _root_.OAI.NumberTheory.Transcendence.PLRingSh.instCommMonoidStalk _root_.OAI.NumberTheory.Transcendence.PrelogSh.instCommMonoidOver _root_.OAI.NumberTheory.Transcendence.PrelogSh.instPowOverNat _root_.OAI.NumberTheory.Transcendence.Tensor.Diagonal.instFiniteSigned _root_.OAI.NumberTheory.Vojta.Geometry.Arc.HeightFiltration.Test.instFintypeMons _root_.OAI.NumberTheory.Vojta.Geometry.UltrametricSeminorm.instSystemSpot
attribute [-simp] _root_.AlgebraicGeometry.Scheme.IdealSheafData.comap_mul _root_.AlgebraicGeometry.Scheme.IdealSheafData.comap_pow _root_.AlgebraicGeometry.Scheme.IdealSheafData.comap_prod _root_.DualNumber.fst_self_algebraMap _root_.DualNumber.snd_self_algebraMap _root_.Finsupp.degree_sumElim _root_.MvPolynomial.coeff_monomial_apply _root_.MvPolynomial.coeff_zero_apply _root_.OAI.NumberTheory.Transcendence.Arith.Gauge.abv_place _root_.OAI.NumberTheory.Transcendence.Arith.Gauge.isArch_place _root_.OAI.NumberTheory.Transcendence.Cx.Semi.len_mk
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

/-!
# Local and global determinant cost

* tests (bounds for the determinant of linear forms),
* change of basis and reindexing,
* height bounds and monotonicity,
* pivoting; existence of near-Auerbach bases.
-/

section
noncomputable section

namespace OAI.NumberTheory.Transcendence.Arith.Gauge

open Real
open Module (Basis finrank)
open scoped Classical TensorProduct

variable {P K : Type*} [Field K] [System P K]
variable {V W : Type*} [AddCommGroup V] [Module K V] [AddCommGroup W] [Module K W]
variable {ι κ : Type*} {v : P}

/-! ## Evaluation matrices and determinant bounds -/

theorem evalMatrix_coord (b : Basis ι K V) (x : κ → V) :
    evalMatrix b.coord x = b.toMatrix x := rfl

variable [Fintype ι] [DecidableEq ι]

omit [Fintype ι] in
theorem evalMatrix_coord_self (b : Basis ι K V) :
    evalMatrix b.coord b = 1 := by simp [evalMatrix_coord]

section

variable {L : Type*} [Field L] [Algebra K L]

omit [DecidableEq ι] in
theorem evalMatrix_mul (b : Basis ι K V) (f : ι → V →ₗ[K] L) (x : κ → V) :
    evalMatrix f b * (b.toMatrix x).map (algebraMap K L) = evalMatrix f x := by
  ext i j
  simp only [Matrix.mul_apply, evalMatrix_apply, Matrix.map_apply, Basis.toMatrix_apply]
  simp_rw [mul_comm (f i _), ← Algebra.smul_def, ← map_smul, ← map_sum, Basis.sum_repr]

theorem det_evalMatrix_mul (b : Basis ι K V) (f : ι → V →ₗ[K] L) (x : ι → V) :
    (evalMatrix f b).det * algebraMap K L (b.det x) = (evalMatrix f x).det := by
  rw [← evalMatrix_mul b f x, Matrix.det_mul, Basis.det_apply, RingHom.map_det]
  rfl

private theorem log_factorial_le (n : ℕ) : log n.factorial ≤ n * log n := by
  rw [log_le_iff_le_exp (by exact_mod_cast n.factorial_pos), exp_nat_mul]
  exact le_trans (by exact_mod_cast n.factorial_le_pow : (n.factorial : ℝ) ≤ (n : ℝ) ^ n)
    (pow_le_pow_left₀ (by positivity) (le_exp_log _) _)

variable {α : AbsoluteValue L ℝ}

theorem abv_algebraMap (hα : IsSeminorm v α) (x : K) : α (algebraMap K L x) = abv v x := by
  simpa [Algebra.smul_def] using hα.smul x 1

theorem abv_det_le (hα : IsSeminorm v α) (M : Matrix ι ι L) (r c : ι → ℝ)
    (h : ∀ i j, α (M i j) ≤ exp (r i + c j)) :
    α M.det ≤ exp ((∑ i, r i) + (∑ j, c j) +
      Fintype.card ι * arch v (log (Fintype.card ι))) := by
  rw [Matrix.det_apply]
  refine (hα.sum_bound' (C := exp ((∑ i, r i) + (∑ j, c j)))
    (exp_pos _).le (fun σ => ?_)).trans ?_
  · rw [α.map_units_int_smul, map_prod]
    refine (Finset.prod_le_prod (fun _ _ => α.nonneg _) (fun i _ => h (σ i) i)).trans ?_
    rw [← exp_sum, Finset.sum_add_distrib, Equiv.sum_comp σ]
  · rw [← exp_add, exp_le_exp, Fintype.card_perm, add_comm, ← arch_const_mul]
    exact add_le_add le_rfl (arch_mono _ (log_factorial_le _))

end

/-! ## Local lower bound -/

theorem le_logDet {g : V → ℝ} {b : Basis ι K V} {c : ℝ}
    (h : ∀ a, c ≤ frameCost v g b a) : c ≤ logDet v g b :=
  have : Nonempty (Basis ι K V) := ⟨b⟩
  le_ciInf h

theorem exists_frame (v : P) (g : V → ℝ) (b : Basis ι K V) {ε : ℝ} (hε : 0 < ε) :
    ∃ a, frameCost v g b a ≤ logDet v g b + ε := by
  by_contra! h
  exact (le_logDet fun a => (h a).le).not_gt (lt_add_of_pos_right _ hε)

theorem det_pos (v : P) (b a : Basis ι K V) : 0 < abv v (b.det a) :=
  (abv v).pos (b.isUnit_det a).ne_zero

section

variable {L : Type*} [Field L] [Algebra K L] {α : AbsoluteValue L ℝ} {g : V → ℝ}

theorem tests_le_frameCost (hα : IsSeminorm v α)
    (f : ι → V →ₗ[K] L) (w : ι → ℝ)
    (hf : ∀ x i, α (f i x) ≤ exp (-w i) * g x)
    (b : Basis ι K V) (hd : (evalMatrix f b).det ≠ 0) (a : Basis ι K V) :
    log (α (evalMatrix f b).det) + (∑ i, w i) -
      finrank K V * arch v (log (finrank K V)) ≤ frameCost v g b a := by
  have h (i j) : α (evalMatrix f a i j) ≤ exp (-w i + log (g (a j))) := by
    rw [exp_add]
    exact (hf _ i).trans (mul_le_mul_of_nonneg_left (le_exp_log _) (exp_pos _).le)
  have H := abv_det_le hα (evalMatrix f a) (fun i => -w i) (fun j => log (g (a j))) h
  have hp := α.pos hd
  have hp' := det_pos v b a
  rw [Finset.sum_neg_distrib, ← Module.finrank_eq_card_basis b,
    ← det_evalMatrix_mul b f a, map_mul, abv_algebraMap hα,
    ← log_le_iff_le_exp (mul_pos hp hp'), log_mul hp.ne' hp'.ne'] at H
  unfold frameCost
  linear_combination H

end

section

variable {g : V → ℝ}

theorem le_frameCost_of_repr (b : Basis ι K V) (w : ι → ℝ)
    (h : ∀ x i, abv v (b.repr x i) ≤ exp (-w i) * g x) (a) :
    (∑ i, w i) - finrank K V * arch v (log (finrank K V)) ≤ frameCost v g b a := by
  simpa [evalMatrix_coord_self] using tests_le_frameCost
    (g := g) (isSeminorm_abv v) b.coord w h b (by simp [evalMatrix_coord_self]) a

namespace IsGauge

variable (hg : IsGauge v g)
include hg

theorem bddBelow (b : Basis ι K V) : BddBelow (Set.range (frameCost v g b)) := by
  obtain ⟨c, hc⟩ := hg.lower_basis b
  have h := le_frameCost_of_repr (v := v) (g := g) b (fun _ => -c) (by simpa)
  exact ⟨_, Set.forall_mem_range.mpr h⟩

theorem logDet_le_frameCost (b a : Basis ι K V) :
    logDet v g b ≤ frameCost v g b a :=
  ciInf_le (hg.bddBelow b) a

end IsGauge

end

/-! ## Change of basis -/

section

variable (v : P) (g : V → ℝ) (h : W → ℝ)

theorem frameCost_change (b b' a : Basis ι K V) :
    frameCost v g b' a = frameCost v g b a + log (abv v (b.det b')) := by
  unfold frameCost
  rw [← Basis.det_mul_det b b' a, map_mul,
    log_mul (det_pos ..).ne' (det_pos ..).ne']
  ring

end

/-! ## Monotonicity -/

section

variable {g h : V → ℝ}

lemma log_le_of_le_exp_mul {x y c : ℝ} (hx : 0 < x) (h : x ≤ exp c * y) :
    log x ≤ log y + c := by
  rw [log_le_iff_le_exp hx, add_comm, exp_add]
  exact h.trans (mul_le_mul_of_nonneg_left (le_exp_log _) (exp_pos _).le)

end

/-! ## Global cost -/

/-! ## Zero and rank one -/

/-! ## The standard sup gauge -/

/-! ## Pivoting -/

open Function (update)

theorem det_update (a : Basis ι K V) (i) (x) :
    a.det (update (⇑a) i x) = a.repr x i := by
  rw [Basis.det_apply, Basis.toMatrix_update, ← Matrix.cramer_apply]
  simp [Matrix.cramer_one]

theorem exists_basis_det (b : Basis ι K V) {x : ι → V} (h : b.det x ≠ 0) :
    ∃ a : Basis ι K V, ⇑a = x :=
  let h' := b.is_basis_iff_det.mpr (isUnit_iff_ne_zero.mpr h)
  ⟨_, Basis.coe_mk h'.1 h'.2.ge⟩

theorem frameCost_perm (v : P) (g : V → ℝ) (b a : Basis ι K V) (e : ι ≃ ι) :
    frameCost v g b (a.reindex e) = frameCost v g b a := by
  unfold frameCost
  rw [Basis.coe_reindex, AlternatingMap.map_perm _ _ e.symm,
    AbsoluteValue.map_units_int_smul]
  exact congrArg (· - _) (e.symm.sum_comp (fun i => log (g (a i))))

theorem frame_update (v : P) (g : V → ℝ) (b a : Basis ι K V)
    {i} {x} (h : a.repr x i ≠ 0) :
    ∃ a' : Basis ι K V, ⇑a' = update (⇑a) i x ∧
      frameCost v g b a' = frameCost v g b a +
        (log (g x) - (log (abv v (a.repr x i)) + log (g (a i)))) := by
  obtain ⟨a', he⟩ := exists_basis_det (x := update (⇑a) i x) a (by rwa [det_update])
  refine ⟨a', he, ?_⟩
  rw [frameCost_change v g a b a', frameCost_change v g a b a,
    frameCost_self, frameCost, he, det_update]
  have e :
      (∑ j, log (g (update (⇑a) i x j))) - (∑ j, log (g (a j))) =
        log (g x) - log (g (a i)) := by
    rw [← Finset.sum_sub_distrib, Fintype.sum_eq_single i, Function.update_self]
    intro j hj
    rw [Function.update_of_ne hj, sub_self]
  linear_combination e

namespace IsGauge

variable {g : V → ℝ} (hg : IsGauge v g)
include hg

/-- Pivoting with controlled cost. -/
theorem exists_exchange (b a : Basis ι K V) {x : V} (hx : x ≠ 0) :
    ∃ i, a.repr x i ≠ 0 ∧ ∃ a' : Basis ι K V,
      ⇑a' = update (⇑a) i x ∧
      frameCost v g b a' ≤ frameCost v g b a + arch v (log (finrank K V)) := by
  have : Nonempty ι := by
    by_contra! h
    exact hx (by simpa using (a.sum_repr x).symm)
  obtain ⟨i, hi⟩ := Finite.exists_max (fun i => abv v (a.repr x i) * g (a i))
  have h := hg.le_of_basis a (mul_nonneg ((abv v).nonneg _) (hg.nonneg _)) hi
  have hd : a.repr x i ≠ 0 := by
    intro he
    rw [he, map_zero, zero_mul, mul_zero] at h
    exact (hg.pos hx).not_ge h
  obtain ⟨a', he, e⟩ := frame_update v g b a hd
  refine ⟨i, hd, a', he, ?_⟩
  have hl := log_le_of_le_exp_mul (hg.pos hx) h
  rw [log_mul ((abv v).pos hd).ne' (hg.pos (a.ne_zero _)).ne'] at hl
  rw [e]
  linear_combination hl

end IsGauge

end OAI.NumberTheory.Transcendence.Arith.Gauge
end
end
end

section
-- module Solutions.OAIQ843VT.Transcendence_Arith_Gauge_Operations
attribute [-instance] _root_.AlgebraicGeometry.AffineSpace.instSmoothOverSchemeInferInstanceOverClass_solutions _root_.AlgebraicGeometry.IsSchemeTheoreticallyDominant.instToImage_solutions _root_.AlgebraicGeometry.Scheme.IdealSheafData.instIsReducedSubschemeVanishingIdeal_solutions _root_.AlgebraicGeometry.flat_fromSpecStalk _root_.DualNumber.localRing _root_.OAI.NumberTheory.Transcendence.Arith.Gauge.instSystemPlace _root_.OAI.NumberTheory.Transcendence.CDGA.instModuleDeg0CarrierECx _root_.OAI.NumberTheory.Transcendence.Deep.instPreservesLimitsOfShapeArrowLeftFunc_solutions _root_.OAI.NumberTheory.Transcendence.Deep.instPreservesLimitsOfShapeArrowRightFunc_solutions _root_.OAI.NumberTheory.Transcendence.GA.Piece.instMulDeg0 _root_.OAI.NumberTheory.Transcendence.GA.Piece.instOneDeg0 _root_.OAI.NumberTheory.Transcendence.GA.instModuleDeg0Piece _root_.OAI.NumberTheory.Vojta.Geometry.UltrametricSeminorm.instSystemSpot
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

/-!
# Quotient, dual and tensor gauges
-/

section
noncomputable section

namespace OAI.NumberTheory.Transcendence.Arith.Gauge

open Real
open Module (Basis finrank)
open scoped Classical TensorProduct

variable {P K : Type*} [Field K] [System P K]
variable {V W : Type*} [AddCommGroup V] [Module K V] [AddCommGroup W] [Module K W]
variable {v : P}

open Function (Surjective)

/-! ## Quotient -/

section

variable {p : V →ₗ[K] W} {g : V → ℝ}

theorem IsGauge.quotient (hg : IsGauge v g) (hp : Surjective p) :
    IsGauge v (quotient g p) := by
  refine ⟨hg.toIsSeminorm.quotient hp, fun f => ?_⟩
  obtain ⟨c, hc⟩ := hg.bound_exp (f.comp p)
  refine ⟨exp c, fun y => le_mul_quotient hp (exp_pos _).le ?_⟩
  rintro x rfl
  exact hc x

theorem IsGauge.exists_lift (hg : IsGauge v g) (hp : Surjective p)
    (y) {ε : ℝ} (hε : 0 < ε) :
    ∃ x, p x = y ∧ g x ≤ exp ε * Gauge.quotient g p y := by
  by_cases hy : y = 0
  · exact ⟨0, by rw [map_zero, hy], by rw [hy, hg.map_zero, (hg.quotient hp).map_zero, mul_zero]⟩
  obtain ⟨x, hpx, hx⟩ := exists_lift_lt hp
    (lt_mul_of_one_lt_left ((hg.quotient hp).pos hy) (one_lt_exp_iff.mpr hε))
  exact ⟨x, hpx, hx.le⟩

end

/-! ## Dual -/

/-! ## Tensor seminorm -/

/-! ## Contractions -/

/-! ## Descent to a tensor of quotients -/

end OAI.NumberTheory.Transcendence.Arith.Gauge
end
end
end

section
-- module Solutions.OAIQ843VT.Transcendence_Arith_Gauge_Exact
attribute [-instance] _root_.AlgebraicGeometry.AffineSpace.instSmoothOverSchemeInferInstanceOverClass_solutions _root_.AlgebraicGeometry.IsSchemeTheoreticallyDominant.instToImage_solutions _root_.AlgebraicGeometry.Scheme.IdealSheafData.instIsReducedSubschemeVanishingIdeal_solutions _root_.AlgebraicGeometry.flat_fromSpecStalk _root_.DualNumber.localRing _root_.OAI.NumberTheory.ABC.Decoder.instFintypeAmbient _root_.OAI.NumberTheory.ABC.Decoder.instFintypeAperture _root_.OAI.NumberTheory.Transcendence.Arith.FinPlace.instFintypeAbove _root_.OAI.NumberTheory.Transcendence.Arith.Gauge.instSystemPlace _root_.OAI.NumberTheory.Transcendence.Arith.Place.instFintypeAbove _root_.OAI.NumberTheory.Transcendence.Arith.instCharZeroClosureAt _root_.OAI.NumberTheory.Transcendence.Arith.instFintypePPlace _root_.OAI.NumberTheory.Transcendence.CDGA.instModuleDeg0CarrierECx _root_.OAI.NumberTheory.Transcendence.Cube.instDecidableEq _root_.OAI.NumberTheory.Transcendence.Deep.instPreservesLimitsOfShapeArrowLeftFunc_solutions _root_.OAI.NumberTheory.Transcendence.Deep.instPreservesLimitsOfShapeArrowRightFunc_solutions _root_.OAI.NumberTheory.Transcendence.GA.Piece.instCommRingDeg0 _root_.OAI.NumberTheory.Transcendence.GA.Piece.instMulDeg0 _root_.OAI.NumberTheory.Transcendence.GA.Piece.instNatCastDeg0 _root_.OAI.NumberTheory.Transcendence.GA.Piece.instOneDeg0 _root_.OAI.NumberTheory.Transcendence.GA.Piece.instPowDeg0Nat _root_.OAI.NumberTheory.Transcendence.GA.instModuleDeg0Piece _root_.OAI.NumberTheory.Transcendence.GA.instSMulDeg0Piece _root_.OAI.NumberTheory.Transcendence.PrelogSh.instPowOverNat _root_.OAI.NumberTheory.Transcendence.Tensor.Diagonal.instFiniteSigned _root_.OAI.NumberTheory.Vojta.Geometry.Arc.HeightFiltration.Test.instFintypeMons _root_.OAI.NumberTheory.Vojta.Geometry.UltrametricSeminorm.instSystemSpot
attribute [-simp] _root_.AlgebraicGeometry.Scheme.IdealSheafData.comap_mul _root_.AlgebraicGeometry.Scheme.IdealSheafData.comap_pow _root_.AlgebraicGeometry.Scheme.IdealSheafData.comap_prod _root_.DualNumber.fst_self_algebraMap _root_.DualNumber.snd_self_algebraMap _root_.Finsupp.degree_sumElim _root_.MvPolynomial.coeff_monomial_apply _root_.MvPolynomial.coeff_zero_apply _root_.OAI.NumberTheory.Transcendence.Arith.Gauge.abv_place _root_.OAI.NumberTheory.Transcendence.Arith.Gauge.isArch_place _root_.OAI.NumberTheory.Transcendence.Cx.Semi.len_mk
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

/-!
# Cost and exact sequences

For induced gauges (restriction and quotient), the cost of the middle term
is at most the sum of costs, and conversely up to a dimension loss at infinity
(affecting only the archimedean places). The latter uses a pivot exchange argument.

Applications include the `Detect` lower bound and its stability under tensor product.

We also prove the cost formulas for tensor product, dual and copies.
-/

section
noncomputable section

namespace OAI.NumberTheory.Transcendence.Arith.Gauge

open Real
open Module (Basis finrank)
open scoped Classical TensorProduct

variable {P K : Type*} [Field K] [System P K]
variable {V W : Type*} [AddCommGroup V] [Module K V] [AddCommGroup W] [Module K W]

open Function (Exact Injective Surjective)

variable {U : Type*} [AddCommGroup U] [Module K U] {ι κ : Type*} {v : P}

section
variable {i : U →ₗ[K] V} {p : V →ₗ[K] W}

/-! ## Compatible determinants -/

variable [Fintype ι] [DecidableEq ι] [Fintype κ] [DecidableEq κ]

theorem exists_compatibleDet (hi : Injective i) (hp : Surjective p) (hip : Exact i p)
    (b : Basis ι K U) (c : Basis κ K W) : ∃ d, CompatibleDet i p b c d := by
  obtain ⟨s, hs⟩ := i.exists_leftInverse_of_injective (LinearMap.ker_eq_bot.mpr hi)
  obtain ⟨e, rfl, rfl⟩ := hip.splitInjectiveEquiv hp ⟨s,hs⟩
  refine ⟨(b.prod c).map e.symm, fun x y => ?_⟩
  rw [Basis.det_apply, Basis.det_apply, Basis.det_apply,
    ← Matrix.det_fromBlocks_zero₂₁ _ (b.toMatrix (fun j => (e (y j)).1))]
  congr 1
  ext (j|j) (k|k) <;> simp [Basis.toMatrix_apply, Basis.map_repr]

/-! ## Upper bound -/

/-- Helper to pass to an inequality with zero error. -/
lemma le_of_small_loss (C : ℝ) {x y : ℝ}
    (h : ∀ ε : ℝ, 0 < ε → x ≤ y + C * ε) : x ≤ y := by
  apply le_of_forall_pos_le_add
  intro t ht
  rcases le_or_gt C 0 with hc | hc
  · linear_combination h 1 one_pos + hc + ht
  simpa only [mul_div_cancel₀ _ hc.ne'] using h (t / C) (by positivity)

variable {b : Basis ι K U} {c : Basis κ K W} {d : Basis (ι ⊕ κ) K V} {g : V → ℝ}

theorem IsGauge.logDet_exact_le (hg : IsGauge v g)
    (h : CompatibleDet i p b c d) (hp : Surjective p) :
    logDet v g d ≤ logDet v (fun x => g (i x)) b + logDet v (Gauge.quotient g p) c := by
  apply le_of_small_loss (2 + Fintype.card κ)
  intro ε hε
  let q := Gauge.quotient g p
  obtain ⟨a, ha⟩ := exists_frame v (fun x => g (i x)) b hε
  obtain ⟨a', ha'⟩ := exists_frame v q c hε
  choose y hy he using fun j => hg.exists_lift hp (a' j) hε
  have hd := h a y
  rw [show p ∘ y = ⇑a' from funext hy] at hd
  obtain ⟨A, hA⟩ := exists_basis_det (x := Sum.elim (i ∘ a) y) d
    (by rw [hd]; exact mul_ne_zero (b.isUnit_det a).ne_zero (c.isUnit_det a').ne_zero)
  refine (hg.logDet_le_frameCost d A).trans ?_
  rw [frameCost, hA, hd, map_mul, log_mul (det_pos ..).ne' (det_pos ..).ne',
    Fintype.sum_sum_type]
  simp only [Sum.elim_inl, Sum.elim_inr, Function.comp_apply]
  have hpos j : y j ≠ 0 := by
    have := A.ne_zero (.inr j)
    rwa [hA, Sum.elim_inr] at this
  have hs := Finset.sum_le_sum (s := Finset.univ) (fun j _ =>
    log_le_of_le_exp_mul (hg.pos (hpos j)) (he j))
  rw [Finset.sum_add_distrib, Finset.sum_const, Finset.card_univ, nsmul_eq_mul] at hs
  unfold frameCost at ha ha'
  linear_combination hs + ha + ha'

/-! ## Lower bound -/

private theorem IsGauge.adapt (hg : IsGauge v g) (hi : Injective i) (b : Basis ι K U)
    (d e : Basis (ι ⊕ κ) K V) (s : Finset ι) :
    ∃ A : Basis (ι ⊕ κ) K V, (∀ j ∈ s, A (.inl j) ∈ Set.range i) ∧
      frameCost v g d A ≤ frameCost v g d e + s.card * arch v (log (finrank K V)) := by
  induction s using Finset.induction_on with
  | empty => exact ⟨e, by simp, by simp⟩
  | insert j s hj ih =>
    obtain ⟨A, hA, hc⟩ := ih
    let f : U →ₗ[K] (s → K) := LinearMap.pi fun k => (A.coord (.inl k)).comp i
    have := b.equivFun.symm.finiteDimensional
    have hf : LinearMap.ker f ≠ ⊥ := by
      apply LinearMap.ker_ne_bot_of_finrank_lt
      rw [Module.finrank_pi, Fintype.card_coe, Module.finrank_eq_card_basis b]
      exact Finset.card_lt_univ_of_notMem hj
    obtain ⟨x, hx, hx0⟩ := Submodule.exists_mem_ne_zero_of_ne_bot hf
    obtain ⟨l, hl, a, ha, hca⟩ := hg.exists_exchange d A (x := i x) ((map_ne_zero_iff i hi).mpr hx0)
    refine ⟨a.reindex (Equiv.swap (.inl j) l), ?_, ?_⟩
    · intro k hk
      rw [Basis.reindex_apply, Equiv.symm_swap, ha]
      rcases Finset.mem_insert.mp hk with rfl | hk
      · rw [Equiv.swap_apply_left, Function.update_self]
        exact Set.mem_range_self _
      · have hkl : Sum.inl k ≠ l := by
          rintro rfl
          exact hl (congrFun (LinearMap.mem_ker.mp hx) ⟨k, hk⟩)
        have hkj : k ≠ j := fun he => hj (he ▸ hk)
        rw [Equiv.swap_apply_of_ne_of_ne (by simpa) hkl, Function.update_of_ne hkl]
        exact hA k hk
    · rw [frameCost_perm, Finset.card_insert_of_notMem hj, Nat.cast_add, Nat.cast_one]
      linear_combination hc + hca

theorem IsGauge.le_logDet_exact (hg : IsGauge v g)
    (h : CompatibleDet i p b c d) (hi : Injective i) (hp : Surjective p) :
    logDet v (fun x => g (i x)) b + logDet v (Gauge.quotient g p) c
      ≤ logDet v g d + finrank K U * arch v (log (finrank K V)) := by
  rw [← sub_le_iff_le_add, Module.finrank_eq_card_basis b]
  refine le_logDet fun e => sub_le_iff_le_add.mpr ?_
  obtain ⟨A, hA, he⟩ := hg.adapt hi b d e Finset.univ
  rw [Finset.card_univ] at he
  apply le_trans _ he
  choose x hx using fun j => hA j (Finset.mem_univ j)
  let y := fun j => A (.inr j)
  have hd := h x y
  rw [show Sum.elim (i ∘ x) y = ⇑A from funext <| Sum.forall.mpr ⟨hx, fun _ => rfl⟩] at hd
  have hn := (d.isUnit_det A).ne_zero
  rw [hd, mul_ne_zero_iff] at hn
  obtain ⟨a, rfl⟩ := exists_basis_det b hn.1
  obtain ⟨a', ha⟩ := exists_basis_det c hn.2
  have hq := hg.quotient hp
  apply (add_le_add ((hg.comp hi).logDet_le_frameCost b a) (hq.logDet_le_frameCost c a')).trans
  have hs := Finset.sum_le_sum (s := Finset.univ) (fun j _ =>
    show log (Gauge.quotient g p (a' j)) ≤ log (g (A (.inr j))) from
      Real.log_le_log (hq.pos (a'.ne_zero j)) (by rw [ha]; exact hg.quotient_le p _))
  unfold frameCost
  rw [hd, ← ha, map_mul, log_mul (det_pos ..).ne' (det_pos ..).ne', Fintype.sum_sum_type]
  simp only [hx]
  linear_combination hs

end

/-! ## Global estimates -/

/-! ## Detection -/

/-! ## Tensor detection -/

/-! ## Tensor and related cost formulas -/

end OAI.NumberTheory.Transcendence.Arith.Gauge
end
end
end

section
-- module Solutions.OAIQ843VT.Transcendence_Arith_Gauge_Pivot
attribute [-instance] _root_.AlgebraicGeometry.AffineSpace.instSmoothOverSchemeInferInstanceOverClass_solutions _root_.AlgebraicGeometry.IsSchemeTheoreticallyDominant.instToImage_solutions _root_.AlgebraicGeometry.Scheme.IdealSheafData.instIsReducedSubschemeVanishingIdeal_solutions _root_.AlgebraicGeometry.flat_fromSpecStalk _root_.DualNumber.localRing _root_.OAI.NumberTheory.Transcendence.CDGA.instModuleDeg0CarrierECx _root_.OAI.NumberTheory.Transcendence.Deep.instPreservesLimitsOfShapeArrowLeftFunc_solutions _root_.OAI.NumberTheory.Transcendence.Deep.instPreservesLimitsOfShapeArrowRightFunc_solutions _root_.OAI.NumberTheory.Transcendence.GA.Piece.instCommRingDeg0 _root_.OAI.NumberTheory.Transcendence.GA.Piece.instMulDeg0 _root_.OAI.NumberTheory.Transcendence.GA.Piece.instOneDeg0 _root_.OAI.NumberTheory.Transcendence.GA.instModuleDeg0Piece _root_.OAI.NumberTheory.Transcendence.GA.instSMulDeg0Piece _root_.OAI.NumberTheory.Transcendence.Tensor.Diagonal.instFiniteSigned
attribute [-simp] _root_.AlgebraicGeometry.Scheme.IdealSheafData.comap_mul _root_.AlgebraicGeometry.Scheme.IdealSheafData.comap_pow _root_.AlgebraicGeometry.Scheme.IdealSheafData.comap_prod _root_.DualNumber.fst_self_algebraMap _root_.DualNumber.snd_self_algebraMap _root_.Finsupp.degree_sumElim _root_.MvPolynomial.coeff_monomial_apply _root_.MvPolynomial.coeff_zero_apply _root_.OAI.NumberTheory.Transcendence.Cx.Semi.len_mk
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false
/-!
# Pivot bases for a test gauge

A pivot basis consists of vectors mapped to an echelon basis of the test image.
We give an exchange lemma: update one pivot row, changing the basis by rank one.
Applications include

* a Plücker-type bound (all test entries of any pivot basis),
* existence of a small pivot basis locally,
* clipping arguments (controlling costs and rank).

Compare also the existing minor and interpolation lemmas in
`OAI.NumberTheory.Transcendence.MatrixApprox.Factor`, for a normed field/matrix formulation.
-/

section
noncomputable section

namespace OAI.NumberTheory.Transcendence.Arith.Gauge

open Real
open Module (Basis finrank)
open scoped Classical TensorProduct

variable {P K : Type*} [Field K] [System P K]
variable {V W : Type*} [AddCommGroup V] [Module K V] [AddCommGroup W] [Module K W]
variable {I J : Type*}

variable [Fintype I] [DecidableEq I]

private theorem basis_exchange (b : Basis I K V) (f : V →ₗ[K] (J → K))
    (i : I) (j : J) (h : f (b i) j ≠ 0) :
    ∃ a : Basis I K V,
      (∀ x, f x j = a.repr x i) ∧
      (∀ k, k ≠ i → ∀ x, b.repr x k = a.repr x k) ∧
      b.det a = (f (b i) j)⁻¹ ∧
      ∀ k, b k - a k = ((f (b k) j - if k = i then 1 else 0) / f (b i) j) • b i := by
  let t (k : I) := (f (b k) j - if k = i then 1 else 0) / f (b i) j
  let A (k : I) := b k - t k • b i
  have ho (k) (hk : k ≠ i) (l) : b.repr (A l) k = b.repr (b l) k := by
    simp [A, Finsupp.single_apply, Ne.symm hk]
  have hd : b.det A = (f (b i) j)⁻¹ := by
    have hm : b.toMatrix A =
        (b.toMatrix b).updateRow i (fun k => b.repr (A k) i) := by
      ext k l
      rw [Matrix.updateRow_apply, Basis.toMatrix_apply, Basis.toMatrix_apply]
      split
      · next he => rw [he]
      · next he => exact ho _ he _
    rw [Basis.det_apply, hm, ← Matrix.cramer_transpose_apply]
    simp [Matrix.cramer_one, A, t]
    field_simp <;> ring
  obtain ⟨a, ha⟩ := exists_basis_det b (hd.trans_ne (inv_ne_zero h))
  refine ⟨a, ?_, ?_, by rw [ha, hd], fun k => by simp [ha, A, t]⟩
  · have he : (LinearMap.proj j).comp f = a.coord i := by
      apply a.ext
      intro k
      rw [Basis.coord_apply, Basis.repr_self_apply, ha]
      simp [A, t, div_mul_cancel₀ _ h]
    exact fun x => LinearMap.congr_fun he x
  · intro k hk
    have he : b.coord k = a.coord k := by
      apply a.ext
      intro l
      rw [Basis.coord_apply, Basis.coord_apply, a.repr_self_apply, ha,
        ho _ hk, b.repr_self_apply]
    exact fun x => LinearMap.congr_fun he x

variable {f : V →ₗ[K] (J → K)} {b : Basis I K V}

theorem Pivot.exchange (hb : Pivot f b) {i : I} {j : J} (h : f (b i) j ≠ 0) :
    ∃ a : Basis I K V, Pivot f a ∧
      (∀ x, f x j = a.repr x i) ∧
      (∀ k, k ≠ i → ∀ x, b.repr x k = a.repr x k) ∧
      b.det a = (f (b i) j)⁻¹ ∧
      ∀ k, b k - a k = ((f (b k) j - if k = i then 1 else 0) / f (b i) j) • b i := by
  obtain ⟨a, ha, ho, hm⟩ := basis_exchange b f i j h
  refine ⟨a, fun k => ?_, ha, ho, hm⟩
  by_cases hk : k = i
  · subst k; exact ⟨_, ha⟩
  · obtain ⟨l, hl⟩ := hb k
    exact ⟨l, fun x => (hl x).trans (ho k hk x)⟩

omit [DecidableEq I] in
theorem exists_pivot (b : Basis I K V) (hf : Function.Injective f) :
    ∃ a : Basis I K V, Pivot f a := by
  suffices ∀ s : Finset I, ∃ a : Basis I K V, ∀ i ∈ s, ∃ j, ∀ x, f x j = a.repr x i by
    simpa [Pivot] using this Finset.univ
  intro s
  induction s using Finset.induction_on with
  | empty => exact ⟨b, by simp⟩
  | insert i s hi ih =>
    obtain ⟨b', hb⟩ := ih
    have : ∃ j, f (b' i) j ≠ 0 := by
      by_contra! h
      exact b'.ne_zero i (hf (by rw [map_zero]; exact funext h))
    obtain ⟨j, h⟩ := this
    obtain ⟨a, ha, ho, -⟩ := basis_exchange b' f i j h
    refine ⟨a, fun k hk => ?_⟩
    rcases Finset.mem_insert.mp hk with rfl | hk
    · exact ⟨_, ha⟩
    obtain ⟨l, hl⟩ := hb k hk
    exact ⟨l, fun x => (hl x).trans (ho k (by rintro rfl; contradiction) x)⟩

omit [DecidableEq I] in
theorem finite_pivot [Finite J] : Set.Finite {b : Basis I K V | Pivot f b} := by
  let T := {b : Basis I K V // Pivot f b}
  choose j hj using (fun b : T => b.property)
  have hin : Function.Injective j := by
    intro b c h
    have he (x) (i) : b.val.repr x i = c.val.repr x i := by rw [← hj, ← hj, h]
    apply Subtype.ext
    ext i
    exact b.val.ext_elem (fun k => by rw [b.val.repr_self_apply, he, c.val.repr_self_apply])
  exact Finite.of_injective _ hin

omit [DecidableEq I] in
theorem exists_pivot_small [Finite J] (α : AbsoluteValue K ℝ)
    (b : Basis I K V) (hf : Function.Injective f) :
    ∃ a : Basis I K V, Pivot f a ∧ ∀ i j, α (f (a i) j) ≤ 1 := by
  obtain ⟨a, ha, hmin⟩ := Set.exists_min_image _
    (fun a : Basis I K V => α (b.det a)) finite_pivot (exists_pivot b hf)
  change Pivot f a at ha
  refine ⟨a, ha, fun i j => ?_⟩
  by_cases h : f (a i) j = 0
  · rw [h, map_zero]; exact zero_le_one
  obtain ⟨c, hc, -, -, hd, -⟩ := ha.exchange h
  specialize hmin c hc
  rw [← Basis.det_mul_det b a c, hd, map_mul, map_inv₀, ← div_eq_mul_inv,
    le_div_iff₀ (α.pos h)] at hmin
  exact le_of_mul_le_mul_left (by rwa [mul_one]) (α.pos (b.isUnit_det a).ne_zero)

/-! ## Determinant bound for free entries -/

/-! ## Tensor tests -/

end OAI.NumberTheory.Transcendence.Arith.Gauge
end
end
end

section
-- module Solutions.OAIQ843VT.Transcendence_Fields_Core
attribute [-instance] _root_.AlgebraicGeometry.AffineSpace.instSmoothOverSchemeInferInstanceOverClass_solutions _root_.AlgebraicGeometry.IsSchemeTheoreticallyDominant.instToImage_solutions _root_.AlgebraicGeometry.Scheme.IdealSheafData.instIsReducedSubschemeVanishingIdeal_solutions _root_.AlgebraicGeometry.flat_fromSpecStalk _root_.DualNumber.localRing _root_.OAI.NumberTheory.Transcendence.Deep.instPreservesLimitsOfShapeArrowLeftFunc_solutions _root_.OAI.NumberTheory.Transcendence.Deep.instPreservesLimitsOfShapeArrowRightFunc_solutions _root_.OAI.NumberTheory.Transcendence.Diff.instAlgebraDeg0Cdga _root_.OAI.NumberTheory.Transcendence.GA.Exterior.instAlgebraDeg0 _root_.OAI.NumberTheory.Transcendence.GA.instAlgebraDeg0Carrier
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

/-! # Field rank calculus

Shared wrappers around `IntermediateField`, algebraic independence and transcendence
degree, convenient to work in a fixed ambient field. No characteristic hypotheses needed.
-/

section
noncomputable section

universe u v w

open Set Function Cardinal

namespace IntermediateField

variable {F : Type*} {E : Type u} [Field F] [Field E] [Algebra F E]
  {K L M N : IntermediateField F E} {x : E} {s t : Set E}
  {E' : Type*} [Field E'] [Algebra F E']

/-! ## Adjoining to an intermediate field -/

/-! ## Change of base -/

/-! ## Algebraic closure -/

theorem le_acl (K : IntermediateField F E) : K ≤ K.acl :=
  fun x hx => (algebraicClosure K E).algebraMap_mem ⟨x, hx⟩

/-! ## Finitary character -/

/-! ## Relative transcendence degree -/

open AlgebraicIndependent

/-! ## Independence criteria and bases -/

/-! ## Changing generators -/

end IntermediateField
end
end
end

section
-- module Solutions.OAIQ843VT.Transcendence_Fields_Disjoint
attribute [-instance] _root_.AlgebraicGeometry.AffineSpace.instSmoothOverSchemeInferInstanceOverClass_solutions _root_.AlgebraicGeometry.IsSchemeTheoreticallyDominant.instToImage_solutions _root_.AlgebraicGeometry.Scheme.IdealSheafData.instIsReducedSubschemeVanishingIdeal_solutions _root_.AlgebraicGeometry.flat_fromSpecStalk _root_.DualNumber.localRing _root_.OAI.NumberTheory.Transcendence.CDGA.instModuleDeg0CarrierECx _root_.OAI.NumberTheory.Transcendence.Deep.instPreservesLimitsOfShapeArrowLeftFunc_solutions _root_.OAI.NumberTheory.Transcendence.Deep.instPreservesLimitsOfShapeArrowRightFunc_solutions _root_.OAI.NumberTheory.Transcendence.Diff.instAlgebraDeg0Cdga _root_.OAI.NumberTheory.Transcendence.GA.Exterior.instAlgebraDeg0 _root_.OAI.NumberTheory.Transcendence.GA.Piece.instCommRingDeg0 _root_.OAI.NumberTheory.Transcendence.GA.Piece.instPowDeg0Nat _root_.OAI.NumberTheory.Transcendence.GA.instAlgebraDeg0Carrier _root_.OAI.NumberTheory.Transcendence.GA.instModuleDeg0Piece _root_.OAI.NumberTheory.Transcendence.PLRingSh.instCommMonoidStalk _root_.OAI.NumberTheory.Transcendence.PrelogSh.instCommMonoidOver _root_.OAI.NumberTheory.Transcendence.PrelogSh.instPowOverNat
attribute [-simp] _root_.AlgebraicGeometry.Scheme.IdealSheafData.comap_mul _root_.AlgebraicGeometry.Scheme.IdealSheafData.comap_pow _root_.AlgebraicGeometry.Scheme.IdealSheafData.comap_prod _root_.DualNumber.fst_self_algebraMap _root_.DualNumber.snd_self_algebraMap _root_.Finsupp.degree_sumElim _root_.MvPolynomial.coeff_monomial_apply _root_.MvPolynomial.coeff_zero_apply _root_.OAI.NumberTheory.Transcendence.Cx.Semi.len_mk
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

/-! # Algebraic disjointness and linear disjointness

Characterization via differentials and relative change-of-base calculus.
In characteristic zero over an algebraically closed base this agrees with
linear disjointness.
-/

section
noncomputable section

universe u

namespace IntermediateField

open OAI.NumberTheory.Transcendence.Fields Set Module Cardinal

variable {F : Type*} {E : Type u} [Field F] [Field E] [Algebra F E]
    {K L A B C : IntermediateField F E} {ι : Type*} {a : ι → E}

open MvPolynomial in
theorem ai_iff_li_monomials :
    AlgebraicIndependent F a ↔
      LinearIndependent F (fun m : ι →₀ ℕ => m.prod fun i n => a i ^ n) := by
  let f := (aeval a).toLinearMap (R := F)
  let b := basisMonomials ι F
  have he : f ∘ b = (fun m => m.prod fun i n => a i ^ n) := by
    ext m
    simp [b, f, coe_basisMonomials, aeval_monomial]
  rw [← he]
  refine ⟨fun h => b.linearIndependent.map' f (LinearMap.ker_eq_bot.mpr h), fun h => ?_⟩
  have := Submodule.range_ker_disjoint h
  rw [b.span_eq, disjoint_iff, top_inf_eq] at this
  exact (LinearMap.ker_eq_bot.mp this)

/-! ## Differential criterion -/

/-! ## Relative disjointness -/

end IntermediateField

/-! ## Persistence of polynomial relations -/
end
end
end

section
-- module Solutions.OAIQ843VT.Vojta_Geometry_Foliation_UnitBall
attribute [-instance] _root_.AlgebraicGeometry.AffineSpace.instSmoothOverSchemeInferInstanceOverClass_solutions _root_.AlgebraicGeometry.IsSchemeTheoreticallyDominant.instToImage_solutions _root_.AlgebraicGeometry.Scheme.IdealSheafData.instIsReducedSubschemeVanishingIdeal_solutions _root_.AlgebraicGeometry.flat_fromSpecStalk _root_.DualNumber.localRing _root_.OAI.NumberTheory.Transcendence.CDGA.instModuleDeg0CarrierECx _root_.OAI.NumberTheory.Transcendence.Deep.instPreservesLimitsOfShapeArrowLeftFunc_solutions _root_.OAI.NumberTheory.Transcendence.Deep.instPreservesLimitsOfShapeArrowRightFunc_solutions _root_.OAI.NumberTheory.Transcendence.GA.Piece.instCommRingDeg0 _root_.OAI.NumberTheory.Transcendence.GA.Piece.instMulDeg0 _root_.OAI.NumberTheory.Transcendence.GA.Piece.instOneDeg0 _root_.OAI.NumberTheory.Transcendence.GA.instModuleDeg0Piece _root_.OAI.NumberTheory.Transcendence.GA.instSMulDeg0Piece _root_.OAI.NumberTheory.Transcendence.PLRingSh.instCommMonoidStalk _root_.OAI.NumberTheory.Transcendence.PrelogSh.instCommMonoidOver
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

/-!
# Multilinear estimates from unit-ball estimates
-/

open Filter Topology
namespace OAI.NumberTheory.Vojta.Geometry.UltrametricSeminorm

variable {K : Type} [Field K] {v : AbsoluteValue K ℝ}
  {ι : Type} [Fintype ι] {E : ι → Type} [∀ i, AddCommGroup (E i)]
  [∀ i, Module K (E i)] {p : ∀ i, UltrametricSeminorm v (E i)}


lemma multilinear_bound (hs : ∀ i, (p i).Strict)
    {F : Type} [AddCommGroup F] [Module K F] (q : F → ℝ)
    (hz : q 0 = 0) (hsq : ∀ a : K, ∀ y, q (a • y) = v a * q y)
    (t : MultilinearMap K E F) (C : ℝ) (hC : 0 ≤ C)
    (h : ∀ x, (∀ i, p i (x i) ≤ 1) → q (t x) ≤ C)
    (x) : q (t x) ≤ C * ∏ i, p i (x i) := by
  by_cases he : ∃ i, x i = 0
  · obtain ⟨i, hi⟩ := he
    rw [t.map_coord_zero i hi, hz]
    exact mul_nonneg hC (Finset.prod_nonneg fun i _ ↦ (p i).nonneg _)
  push Not at he
  have ht : Tendsto (fun c ↦ C * ∏ i, c * p i (x i))
      (𝓝[>] (1 : ℝ)) (𝓝 (C * ∏ i, p i (x i))) := by
    have : Continuous (fun c ↦ C * ∏ i, c * p i (x i)) := by
      simp only [Finset.prod_mul_distrib, Finset.prod_const]
      fun_prop
    simpa only [one_mul] using tendsto_nhdsWithin_of_tendsto_nhds (s := Set.Ioi 1) (this.tendsto 1)
  apply ge_of_tendsto ht
  filter_upwards [self_mem_nhdsWithin] with c hc
  change 1 < c at hc
  choose a ha hb using fun i ↦ hs i _ (he i) c hc
  have pa i : 0 < v (a i) := by nlinarith [ha i, hb i]

  have hb' : q (t x) ≤ (∏ i, v (a i)) * C := by
    rw [← inv_mul_le_iff₀ (Finset.prod_pos fun i _ ↦ pa i),
      ← map_prod, ← map_inv₀, ← Finset.prod_inv_distrib, ← hsq, ← t.map_smul_univ]
    refine h _ (fun i ↦ ?_)
    rw [UltrametricSeminorm.smul, map_inv₀, inv_mul_le_iff₀ (pa i), mul_one]
    exact ha i
  refine hb'.trans ?_
  rw [mul_comm _ C]
  exact mul_le_mul_of_nonneg_left (Finset.prod_le_prod (fun i _ ↦ (pa i).le)
    (fun i _ ↦ (hb i).le)) hC

lemma multilinear_bound_scalar (hs : ∀ i, (p i).Strict)
    (t : MultilinearMap K E K) (C : ℝ) (hC : 0 ≤ C)
    (h : ∀ x, (∀ i, p i (x i) ≤ 1) → v (t x) ≤ C)
    (x) : v (t x) ≤ C * ∏ i, p i (x i) :=
  multilinear_bound hs v (map_zero _) (map_mul _) t C hC h x

end OAI.NumberTheory.Vojta.Geometry.UltrametricSeminorm
end

section
-- module Solutions.OAIQ843VT.Vojta_Geometry_Foliation_Wronskian
attribute [-instance] _root_.AlgebraicGeometry.AffineSpace.instSmoothOverSchemeInferInstanceOverClass_solutions _root_.AlgebraicGeometry.IsSchemeTheoreticallyDominant.instToImage_solutions _root_.AlgebraicGeometry.Scheme.IdealSheafData.instIsReducedSubschemeVanishingIdeal_solutions _root_.AlgebraicGeometry.flat_fromSpecStalk _root_.DualNumber.localRing _root_.OAI.NumberTheory.ABC.Decoder.instFintypeAmbient _root_.OAI.NumberTheory.ABC.Decoder.instFintypeAperture _root_.OAI.NumberTheory.Transcendence.Arith.FinPlace.instFintypeAbove _root_.OAI.NumberTheory.Transcendence.Arith.Place.instFintypeAbove _root_.OAI.NumberTheory.Transcendence.Arith.instFintypePPlace _root_.OAI.NumberTheory.Transcendence.CDGA.instModuleDeg0CarrierECx _root_.OAI.NumberTheory.Transcendence.Cube.instDecidableEq _root_.OAI.NumberTheory.Transcendence.Deep.instPreservesLimitsOfShapeArrowLeftFunc_solutions _root_.OAI.NumberTheory.Transcendence.Deep.instPreservesLimitsOfShapeArrowRightFunc_solutions _root_.OAI.NumberTheory.Transcendence.Diff.instAlgebraDeg0Cdga _root_.OAI.NumberTheory.Transcendence.GA.Exterior.instAlgebraDeg0 _root_.OAI.NumberTheory.Transcendence.GA.Exterior.instIsScalarTowerDeg0Carrier _root_.OAI.NumberTheory.Transcendence.GA.Exterior.instIsScalarTowerDeg0Piece _root_.OAI.NumberTheory.Transcendence.GA.Piece.instCommRingDeg0 _root_.OAI.NumberTheory.Transcendence.GA.Piece.instMulDeg0 _root_.OAI.NumberTheory.Transcendence.GA.Piece.instOneDeg0 _root_.OAI.NumberTheory.Transcendence.GA.Piece.instPowDeg0Nat _root_.OAI.NumberTheory.Transcendence.GA.instAlgebraDeg0Carrier _root_.OAI.NumberTheory.Transcendence.GA.instModuleDeg0Piece _root_.OAI.NumberTheory.Transcendence.GA.instSMulDeg0Piece _root_.OAI.NumberTheory.Transcendence.PLRingSh.instCommMonoidStalk _root_.OAI.NumberTheory.Transcendence.PrelogSh.instCommMonoidOver _root_.OAI.NumberTheory.Transcendence.PrelogSh.instPowOverNat _root_.OAI.NumberTheory.Transcendence.Schanuel.TensorPrice.Menu.instFintypeSubtypeObjMem _root_.OAI.NumberTheory.Transcendence.Tensor.Diagonal.instFiniteSigned _root_.OAI.NumberTheory.Vojta.Geometry.Arc.HeightFiltration.Test.instFintypeMons
attribute [-simp] _root_.AlgebraicGeometry.Scheme.IdealSheafData.comap_mul _root_.AlgebraicGeometry.Scheme.IdealSheafData.comap_pow _root_.AlgebraicGeometry.Scheme.IdealSheafData.comap_prod _root_.DualNumber.fst_self_algebraMap _root_.DualNumber.snd_self_algebraMap _root_.Finsupp.degree_sumElim _root_.MvPolynomial.coeff_monomial_apply _root_.MvPolynomial.coeff_zero_apply _root_.OAI.NumberTheory.Transcendence.Cx.Semi.len_mk
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

/-!
# Multidirectional Wronskians

Generic-leaf differential algebra for the first-integrals step of cotangent slope
transfer (compare the foliation step in [CV], section "From canonical degrees
to cotangent slopes"). Here we prepare a direct proof of algebraicity in the
positive-minimum-slope situation.
-/

noncomputable section
open Module Function
namespace OAI.NumberTheory.Vojta.Geometry.Foliation

variable {k K : Type} [Field k] [Field K] [Algebra k K]
  {P : Submodule K (Derivation k K K)} {ι : Type}

/-! Symbol rows. -/
variable (P)

variable (f : ι → K)

private lemma row_smul_fun (a : K) (l : List P) :
    row P (a • f) l - a • row P f l ∈ lower P f l.length := by
  induction l with
  | nil => simp [row]
  | cons d l ih => exact push P f d a (row_lower P f l (Nat.lt_succ_self _)) ih


private lemma row_perm (hP : Involutive P) {l r : List P} (h : l.Perm r) :
    row P f l - row P f r ∈ lower P f l.length := by
  induction h with
  | nil => simp
  | cons d h ih =>
    convert! diff_lower P f d ih using 1
    all_goals try with_reducible_and_instances rfl
    ext; simp [row]
  | swap x y l =>
    let b : P := ⟨_, hP y x⟩
    convert! row_lower P f (b :: l) (show (b :: l).length < (y :: x :: l).length by simp) using 1
    all_goals try with_reducible_and_instances rfl
  | trans h _ ih ij =>
    rw [← h.length_eq] at ij
    simpa only [sub_add_sub_cancel] using add_mem ih ij

/-! Wronskian determinant and extracting its leading tensor. -/
variable [Fintype ι] [DecidableEq ι]

/-! Nonvanishing and counting. -/

private lemma independent (hf : LinearIndependent (constants P) f)
    (s : Finset ι) (c : ι → K) (hc : ∀ i ∉ s, c i = 0)
    (h : ∀ l, ∑ i, c i * row P f l i = 0) : ∀ i, c i = 0 := by
  induction s using Finset.strongInductionOn generalizing c with | _ s ih =>
  intro i
  by_contra hi
  have hi' : i ∈ s := by_contra fun he ↦ hi (hc i he)
  let b j := (c i)⁻¹ * c j
  have bi : b i = 1 := inv_mul_cancel₀ hi
  have hb l : ∑ j, b j * row P f l j = 0 := by
    simp [b, mul_assoc, ← Finset.mul_sum, h]
  have db (d : P) : ∀ j, d.val (b j) = 0 := by
    apply ih _ (Finset.erase_ssubset hi')
    · intro j hj
      by_cases he : j = i
      · simp [he, bi]
      · have : j ∉ s := by simpa [he] using hj
        simp [b, hc j this]
    · intro l
      have := congrArg (d.val ·) (hb l)
      simp only [map_sum, Derivation.leibniz, smul_eq_mul, map_zero,
        Finset.sum_add_distrib] at this
      change (∑ x, b x * row P f (d :: l) x) + _ = 0 at this
      rw [hb (d :: l), zero_add] at this
      simpa [mul_comm] using this
  let v (j) : constants P := ⟨b j, fun d ↦ db d j⟩
  have he : b i = 0 :=
    congrArg Subtype.val ((Fintype.linearIndependent_iff.mp hf) v (hb []) i)
  exact one_ne_zero (bi.symm.trans he)


lemma exists_wr (hf : LinearIndependent (constants P) f) : ∃ w, wr P f w ≠ 0 := by
  have hs : Submodule.span K (Set.range (row P f)) = ⊤ := by
    apply Submodule.dualAnnihilator_eq_bot_iff.mp
    refine le_bot_iff.mp ?_
    intro v hv
    let c i := v (Pi.basisFun K ι i)
    have eq (x : ι → K) : ∑ i, c i * x i = v x := by
      have := congrArg (v ·) ((Pi.basisFun K ι).sum_repr x)
      simpa [map_sum, c, mul_comm] using this
    have hc : ∀ i, c i = 0 := by
      apply independent P f hf Finset.univ c (by simp)
      intro l
      rw [eq]
      exact Submodule.mem_dualAnnihilator _ |>.mp hv _ (Submodule.subset_span ⟨_, rfl⟩)
    rw [Submodule.mem_bot]
    ext x
    simp [← eq, hc]
  let x := (1 : Matrix ι ι K)
  have hx : det x ≠ 0 := show x.det ≠ 0 by simp [x]
  obtain ⟨y, hy, hn⟩ := exists_on_generators det (fun _ ↦ Set.range (row P f)) x (by simp [hs]) hx
  choose w hw using hy
  exact ⟨w, by rwa [← funext hw] at hn⟩


private lemma no_perm (hP : Involutive P) (w : ι → List P)
    (h : Vanish P f (∑ i, (w i).length)) (hn : wr P f w ≠ 0)
    (i j : ι) (hp : (w i).Perm (w j)) : i = j := by
  by_contra hij
  apply hn
  let x := row P f ∘ w
  change det x = 0
  calc
    _ = det (update x i (x j)) := by
      symm
      refine det_congr P f _ h (fun m ↦ row_lower _ _ _ (by exact Nat.lt_succ_self _)) ?_
      intro m
      by_cases hm : m = i
      · rw [hm, update_self, hp.length_eq]
        exact row_perm P f hP hp.symm
      · rw [update_of_ne hm, sub_self]
        exact Submodule.zero_mem _
    _ = 0 := Matrix.detRowAlternating.map_eq_zero_of_eq _ (by simp [Ne.symm hij]) hij

private lemma count_low [FiniteDimensional K P] (hP : Involutive P) (n : ι → ℕ)
    (h : Vanish P f (∑ i, n i)) (v : (Σ i, Fin (n i)) → P)
    (hn : tensor P f n h v ≠ 0) (m : ℕ) :
    Fintype.card {i // n i < m} ≤ m ^ finrank K P := by
  let b := Module.finBasis K P
  obtain ⟨y, hy, hny⟩ := exists_on_generators (tensor P f n h) (fun _ ↦ Set.range b) v
    (fun i ↦ by rw [b.span_eq]; trivial) hn
  choose c hc using hy
  rw [← funext hc] at hny
  let words i := List.ofFn fun t ↦ c ⟨i, t⟩

  let w i := List.ofFn fun t ↦ b (c ⟨i, t⟩)
  let labels (i : {i // n i < m}) (r : Fin (finrank K P)) : Fin m :=
    ⟨(words i.val).count r, lt_of_le_of_lt List.count_le_length (by simpa [words] using i.property)⟩
  have : Injective labels := by
    intro i j he
    refine Subtype.ext (no_perm P f hP w (by simpa [w] using h) hny _ _ ?_)
    have hp : (words i.val).Perm (words j.val) :=
      List.perm_iff_count.mpr fun r ↦ congrArg Fin.val (congrFun he r)
    simpa [words, w, Function.comp_def] using hp.map b
  simpa using Fintype.card_le_of_injective labels this


private lemma wr_smul (w : ι → List P) (h : Vanish P f (∑ i, (w i).length)) (a : K) :
    wr P (a • f) w = a ^ Fintype.card ι * wr P f w := by
  calc
    _ = det (fun i ↦ a • row P f (w i)) := by
      refine det_congr P f _ h ?_ (fun i ↦ row_smul_fun P f a (w i))
      intro i
      exact Submodule.smul_mem _ _ (row_lower _ _ _ (Nat.lt_succ_self _))
    _ = _ := Matrix.det_smul _ _

private lemma count_total [FiniteDimensional K P] (hP : Involutive P) (n : ι → ℕ)
    (h : Vanish P f (∑ i, n i)) (v : (Σ i, Fin (n i)) → P)
    (hn : tensor P f n h v ≠ 0) (m : ℕ) :
    Fintype.card ι * m ≤ Fintype.card (Σ i, Fin (n i)) + m ^ finrank K P * m := by
  have hlo := count_low P f hP n h v hn m
  calc
    _ = ∑ _i : ι, m := by simp
    _ ≤ ∑ i, (n i + if n i < m then m else 0) :=
      Finset.sum_le_sum fun i _ ↦ by split <;> omega
    _ ≤ _ := by
      rw [Finset.sum_add_distrib, ← Finset.sum_filter, Finset.sum_const, smul_eq_mul,
        ← Fintype.card_subtype]
      exact Nat.add_le_add (by simp [Fintype.card_sigma]) (Nat.mul_le_mul_right m hlo)


/-- Extract a nonzero multilinear Wronskian tensor. Its order (number of input
vector fields) is at least `(N - m^r)m` for every `m`, where `N` is the number
of functions and `r` the distribution's rank. It remains a Wronskian for the
simultaneously scaled functions, up to the scalar raised to `N`. -/
theorem exists_tensor [FiniteDimensional K P] (hP : Involutive P)
    (hf : LinearIndependent (constants P) f) :
    ∃ (n : ι → ℕ) (t : MultilinearMap K (fun _ : (Σ i, Fin (n i)) ↦ ↥P) K),
      (∃ v, t v ≠ 0) ∧
      (∀ m, Fintype.card ι * m ≤ Fintype.card (Σ i, Fin (n i)) + m ^ finrank K P * m) ∧
      ∀ a : K, ∀ v, a ^ Fintype.card ι * t v =
        wr P (a • f) (fun i ↦ List.ofFn fun j ↦ v ⟨i, j⟩) := by
  classical
  obtain ⟨w₀, hw₀⟩ := exists_wr P f hf
  have hex : ∃ d, ∃ w, wr P f w ≠ 0 ∧ (∑ i, (w i).length) = d := ⟨_, w₀, hw₀, rfl⟩
  obtain ⟨w, hw, hw'⟩ := Nat.find_spec hex
  let n i := (w i).length
  have hv : Vanish P f (∑ i, n i) := by
    unfold n
    rw [hw']
    intro w hlo
    by_contra hn
    exact Nat.find_min hex hlo ⟨w, hn, rfl⟩

  let v (s : Σ i, Fin (n i)) := (w s.1).get s.2
  have hn : tensor P f n hv v ≠ 0 := by
    change wr P f (fun i ↦ List.ofFn (w i).get) ≠ 0
    simpa only [List.ofFn_get]
  refine ⟨_, _, ⟨_, hn⟩, count_total P f hP n hv v hn, fun a v ↦ ?_⟩
  exact (wr_smul P f _ (by simpa using hv) a).symm

end OAI.NumberTheory.Vojta.Geometry.Foliation
end
end

section
-- module Solutions.OAIQ843VT.Vojta_Geometry_Foliation_AlgebraicityCriterion
attribute [-instance] _root_.AlgebraicGeometry.AffineSpace.instSmoothOverSchemeInferInstanceOverClass_solutions _root_.AlgebraicGeometry.IsSchemeTheoreticallyDominant.instToImage_solutions _root_.AlgebraicGeometry.Scheme.IdealSheafData.instIsReducedSubschemeVanishingIdeal_solutions _root_.AlgebraicGeometry.flat_fromSpecStalk _root_.DualNumber.localRing _root_.OAI.NumberTheory.ABC.Decoder.instFintypeAmbient _root_.OAI.NumberTheory.ABC.Decoder.instFintypeAperture _root_.OAI.NumberTheory.ABC.Decoder.instNonemptyAmbient _root_.OAI.NumberTheory.Transcendence.Arith.FinPlace.instFintypeAbove _root_.OAI.NumberTheory.Transcendence.Arith.PPlace.instNonempty _root_.OAI.NumberTheory.Transcendence.Arith.Place.instFintypeAbove _root_.OAI.NumberTheory.Transcendence.Arith.instCharZeroClosureAt _root_.OAI.NumberTheory.Transcendence.Arith.instFintypePPlace _root_.OAI.NumberTheory.Transcendence.CDGA.instModuleDeg0CarrierECx _root_.OAI.NumberTheory.Transcendence.Cube.instDecidableEq _root_.OAI.NumberTheory.Transcendence.Deep.instPreservesLimitsOfShapeArrowLeftFunc_solutions _root_.OAI.NumberTheory.Transcendence.Deep.instPreservesLimitsOfShapeArrowRightFunc_solutions _root_.OAI.NumberTheory.Transcendence.Diff.instAlgebraDeg0Cdga _root_.OAI.NumberTheory.Transcendence.GA.Exterior.instAlgebraDeg0 _root_.OAI.NumberTheory.Transcendence.GA.Exterior.instIsScalarTowerDeg0Carrier _root_.OAI.NumberTheory.Transcendence.GA.Exterior.instIsScalarTowerDeg0Piece _root_.OAI.NumberTheory.Transcendence.GA.Piece.instCommRingDeg0 _root_.OAI.NumberTheory.Transcendence.GA.Piece.instIntCastDeg0 _root_.OAI.NumberTheory.Transcendence.GA.Piece.instMulDeg0 _root_.OAI.NumberTheory.Transcendence.GA.Piece.instNatCastDeg0 _root_.OAI.NumberTheory.Transcendence.GA.Piece.instOneDeg0 _root_.OAI.NumberTheory.Transcendence.GA.Piece.instPowDeg0Nat _root_.OAI.NumberTheory.Transcendence.GA.instAlgebraDeg0Carrier _root_.OAI.NumberTheory.Transcendence.GA.instModuleDeg0Piece _root_.OAI.NumberTheory.Transcendence.GA.instSMulDeg0Piece _root_.OAI.NumberTheory.Transcendence.PLRingSh.instCommMonoidStalk _root_.OAI.NumberTheory.Transcendence.PrelogSh.instCommMonoidOver _root_.OAI.NumberTheory.Transcendence.PrelogSh.instPowOverNat _root_.OAI.NumberTheory.Transcendence.Tensor.Diagonal.instFiniteSigned _root_.OAI.NumberTheory.Transcendence.Tensor.Layout.instNonemptyLeg _root_.OAI.NumberTheory.Vojta.Geometry.Arc.HeightFiltration.Test.instFintypeMons
attribute [-simp] _root_.AlgebraicGeometry.Scheme.IdealSheafData.comap_mul _root_.AlgebraicGeometry.Scheme.IdealSheafData.comap_pow _root_.AlgebraicGeometry.Scheme.IdealSheafData.comap_prod _root_.DualNumber.fst_self_algebraMap _root_.DualNumber.snd_self_algebraMap _root_.Finsupp.degree_sumElim _root_.MvPolynomial.coeff_monomial_apply _root_.MvPolynomial.coeff_zero_apply _root_.OAI.NumberTheory.Transcendence.Cx.Semi.len_mk
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

/-!
# A slope criterion for algebraicity
-/

open Module Function MeasureTheory
open OAI.NumberTheory.Transcendence
namespace OAI.NumberTheory.Vojta.Geometry.Foliation

variable {k K : Type} [Field k] [Field K] [Algebra k K]
variable (P : Submodule K (Derivation k K K))


private lemma select {E : Type} [AddCommGroup E] [Module K E]
    [FiniteDimensional K E] {X : Type} (l : X → Dual K E) :
    ∃ (I : Type) (_ : Fintype I) (x : I → X),
      (∀ u : I → K, ∃ e, ∀ i, l (x i) e = u i) ∧
      (∀ e : E, (∀ i, l (x i) e = 0) → ∀ z, l z e = 0) := by
  obtain ⟨s, hsub, hspan, hind⟩ := exists_linearIndependent K (Set.range l)
  let := hind.finite
  choose x hx using fun i : s ↦ hsub i.2
  refine ⟨s, Fintype.ofFinite _, x, ?_, ?_⟩
  · intro u
    obtain ⟨f, hf⟩ := Fields.exists_linearMap hind u
    obtain ⟨e, rfl⟩ := (evalEquiv K E).surjective f
    exact ⟨e, fun i ↦ by rw [hx]; exact hf i⟩
  · intro e he z
    have le : Submodule.span K (Set.range l) ≤ LinearMap.ker (evalEquiv K E e) := by
      rw [← hspan, Submodule.span_le]
      intro f hf
      change f e = 0
      simpa only [hx] using he ⟨f, hf⟩
    exact le (Submodule.subset_span ⟨z, rfl⟩)


private lemma of_not_first [CharZero K] [FiniteDimensional K (Derivation k K K)]
    (h : ¬ HasFirst P) :
    ∃ (I : Type) (_ : Fintype I) (x : I → K),
      AlgebraicIndependent (constants P) x ∧ finrank K P < Fintype.card I := by
  let l (z : K) : Dual K (Derivation k K K) :=
    { toFun := fun D ↦ D z
      map_add' := fun _ _ ↦ rfl
      map_smul' := fun _ _ ↦ rfl }
  obtain ⟨J, _, y, hy, hy'⟩ := select fun z : constants P ↦ l z
  let Q := LinearMap.ker (LinearMap.pi fun j ↦ l (y j))
  have mem (D : Derivation k K K) : D ∈ Q ↔ ∀ j, D (y j) = 0 :=
    LinearMap.mem_ker.trans funext_iff
  have hp : P < Q := by
    refine lt_of_le_of_ne (fun D hD ↦ (mem D).mpr fun j ↦ (y j).2 ⟨D, hD⟩) (fun eq ↦ h ?_)
    refine ⟨J, inferInstance, fun j ↦ y j, ?_, ?_⟩
    · exact FieldDerivation.algebraicIndependent_iff_deriv.mpr hy
    · exact fun D ↦ (iff_of_eq (congrArg (D ∈ ·) eq)).trans (mem D)
  obtain ⟨I, _, x, hx, hx'⟩ := select fun z ↦ (l z).comp Q.subtype
  refine ⟨I, inferInstance, x, FieldDerivation.algebraicIndependent_iff_deriv.mpr ?_,
    lt_of_lt_of_le (Submodule.finrank_lt_finrank_of_lt hp) ?_⟩

  · intro u
    obtain ⟨⟨D, hD⟩, he⟩ := hx u
    have halt (z : constants P) : D z = 0 := hy' D ((mem D).mp hD) z
    exact ⟨{
      toFun := D
      map_add' := map_add D
      map_smul' := by
        intro z a
        change D (z * a) = z * D a
        rw [D.leibniz, halt z, smul_zero, add_zero, smul_eq_mul]
      map_one_eq_zero' := D.map_one_eq_zero
      leibniz' := D.leibniz
    }, he⟩
  · rw [← finrank_pi K]
    apply LinearMap.finrank_le_finrank_of_injective
      (f := LinearMap.pi fun i ↦ (l (x i)).comp Q.subtype)
    rw [injective_iff_map_eq_zero]
    exact fun D he ↦ Subtype.ext (Derivation.ext (hx' D (congrFun he)))


private lemma independent_pow {I : Type} [Fintype I] {x : I → K}
    (hx : AlgebraicIndependent k x) (d : ℕ) :
    LinearIndependent k (fun e : I → Fin d ↦ ∏ i, x i ^ (e i).val) := by
  let f (e : I → Fin d) := Finsupp.equivFunOnFinite.symm (fun i ↦ (e i).val)
  have hf : Injective f :=
    fun _ _ h ↦ funext fun i ↦ Fin.ext (congrFun (Finsupp.equivFunOnFinite.symm.injective h) i)
  have := (IntermediateField.ai_iff_li_monomials.mp hx).comp f hf
  convert! this using 1
  all_goals try with_reducible_and_instances rfl
  ext e
  simp [f, Finsupp.prod_fintype]


private lemma det_le {ι : Type} [Fintype ι] [DecidableEq ι] {v : AbsoluteValue K ℝ}
    (hv : IsNonarchimedean v) (A : Matrix ι ι K) (hA : ∀ i j, v (A i j) ≤ 1) :
    v A.det ≤ 1 := by
  rw [Matrix.det_apply']
  refine (hv.apply_sum_le_sup Finset.univ_nonempty).trans (Finset.sup'_le _ _ ?_)
  intro σ _
  rw [map_mul, map_prod]
  exact (mul_le_of_le_one_left (Finset.prod_nonneg fun _ _ ↦ v.nonneg _)
    (hv.apply_intCast_le_one)).trans
    (Finset.prod_le_one (fun _ _ ↦ v.nonneg _) (fun _ _ ↦ hA _ _))

private lemma wr_le {ι : Type} [Fintype ι] [DecidableEq ι] {v : AbsoluteValue K ℝ}
    (hv : IsNonarchimedean v) (f : ι → K) (hf : ∀ i, v (f i) ≤ 1)
    (w : ι → List P)
    (hw : ∀ i, ∀ d ∈ w i, ∀ z, v z ≤ 1 → v (d.val z) ≤ 1) :
    v (wr P f w) ≤ 1 := by
  refine det_le hv _ (fun i j ↦ ?_)
  change v (row P f (w i) j) ≤ 1
  specialize hw i
  generalize w i = l at *
  induction l with
  | nil => exact hf j
  | cons d l ih =>
    exact hw d (List.mem_cons_self ..) _ (ih (fun d hd ↦ hw d (List.mem_cons_of_mem _ hd)))


private lemma clear {I : Type} [Fintype I] (x : I → K) (d : ℕ) (v : AbsoluteValue K ℝ) :
    ∃ b : K, 0 < v b ∧ v b ≤ Real.exp (d * ∑ i, |Real.log (v (x i))|) ∧
      ∀ e : I → Fin d, v (∏ i, x i ^ (e i).val) ≤ v b := by
  let y (i) := if 1 ≤ v (x i) then x i else 1
  have hy (i) : v (y i) = max (v (x i)) 1 := by
    by_cases h : 1 ≤ v (x i)
    · simp [y, h]
    · simp [y, h, le_of_not_ge h]
  refine ⟨∏ i, y i ^ d, ?_, ?_, ?_⟩
  · simp only [map_prod, map_pow, hy]
    exact Finset.prod_pos fun _ _ ↦ pow_pos (lt_of_lt_of_le zero_lt_one (le_max_right _ _)) _
  · simp only [map_prod, map_pow, hy, Finset.mul_sum, Real.exp_sum, Real.exp_nat_mul]
    apply Finset.prod_le_prod
    · exact fun _ _ ↦ pow_nonneg (le_trans zero_le_one (le_max_right _ _)) _
    intro i _
    apply pow_le_pow_left₀ (le_trans zero_le_one (le_max_right _ _))
    refine max_le ?_ (Real.one_le_exp (abs_nonneg _))
    rcases (v.nonneg (x i)).eq_or_lt with h|h
    · exact h ▸ Real.exp_nonneg _
    exact (Real.exp_log h).symm.trans_le (Real.exp_le_exp.mpr (le_abs_self _))

  · intro e
    simp only [map_prod, map_pow, hy]
    exact Finset.prod_le_prod (fun _ _ ↦ pow_nonneg (v.nonneg _) _)
      fun i _ ↦ (pow_le_pow_left₀ (v.nonneg _) (le_max_left _ 1) _).trans
        (pow_le_pow_right₀ (le_max_right _ _) (e i).isLt.le)


variable {V : Type} [MeasurableSpace V] {G : GloballyValuedField K V}
  [CharZero K] [FiniteDimensional K (Derivation k K K)]

/-- Wronskian criterion for algebraicity. -/
lemma first (hP : Involutive P) (p : AdelicMetric G P)
    (hp : ∀ᵐ v ∂G.μ, ∀ d : P, p v d ≤ 1 → ∀ z, G.abs v z ≤ 1 → G.abs v (d.val z) ≤ 1)
    (r : ℝ) (hr : 0 < r)
    (hs : ∀ (I : Type) [Fintype I] (t : MultilinearMap K (fun _ : I ↦ ↥P) K), (∃ a, t a ≠ 0) →
      ∀ c : V → ℝ, Integrable c G.μ →
      (∀ᵐ v ∂G.μ, ∀ a, (∀ i, p v (a i) ≤ 1) → G.abs v (t a) ≤ Real.exp (c v)) →
        (Fintype.card I : ℝ) * r ≤ ∫ v, c v ∂G.μ) :
    HasFirst P := by
  classical
  by_contra bad
  obtain ⟨I, _, x, hx, hnum⟩ := of_not_first P bad
  let c v := ∑ i, |Real.log (G.abs v (x i))|
  have hc : Integrable c G.μ := integrable_finsetSum _ fun i _ ↦ (G.integrable (x i)).abs
  let C := ∫ v, c v ∂G.μ

  obtain ⟨b, hb⟩ := exists_nat_gt (2 * C / r)
  obtain ⟨d, hd⟩ := exists_gt (2 * b ^ finrank K P)
  have hd0 : 0 < d := Nat.zero_le _ |>.trans_lt hd
  let N := Fintype.card (I → Fin d)
  have lo : 2 * (b*d) ^ finrank K P < N := by
    simp only [N, Fintype.card_fun, Fintype.card_fin, mul_pow, ← mul_assoc]
    refine (Nat.mul_lt_mul_of_pos_right hd (pow_pos hd0 _)).trans_le ?_
    rw [← pow_succ']
    exact Nat.pow_le_pow_right hd0 hnum
  let f (e : I → Fin d) := ∏ i, x i ^ (e i).val
  obtain ⟨n, t, hn, hcount, he⟩ := exists_tensor P f hP (independent_pow hx d)
  let L := Fintype.card (Σ i, Fin (n i))
  have count : N * (b*d) ≤ 2 * L := by
    have h1 : N * (b*d) ≤ L + (b*d) ^ finrank K P * (b*d) := hcount _
    have h2 := Nat.mul_le_mul_right (b*d) lo.le
    rw [Nat.mul_assoc 2] at h2
    omega
  have cost : L * r ≤ ∫ v, (N : ℝ)*(d*c v) ∂G.μ := by
    apply hs _ t hn _ ((hc.const_mul _).const_mul _)
    filter_upwards [hp] with v hv a ha
    let w := G.abs v
    obtain ⟨q, hq, hqexp, hqf⟩ := clear x d w

    rw [Real.exp_nat_mul]
    suffices w (q⁻¹ ^ N * t a) ≤ 1 by
      rw [map_mul, map_pow, map_inv₀, inv_pow, inv_mul_le_iff₀ (pow_pos hq _), mul_one] at this
      exact this.trans (pow_le_pow_left₀ hq.le hqexp _)
    rw [he]
    refine wr_le P (G.nonarch v) _ ?_ _ ?_
    · intro e
      change w (q⁻¹ * f e) ≤ 1
      rw [map_mul, map_inv₀, inv_mul_le_iff₀ hq, mul_one]
      exact hqf e
    · intro i d hd
      obtain ⟨j, rfl⟩ := List.mem_ofFn.mp hd
      exact hv _ (ha _)
  rw [integral_const_mul, integral_const_mul] at cost
  rw [div_lt_iff₀ hr] at hb
  have : (2 : ℝ) * (N * (d * C)) < 2 * (N * (d * C)) := calc
    _ = (N * d : ℝ) * (2 * C) := by ring
    _ < (N * d : ℝ) * (b * r) := by
      have hN : 0 < N := Nat.zero_le _ |>.trans_lt lo
      exact mul_lt_mul_of_pos_left hb (by positivity)
    _ = (N * (b*d) : ℝ) * r := by ring
    _ ≤ (2 * L : ℝ) * r := mul_le_mul_of_nonneg_right (by exact_mod_cast count) hr.le
    _ ≤ _ := by rw [mul_assoc]; exact mul_le_mul_of_nonneg_left cost (by norm_num)
  exact lt_irrefl _ this

end OAI.NumberTheory.Vojta.Geometry.Foliation
end

section
-- module Solutions.OAIQ843VT.Vojta_Geometry_Slope_Determinant
attribute [-instance] _root_.AlgebraicGeometry.AffineSpace.instSmoothOverSchemeInferInstanceOverClass_solutions _root_.AlgebraicGeometry.IsSchemeTheoreticallyDominant.instToImage_solutions _root_.AlgebraicGeometry.Scheme.IdealSheafData.instIsReducedSubschemeVanishingIdeal_solutions _root_.AlgebraicGeometry.flat_fromSpecStalk _root_.DualNumber.localRing _root_.OAI.NumberTheory.ABC.Decoder.instFintypeAmbient _root_.OAI.NumberTheory.ABC.Decoder.instFintypeAperture _root_.OAI.NumberTheory.ABC.Decoder.instNonemptyAmbient _root_.OAI.NumberTheory.Transcendence.Arith.FinPlace.instFintypeAbove _root_.OAI.NumberTheory.Transcendence.Arith.PPlace.instNonempty _root_.OAI.NumberTheory.Transcendence.Arith.Place.instFintypeAbove _root_.OAI.NumberTheory.Transcendence.Arith.instCharZeroClosureAt _root_.OAI.NumberTheory.Transcendence.Arith.instFintypePPlace _root_.OAI.NumberTheory.Transcendence.CDGA.instModuleDeg0CarrierECx _root_.OAI.NumberTheory.Transcendence.Deep.instPreservesLimitsOfShapeArrowLeftFunc_solutions _root_.OAI.NumberTheory.Transcendence.Deep.instPreservesLimitsOfShapeArrowRightFunc_solutions _root_.OAI.NumberTheory.Transcendence.Diff.instAlgebraDeg0Cdga _root_.OAI.NumberTheory.Transcendence.GA.Exterior.instAlgebraDeg0 _root_.OAI.NumberTheory.Transcendence.GA.Piece.instCommRingDeg0 _root_.OAI.NumberTheory.Transcendence.GA.Piece.instIntCastDeg0 _root_.OAI.NumberTheory.Transcendence.GA.Piece.instMulDeg0 _root_.OAI.NumberTheory.Transcendence.GA.Piece.instOneDeg0 _root_.OAI.NumberTheory.Transcendence.GA.instAlgebraDeg0Carrier _root_.OAI.NumberTheory.Transcendence.GA.instModuleDeg0Piece _root_.OAI.NumberTheory.Transcendence.GA.instSMulDeg0Piece _root_.OAI.NumberTheory.Transcendence.PLRingSh.instCommMonoidStalk _root_.OAI.NumberTheory.Transcendence.PrelogSh.instCommMonoidOver _root_.OAI.NumberTheory.Transcendence.Tensor.Layout.instNonemptyLeg _root_.OAI.NumberTheory.Vojta.Geometry.Arc.HeightFiltration.Test.instFintypeMons
attribute [-simp] _root_.AlgebraicGeometry.Scheme.IdealSheafData.comap_mul _root_.AlgebraicGeometry.Scheme.IdealSheafData.comap_pow _root_.AlgebraicGeometry.Scheme.IdealSheafData.comap_prod _root_.DualNumber.fst_self_algebraMap _root_.DualNumber.snd_self_algebraMap _root_.Finsupp.degree_sumElim _root_.MvPolynomial.coeff_monomial_apply _root_.MvPolynomial.coeff_zero_apply _root_.OAI.NumberTheory.Transcendence.Cx.Semi.len_mk
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

/-!
# Determinant inequalities
-/

section

noncomputable section

open Module MeasureTheory

namespace OAI.NumberTheory.Vojta.Geometry

variable {K : Type} [Field K] {E : Type} [AddCommGroup E] [Module K E]
variable {F : Type} [AddCommGroup F] [Module K F]
variable {ι κ : Type} {v : AbsoluteValue K ℝ}

namespace UltrametricSeminorm

lemma comp_apply (p : UltrametricSeminorm v E) (f : F →ₗ[K] E) (y) : p.comp f y = p (f y) := rfl

variable [Fintype ι]

lemma det_def [d : DecidableEq ι] (p : UltrametricSeminorm v E) (x : ι → E) :
    p.det x = ⨅ b : Basis ι K E, v (b.det x) * ∏ i, p (b i) := by
  have h : d = Classical.typeDecidableEq ι := Subsingleton.elim ..
  subst_vars
  rfl

lemma det_nonneg (p : UltrametricSeminorm v E) (x : ι → E) : 0 ≤ p.det x := by
  classical
  exact Real.iInf_nonneg fun _ => mul_nonneg (v.nonneg _) (Finset.prod_nonneg fun _ _ => p.nonneg _)

lemma det_le [DecidableEq ι] (p : UltrametricSeminorm v E) (x : ι → E) (b : Basis ι K E) :
    p.det x ≤ v (b.det x) * ∏ i, p (b i) := by
  rw [det_def]
  refine ciInf_le ?_ b
  refine ⟨0, ?_⟩
  rintro r ⟨b, rfl⟩
  exact mul_nonneg (v.nonneg _) (Finset.prod_nonneg fun _ _ => p.nonneg _)

lemma det_basis_le (p : UltrametricSeminorm v E) (b : Basis ι K E) :
    p.det b ≤ ∏ i, p (b i) := by
  classical
  simpa only [Basis.det_self, map_one, one_mul] using p.det_le b b

lemma det_eq [DecidableEq ι] (p : UltrametricSeminorm v E) (x : ι → E) (b : Basis ι K E) :
    p.det x = v (b.det x) * p.det b := by
  rw [det_def, det_def, Real.mul_iInf_of_nonneg (v.nonneg _)]
  refine iInf_congr fun c => ?_
  have h : c.det x = c.det b * b.det x :=
    DFunLike.congr_fun (AlternatingMap.eq_smul_basis_det b c.det) x
  rw [h, map_mul, mul_comm (v (c.det b)), mul_assoc]

lemma det_le_prod (p : UltrametricSeminorm v E) (x : ι → E) :
    p.det x ≤ ∏ i, p (x i) := by
  classical
  have h : 0 ≤ ∏ i, p (x i) := Finset.prod_nonneg fun _ _ => p.nonneg _
  cases isEmpty_or_nonempty (Basis ι K E)
  · simpa [det_def] using h
  let b : Basis ι K E := Classical.ofNonempty
  by_cases hx : b.det x = 0
  · rw [p.det_eq x b, hx, map_zero, zero_mul]; exact h
  obtain ⟨li, sp⟩ := b.is_basis_iff_det.mpr (isUnit_iff_ne_zero.mpr hx)
  simpa using p.det_basis_le (Basis.mk li sp.ge)

lemma det_reindex [Fintype κ] (p : UltrametricSeminorm v E) (x : κ → E) (e : ι ≃ κ) :
    p.det (x ∘ e) = p.det x := by
  classical
  let r : Basis ι K E ≃ Basis κ K E := {
    toFun := (·.reindex e)
    invFun := (·.reindex e.symm)
    left_inv b := by ext; simp
    right_inv b := by ext; simp }
  rw [det_def, det_def, ← r.iInf_comp]
  refine iInf_congr fun b => ?_
  simp only [r, Equiv.coe_fn_mk, Basis.det_reindex, Basis.reindex_apply]
  rw [e.symm.prod_comp (fun i => p (b i))]

lemma det_comp_equiv (p : UltrametricSeminorm v F) (e : E ≃ₗ[K] F) (x : ι → E) :
    (p.comp e.toLinearMap).det x = p.det (e ∘ x) := by
  classical
  let r : Basis ι K E ≃ Basis ι K F := {
    toFun := (·.map e)
    invFun := (·.map e.symm)
    left_inv b := by ext; simp
    right_inv b := by ext; simp }
  rw [det_def, det_def, ← r.iInf_comp]
  refine iInf_congr fun b => ?_
  simp [r, Basis.det_map, Function.comp_def, comp_apply]

lemma det_mono {p q : UltrametricSeminorm v E} (h : ∀ x, p x ≤ q x) (x : ι → E) :
    p.det x ≤ q.det x := by
  classical
  cases isEmpty_or_nonempty (Basis ι K E)
  · simp [det_def]
  conv_rhs => rw [det_def]
  exact le_ciInf fun b => (p.det_le x b).trans
    (mul_le_mul_of_nonneg_left
      (Finset.prod_le_prod (fun _ _ => p.nonneg _) (fun _ _ => h _)) (v.nonneg _))

lemma det_bound_matrix [DecidableEq ι] (hv : IsNonarchimedean v)
    (a : Matrix ι ι K) (r c : ι → ℝ) (h : ∀ i j, v (a i j) ≤ r i * c j) :
    v a.det ≤ (∏ i, r i) * ∏ j, c j := by
  rw [Matrix.det_apply']
  refine (hv.apply_sum_le_sup Finset.univ_nonempty).trans ?_
  refine Finset.sup'_le _ _ fun σ _ => ?_
  have h1 : v (↑(↑(Equiv.Perm.sign σ) : ℤ) : K) = 1 := by
    rcases Int.units_eq_one_or (Equiv.Perm.sign σ) with h|h <;> simp [h]
  rw [map_mul, h1, one_mul, map_prod, ← Equiv.prod_comp σ r, ← Finset.prod_mul_distrib]
  exact Finset.prod_le_prod (fun _ _ => v.nonneg _) (fun _ _ => h ..)

lemma det_bound [DecidableEq ι] (p : UltrametricSeminorm v E) (hv : IsNonarchimedean v)
    (f : ι → Module.Dual K E) (r : ι → ℝ) (hr : ∀ i, 0 ≤ r i)
    (h : ∀ i x, v (f i x) ≤ r i * p x)
    (b : Basis ι K E) :
    v (Matrix.det (.of fun i j => f i (b j))) ≤ (∏ i, r i) * p.det b := by
  let : Nonempty (Basis ι K E) := ⟨b⟩
  rw [det_def, Real.mul_iInf_of_nonneg (Finset.prod_nonneg fun i _ => hr i)]
  refine le_ciInf fun c => ?_
  let A := Matrix.of (fun i j => f i (c j))
  have he : Matrix.of (fun i j => f i (b j)) = A * c.toMatrix b := by
    ext i j
    simp only [Matrix.mul_apply, A, Matrix.of_apply, Basis.toMatrix_apply]
    simpa only [map_sum, map_smul, smul_eq_mul, mul_comm] using
      congrArg (f i) (c.sum_repr (b j)).symm
  rw [he, Matrix.det_mul, map_mul, ← Basis.det_apply, mul_comm (v A.det), mul_left_comm]
  exact mul_le_mul_of_nonneg_left (det_bound_matrix hv A r _ (fun i j => h i (c j))) (v.nonneg _)

lemma det_lower (p : UltrametricSeminorm v E) (hv : IsNonarchimedean v)
    (b : Basis ι K E) (r : ι → ℝ) (hr : ∀ i, 0 ≤ r i)
    (h : ∀ i x, v (b.repr x i) ≤ r i * p x) :
    1 ≤ (∏ i, r i) * p.det b := by
  classical
  have hm : Matrix.of (fun i j => b.coord i (b j)) = (1 : Matrix ι ι K) := by
    ext i j
    simp [Matrix.one_apply, Finsupp.single_apply, eq_comm]
  simpa only [hm, Matrix.det_one, map_one] using p.det_bound hv b.coord r hr h b

lemma Nondegenerate.exists_pos {p : UltrametricSeminorm v E} (hp : p.Nondegenerate) (f : Module.Dual K E) :
    ∃ C : ℝ, 0 < C ∧ ∀ x, v (f x) ≤ C * p x := by
  obtain ⟨C, h⟩ := hp f
  exact ⟨max C 1, lt_of_lt_of_le zero_lt_one (le_max_right ..),
    fun x => (h x).trans (mul_le_mul_of_nonneg_right (le_max_left ..) (p.nonneg x))⟩

lemma Nondegenerate.det_pos {p : UltrametricSeminorm v E} (hp : p.Nondegenerate) (hv : IsNonarchimedean v)
    (b : Basis ι K E) : 0 < p.det b := by
  choose r hr h using fun i => hp.exists_pos (b.coord i)
  exact pos_of_mul_pos_right (lt_of_lt_of_le zero_lt_one
    (p.det_lower hv b r (fun i => (hr i).le) h)) (Finset.prod_nonneg fun _ _ => (hr _).le)

lemma Nondegenerate.pos {p : UltrametricSeminorm v E} (hp : p.Nondegenerate) {x : E} (hx : x ≠ 0) : 0 < p x := by
  obtain ⟨f, hf⟩ := Module.Projective.exists_dual_ne_zero K hx
  obtain ⟨C, hC, hf'⟩ := hp.exists_pos f
  exact pos_of_mul_pos_right ((v.pos hf).trans_le (hf' x)) hC.le

lemma Nondegenerate.comp {p : UltrametricSeminorm v E} (hp : p.Nondegenerate) (f : F →ₗ[K] E) (hf : Function.Injective f) :
    (p.comp f).Nondegenerate := by
  obtain ⟨g, hg⟩ := f.exists_leftInverse_of_injective (LinearMap.ker_eq_bot.mpr hf)
  intro l
  obtain ⟨C, h⟩ := hp (l.comp g)
  refine ⟨C, fun x => ?_⟩
  have hl : g (f x) = x := DFunLike.congr_fun hg x
  simpa [hl, comp_apply] using h (f x)

lemma nd_of_lower (p : UltrametricSeminorm v E) (b : Basis ι K E)
    (h : ∀ i, ∃ C : ℝ, ∀ x, v (b.repr x i) ≤ C * p x) : p.Nondegenerate := by
  choose C hC using h
  intro f
  refine ⟨∑ i, v (f (b i)) * C i, fun x => ?_⟩
  conv_lhs => rw [← b.sum_repr x, map_sum]
  rw [Finset.sum_mul]
  apply (v.sum_le ..).trans
  refine Finset.sum_le_sum fun i _ => ?_
  rw [map_smul, smul_eq_mul, map_mul, mul_comm, mul_assoc]
  exact mul_le_mul_of_nonneg_left (hC i x) (v.nonneg _)

lemma det_eq_prod (p : UltrametricSeminorm v E) (hv : IsNonarchimedean v)
    (b : Basis ι K E) (h : ∀ x i, v (b.repr x i) * p (b i) ≤ p x) :
    p.det b = ∏ i, p (b i) := by
  refine le_antisymm (p.det_basis_le b) ?_
  rcases (Finset.prod_nonneg (s := Finset.univ) (fun i _ => p.nonneg (b i))).eq_or_lt with he|he
  · rw [← he]; exact p.det_nonneg _
  have hp i : 0 < p (b i) := lt_of_le_of_ne (p.nonneg _) (Ne.symm
    (Finset.prod_ne_zero_iff.mp he.ne' i (Finset.mem_univ _)))
  have h' := p.det_lower hv b (fun i => (p (b i))⁻¹)
    (fun i => inv_nonneg.mpr (hp i).le) (fun i x =>
    (le_inv_mul_iff₀' (hp i)).mpr (h x i))
  rw [Finset.prod_inv_distrib] at h'
  simpa using (le_inv_mul_iff₀ he).mp h'

end UltrametricSeminorm
end OAI.NumberTheory.Vojta.Geometry
end
end
end

section
-- module Solutions.OAIQ843VT.Vojta_Geometry_Slope_QuotientSeminorm
attribute [-instance] _root_.AlgebraicGeometry.AffineSpace.instSmoothOverSchemeInferInstanceOverClass_solutions _root_.AlgebraicGeometry.IsSchemeTheoreticallyDominant.instToImage_solutions _root_.AlgebraicGeometry.Scheme.IdealSheafData.instIsReducedSubschemeVanishingIdeal_solutions _root_.AlgebraicGeometry.flat_fromSpecStalk _root_.DualNumber.localRing _root_.OAI.NumberTheory.ABC.Decoder.instFintypeAmbient _root_.OAI.NumberTheory.ABC.Decoder.instFintypeAperture _root_.OAI.NumberTheory.Transcendence.Arith.FinPlace.instFintypeAbove _root_.OAI.NumberTheory.Transcendence.Arith.Gauge.instSystemPlace _root_.OAI.NumberTheory.Transcendence.Arith.Place.instFintypeAbove _root_.OAI.NumberTheory.Transcendence.Arith.instFintypePPlace _root_.OAI.NumberTheory.Transcendence.CDGA.instModuleDeg0CarrierECx _root_.OAI.NumberTheory.Transcendence.Cube.instDecidableEq _root_.OAI.NumberTheory.Transcendence.Deep.instPreservesLimitsOfShapeArrowLeftFunc_solutions _root_.OAI.NumberTheory.Transcendence.Deep.instPreservesLimitsOfShapeArrowRightFunc_solutions _root_.OAI.NumberTheory.Transcendence.GA.Piece.instCommRingDeg0 _root_.OAI.NumberTheory.Transcendence.GA.Piece.instMulDeg0 _root_.OAI.NumberTheory.Transcendence.GA.Piece.instNatCastDeg0 _root_.OAI.NumberTheory.Transcendence.GA.Piece.instOneDeg0 _root_.OAI.NumberTheory.Transcendence.GA.instModuleDeg0Piece _root_.OAI.NumberTheory.Transcendence.PLRingSh.instCommMonoidStalk _root_.OAI.NumberTheory.Transcendence.PrelogSh.instCommMonoidOver _root_.OAI.NumberTheory.Vojta.Geometry.Arc.HeightFiltration.Test.instFintypeMons
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

section

noncomputable section

open Module MeasureTheory

namespace OAI.NumberTheory.Vojta.Geometry

variable {K : Type} [Field K] {E : Type} [AddCommGroup E] [Module K E]
variable {F : Type} [AddCommGroup F] [Module K F]
variable {ι κ : Type} {v : AbsoluteValue K ℝ}

open OAI.NumberTheory.Transcendence.Arith

namespace UltrametricSeminorm

lemma Nondegenerate.isGauge {p : UltrametricSeminorm v E} (hp : p.Nondegenerate) (hv : IsNonarchimedean v) :
    Gauge.IsGauge (Spot.mk v hv) p :=
  ⟨p.isSeminorm hv, hp⟩

section
variable (p : UltrametricSeminorm v E) (hv : IsNonarchimedean v) (f : E →ₗ[K] F)
variable (hf : Function.Surjective f)

lemma quotient_le (x : E) : p.quotient hv f hf (f x) ≤ p x :=
  (p.isSeminorm hv).quotient_le f x

lemma le_quotient {y : F} {r : ℝ} (h : ∀ x, f x = y → r ≤ p x) :
    r ≤ p.quotient hv f hf y := Gauge.le_quotient hf h

lemma le_mul_quotient {y : F} {r c : ℝ} (hc : 0 ≤ c) (h : ∀ x, f x = y → r ≤ c * p x) :
    r ≤ c * p.quotient hv f hf y := Gauge.le_mul_quotient hf hc h

lemma quotient_eq_iInf (y : F) :
    p.quotient hv f hf y = ⨅ x : {x // f x = y}, p x := by
  have : Nonempty {x // f x = y} := by
    obtain ⟨x, hx⟩ := hf y
    exact ⟨⟨x, hx⟩⟩
  apply le_antisymm
  · exact le_ciInf fun x => by simpa only [x.property] using p.quotient_le hv f hf x
  · refine p.le_quotient _ _ _ fun x hx => ?_
    apply ciInf_le _ (⟨x, hx⟩ : {x // f x = y})
    exact ⟨0, Set.forall_mem_range.mpr fun _ => p.nonneg _⟩

end

namespace Nondegenerate

variable {p : UltrametricSeminorm v E} (hp : p.Nondegenerate)
include hp

lemma quotient (hv : IsNonarchimedean v) (f : E →ₗ[K] F) (hf : Function.Surjective f) :
    (p.quotient hv f hf).Nondegenerate := ((hp.isGauge hv).quotient hf).bound

lemma exists_lift (hv : IsNonarchimedean v) (f : E →ₗ[K] F) (hf : Function.Surjective f)
    (y : F) {ε : ℝ} (hε : 0 < ε) :
    ∃ x, f x = y ∧ p x ≤ Real.exp ε * p.quotient hv f hf y :=
  (hp.isGauge hv).exists_lift hf y hε

variable [Fintype ι] [DecidableEq ι]

lemma logDet_eq (hv : IsNonarchimedean v) (b : Basis ι K E) :
    Gauge.logDet (Spot.mk v hv) p b = Real.log (p.det b) := by
  let : Nonempty (Basis ι K E) := ⟨b⟩
  apply Real.exp_injective
  rw [Real.exp_log (hp.det_pos hv b), det_def]
  rw [Gauge.logDet, Real.exp_monotone.map_ciInf_of_continuousAt
    Real.continuous_exp.continuousAt ((hp.isGauge hv).bddBelow b)]
  refine iInf_congr fun c => ?_
  have hmul : v (c.det b) * v (b.det c) = 1 := by
    rw [← map_mul, Basis.det_mul_det, Basis.det_self, map_one]
  unfold Gauge.frameCost
  rw [Real.exp_sub, Real.exp_sum, Finset.prod_congr rfl
    (fun i _ => Real.exp_log (hp.pos (c.ne_zero i)))]
  change _ / Real.exp (Real.log (v (b.det c))) = _
  have hpos := v.pos (b.isUnit_det c).ne_zero
  rw [Real.exp_log hpos, div_eq_iff hpos.ne', mul_right_comm, hmul, one_mul]

variable {A : Type} [AddCommGroup A] [Module K A] [Fintype κ] [DecidableEq κ]

lemma log_det_exact (hv : IsNonarchimedean v)
    {i : A →ₗ[K] E} {f : E →ₗ[K] F} (hi : Function.Injective i) (hf : Function.Surjective f)
    {a : Basis ι K A} {b : Basis κ K F} {d : Basis (ι ⊕ κ) K E}
    (hd : Gauge.CompatibleDet i f a b d) :
    Real.log (p.det d) =
      Real.log ((p.comp i).det a) + Real.log ((p.quotient hv f hf).det b) := by
  rw [← hp.logDet_eq hv, ← (hp.comp i hi).logDet_eq hv,
    ← (hp.quotient hv f hf).logDet_eq hv]
  refine le_antisymm ((hp.isGauge hv).logDet_exact_le hd hf) ?_
  have h := (hp.isGauge hv).le_logDet_exact hd hi hf
  rw [Gauge.arch_eq_zero (show ¬ Gauge.IsArch (Spot.mk v hv) from id), mul_zero, add_zero] at h
  exact h

end Nondegenerate
end UltrametricSeminorm

end OAI.NumberTheory.Vojta.Geometry
end
end
end

section
-- module Solutions.OAIQ843VT.Vojta_Geometry_Slope_Admissibility
attribute [-instance] _root_.AlgebraicGeometry.AffineSpace.instSmoothOverSchemeInferInstanceOverClass_solutions _root_.AlgebraicGeometry.IsSchemeTheoreticallyDominant.instToImage_solutions _root_.AlgebraicGeometry.Scheme.IdealSheafData.instIsReducedSubschemeVanishingIdeal_solutions _root_.AlgebraicGeometry.flat_fromSpecStalk _root_.DualNumber.localRing _root_.OAI.NumberTheory.ABC.Decoder.instFintypeAmbient _root_.OAI.NumberTheory.ABC.Decoder.instFintypeAperture _root_.OAI.NumberTheory.Transcendence.Arith.FinPlace.instFintypeAbove _root_.OAI.NumberTheory.Transcendence.Arith.Place.instFintypeAbove _root_.OAI.NumberTheory.Transcendence.Arith.instFintypePPlace _root_.OAI.NumberTheory.Transcendence.CDGA.instModuleDeg0CarrierECx _root_.OAI.NumberTheory.Transcendence.Cube.instDecidableEq _root_.OAI.NumberTheory.Transcendence.Deep.instPreservesLimitsOfShapeArrowLeftFunc_solutions _root_.OAI.NumberTheory.Transcendence.Deep.instPreservesLimitsOfShapeArrowRightFunc_solutions _root_.OAI.NumberTheory.Transcendence.Diff.instAlgebraDeg0Cdga _root_.OAI.NumberTheory.Transcendence.GA.Exterior.instAlgebraDeg0 _root_.OAI.NumberTheory.Transcendence.GA.Exterior.instIsScalarTowerDeg0Carrier _root_.OAI.NumberTheory.Transcendence.GA.Exterior.instIsScalarTowerDeg0Piece _root_.OAI.NumberTheory.Transcendence.GA.Piece.instCommRingDeg0 _root_.OAI.NumberTheory.Transcendence.GA.Piece.instMulDeg0 _root_.OAI.NumberTheory.Transcendence.GA.Piece.instOneDeg0 _root_.OAI.NumberTheory.Transcendence.GA.instAlgebraDeg0Carrier _root_.OAI.NumberTheory.Transcendence.GA.instModuleDeg0Piece _root_.OAI.NumberTheory.Transcendence.PLRingSh.instCommMonoidStalk _root_.OAI.NumberTheory.Transcendence.PeriodRelations.Groebner.instFiniteSubtypeMemSubmoduleProductsLeOfFinite _root_.OAI.NumberTheory.Transcendence.PeriodRelations.Groebner.instFiniteSubtypeMemSubmoduleProductsOfFinite _root_.OAI.NumberTheory.Transcendence.PrelogSh.instCommMonoidOver _root_.OAI.NumberTheory.Transcendence.Tensor.Diagonal.instFiniteSigned _root_.OAI.NumberTheory.Vojta.Geometry.Arc.HeightFiltration.Test.instFintypeMons _root_.OAI.NumberTheory.Vojta.Geometry.Jacobian.Count.instFiniteSubtypeMemSubmoduleCost _root_.OAI.NumberTheory.Vojta.Geometry.Jacobian.Count.instFiniteSubtypeMvPolynomialMemSubmoduleSpace
attribute [-simp] _root_.AlgebraicGeometry.Scheme.IdealSheafData.comap_mul _root_.AlgebraicGeometry.Scheme.IdealSheafData.comap_pow _root_.AlgebraicGeometry.Scheme.IdealSheafData.comap_prod _root_.DualNumber.fst_self_algebraMap _root_.DualNumber.snd_self_algebraMap _root_.Finsupp.degree_sumElim _root_.MvPolynomial.coeff_monomial_apply _root_.MvPolynomial.coeff_zero_apply _root_.OAI.NumberTheory.Transcendence.Cx.Semi.len_mk
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

/-!
# Admissibility of adelic metrics

The local bounds and determinant calculations integrate over the place space.
-/

section

noncomputable section

open Module MeasureTheory

namespace OAI.NumberTheory.Vojta.Geometry

variable {K : Type} [Field K] {E : Type} [AddCommGroup E] [Module K E]
variable {F : Type} [AddCommGroup F] [Module K F]
variable {ι κ : Type} {v : AbsoluteValue K ℝ}

variable {V : Type} [MeasurableSpace V] {G : GloballyValuedField K V}

namespace GloballyValuedField

lemma aemeasurable (G : GloballyValuedField K V) (x : K) : AEMeasurable (fun v => G.abs v x) G.μ := by
  by_cases hx : x = 0
  · simp [hx]
  · simpa only [Real.exp_log (AbsoluteValue.pos _ hx)] using (G.integrable x).aemeasurable.exp

lemma aemeasurable_of_countable (G : GloballyValuedField K V) {f : V → ℝ}
    (h : Countable K → AEMeasurable f G.μ) : AEMeasurable f G.μ := by
  rcases G.small with h'|h'
  · exact h h'
  · exact Measurable.aemeasurable (fun _ _ => h' _)

end GloballyValuedField

namespace AdelicMetric.Good

variable {m : AdelicMetric G E}

lemma comp (hm : m.Good) (f : F →ₗ[K] E) (hf : Function.Injective f) :
    (m.comp f).Good where
  measurable x := hm.measurable (f x)
  bounded x := hm.bounded (f x)
  lower l := by
    obtain ⟨g, hg⟩ := f.exists_leftInverse_of_injective (LinearMap.ker_eq_bot.mpr hf)
    obtain ⟨r, hr, h⟩ := hm.lower (l.comp g)
    refine ⟨r, hr, ?_⟩
    filter_upwards [h] with v hv x
    have hl : g (f x) = x := DFunLike.congr_fun hg x
    simpa only [AdelicMetric.comp, UltrametricSeminorm.comp_apply, LinearMap.comp_apply, hl] using hv (f x)

lemma sub (hm : m.Good) (S : Submodule K E) : (m.sub S).Good :=
  hm.comp _ S.injective_subtype

lemma ae_nd [FiniteDimensional K E] (hm : m.Good) :
    ∀ᵐ v ∂G.μ, (m v).Nondegenerate := by
  let b := Module.finBasis K E
  choose r _ h using fun i => hm.lower (b.coord i)
  filter_upwards [ae_all_iff.mpr h] with v hv
  exact (m v).nd_of_lower b fun i => ⟨_, hv i⟩

lemma quotient [FiniteDimensional K E] (hm : m.Good)
    (f : E →ₗ[K] F) (hf : Function.Surjective f) :
    (m.quotient f hf).Good where
  measurable y := by
    apply G.aemeasurable_of_countable
    intro h
    have : Countable E := (finBasis K E).equivFun.injective.countable
    simp only [AdelicMetric.quotient, UltrametricSeminorm.quotient_eq_iInf]
    exact AEMeasurable.iInf fun x => hm.measurable x
  bounded y := by
    obtain ⟨x, rfl⟩ := hf y
    obtain ⟨r, hr, h⟩ := hm.bounded x
    refine ⟨r, hr, ?_⟩
    filter_upwards [h] with v hv
    exact ((m v).quotient_le _ _ _ x).trans hv
  lower l := by
    obtain ⟨r, hr, h⟩ := hm.lower (l.comp f)
    refine ⟨r, hr, ?_⟩
    filter_upwards [h] with v hv y
    apply (m v).le_mul_quotient _ _ _ (Real.exp_pos _).le
    rintro x rfl
    exact hv x

lemma integrable [FiniteDimensional K E] (hm : m.Good) (x : E) :
    Integrable (fun v => Real.log (m v x)) G.μ := by
  by_cases hx : x = 0
  · simp [hx]
  obtain ⟨l, hl⟩ := Module.Projective.exists_dual_eq_one K hx
  obtain ⟨r, hr, h⟩ := hm.bounded x
  obtain ⟨s, hs, h'⟩ := hm.lower l
  refine integrable_of_le_of_le (hm.measurable x).log.aestronglyMeasurable ?_ ?_ hs.neg hr
  · filter_upwards [h', hm.ae_nd] with v hv hd
    apply (Real.le_log_iff_exp_le (hd.pos hx)).mpr
    simpa [hl, mul_comm, Real.exp_neg, inv_le_iff_one_le_mul₀ (Real.exp_pos _)] using hv x
  · filter_upwards [h, hm.ae_nd] with v hv hd
    exact (Real.log_le_iff_le_exp (hd.pos hx)).mpr hv

lemma aemeasurable_det [FiniteDimensional K E] [Fintype ι] (hm : m.Good)
    (x : ι → E) : AEMeasurable (fun v => (m v).det x) G.μ := by
  classical
  apply G.aemeasurable_of_countable
  intro h
  have : Countable E := (finBasis K E).equivFun.injective.countable
  have : Countable (Basis ι K E) :=
    Function.Injective.countable (f := fun b : Basis ι K E => (⇑b)) DFunLike.coe_injective
  simp only [UltrametricSeminorm.det_def]
  exact AEMeasurable.iInf fun b => (G.aemeasurable _).mul
    (Finset.aemeasurable_fun_prod _ fun i _ => hm.measurable _)

variable [FiniteDimensional K E] [Fintype ι]

lemma ae_det_pos (hm : m.Good) (b : Basis ι K E) :
    ∀ᵐ v ∂G.μ, 0 < (m v).det b := by
  filter_upwards [hm.ae_nd] with v hv
  exact hv.det_pos (G.nonarch v) b

lemma integrable_det (hm : m.Good) (b : Basis ι K E) :
    Integrable (fun v => Real.log ((m v).det b)) G.μ := by
  choose r hr h using fun i => hm.lower (b.coord i)
  have hi : Integrable (fun v => ∑ i, r i v) G.μ := integrable_finsetSum _ fun i _ => hr i
  have hj : Integrable (fun v => ∑ i, Real.log (m v (b i))) G.μ :=
    integrable_finsetSum _ fun _ _ => hm.integrable _
  refine integrable_of_le_of_le (hm.aemeasurable_det b).log.aestronglyMeasurable ?_ ?_ hi.neg hj
  · filter_upwards [ae_all_iff.mpr h, hm.ae_det_pos b] with v hv hd
    apply (Real.le_log_iff_exp_le hd).mpr
    rw [Pi.neg_apply, Real.exp_neg, inv_le_iff_one_le_mul₀ (Real.exp_pos _), mul_comm,
      Real.exp_sum]
    exact (m v).det_lower (G.nonarch v) b _ (fun _ => (Real.exp_pos _).le) hv
  · filter_upwards [hm.ae_nd, hm.ae_det_pos b] with v hv hd
    apply (Real.log_le_iff_le_exp hd).mpr
    exact ((m v).det_basis_le b).trans_eq (by simp [Real.exp_sum,
      Real.exp_log (hv.pos (b.ne_zero _))])

lemma deg_eq (hm : m.Good) (b : Basis ι K E) :
    m.deg = - ∫ v, Real.log ((m v).det b) ∂G.μ := by
  classical
  let c := finBasis K E
  let e := c.indexEquiv b
  let a := c.reindex e
  have hc (v) : (m v).det c = (m v).det a :=
    by simpa [a] using ((m v).det_reindex c e.symm).symm
  have h : (fun v => Real.log ((m v).det c)) =ᵐ[G.μ]
      fun v => Real.log (G.abs v (b.det a)) + Real.log ((m v).det b) := by
    filter_upwards [hm.ae_det_pos b] with v hv
    rw [hc, (m v).det_eq a b, Real.log_mul
      ((G.abs v).pos (b.isUnit_det a).ne_zero).ne' hv.ne']
  change - (∫ v, Real.log ((m v).det c) ∂G.μ) = _
  rw [integral_congr_ae h, integral_add (G.integrable _) (hm.integrable_det b), G.prod_eq,
    zero_add]

lemma deg_comp [FiniteDimensional K F] (hm : m.Good) (e : F ≃ₗ[K] E) :
    (m.comp e.toLinearMap).deg = m.deg := by
  let b := finBasis K F
  rw [hm.deg_eq (b.map e), AdelicMetric.deg]
  congr 1
  exact integral_congr_ae (Filter.Eventually.of_forall fun v => congrArg Real.log
    ((m v).det_comp_equiv e b))

lemma deg_le {n : AdelicMetric G E} (hm : m.Good) (hn : n.Good)
    (h : ∀ᵐ v ∂G.μ, ∀ x, m v x ≤ n v x) : n.deg ≤ m.deg := by
  unfold AdelicMetric.deg
  apply neg_le_neg
  apply integral_mono_ae (hm.integrable_det _) (hn.integrable_det _)
  filter_upwards [h, hm.ae_det_pos (finBasis K E)] with v hv hd
  exact Real.log_le_log hd (UltrametricSeminorm.det_mono hv _)

lemma deg_eq_of_equiv [FiniteDimensional K F] {n : AdelicMetric G F}
    (hm : m.Good) (hn : n.Good) (e : E ≃ₗ[K] F)
    (h : ∀ᵐ v ∂G.μ, ∀ x, n v (e x) = m v x) :
    m.deg = n.deg := by
  rw [← hn.deg_comp e]
  refine le_antisymm ((hn.comp e.toLinearMap e.injective).deg_le hm ?_)
    (hm.deg_le (hn.comp e.toLinearMap e.injective) ?_)
  · filter_upwards [h] with v hv x
    exact (hv x).le
  · filter_upwards [h] with v hv x
    exact (hv x).ge

lemma deg_sub_top (hm : m.Good) : (m.sub ⊤).deg = m.deg :=
  hm.deg_comp (Submodule.topEquiv ..)

open OAI.NumberTheory.Transcendence.Arith

lemma deg_exact {A : Type} [AddCommGroup A] [Module K A] [FiniteDimensional K A]
    [FiniteDimensional K F] (hm : m.Good)
    (i : A →ₗ[K] E) (f : E →ₗ[K] F)
    (hi : Function.Injective i) (hf : Function.Surjective f) (h : Function.Exact i f) :
    m.deg = (m.comp i).deg + (m.quotient f hf).deg := by
  obtain ⟨b, hb⟩ := Gauge.exists_compatibleDet hi hf h (finBasis K A) (finBasis K F)
  rw [hm.deg_eq b, AdelicMetric.deg, AdelicMetric.deg, ← neg_add, ← integral_add
    ((hm.comp i hi).integrable_det _) ((hm.quotient f hf).integrable_det _)]
  congr 1
  apply integral_congr_ae
  filter_upwards [hm.ae_nd] with v hv
  exact hv.log_det_exact (G.nonarch v) hi hf hb

lemma deg_ker_quotient [FiniteDimensional K F] (hm : m.Good)
    (f : E →ₗ[K] F) (hf : Function.Surjective f) :
    m.deg = (m.sub (LinearMap.ker f)).deg + (m.quotient f hf).deg :=
  hm.deg_exact _ _ (LinearMap.ker f).injective_subtype hf (fun x => by simp)

end AdelicMetric.Good
end OAI.NumberTheory.Vojta.Geometry
end
end
end

section
-- module Solutions.OAIQ843VT.Vojta_Geometry_Foliation_MultilinearTarget
attribute [-instance] _root_.AlgebraicGeometry.AffineSpace.instSmoothOverSchemeInferInstanceOverClass_solutions _root_.AlgebraicGeometry.IsSchemeTheoreticallyDominant.instToImage_solutions _root_.AlgebraicGeometry.Scheme.IdealSheafData.instIsReducedSubschemeVanishingIdeal_solutions _root_.AlgebraicGeometry.flat_fromSpecStalk _root_.DualNumber.localRing _root_.OAI.NumberTheory.ABC.Decoder.instFintypeAmbient _root_.OAI.NumberTheory.ABC.Decoder.instFintypeAperture _root_.OAI.NumberTheory.Transcendence.Arith.FinPlace.instFintypeAbove _root_.OAI.NumberTheory.Transcendence.Arith.Place.instFintypeAbove _root_.OAI.NumberTheory.Transcendence.Arith.instCharZeroClosureAt _root_.OAI.NumberTheory.Transcendence.Arith.instFintypePPlace _root_.OAI.NumberTheory.Transcendence.CDGA.instModuleDeg0CarrierECx _root_.OAI.NumberTheory.Transcendence.Cube.instDecidableEq _root_.OAI.NumberTheory.Transcendence.Deep.instPreservesLimitsOfShapeArrowLeftFunc_solutions _root_.OAI.NumberTheory.Transcendence.Deep.instPreservesLimitsOfShapeArrowRightFunc_solutions _root_.OAI.NumberTheory.Transcendence.GA.Piece.instCommRingDeg0 _root_.OAI.NumberTheory.Transcendence.GA.Piece.instMulDeg0 _root_.OAI.NumberTheory.Transcendence.GA.Piece.instNatCastDeg0 _root_.OAI.NumberTheory.Transcendence.GA.Piece.instOneDeg0 _root_.OAI.NumberTheory.Transcendence.GA.instModuleDeg0Piece _root_.OAI.NumberTheory.Transcendence.PLRingSh.instCommMonoidStalk _root_.OAI.NumberTheory.Transcendence.PrelogSh.instCommMonoidOver _root_.OAI.NumberTheory.Transcendence.Tensor.Diagonal.instFiniteSigned _root_.OAI.NumberTheory.Vojta.Geometry.Arc.HeightFiltration.Test.instFintypeMons
attribute [-simp] _root_.AlgebraicGeometry.Scheme.IdealSheafData.comap_mul _root_.AlgebraicGeometry.Scheme.IdealSheafData.comap_pow _root_.AlgebraicGeometry.Scheme.IdealSheafData.comap_prod _root_.DualNumber.fst_self_algebraMap _root_.DualNumber.snd_self_algebraMap _root_.Finsupp.degree_sumElim _root_.MvPolynomial.coeff_monomial_apply _root_.MvPolynomial.coeff_zero_apply _root_.OAI.NumberTheory.Transcendence.Cx.Semi.len_mk
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

/-!
# The multilinear slope inequality with arbitrary target

Reduces to the scalar case by taking determinants.
-/

namespace OAI.NumberTheory.Vojta.Geometry
open _root_.MeasureTheory Module

variable {K : Type} [Field K] [CharZero K] {V : Type} [MeasurableSpace V]
  {G : GloballyValuedField K V} {ι : Type} [Fintype ι]
  {E : ι → Type} [∀ i, AddCommGroup (E i)] [∀ i, Module K (E i)]
  [∀ i, FiniteDimensional K (E i)]
  {F : Type} [AddCommGroup F] [Module K F] [FiniteDimensional K F]


lemma SlopeInequality.spanning
    (hs : SlopeInequality)
    {m : ∀ i, AdelicMetric G (E i)} (hm : ∀ i, (m i).Good)
    {r : ι → ℝ} (hr : ∀ i, (m i).MinGE (r i))
    {n : AdelicMetric G F} (hn : n.Good)
    (t : MultilinearMap K E F) (ht : Submodule.span K (Set.range t) = ⊤)
    (c : V → ℝ) (hc : Integrable c G.μ)
    (hc' : ∀ᵐ v ∂G.μ, ∀ x, n v (t x) ≤ Real.exp (c v) * ∏ i, m i v (x i)) :
    finrank K F * ((∑ i, r i) - ∫ v, c v ∂G.μ) ≤ n.deg := by
  let b := finBasis K F
  let d := finrank K F
  let t' := b.det.toMultilinearMap.compMultilinearMap (N := fun _ ↦ E) (fun _ ↦ t)
  have t'ne : t' ≠ 0 := by
    obtain ⟨y, hy, hy'⟩ := Foliation.exists_on_generators b.det.toMultilinearMap
      (fun _ ↦ Set.range t) b (by simp [ht])
      (by change b.det b ≠ 0; rw [b.det_self]; exact one_ne_zero)
    choose x hx using hy
    rw [← funext hx] at hy'
    intro e
    exact hy' (show t' (fun i ↦ x i.1 i.2) = 0 from by rw [e]; rfl)

  have bound : ∀ᵐ v ∂G.μ, ∀ x, G.abs v (t' x) ≤
      Real.exp (d * c v - Real.log ((n v).det b)) * ∏ i, m i.2 v (x i) := by
    filter_upwards [hc', hn.ae_det_pos b] with v hv pos
    intro x
    rw [Real.exp_sub, Real.exp_log pos, div_mul_eq_mul_div, le_div_iff₀ pos]
    let y j i := x ⟨j, i⟩
    change G.abs v (b.det (t ∘ y)) * _ ≤ _
    rw [← UltrametricSeminorm.det_eq]
    calc
      _ ≤ ∏ j, n v (t (y j)) := UltrametricSeminorm.det_le_prod _ _
      _ ≤ ∏ j, Real.exp (c v) * ∏ i, m i v (y j i) :=
        Finset.prod_le_prod (fun j _ ↦ (n v).nonneg _) (fun j _ ↦ hv _)
      _ = _ := by
        rw [Finset.prod_mul_distrib, Fintype.prod_sigma]
        simp [d, y, Real.exp_nat_mul]
  have h := hs (E := fun i : (Σ _ : Fin d, ι) ↦ E i.2)
    (fun i ↦ m i.2) (fun i ↦ hm _) _ (fun i ↦ hr _) t' t'ne _
    ((hc.const_mul _).sub (hn.integrable_det b)) bound
  simp only [Pi.sub_apply] at h
  rw [Fintype.sum_sigma, integral_sub (hc.const_mul _) (hn.integrable_det b), integral_const_mul]
    at h
  simp [d] at h
  rw [hn.deg_eq b]
  linarith

lemma SlopeInequality.target
    (hs : SlopeInequality)
    {m : ∀ i, AdelicMetric G (E i)} (hm : ∀ i, (m i).Good)
    {r : ι → ℝ} (hr : ∀ i, (m i).MinGE (r i))
    {n : AdelicMetric G F} (hn : n.Good)
    {s : ℝ} (hs' : n.MaxLE s)
    (t : MultilinearMap K E F) (ht : t ≠ 0)
    (c : V → ℝ) (hc : Integrable c G.μ)
    (hc' : ∀ᵐ v ∂G.μ, ∀ x, n v (t x) ≤ Real.exp (c v) * ∏ i, m i v (x i)) :
    (∑ i, r i) - (∫ v, c v ∂G.μ) ≤ s := by
  let S := Submodule.span K (Set.range t)
  let t' := t.codRestrict S (fun x ↦ Submodule.subset_span ⟨x, rfl⟩)
  have span : Submodule.span K (Set.range t') = ⊤ := by
    apply Submodule.map_injective_of_injective S.subtype_injective
    rw [Submodule.map_span, ← Set.range_comp, Submodule.map_top, Submodule.range_subtype]
    rfl
  have h := hs.spanning hm hr (hn.sub S) t' span c hc hc'
  have hS : 0 < finrank K S := by
    rw [Nat.pos_iff_ne_zero, Ne, Submodule.finrank_eq_zero]
    intro bad
    apply ht
    ext x
    exact Submodule.mem_bot K |>.mp (bad ▸ (t' x).property)
  exact le_of_mul_le_mul_left (a := (finrank K S : ℝ)) (h.trans ((hs' S).trans_eq (mul_comm ..)))
    (by exact_mod_cast hS)

end OAI.NumberTheory.Vojta.Geometry
end

section
-- module Solutions.OAIQ843VT.Vojta_Geometry_Slope_PositivePart
attribute [-instance] _root_.AlgebraicGeometry.AffineSpace.instSmoothOverSchemeInferInstanceOverClass_solutions _root_.AlgebraicGeometry.IsSchemeTheoreticallyDominant.instToImage_solutions _root_.AlgebraicGeometry.Scheme.IdealSheafData.instIsReducedSubschemeVanishingIdeal_solutions _root_.AlgebraicGeometry.flat_fromSpecStalk _root_.DualNumber.localRing _root_.OAI.NumberTheory.Transcendence.Arith.instCharZeroClosureAt _root_.OAI.NumberTheory.Transcendence.CDGA.instModuleDeg0CarrierECx _root_.OAI.NumberTheory.Transcendence.Deep.instPreservesLimitsOfShapeArrowLeftFunc_solutions _root_.OAI.NumberTheory.Transcendence.Deep.instPreservesLimitsOfShapeArrowRightFunc_solutions _root_.OAI.NumberTheory.Transcendence.GA.Piece.instCommRingDeg0 _root_.OAI.NumberTheory.Transcendence.GA.Piece.instMulDeg0 _root_.OAI.NumberTheory.Transcendence.GA.Piece.instNatCastDeg0 _root_.OAI.NumberTheory.Transcendence.GA.Piece.instOneDeg0 _root_.OAI.NumberTheory.Transcendence.GA.Piece.instPowDeg0Nat _root_.OAI.NumberTheory.Transcendence.GA.instModuleDeg0Piece _root_.OAI.NumberTheory.Transcendence.PrelogSh.instPowOverNat
attribute [-simp] _root_.AlgebraicGeometry.Scheme.IdealSheafData.comap_mul _root_.AlgebraicGeometry.Scheme.IdealSheafData.comap_pow _root_.AlgebraicGeometry.Scheme.IdealSheafData.comap_prod _root_.DualNumber.fst_self_algebraMap _root_.DualNumber.snd_self_algebraMap _root_.Finsupp.degree_sumElim _root_.MvPolynomial.coeff_monomial_apply _root_.MvPolynomial.coeff_zero_apply _root_.OAI.NumberTheory.Transcendence.Cx.Semi.len_mk
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

/-!
# The positive part

Constructs the Harder–Narasimhan cut at zero of a space with an adelic metric.
-/

section

noncomputable section

open Module MeasureTheory

namespace OAI.NumberTheory.Vojta.Geometry

variable {K : Type} [Field K] {E : Type} [AddCommGroup E] [Module K E]
variable {F : Type} [AddCommGroup F] [Module K F]
variable {ι κ : Type} {v : AbsoluteValue K ℝ}

variable {V : Type} [MeasurableSpace V] {G : GloballyValuedField K V}


namespace AdelicMetric.Good

variable {m : AdelicMetric G E} [FiniteDimensional K E]

lemma deg_sub_sub (hm : m.Good) (S : Submodule K E) (T : Submodule K S) :
    ((m.sub S).sub T).deg = (m.sub (T.map S.subtype)).deg :=
  ((hm.sub S).sub T).deg_eq_of_equiv (hm.sub _)
    (T.equivMapOfInjective S.subtype S.injective_subtype)
    (Filter.Eventually.of_forall fun _ _ => rfl)

lemma deg_quotient_sub [FiniteDimensional K F] (hm : m.Good)
    (f : E →ₗ[K] F) (hf : Function.Surjective f) (T : Submodule K F) :
    (m.sub (T.comap f)).deg =
      (m.sub (LinearMap.ker f)).deg + ((m.quotient f hf).sub T).deg := by
  let S := T.comap f
  have hi : LinearMap.ker f ≤ S := fun x hx => show f x ∈ T by simp [LinearMap.mem_ker.mp hx]
  let g : S →ₗ[K] T := f.restrict (fun _ hx => hx)
  have hg : Function.Surjective g := by
    rintro ⟨y, hy⟩
    obtain ⟨x, rfl⟩ := hf y
    exact ⟨⟨x, hy⟩, rfl⟩
  have hex : Function.Exact (Submodule.inclusion hi) g := by
    intro x
    constructor
    · intro h
      exact ⟨⟨x.1, show f x.1 = 0 from congrArg Subtype.val h⟩, rfl⟩
    · rintro ⟨y, rfl⟩
      exact Subtype.ext y.2
  have hq : (m.sub S).quotient g hg = (m.quotient f hf).sub T := by
    funext v
    apply UltrametricSeminorm.ext
    intro y
    apply le_antisymm
    · rcases y with ⟨y, hy⟩
      apply (m v).le_quotient (G.nonarch v) f hf (y := y)
      rintro x rfl
      exact (m.sub S v).quotient_le (G.nonarch v) g hg ⟨x, hy⟩
    · apply (m.sub S v).le_quotient
      rintro x rfl
      exact (m v).quotient_le (G.nonarch v) f hf x
  change (m.sub S).deg = _
  rw [(hm.sub S).deg_exact (Submodule.inclusion hi) g (Submodule.inclusion_injective _) hg hex,
    hq]
  rfl

lemma supermodular (hm : m.Good) (S T : Submodule K E) :
    (m.sub S).deg + (m.sub T).deg ≤ (m.sub (S ⊔ T)).deg + (m.sub (S ⊓ T)).deg := by
  let U := S.map T.mkQ
  let g : S →ₗ[K] U := T.mkQ.restrict (fun x hx => ⟨x, hx, rfl⟩)
  have hg : Function.Surjective g := by
    rintro ⟨_, x, hx, rfl⟩
    exact ⟨⟨x, hx⟩, rfl⟩
  let i : ↥(S ⊓ T) →ₗ[K] S := Submodule.inclusion inf_le_left
  have hex : Function.Exact i g := by
    intro x
    constructor
    · intro h
      have hx : T.mkQ x.1 = 0 := congrArg Subtype.val h
      have hT : x.1 ∈ T := by simpa using hx
      exact ⟨⟨x.1, x.2, hT⟩, rfl⟩
    · rintro ⟨y, rfl⟩
      exact Subtype.ext (show T.mkQ y.1 = 0 by simpa using y.2.2)
  have hd := hm.deg_quotient_sub T.mkQ T.mkQ_surjective U
  have hU : U.comap T.mkQ = S ⊔ T := by
    rw [show U = S.map T.mkQ from rfl, Submodule.comap_map_eq, T.ker_mkQ]
  -- rewrite value without dependent type trouble
  let d (V : Submodule K E) := (m.sub V).deg
  change d _ = d _ + _ at hd
  rw [hU, T.ker_mkQ] at hd
  have hi := (hm.sub S).deg_exact i g (Submodule.inclusion_injective _) hg hex
  change d S = d (S ⊓ T) + _ at hi
  have hle := ((hm.quotient T.mkQ T.mkQ_surjective).sub U).deg_le
    ((hm.sub S).quotient g hg) (Filter.Eventually.of_forall fun v y => by
      apply (m.sub S v).le_quotient
      rintro x rfl
      exact (m v).quotient_le (G.nonarch v) T.mkQ T.mkQ_surjective x)
  change d S + d T ≤ d (S ⊔ T) + d (S ⊓ T)
  linarith

private lemma lattice {L : Type} [Lattice L] [OrderBot L]
    (hw : WellFounded (fun a b : L => a < b)) (hw' : WellFounded (fun a b : L => b < a))
    (d : L → ℝ) (h : ∀ a b, d a + d b ≤ d (a ⊔ b) + d (a ⊓ b)) :
    ∃ a, (∀ b, d b ≤ d a) ∧ ∃ δ : ℝ, 0 < δ ∧ ∀ b < a, d b + δ ≤ d a := by
  obtain ⟨a, ha, hmax⟩ := hw'.has_min
    {x | ∃ δ : ℝ, 0 < δ ∧ ∀ y < x, d y + δ ≤ d x}
    ⟨⊥, 1, zero_lt_one, fun _ hy => False.elim (not_lt_of_ge bot_le hy)⟩
  refine ⟨a, fun b => ?_, ha⟩
  obtain ⟨δ, hδ, ha⟩ := ha
  have ha' (y) (hy : y ≤ a) : d y ≤ d a := by
    rcases hy.eq_or_lt with rfl|hy
    · exact le_rfl
    · linarith [ha y hy]
  by_contra! hb
  have hne : d a < d (a ⊔ b) := by
    linarith [ha' (a ⊓ b) inf_le_left, h a b]
  obtain ⟨c, hc, hmin⟩ := hw.has_min
    {x | a ≤ x ∧ d a < d x} ⟨a ⊔ b, le_sup_left, hne⟩
  obtain ⟨hac, hdc⟩ := hc
  have hac' : a < c := hac.lt_of_ne (fun he => hdc.ne (congrArg d he))
  apply hmax c _ hac'
  refine ⟨min δ (d c - d a), lt_min hδ (sub_pos.mpr hdc), fun y hy => ?_⟩
  rcases (show a ⊔ y ≤ c from sup_le hac hy.le).eq_or_lt with he|he
  · have hm : a ⊓ y < a := inf_le_left.lt_of_ne fun hm => by
      rw [← he, sup_eq_right.mpr (hm ▸ inf_le_right)] at hy
      exact (lt_irrefl y) hy
    have hs := h a y
    rw [he] at hs
    linarith [min_le_left δ (d c - d a), ha _ hm]
  · have : d (a ⊔ y) ≤ d a := le_of_not_gt fun h' => hmin _ ⟨le_sup_left, h'⟩ he
    linarith [min_le_right δ (d c - d a), ha' (a ⊓ y) inf_le_left, h a y]

/-- The positive-slope part. -/
lemma posPart_exists (hm : m.Good) :
    ∃ S : Submodule K E, (∀ U : Submodule K E, (m.sub U).deg ≤ (m.sub S).deg) ∧
      (∃ r : ℝ, 0 < r ∧ (m.sub S).MinGE r) ∧
      (m.quotient S.mkQ S.mkQ_surjective).MaxLE 0 := by
  have hw : WellFounded (fun a b : Submodule K E => a < b) :=
    Subrelation.wf (r := fun a b : Submodule K E => finrank K a < finrank K b)
      (fun {_ _} => Submodule.finrank_lt_finrank_of_lt)
      (measure (fun a : Submodule K E => finrank K a)).wf
  obtain ⟨S, hmax, δ, hδ, hlt⟩ :=
    lattice hw wellFounded_gt (fun S => (m.sub S).deg) hm.supermodular
  refine ⟨S, hmax, ⟨δ / ((finrank K S : ℝ) + 1), by positivity, fun T => ?_⟩, fun U => ?_⟩
  · rw [hm.deg_sub_sub S T]
    rcases (S.map_subtype_le T).eq_or_lt with he|he
    · have hn := LinearEquiv.finrank_eq (T.equivMapOfInjective S.subtype S.injective_subtype)
      rw [he] at hn
      have hd : (m.sub (T.map S.subtype)).deg = (m.sub S).deg :=
        congrArg (fun z => (m.sub z).deg) he
      rw [hd, hn, sub_self, mul_zero, sub_self]
    · refine le_trans ?_ (show δ ≤ _ by linarith [hlt _ he])
      rw [div_mul_eq_mul_div, div_le_iff₀ (by positivity)]
      apply mul_le_mul_of_nonneg_left _ hδ.le
      linarith [show (0 : ℝ) ≤ finrank K T by positivity]
  · have h := hm.deg_quotient_sub S.mkQ S.mkQ_surjective U
    have hd : (m.sub (LinearMap.ker S.mkQ)).deg = (m.sub S).deg :=
      congrArg (fun z => (m.sub z).deg) S.ker_mkQ
    rw [hd] at h
    rw [zero_mul]
    linarith [hmax (U.comap S.mkQ)]

end AdelicMetric.Good
end OAI.NumberTheory.Vojta.Geometry
end
end
end

section
-- module Solutions.OAIQ843VT.Vojta_Geometry_Foliation_SlopeTransfer
attribute [-instance] _root_.AlgebraicGeometry.AffineSpace.instSmoothOverSchemeInferInstanceOverClass_solutions _root_.AlgebraicGeometry.IsSchemeTheoreticallyDominant.instToImage_solutions _root_.AlgebraicGeometry.Scheme.IdealSheafData.instIsReducedSubschemeVanishingIdeal_solutions _root_.AlgebraicGeometry.flat_fromSpecStalk _root_.DualNumber.localRing _root_.OAI.NumberTheory.ABC.Decoder.instFintypeAmbient _root_.OAI.NumberTheory.ABC.Decoder.instFintypeAperture _root_.OAI.NumberTheory.ABC.Decoder.instNonemptyAmbient _root_.OAI.NumberTheory.Transcendence.Arith.FinPlace.instFintypeAbove _root_.OAI.NumberTheory.Transcendence.Arith.PPlace.instNonempty _root_.OAI.NumberTheory.Transcendence.Arith.Place.instFintypeAbove _root_.OAI.NumberTheory.Transcendence.Arith.instFintypePPlace _root_.OAI.NumberTheory.Transcendence.CDGA.instModuleDeg0CarrierECx _root_.OAI.NumberTheory.Transcendence.Cube.instDecidableEq _root_.OAI.NumberTheory.Transcendence.Deep.instPreservesLimitsOfShapeArrowLeftFunc_solutions _root_.OAI.NumberTheory.Transcendence.Deep.instPreservesLimitsOfShapeArrowRightFunc_solutions _root_.OAI.NumberTheory.Transcendence.Diff.instAlgebraDeg0Cdga _root_.OAI.NumberTheory.Transcendence.GA.Exterior.instAlgebraDeg0 _root_.OAI.NumberTheory.Transcendence.GA.Exterior.instIsScalarTowerDeg0Carrier _root_.OAI.NumberTheory.Transcendence.GA.Exterior.instIsScalarTowerDeg0Piece _root_.OAI.NumberTheory.Transcendence.GA.Piece.instCommRingDeg0 _root_.OAI.NumberTheory.Transcendence.GA.Piece.instMulDeg0 _root_.OAI.NumberTheory.Transcendence.GA.Piece.instNatCastDeg0 _root_.OAI.NumberTheory.Transcendence.GA.Piece.instOneDeg0 _root_.OAI.NumberTheory.Transcendence.GA.instAlgebraDeg0Carrier _root_.OAI.NumberTheory.Transcendence.GA.instModuleDeg0Piece _root_.OAI.NumberTheory.Transcendence.GA.instSMulDeg0Piece _root_.OAI.NumberTheory.Transcendence.PLRingSh.instCommMonoidStalk _root_.OAI.NumberTheory.Transcendence.PrelogSh.instCommMonoidOver _root_.OAI.NumberTheory.Transcendence.Tensor.Layout.instNonemptyLeg _root_.OAI.NumberTheory.Vojta.Geometry.Arc.HeightFiltration.Test.instFintypeMons
attribute [-simp] _root_.AlgebraicGeometry.Scheme.IdealSheafData.comap_mul _root_.AlgebraicGeometry.Scheme.IdealSheafData.comap_pow _root_.AlgebraicGeometry.Scheme.IdealSheafData.comap_prod _root_.DualNumber.fst_self_algebraMap _root_.DualNumber.snd_self_algebraMap _root_.Finsupp.degree_sumElim _root_.MvPolynomial.coeff_monomial_apply _root_.MvPolynomial.coeff_zero_apply _root_.OAI.NumberTheory.Transcendence.Cx.Semi.len_mk
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

/-!
# Slope transfer via algebraic foliations
-/

noncomputable section
open MeasureTheory Module Function

namespace OAI.NumberTheory.Vojta.Geometry

section

variable {K : Type} [Field K] [CharZero K] {V : Type} [MeasurableSpace V] {G : GloballyValuedField K V}
    {E : Type} [AddCommGroup E] [Module K E] [FiniteDimensional K E]

lemma SlopeInequality.unit (h : SlopeInequality) (m : AdelicMetric G E)
    (hm : m.Good) (hst : ∀ᵐ v ∂G.μ, (m v).Strict) (r : ℝ) (hr : m.MinGE r)
    (ι : Type) [Fintype ι] (t : MultilinearMap K (fun _ : ι ↦ E) K) (hne : ∃ x, t x ≠ 0)
    (c : V → ℝ) (hc : Integrable c G.μ)
    (hb : ∀ᵐ v ∂G.μ, ∀ x, (∀ i, m v (x i) ≤ 1) →
      G.abs v (t x) ≤ Real.exp (c v)) :
    (Fintype.card ι : ℝ)*r ≤ ∫ v, c v ∂G.μ := by
  rw [← nsmul_eq_mul, ← Finset.card_univ, ← Finset.sum_const]
  apply h (fun _ ↦ m) (fun _ ↦ hm) _ (fun _ ↦ hr) t (by rintro rfl; simp at hne) c hc
  filter_upwards [hst, hb] with v hv hb
  exact UltrametricSeminorm.multilinear_bound_scalar (fun _ ↦ hv) t _ (Real.exp_nonneg _) hb

end

namespace Foliation

variable {k K : Type} [Field k] [Field K] [Algebra k K]
    (P : Submodule K (Derivation k K K))


variable [CharZero K] [FiniteDimensional K (Derivation k K K)] {V : Type}
  [MeasurableSpace V] {G : GloballyValuedField K V} (h : SlopeInequality)
  (m : AdelicMetric G (Derivation k K K)) (hm : m.Good)
  (hv : ∀ᵐ v ∂G.μ, (m v).Strict ∧
    (∀ D, m v D ≤ 1 → ∀ x, G.abs v x ≤ 1 → G.abs v (D x) ≤ 1) ∧
    (∀ D E, m v D ≤ 1 → m v E ≤ 1 → m v ⁅D, E⁆ ≤ 1))

include h hm hv in
lemma algebraic_of_gap (r : ℝ) (hr : 0 < r) (hp : (m.sub P).MinGE r)
    (hn : (m.quotient P.mkQ P.mkQ_surjective).MaxLE 0) :
    Involutive P ∧ HasFirst P := by
  have hst : ∀ᵐ v ∂G.μ, (m.sub P v).Strict := by
    filter_upwards [hv] with v hv x hx
    exact hv.1 x.val (fun e ↦ hx (Subtype.ext e))
  have hb : br P = 0 := by
    by_contra hne
    suffices (∑ _i : Bool, r) - (∫ _v, (0 : ℝ) ∂G.μ) ≤ 0 by
      simp at this
      linarith
    apply h.target (fun _ ↦ hm.sub P) (fun _ ↦ hp) (hm.quotient _ _) hn
      (br P) hne (fun _ ↦ 0) (integrable_zero _ _ _)
    filter_upwards [hv, hst] with v hv hst

    apply UltrametricSeminorm.multilinear_bound (fun _ ↦ hst) _ (UltrametricSeminorm.zero _) (UltrametricSeminorm.smul _) (br P)
      _ (Real.exp_nonneg _)
    rw [Real.exp_zero]
    intro x hx
    exact ((m v).quotient_le (G.nonarch v) P.mkQ P.mkQ_surjective
      ⁅(x false).val, (x true).val⁆).trans (hv.2.2 _ _ (hx false) (hx true))
  have hi : Involutive P := by
    intro d e
    apply (P.ker_mkQ.le)
    rw [LinearMap.mem_ker]
    let x (b : Bool) := if b then e else d
    exact show br P x = 0 by rw [hb]; rfl
  refine ⟨hi, first P hi (m.sub P) ?_ r hr (h.unit _ (hm.sub P) hst r hp)⟩
  filter_upwards [hv] with v hv d
  exact hv.2.1 d.val


end Foliation

open Foliation

theorem foliationTransfer (h : SlopeInequality) : Transfer := by
  intro k K V _ _ _ _ _ _ G m hm hv hi
  obtain ⟨P, hp, ⟨r, hr, hr'⟩, hn⟩ := hm.posPart_exists
  obtain ⟨I, _, x, hx, hPx⟩ := (algebraic_of_gap P h m hm hv r hr hr' hn).2
  intro S
  rw [zero_mul, sub_nonneg]
  exact (hp S).trans (hi I x hx P hPx)

end OAI.NumberTheory.Vojta.Geometry
end
end

section
-- module Solutions.OAIQ843VT.Vojta_Geometry_LogDifferential_UnitCriterion
attribute [-instance] _root_.AlgebraicGeometry.AffineSpace.instSmoothOverSchemeInferInstanceOverClass_solutions _root_.AlgebraicGeometry.IsSchemeTheoreticallyDominant.instToImage_solutions _root_.AlgebraicGeometry.Scheme.IdealSheafData.instIsReducedSubschemeVanishingIdeal_solutions _root_.AlgebraicGeometry.flat_fromSpecStalk _root_.DualNumber.localRing _root_.OAI.NumberTheory.ABC.Decoder.instFintypeAmbient _root_.OAI.NumberTheory.ABC.Decoder.instFintypeAperture _root_.OAI.NumberTheory.Transcendence.Arith.FinPlace.instFintypeAbove _root_.OAI.NumberTheory.Transcendence.Arith.Place.instFintypeAbove _root_.OAI.NumberTheory.Transcendence.Arith.instFintypePPlace _root_.OAI.NumberTheory.Transcendence.CDGA.instModuleDeg0CarrierECx _root_.OAI.NumberTheory.Transcendence.Deep.instPreservesLimitsOfShapeArrowLeftFunc_solutions _root_.OAI.NumberTheory.Transcendence.Deep.instPreservesLimitsOfShapeArrowRightFunc_solutions _root_.OAI.NumberTheory.Transcendence.Diff.instAlgebraDeg0Cdga _root_.OAI.NumberTheory.Transcendence.GA.Exterior.instAlgebraDeg0 _root_.OAI.NumberTheory.Transcendence.GA.Piece.instCommRingDeg0 _root_.OAI.NumberTheory.Transcendence.GA.Piece.instIntCastDeg0 _root_.OAI.NumberTheory.Transcendence.GA.Piece.instMulDeg0 _root_.OAI.NumberTheory.Transcendence.GA.Piece.instNatCastDeg0 _root_.OAI.NumberTheory.Transcendence.GA.Piece.instOneDeg0 _root_.OAI.NumberTheory.Transcendence.GA.Piece.instPowDeg0Nat _root_.OAI.NumberTheory.Transcendence.GA.instAlgebraDeg0Carrier _root_.OAI.NumberTheory.Transcendence.GA.instModuleDeg0Piece _root_.OAI.NumberTheory.Transcendence.GA.instSMulDeg0Piece _root_.OAI.NumberTheory.Transcendence.PLRingSh.instCommMonoidStalk _root_.OAI.NumberTheory.Transcendence.PrelogSh.instCommMonoidOver _root_.OAI.NumberTheory.Transcendence.PrelogSh.instPowOverNat _root_.OAI.NumberTheory.Transcendence.Schanuel.TensorPrice.Menu.instFintypeSubtypeObjMem _root_.OAI.NumberTheory.Vojta.Geometry.Arc.HeightFiltration.Test.instFintypeMons
attribute [-simp] _root_.AlgebraicGeometry.Scheme.IdealSheafData.comap_mul _root_.AlgebraicGeometry.Scheme.IdealSheafData.comap_pow _root_.AlgebraicGeometry.Scheme.IdealSheafData.comap_prod _root_.DualNumber.fst_self_algebraMap _root_.DualNumber.snd_self_algebraMap _root_.Finsupp.degree_sumElim _root_.MvPolynomial.coeff_monomial_apply _root_.MvPolynomial.coeff_zero_apply _root_.OAI.NumberTheory.Transcendence.Cx.Semi.len_mk
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

/-!
# The unit test

Consequence of the valuative residues principle: dlog of a nonzero non-unit
is not spanned integrally by dlogs of units. We choose an additive map on the
value group detecting this non-unit, by divisibility (the residue field has
characteristic zero).
-/

section

namespace OAI.NumberTheory.Vojta.Geometry

namespace Dlog

variable {K κ : Type} [Field K] [Field κ] {O : ValuationSubring K}

lemma val_eq_one_iff (x : K) (hx : x ≠ 0) :
    O.valuation x = 1 ↔ x ∈ O ∧ x⁻¹ ∈ O := by
  rw [← O.valuation_le_one_iff, ← O.valuation_le_one_iff, map_inv₀]
  have h : 0 < O.valuation x := pos_iff_ne_zero.mpr ((map_ne_zero _).mpr hx)
  rw [inv_le_one₀ h, le_antisymm_iff.symm]

private lemma factor {A B : Type} [AddCommGroup A] [AddCommGroup B]
    [CharZero κ] (f : A →+ B) (g : A →+ κ) (h : ∀ a, f a = 0 → g a = 0) :
    ∃ e : B →+ κ, ∀ a, e (f a) = g a := by
  let p := f.toIntLinearMap
  let q := p.ker.liftQ g.toIntLinearMap (fun a ha => h a ha)
  have : Module.Injective ℤ κ := (Module.Baer.of_divisible κ).injective
  obtain ⟨e, he⟩ := Module.Injective.out
    (p.range.subtype ∘ₗ p.quotKerEquivRange.toLinearMap)
    (p.range.subtype_injective.comp p.quotKerEquivRange.injective) q
  refine ⟨e.toAddMonoidHom, fun a => ?_⟩
  exact he (p.ker.mkQ a)

open Additive in
lemma order_extend {A : Type} [AddCommGroup A] [CharZero κ]
    (f : A →+ Additive Kˣ) (g : A →+ κ)
    (h : ∀ a, O.valuation ((toMul (f a) : Kˣ) : K) = 1 → g a = 0) :
    ∃ ord, OrderMap O ord ∧ ∀ a, ord ↑(toMul (f a)) = g a := by
  classical
  let v := MonoidHom.toAdditive (Units.map O.valuation.toMonoidWithZeroHom.toMonoidHom)
  obtain ⟨e, he⟩ := factor (v.comp f) g (by
    intro a ha
    exact h a (congrArg (fun x => ((toMul x : O.ValueGroupˣ) : O.ValueGroup)) ha))
  let ord (x : K) := if hx : x = 0 then (0 : κ) else e (v (ofMul (Units.mk0 x hx)))
  refine ⟨ord, ⟨?_, ?_⟩, ?_⟩
  · intro x hx hx'
    unfold ord
    split
    · rfl
    · rename_i hx0
      have h0 : v (ofMul (Units.mk0 x hx0)) = 0 :=
        toMul.injective <| Units.ext <| (val_eq_one_iff x hx0).mpr ⟨hx, hx'⟩
      rw [h0, map_zero]
  · intro x y hx hy
    unfold ord
    rw [dite_eq_right (mul_ne_zero hx hy), dite_eq_right hx, dite_eq_right hy,
      Units.mk0_mul, ofMul_mul, map_add, map_add]
  · intro a
    unfold ord
    rw [dite_eq_right (Units.ne_zero _), Units.mk0_val]
    exact he a

open Additive in
lemma exists_order_one (κ : Type) [Field κ] [CharZero κ] (x : K)
    (hn : ¬ (x ∈ O ∧ x⁻¹ ∈ O)) :
    ∃ ord : K → κ, OrderMap O ord ∧ ord x = 1 := by
  have hx : x ≠ 0 := by
    intro h
    rw [h, inv_zero] at hn
    exact hn ⟨O.zero_mem, O.zero_mem⟩
  let u := Units.mk0 x hx
  let f : ℤ →+ Additive Kˣ :=
    { toFun := fun n => ofMul (u ^ n)
      map_zero' := by simp
      map_add' := by simp [zpow_add] }
  have hpos : 0 < O.valuation x := pos_iff_ne_zero.mpr ((map_ne_zero _).mpr hx)
  have hinj : Function.Injective (fun n : ℤ => O.valuation x ^ n) := by
    rcases lt_or_gt_of_ne (mt ((val_eq_one_iff x hx).mp) hn) with h|h
    · exact (zpow_right_strictAnti₀ hpos h).injective
    · exact (zpow_right_strictMono₀ h).injective
  obtain ⟨ord, hm, ho⟩ := order_extend (O := O) f (Int.castAddHom κ) (by
    intro n hn
    change O.valuation ↑(u ^ n) = 1 at hn
    rw [Units.val_zpow_eq_zpow_val, map_zpow₀] at hn
    have he : n = 0 := hinj (hn.trans (zpow_zero _).symm)
    rw [he, map_zero])
  refine ⟨ord, hm, ?_⟩
  have : ord ↑(u ^ (1 : ℤ)) = (1 : ℤ) := ho 1
  rwa [zpow_one, Int.cast_one] at this

lemma residue_char_zero (k : Type) [Field k] [CharZero k] [Algebra k K]
    (hk : ∀ x, algebraMap k K x ∈ O) (red : O →+* κ) : CharZero κ := by
  let f := red.comp ((algebraMap k K).codRestrict O hk)
  constructor
  intro a b h
  exact Nat.cast_injective (R := k) (f.injective (by rwa [map_natCast, map_natCast]))

end Dlog

lemma DlogIsometry.unit (h : DlogIsometry) (k : Type) {K : Type}
    [Field k] [CharZero k] [Field K] [Algebra k K]
    (O : ValuationSubring K) (hk : ∀ x, algebraMap k K x ∈ O) (x : K)
    (hx : dlog k x ∈ Submodule.span O (dlog k '' {y : K | y ∈ O ∧ y⁻¹ ∈ O})) :
    x ∈ O ∧ x⁻¹ ∈ O := by
  by_contra hn
  let red := IsLocalRing.residue O
  have := Dlog.residue_char_zero k hk red
  obtain ⟨ord, hm, ho⟩ := Dlog.exists_order_one (IsLocalRing.ResidueField O) x hn
  obtain ⟨t, ht, c, hc⟩ := (Submodule.mem_span_image_iff_exists_fun O).mp hx
  have he := h.residue k O hk red ord hm.vanishes hm.mul
    (ι := Option t) Finset.univ (Option.elim · (-1) c) (Option.elim · x Subtype.val) (by
      simp only [Fintype.sum_option, Option.elim_none, Option.elim_some, neg_smul, one_smul,
        hc, neg_add_cancel])
  have hz (i : t) : ord i = 0 :=
    hm.vanishes _ (ht i.property).1 (ht i.property).2
  simp [Fintype.sum_option, hz, ho] at he

end OAI.NumberTheory.Vojta.Geometry
end
end

section
-- module Solutions.OAIQ843VT.Vojta_Geometry_Slope_JacobianEnvelope
attribute [-instance] _root_.AlgebraicGeometry.AffineSpace.instSmoothOverSchemeInferInstanceOverClass_solutions _root_.AlgebraicGeometry.IsSchemeTheoreticallyDominant.instToImage_solutions _root_.AlgebraicGeometry.Scheme.IdealSheafData.instIsReducedSubschemeVanishingIdeal_solutions _root_.AlgebraicGeometry.flat_fromSpecStalk _root_.DualNumber.localRing _root_.OAI.NumberTheory.ABC.Decoder.instFintypeAmbient _root_.OAI.NumberTheory.ABC.Decoder.instFintypeAperture _root_.OAI.NumberTheory.ABC.Decoder.instNonemptyAmbient _root_.OAI.NumberTheory.Transcendence.Arith.FinPlace.instFintypeAbove _root_.OAI.NumberTheory.Transcendence.Arith.PPlace.instNonempty _root_.OAI.NumberTheory.Transcendence.Arith.Place.instFintypeAbove _root_.OAI.NumberTheory.Transcendence.Arith.instCharZeroClosureAt _root_.OAI.NumberTheory.Transcendence.Arith.instFiniteSubtypePlaceEqOptionPrimesBase _root_.OAI.NumberTheory.Transcendence.Arith.instFintypePPlace _root_.OAI.NumberTheory.Transcendence.CDGA.instModuleDeg0CarrierECx _root_.OAI.NumberTheory.Transcendence.Cube.instDecidableEq _root_.OAI.NumberTheory.Transcendence.Deep.instPreservesLimitsOfShapeArrowLeftFunc_solutions _root_.OAI.NumberTheory.Transcendence.Deep.instPreservesLimitsOfShapeArrowRightFunc_solutions _root_.OAI.NumberTheory.Transcendence.Diff.instAlgebraDeg0Cdga _root_.OAI.NumberTheory.Transcendence.GA.Exterior.instAlgebraDeg0 _root_.OAI.NumberTheory.Transcendence.GA.Exterior.instIsScalarTowerDeg0Carrier _root_.OAI.NumberTheory.Transcendence.GA.Exterior.instIsScalarTowerDeg0Piece _root_.OAI.NumberTheory.Transcendence.GA.Piece.instCommRingDeg0 _root_.OAI.NumberTheory.Transcendence.GA.Piece.instMulDeg0 _root_.OAI.NumberTheory.Transcendence.GA.Piece.instNatCastDeg0 _root_.OAI.NumberTheory.Transcendence.GA.Piece.instOneDeg0 _root_.OAI.NumberTheory.Transcendence.GA.instAlgebraDeg0Carrier _root_.OAI.NumberTheory.Transcendence.GA.instModuleDeg0Piece _root_.OAI.NumberTheory.Transcendence.GA.instSMulDeg0Piece _root_.OAI.NumberTheory.Transcendence.PLRingSh.instCommMonoidStalk _root_.OAI.NumberTheory.Transcendence.PrelogSh.instCommMonoidOver _root_.OAI.NumberTheory.Transcendence.Schanuel.TensorPrice.Menu.instFintypeSubtypeObjMem _root_.OAI.NumberTheory.Transcendence.Tensor.Diagonal.instFiniteSigned _root_.OAI.NumberTheory.Transcendence.Tensor.Layout.instNonemptyLeg _root_.OAI.NumberTheory.Vojta.Geometry.Arc.HeightFiltration.Test.instFintypeMons
attribute [-simp] _root_.AlgebraicGeometry.Scheme.IdealSheafData.comap_mul _root_.AlgebraicGeometry.Scheme.IdealSheafData.comap_pow _root_.AlgebraicGeometry.Scheme.IdealSheafData.comap_prod _root_.DualNumber.fst_self_algebraMap _root_.DualNumber.snd_self_algebraMap _root_.Finsupp.degree_sumElim _root_.MvPolynomial.coeff_monomial_apply _root_.MvPolynomial.coeff_zero_apply _root_.OAI.NumberTheory.Transcendence.Cx.Semi.len_mk
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

/-!
# Determinant bounds via the LogJac upper envelope

The LogJac hypothesis controls Jacobian integrals with arbitrary local choices
among finitely many dlog-coordinate charts. We need a common upper envelope to
work with *all* dlog coordinates at once. Countability and monotone convergence
suffice (`LogJac.envelope_raw`).

To control tangent slopes we test against all dlogs at places with zero
step, and against dlogs of *units* at places with positive step.
`LogJac.detBound` proves that this choice works on all cotangent subspaces
spanned by exact differentials. The dlog isometry immediately lets us bound
determinants by exp(g + τ) where g is the envelope. The improvement to
exp(g) comes from the step condition and valuative residues; see `sharpen`
and `unit_of_lat_mem` below.
-/

section
noncomputable section

open Module MeasureTheory

namespace OAI.NumberTheory.Vojta.Geometry.GloballyValuedField

variable {V : Type} [MeasurableSpace V]

/-- Monotone convergence variant. -/
lemma upper_envelope {ι : Type} [Countable ι] {μ : Measure V} {f : ι → V → ℝ}
    (hf : ∀ i, Integrable (f i) μ)
    (h : ∀ (s : Finset ι), ∀ hs : s.Nonempty, ∫ v, s.sup' hs f v ∂μ ≤ 0) :
    ∃ g : V → ℝ, Integrable g μ ∧ (∫ v, g v ∂μ) ≤ 0 ∧ ∀ᵐ v ∂μ, ∀ i, f i v ≤ g v := by
  classical
  cases isEmpty_or_nonempty ι
  · exact ⟨0, integrable_zero _ _ _, by simp, by simp⟩
  let a := Classical.ofNonempty (α := ι)
  let B := - ∫ v, f a v ∂μ
  have hB : 0 ≤ B := neg_nonneg.mpr <| by simpa using h {a} (by simp)
  let d (s : Finset ι) : V → ℝ := (insert a s).sup' (by simp) f - f a
  let e (s : Finset ι) v := ENNReal.ofReal (d s v)
  let u v := ⨆ s, e s v
  have hi (s : Finset ι) (hs : s.Nonempty) : Integrable (s.sup' hs f) μ :=
    Finset.sup'_induction hs f (p := fun g => Integrable g μ)
      (fun _ h₁ _ h₂ => h₁.sup h₂) (fun i _ => hf i)
  have hd s : Integrable (d s) μ := (hi _ _).sub (hf a)
  have he s : AEMeasurable (e s) μ := (hd s).aemeasurable.ennreal_ofReal
  have hm : Monotone e := by
    intro s t hst v
    apply ENNReal.ofReal_le_ofReal
    exact (sub_le_sub_right
      (Finset.sup'_mono f (Finset.insert_subset_insert a hst) (by simp)) (f a) v)
  have hub : (∫⁻ v, u v ∂μ) ≤ ENNReal.ofReal B := by
    dsimp [u]
    rw [lintegral_iSup_directed he hm.directed_le]
    refine iSup_le fun s => ?_
    have nn : 0 ≤ d s := sub_nonneg.mpr (Finset.le_sup' f (Finset.mem_insert_self ..))
    rw [← ofReal_integral_eq_lintegral_ofReal (hd s) (Filter.Eventually.of_forall nn)]
    apply ENNReal.ofReal_le_ofReal
    rw [integral_sub' (hi _ _) (hf a)]
    simpa only [B, zero_sub] using sub_le_sub_right (h (insert a s) (by simp)) (∫ v, f a v ∂μ)
  have fin := (hub.trans_lt ENNReal.ofReal_lt_top).ne
  have hu := AEMeasurable.iSup he
  have real := integrable_toReal_of_lintegral_ne_top hu fin
  refine ⟨fun v => (u v).toReal + f a v, real.add (hf a), ?_, ?_⟩
  · rw [integral_add real (hf a), integral_toReal hu (ae_lt_top' hu fin)]
    simpa [B] using add_le_add_left (ENNReal.toReal_le_of_le_ofReal hB hub) (∫ v, f a v ∂μ)
  filter_upwards [ae_lt_top' hu fin] with v hv i
  rw [← sub_le_iff_le_add]
  refine (ENNReal.ofReal_le_iff_le_toReal hv.ne).mp ?_
  refine le_trans ?_ (le_iSup _ ({i} : Finset ι))
  exact ENNReal.ofReal_le_ofReal
    (sub_le_sub_right (Finset.le_sup' f (by simp : i ∈ insert a ({i} : Finset ι)) v) _)

variable {K ι : Type} [Field K] [Fintype ι]
  {G : GloballyValuedField K V} {τ : V → ℝ}

lemma Steps.cost (h : G.Steps τ) :
    ∀ᵐ v ∂G.μ, ∀ x : K, x ≠ 0 → G.abs v x ≠ 1 → τ v ≤ |Real.log (G.abs v x)| := by
  filter_upwards [h.discrete] with v hv x hx h1
  rcases hv x with hx₁ | hx₁
  · have hi := hv x⁻¹
    rw [map_inv₀, Real.log_inv] at hi
    rcases hi with hi | hi
    · exact (h1 (by
        rw [← Real.exp_log ((G.abs v).pos hx),
          le_antisymm hx₁ (neg_nonpos.mp hi), Real.exp_zero])).elim
    exact hi.trans (neg_le_abs _)
  exact hx₁.trans (le_abs_self _)

/-- Integrability requires excluding identically zero coordinates. -/
lemma Steps.integrable_charge (h : G.Steps τ) (y : ι → K) (hy : ∀ i, y i ≠ 0) :
    Integrable (fun v => if ∀ i, G.abs v (y i) = 1 then 0 else τ v) G.μ := by
  let s v := ∑ i, |Real.log (G.abs v (y i))|
  have hs : Integrable s G.μ := integrable_finsetSum _ fun _ _ => (G.integrable _).abs
  have hm : Integrable (fun v => min (s v) (τ v)) G.μ := by
    refine hs.mono' ((hs.aemeasurable.min h.meas).aestronglyMeasurable) ?_
    filter_upwards [h.nonneg] with v hv
    rw [Real.norm_of_nonneg (le_min (Finset.sum_nonneg fun _ _ => abs_nonneg _) hv)]
    exact min_le_left ..
  apply hm.congr
  filter_upwards [h.nonneg, h.cost] with v hv hc
  split
  · rename_i h1; simp [s, h1, hv]
  · rename_i h1
    obtain ⟨i, hi⟩ := not_forall.mp h1
    exact min_eq_right ((hc _ (hy _) hi).trans
      (Finset.single_le_sum (f := fun j => |Real.log (G.abs v (y j))|)
        (fun _ _ => abs_nonneg _) (Finset.mem_univ i)))

variable {k : Type} [Field k] [Algebra k K] [DecidableEq ι]

lemma LogJac.envelope_raw [Countable K] (hj : G.LogJac k τ) (hs : G.Steps τ)
    (E : IntermediateField k K) (x : ι → E)
    (hx : AlgebraicIndependent k x)
    (hgen : IntermediateField.adjoin k (Set.range x) = ⊤)
    (b : Basis ι E Ω[E⁄k]) :
    ∃ g : V → ℝ, Integrable g G.μ ∧ (∫ v, g v ∂G.μ) ≤ 0 ∧
      ∀ᵐ v ∂G.μ, ∀ y : ι → E,
        G.abs v (b.det (fun i => dlog k (y i)) : K) ≤
          Real.exp (g v + if ∀ i, G.abs v (y i : K) = 1 then 0 else τ v) := by
  let Good (y : ι → E) := b.det (fun i => dlog k (y i)) ≠ 0
  have nz (y : Subtype Good) (i : ι) : y.val i ≠ 0 := by
    intro h
    exact y.2 (b.det.map_coord_zero i (by simp [h]))
  let f (y : Subtype Good) := G.logJacAt τ b y.val
  have hf y : Integrable (f y) G.μ :=
    (G.integrable _).sub (hs.integrable_charge _ (fun i => by exact_mod_cast nz y i))

  have hs' (s : Finset (Subtype Good)) (h : s.Nonempty) :
      ∫ v, s.sup' h f v ∂G.μ ≤ 0 := by
    have : Nonempty s := h.coe_sort
    have ineq := hj E ι x hx hgen b s
      (fun y => y.val.val) (fun y => nz y.val) (fun y => y.val.property)
    have eq (v : V) : s.sup' h f v = ⨆ y : s, f y.val v := by
      rw [Finset.sup'_apply]
      apply le_antisymm
      · exact Finset.sup'_le _ _ (fun y hy =>
          le_ciSup (f := fun y : s => f y.val v) (Set.finite_range _).bddAbove ⟨y, hy⟩)
      · exact ciSup_le (fun y => Finset.le_sup' (fun i => f i v) y.property)
    simp_rw [eq]
    exact ineq
  obtain ⟨g, hg, hi, hh⟩ := upper_envelope hf hs'
  refine ⟨g, hg, hi, ?_⟩
  filter_upwards [hh] with v hv y
  by_cases hy : b.det (fun i => dlog k (y i)) = 0
  · rw [hy]; simpa using Real.exp_nonneg _
  · exact (Real.log_le_iff_le_exp ((G.abs v).pos (by exact_mod_cast hy))).mp
      (sub_le_iff_le_add.mp (hv ⟨y, hy⟩))

end OAI.NumberTheory.Vojta.Geometry.GloballyValuedField

namespace OAI.NumberTheory.Vojta.Geometry.GloballyValuedField

/-! ## Eliminating the step loss on a subspace -/

open KaehlerDifferential

variable {V K k ι U : Type} [MeasurableSpace V] [Field K] [Field k] [Algebra k K]
  [AddCommGroup U] [Module K U]

variable {G : GloballyValuedField K V} {τ : V → ℝ} {v : V}

lemma localO_mem {x : K} : x ∈ G.localO v ↔ G.abs v x ≤ 1 := Iff.rfl

lemma lat_mem {x : K} (hx : τ v = 0 ∨ G.abs v x = 1) :
    dlog k x ∈ G.lat k τ v :=
  Submodule.subset_span ⟨x, hx, rfl⟩

lemma abs_sum_le_max {s : Finset ι} {f : ι → K} {c : ℝ}
    (hc : 0 ≤ c) (h : ∀ i ∈ s, G.abs v (f i) ≤ c) :
    G.abs v (∑ i ∈ s, f i) ≤ c := by
  rcases s.eq_empty_or_nonempty with rfl | hs
  · simpa
  · exact ((G.nonarch v).apply_sum_le_sup hs).trans (Finset.sup'_le _ _ h)

variable [Fintype ι]

lemma bound_span_range {E : Type} (u : E → U) (f : MultilinearMap K (fun _ : ι => U) K)
    {c : ℝ} (hc : 0 ≤ c)
    (h : ∀ y : ι → E, G.abs v (f (u ∘ y)) ≤ c)
    (w : ι → U) (hw : ∀ i, w i ∈ Submodule.span (G.localO v) (Set.range u)) :
    G.abs v (f w) ≤ c := by
  classical
  rw [← Set.image_univ] at hw
  choose t _ a ha using fun i => (Submodule.mem_span_image_iff_exists_fun _).mp (hw i)
  change ∀ i, ∑ j, (a i j : K) • u j = w i at ha
  rw [← funext ha, f.map_sum]
  refine abs_sum_le_max hc fun r _ => ?_
  rw [f.map_smul_univ, smul_eq_mul, map_mul, map_prod]
  refine (mul_le_of_le_one_left ((G.abs v).nonneg _) ?_).trans (h _)
  exact Finset.prod_le_one (fun _ _ => (G.abs v).nonneg _) (fun _ _ => (a _ _).property)

variable [DecidableEq ι]

lemma cramer_bound (L : Submodule (G.localO v) U) (b : Basis ι K U)
    {c : ℝ} (hc : ∀ w : ι → U, (∀ i, w i ∈ L) → G.abs v (b.det w) ≤ c)
    (a : Basis ι K U) (ha : ∀ i, a i ∈ L)
    {x : U} (hx : x ∈ L) (i : ι) :
    G.abs v (b.det a) * G.abs v (a.repr x i) ≤ c := by
  have h := hc (Function.update (⇑a) i x) (fun j => by
    rw [Function.update_apply]
    split
    · exact hx
    · exact ha _)
  rwa [b.det.eq_smul_basis_det a, AlternatingMap.smul_apply,
       OAI.NumberTheory.Transcendence.Arith.Gauge.det_update, smul_eq_mul, map_mul] at h

/-- Eliminating a one-step loss: suppose `L` is contained in the module
generated by `u`, and among `u` we have determinant bound exp(c+d)
where d is at most a valuation step, improved to exp(c) among the `u`
in `L`. Then the sharp bound exp(c) holds on all of `L`.

Indeed, if a basis in `L` gives determinant too large, apply Cramer
to expand each generator in that basis: coefficients are < exp(d)
in absolute value, hence integral by the step condition. So every
generator belongs to `L` and multilinearity concludes. -/
lemma sharpen {E : Type} (u : E → U) (L : Submodule (G.localO v) U) (b : Basis ι K U)
    (hL : L ≤ Submodule.span (G.localO v) (Set.range u))
    (c d : ℝ)
    (gap : ∀ x : K, Real.log (G.abs v x) ≤ 0 ∨ d ≤ Real.log (G.abs v x))
    (cheap : ∀ y : ι → E, G.abs v (b.det (u ∘ y)) ≤ Real.exp (c + d))
    (sharp : ∀ y : ι → E, (∀ i, u (y i) ∈ L) → G.abs v (b.det (u ∘ y)) ≤ Real.exp c)
    (w : ι → U) (hw : ∀ i, w i ∈ L) :
    G.abs v (b.det w) ≤ Real.exp c := by
  by_contra! bad
  obtain ⟨a, rfl⟩ := OAI.NumberTheory.Transcendence.Arith.Gauge.exists_basis_det b
    ((map_ne_zero _).mp ((Real.exp_nonneg _).trans_lt bad).ne')
  let h := bound_span_range u b.det.toMultilinearMap (Real.exp_nonneg _) cheap
  have mem (y : E) : u y ∈ L := by
    rw [← a.sum_repr (u y)]
    refine L.sum_mem fun i _ => ?_
    let x := a.repr (u y) i
    suffices hx : G.abs v x ≤ 1 from L.smul_mem (⟨x, hx⟩ : G.localO v) (hw i)
    by_contra! hx
    have hlog := (gap x).resolve_left (Real.log_pos hx).not_ge
    apply not_lt_of_ge (cramer_bound _ b h a (fun j => hL (hw j))
      (Submodule.subset_span ⟨y, rfl⟩) i)
    rw [Real.exp_add]
    exact mul_lt_mul bad ((Real.le_log_iff_exp_le (zero_lt_one.trans hx)).mp hlog)
      (Real.exp_pos _) ((G.abs v).nonneg _)
  exact bad.not_ge <| bound_span_range u b.det.toMultilinearMap (Real.exp_nonneg _)
    (fun y => sharp y (fun _ => mem _)) a (fun i => hL (hw i))

variable {E : IntermediateField k K}

/-- Lift the chart elements through `f`, recording change of determinant coordinates. -/
lemma chart_lift (f : U →ₗ[K] Ω[K⁄k]) (b : Basis ι K U) (b' : Basis ι E Ω[E⁄k])
    (hb : ∀ i, f (b i) = map k k E K (b' i)) :
    ∃ u : E → U, (∀ y, f (u y) = dlog k (y : K)) ∧
      ∀ y : ι → E, b.det (u ∘ y) = (b'.det (fun i => dlog k (y i)) : K) := by
  let u y := b.equivFun.symm (fun i => algebraMap E K (b'.repr (dlog k y) i))
  refine ⟨u, fun y => ?_, fun y => ?_⟩
  · rw [← IntermediateField.algebraMap_apply, ← map_dlog]
    unfold u
    rw [Basis.equivFun_symm_apply, map_sum]
    simp_rw [map_smul, hb, IsScalarTower.algebraMap_smul]
    have h := congrArg (map k k E K) (b'.sum_repr (dlog k y))
    rw [map_sum] at h
    refine (Finset.sum_congr rfl fun i _ => ?_).trans h
    exact ((map k k E K).map_smul _ _).symm
  · rw [Basis.det_apply, Basis.det_apply, ← IntermediateField.algebraMap_apply, RingHom.map_det]
    congr 1
    ext i j
    rw [Basis.toMatrix_apply, Function.comp_apply, ← Basis.equivFun_apply]
    unfold u
    rw [LinearEquiv.apply_symm_apply]
    rfl

variable [CharZero k]

omit [DecidableEq ι] in
lemma lat_comap_le (iso : DlogIsometry) (hk : ∀ z, algebraMap k K z ∈ G.localO v)
    (f : U →ₗ[K] Ω[K⁄k]) (hf : Function.Injective f)
    (b : Basis ι K U) (x : ι → E) (hb : ∀ i, f (b i) = D k K (x i : K))
    (u : E → U) (hu : ∀ y, f (u y) = dlog k (y : K)) :
    (G.lat k τ v).comap (f.restrictScalars (G.localO v)) ≤
      Submodule.span (G.localO v) (Set.range u) := by
  let F := f.restrictScalars (G.localO v)
  have eq : F ∘ u = fun y => dlog k (algebraMap E K y) := funext hu
  apply (Submodule.map_le_map_iff_of_injective (f := F) hf ..).mp
  rw [Submodule.map_span, ← Set.range_comp, eq]
  rintro _ ⟨w, hw, rfl⟩
  apply iso.restrict k E (G.localO v) hk (f w)
  · exact (Submodule.span_mono (Set.image_subset_range _ _) : G.lat k τ v ≤ _) hw
  · rw [← b.sum_repr w, map_sum]
    refine Submodule.sum_mem _ fun i _ => ?_
    rw [map_smul, hb, ← self_smul_dlog]
    exact Submodule.smul_mem _ _ (Submodule.smul_mem _ _ (Submodule.subset_span ⟨x i, rfl⟩))

lemma unit_of_lat_mem (iso : DlogIsometry) (hk : ∀ z, algebraMap k K z ∈ G.localO v)
    (hτ : τ v ≠ 0) {y : K} (hy : y ≠ 0) (hw : dlog k y ∈ G.lat k τ v) :
    G.abs v y = 1 := by
  have h : G.lat k τ v ≤
      Submodule.span (G.localO v) (dlog k '' {x | x ∈ G.localO v ∧ x⁻¹ ∈ G.localO v}) := by
    refine Submodule.span_mono (Set.image_mono ?_)
    intro x (hx : τ v = 0 ∨ G.abs v x = 1)
    simp [localO_mem, hx.resolve_left hτ]
  have hu := iso.unit k (G.localO v) hk y (h hw)
  rw [localO_mem, localO_mem, map_inv₀, inv_le_one₀ ((G.abs v).pos hy)] at hu
  exact le_antisymm hu.1 hu.2

open IntermediateField OAI.NumberTheory.Transcendence.Fields in
lemma LogJac.detBound [Countable K] (hj : G.LogJac k τ) (hs : G.Steps τ)
    (hk : ∀ᵐ v ∂G.μ, ∀ z, G.abs v (algebraMap k K z) ≤ 1)
    (iso : DlogIsometry) :
    G.DetBound k τ := by
  intro I M _ _ _ _ t ht b f hf hb
  let F := adjoin k (Set.range t)
  let x (i : I) : F := ⟨t i, subset_adjoin _ _ ⟨i, rfl⟩⟩
  have hx : AlgebraicIndependent k x := .of_comp F.val ht
  have ha : adjoin k (Set.range x) = ⊤ := by
    apply lift_injective F
    rw [lift_top, lift_adjoin, ← Set.range_comp]
    rfl
  have htb : IsTranscendenceBasis k x := tb_iff.mpr ⟨hx, top_unique (ha.ge.trans (le_acl _))⟩
  have : CharZero F := charZero_of_injective_algebraMap (algebraMap k F).injective
  let b' := kaehlerBasis htb
  obtain ⟨u, hu, hd⟩ := chart_lift f b b' (fun i => by
    rw [hb, kaehlerBasis_apply, map_D]; rfl)
  obtain ⟨g, hgi, hgn, hg⟩ := hj.envelope_raw hs F x hx ha b'
  refine ⟨g, hgi, hgn, ?_⟩
  filter_upwards [hg, hk, hs.nonneg, hs.discrete] with v hv hk' hτ gap w hw
  refine sharpen u _ b (lat_comap_le iso hk' f hf b x hb u hu) _ _ gap ?_ ?_ w hw
  · intro y
    rw [hd]
    refine (hv y).trans (Real.exp_le_exp.mpr (add_le_add (le_refl _) ?_))
    split <;> first | assumption | exact le_refl _
  · intro y hy
    rw [hd]
    by_cases hz : ∃ i, y i = 0
    · obtain ⟨i, hi⟩ := hz
      rw [b'.det.map_coord_zero i (by simp [hi])]
      simpa using Real.exp_nonneg _
    refine (hv y).trans (Real.exp_le_exp.mpr ?_)
    by_cases h : τ v = 0
    · simp [h]
    have hu' (i) : G.abs v (y i : K) = 1 := by
      apply unit_of_lat_mem iso hk' h
      · exact_mod_cast not_exists.mp hz i
      rw [← hu]
      exact hy i
    rw [ite_eq_left hu', add_zero]

end OAI.NumberTheory.Vojta.Geometry.GloballyValuedField
end
end
end

section
-- module Solutions.OAIQ843VT.Vojta_Geometry_Slope_TangentMetric
attribute [-instance] _root_.AlgebraicGeometry.AffineSpace.instSmoothOverSchemeInferInstanceOverClass_solutions _root_.AlgebraicGeometry.IsSchemeTheoreticallyDominant.instToImage_solutions _root_.AlgebraicGeometry.Scheme.IdealSheafData.instIsReducedSubschemeVanishingIdeal_solutions _root_.AlgebraicGeometry.flat_fromSpecStalk _root_.DualNumber.localRing _root_.OAI.NumberTheory.ABC.Decoder.instFintypeAmbient _root_.OAI.NumberTheory.ABC.Decoder.instFintypeAperture _root_.OAI.NumberTheory.ABC.Decoder.instNonemptyAmbient _root_.OAI.NumberTheory.Transcendence.Arith.FinPlace.instFintypeAbove _root_.OAI.NumberTheory.Transcendence.Arith.PPlace.instNonempty _root_.OAI.NumberTheory.Transcendence.Arith.Place.instFintypeAbove _root_.OAI.NumberTheory.Transcendence.Arith.instCharZeroClosureAt _root_.OAI.NumberTheory.Transcendence.Arith.instFintypePPlace _root_.OAI.NumberTheory.Transcendence.CDGA.instModuleDeg0CarrierECx _root_.OAI.NumberTheory.Transcendence.Deep.instPreservesLimitsOfShapeArrowLeftFunc_solutions _root_.OAI.NumberTheory.Transcendence.Deep.instPreservesLimitsOfShapeArrowRightFunc_solutions _root_.OAI.NumberTheory.Transcendence.Diff.instAlgebraDeg0Cdga _root_.OAI.NumberTheory.Transcendence.GA.Exterior.instAlgebraDeg0 _root_.OAI.NumberTheory.Transcendence.GA.Exterior.instIsScalarTowerDeg0Carrier _root_.OAI.NumberTheory.Transcendence.GA.Exterior.instIsScalarTowerDeg0Piece _root_.OAI.NumberTheory.Transcendence.GA.Piece.instCommRingDeg0 _root_.OAI.NumberTheory.Transcendence.GA.Piece.instMulDeg0 _root_.OAI.NumberTheory.Transcendence.GA.Piece.instNatCastDeg0 _root_.OAI.NumberTheory.Transcendence.GA.Piece.instOneDeg0 _root_.OAI.NumberTheory.Transcendence.GA.Piece.instPowDeg0Nat _root_.OAI.NumberTheory.Transcendence.GA.instAlgebraDeg0Carrier _root_.OAI.NumberTheory.Transcendence.GA.instModuleDeg0Piece _root_.OAI.NumberTheory.Transcendence.GA.instSMulDeg0Piece _root_.OAI.NumberTheory.Transcendence.PLRingSh.instCommMonoidStalk _root_.OAI.NumberTheory.Transcendence.PrelogSh.instCommMonoidOver _root_.OAI.NumberTheory.Transcendence.PrelogSh.instPowOverNat _root_.OAI.NumberTheory.Transcendence.Schanuel.Cube.boxPointNonempty _root_.OAI.NumberTheory.Transcendence.Schanuel.TensorPrice.Menu.instNonemptySubtypeObjMem _root_.OAI.NumberTheory.Transcendence.Tensor.Diagonal.instFiniteSigned _root_.OAI.NumberTheory.Transcendence.Tensor.Layout.instNonemptyLeg _root_.OAI.NumberTheory.Vojta.Geometry.Arc.HeightFiltration.Test.instFintypeMons
attribute [-simp] _root_.AlgebraicGeometry.Scheme.IdealSheafData.comap_mul _root_.AlgebraicGeometry.Scheme.IdealSheafData.comap_pow _root_.AlgebraicGeometry.Scheme.IdealSheafData.comap_prod _root_.DualNumber.fst_self_algebraMap _root_.DualNumber.snd_self_algebraMap _root_.Finsupp.degree_sumElim _root_.MvPolynomial.coeff_monomial_apply _root_.MvPolynomial.coeff_zero_apply _root_.OAI.NumberTheory.Transcendence.Cx.Semi.len_mk
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

/-!
# The tangent metric

Here we build the tangent metric, assuming the determinant bound. It tests
dlogs of units, or all dlogs if the step is zero. A priori, supremal
seminorms over an infinite family might not even be finite; determinant
control is used to get adelicity. We also check closure of unit balls
under Lie bracket.
-/

section
noncomputable section

open MeasureTheory Module KaehlerDifferential

namespace OAI.NumberTheory.Vojta.Geometry.GloballyValuedField

variable {V k K ι : Type} [MeasurableSpace V] [Field K] [Field k] [Algebra k K]
  {G : GloballyValuedField K V} {τ : V → ℝ} {v : V}

lemma pair_D (d : Derivation k K K) (x : K) :
    pair d (D k K x) = d x :=
  d.liftKaehlerDifferential_comp_D x

lemma pair_dlog (d : Derivation k K K) (x : K) :
    pair d (dlog k x) = d x / x := by
  rw [dlog, map_smul, smul_eq_mul, pair_D, div_eq_inv_mul]

variable (k K) in
lemma finite_differentials [FiniteDimensional K (Derivation k K K)] :
    FiniteDimensional K Ω[K⁄k] :=
  (finite_dual_iff K).mp (pair (k := k) (K := K)).finiteDimensional

variable (k K) in
lemma differential_basis [CharZero K] [FiniteDimensional K (Derivation k K K)] :
    ∃ (I : Type) (_ : Fintype I) (t : I → K), AlgebraicIndependent k t ∧
      ∃ b : Basis I K Ω[K⁄k], ∀ i, b i = D k K (t i) := by
  obtain ⟨s, hs⟩ := exists_isTranscendenceBasis k K
  let b := OAI.NumberTheory.Transcendence.Fields.kaehlerBasis hs
  have := finite_differentials k K
  have := b.linearIndependent.finite
  exact ⟨s, Fintype.ofFinite _, _, hs.1, b, OAI.NumberTheory.Transcendence.Fields.kaehlerBasis_apply hs⟩

/-! ## Denominator estimates -/

lemma lat_smul_mem {a : K} (ha : G.abs v a ≤ 1) {ω} (hω : ω ∈ G.lat k τ v) :
    a • ω ∈ G.lat k τ v :=
  (G.lat k τ v).smul_mem (⟨a, ha⟩ : G.localO v) hω

lemma lat_mem_D {x : K} (hx : G.abs v x ≤ 1) :
    D k K x ∈ G.lat k τ v := by
  have unit (y : K) (hy : G.abs v y = 1) : D k K y ∈ G.lat k τ v := by
    rw [← self_smul_dlog]
    exact lat_smul_mem hy.le (lat_mem (.inr hy))
  rcases hx.eq_or_lt with h|h
  · exact unit x h
  · have h1 : G.abs v (1 + x) = 1 := by
      rw [(G.nonarch v).add_eq_left_of_lt (by rwa [map_one]), map_one]
    simpa using unit (1+x) h1

lemma log_majorant (G : GloballyValuedField K V) [Fintype ι] (x : ι → K) :
    ∃ g : V → ℝ, Integrable g G.μ ∧
      ∀ v, 0 ≤ g v ∧ ∀ i, G.abs v (x i) ≤ Real.exp (g v) := by
  refine ⟨fun v => ∑ i, |Real.log (G.abs v (x i))|,
    integrable_finsetSum _ (fun _ _ => (G.integrable _).abs), fun v =>
    ⟨Finset.sum_nonneg (fun _ _ => abs_nonneg _), fun i => ?_⟩⟩
  exact Real.le_exp_of_log_le ((le_abs_self _).trans
    (Finset.single_le_sum (fun j _ => abs_nonneg (Real.log (G.abs v (x j)))) (Finset.mem_univ i)))

/-- After columnwise scaling of adelically bounded cost, basis
differentials belong to the lattice everywhere. -/
lemma scale_basis (G : GloballyValuedField K V) (τ : V → ℝ) [Fintype ι]
    (b : Basis ι K Ω[K⁄k]) {t : ι → K}
    (hb : ∀ i, b i = D k K (t i)) :
    ∃ g : V → ℝ, Integrable g G.μ ∧
      ∀ v i, ∃ a : K, Real.exp (-g v) ≤ G.abs v a ∧
        G.abs v a ≤ 1 ∧ a • b i ∈ G.lat k τ v := by
  obtain ⟨r, hr, hm⟩ := G.log_majorant t
  refine ⟨fun v => r v + r v, hr.add hr, fun v i => ?_⟩
  dsimp only
  rcases le_or_gt (G.abs v (t i)) 1 with h | h
  · refine ⟨1, ?_, (map_one _).le, ?_⟩
    · rw [map_one, Real.exp_le_one_iff, neg_nonpos]
      exact add_nonneg (hm v).1 (hm v).1
    rw [one_smul, hb]
    exact lat_mem_D h
  · have hi := inv_le_one_of_one_le₀ h.le
    refine ⟨-((t i)⁻¹ ^ 2), ?_, ?_, ?_⟩
    · rw [Real.exp_neg, Real.exp_add, AbsoluteValue.map_neg, map_pow, map_inv₀, inv_pow, sq]
      have hp := zero_lt_one.trans h
      exact inv_anti₀ (mul_pos hp hp) (mul_self_le_mul_self hp.le ((hm v).2 i))
    · rw [AbsoluteValue.map_neg, map_pow, map_inv₀]
      exact pow_le_one₀ (by positivity) hi
    · rw [hb, ← Derivation.leibniz_inv]
      exact lat_mem_D (by rwa [map_inv₀])

lemma DetBound.lat_coord [Fintype ι] (h : G.DetBound k τ)
    {t : ι → K} (ht : AlgebraicIndependent k t)
    (b : Basis ι K Ω[K⁄k]) (hb : ∀ i, b i = D k K (t i)) :
    ∃ g : V → ℝ, Integrable g G.μ ∧
      ∀ᵐ v ∂G.μ, ∀ ω ∈ G.lat k τ v, ∀ i, G.abs v (b.repr ω i) ≤ Real.exp (g v) := by
  classical
  obtain ⟨f, hf, -, hdet⟩ := h ht b LinearMap.id Function.injective_id hb
  obtain ⟨r, hr, hs⟩ := G.scale_basis τ b hb
  refine ⟨fun v => f v - Fintype.card ι * (-r v), hf.sub (hr.neg.const_mul _), ?_⟩
  filter_upwards [hdet] with v hv ω hω i
  choose a hlo hup ha using hs v
  have hh := hv (fun j => a j • Function.update (⇑b) i ω j) (fun j => by
    rw [Function.update_apply]
    split
    · exact lat_smul_mem (hup j) hω
    · exact ha j)
  rw [b.det.map_smul_univ, OAI.NumberTheory.Transcendence.Arith.Gauge.det_update, smul_eq_mul, map_mul,
    map_prod] at hh
  rw [Real.exp_sub, le_div_iff₀' (Real.exp_pos _), Real.exp_nat_mul]
  refine le_trans (mul_le_mul_of_nonneg_right ?_ ((G.abs v).nonneg _)) hh
  rw [← Finset.card_univ, ← Finset.prod_const]
  exact Finset.prod_le_prod (fun _ _ => Real.exp_nonneg _) (fun j _ => hlo j)

lemma pair_bound [Fintype ι]
    (b : Basis ι K Ω[K⁄k]) (d : Derivation k K K) (ω : Ω[K⁄k])
    {X Y : ℝ} (hX : 0 ≤ X) (hY : 0 ≤ Y)
    (hd : ∀ i, G.abs v (pair d (b i)) ≤ Y)
    (hw : ∀ i, G.abs v (b.repr ω i) ≤ X) :
    G.abs v (pair d ω) ≤ X * Y := by
  rw [← b.sum_repr ω, map_sum]
  refine abs_sum_le_max (mul_nonneg hX hY) fun i _ => ?_
  rw [map_smul, smul_eq_mul, map_mul]
  exact mul_le_mul (hw i) (hd i) ((G.abs v).nonneg _) hX

lemma DetBound.lat_eval [CharZero K] [FiniteDimensional K (Derivation k K K)]
    (h : G.DetBound k τ) (d : Derivation k K K) :
    ∃ g : V → ℝ, Integrable g G.μ ∧
      ∀ᵐ v ∂G.μ, ∀ ω ∈ G.lat k τ v, G.abs v (pair d ω) ≤ Real.exp (g v) := by
  obtain ⟨_, _, _, ht, b, hb⟩ := differential_basis k K
  obtain ⟨f, hf, hw⟩ := h.lat_coord ht b hb
  obtain ⟨r, hr, hd⟩ := G.log_majorant (fun i => pair d (b i))
  refine ⟨fun v => f v + r v, hf.add hr, ?_⟩
  filter_upwards [hw] with v hv ω hω
  rw [Real.exp_add]
  exact pair_bound b d ω (Real.exp_nonneg _) (Real.exp_nonneg _) (hd v).2 (hv _ hω)

/-! ## Polar seminorm -/

lemma exists_polar
    (h : ∀ d : Derivation k K K, ∃ c, ∀ ω ∈ G.lat k τ v, G.abs v (pair d ω) ≤ c) :
    ∃ p : UltrametricSeminorm (G.abs v) (Derivation k K K), G.IsPolar τ v p := by
  let q (d : Derivation k K K) (ω : G.lat k τ v) := G.abs v (pair d ω)
  have hb d : BddAbove (Set.range (q d)) := by
    obtain ⟨c, hc⟩ := h d
    exact ⟨c, Set.forall_mem_range.mpr fun ω => hc _ ω.property⟩
  refine ⟨⟨fun d => iSup (q d), ?_, ?_, ?_⟩, ?_⟩
  · exact fun _ => Real.iSup_nonneg fun _ => (G.abs v).nonneg _
  · intro d e
    refine ciSup_le fun ω => ?_
    unfold q
    rw [map_add, LinearMap.add_apply]
    exact (G.nonarch v _ _).trans (max_le_max (le_ciSup (hb d) ω) (le_ciSup (hb e) ω))
  · intro a d
    rw [Real.mul_iSup_of_nonneg ((G.abs v).nonneg _)]
    refine iSup_congr fun ω => ?_
    rw [map_smul, LinearMap.smul_apply, smul_eq_mul, map_mul]
  · exact fun d c => (ciSup_le_iff (hb d)).trans Subtype.forall

lemma DetBound.exists_polar [CharZero K] [Countable K] [FiniteDimensional K (Derivation k K K)]
    (h : G.DetBound k τ) :
    ∃ m : AdelicMetric G (Derivation k K K), ∀ᵐ v ∂G.μ, G.IsPolar τ v (m v) := by
  have : Countable (Derivation k K K) := (finBasis K _).equivFun.injective.countable
  have : ∀ v, Nonempty (UltrametricSeminorm (G.abs v) (Derivation k K K)) := fun v =>
    ⟨⟨fun _ => 0, fun _ => le_rfl, fun _ _ => le_max_left _ _, fun _ _ => (mul_zero _).symm⟩⟩
  choose! m hm using fun v => GloballyValuedField.exists_polar (G := G) (τ := τ) (v := v) (k := k)
  choose r _ hr using h.lat_eval
  refine ⟨m, ?_⟩
  filter_upwards [ae_all_iff.mpr hr] with v hv
  exact hm v fun d => ⟨_, hv d⟩

variable {p : UltrametricSeminorm (G.abs v) (Derivation k K K)}

lemma IsPolar.test (hp : G.IsPolar τ v p) (d : Derivation k K K) (c : ℝ) :
    p d ≤ c ↔ ∀ x : K, (τ v = 0 ∨ G.abs v x = 1) → G.abs v (d x / x) ≤ c := by
  rw [hp d c]
  constructor
  · intro h x hx
    rw [← pair_dlog]
    exact h _ (lat_mem hx)
  · intro h ω hω
    induction hω using Submodule.span_induction with
    | mem ω hω =>
      obtain ⟨x, hx, rfl⟩ := hω
      rw [pair_dlog]; exact h x hx
    | zero => simpa using h 1 (.inr (map_one _))
    | add ω η _ _ h₁ h₂ =>
      rw [map_add]
      exact (G.nonarch v _ _).trans (max_le h₁ h₂)
    | smul a ω _ h₁ =>
      change G.abs v (pair d ((a : K) • ω)) ≤ c
      rw [map_smul, smul_eq_mul, map_mul]
      exact (mul_le_of_le_one_left ((G.abs v).nonneg _) a.property).trans h₁

variable {m : AdelicMetric G (Derivation k K K)}

lemma measurable_polar [Countable K] (hm : ∀ᵐ v ∂G.μ, G.IsPolar τ v (m v))
    (hτ : AEMeasurable τ G.μ) (d : Derivation k K K) :
    AEMeasurable (fun v => m v d) G.μ := by
  let s (x : K) := {v | τ v = 0 ∨ G.abs v x = 1}
  have hs (x : K) : NullMeasurableSet (s x) G.μ :=
    (nullMeasurableSet_eq_fun hτ (aemeasurable_const (b := 0))).union
      (nullMeasurableSet_eq_fun (G.aemeasurable x) (aemeasurable_const (b := 1)))
  let f x := (s x).indicator (fun v => G.abs v (d x / x))
  have hf x : AEMeasurable (f x) G.μ := (G.aemeasurable _).indicator₀ (hs x)
  refine (AEMeasurable.iSup hf).congr ?_
  filter_upwards [hm] with v hp
  have h x : f x v ≤ m v d := by
    unfold f
    by_cases hv : v ∈ s x
    · rw [Set.indicator_of_mem hv]
      exact (hp.test d _).mp le_rfl x hv
    · rw [Set.indicator_of_notMem hv]
      exact (m v).nonneg _
  refine le_antisymm (ciSup_le h) ((hp.test d _).mpr fun x hx => ?_)
  have hx' : f x v = G.abs v (d x / x) := Set.indicator_of_mem (show v ∈ s x from hx) _
  rw [← hx']
  exact le_ciSup (f := fun y => f y v) ⟨_, Set.forall_mem_range.mpr h⟩ x

lemma DetBound.good_polar [CharZero K] [Countable K]
    [FiniteDimensional K (Derivation k K K)]
    (h : G.DetBound k τ) (hτ : AEMeasurable τ G.μ)
    (hm : ∀ᵐ v ∂G.μ, G.IsPolar τ v (m v)) :
    m.Good where
  measurable := measurable_polar hm hτ
  bounded d := by
    obtain ⟨g, hg, hw⟩ := h.lat_eval d
    refine ⟨g, hg, ?_⟩
    filter_upwards [hm, hw] with v hp hv using (hp d _).mpr hv
  lower l := by
    have := finite_differentials k K
    obtain ⟨ω, rfl⟩ := ((evalEquiv K Ω[K⁄k]).trans pair.dualMap).surjective l
    obtain ⟨_, _, _, _, b, hb⟩ := differential_basis k K
    obtain ⟨r, hr, hs⟩ := G.scale_basis τ b hb
    obtain ⟨f, hf, hw⟩ := G.log_majorant (b.repr ω)
    refine ⟨fun v => f v + r v, hf.add hr, ?_⟩
    filter_upwards [hm] with v hp d
    rw [Real.exp_add, mul_assoc]
    refine pair_bound b d ω (Real.exp_nonneg _) (mul_nonneg (Real.exp_nonneg _) ((m v).nonneg _))
      (fun i => ?_) (hw v).2
    obtain ⟨a, ha, -, hx⟩ := hs v i
    have hy := (hp d _).mp le_rfl _ hx
    rw [map_smul, smul_eq_mul, map_mul] at hy
    rw [← inv_mul_le_iff₀ (Real.exp_pos _), ← Real.exp_neg]
    exact (mul_le_mul_of_nonneg_right ha ((G.abs v).nonneg _)).trans hy

/-! ## Regularity -/

lemma IsPolar.strict (hp : G.IsPolar τ v p) (hnd : p.Nondegenerate) : p.Strict := by
  intro d hd c hc
  have pos := hnd.pos hd
  have near {s : ℝ} (hs : s < p d) : ∃ a, s < G.abs v a ∧ G.abs v a ≤ p d := by
    have hn := mt (hp d s).mpr hs.not_ge
    push Not at hn
    obtain ⟨ω, hω, ha⟩ := hn
    exact ⟨_, ha, (hp d _).mp le_rfl ω hω⟩
  obtain ⟨a, h₁, h₂⟩ := near (div_lt_self pos hc)
  rcases h₂.eq_or_lt with h|h
  · exact ⟨a, h.ge, h.trans_lt (lt_mul_of_one_lt_left pos hc)⟩
  obtain ⟨b, h₃, h₄⟩ := near h
  have hc' := zero_lt_one.trans hc
  have ha := (div_pos pos hc').trans h₁
  let r := b / a
  have hr : 1 < G.abs v r := by rw [map_div₀, one_lt_div ha]; exact h₃
  have hr' : G.abs v r < c := by
    rw [map_div₀, div_lt_iff₀ ha]
    exact h₄.trans_lt ((div_lt_iff₀' hc').mp h₁)
  obtain ⟨z, h₅, h₆⟩ := near (div_lt_self pos hr)
  refine ⟨r * z, ?_⟩
  rw [map_mul]
  exact ⟨((div_lt_iff₀' (zero_lt_one.trans hr)).mp h₅).le,
    (mul_le_mul_of_nonneg_left h₆ ((G.abs v).nonneg _)).trans_lt
      (mul_lt_mul_of_pos_right hr' pos)⟩

lemma IsPolar.preserve (hp : G.IsPolar τ v p) (d : Derivation k K K) (hd : p d ≤ 1)
    (x : K) (hx : G.abs v x ≤ 1) : G.abs v (d x) ≤ 1 := by
  rw [← pair_D]
  exact (hp d 1).mp hd _ (lat_mem_D hx)

lemma IsPolar.bracket (hp : G.IsPolar τ v p) (d e : Derivation k K K)
    (hd : p d ≤ 1) (he : p e ≤ 1) : p ⁅d, e⁆ ≤ 1 := by
  refine (hp.test _ 1).mpr fun x hx => ?_
  have comm : ⁅d, e⁆ x / x = d (e x / x) - e (d x / x) := by
    simp only [Derivation.commutator_apply, div_eq_mul_inv, Derivation.leibniz,
      Derivation.leibniz_inv, smul_eq_mul]
    ring
  rw [comm]
  exact (G.localO v).sub_mem
    (hp.preserve d hd _ ((hp.test e 1).mp he x hx))
    (hp.preserve e he _ ((hp.test d 1).mp hd x hx))

end OAI.NumberTheory.Vojta.Geometry.GloballyValuedField
end
end
end

section
-- module Solutions.OAIQ843VT.Vojta_Geometry_Slope_TangentSlopeBound
attribute [-instance] _root_.AlgebraicGeometry.AffineSpace.instSmoothOverSchemeInferInstanceOverClass_solutions _root_.AlgebraicGeometry.IsSchemeTheoreticallyDominant.instToImage_solutions _root_.AlgebraicGeometry.Scheme.IdealSheafData.instIsReducedSubschemeVanishingIdeal_solutions _root_.AlgebraicGeometry.flat_fromSpecStalk _root_.DualNumber.localRing _root_.OAI.NumberTheory.Transcendence.Arith.instCharZeroClosureAt _root_.OAI.NumberTheory.Transcendence.CDGA.instModuleDeg0CarrierECx _root_.OAI.NumberTheory.Transcendence.Deep.instPreservesLimitsOfShapeArrowLeftFunc_solutions _root_.OAI.NumberTheory.Transcendence.Deep.instPreservesLimitsOfShapeArrowRightFunc_solutions _root_.OAI.NumberTheory.Transcendence.Diff.instAlgebraDeg0Cdga _root_.OAI.NumberTheory.Transcendence.GA.Exterior.instAlgebraDeg0 _root_.OAI.NumberTheory.Transcendence.GA.Exterior.instIsScalarTowerDeg0Carrier _root_.OAI.NumberTheory.Transcendence.GA.Exterior.instIsScalarTowerDeg0Piece _root_.OAI.NumberTheory.Transcendence.GA.Piece.instCommRingDeg0 _root_.OAI.NumberTheory.Transcendence.GA.Piece.instMulDeg0 _root_.OAI.NumberTheory.Transcendence.GA.Piece.instOneDeg0 _root_.OAI.NumberTheory.Transcendence.GA.Piece.instPowDeg0Nat _root_.OAI.NumberTheory.Transcendence.GA.instAlgebraDeg0Carrier _root_.OAI.NumberTheory.Transcendence.GA.instModuleDeg0Piece _root_.OAI.NumberTheory.Transcendence.GA.instSMulDeg0Piece _root_.OAI.NumberTheory.Transcendence.PLRingSh.instCommMonoidStalk _root_.OAI.NumberTheory.Transcendence.PrelogSh.instCommMonoidOver _root_.OAI.NumberTheory.Transcendence.PrelogSh.instPowOverNat _root_.OAI.NumberTheory.Transcendence.Tensor.Diagonal.instFiniteSigned
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

noncomputable section

open MeasureTheory Module KaehlerDifferential
open OAI.NumberTheory.Transcendence.Arith

namespace OAI.NumberTheory.Vojta.Geometry.GloballyValuedField

variable {V k K ι J U : Type} [MeasurableSpace V] [Field k] [Field K] [Algebra k K]
  [Fintype ι] [AddCommGroup U] [Module K U]
  {G : GloballyValuedField K V} {τ : V → ℝ} {v : V}

/-- Approximate a bounded lattice from inside by a finite free one. -/
lemma exists_close_basis [DecidableEq ι] (L : Submodule (G.localO v) U)
    (b : Basis ι K U) {C : ℝ}
    (h : ∀ w : ι → U, (∀ i, w i ∈ L) → G.abs v (b.det w) ≤ C)
    (b₀ : Basis ι K U) (h₀ : ∀ i, b₀ i ∈ L)
    {c : ℝ} (hc : 1 < c) :
    ∃ a : Basis ι K U, (∀ i, a i ∈ L) ∧ ∀ x ∈ L, ∀ i, G.abs v (a.repr x i) ≤ c := by
  let S := (fun w => G.abs v (b.det w)) '' {w : ι → U | ∀ i, w i ∈ L}
  have hb : BddAbove S := ⟨C, Set.forall_mem_image.mpr h⟩
  have mem : G.abs v (b.det b₀) ∈ S := ⟨b₀, h₀, rfl⟩
  have pos : 0 < sSup S :=
    ((G.abs v).pos (b.isUnit_det b₀).ne_zero).trans_le (le_csSup hb mem)
  obtain ⟨_, ⟨w, hw, rfl⟩, hi⟩ :=
    exists_lt_of_lt_csSup ⟨_, mem⟩ (div_lt_self pos hc)
  have pc := zero_lt_one.trans hc
  have pa := (div_pos pos pc).trans hi
  obtain ⟨a, rfl⟩ := Gauge.exists_basis_det b ((map_ne_zero _).mp pa.ne')
  refine ⟨a, hw, fun x hx i => ?_⟩
  exact le_of_mul_le_mul_left ((cramer_bound L b (fun _ h => le_csSup hb ⟨_, h, rfl⟩)
    a hw hx i).trans ((div_lt_iff₀ pc).mp hi).le) pa

lemma DetBound.ae_close_basis [CharZero K] [FiniteDimensional K (Derivation k K K)]
    (h : G.DetBound k τ) :
    ∀ᵐ v ∂G.μ, ∀ c : ℝ, 1 < c →
      ∃ (J : Type) (_ : Fintype J) (a : Basis J K Ω[K⁄k]),
        (∀ j, a j ∈ G.lat k τ v) ∧
        ∀ ω ∈ G.lat k τ v, ∀ j, G.abs v (a.repr ω j) ≤ c := by
  classical
  obtain ⟨J, hJ, _, ht, b, hb⟩ := differential_basis k K
  obtain ⟨_, -, -, hd⟩ := h ht b LinearMap.id Function.injective_id hb
  obtain ⟨_, -, hs⟩ := G.scale_basis τ b hb
  filter_upwards [hd] with v hv c hc
  choose x hx _ hm using hs v
  have hu (j : J) : IsUnit (x j) :=
    isUnit_iff_ne_zero.mpr ((map_ne_zero _).mp ((Real.exp_pos _).trans_le (hx j)).ne')
  exact ⟨J, hJ, exists_close_basis _ b hv (b.isUnitSMul hu)
    (fun j => by rw [Basis.isUnitSMul_apply]; exact hm j) hc⟩

lemma dualBasis_det [DecidableEq ι] (b e : Basis ι K U) :
    e.dualBasis.det b.dualBasis = b.det e := by
  have h : e.dualBasis.toMatrix b.dualBasis = (b.toMatrix e).transpose := by
    ext i j
    rw [Basis.toMatrix_apply, Basis.dualBasis_repr, Basis.dualBasis_apply]
    rfl
  rw [Basis.det_apply, Basis.det_apply, h, Matrix.det_transpose]

lemma quotient_det_estimate [DecidableEq ι] [Fintype J]
    (f : U →ₗ[K] Ω[K⁄k]) (hf : Function.Injective f)
    {p : UltrametricSeminorm (G.abs v) (Derivation k K K)} (hp : G.IsPolar τ v p)
    (b : Basis ι K U) {C : ℝ} (hC : 0 ≤ C)
    (h : ∀ w : ι → U, (∀ i, f (w i) ∈ G.lat k τ v) → G.abs v (b.det w) ≤ C)
    (a : Basis J K Ω[K⁄k]) (ha : ∀ j, a j ∈ G.lat k τ v)
    {c : ℝ} (hc : ∀ ω ∈ G.lat k τ v, ∀ j, G.abs v (a.repr ω j) ≤ c) :
    (p.quotient (G.nonarch v) (project f) (project_onto hf)).det b.dualBasis ≤
      C * c ^ Fintype.card ι := by
  let q := p.quotient (G.nonarch v) (project f) (project_onto hf)
  let test := a.equivFun.toLinearMap.comp f
  have hi : Function.Injective test := a.equivFun.injective.comp hf
  -- Select a pivot basis e of U: integral combinations of the a,
  -- dual basis lifted from the a-coordinates.
  obtain ⟨e, piv, small⟩ := Gauge.exists_pivot_small (G.abs v) b hi
  have mem i : f (e i) ∈ G.lat k τ v := by
    rw [← a.sum_repr (f (e i))]
    exact Submodule.sum_mem _ fun j _ => lat_smul_mem (small i j) (ha j)
  have norm i : q (e.dualBasis i) ≤ c := by
    obtain ⟨j, hj⟩ := piv i
    obtain ⟨d, hd⟩ := (pair (k := k)).surjective (a.coord j)
    have eq : project f d = e.dualBasis i := by
      ext x
      change pair d (f x) = _
      rw [hd, Basis.dualBasis_apply]
      exact hj x
    rw [← eq]
    refine (p.quotient_le _ _ _ d).trans ((hp d _).mpr fun ω hω => ?_)
    rw [hd]
    exact hc ω hω j
  refine (q.det_le b.dualBasis e.dualBasis).trans ?_
  rw [dualBasis_det, ← Finset.card_univ, ← Finset.prod_const]
  exact mul_le_mul (h e mem)
    (Finset.prod_le_prod (fun _ _ => q.nonneg _) (fun i _ => norm i))
    (Finset.prod_nonneg (fun _ _ => q.nonneg _)) hC

variable [CharZero K] [FiniteDimensional K (Derivation k K K)]
  {m : AdelicMetric G (Derivation k K K)}

open Filter Topology in
lemma DetBound.deg_project [FiniteDimensional K U]
    (h : G.DetBound k τ) (hm : m.Good)
    (hp : ∀ᵐ v ∂G.μ, G.IsPolar τ v (m v))
    {t : ι → K} (ht : AlgebraicIndependent k t)
    (b : Basis ι K U) (f : U →ₗ[K] Ω[K⁄k]) (hf : Function.Injective f)
    (hb : ∀ i, f (b i) = D k K (t i)) :
    (m.sub (LinearMap.ker (project f))).deg ≤ m.deg := by
  classical
  obtain ⟨g, hg, hi, hd⟩ := h ht b f hf hb
  have hq := hm.quotient (project f) (project_onto hf)
  rw [hm.deg_ker_quotient (project f) (project_onto hf), le_add_iff_nonneg_right,
    hq.deg_eq b.dualBasis, neg_nonneg]
  refine (integral_mono_ae (hq.integrable_det _) hg ?_).trans hi
  filter_upwards [hd, hp, h.ae_close_basis, hq.ae_det_pos b.dualBasis]
    with v hv hp approx pos
  rw [Real.log_le_iff_le_exp pos]
  -- c → 1 from above
  have t1 : Tendsto id (𝓝[>] (1 : ℝ)) (𝓝 1) := tendsto_id.mono_left nhdsWithin_le_nhds
  have lim := (t1.pow (Fintype.card ι)).const_mul (Real.exp (g v))
  rw [one_pow, mul_one] at lim
  apply ge_of_tendsto lim
  filter_upwards [self_mem_nhdsWithin] with c hc
  obtain ⟨_, _, a, ha, hca⟩ := approx c hc
  exact quotient_det_estimate f hf hp b (Real.exp_nonneg _) hv a ha hca

lemma DetBound.deg_ker (h : G.DetBound k τ) (hm : m.Good)
    (hp : ∀ᵐ v ∂G.μ, G.IsPolar τ v (m v))
    {t : ι → K} (ht : AlgebraicIndependent k t)
    (S : Submodule K (Derivation k K K))
    (hS : ∀ d : Derivation k K K, d ∈ S ↔ ∀ i, d (t i) = 0) :
    (m.sub S).deg ≤ m.deg := by
  let W := Submodule.span K (Set.range (D k K ∘ t))
  let b : Basis ι K W :=
    Basis.span (OAI.NumberTheory.Transcendence.Fields.ai_iff_li_differential.mp ht)
  have hb (i) : W.subtype (b i) = D k K (t i) := by rw [Basis.span_apply]; rfl
  have := finite_differentials k K
  have val d i : project W.subtype d (b i) = d (t i) := by
    change pair d (W.subtype (b i)) = _
    rw [hb, pair_D]
  have eq : S = LinearMap.ker (project W.subtype) := by
    ext d
    rw [hS, LinearMap.mem_ker]
    constructor
    · exact fun hd => b.ext (fun i => (val d i).trans (hd i))
    · intro hd i
      rw [← val, hd]
      rfl
  rw [eq]
  exact h.deg_project hm hp ht b W.subtype W.injective_subtype hb

end OAI.NumberTheory.Vojta.Geometry.GloballyValuedField

namespace OAI.NumberTheory.Vojta.Geometry

theorem tangentBound_of_transfer
    (iso : DlogIsometry) (transfer : Foliation.Transfer) : TangentBound := by
  intro K V k _ _ _ _ _ _ _ G τ hk hs hj
  have : CharZero K := charZero_of_injective_algebraMap (algebraMap k K).injective
  have hd : G.DetBound k τ := hj.detBound hs hk iso
  obtain ⟨m, polar⟩ := hd.exists_polar
  have good := hd.good_polar hs.meas polar
  refine ⟨m, good, transfer k K V G m good ?_
    (fun _ _ _ ht => hd.deg_ker good polar ht), ?_⟩
  · filter_upwards [polar, good.ae_nd] with v hp hnd
    exact ⟨hp.strict hnd, hp.preserve, hp.bracket⟩
  · filter_upwards [polar, good.ae_nd] with v hp hnd
    exact ⟨hp.strict hnd, hp.test⟩

end OAI.NumberTheory.Vojta.Geometry
end
end

section
-- module Solutions.OAIQ843VT.Vojta_Geometry_Slope_TensorReduction
attribute [-instance] _root_.AlgebraicGeometry.AffineSpace.instSmoothOverSchemeInferInstanceOverClass_solutions _root_.AlgebraicGeometry.IsSchemeTheoreticallyDominant.instToImage_solutions _root_.AlgebraicGeometry.Scheme.IdealSheafData.instIsReducedSubschemeVanishingIdeal_solutions _root_.AlgebraicGeometry.flat_fromSpecStalk _root_.DualNumber.localRing _root_.OAI.NumberTheory.Transcendence.CDGA.instModuleDeg0CarrierECx _root_.OAI.NumberTheory.Transcendence.Deep.instPreservesLimitsOfShapeArrowLeftFunc_solutions _root_.OAI.NumberTheory.Transcendence.Deep.instPreservesLimitsOfShapeArrowRightFunc_solutions _root_.OAI.NumberTheory.Transcendence.GA.Piece.instCommRingDeg0 _root_.OAI.NumberTheory.Transcendence.GA.Piece.instMulDeg0 _root_.OAI.NumberTheory.Transcendence.GA.Piece.instOneDeg0 _root_.OAI.NumberTheory.Transcendence.GA.instModuleDeg0Piece
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

/-!
Reduction of the explicit tensor bound to:
* A multilinear slope inequality.
* Local log differential comparison (encapsulated here as the reduction to
  the first-integrals statement).
-/

namespace OAI.NumberTheory.Vojta.Geometry

theorem tensorReduction (h : SlopeInequality) (hf : Foliation.Transfer → TangentBound) :
    TensorBound := by
  intro K V k _ _ _ _ _ _ _ G τ hk hτ hj ι _ t ht g hg hunit
  let : CharZero K := charZero_of_injective_ringHom (algebraMap k K).injective
  obtain ⟨m, hm, hmin, hv⟩ := hf (foliationTransfer h) K V k G τ hk hτ hj
  have hu := h.unit m hm (hv.mono fun _ hx ↦ hx.1) 0 hmin ι t (by
    contrapose! ht
    ext d
    exact ht _) g hg
  rw [mul_zero] at hu
  apply hu
  filter_upwards [hv, hunit] with v hv hunit d hd
  exact hunit d (fun i ↦ (hv.2 _ _).mp (hd i))

end OAI.NumberTheory.Vojta.Geometry
end

section
-- module Solutions.OAIQ843VT.Vojta_Geometry_Slope_TensorSlopeBound
attribute [-instance] _root_.AlgebraicGeometry.AffineSpace.instSmoothOverSchemeInferInstanceOverClass_solutions _root_.AlgebraicGeometry.IsSchemeTheoreticallyDominant.instToImage_solutions _root_.AlgebraicGeometry.Scheme.IdealSheafData.instIsReducedSubschemeVanishingIdeal_solutions _root_.AlgebraicGeometry.flat_fromSpecStalk _root_.DualNumber.localRing _root_.OAI.NumberTheory.ABC.Decoder.instFintypeAmbient _root_.OAI.NumberTheory.ABC.Decoder.instFintypeAperture _root_.OAI.NumberTheory.Transcendence.Arith.FinPlace.instFintypeAbove _root_.OAI.NumberTheory.Transcendence.Arith.Place.instFintypeAbove _root_.OAI.NumberTheory.Transcendence.Arith.instCharZeroClosureAt _root_.OAI.NumberTheory.Transcendence.Arith.instFintypePPlace _root_.OAI.NumberTheory.Transcendence.CDGA.instModuleDeg0CarrierECx _root_.OAI.NumberTheory.Transcendence.Cube.instDecidableEq _root_.OAI.NumberTheory.Transcendence.Deep.instPreservesLimitsOfShapeArrowLeftFunc_solutions _root_.OAI.NumberTheory.Transcendence.Deep.instPreservesLimitsOfShapeArrowRightFunc_solutions _root_.OAI.NumberTheory.Transcendence.Diff.instAlgebraDeg0Cdga _root_.OAI.NumberTheory.Transcendence.GA.Exterior.instAlgebraDeg0 _root_.OAI.NumberTheory.Transcendence.GA.Exterior.instIsScalarTowerDeg0Carrier _root_.OAI.NumberTheory.Transcendence.GA.Exterior.instIsScalarTowerDeg0Piece _root_.OAI.NumberTheory.Transcendence.GA.Piece.instCommRingDeg0 _root_.OAI.NumberTheory.Transcendence.GA.Piece.instMulDeg0 _root_.OAI.NumberTheory.Transcendence.GA.Piece.instNatCastDeg0 _root_.OAI.NumberTheory.Transcendence.GA.Piece.instOneDeg0 _root_.OAI.NumberTheory.Transcendence.GA.Piece.instPowDeg0Nat _root_.OAI.NumberTheory.Transcendence.GA.instAlgebraDeg0Carrier _root_.OAI.NumberTheory.Transcendence.GA.instModuleDeg0Piece _root_.OAI.NumberTheory.Transcendence.GA.instSMulDeg0Piece _root_.OAI.NumberTheory.Transcendence.PLRingSh.instCommMonoidStalk _root_.OAI.NumberTheory.Transcendence.PrelogSh.instCommMonoidOver _root_.OAI.NumberTheory.Transcendence.PrelogSh.instPowOverNat _root_.OAI.NumberTheory.Transcendence.Tensor.Diagonal.instFiniteSigned _root_.OAI.NumberTheory.Vojta.Geometry.Arc.HeightFiltration.Test.instFintypeMons
attribute [-simp] _root_.AlgebraicGeometry.Scheme.IdealSheafData.comap_mul _root_.AlgebraicGeometry.Scheme.IdealSheafData.comap_pow _root_.AlgebraicGeometry.Scheme.IdealSheafData.comap_prod _root_.DualNumber.fst_self_algebraMap _root_.DualNumber.snd_self_algebraMap _root_.Finsupp.degree_sumElim _root_.MvPolynomial.coeff_monomial_apply _root_.MvPolynomial.coeff_zero_apply _root_.OAI.NumberTheory.Transcendence.Cx.Semi.len_mk
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

/-!
# Slope inequality by a InvariantTheory certificate and flags

The certificate gives full flags on each factor and monotone weights.
We split each flag triangularly at a place using near-optimal quotient lifts.
Taking the local limit yields a bound on the invariant by a power of the multilinear norm
times a product of powers of norms of the graded lines. Integrating kills
the invariant by the product formula; weighted sums of degrees are controlled
by summation by parts along each flag and the lower bounds on quotient slopes.
-/

noncomputable section

open Module MeasureTheory

namespace OAI.NumberTheory.Vojta.Geometry
namespace Flag

variable {K : Type} [Field K] {E : Type} [AddCommGroup E] [Module K E]
variable {V : Type} [MeasurableSpace V] {G : GloballyValuedField K V}

/-- Scalar determinant calculation. -/
lemma deg_scalar (m : AdelicMetric G K) (hm : m.Good) :
    m.deg = - ∫ v, Real.log (m v 1) ∂G.μ := by
  let b := Basis.singleton Unit K
  have h (v) : (m v).det b = m v 1 := by
    rw [(m v).det_eq_prod (G.nonarch v) b]
    · simp [b]
    · intro x i
      exact le_of_eq (by simpa [b] using ((m v).smul x 1).symm)
  simp only [hm.deg_eq b, h]

variable {n : ℕ} (b : Basis (Fin n) K E)

lemma cut_n : cut b n = ⊤ :=
  top_unique (fun _ _ i hi => False.elim (not_le_of_gt i.isLt hi))

lemma proj_exact (i : Fin n) :
    Function.Exact (Submodule.inclusion (cut_step b i.val)) (proj b i) := by
  intro x
  constructor
  · intro h
    have hx : x.1 ∈ cut b i.val := by
      intro j hj
      rcases (show i ≤ j from hj).eq_or_lt with rfl|hj
      · exact h
      · exact x.2 j hj
    exact ⟨⟨x.1, hx⟩, rfl⟩
  · rintro ⟨y, rfl⟩
    exact y.2 i le_rfl

lemma rank_step [FiniteDimensional K E] (i : Fin n) :
    finrank K (cut b (i.val + 1)) = 1 + finrank K (cut b i.val) := by
  rw [← (proj b i).finrank_range_add_finrank_ker,
    LinearMap.range_eq_top.mpr (proj_surj b i),
    (proj_exact b i).linearMap_ker_eq,
    LinearMap.finrank_range_of_inj (Submodule.inclusion_injective _)]
  simp

variable (m : AdelicMetric G E)

lemma adapted {v : V} (hm : (m v).Nondegenerate) {ε : ℝ} (hε : 0 < ε) :
    ∃ a : Basis (Fin n) K E,
      InvariantTheory.Upper b a ∧ (∀ i, b.repr (a i) i = 1) ∧
      ∀ i, m v (a i) ≤ Real.exp (ε + cost b m i v) := by
  have step (i : Fin n) :
      ∃ x : E, (∀ j, i < j → b.repr x j = 0) ∧ b.repr x i = 1 ∧
        m v x ≤ Real.exp (ε + cost b m i v) := by
    have h : (m.sub (cut b (i.val + 1)) v).Nondegenerate :=
      hm.comp _ (Submodule.injective_subtype _)
    have hpos : 0 < line b m i v 1 :=
      (h.quotient (G.nonarch v) _ (proj_surj b i)).pos one_ne_zero
    obtain ⟨x, hx, hle⟩ := h.exists_lift (G.nonarch v) _ (proj_surj b i) 1 hε
    refine ⟨x, x.2, hx, ?_⟩
    rw [Real.exp_add, cost, Real.exp_log hpos]
    exact hle
  choose x hx diag hle using step
  have hd : b.det x = 1 := by
    have ht : (b.toMatrix x).BlockTriangular id := fun _ _ h => hx _ _ h
    rw [Basis.det_apply, Matrix.det_of_isUpperTriangular ht]
    simp [Basis.toMatrix_apply, diag]
  obtain ⟨li, sp⟩ := b.is_basis_iff_det.mpr (isUnit_iff_ne_zero.mpr (by rw [hd]; exact one_ne_zero))
  refine ⟨Basis.mk li sp.ge, ?_⟩
  rw [Basis.coe_mk]
  exact ⟨hx, diag, hle⟩

/-- Summation by parts. -/
lemma weight_bound (d : ℕ → ℝ) (hd : ∀ j, d j ≤ d n)
    (w : Fin n → ℝ) (hw : Monotone w) (a : ℝ) (ha : ∀ i, a ≤ w i) :
    ∑ i, w i * (d i.val - d (i.val + 1)) ≤ a * (d 0 - d n) := by
  induction n generalizing d a with
  | zero => simp
  | succ n ih =>
    rw [Fin.sum_univ_succ]
    calc
      _ ≤ w 0 * (d 0 - d 1) + w 0 * (d 1 - d (n + 1)) :=
        add_le_add le_rfl <| ih (fun j => d (j + 1)) (fun _ => hd _) (fun i => w i.succ)
          (fun _ _ h => hw (Fin.succ_le_succ_iff.mpr h)) _ (fun _ => hw (Fin.zero_le _))
      _ = w 0 * (d 0 - d (n + 1)) := by ring
      _ ≤ _ := mul_le_mul_of_nonpos_right (ha 0) (sub_nonpos.mpr (hd 0))

variable [FiniteDimensional K E]

lemma good_line (hm : m.Good) (i : Fin n) : (line b m i).Good :=
  (hm.sub _).quotient _ _

lemma integrable (hm : m.Good) (i : Fin n) :
    Integrable (cost b m i) G.μ :=
  (good_line b m hm i).integrable _

lemma degree_step (hm : m.Good) (i : Fin n) :
    (m.sub (cut b (i.val + 1))).deg =
      (m.sub (cut b i.val)).deg - ∫ v, cost b m i v ∂G.μ := by
  change _ = _ - ∫ v, Real.log (line b m i v 1) ∂G.μ
  rw [sub_eq_add_neg, ← deg_scalar _ (good_line b m hm i)]
  exact (hm.sub _).deg_exact _ _ (Submodule.inclusion_injective _) _ (proj_exact b i)

lemma weight_le (hm : m.Good) {r : ℝ} (hr : m.MinGE r)
    (w : Fin n → ℕ) (hw : Monotone w) :
    ∑ i, (w i : ℝ) * (∫ v, cost b m i v ∂G.μ) ≤ - ↑(∑ i, w i) * r := by
  let D (S : Submodule K E) := (m.sub S).deg - finrank K S * r
  let d j := D (cut b j)
  have hd j : d j ≤ d n := by
    unfold d
    rw [cut_n]
    unfold D
    rw [hm.deg_sub_top, finrank_top]
    linarith only [hr (cut b j)]
  rw [Nat.cast_sum, neg_mul, ← zero_sub, le_sub_iff_add_le, Finset.sum_mul,
    ← Finset.sum_add_distrib]
  have we := weight_bound d hd (fun i => (w i : ℝ)) (fun _ _ h => Nat.cast_le.mpr (hw h))
    0 (fun _ => Nat.cast_nonneg _)
  rw [zero_mul] at we
  refine le_trans (le_of_eq ?_) we
  refine Finset.sum_congr rfl fun i _ => ?_
  unfold d D
  rw [rank_step, degree_step b m hm, Nat.cast_add, Nat.cast_one]
  ring

end Flag

open Filter Topology

/-- The pointwise (local) estimate for the invariant. -/
lemma local_estimate
    {K : Type} [Field K] {V : Type} [MeasurableSpace V] {G : GloballyValuedField K V}
    {ι : Type} [Fintype ι] {E : ι → Type}
    [∀ i, AddCommGroup (E i)] [∀ i, Module K (E i)]
    {n : ι → ℕ} {t : MultilinearMap K E K}
    (c : InvariantTheory.Certificate n t) (m : ∀ i, AdelicMetric G (E i))
    (v : V) (g : ℝ)
    (hm : ∀ i, (m i v).Nondegenerate)
    (hg : ∀ x, G.abs v (t x) ≤ Real.exp g * ∏ i, m i v (x i)) :
    Real.log (G.abs v c.q) ≤
      c.m * g + ∑ i, ∑ j, c.w i j * Flag.cost (c.basis i) (m i) j v := by
  let f i j := Flag.cost (c.basis i) (m i) j v
  let R (ε : ℝ) := c.m * g + ∑ i, ∑ j, c.w i j * (ε + f i j)
  have hR : Continuous R := by unfold R; fun_prop
  suffices Real.log (G.abs v c.q) ≤ R 0 by simpa [R, f]
  apply ge_of_tendsto (x := 𝓝[>] (0 : ℝ)) ((hR.tendsto 0).mono_left nhdsWithin_le_nhds)
  filter_upwards [self_mem_nhdsWithin] with ε hε
  choose a upper diag hle using fun i =>
    Flag.adapted (c.basis i) (m i) (hm i) (show 0 < ε from hε)
  apply (Real.log_le_iff_le_exp ((G.abs v).pos c.q_ne)).mpr
  have h := c.le (G.abs v) (G.nonarch v) a upper
    (fun i j => Real.exp (ε + f i j)) (Real.exp g)
    (fun j => (hg _).trans (mul_le_mul_of_nonneg_left
      (Finset.prod_le_prod (fun _ _ => (m _ v).nonneg _) (fun _ _ => hle _ _))
      (Real.exp_pos _).le))
  unfold R
  rw [Real.exp_add]
  simpa [diag, Real.exp_sum, Real.exp_nat_mul] using h

theorem slopeInequality (git : InvariantTheory.TensorPrinciple) : SlopeInequality := by
  intro K _ _ V _ G ι _ E _ _ _ m hm r hr t ht g hg h
  obtain ⟨c⟩ := git.exists_cert (fun i => finrank K (E i)) (fun _ => rfl) ht
  let f i j v := c.w i j * Flag.cost (c.basis i) (m i) j v
  have hf i j : Integrable (f i j) G.μ := (Flag.integrable _ _ (hm i) j).const_mul _
  let F i v := ∑ j, f i j v
  have hF i : Integrable (F i) G.μ := integrable_finsetSum _ (fun j _ => hf i j)
  have hle i : (∫ v, F i v ∂G.μ) ≤ -(c.m : ℝ) * r i := by
    unfold F
    rw [integral_finsetSum _ (fun j _ => hf i j)]
    simpa only [f, integral_const_mul, c.w_sum] using
      Flag.weight_le (c.basis i) _ (hm i) (hr i) _ (c.w_mono i)
  have hs : Integrable (fun v => ∑ i, F i v) G.μ := integrable_finsetSum _ (fun i _ => hF i)
  have key : 0 ≤ c.m * (∫ v, g v ∂G.μ) + ∑ i, ∫ v, F i v ∂G.μ := by
    rw [← G.prod_eq c.q, ← integral_const_mul, ← integral_finsetSum _ (fun i _ => hF i),
      ← integral_add (hg.const_mul _) hs]
    refine integral_mono_ae (G.integrable _) ((hg.const_mul _).add hs) ?_
    filter_upwards [ae_all_iff.mpr (fun i => (hm i).ae_nd), h] with v hm hg
    exact local_estimate c m v (g v) hm hg
  apply le_of_mul_le_mul_left _ (show 0 < (c.m : ℝ) by exact_mod_cast c.m_pos)
  rw [← sub_nonneg, sub_eq_add_neg, ← neg_mul, Finset.mul_sum]
  exact key.trans (add_le_add le_rfl (Finset.sum_le_sum (fun i _ => hle i)))

end OAI.NumberTheory.Vojta.Geometry
end
end

section
-- module Solutions.OAIQ843VT.Vojta_Geometry_Slope_TangentTensorBound
attribute [-instance] _root_.AlgebraicGeometry.AffineSpace.instSmoothOverSchemeInferInstanceOverClass_solutions _root_.AlgebraicGeometry.IsSchemeTheoreticallyDominant.instToImage_solutions _root_.AlgebraicGeometry.Scheme.IdealSheafData.instIsReducedSubschemeVanishingIdeal_solutions _root_.AlgebraicGeometry.flat_fromSpecStalk _root_.DualNumber.localRing _root_.OAI.NumberTheory.Transcendence.Deep.instPreservesLimitsOfShapeArrowLeftFunc_solutions _root_.OAI.NumberTheory.Transcendence.Deep.instPreservesLimitsOfShapeArrowRightFunc_solutions
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

/-!
Tensor bound from invariant theory and dlog isometry.
-/

namespace OAI.NumberTheory.Vojta.Geometry

theorem tensorBound_s843_oai (git : InvariantTheory.TensorPrinciple) (iso : DlogIsometry) : TensorBound :=
  tensorReduction (slopeInequality git) (tangentBound_of_transfer iso)

end OAI.NumberTheory.Vojta.Geometry
end

theorem solution : type_of% @OAI.NumberTheory.Vojta.Geometry.tensorBound_s843_oai := @OAI.NumberTheory.Vojta.Geometry.tensorBound_s843_oai
