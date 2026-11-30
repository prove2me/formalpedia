-- Prove2me | solution 1 for MemOracleLB.Optimization.T33.random_projection_entropy
-- status  : ACCEPTED   (prove)
-- author  : @Shuze Chen
-- created : 2026-11-28T16:39:09.39498+00:00
-- url     : https://prove2.me/submissions/80621861-f812-4ca4-999f-afd9cdc30f35

import Mathlib
import Definitions.hex_12.hex_f7.Def_MemOracleLB_Optimization_Probability
import Theorems.hex_ef.hex_c8.Thm_SubdetDiameter_Gauss_stdGaussian_density
import Theorems.hex_d3.hex_94.Thm_MemOracleLB_Optimization_lemma_2_2
import Theorems.hex_80.hex_fa.Thm_MemOracleLB_Optimization_T33_exposed_entropy_eq
import Theorems.hex_9e.hex_e9.Thm_MemOracleLB_Optimization_T33_pi_centered_sq_le

open MeasureTheory ProbabilityTheory InformationTheory
open scoped ENNReal RealInnerProductSpace

namespace MemOracleLB.Optimization.T33RP
open MemOracleLB.Optimization

lemma stdGaussian_ac (d : ℕ) : stdGaussian (E d) ≪ volume := by
  rw [SubdetDiameter.Gauss.stdGaussian_density d]
  exact withDensity_absolutelyContinuous _ _

lemma ac_of_entropy {d : ℕ} (μ : Measure (E d)) (h : gaussianEntropy μ ≠ ⊤) : μ ≪ volume :=
  (klDiv_ne_top_iff.1 h).1.trans (stdGaussian_ac d)

lemma measurable_unit {n : ℕ} : Measurable (unit : E n → E n) := by
  unfold unit
  exact measurable_norm.inv.smul measurable_id

lemma norm_unit_le {n : ℕ} (v : E n) : ‖unit v‖ ≤ 1 := by
  rcases eq_or_ne v 0 with h | h
  · simp [unit, h]
  · simp [unit, norm_smul, h]

lemma coord_abs_le {n : ℕ} (y : E n) (j : Fin n) : |y j| ≤ ‖y‖ := by
  have := PiLp.norm_apply_le y j
  simpa [Real.norm_eq_abs] using this

lemma measurable_coord {n : ℕ} (j : Fin n) : Measurable (fun v : E n => v j) :=
  (EuclideanSpace.proj j : E n →L[ℝ] ℝ).continuous.measurable

noncomputable def phi {n : ℕ} (j k : Fin n) (y : E n) : ℝ := unit y j * unit y k

lemma measurable_phi {n : ℕ} (j k : Fin n) : Measurable (phi j k : E n → ℝ) :=
  ((measurable_coord j).comp measurable_unit).mul ((measurable_coord k).comp measurable_unit)

lemma abs_phi_le {n : ℕ} (j k : Fin n) (y : E n) : |phi j k y| ≤ 1 := by
  unfold phi
  rw [abs_mul]
  have h1 := (coord_abs_le (unit y) j).trans (norm_unit_le y)
  have h2 := (coord_abs_le (unit y) k).trans (norm_unit_le y)
  exact mul_le_one₀ h1 (abs_nonneg _) h2

lemma integrable_phi {n : ℕ} (j k : Fin n) (ν : Measure (E n)) [IsProbabilityMeasure ν] :
    Integrable (phi j k) ν :=
  Integrable.of_bound (measurable_phi j k).aestronglyMeasurable 1
    (Filter.Eventually.of_forall fun y => by rw [Real.norm_eq_abs]; exact abs_phi_le j k y)

lemma inner_sq_expand {n : ℕ} (u y : E n) :
    ⟪u, y⟫ ^ 2 = ∑ j, ∑ k, y j * y k * (u j * u k) := by
  rw [sq, PiLp.inner_apply, Finset.sum_mul_sum]
  refine Finset.sum_congr rfl fun j _ => Finset.sum_congr rfl fun k _ => ?_
  simp only [RCLike.inner_apply, conj_trivial]
  ring

lemma quad_abs_le {n : ℕ} (y : E n) (X : Fin n → Fin n → ℝ) :
    |∑ j, ∑ k, y j * y k * X j k| ≤ ‖y‖ ^ 2 * ∑ j, ∑ k, |X j k| := by
  rw [Finset.mul_sum]
  refine (Finset.abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum fun j _ => ?_)
  rw [Finset.mul_sum]
  refine (Finset.abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum fun k _ => ?_)
  rw [abs_mul, abs_mul, sq]
  have := coord_abs_le y j
  have := coord_abs_le y k
  have := abs_nonneg (X j k)
  have := abs_nonneg (y j)
  have := abs_nonneg (y k)
  gcongr

lemma inner_unit_sq_le {n : ℕ} (v y : E n) : ⟪unit v, y⟫ ^ 2 ≤ ‖y‖ ^ 2 := by
  have h1 := abs_real_inner_le_norm (unit v) y
  have h2 := norm_unit_le v
  have h3 : |⟪unit v, y⟫| ≤ ‖y‖ := h1.trans (by nlinarith [norm_nonneg y, norm_nonneg (unit v)])
  have h4 := abs_nonneg ⟪unit v, y⟫
  nlinarith [sq_abs ⟪unit v, y⟫]

lemma proj_sq {n : ℕ} (x y : E n) (hx : x ≠ 0) :
    ‖(ℝ ∙ x)ᗮ.orthogonalProjectionOnto y‖ ^ 2 = ‖y‖ ^ 2 - ⟪unit x, y⟫ ^ 2 := by
  have h := Submodule.norm_sq_eq_add_norm_sq_projection y (ℝ ∙ x)
  have h2 : ‖(ℝ ∙ x).orthogonalProjectionOnto y‖ = ‖(ℝ ∙ x).starProjection y‖ := by
    rw [Submodule.starProjection_apply]; rfl
  rw [h2, Submodule.starProjection_singleton, norm_smul] at h
  simp only [RCLike.ofReal_real_eq_id, id_eq] at h
  have hn : ‖x‖ ≠ 0 := norm_ne_zero_iff.2 hx
  have hu : ⟪unit x, y⟫ = ‖x‖⁻¹ * ⟪x, y⟫ := by simp [unit, real_inner_smul_left]
  rw [hu]
  have : (‖(⟪x, y⟫ / ((‖x‖ ^ 2 : ℝ) : ℝ))‖ * ‖x‖) ^ 2 = (‖x‖⁻¹ * ⟪x, y⟫) ^ 2 := by
    rw [Real.norm_eq_abs, mul_pow, sq_abs]; field_simp
  linarith

lemma perp_ne_bot {m : ℕ} (hm : 1 ≤ m) (x : E (m + 1)) : (ℝ ∙ x)ᗮ ≠ ⊥ := by
  intro h
  rw [Submodule.orthogonal_eq_bot_iff] at h
  have h1 := finrank_span_le_card (R := ℝ) ({x} : Set (E (m + 1)))
  rw [h, finrank_top, finrank_euclideanSpace_fin] at h1
  simp at h1
  omega

lemma integrand_nonneg {n : ℕ} (x y : E n) : 0 ≤ ‖x‖ ^ 2 - ⟪unit y, x⟫ ^ 2 := by
  have := inner_unit_sq_le y x
  linarith

lemma integrable_inner_sq {n : ℕ} (y : E n) (ν : Measure (E n)) [IsProbabilityMeasure ν] :
    Integrable (fun x => ⟪unit x, y⟫ ^ 2) ν :=
  Integrable.of_bound ((measurable_unit.inner measurable_const).pow_const 2).aestronglyMeasurable
    (‖y‖ ^ 2) (Filter.Eventually.of_forall fun x => by
      rw [Real.norm_eq_abs, abs_of_nonneg (sq_nonneg _)]; exact inner_unit_sq_le x y)

lemma Λ_nonneg {m : ℕ} (μ : Fin (m + 1) → Measure (E (m + 1))) (Λ : Fin (m + 1) → ℝ)
    (hΛ : ∀ (i : Fin (m + 1)) (x : E (m + 1)),
      (∑ r ∈ Finset.univ.erase i, ∫ y, (‖x‖ ^ 2 - ⟪unit y, x⟫ ^ 2) ∂(μ r)) / (m + 1) ≤
        Λ i * ‖x‖ ^ 2) (i : Fin (m + 1)) : 0 ≤ Λ i := by
  set y0 : E (m + 1) := EuclideanSpace.single 0 1
  have hy0 : ‖y0‖ = 1 := by simp [y0]
  have h := hΛ i y0
  rw [hy0] at h
  have : 0 ≤ (∑ r ∈ Finset.univ.erase i, ∫ y, (‖y0‖ ^ 2 - ⟪unit y, y0⟫ ^ 2) ∂(μ r)) / (m + 1) :=
    div_nonneg (Finset.sum_nonneg fun r _ => integral_nonneg fun y => integrand_nonneg y0 y)
      (by positivity)
  rw [hy0] at this
  linarith

/-! Selected coordinate products and their empirical deviations. -/

noncomputable def fsel {m N : ℕ} (i j k : Fin (m + 1)) (p : Fin (m + 1) × Fin N)
    (y : E (m + 1)) : ℝ :=
  if p.1 = i then 0 else phi j k y

lemma measurable_fsel {m N : ℕ} (i j k : Fin (m + 1)) (p : Fin (m + 1) × Fin N) :
    Measurable (fsel i j k p) := by
  by_cases h : p.1 = i
  · have : fsel (N := N) i j k p = fun _ => 0 := by funext y; simp [fsel, h]
    rw [this]; exact measurable_const
  · have : fsel (N := N) i j k p = phi j k := by funext y; simp [fsel, h]
    rw [this]; exact measurable_phi j k

lemma abs_fsel_le {m N : ℕ} (i j k : Fin (m + 1)) (p : Fin (m + 1) × Fin N) (y : E (m + 1)) :
    |fsel i j k p y| ≤ 1 := by
  unfold fsel
  split_ifs
  · simp
  · exact abs_phi_le j k y

lemma abs_integral_fsel_le {m N : ℕ} (i j k : Fin (m + 1)) (p : Fin (m + 1) × Fin N)
    (ν : Measure (E (m + 1))) [IsProbabilityMeasure ν] : |∫ y, fsel i j k p y ∂ν| ≤ 1 := by
  calc |∫ y, fsel i j k p y ∂ν| = ‖∫ y, fsel i j k p y ∂ν‖ := rfl
    _ ≤ 1 := by
      refine norm_integral_le_of_norm_le_const (C := 1)
        (Filter.Eventually.of_forall fun y => ?_) |>.trans (by simp)
      exact abs_fsel_le i j k p y

noncomputable def Dev {m N : ℕ} (μ : Fin (m + 1) → Measure (E (m + 1))) (i j k : Fin (m + 1))
    (z : Fin (m + 1) × Fin N → E (m + 1)) : ℝ :=
  (1 / N : ℝ) * ∑ p, (fsel i j k p (z p) - ∫ y, fsel i j k p y ∂(μ p.1))

noncomputable def Fdev {m N : ℕ} (μ : Fin (m + 1) → Measure (E (m + 1))) (t : ℝ)
    (i : Fin (m + 1)) (z : Fin (m + 1) × Fin N → E (m + 1)) : ℝ :=
  (1 / (m + 1 : ℝ)) * ∑ j, ∑ k, ((Dev μ i j k z) ^ 2 / t + t) / 2

lemma abs_le_amgm (D t : ℝ) (ht : 0 < t) : |D| ≤ (D ^ 2 / t + t) / 2 := by
  have : (D ^ 2 / t + t) / 2 = (D ^ 2 + t ^ 2) / (2 * t) := by field_simp
  rw [this, le_div_iff₀ (by positivity)]
  nlinarith [sq_nonneg (|D| - t), sq_abs D]

lemma Fdev_nonneg {m N : ℕ} (μ : Fin (m + 1) → Measure (E (m + 1))) (t : ℝ) (ht : 0 < t)
    (i : Fin (m + 1)) (z : Fin (m + 1) × Fin N → E (m + 1)) : 0 ≤ Fdev μ t i z := by
  unfold Fdev
  refine mul_nonneg (by positivity) (Finset.sum_nonneg fun j _ => Finset.sum_nonneg fun k _ => ?_)
  positivity

lemma sum_ite_ne {m : ℕ} (i : Fin (m + 1)) (f : Fin (m + 1) → ℝ) :
    ∑ r, (if r = i then 0 else f r) = ∑ r ∈ Finset.univ.erase i, f r := by
  have h : ∀ r, (if r = i then 0 else f r) = f r - (if r = i then f r else 0) := by
    intro r; split_ifs <;> simp
  rw [Finset.sum_congr rfl fun r _ => h r, Finset.sum_sub_distrib,
    Finset.sum_erase_eq_sub (Finset.mem_univ i)]
  simp only [Finset.sum_ite_eq', Finset.mem_univ, if_true]

/-- Deterministic projection-sum bound: the empirical projection sum is controlled by `Λ i`
plus the empirical deviation. -/
lemma key_A {m N : ℕ} (hN : 0 < N) (μ : Fin (m + 1) → Measure (E (m + 1)))
    (hμ : ∀ i, IsProbabilityMeasure (μ i)) (Λ : Fin (m + 1) → ℝ)
    (hΛ : ∀ (i : Fin (m + 1)) (x : E (m + 1)),
      (∑ r ∈ Finset.univ.erase i, ∫ y, (‖x‖ ^ 2 - ⟪unit y, x⟫ ^ 2) ∂(μ r)) / (m + 1) ≤
        Λ i * ‖x‖ ^ 2)
    (t : ℝ) (ht : 0 < t) (i : Fin (m + 1)) (z : Fin (m + 1) × Fin N → E (m + 1))
    (y : E (m + 1)) :
    ∑ p : Fin (m + 1) × Fin N, (if p.1 = i then 0 else ‖y‖ ^ 2 - ⟪unit (z p), y⟫ ^ 2)
      ≤ ((m + 1) * N) * ((Λ i + Fdev μ t i z) * ‖y‖ ^ 2) := by
  classical
  set Q : Fin (m + 1) → ℝ := fun r => ∫ x, (‖y‖ ^ 2 - ⟪unit x, y⟫ ^ 2) ∂(μ r) with hQdef
  set c : Fin (m + 1) → Fin (m + 1) → Fin (m + 1) → ℝ := fun r j k => ∫ x, phi j k x ∂(μ r)
  have hQ : ∀ r, Q r = ‖y‖ ^ 2 - ∑ j, ∑ k, y j * y k * c r j k := by
    intro r
    simp only [hQdef]
    rw [integral_sub (integrable_const _) (integrable_inner_sq y (μ r)), integral_const]
    simp only [probReal_univ, smul_eq_mul, one_mul]
    congr 1
    have hexp : (fun x => ⟪unit x, y⟫ ^ 2) = fun x => ∑ j, ∑ k, y j * y k * phi j k x := by
      funext x; rw [inner_sq_expand]; rfl
    rw [hexp, integral_finset_sum _ (fun j _ => integrable_finset_sum _
      (fun k _ => (integrable_phi j k (μ r)).const_mul _))]
    refine Finset.sum_congr rfl fun j _ => ?_
    rw [integral_finset_sum _ (fun k _ => (integrable_phi j k (μ r)).const_mul _)]
    refine Finset.sum_congr rfl fun k _ => ?_
    rw [integral_const_mul]
  have hpt : ∀ p : Fin (m + 1) × Fin N,
      (if p.1 = i then 0 else ‖y‖ ^ 2 - ⟪unit (z p), y⟫ ^ 2) =
        (if p.1 = i then 0 else Q p.1) -
          ∑ j, ∑ k, y j * y k * (fsel i j k p (z p) - ∫ x, fsel i j k p x ∂(μ p.1)) := by
    intro p
    by_cases h : p.1 = i
    · simp [fsel, h]
    · simp only [fsel, h, if_false]
      rw [hQ, inner_sq_expand]
      simp only [mul_sub, Finset.sum_sub_distrib, phi, c]
      ring
  have hNr : (N : ℝ) ≠ 0 := by exact_mod_cast hN.ne'
  have hswap : ∑ p : Fin (m + 1) × Fin N,
      ∑ j, ∑ k, y j * y k * (fsel i j k p (z p) - ∫ x, fsel i j k p x ∂(μ p.1)) =
        N * ∑ j, ∑ k, y j * y k * Dev μ i j k z := by
    rw [Finset.sum_comm, Finset.mul_sum]
    refine Finset.sum_congr rfl fun j _ => ?_
    rw [Finset.sum_comm, Finset.mul_sum]
    refine Finset.sum_congr rfl fun k _ => ?_
    rw [← Finset.mul_sum]
    simp only [Dev]
    field_simp
  have hW : ∑ p : Fin (m + 1) × Fin N, (if p.1 = i then 0 else Q p.1) =
      N * ∑ r, (if r = i then 0 else Q r) := by
    rw [Fintype.sum_prod_type, Finset.mul_sum]
    refine Finset.sum_congr rfl fun r _ => ?_
    simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
  rw [Finset.sum_congr rfl fun p _ => hpt p, Finset.sum_sub_distrib, hW, hswap, sum_ite_ne]
  have h1 : ∑ r ∈ Finset.univ.erase i, Q r ≤ (m + 1) * (Λ i * ‖y‖ ^ 2) := by
    have := hΛ i y
    rw [div_le_iff₀ (by positivity)] at this
    linarith
  have h2 : -(∑ j, ∑ k, y j * y k * Dev μ i j k z) ≤ (m + 1) * (Fdev μ t i z * ‖y‖ ^ 2) := by
    have hq := quad_abs_le y (fun j k => Dev μ i j k z)
    have hF : ∑ j, ∑ k, |Dev μ i j k z| ≤ (m + 1) * Fdev μ t i z := by
      unfold Fdev
      rw [← mul_assoc, mul_one_div_cancel (by positivity), one_mul]
      exact Finset.sum_le_sum fun j _ => Finset.sum_le_sum fun k _ => abs_le_amgm _ t ht
    have := neg_le_abs (∑ j, ∑ k, y j * y k * Dev μ i j k z)
    have h3 : ‖y‖ ^ 2 * ∑ j, ∑ k, |Dev μ i j k z| ≤ ‖y‖ ^ 2 * ((m + 1) * Fdev μ t i z) :=
      mul_le_mul_of_nonneg_left hF (by positivity)
    linarith
  have hN0 : (0 : ℝ) ≤ N := by positivity
  nlinarith [mul_le_mul_of_nonneg_left h1 hN0, mul_le_mul_of_nonneg_left h2 hN0]

/-! Probabilistic part. -/

lemma measurable_Dev {m N : ℕ} (μ : Fin (m + 1) → Measure (E (m + 1))) (i j k : Fin (m + 1)) :
    Measurable (Dev (N := N) μ i j k) := by
  unfold Dev
  exact (Finset.measurable_sum _ fun p _ =>
    ((measurable_fsel i j k p).comp (measurable_pi_apply p)).sub_const _).const_mul _

lemma abs_Dev_le {m N : ℕ} (hN : 0 < N) (μ : Fin (m + 1) → Measure (E (m + 1)))
    (hμ : ∀ i, IsProbabilityMeasure (μ i)) (i j k : Fin (m + 1))
    (z : Fin (m + 1) × Fin N → E (m + 1)) : |Dev μ i j k z| ≤ 2 * (m + 1) := by
  unfold Dev
  have hNr : (0 : ℝ) < N := by exact_mod_cast hN
  rw [abs_mul, abs_of_pos (by positivity)]
  have h : |∑ p : Fin (m + 1) × Fin N, (fsel i j k p (z p) - ∫ y, fsel i j k p y ∂(μ p.1))|
      ≤ ∑ _p : Fin (m + 1) × Fin N, (2 : ℝ) := by
    refine (Finset.abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum fun p _ => ?_)
    have := abs_fsel_le i j k p (z p)
    have := abs_integral_fsel_le i j k p (μ p.1)
    have := abs_sub (fsel i j k p (z p)) (∫ y, fsel i j k p y ∂(μ p.1))
    linarith
  simp only [Finset.sum_const, Finset.card_univ, Fintype.card_prod, Fintype.card_fin,
    nsmul_eq_mul] at h
  push_cast at h
  calc 1 / (N : ℝ) * |∑ p : Fin (m + 1) × Fin N, _| ≤ 1 / N * ((m + 1) * N * 2) :=
        mul_le_mul_of_nonneg_left h (by positivity)
    _ = 2 * (m + 1) := by field_simp

lemma integrable_Dev_sq {m N : ℕ} (hN : 0 < N) (μ : Fin (m + 1) → Measure (E (m + 1)))
    (hμ : ∀ i, IsProbabilityMeasure (μ i)) (i j k : Fin (m + 1)) :
    Integrable (fun z => (Dev (N := N) μ i j k z) ^ 2)
      (Measure.pi fun p : Fin (m + 1) × Fin N => μ p.1) := by
  haveI := hμ
  refine Integrable.of_bound ((measurable_Dev μ i j k).pow_const 2).aestronglyMeasurable
    ((2 * (m + 1)) ^ 2) (Filter.Eventually.of_forall fun z => ?_)
  rw [Real.norm_eq_abs, abs_pow]
  have := abs_Dev_le hN μ hμ i j k z
  exact pow_le_pow_left₀ (abs_nonneg _) this 2

lemma integral_Dev_sq_le {m N : ℕ} (hN : 0 < N) (μ : Fin (m + 1) → Measure (E (m + 1)))
    (hμ : ∀ i, IsProbabilityMeasure (μ i)) (i j k : Fin (m + 1)) :
    ∫ z, (Dev (N := N) μ i j k z) ^ 2 ∂(Measure.pi fun p : Fin (m + 1) × Fin N => μ p.1)
      ≤ (m + 1) / N := by
  haveI := hμ
  have hNr : (0 : ℝ) < N := by exact_mod_cast hN
  have h := T33.pi_centered_sq_le (fun p : Fin (m + 1) × Fin N => μ p.1)
    (fun p => fsel i j k p) (fun p => measurable_fsel i j k p) (fun p y => abs_fsel_le i j k p y)
  simp only [Fintype.card_prod, Fintype.card_fin] at h
  have heq : (fun z => (Dev (N := N) μ i j k z) ^ 2) = fun z =>
      (1 / (N : ℝ)) ^ 2 * (∑ p : Fin (m + 1) × Fin N,
        (fsel i j k p (z p) - ∫ y, fsel i j k p y ∂(μ p.1))) ^ 2 := by
    funext z; simp only [Dev, mul_pow]
  rw [heq, integral_const_mul]
  calc (1 / (N : ℝ)) ^ 2 * ∫ z, (∑ p : Fin (m + 1) × Fin N,
        (fsel i j k p (z p) - ∫ y, fsel i j k p y ∂(μ p.1))) ^ 2
          ∂(Measure.pi fun p : Fin (m + 1) × Fin N => μ p.1)
      ≤ (1 / (N : ℝ)) ^ 2 * (((m + 1) * N : ℕ) : ℝ) :=
        mul_le_mul_of_nonneg_left h (by positivity)
    _ = (m + 1) / N := by push_cast; field_simp

lemma integrable_Fdev {m N : ℕ} (hN : 0 < N) (μ : Fin (m + 1) → Measure (E (m + 1)))
    (hμ : ∀ i, IsProbabilityMeasure (μ i)) (t : ℝ) (i : Fin (m + 1)) :
    Integrable (Fdev (N := N) μ t i) (Measure.pi fun p : Fin (m + 1) × Fin N => μ p.1) := by
  haveI := hμ
  unfold Fdev
  exact (integrable_finset_sum _ fun j _ => integrable_finset_sum _ fun k _ =>
    (((integrable_Dev_sq hN μ hμ i j k).div_const t).add (integrable_const t)).div_const 2).const_mul _

lemma integral_Fdev_le {m N : ℕ} (hN : 0 < N) (μ : Fin (m + 1) → Measure (E (m + 1)))
    (hμ : ∀ i, IsProbabilityMeasure (μ i)) (t : ℝ) (ht : 0 < t) (i : Fin (m + 1)) :
    ∫ z, Fdev (N := N) μ t i z ∂(Measure.pi fun p : Fin (m + 1) × Fin N => μ p.1)
      ≤ (1 / (m + 1 : ℝ)) * ((m + 1) * (m + 1)) * (((m + 1) / N / t + t) / 2) := by
  haveI := hμ
  have hint : ∀ j k, Integrable (fun z => ((Dev (N := N) μ i j k z) ^ 2 / t + t) / 2)
      (Measure.pi fun p : Fin (m + 1) × Fin N => μ p.1) := fun j k =>
    (((integrable_Dev_sq hN μ hμ i j k).div_const t).add (integrable_const t)).div_const 2
  unfold Fdev
  rw [integral_const_mul, integral_finset_sum _ fun j _ => integrable_finset_sum _ fun k _ =>
    hint j k]
  rw [mul_assoc]
  refine mul_le_mul_of_nonneg_left ?_ (by positivity)
  have hb : ∀ j k : Fin (m + 1), ∫ z, ((Dev (N := N) μ i j k z) ^ 2 / t + t) / 2
      ∂(Measure.pi fun p : Fin (m + 1) × Fin N => μ p.1) ≤ ((m + 1) / N / t + t) / 2 := by
    intro j k
    rw [integral_div, integral_add ((integrable_Dev_sq hN μ hμ i j k).div_const t)
      (integrable_const t), integral_div, integral_const]
    simp only [probReal_univ, smul_eq_mul, one_mul]
    have := integral_Dev_sq_le hN μ hμ i j k
    gcongr
  calc ∑ j, ∫ z, ∑ k, ((Dev (N := N) μ i j k z) ^ 2 / t + t) / 2
        ∂(Measure.pi fun p : Fin (m + 1) × Fin N => μ p.1)
      = ∑ j : Fin (m + 1), ∑ k : Fin (m + 1), ∫ z, ((Dev (N := N) μ i j k z) ^ 2 / t + t) / 2
        ∂(Measure.pi fun p : Fin (m + 1) × Fin N => μ p.1) := by
        refine Finset.sum_congr rfl fun j _ => ?_
        rw [integral_finset_sum _ fun k _ => hint j k]
    _ ≤ ∑ _j : Fin (m + 1), ∑ _k : Fin (m + 1), ((m + 1) / N / t + t) / 2 :=
        Finset.sum_le_sum fun j _ => Finset.sum_le_sum fun k _ => hb j k
    _ = ((m + 1) * (m + 1)) * (((m + 1) / N / t + t) / 2) := by
        simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
        push_cast; ring

end MemOracleLB.Optimization.T33RP

open MemOracleLB.Optimization MemOracleLB.Optimization.T33RP in
theorem solution {m : ℕ} (hm : 1 ≤ m) (μ : Fin (m + 1) → Measure (E (m + 1)))
    (hμ : ∀ i, IsProbabilityMeasure (μ i)) (hK : ∀ i, gaussianEntropy (μ i) ≠ ⊤)
    (Λ : Fin (m + 1) → ℝ)
    (hΛ : ∀ (i : Fin (m + 1)) (x : E (m + 1)),
      (∑ r ∈ Finset.univ.erase i, ∫ y, (‖x‖ ^ 2 - ⟪unit y, x⟫ ^ 2) ∂(μ r)) / (m + 1) ≤
        Λ i * ‖x‖ ^ 2)
    (g : Fin (m + 1) → E (m + 1) → ℝ) (hg : ∀ r, Integrable (g r) (μ r))
    (a : ℝ) (ha : 0 ≤ a) (η : ℝ) (hη : 0 < η) :
    ∃ (r : Fin (m + 1)) (x : E (m + 1)), x ≠ 0 ∧
      g r x + a * ∑ j, (gaussianEntropy (exposedLaws μ r x j)).toReal ≤
        (∑ r, ∫ y, g r y ∂(μ r)) / (m + 1) +
          a * ∑ i, Λ i * (gaussianEntropy (μ i)).toReal + η := by
  classical
  haveI := hμ
  set K : Fin (m + 1) → ℝ := fun i => (gaussianEntropy (μ i)).toReal with hKdef
  have hK0 : ∀ i, 0 ≤ K i := fun i => ENNReal.toReal_nonneg
  set S := ∑ i, K i with hSdef
  have hS0 : 0 ≤ S := Finset.sum_nonneg fun i _ => hK0 i
  set M : ℝ := (m + 1 : ℝ) with hMdef
  have hM : 0 < M := by positivity
  set δ := η / (a * S + 1) with hδdef
  have haS : 0 ≤ a * S := mul_nonneg ha hS0
  have hδ : 0 < δ := div_pos hη (by linarith)
  set η' := δ / 2 with hη'def
  have hη' : 0 < η' := by positivity
  set t := δ / (2 * M) with htdef
  have ht : 0 < t := by positivity
  obtain ⟨N, hN0, hNbig⟩ : ∃ N : ℕ, 0 < N ∧ 4 * M ^ 3 / δ ^ 2 ≤ N :=
    ⟨⌈4 * M ^ 3 / δ ^ 2⌉₊ + 1, by omega, by
      push_cast; linarith [Nat.le_ceil (4 * M ^ 3 / δ ^ 2)]⟩
  have hNr : (0 : ℝ) < N := by exact_mod_cast hN0
  set P := Measure.pi fun p : Fin (m + 1) × Fin N => μ p.1 with hPdef
  have hmp : ∀ p : Fin (m + 1) × Fin N, MeasurePreserving (fun z : Fin (m + 1) × Fin N →
      E (m + 1) => z p) P (μ p.1) := fun p => measurePreserving_eval _ p
  -- the deviation integral is small
  have hFsmall : ∀ i, ∫ z, Fdev μ t i z ∂P ≤ δ / 2 := by
    intro i
    refine (integral_Fdev_le hN0 μ hμ t ht i).trans ?_
    have hexpr : (1 / (m + 1 : ℝ)) * ((m + 1) * (m + 1)) * (((m + 1) / N / t + t) / 2)
        = M ^ 3 / (N * δ) + δ / 4 := by
      rw [htdef, ← hMdef]; field_simp; ring
    rw [hexpr]
    have h1 : M ^ 3 / (N * δ) ≤ δ / 4 := by
      rw [div_le_iff₀ (by positivity)]
      have := (div_le_iff₀ (by positivity : (0 : ℝ) < δ ^ 2)).1 hNbig
      nlinarith
    linarith
  -- the averaged bound
  set B : (Fin (m + 1) × Fin N → E (m + 1)) → ℝ := fun z =>
    (1 / (M * N)) * ∑ p : Fin (m + 1) × Fin N, g p.1 (z p) +
      a * ∑ i, (Λ i + Fdev μ t i z + η') * K i with hBdef
  have hgint : ∀ p : Fin (m + 1) × Fin N, Integrable (fun z => g p.1 (z p)) P := fun p =>
    (hmp p).integrable_comp_of_integrable (hg p.1)
  have hgI : ∀ p : Fin (m + 1) × Fin N, ∫ z, g p.1 (z p) ∂P = ∫ y, g p.1 y ∂(μ p.1) := by
    intro p
    rw [← (hmp p).map_eq, integral_map (hmp p).measurable.aemeasurable]
    rw [(hmp p).map_eq]; exact (hg p.1).aestronglyMeasurable
  have hFint : ∀ i, Integrable (Fdev μ t i) P := fun i => integrable_Fdev hN0 μ hμ t i
  have hterm : ∀ i, Integrable (fun z => (Λ i + Fdev μ t i z + η') * K i) P := fun i =>
    (((integrable_const (Λ i)).add (hFint i)).add (integrable_const η')).mul_const (K i)
  have hBint : Integrable B P :=
    ((integrable_finset_sum _ fun p _ => hgint p).const_mul _).add
      ((integrable_finset_sum _ fun i _ => hterm i).const_mul a)
  have hBI : ∫ z, B z ∂P ≤ (∑ r, ∫ y, g r y ∂(μ r)) / (m + 1) +
      a * ∑ i, Λ i * K i + η := by
    rw [hBdef, integral_add ((integrable_finset_sum _ fun p _ => hgint p).const_mul _)
      ((integrable_finset_sum _ fun i _ => hterm i).const_mul a),
      integral_const_mul, integral_const_mul, integral_finset_sum _ fun p _ => hgint p,
      integral_finset_sum _ fun i _ => hterm i]
    have hg1 : ∑ p : Fin (m + 1) × Fin N, ∫ z, g p.1 (z p) ∂P = N * ∑ r, ∫ y, g r y ∂(μ r) := by
      rw [Finset.sum_congr rfl fun p _ => hgI p, Fintype.sum_prod_type, Finset.mul_sum]
      refine Finset.sum_congr rfl fun r _ => ?_
      simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
    have hg2 : ∀ i, ∫ z, (Λ i + Fdev μ t i z + η') * K i ∂P ≤ Λ i * K i + δ * K i := by
      intro i
      have hA : Integrable (fun z => Λ i + Fdev μ t i z) P := (integrable_const _).add (hFint i)
      rw [integral_mul_const, integral_add hA (integrable_const _),
        integral_add (integrable_const _) (hFint i), integral_const, integral_const]
      simp only [probReal_univ, smul_eq_mul, one_mul]
      have := hFsmall i
      have := hK0 i
      nlinarith
    have hg3 : a * ∑ i, ∫ z, (Λ i + Fdev μ t i z + η') * K i ∂P ≤
        a * ∑ i, Λ i * K i + a * (δ * S) := by
      have h0 : ∑ i, ∫ z, (Λ i + Fdev μ t i z + η') * K i ∂P ≤
          ∑ i, Λ i * K i + δ * S := by
        rw [hSdef, Finset.mul_sum, ← Finset.sum_add_distrib]
        exact Finset.sum_le_sum fun i _ => hg2 i
      have := mul_le_mul_of_nonneg_left h0 ha
      rw [mul_add] at this
      linarith
    have hδS : a * (δ * S) ≤ η := by
      rw [hδdef, show a * (η / (a * S + 1) * S) = η * (a * S / (a * S + 1)) by ring]
      have : a * S / (a * S + 1) ≤ 1 := by rw [div_le_one (by linarith)]; linarith
      nlinarith
    rw [hg1]
    have : 1 / (M * N) * (N * ∑ r, ∫ y, g r y ∂(μ r)) = (∑ r, ∫ y, g r y ∂(μ r)) / (m + 1) := by
      rw [hMdef]; field_simp
    linarith
  -- avoid the null set where some sample vanishes
  set Bad : Set (Fin (m + 1) × Fin N → E (m + 1)) := ⋃ p, (fun z => z p) ⁻¹' {0} with hBad
  have hBad0 : P Bad = 0 := by
    refine measure_iUnion_null fun p => ?_
    rw [(hmp p).measure_preimage (measurableSet_singleton 0).nullMeasurableSet]
    exact (ac_of_entropy _ (hK p.1)) (measure_singleton 0)
  obtain ⟨z, hzBad, hzB⟩ := exists_notMem_null_le_integral hBint hBad0
  have hz : ∀ p, z p ≠ 0 := by
    intro p hp; apply hzBad; rw [hBad]; exact Set.mem_iUnion.2 ⟨p, hp⟩
  -- Brascamp–Lieb for each row law
  set KL : Fin (m + 1) → E (m + 1) → ℝ≥0∞ := fun (i : Fin (m + 1)) (x : E (m + 1)) =>
    klDiv ((μ i).map (ℝ ∙ x)ᗮ.orthogonalProjectionOnto) (stdGaussian (ℝ ∙ x)ᗮ) with hKLdef
  have hBL : ∀ i, ∑ p : Fin (m + 1) × Fin N, (if p.1 = i then 0 else (KL i (z p)).toReal)
      ≤ (M * N) * ((Λ i + Fdev μ t i z + η') * K i) := by
    intro i
    have hΛi := Λ_nonneg μ Λ hΛ i
    have hFi := Fdev_nonneg μ t ht i z
    have hpos : 0 < Λ i + Fdev μ t i z + η' := by linarith
    set w := 1 / (M * N * (Λ i + Fdev μ t i z + η')) with hwdef
    have hw : 0 < w := by positivity
    set cw : Fin (m + 1) × Fin N → ℝ := fun p => if p.1 = i then 0 else w with hcwdef
    have hcw0 : ∀ p, 0 ≤ cw p := fun p => by simp only [hcwdef]; split_ifs <;> linarith
    let e := (finProdFinEquiv : Fin (m + 1) × Fin N ≃ Fin ((m + 1) * N))
    have hproj : ∀ y : E (m + 1), ∑ s, cw (e.symm s) *
        ‖(ℝ ∙ z (e.symm s))ᗮ.orthogonalProjectionOnto y‖ ^ 2 ≤ ‖y‖ ^ 2 := by
      intro y
      have hre : ∑ s, cw (e.symm s) * ‖(ℝ ∙ z (e.symm s))ᗮ.orthogonalProjectionOnto y‖ ^ 2 =
          ∑ p, cw p * ‖(ℝ ∙ z p)ᗮ.orthogonalProjectionOnto y‖ ^ 2 :=
        e.symm.sum_comp (fun p => cw p * ‖(ℝ ∙ z p)ᗮ.orthogonalProjectionOnto y‖ ^ 2)
      rw [hre]
      have h2 : ∑ p, cw p * ‖(ℝ ∙ z p)ᗮ.orthogonalProjectionOnto y‖ ^ 2 =
          w * ∑ p : Fin (m + 1) × Fin N, (if p.1 = i then 0 else ‖y‖ ^ 2 - ⟪unit (z p), y⟫ ^ 2) := by
        rw [Finset.mul_sum]
        refine Finset.sum_congr rfl fun p _ => ?_
        simp only [hcwdef]
        split_ifs
        · simp
        · rw [proj_sq _ _ (hz p)]
      rw [h2]
      have hA := key_A hN0 μ hμ Λ hΛ t ht i z y
      have h3 : w * (((m + 1) * N) * ((Λ i + Fdev μ t i z) * ‖y‖ ^ 2)) ≤ ‖y‖ ^ 2 := by
        have : w * (((m + 1) * N) * ((Λ i + Fdev μ t i z) * ‖y‖ ^ 2)) =
            (Λ i + Fdev μ t i z) / (Λ i + Fdev μ t i z + η') * ‖y‖ ^ 2 := by
          rw [hwdef, hMdef]; field_simp
        rw [this]
        refine mul_le_of_le_one_left (by positivity) ?_
        rw [div_le_one hpos]; linarith
      exact (mul_le_mul_of_nonneg_left hA hw.le).trans h3
    have hBLi := lemma_2_2 (d := m + 1) (N := (m + 1) * N)
      (fun s => (ℝ ∙ z (e.symm s))ᗮ) (fun s => perp_ne_bot hm _)
      (fun s => cw (e.symm s)) (fun s => hcw0 _) hproj (μ i) (hK i)
    have hre2 : ∑ s, ENNReal.ofReal (cw (e.symm s)) * KL i (z (e.symm s)) =
        ∑ p, ENNReal.ofReal (cw p) * KL i (z p) :=
      e.symm.sum_comp (fun p => ENNReal.ofReal (cw p) * KL i (z p))
    have hsumE : ∑ p, ENNReal.ofReal (cw p) * KL i (z p) ≤ gaussianEntropy (μ i) := by
      rw [← hre2]; exact hBLi
    have hne : ∀ p, ENNReal.ofReal (cw p) * KL i (z p) ≠ ⊤ := fun p =>
      ENNReal.sum_ne_top.1 (ne_top_of_le_ne_top (hK i) hsumE) p (Finset.mem_univ p)
    have hreal := ENNReal.toReal_mono (hK i) hsumE
    rw [ENNReal.toReal_sum (fun p _ => hne p)] at hreal
    simp only [ENNReal.toReal_mul, ENNReal.toReal_ofReal (hcw0 _)] at hreal
    have h4 : ∑ p, cw p * (KL i (z p)).toReal =
        w * ∑ p : Fin (m + 1) × Fin N, (if p.1 = i then 0 else (KL i (z p)).toReal) := by
      rw [Finset.mul_sum]
      refine Finset.sum_congr rfl fun p _ => ?_
      simp only [hcwdef]
      split_ifs <;> simp
    rw [h4] at hreal
    have h5 : (M * N) * ((Λ i + Fdev μ t i z + η') * K i) = K i / w := by
      rw [hwdef]; field_simp
    rw [h5, le_div_iff₀ hw]
    linarith
  -- choose the best sample
  set target := (∑ r, ∫ y, g r y ∂(μ r)) / (m + 1) + a * ∑ i, Λ i * K i + η with htarget
  set T : Fin (m + 1) × Fin N → ℝ := fun p =>
    g p.1 (z p) + a * ∑ i, (if p.1 = i then 0 else (KL i (z p)).toReal) with hTdef
  have hsumT : ∑ p, T p ≤ ∑ _p : Fin (m + 1) × Fin N, target := by
    have h1 : ∑ p, T p = ∑ p : Fin (m + 1) × Fin N, g p.1 (z p) +
        a * ∑ i, ∑ p : Fin (m + 1) × Fin N, (if p.1 = i then 0 else (KL i (z p)).toReal) := by
      simp only [hTdef]
      rw [Finset.sum_add_distrib, ← Finset.mul_sum, Finset.sum_comm]
    have h2 : a * ∑ i, ∑ p : Fin (m + 1) × Fin N, (if p.1 = i then 0 else (KL i (z p)).toReal)
        ≤ a * ∑ i, (M * N) * ((Λ i + Fdev μ t i z + η') * K i) :=
      mul_le_mul_of_nonneg_left (Finset.sum_le_sum fun i _ => hBL i) ha
    have h3 : ∑ p : Fin (m + 1) × Fin N, g p.1 (z p) +
        a * ∑ i, (M * N) * ((Λ i + Fdev μ t i z + η') * K i) = (M * N) * B z := by
      rw [hBdef, ← Finset.mul_sum]
      field_simp
    have h4 : (M * N) * B z ≤ (M * N) * target :=
      mul_le_mul_of_nonneg_left (hzB.trans hBI) (by positivity)
    have h5 : ∑ _p : Fin (m + 1) × Fin N, target = (M * N) * target := by
      simp only [Finset.sum_const, Finset.card_univ, Fintype.card_prod, Fintype.card_fin,
        nsmul_eq_mul]
      push_cast; rw [hMdef]
    rw [h1, h5]
    linarith
  have hne : (Finset.univ : Finset (Fin (m + 1) × Fin N)).Nonempty :=
    ⟨(⟨0, by omega⟩, ⟨0, hN0⟩), Finset.mem_univ _⟩
  obtain ⟨p, -, hp⟩ := Finset.exists_le_of_sum_le hne hsumT
  refine ⟨p.1, z p, hz p, ?_⟩
  have hexp : ∑ j, (gaussianEntropy (exposedLaws μ p.1 (z p) j)).toReal =
      ∑ i, (if p.1 = i then 0 else (KL i (z p)).toReal) := by
    rw [Fin.sum_univ_succAbove _ p.1]
    simp only [ite_true, eq_self_iff_true, if_true, zero_add]
    refine Finset.sum_congr rfl fun j _ => ?_
    rw [if_neg (Fin.succAbove_ne p.1 j).symm]
    show (gaussianEntropy ((μ (p.1.succAbove j)).map (perpendicularCoordinates (z p)))).toReal = _
    rw [T33.exposed_entropy_eq (μ (p.1.succAbove j)) (z p) (hz p)]
  rw [hexp]
  exact hp
