-- Prove2me | solution 1 for UniformKIV.zaitsev_lemma_2_1
-- status  : ACCEPTED   (prove)
-- author  : @Shuze Chen
-- created : 2026-12-19T10:19:40.069316+00:00
-- url     : https://prove2.me/submissions/846c5790-5972-4fa6-8513-df44657c5299

import Mathlib
import Definitions.hex_83.hex_10.Def_UniformKIV_conjugateLaw

open MeasureTheory UniformKIV

namespace Z21

lemma intg {k : ℕ} {ν : Measure (EuclideanSpace ℝ (Fin k))} [IsFiniteMeasure ν] {a : ℝ}
    (hb : ∀ᵐ y ∂ν, ‖y‖ ≤ a) {F : Type*} [NormedAddCommGroup F]
    {f : EuclideanSpace ℝ (Fin k) → F} (hf : Continuous f) : Integrable f ν := by
  obtain ⟨C, hC⟩ := (isCompact_closedBall (0 : EuclideanSpace ℝ (Fin k)) a).exists_bound_of_continuousOn
    hf.continuousOn
  exact Integrable.of_bound hf.aestronglyMeasurable C
    (hb.mono fun y hy => hC y (mem_closedBall_zero_iff.2 hy))

lemma cs {α : Type*} [MeasurableSpace α] {μ : Measure α} {f h : α → ℝ}
    (hf : Integrable (fun x => f x * f x) μ) (hh : Integrable (fun x => h x * h x) μ)
    (hfh : Integrable (fun x => f x * h x) μ) :
    |∫ x, f x * h x ∂μ| ≤ Real.sqrt (∫ x, f x * f x ∂μ) * Real.sqrt (∫ x, h x * h x ∂μ) := by
  rw [← Real.sqrt_mul (integral_nonneg fun x => mul_self_nonneg _)]
  apply Real.abs_le_sqrt
  have key : ∀ t : ℝ, 0 ≤ (∫ x, h x * h x ∂μ) * (t * t) + (-2 * ∫ x, f x * h x ∂μ) * t +
      ∫ x, f x * f x ∂μ := by
    intro t
    have e : ∀ x, (f x - t * h x) * (f x - t * h x) =
        f x * f x + (-2 * t) * (f x * h x) + (t * t) * (h x * h x) := fun x => by ring
    have : ∫ x, (f x - t * h x) * (f x - t * h x) ∂μ = (∫ x, h x * h x ∂μ) * (t * t) +
        (-2 * ∫ x, f x * h x ∂μ) * t + ∫ x, f x * f x ∂μ := by
      simp_rw [e]
      have i1 : Integrable (fun x => f x * f x + -2 * t * (f x * h x)) μ := hf.add (hfh.const_mul _)
      rw [integral_add i1 (hh.const_mul _), integral_add hf (hfh.const_mul _),
        integral_const_mul, integral_const_mul]
      ring
    rw [← this]; exact integral_nonneg fun x => mul_self_nonneg _
  have := discrim_le_zero key
  unfold discrim at this
  nlinarith [this]

lemma inner_eq_sum {k : ℕ} (u z : EuclideanSpace ℝ (Fin k)) : inner ℝ u z = ∑ i, u i * z i := by
  simp [PiLp.inner_apply, mul_comm]

lemma qf_eq {k : ℕ} (μ : Measure (EuclideanSpace ℝ (Fin k))) (G : EuclideanSpace ℝ (Fin k) → ℝ)
    (m u w : EuclideanSpace ℝ (Fin k))
    (hi : ∀ i j, Integrable (fun y : EuclideanSpace ℝ (Fin k) => G y * ((y i - m i) * (y j - m j))) μ) :
    quadForm (fun i j => ∫ y, G y * ((y i - m i) * (y j - m j)) ∂μ) u w =
      ∫ y, G y * (inner ℝ u (y - m) * inner ℝ w (y - m)) ∂μ := by
  have e : ∀ y : EuclideanSpace ℝ (Fin k), G y * (inner ℝ u (y - m) * inner ℝ w (y - m)) =
      ∑ i, ∑ j, (u i * w j) * (G y * ((y i - m i) * (y j - m j))) := by
    intro y
    rw [inner_eq_sum, inner_eq_sum, Finset.sum_mul_sum, Finset.mul_sum]
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun j _ => ?_
    simp only [PiLp.sub_apply]; ring
  simp_rw [e]
  rw [integral_finsetSum _ fun i _ => integrable_finsetSum _ fun j _ => (hi i j).const_mul _]
  unfold quadForm
  simp only [dotProduct, Matrix.mulVec]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [integral_finsetSum _ fun j _ => (hi i j).const_mul _, Finset.mul_sum]
  refine Finset.sum_congr rfl fun j _ => ?_
  rw [integral_const_mul]
  ring

lemma tilt_integral {k : ℕ} (ν : Measure (EuclideanSpace ℝ (Fin k))) (v : EuclideanSpace ℝ (Fin k))
    {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F] (f : EuclideanSpace ℝ (Fin k) → F) :
    ∫ y, f y ∂(tilt ν v) =
      ∫ y, (Real.exp (inner ℝ v y) / ∫ z, Real.exp (inner ℝ v z) ∂ν) • f y ∂ν := by
  unfold tilt
  have hm : Measurable fun y : EuclideanSpace ℝ (Fin k) =>
      Real.toNNReal (Real.exp (inner ℝ v y) / ∫ z, Real.exp (inner ℝ v z) ∂ν) :=
    (continuous_real_toNNReal.comp (by fun_prop)).measurable
  rw [show (fun y : EuclideanSpace ℝ (Fin k) =>
      ENNReal.ofReal (Real.exp (inner ℝ v y) / ∫ z, Real.exp (inner ℝ v z) ∂ν)) =
      fun y => ((Real.toNNReal (Real.exp (inner ℝ v y) / ∫ z, Real.exp (inner ℝ v z) ∂ν) : NNReal) :
        ENNReal) from rfl]
  rw [integral_withDensity_eq_integral_smul hm]
  congr 1; ext y
  rw [NNReal.smul_def, Real.coe_toNNReal _
    (div_nonneg (Real.exp_pos _).le (integral_nonneg fun _ => (Real.exp_pos _).le))]

lemma exp3 (x : ℝ) (hx : |x| ≤ 1) : |Real.exp x - 1 - x - x * x / 2| ≤ |x| * (x * x) := by
  have h := Real.exp_bound hx (n := 3) (by norm_num)
  rw [show Real.exp x - 1 - x - x * x / 2 = Real.exp x - ∑ m ∈ Finset.range 3, x ^ m / m.factorial by
    simp [Finset.sum_range_succ, Nat.factorial]; ring]
  refine h.trans ?_
  have e1 : |x| ^ 3 = |x| * (x * x) := by
    calc |x| ^ 3 = |x| * |x| ^ 2 := by ring
      _ = |x| * (x * x) := by rw [sq_abs]; ring
  rw [e1]; norm_num [Nat.factorial]
  have : 0 ≤ |x| * (x * x) := mul_nonneg (abs_nonneg x) (mul_self_nonneg x)
  linarith

end Z21


open Z21

lemma fin_cov {A α1 α2 r Qu Qw : ℝ} (hr : 0 ≤ r) (hr2 : r ≤ 1 / 2) (hQu : 0 ≤ Qu)
    (hQw : 0 ≤ Qw) (hA : |A| ≤ 5 / 2 * r * (Qu * Qw)) (h1 : |α1| ≤ 5 / 2 * r * Qu)
    (h2 : |α2| ≤ 5 / 2 * r * Qw) : |A - α1 * α2| ≤ 10 * r * Qu * Qw := by
  have hαα : |α1 * α2| ≤ (5 / 2 * r * Qu) * (5 / 2 * r * Qw) := by
    rw [abs_mul]; exact mul_le_mul h1 h2 (abs_nonneg _) (by positivity)
  have hpos : 0 ≤ r * Qu * Qw := by positivity
  have hP : (5 / 2 * r * Qu) * (5 / 2 * r * Qw) ≤ 25 / 8 * r * Qu * Qw := by nlinarith
  have hA' := abs_le.1 hA
  have hB := abs_le.1 (hαα.trans hP)
  rw [abs_le]
  constructor <;> nlinarith [hA'.1, hA'.2, hB.1, hB.2]

lemma fin_mean {J S1 S2 r q sq Qu : ℝ} (hJ : |J| ≤ r * S1 + 3 / 2 * q * S2)
    (c1 : S1 ≤ sq * Qu) (c2 : S2 ≤ Qu) (hqsq : q ≤ r * sq) (hr : 0 ≤ r) (hq : 0 ≤ q)
    (hsq : 0 ≤ sq) (hQu : 0 ≤ Qu) : |J| ≤ 10 * r * sq * Qu := by
  have a1 : r * S1 ≤ r * (sq * Qu) := mul_le_mul_of_nonneg_left c1 hr
  have a2 : 3 / 2 * q * S2 ≤ 3 / 2 * q * Qu := mul_le_mul_of_nonneg_left c2 (by linarith)
  have a3 : q * Qu ≤ r * sq * Qu := mul_le_mul_of_nonneg_right hqsq hQu
  have hpos : 0 ≤ r * sq * Qu := by positivity
  nlinarith

lemma fin_log {M q r : ℝ} (hM1 : 1 ≤ M) (hMq : |M - 1 - q / 2| ≤ r * q) (hMq' : M - 1 ≤ q)
    (hqr : q ≤ r * r) (hv : r ≤ 1 / 2) (hr0 : 0 ≤ r) (hq0 : 0 ≤ q) :
    |Real.log M - q / 2| ≤ 10 * r * q := by
  have hMpos : 0 < M := by linarith
  have hl1 := Real.log_le_sub_one_of_pos hMpos
  have hl2 := Real.one_sub_inv_le_log_of_pos hMpos
  have e : 1 - M⁻¹ = (M - 1) - (M - 1) ^ 2 / M := by field_simp; ring
  have hdiv : (M - 1) ^ 2 / M ≤ (M - 1) ^ 2 := div_le_self (sq_nonneg _) hM1
  have h0 : 0 ≤ M - 1 := by linarith
  have hsq' : (M - 1) ^ 2 ≤ q * q := by rw [sq]; exact mul_self_le_mul_self h0 hMq'
  have hqq1 : q * q ≤ r * r * q := mul_le_mul_of_nonneg_right hqr hq0
  have hrr : r * r ≤ 1 / 2 * r := mul_le_mul_of_nonneg_right hv hr0
  have hqq2 : r * r * q ≤ 1 / 2 * r * q := mul_le_mul_of_nonneg_right hrr hq0
  rw [e] at hl2
  have hrq0 : 0 ≤ r * q := mul_nonneg hr0 hq0
  rw [abs_le] at hMq ⊢
  constructor <;> linarith [hMq.1, hMq.2]

theorem solution :
    ∃ c : ℝ, 0 < c ∧
      ∀ (k : ℕ) (ν : Measure (EuclideanSpace ℝ (Fin k))) [IsProbabilityMeasure ν] (a : ℝ),
      0 < a → (∀ᵐ y ∂ν, ‖y‖ ≤ a) → ∫ y, y ∂ν = 0 →
      ∀ v : EuclideanSpace ℝ (Fin k), ‖v‖ * a ≤ 1 / 2 →
        (∀ u w : EuclideanSpace ℝ (Fin k),
          |quadForm (covMat (tilt ν v)) u w - quadForm (covMat ν) u w| ≤
            c * (‖v‖ * a) * Real.sqrt (quadForm (covMat ν) u u) *
              Real.sqrt (quadForm (covMat ν) w w)) ∧
        (∀ u : EuclideanSpace ℝ (Fin k),
          |inner ℝ (meanVec (tilt ν v)) u - quadForm (covMat ν) u v| ≤
            c * (‖v‖ * a) * Real.sqrt (quadForm (covMat ν) v v) *
              Real.sqrt (quadForm (covMat ν) u u)) ∧
        |Real.log (∫ y, Real.exp (inner ℝ v y) ∂ν) - quadForm (covMat ν) v v / 2| ≤
          c * (‖v‖ * a) * quadForm (covMat ν) v v := by
  refine ⟨10, by norm_num, ?_⟩
  intro k ν _ a ha hb h0 v hv
  have I : ∀ {f : EuclideanSpace ℝ (Fin k) → ℝ}, Continuous f → Integrable f ν :=
    fun hf => intg hb hf
  have hs : ∀ u : EuclideanSpace ℝ (Fin k), ∀ᵐ y ∂ν, |inner ℝ u y| ≤ ‖u‖ * a := fun u =>
    hb.mono fun y hy =>
      (abs_real_inner_le_norm u y).trans (mul_le_mul_of_nonneg_left hy (norm_nonneg u))
  have t0 : ∀ u : EuclideanSpace ℝ (Fin k), ∫ y, inner ℝ u y ∂ν = 0 := by
    intro u
    have := integral_inner (𝕜 := ℝ) (intg hb (f := fun y : EuclideanSpace ℝ (Fin k) => y) continuous_id) u
    rw [this, h0]; simp
  have hm0 : meanVec ν = 0 := h0
  have hC : ∀ u w : EuclideanSpace ℝ (Fin k),
      quadForm (covMat ν) u w = ∫ y, inner ℝ u y * inner ℝ w y ∂ν := by
    intro u w
    have h := qf_eq ν (fun _ => 1) (meanVec ν) u w (fun i j => I (by fun_prop))
    simp only [one_mul, hm0, PiLp.zero_apply, sub_zero] at h
    unfold covMat
    simp only [hm0, PiLp.zero_apply, sub_zero]
    exact h
  obtain ⟨M, hMdef⟩ : ∃ M, ∫ y, Real.exp (inner ℝ v y) ∂ν = M := ⟨_, rfl⟩
  have hm : meanVec (tilt ν v) = ∫ y, (Real.exp (inner ℝ v y) / M) • y ∂ν := by
    unfold meanVec; rw [tilt_integral, hMdef]
  have hα : ∀ u, inner ℝ u (meanVec (tilt ν v)) =
      ∫ y, Real.exp (inner ℝ v y) / M * inner ℝ u y ∂ν := by
    intro u
    have iv : Integrable (fun y : EuclideanSpace ℝ (Fin k) => (Real.exp (inner ℝ v y) / M) • y) ν :=
      intg hb (by fun_prop)
    rw [hm, ← integral_inner iv]
    simp_rw [real_inner_smul_right]
  have hCt : ∀ u w, quadForm (covMat (tilt ν v)) u w =
      ∫ y, Real.exp (inner ℝ v y) / M *
        (inner ℝ u (y - meanVec (tilt ν v)) * inner ℝ w (y - meanVec (tilt ν v))) ∂ν := by
    intro u w
    unfold covMat
    simp_rw [tilt_integral, hMdef, smul_eq_mul]
    exact qf_eq ν _ _ u w (fun i j => I (by fun_prop))
  obtain ⟨mb, hmb⟩ : ∃ mb, meanVec (tilt ν v) = mb := ⟨_, rfl⟩
  rw [hmb] at hα hCt
  obtain ⟨r, hrdef⟩ : ∃ r, ‖v‖ * a = r := ⟨_, rfl⟩
  rw [hrdef] at hv
  have hr0 : 0 ≤ r := hrdef ▸ mul_nonneg (norm_nonneg _) ha.le
  have hsv : ∀ᵐ y ∂ν, |inner ℝ v y| ≤ r := hrdef ▸ hs v
  rw [hrdef]
  -- integrability
  have iT : ∀ u : EuclideanSpace ℝ (Fin k), Integrable (fun y => inner ℝ u y) ν :=
    fun u => I (by fun_prop)
  have iTa : ∀ u : EuclideanSpace ℝ (Fin k), Integrable (fun y => |inner ℝ u y|) ν :=
    fun u => I (by fun_prop)
  have iTT : ∀ u w : EuclideanSpace ℝ (Fin k),
      Integrable (fun y => inner ℝ u y * inner ℝ w y) ν := fun u w => I (by fun_prop)
  have iTTa : ∀ u w : EuclideanSpace ℝ (Fin k),
      Integrable (fun y => |inner ℝ u y| * |inner ℝ w y|) ν := fun u w => I (by fun_prop)
  have iG : ∀ u : EuclideanSpace ℝ (Fin k),
      Integrable (fun y => Real.exp (inner ℝ v y) / M * inner ℝ u y) ν :=
    fun u => I (by fun_prop)
  have iE : Integrable (fun y => Real.exp (inner ℝ v y)) ν := I (by fun_prop)
  -- Cauchy–Schwarz
  have CS : ∀ u w : EuclideanSpace ℝ (Fin k), ∫ y, |inner ℝ u y| * |inner ℝ w y| ∂ν ≤
      Real.sqrt (∫ y, inner ℝ u y * inner ℝ u y ∂ν) *
        Real.sqrt (∫ y, inner ℝ w y * inner ℝ w y ∂ν) := by
    intro u w
    have h := cs (μ := ν) (f := fun y => |inner ℝ u y|) (h := fun y => |inner ℝ w y|)
      (I (by fun_prop)) (I (by fun_prop)) (I (by fun_prop))
    simp only [abs_mul_abs_self] at h
    exact (le_abs_self _).trans h
  have L1 : ∀ u : EuclideanSpace ℝ (Fin k),
      ∫ y, |inner ℝ u y| ∂ν ≤ Real.sqrt (∫ y, inner ℝ u y * inner ℝ u y ∂ν) := by
    intro u
    have h := cs (μ := ν) (f := fun _ => (1 : ℝ)) (h := fun y => |inner ℝ u y|)
      (integrable_const _) (I (by fun_prop)) (I (by fun_prop))
    simp only [one_mul, abs_mul_abs_self] at h
    have e1 : ∫ _y, (1 : ℝ) ∂ν = 1 := by simp
    rw [e1, Real.sqrt_one, one_mul] at h
    exact (le_abs_self _).trans h
  -- the second moment q of ⟨v, ·⟩
  obtain ⟨q, hqdef⟩ : ∃ q, ∫ y, inner ℝ v y * inner ℝ v y ∂ν = q := ⟨_, rfl⟩
  have hq0 : 0 ≤ q := hqdef ▸ integral_nonneg fun y => mul_self_nonneg _
  have hqr : q ≤ r * r := by
    rw [← hqdef]
    calc ∫ y, inner ℝ v y * inner ℝ v y ∂ν ≤ ∫ _y, r * r ∂ν :=
          integral_mono_ae (iTT v v) (integrable_const _) (hsv.mono fun y hy => by
            calc inner ℝ v y * inner ℝ v y = |inner ℝ v y| * |inner ℝ v y| :=
                  (abs_mul_abs_self _).symm
              _ ≤ r * r := mul_self_le_mul_self (abs_nonneg _) hy)
      _ = r * r := by simp
  have hq2 : q ≤ r / 2 := by nlinarith
  have hsq : Real.sqrt q ≤ r := by
    calc Real.sqrt q ≤ Real.sqrt (r * r) := Real.sqrt_le_sqrt hqr
      _ = r := Real.sqrt_mul_self hr0
  have hqsq : q ≤ r * Real.sqrt q := by
    calc q = Real.sqrt q * Real.sqrt q := (Real.mul_self_sqrt hq0).symm
      _ ≤ r * Real.sqrt q := mul_le_mul_of_nonneg_right hsq (Real.sqrt_nonneg _)
  -- the moment generating function M
  have hM1 : 1 ≤ M := by
    rw [← hMdef]
    have h1 : ∫ y, (inner ℝ v y + 1) ∂ν = 1 := by
      rw [integral_add (iT v) (integrable_const 1), t0]; simp
    calc (1 : ℝ) = ∫ y, (inner ℝ v y + 1) ∂ν := h1.symm
      _ ≤ _ := integral_mono ((iT v).add (integrable_const 1)) iE fun y => by
          have := Real.add_one_le_exp (inner ℝ v y); simp only; linarith
  have hMpos : 0 < M := by linarith
  have hX : ∫ y, (Real.exp (inner ℝ v y) - 1 - inner ℝ v y - inner ℝ v y * inner ℝ v y / 2) ∂ν =
      M - 1 - q / 2 := by
    have i1 : Integrable (fun y => Real.exp (inner ℝ v y) - 1) ν := iE.sub (integrable_const 1)
    have i2 : Integrable (fun y => Real.exp (inner ℝ v y) - 1 - inner ℝ v y) ν := i1.sub (iT v)
    have i3 : Integrable (fun y => inner ℝ v y * inner ℝ v y / 2) ν := (iTT v v).div_const 2
    rw [integral_sub i2 i3, integral_sub i1 (iT v), integral_sub iE (integrable_const 1),
      integral_div, t0, hMdef, hqdef]
    simp
  have hMq : |M - 1 - q / 2| ≤ r * q := by
    rw [← hX]
    have hb' : ∀ᵐ y ∂ν, ‖Real.exp (inner ℝ v y) - 1 - inner ℝ v y - inner ℝ v y * inner ℝ v y / 2‖ ≤
        r * (inner ℝ v y * inner ℝ v y) := hsv.mono fun y hy => by
      rw [Real.norm_eq_abs]
      refine (exp3 _ (by linarith)).trans ?_
      exact mul_le_mul_of_nonneg_right hy (mul_self_nonneg _)
    have := norm_integral_le_of_norm_le ((iTT v v).const_mul r) hb'
    rw [Real.norm_eq_abs, integral_const_mul, hqdef] at this
    exact this
  have hrq : r * q ≤ 1 / 2 * q := mul_le_mul_of_nonneg_right hv hq0
  have hMq' : M - 1 ≤ q := by have := (abs_le.1 hMq).2; linarith
  -- pointwise bounds on the density g = e^{⟨v,y⟩}/M
  have hg1 : ∀ᵐ y ∂ν, |Real.exp (inner ℝ v y) / M - 1| ≤ 5 / 2 * r := hsv.mono fun y hy => by
    have he := Real.abs_exp_sub_one_le (x := inner ℝ v y) (by linarith)
    rw [div_sub_one hMpos.ne', abs_div, abs_of_pos hMpos]
    refine (div_le_self (abs_nonneg _) hM1).trans ?_
    rw [abs_le] at he ⊢
    constructor <;> linarith
  have hg2 : ∀ᵐ y ∂ν, |Real.exp (inner ℝ v y) / M - 1 - inner ℝ v y| ≤
      inner ℝ v y * inner ℝ v y + 3 / 2 * q := hsv.mono fun y hy => by
    have he := Real.abs_exp_sub_one_sub_id_le (x := inner ℝ v y) (by linarith)
    have eq : Real.exp (inner ℝ v y) / M - 1 - inner ℝ v y =
        (Real.exp (inner ℝ v y) - 1 - inner ℝ v y - (M - 1) * (1 + inner ℝ v y)) / M := by
      field_simp; ring
    rw [eq, abs_div, abs_of_pos hMpos]
    refine (div_le_self (abs_nonneg _) hM1).trans ?_
    have hy' := abs_le.1 hy
    have hB0 : 0 ≤ (M - 1) * (1 + inner ℝ v y) := mul_nonneg (by linarith) (by linarith)
    have hB1 : (M - 1) * (1 + inner ℝ v y) ≤ q * (3 / 2) :=
      mul_le_mul hMq' (by linarith) (by linarith) hq0
    have hsq2 : inner ℝ v y ^ 2 = inner ℝ v y * inner ℝ v y := sq _
    rw [abs_le] at he ⊢
    constructor <;> linarith [he.1, he.2]
  -- α_u = ⟨u, mean of tilt⟩ = ∫ (g - 1) ⟨u,y⟩
  have hαu : ∀ u : EuclideanSpace ℝ (Fin k), inner ℝ u mb =
      ∫ y, (Real.exp (inner ℝ v y) / M - 1) * inner ℝ u y ∂ν := by
    intro u
    rw [hα u, show ∫ y, (Real.exp (inner ℝ v y) / M - 1) * inner ℝ u y ∂ν =
        ∫ y, (Real.exp (inner ℝ v y) / M * inner ℝ u y - inner ℝ u y) ∂ν by
      congr 1; ext y; ring, integral_sub (iG u) (iT u), t0, sub_zero]
  have hαb : ∀ u : EuclideanSpace ℝ (Fin k), |inner ℝ u mb| ≤
      5 / 2 * r * Real.sqrt (∫ y, inner ℝ u y * inner ℝ u y ∂ν) := by
    intro u
    rw [hαu u]
    have hb' : ∀ᵐ y ∂ν, ‖(Real.exp (inner ℝ v y) / M - 1) * inner ℝ u y‖ ≤
        5 / 2 * r * |inner ℝ u y| := hg1.mono fun y hy => by
      rw [Real.norm_eq_abs, abs_mul]
      exact mul_le_mul_of_nonneg_right hy (abs_nonneg _)
    have := norm_integral_le_of_norm_le ((iTa u).const_mul _) hb'
    rw [Real.norm_eq_abs, integral_const_mul] at this
    refine this.trans ?_
    exact mul_le_mul_of_nonneg_left (L1 u) (by linarith)
  refine ⟨?_, ?_, ?_⟩
  · -- covariance
    intro u w
    rw [hCt u w, hC u w, hC u u, hC w w]
    have iA : Integrable (fun y => Real.exp (inner ℝ v y) / M * (inner ℝ u y * inner ℝ w y)) ν :=
      I (by fun_prop)
    have iGone : Integrable (fun y => Real.exp (inner ℝ v y) / M) ν := I (by fun_prop)
    have hg_int : ∫ y, Real.exp (inner ℝ v y) / M ∂ν = 1 := by
      rw [integral_div, hMdef, div_self hMpos.ne']
    have e : ∀ y, Real.exp (inner ℝ v y) / M * (inner ℝ u (y - mb) * inner ℝ w (y - mb)) =
        Real.exp (inner ℝ v y) / M * (inner ℝ u y * inner ℝ w y)
          - inner ℝ w mb * (Real.exp (inner ℝ v y) / M * inner ℝ u y)
          - inner ℝ u mb * (Real.exp (inner ℝ v y) / M * inner ℝ w y)
          + (inner ℝ u mb * inner ℝ w mb) * (Real.exp (inner ℝ v y) / M) := by
      intro y; rw [inner_sub_right, inner_sub_right]; ring
    have i1 : Integrable (fun y => Real.exp (inner ℝ v y) / M * (inner ℝ u y * inner ℝ w y)
        - inner ℝ w mb * (Real.exp (inner ℝ v y) / M * inner ℝ u y)) ν :=
      iA.sub ((iG u).const_mul _)
    have i2 : Integrable (fun y => Real.exp (inner ℝ v y) / M * (inner ℝ u y * inner ℝ w y)
        - inner ℝ w mb * (Real.exp (inner ℝ v y) / M * inner ℝ u y)
        - inner ℝ u mb * (Real.exp (inner ℝ v y) / M * inner ℝ w y)) ν :=
      i1.sub ((iG w).const_mul _)
    simp_rw [e]
    rw [integral_add i2 (iGone.const_mul _), integral_sub i1 ((iG w).const_mul _),
      integral_sub iA ((iG u).const_mul _), integral_const_mul, integral_const_mul,
      integral_const_mul, ← hα u, ← hα w, hg_int]
    have D1 : ∫ y, Real.exp (inner ℝ v y) / M * (inner ℝ u y * inner ℝ w y) ∂ν -
        ∫ y, inner ℝ u y * inner ℝ w y ∂ν =
        ∫ y, (Real.exp (inner ℝ v y) / M - 1) * (inner ℝ u y * inner ℝ w y) ∂ν := by
      rw [← integral_sub iA (iTT u w)]; congr 1; ext y; ring
    have hb' : ∀ᵐ y ∂ν, ‖(Real.exp (inner ℝ v y) / M - 1) * (inner ℝ u y * inner ℝ w y)‖ ≤
        5 / 2 * r * (|inner ℝ u y| * |inner ℝ w y|) := hg1.mono fun y hy => by
      rw [Real.norm_eq_abs, abs_mul, abs_mul]
      exact mul_le_mul_of_nonneg_right hy (mul_nonneg (abs_nonneg _) (abs_nonneg _))
    have hJ := norm_integral_le_of_norm_le ((iTTa u w).const_mul _) hb'
    rw [Real.norm_eq_abs, integral_const_mul] at hJ
    have hJ' := hJ.trans (mul_le_mul_of_nonneg_left (CS u w) (by linarith))
    have eq2 : ∫ y, Real.exp (inner ℝ v y) / M * (inner ℝ u y * inner ℝ w y) ∂ν -
        inner ℝ w mb * inner ℝ u mb - inner ℝ u mb * inner ℝ w mb +
        inner ℝ u mb * inner ℝ w mb * 1 - ∫ y, inner ℝ u y * inner ℝ w y ∂ν =
        ∫ y, (Real.exp (inner ℝ v y) / M - 1) * (inner ℝ u y * inner ℝ w y) ∂ν -
          inner ℝ u mb * inner ℝ w mb := by
      rw [← D1]; ring
    rw [eq2]
    exact fin_cov hr0 hv (Real.sqrt_nonneg _) (Real.sqrt_nonneg _) hJ' (hαb u) (hαb w)
  · -- mean
    intro u
    rw [hC u v, hC v v, hC u u, hqdef, real_inner_comm, hmb, hα u]
    have D2 : ∫ y, Real.exp (inner ℝ v y) / M * inner ℝ u y ∂ν - ∫ y, inner ℝ u y * inner ℝ v y ∂ν =
        ∫ y, (Real.exp (inner ℝ v y) / M - 1 - inner ℝ v y) * inner ℝ u y ∂ν := by
      have i1 : Integrable (fun y => Real.exp (inner ℝ v y) / M * inner ℝ u y - inner ℝ u y) ν :=
        (iG u).sub (iT u)
      rw [show ∫ y, (Real.exp (inner ℝ v y) / M - 1 - inner ℝ v y) * inner ℝ u y ∂ν =
          ∫ y, ((Real.exp (inner ℝ v y) / M * inner ℝ u y - inner ℝ u y) -
            inner ℝ u y * inner ℝ v y) ∂ν by congr 1; ext y; ring,
        integral_sub i1 (iTT u v), integral_sub (iG u) (iT u), t0, sub_zero]
    rw [D2]
    have hb' : ∀ᵐ y ∂ν, ‖(Real.exp (inner ℝ v y) / M - 1 - inner ℝ v y) * inner ℝ u y‖ ≤
        r * (|inner ℝ v y| * |inner ℝ u y|) + 3 / 2 * q * |inner ℝ u y| := by
      filter_upwards [hg2, hsv] with y hy hy2
      rw [Real.norm_eq_abs, abs_mul]
      have h1 : inner ℝ v y * inner ℝ v y ≤ r * |inner ℝ v y| := by
        calc inner ℝ v y * inner ℝ v y = |inner ℝ v y| * |inner ℝ v y| :=
              (abs_mul_abs_self _).symm
          _ ≤ r * |inner ℝ v y| := mul_le_mul_of_nonneg_right hy2 (abs_nonneg _)
      have h2 := mul_le_mul_of_nonneg_right hy (abs_nonneg (inner ℝ u y))
      nlinarith [abs_nonneg (inner ℝ u y), abs_nonneg (inner ℝ v y)]
    have i5 : Integrable (fun y => r * (|inner ℝ v y| * |inner ℝ u y|)) ν :=
      (iTTa v u).const_mul _
    have i6 : Integrable (fun y => 3 / 2 * q * |inner ℝ u y|) ν := (iTa u).const_mul _
    have i7 : Integrable (fun y => r * (|inner ℝ v y| * |inner ℝ u y|) + 3 / 2 * q * |inner ℝ u y|) ν :=
      i5.add i6
    have hJ := norm_integral_le_of_norm_le i7 hb'
    rw [Real.norm_eq_abs, integral_add i5 i6, integral_const_mul, integral_const_mul] at hJ
    have c1 := CS v u
    rw [hqdef] at c1
    exact fin_mean hJ c1 (L1 u) hqsq hr0 hq0 (Real.sqrt_nonneg _) (Real.sqrt_nonneg _)
  · -- cumulant
    rw [hMdef, hC v v, hqdef]
    exact fin_log hM1 hMq hMq' hqr hv hr0 hq0
