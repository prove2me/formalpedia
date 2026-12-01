-- Prove2me | solution 1 for MLLangevin.ConvexA2.euler_weak_limit
-- status  : ACCEPTED   (prove)
-- author  : @Shuze Chen
-- created : 2026-12-01T03:07:18.993798+00:00
-- url     : https://prove2.me/submissions/f4c4b182-099e-4b00-9f2a-e749455930a4

import Mathlib
import Definitions.hex_9f.hex_cb.Def_MLLangevin_ConvexA2_Canonical
import Definitions.hex_0f.hex_4c.Def_MLLangevin_ConvexA2_Setting

open MeasureTheory ProbabilityTheory
open scoped ENNReal NNReal
open EthierKurtz

namespace MLLangevin.ConvexA2
section
open MeasureTheory ProbabilityTheory
open scoped ENNReal NNReal

theorem measurable_splice {E : Type*} [MeasurableSpace E] (m : ℕ) :
    Measurable (fun p : (ℕ → E) × (ℕ → E) => splice m p.1 p.2) := by
  refine measurable_pi_lambda _ fun k => ?_
  unfold splice
  split_ifs
  · exact (measurable_pi_apply k).comp measurable_fst
  · exact (measurable_pi_apply (k - m)).comp measurable_snd

theorem splice_law {E : Type*} [MeasurableSpace E] (μ : Measure E) [IsProbabilityMeasure μ]
    (m : ℕ) :
    ((Measure.infinitePi fun _ : ℕ => μ).prod (Measure.infinitePi fun _ : ℕ => μ)).map
      (fun p => splice m p.1 p.2) = Measure.infinitePi fun _ : ℕ => μ := by
  classical
  apply Measure.eq_infinitePi
  intro s t ht
  rw [Measure.map_apply (measurable_splice m) (MeasurableSet.pi s.countable_toSet fun i _ => ht i)]
  have hset : (fun p : (ℕ → E) × (ℕ → E) => splice m p.1 p.2) ⁻¹' (Set.pi (↑s) t)
      = (Set.pi (↑(s.filter (· < m))) t) ×ˢ
          (Set.pi (↑((s.filter (fun i => ¬ i < m)).image (· - m))) (fun j => t (j + m))) := by
    ext ⟨z, z'⟩
    simp only [Set.mem_preimage, Set.mem_pi, Finset.mem_coe, Set.mem_prod, Finset.mem_filter,
      Finset.mem_image, splice]
    constructor
    · intro H
      refine ⟨fun i ⟨his, him⟩ => by simpa [him] using H i his, ?_⟩
      rintro j ⟨i, ⟨his, him⟩, rfl⟩
      have := H i his
      rw [if_neg him] at this
      rwa [Nat.sub_add_cancel (not_lt.mp him)]
    · rintro ⟨H1, H2⟩ i his
      split_ifs with him
      · exact H1 i ⟨his, him⟩
      · have := H2 (i - m) ⟨i, ⟨his, him⟩, rfl⟩
        rwa [Nat.sub_add_cancel (not_lt.mp him)] at this
  rw [hset, Measure.prod_prod, Measure.infinitePi_pi _ (fun i _ => ht i),
    Measure.infinitePi_pi _ (fun i _ => ht _)]
  rw [Finset.prod_image]
  · rw [← Finset.prod_filter_mul_prod_filter_not s (· < m)]
    congr 1
    refine Finset.prod_congr rfl fun i hi => ?_
    rw [Nat.sub_add_cancel (not_lt.mp (Finset.mem_filter.mp hi).2)]
  · intro i hi j hj hij
    have hi' := not_lt.mp (Finset.mem_filter.mp hi).2
    have hj' := not_lt.mp (Finset.mem_filter.mp hj).2
    simp only at hij
    omega

end

section
open MeasureTheory ProbabilityTheory
open scoped ENNReal NNReal
open EthierKurtz

section splice
variable {E : Type*} [MeasurableSpace E] (μ : Measure E) [IsProbabilityMeasure μ]

theorem lintegral_splice (m : ℕ) (F : (ℕ → E) → ℝ≥0∞) (hF : Measurable F) :
    ∫⁻ z, F z ∂(Measure.infinitePi fun _ : ℕ => μ)
      = ∫⁻ z, ∫⁻ z', F (splice m z z') ∂(Measure.infinitePi fun _ : ℕ => μ)
          ∂(Measure.infinitePi fun _ : ℕ => μ) := by
  conv_lhs => rw [← splice_law μ m]
  rw [lintegral_map hF (measurable_splice m)]
  exact lintegral_prod _ (hF.comp (measurable_splice m)).aemeasurable

theorem integral_splice (m : ℕ) (F : (ℕ → E) → ℝ)
    (hF : Integrable F (Measure.infinitePi fun _ : ℕ => μ)) :
    ∫ z, F z ∂(Measure.infinitePi fun _ : ℕ => μ)
      = ∫ z, ∫ z', F (splice m z z') ∂(Measure.infinitePi fun _ : ℕ => μ)
          ∂(Measure.infinitePi fun _ : ℕ => μ) := by
  have hF' := hF
  rw [← splice_law μ m] at hF'
  conv_lhs => rw [← splice_law μ m]
  rw [integral_map (measurable_splice m).aemeasurable hF'.aestronglyMeasurable]
  exact integral_prod _ (hF'.comp_measurable (measurable_splice m))

theorem shift_law (m : ℕ) :
    (Measure.infinitePi fun _ : ℕ => μ).map (fun z k => z (k + m))
      = Measure.infinitePi fun _ : ℕ => μ := by
  have hmeas : Measurable (fun (z : ℕ → E) k => z (k + m)) :=
    measurable_pi_lambda _ fun k => measurable_pi_apply _
  conv_lhs => rw [← splice_law μ m]
  rw [Measure.map_map hmeas (measurable_splice m)]
  have : (fun (z : ℕ → E) k => z (k + m)) ∘ (fun p : (ℕ → E) × (ℕ → E) => splice m p.1 p.2)
      = Prod.snd := by
    funext p; funext k; simp [splice]
  rw [this, Measure.map_snd_prod]; simp

theorem lintegral_eval_zero (G : E → ℝ≥0∞) (hG : Measurable G) :
    ∫⁻ z', G (z' 0) ∂(Measure.infinitePi fun _ : ℕ => μ) = ∫⁻ ξ, G ξ ∂μ := by
  rw [← lintegral_map hG (measurable_pi_apply 0), Measure.infinitePi_map_eval]

theorem integral_eval_zero {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F]
    (G : E → F) (hG : AEStronglyMeasurable G μ) :
    ∫ z', G (z' 0) ∂(Measure.infinitePi fun _ : ℕ => μ) = ∫ ξ, G ξ ∂μ := by
  have hm := Measure.infinitePi_map_eval (fun _ : ℕ => μ) 0
  rw [← hm] at hG
  rw [← integral_map (measurable_pi_apply 0).aemeasurable hG, hm]

end splice

section euler
variable {d : ℕ} (b : SDEState d → SDEState d) (σ h : ℝ)

@[simp] theorem eulerSeq_zero (x : SDEState d) (z : ℕ → SDEState d) :
    eulerSeq b σ h x z 0 = x := rfl

theorem eulerSeq_succ (x : SDEState d) (z : ℕ → SDEState d) (n : ℕ) :
    eulerSeq b σ h x z (n + 1) = eulerSeq b σ h x z n + h • b (eulerSeq b σ h x z n) + σ • z n := rfl

theorem eulerSeq_congr (x : SDEState d) (z z' : ℕ → SDEState d) (n : ℕ)
    (hz : ∀ k < n, z k = z' k) : eulerSeq b σ h x z n = eulerSeq b σ h x z' n := by
  induction n with
  | zero => rfl
  | succ n ih =>
    rw [eulerSeq_succ, eulerSeq_succ, ih (fun k hk => hz k (by omega)), hz n (by omega)]

theorem eulerSeq_splice_le (x : SDEState d) (m : ℕ) (z z' : ℕ → SDEState d) (k : ℕ) (hk : k ≤ m) :
    eulerSeq b σ h x (splice m z z') k = eulerSeq b σ h x z k :=
  eulerSeq_congr b σ h x _ _ k (fun j hj => by simp [splice, show j < m by omega])

theorem eulerSeq_splice_add (x : SDEState d) (m : ℕ) (z z' : ℕ → SDEState d) (n : ℕ) :
    eulerSeq b σ h x (splice m z z') (m + n)
      = eulerSeq b σ h (eulerSeq b σ h x z m) z' n := by
  induction n with
  | zero => simpa using eulerSeq_splice_le b σ h x m z z' m le_rfl
  | succ n ih =>
    rw [← add_assoc, eulerSeq_succ, ih, eulerSeq_succ]
    congr 2
    simp [splice]

theorem measurable_eulerSeq (hb : Measurable b) (n : ℕ) :
    Measurable (fun p : SDEState d × (ℕ → SDEState d) => eulerSeq b σ h p.1 p.2 n) := by
  induction n with
  | zero => exact measurable_fst
  | succ n ih =>
    simp only [eulerSeq_succ]
    exact (ih.add ((hb.comp ih).const_smul h)).add
      (((measurable_pi_apply n).comp measurable_snd).const_smul σ)

theorem measurable_eulerSeq_z (hb : Measurable b) (x : SDEState d) (n : ℕ) :
    Measurable (fun z : ℕ → SDEState d => eulerSeq b σ h x z n) :=
  (measurable_eulerSeq b σ h hb n).comp (measurable_const.prodMk measurable_id)

/-- One Euler drift step contracts: `|x + h b(x) − y − h b(y)|² ≤ (1 − 2αh + h²L²)|x − y|²`. -/
theorem drift_step_contract {L α : ℝ} (hLip : ∀ x y, ‖b x - b y‖ ≤ L * ‖x - y‖)
    (hC : MLLangevin.ConvexA1.CondC b α) (hh : 0 ≤ h) (x y : SDEState d) :
    ‖(x + h • b x) - (y + h • b y)‖ ^ 2 ≤ (1 - 2 * α * h + h ^ 2 * L ^ 2) * ‖x - y‖ ^ 2 := by
  have e : (x + h • b x) - (y + h • b y) = (x - y) + h • (b x - b y) := by
    rw [smul_sub]; abel
  rw [e, norm_add_sq_real, norm_smul, inner_smul_right, mul_pow, Real.norm_eq_abs, sq_abs]
  have h1 : inner ℝ (x - y) (b x - b y) ≤ -α * ‖x - y‖ ^ 2 := by
    have := hC y x
    rw [real_inner_comm, norm_sub_rev] at this
    exact this
  have h2 : ‖b x - b y‖ ^ 2 ≤ L ^ 2 * ‖x - y‖ ^ 2 := by
    rw [← mul_pow]; exact pow_le_pow_left₀ (norm_nonneg _) (hLip x y) 2
  nlinarith [mul_le_mul_of_nonneg_left h1 hh, mul_le_mul_of_nonneg_left h2 (sq_nonneg h)]

theorem eulerSeq_contract {L α : ℝ} (hLip : ∀ x y, ‖b x - b y‖ ≤ L * ‖x - y‖)
    (hC : MLLangevin.ConvexA1.CondC b α) (hα : 0 ≤ α) (hαL : α ≤ L) (hh : 0 ≤ h)
    (x y : SDEState d) (z : ℕ → SDEState d) (n : ℕ) :
    ‖eulerSeq b σ h x z n - eulerSeq b σ h y z n‖ ^ 2
      ≤ (1 - 2 * α * h + h ^ 2 * L ^ 2) ^ n * ‖x - y‖ ^ 2 := by
  induction n with
  | zero => simp
  | succ n ih =>
    rw [eulerSeq_succ, eulerSeq_succ]
    have e : eulerSeq b σ h x z n + h • b (eulerSeq b σ h x z n) + σ • z n -
        (eulerSeq b σ h y z n + h • b (eulerSeq b σ h y z n) + σ • z n)
        = (eulerSeq b σ h x z n + h • b (eulerSeq b σ h x z n)) -
          (eulerSeq b σ h y z n + h • b (eulerSeq b σ h y z n)) := by abel
    rw [e]
    refine (drift_step_contract b h hLip hC hh _ _).trans ?_
    have hq : 0 ≤ 1 - 2 * α * h + h ^ 2 * L ^ 2 := by
      nlinarith [sq_nonneg (1 - α * h), mul_le_mul hαL hαL hα (hα.trans hαL), sq_nonneg h]
    calc (1 - 2 * α * h + h ^ 2 * L ^ 2) * ‖eulerSeq b σ h x z n - eulerSeq b σ h y z n‖ ^ 2
        ≤ (1 - 2 * α * h + h ^ 2 * L ^ 2) * ((1 - 2 * α * h + h ^ 2 * L ^ 2) ^ n * ‖x - y‖ ^ 2) :=
          mul_le_mul_of_nonneg_left ih hq
      _ = _ := by ring

end euler

end

section
open MeasureTheory ProbabilityTheory
open scoped ENNReal NNReal
open EthierKurtz

theorem integral_sq_gaussianReal (v : ℝ≥0) : ∫ x, x ^ 2 ∂gaussianReal 0 v = v := by
  have h0 : (gaussianReal 0 v)[id] = 0 := by simpa using integral_id_gaussianReal (μ := 0) (v := v)
  have := variance_of_integral_eq_zero (μ := gaussianReal 0 v) measurable_id.aemeasurable h0
  rw [variance_id_gaussianReal] at this
  rw [this]; rfl

theorem integrable_sq_gaussianReal (v : ℝ≥0) : Integrable (fun x : ℝ => x ^ 2) (gaussianReal 0 v) :=
  (memLp_id_gaussianReal 2).integrable_sq

variable {d : ℕ}

theorem measurable_toLp : Measurable (fun x : Fin d → ℝ => (WithLp.toLp 2 x : SDEState d)) := by
  fun_prop

theorem integrable_gaussInc_iff (s : ℝ) {F : SDEState d → ℝ} (hF : AEStronglyMeasurable F (gaussInc d s)) :
    Integrable F (gaussInc d s) ↔
      Integrable (fun x : Fin d → ℝ => F (WithLp.toLp 2 x))
        (Measure.pi fun _ : Fin d => gaussianReal 0 s.toNNReal) := by
  unfold gaussInc at hF ⊢
  exact integrable_map_measure hF measurable_toLp.aemeasurable

theorem integral_gaussInc {G : Type*} [NormedAddCommGroup G] [NormedSpace ℝ G] (s : ℝ)
    (F : SDEState d → G) (hF : AEStronglyMeasurable F (gaussInc d s)) :
    ∫ ξ, F ξ ∂gaussInc d s
      = ∫ x, F (WithLp.toLp 2 x) ∂(Measure.pi fun _ : Fin d => gaussianReal 0 s.toNNReal) := by
  unfold gaussInc at hF ⊢
  rw [integral_map measurable_toLp.aemeasurable hF]

theorem integrable_norm_sq_gaussInc (s : ℝ) : Integrable (fun ξ : SDEState d => ‖ξ‖ ^ 2) (gaussInc d s) := by
  rw [integrable_gaussInc_iff s (by fun_prop)]
  simp_rw [EuclideanSpace.real_norm_sq_eq]
  refine integrable_finsetSum _ fun i _ => ?_
  exact integrable_comp_eval (μ := fun _ : Fin d => gaussianReal 0 s.toNNReal) (i := i)
    (f := fun x : ℝ => x ^ 2) (integrable_sq_gaussianReal _)

theorem integral_norm_sq_gaussInc (s : ℝ) (hs : 0 ≤ s) :
    ∫ ξ, ‖ξ‖ ^ 2 ∂gaussInc d s = d * s := by
  rw [integral_gaussInc s _ (by fun_prop)]
  simp_rw [EuclideanSpace.real_norm_sq_eq]
  rw [integral_finsetSum _ (fun i _ => integrable_comp_eval
    (μ := fun _ : Fin d => gaussianReal 0 s.toNNReal) (i := i)
    (f := fun x : ℝ => x ^ 2) (integrable_sq_gaussianReal _))]
  have : ∀ i : Fin d, ∫ x : Fin d → ℝ, x i ^ 2 ∂(Measure.pi fun _ : Fin d => gaussianReal 0 s.toNNReal)
      = s := fun i => by
    rw [integral_comp_eval (μ := fun _ : Fin d => gaussianReal 0 s.toNNReal) (i := i)
      (f := fun x : ℝ => x ^ 2) (by fun_prop), integral_sq_gaussianReal, Real.coe_toNNReal _ hs]
  simp [this]

theorem integrable_gaussInc_id (s : ℝ) : Integrable (fun ξ : SDEState d => ξ) (gaussInc d s) := by
  refine Integrable.mono' ((integrable_norm_sq_gaussInc s).add (integrable_const (1:ℝ)))
    (by fun_prop) (Filter.Eventually.of_forall fun ξ => ?_)
  simp only [Pi.add_apply]
  nlinarith [sq_nonneg (‖ξ‖ - 1), norm_nonneg ξ]

theorem integral_inner_gaussInc (s : ℝ) (v : SDEState d) :
    ∫ ξ, inner ℝ v ξ ∂gaussInc d s = 0 := by
  rw [integral_gaussInc s _ (by fun_prop)]
  simp only [PiLp.inner_apply, RCLike.inner_apply, Real.ringHom_apply]
  rw [integral_finsetSum _ (fun i _ => ?_)]
  · refine Finset.sum_eq_zero fun i _ => ?_
    rw [integral_comp_eval (μ := fun _ : Fin d => gaussianReal 0 s.toNNReal) (i := i)
      (f := fun x : ℝ => x * v i) (by fun_prop), integral_mul_const,
      integral_id_gaussianReal, zero_mul]
  · exact integrable_comp_eval (μ := fun _ : Fin d => gaussianReal 0 s.toNNReal) (i := i)
      (f := fun x : ℝ => x * v i)
      ((memLp_id_gaussianReal 1).integrable le_rfl |>.mul_const _)

theorem integral_id_gaussInc (s : ℝ) : ∫ ξ, ξ ∂gaussInc d s = (0 : SDEState d) := by
  have h : ∀ v : SDEState d, inner ℝ v (∫ ξ, ξ ∂gaussInc d s) = 0 := fun v => by
    rw [← integral_inner (integrable_gaussInc_id s)]; exact integral_inner_gaussInc s v
  simpa using h (∫ ξ, ξ ∂gaussInc d s)

theorem integral_norm_add_sq_gaussInc (s : ℝ) (hs : 0 ≤ s) (y : SDEState d) (c : ℝ) :
    ∫ ξ, ‖y + c • ξ‖ ^ 2 ∂gaussInc d s = ‖y‖ ^ 2 + c ^ 2 * (d * s) := by
  have e : ∀ ξ : SDEState d, ‖y + c • ξ‖ ^ 2 = ‖y‖ ^ 2 + 2 * c * inner ℝ y ξ + c ^ 2 * ‖ξ‖ ^ 2 := by
    intro ξ
    rw [norm_add_sq_real, inner_smul_right, norm_smul, mul_pow, Real.norm_eq_abs, sq_abs]; ring
  simp_rw [e]
  have i1 : Integrable (fun ξ : SDEState d => inner ℝ y ξ) (gaussInc d s) :=
    (integrable_gaussInc_id s).const_inner y
  rw [integral_add (by fun_prop) ((integrable_norm_sq_gaussInc s).const_mul _),
    integral_add (integrable_const _) (i1.const_mul _), integral_const_mul, integral_const_mul,
    integral_inner_gaussInc, integral_norm_sq_gaussInc s hs]
  simp

end

section
open MeasureTheory ProbabilityTheory
open scoped ENNReal NNReal
open EthierKurtz

variable {d : ℕ} (b : SDEState d → SDEState d) (σ h : ℝ)

theorem continuous_of_normLip {E F : Type*} [SeminormedAddCommGroup E] [SeminormedAddCommGroup F]
    (g : E → F) {L : ℝ} (hLip : ∀ x y, ‖g x - g y‖ ≤ L * ‖x - y‖) : Continuous g := by
  refine (LipschitzWith.of_dist_le_mul (K := (max L 0).toNNReal) (fun x y => ?_)).continuous
  rw [dist_eq_norm, dist_eq_norm, Real.coe_toNNReal _ (le_max_right _ _)]
  exact (hLip x y).trans (mul_le_mul_of_nonneg_right (le_max_left _ _) (norm_nonneg _))

/-- one-step drift inequality behind (48). -/
theorem drift_step_moment {L α : ℝ} (hLip : ∀ x y, ‖b x - b y‖ ≤ L * ‖x - y‖)
    (hC : MLLangevin.ConvexA1.CondC b α) (hα : 0 < α) (hαL : α ≤ L) (hh : 0 < h)
    (hhα : h ≤ α / (2 * L ^ 2)) (y xs : SDEState d) :
    ‖y + h • b y - xs‖ ^ 2 ≤ (1 - α * h / 2) * ‖y - xs‖ ^ 2 + h * (‖b xs‖ ^ 2 * (1 / α + h)) := by
  have hL : 0 < L ^ 2 := by
    rcases eq_or_ne L 0 with hL0 | hL0
    · rw [hL0] at hhα; simp at hhα; linarith
    · positivity
  have hhL : h * L ^ 2 ≤ α / 2 := by
    rw [le_div_iff₀ (by positivity)] at hhα; nlinarith
  have e : y + h • b y - xs = ((y + h • b y) - (xs + h • b xs)) + h • b xs := by abel
  have hc := drift_step_contract b h hLip hC hh.le y xs
  set A := (y + h • b y) - (xs + h • b xs)
  rw [e, norm_add_sq_real, norm_smul, Real.norm_eq_abs, abs_of_pos hh, inner_smul_right]
  have hin : 2 * (h * inner ℝ A (b xs)) ≤ α * h * ‖A‖ ^ 2 + h / α * ‖b xs‖ ^ 2 := by
    have h1 : inner ℝ A (b xs) ≤ ‖A‖ * ‖b xs‖ := real_inner_le_norm _ _
    have h2 : 2 * (‖A‖ * ‖b xs‖) ≤ α * ‖A‖ ^ 2 + ‖b xs‖ ^ 2 / α := by
      rw [← sub_nonneg]
      have : α * ‖A‖ ^ 2 + ‖b xs‖ ^ 2 / α - 2 * (‖A‖ * ‖b xs‖)
          = (α * ‖A‖ - ‖b xs‖) ^ 2 / α := by field_simp; ring
      rw [this]; positivity
    have : 2 * (h * inner ℝ A (b xs)) ≤ h * (α * ‖A‖ ^ 2 + ‖b xs‖ ^ 2 / α) := by nlinarith
    calc _ ≤ _ := this
      _ = _ := by ring
  have hq : (1 + α * h) * (1 - 2 * α * h + h ^ 2 * L ^ 2) ≤ 1 - α * h / 2 := by
    nlinarith [mul_pos hα hh, mul_le_mul_of_nonneg_left hhL hh.le]
  have h1 := mul_le_mul_of_nonneg_left hc (by positivity : (0:ℝ) ≤ 1 + α * h)
  have h2 := mul_le_mul_of_nonneg_right hq (sq_nonneg ‖y - xs‖)
  have e2 : h / α * ‖b xs‖ ^ 2 + (h * ‖b xs‖) ^ 2 = h * (‖b xs‖ ^ 2 * (1 / α + h)) := by ring
  nlinarith

/-- One Gaussian step: `E|y + h b(y) + σ ξ − x⋆|² = |y + h b(y) − x⋆|² + σ² d h`. -/
theorem lintegral_one_step (hh : 0 ≤ h) (y xs : SDEState d) :
    ∫⁻ ξ, ENNReal.ofReal (‖y + h • b y + σ • ξ - xs‖ ^ 2) ∂gaussInc d h
      = ENNReal.ofReal (‖y + h • b y - xs‖ ^ 2 + σ ^ 2 * (d * h)) := by
  have e : ∀ ξ : SDEState d, y + h • b y + σ • ξ - xs = (y + h • b y - xs) + σ • ξ := fun ξ => by abel
  simp_rw [e]
  rw [← ofReal_integral_eq_lintegral_ofReal, integral_norm_add_sq_gaussInc h hh]
  · have hi := (integrable_norm_sq_gaussInc (d := d) h)
    refine Integrable.mono' ((hi.const_mul (2 * σ ^ 2)).add (integrable_const (2 * ‖y + h • b y - xs‖ ^ 2)))
      (by fun_prop) (Filter.Eventually.of_forall fun ξ => ?_)
    simp only [Real.norm_eq_abs, abs_pow, abs_norm, Pi.add_apply]
    have := norm_add_le (y + h • b y - xs) (σ • ξ)
    rw [norm_smul, Real.norm_eq_abs] at this
    have hσ : |σ| ^ 2 = σ ^ 2 := sq_abs σ
    nlinarith [sq_nonneg (‖y + h • b y - xs‖ - |σ| * ‖ξ‖), norm_nonneg (y + h • b y - xs + σ • ξ),
      abs_nonneg σ, norm_nonneg ξ, norm_nonneg (y + h • b y - xs)]
  · exact Filter.Eventually.of_forall fun ξ => sq_nonneg _

theorem lintegral_eulerSeq_succ (hb : Measurable b) (x : SDEState d) (n : ℕ)
    (F : SDEState d → ℝ≥0∞) (hF : Measurable F) :
    ∫⁻ z, F (eulerSeq b σ h x z (n + 1)) ∂noiseLaw d h
      = ∫⁻ z, ∫⁻ ξ, F (eulerSeq b σ h x z n + h • b (eulerSeq b σ h x z n) + σ • ξ) ∂gaussInc d h
          ∂noiseLaw d h := by
  unfold noiseLaw
  rw [lintegral_splice (gaussInc d h) n (fun z => F (eulerSeq b σ h x z (n + 1)))
    (hF.comp (measurable_eulerSeq_z b σ h hb x (n + 1)))]
  congr 1; funext z
  simp_rw [eulerSeq_splice_add]
  rw [← lintegral_eval_zero (gaussInc d h)
    (fun ξ => F (eulerSeq b σ h x z n + h • b (eulerSeq b σ h x z n) + σ • ξ)) (by fun_prop)]
  rfl

/-- Lemma 5.1 (i) at the grid times (canonical form). -/
theorem eulerSeq_moment {L α : ℝ} (hLip : ∀ x y, ‖b x - b y‖ ≤ L * ‖x - y‖)
    (hC : MLLangevin.ConvexA1.CondC b α) (hα : 0 < α) (hαL : α ≤ L) (hh : 0 < h)
    (hhα : h ≤ α / (2 * L ^ 2)) (x xs : SDEState d) (n : ℕ) :
    ∫⁻ z, ENNReal.ofReal (‖eulerSeq b σ h x z n - xs‖ ^ 2) ∂noiseLaw d h
      ≤ ENNReal.ofReal (‖x - xs‖ ^ 2 * (1 - α * h / 2) ^ n
          + (‖b xs‖ ^ 2 * (1 / L ^ 2 + 2 / α ^ 2) + 2 * σ ^ 2 * d / α)) := by
  have hbc : Continuous b := continuous_of_normLip b hLip
  have hb := hbc.measurable
  have hL : 0 < L := hα.trans_le hαL
  have hq0 : 0 ≤ 1 - α * h / 2 := by
    have : h * L ^ 2 ≤ α / 2 := by
      rw [le_div_iff₀ (by positivity)] at hhα; nlinarith
    nlinarith [mul_le_mul hαL hαL hα.le hL.le, mul_pos hα hh]
  set K : ℝ := ‖b xs‖ ^ 2 * (α / (2 * L ^ 2) + 1 / α) + σ ^ 2 * d with hK
  have hC2 : ‖b xs‖ ^ 2 * (1 / L ^ 2 + 2 / α ^ 2) + 2 * σ ^ 2 * d / α = 2 * K / α := by
    rw [hK]; field_simp
  rw [hC2]
  have hK0 : 0 ≤ K := by positivity
  -- stronger induction: u_n ≤ q^n u0 + C(1 - q^n)
  suffices H : ∀ n, ∫⁻ z, ENNReal.ofReal (‖eulerSeq b σ h x z n - xs‖ ^ 2) ∂noiseLaw d h
      ≤ ENNReal.ofReal (‖x - xs‖ ^ 2 * (1 - α * h / 2) ^ n + 2 * K / α * (1 - (1 - α * h / 2) ^ n)) by
    refine (H n).trans (ENNReal.ofReal_le_ofReal ?_)
    have : 0 ≤ (1 - α * h / 2) ^ n := pow_nonneg hq0 n
    have : 0 ≤ 2 * K / α := by positivity
    nlinarith
  intro n
  induction n with
  | zero => simp
  | succ n ih =>
    rw [lintegral_eulerSeq_succ b σ h hb x n (fun y => ENNReal.ofReal (‖y - xs‖ ^ 2)) (by fun_prop)]
    simp_rw [lintegral_one_step b σ h hh.le]
    calc ∫⁻ z, ENNReal.ofReal (‖eulerSeq b σ h x z n + h • b (eulerSeq b σ h x z n) - xs‖ ^ 2
            + σ ^ 2 * (d * h)) ∂noiseLaw d h
        ≤ ∫⁻ z, (ENNReal.ofReal (1 - α * h / 2) * ENNReal.ofReal (‖eulerSeq b σ h x z n - xs‖ ^ 2)
            + ENNReal.ofReal (h * K)) ∂noiseLaw d h := by
          refine lintegral_mono fun z => ?_
          rw [← ENNReal.ofReal_mul hq0, ← ENNReal.ofReal_add (by positivity) (by positivity)]
          refine ENNReal.ofReal_le_ofReal ?_
          have := drift_step_moment b h hLip hC hα hαL hh hhα (eulerSeq b σ h x z n) xs
          have hhb : h * (‖b xs‖ ^ 2 * (1 / α + h)) ≤ h * (‖b xs‖ ^ 2 * (α / (2 * L ^ 2) + 1 / α)) := by
            have : 1 / α + h ≤ α / (2 * L ^ 2) + 1 / α := by linarith
            exact mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left this (sq_nonneg _)) hh.le
          rw [hK]; nlinarith
      _ = ENNReal.ofReal (1 - α * h / 2) * ∫⁻ z, ENNReal.ofReal (‖eulerSeq b σ h x z n - xs‖ ^ 2) ∂noiseLaw d h
            + ENNReal.ofReal (h * K) := by
          rw [lintegral_add_right _ measurable_const, lintegral_const_mul _ (by
            exact (ENNReal.measurable_ofReal.comp
              ((((measurable_eulerSeq_z b σ h hb x n).sub_const xs).norm).pow_const 2))),
            lintegral_const, measure_univ, mul_one]
      _ ≤ ENNReal.ofReal (1 - α * h / 2) * ENNReal.ofReal (‖x - xs‖ ^ 2 * (1 - α * h / 2) ^ n
            + 2 * K / α * (1 - (1 - α * h / 2) ^ n)) + ENNReal.ofReal (h * K) := by gcongr
      _ = ENNReal.ofReal (‖x - xs‖ ^ 2 * (1 - α * h / 2) ^ (n + 1)
            + 2 * K / α * (1 - (1 - α * h / 2) ^ (n + 1))) := by
          have hp : 0 ≤ (1 - α * h / 2) ^ n := pow_nonneg hq0 n
          have hp1 : (1 - α * h / 2) ^ n ≤ 1 := pow_le_one₀ hq0 (by nlinarith [mul_pos hα hh])
          rw [← ENNReal.ofReal_mul hq0, ← ENNReal.ofReal_add (by
            apply mul_nonneg hq0; nlinarith [sq_nonneg ‖x - xs‖, div_nonneg (mul_nonneg (by norm_num : (0:ℝ) ≤ 2) hK0) hα.le])
            (by positivity)]
          congr 1
          rw [pow_succ]; field_simp; ring

end

section
open MeasureTheory ProbabilityTheory
open scoped ENNReal NNReal

section cs
variable {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω}

theorem integrable_mul_of_sq {a b : Ω → ℝ} (ha : AEStronglyMeasurable a μ)
    (hb : AEStronglyMeasurable b μ) (ha2 : Integrable (fun x => a x ^ 2) μ)
    (hb2 : Integrable (fun x => b x ^ 2) μ) : Integrable (fun x => a x * b x) μ := by
  refine Integrable.mono' ((ha2.add hb2).div_const 2) (ha.mul hb)
    (Filter.Eventually.of_forall fun x => ?_)
  rw [Real.norm_eq_abs, abs_mul]
  simp only [Pi.add_apply]
  nlinarith [sq_nonneg (|a x| - |b x|), sq_abs (a x), sq_abs (b x)]

theorem abs_integral_mul_le_sqrt {a b : Ω → ℝ} (ha : AEStronglyMeasurable a μ)
    (hb : AEStronglyMeasurable b μ) (ha2 : Integrable (fun x => a x ^ 2) μ)
    (hb2 : Integrable (fun x => b x ^ 2) μ) :
    |∫ x, a x * b x ∂μ| ≤ Real.sqrt (∫ x, a x ^ 2 ∂μ) * Real.sqrt (∫ x, b x ^ 2 ∂μ) := by
  have hma : MemLp (fun x => |a x|) (ENNReal.ofReal 2) μ := by
    rw [show ENNReal.ofReal 2 = 2 by simp]
    exact (memLp_two_iff_integrable_sq (f := fun x => |a x|) ha.norm).2 (by simpa using ha2)
  have hmb : MemLp (fun x => |b x|) (ENNReal.ofReal 2) μ := by
    rw [show ENNReal.ofReal 2 = 2 by simp]
    exact (memLp_two_iff_integrable_sq (f := fun x => |b x|) hb.norm).2 (by simpa using hb2)
  have := integral_mul_le_Lp_mul_Lq_of_nonneg Real.HolderConjugate.two_two
    (Filter.Eventually.of_forall fun x => abs_nonneg (a x))
    (Filter.Eventually.of_forall fun x => abs_nonneg (b x)) hma hmb
  simp only [Real.rpow_two, sq_abs, ← Real.sqrt_eq_rpow] at this
  refine (abs_integral_le_integral_abs).trans ?_
  simpa [abs_mul] using this

theorem integrable_of_sq [IsFiniteMeasure μ] {a : Ω → ℝ} (ha : AEStronglyMeasurable a μ)
    (ha2 : Integrable (fun x => a x ^ 2) μ) : Integrable a μ := by
  refine Integrable.mono' ((ha2.add (integrable_const 1)).div_const 2) ha
    (Filter.Eventually.of_forall fun x => ?_)
  rw [Real.norm_eq_abs]
  simp only [Pi.add_apply]
  nlinarith [sq_nonneg (|a x| - 1), sq_abs (a x)]

/-- Covariance bound: `|E[ag] − E[a]E[g]| ≤ ‖a‖₂ ‖B‖₂` whenever `|g − c| ≤ B`. -/
theorem abs_cov_le [IsProbabilityMeasure μ] {a g B : Ω → ℝ} (c : ℝ)
    (ha : AEStronglyMeasurable a μ) (hg : AEStronglyMeasurable g μ)
    (ha2 : Integrable (fun x => a x ^ 2) μ) (hg2 : Integrable (fun x => g x ^ 2) μ)
    (hB2 : Integrable (fun x => B x ^ 2) μ)
    (hgB : ∀ x, |g x - c| ≤ B x) :
    |∫ x, a x * g x ∂μ - (∫ x, a x ∂μ) * ∫ x, g x ∂μ|
      ≤ Real.sqrt (∫ x, a x ^ 2 ∂μ) * Real.sqrt (∫ x, B x ^ 2 ∂μ) := by
  have hai := integrable_of_sq ha ha2
  have hgi := integrable_of_sq hg hg2
  set m := ∫ x, a x ∂μ
  have e : ∫ x, a x * g x ∂μ - m * ∫ x, g x ∂μ = ∫ x, (a x - m) * (g x - c) ∂μ := by
    have : ∀ x, (a x - m) * (g x - c) = a x * g x - c * a x - m * g x + m * c := fun x => by ring
    simp_rw [this]
    rw [integral_add, integral_sub, integral_sub, integral_const_mul, integral_const_mul,
      integral_const]
    · simp; ring
    all_goals first
      | exact integrable_mul_of_sq ha hg ha2 hg2
      | exact hai.const_mul _
      | exact hgi.const_mul _
      | exact integrable_const _
      | exact (integrable_mul_of_sq ha hg ha2 hg2).sub (hai.const_mul _)
      | exact ((integrable_mul_of_sq ha hg ha2 hg2).sub (hai.const_mul _)).sub (hgi.const_mul _)
  have ham2 : Integrable (fun x => (a x - m) ^ 2) μ := by
    have : ∀ x, (a x - m) ^ 2 = a x ^ 2 - 2 * m * a x + m ^ 2 := fun x => by ring
    simp_rw [this]
    exact (ha2.sub (hai.const_mul _)).add (integrable_const _)
  have hgc2 : Integrable (fun x => (g x - c) ^ 2) μ := by
    have : ∀ x, (g x - c) ^ 2 = g x ^ 2 - 2 * c * g x + c ^ 2 := fun x => by ring
    simp_rw [this]
    exact (hg2.sub (hgi.const_mul _)).add (integrable_const _)
  rw [e]
  refine (abs_integral_mul_le_sqrt (ha.sub aestronglyMeasurable_const)
    (hg.sub aestronglyMeasurable_const) ham2 hgc2).trans ?_
  refine mul_le_mul (Real.sqrt_le_sqrt ?_) (Real.sqrt_le_sqrt ?_) (Real.sqrt_nonneg _)
    (Real.sqrt_nonneg _)
  · show ∫ x, (a x - m) ^ 2 ∂μ ≤ ∫ x, a x ^ 2 ∂μ
    have : ∀ x, (a x - m) ^ 2 = a x ^ 2 - 2 * m * a x + m ^ 2 := fun x => by ring
    simp_rw [this]
    rw [integral_add (f := fun x => a x ^ 2 - 2 * m * a x) (g := fun _ => m ^ 2)
      (ha2.sub (hai.const_mul _)) (integrable_const _),
      integral_sub (f := fun x => a x ^ 2) (g := fun x => 2 * m * a x) ha2 (hai.const_mul _),
      integral_const_mul, integral_const]
    simp only [probReal_univ, smul_eq_mul, one_mul]
    nlinarith [sq_nonneg m]
  · show ∫ x, (g x - c) ^ 2 ∂μ ≤ ∫ x, B x ^ 2 ∂μ
    refine integral_mono hgc2 hB2 fun x => ?_
    have := hgB x
    have h0 : 0 ≤ B x := (abs_nonneg _).trans this
    simpa [sq_abs] using pow_le_pow_left₀ (abs_nonneg _) this 2

theorem sum_dist_le (g : ℕ → ℝ) (hg : ∀ k, 0 ≤ g k) (N m : ℕ) (hm : m < N) :
    ∑ n ∈ Finset.range N, g (max m n - min m n) ≤ 2 * ∑ k ∈ Finset.range N, g k := by
  rw [Finset.range_eq_Ico, ← Finset.sum_Ico_consecutive _ (Nat.zero_le m) hm.le]
  have h1 : ∑ n ∈ Finset.Ico 0 m, g (max m n - min m n) ≤ ∑ k ∈ Finset.range N, g k := by
    rw [← Finset.range_eq_Ico]
    have : ∀ n ∈ Finset.range m, g (max m n - min m n) = g (m - n) := fun n hn => by
      rw [Finset.mem_range] at hn
      rw [max_eq_left hn.le, min_eq_right hn.le]
    rw [Finset.sum_congr rfl this, ← Finset.sum_range_reflect]
    have e2 : ∀ j ∈ Finset.range m, g (m - (m - 1 - j)) = g (j + 1) := fun j hj => by
      rw [Finset.mem_range] at hj; congr 1; omega
    rw [Finset.sum_congr rfl e2]
    calc ∑ j ∈ Finset.range m, g (j + 1) = ∑ k ∈ Finset.Ico 1 (m + 1), g k := by
          rw [Finset.sum_Ico_eq_sum_range]; simp [add_comm]
      _ ≤ ∑ k ∈ Finset.range N, g k := by
          refine Finset.sum_le_sum_of_subset_of_nonneg ?_ fun k _ _ => hg k
          intro k hk; simp only [Finset.mem_Ico, Finset.mem_range] at hk ⊢; omega
  have h2 : ∑ n ∈ Finset.Ico m N, g (max m n - min m n) ≤ ∑ k ∈ Finset.range N, g k := by
    have : ∀ n ∈ Finset.Ico m N, g (max m n - min m n) = g (n - m) := fun n hn => by
      rw [Finset.mem_Ico] at hn
      rw [max_eq_right hn.1, min_eq_left hn.1]
    rw [Finset.sum_congr rfl this, Finset.sum_Ico_eq_sum_range]
    simp only [add_tsub_cancel_left]
    refine Finset.sum_le_sum_of_subset_of_nonneg ?_ fun k _ _ => hg k
    intro k hk; simp only [Finset.mem_range] at hk ⊢; omega
  have e : ∑ k ∈ Finset.Ico 0 N, g k = ∑ k ∈ Finset.range N, g k := by rw [Finset.range_eq_Ico]
  linarith

/-- Variance of a weighted sum with covariances controlled by a function of the lag. -/
theorem var_wsum_le [IsProbabilityMeasure μ] (N : ℕ) (D : ℕ → Ω → ℝ)
    (hD : ∀ n, AEStronglyMeasurable (D n) μ) (hD2 : ∀ n, Integrable (fun x => D n x ^ 2) μ)
    (w : ℕ → ℝ) (η : ℝ) (hw0 : ∀ n, 0 ≤ w n) (hwη : ∀ n, w n ≤ η) (g : ℕ → ℝ)
    (hg0 : ∀ k, 0 ≤ g k)
    (hcov : ∀ m n, m ≤ n → |∫ x, D m x * D n x ∂μ - (∫ x, D m x ∂μ) * ∫ x, D n x ∂μ| ≤ g (n - m)) :
    ∫ x, (∑ n ∈ Finset.range N, w n * D n x
        - ∫ y, ∑ n ∈ Finset.range N, w n * D n y ∂μ) ^ 2 ∂μ
      ≤ 2 * η * (∑ n ∈ Finset.range N, w n) * ∑ k ∈ Finset.range N, g k := by
  have hDi : ∀ n, Integrable (D n) μ := fun n => integrable_of_sq (hD n) (hD2 n)
  set m : ℕ → ℝ := fun n => ∫ x, D n x ∂μ
  set Dc : ℕ → Ω → ℝ := fun n x => D n x - m n
  have hDc : ∀ n, AEStronglyMeasurable (Dc n) μ := fun n => (hD n).sub aestronglyMeasurable_const
  have hDc2 : ∀ n, Integrable (fun x => Dc n x ^ 2) μ := fun n => by
    have : ∀ x, Dc n x ^ 2 = D n x ^ 2 - 2 * m n * D n x + m n ^ 2 := fun x => by
      simp only [Dc]; ring
    simp_rw [this]
    exact ((hD2 n).sub ((hDi n).const_mul _)).add (integrable_const _)
  have e0 : ∫ y, ∑ n ∈ Finset.range N, w n * D n y ∂μ = ∑ n ∈ Finset.range N, w n * m n := by
    rw [integral_finsetSum _ fun n _ => (hDi n).const_mul _]
    exact Finset.sum_congr rfl fun n _ => integral_const_mul _ _
  have e1 : ∀ x, ∑ n ∈ Finset.range N, w n * D n x - ∫ y, ∑ n ∈ Finset.range N, w n * D n y ∂μ
      = ∑ n ∈ Finset.range N, w n * Dc n x := fun x => by
    rw [e0, ← Finset.sum_sub_distrib]
    exact Finset.sum_congr rfl fun n _ => by simp only [Dc]; ring
  simp_rw [e1, sq, Finset.sum_mul_sum]
  have hprod : ∀ i j, Integrable (fun x => Dc i x * Dc j x) μ := fun i j =>
    integrable_mul_of_sq (hDc i) (hDc j) (hDc2 i) (hDc2 j)
  rw [integral_finsetSum _ fun i _ => integrable_finsetSum _ fun j _ =>
    ((hprod i j).const_mul (w i * w j)).congr (Filter.Eventually.of_forall fun x => by ring)]
  have hcv : ∀ i j, ∫ x, Dc i x * Dc j x ∂μ ≤ g (max i j - min i j) := by
    intro i j
    have e : ∫ x, Dc i x * Dc j x ∂μ = ∫ x, D i x * D j x ∂μ - m i * m j := by
      have : ∀ x, Dc i x * Dc j x = D i x * D j x - m j * D i x - m i * D j x + m i * m j :=
        fun x => by simp only [Dc]; ring
      simp_rw [this]
      have hij := integrable_mul_of_sq (hD i) (hD j) (hD2 i) (hD2 j)
      rw [integral_add (f := fun x => D i x * D j x - m j * D i x - m i * D j x)
        (g := fun _ => m i * m j)
        (((hij.sub ((hDi i).const_mul _)).sub ((hDi j).const_mul _))) (integrable_const _),
        integral_sub (f := fun x => D i x * D j x - m j * D i x) (g := fun x => m i * D j x)
        (hij.sub ((hDi i).const_mul _)) ((hDi j).const_mul _),
        integral_sub (f := fun x => D i x * D j x) (g := fun x => m j * D i x)
        hij ((hDi i).const_mul _), integral_const_mul, integral_const_mul,
        integral_const]
      simp only [probReal_univ, smul_eq_mul, one_mul, m]; ring
    rw [e]
    rcases le_total i j with hij | hij
    · rw [max_eq_right hij, min_eq_left hij]
      exact (le_abs_self _).trans (hcov i j hij)
    · rw [max_eq_left hij, min_eq_right hij]
      have := hcov j i hij
      rw [mul_comm (m i)]
      have e' : ∫ x, D i x * D j x ∂μ = ∫ x, D j x * D i x ∂μ := by
        congr 1; funext x; ring
      rw [e']
      exact (le_abs_self _).trans this
  calc ∑ i ∈ Finset.range N, ∫ x, ∑ j ∈ Finset.range N, w i * Dc i x * (w j * Dc j x) ∂μ
      = ∑ i ∈ Finset.range N, ∑ j ∈ Finset.range N, w i * w j * ∫ x, Dc i x * Dc j x ∂μ := by
        refine Finset.sum_congr rfl fun i _ => ?_
        rw [integral_finsetSum _ fun j _ =>
          ((hprod i j).const_mul (w i * w j)).congr (Filter.Eventually.of_forall fun x => by ring)]
        refine Finset.sum_congr rfl fun j _ => ?_
        rw [← integral_const_mul]; congr 1; funext x; ring
    _ ≤ ∑ i ∈ Finset.range N, ∑ j ∈ Finset.range N, w i * η * g (max i j - min i j) := by
        refine Finset.sum_le_sum fun i _ => Finset.sum_le_sum fun j _ => ?_
        have hgij : 0 ≤ g (max i j - min i j) := hg0 _
        calc w i * w j * ∫ x, Dc i x * Dc j x ∂μ ≤ w i * w j * g (max i j - min i j) :=
              mul_le_mul_of_nonneg_left (hcv i j) (mul_nonneg (hw0 i) (hw0 j))
          _ ≤ w i * η * g (max i j - min i j) := by
              gcongr
              · exact hw0 i
              · exact hwη j
    _ = ∑ i ∈ Finset.range N, w i * η * ∑ j ∈ Finset.range N, g (max i j - min i j) := by
        refine Finset.sum_congr rfl fun i _ => ?_
        rw [Finset.mul_sum]
    _ ≤ ∑ i ∈ Finset.range N, w i * η * (2 * ∑ k ∈ Finset.range N, g k) := by
        refine Finset.sum_le_sum fun i hi => ?_
        have hη : 0 ≤ η := (hw0 i).trans (hwη i)
        exact mul_le_mul_of_nonneg_left (sum_dist_le g hg0 N i (Finset.mem_range.1 hi))
          (mul_nonneg (hw0 i) hη)
    _ = _ := by rw [← Finset.sum_mul, ← Finset.sum_mul]; ring

end cs

section markov
variable {E S : Type*} [MeasurableSpace E] (μ : Measure E)
  [IsProbabilityMeasure μ]

/-- Markov property in covariance form on the canonical product space. -/
theorem integral_markov (M : ℕ) (Sm Sn : (ℕ → E) → S) (Ψ : S → (ℕ → E) → S)
    (hSm : ∀ z z', Sm (splice M z z') = Sm z) (hSn : ∀ z z', Sn (splice M z z') = Ψ (Sm z) z')
    (F G : S → ℝ) (hFG : Integrable (fun z => F (Sm z) * G (Sn z)) (Measure.infinitePi fun _ => μ))
    (hG : Integrable (fun z => G (Sn z)) (Measure.infinitePi fun _ => μ)) :
    (∫ z, F (Sm z) * G (Sn z) ∂(Measure.infinitePi fun _ => μ)
      = ∫ z, F (Sm z) * ∫ z', G (Ψ (Sm z) z') ∂(Measure.infinitePi fun _ => μ)
          ∂(Measure.infinitePi fun _ => μ)) ∧
    (∫ z, G (Sn z) ∂(Measure.infinitePi fun _ => μ)
      = ∫ z, (∫ z', G (Ψ (Sm z) z') ∂(Measure.infinitePi fun _ => μ))
          ∂(Measure.infinitePi fun _ => μ)) := by
  constructor
  · rw [integral_splice μ M _ hFG]
    refine integral_congr_ae (Filter.Eventually.of_forall fun z => ?_)
    simp only [hSm, hSn]
    exact integral_const_mul _ _
  · rw [integral_splice μ M _ hG]
    refine integral_congr_ae (Filter.Eventually.of_forall fun z => ?_)
    simp only [hSn]

end markov

end


theorem integrable_and_le_of_lintegral {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω}
    {g : Ω → ℝ} (hg : AEStronglyMeasurable g μ) (h0 : ∀ x, 0 ≤ g x) {M : ℝ} (hM0 : 0 ≤ M)
    (hM : ∫⁻ x, ENNReal.ofReal (g x) ∂μ ≤ ENNReal.ofReal M) :
    Integrable g μ ∧ ∫ x, g x ∂μ ≤ M := by
  refine ⟨⟨hg, (hasFiniteIntegral_iff_ofReal (Filter.Eventually.of_forall h0)).2
    (lt_of_le_of_lt hM ENNReal.ofReal_lt_top)⟩, ?_⟩
  rw [integral_eq_lintegral_of_nonneg_ae (Filter.Eventually.of_forall h0) hg]
  calc (∫⁻ x, ENNReal.ofReal (g x) ∂μ).toReal ≤ (ENNReal.ofReal M).toReal :=
        ENNReal.toReal_mono ENNReal.ofReal_ne_top hM
    _ = M := ENNReal.toReal_ofReal hM0

section ell
variable {d : ℕ} {b : SDEState d → SDEState d} {L α σ h : ℝ}

/-- Second moment of the Euler chain around `x₀`, as an integrable function with explicit bound. -/
theorem eulerSeq_sq_moment (hLip : ∀ x y, ‖b x - b y‖ ≤ L * ‖x - y‖)
    (hC : MLLangevin.ConvexA1.CondC b α) (hα : 0 < α) (hαL : α ≤ L) (hh : 0 < h)
    (hhα : h ≤ α / (2 * L ^ 2)) (x x₀ : SDEState d) (n : ℕ) :
    Integrable (fun z => ‖eulerSeq b σ h x z n - x₀‖ ^ 2) (noiseLaw d h) ∧
    ∫ z, ‖eulerSeq b σ h x z n - x₀‖ ^ 2 ∂noiseLaw d h
      ≤ ‖x - x₀‖ ^ 2 + (‖b x₀‖ ^ 2 * (1 / L ^ 2 + 2 / α ^ 2) + 2 * σ ^ 2 * d / α) := by
  have hbm : Measurable b := (continuous_of_normLip b hLip).measurable
  have hL2 : 0 < L ^ 2 := by have := lt_of_lt_of_le hα hαL; positivity
  have hq0 : 0 ≤ 1 - α * h / 2 := by
    rw [le_div_iff₀ (by positivity)] at hhα; nlinarith
  have hq1 : (1 - α * h / 2) ^ n ≤ 1 := pow_le_one₀ hq0 (by nlinarith)
  have hm := eulerSeq_moment b σ h hLip hC hα hαL hh hhα x x₀ n
  have hM0 : 0 ≤ ‖x - x₀‖ ^ 2 + (‖b x₀‖ ^ 2 * (1 / L ^ 2 + 2 / α ^ 2) + 2 * σ ^ 2 * d / α) := by
    positivity
  refine integrable_and_le_of_lintegral ?_ (fun _ => sq_nonneg _) hM0 (hm.trans
    (ENNReal.ofReal_le_ofReal ?_))
  · exact ((((measurable_eulerSeq_z b σ h hbm x n).sub measurable_const).norm).pow_const 2).aestronglyMeasurable
  · have := mul_le_of_le_one_right (sq_nonneg ‖x - x₀‖) hq1
    linarith

theorem eulerSeq_dist_le (hLip : ∀ x y, ‖b x - b y‖ ≤ L * ‖x - y‖)
    (hC : MLLangevin.ConvexA1.CondC b α) (hα : 0 < α) (hαL : α ≤ L) (hh : 0 < h)
    (hhα : h ≤ α / (2 * L ^ 2)) (x y : SDEState d) (z : ℕ → SDEState d) (k : ℕ) :
    ‖eulerSeq b σ h x z k - eulerSeq b σ h y z k‖
      ≤ Real.sqrt (1 - 2 * α * h + h ^ 2 * L ^ 2) ^ k * ‖x - y‖ := by
  have hL2 : 0 < L ^ 2 := by have := lt_of_lt_of_le hα hαL; positivity
  have h2 : 2 * α * h ≤ 1 := by
    rw [le_div_iff₀ (by positivity)] at hhα
    have : α ^ 2 ≤ L ^ 2 := by nlinarith
    nlinarith
  have hρ : 0 ≤ 1 - 2 * α * h + h ^ 2 * L ^ 2 := by nlinarith [sq_nonneg (h * L)]
  have hpow : Real.sqrt ((1 - 2 * α * h + h ^ 2 * L ^ 2) ^ k)
      = Real.sqrt (1 - 2 * α * h + h ^ 2 * L ^ 2) ^ k := by
    rw [← Real.sqrt_sq (pow_nonneg (Real.sqrt_nonneg _) k), ← pow_mul, mul_comm k 2, pow_mul,
      Real.sq_sqrt hρ]
  have := eulerSeq_contract b σ h hLip hC hα.le hαL hh.le x y z k
  rw [← Real.sqrt_le_sqrt_iff (by positivity), Real.sqrt_sq (norm_nonneg _),
    Real.sqrt_mul (pow_nonneg hρ k), Real.sqrt_sq (norm_nonneg _), hpow] at this
  exact this

/-- Lipschitz test functions of the Euler chain are integrable. -/
theorem integrable_lip_eulerSeq (hLip : ∀ x y, ‖b x - b y‖ ≤ L * ‖x - y‖)
    (hC : MLLangevin.ConvexA1.CondC b α) (hα : 0 < α) (hαL : α ≤ L) (hh : 0 < h)
    (hhα : h ≤ α / (2 * L ^ 2)) {f : SDEState d → ℝ} {K : ℝ≥0} (hf : LipschitzWith K f)
    (x : SDEState d) (n : ℕ) :
    Integrable (fun z => f (eulerSeq b σ h x z n)) (noiseLaw d h) := by
  have hbm : Measurable b := (continuous_of_normLip b hLip).measurable
  have hm := (eulerSeq_sq_moment (σ := σ) hLip hC hα hαL hh hhα x x n).1
  have hn : Integrable (fun z => ‖eulerSeq b σ h x z n - x‖) (noiseLaw d h) :=
    integrable_of_sq (((measurable_eulerSeq_z b σ h hbm x n).sub measurable_const).norm.aestronglyMeasurable)
      (by simpa using hm)
  refine Integrable.mono' ((integrable_const |f x|).add (hn.const_mul K))
    (hf.continuous.measurable.comp (measurable_eulerSeq_z b σ h hbm x n)).aestronglyMeasurable
    (Filter.Eventually.of_forall fun z => ?_)
  have := hf.dist_le_mul (eulerSeq b σ h x z n) x
  rw [Real.dist_eq, dist_eq_norm] at this
  simp only [Real.norm_eq_abs, Pi.add_apply]
  have := abs_sub_abs_le_abs_sub (f (eulerSeq b σ h x z n)) (f x)
  linarith

/-- Weak contraction: `|E f(X^x_k) − E f(X^y_k)| ≤ [f] q^k |x − y|`. -/
theorem abs_integral_lip_eulerSeq_sub_le (hLip : ∀ x y, ‖b x - b y‖ ≤ L * ‖x - y‖)
    (hC : MLLangevin.ConvexA1.CondC b α) (hα : 0 < α) (hαL : α ≤ L) (hh : 0 < h)
    (hhα : h ≤ α / (2 * L ^ 2)) {f : SDEState d → ℝ} {K : ℝ≥0} (hf : LipschitzWith K f)
    (x y : SDEState d) (k : ℕ) :
    |∫ z, f (eulerSeq b σ h x z k) ∂noiseLaw d h - ∫ z, f (eulerSeq b σ h y z k) ∂noiseLaw d h|
      ≤ K * Real.sqrt (1 - 2 * α * h + h ^ 2 * L ^ 2) ^ k * ‖x - y‖ := by
  rw [← integral_sub (integrable_lip_eulerSeq hLip hC hα hαL hh hhα hf x k)
    (integrable_lip_eulerSeq hLip hC hα hαL hh hhα hf y k)]
  refine (abs_integral_le_integral_abs).trans ?_
  have hb : ∀ z, |f (eulerSeq b σ h x z k) - f (eulerSeq b σ h y z k)|
      ≤ K * Real.sqrt (1 - 2 * α * h + h ^ 2 * L ^ 2) ^ k * ‖x - y‖ := fun z => by
    have h1 := hf.dist_le_mul (eulerSeq b σ h x z k) (eulerSeq b σ h y z k)
    rw [Real.dist_eq, dist_eq_norm] at h1
    have h2 := eulerSeq_dist_le (σ := σ) hLip hC hα hαL hh hhα x y z k
    calc _ ≤ K * ‖eulerSeq b σ h x z k - eulerSeq b σ h y z k‖ := h1
      _ ≤ K * (Real.sqrt (1 - 2 * α * h + h ^ 2 * L ^ 2) ^ k * ‖x - y‖) :=
          mul_le_mul_of_nonneg_left h2 K.2
      _ = _ := by ring
  calc ∫ z, |f (eulerSeq b σ h x z k) - f (eulerSeq b σ h y z k)| ∂noiseLaw d h
      ≤ ∫ z, K * Real.sqrt (1 - 2 * α * h + h ^ 2 * L ^ 2) ^ k * ‖x - y‖ ∂noiseLaw d h :=
        integral_mono_of_nonneg (Filter.Eventually.of_forall fun _ => abs_nonneg _)
          (integrable_const _) (Filter.Eventually.of_forall hb)
    _ = _ := by simp

theorem integral_norm_le_sqrt {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω} [IsProbabilityMeasure μ]
    {g : Ω → ℝ} (hg : AEStronglyMeasurable g μ) (hg2 : Integrable (fun x => g x ^ 2) μ) :
    ∫ x, |g x| ∂μ ≤ Real.sqrt (∫ x, g x ^ 2 ∂μ) := by
  have := abs_integral_mul_le_sqrt (a := fun x => |g x|) (b := fun _ => (1 : ℝ)) hg.norm
    aestronglyMeasurable_const (by simpa using hg2) (by simp)
  simp only [mul_one, sq_abs, one_pow, integral_const, probReal_univ, smul_eq_mul,
    Real.sqrt_one] at this
  exact (le_abs_self _).trans this

/-- Markov property for the Euler chain, integral form. -/

theorem lip_shift_le (hLip : ∀ x y, ‖b x - b y‖ ≤ L * ‖x - y‖)
    (hC : MLLangevin.ConvexA1.CondC b α) (hα : 0 < α) (hαL : α ≤ L) (hh : 0 < h)
    (hhα : h ≤ α / (2 * L ^ 2)) {f : SDEState d → ℝ} {K : ℝ≥0} (hf : LipschitzWith K f)
    (x₀ : SDEState d) (j k : ℕ) :
    |∫ z, f (eulerSeq b σ h x₀ z (j + k)) ∂noiseLaw d h - ∫ z, f (eulerSeq b σ h x₀ z k) ∂noiseLaw d h|
      ≤ K * Real.sqrt (1 - 2 * α * h + h ^ 2 * L ^ 2) ^ k
          * Real.sqrt (‖b x₀‖ ^ 2 * (1 / L ^ 2 + 2 / α ^ 2) + 2 * σ ^ 2 * d / α) := by
  have hbm : Measurable b := (continuous_of_normLip b hLip).measurable
  set q := Real.sqrt (1 - 2 * α * h + h ^ 2 * L ^ 2)
  set φ : SDEState d → ℝ := fun y => ∫ z', f (eulerSeq b σ h y z' k) ∂noiseLaw d h with hφ
  have hjoint : Measurable (fun p : (ℕ → SDEState d) × (ℕ → SDEState d) =>
      f (eulerSeq b σ h (eulerSeq b σ h x₀ p.1 j) p.2 k)) :=
    hf.continuous.measurable.comp ((measurable_eulerSeq b σ h hbm k).comp
      (((measurable_eulerSeq_z b σ h hbm x₀ j).comp measurable_fst).prodMk measurable_snd))
  have hφm : StronglyMeasurable (fun z => φ (eulerSeq b σ h x₀ z j)) :=
    hjoint.stronglyMeasurable.integral_prod_right'
  have e1 : ∫ z, f (eulerSeq b σ h x₀ z (j + k)) ∂noiseLaw d h
      = ∫ z, φ (eulerSeq b σ h x₀ z j) ∂noiseLaw d h := by
    unfold noiseLaw
    rw [integral_splice _ j _ (integrable_lip_eulerSeq hLip hC hα hαL hh hhα hf x₀ (j + k))]
    refine integral_congr_ae (Filter.Eventually.of_forall fun z => ?_)
    simp only [hφ, eulerSeq_splice_add]
    rfl
  have hmom := eulerSeq_sq_moment (σ := σ) hLip hC hα hαL hh hhα x₀ x₀ j
  simp only [sub_self, norm_zero, ne_eq, OfNat.ofNat_ne_zero, not_false_eq_true, zero_pow,
    zero_add] at hmom
  have hnm : AEStronglyMeasurable (fun z => ‖eulerSeq b σ h x₀ z j - x₀‖) (noiseLaw d h) :=
    ((measurable_eulerSeq_z b σ h hbm x₀ j).sub measurable_const).norm.aestronglyMeasurable
  have hn1 : Integrable (fun z => ‖eulerSeq b σ h x₀ z j - x₀‖) (noiseLaw d h) :=
    integrable_of_sq hnm (by simpa using hmom.1)
  have hbd : ∀ z, |φ (eulerSeq b σ h x₀ z j) - φ x₀| ≤ K * q ^ k * ‖eulerSeq b σ h x₀ z j - x₀‖ :=
    fun z => abs_integral_lip_eulerSeq_sub_le hLip hC hα hαL hh hhα hf _ _ k
  have hφi : Integrable (fun z => φ (eulerSeq b σ h x₀ z j)) (noiseLaw d h) := by
    refine Integrable.mono' ((integrable_const |φ x₀|).add (hn1.const_mul (K * q ^ k)))
      hφm.aestronglyMeasurable (Filter.Eventually.of_forall fun z => ?_)
    simp only [Real.norm_eq_abs, Pi.add_apply]
    have := abs_sub_abs_le_abs_sub (φ (eulerSeq b σ h x₀ z j)) (φ x₀)
    linarith [hbd z]
  rw [e1, show ∫ z, f (eulerSeq b σ h x₀ z k) ∂noiseLaw d h = φ x₀ from rfl,
    show φ x₀ = ∫ _z, φ x₀ ∂noiseLaw d h by simp, ← integral_sub hφi (integrable_const _)]
  refine (abs_integral_le_integral_abs).trans ?_
  calc ∫ z, |φ (eulerSeq b σ h x₀ z j) - φ x₀| ∂noiseLaw d h
      ≤ ∫ z, K * q ^ k * ‖eulerSeq b σ h x₀ z j - x₀‖ ∂noiseLaw d h :=
        integral_mono_of_nonneg (Filter.Eventually.of_forall fun _ => abs_nonneg _)
          (hn1.const_mul _) (Filter.Eventually.of_forall hbd)
    _ = K * q ^ k * ∫ z, |‖eulerSeq b σ h x₀ z j - x₀‖| ∂noiseLaw d h := by
        rw [integral_const_mul]; simp
    _ ≤ K * q ^ k * Real.sqrt (∫ z, ‖eulerSeq b σ h x₀ z j - x₀‖ ^ 2 ∂noiseLaw d h) := by
        gcongr
        exact integral_norm_le_sqrt hnm hmom.1
    _ ≤ _ := by
        gcongr
        exact hmom.2

/-- Existence of `ℓ_h = lim_n E f(X̄^h_n)` with a geometric rate. -/
theorem ell_exists (hLip : ∀ x y, ‖b x - b y‖ ≤ L * ‖x - y‖)
    (hC : MLLangevin.ConvexA1.CondC b α) (hα : 0 < α) (hαL : α ≤ L) (hh : 0 < h)
    (hhα : h ≤ α / (2 * L ^ 2)) {f : SDEState d → ℝ} {K : ℝ≥0} (hf : LipschitzWith K f)
    (x₀ : SDEState d) :
    ∃ ℓ : ℝ, ∀ k : ℕ, |∫ z, f (eulerSeq b σ h x₀ z k) ∂noiseLaw d h - ℓ|
      ≤ K * Real.sqrt (1 - 2 * α * h + h ^ 2 * L ^ 2) ^ k
          * Real.sqrt (‖b x₀‖ ^ 2 * (1 / L ^ 2 + 2 / α ^ 2) + 2 * σ ^ 2 * d / α) := by
  set m : ℕ → ℝ := fun k => ∫ z, f (eulerSeq b σ h x₀ z k) ∂noiseLaw d h with hm
  set q := Real.sqrt (1 - 2 * α * h + h ^ 2 * L ^ 2) with hq
  set C := (K : ℝ) * Real.sqrt (‖b x₀‖ ^ 2 * (1 / L ^ 2 + 2 / α ^ 2) + 2 * σ ^ 2 * d / α)
  have hL2 : 0 < L ^ 2 := by have := lt_of_lt_of_le hα hαL; positivity
  have hq1 : q < 1 := by
    rw [hq, Real.sqrt_lt' one_pos]
    rw [le_div_iff₀ (by positivity)] at hhα
    nlinarith [mul_pos hα hh]
  have hq0 : 0 ≤ q := Real.sqrt_nonneg _
  have hshift : ∀ j k, |m (j + k) - m k| ≤ C * q ^ k := fun j k => by
    have := lip_shift_le (σ := σ) hLip hC hα hαL hh hhα hf x₀ j k
    simp only [hm]
    calc _ ≤ _ := this
      _ = C * q ^ k := by ring
  have hcauchy : CauchySeq m := by
    refine cauchySeq_of_le_geometric q C hq1 fun n => ?_
    rw [Real.dist_eq, abs_sub_comm, add_comm n 1]
    exact hshift 1 n
  obtain ⟨ℓ, hℓ⟩ := cauchySeq_tendsto_of_complete hcauchy
  refine ⟨ℓ, fun k => ?_⟩
  have hlim : Filter.Tendsto (fun j => |m (j + k) - m k|) Filter.atTop (nhds |ℓ - m k|) :=
    ((hℓ.comp (Filter.tendsto_add_atTop_nat k)).sub_const _).abs
  have := le_of_tendsto' hlim fun j => hshift j k
  rw [abs_sub_comm] at this
  calc |m k - ℓ| ≤ C * q ^ k := this
    _ = _ := by ring

end ell


end MLLangevin.ConvexA2

open MLLangevin.ConvexA2

theorem solution {d : ℕ} {b : SDEState d → SDEState d} {L α σ h : ℝ}
    (hLip : ∀ x y, ‖b x - b y‖ ≤ L * ‖x - y‖)
    (hC : MLLangevin.ConvexA1.CondC b α) (hα : 0 < α) (hαL : α ≤ L) (hh : 0 < h)
    (hhα : h ≤ α / (2 * L ^ 2)) {f : SDEState d → ℝ} {K : ℝ≥0} (hf : LipschitzWith K f)
    (x₀ : SDEState d) :
    ∃ ℓ : ℝ, ∀ k : ℕ, |∫ z, f (eulerSeq b σ h x₀ z k) ∂noiseLaw d h - ℓ|
      ≤ K * Real.sqrt (1 - 2 * α * h + h ^ 2 * L ^ 2) ^ k
          * Real.sqrt (‖b x₀‖ ^ 2 * (1 / L ^ 2 + 2 / α ^ 2) + 2 * σ ^ 2 * d / α) :=
  ell_exists hLip hC hα hαL hh hhα hf x₀

