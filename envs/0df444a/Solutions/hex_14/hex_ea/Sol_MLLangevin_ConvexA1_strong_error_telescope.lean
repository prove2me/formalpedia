-- Prove2me | solution 1 for MLLangevin.ConvexA1.strong_error_telescope
-- status  : ACCEPTED   (prove)
-- author  : @Shuze Chen
-- created : 2026-12-01T03:50:44.871725+00:00
-- url     : https://prove2.me/submissions/360d4003-6a30-43aa-ab61-accb521fc0ea

import Mathlib
import Definitions.hex_9f.hex_cb.Def_MLLangevin_ConvexA2_Canonical
import Definitions.hex_bb.hex_2d.Def_MLLangevin_ConvexA1_Setting
import Theorems.hex_d1.hex_10.Thm_MLLangevin_ConvexA2_brownian_grid_increments_iid

open MeasureTheory ProbabilityTheory EthierKurtz
open scoped ENNReal NNReal

namespace MLLangevin.ConvexA1
section
open MeasureTheory ProbabilityTheory
open scoped ENNReal NNReal
open MLLangevin.ConvexA2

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
open MLLangevin.ConvexA2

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
open MLLangevin.ConvexA2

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
open MLLangevin.ConvexA2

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
open EthierKurtz
open MLLangevin.ConvexA2

/-- Coarse noise built from fine noise: `(pairN z)_k = z_{2k} + z_{2k+1}`. -/
def pairN {E : Type*} [Add E] (z : ℕ → E) : ℕ → E := fun k => z (2 * k) + z (2 * k + 1)

theorem measurable_pairN {d : ℕ} : Measurable (pairN : (ℕ → SDEState d) → ℕ → SDEState d) :=
  measurable_pi_lambda _ fun k => (measurable_pi_apply _).add (measurable_pi_apply _)

theorem pairN_splice {E : Type*} [Add E] (m : ℕ) (z z' : ℕ → E) :
    pairN (splice (2 * m) z z') = splice m (pairN z) (pairN z') := by
  funext k
  simp only [pairN, splice]
  by_cases hk : k < m
  · simp [hk, show 2 * k < 2 * m by omega, show 2 * k + 1 < 2 * m by omega]
  · simp only [hk, if_false, show ¬ 2 * k < 2 * m by omega, show ¬ 2 * k + 1 < 2 * m by omega]
    congr 2 <;> omega

theorem integrable_norm_affine_sq_gaussInc' {d : ℕ} (s : ℝ) (y : SDEState d) (c : ℝ) :
    Integrable (fun ξ : SDEState d => ‖y + c • ξ‖ ^ 2) (gaussInc d s) := by
  refine Integrable.mono' ((integrable_const (2 * ‖y‖ ^ 2)).add
    ((integrable_norm_sq_gaussInc (d := d) s).const_mul (2 * c ^ 2))) (by fun_prop)
    (Filter.Eventually.of_forall fun ξ => ?_)
  simp only [Pi.add_apply, norm_pow, norm_norm]
  have := norm_add_le y (c • ξ)
  rw [norm_smul, Real.norm_eq_abs] at this
  have h0 : 0 ≤ ‖y + c • ξ‖ := norm_nonneg _
  nlinarith [sq_nonneg (‖y‖ - |c| * ‖ξ‖), sq_abs c, abs_nonneg c, norm_nonneg ξ, norm_nonneg y]

section
variable {d : ℕ} {b : SDEState d → SDEState d} {L α σ h : ℝ}

/-- Pointwise one-step confluence error (𝔞 = 1): one coarse step of size `h` from `v` versus two
fine steps of size `h/2` from `u`, first fine increment `ζ`. -/
theorem confl1_pt (hLip : ∀ x y, ‖b x - b y‖ ≤ L * ‖x - y‖) (hC : CondC b α)
    (hα : 0 < α) (hh : 0 < h) (hhL : h * L ^ 2 ≤ α / 2) (hαh : α * h ≤ 1) (u v ζ : SDEState d) :
    ‖(v + h • b v) - (u + (h / 2) • b u) - (h / 2) • b (u + (h / 2) • b u + σ • ζ)‖ ^ 2
      ≤ (1 - α * h / 2) * ‖v - u‖ ^ 2
        + 3 * h * L ^ 2 / (4 * α) * ‖(h / 2) • b u + σ • ζ‖ ^ 2 := by
  set A := (v + h • b v) - (u + h • b u) with hA
  set D := b u - b (u + (h / 2) • b u + σ • ζ) with hD
  have he : (v + h • b v) - (u + (h / 2) • b u) - (h / 2) • b (u + (h / 2) • b u + σ • ζ)
      = A + (h / 2) • D := by
    rw [hA, hD, smul_sub]
    have : h • b u = (h / 2) • b u + (h / 2) • b u := by rw [← add_smul]; ring_nf
    rw [this]; abel
  have hAb : ‖A‖ ^ 2 ≤ (1 - α * h) * ‖v - u‖ ^ 2 := by
    have := drift_step_contract b h hLip hC hh.le v u
    refine this.trans (mul_le_mul_of_nonneg_right ?_ (sq_nonneg _))
    nlinarith
  have hDb : ‖D‖ ≤ L * ‖(h / 2) • b u + σ • ζ‖ := by
    have h1 := hLip u (u + (h / 2) • b u + σ • ζ)
    have : u - (u + (h / 2) • b u + σ • ζ) = -((h / 2) • b u + σ • ζ) := by abel
    rwa [this, norm_neg] at h1
  have hL0 : 0 ≤ L * ‖(h / 2) • b u + σ • ζ‖ := (norm_nonneg _).trans hDb
  have hD2 : ‖D‖ ^ 2 ≤ L ^ 2 * ‖(h / 2) • b u + σ • ζ‖ ^ 2 := by
    have := pow_le_pow_left₀ (norm_nonneg _) hDb 2
    nlinarith
  rw [he]
  have hexp : ‖A + (h / 2) • D‖ ^ 2 = ‖A‖ ^ 2 + h * inner ℝ A D + h ^ 2 / 4 * ‖D‖ ^ 2 := by
    rw [norm_add_sq_real, inner_smul_right, norm_smul, mul_pow, Real.norm_eq_abs, sq_abs]; ring
  rw [hexp]
  set a := ‖A‖
  set δ := ‖D‖
  have hin : h * inner ℝ A D ≤ h * (a * δ) :=
    mul_le_mul_of_nonneg_left (real_inner_le_norm _ _) hh.le
  have hyoung : h * (a * δ) ≤ α * h / 2 * a ^ 2 + h / (2 * α) * δ ^ 2 := by
    have : 0 ≤ h * (α * a - δ) ^ 2 / (2 * α) := by positivity
    have e : h * (α * a - δ) ^ 2 / (2 * α) = α * h / 2 * a ^ 2 + h / (2 * α) * δ ^ 2 - h * (a * δ) := by
      field_simp; ring
    linarith
  have hδc : h ^ 2 / 4 * δ ^ 2 ≤ h / (4 * α) * δ ^ 2 := by
    apply mul_le_mul_of_nonneg_right _ (sq_nonneg _)
    rw [div_le_div_iff₀ (by norm_num) (by positivity)]
    nlinarith
  have hfin : a ^ 2 + α * h / 2 * a ^ 2 ≤ (1 - α * h / 2) * ‖v - u‖ ^ 2 := by
    have h1 : (1 + α * h / 2) * a ^ 2 ≤ (1 + α * h / 2) * ((1 - α * h) * ‖v - u‖ ^ 2) :=
      mul_le_mul_of_nonneg_left hAb (by positivity)
    nlinarith [mul_nonneg (sq_nonneg (α * h)) (sq_nonneg ‖v - u‖)]
  have hcoef : h / (2 * α) * δ ^ 2 + h / (4 * α) * δ ^ 2
      ≤ 3 * h * L ^ 2 / (4 * α) * ‖(h / 2) • b u + σ • ζ‖ ^ 2 := by
    have e : h / (2 * α) * δ ^ 2 + h / (4 * α) * δ ^ 2 = 3 * h / (4 * α) * δ ^ 2 := by
      field_simp; ring
    rw [e]
    have : 3 * h * L ^ 2 / (4 * α) * ‖(h / 2) • b u + σ • ζ‖ ^ 2
        = 3 * h / (4 * α) * (L ^ 2 * ‖(h / 2) • b u + σ • ζ‖ ^ 2) := by ring
    rw [this]
    exact mul_le_mul_of_nonneg_left hD2 (by positivity)
  linarith

/-- The one-step confluence integrand averaged over the first fine increment. -/
theorem confl1_one_step (hLip : ∀ x y, ‖b x - b y‖ ≤ L * ‖x - y‖) (hC : CondC b α)
    (hα : 0 < α) (hh : 0 < h) (hhL : h * L ^ 2 ≤ α / 2) (hαh : α * h ≤ 1) (u v : SDEState d) :
    ∫⁻ ζ, ENNReal.ofReal (‖(v + h • b v) - (u + (h / 2) • b u)
        - (h / 2) • b (u + (h / 2) • b u + σ • ζ)‖ ^ 2) ∂gaussInc d (h / 2)
      ≤ ENNReal.ofReal ((1 - α * h / 2) * ‖v - u‖ ^ 2
          + h ^ 2 * (3 * L ^ 2 / (4 * α) * (h / 4 * ‖b u‖ ^ 2 + σ ^ 2 * d / 2))) := by
  have hρ : 0 ≤ 1 - α * h / 2 := by linarith
  have hc : 0 ≤ 3 * h * L ^ 2 / (4 * α) := by positivity
  refine (lintegral_mono fun ζ => ENNReal.ofReal_le_ofReal
    (confl1_pt (σ := σ) hLip hC hα hh hhL hαh u v ζ)).trans ?_
  have hint : Integrable (fun ζ : SDEState d => (1 - α * h / 2) * ‖v - u‖ ^ 2
      + 3 * h * L ^ 2 / (4 * α) * ‖(h / 2) • b u + σ • ζ‖ ^ 2) (gaussInc d (h / 2)) :=
    (integrable_const _).add ((integrable_norm_affine_sq_gaussInc' (h / 2) _ σ).const_mul _)
  rw [← ofReal_integral_eq_lintegral_ofReal hint (Filter.Eventually.of_forall fun ζ => by
    simp only [Pi.zero_apply]; positivity)]
  refine ENNReal.ofReal_le_ofReal (le_of_eq ?_)
  rw [integral_add (integrable_const _) ((integrable_norm_affine_sq_gaussInc' (h / 2) _ σ).const_mul _),
    integral_const, integral_const_mul, integral_norm_add_sq_gaussInc (h / 2) (by linarith)]
  simp only [probReal_univ, one_smul, norm_smul, Real.norm_eq_abs, abs_of_pos (by linarith : 0 < h / 2)]
  ring

/-- Pair chain: fine chain of step `h/2` from `x` driven by `z`, coarse chain of step `h` from `y`
driven by `pairN z`. One step of the recursion for the squared gap. -/
theorem confl1_step (hLip : ∀ x y, ‖b x - b y‖ ≤ L * ‖x - y‖) (hC : CondC b α)
    (hα : 0 < α) (hh : 0 < h) (hhL : h * L ^ 2 ≤ α / 2) (hαh : α * h ≤ 1)
    (x y : SDEState d) (n : ℕ) :
    ∫⁻ z, ENNReal.ofReal (‖eulerSeq b σ h y (pairN z) (n + 1)
        - eulerSeq b σ (h / 2) x z (2 * (n + 1))‖ ^ 2) ∂noiseLaw d (h / 2)
      ≤ ∫⁻ z, ENNReal.ofReal ((1 - α * h / 2) * ‖eulerSeq b σ h y (pairN z) n
          - eulerSeq b σ (h / 2) x z (2 * n)‖ ^ 2
          + h ^ 2 * (3 * L ^ 2 / (4 * α) * (h / 4 * ‖b (eulerSeq b σ (h / 2) x z (2 * n))‖ ^ 2
            + σ ^ 2 * d / 2))) ∂noiseLaw d (h / 2) := by
  have hbm : Measurable b := (continuous_of_normLip b hLip).measurable
  have hF : Measurable (fun z : ℕ → SDEState d =>
      ENNReal.ofReal (‖eulerSeq b σ h y (pairN z) (n + 1)
        - eulerSeq b σ (h / 2) x z (2 * (n + 1))‖ ^ 2)) := by
    refine ENNReal.measurable_ofReal.comp (((((measurable_eulerSeq_z b σ h hbm y (n + 1)).comp
      measurable_pairN).sub (measurable_eulerSeq_z b σ (h / 2) hbm x _)).norm).pow_const 2)
  unfold noiseLaw at *
  rw [lintegral_splice _ (2 * n) _ hF]
  refine lintegral_mono fun z => ?_
  set v := eulerSeq b σ h y (pairN z) n with hv
  set u := eulerSeq b σ (h / 2) x z (2 * n) with hu
  have key : ∀ z' : ℕ → SDEState d,
      eulerSeq b σ h y (pairN (splice (2 * n) z z')) (n + 1)
        - eulerSeq b σ (h / 2) x (splice (2 * n) z z') (2 * (n + 1))
      = (v + h • b v) - (u + (h / 2) • b u) - (h / 2) • b (u + (h / 2) • b u + σ • z' 0) := by
    intro z'
    have e1 : eulerSeq b σ h y (pairN (splice (2 * n) z z')) n = v := by
      rw [pairN_splice]; exact eulerSeq_splice_le b σ h y n _ _ n le_rfl
    have e2 : eulerSeq b σ (h / 2) x (splice (2 * n) z z') (2 * n) = u :=
      eulerSeq_splice_le b σ (h / 2) x (2 * n) z z' (2 * n) le_rfl
    have s0 : splice (2 * n) z z' (2 * n) = z' 0 := by simp [splice]
    have s1 : splice (2 * n) z z' (2 * n + 1) = z' 1 := by simp [splice]
    have hp : pairN (splice (2 * n) z z') n = z' 0 + z' 1 := by
      simp only [pairN]; rw [s0, s1]
    rw [eulerSeq_succ, e1, hp, show 2 * (n + 1) = 2 * n + 1 + 1 by ring, eulerSeq_succ,
      eulerSeq_succ, e2, s0, s1]
    simp only [smul_add]
    abel
  simp_rw [key]
  rw [lintegral_eval_zero _ (fun ζ => ENNReal.ofReal (‖(v + h • b v) - (u + (h / 2) • b u)
      - (h / 2) • b (u + (h / 2) • b u + σ • ζ)‖ ^ 2)) (by fun_prop)]
  exact confl1_one_step (σ := σ) hLip hC hα hh hhL hαh u v

/-- Integrated drift moment along the fine chain. -/
theorem confl1_beta_integral (hLip : ∀ x y, ‖b x - b y‖ ≤ L * ‖x - y‖) (hC : CondC b α)
    (hα : 0 < α) (hαL : α ≤ L) (hh : 0 < h) (hhα : h ≤ α / (2 * L ^ 2))
    (x xs : SDEState d) (k : ℕ) :
    ∫⁻ z, ENNReal.ofReal (3 * L ^ 2 / (4 * α) * (h / 4 * ‖b (eulerSeq b σ (h / 2) x z k)‖ ^ 2
        + σ ^ 2 * d / 2)) ∂noiseLaw d (h / 2)
      ≤ ENNReal.ofReal (3 * L ^ 2 / (4 * α) * (h / 4 * (2 * ‖b xs‖ ^ 2 + 2 * L ^ 2 *
          (‖x - xs‖ ^ 2 + (‖b xs‖ ^ 2 * (1 / L ^ 2 + 2 / α ^ 2) + 2 * σ ^ 2 * d / α)))
          + σ ^ 2 * d / 2)) := by
  have hbm : Measurable b := (continuous_of_normLip b hLip).measurable
  have hL : 0 < L := lt_of_lt_of_le hα hαL
  have hL2 : 0 < L ^ 2 := by positivity
  set c1 := 3 * L ^ 2 / (4 * α) * (h / 4) with hc1
  set c0 := 3 * L ^ 2 / (4 * α) * (σ ^ 2 * d / 2) with hc0
  have hc10 : 0 ≤ c1 := by positivity
  have hc00 : 0 ≤ c0 := by positivity
  have hmom := eulerSeq_moment b σ (h / 2) hLip hC hα hαL (by linarith)
    (by linarith) x xs k
  have hpt : ∀ z : ℕ → SDEState d,
      ENNReal.ofReal (3 * L ^ 2 / (4 * α) * (h / 4 * ‖b (eulerSeq b σ (h / 2) x z k)‖ ^ 2
        + σ ^ 2 * d / 2))
      ≤ ENNReal.ofReal (c1 * (2 * ‖b xs‖ ^ 2) + c0)
        + ENNReal.ofReal (c1 * (2 * L ^ 2)) * ENNReal.ofReal (‖eulerSeq b σ (h / 2) x z k - xs‖ ^ 2) := by
    intro z
    rw [← ENNReal.ofReal_mul (by positivity), ← ENNReal.ofReal_add (by positivity) (by positivity)]
    refine ENNReal.ofReal_le_ofReal ?_
    set X := eulerSeq b σ (h / 2) x z k
    have hb : ‖b X‖ ^ 2 ≤ 2 * ‖b xs‖ ^ 2 + 2 * L ^ 2 * ‖X - xs‖ ^ 2 := by
      have h1 := hLip X xs
      have h2 : ‖b X‖ ≤ ‖b xs‖ + L * ‖X - xs‖ := by
        have := norm_le_insert' (b X) (b xs)
        linarith [norm_sub_rev (b X) (b xs)]
      have h3 : 0 ≤ L * ‖X - xs‖ := (norm_nonneg _).trans h1
      nlinarith [sq_nonneg (‖b xs‖ - L * ‖X - xs‖), norm_nonneg (b X), norm_nonneg (b xs)]
    have e : 3 * L ^ 2 / (4 * α) * (h / 4 * ‖b X‖ ^ 2 + σ ^ 2 * d / 2) = c1 * ‖b X‖ ^ 2 + c0 := by
      rw [hc1, hc0]; ring
    rw [e]
    nlinarith [mul_le_mul_of_nonneg_left hb hc10]
  have hmX : Measurable fun z => ENNReal.ofReal (‖eulerSeq b σ (h / 2) x z k - xs‖ ^ 2) :=
    ENNReal.measurable_ofReal.comp
      ((((measurable_eulerSeq_z b σ (h / 2) hbm x k).sub measurable_const).norm).pow_const 2)
  refine (lintegral_mono hpt).trans ?_
  rw [lintegral_add_left measurable_const, lintegral_const, measure_univ, mul_one,
    lintegral_const_mul _ hmX]
  have hq0 : 0 ≤ 1 - α * (h / 2) / 2 := by
    have : α * h ≤ 1 := by
      have : h * L ^ 2 ≤ α / 2 := by rw [le_div_iff₀ (by positivity)] at hhα; linarith
      nlinarith
    nlinarith
  have hmom' : ENNReal.ofReal (c1 * (2 * ‖b xs‖ ^ 2) + c0) + ENNReal.ofReal (c1 * (2 * L ^ 2)) *
      ∫⁻ z, ENNReal.ofReal (‖eulerSeq b σ (h / 2) x z k - xs‖ ^ 2) ∂noiseLaw d (h / 2)
      ≤ ENNReal.ofReal (c1 * (2 * ‖b xs‖ ^ 2) + c0) + ENNReal.ofReal (c1 * (2 * L ^ 2)) *
        ENNReal.ofReal (‖x - xs‖ ^ 2 * (1 - α * (h / 2) / 2) ^ k
          + (‖b xs‖ ^ 2 * (1 / L ^ 2 + 2 / α ^ 2) + 2 * σ ^ 2 * d / α)) := by gcongr
  refine hmom'.trans ?_
  rw [← ENNReal.ofReal_mul (by positivity), ← ENNReal.ofReal_add (by positivity) (by positivity)]
  refine ENNReal.ofReal_le_ofReal ?_
  have hq : (1 - α * (h / 2) / 2) ^ k ≤ 1 := pow_le_one₀ hq0 (by nlinarith)
  have : ‖x - xs‖ ^ 2 * (1 - α * (h / 2) / 2) ^ k ≤ ‖x - xs‖ ^ 2 :=
    mul_le_of_le_one_right (sq_nonneg _) hq
  have e : 3 * L ^ 2 / (4 * α) * (h / 4 * (2 * ‖b xs‖ ^ 2 + 2 * L ^ 2 *
          (‖x - xs‖ ^ 2 + (‖b xs‖ ^ 2 * (1 / L ^ 2 + 2 / α ^ 2) + 2 * σ ^ 2 * d / α)))
          + σ ^ 2 * d / 2)
      = c1 * (2 * ‖b xs‖ ^ 2) + c0 + c1 * (2 * L ^ 2) *
          (‖x - xs‖ ^ 2 + (‖b xs‖ ^ 2 * (1 / L ^ 2 + 2 / α ^ 2) + 2 * σ ^ 2 * d / α)) := by
    rw [hc1, hc0]; ring
  rw [e]
  nlinarith [mul_nonneg hc10 hL2.le]

/-- Discrete confluence for `𝔞 = 1` on the canonical noise space, for the pair chain started at
`(x, y)`: `E|Ȳ^{h,y}_n − X̄^{h/2,x}_{2n}|² ≤ (1 − αh/2)^n |y − x|² + (2h/α) B`. -/
theorem confl1_canonical (hLip : ∀ x y, ‖b x - b y‖ ≤ L * ‖x - y‖) (hC : CondC b α)
    (hα : 0 < α) (hαL : α ≤ L) (hh : 0 < h) (hhα : h ≤ α / (2 * L ^ 2))
    (x y xs : SDEState d) (n : ℕ) :
    ∫⁻ z, ENNReal.ofReal (‖eulerSeq b σ h y (pairN z) n
        - eulerSeq b σ (h / 2) x z (2 * n)‖ ^ 2) ∂noiseLaw d (h / 2)
      ≤ ENNReal.ofReal ((1 - α * h / 2) ^ n * ‖y - x‖ ^ 2 + 2 * h / α *
          (3 * L ^ 2 / (4 * α) * (h / 4 * (2 * ‖b xs‖ ^ 2 + 2 * L ^ 2 *
          (‖x - xs‖ ^ 2 + (‖b xs‖ ^ 2 * (1 / L ^ 2 + 2 / α ^ 2) + 2 * σ ^ 2 * d / α)))
          + σ ^ 2 * d / 2))) := by
  have hbm : Measurable b := (continuous_of_normLip b hLip).measurable
  have hL : 0 < L := lt_of_lt_of_le hα hαL
  have hL2 : 0 < L ^ 2 := by positivity
  have hhL : h * L ^ 2 ≤ α / 2 := by rw [le_div_iff₀ (by positivity)] at hhα; linarith
  have hαh : α * h ≤ 1 := by nlinarith
  set Bb := 3 * L ^ 2 / (4 * α) * (h / 4 * (2 * ‖b xs‖ ^ 2 + 2 * L ^ 2 *
          (‖x - xs‖ ^ 2 + (‖b xs‖ ^ 2 * (1 / L ^ 2 + 2 / α ^ 2) + 2 * σ ^ 2 * d / α)))
          + σ ^ 2 * d / 2) with hBb
  have hB0 : 0 ≤ Bb := by positivity
  have hρ : 0 ≤ 1 - α * h / 2 := by linarith
  induction n with
  | zero =>
    simp only [eulerSeq_zero, pow_zero, one_mul, Nat.mul_zero, lintegral_const, measure_univ,
      mul_one]
    exact ENNReal.ofReal_le_ofReal (by have : 0 ≤ 2 * h / α * Bb := by positivity
                                       linarith)
  | succ n ih =>
    refine (confl1_step (σ := σ) hLip hC hα hh hhL hαh x y n).trans ?_
    have hm1 : Measurable (fun z : ℕ → SDEState d => ENNReal.ofReal ((1 - α * h / 2) *
        ‖eulerSeq b σ h y (pairN z) n - eulerSeq b σ (h / 2) x z (2 * n)‖ ^ 2)) :=
      ENNReal.measurable_ofReal.comp ((((((measurable_eulerSeq_z b σ h hbm y n).comp
        measurable_pairN).sub (measurable_eulerSeq_z b σ (h / 2) hbm x _)).norm).pow_const 2).const_mul _)
    calc _ ≤ ∫⁻ z, (ENNReal.ofReal ((1 - α * h / 2) *
          ‖eulerSeq b σ h y (pairN z) n - eulerSeq b σ (h / 2) x z (2 * n)‖ ^ 2)
          + ENNReal.ofReal (h ^ 2) * ENNReal.ofReal (3 * L ^ 2 / (4 * α) *
              (h / 4 * ‖b (eulerSeq b σ (h / 2) x z (2 * n))‖ ^ 2 + σ ^ 2 * d / 2)))
            ∂noiseLaw d (h / 2) := by
          refine lintegral_mono fun z => ?_
          rw [← ENNReal.ofReal_mul (by positivity)]
          exact ENNReal.ofReal_add_le
      _ = ENNReal.ofReal (1 - α * h / 2) * ∫⁻ z, ENNReal.ofReal (
          ‖eulerSeq b σ h y (pairN z) n - eulerSeq b σ (h / 2) x z (2 * n)‖ ^ 2) ∂noiseLaw d (h / 2)
          + ENNReal.ofReal (h ^ 2) * ∫⁻ z, ENNReal.ofReal (3 * L ^ 2 / (4 * α) *
              (h / 4 * ‖b (eulerSeq b σ (h / 2) x z (2 * n))‖ ^ 2 + σ ^ 2 * d / 2))
              ∂noiseLaw d (h / 2) := by
          rw [lintegral_add_left hm1, ← lintegral_const_mul' _ _ ENNReal.ofReal_ne_top,
            ← lintegral_const_mul' _ _ ENNReal.ofReal_ne_top]
          congr 1
          refine lintegral_congr fun z => ?_
          rw [← ENNReal.ofReal_mul hρ]
      _ ≤ ENNReal.ofReal (1 - α * h / 2) * ENNReal.ofReal ((1 - α * h / 2) ^ n * ‖y - x‖ ^ 2
            + 2 * h / α * Bb) + ENNReal.ofReal (h ^ 2) * ENNReal.ofReal Bb := by
          gcongr
          exact confl1_beta_integral (σ := σ) hLip hC hα hαL hh hhα x xs (2 * n)
      _ = ENNReal.ofReal ((1 - α * h / 2) ^ (n + 1) * ‖y - x‖ ^ 2 + 2 * h / α * Bb) := by
          rw [← ENNReal.ofReal_mul hρ, ← ENNReal.ofReal_mul (by positivity),
            ← ENNReal.ofReal_add (by positivity) (by positivity)]
          congr 1
          field_simp
          ring

end

end

section
open MeasureTheory ProbabilityTheory EthierKurtz
open scoped ENNReal NNReal
open MLLangevin.ConvexA2

theorem eulerChain_eq_eulerSeq {Ω : Type*} {d : ℕ} (b : SDEState d → SDEState d) (σ h : ℝ)
    (x : SDEState d) (W : ℝ≥0 → Ω → SDEState d) (n : ℕ) (ω : Ω) :
    eulerChain b σ h x W n ω = eulerSeq b σ h x
      (fun k => W (((k + 1 : ℕ) : ℝ) * h).toNNReal ω - W (((k : ℕ) : ℝ) * h).toNNReal ω) n := by
  induction n with
  | zero => rfl
  | succ n ih => rw [eulerChain]; dsimp only; rw [ih]; rfl

theorem incr_pair {Ω : Type*} {d : ℕ} (W : ℝ≥0 → Ω → SDEState d) (γ : ℝ) (ω : Ω) (k : ℕ) :
    W (((k + 1 : ℕ) : ℝ) * γ).toNNReal ω - W (((k : ℕ) : ℝ) * γ).toNNReal ω
      = (W (((2 * k + 1 : ℕ) : ℝ) * (γ / 2)).toNNReal ω - W (((2 * k : ℕ) : ℝ) * (γ / 2)).toNNReal ω)
        + (W (((2 * k + 1 + 1 : ℕ) : ℝ) * (γ / 2)).toNNReal ω
          - W (((2 * k + 1 : ℕ) : ℝ) * (γ / 2)).toNNReal ω) := by
  have e1 : ((k + 1 : ℕ) : ℝ) * γ = ((2 * k + 1 + 1 : ℕ) : ℝ) * (γ / 2) := by push_cast; ring
  have e2 : ((k : ℕ) : ℝ) * γ = ((2 * k : ℕ) : ℝ) * (γ / 2) := by push_cast; ring
  rw [e1, e2]; abel

theorem eLpNorm_two_le_of_lintegral {α : Type*} [MeasurableSpace α] {μ : Measure α} {d : ℕ}
    (f : α → SDEState d) (M : ℝ) (hM : 0 ≤ M)
    (h : ∫⁻ x, ENNReal.ofReal (‖f x‖ ^ 2) ∂μ ≤ ENNReal.ofReal M) :
    eLpNorm f 2 μ ≤ ENNReal.ofReal (Real.sqrt M) := by
  rw [eLpNorm_eq_lintegral_rpow_enorm_toReal (by norm_num) (by norm_num)]
  have e : ∀ x, ‖f x‖ₑ ^ (2 : ℝ≥0∞).toReal = ENNReal.ofReal (‖f x‖ ^ 2) := fun x => by
    rw [← ofReal_norm, ENNReal.toReal_ofNat, ENNReal.ofReal_rpow_of_nonneg (norm_nonneg _)
      (by norm_num)]
    norm_cast
  simp_rw [e]
  calc (∫⁻ x, ENNReal.ofReal (‖f x‖ ^ 2) ∂μ) ^ (1 / (2 : ℝ≥0∞).toReal)
      ≤ (ENNReal.ofReal M) ^ (1 / (2 : ℝ≥0∞).toReal) :=
        ENNReal.rpow_le_rpow h (by norm_num)
    _ = ENNReal.ofReal (Real.sqrt M) := by
        rw [ENNReal.ofReal_rpow_of_nonneg hM (by norm_num), Real.sqrt_eq_rpow]
        norm_num

/-- The grid increments of `W` with step `h`, as a sequence. -/
noncomputable def incr {Ω : Type*} {d : ℕ} (W : ℝ≥0 → Ω → SDEState d) (h : ℝ) (ω : Ω) :
    ℕ → SDEState d :=
  fun k => W (((k + 1 : ℕ) : ℝ) * h).toNNReal ω - W (((k : ℕ) : ℝ) * h).toNNReal ω

theorem measurable_incr {Ω : Type*} [MeasurableSpace Ω] {d : ℕ} {P : Measure Ω}
    {W : ℝ≥0 → Ω → SDEState d} (hW : IsStandardBrownian P W) (h : ℝ) :
    Measurable (incr W h) :=
  measurable_pi_lambda _ fun _ => (hW.1 _).sub (hW.1 _)

theorem eulerChain_eq_incr {Ω : Type*} {d : ℕ} (b : SDEState d → SDEState d) (σ h : ℝ)
    (x : SDEState d) (W : ℝ≥0 → Ω → SDEState d) (n : ℕ) (ω : Ω) :
    eulerChain b σ h x W n ω = eulerSeq b σ h x (incr W h ω) n :=
  eulerChain_eq_eulerSeq b σ h x W n ω

theorem eulerChain_coarse_eq {Ω : Type*} {d : ℕ} (b : SDEState d → SDEState d) (σ h : ℝ)
    (x : SDEState d) (W : ℝ≥0 → Ω → SDEState d) (n : ℕ) (ω : Ω) :
    eulerChain b σ h x W n ω = eulerSeq b σ h x (pairN (incr W (h / 2) ω)) n := by
  rw [eulerChain_eq_eulerSeq]
  congr 1
  funext k
  rw [incr_pair W h ω k]
  rfl

theorem c2a1_le {d : ℕ} (b : SDEState d → SDEState d) (L α σ h : ℝ) (hα : 0 < α) (hαL : α ≤ L)
    (hh : 0 < h) (hhα : h ≤ α / (2 * L ^ 2)) (x₀ : SDEState d) :
    2 * h / α * (3 * L ^ 2 / (4 * α) * (h / 4 * (2 * ‖b x₀‖ ^ 2 + 2 * L ^ 2 *
          (‖x₀ - x₀‖ ^ 2 + (‖b x₀‖ ^ 2 * (1 / L ^ 2 + 2 / α ^ 2) + 2 * σ ^ 2 * d / α)))
          + σ ^ 2 * d / 2))
      ≤ h * (3 / 2 * (L ^ 2 * α⁻¹ ^ 3 * ‖b x₀‖ ^ 2 + L ^ 2 * σ ^ 2 * α⁻¹ ^ 2 * (d : ℝ))) := by
  have hL : 0 < L := lt_of_lt_of_le hα hαL
  have hL2 : 0 < L ^ 2 := by positivity
  have hhL : h * L ^ 2 ≤ α / 2 := by rw [le_div_iff₀ (by positivity)] at hhα; linarith
  have hB := sq_nonneg ‖b x₀‖
  have hd : (0 : ℝ) ≤ d := Nat.cast_nonneg d
  -- inner bound: h/4 (2|b|² + 2L² M²) + σ²d/2 ≤ |b|²/α + σ²d
  have i1 : h / 4 * (2 * ‖b x₀‖ ^ 2) ≤ ‖b x₀‖ ^ 2 / (4 * α) := by
    have : h ≤ 1 / (2 * α) := by
      have : α / (2 * L ^ 2) ≤ 1 / (2 * α) := by
        rw [div_le_div_iff₀ (by positivity) (by positivity)]; nlinarith
      linarith
    have : h / 4 * (2 * ‖b x₀‖ ^ 2) ≤ 1 / (2 * α) / 4 * (2 * ‖b x₀‖ ^ 2) := by gcongr
    calc _ ≤ 1 / (2 * α) / 4 * (2 * ‖b x₀‖ ^ 2) := this
      _ = _ := by field_simp
  have i2 : h / 4 * (2 * L ^ 2 * (‖x₀ - x₀‖ ^ 2 + (‖b x₀‖ ^ 2 * (1 / L ^ 2 + 2 / α ^ 2)
      + 2 * σ ^ 2 * d / α))) ≤ 3 * ‖b x₀‖ ^ 2 / (4 * α) + σ ^ 2 * d / 2 := by
    rw [sub_self, norm_zero]
    have hM : 0 ≤ (0:ℝ) ^ 2 + (‖b x₀‖ ^ 2 * (1 / L ^ 2 + 2 / α ^ 2) + 2 * σ ^ 2 * d / α) := by
      positivity
    have : h / 4 * (2 * L ^ 2 * ((0:ℝ) ^ 2 + (‖b x₀‖ ^ 2 * (1 / L ^ 2 + 2 / α ^ 2)
        + 2 * σ ^ 2 * d / α))) ≤ α / 4 * ((0:ℝ) ^ 2 + (‖b x₀‖ ^ 2 * (1 / L ^ 2 + 2 / α ^ 2)
        + 2 * σ ^ 2 * d / α)) := by
      have e : h / 4 * (2 * L ^ 2 * ((0:ℝ) ^ 2 + (‖b x₀‖ ^ 2 * (1 / L ^ 2 + 2 / α ^ 2)
        + 2 * σ ^ 2 * d / α))) = (h * L ^ 2) / 2 * ((0:ℝ) ^ 2 + (‖b x₀‖ ^ 2 * (1 / L ^ 2 + 2 / α ^ 2)
        + 2 * σ ^ 2 * d / α)) := by ring
      rw [e]
      have : h * L ^ 2 / 2 ≤ α / 4 := by linarith
      exact mul_le_mul_of_nonneg_right this hM
    refine this.trans ?_
    have eq0 : α / 4 * ((0:ℝ) ^ 2 + (‖b x₀‖ ^ 2 * (1 / L ^ 2 + 2 / α ^ 2) + 2 * σ ^ 2 * d / α))
        = α / 4 * (‖b x₀‖ ^ 2 * (1 / L ^ 2 + 2 / α ^ 2)) + σ ^ 2 * d / 2 := by
      field_simp; ring
    rw [eq0]
    suffices α / 4 * (‖b x₀‖ ^ 2 * (1 / L ^ 2 + 2 / α ^ 2)) ≤ 3 * ‖b x₀‖ ^ 2 / (4 * α) by linarith
    · skip
      have : α / 4 * (‖b x₀‖ ^ 2 * (1 / L ^ 2)) ≤ ‖b x₀‖ ^ 2 / (4 * α) := by
        rw [show α / 4 * (‖b x₀‖ ^ 2 * (1 / L ^ 2)) = ‖b x₀‖ ^ 2 * α / (4 * L ^ 2) by ring]
        rw [div_le_div_iff₀ (by positivity) (by positivity)]
        have : α * α ≤ L ^ 2 := by nlinarith
        nlinarith
      have e2 : α / 4 * (‖b x₀‖ ^ 2 * (2 / α ^ 2)) = 2 * ‖b x₀‖ ^ 2 / (4 * α) := by
        field_simp
      have e3 : α / 4 * (‖b x₀‖ ^ 2 * (1 / L ^ 2 + 2 / α ^ 2))
          = α / 4 * (‖b x₀‖ ^ 2 * (1 / L ^ 2)) + α / 4 * (‖b x₀‖ ^ 2 * (2 / α ^ 2)) := by ring
      rw [e3, e2]
      have e4 : 3 * ‖b x₀‖ ^ 2 / (4 * α) = ‖b x₀‖ ^ 2 / (4 * α) + 2 * ‖b x₀‖ ^ 2 / (4 * α) := by ring
      linarith
  have hin : h / 4 * (2 * ‖b x₀‖ ^ 2 + 2 * L ^ 2 * (‖x₀ - x₀‖ ^ 2 + (‖b x₀‖ ^ 2 * (1 / L ^ 2
      + 2 / α ^ 2) + 2 * σ ^ 2 * d / α))) + σ ^ 2 * d / 2 ≤ ‖b x₀‖ ^ 2 / α + σ ^ 2 * d := by
    have e : ‖b x₀‖ ^ 2 / α = ‖b x₀‖ ^ 2 / (4 * α) + 3 * ‖b x₀‖ ^ 2 / (4 * α) := by
      field_simp; ring
    nlinarith
  calc _ ≤ 2 * h / α * (3 * L ^ 2 / (4 * α) * (‖b x₀‖ ^ 2 / α + σ ^ 2 * d)) := by gcongr
    _ = _ := by field_simp; ring

theorem h2_bound_omega {d : ℕ} {Ω : Type*} [MeasurableSpace Ω] (P : Measure Ω)
    [IsProbabilityMeasure P] (W : ℝ≥0 → Ω → SDEState d) (hW : IsStandardBrownian P W)
    (b : SDEState d → SDEState d) (L α σ : ℝ) (hLip : ∀ x y, ‖b x - b y‖ ≤ L * ‖x - y‖)
    (hC : CondC b α) (hα : 0 < α) (hαL : α ≤ L) (x₀ : SDEState d)
    (γ : ℝ) (hγ : 0 < γ) (hγα : γ ≤ α / (2 * L ^ 2)) (n : ℕ) :
    eLpNorm (fun ω => eulerChain b σ γ x₀ W n ω - eulerChain b σ (γ / 2) x₀ W (2 * n) ω) 2 P
      ≤ ENNReal.ofReal (Real.sqrt (3 / 2 * (L ^ 2 * α⁻¹ ^ 3 * ‖b x₀‖ ^ 2
          + L ^ 2 * σ ^ 2 * α⁻¹ ^ 2 * (d : ℝ))) * Real.sqrt γ) := by
  set RHS := L ^ 2 * α⁻¹ ^ 3 * ‖b x₀‖ ^ 2 + L ^ 2 * σ ^ 2 * α⁻¹ ^ 2 * (d : ℝ) with hRHS
  have hbm : Measurable b := (continuous_of_normLip b hLip).measurable
  set I := incr W (γ / 2) with hI
  set F : (ℕ → SDEState d) → SDEState d := fun z =>
    eulerSeq b σ γ x₀ (pairN z) n - eulerSeq b σ (γ / 2) x₀ z (2 * n) with hF
  have hfun : (fun ω => eulerChain b σ γ x₀ W n ω - eulerChain b σ (γ / 2) x₀ W (2 * n) ω)
      = F ∘ I := by
    funext ω
    simp only [Function.comp_apply, hF, hI]
    rw [eulerChain_coarse_eq, eulerChain_eq_incr]
  have hImeas : Measurable I := measurable_incr hW _
  have hFm : Measurable F :=
    ((measurable_eulerSeq_z b σ γ hbm x₀ n).comp measurable_pairN).sub
      (measurable_eulerSeq_z b σ (γ / 2) hbm x₀ _)
  have hlaw : P.map I = noiseLaw d (γ / 2) :=
    brownian_grid_increments_iid P W hW (γ / 2) (by linarith)
  rw [hfun, ← eLpNorm_map_measure hFm.aestronglyMeasurable hImeas.aemeasurable, hlaw]
  have hconf := confl1_canonical (σ := σ) hLip hC hα hαL hγ hγα x₀ x₀ x₀ n
  set M := (1 - α * γ / 2) ^ n * ‖x₀ - x₀‖ ^ 2 + 2 * γ / α *
          (3 * L ^ 2 / (4 * α) * (γ / 4 * (2 * ‖b x₀‖ ^ 2 + 2 * L ^ 2 *
          (‖x₀ - x₀‖ ^ 2 + (‖b x₀‖ ^ 2 * (1 / L ^ 2 + 2 / α ^ 2) + 2 * σ ^ 2 * d / α)))
          + σ ^ 2 * d / 2)) with hM
  have h0 : ‖x₀ - x₀‖ ^ 2 = 0 := by simp
  have hMle : M ≤ γ * (3 / 2 * RHS) := by
    have := c2a1_le b L α σ γ hα hαL hγ hγα x₀
    rw [h0] at this
    rw [hM, h0, mul_zero, zero_add, hRHS]
    exact this
  have hM0 : 0 ≤ M := by rw [hM, h0, mul_zero, zero_add]; positivity
  refine (eLpNorm_two_le_of_lintegral F M hM0 hconf).trans (ENNReal.ofReal_le_ofReal ?_)
  calc Real.sqrt M ≤ Real.sqrt (γ * (3 / 2 * RHS)) := Real.sqrt_le_sqrt hMle
    _ = Real.sqrt (3 / 2 * RHS) * Real.sqrt γ := by
        rw [Real.sqrt_mul hγ.le, mul_comm]

/-- Proposition 5.1 (iii), `𝔞 = 1`: (H₂) with `c₂² ≤ (3/2)(L²α⁻³|b(x₀)|² + L²σ²α⁻²d)`. -/
theorem proposition_5_1_iii_a1 : ∃ cu : ℝ, ∀ {d : ℕ} (_hd : 0 < d) {Ω : Type} [MeasurableSpace Ω]
    (P : Measure Ω) [IsProbabilityMeasure P] (W : ℝ≥0 → Ω → SDEState d)
    (_hW : IsStandardBrownian P W)
    (b : SDEState d → SDEState d) (L α σ : ℝ) (_hLip : ∀ x y, ‖b x - b y‖ ≤ L * ‖x - y‖)
    (_hC : CondC b α) (_hα : 0 < α) (_hαL : α ≤ L) (_hσ : 0 < σ) (x₀ : SDEState d)
    (η₀ : ℝ) (_hη₀ : 0 < η₀) (_hη₀' : η₀ ≤ min (α / (2 * L ^ 2)) (1 / 2)),
    ∃ c₂ : ℝ, H2 P b σ W x₀ η₀ 1 c₂ ∧
      c₂ ^ 2 ≤ cu * (L ^ 2 * α⁻¹ ^ 3 * ‖b x₀‖ ^ 2 + L ^ 2 * σ ^ 2 * α⁻¹ ^ 2 * (d : ℝ)) := by
  refine ⟨3 / 2, ?_⟩
  intro d hd Ω _ P _ W hW b L α σ hLip hC hα hαL hσ x₀ η₀ hη₀ hη₀'
  set RHS := L ^ 2 * α⁻¹ ^ 3 * ‖b x₀‖ ^ 2 + L ^ 2 * σ ^ 2 * α⁻¹ ^ 2 * (d : ℝ) with hRHS
  have hL : 0 < L := lt_of_lt_of_le hα hαL
  have hd' : (0 : ℝ) < d := by exact_mod_cast hd
  have hRpos : 0 < RHS := by
    have : 0 < L ^ 2 * σ ^ 2 * α⁻¹ ^ 2 * (d : ℝ) := by positivity
    have : 0 ≤ L ^ 2 * α⁻¹ ^ 3 * ‖b x₀‖ ^ 2 := by positivity
    linarith
  refine ⟨Real.sqrt (3 / 2 * RHS), ⟨Real.sqrt_pos.2 (by linarith), ?_⟩, ?_⟩
  swap
  · rw [Real.sq_sqrt (by linarith)]
  intro γ hγ hγη n
  have hγα : γ ≤ α / (2 * L ^ 2) := hγη.trans (hη₀'.trans (min_le_left _ _))
  refine (h2_bound_omega P W hW b L α σ hLip hC hα hαL x₀ γ hγ hγα n).trans (le_of_eq ?_)
  rw [show ((1 : ℝ) / 2) = 1 / 2 by norm_num, ← Real.sqrt_eq_rpow]

end

section
open MeasureTheory ProbabilityTheory Filter Topology
open scoped ENNReal NNReal
open EthierKurtz
open MLLangevin.ConvexA2

section path
variable {d : ℕ} (b : SDEState d → SDEState d) {L : ℝ} (σ : ℝ) (x0 : SDEState d)
  (w X : ℝ≥0 → SDEState d)

/-- Grid increments of a deterministic path. -/
noncomputable def pincr (w : ℝ≥0 → SDEState d) (η : ℝ) : ℕ → SDEState d :=
  fun k => w (((k + 1 : ℕ) : ℝ) * η).toNNReal - w (((k : ℕ) : ℝ) * η).toNNReal

theorem path_incr_eq (hLip : ∀ x y, ‖b x - b y‖ ≤ L * ‖x - y‖) (hXc : Continuous X)
    (hX : ∀ t : ℝ≥0, X t = x0 + (∫ s in (0 : ℝ)..(t : ℝ), b (X s.toNNReal)) + σ • w t)
    (a c : ℝ) (ha : 0 ≤ a) (hac : a ≤ c) :
    X c.toNNReal - X a.toNNReal
      = (∫ s in a..c, b (X s.toNNReal)) + σ • (w c.toNNReal - w a.toNNReal) := by
  have hc : 0 ≤ c := ha.trans hac
  have hcont : Continuous (fun s : ℝ => b (X s.toNNReal)) :=
    (continuous_of_normLip b hLip).comp (hXc.comp continuous_real_toNNReal)
  rw [hX c.toNNReal, hX a.toNNReal, Real.coe_toNNReal _ hc, Real.coe_toNNReal _ ha]
  have := intervalIntegral.integral_interval_sub_left (hcont.intervalIntegrable (μ := volume) 0 c)
    (hcont.intervalIntegrable (μ := volume) 0 a)
  rw [smul_sub, ← this]
  abel

theorem euler_path_err (hL : 0 ≤ L) (hLip : ∀ x y, ‖b x - b y‖ ≤ L * ‖x - y‖)
    (hXc : Continuous X)
    (hX : ∀ t : ℝ≥0, X t = x0 + (∫ s in (0 : ℝ)..(t : ℝ), b (X s.toNNReal)) + σ • w t)
    (hw0 : w 0 = 0) (η T δ : ℝ) (hη : 0 < η) (hδ0 : 0 ≤ δ)
    (hδ : ∀ s t : ℝ, 0 ≤ s → s ≤ t → t ≤ s + η → t ≤ T → ‖X t.toNNReal - X s.toNNReal‖ ≤ δ)
    (m : ℕ) (hm : (m : ℝ) * η ≤ T) :
    ‖X ((m : ℝ) * η).toNNReal - eulerSeq b σ η x0 (pincr w η) m‖ ≤ ((1 + L * η) ^ m - 1) * δ := by
  induction m with
  | zero =>
    simp only [CharP.cast_eq_zero, zero_mul, Real.toNNReal_zero, eulerSeq_zero, pow_zero, sub_self,
      zero_mul]
    rw [hX 0]
    simp [hw0]
  | succ m ih =>
    have hm' : (m : ℝ) * η ≤ T := by
      have : (m : ℝ) * η ≤ ((m + 1 : ℕ) : ℝ) * η := by
        apply mul_le_mul_of_nonneg_right _ hη.le; push_cast; linarith
      linarith
    have ih' := ih hm'
    set a : ℝ := (m : ℝ) * η with ha
    set c : ℝ := ((m + 1 : ℕ) : ℝ) * η with hc
    have ha0 : 0 ≤ a := by positivity
    have hac : c = a + η := by rw [hc, ha]; push_cast; ring
    set Y := eulerSeq b σ η x0 (pincr w η) m with hY
    set e := X a.toNNReal - Y with he
    have hcont : Continuous (fun s : ℝ => b (X s.toNNReal)) :=
      (continuous_of_normLip b hLip).comp (hXc.comp continuous_real_toNNReal)
    have key : X c.toNNReal - eulerSeq b σ η x0 (pincr w η) (m + 1)
        = e + ∫ s in a..c, (b (X s.toNNReal) - b Y) := by
      rw [eulerSeq_succ, ← hY]
      have h1 := path_incr_eq b σ x0 w X hLip hXc hX a c ha0 (by rw [hac]; linarith)
      have h2 : X c.toNNReal = X a.toNNReal + ((∫ s in a..c, b (X s.toNNReal))
          + σ • (w c.toNNReal - w a.toNNReal)) := by rw [← h1]; abel
      rw [h2, intervalIntegral.integral_sub (hcont.intervalIntegrable _ _) intervalIntegrable_const,
        intervalIntegral.integral_const, hac]
      simp only [pincr, he]
      rw [show ((m + 1 : ℕ) : ℝ) * η = a + η by rw [← hac]]
      rw [show a + η - a = η by ring]
      abel
    rw [key]
    have hbound : ∀ s ∈ Set.uIoc a c, ‖b (X s.toNNReal) - b Y‖ ≤ L * (δ + ‖e‖) := by
      intro s hs
      rw [Set.uIoc_of_le (by rw [hac]; linarith)] at hs
      obtain ⟨hs1, hs2⟩ := hs
      refine (hLip _ _).trans (mul_le_mul_of_nonneg_left ?_ hL)
      have : X s.toNNReal - Y = (X s.toNNReal - X a.toNNReal) + e := by rw [he]; abel
      rw [this]
      refine (norm_add_le _ _).trans (add_le_add ?_ le_rfl)
      exact hδ a s ha0 hs1.le (by rw [hac] at hs2; linarith) (by
        have : c ≤ T := by rw [hc]; exact hm
        linarith)
    have hint := intervalIntegral.norm_integral_le_of_norm_le_const hbound
    rw [show |c - a| = η by rw [hac, add_sub_cancel_left, abs_of_pos hη]] at hint
    calc ‖e + ∫ s in a..c, (b (X s.toNNReal) - b Y)‖
        ≤ ‖e‖ + L * (δ + ‖e‖) * η := (norm_add_le _ _).trans (add_le_add le_rfl hint)
      _ = (1 + L * η) * ‖e‖ + L * η * δ := by ring
      _ ≤ (1 + L * η) * (((1 + L * η) ^ m - 1) * δ) + L * η * δ := by
          gcongr
      _ = ((1 + L * η) ^ (m + 1) - 1) * δ := by ring

/-- Pathwise convergence of the Euler scheme with steps `h 2^{-k}` to the solution at time `nh`. -/
theorem euler_path_tendsto (hL : 0 ≤ L) (hLip : ∀ x y, ‖b x - b y‖ ≤ L * ‖x - y‖)
    (hXc : Continuous X)
    (hX : ∀ t : ℝ≥0, X t = x0 + (∫ s in (0 : ℝ)..(t : ℝ), b (X s.toNNReal)) + σ • w t)
    (hw0 : w 0 = 0) (h : ℝ) (hh : 0 < h) (n : ℕ) :
    Tendsto (fun k : ℕ => eulerSeq b σ (h / 2 ^ k) x0 (pincr w (h / 2 ^ k)) (n * 2 ^ k)) atTop
      (𝓝 (X ((n : ℝ) * h).toNNReal)) := by
  set T : ℝ := (n : ℝ) * h with hT
  have hT0 : 0 ≤ T := by positivity
  have hp : Continuous (fun s : ℝ => X s.toNNReal) := hXc.comp continuous_real_toNNReal
  have huc : UniformContinuousOn (fun s : ℝ => X s.toNNReal) (Set.Icc 0 T) :=
    isCompact_Icc.uniformContinuousOn_of_continuous hp.continuousOn
  rw [Metric.uniformContinuousOn_iff_le] at huc
  have hmk : ∀ k : ℕ, ((n * 2 ^ k : ℕ) : ℝ) * (h / 2 ^ k) = T := by
    intro k; rw [hT]; push_cast; field_simp
  rw [Metric.tendsto_atTop]
  intro ε hε
  set K := Real.exp (L * T) with hK
  have hK1 : 1 ≤ K := Real.one_le_exp (by positivity)
  obtain ⟨δ', hδ'pos, hδ'⟩ := huc (ε / (2 * K)) (by positivity)
  obtain ⟨k0, hk0⟩ : ∃ k0 : ℕ, h / 2 ^ k0 < δ' := by
    obtain ⟨k0, hk0⟩ := exists_pow_lt_of_lt_one (div_pos hδ'pos hh) (by norm_num : (1 / 2 : ℝ) < 1)
    refine ⟨k0, ?_⟩
    have h1 : h * (1 / 2) ^ k0 < δ' := by rwa [lt_div_iff₀ hh, mul_comm] at hk0
    calc h / 2 ^ k0 = h * (1 / 2) ^ k0 := by rw [one_div_pow]; ring
      _ < δ' := h1
  refine ⟨k0, fun k hk => ?_⟩
  have hηk : h / 2 ^ k ≤ h / 2 ^ k0 :=
    div_le_div_of_nonneg_left hh.le (by positivity) (pow_le_pow_right₀ (by norm_num) hk)
  have hη : 0 < h / 2 ^ k := by positivity
  have herr := euler_path_err b σ x0 w X hL hLip hXc hX hw0 (h / 2 ^ k) T (ε / (2 * K)) hη
    (by positivity) (fun s t hs hst hts htT => by
      rw [norm_sub_rev]
      refine hδ' s ⟨hs, by linarith⟩ t ⟨hs.trans hst, htT⟩ ?_
      rw [Real.dist_eq, abs_of_nonpos (by linarith)]
      linarith) (n * 2 ^ k) (by rw [hmk k])
  rw [hmk k] at herr
  rw [dist_comm, dist_eq_norm]
  have hpow : (1 + L * (h / 2 ^ k)) ^ (n * 2 ^ k) ≤ K := by
    rw [hK]
    calc (1 + L * (h / 2 ^ k)) ^ (n * 2 ^ k) ≤ (Real.exp (L * (h / 2 ^ k))) ^ (n * 2 ^ k) :=
          pow_le_pow_left₀ (by positivity) (by linarith [Real.add_one_le_exp (L * (h / 2 ^ k))]) _
      _ = Real.exp (L * T) := by
          rw [← Real.exp_nat_mul, ← hmk k]; congr 1; push_cast; ring
  calc _ ≤ ((1 + L * (h / 2 ^ k)) ^ (n * 2 ^ k) - 1) * (ε / (2 * K)) := herr
    _ ≤ K * (ε / (2 * K)) := by gcongr; linarith
    _ = ε / 2 := by field_simp
    _ < ε := by linarith

end path

end

section
open MeasureTheory ProbabilityTheory Filter Topology
open scoped ENNReal NNReal
open EthierKurtz
open MLLangevin.ConvexA2

section omega
variable {d : ℕ} {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}

theorem brownian_zero_ae {W : ℝ≥0 → Ω → SDEState d} (hW : IsStandardBrownian P W) :
    ∀ᵐ ω ∂P, W 0 ω = 0 := by
  have h : ∀ i : Fin d, ∀ᵐ ω ∂P, W 0 ω i = 0 := fun i =>
    (hW.2.2.1 i).toIsPreBrownianReal.eval_zero_ae_eq_zero
  rw [← ae_all_iff] at h
  filter_upwards [h] with ω hω
  ext i
  simpa using hω i

theorem measurable_eulerChain {W : ℝ≥0 → Ω → SDEState d} (hW : IsStandardBrownian P W)
    (b : SDEState d → SDEState d) {L : ℝ} (hLip : ∀ x y, ‖b x - b y‖ ≤ L * ‖x - y‖)
    (σ γ : ℝ) (x : SDEState d) (n : ℕ) : Measurable (eulerChain b σ γ x W n) := by
  have hbm : Measurable b := (continuous_of_normLip b hLip).measurable
  have : eulerChain b σ γ x W n = fun ω => eulerSeq b σ γ x (incr W γ ω) n := by
    funext ω; exact eulerChain_eq_incr b σ γ x W n ω
  rw [this]
  exact (measurable_eulerSeq_z b σ γ hbm x n).comp (measurable_incr hW γ)

theorem chain_tendsto_ae {W : ℝ≥0 → Ω → SDEState d} (hW : IsStandardBrownian P W)
    (b : SDEState d → SDEState d) {L : ℝ} (hL : 0 ≤ L) (hLip : ∀ x y, ‖b x - b y‖ ≤ L * ‖x - y‖)
    (σ : ℝ) (x : SDEState d) (X : ℝ≥0 → Ω → SDEState d) (hX : IsAddSolution b σ W x X)
    (h : ℝ) (hh : 0 < h) (n : ℕ) :
    ∀ᵐ ω ∂P, Tendsto (fun k : ℕ => eulerChain b σ (h / 2 ^ k) x W (n * 2 ^ k) ω) atTop
      (𝓝 (X (gridTime n h) ω)) := by
  filter_upwards [brownian_zero_ae hW] with ω hω
  have := euler_path_tendsto b σ x (fun t => W t ω) (fun t => X t ω) hL hLip (hX.1 ω) (hX.2 ω)
    hω h hh n
  simp_rw [eulerChain_eq_incr]
  exact this

/-- Strong error by telescoping over the dyadic steps `h 2^{-k}` (Fatou in `L²`). -/
theorem strong_error_tsum {W : ℝ≥0 → Ω → SDEState d} (hW : IsStandardBrownian P W)
    (b : SDEState d → SDEState d) {L : ℝ} (hL : 0 ≤ L) (hLip : ∀ x y, ‖b x - b y‖ ≤ L * ‖x - y‖)
    (σ : ℝ) (x : SDEState d) (X : ℝ≥0 → Ω → SDEState d) (hX : IsAddSolution b σ W x X)
    (h : ℝ) (hh : 0 < h) (n : ℕ) :
    eLpNorm (fun ω => X (gridTime n h) ω - eulerChain b σ h x W n ω) 2 P
      ≤ ∑' k : ℕ, eLpNorm (fun ω => eulerChain b σ (h / 2 ^ k) x W (n * 2 ^ k) ω
          - eulerChain b σ (h / 2 ^ k / 2) x W (2 * (n * 2 ^ k)) ω) 2 P := by
  set c : ℕ → Ω → SDEState d := fun k => eulerChain b σ (h / 2 ^ k) x W (n * 2 ^ k) with hc
  have hc_succ : ∀ k, c (k + 1) = eulerChain b σ (h / 2 ^ k / 2) x W (2 * (n * 2 ^ k)) := by
    intro k; simp only [hc]; congr 1
    · rw [pow_succ, div_div]
    · ring
  have hcm : ∀ k, Measurable (c k) := fun k => measurable_eulerChain hW b hLip σ _ x _
  set F : ℕ → Ω → SDEState d := fun K ω => ∑ k ∈ Finset.range K, (c (k + 1) ω - c k ω) with hF
  have hFtel : ∀ K ω, F K ω = c K ω - c 0 ω := by
    intro K ω; simp only [hF]; exact Finset.sum_range_sub (fun k => c k ω) K
  have hc0 : c 0 = eulerChain b σ h x W n := by simp [hc]
  have hlim : ∀ᵐ ω ∂P, Tendsto (fun K => F K ω) atTop
      (𝓝 (X (gridTime n h) ω - eulerChain b σ h x W n ω)) := by
    filter_upwards [chain_tendsto_ae hW b hL hLip σ x X hX h hh n] with ω hω
    simp_rw [hFtel, hc0]
    exact hω.sub tendsto_const_nhds
  have hFm : ∀ K, AEStronglyMeasurable (F K) P := fun K =>
    (Finset.measurable_sum _ fun k _ => (hcm (k + 1)).sub (hcm k)).aestronglyMeasurable
  refine (MeasureTheory.Lp.eLpNorm_lim_le_liminf_eLpNorm hFm _ hlim).trans ?_
  refine Filter.liminf_le_of_frequently_le' (Frequently.of_forall fun K => ?_)
  calc eLpNorm (F K) 2 P
      ≤ ∑ k ∈ Finset.range K, eLpNorm (fun ω => c (k + 1) ω - c k ω) 2 P := by
        have := eLpNorm_sum_le (f := fun k ω => c (k + 1) ω - c k ω) (s := Finset.range K)
          (μ := P) (p := 2) (fun k _ => ((hcm (k + 1)).sub (hcm k)).aestronglyMeasurable)
          (by norm_num)
        convert this using 2
        funext ω; simp [hF]
    _ = ∑ k ∈ Finset.range K, eLpNorm (fun ω => eulerChain b σ (h / 2 ^ k) x W (n * 2 ^ k) ω
          - eulerChain b σ (h / 2 ^ k / 2) x W (2 * (n * 2 ^ k)) ω) 2 P := by
        refine Finset.sum_congr rfl fun k _ => ?_
        rw [← eLpNorm_neg]
        congr 1; funext ω; rw [hc_succ]; simp [hc]
    _ ≤ _ := ENNReal.sum_le_tsum _

theorem tsum_sqrt_geom_le (a h : ℝ) (ha : 0 ≤ a) (hh : 0 < h) :
    ∑' k : ℕ, ENNReal.ofReal (a * Real.sqrt (h / 2 ^ k)) ≤ ENNReal.ofReal (4 * a * Real.sqrt h) := by
  set r : ℝ := Real.sqrt (1 / 2) with hr
  have hr0 : 0 ≤ r := Real.sqrt_nonneg _
  have hr2 : r ^ 2 = 1 / 2 := by rw [hr, Real.sq_sqrt (by norm_num)]
  have hr1 : r < 1 := by nlinarith
  have hr34 : r ≤ 3 / 4 := by nlinarith
  have hpow : ∀ k : ℕ, Real.sqrt ((1 / 2 : ℝ) ^ k) = r ^ k := by
    intro k
    induction k with
    | zero => simp
    | succ k ih => rw [pow_succ, Real.sqrt_mul (by positivity), ih, pow_succ]
  have e : ∀ k : ℕ, ENNReal.ofReal (a * Real.sqrt (h / 2 ^ k))
      = ENNReal.ofReal (a * Real.sqrt h) * ENNReal.ofReal r ^ k := by
    intro k
    rw [← ENNReal.ofReal_pow hr0, ← ENNReal.ofReal_mul (by positivity)]
    congr 1
    rw [← hpow k, show h / 2 ^ k = h * (1 / 2) ^ k by rw [one_div_pow]; ring,
      Real.sqrt_mul hh.le]
    ring
  simp_rw [e]
  rw [ENNReal.tsum_mul_left, ENNReal.tsum_geometric]
  have h1 : (1 - ENNReal.ofReal r)⁻¹ ≤ ENNReal.ofReal 4 := by
    rw [← ENNReal.ofReal_one, ← ENNReal.ofReal_sub _ hr0]
    rw [← ENNReal.ofReal_inv_of_pos (by linarith)]
    exact ENNReal.ofReal_le_ofReal (by
      rw [inv_le_comm₀ (by linarith) (by norm_num)]; linarith)
  calc ENNReal.ofReal (a * Real.sqrt h) * (1 - ENNReal.ofReal r)⁻¹
      ≤ ENNReal.ofReal (a * Real.sqrt h) * ENNReal.ofReal 4 := by gcongr
    _ = ENNReal.ofReal (4 * a * Real.sqrt h) := by
        rw [← ENNReal.ofReal_mul (by positivity)]; ring_nf

end omega

theorem strong_error_a1 {d : ℕ} {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    [IsProbabilityMeasure P] {W : ℝ≥0 → Ω → SDEState d} (hW : IsStandardBrownian P W)
    (b : SDEState d → SDEState d) (L α σ : ℝ) (hLip : ∀ x y, ‖b x - b y‖ ≤ L * ‖x - y‖)
    (hC : CondC b α) (hα : 0 < α) (hαL : α ≤ L)
    (x : SDEState d) (X : ℝ≥0 → Ω → SDEState d) (hX : IsAddSolution b σ W x X)
    (h : ℝ) (hh : 0 < h) (hhα : h ≤ α / (2 * L ^ 2)) (n : ℕ) :
    eLpNorm (fun ω => X (gridTime n h) ω - eulerChain b σ h x W n ω) 2 P
      ≤ ENNReal.ofReal (4 * Real.sqrt (3 / 2 * (L ^ 2 * α⁻¹ ^ 3 * ‖b x‖ ^ 2
          + L ^ 2 * σ ^ 2 * α⁻¹ ^ 2 * (d : ℝ))) * Real.sqrt h) := by
  have hL : 0 ≤ L := hα.le.trans hαL
  refine (strong_error_tsum hW b hL hLip σ x X hX h hh n).trans ?_
  refine (ENNReal.tsum_le_tsum fun k => h2_bound_omega P W hW b L α σ hLip hC hα hαL x
    (h / 2 ^ k) (by positivity) ((div_le_self hh.le (one_le_pow₀ (by norm_num))).trans hhα)
    (n * 2 ^ k)).trans ?_
  exact tsum_sqrt_geom_le _ h (Real.sqrt_nonneg _) hh

end



end MLLangevin.ConvexA1

open MLLangevin.ConvexA1


theorem solution {d : ℕ} {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    {W : ℝ≥0 → Ω → SDEState d} (hW : IsStandardBrownian P W)
    (b : SDEState d → SDEState d) {L : ℝ} (hL : 0 ≤ L) (hLip : ∀ x y, ‖b x - b y‖ ≤ L * ‖x - y‖)
    (σ : ℝ) (x : SDEState d) (X : ℝ≥0 → Ω → SDEState d) (hX : IsAddSolution b σ W x X)
    (h : ℝ) (hh : 0 < h) (n : ℕ) :
    eLpNorm (fun ω => X (gridTime n h) ω - eulerChain b σ h x W n ω) 2 P
      ≤ ∑' k : ℕ, eLpNorm (fun ω => eulerChain b σ (h / 2 ^ k) x W (n * 2 ^ k) ω
          - eulerChain b σ (h / 2 ^ k / 2) x W (2 * (n * 2 ^ k)) ω) 2 P :=
  strong_error_tsum hW b hL hLip σ x X hX h hh n

