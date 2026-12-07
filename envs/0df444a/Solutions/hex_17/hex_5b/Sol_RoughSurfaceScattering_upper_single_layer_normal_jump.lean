-- Prove2me | solution 1 for RoughSurfaceScattering.upper_single_layer_normal_jump
-- status  : ACCEPTED   (prove)
-- author  : @もち
-- created : 2026-12-07T07:00:25.536015+00:00
-- url     : https://prove2.me/submissions/b5145f5a-918f-4336-a62a-2ac263f446e9

import Mathlib
import Definitions.hex_93.hex_e2.Def_RoughSurfaceScattering_Basic
import Theorems.hex_d0.hex_7e.Thm_RoughSurfaceScattering_impedance_kernel_bounds
import Theorems.hex_55.hex_b8.Thm_RoughSurfaceScattering_impedance_kernel_regularity_upper
import Theorems.hex_f8.hex_c5.Thm_RoughSurfaceScattering_Gimp_offdiag_decay
import Theorems.hex_b7.hex_ad.Thm_RoughSurfaceScattering_Gimp_kernel_decay_c2_upper
import Theorems.hex_ce.hex_12.Thm_RoughSurfaceScattering_Gimp_contDiffAt_offdiag
import Theorems.hex_fa.hex_53.Thm_RoughSurfaceScattering_upper_double_layer_boundary_behaviour

open MeasureTheory Complex
open RoughSurfaceScattering

namespace GCD

/-- weight `w(t) = t^{-1/2} / (t - 2i)^{1/2}` -/
noncomputable def w (t : ℝ) : ℂ :=
  ((t ^ (-(1 / 2 : ℝ)) : ℝ) : ℂ) / (((t : ℂ) - 2 * I) ^ (1 / 2 : ℂ))

noncomputable def F (k : ℝ) (n m : ℕ) (q : ℝ × ℝ) (t : ℝ) : ℂ :=
  w t * ((t ^ n : ℝ) : ℂ) * ((Real.exp (-k * q.1 * t) : ℝ) : ℂ) * (((t : ℂ) - I * q.2)⁻¹) ^ m

noncomputable def L (k : ℝ) (n m : ℕ) (q : ℝ × ℝ) : ℂ := ∫ t in Set.Ioi (0 : ℝ), F k n m q t

lemma ne_two (t : ℝ) : (t : ℂ) - 2 * I ≠ 0 := by
  intro h
  have := congrArg Complex.im h
  simp at this

lemma norm_w_le (t : ℝ) (ht : 0 < t) : ‖w t‖ ≤ t ^ (-(1 / 2 : ℝ)) := by
  unfold w
  rw [norm_div, Complex.norm_real, Real.norm_eq_abs, abs_of_pos (Real.rpow_pos_of_pos ht _),
    norm_cpow_of_ne_zero (ne_two t)]
  have him : ((1 / 2 : ℂ)).im = 0 := by norm_num
  have hre : ((1 / 2 : ℂ)).re = 1 / 2 := by norm_num
  rw [him, hre, mul_zero, Real.exp_zero, div_one]
  have h2 : (2 : ℝ) ≤ ‖(t : ℂ) - 2 * I‖ := by
    have := Complex.abs_im_le_norm ((t : ℂ) - 2 * I)
    simpa using this
  have h1 : (1 : ℝ) ≤ ‖(t : ℂ) - 2 * I‖ ^ (1 / 2 : ℝ) :=
    Real.one_le_rpow (by linarith) (by norm_num)
  rw [div_le_iff₀ (by linarith)]
  have hp : 0 < t ^ (-(1 / 2 : ℝ)) := Real.rpow_pos_of_pos ht _
  nlinarith

lemma ne_a (t a : ℝ) (ha : 0 < a) : (t : ℂ) - I * a ≠ 0 := by
  intro h
  have := congrArg Complex.im h
  simp at this
  linarith

lemma norm_inv_le (t a : ℝ) (ha : 0 < a) : ‖((t : ℂ) - I * a)⁻¹‖ ≤ a⁻¹ := by
  rw [norm_inv]
  apply inv_anti₀ ha
  have := Complex.abs_im_le_norm ((t : ℂ) - I * a)
  simp at this
  rw [abs_of_pos ha] at this
  exact this

lemma norm_F_le (k : ℝ) (hk : 0 < k) (n m : ℕ) (q : ℝ × ℝ) (r1 a1 : ℝ) (ha1 : 0 < a1)
    (hq1 : r1 ≤ q.1) (hq2 : a1 ≤ q.2) (t : ℝ) (ht : 0 < t) :
    ‖F k n m q t‖ ≤ a1⁻¹ ^ m * (t ^ ((n : ℝ) - 1 / 2) * Real.exp (-(k * r1) * t)) := by
  unfold F
  rw [norm_mul, norm_mul, norm_mul, norm_pow, Complex.norm_real, Complex.norm_real,
    Real.norm_eq_abs, Real.norm_eq_abs, abs_of_pos (pow_pos ht n), abs_of_pos (Real.exp_pos _)]
  have hw := norm_w_le t ht
  have hi : ‖((t : ℂ) - I * q.2)⁻¹‖ ^ m ≤ a1⁻¹ ^ m :=
    pow_le_pow_left₀ (norm_nonneg _) ((norm_inv_le t q.2 (by linarith)).trans
      (inv_anti₀ ha1 hq2)) m
  have he : Real.exp (-k * q.1 * t) ≤ Real.exp (-(k * r1) * t) := by
    apply Real.exp_le_exp.2
    have : k * r1 * t ≤ k * q.1 * t := by
      apply mul_le_mul_of_nonneg_right _ ht.le
      exact mul_le_mul_of_nonneg_left hq1 hk.le
    linarith
  have hpow : t ^ ((n : ℝ) - 1 / 2) = t ^ (-(1 / 2 : ℝ)) * t ^ n := by
    rw [show (n : ℝ) - 1 / 2 = -(1 / 2) + n by ring, Real.rpow_add ht, Real.rpow_natCast]
  rw [hpow]
  have h0 : 0 ≤ ‖w t‖ := norm_nonneg _
  have h3 : 0 ≤ ‖((t : ℂ) - I * q.2)⁻¹‖ ^ m := by positivity
  have h4 : 0 ≤ t ^ n := by positivity
  calc ‖w t‖ * t ^ n * Real.exp (-k * q.1 * t) * ‖((t : ℂ) - I * q.2)⁻¹‖ ^ m
      ≤ t ^ (-(1 / 2 : ℝ)) * t ^ n * Real.exp (-(k * r1) * t) * a1⁻¹ ^ m := by
        gcongr
    _ = _ := by ring


/-- the `q`-derivative of the integrand -/
noncomputable def F' (k : ℝ) (n m : ℕ) (q : ℝ × ℝ) (t : ℝ) : ℝ × ℝ →L[ℝ] ℂ :=
  (ContinuousLinearMap.fst ℝ ℝ ℝ).smulRight (-(k : ℂ) * F k (n + 1) m q t) +
    (ContinuousLinearMap.snd ℝ ℝ ℝ).smulRight (I * m * F k n (m + 1) q t)

lemma hasDerivAt_exp_part (k t s : ℝ) :
    HasDerivAt (fun s : ℝ => ((Real.exp (-k * s * t) : ℝ) : ℂ))
      (((Real.exp (-k * s * t) : ℝ) : ℂ) * ((-k * t : ℝ) : ℂ)) s := by
  have h : HasDerivAt (fun s : ℝ => Real.exp (-k * s * t)) (Real.exp (-k * s * t) * (-k * t)) s := by
    have := (((hasDerivAt_id' s).const_mul (-k)).mul_const t).exp
    simpa using this
  have := h.ofReal_comp
  simpa using this

lemma hasDerivAt_inv_part (t s : ℝ) (hs : 0 < s) (m : ℕ) :
    HasDerivAt (fun s : ℝ => (((t : ℂ) - I * s)⁻¹) ^ m)
      (I * m * (((t : ℂ) - I * s)⁻¹) ^ (m + 1)) s := by
  have h1 : HasDerivAt (fun s : ℝ => (t : ℂ) - I * s) (-I) s := by
    have := ((hasDerivAt_id s).ofReal_comp).const_mul I
    simpa using this.const_sub (t : ℂ)
  have hne := ne_a t s hs
  have h2 : HasDerivAt (fun s : ℝ => ((t : ℂ) - I * s)⁻¹) (- -I / ((t : ℂ) - I * s) ^ 2) s :=
    h1.inv hne
  have h3 : HasDerivAt (fun s : ℝ => (((t : ℂ) - I * s)⁻¹) ^ m)
      (m * (((t : ℂ) - I * s)⁻¹) ^ (m - 1) * (- -I / ((t : ℂ) - I * s) ^ 2)) s := h2.pow m
  convert h3 using 1
  rcases m with _ | m
  · simp
  · simp only [Nat.add_sub_cancel]
    rw [div_eq_mul_inv, ← inv_pow]
    push_cast
    ring

lemma hasFDerivAt_F (k : ℝ) (n m : ℕ) (q : ℝ × ℝ) (hq : 0 < q.2) (t : ℝ) (ht : 0 < t) :
    HasFDerivAt (fun q => F k n m q t) (F' k n m q t) q := by
  set c : ℂ := w t * ((t ^ n : ℝ) : ℂ) with hc
  have he : HasFDerivAt (fun q : ℝ × ℝ => ((Real.exp (-k * q.1 * t) : ℝ) : ℂ))
      ((ContinuousLinearMap.fst ℝ ℝ ℝ).smulRight
        (((Real.exp (-k * q.1 * t) : ℝ) : ℂ) * ((-k * t : ℝ) : ℂ))) q := by
    have := (hasDerivAt_exp_part k t q.1).hasFDerivAt.comp q (hasFDerivAt_fst (p := q))
    exact this.congr_fderiv (by ext <;> simp)
  have hi : HasFDerivAt (fun q : ℝ × ℝ => (((t : ℂ) - I * q.2)⁻¹) ^ m)
      ((ContinuousLinearMap.snd ℝ ℝ ℝ).smulRight
        (I * m * (((t : ℂ) - I * q.2)⁻¹) ^ (m + 1))) q := by
    have := (hasDerivAt_inv_part t q.2 hq m).hasFDerivAt.comp q (hasFDerivAt_snd (p := q))
    exact this.congr_fderiv (by ext <;> simp)
  have hprod := (he.const_mul c).mul hi
  unfold F'
  refine hprod.congr_fderiv ?_
  ext
  · simp [F, hc]; push_cast; ring
  · simp [F, hc]; push_cast; ring


lemma continuousOn_w : ContinuousOn w (Set.Ioi 0) := by
  intro t ht
  have ht' : (0 : ℝ) < t := ht
  apply ContinuousAt.continuousWithinAt
  unfold w
  have h1 : ContinuousAt (fun t : ℝ => ((t ^ (-(1 / 2 : ℝ)) : ℝ) : ℂ)) t :=
    Complex.continuous_ofReal.continuousAt.comp (Real.continuousAt_rpow_const t _ (Or.inl ht'.ne'))
  have hsl : ((t : ℂ) - 2 * I) ∈ slitPlane := by
    rw [mem_slitPlane_iff]; right; simp
  have h2 : ContinuousAt (fun t : ℝ => ((t : ℂ) - 2 * I) ^ (1 / 2 : ℂ)) t :=
    (continuousAt_cpow_const hsl).comp (f := fun t : ℝ => (t : ℂ) - 2 * I) (by fun_prop)
  have h3 : ((t : ℂ) - 2 * I) ^ (1 / 2 : ℂ) ≠ 0 := by
    rw [Ne, cpow_eq_zero_iff]; exact fun h => ne_two t h.1
  exact h1.div h2 h3

lemma continuousOn_F (k : ℝ) (n m : ℕ) (q : ℝ × ℝ) (hq : 0 < q.2) :
    ContinuousOn (F k n m q) (Set.Ioi 0) := by
  unfold F
  refine ((continuousOn_w.mul ?_).mul ?_).mul ?_
  · exact (Complex.continuous_ofReal.comp (continuous_pow n)).continuousOn
  · exact (Complex.continuous_ofReal.comp (by fun_prop : Continuous fun t : ℝ =>
      Real.exp (-k * q.1 * t))).continuousOn
  · refine ContinuousOn.pow ?_ m
    refine ContinuousOn.inv₀ (by fun_prop) fun t _ => ne_a t q.2 hq

lemma aesm_F (k : ℝ) (n m : ℕ) (q : ℝ × ℝ) (hq : 0 < q.2) :
    AEStronglyMeasurable (F k n m q) (volume.restrict (Set.Ioi 0)) :=
  (continuousOn_F k n m q hq).aestronglyMeasurable measurableSet_Ioi

lemma integrable_bound (n : ℕ) (b : ℝ) (hb : 0 < b) (c : ℝ) :
    Integrable (fun t : ℝ => c * (t ^ ((n : ℝ) - 1 / 2) * Real.exp (-b * t)))
      (volume.restrict (Set.Ioi 0)) := by
  have h := integrableOn_rpow_mul_exp_neg_mul_rpow (p := 1) (s := (n : ℝ) - 1 / 2) (b := b)
    (by have : (0 : ℝ) ≤ n := n.cast_nonneg; linarith) one_pos hb
  refine Integrable.const_mul ?_ c
  refine h.congr_fun (fun t ht => ?_) measurableSet_Ioi
  simp [Real.rpow_one]

lemma integrable_F (k : ℝ) (hk : 0 < k) (n m : ℕ) (q : ℝ × ℝ) (hq1 : 0 < q.1) (hq2 : 0 < q.2) :
    Integrable (F k n m q) (volume.restrict (Set.Ioi 0)) := by
  refine Integrable.mono' (integrable_bound n (k * q.1) (by positivity) (q.2⁻¹ ^ m))
    (aesm_F k n m q hq2) ?_
  refine (ae_restrict_iff' measurableSet_Ioi).2 (Filter.Eventually.of_forall fun t ht => ?_)
  have := norm_F_le k hk n m q q.1 q.2 hq2 le_rfl le_rfl t ht
  simpa [neg_mul] using this

lemma norm_smulRight_fst (c : ℂ) : ‖(ContinuousLinearMap.fst ℝ ℝ ℝ).smulRight c‖ ≤ ‖c‖ := by
  refine ContinuousLinearMap.opNorm_le_bound _ (norm_nonneg _) fun v => ?_
  simp only [ContinuousLinearMap.smulRight_apply, ContinuousLinearMap.coe_fst', norm_smul]
  rw [mul_comm]
  exact mul_le_mul_of_nonneg_left (norm_fst_le v) (norm_nonneg _)

lemma norm_smulRight_snd (c : ℂ) : ‖(ContinuousLinearMap.snd ℝ ℝ ℝ).smulRight c‖ ≤ ‖c‖ := by
  refine ContinuousLinearMap.opNorm_le_bound _ (norm_nonneg _) fun v => ?_
  simp only [ContinuousLinearMap.smulRight_apply, ContinuousLinearMap.coe_snd', norm_smul]
  rw [mul_comm]
  exact mul_le_mul_of_nonneg_left (norm_snd_le v) (norm_nonneg _)


noncomputable def D (k : ℝ) (n m : ℕ) (q : ℝ × ℝ) : ℝ × ℝ →L[ℝ] ℂ :=
  (ContinuousLinearMap.fst ℝ ℝ ℝ).smulRight (-(k : ℂ) * L k (n + 1) m q) +
    (ContinuousLinearMap.snd ℝ ℝ ℝ).smulRight (I * m * L k n (m + 1) q)

lemma continuous_fst_smulRight :
    Continuous fun c : ℂ => (ContinuousLinearMap.fst ℝ ℝ ℝ).smulRight c :=
  (ContinuousLinearMap.smulRightL ℝ (ℝ × ℝ) ℂ (ContinuousLinearMap.fst ℝ ℝ ℝ)).continuous

lemma continuous_snd_smulRight :
    Continuous fun c : ℂ => (ContinuousLinearMap.snd ℝ ℝ ℝ).smulRight c :=
  (ContinuousLinearMap.smulRightL ℝ (ℝ × ℝ) ℂ (ContinuousLinearMap.snd ℝ ℝ ℝ)).continuous

lemma hasFDerivAt_L (k : ℝ) (hk : 0 < k) (n m : ℕ) (q0 : ℝ × ℝ) (h1 : 0 < q0.1) (h2 : 0 < q0.2) :
    HasFDerivAt (L k n m) (D k n m q0) q0 := by
  set δ := min q0.1 q0.2 / 2 with hδ
  have hδpos : 0 < δ := by positivity
  set r1 := q0.1 / 2
  set a1 := q0.2 / 2
  have ha1 : 0 < a1 := by positivity
  have hball : ∀ q ∈ Metric.ball q0 δ, r1 ≤ q.1 ∧ a1 ≤ q.2 := by
    intro q hq
    rw [Metric.mem_ball, dist_eq_norm] at hq
    have e1 := norm_fst_le (q - q0)
    have e2 := norm_snd_le (q - q0)
    simp only [Prod.fst_sub, Prod.snd_sub, Real.norm_eq_abs] at e1 e2
    have m1 : min q0.1 q0.2 ≤ q0.1 := min_le_left _ _
    have m2 : min q0.1 q0.2 ≤ q0.2 := min_le_right _ _
    constructor
    · have := neg_abs_le (q.1 - q0.1); simp only [r1]; linarith
    · have := neg_abs_le (q.2 - q0.2); simp only [a1]; linarith
  set bound : ℝ → ℝ := fun t =>
    k * (a1⁻¹ ^ m * (t ^ (((n + 1 : ℕ) : ℝ) - 1 / 2) * Real.exp (-(k * r1) * t))) +
      m * (a1⁻¹ ^ (m + 1) * (t ^ ((n : ℝ) - 1 / 2) * Real.exp (-(k * r1) * t))) with hbound
  have hbi : Integrable bound (volume.restrict (Set.Ioi 0)) := by
    have hb : 0 < k * r1 := by positivity
    have i1 := integrable_bound (n + 1) (k * r1) hb (k * a1⁻¹ ^ m)
    have i2 := integrable_bound n (k * r1) hb (m * a1⁻¹ ^ (m + 1))
    refine (i1.add i2).congr (Filter.Eventually.of_forall fun t => ?_)
    simp only [hbound, Pi.add_apply, neg_mul]; ring
  have hmeasF' : AEStronglyMeasurable (F' k n m q0) (volume.restrict (Set.Ioi 0)) := by
    unfold F'
    exact (continuous_fst_smulRight.comp_aestronglyMeasurable
      ((aesm_F k (n + 1) m q0 h2).const_mul _)).add
      (continuous_snd_smulRight.comp_aestronglyMeasurable
      ((aesm_F k n (m + 1) q0 h2).const_mul _))
  have key := hasFDerivAt_integral_of_dominated_of_fderiv_le (𝕜 := ℝ)
    (μ := volume.restrict (Set.Ioi 0)) (F := fun q t => F k n m q t) (F' := fun q t => F' k n m q t)
    (bound := bound) (Metric.ball_mem_nhds q0 hδpos)
    (Filter.eventually_of_mem (Metric.ball_mem_nhds q0 hδpos) fun q hq =>
      aesm_F k n m q (lt_of_lt_of_le ha1 (hball q hq).2))
    (integrable_F k hk n m q0 h1 h2) hmeasF' ?_ hbi ?_
  · -- identify the derivative
    have hA : Integrable (fun t => -(k : ℂ) * F k (n + 1) m q0 t) (volume.restrict (Set.Ioi 0)) :=
      (integrable_F k hk (n + 1) m q0 h1 h2).const_mul _
    have hB : Integrable (fun t => I * m * F k n (m + 1) q0 t) (volume.restrict (Set.Ioi 0)) :=
      (integrable_F k hk n (m + 1) q0 h1 h2).const_mul _
    have hint1 : Integrable (F' k n m q0) (volume.restrict (Set.Ioi 0)) := by
      have i1 := (ContinuousLinearMap.smulRightL ℝ (ℝ × ℝ) ℂ
          (ContinuousLinearMap.fst ℝ ℝ ℝ)).integrable_comp hA
      have i2 := (ContinuousLinearMap.smulRightL ℝ (ℝ × ℝ) ℂ
          (ContinuousLinearMap.snd ℝ ℝ ℝ)).integrable_comp hB
      exact (i1.add i2).congr (Filter.Eventually.of_forall fun t => by simp [F'])
    have heq : ∫ t, F' k n m q0 t ∂(volume.restrict (Set.Ioi 0)) = D k n m q0 := by
      refine ContinuousLinearMap.ext fun v => ?_
      rw [ContinuousLinearMap.integral_apply hint1]
      simp only [F', D, L, ContinuousLinearMap.add_apply, ContinuousLinearMap.smulRight_apply,
        ContinuousLinearMap.coe_fst', ContinuousLinearMap.coe_snd']
      have hA' : Integrable (fun t => v.1 • (-(k : ℂ) * F k (n + 1) m q0 t))
          (volume.restrict (Set.Ioi 0)) := hA.smul v.1
      have hB' : Integrable (fun t => v.2 • (I * m * F k n (m + 1) q0 t))
          (volume.restrict (Set.Ioi 0)) := hB.smul v.2
      rw [integral_add hA' hB', MeasureTheory.integral_smul, MeasureTheory.integral_smul,
        MeasureTheory.integral_const_mul, MeasureTheory.integral_const_mul]
    rw [← heq]
    exact key
  · refine (ae_restrict_iff' measurableSet_Ioi).2 (Filter.Eventually.of_forall fun t ht q hq => ?_)
    have ht' : (0 : ℝ) < t := ht
    obtain ⟨hq1, hq2⟩ := hball q hq
    have b1 := norm_F_le k hk (n + 1) m q r1 a1 ha1 hq1 hq2 t ht'
    have b2 := norm_F_le k hk n (m + 1) q r1 a1 ha1 hq1 hq2 t ht'
    unfold F'
    refine (norm_add_le _ _).trans ?_
    refine add_le_add ((norm_smulRight_fst _).trans ?_) ((norm_smulRight_snd _).trans ?_)
    · rw [norm_mul, norm_neg, Complex.norm_real, Real.norm_eq_abs, abs_of_pos hk]
      exact mul_le_mul_of_nonneg_left b1 hk.le
    · rw [norm_mul, norm_mul, Complex.norm_I, one_mul, Complex.norm_natCast]
      exact mul_le_mul_of_nonneg_left b2 (Nat.cast_nonneg m)
  · refine (ae_restrict_iff' measurableSet_Ioi).2 (Filter.Eventually.of_forall fun t ht q hq => ?_)
    exact hasFDerivAt_F k n m q (lt_of_lt_of_le ha1 (hball q hq).2) t ht


def Ω : Set (ℝ × ℝ) := {q | 0 < q.1 ∧ 0 < q.2}

lemma isOpen_Ω : IsOpen Ω :=
  (isOpen_lt continuous_const continuous_fst).inter (isOpen_lt continuous_const continuous_snd)

lemma contDiffOn_L (k : ℝ) (hk : 0 < k) (N : ℕ) :
    ∀ n m : ℕ, ContDiffOn ℝ N (L k n m) Ω := by
  induction N with
  | zero =>
    intro n m
    rw [Nat.cast_zero, contDiffOn_zero]
    intro q hq
    exact (hasFDerivAt_L k hk n m q hq.1 hq.2).continuousAt.continuousWithinAt
  | succ N ih =>
    intro n m
    rw [Nat.cast_succ, contDiffOn_succ_iff_fderiv_of_isOpen isOpen_Ω]
    refine ⟨fun q hq => (hasFDerivAt_L k hk n m q hq.1 hq.2).differentiableAt.differentiableWithinAt,
      fun h => absurd h (by simp), ?_⟩
    have hD : ContDiffOn ℝ N (D k n m) Ω := by
      unfold D
      refine ContDiffOn.add ?_ ?_
      · exact (ContinuousLinearMap.smulRightL ℝ (ℝ × ℝ) ℂ
          (ContinuousLinearMap.fst ℝ ℝ ℝ)).contDiff.comp_contDiffOn
          (contDiffOn_const.mul (ih (n + 1) m))
      · exact (ContinuousLinearMap.smulRightL ℝ (ℝ × ℝ) ℂ
          (ContinuousLinearMap.snd ℝ ℝ ℝ)).contDiff.comp_contDiffOn
          (contDiffOn_const.mul (ih n (m + 1)))
    exact hD.congr fun q hq => (hasFDerivAt_L k hk n m q hq.1 hq.2).fderiv


lemma integrand_eq (k : ℝ) (z : R2) (hr : 0 < ‖z‖) (ha : 0 < ‖z‖ + z 1) (t : ℝ) :
    ((t ^ (-(1 / 2 : ℝ)) * Real.exp (-k * ‖z‖ * t) : ℝ) : ℂ) *
        ((‖z‖ : ℂ) + (1 : ℝ) * z 1 * (1 + I * t)) /
        ((((t : ℂ) - 2 * I) ^ (1 / 2 : ℂ)) *
          ((‖z‖ : ℂ) * t - I * (‖z‖ + (1 : ℝ) * z 1)) ^ 2) =
      (‖z‖ : ℂ)⁻¹ * ((((‖z‖ + z 1) / ‖z‖ : ℝ) : ℂ) * F k 0 2 (‖z‖, (‖z‖ + z 1) / ‖z‖) t +
        I * ((((‖z‖ + z 1) / ‖z‖ : ℝ) : ℂ) - 1) * F k 1 2 (‖z‖, (‖z‖ + z 1) / ‖z‖) t) := by
  have hapos : 0 < (‖z‖ + z 1) / ‖z‖ := div_pos ha hr
  have h1 := ne_a t _ hapos
  have h2 : ((t : ℂ) - 2 * I) ^ (1 / 2 : ℂ) ≠ 0 := by
    rw [Ne, cpow_eq_zero_iff]; exact fun h => ne_two t h.1
  have hr' : (‖z‖ : ℂ) ≠ 0 := by exact_mod_cast hr.ne'
  have h3 : (‖z‖ : ℂ) * t - I * (‖z‖ + (1 : ℝ) * z 1) =
      (‖z‖ : ℂ) * ((t : ℂ) - I * (((‖z‖ + z 1) / ‖z‖ : ℝ) : ℂ)) := by
    push_cast; field_simp
  rw [h3]
  unfold F w
  push_cast
  field_simp
  ring


lemma Pimp_eq (k : ℝ) (hk : 0 < k) (z : R2) (hr : 0 < ‖z‖) (ha : 0 < ‖z‖ + z 1) :
    Pimp k 1 z = Complex.exp (I * k * ‖z‖) / Real.pi *
      ((((‖z‖ + z 1) / ‖z‖ : ℝ) : ℂ) * L k 0 2 (‖z‖, (‖z‖ + z 1) / ‖z‖) +
        I * ((((‖z‖ + z 1) / ‖z‖ : ℝ) : ℂ) - 1) * L k 1 2 (‖z‖, (‖z‖ + z 1) / ‖z‖)) := by
  set q : ℝ × ℝ := (‖z‖, (‖z‖ + z 1) / ‖z‖) with hq
  have hq1 : 0 < q.1 := hr
  have hq2 : 0 < q.2 := div_pos ha hr
  have i0 := integrable_F k hk 0 2 q hq1 hq2
  have i1 := integrable_F k hk 1 2 q hq1 hq2
  unfold Pimp
  have hint : (∫ t in Set.Ioi (0 : ℝ),
      ((t ^ (-(1 / 2 : ℝ)) * Real.exp (-k * ‖z‖ * t) : ℝ) : ℂ) *
        ((‖z‖ : ℂ) + (1 : ℝ) * z 1 * (1 + I * t)) /
        ((((t : ℂ) - 2 * I) ^ (1 / 2 : ℂ)) *
          ((‖z‖ : ℂ) * t - I * (‖z‖ + (1 : ℝ) * z 1)) ^ 2)) =
      (‖z‖ : ℂ)⁻¹ * ((((‖z‖ + z 1) / ‖z‖ : ℝ) : ℂ) * L k 0 2 q +
        I * ((((‖z‖ + z 1) / ‖z‖ : ℝ) : ℂ) - 1) * L k 1 2 q) := by
    rw [integral_congr_ae (Filter.Eventually.of_forall fun t => integrand_eq k z hr ha t)]
    rw [MeasureTheory.integral_const_mul, integral_add (i0.const_mul _) (i1.const_mul _),
      MeasureTheory.integral_const_mul, MeasureTheory.integral_const_mul]
    rfl
  have hr' : (‖z‖ : ℂ) ≠ 0 := by exact_mod_cast hr.ne'
  have hpi : (Real.pi : ℂ) ≠ 0 := by exact_mod_cast Real.pi_ne_zero
  convert congrArg (fun X => (‖z‖ : ℂ) * Complex.exp (I * k * ‖z‖) / Real.pi * X) hint using 1
  field_simp


lemma contDiffAt_Pimp (k : ℝ) (hk : 0 < k) (z0 : R2) (hz : 0 < z0 1) :
    ContDiffAt ℝ 2 (Pimp k 1) z0 := by
  have hle : |z0 1| ≤ ‖z0‖ := by
    have := EuclideanSpace.norm_eq z0
    rw [this, Fin.sum_univ_two]
    rw [← Real.sqrt_sq_eq_abs]
    apply Real.sqrt_le_sqrt
    simp only [Real.norm_eq_abs, sq_abs]
    nlinarith [sq_nonneg (z0 0)]
  have hr0 : 0 < ‖z0‖ := lt_of_lt_of_le (abs_pos.2 hz.ne') hle
  have hz0 : z0 ≠ 0 := norm_pos_iff.1 hr0
  have hc1 : Continuous fun z : R2 => z 1 := by fun_prop
  set V : Set R2 := {z | 0 < ‖z‖ ∧ 0 < ‖z‖ + z 1}
  have hV : IsOpen V :=
    (isOpen_lt continuous_const continuous_norm).inter
      (isOpen_lt continuous_const (continuous_norm.add hc1))
  have hz0V : z0 ∈ V := ⟨hr0, by linarith⟩
  have hn : ContDiffAt ℝ 2 (fun z : R2 => ‖z‖) z0 := contDiffAt_norm ℝ hz0
  have hc : ContDiffAt ℝ 2 (fun z : R2 => z 1) z0 := by
    have : ContDiff ℝ 2 (fun z : R2 => z 1) :=
      (EuclideanSpace.proj (𝕜 := ℝ) (ι := Fin 2) 1).contDiff
    exact this.contDiffAt
  have ha : ContDiffAt ℝ 2 (fun z : R2 => (‖z‖ + z 1) / ‖z‖) z0 :=
    (hn.add hc).div hn hr0.ne'
  have hq : ContDiffAt ℝ 2 (fun z : R2 => (‖z‖, (‖z‖ + z 1) / ‖z‖)) z0 := hn.prodMk ha
  have hqΩ : (‖z0‖, (‖z0‖ + z0 1) / ‖z0‖) ∈ Ω := ⟨hr0, div_pos (by linarith) hr0⟩
  have hL : ∀ n m : ℕ, ContDiffAt ℝ 2 (fun z : R2 => L k n m (‖z‖, (‖z‖ + z 1) / ‖z‖)) z0 := by
    intro n m
    have h := contDiffOn_L k hk 2 n m
    have h' : ContDiffAt ℝ 2 (L k n m) (‖z0‖, (‖z0‖ + z0 1) / ‖z0‖) := by
      have := h.contDiffAt (isOpen_Ω.mem_nhds hqΩ)
      exact_mod_cast this
    exact ContDiffAt.comp (g := L k n m) (f := fun z : R2 => (‖z‖, (‖z‖ + z 1) / ‖z‖)) z0 h' hq
  have hof : ∀ g : R2 → ℝ, ContDiffAt ℝ 2 g z0 → ContDiffAt ℝ 2 (fun z => ((g z : ℝ) : ℂ)) z0 :=
    fun g hg => Complex.ofRealCLM.contDiff.contDiffAt.comp z0 hg
  have hexp : ContDiffAt ℝ 2 (fun z : R2 => Complex.exp (I * k * ‖z‖)) z0 := by
    have h1 : ContDiffAt ℝ 2 (fun z : R2 => I * (k : ℂ) * ((‖z‖ : ℝ) : ℂ)) z0 :=
      contDiffAt_const.mul (hof _ hn)
    exact h1.cexp
  have hH : ContDiffAt ℝ 2 (fun z : R2 => Complex.exp (I * k * ‖z‖) / Real.pi *
      ((((‖z‖ + z 1) / ‖z‖ : ℝ) : ℂ) * L k 0 2 (‖z‖, (‖z‖ + z 1) / ‖z‖) +
        I * ((((‖z‖ + z 1) / ‖z‖ : ℝ) : ℂ) - 1) * L k 1 2 (‖z‖, (‖z‖ + z 1) / ‖z‖))) z0 :=
    (hexp.div_const _).mul (((hof _ ha).mul (hL 0 2)).add
      ((contDiffAt_const.mul ((hof _ ha).sub contDiffAt_const)).mul (hL 1 2)))
  refine hH.congr_of_eventuallyEq ?_
  filter_upwards [hV.mem_nhds hz0V] with z hzV
  exact Pimp_eq k hk z hzV.1 hzV.2

lemma contDiff_powerSeries (c : ℕ → ℝ)
    (hc : ∀ r : ℝ, 0 ≤ r → Summable fun n => |c n| * r ^ n) :
    ContDiff ℝ 2 (fun t : ℝ => ∑' n, c n * t ^ n) := by
  set p := FormalMultilinearSeries.ofScalars ℝ c
  have hrad : p.radius = ⊤ := by
    refine p.radius_eq_top_of_summable_norm fun r => ?_
    refine ((hc r r.2)).congr fun n => ?_
    rw [FormalMultilinearSeries.ofScalars_norm, Real.norm_eq_abs]
  have hps := p.hasFPowerSeriesOnBall (by rw [hrad]; exact ENNReal.zero_lt_top)
  have han : AnalyticOnNhd ℝ p.sum Set.univ := by
    intro y _
    exact hps.analyticAt_of_mem (by rw [hrad]; simp)
  have hsum : p.sum = fun t : ℝ => ∑' n, c n * t ^ n := by
    funext t
    simp only [FormalMultilinearSeries.sum, p, FormalMultilinearSeries.ofScalars_apply_eq,
      smul_eq_mul]
  rw [← hsum]
  exact han.contDiff

lemma harmonic_le_self (n : ℕ) : (harmonic n : ℝ) ≤ n := by
  induction n with
  | zero => simp
  | succ n ih =>
    rw [harmonic_succ]
    push_cast
    have : ((n : ℝ) + 1)⁻¹ ≤ 1 := inv_le_one_of_one_le₀ (by linarith [n.cast_nonneg (α := ℝ)])
    linarith

lemma harmonic_nonneg' (n : ℕ) : (0 : ℝ) ≤ harmonic n := by
  unfold harmonic
  push_cast
  exact Finset.sum_nonneg fun i _ => by positivity

/-- Coefficients of `J₀(x) = P_J((x/2)²)`. -/
noncomputable def cJ (m : ℕ) : ℝ := (-1 : ℝ) ^ m / ((m.factorial : ℝ) ^ 2)

/-- Coefficients of the series part of `Y₀`: `∑ (-1)^m H_{m+1} (x/2)^{2(m+1)}/((m+1)!)² =
t · P_S(t)` with `t = (x/2)²`. -/
noncomputable def cS (m : ℕ) : ℝ :=
  (-1 : ℝ) ^ m * (harmonic (m + 1) : ℝ) / (((m + 1).factorial : ℝ) ^ 2)

noncomputable def PJ (t : ℝ) : ℝ := ∑' m, cJ m * t ^ m
noncomputable def PS (t : ℝ) : ℝ := ∑' m, cS m * t ^ m

lemma fact_sq_ge (m : ℕ) : (m.factorial : ℝ) ≤ (m.factorial : ℝ) ^ 2 := by
  have h1 : (1 : ℝ) ≤ m.factorial := by exact_mod_cast Nat.one_le_iff_ne_zero.mpr m.factorial_ne_zero
  nlinarith

lemma contDiff_PJ : ContDiff ℝ 2 PJ := by
  refine contDiff_powerSeries cJ fun r hr => ?_
  refine (Real.summable_pow_div_factorial r).of_nonneg_of_le (fun n => by positivity) fun n => ?_
  have hf : (0 : ℝ) < n.factorial := by exact_mod_cast n.factorial_pos
  rw [cJ, abs_div, abs_pow, abs_neg, abs_one, one_pow, abs_of_pos (by positivity),
    div_mul_eq_mul_div, one_mul]
  exact div_le_div_of_nonneg_left (by positivity) hf (fact_sq_ge n)

lemma contDiff_PS : ContDiff ℝ 2 PS := by
  refine contDiff_powerSeries cS fun r hr => ?_
  refine (Real.summable_pow_div_factorial r).of_nonneg_of_le (fun n => by positivity) fun n => ?_
  have hf : (0 : ℝ) < n.factorial := by exact_mod_cast n.factorial_pos
  have hH := harmonic_le_self (n + 1)
  have hH0 := harmonic_nonneg' (n + 1)
  have hfs : ((n + 1).factorial : ℝ) = (n + 1) * n.factorial := by
    push_cast [Nat.factorial_succ]; ring
  rw [cS, abs_div, abs_mul, abs_pow, abs_neg, abs_one, one_pow, one_mul, abs_of_nonneg hH0,
    abs_of_pos (by positivity), hfs]
  have hn1 : (1 : ℝ) ≤ (n + 1 : ℕ) := by exact_mod_cast Nat.succ_pos n
  push_cast at hH hn1 ⊢
  rw [div_mul_eq_mul_div, div_le_div_iff₀ (by positivity) hf]
  have h1 : (1 : ℝ) ≤ n.factorial := by exact_mod_cast Nat.one_le_iff_ne_zero.mpr n.factorial_ne_zero
  have hr0 : 0 ≤ r ^ n := by positivity
  have ha : (harmonic (n + 1) : ℝ) * n.factorial ≤ (n + 1) * n.factorial :=
    mul_le_mul_of_nonneg_right hH (by positivity)
  have hx1 : (1 : ℝ) ≤ (n + 1) * n.factorial := by nlinarith
  have hb : ((n : ℝ) + 1) * n.factorial ≤ ((n + 1) * n.factorial) ^ 2 := by nlinarith
  have : (harmonic (n + 1) : ℝ) * n.factorial ≤ ((n + 1) * n.factorial) ^ 2 := ha.trans hb
  nlinarith

lemma besselJ0_eq (x : ℝ) : besselJ0 x = PJ ((x / 2) ^ 2) := by
  unfold besselJ0 PJ cJ
  congr 1; funext m
  rw [← pow_mul]; ring

lemma besselY0_eq (x : ℝ) :
    besselY0 x = 2 / Real.pi * (Real.log (x / 2) + Real.eulerMascheroniConstant) *
      PJ ((x / 2) ^ 2) + 2 / Real.pi * ((x / 2) ^ 2 * PS ((x / 2) ^ 2)) := by
  unfold besselY0
  rw [besselJ0_eq]
  congr 2
  unfold PS cS
  rw [← tsum_mul_left]
  congr 1; funext m
  rw [← pow_mul, pow_succ]; ring

/-- `t = (k|y|/2)²`. -/
noncomputable def tq (k : ℝ) (y : R2) : ℝ := (k * ‖y‖ / 2) ^ 2

/-- Smooth factor in front of the logarithmic singularity: `a(y) = J₀(k|y|)`. -/
noncomputable def aF (k : ℝ) (y : R2) : ℂ := (PJ (tq k y) : ℂ)

/-- Smooth remainder `b(y)` of `Φ_k`. -/
noncomputable def bF (k : ℝ) (y : R2) : ℂ :=
  (Complex.I / 4 - (((Real.log (k / 2) + Real.eulerMascheroniConstant) / (2 * Real.pi) : ℝ) : ℂ)) *
    (PJ (tq k y) : ℂ) - (((1 / (2 * Real.pi)) * (tq k y * PS (tq k y)) : ℝ) : ℂ)

lemma contDiff_tq (k : ℝ) : ContDiff ℝ 2 (tq k) := by
  have : tq k = fun y : R2 => (k ^ 2 / 4) * ‖y‖ ^ 2 := by
    funext y; unfold tq; ring
  rw [this]
  exact contDiff_const.mul (contDiff_norm_sq ℝ)

lemma contDiff_aF (k : ℝ) : ContDiff ℝ 2 (aF k) :=
  Complex.ofRealCLM.contDiff.comp (contDiff_PJ.comp (contDiff_tq k))

lemma contDiff_bF (k : ℝ) : ContDiff ℝ 2 (bF k) := by
  have h1 : ContDiff ℝ 2 (fun y : R2 => (PJ (tq k y) : ℂ)) := contDiff_aF k
  have h2 : ContDiff ℝ 2 (fun y : R2 =>
      (((1 / (2 * Real.pi)) * (tq k y * PS (tq k y)) : ℝ) : ℂ)) :=
    Complex.ofRealCLM.contDiff.comp
      (contDiff_const.mul ((contDiff_tq k).mul (contDiff_PS.comp (contDiff_tq k))))
  exact (contDiff_const.mul h1).sub h2

lemma aF_zero (k : ℝ) : aF k 0 = 1 := by
  simp only [aF, tq, norm_zero, mul_zero, zero_div]
  norm_num [PJ, cJ]
  rw [tsum_eq_single 0]
  · simp
  · intro m hm; simp [zero_pow hm]

/-- `Φ_k(x,z) = a(x-z) Φ₀(x,z) + b(x-z)` away from the source point. -/
lemma phi_decomp (k : ℝ) (hk : 0 < k) (x z : R2) (hx : x ≠ z) :
    Phi k x z = aF k (x - z) * Phi 0 x z + bF k (x - z) := by
  have hr : 0 < ‖x - z‖ := norm_pos_iff.mpr (sub_ne_zero.mpr hx)
  have hlog : Real.log (k * ‖x - z‖ / 2) = Real.log ‖x - z‖ + Real.log (k / 2) := by
    rw [show k * ‖x - z‖ / 2 = ‖x - z‖ * (k / 2) by ring,
      Real.log_mul hr.ne' (by positivity)]
  have hlog2 : Real.log (1 / ‖x - z‖) = -Real.log ‖x - z‖ := by rw [one_div, Real.log_inv]
  simp only [Phi, hk.ne', if_false, if_true, hankel01, aF, bF, tq]
  rw [besselJ0_eq, besselY0_eq, hlog, hlog2]
  have hpi : (Real.pi : ℂ) ≠ 0 := by exact_mod_cast Real.pi_ne_zero
  push_cast
  field_simp
  ring_nf
  rw [Complex.I_sq]
  ring


noncomputable def PhiZ (k : ℝ) (z : R2) : ℂ :=
  aF k z * (((1 / (2 * Real.pi) * Real.log (1 / ‖z‖)) : ℝ) : ℂ) + bF k z

lemma Phi_eq_PhiZ (k : ℝ) (hk : 0 < k) (x y : R2) (h : x ≠ y) : Phi k x y = PhiZ k (x - y) := by
  rw [phi_decomp k hk x y h]
  simp [PhiZ, Phi]

lemma contDiffAt_PhiZ (k : ℝ) (z : R2) (hz : z ≠ 0) : ContDiffAt ℝ 2 (PhiZ k) z := by
  have hn : ContDiffAt ℝ 2 (fun z : R2 => ‖z‖) z := contDiffAt_norm ℝ hz
  have hpos : 0 < ‖z‖ := norm_pos_iff.mpr hz
  have hinv : ContDiffAt ℝ 2 (fun z : R2 => 1 / ‖z‖) z := contDiffAt_const.div hn hpos.ne'
  have hlog : ContDiffAt ℝ 2 (fun z : R2 => Real.log (1 / ‖z‖)) z :=
    (Real.contDiffAt_log.mpr (by positivity)).comp z hinv
  have hreal : ContDiffAt ℝ 2 (fun z : R2 => 1 / (2 * Real.pi) * Real.log (1 / ‖z‖)) z :=
    contDiffAt_const.mul hlog
  have hc : ContDiffAt ℝ 2
      (fun z : R2 => ((1 / (2 * Real.pi) * Real.log (1 / ‖z‖) : ℝ) : ℂ)) z :=
    Complex.ofRealCLM.contDiff.contDiffAt.comp z hreal
  exact ((contDiff_aF k).contDiffAt.mul hc).add (contDiff_bF k).contDiffAt


lemma contDiff_refl (a : ℝ) : ContDiff ℝ 2 (RoughSurfaceScattering.refl a) := by
  unfold RoughSurfaceScattering.refl pt
  have e : (fun y : R2 => !₂[y 0, 2 * a - y 1]) =
      fun y => (WithLp.linearEquiv 2 ℝ (Fin 2 → ℝ)).symm ![y 0, 2 * a - y 1] := rfl
  rw [e]
  refine (LinearEquiv.toContinuousLinearEquiv
    (WithLp.linearEquiv 2 ℝ (Fin 2 → ℝ)).symm).contDiff.comp ?_
  refine contDiff_pi.2 fun i => ?_
  have h0 : ContDiff ℝ 2 (fun y : R2 => y 0) := (EuclideanSpace.proj (𝕜 := ℝ) (ι := Fin 2) 0).contDiff
  have h1 : ContDiff ℝ 2 (fun y : R2 => y 1) := (EuclideanSpace.proj (𝕜 := ℝ) (ι := Fin 2) 1).contDiff
  fin_cases i
  · simpa using h0
  · simpa using contDiff_const.sub h1

end GCD

open MeasureTheory Set Metric RoughSurfaceScattering GCD

namespace SLN

noncomputable def L0 (z : R2) : ℂ := (((1 / (2 * Real.pi)) * Real.log (1 / ‖z‖) : ℝ) : ℂ)

noncomputable def L0' (z : R2) : R2 →L[ℝ] ℂ :=
  Complex.ofRealCLM.comp ((-(1 / (2 * Real.pi)) / ‖z‖ ^ 2) • innerSL ℝ z)

lemma phi0_eq (x y : R2) : Phi 0 x y = L0 (x - y) := by simp [Phi, L0]

lemma L0_hasF (z : R2) (hz : z ≠ 0) : HasFDerivAt L0 (L0' z) z := by
  have hn : ‖z‖ ^ 2 ≠ 0 := pow_ne_zero _ (norm_ne_zero_iff.2 hz)
  have h1 := ((hasFDerivAt_id z).norm_sq.log hn).const_mul (-(1 / (4 * Real.pi)))
  have h2 := Complex.ofRealCLM.hasFDerivAt.comp z h1
  have heq : L0 = Complex.ofRealCLM ∘ fun z : R2 => -(1 / (4 * Real.pi)) * Real.log (‖id z‖ ^ 2) := by
    funext w
    simp only [L0, Function.comp, Complex.ofRealCLM_apply, id, one_div, Real.log_inv, Real.log_pow]
    push_cast; ring
  rw [heq]
  refine h2.congr_fderiv ?_
  ext v
  simp only [L0', ContinuousLinearMap.comp_apply, ContinuousLinearMap.smul_apply, smul_eq_mul,
    Complex.ofRealCLM_apply, innerSL_apply_apply, id, ContinuousLinearMap.id_apply, nsmul_eq_mul]
  push_cast
  field_simp
  ring

lemma L0'_norm (z : R2) (hz : z ≠ 0) : ‖L0' z‖ ≤ 1 / (2 * Real.pi) / ‖z‖ := by
  have hp : 0 < ‖z‖ := norm_pos_iff.2 hz
  unfold L0'
  refine le_trans (ContinuousLinearMap.opNorm_comp_le _ _) ?_
  rw [Complex.ofRealCLM_norm, one_mul, norm_smul, innerSL_apply_norm, Real.norm_eq_abs,
    abs_div, abs_neg, abs_of_pos (by positivity : (0:ℝ) < 1 / (2 * Real.pi)),
    abs_of_pos (by positivity : (0:ℝ) < ‖z‖ ^ 2)]
  rw [show 1 / (2 * Real.pi) / ‖z‖ ^ 2 * ‖z‖ = 1 / (2 * Real.pi) / ‖z‖ by field_simp]

lemma L0_norm (z : R2) : ‖L0 z‖ = 1 / (2 * Real.pi) * |Real.log ‖z‖| := by
  rw [L0, Complex.norm_real, Real.norm_eq_abs, abs_mul, one_div ‖z‖, Real.log_inv, abs_neg,
    abs_of_pos (by positivity : (0:ℝ) < 1 / (2 * Real.pi))]

noncomputable def aF' (k : ℝ) (z : R2) : R2 →L[ℝ] ℂ :=
  Complex.ofRealCLM.comp (deriv PJ (tq k z) • (((k / 2) ^ 2 * 2 : ℝ) • innerSL ℝ z))

lemma aF_hasF (k : ℝ) (z : R2) : HasFDerivAt (aF k) (aF' k z) z := by
  have ht : HasFDerivAt (tq k) (((k / 2) ^ 2 * 2 : ℝ) • innerSL ℝ z) z := by
    have := (hasFDerivAt_id z).norm_sq.const_mul ((k / 2) ^ 2)
    refine (this.congr_of_eventuallyEq (Filter.Eventually.of_forall fun w => ?_)).congr_fderiv ?_
    · simp only [tq, id]; ring
    · ext v; simp only [ContinuousLinearMap.smul_apply, smul_eq_mul, innerSL_apply_apply, id,
        nsmul_eq_mul, ContinuousLinearMap.coe_comp, Function.comp, ContinuousLinearMap.id_apply]; push_cast; ring
  have hP : HasDerivAt PJ (deriv PJ (tq k z)) (tq k z) :=
    (contDiff_PJ.differentiable (by norm_num) _).hasDerivAt
  exact Complex.ofRealCLM.hasFDerivAt.comp z (hP.comp_hasFDerivAt z ht)

lemma aF'_norm (k : ℝ) (z : R2) (M1 : ℝ) (hM : |deriv PJ (tq k z)| ≤ M1) :
    ‖aF' k z‖ ≤ M1 * ((k / 2) ^ 2 * (2 * ‖z‖)) := by
  unfold aF'
  refine le_trans (ContinuousLinearMap.opNorm_comp_le _ _) ?_
  rw [Complex.ofRealCLM_norm, one_mul, norm_smul, norm_smul, innerSL_apply_norm,
    Real.norm_eq_abs, Real.norm_eq_abs, abs_of_nonneg (by positivity : (0:ℝ) ≤ (k / 2) ^ 2 * 2)]
  rw [show (k / 2) ^ 2 * 2 * ‖z‖ = (k / 2) ^ 2 * (2 * ‖z‖) by ring]
  exact mul_le_mul_of_nonneg_right hM (by positivity)

end SLN

open MeasureTheory Set Metric RoughSurfaceScattering GCD

namespace SLN

lemma PJ_zero : PJ 0 = 1 := by
  have h := aF_zero 1
  simp only [aF, tq, norm_zero, mul_zero, zero_div, ne_eq, OfNat.ofNat_ne_zero,
    not_false_eq_true, zero_pow] at h
  exact_mod_cast h

lemma rlog_le (Z r : ℝ) (hr : 0 < r) (hZ : r ≤ Z) : |Real.log r| * r ≤ 1 + Z ^ 2 := by
  rcases le_or_gt r 1 with h | h
  · have := Real.abs_log_mul_self_lt r hr h
    rw [abs_mul, abs_of_pos hr] at this; nlinarith
  · have h1 : 0 ≤ Real.log r := Real.log_nonneg h.le
    have h2 : Real.log r ≤ r := le_trans (Real.log_le_sub_one_of_pos hr) (by linarith)
    rw [abs_of_nonneg h1]; nlinarith

lemma smul_norm' (c : ℂ) (T : R2 →L[ℝ] ℂ) : ‖c • T‖ ≤ ‖c‖ * ‖T‖ := by
  refine ContinuousLinearMap.opNorm_le_bound _ (by positivity) fun v => ?_
  rw [ContinuousLinearMap.smul_apply, norm_smul, mul_assoc]
  exact mul_le_mul_of_nonneg_left (T.le_opNorm v) (norm_nonneg _)

noncomputable def QQ (k : ℝ) (w : R2) : ℂ := PhiZ k w + Pimp k 1 w

lemma H_bound (k : ℝ) (hk : 0 < k) (a δ Z : ℝ) (hδ : 0 < δ) (hZ : 0 ≤ Z) :
    ∃ CH, ∀ x y : R2, x ≠ y → ‖x - y‖ ≤ Z → ‖x - refl a y‖ ≤ Z → δ ≤ (x - refl a y) 1 →
      ‖fderiv ℝ (fun z => Gimp k a 1 z y) x - fderiv ℝ (fun z => Phi 0 z y) x‖ ≤ CH := by
  -- bound on deriv PJ
  set Tq := (k * Z / 2) ^ 2
  obtain ⟨M1, hM1⟩ := (isCompact_Icc (a := (0:ℝ)) (b := Tq)).exists_bound_of_continuousOn
    ((contDiff_PJ.continuous_deriv (by norm_num)).continuousOn)
  have hM10 : 0 ≤ M1 := le_trans (norm_nonneg _) (hM1 0 ⟨le_rfl, by positivity⟩)
  have htq : ∀ z : R2, ‖z‖ ≤ Z → tq k z ∈ Icc 0 Tq := fun z hz => by
    refine ⟨by unfold tq; positivity, ?_⟩
    unfold tq
    have : k * ‖z‖ / 2 ≤ k * Z / 2 := by gcongr
    exact pow_le_pow_left₀ (by positivity) this 2
  -- bF
  obtain ⟨Cb, hCb⟩ := (isCompact_closedBall (0 : R2) Z).exists_bound_of_continuousOn
    ((contDiff_bF k).continuous_fderiv (by norm_num)).continuousOn
  -- QQ
  set Kw := closedBall (0 : R2) Z ∩ {w : R2 | δ ≤ w 1}
  have hKw : IsCompact Kw := (isCompact_closedBall _ _).inter_right
    (isClosed_le continuous_const (by fun_prop))
  have hQd : ∀ w : R2, 0 < w 1 → ContDiffAt ℝ 2 (QQ k) w := fun w hw =>
    (contDiffAt_PhiZ k w (fun h => by rw [h] at hw; simp at hw)).add (contDiffAt_Pimp k hk w hw)
  obtain ⟨CQ, hCQ⟩ := hKw.exists_bound_of_continuousOn (f := fderiv ℝ (QQ k)) (fun w hw =>
    ((hQd w (by linarith [hw.2.out])).fderiv_right (m := 1) (by norm_num)).continuousAt.continuousWithinAt)
  refine ⟨M1 * (k / 2) ^ 2 * Z / (2 * Real.pi) +
    1 / (2 * Real.pi) * (M1 * ((k / 2) ^ 2 * 2)) * (1 + Z ^ 2) + Cb + CQ, ?_⟩
  intro x y hxy hz hw hw1
  set z := x - y with hzdef
  set w := x - refl a y with hwdef
  have hz0 : z ≠ 0 := sub_ne_zero.2 hxy
  have hzp : 0 < ‖z‖ := norm_pos_iff.2 hz0
  have hwp : 0 < w 1 := lt_of_lt_of_le hδ hw1
  have hxr : x ≠ refl a y := fun h => by
    have : (x - refl a y) 1 = 0 := by rw [h, sub_self]; rfl
    rw [← hwdef] at this; linarith
  -- derivative of PhiZ at z
  have hPZf : PhiZ k = fun z => aF k z * L0 z + bF k z := rfl
  have hPZ : HasFDerivAt (PhiZ k) (aF k z • L0' z + L0 z • aF' k z + fderiv ℝ (bF k) z) z := by
    rw [hPZf]
    exact ((aF_hasF k z).mul (L0_hasF z hz0)).add
      ((contDiff_bF k).differentiable (by norm_num) z).hasFDerivAt
  have hQ : HasFDerivAt (QQ k) (fderiv ℝ (QQ k) w) w :=
    ((hQd w hwp).differentiableAt (by norm_num)).hasFDerivAt
  have hPZ' := hPZ.comp x ((hasFDerivAt_id x).sub_const y)
  have hQ' := hQ.comp x ((hasFDerivAt_id x).sub_const (refl a y))
  simp only [ContinuousLinearMap.comp_id] at hPZ' hQ'
  have hsum := hPZ'.add hQ'
  have hG : HasFDerivAt (fun z' => Gimp k a 1 z' y)
      ((aF k z • L0' z + L0 z • aF' k z + fderiv ℝ (bF k) z) + fderiv ℝ (QQ k) w) x := by
    refine hsum.congr_of_eventuallyEq ?_
    have o1 : {z' : R2 | z' ≠ y} ∈ nhds x := isOpen_ne.mem_nhds hxy
    have o2 : {z' : R2 | z' ≠ refl a y} ∈ nhds x := isOpen_ne.mem_nhds hxr
    filter_upwards [o1, o2] with z' h1 h2
    show Gimp k a 1 z' y = PhiZ k (z' - y) + QQ k (z' - refl a y)
    simp only [Gimp, QQ]
    rw [Phi_eq_PhiZ k hk z' y h1, Phi_eq_PhiZ k hk z' (refl a y) h2]
    ring
  have hP0 : HasFDerivAt (fun z' => Phi 0 z' y) (L0' z) x := by
    have := (L0_hasF z hz0).comp x ((hasFDerivAt_id x).sub_const y)
    simp only [ContinuousLinearMap.comp_id] at this
    refine this.congr_of_eventuallyEq (Filter.Eventually.of_forall fun z' => ?_)
    simp [phi0_eq]
  rw [hG.fderiv, hP0.fderiv]
  have hrw : aF k z • L0' z + L0 z • aF' k z + fderiv ℝ (bF k) z + fderiv ℝ (QQ k) w - L0' z =
      (aF k z - 1) • L0' z + L0 z • aF' k z + fderiv ℝ (bF k) z + fderiv ℝ (QQ k) w := by
    ext v
    simp only [ContinuousLinearMap.add_apply, ContinuousLinearMap.sub_apply,
      ContinuousLinearMap.smul_apply, smul_eq_mul]; ring
  rw [hrw]
  -- bounds
  have hzi := htq z hz
  have hM1z : |deriv PJ (tq k z)| ≤ M1 := by
    have := hM1 _ hzi; rwa [Real.norm_eq_abs] at this
  have haF1 : ‖aF k z - 1‖ ≤ M1 * tq k z := by
    have := (convex_Icc (0:ℝ) Tq).norm_image_sub_le_of_norm_deriv_le (f := PJ)
      (fun s _ => contDiff_PJ.differentiable (by norm_num) s)
      (fun s hs => hM1 s hs) ⟨le_rfl, by positivity⟩ hzi
    rw [PJ_zero, sub_zero, Real.norm_eq_abs, Real.norm_eq_abs, abs_of_nonneg hzi.1] at this
    rw [aF, show ((PJ (tq k z) : ℝ) : ℂ) - 1 = ((PJ (tq k z) - 1 : ℝ) : ℂ) by push_cast; ring,
      Complex.norm_real, Real.norm_eq_abs]
    exact this
  have t1 : ‖(aF k z - 1) • L0' z‖ ≤ M1 * (k / 2) ^ 2 * Z / (2 * Real.pi) := by
    refine le_trans (smul_norm' _ _) ?_
    refine le_trans (mul_le_mul haF1 (L0'_norm z hz0) (norm_nonneg _) (mul_nonneg hM10 hzi.1)) ?_
    have e : M1 * tq k z * (1 / (2 * Real.pi) / ‖z‖) = M1 * (k / 2) ^ 2 * ‖z‖ / (2 * Real.pi) := by
      unfold tq; field_simp
    rw [e]; gcongr
  have t2 : ‖L0 z • aF' k z‖ ≤ 1 / (2 * Real.pi) * (M1 * ((k / 2) ^ 2 * 2)) * (1 + Z ^ 2) := by
    refine le_trans (smul_norm' _ _) ?_
    rw [L0_norm]
    refine le_trans (mul_le_mul_of_nonneg_left (aF'_norm k z M1 hM1z) (by positivity)) ?_
    have := rlog_le Z ‖z‖ hzp hz
    have e : 1 / (2 * Real.pi) * |Real.log ‖z‖| * (M1 * ((k / 2) ^ 2 * (2 * ‖z‖))) =
        1 / (2 * Real.pi) * (M1 * ((k / 2) ^ 2 * 2)) * (|Real.log ‖z‖| * ‖z‖) := by ring
    rw [e]; gcongr
  have t3 : ‖fderiv ℝ (bF k) z‖ ≤ Cb := hCb z (by rw [mem_closedBall, dist_zero_right]; exact hz)
  have t4 : ‖fderiv ℝ (QQ k) w‖ ≤ CQ :=
    hCQ w ⟨by rw [mem_closedBall, dist_zero_right]; exact hw, hw1⟩
  calc _ ≤ ‖(aF k z - 1) • L0' z‖ + ‖L0 z • aF' k z‖ + ‖fderiv ℝ (bF k) z‖ +
        ‖fderiv ℝ (QQ k) w‖ := norm_add₄_le
    _ ≤ _ := by gcongr

end SLN

open MeasureTheory Set intervalIntegral

namespace SLN

lemma ii_abs_rpow (r : ℝ) (hr : -1 < r) (a b : ℝ) :
    IntervalIntegrable (fun s : ℝ => |s| ^ r) volume a b := by
  have h1 : IntervalIntegrable (fun s : ℝ => |s| ^ r) volume 0 (max |a| |b|) := by
    refine (intervalIntegral.intervalIntegrable_rpow' (a := 0) (b := max |a| |b|) hr).congr ?_
    intro s hs
    rw [uIoc_of_le (le_max_of_le_left (abs_nonneg a))] at hs
    simp [abs_of_pos hs.1]
  have h2 : IntervalIntegrable (fun s : ℝ => |s| ^ r) volume (-max |a| |b|) 0 := by
    have := h1.comp_sub_left 0
    simpa using this.symm
  have h3 := h2.trans h1
  refine h3.mono_set ?_
  have m0 : 0 ≤ max |a| |b| := le_max_of_le_left (abs_nonneg a)
  rw [uIcc_of_le (by linarith : -max |a| |b| ≤ max |a| |b|)]
  intro s hs
  rw [mem_uIcc] at hs
  have ha := neg_abs_le a; have ha' := le_abs_self a
  have hb := neg_abs_le b; have hb' := le_abs_self b
  have m1 := le_max_left |a| |b|; have m2 := le_max_right |a| |b|
  constructor <;> rcases hs with ⟨h, h'⟩ | ⟨h, h'⟩ <;> linarith

lemma int_abs_rpow (r : ℝ) (hr : -1 < r) (A : ℝ) (hA : 0 ≤ A) :
    ∫ s in (-A)..A, |s| ^ r = 2 * A ^ (r + 1) / (r + 1) := by
  have h0 : ∫ s in (0:ℝ)..A, |s| ^ r = A ^ (r + 1) / (r + 1) := by
    have := integral_rpow (a := 0) (b := A) (Or.inl hr)
    rw [Real.zero_rpow (by linarith), sub_zero] at this
    rw [← this]
    refine intervalIntegral.integral_congr_ae ?_
    refine Filter.Eventually.of_forall fun s hs => ?_
    rw [uIoc_of_le hA] at hs
    simp [abs_of_pos hs.1]
  have hn : ∫ s in (-A)..0, |s| ^ r = A ^ (r + 1) / (r + 1) := by
    rw [← h0]
    have := intervalIntegral.integral_comp_neg (a := 0) (b := A) (fun s : ℝ => |s| ^ r)
    simp only [abs_neg, neg_zero] at this
    rw [this]
  rw [← integral_add_adjacent_intervals (ii_abs_rpow r hr _ _) (ii_abs_rpow r hr _ _), hn, h0]
  ring

/-- `∫_a^b |t - c|^r ≤ 2 A^(r+1)/(r+1)` with `A = |a-c| + |b-c|`. -/
lemma int_abs_sub_rpow_le (r : ℝ) (hr : -1 < r) (a b c : ℝ) (hab : a ≤ b) :
    ∫ t in a..b, |t - c| ^ r ≤ 2 * (|a - c| + |b - c|) ^ (r + 1) / (r + 1) := by
  set A := |a - c| + |b - c|
  have hA : 0 ≤ A := by positivity
  rw [intervalIntegral.integral_comp_sub_right (fun s => |s| ^ r), ← int_abs_rpow r hr A hA]
  refine intervalIntegral.integral_mono_interval ?_ (by linarith) ?_ ?_
    (ii_abs_rpow r hr _ _)
  · have := neg_abs_le (a - c); have : 0 ≤ |b - c| := abs_nonneg _; linarith
  · have := le_abs_self (b - c); have : 0 ≤ |a - c| := abs_nonneg _; linarith
  · exact Filter.Eventually.of_forall fun s => Real.rpow_nonneg (abs_nonneg s) _

end SLN

open MeasureTheory Set intervalIntegral

namespace SLN

def gg (f : ℝ → ℝ) (p q t : ℝ) : ℝ := (p - t) ^ 2 + (q - f t) ^ 2

lemma gg_hasDeriv (f : ℝ → ℝ) (hfd : Differentiable ℝ f) (p q t : ℝ) :
    HasDerivAt (gg f p q) (-2 * ((p - t) + (q - f t) * deriv f t)) t := by
  unfold gg
  have h1 := (hasDerivAt_pow 2 (p - t)).comp t ((hasDerivAt_id t).const_sub p)
  have h2 := (hasDerivAt_pow 2 (q - f t)).comp t ((hfd t).hasDerivAt.const_sub q)
  refine (h1.add h2).congr_deriv ?_
  simp only [id, Nat.cast_ofNat]; ring

lemma taylor1 (f : ℝ → ℝ) (hfd : Differentiable ℝ f) (Lf : ℝ)
    (hL : ∀ s t, |deriv f s - deriv f t| ≤ Lf * |s - t|) (c t : ℝ) :
    |f t - f c - (t - c) * deriv f t| ≤ Lf * (t - c) ^ 2 := by
  rcases lt_trichotomy c t with h | h | h
  · obtain ⟨ξ, hξ, hξ'⟩ := exists_deriv_eq_slope f h (hfd.continuous.continuousOn)
      (fun x _ => (hfd x).differentiableWithinAt)
    have : f t - f c = deriv f ξ * (t - c) := by
      rw [hξ']; field_simp [sub_ne_zero.2 h.ne']
    rw [this, show deriv f ξ * (t - c) - (t - c) * deriv f t = (deriv f ξ - deriv f t) * (t - c) by ring,
      abs_mul]
    have h1 := hL ξ t
    have h2 : |ξ - t| ≤ |t - c| := by
      rw [abs_of_neg (by linarith [hξ.2]), abs_of_pos (by linarith)]; linarith [hξ.1]
    have hLf : 0 ≤ Lf := by
      have h3 := hL 0 1; have h4 := abs_nonneg (deriv f 0 - deriv f 1); norm_num at h3; linarith
    calc |deriv f ξ - deriv f t| * |t - c| ≤ Lf * |t - c| * |t - c| :=
          mul_le_mul_of_nonneg_right (le_trans h1 (mul_le_mul_of_nonneg_left h2 hLf)) (abs_nonneg _)
      _ = Lf * (t - c) ^ 2 := by rw [mul_assoc, ← sq, sq_abs]
  · subst h; simp
  · obtain ⟨ξ, hξ, hξ'⟩ := exists_deriv_eq_slope f h (hfd.continuous.continuousOn)
      (fun x _ => (hfd x).differentiableWithinAt)
    have : f t - f c = deriv f ξ * (t - c) := by
      rw [hξ']; field_simp [sub_ne_zero.2 h.ne]
      ring
    rw [this, show deriv f ξ * (t - c) - (t - c) * deriv f t = (deriv f ξ - deriv f t) * (t - c) by ring,
      abs_mul]
    have h1 := hL ξ t
    have h2 : |ξ - t| ≤ |t - c| := by
      rw [abs_of_pos (by linarith [hξ.1]), abs_of_neg (by linarith)]; linarith [hξ.2]
    have hLf : 0 ≤ Lf := by
      have h3 := hL 0 1; have h4 := abs_nonneg (deriv f 0 - deriv f 1); norm_num at h3; linarith
    calc |deriv f ξ - deriv f t| * |t - c| ≤ Lf * |t - c| * |t - c| :=
          mul_le_mul_of_nonneg_right (le_trans h1 (mul_le_mul_of_nonneg_left h2 hLf)) (abs_nonneg _)
      _ = Lf * (t - c) ^ 2 := by rw [mul_assoc, ← sq, sq_abs]

end SLN

open MeasureTheory Set intervalIntegral

namespace SLN

section
variable (f : ℝ → ℝ) (p q : ℝ)

lemma gg_cont (hf : Continuous f) : Continuous (gg f p q) := by unfold gg; fun_prop

variable {f p q}

end

lemma Lf_nonneg {f : ℝ → ℝ} {Lf : ℝ} (hL : ∀ s t, |deriv f s - deriv f t| ≤ Lf * |s - t|) :
    0 ≤ Lf := by
  have h3 := hL 0 1; have h4 := abs_nonneg (deriv f 0 - deriv f 1); norm_num at h3; linarith

section
variable {f : ℝ → ℝ} {p q : ℝ}

end

end SLN

open MeasureTheory Set intervalIntegral

namespace SLN

section
variable {f : ℝ → ℝ} {p q : ℝ}

end

end SLN

open MeasureTheory Set Metric RoughSurfaceScattering GCD

namespace SLN

lemma nsq (z : R2) : ‖z‖ ^ 2 = z 0 ^ 2 + z 1 ^ 2 := by
  rw [EuclideanSpace.norm_eq, Real.sq_sqrt (by positivity)]
  simp [Fin.sum_univ_two]

lemma comp_le (z : R2) : |z 0| ≤ ‖z‖ ∧ |z 1| ≤ ‖z‖ := by
  have h := nsq z
  constructor
  · rw [← Real.sqrt_sq_eq_abs, ← Real.sqrt_sq (norm_nonneg z)]
    exact Real.sqrt_le_sqrt (by nlinarith [sq_nonneg (z 1)])
  · rw [← Real.sqrt_sq_eq_abs, ← Real.sqrt_sq (norm_nonneg z)]
    exact Real.sqrt_le_sqrt (by nlinarith [sq_nonneg (z 0)])

lemma gpt0 (f : ℝ → ℝ) (t : ℝ) : gpt f t 0 = t := by simp [gpt, pt]
lemma gpt1 (f : ℝ → ℝ) (t : ℝ) : gpt f t 1 = f t := by simp [gpt, pt]

lemma gg_eq (f : ℝ → ℝ) (x : R2) (t : ℝ) : ‖x - gpt f t‖ ^ 2 = gg f (x 0) (x 1) t := by
  rw [nsq]; simp [gg, gpt, pt]

lemma fderiv_phi0 (x y : R2) (hxy : x ≠ y) :
    fderiv ℝ (fun z => Phi 0 z y) x = L0' (x - y) := by
  have := (L0_hasF (x - y) (sub_ne_zero.2 hxy)).comp x ((hasFDerivAt_id x).sub_const y)
  simp only [ContinuousLinearMap.comp_id] at this
  refine (this.congr_of_eventuallyEq (Filter.Eventually.of_forall fun z' => ?_)).fderiv
  simp [phi0_eq]

lemma L0'_apply (z v : R2) :
    L0' z v = ((-(1 / (2 * Real.pi)) * ((z 0 * v 0 + z 1 * v 1) / ‖z‖ ^ 2) : ℝ) : ℂ) := by
  simp only [L0', ContinuousLinearMap.comp_apply, ContinuousLinearMap.smul_apply,
    innerSL_apply_apply, smul_eq_mul, Complex.ofRealCLM_apply]
  congr 1
  rw [show @inner ℝ R2 _ z v = z 0 * v 0 + z 1 * v 1 by
    simp [PiLp.inner_apply, Fin.sum_univ_two]; ring]
  ring

lemma arcDen_lip (f : ℝ → ℝ) (s t : ℝ) : |arcDen f s - arcDen f t| ≤ |deriv f s - deriv f t| := by
  have h : ∀ u : ℝ, arcDen f u = ‖(!₂[1, deriv f u] : R2)‖ := fun u => by
    rw [EuclideanSpace.norm_eq]; simp [arcDen, Fin.sum_univ_two]
  rw [h, h]
  refine le_trans (abs_norm_sub_norm_le _ _) (le_of_eq ?_)
  rw [EuclideanSpace.norm_eq]
  simp [Fin.sum_univ_two, Real.sqrt_sq_eq_abs]

lemma arcDen_le (f : ℝ → ℝ) (B : ℝ) (hB : ∀ t, |deriv f t| ≤ B) (t : ℝ) :
    0 ≤ arcDen f t ∧ arcDen f t ≤ 1 + B := by
  have hB0 : 0 ≤ B := le_trans (abs_nonneg _) (hB 0)
  refine ⟨Real.sqrt_nonneg _, ?_⟩
  unfold arcDen
  rw [Real.sqrt_le_left (by linarith)]
  have := hB t
  nlinarith [sq_abs (deriv f t), abs_nonneg (deriv f t)]

lemma hn_sup {f : ℝ → ℝ} {α : ℝ} {ψ : ℝ → ℂ} (hψ : IsBC0AlphaGam f α ψ) (t : ℝ) :
    ‖ψ t‖ ≤ holderNorm0 f α ψ := by
  obtain ⟨M, hM⟩ := hψ.2.1
  obtain ⟨H, hH⟩ := hψ.2.2
  have hb : BddAbove (Set.range fun s => ‖ψ s‖) := ⟨M, by rintro _ ⟨s, rfl⟩; exact hM s⟩
  have h1 : ‖ψ t‖ ≤ supNormGam ψ := le_ciSup hb t
  have h2 : 0 ≤ ⨆ p : {p : ℝ × ℝ // p.1 ≠ p.2},
      ‖ψ p.1.1 - ψ p.1.2‖ / ‖gpt f p.1.1 - gpt f p.1.2‖ ^ α :=
    Real.iSup_nonneg fun _ => by positivity
  unfold holderNorm0; linarith

lemma hn_hol {f : ℝ → ℝ} {α : ℝ} (hα : 0 < α) {ψ : ℝ → ℂ} (hψ : IsBC0AlphaGam f α ψ) (s t : ℝ) :
    ‖ψ s - ψ t‖ ≤ holderNorm0 f α ψ * ‖gpt f s - gpt f t‖ ^ α := by
  obtain ⟨M, hM⟩ := hψ.2.1
  obtain ⟨H, hH⟩ := hψ.2.2
  by_cases hst : s = t
  · subst hst; simp only [sub_self, norm_zero, Real.zero_rpow hα.ne', mul_zero, le_refl]
  have hne : gpt f s - gpt f t ≠ 0 := by
    intro h; apply hst
    have := congrArg (fun v : R2 => v 0) h; simpa [gpt0] using sub_eq_zero.1 this
  have hp : 0 < ‖gpt f s - gpt f t‖ ^ α := Real.rpow_pos_of_pos (norm_pos_iff.2 hne) _
  have hb : BddAbove (Set.range fun p : {p : ℝ × ℝ // p.1 ≠ p.2} =>
      ‖ψ p.1.1 - ψ p.1.2‖ / ‖gpt f p.1.1 - gpt f p.1.2‖ ^ α) := by
    refine ⟨max H 0, ?_⟩
    rintro _ ⟨⟨⟨s', t'⟩, h'⟩, rfl⟩
    simp only
    rcases eq_or_ne ‖gpt f s' - gpt f t'‖ 0 with h0 | h0
    · rw [h0, Real.zero_rpow hα.ne', div_zero]; exact le_max_right _ _
    · rw [div_le_iff₀ (Real.rpow_pos_of_pos (lt_of_le_of_ne (norm_nonneg _) (Ne.symm h0)) _)]
      exact le_trans (hH s' t') (mul_le_mul_of_nonneg_right (le_max_left _ _) (by positivity))
  have h1 := le_ciSup hb ⟨(s, t), hst⟩
  simp only at h1
  have h0 : 0 ≤ supNormGam ψ := Real.iSup_nonneg fun _ => norm_nonneg _
  rw [div_le_iff₀ hp] at h1
  unfold holderNorm0
  nlinarith

end SLN

open MeasureTheory Set Metric RoughSurfaceScattering GCD

namespace SLN

lemma rpow_le_one_add (X α : ℝ) (hX : 0 ≤ X) (hα0 : 0 < α) (hα1 : α < 1) : X ^ α ≤ 1 + X := by
  rcases le_or_gt X 1 with h | h
  · have := Real.rpow_le_one hX h hα0.le; linarith
  · have := Real.rpow_le_rpow_of_exponent_le h.le hα1.le
    rw [Real.rpow_one] at this; linarith

end SLN

open MeasureTheory Set Metric RoughSurfaceScattering GCD

namespace SLN

lemma lpf_hasFDeriv (K : R2 → ℝ → ℂ) (ρ : ℝ → ℂ) (A : ℝ → ℝ) (x : R2) (r : ℝ) (hr : 0 < r)
    (w : ℝ → ℝ) (hw : Integrable w) (C M L : ℝ) (hC : 0 ≤ C) (hM : 0 ≤ M)
    (hρ : ∀ t, ‖ρ t‖ ≤ M) (hA : ∀ t, 0 ≤ A t ∧ A t ≤ L) (hρc : Continuous ρ) (hAc : Continuous A)
    (hKc : ∀ z ∈ Metric.ball x r, Continuous (K z))
    (hK'c : Continuous (fun t => fderiv ℝ (fun z => K z t) x))
    (hKb : ∀ z ∈ Metric.ball x r, ∀ t, ‖K z t‖ ≤ C * w t)
    (hK'b : ∀ z ∈ Metric.ball x r, ∀ t, ‖fderiv ℝ (fun z => K z t) z‖ ≤ C * w t)
    (hKd : ∀ z ∈ Metric.ball x r, ∀ t, DifferentiableAt ℝ (fun z => K z t) z) :
    HasFDerivAt (fun z => ∫ t, K z t * ρ t * (A t : ℂ))
      (∫ t, (ρ t * (A t : ℂ)) • fderiv ℝ (fun z => K z t) x) x := by
  have hL : 0 ≤ L := le_trans (hA 0).1 (hA 0).2
  have hAn : ∀ t, ‖ρ t * (A t : ℂ)‖ ≤ M * L := fun t => by
    rw [norm_mul, Complex.norm_real, Real.norm_of_nonneg (hA t).1]
    exact mul_le_mul (hρ t) (hA t).2 (hA t).1 hM
  have hρA : Continuous fun t => ρ t * (A t : ℂ) := hρc.mul (Complex.continuous_ofReal.comp hAc)
  have hfun : ∀ z, (fun t => K z t * ρ t * (A t : ℂ)) = fun t => K z t * (ρ t * (A t : ℂ)) :=
    fun z => funext fun t => mul_assoc _ _ _
  simp_rw [hfun]
  have hball : Metric.ball x r ∈ nhds x := Metric.ball_mem_nhds x hr
  have hxb : x ∈ Metric.ball x r := Metric.mem_ball_self hr
  refine hasFDerivAt_integral_of_dominated_of_fderiv_le (𝕜 := ℝ) (μ := volume)
    (F := fun z t => K z t * (ρ t * (A t : ℂ)))
    (F' := fun z t => (ρ t * (A t : ℂ)) • fderiv ℝ (fun z => K z t) z)
    (bound := fun t => M * L * (C * w t))
    hball ?_ ?_ ?_ ?_ ?_ ?_
  · filter_upwards [hball] with z hz
    exact ((hKc z hz).mul hρA).aestronglyMeasurable
  · refine Integrable.mono' ((hw.const_mul C).const_mul (M * L))
      (((hKc x hxb).mul hρA).aestronglyMeasurable) (Filter.Eventually.of_forall fun t => ?_)
    rw [norm_mul, mul_comm]
    exact mul_le_mul (hAn t) (hKb x hxb t) (norm_nonneg _) (by positivity)
  · exact (hρA.smul hK'c).aestronglyMeasurable
  · refine Filter.Eventually.of_forall fun t z hz => ?_
    refine le_trans (smul_norm' _ _) ?_
    exact mul_le_mul (hAn t) (hK'b z hz t) (norm_nonneg _) (by positivity)
  · exact (hw.const_mul C).const_mul (M * L)
  · refine Filter.Eventually.of_forall fun t z hz => ?_
    exact (hKd z hz t).hasFDerivAt.mul_const (ρ t * (A t : ℂ))

lemma arcDen_cont (f : ℝ → ℝ) (hf : Continuous (deriv f)) : Continuous (arcDen f) := by
  unfold arcDen; exact Real.continuous_sqrt.comp (continuous_const.add (hf.pow 2))

/-- Differentiability of the single layer potential and integrability of the derivative density. -/
lemma sl_hasF (f : ℝ → ℝ) (hf : IsBC1Alpha 1 f) (k : ℝ) (hk : 0 < k) (α a : ℝ) (ha : a < finf f)
    (ψ : ℝ → ℂ) (hψ : IsBC0AlphaGam f α ψ) (x : R2) (hx : x ∈ Dplus f) :
    HasFDerivAt (singleLayer f k a 1 ψ)
      (∫ t, (ψ t * (arcDen f t : ℂ)) • fderiv ℝ (fun z => Gimp k a 1 z (gpt f t)) x) x ∧
    Integrable (fun t => (ψ t * (arcDen f t : ℂ)) • fderiv ℝ (fun z => Gimp k a 1 z (gpt f t)) x) := by
  obtain ⟨r, hr, hball, C, hK⟩ := impedance_kernel_bounds f hf k hk a ha x hx
  obtain ⟨B, hB⟩ := hf.2.2.2.1
  set w : ℝ → ℝ := fun t => (1 + |x 0 - t|) ^ (-(3 / 2 : ℝ)) with hw_def
  have hw0 : ∀ t, 0 ≤ w t := fun t => Real.rpow_nonneg (by positivity) _
  have hwi : Integrable w := by
    have h := integrable_one_add_norm (E := ℝ) (μ := volume) (r := 3 / 2) (by simp; norm_num)
    have h2 := h.comp_sub_left (x 0)
    simpa [w, Function.comp_def, Real.norm_eq_abs] using h2
  have hA := arcDen_le f B hB
  have hAc := arcDen_cont f hf.2.1
  set C0 := max C 0
  have hC0 : 0 ≤ C0 := le_max_right _ _
  have hCw : ∀ {v : ℝ} (t : ℝ), v ≤ C * w t → v ≤ C0 * w t := fun t h =>
    le_trans h (mul_le_mul_of_nonneg_right (le_max_left _ _) (hw0 t))
  obtain ⟨Mψ, hMψ⟩ := hψ.2.1
  set Mψ' := max Mψ 0
  have hMψ' : ∀ t, ‖ψ t‖ ≤ Mψ' := fun t => le_trans (hMψ t) (le_max_left _ _)
  have hzD : ∀ z ∈ Metric.ball x r, z ∈ Dplus f := fun z hz => hball (Metric.ball_subset_closedBall hz)
  have hreg := fun z hz => impedance_kernel_regularity_upper f hf k hk a ha z (hzD z hz)
  have hxb : x ∈ Metric.ball x r := Metric.mem_ball_self hr
  let KS : R2 → ℝ → ℂ := fun z t => Gimp k a 1 z (gpt f t)
  have hS := lpf_hasFDeriv KS ψ (arcDen f) x r hr w hwi C0 Mψ' (1 + B) hC0 (le_max_right _ _) hMψ' hA
    hψ.1 hAc (fun z hz => (hreg z hz).2.1) (hreg x hxb).2.2.2.1
    (fun z hz t => hCw t (hK z (Metric.ball_subset_closedBall hz) t).1)
    (fun z hz t => hCw t (hK z (Metric.ball_subset_closedBall hz) t).2.2.1)
    (fun z hz t => ((hreg z hz).1 t).1)
  refine ⟨hS, ?_⟩
  have hcS : Continuous fun t => fderiv ℝ (fun z => KS z t) x := (hreg x hxb).2.2.2.1
  have hρAψ : Continuous fun t => ψ t * (arcDen f t : ℂ) :=
    hψ.1.mul (Complex.continuous_ofReal.comp hAc)
  refine Integrable.mono' ((hwi.const_mul C0).const_mul (Mψ' * (1 + B)))
    ((hρAψ.smul hcS).aestronglyMeasurable) (Filter.Eventually.of_forall fun t => ?_)
  refine le_trans (smul_norm' _ _) ?_
  rw [norm_mul, Complex.norm_real, Real.norm_of_nonneg (hA t).1]
  exact mul_le_mul (mul_le_mul (hMψ' t) (hA t).2 (hA t).1 (le_max_right _ _))
    (hCw t (hK x (Metric.ball_subset_closedBall hxb) t).2.2.1) (norm_nonneg _)
    (mul_nonneg (le_max_right _ _) (by linarith [(hA t).1, (hA t).2]))

end SLN

open MeasureTheory Set Metric RoughSurfaceScattering GCD

namespace SLN

lemma refl_gpt (f : ℝ → ℝ) (a t : ℝ) : refl a (gpt f t) = pt t (2 * a - f t) := by
  simp only [RoughSurfaceScattering.refl, gpt0, gpt1]

end SLN

open MeasureTheory Set Metric RoughSurfaceScattering GCD

namespace SLN

lemma norm_le_coords (z : R2) : ‖z‖ ≤ |z 0| + |z 1| := by
  have h := nsq z
  have h' : ‖z‖ ^ 2 ≤ (|z 0| + |z 1|) ^ 2 := by
    rw [h]; nlinarith [abs_nonneg (z 0), abs_nonneg (z 1), sq_abs (z 0), sq_abs (z 1)]
  exact (pow_le_pow_iff_left₀ (norm_nonneg _) (by positivity) (by norm_num)).1 h'

end SLN

open MeasureTheory Set Metric RoughSurfaceScattering GCD

namespace SLN

end SLN

open MeasureTheory Set Metric RoughSurfaceScattering GCD

namespace DLN
open SLN

end DLN

open MeasureTheory Set Metric RoughSurfaceScattering GCD

namespace DLN
open SLN

end DLN

open MeasureTheory Set Metric RoughSurfaceScattering GCD

namespace DLN
open SLN

end DLN

open MeasureTheory Set intervalIntegral

namespace DLN
open SLN

section
variable (f : ℝ → ℝ) (p q v0 v1 : ℝ)

end

end DLN

open MeasureTheory Set Metric RoughSurfaceScattering GCD

namespace DLN
open SLN

end DLN

open MeasureTheory Set Metric RoughSurfaceScattering GCD

namespace DLN
open SLN

lemma normalUp_norm (f : ℝ → ℝ) (s : ℝ) : ‖normalUp f s‖ = 1 := by
  have hpos : 0 < arcDen f s := Real.sqrt_pos.mpr (by positivity)
  have hpt : ‖pt (deriv f s) (-1)‖ = arcDen f s := by
    rw [EuclideanSpace.norm_eq, Fin.sum_univ_two]
    simp [pt, arcDen]
    ring_nf
  rw [normalUp, norm_neg, normal, norm_smul, hpt, Real.norm_eq_abs, abs_inv, abs_of_pos hpos,
    inv_mul_cancel₀ hpos.ne']

section
variable {f : ℝ → ℝ} {α : ℝ} {φ : ℝ → ℂ} (hφ : IsBC1AlphaGam f α φ)
include hφ

lemma deriv_eq (s : ℝ) : deriv φ s = ((1 + deriv f s ^ 2 : ℝ) : ℂ) * surfGrad f φ s 0 := by
  have h : ((1 + deriv f s ^ 2 : ℝ) : ℂ) ≠ 0 := by exact_mod_cast (by positivity : (0:ℝ) < 1 + deriv f s ^ 2).ne'
  have h' : (1 + ((deriv f s : ℝ) : ℂ) ^ 2) ≠ 0 := by exact_mod_cast h
  simp [surfGrad]
  field_simp [h']

end

end DLN

open MeasureTheory Set Metric RoughSurfaceScattering GCD

namespace DLN
open SLN

end DLN

open MeasureTheory Set Metric RoughSurfaceScattering GCD

namespace DLN
open SLN

end DLN

open MeasureTheory Set Metric RoughSurfaceScattering GCD

namespace DLN
open SLN

end DLN

open MeasureTheory Set Metric RoughSurfaceScattering GCD

namespace DLN
open SLN

end DLN

open MeasureTheory Set Metric Filter Topology RoughSurfaceScattering GCD

namespace BB
open SLN DLN

lemma refl_cont (a : ℝ) : Continuous (refl a) := (contDiff_refl a).continuous

lemma Gimp_ev (k : ℝ) (hk : 0 < k) (a : ℝ) (x y : R2) (hxy : x ≠ y) (hw : 0 < (x - refl a y) 1) :
    ∀ᶠ p in 𝓝 (x, y), Gimp k a 1 p.1 p.2 = PhiZ k (p.1 - p.2) + QQ k (p.1 - refl a p.2) := by
  have o1 : IsOpen {p : R2 × R2 | p.1 ≠ p.2} := isOpen_ne_fun continuous_fst continuous_snd
  have o2 : IsOpen {p : R2 × R2 | 0 < (p.1 - refl a p.2) 1} :=
    isOpen_lt continuous_const ((continuous_apply 1).comp ((PiLp.continuous_ofLp 2 _).comp
      (continuous_fst.sub ((refl_cont a).comp continuous_snd))))
  filter_upwards [o1.mem_nhds hxy, o2.mem_nhds hw] with p h1 h2
  have h3 : p.1 ≠ refl a p.2 := fun h => by
    have h2' : 0 < (p.1 - refl a p.2) 1 := h2
    rw [h, sub_self] at h2'; simp at h2'
  simp only [Gimp, QQ]
  rw [Phi_eq_PhiZ k hk _ _ h1, Phi_eq_PhiZ k hk _ _ h3]; ring

lemma QQ_cd (k : ℝ) (hk : 0 < k) (w : R2) (hw : 0 < w 1) : ContDiffAt ℝ 2 (QQ k) w :=
  (contDiffAt_PhiZ k w (fun h => by rw [h] at hw; simp at hw)).add (contDiffAt_Pimp k hk w hw)

lemma Gimp_contAt (k : ℝ) (hk : 0 < k) (a : ℝ) (x y : R2) (hxy : x ≠ y) (hw : 0 < (x - refl a y) 1) :
    ContinuousAt (fun p : R2 × R2 => Gimp k a 1 p.1 p.2) (x, y) := by
  refine ContinuousAt.congr ?_ (Filter.EventuallyEq.symm (Gimp_ev k hk a x y hxy hw))
  have c1 : ContinuousAt (fun p : R2 × R2 => PhiZ k (p.1 - p.2)) (x, y) :=
    ContinuousAt.comp (g := PhiZ k) (f := fun p : R2 × R2 => p.1 - p.2)
      (contDiffAt_PhiZ k (x - y) (sub_ne_zero.2 hxy)).continuousAt
      (continuous_fst.sub continuous_snd).continuousAt
  have c2 : ContinuousAt (fun p : R2 × R2 => QQ k (p.1 - refl a p.2)) (x, y) :=
    ContinuousAt.comp (g := QQ k) (f := fun p : R2 × R2 => p.1 - refl a p.2)
      (QQ_cd k hk _ hw).continuousAt
      (continuous_fst.sub ((refl_cont a).comp continuous_snd)).continuousAt
  exact c1.add c2

end BB

open MeasureTheory Set Metric Filter Topology RoughSurfaceScattering GCD

namespace BB
open SLN DLN

lemma aesm_of_contAt_ne (F : ℝ → ℂ) (c : ℝ) (h : ∀ t, t ≠ c → ContinuousAt F t) :
    AEStronglyMeasurable F volume := by
  have h1 : ContinuousOn F {c}ᶜ := fun t ht => (h t ht).continuousWithinAt
  have h2 := h1.aestronglyMeasurable (μ := volume) (measurableSet_singleton c).compl
  rwa [restrict_compl_singleton] at h2

lemma finf_le (f : ℝ → ℝ) (Bf : ℝ) (hBf : ∀ t, |f t| ≤ Bf) (t : ℝ) : finf f ≤ f t :=
  ciInf_le ⟨-Bf, by rintro _ ⟨s, rfl⟩; linarith [(abs_le.1 (hBf s)).1]⟩ t

end BB

open MeasureTheory Set Metric Filter Topology RoughSurfaceScattering GCD

namespace BB
open SLN DLN

lemma ae_ne0 : ∀ᵐ u : ℝ, u ≠ 0 := ae_iff.2 (by simp)

lemma gpt_cont (f : ℝ → ℝ) (hf : Continuous f) : Continuous (gpt f) := by unfold gpt pt; fun_prop

lemma refl_gpt1 (f : ℝ → ℝ) (a : ℝ) (x : R2) (t : ℝ) :
    (x - refl a (gpt f t)) 1 = x 1 + f t - 2 * a := by rw [refl_gpt]; simp [pt]; ring

lemma gpt_ne (f : ℝ → ℝ) (x : R2) (t : ℝ) (ht : t ≠ x 0) : x ≠ gpt f t := fun h => by
  apply ht; rw [h, gpt0]

end BB

open MeasureTheory Set Metric Filter Topology RoughSurfaceScattering GCD

namespace BB
open SLN DLN

/-- Laplace double-layer (angle) kernel `d·N(t)/|d|²`. -/
noncomputable def kA (f : ℝ → ℝ) (p q t : ℝ) : ℝ := (-(p - t) * deriv f t + (q - f t)) / gg f p q t

/-- Flat comparison kernel at the vertical foot `p`. -/
noncomputable def fl (f : ℝ → ℝ) (p q t : ℝ) : ℝ :=
  (q - f p) / ((t - p) ^ 2 + ((q - f p) - deriv f p * (t - p)) ^ 2)

lemma lip_of_deriv (f : ℝ → ℝ) (hfd : Differentiable ℝ f) (B : ℝ) (hB : ∀ t, |deriv f t| ≤ B)
    (s t : ℝ) : |f s - f t| ≤ B * |s - t| := by
  have := (convex_univ : Convex ℝ (univ : Set ℝ)).norm_image_sub_le_of_norm_deriv_le
    (f := f) (fun x _ => hfd x) (fun x _ => by rw [Real.norm_eq_abs]; exact hB x)
    (mem_univ t) (mem_univ s)
  simpa [Real.norm_eq_abs] using this

lemma low_bd (u e D B : ℝ) (hD : |D| ≤ B * |u|) :
    u ^ 2 + e ^ 2 ≤ (2 + 2 * B ^ 2) * (u ^ 2 + (e - D) ^ 2) := by
  have h1 : D ^ 2 ≤ B ^ 2 * u ^ 2 := by
    have := mul_self_le_mul_self (abs_nonneg _) hD
    rw [← sq, ← sq, mul_pow, sq_abs, sq_abs] at this; exact this
  have h2 : e ^ 2 ≤ 2 * (e - D) ^ 2 + 2 * D ^ 2 := by nlinarith [sq_nonneg (e - 2 * D)]
  nlinarith [mul_nonneg (sq_nonneg B) (sq_nonneg (e - D)), sq_nonneg u, mul_nonneg (sq_nonneg B) (sq_nonneg u)]

lemma E_alg (u e Δ m d B Lf : ℝ) (he : e ≠ 0) (hB0 : 0 ≤ B) (hLf : 0 ≤ Lf) (hD : |Δ| ≤ B * |u|)
    (hm : |m| ≤ B) (h1 : |u * d - Δ| ≤ Lf * u ^ 2) (h2 : |Δ - m * u| ≤ Lf * u ^ 2) :
    |(e + (u * d - Δ)) / (u ^ 2 + (e - Δ) ^ 2) - e / (u ^ 2 + (e - m * u) ^ 2)| ≤
      Lf + (2 + 2 * B ^ 2) ^ 2 * Lf * (2 + 2 * B) := by
  set c := 2 + 2 * B ^ 2
  have hc : 0 < c := by positivity
  set P := u ^ 2 + e ^ 2
  have hP : 0 < P := by have := sq_pos_of_ne_zero he; positivity
  set g := u ^ 2 + (e - Δ) ^ 2 with hgdef
  have hml : |m * u| ≤ B * |u| := by rw [abs_mul]; exact mul_le_mul_of_nonneg_right hm (abs_nonneg _)
  have hgP : P ≤ c * g := low_bd u e Δ B hD
  set Df := u ^ 2 + (e - m * u) ^ 2 with hDdef
  have hDP : P ≤ c * Df := low_bd u e (m * u) B hml
  have hg0 : 0 < g := by nlinarith
  have hD0 : 0 < Df := by nlinarith
  have hug : u ^ 2 ≤ g := by nlinarith [sq_nonneg (e - Δ)]
  have eq : (e + (u * d - Δ)) / g - e / Df =
      (u * d - Δ) / g + e * ((Δ - m * u) * (2 * e - m * u - Δ)) / (g * Df) := by
    rw [div_add_div _ _ hg0.ne' (mul_pos hg0 hD0).ne', div_sub_div _ _ hg0.ne' hD0.ne',
      div_eq_div_iff (mul_pos hg0 hD0).ne' (mul_pos hg0 (mul_pos hg0 hD0)).ne', hgdef, hDdef]
    ring
  rw [eq]
  refine le_trans (abs_add_le _ _) (add_le_add ?_ ?_)
  · rw [abs_div, abs_of_pos hg0, div_le_iff₀ hg0]
    exact le_trans h1 (mul_le_mul_of_nonneg_left hug hLf)
  · rw [abs_div, abs_of_pos (mul_pos hg0 hD0), div_le_iff₀ (mul_pos hg0 hD0)]
    have hPP : P ^ 2 ≤ c ^ 2 * (g * Df) := by
      have := mul_le_mul hgP hDP hP.le (by positivity)
      calc P ^ 2 = P * P := sq _
        _ ≤ _ := this
        _ = _ := by ring
    have h3 : |2 * e - m * u - Δ| ≤ 2 * |e| + 2 * B * |u| := by
      have h4 := abs_sub (2 * e - m * u) Δ
      have h5 := abs_sub (2 * e) (m * u)
      rw [abs_mul, abs_two] at h5
      linarith
    have hea : |e| * |u| ≤ P := by
      have := two_mul_le_add_sq |e| |u|; rw [sq_abs, sq_abs] at this
      have := mul_nonneg (abs_nonneg e) (abs_nonneg u)
      simp only [P]; linarith
    have hu2 : u ^ 2 ≤ P := by simp only [P]; linarith [sq_nonneg e]
    have h5 : e ^ 2 * u ^ 2 ≤ P ^ 2 := by
      have : P ^ 2 - e ^ 2 * u ^ 2 = (u ^ 2) ^ 2 + e ^ 2 * u ^ 2 + (e ^ 2) ^ 2 := by simp only [P]; ring
      have : 0 ≤ (u ^ 2) ^ 2 + e ^ 2 * u ^ 2 + (e ^ 2) ^ 2 := by positivity
      linarith
    have h6 : |e| * |u| * u ^ 2 ≤ P ^ 2 := by
      rw [sq P]; exact mul_le_mul hea hu2 (sq_nonneg _) hP.le
    have e1 : |e| * u ^ 2 * (2 * |e| + 2 * B * |u|) =
        2 * (e ^ 2 * u ^ 2) + 2 * B * (|e| * |u| * u ^ 2) := by
      have : |e| * |e| = e ^ 2 := by rw [← sq, sq_abs]
      linear_combination 2 * u ^ 2 * this
    have h4 : |e| * u ^ 2 * (2 * |e| + 2 * B * |u|) ≤ (2 + 2 * B) * P ^ 2 := by
      rw [e1]; nlinarith [mul_le_mul_of_nonneg_left h6 hB0]
    calc |e * ((Δ - m * u) * (2 * e - m * u - Δ))| = |e| * (|Δ - m * u| * |2 * e - m * u - Δ|) := by
          rw [abs_mul, abs_mul]
      _ ≤ |e| * ((Lf * u ^ 2) * (2 * |e| + 2 * B * |u|)) :=
          mul_le_mul_of_nonneg_left (mul_le_mul h2 h3 (abs_nonneg _) (by positivity)) (abs_nonneg _)
      _ = Lf * (|e| * u ^ 2 * (2 * |e| + 2 * B * |u|)) := by ring
      _ ≤ Lf * ((2 + 2 * B) * P ^ 2) := mul_le_mul_of_nonneg_left h4 hLf
      _ ≤ Lf * ((2 + 2 * B) * (c ^ 2 * (g * Df))) :=
          mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left hPP (by positivity)) hLf
      _ = _ := by ring

lemma mul_alg (u e Δ d B Lf : ℝ) (hne : e ≠ 0 ∨ u ≠ 0) (hLf : 0 ≤ Lf) (hD : |Δ| ≤ B * |u|)
    (h1 : |u * d - Δ| ≤ Lf * u ^ 2) :
    |u| * |(e + (u * d - Δ)) / (u ^ 2 + (e - Δ) ^ 2)| ≤ (2 + 2 * B ^ 2) + Lf * |u| := by
  have hgP := low_bd u e Δ B hD
  set g := u ^ 2 + (e - Δ) ^ 2
  have hP : 0 < u ^ 2 + e ^ 2 := by
    rcases hne with h | h
    · have := sq_pos_of_ne_zero h; positivity
    · have := sq_pos_of_ne_zero h; positivity
  have hg0 : 0 < g := by
    have : 0 < (2 + 2 * B ^ 2) * g := lt_of_lt_of_le hP hgP
    exact pos_of_mul_pos_right this (by positivity)
  have hug : u ^ 2 ≤ g := by nlinarith [sq_nonneg (e - Δ)]
  rw [abs_div, abs_of_pos hg0, ← mul_div_assoc, div_le_iff₀ hg0]
  have hea : |u| * |e| ≤ u ^ 2 + e ^ 2 := by
    have := two_mul_le_add_sq |u| |e|; rw [sq_abs, sq_abs] at this
    nlinarith [abs_nonneg u, abs_nonneg e]
  have h2 : |e + (u * d - Δ)| ≤ |e| + Lf * u ^ 2 := le_trans (abs_add_le _ _) (by linarith)
  have h3 : Lf * |u| * u ^ 2 ≤ Lf * |u| * g := mul_le_mul_of_nonneg_left hug (by positivity)
  calc |u| * |e + (u * d - Δ)| ≤ |u| * (|e| + Lf * u ^ 2) :=
        mul_le_mul_of_nonneg_left h2 (abs_nonneg _)
    _ = |u| * |e| + Lf * |u| * u ^ 2 := by ring
    _ ≤ (2 + 2 * B ^ 2) * g + Lf * |u| * g := by linarith
    _ = _ := by ring

section
variable (f : ℝ → ℝ) (hfd : Differentiable ℝ f) (B Lf : ℝ) (hB : ∀ t, |deriv f t| ≤ B)
  (hL : ∀ s t, |deriv f s - deriv f t| ≤ Lf * |s - t|)

include hfd hL in
lemma tay_p (p t : ℝ) : |(f t - f p) - deriv f p * (t - p)| ≤ Lf * (t - p) ^ 2 := by
  have := taylor1 f hfd Lf hL t p
  rw [show (t - p) ^ 2 = (p - t) ^ 2 by ring, ← abs_neg]
  convert this using 2; ring

include hfd hL in
lemma tay_t (p t : ℝ) : |(t - p) * deriv f t - (f t - f p)| ≤ Lf * (t - p) ^ 2 := by
  have := taylor1 f hfd Lf hL p t
  rw [← abs_neg]; convert this using 2; ring

lemma kA_eq (p q t : ℝ) : kA f p q t =
    ((q - f p) + ((t - p) * deriv f t - (f t - f p))) / ((t - p) ^ 2 + ((q - f p) - (f t - f p)) ^ 2) := by
  unfold kA gg; congr 1 <;> ring

include hfd hB hL in
lemma E_bound (p q t : ℝ) (he : q - f p ≠ 0) :
    |kA f p q t - fl f p q t| ≤ Lf + (2 + 2 * B ^ 2) ^ 2 * Lf * (2 + 2 * B) := by
  rw [kA_eq, fl]
  exact E_alg (t - p) (q - f p) (f t - f p) (deriv f p) (deriv f t) B Lf he
    (le_trans (abs_nonneg _) (hB 0)) (Lf_nonneg hL) (lip_of_deriv f hfd B hB t p) (hB p)
    (tay_t f hfd Lf hL p t) (tay_p f hfd Lf hL p t)

include hfd hB hL in
lemma kA_mul (p q t : ℝ) (hne : q - f p ≠ 0 ∨ t - p ≠ 0) :
    |t - p| * |kA f p q t| ≤ (2 + 2 * B ^ 2) + Lf * |t - p| := by
  rw [kA_eq]
  exact mul_alg _ _ _ _ B Lf hne (Lf_nonneg hL) (lip_of_deriv f hfd B hB t p) (tay_t f hfd Lf hL p t)

include hfd hL in
/-- On `Γ` the angle kernel is bounded. -/
lemma kA_on (p t : ℝ) : |kA f p (f p) t| ≤ Lf := by
  have hLf : 0 ≤ Lf := Lf_nonneg hL
  rcases eq_or_ne t p with h | h
  · subst h; simp [kA, gg, hLf]
  have hu : 0 < (t - p) ^ 2 := by have := sub_ne_zero.2 h; positivity
  have hg : (t - p) ^ 2 ≤ gg f p (f p) t := by unfold gg; nlinarith [sq_nonneg (f p - f t)]
  have hg0 : 0 < gg f p (f p) t := lt_of_lt_of_le hu hg
  rw [kA, abs_div, abs_of_pos hg0, div_le_iff₀ hg0]
  have := tay_t f hfd Lf hL p t
  rw [show -(p - t) * deriv f t + (f p - f t) = (t - p) * deriv f t - (f t - f p) by ring]
  exact le_trans this (mul_le_mul_of_nonneg_left hg hLf)

end

end BB

open MeasureTheory Set Metric Filter Topology RoughSurfaceScattering GCD

namespace BB
open SLN DLN

lemma fl_alg (u e m : ℝ) (he : e ≠ 0) :
    (1 / (1 + ((((1 + m ^ 2) * u - e * m) / e)) ^ 2)) * ((1 + m ^ 2) / e) =
      e / (u ^ 2 + (e - m * u) ^ 2) := by
  have hD : 0 < u ^ 2 + (e - m * u) ^ 2 := by
    have := sq_pos_of_ne_zero he
    by_cases hu : u = 0
    · subst hu; simpa using this
    · have := sq_pos_of_ne_zero hu; positivity
  have key : e ^ 2 + ((1 + m ^ 2) * u - e * m) ^ 2 = (1 + m ^ 2) * (u ^ 2 + (e - m * u) ^ 2) := by ring
  have hA : (0:ℝ) < 1 + m ^ 2 := by positivity
  have hy : 1 + (((1 + m ^ 2) * u - e * m) / e) ^ 2 =
      ((1 + m ^ 2) * (u ^ 2 + (e - m * u) ^ 2)) / e ^ 2 := by
    rw [← key]; field_simp
  rw [hy]; field_simp

lemma fl_int (f : ℝ → ℝ) (p q a b : ℝ) (he : q - f p ≠ 0) :
    ∫ t in a..b, fl f p q t =
      Real.arctan (((1 + deriv f p ^ 2) * (b - p) - (q - f p) * deriv f p) / (q - f p)) -
      Real.arctan (((1 + deriv f p ^ 2) * (a - p) - (q - f p) * deriv f p) / (q - f p)) := by
  set e := q - f p
  set m := deriv f p
  have hder : ∀ t, HasDerivAt (fun t => Real.arctan (((1 + m ^ 2) * (t - p) - e * m) / e))
      (fl f p q t) t := fun t => by
    have h1 : HasDerivAt (fun t => ((1 + m ^ 2) * (t - p) - e * m) / e) ((1 + m ^ 2) / e) t := by
      have := (((hasDerivAt_id t).sub_const p).const_mul (1 + m ^ 2)).sub_const (e * m)
      have := this.div_const e
      simpa using this
    have h2 := (Real.hasDerivAt_arctan _).comp t h1
    have e2 : fl f p q t = 1 / (1 + (((1 + m ^ 2) * (t - p) - e * m) / e) ^ 2) * ((1 + m ^ 2) / e) := by
      rw [fl_alg (t - p) e m he]; rfl
    rw [e2]; exact h2
  have hc : Continuous (fl f p q) := by
    have hD : Continuous fun t : ℝ => (t - p) ^ 2 + (e - m * (t - p)) ^ 2 := by fun_prop
    refine (continuous_const.div hD fun t => ?_ : Continuous fun t => e / ((t - p) ^ 2 + (e - m * (t - p)) ^ 2))
    have := sq_pos_of_ne_zero he
    by_cases hu : t - p = 0
    · rw [hu]; simp only [mul_zero, sub_zero]; positivity
    · have := sq_pos_of_ne_zero hu; positivity
  rw [intervalIntegral.integral_eq_sub_of_hasDerivAt (fun t _ => hder t) (hc.intervalIntegrable _ _)]

lemma e_tendsto_neg (f : ℝ → ℝ) (hf : Continuous f) (s : ℝ) :
    Tendsto (fun x : R2 => x 1 - f (x 0)) (𝓝[Dminus f] (gpt f s)) (𝓝[<] 0) := by
  refine tendsto_nhdsWithin_iff.2 ⟨?_, ?_⟩
  · have hc : Continuous fun x : R2 => x 1 - f (x 0) := by
      have h0 : Continuous fun x : R2 => x 0 := (continuous_apply 0).comp (PiLp.continuous_ofLp 2 _)
      have h1 : Continuous fun x : R2 => x 1 := (continuous_apply 1).comp (PiLp.continuous_ofLp 2 _)
      exact h1.sub (hf.comp h0)
    have := (hc.tendsto (gpt f s)).mono_left (nhdsWithin_le_nhds (s := Dminus f))
    rwa [gpt0, gpt1, sub_self] at this
  · filter_upwards [self_mem_nhdsWithin] with x hx
    show x 1 - f (x 0) < 0; have : x 1 < f (x 0) := hx; linarith

end BB

open MeasureTheory Set Metric Filter Topology RoughSurfaceScattering GCD

namespace BB
open SLN DLN

lemma c0 : Continuous fun x : R2 => x 0 := (continuous_apply 0).comp (PiLp.continuous_ofLp 2 _)
lemma c1 : Continuous fun x : R2 => x 1 := (continuous_apply 1).comp (PiLp.continuous_ofLp 2 _)

/-- numerator of the arctan argument -/
lemma num_tendsto (f : ℝ → ℝ) (hf : Continuous f) (hfc : Continuous (deriv f)) (s b : ℝ)
    (l : Filter R2) (hl : l ≤ 𝓝 (gpt f s)) :
    Tendsto (fun x : R2 => (1 + deriv f (x 0) ^ 2) * (b - x 0) - (x 1 - f (x 0)) * deriv f (x 0)) l
      (𝓝 ((1 + deriv f s ^ 2) * (b - s))) := by
  have hc : Continuous fun x : R2 => (1 + deriv f (x 0) ^ 2) * (b - x 0) - (x 1 - f (x 0)) * deriv f (x 0) := by
    have h0 := c0; have h1 := c1
    exact ((continuous_const.add ((hfc.comp h0).pow 2)).mul (continuous_const.sub h0)).sub
      ((h1.sub (hf.comp h0)).mul (hfc.comp h0))
  have := (hc.tendsto (gpt f s)).mono_left hl
  simpa [gpt0, gpt1] using this

lemma fl_lim (f : ℝ → ℝ) (hf : Continuous f) (hfc : Continuous (deriv f)) (s T : ℝ) (hT : |s| < T)
    (l : Filter R2) (hl : l ≤ 𝓝 (gpt f s)) (σ : ℝ)
    (he : Tendsto (fun x : R2 => x 1 - f (x 0)) l (if σ = 1 then 𝓝[>] 0 else 𝓝[<] 0))
    (hσ : σ = 1 ∨ σ = -1) :
    Tendsto (fun x : R2 => ∫ t in (-T)..T, fl f (x 0) (x 1) t) l (𝓝 (σ * Real.pi)) := by
  have hev : ∀ᶠ x in l, x 1 - f (x 0) ≠ 0 := by
    rcases hσ with h | h
    · rw [if_pos h] at he
      exact (he.eventually self_mem_nhdsWithin).mono fun x hx => (ne_of_gt hx)
    · rw [if_neg (by rw [h]; norm_num)] at he
      exact (he.eventually self_mem_nhdsWithin).mono fun x hx => (ne_of_lt hx)
  have hA : 0 < 1 + deriv f s ^ 2 := by positivity
  have hs1 : 0 < T - s := by linarith [le_abs_self s]
  have hs2 : -T - s < 0 := by linarith [neg_abs_le s]
  have hU := num_tendsto f hf hfc s T l hl
  have hL := num_tendsto f hf hfc s (-T) l hl
  have key : ∀ᶠ x in l, ∫ t in (-T)..T, fl f (x 0) (x 1) t =
      Real.arctan (((1 + deriv f (x 0) ^ 2) * (T - x 0) - (x 1 - f (x 0)) * deriv f (x 0)) *
        (x 1 - f (x 0))⁻¹) -
      Real.arctan (((1 + deriv f (x 0) ^ 2) * (-T - x 0) - (x 1 - f (x 0)) * deriv f (x 0)) *
        (x 1 - f (x 0))⁻¹) := by
    filter_upwards [hev] with x hx
    rw [fl_int f (x 0) (x 1) (-T) T hx, div_eq_mul_inv, div_eq_mul_inv]
  refine Tendsto.congr' (EventuallyEq.symm key) ?_
  have atop := tendsto_nhds_of_tendsto_nhdsWithin Real.tendsto_arctan_atTop
  have abot := tendsto_nhds_of_tendsto_nhdsWithin Real.tendsto_arctan_atBot
  rcases hσ with h | h
  · rw [if_pos h] at he
    have hi := tendsto_inv_nhdsGT_zero.comp he
    have h1 := atop.comp ((hU.pos_mul_atTop (mul_pos hA hs1) hi))
    have h2 := abot.comp ((hL.neg_mul_atTop (mul_neg_of_pos_of_neg hA hs2) hi))
    have := h1.sub h2
    rw [h, one_mul, show Real.pi = Real.pi / 2 - -(Real.pi / 2) by ring]
    exact this
  · rw [if_neg (by rw [h]; norm_num)] at he
    have hi := tendsto_inv_nhdsLT_zero.comp he
    have h1 := abot.comp ((hU.pos_mul_atBot (mul_pos hA hs1) hi))
    have h2 := atop.comp ((hL.neg_mul_atBot (mul_neg_of_pos_of_neg hA hs2) hi))
    have := h1.sub h2
    rw [h, show -1 * Real.pi = -(Real.pi / 2) - Real.pi / 2 by ring]
    exact this

end BB

open MeasureTheory Set Metric Filter Topology RoughSurfaceScattering GCD

namespace BB
open SLN DLN

lemma gg_pos_of_e (f : ℝ → ℝ) (p q t : ℝ) (he : q - f p ≠ 0) : 0 < gg f p q t := by
  unfold gg
  by_cases h : p - t = 0
  · have : t = p := by linarith
    subst this; have := sq_pos_of_ne_zero he; simpa using this
  · have := sq_pos_of_ne_zero h; positivity

lemma gg_pos_on (f : ℝ → ℝ) (s t : ℝ) (h : t ≠ s) : 0 < gg f s (f s) t := by
  unfold gg; have := sq_pos_of_ne_zero (sub_ne_zero.2 (Ne.symm h)); positivity

lemma kA_cont (f : ℝ → ℝ) (hf : Continuous f) (hfc : Continuous (deriv f)) (p q : ℝ)
    (hg : ∀ t, 0 < gg f p q t) : Continuous (kA f p q) := by
  unfold kA
  exact (by fun_prop : Continuous fun t => -(p - t) * deriv f t + (q - f t)).div
    (gg_cont f p q hf) fun t => (hg t).ne'

lemma kA_contAt (f : ℝ → ℝ) (hf : Continuous f) (s t : ℝ) (ht : t ≠ s) :
    ContinuousAt (fun x : R2 => kA f (x 0) (x 1) t) (gpt f s) := by
  have h0 := c0; have h1 := c1
  unfold kA gg
  refine ContinuousAt.div (by fun_prop) (by fun_prop) ?_
  have := gg_pos_on f s t ht; unfold gg at this; rw [gpt0, gpt1]; exact this.ne'

lemma fl_contAt (f : ℝ → ℝ) (hf : Continuous f) (hfc : Continuous (deriv f)) (s t : ℝ) (ht : t ≠ s) :
    ContinuousAt (fun x : R2 => fl f (x 0) (x 1) t) (gpt f s) := by
  have h0 := c0; have h1 := c1
  unfold fl
  refine ContinuousAt.div (by fun_prop) (by fun_prop) ?_
  rw [gpt0, gpt1, sub_self]
  have := sq_pos_of_ne_zero (sub_ne_zero.2 ht); positivity

lemma fl_on (f : ℝ → ℝ) (s t : ℝ) : fl f s (f s) t = 0 := by simp [fl]

lemma kA_on_ii (f : ℝ → ℝ) (hfd : Differentiable ℝ f) (Lf : ℝ)
    (hL : ∀ s t, |deriv f s - deriv f t| ≤ Lf * |s - t|) (hfc : Continuous (deriv f))
    (φ : ℝ → ℂ) (hφc : Continuous φ) (s a b : ℝ) :
    IntervalIntegrable (fun t => φ t * ((kA f s (f s) t : ℝ) : ℂ)) volume a b := by
  have hf0 := hfd.continuous
  obtain ⟨M, hM⟩ := (isCompact_uIcc (a := a) (b := b)).exists_bound_of_continuousOn hφc.continuousOn
  have hm : AEStronglyMeasurable (fun t => φ t * ((kA f s (f s) t : ℝ) : ℂ)) volume := by
    refine aesm_of_contAt_ne _ s fun t ht => hφc.continuousAt.mul ?_
    refine Complex.continuous_ofReal.continuousAt.comp ?_
    unfold kA
    exact ContinuousAt.div (by fun_prop) (gg_cont f s (f s) hf0).continuousAt
      (gg_pos_on f s t ht).ne'
  refine (intervalIntegrable_iff).2 ?_
  refine Measure.integrableOn_of_bounded (M := M * Lf) ?_ hm ?_
  · rw [uIoc]; exact measure_Ioc_lt_top.ne
  · refine (ae_restrict_iff' measurableSet_uIoc).2 (Eventually.of_forall fun t ht => ?_)
    rw [norm_mul, Complex.norm_real, Real.norm_eq_abs]
    exact mul_le_mul (hM t (uIoc_subset_uIcc ht)) (kA_on f hfd Lf hL s t) (abs_nonneg _)
      (le_trans (norm_nonneg _) (hM t (uIoc_subset_uIcc ht)))

end BB

open MeasureTheory Set Metric Filter Topology RoughSurfaceScattering GCD

namespace BB
open SLN DLN

lemma fl_cont (f : ℝ → ℝ) (p q : ℝ) (he : q - f p ≠ 0) : Continuous (fl f p q) := by
  have hD : Continuous fun t : ℝ => (t - p) ^ 2 + ((q - f p) - deriv f p * (t - p)) ^ 2 := by fun_prop
  refine (continuous_const.div hD fun t => ?_ :
    Continuous fun t => (q - f p) / ((t - p) ^ 2 + ((q - f p) - deriv f p * (t - p)) ^ 2))
  have := sq_pos_of_ne_zero he
  by_cases hu : t - p = 0
  · rw [hu]; simp only [mul_zero, sub_zero]; positivity
  · have := sq_pos_of_ne_zero hu; positivity

lemma ev_ne (f : ℝ → ℝ) (l : Filter R2) (σ : ℝ) (hσ : σ = 1 ∨ σ = -1)
    (he : Tendsto (fun x : R2 => x 1 - f (x 0)) l (if σ = 1 then 𝓝[>] 0 else 𝓝[<] 0)) :
    ∀ᶠ x in l, x 1 - f (x 0) ≠ 0 := by
  rcases hσ with h | h
  · rw [if_pos h] at he
    exact (he.eventually self_mem_nhdsWithin).mono fun x hx => (ne_of_gt hx)
  · rw [if_neg (by rw [h]; norm_num)] at he
    exact (he.eventually self_mem_nhdsWithin).mono fun x hx => (ne_of_lt hx)

set_option maxHeartbeats 1000000 in
theorem AW_lim (f : ℝ → ℝ) (hfd : Differentiable ℝ f) (hfc : Continuous (deriv f)) (B Lf : ℝ)
    (hB : ∀ t, |deriv f t| ≤ B) (hL : ∀ s t, |deriv f s - deriv f t| ≤ Lf * |s - t|)
    (φ : ℝ → ℂ) (hφc : Continuous φ) (Lφ : ℝ) (hLφ : 0 ≤ Lφ)
    (hφL : ∀ s t, ‖φ s - φ t‖ ≤ Lφ * |s - t|) (s T : ℝ) (hT : |s| + 1 < T)
    (l : Filter R2) [l.IsCountablyGenerated] (hl : l ≤ 𝓝 (gpt f s)) (σ : ℝ) (hσ : σ = 1 ∨ σ = -1)
    (he : Tendsto (fun x : R2 => x 1 - f (x 0)) l (if σ = 1 then 𝓝[>] 0 else 𝓝[<] 0)) :
    Tendsto (fun x : R2 => ∫ t in (-T)..T, φ t * ((kA f (x 0) (x 1) t : ℝ) : ℂ)) l
      (𝓝 ((∫ t in (-T)..T, φ t * ((kA f s (f s) t : ℝ) : ℂ)) + ((σ * Real.pi : ℝ) : ℂ) * φ s)) := by
  have hf := hfd.continuous
  have hB0 : 0 ≤ B := le_trans (abs_nonneg _) (hB 0)
  have hLf : 0 ≤ Lf := Lf_nonneg hL
  have hev := ev_ne f l σ hσ he
  have hnear : ∀ᶠ x in l, |x 0 - s| < 1 := by
    have := ((c0.tendsto (gpt f s)).mono_left hl).eventually (Metric.ball_mem_nhds (gpt f s 0) one_pos)
    filter_upwards [this] with x hx
    rw [Real.dist_eq, gpt0] at hx; exact hx
  have hx0 : Tendsto (fun x : R2 => x 0) l (𝓝 s) := by
    have := (c0.tendsto (gpt f s)).mono_left hl; rwa [gpt0] at this
  -- pieces
  set P1 : R2 → ℂ := fun x => ∫ t in (-T)..T, (φ t - φ (x 0)) * ((kA f (x 0) (x 1) t : ℝ) : ℂ)
  set P2 : R2 → ℂ := fun x => ∫ t in (-T)..T, ((kA f (x 0) (x 1) t - fl f (x 0) (x 1) t : ℝ) : ℂ)
  set P3 : R2 → ℂ := fun x => ((∫ t in (-T)..T, fl f (x 0) (x 1) t : ℝ) : ℂ)
  have hdec : ∀ᶠ x in l, ∫ t in (-T)..T, φ t * ((kA f (x 0) (x 1) t : ℝ) : ℂ) =
      P1 x + φ (x 0) * (P2 x + P3 x) := by
    filter_upwards [hev] with x hx
    have hkc := kA_cont f hf hfc (x 0) (x 1) fun t => gg_pos_of_e f _ _ t hx
    have hfl := fl_cont f (x 0) (x 1) hx
    have ck : Continuous fun t => ((kA f (x 0) (x 1) t : ℝ) : ℂ) := Complex.continuous_ofReal.comp hkc
    have cf : Continuous fun t => ((fl f (x 0) (x 1) t : ℝ) : ℂ) := Complex.continuous_ofReal.comp hfl
    have i1 : IntervalIntegrable (fun t => (φ t - φ (x 0)) * ((kA f (x 0) (x 1) t : ℝ) : ℂ)) volume (-T) T :=
      ((hφc.sub continuous_const).mul ck).intervalIntegrable _ _
    have i2 : IntervalIntegrable (fun t => ((kA f (x 0) (x 1) t - fl f (x 0) (x 1) t : ℝ) : ℂ))
        volume (-T) T := (Complex.continuous_ofReal.comp (hkc.sub hfl)).intervalIntegrable _ _
    have i3 : IntervalIntegrable (fun t => ((fl f (x 0) (x 1) t : ℝ) : ℂ)) volume (-T) T :=
      cf.intervalIntegrable _ _
    simp only [P1, P2, P3]
    rw [← intervalIntegral.integral_ofReal, ← intervalIntegral.integral_add i2 i3,
      ← intervalIntegral.integral_const_mul, ← intervalIntegral.integral_add i1
        ((i2.add i3).const_mul _)]
    congr 1; ext t; push_cast; ring
  -- limits
  have L1 : Tendsto P1 l (𝓝 (∫ t in (-T)..T, (φ t - φ s) * ((kA f s (f s) t : ℝ) : ℂ))) := by
    refine intervalIntegral.tendsto_integral_filter_of_dominated_convergence
      (fun _ => Lφ * ((2 + 2 * B ^ 2) + Lf * (2 * T + 1))) ?_ ?_ intervalIntegrable_const ?_
    · filter_upwards [hev] with x hx
      have hkc := kA_cont f hf hfc (x 0) (x 1) fun t => gg_pos_of_e f _ _ t hx
      exact (((hφc.sub continuous_const).mul (Complex.continuous_ofReal.comp hkc)).aestronglyMeasurable)
    · filter_upwards [hev, hnear] with x hx hxn
      refine Eventually.of_forall fun t ht => ?_
      have htT : |t| ≤ T := by
        rw [uIoc_of_le (by linarith [abs_nonneg s])] at ht; exact abs_le.2 ⟨ht.1.le, ht.2⟩
      rw [norm_mul, Complex.norm_real, Real.norm_eq_abs]
      have h1 := hφL t (x 0)
      have h2 := kA_mul f hfd B Lf hB hL (x 0) (x 1) t (Or.inl hx)
      have h3 : |t - x 0| ≤ 2 * T + 1 := by
        have := abs_sub t (x 0); have := abs_sub_abs_le_abs_sub (x 0) s; linarith [abs_nonneg s]
      calc ‖φ t - φ (x 0)‖ * |kA f (x 0) (x 1) t| ≤ Lφ * |t - x 0| * |kA f (x 0) (x 1) t| :=
            mul_le_mul_of_nonneg_right h1 (abs_nonneg _)
        _ = Lφ * (|t - x 0| * |kA f (x 0) (x 1) t|) := by ring
        _ ≤ Lφ * ((2 + 2 * B ^ 2) + Lf * |t - x 0|) := mul_le_mul_of_nonneg_left h2 hLφ
        _ ≤ _ := mul_le_mul_of_nonneg_left (by nlinarith) hLφ
    · filter_upwards [ae_ne0.mono fun u hu => (show u + s ≠ s by intro h; apply hu; linarith),
        (ae_iff.2 (by simp) : ∀ᵐ t : ℝ, t ≠ s)] with t _ ht _
      have hc : ContinuousAt (fun x : R2 => (φ t - φ (x 0)) * ((kA f (x 0) (x 1) t : ℝ) : ℂ))
          (gpt f s) :=
        (continuousAt_const.sub (hφc.comp c0).continuousAt).mul
          (Complex.continuous_ofReal.continuousAt.comp (kA_contAt f hf s t ht))
      have := hc.tendsto.mono_left hl
      simpa only [gpt0, gpt1] using this
  have L2 : Tendsto P2 l (𝓝 (∫ t in (-T)..T, ((kA f s (f s) t : ℝ) : ℂ))) := by
    refine intervalIntegral.tendsto_integral_filter_of_dominated_convergence
      (fun _ => Lf + (2 + 2 * B ^ 2) ^ 2 * Lf * (2 + 2 * B)) ?_ ?_ intervalIntegrable_const ?_
    · filter_upwards [hev] with x hx
      have hkc := kA_cont f hf hfc (x 0) (x 1) fun t => gg_pos_of_e f _ _ t hx
      exact (Complex.continuous_ofReal.comp (hkc.sub (fl_cont f _ _ hx))).aestronglyMeasurable
    · filter_upwards [hev] with x hx
      refine Eventually.of_forall fun t _ => ?_
      rw [Complex.norm_real, Real.norm_eq_abs]
      exact E_bound f hfd B Lf hB hL (x 0) (x 1) t hx
    · filter_upwards [(ae_iff.2 (by simp) : ∀ᵐ t : ℝ, t ≠ s)] with t ht _
      have hc : ContinuousAt (fun x : R2 => ((kA f (x 0) (x 1) t - fl f (x 0) (x 1) t : ℝ) : ℂ))
          (gpt f s) :=
        Complex.continuous_ofReal.continuousAt.comp
          ((kA_contAt f hf s t ht).sub (fl_contAt f hf hfc s t ht))
      have := hc.tendsto.mono_left hl
      simpa only [gpt0, gpt1, fl_on, sub_zero] using this
  have L3 : Tendsto P3 l (𝓝 ((σ * Real.pi : ℝ) : ℂ)) :=
    (Complex.continuous_ofReal.tendsto _).comp (fl_lim f hf hfc s T (by linarith) l hl σ he hσ)
  have L4 : Tendsto (fun x : R2 => φ (x 0)) l (𝓝 (φ s)) := (hφc.tendsto s).comp hx0
  have hall := L1.add (L4.mul (L2.add L3))
  refine (hall.congr' (EventuallyEq.symm hdec)).trans_eq ?_
  -- algebra of the limit
  have iA := kA_on_ii f hfd Lf hL hfc φ hφc s (-T) T
  have iB := kA_on_ii f hfd Lf hL hfc (fun _ => (1 : ℂ)) continuous_const s (-T) T
  simp only [one_mul] at iB
  have : ∫ t in (-T)..T, (φ t - φ s) * ((kA f s (f s) t : ℝ) : ℂ) =
      (∫ t in (-T)..T, φ t * ((kA f s (f s) t : ℝ) : ℂ)) -
        φ s * ∫ t in (-T)..T, ((kA f s (f s) t : ℝ) : ℂ) := by
    rw [← intervalIntegral.integral_const_mul, ← intervalIntegral.integral_sub iA (iB.const_mul _)]
    congr 1; ext t; ring
  rw [this]; ring

end BB

open MeasureTheory Set Metric Filter Topology RoughSurfaceScattering GCD

namespace BB
open SLN DLN

lemma Pimp_congr (k σ : ℝ) (z z' : R2) (h1 : ‖z‖ = ‖z'‖) (h2 : z 1 = z' 1) :
    Pimp k σ z = Pimp k σ z' := by unfold Pimp; rw [h1, h2]

lemma nrm_refl (a : ℝ) (x y : R2) : ‖x - refl a y‖ = ‖y - refl a x‖ := by
  have h : ‖x - refl a y‖ ^ 2 = ‖y - refl a x‖ ^ 2 := by
    rw [nsq, nsq]; simp [RoughSurfaceScattering.refl, pt]; ring
  exact (sq_eq_sq₀ (norm_nonneg _) (norm_nonneg _)).1 h

lemma Gimp_symm (k a : ℝ) (x y : R2) : Gimp k a 1 x y = Gimp k a 1 y x := by
  have h1 : Phi k x y = Phi k y x := by unfold Phi; rw [norm_sub_rev]
  have h2 : Phi k x (refl a y) = Phi k y (refl a x) := by unfold Phi; rw [nrm_refl]
  have h3 : Pimp k 1 (x - refl a y) = Pimp k 1 (y - refl a x) :=
    Pimp_congr k 1 _ _ (nrm_refl a x y) (by simp [RoughSurfaceScattering.refl, pt]; ring)
  simp only [Gimp]; rw [h1, h2, h3]

lemma Phi0_symm (x y : R2) : Phi 0 x y = Phi 0 y x := by unfold Phi; rw [norm_sub_rev]

lemma fy_eq (k a : ℝ) (x y0 : R2) :
    fderiv ℝ (fun y => Gimp k a 1 x y) y0 = fderiv ℝ (fun z => Gimp k a 1 z x) y0 := by
  congr 1; funext y; exact Gimp_symm k a x y

lemma fy0_eq (x y0 : R2) :
    fderiv ℝ (fun y => Phi 0 x y) y0 = fderiv ℝ (fun z => Phi 0 z x) y0 := by
  congr 1; funext y; exact Phi0_symm x y

lemma normalUp0 (f : ℝ → ℝ) (t : ℝ) : normalUp f t 0 = -((arcDen f t)⁻¹ * deriv f t) := by
  simp [normalUp, normal, pt]
lemma normalUp1 (f : ℝ → ℝ) (t : ℝ) : normalUp f t 1 = (arcDen f t)⁻¹ := by
  simp [normalUp, normal, pt]

lemma arcDen_pos (f : ℝ → ℝ) (t : ℝ) : 0 < arcDen f t := by
  unfold arcDen; exact Real.sqrt_pos.2 (by positivity)

/-- Continuity of the `x`-gradient of `Gimp` off the diagonal. -/
lemma Dx_contAt (k : ℝ) (hk : 0 < k) (a : ℝ) (x y : R2) (hxy : x ≠ y) (hw : 0 < (x - refl a y) 1) :
    ContinuousAt (fun p : R2 × R2 => fderiv ℝ (fun z => Gimp k a 1 z p.2) p.1) (x, y) := by
  have o1 : IsOpen {p : R2 × R2 | p.1 ≠ p.2} := isOpen_ne_fun continuous_fst continuous_snd
  have o2 : IsOpen {p : R2 × R2 | 0 < (p.1 - refl a p.2) 1} :=
    isOpen_lt continuous_const ((continuous_apply 1).comp ((PiLp.continuous_ofLp 2 _).comp
      (continuous_fst.sub ((refl_cont a).comp continuous_snd))))
  have hev : ∀ᶠ p in 𝓝 (x, y), fderiv ℝ (fun z => Gimp k a 1 z p.2) p.1 =
      fderiv ℝ (PhiZ k) (p.1 - p.2) + fderiv ℝ (QQ k) (p.1 - refl a p.2) := by
    filter_upwards [o1.mem_nhds hxy, o2.mem_nhds hw] with p h1 h2
    have h2' : 0 < (p.1 - refl a p.2) 1 := h2
    have hPZ : HasFDerivAt (PhiZ k) (fderiv ℝ (PhiZ k) (p.1 - p.2)) (p.1 - p.2) :=
      ((contDiffAt_PhiZ k _ (sub_ne_zero.2 h1)).differentiableAt (by norm_num)).hasFDerivAt
    have hQ : HasFDerivAt (QQ k) (fderiv ℝ (QQ k) (p.1 - refl a p.2)) (p.1 - refl a p.2) :=
      ((QQ_cd k hk _ h2').differentiableAt (by norm_num)).hasFDerivAt
    have hPZ' := hPZ.comp p.1 ((hasFDerivAt_id p.1).sub_const p.2)
    have hQ' := hQ.comp p.1 ((hasFDerivAt_id p.1).sub_const (refl a p.2))
    simp only [ContinuousLinearMap.comp_id] at hPZ' hQ'
    refine ((hPZ'.add hQ').congr_of_eventuallyEq ?_).fderiv
    have hev2 := Gimp_ev k hk a p.1 p.2 h1 h2'
    have : Tendsto (fun z : R2 => (z, p.2)) (𝓝 p.1) (𝓝 (p.1, p.2)) :=
      (continuous_id.prodMk continuous_const).tendsto p.1
    filter_upwards [this.eventually hev2] with z hz
    exact hz
  refine ContinuousAt.congr ?_ (EventuallyEq.symm hev)
  have c1 : ContinuousAt (fun p : R2 × R2 => fderiv ℝ (PhiZ k) (p.1 - p.2)) (x, y) := by
    have h := ((contDiffAt_PhiZ k (x - y) (sub_ne_zero.2 hxy)).fderiv_right (m := 1)
      (by norm_num)).continuousAt
    exact ContinuousAt.comp (g := fderiv ℝ (PhiZ k)) (f := fun p : R2 × R2 => p.1 - p.2) h
      (continuous_fst.sub continuous_snd).continuousAt
  have c2 : ContinuousAt (fun p : R2 × R2 => fderiv ℝ (QQ k) (p.1 - refl a p.2)) (x, y) := by
    have h := ((QQ_cd k hk _ hw).fderiv_right (m := 1) (by norm_num)).continuousAt
    exact ContinuousAt.comp (g := fderiv ℝ (QQ k)) (f := fun p : R2 × R2 => p.1 - refl a p.2) h
      (continuous_fst.sub ((refl_cont a).comp continuous_snd)).continuousAt
  exact c1.add c2

end BB

open MeasureTheory Set Metric Filter Topology RoughSurfaceScattering GCD

namespace BB
open SLN DLN

/-- double-layer kernel -/
noncomputable def K1 (f : ℝ → ℝ) (k a : ℝ) (x : R2) (t : ℝ) : ℂ :=
  fderiv ℝ (fun y => Gimp k a 1 x y) (gpt f t) (normalUp f t)

lemma K1_contAt (f : ℝ → ℝ) (hf : Continuous f) (k : ℝ) (hk : 0 < k) (a : ℝ) (ha : ∀ t, a < f t)
    (s t : ℝ) (ht : t ≠ s) : ContinuousAt (fun x : R2 => K1 f k a x t) (gpt f s) := by
  unfold K1
  simp_rw [fy_eq]
  have hne : gpt f t ≠ gpt f s := gpt_ne f _ _ (by rw [gpt0]; exact Ne.symm ht)
  have hw : 0 < (gpt f t - refl a (gpt f s)) 1 := by rw [refl_gpt1, gpt1]; linarith [ha s, ha t]
  have h := Dx_contAt k hk a _ _ hne hw
  have hin : Continuous fun x : R2 => (gpt f t, x) := continuous_const.prodMk continuous_id
  have h2 := ContinuousAt.comp_of_eq h hin.continuousAt rfl
  exact h2.clm_apply continuousAt_const

lemma normalUp_cont (f : ℝ → ℝ) (hfc : Continuous (deriv f)) : Continuous (normalUp f) := by
  have hA := arcDen_cont f hfc
  have hinv : Continuous fun t => (arcDen f t)⁻¹ := hA.inv₀ (fun t => (arcDen_pos f t).ne')
  unfold normalUp normal pt; fun_prop

lemma K1_contAt' (f : ℝ → ℝ) (hf : Continuous f) (hfc : Continuous (deriv f)) (k : ℝ) (hk : 0 < k) (a : ℝ) (x : R2)
    (hx : a < x 1) (ha : ∀ t, a < f t) (t : ℝ) (ht : t ≠ x 0) :
    ContinuousAt (fun t => K1 f k a x t) t := by
  unfold K1
  simp_rw [fy_eq]
  have hne : gpt f t ≠ x := Ne.symm (gpt_ne f x t ht)
  have hw : 0 < (gpt f t - refl a x) 1 := by
    have : (gpt f t - refl a x) 1 = f t + x 1 - 2 * a := by simp [RoughSurfaceScattering.refl, pt, gpt]; ring
    rw [this]; linarith [ha t]
  have h := Dx_contAt k hk a _ _ hne hw
  have hin : Continuous fun t : ℝ => (gpt f t, x) := (gpt_cont f hf).prodMk continuous_const
  have h2 := ContinuousAt.comp_of_eq h hin.continuousAt rfl
  have hn := normalUp_cont f hfc
  exact h2.clm_apply hn.continuousAt

/-- Laplace part of the double-layer kernel. -/
noncomputable def Lp1 (f : ℝ → ℝ) (x : R2) (t : ℝ) : ℂ :=
  fderiv ℝ (fun y => Phi 0 x y) (gpt f t) (normalUp f t)

lemma decay_shift (x0 s t : ℝ) (h : |x0 - s| < 1) :
    (1 + |x0 - t|) ^ (-(3 / 2 : ℝ)) ≤ 2 ^ (3 / 2 : ℝ) * (1 + |s - t|) ^ (-(3 / 2 : ℝ)) := by
  have h1 : (1 + |s - t|) / 2 ≤ 1 + |x0 - t| := by
    have := abs_sub_le s x0 t; rw [abs_sub_comm s x0] at this; linarith [abs_nonneg (x0 - t)]
  have h2 := Real.rpow_le_rpow_of_nonpos (by positivity) h1 (show -(3 / 2 : ℝ) ≤ 0 by norm_num)
  refine le_trans h2 (le_of_eq ?_)
  rw [Real.div_rpow (by positivity) (by norm_num), Real.rpow_neg (show (0:ℝ) ≤ 2 by norm_num)]
  field_simp

lemma K1_local (f : ℝ → ℝ) (hf : IsBC1Alpha 1 f) (k : ℝ) (hk : 0 < k) (a : ℝ) (ha : a < finf f)
    (s T : ℝ) (hT : |s| + 2 ≤ T) :
    ∃ r > 0, ∃ CH Cd : ℝ, 0 ≤ CH ∧ 0 ≤ Cd ∧ ∀ x : R2, dist x (gpt f s) < r →
      a < x 1 ∧ |x 0 - s| < 1 ∧
      (∀ t, |t| ≤ T → x ≠ gpt f t → ‖K1 f k a x t - Lp1 f x t‖ ≤ CH) ∧
      (∀ t, T < |t| → ‖K1 f k a x t‖ ≤ Cd * (1 + |s - t|) ^ (-(3 / 2 : ℝ))) := by
  obtain ⟨Bf, hBf⟩ := hf.2.2.1
  have hBf0 : 0 ≤ Bf := le_trans (abs_nonneg _) (hBf 0)
  have hfm : ∀ t, finf f ≤ f t := finf_le f Bf hBf
  set δ := finf f - a
  have hδ : 0 < δ := by simp only [δ]; linarith
  set r := min 1 (δ / 2)
  have hr : 0 < r := lt_min one_pos (by linarith)
  set Z := 2 * T + 4 + 4 * Bf + 2 * |a|
  have hZ : 0 ≤ Z := by have := abs_nonneg s; have := abs_nonneg a; simp only [Z]; linarith
  obtain ⟨CH, hCH⟩ := H_bound k hk a δ Z hδ hZ
  obtain ⟨Cd, hCd⟩ := Gimp_offdiag_decay k hk a (Bf + 1) 1 one_pos
  refine ⟨r, hr, max CH 0, max Cd 0 * 2 ^ (3 / 2 : ℝ), le_max_right _ _, by positivity, ?_⟩
  intro x hx
  have hxs : ‖x - gpt f s‖ < r := by rwa [← dist_eq_norm]
  have hx0 : |x 0 - s| < 1 := by
    have := (comp_le (x - gpt f s)).1; simp only [PiLp.sub_apply, gpt0] at this
    linarith [min_le_left 1 (δ / 2)]
  have hx1 : |x 1 - f s| < r := by
    have := (comp_le (x - gpt f s)).2; simp only [PiLp.sub_apply, gpt1] at this; linarith
  have hr2 : r ≤ δ / 2 := min_le_right _ _
  have hr1 : r ≤ 1 := min_le_left _ _
  have hxa : a < x 1 := by linarith [(abs_le.1 hx1.le).1, hfm s]
  have hxB : x 1 ≤ Bf + 1 := by linarith [(abs_le.1 hx1.le).2, (abs_le.1 (hBf s)).2]
  have hx1a : |x 1| ≤ Bf + 1 := by
    have := abs_sub_abs_le_abs_sub (x 1) (f s); linarith [hBf s]
  refine ⟨hxa, hx0, ?_, ?_⟩
  · intro t htT hne
    have hs1 : |x 0| ≤ |s| + 1 := by have := abs_sub_abs_le_abs_sub (x 0) s; linarith
    have hft := hBf t
    have n1 : ‖gpt f t - x‖ ≤ Z := by
      refine le_trans (norm_le_coords _) ?_
      simp only [PiLp.sub_apply, gpt0, gpt1]
      have := abs_sub t (x 0); have := abs_sub (f t) (x 1)
      simp only [Z]; linarith [abs_nonneg a]
    have n2 : ‖gpt f t - refl a x‖ ≤ Z := by
      refine le_trans (norm_le_coords _) ?_
      simp only [PiLp.sub_apply, gpt0, gpt1, RoughSurfaceScattering.refl, pt, PiLp.toLp_apply,
        Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.head_cons]
      have := abs_sub t (x 0)
      have h3 : |f t - (2 * a - x 1)| ≤ |f t| + 2 * |a| + |x 1| := by
        have := abs_sub (f t) (2 * a - x 1); have := abs_sub (2 * a) (x 1)
        rw [abs_mul, abs_two] at this; linarith
      simp only [Z]; linarith
    have n3 : δ ≤ (gpt f t - refl a x) 1 := by
      have : (gpt f t - refl a x) 1 = f t + x 1 - 2 * a := by
        simp [RoughSurfaceScattering.refl, pt, gpt]; ring
      rw [this]; simp only [δ]; linarith [hfm t, (abs_le.1 hx1.le).1, hfm s]
    have hb := hCH (gpt f t) x (Ne.symm hne) n1 n2 n3
    unfold K1 Lp1
    rw [fy_eq, fy0_eq, ← ContinuousLinearMap.sub_apply]
    refine le_trans (ContinuousLinearMap.le_opNorm _ _) ?_
    rw [normalUp_norm, mul_one]; exact le_trans hb (le_max_left _ _)
  · intro t ht
    have hfar : 1 ≤ ‖x - gpt f t‖ := by
      refine le_trans ?_ (comp_le (x - gpt f t)).1
      simp only [PiLp.sub_apply, gpt0]
      have := abs_sub_abs_le_abs_sub t (x 0)
      have := abs_sub_abs_le_abs_sub (x 0) s
      rw [abs_sub_comm]; linarith
    have hy1 : a < gpt f t 1 := by rw [gpt1]; linarith [hfm t]
    have hy2 : gpt f t 1 ≤ Bf + 1 := by rw [gpt1]; linarith [(abs_le.1 (hBf t)).2]
    have hC := (hCd x (gpt f t) hxa hxB hy1 hy2 hfar (normalUp f t)
      (by rw [normalUp_norm])).2.2.2.1
    rw [gpt0] at hC
    unfold K1
    have hw0 : 0 ≤ (1 + |x 0 - t|) ^ (-(3 / 2 : ℝ)) := Real.rpow_nonneg (by positivity) _
    calc _ ≤ max Cd 0 * (1 + |x 0 - t|) ^ (-(3 / 2 : ℝ)) :=
          le_trans hC (mul_le_mul_of_nonneg_right (le_max_left _ _) hw0)
      _ ≤ max Cd 0 * (2 ^ (3 / 2 : ℝ) * (1 + |s - t|) ^ (-(3 / 2 : ℝ))) :=
          mul_le_mul_of_nonneg_left (decay_shift _ _ _ hx0) (le_max_right _ _)
      _ = _ := by ring

end BB

open MeasureTheory Set Metric Filter Topology RoughSurfaceScattering GCD

namespace BB
open SLN DLN

/-- dominating function -/
noncomputable def domD (s T CH Cd : ℝ) (t : ℝ) : ℝ :=
  (Icc (-T) T).indicator (fun _ => CH) t + Cd * (1 + |s - t|) ^ (-(3 / 2 : ℝ))

lemma domD_int (s T CH Cd : ℝ) : Integrable (domD s T CH Cd) := by
  have h1 : Integrable fun t : ℝ => (1 + |s - t|) ^ (-(3 / 2 : ℝ)) := by
    have h := integrable_one_add_norm (E := ℝ) (μ := volume) (r := 3 / 2) (by simp; norm_num)
    have h2 := h.comp_sub_left s
    simpa [Real.norm_eq_abs, Function.comp_def] using h2
  exact ((integrableOn_const (by simp)).integrable_indicator measurableSet_Icc).add (h1.const_mul Cd)

end BB

open MeasureTheory Set Metric Filter Topology RoughSurfaceScattering GCD

namespace BB
open SLN DLN

end BB

open MeasureTheory Set Metric Filter Topology RoughSurfaceScattering GCD

namespace BB
open SLN DLN

end BB

open MeasureTheory Set Metric Filter Topology RoughSurfaceScattering GCD

namespace BB
open SLN DLN

noncomputable def KP (f : ℝ → ℝ) (p q t : ℝ) : ℝ := (p - t) / gg f p q t
noncomputable def KQ (f : ℝ → ℝ) (p q t : ℝ) : ℝ := (q - f t) / gg f p q t

lemma diff_alg (u b b0 N : ℝ) (hu : u ≠ 0) (hN : N ^ 2 ≤ (u ^ 2 + b ^ 2) * (u ^ 2 + b0 ^ 2)) :
    |(b - b0) * N / ((u ^ 2 + b ^ 2) * (u ^ 2 + b0 ^ 2))| ≤ |b - b0| / u ^ 2 := by
  have hu2 : 0 < u ^ 2 := by positivity
  have hD : u ^ 2 ≤ u ^ 2 + b ^ 2 := by nlinarith [sq_nonneg b]
  have hD0 : u ^ 2 ≤ u ^ 2 + b0 ^ 2 := by nlinarith [sq_nonneg b0]
  set P := (u ^ 2 + b ^ 2) * (u ^ 2 + b0 ^ 2)
  have hP : u ^ 2 * u ^ 2 ≤ P := mul_le_mul hD hD0 hu2.le (by positivity)
  have hP0 : 0 < P := lt_of_lt_of_le (by positivity) hP
  rw [abs_div, abs_of_pos hP0, abs_mul, div_le_div_iff₀ hP0 hu2]
  have hN' : |N| * u ^ 2 ≤ P := by
    have h1 : (|N| * u ^ 2) ^ 2 ≤ P ^ 2 := by
      rw [mul_pow, sq_abs]
      calc N ^ 2 * (u ^ 2) ^ 2 ≤ P * (u ^ 2 * u ^ 2) := by
            rw [sq (u ^ 2)]; exact mul_le_mul hN le_rfl (by positivity) hP0.le
        _ ≤ P * P := mul_le_mul_of_nonneg_left hP hP0.le
        _ = P ^ 2 := (sq P).symm
    exact (pow_le_pow_iff_left₀ (by positivity) hP0.le (by norm_num)).1 h1
  calc |b - b0| * |N| * u ^ 2 = |b - b0| * (|N| * u ^ 2) := by ring
    _ ≤ |b - b0| * P := mul_le_mul_of_nonneg_left hN' (abs_nonneg _)

lemma KQ_diff (f : ℝ → ℝ) (p q t : ℝ) (ht : t ≠ p) :
    |KQ f p q t - KQ f p (f p) t| ≤ |q - f p| / (p - t) ^ 2 := by
  have hu : p - t ≠ 0 := sub_ne_zero.2 (Ne.symm ht)
  set u := p - t
  set b := q - f t
  set b0 := f p - f t
  have e : KQ f p q t - KQ f p (f p) t = (b - b0) * (u ^ 2 - b * b0) / ((u ^ 2 + b ^ 2) * (u ^ 2 + b0 ^ 2)) := by
    have h1 : 0 < u ^ 2 + b ^ 2 := by positivity
    have h2 : 0 < u ^ 2 + b0 ^ 2 := by positivity
    simp only [KQ, gg]
    rw [div_sub_div _ _ h1.ne' h2.ne', div_eq_div_iff (mul_pos h1 h2).ne' (mul_pos h1 h2).ne']
    ring
  rw [e, show q - f p = b - b0 by simp only [b, b0]; ring]
  have hN : (u ^ 2 - b * b0) ^ 2 ≤ (u ^ 2 + b ^ 2) * (u ^ 2 + b0 ^ 2) := by
    have : (u ^ 2 + b ^ 2) * (u ^ 2 + b0 ^ 2) - (u ^ 2 - b * b0) ^ 2 = (u * (b + b0)) ^ 2 := by ring
    nlinarith [sq_nonneg (u * (b + b0))]
  exact diff_alg u b b0 _ hu hN

lemma KP_diff (f : ℝ → ℝ) (p q t : ℝ) (ht : t ≠ p) :
    |KP f p q t - KP f p (f p) t| ≤ |q - f p| / (p - t) ^ 2 := by
  have hu : p - t ≠ 0 := sub_ne_zero.2 (Ne.symm ht)
  set u := p - t
  set b := q - f t
  set b0 := f p - f t
  have e : KP f p q t - KP f p (f p) t = (b - b0) * (-(u * (b + b0))) / ((u ^ 2 + b ^ 2) * (u ^ 2 + b0 ^ 2)) := by
    have h1 : 0 < u ^ 2 + b ^ 2 := by positivity
    have h2 : 0 < u ^ 2 + b0 ^ 2 := by positivity
    simp only [KP, gg]
    rw [div_sub_div _ _ h1.ne' h2.ne', div_eq_div_iff (mul_pos h1 h2).ne' (mul_pos h1 h2).ne']
    ring
  rw [e, show q - f p = b - b0 by simp only [b, b0]; ring]
  have hN : (-(u * (b + b0))) ^ 2 ≤ (u ^ 2 + b ^ 2) * (u ^ 2 + b0 ^ 2) := by
    have : (u ^ 2 + b ^ 2) * (u ^ 2 + b0 ^ 2) - (-(u * (b + b0))) ^ 2 = (u ^ 2 - b * b0) ^ 2 := by ring
    nlinarith [sq_nonneg (u ^ 2 - b * b0)]
  exact diff_alg u b b0 _ hu hN

lemma KP_le (f : ℝ → ℝ) (p q t : ℝ) (ht : t ≠ p) : |KP f p q t| ≤ 1 / |p - t| := by
  have hu : 0 < |p - t| := abs_pos.2 (sub_ne_zero.2 (Ne.symm ht))
  have hg : (p - t) ^ 2 ≤ gg f p q t := by unfold gg; nlinarith [sq_nonneg (q - f t)]
  have hg0 : 0 < gg f p q t := lt_of_lt_of_le (by positivity) hg
  rw [KP, abs_div, abs_of_pos hg0, div_le_div_iff₀ hg0 hu, one_mul]
  have : |p - t| * |p - t| = (p - t) ^ 2 := by rw [← sq, sq_abs]
  linarith

lemma KQ_le (f : ℝ → ℝ) (p q t : ℝ) (ht : t ≠ p) : |KQ f p q t| ≤ 1 / |p - t| := by
  have hu : 0 < |p - t| := abs_pos.2 (sub_ne_zero.2 (Ne.symm ht))
  have hg : (p - t) ^ 2 ≤ gg f p q t := by unfold gg; nlinarith [sq_nonneg (q - f t)]
  have hg0 : 0 < gg f p q t := lt_of_lt_of_le (by positivity) hg
  rw [KQ, abs_div, abs_of_pos hg0, div_le_div_iff₀ hg0 hu, one_mul]
  have h1 : |q - f t| * |p - t| ≤ gg f p q t := by
    have := two_mul_le_add_sq |q - f t| |p - t|; rw [sq_abs, sq_abs] at this
    unfold gg; nlinarith [abs_nonneg (q - f t), abs_nonneg (p - t)]
  exact h1

/-- interpolation `min(A,B) ≤ A^{1-β} B^β` -/
lemma min_interp (A B X β : ℝ) (hX : 0 ≤ X) (hA : X ≤ A) (hB : X ≤ B) (hβ0 : 0 ≤ β) (hβ1 : β ≤ 1) :
    X ≤ A ^ (1 - β) * B ^ β := by
  have e : X = X ^ (1 - β) * X ^ β := by
    rw [← Real.rpow_add' hX (by norm_num), sub_add_cancel, Real.rpow_one]
  rw [e]
  exact mul_le_mul (Real.rpow_le_rpow hX hA (by linarith)) (Real.rpow_le_rpow hX hB hβ0)
    (Real.rpow_nonneg hX _) (Real.rpow_nonneg (le_trans hX hA) _)

end BB

open MeasureTheory Set Metric Filter Topology RoughSurfaceScattering GCD

namespace BB
open SLN DLN

lemma kdiff_pow (Kf : ℝ → ℝ → ℝ → ℝ) (f : ℝ → ℝ)
    (hdiff : ∀ p q t, t ≠ p → |Kf p q t - Kf p (f p) t| ≤ |q - f p| / (p - t) ^ 2)
    (hle : ∀ p q t, t ≠ p → |Kf p q t| ≤ 1 / |p - t|) (β : ℝ) (hβ0 : 0 ≤ β) (hβ1 : β ≤ 1)
    (p q t : ℝ) (ht : t ≠ p) :
    |Kf p q t - Kf p (f p) t| ≤ (2 / |p - t|) ^ (1 - β) * (|q - f p| / (p - t) ^ 2) ^ β := by
  refine min_interp _ _ _ β (abs_nonneg _) ?_ (hdiff p q t ht) hβ0 hβ1
  have := abs_sub (Kf p q t) (Kf p (f p) t)
  have h1 := hle p q t ht; have h2 := hle p (f p) t ht
  linarith [show 2 / |p - t| = 1 / |p - t| + 1 / |p - t| by ring]

lemma pow_combine (u e H β : ℝ) (hu : 0 < u) (he : 0 ≤ e) (hH : 0 ≤ H) :
    H * u ^ (2 * β) * ((2 / u) ^ (1 - β) * (e / u ^ 2) ^ β) =
      H * 2 ^ (1 - β) * e ^ β * u ^ (β - 1) := by
  rw [Real.div_rpow (by norm_num) hu.le, Real.div_rpow he (by positivity)]
  rw [show (u ^ 2) ^ β = u ^ (2 * β) by
    rw [← Real.rpow_natCast, ← Real.rpow_mul hu.le]; norm_num]
  have h1 : u ^ (1 - β) * u ^ (β - 1) = 1 := by
    rw [← Real.rpow_add hu]; simp
  have hp1 : 0 < u ^ (1 - β) := Real.rpow_pos_of_pos hu _
  have hp2 : 0 < u ^ (2 * β) := Real.rpow_pos_of_pos hu _
  field_simp
  have : u ^ (β - 1) = (u ^ (1 - β))⁻¹ := by
    rw [← Real.rpow_neg hu.le]; ring_nf
  rw [this]; field_simp

theorem privA (Kf : ℝ → ℝ → ℝ → ℝ) (f : ℝ → ℝ)
    (hdiff : ∀ p q t, t ≠ p → |Kf p q t - Kf p (f p) t| ≤ |q - f p| / (p - t) ^ 2)
    (hle : ∀ p q t, t ≠ p → |Kf p q t| ≤ 1 / |p - t|)
    (W : ℝ → ℂ) (H β : ℝ) (hH : 0 ≤ H) (hβ0 : 0 < β) (hβ1 : β ≤ 1 / 2) (T p q : ℝ) (hT : 0 ≤ T)
    (hW : ∀ t, ‖W t - W p‖ ≤ H * |t - p| ^ (2 * β)) :
    ‖∫ t in (-T)..T, (W t - W p) * ((Kf p q t - Kf p (f p) t : ℝ) : ℂ)‖ ≤
      H * 2 ^ (1 - β) * |q - f p| ^ β * (2 * (|-T - p| + |T - p|) ^ β / β) := by
  have hr : (-1 : ℝ) < β - 1 := by linarith
  have hii : IntervalIntegrable (fun t : ℝ => H * 2 ^ (1 - β) * |q - f p| ^ β * |t - p| ^ (β - 1))
      volume (-T) T := by
    have := (ii_abs_rpow (β - 1) hr (-T - p) (T - p)).comp_sub_right p
    simp only [sub_add_cancel] at this
    exact this.const_mul _
  refine le_trans (intervalIntegral.norm_integral_le_of_norm_le (by linarith) ?_ hii) ?_
  · filter_upwards [(ae_iff.2 (by simp) : ∀ᵐ t : ℝ, t ≠ p)] with t ht _
    have hu : 0 < |p - t| := abs_pos.2 (sub_ne_zero.2 (Ne.symm ht))
    rw [norm_mul, Complex.norm_real, Real.norm_eq_abs]
    have h1 := kdiff_pow Kf f hdiff hle β hβ0.le (by linarith) p q t ht
    have h2 := hW t
    rw [abs_sub_comm t p] at h2 ⊢
    rw [show (p - t) ^ 2 = |p - t| ^ 2 by rw [sq_abs]] at h1
    calc ‖W t - W p‖ * |Kf p q t - Kf p (f p) t| ≤
          H * |p - t| ^ (2 * β) * ((2 / |p - t|) ^ (1 - β) * (|q - f p| / |p - t| ^ 2) ^ β) :=
          mul_le_mul h2 h1 (abs_nonneg _) (by positivity)
      _ = _ := pow_combine _ _ _ _ hu (abs_nonneg _) hH
  · rw [intervalIntegral.integral_const_mul]
    have := int_abs_sub_rpow_le (β - 1) hr (-T) T p (by linarith)
    rw [show β - 1 + 1 = β by ring] at this
    exact mul_le_mul_of_nonneg_left this (by positivity)

end BB

open MeasureTheory Set Metric Filter Topology RoughSurfaceScattering GCD

namespace BB
open SLN DLN

/-- Dominated convergence for interval integrals with a moving singularity at `σ`. -/
lemma shift_cont1 (F : ℝ → ℝ → ℂ) (a b s : ℝ) (hab : a ≤ b) (g : ℝ → ℝ) (hg : Integrable g)
    (hg0 : ∀ u, 0 ≤ g u)
    (hmeas : ∀ᶠ σ in 𝓝 s, AEStronglyMeasurable (F σ) volume)
    (hb : ∀ᶠ σ in 𝓝 s, ∀ᵐ u, σ + u ∈ Ioc a b → ‖F σ (σ + u)‖ ≤ g u)
    (hlim : ∀ᵐ u, Tendsto (fun σ => F σ (σ + u)) (𝓝 s) (𝓝 (F s (s + u)))) :
    Tendsto (fun σ => ∫ t in a..b, F σ t) (𝓝 s) (𝓝 (∫ t in a..b, F s t)) := by
  have e1 : ∀ σ, ∫ t in a..b, F σ t = ∫ u, (Ioc a b).indicator (F σ) (σ + u) := fun σ => by
    rw [intervalIntegral.integral_of_le hab, ← MeasureTheory.integral_indicator measurableSet_Ioc]
    exact (integral_add_left_eq_self _ σ).symm
  simp_rw [e1]
  refine tendsto_integral_filter_of_dominated_convergence g ?_ ?_ hg ?_
  · filter_upwards [hmeas] with σ hσ
    exact (hσ.indicator measurableSet_Ioc).comp_measurePreserving (measurePreserving_add_left volume σ)
  · filter_upwards [hb] with σ hσ
    filter_upwards [hσ] with u hu
    by_cases h : σ + u ∈ Ioc a b
    · rw [indicator_of_mem h]; exact hu h
    · rw [indicator_of_notMem h, norm_zero]; exact hg0 u
  · have hfin : ∀ᵐ u : ℝ, s + u ≠ a ∧ s + u ≠ b := by
      have h1 : ∀ᵐ u : ℝ, u ≠ a - s := ae_iff.2 (by simp)
      have h2 : ∀ᵐ u : ℝ, u ≠ b - s := ae_iff.2 (by simp)
      filter_upwards [h1, h2] with u hu1 hu2
      exact ⟨fun h => hu1 (by linarith), fun h => hu2 (by linarith)⟩
    filter_upwards [hlim, hfin] with u hu ⟨ha, hb'⟩
    have hc : Continuous fun σ : ℝ => σ + u := continuous_id.add continuous_const
    by_cases hin : s + u ∈ Ioo a b
    · have hev : ∀ᶠ σ in 𝓝 s, σ + u ∈ Ioo a b := hc.continuousAt.preimage_mem_nhds (isOpen_Ioo.mem_nhds hin)
      rw [indicator_of_mem (Ioo_subset_Ioc_self hin)]
      refine hu.congr' ?_
      filter_upwards [hev] with σ hσ
      rw [indicator_of_mem (Ioo_subset_Ioc_self hσ)]
    · have hout : s + u ∉ Icc a b := fun h => hin ⟨lt_of_le_of_ne h.1 (Ne.symm ha), lt_of_le_of_ne h.2 hb'⟩
      have hev : ∀ᶠ σ in 𝓝 s, σ + u ∉ Icc a b :=
        hc.continuousAt.preimage_mem_nhds (isClosed_Icc.isOpen_compl.mem_nhds hout)
      rw [indicator_of_notMem (fun h => hout (Ioc_subset_Icc_self h))]
      refine tendsto_const_nhds.congr' ?_
      filter_upwards [hev] with σ hσ
      rw [indicator_of_notMem (fun h => hσ (Ioc_subset_Icc_self h))]

end BB

open MeasureTheory Set Metric Filter Topology RoughSurfaceScattering GCD

namespace BB
open SLN DLN

theorem Gq_cont (Kf : ℝ → ℝ → ℝ → ℝ) (f : ℝ → ℝ)
    (hle : ∀ p q t, t ≠ p → |Kf p q t| ≤ 1 / |p - t|)
    (hKt : ∀ σ t, t ≠ σ → ContinuousAt (Kf σ (f σ)) t)
    (W : ℝ → ℂ) (hWc : Continuous W) (H α : ℝ) (hH : 0 ≤ H) (hα0 : 0 < α) (hα1 : α ≤ 1)
    (hW : ∀ t τ, ‖W t - W τ‖ ≤ H * |t - τ| ^ α) (s T : ℝ) (hT : |s| + 1 ≤ T)
    (hKc : ∀ u, u ≠ 0 → ContinuousAt (fun σ => Kf σ (f σ) (σ + u)) s) :
    ContinuousAt (fun σ => ∫ t in (-T)..T, (W t - W σ) * ((Kf σ (f σ) t : ℝ) : ℂ)) s := by
  have hT1 : 1 ≤ T := by linarith [abs_nonneg s]
  set g : ℝ → ℝ := fun u => H * (Icc (-(3 * T)) (3 * T)).indicator (fun u => |u| ^ (α - 1)) u
  have hg : Integrable g := by
    have h := ii_abs_rpow (α - 1) (by linarith) (-(3 * T)) (3 * T)
    have h2 := (intervalIntegrable_iff_integrableOn_Icc_of_le (by linarith)).1 h
    exact (h2.integrable_indicator measurableSet_Icc).const_mul H
  have hg0 : ∀ u, 0 ≤ g u := fun u =>
    mul_nonneg hH (indicator_nonneg (fun u _ => Real.rpow_nonneg (abs_nonneg _) _) u)
  refine shift_cont1 (fun σ t => (W t - W σ) * ((Kf σ (f σ) t : ℝ) : ℂ)) (-T) T s (by linarith) g hg hg0
    ?_ ?_ ?_
  · refine Eventually.of_forall fun σ => aesm_of_contAt_ne _ σ fun t ht =>
      (hWc.continuousAt.sub continuousAt_const).mul
        (Complex.continuous_ofReal.continuousAt.comp (hKt σ t ht))
  · have hn : ∀ᶠ σ in 𝓝 s, |σ - s| < 1 := by
      filter_upwards [Metric.ball_mem_nhds s one_pos] with σ hσ
      rwa [mem_ball, Real.dist_eq] at hσ
    filter_upwards [hn] with σ hσ
    filter_upwards [ae_ne0] with u hu hin
    have hσu : σ + u ≠ σ := by intro h; apply hu; linarith
    have hup : 0 < |u| := abs_pos.2 hu
    have hu3 : u ∈ Icc (-(3 * T)) (3 * T) := by
      have h1 := hin.1; have h2 := hin.2
      have := abs_lt.1 hσ; have := abs_nonneg s; have := le_abs_self s; have := neg_abs_le s
      constructor <;> linarith
    simp only [g, indicator_of_mem hu3]
    rw [norm_mul, Complex.norm_real, Real.norm_eq_abs]
    have h1 := hW (σ + u) σ
    rw [show σ + u - σ = u by ring] at h1
    have h2 := hle σ (f σ) (σ + u) hσu
    rw [show σ - (σ + u) = -u by ring, abs_neg] at h2
    calc ‖W (σ + u) - W σ‖ * |Kf σ (f σ) (σ + u)| ≤ H * |u| ^ α * (1 / |u|) :=
          mul_le_mul h1 h2 (abs_nonneg _) (by positivity)
      _ = H * |u| ^ (α - 1) := by
          rw [Real.rpow_sub hup, Real.rpow_one]; ring
  · filter_upwards [ae_ne0] with u hu
    have h1 : ContinuousAt (fun σ => W (σ + u) - W σ) s :=
      ((hWc.comp (continuous_id.add continuous_const)).sub hWc).continuousAt
    exact (h1.mul (Complex.continuous_ofReal.continuousAt.comp (hKc u hu))).tendsto

end BB

open MeasureTheory Set Metric Filter Topology RoughSurfaceScattering GCD

namespace BB
open SLN DLN

noncomputable def Ea (f : ℝ → ℝ) (p q t : ℝ) : ℝ := (deriv f t - deriv f p) * KQ f p q t
noncomputable def Eb (f : ℝ → ℝ) (p q t : ℝ) : ℝ := (deriv f t - deriv f p) * KP f p q t
noncomputable def Lg (f : ℝ → ℝ) (p q t : ℝ) : ℝ := KP f p q t + deriv f t * KQ f p q t

lemma kA_KP (f : ℝ → ℝ) (p q t : ℝ) : kA f p q t = -deriv f t * KP f p q t + KQ f p q t := by
  unfold kA KP KQ; ring

lemma KP_dec (f : ℝ → ℝ) (p q t : ℝ) :
    (1 + deriv f p ^ 2) * KP f p q t =
      Lg f p q t - Ea f p q t - deriv f p * (kA f p q t + Eb f p q t) := by
  rw [kA_KP]; unfold Lg Ea Eb; ring

lemma KQ_dec (f : ℝ → ℝ) (p q t : ℝ) :
    (1 + deriv f p ^ 2) * KQ f p q t =
      deriv f p * (Lg f p q t - Ea f p q t) + (kA f p q t + Eb f p q t) := by
  rw [kA_KP]; unfold Lg Ea Eb; ring

lemma E_le (f : ℝ → ℝ) (Lf : ℝ) (hL : ∀ s t, |deriv f s - deriv f t| ≤ Lf * |s - t|) (p q t : ℝ) :
    |Ea f p q t| ≤ Lf ∧ |Eb f p q t| ≤ Lf := by
  have hLf := Lf_nonneg hL
  rcases eq_or_ne t p with h | h
  · subst h; simp [Ea, Eb, hLf]
  have hu : 0 < |p - t| := abs_pos.2 (sub_ne_zero.2 (Ne.symm h))
  have h1 := hL t p
  rw [abs_sub_comm t p] at h1
  constructor
  · rw [Ea, abs_mul]
    calc |deriv f t - deriv f p| * |KQ f p q t| ≤ Lf * |p - t| * (1 / |p - t|) :=
          mul_le_mul h1 (KQ_le f p q t h) (abs_nonneg _) (by positivity)
      _ = Lf := by field_simp
  · rw [Eb, abs_mul]
    calc |deriv f t - deriv f p| * |KP f p q t| ≤ Lf * |p - t| * (1 / |p - t|) :=
          mul_le_mul h1 (KP_le f p q t h) (abs_nonneg _) (by positivity)
      _ = Lf := by field_simp

lemma Lg_int (f : ℝ → ℝ) (hfd : Differentiable ℝ f) (hfc : Continuous (deriv f)) (p q a b : ℝ)
    (hg : ∀ t, 0 < gg f p q t) :
    ∫ t in a..b, Lg f p q t = -(1 / 2) * (Real.log (gg f p q b) - Real.log (gg f p q a)) := by
  have hder : ∀ t, HasDerivAt (fun t => -(1 / 2) * Real.log (gg f p q t)) (Lg f p q t) t := fun t => by
    have h1 := (gg_hasDeriv f hfd p q t).log (hg t).ne'
    have h2 := h1.const_mul (-(1 / 2))
    refine h2.congr_deriv ?_
    have := (hg t).ne'
    unfold Lg KP KQ; field_simp
  have hc : Continuous (Lg f p q) := by
    unfold Lg KP KQ
    have hgc := gg_cont f p q hfd.continuous
    exact (continuous_const.sub continuous_id).div hgc (fun t => (hg t).ne') |>.add
      (hfc.mul ((continuous_const.sub (hfd.continuous)).div hgc (fun t => (hg t).ne')))
  rw [intervalIntegral.integral_eq_sub_of_hasDerivAt (fun t _ => hder t) (hc.intervalIntegrable _ _)]
  ring

lemma KPQ_contAt (f : ℝ → ℝ) (hf : Continuous f) (s t : ℝ) (ht : t ≠ s) :
    ContinuousAt (fun x : R2 => KP f (x 0) (x 1) t) (gpt f s) ∧
    ContinuousAt (fun x : R2 => KQ f (x 0) (x 1) t) (gpt f s) := by
  have h0 := c0; have h1 := c1
  have hg : gg f (gpt f s 0) (gpt f s 1) t ≠ 0 := by rw [gpt0, gpt1]; exact (gg_pos_on f s t ht).ne'
  unfold KP KQ gg at *
  exact ⟨ContinuousAt.div (by fun_prop) (by fun_prop) hg, ContinuousAt.div (by fun_prop) (by fun_prop) hg⟩

lemma KPQ_cont_t (f : ℝ → ℝ) (hf : Continuous f) (p q : ℝ) (hg : ∀ t, 0 < gg f p q t) :
    Continuous (KP f p q) ∧ Continuous (KQ f p q) := by
  have hgc := gg_cont f p q hf
  unfold KP KQ
  exact ⟨(continuous_const.sub continuous_id).div hgc (fun t => (hg t).ne'),
    (continuous_const.sub hf).div hgc (fun t => (hg t).ne')⟩

lemma KPQ_contAt_t (f : ℝ → ℝ) (hf : Continuous f) (p q t : ℝ) (ht : t ≠ p) :
    ContinuousAt (KP f p q) t ∧ ContinuousAt (KQ f p q) t := by
  have hg : gg f p q t ≠ 0 := by
    unfold gg; have := sq_pos_of_ne_zero (sub_ne_zero.2 (Ne.symm ht)); positivity
  have hgc := (gg_cont f p q hf).continuousAt (x := t)
  unfold KP KQ
  exact ⟨ContinuousAt.div (by fun_prop) hgc hg, ContinuousAt.div (by fun_prop) hgc hg⟩

end BB

open MeasureTheory Set Metric Filter Topology RoughSurfaceScattering GCD

namespace BB
open SLN DLN

lemma E_lim (f : ℝ → ℝ) (E : ℝ → ℝ → ℝ → ℝ) (C : ℝ) (hC : ∀ p q t, |E p q t| ≤ C)
    (hEc : ∀ p q, q - f p ≠ 0 → Continuous (E p q)) (s T : ℝ)
    (hEx : ∀ t, t ≠ s → ContinuousAt (fun x : R2 => E (x 0) (x 1) t) (gpt f s))
    (l : Filter R2) [l.IsCountablyGenerated] (hl : l ≤ 𝓝 (gpt f s))
    (hev : ∀ᶠ x in l, x 1 - f (x 0) ≠ 0) :
    Tendsto (fun x : R2 => ∫ t in (-T)..T, E (x 0) (x 1) t) l (𝓝 (∫ t in (-T)..T, E s (f s) t)) := by
  refine intervalIntegral.tendsto_integral_filter_of_dominated_convergence (fun _ => C) ?_ ?_
    intervalIntegrable_const ?_
  · filter_upwards [hev] with x hx; exact (hEc _ _ hx).aestronglyMeasurable
  · exact Eventually.of_forall (fun x => Eventually.of_forall (fun t _ => by
      rw [Real.norm_eq_abs]; exact hC _ _ t))
  · have hae : ∀ᵐ t : ℝ, t ≠ s := ae_iff.2 (by simp)
    filter_upwards [hae] with t ht _
    have := (hEx t ht).tendsto.mono_left hl
    simpa [gpt0, gpt1] using this

theorem J_lim (f : ℝ → ℝ) (hfd : Differentiable ℝ f) (hfc : Continuous (deriv f)) (B Lf : ℝ)
    (hB : ∀ t, |deriv f t| ≤ B) (hL : ∀ s t, |deriv f s - deriv f t| ≤ Lf * |s - t|)
    (s T : ℝ) (hT : |s| + 1 < T)
    (l : Filter R2) [l.IsCountablyGenerated] (hl : l ≤ 𝓝 (gpt f s)) (σ : ℝ) (hσ : σ = 1 ∨ σ = -1)
    (he : Tendsto (fun x : R2 => x 1 - f (x 0)) l (if σ = 1 then 𝓝[>] 0 else 𝓝[<] 0)) :
    ∃ LP LQ : ℝ, Tendsto (fun x : R2 => ∫ t in (-T)..T, KP f (x 0) (x 1) t) l (𝓝 LP) ∧
      Tendsto (fun x : R2 => ∫ t in (-T)..T, KQ f (x 0) (x 1) t) l (𝓝 LQ) := by
  have hf := hfd.continuous
  have hev := ev_ne f l σ hσ he
  have h0 := c0; have h1 := c1
  have hs1 := le_abs_self s; have hs2 := neg_abs_le s
  -- log term
  have hgT : ∀ b, b ≠ s → ContinuousAt (fun x : R2 => Real.log (gg f (x 0) (x 1) b)) (gpt f s) :=
    fun b hb => by
      have hc : Continuous (fun x : R2 => gg f (x 0) (x 1) b) := by unfold gg; fun_prop
      refine hc.continuousAt.log ?_
      simp only [gpt0, gpt1]; exact (gg_pos_on f s b hb).ne'
  have hLg := ((continuousAt_const.mul ((hgT T (by linarith : s < T).ne').sub
    (hgT (-T) (by linarith : -T < s).ne))).tendsto.mono_left hl :
    Tendsto (fun x : R2 => -(1 / 2 : ℝ) * (Real.log (gg f (x 0) (x 1) T) -
      Real.log (gg f (x 0) (x 1) (-T)))) l _)
  -- angle term
  obtain ⟨A, hA⟩ : ∃ A, Tendsto (fun x : R2 => ∫ t in (-T)..T, kA f (x 0) (x 1) t) l (𝓝 A) := by
    have h := AW_lim f hfd hfc B Lf hB hL (fun _ => (1 : ℂ)) continuous_const 0 le_rfl
      (fun s t => by simp) s T hT l hl σ hσ he
    have h2 := (Complex.continuous_re.tendsto _).comp h
    refine ⟨_, h2.congr (fun x => ?_)⟩
    simp [Function.comp, intervalIntegral.integral_ofReal]
  -- error terms
  have hEi := E_le f Lf hL
  have hcEa : ∀ p q, q - f p ≠ 0 → Continuous (Ea f p q) := fun p q hq => by
    have := (KPQ_cont_t f hf p q (fun t => gg_pos_of_e f p q t hq)).2
    unfold Ea; exact (hfc.sub continuous_const).mul this
  have hcEb : ∀ p q, q - f p ≠ 0 → Continuous (Eb f p q) := fun p q hq => by
    have := (KPQ_cont_t f hf p q (fun t => gg_pos_of_e f p q t hq)).1
    unfold Eb; exact (hfc.sub continuous_const).mul this
  have hmc : Continuous (fun x : R2 => deriv f (x 0)) := hfc.comp c0
  have hEa := E_lim f (Ea f) Lf (fun p q t => (hEi p q t).1) hcEa s T (fun t ht => by
      have := (KPQ_contAt f hf s t ht).2
      unfold Ea; exact (continuousAt_const.sub hmc.continuousAt).mul this) l hl hev
  have hEb := E_lim f (Eb f) Lf (fun p q t => (hEi p q t).2) hcEb s T (fun t ht => by
      have := (KPQ_contAt f hf s t ht).1
      unfold Eb; exact (continuousAt_const.sub hmc.continuousAt).mul this) l hl hev
  have hm : Tendsto (fun x : R2 => deriv f (x 0)) l (𝓝 (deriv f s)) := by
    have := (hmc.continuousAt (x := gpt f s)).tendsto.mono_left hl
    simpa [gpt0] using this
  have hden := (hm.pow 2).const_add 1
  have hpos : (1 : ℝ) + deriv f s ^ 2 ≠ 0 := by positivity
  -- integrated identities
  have key : ∀ x : R2, x 1 - f (x 0) ≠ 0 →
      (1 + deriv f (x 0) ^ 2) * (∫ t in (-T)..T, KP f (x 0) (x 1) t) =
        -(1 / 2 : ℝ) * (Real.log (gg f (x 0) (x 1) T) - Real.log (gg f (x 0) (x 1) (-T)))
          - (∫ t in (-T)..T, Ea f (x 0) (x 1) t)
          - deriv f (x 0) * ((∫ t in (-T)..T, kA f (x 0) (x 1) t) + ∫ t in (-T)..T, Eb f (x 0) (x 1) t) ∧
      (1 + deriv f (x 0) ^ 2) * (∫ t in (-T)..T, KQ f (x 0) (x 1) t) =
        deriv f (x 0) * (-(1 / 2 : ℝ) * (Real.log (gg f (x 0) (x 1) T) - Real.log (gg f (x 0) (x 1) (-T)))
          - (∫ t in (-T)..T, Ea f (x 0) (x 1) t))
          + ((∫ t in (-T)..T, kA f (x 0) (x 1) t) + ∫ t in (-T)..T, Eb f (x 0) (x 1) t) := by
    intro x hx
    have hg := fun t => gg_pos_of_e f (x 0) (x 1) t hx
    have cK := KPQ_cont_t f hf _ _ hg
    have cA := kA_cont f hf hfc _ _ hg
    have cEa := hcEa _ _ hx
    have cEb := hcEb _ _ hx
    have cLg : Continuous (Lg f (x 0) (x 1)) := by unfold Lg; exact cK.1.add (hfc.mul cK.2)
    rw [← Lg_int f hfd hfc _ _ _ _ hg]
    constructor
    · rw [← intervalIntegral.integral_const_mul]
      simp_rw [KP_dec]
      rw [intervalIntegral.integral_sub, intervalIntegral.integral_sub, intervalIntegral.integral_const_mul,
        intervalIntegral.integral_add]
      all_goals (apply Continuous.intervalIntegrable; fun_prop)
    · rw [← intervalIntegral.integral_const_mul]
      simp_rw [KQ_dec]
      rw [intervalIntegral.integral_add, intervalIntegral.integral_const_mul, intervalIntegral.integral_sub,
        intervalIntegral.integral_add]
      all_goals (apply Continuous.intervalIntegrable; fun_prop)
  refine ⟨_, _, (((hLg.sub hEa).sub (hm.mul (hA.add hEb))).div hden hpos).congr' ?_,
    ((((hm.mul (hLg.sub hEa)).add (hA.add hEb))).div hden hpos).congr' ?_⟩
  · filter_upwards [hev] with x hx
    have hp : (1 : ℝ) + deriv f (x 0) ^ 2 ≠ 0 := by positivity
    simp only [Pi.mul_apply, Pi.sub_apply, Pi.div_apply, Pi.add_apply]
    rw [← (key x hx).1]; field_simp
  · filter_upwards [hev] with x hx
    have hp : (1 : ℝ) + deriv f (x 0) ^ 2 ≠ 0 := by positivity
    simp only [Pi.mul_apply, Pi.sub_apply, Pi.div_apply, Pi.add_apply]
    rw [← (key x hx).2]; field_simp

end BB

open MeasureTheory Set Metric Filter Topology RoughSurfaceScattering GCD

namespace BB
open SLN DLN

lemma g0_ii (Kf : ℝ → ℝ → ℝ → ℝ) (f : ℝ → ℝ)
    (hle : ∀ p q t, t ≠ p → |Kf p q t| ≤ 1 / |p - t|)
    (hKt : ∀ σ t, t ≠ σ → ContinuousAt (Kf σ (f σ)) t)
    (W : ℝ → ℂ) (hWc : Continuous W) (H α : ℝ) (hH : 0 ≤ H) (hα0 : 0 < α)
    (hW : ∀ t τ, ‖W t - W τ‖ ≤ H * |t - τ| ^ α) (p a b : ℝ) :
    IntervalIntegrable (fun t => (W t - W p) * ((Kf p (f p) t : ℝ) : ℂ)) volume a b := by
  have hr : (-1 : ℝ) < α - 1 := by linarith
  have hii : IntervalIntegrable (fun t : ℝ => H * |t - p| ^ (α - 1)) volume a b := by
    have := (ii_abs_rpow (α - 1) hr (a - p) (b - p)).comp_sub_right p
    simp only [sub_add_cancel] at this
    exact this.const_mul _
  refine hii.mono_fun' ?_ (ae_of_all _ (fun t => ?_))
  · refine (aesm_of_contAt_ne _ p (fun t ht => ?_)).restrict
    exact ((hWc.sub continuous_const).continuousAt).mul
      (Complex.continuous_ofReal.continuousAt.comp (hKt p t ht))
  · rcases eq_or_ne t p with h | h
    · subst h; simp only [sub_self, zero_mul, norm_zero]; positivity
    have hu : 0 < |t - p| := abs_pos.2 (sub_ne_zero.2 h)
    show ‖(W t - W p) * ((Kf p (f p) t : ℝ) : ℂ)‖ ≤ H * |t - p| ^ (α - 1)
    rw [norm_mul, Complex.norm_real, Real.norm_eq_abs]
    calc ‖W t - W p‖ * |Kf p (f p) t| ≤ H * |t - p| ^ α * (1 / |p - t|) :=
          mul_le_mul (hW t p) (hle p _ t h) (abs_nonneg _) (by positivity)
      _ = H * |t - p| ^ (α - 1) := by
          rw [abs_sub_comm p t, Real.rpow_sub_one hu.ne']; field_simp

theorem priv_lim (Kf : ℝ → ℝ → ℝ → ℝ) (f : ℝ → ℝ) (hf : Continuous f)
    (hdiff : ∀ p q t, t ≠ p → |Kf p q t - Kf p (f p) t| ≤ |q - f p| / (p - t) ^ 2)
    (hle : ∀ p q t, t ≠ p → |Kf p q t| ≤ 1 / |p - t|)
    (hKt : ∀ σ t, t ≠ σ → ContinuousAt (Kf σ (f σ)) t)
    (hKx : ∀ p q, q - f p ≠ 0 → Continuous (Kf p q))
    (W : ℝ → ℂ) (hWc : Continuous W) (H α : ℝ) (hH : 0 ≤ H) (hα0 : 0 < α) (hα1 : α ≤ 1)
    (hW : ∀ t τ, ‖W t - W τ‖ ≤ H * |t - τ| ^ α) (s T : ℝ) (hT : |s| + 1 < T)
    (hKc : ∀ u, u ≠ 0 → ContinuousAt (fun σ => Kf σ (f σ) (σ + u)) s)
    (l : Filter R2) (hl : l ≤ 𝓝 (gpt f s))
    (hev : ∀ᶠ x in l, x 1 - f (x 0) ≠ 0)
    (he0 : Tendsto (fun x : R2 => x 1 - f (x 0)) l (𝓝 0))
    (hJ : ∃ L, Tendsto (fun x : R2 => ∫ t in (-T)..T, Kf (x 0) (x 1) t) l (𝓝 L)) :
    ∃ L, Tendsto (fun x : R2 => ∫ t in (-T)..T, W t * ((Kf (x 0) (x 1) t : ℝ) : ℂ)) l (𝓝 L) := by
  obtain ⟨LJ, hLJ⟩ := hJ
  have hx0 : Tendsto (fun x : R2 => x 0) l (𝓝 s) := by
    have := (c0.continuousAt (x := gpt f s)).tendsto.mono_left hl
    simpa [gpt0] using this
  set β := α / 2 with hβ
  have hβ0 : 0 < β := by positivity
  have hβ1 : β ≤ 1 / 2 := by rw [hβ]; linarith
  have hT0 : 0 ≤ T := by have := abs_nonneg s; linarith
  -- I1 → 0
  set C := H * 2 ^ (1 - β)
  have hI1 : Tendsto (fun x : R2 => ∫ t in (-T)..T,
      (W t - W (x 0)) * ((Kf (x 0) (x 1) t - Kf (x 0) (f (x 0)) t : ℝ) : ℂ)) l (𝓝 0) := by
    have hb : Tendsto (fun x : R2 => C * |x 1 - f (x 0)| ^ β *
        (2 * (|-T - x 0| + |T - x 0|) ^ β / β)) l (𝓝 (C * 0 ^ β * (2 * (|-T - s| + |T - s|) ^ β / β))) := by
      refine (tendsto_const_nhds.mul ((he0.abs.rpow_const (Or.inr hβ0.le)).congr' ?_ |>.mono_right ?_)).mul ?_
      · exact Eventually.of_forall (fun _ => rfl)
      · simp
      · refine ((((tendsto_const_nhds.sub hx0).abs.add (tendsto_const_nhds.sub hx0).abs).rpow_const
          (Or.inr hβ0.le)).const_mul 2).div_const β
    rw [Real.zero_rpow hβ0.ne', mul_zero, zero_mul] at hb
    refine squeeze_zero_norm (fun x => ?_) hb
    have := privA Kf f hdiff hle W H β hH hβ0 hβ1 T (x 0) (x 1) hT0
      (fun t => by rw [show 2 * β = α by rw [hβ]; ring]; exact hW t (x 0))
    simpa [C, mul_assoc] using this
  -- I2 continuity
  have hG := Gq_cont Kf f hle hKt W hWc H α hH hα0 hα1 hW s T hT.le hKc
  have hI2 := hG.tendsto.comp hx0
  have hWx := (hWc.continuousAt (x := s)).tendsto.comp hx0
  refine ⟨_, ((hI1.add hI2).add (hWx.mul (Complex.continuous_ofReal.continuousAt.tendsto.comp hLJ))).congr' ?_⟩
  filter_upwards [hev] with x hx
  simp only [Function.comp]
  have hK := hKx _ _ hx
  have cK : Continuous (fun t => ((Kf (x 0) (x 1) t : ℝ) : ℂ)) := Complex.continuous_ofReal.comp hK
  have i0 := g0_ii Kf f hle hKt W hWc H α hH hα0 hW (x 0) (-T) T
  have i1 : IntervalIntegrable (fun t => (W t - W (x 0)) * ((Kf (x 0) (x 1) t : ℝ) : ℂ)) volume (-T) T :=
    ((hWc.sub continuous_const).mul cK).intervalIntegrable _ _
  have i2 : IntervalIntegrable (fun t => (W t - W (x 0)) *
      ((Kf (x 0) (x 1) t - Kf (x 0) (f (x 0)) t : ℝ) : ℂ)) volume (-T) T := by
    refine (i1.sub i0).congr ?_
    intro t _
    simp only [Complex.ofReal_sub]; ring
  have i3 : IntervalIntegrable (fun t => W (x 0) * ((Kf (x 0) (x 1) t : ℝ) : ℂ)) volume (-T) T :=
    (continuous_const.mul cK).intervalIntegrable _ _
  rw [← intervalIntegral.integral_ofReal, ← intervalIntegral.integral_const_mul,
    ← intervalIntegral.integral_add i2 i0, ← intervalIntegral.integral_add (i2.add i0) i3]
  refine intervalIntegral.integral_congr (fun t _ => ?_)
  simp only [Complex.ofReal_sub]; ring

end BB

open MeasureTheory Set Metric Filter Topology RoughSurfaceScattering GCD

namespace BB
open SLN DLN

noncomputable def Nf (f : ℝ → ℝ) (k a : ℝ) (x : R2) (t : ℝ) : R2 →L[ℝ] ℂ :=
  fderiv ℝ (fun z => Gimp k a 1 z (gpt f t)) x

lemma Nf_contAt (f : ℝ → ℝ) (k : ℝ) (hk : 0 < k) (a : ℝ) (ha : ∀ t, a < f t)
    (s t : ℝ) (ht : t ≠ s) : ContinuousAt (fun x : R2 => Nf f k a x t) (gpt f s) := by
  have hne : gpt f s ≠ gpt f t := gpt_ne f _ _ (by rw [gpt0]; exact ht)
  have hw : 0 < (gpt f s - refl a (gpt f t)) 1 := by rw [refl_gpt1, gpt1]; linarith [ha s, ha t]
  have h := Dx_contAt k hk a _ _ hne hw
  have hin : Continuous fun x : R2 => (x, gpt f t) := continuous_id.prodMk continuous_const
  have h2 := ContinuousAt.comp_of_eq h hin.continuousAt rfl
  exact h2

lemma refl_gpt0 (f : ℝ → ℝ) (a : ℝ) (x : R2) (t : ℝ) :
    (x - refl a (gpt f t)) 0 = x 0 - t := by rw [refl_gpt]; simp [pt]

lemma N_local (f : ℝ → ℝ) (hf : IsBC1Alpha 1 f) (k : ℝ) (hk : 0 < k) (a : ℝ) (ha : a < finf f)
    (s T : ℝ) (hT : |s| + 2 ≤ T) :
    ∃ r > 0, ∃ CH Cd : ℝ, 0 ≤ CH ∧ 0 ≤ Cd ∧ ∀ x : R2, dist x (gpt f s) < r →
      a < x 1 ∧ |x 0 - s| < 1 ∧
      (∀ t, |t| ≤ T → x ≠ gpt f t → ‖Nf f k a x t - L0' (x - gpt f t)‖ ≤ CH) ∧
      (∀ t, T < |t| → ‖Nf f k a x t‖ ≤ Cd * (1 + |s - t|) ^ (-(3 / 2 : ℝ))) := by
  obtain ⟨Bf, hBf⟩ := hf.2.2.1
  have hBf0 : 0 ≤ Bf := le_trans (abs_nonneg _) (hBf 0)
  have hfm : ∀ t, finf f ≤ f t := finf_le f Bf hBf
  set δ := finf f - a
  have hδ : 0 < δ := by simp only [δ]; linarith
  set r := min 1 (δ / 2)
  have hr : 0 < r := lt_min one_pos (by linarith)
  set Z := 2 * T + 4 + 4 * Bf + 2 * |a|
  have hZ : 0 ≤ Z := by have := abs_nonneg s; have := abs_nonneg a; simp only [Z]; linarith
  obtain ⟨CH, hCH⟩ := H_bound k hk a δ Z hδ hZ
  obtain ⟨Cd, hCd⟩ := Gimp_offdiag_decay k hk a (Bf + 1) 1 one_pos
  refine ⟨r, hr, max CH 0, max Cd 0 * 2 ^ (3 / 2 : ℝ), le_max_right _ _, by positivity, ?_⟩
  intro x hx
  have hxs : ‖x - gpt f s‖ < r := by rwa [← dist_eq_norm]
  have hx0 : |x 0 - s| < 1 := by
    have := (comp_le (x - gpt f s)).1; simp only [PiLp.sub_apply, gpt0] at this
    linarith [min_le_left 1 (δ / 2)]
  have hx1 : |x 1 - f s| < r := by
    have := (comp_le (x - gpt f s)).2; simp only [PiLp.sub_apply, gpt1] at this; linarith
  have hr2 : r ≤ δ / 2 := min_le_right _ _
  have hr1 : r ≤ 1 := min_le_left _ _
  have hxa : a < x 1 := by linarith [(abs_le.1 hx1.le).1, hfm s]
  have hxB : x 1 ≤ Bf + 1 := by linarith [(abs_le.1 hx1.le).2, (abs_le.1 (hBf s)).2]
  have hx1a : |x 1| ≤ Bf + 1 := by
    have := abs_sub_abs_le_abs_sub (x 1) (f s); linarith [hBf s]
  refine ⟨hxa, hx0, ?_, ?_⟩
  · intro t htT hne
    have hs1 : |x 0| ≤ |s| + 1 := by have := abs_sub_abs_le_abs_sub (x 0) s; linarith
    have hft := hBf t
    have n1 : ‖x - gpt f t‖ ≤ Z := by
      refine le_trans (norm_le_coords _) ?_
      simp only [PiLp.sub_apply, gpt0, gpt1]
      have := abs_sub (x 0) t; have := abs_sub (x 1) (f t)
      simp only [Z]; linarith [abs_nonneg a]
    have n2 : ‖x - refl a (gpt f t)‖ ≤ Z := by
      refine le_trans (norm_le_coords _) ?_
      rw [refl_gpt0, refl_gpt1]
      have := abs_sub (x 0) t
      have h3 : |x 1 + f t - 2 * a| ≤ |x 1| + |f t| + 2 * |a| := by
        have := abs_sub (x 1 + f t) (2 * a); have := abs_add_le (x 1) (f t)
        rw [abs_mul, abs_two] at *; linarith
      simp only [Z]; linarith
    have n3 : δ ≤ (x - refl a (gpt f t)) 1 := by
      rw [refl_gpt1]; simp only [δ]; linarith [hfm t, (abs_le.1 hx1.le).1, hfm s]
    have hb := hCH x (gpt f t) hne n1 n2 n3
    rw [fderiv_phi0 x _ hne] at hb
    exact le_trans hb (le_max_left _ _)
  · intro t ht
    have hfar : 1 ≤ ‖x - gpt f t‖ := by
      refine le_trans ?_ (comp_le (x - gpt f t)).1
      simp only [PiLp.sub_apply, gpt0]
      have := abs_sub_abs_le_abs_sub t (x 0)
      have := abs_sub_abs_le_abs_sub (x 0) s
      rw [abs_sub_comm]; linarith
    have hy1 : a < gpt f t 1 := by rw [gpt1]; linarith [hfm t]
    have hy2 : gpt f t 1 ≤ Bf + 1 := by rw [gpt1]; linarith [(abs_le.1 (hBf t)).2]
    have hC := (hCd x (gpt f t) hxa hxB hy1 hy2 hfar 0 (by simp)).2.1
    rw [gpt0] at hC
    unfold Nf
    have hw0 : 0 ≤ (1 + |x 0 - t|) ^ (-(3 / 2 : ℝ)) := Real.rpow_nonneg (by positivity) _
    calc _ ≤ max Cd 0 * (1 + |x 0 - t|) ^ (-(3 / 2 : ℝ)) :=
          le_trans hC (mul_le_mul_of_nonneg_right (le_max_left _ _) hw0)
      _ ≤ max Cd 0 * (2 ^ (3 / 2 : ℝ) * (1 + |s - t|) ^ (-(3 / 2 : ℝ))) :=
          mul_le_mul_of_nonneg_left (decay_shift _ _ _ hx0) (le_max_right _ _)
      _ = _ := by ring

lemma clm_tendsto_basis {ι : Type*} (F : ι → (R2 →L[ℝ] ℂ)) (l : Filter ι) (c0 c1 : ℂ)
    (h0 : Tendsto (fun x => F x (EuclideanSpace.single 0 1)) l (𝓝 c0))
    (h1 : Tendsto (fun x => F x (EuclideanSpace.single 1 1)) l (𝓝 c1)) :
    ∃ L, Tendsto F l (𝓝 L) := by
  set e0 : R2 := EuclideanSpace.single 0 1
  set e1 : R2 := EuclideanSpace.single 1 1
  set L : R2 →L[ℝ] ℂ := ((EuclideanSpace.proj (0 : Fin 2) : R2 →L[ℝ] ℝ).smulRight c0) +
    ((EuclideanSpace.proj (1 : Fin 2) : R2 →L[ℝ] ℝ).smulRight c1)
  have L0e : L e0 = c0 := by simp [L, e0]
  have L1e : L e1 = c1 := by simp [L, e1]
  refine ⟨L, tendsto_iff_norm_sub_tendsto_zero.2 ?_⟩
  have hb : Tendsto (fun x => ‖(F x - L) e0‖ + ‖(F x - L) e1‖) l (𝓝 0) := by
    have a0 := (tendsto_iff_norm_sub_tendsto_zero.1 h0)
    have a1 := (tendsto_iff_norm_sub_tendsto_zero.1 h1)
    simpa [L0e, L1e] using a0.add a1
  refine squeeze_zero (fun _ => norm_nonneg _) (fun x => ?_) hb
  refine ContinuousLinearMap.opNorm_le_bound _ (by positivity) (fun v => ?_)
  have hv : v = v 0 • e0 + v 1 • e1 := by
    ext i; fin_cases i <;> simp [e0, e1]
  have hc := comp_le v
  conv_lhs => rw [hv]
  rw [map_add, map_smul, map_smul]
  refine le_trans (norm_add_le _ _) ?_
  rw [norm_smul, norm_smul, Real.norm_eq_abs, Real.norm_eq_abs]
  have := norm_nonneg ((F x - L) e0); have := norm_nonneg ((F x - L) e1)
  nlinarith [hc.1, hc.2]

end BB

open MeasureTheory Set Metric Filter Topology RoughSurfaceScattering GCD

namespace BB
open SLN DLN

lemma off_ne (f : ℝ → ℝ) (z : R2) (hz : z 1 ≠ f (z 0)) (t : ℝ) : z ≠ gpt f t := fun h => by
  apply hz; rw [h, gpt0, gpt1]

lemma off_open (f : ℝ → ℝ) (hf : Continuous f) (a : ℝ) :
    IsOpen {z : R2 | a < z 1 ∧ z 1 ≠ f (z 0)} :=
  (isOpen_lt continuous_const c1).inter (isOpen_ne_fun c1 (hf.comp c0))

set_option maxHeartbeats 1000000 in
/-- Differentiability of the single layer at any point above `a` off `Γ` (both sides). -/
lemma sl_hasF_off (f : ℝ → ℝ) (hf : IsBC1Alpha 1 f) (k : ℝ) (hk : 0 < k) (α a : ℝ)
    (ha : ∀ t, a < f t) (ψ : ℝ → ℂ) (hψ : IsBC0AlphaGam f α ψ) (x : R2) (hxa : a < x 1)
    (hxΓ : x 1 ≠ f (x 0)) :
    HasFDerivAt (singleLayer f k a 1 ψ)
      (∫ t, (ψ t * (arcDen f t : ℂ)) • fderiv ℝ (fun z => Gimp k a 1 z (gpt f t)) x) x ∧
    Integrable (fun t => (ψ t * (arcDen f t : ℂ)) • fderiv ℝ (fun z => Gimp k a 1 z (gpt f t)) x) := by
  have hf0 := hf.1.continuous
  obtain ⟨r1, hr1, C, hK⟩ := Gimp_kernel_decay_c2_upper f hf k hk a ha x hxa hxΓ
  obtain ⟨r2, hr2, hsub⟩ := Metric.isOpen_iff.1 (off_open f hf0 a) x ⟨hxa, hxΓ⟩
  set r := min r1 r2
  have hr : 0 < r := lt_min hr1 hr2
  have hzoff : ∀ z ∈ Metric.ball x r, a < z 1 ∧ z 1 ≠ f (z 0) := fun z hz =>
    hsub (Metric.ball_subset_ball (min_le_right _ _) hz)
  have hzK : ∀ z ∈ Metric.ball x r, z ∈ Metric.ball x r1 := fun z hz =>
    Metric.ball_subset_ball (min_le_left _ _) hz
  obtain ⟨B, hB⟩ := hf.2.2.2.1
  set w : ℝ → ℝ := fun t => (1 + |x 0 - t|) ^ (-(3 / 2 : ℝ)) with hw_def
  have hw0 : ∀ t, 0 ≤ w t := fun t => Real.rpow_nonneg (by positivity) _
  have hwi : Integrable w := by
    have h := integrable_one_add_norm (E := ℝ) (μ := volume) (r := 3 / 2) (by simp; norm_num)
    have h2 := h.comp_sub_left (x 0)
    simpa [w, Function.comp_def, Real.norm_eq_abs] using h2
  have hA := arcDen_le f B hB
  have hAc := arcDen_cont f hf.2.1
  set C0 := max C 0
  have hC0 : 0 ≤ C0 := le_max_right _ _
  have hCw : ∀ {v : ℝ} (t : ℝ), v ≤ C * w t → v ≤ C0 * w t := fun t h =>
    le_trans h (mul_le_mul_of_nonneg_right (le_max_left _ _) (hw0 t))
  obtain ⟨Mψ, hMψ⟩ := hψ.2.1
  set Mψ' := max Mψ 0
  have hMψ' : ∀ t, ‖ψ t‖ ≤ Mψ' := fun t => le_trans (hMψ t) (le_max_left _ _)
  have hxb : x ∈ Metric.ball x r := Metric.mem_ball_self hr
  have hw1 : ∀ z, a < z 1 → ∀ t, 0 < (z - refl a (gpt f t)) 1 := fun z hz t => by
    rw [refl_gpt1]; linarith [ha t]
  have hKc : ∀ z ∈ Metric.ball x r, Continuous (fun t => Gimp k a 1 z (gpt f t)) := fun z hz => by
    refine continuous_iff_continuousAt.2 fun t => ?_
    have h := Gimp_contAt k hk a z (gpt f t) (off_ne f z (hzoff z hz).2 t) (hw1 z (hzoff z hz).1 t)
    have hin : Continuous fun t : ℝ => (z, gpt f t) := continuous_const.prodMk (gpt_cont f hf0)
    exact h.comp (f := fun t : ℝ => (_, gpt f t)) hin.continuousAt
  have hK'c : Continuous (fun t => fderiv ℝ (fun z => Gimp k a 1 z (gpt f t)) x) := by
    refine continuous_iff_continuousAt.2 fun t => ?_
    have h := Dx_contAt k hk a x (gpt f t) (off_ne f x hxΓ t) (hw1 x hxa t)
    have hin : Continuous fun t : ℝ => (x, gpt f t) := continuous_const.prodMk (gpt_cont f hf0)
    exact h.comp (f := fun t : ℝ => (_, gpt f t)) hin.continuousAt
  have hKd : ∀ z ∈ Metric.ball x r, ∀ t, DifferentiableAt ℝ (fun z => Gimp k a 1 z (gpt f t)) z := fun z hz t => by
    have hy : a < gpt f t 1 := by rw [gpt1]; exact ha t
    have h := (Gimp_contDiffAt_offdiag k hk a z (gpt f t) (off_ne f z (hzoff z hz).2 t)
      (hzoff z hz).1 hy).differentiableAt (by norm_num)
    have hin : DifferentiableAt ℝ (fun z : R2 => (z, gpt f t)) z :=
      differentiableAt_id.prodMk (differentiableAt_const (gpt f t))
    exact h.comp z hin
  have hS := lpf_hasFDeriv (fun z t => Gimp k a 1 z (gpt f t)) ψ (arcDen f) x r hr w hwi C0 Mψ' (1 + B) hC0 (le_max_right _ _) hMψ' hA
    hψ.1 hAc hKc hK'c
    (fun z hz t => hCw t (hK z (hzK z hz) t).1.1)
    (fun z hz t => hCw t (hK z (hzK z hz) t).1.2.1)
    hKd
  refine ⟨hS, ?_⟩
  have hρAψ : Continuous fun t => ψ t * (arcDen f t : ℂ) :=
    hψ.1.mul (Complex.continuous_ofReal.comp hAc)
  refine Integrable.mono' ((hwi.const_mul C0).const_mul (Mψ' * (1 + B)))
    ((hρAψ.smul hK'c).aestronglyMeasurable) (Filter.Eventually.of_forall fun t => ?_)
  refine le_trans (smul_norm' _ _) ?_
  rw [norm_mul, Complex.norm_real, Real.norm_of_nonneg (hA t).1]
  exact mul_le_mul (mul_le_mul (hMψ' t) (hA t).2 (hA t).1 (le_max_right _ _))
    (hCw t (hK x (hzK x hxb) t).1.2.1) (norm_nonneg _)
    (mul_nonneg (le_max_right _ _) (by linarith [(hA t).1, (hA t).2]))

end BB

open MeasureTheory Set Metric Filter Topology RoughSurfaceScattering GCD

namespace BB
open SLN DLN

lemma W_hol (f : ℝ → ℝ) (hfd : Differentiable ℝ f) (B Lf : ℝ) (hB : ∀ t, |deriv f t| ≤ B)
    (hL : ∀ s t, |deriv f s - deriv f t| ≤ Lf * |s - t|) (ψ : ℝ → ℂ) (M Hψ α : ℝ)
    (hM : ∀ t, ‖ψ t‖ ≤ M) (hHψ : 0 ≤ Hψ) (hψH : ∀ s t, ‖ψ s - ψ t‖ ≤ Hψ * ‖gpt f s - gpt f t‖ ^ α)
    (hα0 : 0 < α) (hα1 : α ≤ 1) :
    ∃ H, 0 ≤ H ∧ ∀ t τ, ‖ψ t * (arcDen f t : ℂ) - ψ τ * (arcDen f τ : ℂ)‖ ≤ H * |t - τ| ^ α := by
  have hB0 : 0 ≤ B := le_trans (abs_nonneg _) (hB 0)
  have hLf : 0 ≤ Lf := Lf_nonneg hL
  have hM0 : 0 ≤ M := le_trans (norm_nonneg _) (hM 0)
  refine ⟨Hψ * (1 + B) ^ α * (1 + B) + M * ((2 + 2 * B) ^ (1 - α) * Lf ^ α), by positivity, ?_⟩
  intro t τ
  have hu := abs_nonneg (t - τ)
  have hg : ‖gpt f t - gpt f τ‖ ≤ (1 + B) * |t - τ| := by
    refine le_trans (norm_le_coords _) ?_
    simp only [PiLp.sub_apply, gpt0, gpt1]
    have := lip_of_deriv f hfd B hB t τ; linarith
  have hga : ‖gpt f t - gpt f τ‖ ^ α ≤ (1 + B) ^ α * |t - τ| ^ α := by
    rw [← Real.mul_rpow (by positivity) hu]
    exact Real.rpow_le_rpow (norm_nonneg _) hg hα0.le
  have hρ : |arcDen f t - arcDen f τ| ≤ (2 + 2 * B) ^ (1 - α) * Lf ^ α * |t - τ| ^ α := by
    have h1 : |arcDen f t - arcDen f τ| ≤ 2 + 2 * B := by
      have := arcDen_le f B hB t; have := arcDen_le f B hB τ
      rw [abs_le]; constructor <;> linarith
    have h2 : |arcDen f t - arcDen f τ| ≤ Lf * |t - τ| := le_trans (arcDen_lip f t τ) (hL t τ)
    have := min_interp _ _ _ α (abs_nonneg _) h1 h2 hα0.le hα1
    rw [Real.mul_rpow hLf hu, ← mul_assoc] at this; exact this
  have hat := arcDen_le f B hB t
  have e : ψ t * (arcDen f t : ℂ) - ψ τ * (arcDen f τ : ℂ) =
      (ψ t - ψ τ) * (arcDen f t : ℂ) + ψ τ * ((arcDen f t - arcDen f τ : ℝ) : ℂ) := by
    push_cast; ring
  rw [e]
  refine le_trans (norm_add_le _ _) ?_
  rw [norm_mul, norm_mul, Complex.norm_real, Complex.norm_real, Real.norm_of_nonneg hat.1,
    Real.norm_eq_abs]
  have hpa := Real.rpow_nonneg hu α
  have k1 : ‖ψ t - ψ τ‖ * arcDen f t ≤ Hψ * ((1 + B) ^ α * |t - τ| ^ α) * (1 + B) :=
    mul_le_mul (le_trans (hψH t τ) (mul_le_mul_of_nonneg_left hga hHψ)) hat.2 hat.1 (by positivity)
  have k2 : ‖ψ τ‖ * |arcDen f t - arcDen f τ| ≤ M * ((2 + 2 * B) ^ (1 - α) * Lf ^ α * |t - τ| ^ α) :=
    mul_le_mul (hM τ) hρ (abs_nonneg _) hM0
  calc _ ≤ Hψ * ((1 + B) ^ α * |t - τ| ^ α) * (1 + B) +
        M * ((2 + 2 * B) ^ (1 - α) * Lf ^ α * |t - τ| ^ α) := add_le_add k1 k2
    _ = _ := by ring

lemma K_shift_cont (f : ℝ → ℝ) (hf : Continuous f) (s u : ℝ) (hu : u ≠ 0) :
    ContinuousAt (fun σ => KP f σ (f σ) (σ + u)) s ∧
    ContinuousAt (fun σ => KQ f σ (f σ) (σ + u)) s := by
  have hg : gg f s (f s) (s + u) ≠ 0 := by
    unfold gg; have h1 := sq_pos_of_ne_zero hu
    have h2 : (s - (s + u)) ^ 2 = u ^ 2 := by ring
    have h3 := sq_nonneg (f s - f (s + u))
    rw [h2]; exact (by linarith : (0:ℝ) < u ^ 2 + (f s - f (s + u)) ^ 2).ne'
  unfold KP KQ
  unfold gg at hg ⊢
  exact ⟨ContinuousAt.div (by fun_prop) (by fun_prop) hg, ContinuousAt.div (by fun_prop) (by fun_prop) hg⟩

theorem lap_lim (f : ℝ → ℝ) (hfd : Differentiable ℝ f) (hfc : Continuous (deriv f)) (B Lf : ℝ)
    (hB : ∀ t, |deriv f t| ≤ B) (hL : ∀ s t, |deriv f s - deriv f t| ≤ Lf * |s - t|)
    (W : ℝ → ℂ) (hWc : Continuous W) (H α : ℝ) (hH : 0 ≤ H) (hα0 : 0 < α) (hα1 : α ≤ 1)
    (hW : ∀ t τ, ‖W t - W τ‖ ≤ H * |t - τ| ^ α) (s T : ℝ) (hT : |s| + 1 < T)
    (l : Filter R2) [l.IsCountablyGenerated] (hl : l ≤ 𝓝 (gpt f s))
    (he : Tendsto (fun x : R2 => x 1 - f (x 0)) l (𝓝[>] 0)) (v : R2) :
    ∃ L, Tendsto (fun x : R2 => ∫ t in (-T)..T, W t * L0' (x - gpt f t) v) l (𝓝 L) := by
  have hf := hfd.continuous
  have he' : Tendsto (fun x : R2 => x 1 - f (x 0)) l (if (1 : ℝ) = 1 then 𝓝[>] 0 else 𝓝[<] 0) := by
    rw [if_pos rfl]; exact he
  obtain ⟨LP, LQ, hJP, hJQ⟩ := J_lim f hfd hfc B Lf hB hL s T hT l hl 1 (Or.inl rfl) he'
  have hev := ev_ne f l 1 (Or.inl rfl) he'
  have he0 := he.mono_right nhdsWithin_le_nhds
  obtain ⟨LP', hP⟩ := priv_lim (KP f) f hf (KP_diff f) (fun p q t ht => KP_le f p q t ht)
    (fun σ t ht => (KPQ_contAt_t f hf σ (f σ) t ht).1)
    (fun p q hq => (KPQ_cont_t f hf p q (fun t => gg_pos_of_e f p q t hq)).1)
    W hWc H α hH hα0 hα1 hW s T hT (fun u hu => (K_shift_cont f hf s u hu).1) l hl hev he0 ⟨LP, hJP⟩
  obtain ⟨LQ', hQ⟩ := priv_lim (KQ f) f hf (KQ_diff f) (fun p q t ht => KQ_le f p q t ht)
    (fun σ t ht => (KPQ_contAt_t f hf σ (f σ) t ht).2)
    (fun p q hq => (KPQ_cont_t f hf p q (fun t => gg_pos_of_e f p q t hq)).2)
    W hWc H α hH hα0 hα1 hW s T hT (fun u hu => (K_shift_cont f hf s u hu).2) l hl hev he0 ⟨LQ, hJQ⟩
  refine ⟨_, (((hP.const_mul ((v 0 : ℝ) : ℂ)).add (hQ.const_mul ((v 1 : ℝ) : ℂ))).const_mul
    (-(1 / (2 * Real.pi)) : ℂ)).congr' ?_⟩
  filter_upwards [hev] with x hx
  have hg := fun t => gg_pos_of_e f (x 0) (x 1) t hx
  have cK := KPQ_cont_t f hf _ _ hg
  have cP : Continuous fun t => W t * ((KP f (x 0) (x 1) t : ℝ) : ℂ) :=
    hWc.mul (Complex.continuous_ofReal.comp cK.1)
  have cQ : Continuous fun t => W t * ((KQ f (x 0) (x 1) t : ℝ) : ℂ) :=
    hWc.mul (Complex.continuous_ofReal.comp cK.2)
  have hpt : ∀ t, W t * L0' (x - gpt f t) v = (-(1 / (2 * Real.pi)) : ℂ) *
      (((v 0 : ℝ) : ℂ) * (W t * ((KP f (x 0) (x 1) t : ℝ) : ℂ)) +
        ((v 1 : ℝ) : ℂ) * (W t * ((KQ f (x 0) (x 1) t : ℝ) : ℂ))) := fun t => by
    rw [L0'_apply, gg_eq]
    simp only [PiLp.sub_apply, gpt0, gpt1, KP, KQ]
    push_cast; ring
  simp_rw [hpt]
  rw [intervalIntegral.integral_const_mul, intervalIntegral.integral_add
    ((cP.const_mul _).intervalIntegrable _ _) ((cQ.const_mul _).intervalIntegrable _ _),
    intervalIntegral.integral_const_mul, intervalIntegral.integral_const_mul]

end BB

open MeasureTheory Set Metric Filter Topology RoughSurfaceScattering GCD

namespace BB
open SLN DLN

lemma L0'v_cont (f : ℝ → ℝ) (hf : Continuous f) (x : R2) (hx : ∀ t, 0 < gg f (x 0) (x 1) t) (v : R2) :
    Continuous fun t => L0' (x - gpt f t) v := by
  have e : (fun t => L0' (x - gpt f t) v) = fun t =>
      (((-(1 / (2 * Real.pi)) * (((x 0 - t) * v 0 + (x 1 - f t) * v 1) / gg f (x 0) (x 1) t)) : ℝ) : ℂ) := by
    funext t; rw [L0'_apply, gg_eq]; simp only [PiLp.sub_apply, gpt0, gpt1]
  rw [e]
  exact Complex.continuous_ofReal.comp (continuous_const.mul ((by fun_prop : Continuous fun t =>
    (x 0 - t) * v 0 + (x 1 - f t) * v 1).div (gg_cont f _ _ hf) (fun t => (hx t).ne')))

lemma L0'v_contAt (f : ℝ → ℝ) (y z : R2) (hne : z ≠ y) (v : R2) :
    ContinuousAt (fun x : R2 => L0' (x - y) v) z := by
  have e : (fun x : R2 => L0' (x - y) v) = fun x =>
      (((-(1 / (2 * Real.pi)) * (((x - y) 0 * v 0 + (x - y) 1 * v 1) / ‖x - y‖ ^ 2)) : ℝ) : ℂ) := by
    funext x; rw [L0'_apply]
  rw [e]
  have h0 : Continuous fun x : R2 => (x - y) 0 := c0.comp (continuous_sub_right y)
  have h1 : Continuous fun x : R2 => (x - y) 1 := c1.comp (continuous_sub_right y)
  have hn : Continuous fun x : R2 => ‖x - y‖ ^ 2 := ((continuous_sub_right y).norm).pow 2
  have hz : ‖z - y‖ ^ 2 ≠ 0 := pow_ne_zero 2 (norm_ne_zero_iff.2 (sub_ne_zero.2 hne))
  exact Complex.continuous_ofReal.continuousAt.comp (continuousAt_const.mul
    (ContinuousAt.div (((h0.mul continuous_const).add (h1.mul continuous_const)).continuousAt)
      hn.continuousAt hz))

theorem sl_grad_lim (f : ℝ → ℝ) (hf : IsBC1Alpha 1 f) (k : ℝ) (hk : 0 < k) (α : ℝ) (hα0 : 0 < α)
    (hα1 : α < 1) (a : ℝ) (ha : ∀ t, a < f t) (haf : a < finf f) (ψ : ℝ → ℂ)
    (hψ : IsBC0AlphaGam f α ψ) (s : ℝ) :
    ∃ L, Tendsto (fun x => fderiv ℝ (fun y => singleLayer f k a 1 ψ y) x)
      (𝓝[Dplus f] (gpt f s)) (𝓝 L) := by
  set l := 𝓝[Dplus f] (gpt f s)
  have hl : l ≤ 𝓝 (gpt f s) := nhdsWithin_le_nhds
  have hfd := hf.1
  have hfc := hf.2.1
  have hf0 := hfd.continuous
  obtain ⟨B, hB⟩ := hf.2.2.2.1
  obtain ⟨Lf, hL1⟩ := hf.2.2.2.2
  have hL : ∀ s t, |deriv f s - deriv f t| ≤ Lf * |s - t| := fun s t => by
    simpa [Real.rpow_one] using hL1 s t
  have hB0 : 0 ≤ B := le_trans (abs_nonneg _) (hB 0)
  set T := |s| + 2
  have hT : |s| + 1 < T := by simp only [T]; linarith
  obtain ⟨r, hr, CH, Cd, hCH0, hCd0, hloc⟩ := N_local f hf k hk a haf s T le_rfl
  set M := holderNorm0 f α ψ
  have hM0 : 0 ≤ M := le_trans (norm_nonneg _) (hn_sup hψ 0)
  set Wt : ℝ → ℂ := fun t => ψ t * (arcDen f t : ℂ) with hWt
  have hWb : ∀ t, ‖Wt t‖ ≤ (1 + B) * M := fun t => by
    simp only [Wt]; rw [norm_mul, Complex.norm_real, Real.norm_of_nonneg (arcDen_le f B hB t).1]
    rw [mul_comm (1 + B)]
    exact mul_le_mul (hn_sup hψ t) (arcDen_le f B hB t).2 (arcDen_le f B hB t).1 hM0
  have hWc : Continuous Wt := hψ.1.mul (Complex.continuous_ofReal.comp (arcDen_cont f hfc))
  obtain ⟨H, hH, hW⟩ := W_hol f hfd B Lf hB hL ψ M M α (hn_sup hψ) hM0 (hn_hol hα0 hψ) hα0 hα1.le
  have he : Tendsto (fun x : R2 => x 1 - f (x 0)) l (𝓝[>] 0) := by
    refine tendsto_nhdsWithin_iff.2 ⟨?_, ?_⟩
    · have hc : Continuous (fun x : R2 => x 1 - f (x 0)) := c1.sub (hf0.comp c0)
      have := (hc.continuousAt (x := gpt f s)).tendsto.mono_left hl
      simpa [gpt0, gpt1] using this
    · filter_upwards [self_mem_nhdsWithin] with x hx
      show 0 < x 1 - f (x 0)
      have : f (x 0) < x 1 := hx
      linarith
  have hev : ∀ᶠ x in l, x ∈ Dplus f ∧ dist x (gpt f s) < r := by
    filter_upwards [self_mem_nhdsWithin, hl (Metric.ball_mem_nhds _ hr)] with x hx hx2
    exact ⟨hx, hx2⟩
  have hgpos : ∀ x ∈ Dplus f, ∀ t, 0 < gg f (x 0) (x 1) t := fun x hx t => by
    have : f (x 0) < x 1 := hx
    exact gg_pos_of_e f _ _ t (by linarith)
  have hxne : ∀ x ∈ Dplus f, ∀ t, x ≠ gpt f t := fun x hx t heq => by
    have := hgpos x hx t
    rw [← gg_eq, heq, sub_self, norm_zero] at this; simp at this
  suffices hv : ∀ v : R2, ∃ c, Tendsto (fun x => fderiv ℝ (fun y => singleLayer f k a 1 ψ y) x v) l (𝓝 c) by
    obtain ⟨c0', h0⟩ := hv (EuclideanSpace.single 0 1)
    obtain ⟨c1', h1⟩ := hv (EuclideanSpace.single 1 1)
    exact clm_tendsto_basis _ l c0' c1' h0 h1
  intro v
  obtain ⟨LA, hA⟩ := lap_lim f hfd hfc B Lf hB hL Wt hWc H α hH hα0 hα1.le hW s T hT l hl he v
  set R : R2 → ℝ → ℂ := fun x t => Wt t * Nf f k a x t v -
    (Icc (-T) T).indicator (fun t => Wt t * L0' (x - gpt f t) v) t with hR
  have hRlim : Tendsto (fun x => ∫ t, R x t) l (𝓝 (∫ t, R (gpt f s) t)) := by
    refine tendsto_integral_filter_of_dominated_convergence
      (fun t => (1 + B) * M * ‖v‖ * domD s T CH Cd t) ?_ ?_ ((domD_int s T CH Cd).const_mul _) ?_
    · filter_upwards [hev] with x hx
      obtain ⟨_, hFi⟩ := sl_hasF f hf k hk α a haf ψ hψ x hx.1
      have h1 := (hFi.apply_continuousLinearMap v).aestronglyMeasurable
      have h2 : AEStronglyMeasurable (fun t => Wt t * Nf f k a x t v) volume :=
        h1.congr (Eventually.of_forall fun t => by
          simp only [ContinuousLinearMap.smul_apply, smul_eq_mul, Nf, Wt])
      exact h2.sub ((hWc.mul (L0'v_cont f hf0 x (hgpos x hx.1) v)).aestronglyMeasurable.indicator
        measurableSet_Icc)
    · filter_upwards [hev] with x hx
      obtain ⟨_, _, hin, hout⟩ := hloc x hx.2
      refine Eventually.of_forall (fun t => ?_)
      have hd0 : 0 ≤ (1 + |s - t|) ^ (-(3 / 2 : ℝ)) := Real.rpow_nonneg (by positivity) _
      by_cases ht : t ∈ Icc (-T) T
      · have hR' : R x t = Wt t * (Nf f k a x t - L0' (x - gpt f t)) v := by
          simp only [R, indicator_of_mem ht, ContinuousLinearMap.sub_apply]; ring
        rw [hR', norm_mul]
        have hb := hin t (abs_le.2 ht) (hxne x hx.1 t)
        have h3 : ‖(Nf f k a x t - L0' (x - gpt f t)) v‖ ≤ CH * ‖v‖ :=
          le_trans (ContinuousLinearMap.le_opNorm _ _) (mul_le_mul_of_nonneg_right hb (norm_nonneg _))
        have h4 : CH ≤ domD s T CH Cd t := by
          simp only [domD, indicator_of_mem ht]; nlinarith
        calc ‖Wt t‖ * ‖(Nf f k a x t - L0' (x - gpt f t)) v‖ ≤ ((1 + B) * M) * (CH * ‖v‖) :=
              mul_le_mul (hWb t) h3 (norm_nonneg _) (by positivity)
          _ ≤ (1 + B) * M * ‖v‖ * domD s T CH Cd t := by
              have := mul_le_mul_of_nonneg_left h4 (by positivity : 0 ≤ (1 + B) * M * ‖v‖)
              nlinarith
      · have hR' : R x t = Wt t * Nf f k a x t v := by simp only [R, indicator_of_notMem ht, sub_zero]
        have htT : T < |t| := by
          by_contra hc; push_neg at hc; exact ht (abs_le.1 hc)
        rw [hR', norm_mul]
        have hb := hout t htT
        have h3 : ‖Nf f k a x t v‖ ≤ Cd * (1 + |s - t|) ^ (-(3 / 2 : ℝ)) * ‖v‖ :=
          le_trans (ContinuousLinearMap.le_opNorm _ _) (mul_le_mul_of_nonneg_right hb (norm_nonneg _))
        have h4 : Cd * (1 + |s - t|) ^ (-(3 / 2 : ℝ)) ≤ domD s T CH Cd t := by
          simp only [domD, indicator_of_notMem ht]; linarith
        calc ‖Wt t‖ * ‖Nf f k a x t v‖ ≤ ((1 + B) * M) * (Cd * (1 + |s - t|) ^ (-(3 / 2 : ℝ)) * ‖v‖) :=
              mul_le_mul (hWb t) h3 (norm_nonneg _) (by positivity)
          _ ≤ (1 + B) * M * ‖v‖ * domD s T CH Cd t := by
              have := mul_le_mul_of_nonneg_left h4 (by positivity : 0 ≤ (1 + B) * M * ‖v‖)
              nlinarith
    · have hae : ∀ᵐ t : ℝ, t ≠ s := ae_iff.2 (by simp)
      filter_upwards [hae] with t ht
      have hN := ((Nf_contAt f k hk a ha s t ht).clm_apply (continuousAt_const : ContinuousAt (fun _ : R2 => v) (gpt f s))).tendsto.mono_left hl
      have hne : gpt f s ≠ gpt f t := gpt_ne f _ _ (by rw [gpt0]; exact ht)
      have hL0 := (L0'v_contAt f (gpt f t) (gpt f s) hne v).tendsto.mono_left hl
      by_cases hti : t ∈ Icc (-T) T
      · simp only [R, indicator_of_mem hti]
        exact (hN.const_mul (Wt t)).sub (hL0.const_mul (Wt t))
      · simp only [R, indicator_of_notMem hti, sub_zero]
        exact hN.const_mul (Wt t)
  refine ⟨_, (hRlim.add hA).congr' ?_⟩
  filter_upwards [hev] with x hx
  obtain ⟨hF, hFi⟩ := sl_hasF f hf k hk α a haf ψ hψ x hx.1
  have hfd' : fderiv ℝ (fun y => singleLayer f k a 1 ψ y) x =
      ∫ t, (ψ t * (arcDen f t : ℂ)) • fderiv ℝ (fun z => Gimp k a 1 z (gpt f t)) x := hF.fderiv
  rw [hfd', ContinuousLinearMap.integral_apply hFi v]
  have hFv := hFi.apply_continuousLinearMap v
  have hind : Integrable ((Icc (-T) T).indicator (fun t => Wt t * L0' (x - gpt f t) v)) :=
    (integrable_indicator_iff measurableSet_Icc).2
      ((hWc.mul (L0'v_cont f hf0 x (hgpos x hx.1) v)).integrableOn_Icc)
  have hFv' : Integrable (fun t => Wt t * Nf f k a x t v) :=
    hFv.congr (Eventually.of_forall fun t => by
      simp only [ContinuousLinearMap.smul_apply, smul_eq_mul, Nf, Wt])
  have e1 : ∫ t, R x t = (∫ t, Wt t * Nf f k a x t v) -
      ∫ t, (Icc (-T) T).indicator (fun t => Wt t * L0' (x - gpt f t) v) t :=
    integral_sub hFv' hind
  have e2 : ∫ t, (Icc (-T) T).indicator (fun t => Wt t * L0' (x - gpt f t) v) t =
      ∫ t in (-T)..T, Wt t * L0' (x - gpt f t) v := by
    rw [MeasureTheory.integral_indicator measurableSet_Icc, integral_Icc_eq_integral_Ioc,
      ← intervalIntegral.integral_of_le (by have := abs_nonneg s; simp only [T]; linarith)]
  have e3 : ∫ t, ((ψ t * (arcDen f t : ℂ)) • fderiv ℝ (fun z => Gimp k a 1 z (gpt f t)) x) v =
      ∫ t, Wt t * Nf f k a x t v := by
    congr 1
  rw [e3, e1, e2]; ring

end BB

open MeasureTheory Set Metric Filter Topology RoughSurfaceScattering GCD

namespace BB
open SLN DLN

theorem lap_lim_s (f : ℝ → ℝ) (hfd : Differentiable ℝ f) (hfc : Continuous (deriv f)) (B Lf : ℝ)
    (hB : ∀ t, |deriv f t| ≤ B) (hL : ∀ s t, |deriv f s - deriv f t| ≤ Lf * |s - t|)
    (W : ℝ → ℂ) (hWc : Continuous W) (H α : ℝ) (hH : 0 ≤ H) (hα0 : 0 < α) (hα1 : α ≤ 1)
    (hW : ∀ t τ, ‖W t - W τ‖ ≤ H * |t - τ| ^ α) (s T : ℝ) (hT : |s| + 1 < T)
    (l : Filter R2) [l.IsCountablyGenerated] (hl : l ≤ 𝓝 (gpt f s))
    (σ : ℝ) (hσ : σ = 1 ∨ σ = -1)
    (he' : Tendsto (fun x : R2 => x 1 - f (x 0)) l (if σ = 1 then 𝓝[>] 0 else 𝓝[<] 0)) (v : R2) :
    ∃ L, Tendsto (fun x : R2 => ∫ t in (-T)..T, W t * L0' (x - gpt f t) v) l (𝓝 L) := by
  have hf := hfd.continuous
  obtain ⟨LP, LQ, hJP, hJQ⟩ := J_lim f hfd hfc B Lf hB hL s T hT l hl σ hσ he'
  have hev := ev_ne f l σ hσ he'
  have he0 : Tendsto (fun x : R2 => x 1 - f (x 0)) l (𝓝 0) := by
    split_ifs at he' <;> exact he'.mono_right nhdsWithin_le_nhds
  obtain ⟨LP', hP⟩ := priv_lim (KP f) f hf (KP_diff f) (fun p q t ht => KP_le f p q t ht)
    (fun σ t ht => (KPQ_contAt_t f hf σ (f σ) t ht).1)
    (fun p q hq => (KPQ_cont_t f hf p q (fun t => gg_pos_of_e f p q t hq)).1)
    W hWc H α hH hα0 hα1 hW s T hT (fun u hu => (K_shift_cont f hf s u hu).1) l hl hev he0 ⟨LP, hJP⟩
  obtain ⟨LQ', hQ⟩ := priv_lim (KQ f) f hf (KQ_diff f) (fun p q t ht => KQ_le f p q t ht)
    (fun σ t ht => (KPQ_contAt_t f hf σ (f σ) t ht).2)
    (fun p q hq => (KPQ_cont_t f hf p q (fun t => gg_pos_of_e f p q t hq)).2)
    W hWc H α hH hα0 hα1 hW s T hT (fun u hu => (K_shift_cont f hf s u hu).2) l hl hev he0 ⟨LQ, hJQ⟩
  refine ⟨_, (((hP.const_mul ((v 0 : ℝ) : ℂ)).add (hQ.const_mul ((v 1 : ℝ) : ℂ))).const_mul
    (-(1 / (2 * Real.pi)) : ℂ)).congr' ?_⟩
  filter_upwards [hev] with x hx
  have hg := fun t => gg_pos_of_e f (x 0) (x 1) t hx
  have cK := KPQ_cont_t f hf _ _ hg
  have cP : Continuous fun t => W t * ((KP f (x 0) (x 1) t : ℝ) : ℂ) :=
    hWc.mul (Complex.continuous_ofReal.comp cK.1)
  have cQ : Continuous fun t => W t * ((KQ f (x 0) (x 1) t : ℝ) : ℂ) :=
    hWc.mul (Complex.continuous_ofReal.comp cK.2)
  have hpt : ∀ t, W t * L0' (x - gpt f t) v = (-(1 / (2 * Real.pi)) : ℂ) *
      (((v 0 : ℝ) : ℂ) * (W t * ((KP f (x 0) (x 1) t : ℝ) : ℂ)) +
        ((v 1 : ℝ) : ℂ) * (W t * ((KQ f (x 0) (x 1) t : ℝ) : ℂ))) := fun t => by
    rw [L0'_apply, gg_eq]
    simp only [PiLp.sub_apply, gpt0, gpt1, KP, KQ]
    push_cast; ring
  simp_rw [hpt]
  rw [intervalIntegral.integral_const_mul, intervalIntegral.integral_add
    ((cP.const_mul _).intervalIntegrable _ _) ((cQ.const_mul _).intervalIntegrable _ _),
    intervalIntegral.integral_const_mul, intervalIntegral.integral_const_mul]

theorem sl_grad_lim_m (f : ℝ → ℝ) (hf : IsBC1Alpha 1 f) (k : ℝ) (hk : 0 < k) (α : ℝ) (hα0 : 0 < α)
    (hα1 : α < 1) (a : ℝ) (ha : ∀ t, a < f t) (haf : a < finf f) (ψ : ℝ → ℂ)
    (hψ : IsBC0AlphaGam f α ψ) (s : ℝ) :
    ∃ L, Tendsto (fun x => fderiv ℝ (fun y => singleLayer f k a 1 ψ y) x)
      (𝓝[Dminus f] (gpt f s)) (𝓝 L) := by
  set l := 𝓝[Dminus f] (gpt f s)
  have hl : l ≤ 𝓝 (gpt f s) := nhdsWithin_le_nhds
  have hfd := hf.1
  have hfc := hf.2.1
  have hf0 := hfd.continuous
  obtain ⟨B, hB⟩ := hf.2.2.2.1
  obtain ⟨Lf, hL1⟩ := hf.2.2.2.2
  have hL : ∀ s t, |deriv f s - deriv f t| ≤ Lf * |s - t| := fun s t => by
    simpa [Real.rpow_one] using hL1 s t
  have hB0 : 0 ≤ B := le_trans (abs_nonneg _) (hB 0)
  set T := |s| + 2
  have hT : |s| + 1 < T := by simp only [T]; linarith
  obtain ⟨r, hr, CH, Cd, hCH0, hCd0, hloc⟩ := N_local f hf k hk a haf s T le_rfl
  set M := holderNorm0 f α ψ
  have hM0 : 0 ≤ M := le_trans (norm_nonneg _) (hn_sup hψ 0)
  set Wt : ℝ → ℂ := fun t => ψ t * (arcDen f t : ℂ) with hWt
  have hWb : ∀ t, ‖Wt t‖ ≤ (1 + B) * M := fun t => by
    simp only [Wt]; rw [norm_mul, Complex.norm_real, Real.norm_of_nonneg (arcDen_le f B hB t).1]
    rw [mul_comm (1 + B)]
    exact mul_le_mul (hn_sup hψ t) (arcDen_le f B hB t).2 (arcDen_le f B hB t).1 hM0
  have hWc : Continuous Wt := hψ.1.mul (Complex.continuous_ofReal.comp (arcDen_cont f hfc))
  obtain ⟨H, hH, hW⟩ := W_hol f hfd B Lf hB hL ψ M M α (hn_sup hψ) hM0 (hn_hol hα0 hψ) hα0 hα1.le
  have he' : Tendsto (fun x : R2 => x 1 - f (x 0)) l (if (-1 : ℝ) = 1 then 𝓝[>] 0 else 𝓝[<] 0) := by
    rw [if_neg (by norm_num)]; exact e_tendsto_neg f hf0 s
  have hev : ∀ᶠ x in l, x ∈ Dminus f ∧ dist x (gpt f s) < r := by
    filter_upwards [self_mem_nhdsWithin, hl (Metric.ball_mem_nhds _ hr)] with x hx hx2
    exact ⟨hx, hx2⟩
  have hgpos : ∀ x ∈ Dminus f, ∀ t, 0 < gg f (x 0) (x 1) t := fun x hx t => by
    have : x 1 < f (x 0) := hx
    exact gg_pos_of_e f _ _ t (by linarith)
  have hxne : ∀ x ∈ Dminus f, ∀ t, x ≠ gpt f t := fun x hx t heq => by
    have := hgpos x hx t
    rw [← gg_eq, heq, sub_self, norm_zero] at this; simp at this
  suffices hv : ∀ v : R2, ∃ c, Tendsto (fun x => fderiv ℝ (fun y => singleLayer f k a 1 ψ y) x v) l (𝓝 c) by
    obtain ⟨c0', h0⟩ := hv (EuclideanSpace.single 0 1)
    obtain ⟨c1', h1⟩ := hv (EuclideanSpace.single 1 1)
    exact clm_tendsto_basis _ l c0' c1' h0 h1
  intro v
  obtain ⟨LA, hA⟩ := lap_lim_s f hfd hfc B Lf hB hL Wt hWc H α hH hα0 hα1.le hW s T hT l hl (-1) (Or.inr rfl) he' v
  set R : R2 → ℝ → ℂ := fun x t => Wt t * Nf f k a x t v -
    (Icc (-T) T).indicator (fun t => Wt t * L0' (x - gpt f t) v) t with hR
  have hRlim : Tendsto (fun x => ∫ t, R x t) l (𝓝 (∫ t, R (gpt f s) t)) := by
    refine tendsto_integral_filter_of_dominated_convergence
      (fun t => (1 + B) * M * ‖v‖ * domD s T CH Cd t) ?_ ?_ ((domD_int s T CH Cd).const_mul _) ?_
    · filter_upwards [hev] with x hx
      obtain ⟨_, hFi⟩ := sl_hasF_off f hf k hk α a ha ψ hψ x (hloc x hx.2).1 (ne_of_lt (show x 1 < f (x 0) from hx.1))
      have h1 := (hFi.apply_continuousLinearMap v).aestronglyMeasurable
      have h2 : AEStronglyMeasurable (fun t => Wt t * Nf f k a x t v) volume :=
        h1.congr (Eventually.of_forall fun t => by
          simp only [ContinuousLinearMap.smul_apply, smul_eq_mul, Nf, Wt])
      exact h2.sub ((hWc.mul (L0'v_cont f hf0 x (hgpos x hx.1) v)).aestronglyMeasurable.indicator
        measurableSet_Icc)
    · filter_upwards [hev] with x hx
      obtain ⟨_, _, hin, hout⟩ := hloc x hx.2
      refine Eventually.of_forall (fun t => ?_)
      have hd0 : 0 ≤ (1 + |s - t|) ^ (-(3 / 2 : ℝ)) := Real.rpow_nonneg (by positivity) _
      by_cases ht : t ∈ Icc (-T) T
      · have hR' : R x t = Wt t * (Nf f k a x t - L0' (x - gpt f t)) v := by
          simp only [R, indicator_of_mem ht, ContinuousLinearMap.sub_apply]; ring
        rw [hR', norm_mul]
        have hb := hin t (abs_le.2 ht) (hxne x hx.1 t)
        have h3 : ‖(Nf f k a x t - L0' (x - gpt f t)) v‖ ≤ CH * ‖v‖ :=
          le_trans (ContinuousLinearMap.le_opNorm _ _) (mul_le_mul_of_nonneg_right hb (norm_nonneg _))
        have h4 : CH ≤ domD s T CH Cd t := by
          simp only [domD, indicator_of_mem ht]; nlinarith
        calc ‖Wt t‖ * ‖(Nf f k a x t - L0' (x - gpt f t)) v‖ ≤ ((1 + B) * M) * (CH * ‖v‖) :=
              mul_le_mul (hWb t) h3 (norm_nonneg _) (by positivity)
          _ ≤ (1 + B) * M * ‖v‖ * domD s T CH Cd t := by
              have := mul_le_mul_of_nonneg_left h4 (by positivity : 0 ≤ (1 + B) * M * ‖v‖)
              nlinarith
      · have hR' : R x t = Wt t * Nf f k a x t v := by simp only [R, indicator_of_notMem ht, sub_zero]
        have htT : T < |t| := by
          by_contra hc; push_neg at hc; exact ht (abs_le.1 hc)
        rw [hR', norm_mul]
        have hb := hout t htT
        have h3 : ‖Nf f k a x t v‖ ≤ Cd * (1 + |s - t|) ^ (-(3 / 2 : ℝ)) * ‖v‖ :=
          le_trans (ContinuousLinearMap.le_opNorm _ _) (mul_le_mul_of_nonneg_right hb (norm_nonneg _))
        have h4 : Cd * (1 + |s - t|) ^ (-(3 / 2 : ℝ)) ≤ domD s T CH Cd t := by
          simp only [domD, indicator_of_notMem ht]; linarith
        calc ‖Wt t‖ * ‖Nf f k a x t v‖ ≤ ((1 + B) * M) * (Cd * (1 + |s - t|) ^ (-(3 / 2 : ℝ)) * ‖v‖) :=
              mul_le_mul (hWb t) h3 (norm_nonneg _) (by positivity)
          _ ≤ (1 + B) * M * ‖v‖ * domD s T CH Cd t := by
              have := mul_le_mul_of_nonneg_left h4 (by positivity : 0 ≤ (1 + B) * M * ‖v‖)
              nlinarith
    · have hae : ∀ᵐ t : ℝ, t ≠ s := ae_iff.2 (by simp)
      filter_upwards [hae] with t ht
      have hN := ((Nf_contAt f k hk a ha s t ht).clm_apply (continuousAt_const : ContinuousAt (fun _ : R2 => v) (gpt f s))).tendsto.mono_left hl
      have hne : gpt f s ≠ gpt f t := gpt_ne f _ _ (by rw [gpt0]; exact ht)
      have hL0 := (L0'v_contAt f (gpt f t) (gpt f s) hne v).tendsto.mono_left hl
      by_cases hti : t ∈ Icc (-T) T
      · simp only [R, indicator_of_mem hti]
        exact (hN.const_mul (Wt t)).sub (hL0.const_mul (Wt t))
      · simp only [R, indicator_of_notMem hti, sub_zero]
        exact hN.const_mul (Wt t)
  refine ⟨_, (hRlim.add hA).congr' ?_⟩
  filter_upwards [hev] with x hx
  obtain ⟨hF, hFi⟩ := sl_hasF_off f hf k hk α a ha ψ hψ x (hloc x hx.2).1 (ne_of_lt (show x 1 < f (x 0) from hx.1))
  have hfd' : fderiv ℝ (fun y => singleLayer f k a 1 ψ y) x =
      ∫ t, (ψ t * (arcDen f t : ℂ)) • fderiv ℝ (fun z => Gimp k a 1 z (gpt f t)) x := hF.fderiv
  rw [hfd', ContinuousLinearMap.integral_apply hFi v]
  have hFv := hFi.apply_continuousLinearMap v
  have hind : Integrable ((Icc (-T) T).indicator (fun t => Wt t * L0' (x - gpt f t) v)) :=
    (integrable_indicator_iff measurableSet_Icc).2
      ((hWc.mul (L0'v_cont f hf0 x (hgpos x hx.1) v)).integrableOn_Icc)
  have hFv' : Integrable (fun t => Wt t * Nf f k a x t v) :=
    hFv.congr (Eventually.of_forall fun t => by
      simp only [ContinuousLinearMap.smul_apply, smul_eq_mul, Nf, Wt])
  have e1 : ∫ t, R x t = (∫ t, Wt t * Nf f k a x t v) -
      ∫ t, (Icc (-T) T).indicator (fun t => Wt t * L0' (x - gpt f t) v) t :=
    integral_sub hFv' hind
  have e2 : ∫ t, (Icc (-T) T).indicator (fun t => Wt t * L0' (x - gpt f t) v) t =
      ∫ t in (-T)..T, Wt t * L0' (x - gpt f t) v := by
    rw [MeasureTheory.integral_indicator measurableSet_Icc, integral_Icc_eq_integral_Ioc,
      ← intervalIntegral.integral_of_le (by have := abs_nonneg s; simp only [T]; linarith)]
  have e3 : ∫ t, ((ψ t * (arcDen f t : ℂ)) • fderiv ℝ (fun z => Gimp k a 1 z (gpt f t)) x) v =
      ∫ t, Wt t * Nf f k a x t v := by
    congr 1
  rw [e3, e1, e2]; ring

end BB

open MeasureTheory Set Metric Filter Topology RoughSurfaceScattering GCD

namespace BB
open SLN DLN

/-- The point at signed distance `h` from `γ(s)` along the upward unit normal. -/
noncomputable def xr (f : ℝ → ℝ) (s h : ℝ) : R2 := gpt f s + h • normalUp f s

lemma arcDen_ge1 (f : ℝ → ℝ) (s : ℝ) : 1 ≤ arcDen f s := by
  unfold arcDen; rw [Real.le_sqrt (by norm_num) (by positivity)]; nlinarith [sq_nonneg (deriv f s)]

lemma xr0 (f : ℝ → ℝ) (s h : ℝ) : xr f s h 0 = s - h * ((arcDen f s)⁻¹ * deriv f s) := by
  simp only [xr, PiLp.add_apply, PiLp.smul_apply, smul_eq_mul, gpt0, normalUp0]; ring

lemma xr1 (f : ℝ → ℝ) (s h : ℝ) : xr f s h 1 = f s + h * (arcDen f s)⁻¹ := by
  simp only [xr, PiLp.add_apply, PiLp.smul_apply, smul_eq_mul, gpt1, normalUp1]

lemma xr_zero (f : ℝ → ℝ) (s : ℝ) : xr f s 0 = gpt f s := by simp [xr]

lemma xr_cont (f : ℝ → ℝ) (s : ℝ) : Continuous (xr f s) := by
  unfold xr; fun_prop

section
variable (f : ℝ → ℝ) (hfd : Differentiable ℝ f) (B Lf : ℝ) (hB : ∀ t, |deriv f t| ≤ B)
  (hL : ∀ s t, |deriv f s - deriv f t| ≤ Lf * |s - t|)

include hB in
lemma dN_le (s : ℝ) : |(arcDen f s)⁻¹ * deriv f s| ≤ B := by
  have h1 := arcDen_ge1 f s
  rw [abs_mul, abs_inv, abs_of_pos (by linarith : 0 < arcDen f s)]
  calc (arcDen f s)⁻¹ * |deriv f s| ≤ 1 * |deriv f s| :=
        mul_le_mul_of_nonneg_right (inv_le_one_of_one_le₀ h1) (abs_nonneg _)
    _ ≤ B := by rw [one_mul]; exact hB s

include hfd hB hL in
lemma ray_sep (s : ℝ) : ∃ h0 > 0, ∀ h, |h| ≤ h0 → ∀ t,
    |t - s| / (2 * (1 + B)) ≤ ‖xr f s h - gpt f t‖ := by
  have hB0 : 0 ≤ B := le_trans (abs_nonneg _) (hB 0)
  have hLf : 0 ≤ Lf := Lf_nonneg hL
  set ρ := 1 / (2 * (B * Lf + 1))
  have hρ : 0 < ρ := by positivity
  refine ⟨ρ / (2 * (B + 1)), by positivity, fun h hh t => ?_⟩
  set z := xr f s h - gpt f t
  have hz0 : z 0 = s - h * ((arcDen f s)⁻¹ * deriv f s) - t := by
    simp only [z, PiLp.sub_apply, xr0, gpt0]
  have hz1 : z 1 = f s + h * (arcDen f s)⁻¹ - f t := by
    simp only [z, PiLp.sub_apply, xr1, gpt1]
  have hc := comp_le z
  have hd := hB s
  have hdN := dN_le f B hB s
  have hN1 := arcDen_ge1 f s
  have h1B : 0 < 1 + B := by linarith
  by_cases hts : |t - s| ≤ ρ
  · -- tangential projection
    set d := deriv f s
    have htay := tay_p f hfd Lf hL s t
    have hproj : z 0 + d * z 1 = (s - t) + d * (f s - f t) := by
      rw [hz0, hz1]
      have hN : arcDen f s ≠ 0 := by linarith
      field_simp; ring
    have hlow : |t - s| / 2 ≤ |z 0 + d * z 1| := by
      rw [hproj]
      set e := (f t - f s) - d * (t - s)
      have he : |e| ≤ Lf * (t - s) ^ 2 := htay
      have hrw : (s - t) + d * (f s - f t) = (s - t) * (1 + d ^ 2) - d * e := by simp only [e]; ring
      rw [hrw]
      have hde : |d * e| ≤ B * (Lf * (t - s) ^ 2) := by
        rw [abs_mul]; exact mul_le_mul hd he (abs_nonneg _) hB0
      have hsq : (t - s) ^ 2 = |t - s| * |t - s| := by rw [← sq_abs, sq]
      have hq : B * (Lf * (t - s) ^ 2) ≤ |t - s| / 2 := by
        rw [hsq]
        have : B * Lf * |t - s| ≤ 1 / 2 := by
          calc B * Lf * |t - s| ≤ B * Lf * ρ := mul_le_mul_of_nonneg_left hts (by positivity)
            _ ≤ 1 / 2 := by
              simp only [ρ]; rw [mul_one_div, div_le_iff₀ (by positivity)]; nlinarith
        nlinarith [abs_nonneg (t - s)]
      have h2 : |(s - t) * (1 + d ^ 2)| ≥ |t - s| := by
        rw [abs_mul, abs_sub_comm, abs_of_pos (by positivity : (0:ℝ) < 1 + d ^ 2)]
        nlinarith [sq_nonneg d, abs_nonneg (t - s)]
      have := abs_sub_abs_le_abs_sub ((s - t) * (1 + d ^ 2)) (d * e)
      linarith
    have hup : |z 0 + d * z 1| ≤ (1 + B) * ‖z‖ := by
      calc |z 0 + d * z 1| ≤ |z 0| + |d| * |z 1| := by
            have := abs_add_le (z 0) (d * z 1); rw [abs_mul] at this; exact this
        _ ≤ ‖z‖ + B * ‖z‖ := add_le_add hc.1 (mul_le_mul hd hc.2 (abs_nonneg _) hB0)
        _ = (1 + B) * ‖z‖ := by ring
    rw [div_le_iff₀ (by positivity)]
    nlinarith [norm_nonneg z]
  · push_neg at hts
    have hh' : |h| * B ≤ ρ / 2 := by
      have : |h| * B ≤ ρ / (2 * (B + 1)) * B := mul_le_mul_of_nonneg_right hh hB0
      have h2 : ρ / (2 * (B + 1)) * B ≤ ρ / 2 := by
        rw [div_mul_eq_mul_div, div_le_div_iff₀ (by positivity) (by norm_num)]; nlinarith
      linarith
    have hhd : |h * ((arcDen f s)⁻¹ * deriv f s)| ≤ ρ / 2 := by
      rw [abs_mul]; exact le_trans (mul_le_mul_of_nonneg_left hdN (abs_nonneg _)) hh'
    have h3 : |t - s| / 2 ≤ |z 0| := by
      rw [hz0]
      have := abs_sub_abs_le_abs_sub (s - t) (h * ((arcDen f s)⁻¹ * deriv f s))
      rw [abs_sub_comm s t] at this
      have e : s - h * ((arcDen f s)⁻¹ * deriv f s) - t = s - t - h * ((arcDen f s)⁻¹ * deriv f s) := by ring
      rw [e]; linarith
    have h4 : |t - s| / (2 * (1 + B)) ≤ |t - s| / 2 :=
      div_le_div_of_nonneg_left (abs_nonneg _) (by norm_num) (by linarith)
    linarith [hc.1]

include hfd hB hL in
lemma ray_side (s : ℝ) : ∃ h1 > 0, ∀ h, |h| ≤ h1 →
    (0 < h → xr f s h ∈ Dplus f) ∧ (h < 0 → xr f s h ∈ Dminus f) := by
  have hB0 : 0 ≤ B := le_trans (abs_nonneg _) (hB 0)
  have hLf : 0 ≤ Lf := Lf_nonneg hL
  refine ⟨1 / (2 * (Lf * B ^ 2 + 1)), by positivity, fun h hh => ?_⟩
  set N := arcDen f s
  set d := deriv f s
  have hN1 : 1 ≤ N := arcDen_ge1 f s
  have hNN : N * N = 1 + d ^ 2 := by
    simp only [N, d, arcDen]; rw [Real.mul_self_sqrt (by positivity)]
  set u := xr f s h 0
  have hu : u - s = -(h * (N⁻¹ * d)) := by simp only [u, xr0]; ring
  have htay := tay_p f hfd Lf hL s u
  rw [hu] at htay
  have hdN : |N⁻¹ * d| ≤ B := dN_le f B hB s
  have hsq : (-(h * (N⁻¹ * d))) ^ 2 ≤ h ^ 2 * B ^ 2 := by
    rw [neg_sq, mul_pow]
    exact mul_le_mul_of_nonneg_left (by rw [← sq_abs]; exact pow_le_pow_left₀ (abs_nonneg _) hdN 2)
      (sq_nonneg h)
  have hkey : f s + h * N⁻¹ - f u = h * N - (f u - f s - d * (-(h * (N⁻¹ * d)))) := by
    have hN : N ≠ 0 := by linarith
    have e1 : h * N - d * (h * (N⁻¹ * d)) - h * N⁻¹ = h * N⁻¹ * (N * N - d ^ 2 - 1) := by
      field_simp
    have e2 : h * N - d * (h * (N⁻¹ * d)) - h * N⁻¹ = 0 := by rw [e1, hNN]; ring
    linear_combination (-1 : ℝ) * e2
  have he := abs_le.1 htay
  have hh2 : h ^ 2 * (Lf * B ^ 2) ≤ |h| / 2 := by
    have h0 : |h| * (Lf * B ^ 2) ≤ 1 / 2 := by
      calc |h| * (Lf * B ^ 2) ≤ 1 / (2 * (Lf * B ^ 2 + 1)) * (Lf * B ^ 2) :=
            mul_le_mul_of_nonneg_right hh (by positivity)
        _ ≤ 1 / 2 := by rw [div_mul_eq_mul_div, div_le_div_iff₀ (by positivity) (by norm_num)]; nlinarith
    rw [← sq_abs]; nlinarith [abs_nonneg h]
  have hLsq : Lf * (-(h * (N⁻¹ * d))) ^ 2 ≤ h ^ 2 * (Lf * B ^ 2) := by
    nlinarith [mul_le_mul_of_nonneg_left hsq hLf]
  constructor
  · intro hpos
    show f (xr f s h 0) < xr f s h 1
    rw [xr1]
    have : 0 < f s + h * N⁻¹ - f u := by
      rw [hkey]; rw [abs_of_pos hpos] at hh2; nlinarith
    linarith
  · intro hneg
    show xr f s h 1 < f (xr f s h 0)
    rw [xr1]
    have : f s + h * N⁻¹ - f u < 0 := by
      rw [hkey]; rw [abs_of_neg hneg] at hh2; nlinarith
    linarith

include hfd hB hL in
lemma ray_tendsto (s : ℝ) :
    Tendsto (xr f s) (𝓝[>] 0) (𝓝[Dplus f] (gpt f s)) ∧
    Tendsto (xr f s) (𝓝[<] 0) (𝓝[Dminus f] (gpt f s)) := by
  obtain ⟨h1, hh1, hside⟩ := ray_side f hfd B Lf hB hL s
  have hc : Tendsto (xr f s) (𝓝 0) (𝓝 (gpt f s)) := by
    have := (xr_cont f s).tendsto 0; rwa [xr_zero] at this
  have hnb : ∀ᶠ h : ℝ in 𝓝 0, |h| ≤ h1 := by
    filter_upwards [Metric.closedBall_mem_nhds (0 : ℝ) hh1] with h hh
    simpa [Real.dist_eq] using hh
  constructor
  · refine tendsto_nhdsWithin_iff.2 ⟨hc.mono_left nhdsWithin_le_nhds, ?_⟩
    filter_upwards [self_mem_nhdsWithin, nhdsWithin_le_nhds hnb] with h hpos hh
    exact (hside h hh).1 hpos
  · refine tendsto_nhdsWithin_iff.2 ⟨hc.mono_left nhdsWithin_le_nhds, ?_⟩
    filter_upwards [self_mem_nhdsWithin, nhdsWithin_le_nhds hnb] with h hneg hh
    exact (hside h hh).2 hneg

include hL in
lemma nu_lip (s t : ℝ) (hB : ∀ t, |deriv f t| ≤ B) :
    ‖normalUp f s - normalUp f t‖ ≤ (2 + B) * Lf * |s - t| := by
  have hLf : 0 ≤ Lf := Lf_nonneg hL
  have hB0 : 0 ≤ B := le_trans (abs_nonneg _) (hB 0)
  refine le_trans (norm_le_coords _) ?_
  simp only [PiLp.sub_apply, normalUp0, normalUp1]
  have hs := arcDen_ge1 f s; have ht := arcDen_ge1 f t
  have hNl := arcDen_lip f s t
  have hd := hL s t
  have hinv : |(arcDen f s)⁻¹ - (arcDen f t)⁻¹| ≤ Lf * |s - t| := by
    rw [inv_sub_inv (by linarith) (by linarith), abs_div, abs_mul,
      abs_of_pos (by linarith : 0 < arcDen f s), abs_of_pos (by linarith : 0 < arcDen f t),
      div_le_iff₀ (by positivity), abs_sub_comm]
    calc |arcDen f s - arcDen f t| ≤ Lf * |s - t| := le_trans hNl hd
      _ ≤ Lf * |s - t| * (arcDen f s * arcDen f t) := by
          refine le_mul_of_one_le_right (by positivity) ?_; nlinarith
  have h2 : |-((arcDen f s)⁻¹ * deriv f s) - -((arcDen f t)⁻¹ * deriv f t)| ≤ (1 + B) * Lf * |s - t| := by
    rw [show -((arcDen f s)⁻¹ * deriv f s) - -((arcDen f t)⁻¹ * deriv f t) =
      -((arcDen f s)⁻¹ * (deriv f s - deriv f t) + ((arcDen f s)⁻¹ - (arcDen f t)⁻¹) * deriv f t) by ring,
      abs_neg]
    refine le_trans (abs_add_le _ _) ?_
    rw [abs_mul, abs_mul, abs_inv, abs_of_pos (by linarith : 0 < arcDen f s)]
    have i1 : (arcDen f s)⁻¹ ≤ 1 := inv_le_one_of_one_le₀ hs
    have e1 : (arcDen f s)⁻¹ * |deriv f s - deriv f t| ≤ Lf * |s - t| :=
      le_trans (mul_le_of_le_one_left (abs_nonneg _) i1) hd
    have e2 : |(arcDen f s)⁻¹ - (arcDen f t)⁻¹| * |deriv f t| ≤ Lf * |s - t| * B :=
      mul_le_mul hinv (hB t) (abs_nonneg _) (by positivity)
    nlinarith [abs_nonneg (s - t)]
  linarith

include hfd hL in
/-- The kernel `∂Φ₀/∂ν(x)` at `x = γ(s)`, `y = γ(t)`, with `ν = ν(s)`, is bounded. -/
lemma nu_on (s t : ℝ) (hts : t ≠ s) :
    ‖L0' (gpt f s - gpt f t) (normalUp f s)‖ ≤ Lf := by
  have hLf : 0 ≤ Lf := Lf_nonneg hL
  rw [L0'_apply, Complex.norm_real, Real.norm_eq_abs]
  simp only [PiLp.sub_apply, gpt0, gpt1, normalUp0, normalUp1]
  have hs := arcDen_ge1 f s
  have htay := tay_p f hfd Lf hL s t
  have hn2 : (s - t) ^ 2 ≤ ‖gpt f s - gpt f t‖ ^ 2 := by
    rw [nsq]; simp only [PiLp.sub_apply, gpt0, gpt1]; nlinarith [sq_nonneg (f s - f t)]
  have hpos : 0 < (s - t) ^ 2 := by have := sub_ne_zero.2 hts.symm; positivity
  have hg : 0 < ‖gpt f s - gpt f t‖ ^ 2 := lt_of_lt_of_le hpos hn2
  have hnum : |(s - t) * -((arcDen f s)⁻¹ * deriv f s) + (f s - f t) * (arcDen f s)⁻¹| ≤
      Lf * (s - t) ^ 2 := by
    rw [show (s - t) * -((arcDen f s)⁻¹ * deriv f s) + (f s - f t) * (arcDen f s)⁻¹ =
      -((arcDen f s)⁻¹ * ((f t - f s) - deriv f s * (t - s))) by ring, abs_neg, abs_mul, abs_inv,
      abs_of_pos (by linarith : 0 < arcDen f s)]
    exact le_trans (mul_le_of_le_one_left (abs_nonneg _) (inv_le_one_of_one_le₀ hs))
      (by rw [show (s - t) ^ 2 = (t - s) ^ 2 by ring]; exact htay)
  rw [abs_mul, abs_div, abs_of_pos hg]
  have hpi : |-(1 / (2 * Real.pi))| ≤ 1 := by
    rw [abs_neg, abs_of_pos (by positivity)]
    rw [div_le_one (by positivity)]; nlinarith [Real.pi_gt_three]
  have hq : |(s - t) * -((arcDen f s)⁻¹ * deriv f s) + (f s - f t) * (arcDen f s)⁻¹| /
      ‖gpt f s - gpt f t‖ ^ 2 ≤ Lf := by
    rw [div_le_iff₀ hg]; nlinarith
  calc _ ≤ 1 * Lf := mul_le_mul hpi hq (by positivity) zero_le_one
    _ = Lf := one_mul _

end

end BB

open MeasureTheory Set Metric Filter Topology RoughSurfaceScattering GCD

namespace BB
open SLN DLN

lemma lp1_eq (f : ℝ → ℝ) (x : R2) (t : ℝ) (hx : x ≠ gpt f t) :
    Lp1 f x t = -(L0' (x - gpt f t) (normalUp f t)) := by
  unfold Lp1
  rw [fy0_eq, fderiv_phi0 _ _ (Ne.symm hx), L0'_apply, L0'_apply, norm_sub_rev]
  simp only [PiLp.sub_apply]; push_cast; ring

lemma L0'_le (z w : R2) (hz : z ≠ 0) : ‖L0' z w‖ ≤ ‖w‖ / ‖z‖ := by
  have hp : 0 < ‖z‖ := norm_pos_iff.2 hz
  refine le_trans (ContinuousLinearMap.le_opNorm _ _) ?_
  have h1 := L0'_norm z hz
  have h2 : 1 / (2 * Real.pi) / ‖z‖ ≤ 1 / ‖z‖ := by
    apply div_le_div_of_nonneg_right _ hp.le
    rw [div_le_one (by positivity)]; nlinarith [Real.pi_gt_three]
  calc ‖L0' z‖ * ‖w‖ ≤ 1 / ‖z‖ * ‖w‖ := mul_le_mul_of_nonneg_right (le_trans h1 h2) (norm_nonneg _)
    _ = ‖w‖ / ‖z‖ := by ring

lemma nu_norm_le (f : ℝ → ℝ) (B : ℝ) (hB : ∀ t, |deriv f t| ≤ B) (s : ℝ) :
    ‖normalUp f s‖ ≤ 1 + B := by
  refine le_trans (norm_le_coords _) ?_
  rw [normalUp0, normalUp1, abs_neg]
  have h1 := dN_le f B hB s
  have hN := arcDen_ge1 f s
  have h2 : |(arcDen f s)⁻¹| ≤ 1 := by
    rw [abs_inv, abs_of_pos (by linarith)]; exact inv_le_one_of_one_le₀ hN
  linarith

lemma sep_pos (x : R2) (f : ℝ → ℝ) (B : ℝ) (hB0 : 0 ≤ B) (s t : ℝ) (hts : t ≠ s)
    (hsep : |t - s| / (2 * (1 + B)) ≤ ‖x - gpt f t‖) : x ≠ gpt f t := by
  intro h; rw [h, sub_self, norm_zero] at hsep
  have : 0 < |t - s| / (2 * (1 + B)) := by
    have := abs_pos.2 (sub_ne_zero.2 hts); positivity
  linarith

/-- Bound for the commutator kernel `∂_{ν(s)}G + ∂_{ν(t)}G` near the diagonal. -/
lemma E_near (f : ℝ → ℝ) (k a B Lf CH CH' : ℝ) (hB : ∀ t, |deriv f t| ≤ B)
    (hL : ∀ s t, |deriv f s - deriv f t| ≤ Lf * |s - t|) (x : R2) (s t : ℝ) (hts : t ≠ s)
    (hsep : |t - s| / (2 * (1 + B)) ≤ ‖x - gpt f t‖)
    (h1 : ‖Nf f k a x t - L0' (x - gpt f t)‖ ≤ CH) (h2 : ‖K1 f k a x t - Lp1 f x t‖ ≤ CH') :
    ‖Nf f k a x t (normalUp f s) + K1 f k a x t‖ ≤
      CH * (1 + B) + CH' + 2 * (1 + B) * ((2 + B) * Lf) := by
  have hB0 : 0 ≤ B := le_trans (abs_nonneg _) (hB 0)
  have hLf : 0 ≤ Lf := Lf_nonneg hL
  have hne := sep_pos x f B hB0 s t hts hsep
  have hz : x - gpt f t ≠ 0 := sub_ne_zero.2 hne
  have hd : 0 < |t - s| := abs_pos.2 (sub_ne_zero.2 hts)
  have hzp : 0 < ‖x - gpt f t‖ := norm_pos_iff.2 hz
  have e : Nf f k a x t (normalUp f s) + K1 f k a x t =
      (Nf f k a x t - L0' (x - gpt f t)) (normalUp f s) + (K1 f k a x t - Lp1 f x t) +
        L0' (x - gpt f t) (normalUp f s - normalUp f t) := by
    rw [lp1_eq f x t hne, map_sub, ContinuousLinearMap.sub_apply]; ring
  rw [e]
  have b1 : ‖(Nf f k a x t - L0' (x - gpt f t)) (normalUp f s)‖ ≤ CH * (1 + B) :=
    le_trans (ContinuousLinearMap.le_opNorm _ _) (mul_le_mul h1 (nu_norm_le f B hB s) (norm_nonneg _)
      (le_trans (norm_nonneg _) h1))
  have b3 : ‖L0' (x - gpt f t) (normalUp f s - normalUp f t)‖ ≤ 2 * (1 + B) * ((2 + B) * Lf) := by
    refine le_trans (L0'_le _ _ hz) ?_
    rw [div_le_iff₀ hzp]
    have hn := nu_lip f B Lf hL s t hB
    rw [abs_sub_comm] at hn
    calc ‖normalUp f s - normalUp f t‖ ≤ (2 + B) * Lf * |t - s| := hn
      _ = 2 * (1 + B) * ((2 + B) * Lf) * (|t - s| / (2 * (1 + B))) := by field_simp
      _ ≤ 2 * (1 + B) * ((2 + B) * Lf) * ‖x - gpt f t‖ :=
          mul_le_mul_of_nonneg_left hsep (by positivity)
  calc _ ≤ ‖(Nf f k a x t - L0' (x - gpt f t)) (normalUp f s)‖ + ‖K1 f k a x t - Lp1 f x t‖ +
        ‖L0' (x - gpt f t) (normalUp f s - normalUp f t)‖ := norm_add₃_le
    _ ≤ _ := by linarith

/-- Bound for `∂_{ν(s)} G` near the diagonal. -/
lemma Nfv_near (f : ℝ → ℝ) (k a B CH : ℝ) (hB : ∀ t, |deriv f t| ≤ B) (x : R2) (s t : ℝ) (hts : t ≠ s)
    (hsep : |t - s| / (2 * (1 + B)) ≤ ‖x - gpt f t‖)
    (h1 : ‖Nf f k a x t - L0' (x - gpt f t)‖ ≤ CH) :
    ‖Nf f k a x t (normalUp f s)‖ ≤ (1 + B) * (CH + 2 * (1 + B) / |t - s|) := by
  have hB0 : 0 ≤ B := le_trans (abs_nonneg _) (hB 0)
  have hne := sep_pos x f B hB0 s t hts hsep
  have hz : x - gpt f t ≠ 0 := sub_ne_zero.2 hne
  have hd : 0 < |t - s| := abs_pos.2 (sub_ne_zero.2 hts)
  have hzp : 0 < ‖x - gpt f t‖ := norm_pos_iff.2 hz
  have hL0 : ‖L0' (x - gpt f t)‖ ≤ 2 * (1 + B) / |t - s| := by
    refine le_trans (L0'_norm _ hz) ?_
    rw [div_le_div_iff₀ hzp hd]
    have : 1 / (2 * Real.pi) ≤ 1 := by rw [div_le_one (by positivity)]; nlinarith [Real.pi_gt_three]
    have h3 : |t - s| ≤ 2 * (1 + B) * ‖x - gpt f t‖ := by
      rw [div_le_iff₀ (by positivity)] at hsep; linarith
    nlinarith [abs_nonneg (t - s)]
  have hN : ‖Nf f k a x t‖ ≤ CH + 2 * (1 + B) / |t - s| := by
    calc ‖Nf f k a x t‖ = ‖(Nf f k a x t - L0' (x - gpt f t)) + L0' (x - gpt f t)‖ := by
          rw [sub_add_cancel]
      _ ≤ _ := le_trans (norm_add_le _ _) (add_le_add h1 hL0)
  calc _ ≤ ‖Nf f k a x t‖ * ‖normalUp f s‖ := ContinuousLinearMap.le_opNorm _ _
    _ ≤ (CH + 2 * (1 + B) / |t - s|) * (1 + B) :=
        mul_le_mul hN (nu_norm_le f B hB s) (norm_nonneg _) (le_trans (norm_nonneg _) hN)
    _ = _ := by ring

end BB

open MeasureTheory Set Metric Filter Topology RoughSurfaceScattering GCD

namespace BB
open SLN DLN

noncomputable def domH (s T α C1 C2 A3 : ℝ) (t : ℝ) : ℝ :=
  (Icc (-T) T).indicator (fun t => C1 + C2 * |t - s| ^ (α - 1)) t + A3 * (1 + |s - t|) ^ (-(3 / 2 : ℝ))

lemma domH_int (s T α C1 C2 A3 : ℝ) (hα0 : 0 < α) (hT : -T ≤ T) : Integrable (domH s T α C1 C2 A3) := by
  have h1 : Integrable fun t : ℝ => (1 + |s - t|) ^ (-(3 / 2 : ℝ)) := by
    have h := integrable_one_add_norm (E := ℝ) (μ := volume) (r := 3 / 2) (by simp; norm_num)
    have h2 := h.comp_sub_left s
    simpa [Real.norm_eq_abs, Function.comp_def] using h2
  have h2 : IntegrableOn (fun t : ℝ => |t - s| ^ (α - 1)) (Icc (-T) T) := by
    have hi := (ii_abs_rpow (α - 1) (by linarith) (-T - s) (T - s)).comp_sub_right s
    simp only [sub_add_cancel] at hi
    exact (intervalIntegrable_iff_integrableOn_Icc_of_le hT).1 hi
  have h3 : IntegrableOn (fun t : ℝ => C1 + C2 * |t - s| ^ (α - 1)) (Icc (-T) T) :=
    (integrableOn_const (by simp)).add (h2.const_mul C2)
  exact (h3.integrable_indicator measurableSet_Icc).add (h1.const_mul A3)

lemma gpt_sub_le (f : ℝ → ℝ) (hfd : Differentiable ℝ f) (B : ℝ) (hB : ∀ t, |deriv f t| ≤ B) (s t : ℝ) :
    ‖gpt f t - gpt f s‖ ≤ (1 + B) * |t - s| := by
  refine le_trans (norm_le_coords _) ?_
  simp only [PiLp.sub_apply, gpt0, gpt1]
  have := lip_of_deriv f hfd B hB t s
  linarith

set_option maxHeartbeats 2000000 in
/-- Dominated convergence along the normal ray for the commutator part and the Hölder part. -/
theorem ray_dct (f : ℝ → ℝ) (hf : IsBC1Alpha 1 f) (k : ℝ) (hk : 0 < k) (α : ℝ) (hα0 : 0 < α)
    (hα1 : α < 1) (a : ℝ) (ha : ∀ t, a < f t) (haf : a < finf f) (ψ : ℝ → ℂ)
    (hψ : IsBC0AlphaGam f α ψ) (s : ℝ) :
    ∃ h0 > 0, (∀ h, |h| ≤ h0 →
      Integrable (fun t => (arcDen f t : ℂ) *
        (Nf f k a (xr f s h) t (normalUp f s) + K1 f k a (xr f s h) t)) ∧
      Integrable (fun t => (ψ t - ψ s) * (arcDen f t : ℂ) * Nf f k a (xr f s h) t (normalUp f s))) ∧
    Tendsto (fun h => ∫ t, (arcDen f t : ℂ) *
        (Nf f k a (xr f s h) t (normalUp f s) + K1 f k a (xr f s h) t)) (𝓝 0)
      (𝓝 (∫ t, (arcDen f t : ℂ) * (Nf f k a (gpt f s) t (normalUp f s) + K1 f k a (gpt f s) t))) ∧
    Tendsto (fun h => ∫ t, (ψ t - ψ s) * (arcDen f t : ℂ) * Nf f k a (xr f s h) t (normalUp f s))
      (𝓝 0) (𝓝 (∫ t, (ψ t - ψ s) * (arcDen f t : ℂ) * Nf f k a (gpt f s) t (normalUp f s))) := by
  have hfd := hf.1
  have hfc := hf.2.1
  have hf0 := hfd.continuous
  obtain ⟨B, hB⟩ := hf.2.2.2.1
  obtain ⟨Lf, hL1⟩ := hf.2.2.2.2
  have hL : ∀ s t, |deriv f s - deriv f t| ≤ Lf * |s - t| := fun s t => by
    simpa [Real.rpow_one] using hL1 s t
  have hB0 : 0 ≤ B := le_trans (abs_nonneg _) (hB 0)
  have hLf : 0 ≤ Lf := Lf_nonneg hL
  set T := |s| + 2
  have hT : |s| + 2 ≤ T := le_rfl
  have hT0 : 0 ≤ T := by simp only [T]; positivity
  obtain ⟨r1, hr1, CH, Cd, hCH, hCd, hloc1⟩ := N_local f hf k hk a haf s T hT
  obtain ⟨r2, hr2, CH', Cd', hCH', hCd', hloc2⟩ := K1_local f hf k hk a haf s T hT
  obtain ⟨hs0, hhs0, hsep⟩ := ray_sep f hfd B Lf hB hL s
  set M := holderNorm0 f α ψ
  have hM0 : 0 ≤ M := le_trans (norm_nonneg _) (hn_sup hψ 0)
  set h0 := min hs0 (min r1 r2 / (2 * (1 + B)))
  have hh0 : 0 < h0 := lt_min hhs0 (by have := lt_min hr1 hr2; positivity)
  have hdist : ∀ h, |h| ≤ h0 → dist (xr f s h) (gpt f s) < min r1 r2 := fun h hh => by
    rw [dist_eq_norm]
    have e : xr f s h - gpt f s = h • normalUp f s := by simp [xr]
    rw [e, norm_smul, Real.norm_eq_abs]
    have h2 : |h| ≤ min r1 r2 / (2 * (1 + B)) := le_trans hh (min_le_right _ _)
    have h3 := nu_norm_le f B hB s
    have hm : 0 < min r1 r2 := lt_min hr1 hr2
    calc |h| * ‖normalUp f s‖ ≤ min r1 r2 / (2 * (1 + B)) * (1 + B) :=
          mul_le_mul h2 h3 (norm_nonneg _) (by positivity)
      _ < min r1 r2 := by field_simp; nlinarith
  have hl1 : ∀ h, |h| ≤ h0 → dist (xr f s h) (gpt f s) < r1 := fun h hh =>
    lt_of_lt_of_le (hdist h hh) (min_le_left _ _)
  have hl2 : ∀ h, |h| ≤ h0 → dist (xr f s h) (gpt f s) < r2 := fun h hh =>
    lt_of_lt_of_le (hdist h hh) (min_le_right _ _)
  have hsp : ∀ h, |h| ≤ h0 → ∀ t, |t - s| / (2 * (1 + B)) ≤ ‖xr f s h - gpt f t‖ := fun h hh =>
    hsep h (le_trans hh (min_le_left _ _))
  -- constants
  set AE := CH * (1 + B) + CH' + 2 * (1 + B) * ((2 + B) * Lf)
  set D1 := domD s T ((1 + B) * AE) ((1 + B) * ((1 + B) * Cd + Cd'))
  set C1 := M * (1 + B) ^ 3 * CH * (1 + 2 * T)
  set C2 := M * (1 + B) ^ 3 * (2 * (1 + B))
  set D2 := domH s T α C1 C2 (2 * M * (1 + B) ^ 2 * Cd)
  have hD1 : Integrable D1 := domD_int _ _ _ _
  have hD2 : Integrable D2 := domH_int _ _ _ _ _ _ hα0 (by linarith)
  have hN := fun t => arcDen_le f B hB t
  -- pointwise bounds
  have bnd : ∀ h, |h| ≤ h0 → ∀ t, t ≠ s →
      ‖(arcDen f t : ℂ) * (Nf f k a (xr f s h) t (normalUp f s) + K1 f k a (xr f s h) t)‖ ≤ D1 t ∧
      ‖(ψ t - ψ s) * (arcDen f t : ℂ) * Nf f k a (xr f s h) t (normalUp f s)‖ ≤ D2 t := by
    intro h hh t hts
    set x := xr f s h
    obtain ⟨hxa, hx0, hin1, hout1⟩ := hloc1 x (hl1 h hh)
    obtain ⟨_, _, hin2, hout2⟩ := hloc2 x (hl2 h hh)
    have hs1 := hsp h hh t
    have hne := sep_pos x f B hB0 s t hts hs1
    have hNt : ‖(arcDen f t : ℂ)‖ ≤ 1 + B := by
      rw [Complex.norm_real, Real.norm_of_nonneg (hN t).1]; exact (hN t).2
    have hd : 0 < |t - s| := abs_pos.2 (sub_ne_zero.2 hts)
    have hw0 : 0 ≤ (1 + |s - t|) ^ (-(3 / 2 : ℝ)) := Real.rpow_nonneg (by positivity) _
    by_cases ht : t ∈ Icc (-T) T
    · have htT : |t| ≤ T := abs_le.2 ht
      have hE := E_near f k a B Lf CH CH' hB hL x s t hts hs1 (hin1 t htT hne) (hin2 t htT hne)
      have hNf := Nfv_near f k a B CH hB x s t hts hs1 (hin1 t htT hne)
      constructor
      · rw [norm_mul]
        have : D1 t = (1 + B) * AE + (1 + B) * ((1 + B) * Cd + Cd') * (1 + |s - t|) ^ (-(3 / 2 : ℝ)) := by
          simp only [D1, domD, indicator_of_mem ht]
        rw [this]
        have hAE : 0 ≤ AE := le_trans (norm_nonneg _) hE
        have := mul_le_mul hNt hE (norm_nonneg _) (by positivity)
        nlinarith [mul_nonneg (mul_nonneg (by positivity : (0:ℝ) ≤ 1 + B)
          (by positivity : 0 ≤ (1 + B) * Cd + Cd')) hw0]
      · have hD2t : D2 t = C1 + C2 * |t - s| ^ (α - 1) +
            2 * M * (1 + B) ^ 2 * Cd * (1 + |s - t|) ^ (-(3 / 2 : ℝ)) := by
          simp only [D2, domH, indicator_of_mem ht]
        rw [hD2t, norm_mul, norm_mul]
        have hpsi : ‖ψ t - ψ s‖ ≤ M * ((1 + B) * |t - s| ^ α) := by
          refine le_trans (hn_hol hα0 hψ t s) (mul_le_mul_of_nonneg_left ?_ hM0)
          refine le_trans (Real.rpow_le_rpow (norm_nonneg _) (gpt_sub_le f hfd B hB s t) hα0.le) ?_
          rw [Real.mul_rpow (by positivity) (abs_nonneg _)]
          refine mul_le_mul_of_nonneg_right ?_ (Real.rpow_nonneg (abs_nonneg _) _)
          have := Real.rpow_le_rpow_of_exponent_le (by linarith : (1:ℝ) ≤ 1 + B) hα1.le
          rwa [Real.rpow_one] at this
        have hts2 : |t - s| ≤ 2 * T := by
          have := abs_sub (t) s; have := abs_le.1 htT
          simp only [T] at *; linarith [abs_nonneg s]
        have hpow : |t - s| ^ α ≤ 1 + 2 * T :=
          le_trans (rpow_le_one_add _ _ (abs_nonneg _) hα0 hα1) (by linarith)
        have hdiv : |t - s| ^ α / |t - s| = |t - s| ^ (α - 1) := by
          rw [Real.rpow_sub_one hd.ne']
        have hpa : 0 ≤ |t - s| ^ α := Real.rpow_nonneg (abs_nonneg _) _
        have key : M * ((1 + B) * |t - s| ^ α) * (1 + B) * ((1 + B) * (CH + 2 * (1 + B) / |t - s|)) =
            M * (1 + B) ^ 3 * CH * |t - s| ^ α + C2 * (|t - s| ^ α / |t - s|) := by
          simp only [C2]; field_simp
        have hstep : ‖ψ t - ψ s‖ * ‖(arcDen f t : ℂ)‖ * ‖Nf f k a x t (normalUp f s)‖ ≤
            M * ((1 + B) * |t - s| ^ α) * (1 + B) * ((1 + B) * (CH + 2 * (1 + B) / |t - s|)) := by
          refine mul_le_mul (mul_le_mul hpsi hNt (norm_nonneg _) (by positivity)) hNf (norm_nonneg _)
            (by positivity)
        rw [key, hdiv] at hstep
        have h5 : M * (1 + B) ^ 3 * CH * |t - s| ^ α ≤ C1 := by
          simp only [C1]; exact mul_le_mul_of_nonneg_left hpow (by positivity)
        have h6 : 0 ≤ 2 * M * (1 + B) ^ 2 * Cd * (1 + |s - t|) ^ (-(3 / 2 : ℝ)) := by positivity
        linarith
    · have htT : T < |t| := by
        by_contra hc; push_neg at hc; exact ht (abs_le.1 hc)
      have hn1 := hout1 t htT
      have hn2 := hout2 t htT
      have hNfv : ‖Nf f k a x t (normalUp f s)‖ ≤ Cd * (1 + |s - t|) ^ (-(3 / 2 : ℝ)) * (1 + B) :=
        le_trans (ContinuousLinearMap.le_opNorm _ _)
          (mul_le_mul hn1 (nu_norm_le f B hB s) (norm_nonneg _) (by positivity))
      constructor
      · rw [norm_mul]
        have : D1 t = (1 + B) * ((1 + B) * Cd + Cd') * (1 + |s - t|) ^ (-(3 / 2 : ℝ)) := by
          simp only [D1, domD, indicator_of_notMem ht, zero_add]
        rw [this]
        have hsum : ‖Nf f k a x t (normalUp f s) + K1 f k a x t‖ ≤
            ((1 + B) * Cd + Cd') * (1 + |s - t|) ^ (-(3 / 2 : ℝ)) := by
          refine le_trans (norm_add_le _ _) ?_; nlinarith
        calc _ ≤ (1 + B) * (((1 + B) * Cd + Cd') * (1 + |s - t|) ^ (-(3 / 2 : ℝ))) :=
              mul_le_mul hNt hsum (norm_nonneg _) (by positivity)
          _ = _ := by ring
      · have hD2t : D2 t = 2 * M * (1 + B) ^ 2 * Cd * (1 + |s - t|) ^ (-(3 / 2 : ℝ)) := by
          simp only [D2, domH, indicator_of_notMem ht, zero_add]
        rw [hD2t, norm_mul, norm_mul]
        have hpsi : ‖ψ t - ψ s‖ ≤ 2 * M := by
          have := norm_sub_le (ψ t) (ψ s); linarith [hn_sup hψ t, hn_sup hψ s]
        calc _ ≤ 2 * M * (1 + B) * (Cd * (1 + |s - t|) ^ (-(3 / 2 : ℝ)) * (1 + B)) :=
              mul_le_mul (mul_le_mul hpsi hNt (norm_nonneg _) (by positivity)) hNfv (norm_nonneg _)
                (by positivity)
          _ = _ := by ring
  -- measurability
  have meas : ∀ h, |h| ≤ h0 →
      AEStronglyMeasurable (fun t => (arcDen f t : ℂ) *
        (Nf f k a (xr f s h) t (normalUp f s) + K1 f k a (xr f s h) t)) volume ∧
      AEStronglyMeasurable (fun t => (ψ t - ψ s) * (arcDen f t : ℂ) *
        Nf f k a (xr f s h) t (normalUp f s)) volume := by
    intro h hh
    set x := xr f s h
    obtain ⟨hxa, _, _, _⟩ := hloc1 x (hl1 h hh)
    have hAc : Continuous fun t => (arcDen f t : ℂ) :=
      Complex.continuous_ofReal.comp (arcDen_cont f hfc)
    have hNfm : AEStronglyMeasurable (fun t => Nf f k a x t (normalUp f s)) volume := by
      refine aesm_of_contAt_ne _ s fun t hts => ?_
      have hne := sep_pos x f B hB0 s t hts (hsp h hh t)
      have hw : 0 < (x - refl a (gpt f t)) 1 := by rw [refl_gpt1]; linarith [ha t]
      have hD := Dx_contAt k hk a x (gpt f t) hne hw
      have hin : Continuous fun t : ℝ => (x, gpt f t) := continuous_const.prodMk (gpt_cont f hf0)
      exact (hD.comp (f := fun t : ℝ => (x, gpt f t)) hin.continuousAt).clm_apply continuousAt_const
    have hK1m : AEStronglyMeasurable (fun t => K1 f k a x t) volume :=
      aesm_of_contAt_ne _ (x 0) fun t ht => K1_contAt' f hf0 hfc k hk a x hxa ha t ht
    exact ⟨hAc.aestronglyMeasurable.mul (hNfm.add hK1m),
      ((hψ.1.sub continuous_const).mul hAc).aestronglyMeasurable.mul hNfm⟩
  have hae : ∀ᵐ t : ℝ, t ≠ s := ae_iff.2 (by simp)
  have hev0 : ∀ᶠ h in 𝓝 (0 : ℝ), |h| ≤ h0 := by
    filter_upwards [Metric.closedBall_mem_nhds (0 : ℝ) hh0] with h hh
    simpa [Real.dist_eq] using hh
  have hlim : ∀ t, t ≠ s → Tendsto (fun h => Nf f k a (xr f s h) t (normalUp f s)) (𝓝 0)
      (𝓝 (Nf f k a (gpt f s) t (normalUp f s))) ∧
      Tendsto (fun h => K1 f k a (xr f s h) t) (𝓝 0) (𝓝 (K1 f k a (gpt f s) t)) := by
    intro t hts
    have hx := (xr_cont f s).continuousAt (x := 0)
    constructor
    · have := ((Nf_contAt f k hk a ha s t hts).clm_apply
        (continuousAt_const : ContinuousAt (fun _ : R2 => normalUp f s) (gpt f s)))
      have h2 := (ContinuousAt.comp_of_eq this hx (xr_zero f s)).tendsto
      rwa [Function.comp_apply, xr_zero] at h2
    · have h2 := (ContinuousAt.comp_of_eq (K1_contAt f hf0 k hk a ha s t hts) hx (xr_zero f s)).tendsto
      rwa [Function.comp_apply, xr_zero] at h2
  refine ⟨h0, hh0, fun h hh => ⟨?_, ?_⟩, ?_, ?_⟩
  · exact Integrable.mono' hD1 (meas h hh).1 (by filter_upwards [hae] with t ht using (bnd h hh t ht).1)
  · exact Integrable.mono' hD2 (meas h hh).2 (by filter_upwards [hae] with t ht using (bnd h hh t ht).2)
  · refine tendsto_integral_filter_of_dominated_convergence D1 ?_ ?_ hD1 ?_
    · filter_upwards [hev0] with h hh using (meas h hh).1
    · filter_upwards [hev0] with h hh
      filter_upwards [hae] with t ht using (bnd h hh t ht).1
    · filter_upwards [hae] with t ht
      exact tendsto_const_nhds.mul ((hlim t ht).1.add (hlim t ht).2)
  · refine tendsto_integral_filter_of_dominated_convergence D2 ?_ ?_ hD2 ?_
    · filter_upwards [hev0] with h hh using (meas h hh).2
    · filter_upwards [hev0] with h hh
      filter_upwards [hae] with t ht using (bnd h hh t ht).2
    · filter_upwards [hae] with t ht
      exact tendsto_const_nhds.mul (hlim t ht).1

end BB

open MeasureTheory Set Metric Filter Topology RoughSurfaceScattering GCD

namespace BB
open SLN DLN

lemma one_bc0 (f : ℝ → ℝ) (α : ℝ) : IsBC0AlphaGam f α (fun _ : ℝ => (1 : ℂ)) :=
  ⟨continuous_const, ⟨1, fun _ => by simp⟩, ⟨0, fun _ _ => by simp⟩⟩

lemma one_bc1 (f : ℝ → ℝ) (α : ℝ) : IsBC1AlphaGam f α (fun _ : ℝ => (1 : ℂ)) := by
  have hs : surfGrad f (fun _ : ℝ => (1 : ℂ)) = fun _ => 0 := by
    funext s; ext i; fin_cases i <;> simp [surfGrad]
  refine ⟨⟨continuous_const, ⟨1, fun _ => by simp⟩⟩, differentiable_const _, ?_⟩
  rw [hs]
  exact ⟨continuous_const, ⟨0, fun _ => by simp⟩, ⟨0, fun _ _ => by simp⟩⟩

/-- Integrability of the kernel `∂G/∂ν(s)` on `Γ`. -/
lemma bdry_int (f : ℝ → ℝ) (hf : IsBC1Alpha 1 f) (k : ℝ) (hk : 0 < k) (a : ℝ) (ha : ∀ t, a < f t)
    (haf : a < finf f) (s : ℝ) :
    Integrable (fun t => (arcDen f t : ℂ) * Nf f k a (gpt f s) t (normalUp f s)) := by
  have hfd := hf.1
  have hfc := hf.2.1
  have hf0 := hfd.continuous
  obtain ⟨B, hB⟩ := hf.2.2.2.1
  obtain ⟨Lf, hL1⟩ := hf.2.2.2.2
  have hL : ∀ s t, |deriv f s - deriv f t| ≤ Lf * |s - t| := fun s t => by
    simpa [Real.rpow_one] using hL1 s t
  have hB0 : 0 ≤ B := le_trans (abs_nonneg _) (hB 0)
  have hLf : 0 ≤ Lf := Lf_nonneg hL
  set T := |s| + 2
  obtain ⟨r1, hr1, CH, Cd, hCH, hCd, hloc1⟩ := N_local f hf k hk a haf s T le_rfl
  obtain ⟨hxa, _, hin, hout⟩ := hloc1 (gpt f s) (by rw [dist_self]; exact hr1)
  have hN := fun t => arcDen_le f B hB t
  refine Integrable.mono' (domD_int s T ((1 + B) * (CH * (1 + B) + Lf)) ((1 + B) * ((1 + B) * Cd)))
    (aesm_of_contAt_ne _ s fun t hts => ?_) ?_
  · have hne : gpt f s ≠ gpt f t := gpt_ne f _ _ (by rw [gpt0]; exact hts)
    have hw : 0 < (gpt f s - refl a (gpt f t)) 1 := by rw [refl_gpt1, gpt1]; linarith [ha t, ha s]
    have hD := Dx_contAt k hk a (gpt f s) (gpt f t) hne hw
    have hin' : Continuous fun t : ℝ => (gpt f s, gpt f t) := continuous_const.prodMk (gpt_cont f hf0)
    exact (Complex.continuous_ofReal.comp (arcDen_cont f hfc)).continuousAt.mul
      ((hD.comp (f := fun t : ℝ => (gpt f s, gpt f t)) hin'.continuousAt).clm_apply continuousAt_const)
  · have hae : ∀ᵐ t : ℝ, t ≠ s := ae_iff.2 (by simp)
    filter_upwards [hae] with t hts
    have hNt : ‖(arcDen f t : ℂ)‖ ≤ 1 + B := by
      rw [Complex.norm_real, Real.norm_of_nonneg (hN t).1]; exact (hN t).2
    have hne : gpt f s ≠ gpt f t := gpt_ne f _ _ (by rw [gpt0]; exact hts)
    have hw0 : 0 ≤ (1 + |s - t|) ^ (-(3 / 2 : ℝ)) := Real.rpow_nonneg (by positivity) _
    rw [norm_mul]
    by_cases ht : t ∈ Icc (-T) T
    · simp only [domD, indicator_of_mem ht]
      have h1 := hin t (abs_le.2 ht) hne
      have h2 : ‖Nf f k a (gpt f s) t (normalUp f s)‖ ≤ CH * (1 + B) + Lf := by
        have e : Nf f k a (gpt f s) t (normalUp f s) =
            (Nf f k a (gpt f s) t - L0' (gpt f s - gpt f t)) (normalUp f s) +
              L0' (gpt f s - gpt f t) (normalUp f s) := by
          rw [ContinuousLinearMap.sub_apply]; ring
        rw [e]
        refine le_trans (norm_add_le _ _) (add_le_add ?_ (nu_on f hfd Lf hL s t hts))
        exact le_trans (ContinuousLinearMap.le_opNorm _ _)
          (mul_le_mul h1 (nu_norm_le f B hB s) (norm_nonneg _) hCH)
      have := mul_le_mul hNt h2 (norm_nonneg _) (by positivity)
      nlinarith [mul_nonneg (mul_nonneg (by positivity : (0:ℝ) ≤ 1 + B)
          (by positivity : 0 ≤ (1 + B) * Cd)) hw0]
    · simp only [domD, indicator_of_notMem ht, zero_add]
      have htT : T < |t| := by
        by_contra hc; push_neg at hc; exact ht (abs_le.1 hc)
      have h2 : ‖Nf f k a (gpt f s) t (normalUp f s)‖ ≤ Cd * (1 + |s - t|) ^ (-(3 / 2 : ℝ)) * (1 + B) :=
        le_trans (ContinuousLinearMap.le_opNorm _ _)
          (mul_le_mul (hout t htT) (nu_norm_le f B hB s) (norm_nonneg _) (by positivity))
      calc _ ≤ (1 + B) * (Cd * (1 + |s - t|) ^ (-(3 / 2 : ℝ)) * (1 + B)) :=
            mul_le_mul hNt h2 (norm_nonneg _) (by positivity)
        _ = _ := by ring

/-- The splitting identity for a generic integral of the form `∫ ψ N ∂_ν G`. -/
lemma split_id (ψ : ℝ → ℂ) (s : ℝ) (N F K : ℝ → ℂ) (h1 : Integrable fun t => N t * (F t + K t))
    (h2 : Integrable fun t => (ψ t - ψ s) * N t * F t) (h3 : Integrable fun t => N t * F t) :
    ∫ t, ψ t * N t * F t =
      ψ s * (∫ t, N t * (F t + K t)) + (∫ t, (ψ t - ψ s) * N t * F t) -
        ψ s * ∫ t, K t * 1 * N t := by
  have h4 : Integrable fun t => K t * 1 * N t :=
    (h1.sub h3).congr (Eventually.of_forall fun t => by simp only [Pi.sub_apply]; ring)
  have hA : Integrable (fun t => ψ s * (N t * (F t + K t)) + (ψ t - ψ s) * N t * F t) :=
    (h1.const_mul _).add h2
  have hB : Integrable (fun t => ψ s * (K t * 1 * N t)) := h4.const_mul _
  calc ∫ t, ψ t * N t * F t = ∫ t, ((ψ s * (N t * (F t + K t)) + (ψ t - ψ s) * N t * F t) -
        ψ s * (K t * 1 * N t)) := by congr 1; funext t; ring
    _ = (∫ t, (ψ s * (N t * (F t + K t)) + (ψ t - ψ s) * N t * F t)) -
        ∫ t, ψ s * (K t * 1 * N t) := integral_sub hA hB
    _ = _ := by rw [integral_add (h1.const_mul _) h2, MeasureTheory.integral_const_mul, MeasureTheory.integral_const_mul]

end BB

open MeasureTheory Set Metric Filter Topology RoughSurfaceScattering GCD

namespace BB
open SLN DLN

set_option maxHeartbeats 2000000 in
/-- Normal derivative jump of the single layer, under `a < inf f`. -/
theorem sl_njump_haf (f : ℝ → ℝ) (hf : IsBC1Alpha 1 f) (k : ℝ) (hk : 0 < k) (α : ℝ) (hα0 : 0 < α)
    (hα1 : α < 1) (a : ℝ) (ha : ∀ t, a < f t) (haf : a < finf f) (ψ : ℝ → ℂ)
    (hψ : IsBC0AlphaGam f α ψ) (s : ℝ) :
    Tendsto (fun x => fderiv ℝ (fun y => singleLayer f k a 1 ψ y) x (normal f s))
        (𝓝[Dplus f] (gpt f s))
        (𝓝 (-bdryInt f (dnxGam f (Gimp k a 1)) ψ s + ψ s / 2)) ∧
    Tendsto (fun x => fderiv ℝ (fun y => singleLayer f k a 1 ψ y) x (normal f s))
        (𝓝[Dminus f] (gpt f s))
        (𝓝 (-bdryInt f (dnxGam f (Gimp k a 1)) ψ s - ψ s / 2)) := by
  have hfd := hf.1
  have hf0 := hfd.continuous
  obtain ⟨B, hB⟩ := hf.2.2.2.1
  obtain ⟨Lf, hL1⟩ := hf.2.2.2.2
  have hL : ∀ s t, |deriv f s - deriv f t| ≤ Lf * |s - t| := fun s t => by
    simpa [Real.rpow_one] using hL1 s t
  set ν := normalUp f s with hν
  set N : ℝ → ℂ := fun t => (arcDen f t : ℂ) with hN
  set P1 : ℝ → ℂ := fun h => ∫ t, N t * (Nf f k a (xr f s h) t ν + K1 f k a (xr f s h) t)
  set P2 : ℝ → ℂ := fun h => ∫ t, (ψ t - ψ s) * N t * Nf f k a (xr f s h) t ν
  set I1 : ℂ := ∫ t, N t * (Nf f k a (gpt f s) t ν + K1 f k a (gpt f s) t)
  set I2 : ℂ := ∫ t, (ψ t - ψ s) * N t * Nf f k a (gpt f s) t ν
  set D1 : R2 → ℂ := fun x => doubleLayer f k a 1 (fun _ => (1 : ℂ)) x with hD1
  obtain ⟨h0, hh0, hint, hP1, hP2⟩ := ray_dct f hf k hk α hα0 hα1 a ha haf ψ hψ s
  have hD1e : ∀ x, D1 x = ∫ t, K1 f k a x t * 1 * N t := fun x => rfl
  -- value on Γ
  have hval : bdryInt f (dnxGam f (Gimp k a 1)) ψ s = ψ s * I1 + I2 - ψ s * D1 (gpt f s) := by
    have h0' : |(0 : ℝ)| ≤ h0 := by simp; exact hh0.le
    have i1 := (hint 0 h0').1
    have i2 := (hint 0 h0').2
    rw [xr_zero] at i1 i2
    have e := split_id ψ s N (fun t => Nf f k a (gpt f s) t ν) (fun t => K1 f k a (gpt f s) t) i1 i2
      (bdry_int f hf k hk a ha haf s)
    rw [hD1e]
    rw [← e]
    unfold bdryInt
    congr 1; funext t; simp only [dnxGam, Nf, ν, N]; ring_nf
  -- splitting off Γ
  have hsplit : ∀ x : R2, a < x 1 → x 1 ≠ f (x 0) →
      Integrable (fun t => N t * (Nf f k a x t ν + K1 f k a x t)) →
      Integrable (fun t => (ψ t - ψ s) * N t * Nf f k a x t ν) →
      fderiv ℝ (fun y => singleLayer f k a 1 ψ y) x ν =
        ψ s * (∫ t, N t * (Nf f k a x t ν + K1 f k a x t)) +
          (∫ t, (ψ t - ψ s) * N t * Nf f k a x t ν) - ψ s * D1 x := by
    intro x hxa hxΓ i1 i2
    obtain ⟨hF, hFi⟩ := sl_hasF_off f hf k hk α a ha ψ hψ x hxa hxΓ
    obtain ⟨_, hFi1⟩ := sl_hasF_off f hf k hk α a ha (fun _ => (1 : ℂ)) (one_bc0 f α) x hxa hxΓ
    have i3 : Integrable (fun t => N t * Nf f k a x t ν) :=
      (hFi1.apply_continuousLinearMap ν).congr (Eventually.of_forall fun t => by
        simp only [ContinuousLinearMap.smul_apply, smul_eq_mul, Nf, N, one_mul])
    have e := split_id ψ s N (fun t => Nf f k a x t ν) (fun t => K1 f k a x t) i1 i2 i3
    rw [hD1e, ← e]
    have hfd' : fderiv ℝ (fun y => singleLayer f k a 1 ψ y) x =
        ∫ t, (ψ t * (arcDen f t : ℂ)) • fderiv ℝ (fun z => Gimp k a 1 z (gpt f t)) x := hF.fderiv
    rw [hfd', ContinuousLinearMap.integral_apply hFi ν]
    congr 1
  have hray := ray_tendsto f hfd B Lf hB hL s
  obtain ⟨h1, hh1, hside⟩ := ray_side f hfd B Lf hB hL s
  have hDLB := upper_double_layer_boundary_behaviour f hf k hk α hα0 hα1 a ha haf
    (fun _ => (1 : ℂ)) (one_bc1 f α)
  have hev0 : ∀ᶠ h in 𝓝 (0 : ℝ), |h| ≤ min h0 h1 := by
    filter_upwards [Metric.closedBall_mem_nhds (0 : ℝ) (lt_min hh0 hh1)] with h hh
    simpa [Real.dist_eq] using hh
  have hevA : ∀ᶠ h in 𝓝 (0 : ℝ), a < xr f s h 1 := by
    have hc : Tendsto (fun h => xr f s h 1) (𝓝 0) (𝓝 (xr f s 0 1)) :=
      (c1.comp (xr_cont f s)).tendsto 0
    rw [xr_zero, gpt1] at hc
    exact hc.eventually_const_lt (ha s)
  have hevE : ∀ᶠ h in 𝓝 (0 : ℝ), h ≠ 0 → a < xr f s h 1 → xr f s h 1 ≠ f (xr f s h 0) →
      fderiv ℝ (fun y => singleLayer f k a 1 ψ y) (xr f s h) ν =
        ψ s * P1 h + P2 h - ψ s * D1 (xr f s h) := by
    filter_upwards [hev0] with h hh _ hxa hxΓ
    have hh' : |h| ≤ h0 := le_trans hh (min_le_left _ _)
    exact hsplit _ hxa hxΓ (hint h hh').1 (hint h hh').2
  have hcl : Continuous fun L : R2 →L[ℝ] ℂ => L ν := continuous_id.clm_apply continuous_const
  have hcl' : Continuous fun L : R2 →L[ℝ] ℂ => L (normal f s) :=
    continuous_id.clm_apply continuous_const
  have hnorm : normal f s = -ν := by simp [ν, normalUp]
  have hP1' := hP1.mono_left (nhdsWithin_le_nhds (s := Ioi (0 : ℝ)))
  have hP2' := hP2.mono_left (nhdsWithin_le_nhds (s := Ioi (0 : ℝ)))
  have hP1m := hP1.mono_left (nhdsWithin_le_nhds (s := Iio (0 : ℝ)))
  have hP2m := hP2.mono_left (nhdsWithin_le_nhds (s := Iio (0 : ℝ)))
  constructor
  · obtain ⟨Lp, hLp⟩ := sl_grad_lim f hf k hk α hα0 hα1 a ha haf ψ hψ s
    have hD : Tendsto (fun h => D1 (xr f s h)) (𝓝[>] 0) (𝓝 (D1 (gpt f s) + 1 / 2)) :=
      (hDLB.1 s).comp hray.1
    have hA : Tendsto (fun h => ψ s * P1 h + P2 h - ψ s * D1 (xr f s h)) (𝓝[>] 0)
        (𝓝 (ψ s * I1 + I2 - ψ s * (D1 (gpt f s) + 1 / 2))) :=
      ((hP1'.const_mul (ψ s)).add hP2').sub (hD.const_mul (ψ s))
    have hB' : Tendsto (fun h => fderiv ℝ (fun y => singleLayer f k a 1 ψ y) (xr f s h) ν)
        (𝓝[>] 0) (𝓝 (Lp ν)) := (hcl.tendsto Lp).comp (hLp.comp hray.1)
    have hev : ∀ᶠ h in 𝓝[>] (0 : ℝ),
        fderiv ℝ (fun y => singleLayer f k a 1 ψ y) (xr f s h) ν =
          ψ s * P1 h + P2 h - ψ s * D1 (xr f s h) := by
      filter_upwards [self_mem_nhdsWithin, nhdsWithin_le_nhds hevE, nhdsWithin_le_nhds hev0,
        nhdsWithin_le_nhds hevA] with h hpos hE hh hxa
      have hD' : xr f s h ∈ Dplus f := (hside h (le_trans hh (min_le_right _ _))).1 hpos
      exact hE (ne_of_gt hpos) hxa (ne_of_gt hD')
    have hu := tendsto_nhds_unique hB' (hA.congr' (hev.mono fun h e => e.symm))
    have hfin := (hcl'.tendsto Lp).comp hLp
    have e : (fun L : R2 →L[ℝ] ℂ => L (normal f s)) Lp = -bdryInt f (dnxGam f (Gimp k a 1)) ψ s + ψ s / 2 := by
      simp only; rw [hnorm, map_neg, hu, hval]; ring
    rw [← e]; exact hfin
  · obtain ⟨Lm, hLm⟩ := sl_grad_lim_m f hf k hk α hα0 hα1 a ha haf ψ hψ s
    have hD : Tendsto (fun h => D1 (xr f s h)) (𝓝[<] 0) (𝓝 (D1 (gpt f s) - 1 / 2)) :=
      (hDLB.2.1 s).comp hray.2
    have hA : Tendsto (fun h => ψ s * P1 h + P2 h - ψ s * D1 (xr f s h)) (𝓝[<] 0)
        (𝓝 (ψ s * I1 + I2 - ψ s * (D1 (gpt f s) - 1 / 2))) :=
      ((hP1m.const_mul (ψ s)).add hP2m).sub (hD.const_mul (ψ s))
    have hB' : Tendsto (fun h => fderiv ℝ (fun y => singleLayer f k a 1 ψ y) (xr f s h) ν)
        (𝓝[<] 0) (𝓝 (Lm ν)) := (hcl.tendsto Lm).comp (hLm.comp hray.2)
    have hev : ∀ᶠ h in 𝓝[<] (0 : ℝ),
        fderiv ℝ (fun y => singleLayer f k a 1 ψ y) (xr f s h) ν =
          ψ s * P1 h + P2 h - ψ s * D1 (xr f s h) := by
      filter_upwards [self_mem_nhdsWithin, nhdsWithin_le_nhds hevE, nhdsWithin_le_nhds hev0,
        nhdsWithin_le_nhds hevA] with h hneg hE hh hxa
      have hD' : xr f s h ∈ Dminus f := (hside h (le_trans hh (min_le_right _ _))).2 hneg
      exact hE (ne_of_lt hneg) hxa (ne_of_lt hD')
    have hu := tendsto_nhds_unique hB' (hA.congr' (hev.mono fun h e => e.symm))
    have hfin := (hcl'.tendsto Lm).comp hLm
    have e : (fun L : R2 →L[ℝ] ℂ => L (normal f s)) Lm = -bdryInt f (dnxGam f (Gimp k a 1)) ψ s - ψ s / 2 := by
      simp only; rw [hnorm, map_neg, hu, hval]; ring
    rw [← e]; exact hfin

end BB

open MeasureTheory Set Metric Filter Topology RoughSurfaceScattering GCD

namespace BB
open SLN DLN

/-- Lift `f` far from `s` so that it stays above `a` uniformly, keeping it unchanged near `s`. -/
lemma local_mod (f : ℝ → ℝ) (hf : IsBC1Alpha 1 f) (a : ℝ) (ha : ∀ t, a < f t) (s : ℝ) :
    ∃ g : ℝ → ℝ, IsBC1Alpha 1 g ∧ (∀ t, |t - s| < 2 → g t = f t) ∧ (∀ t, a < g t) ∧
      a < finf g ∧ (∀ t, |t - s| < 2 → deriv g t = deriv f t) := by
  have hf0 := hf.1.continuous
  obtain ⟨Bf, hBf⟩ := hf.2.2.1
  obtain ⟨B, hB⟩ := hf.2.2.2.1
  obtain ⟨Lf, hL1⟩ := hf.2.2.2.2
  let χ : ContDiffBump s := ⟨2, 3, by norm_num, by norm_num⟩
  have hχd := χ.contDiff (n := ⊤)
  obtain ⟨hχdiff, hχ'cd⟩ := contDiff_infty_iff_deriv.1 hχd
  obtain ⟨hχ'diff, hχ''cd⟩ := contDiff_infty_iff_deriv.1 hχ'cd
  have hcs : HasCompactSupport (χ : ℝ → ℝ) := χ.hasCompactSupport
  obtain ⟨B1, hB1⟩ := hχ'cd.continuous.bounded_above_of_compact_support hcs.deriv
  obtain ⟨B2, hB2⟩ := hχ''cd.continuous.bounded_above_of_compact_support hcs.deriv.deriv
  have hlip := lip_of_deriv (deriv χ) hχ'diff B2 (fun t => by simpa [Real.norm_eq_abs] using hB2 t)
  set C0 := Bf + |a| + 1
  have hBf0 : 0 ≤ Bf := le_trans (abs_nonneg _) (hBf 0)
  have hC0 : 0 ≤ C0 := by positivity
  set g : ℝ → ℝ := fun t => f t + C0 * (1 - χ t) with hg
  have hnear : ∀ t, |t - s| ≤ 2 → χ t = 1 := fun t ht =>
    χ.one_of_mem_closedBall (by rw [mem_closedBall, Real.dist_eq]; exact ht)
  have hfar : ∀ t, 3 ≤ |t - s| → χ t = 0 := fun t ht => by
    apply Function.notMem_support.1
    rw [χ.support_eq, mem_ball, Real.dist_eq, not_lt]; exact ht
  have h01 : ∀ t, 0 ≤ 1 - χ t ∧ 1 - χ t ≤ 1 := fun t => ⟨by linarith [χ.le_one (x := t)],
    by linarith [χ.nonneg (x := t)]⟩
  have hdg : ∀ t, HasDerivAt g (deriv f t + C0 * (0 - deriv χ t)) t := fun t =>
    (hf.1 t).hasDerivAt.add (((hasDerivAt_const t (1 : ℝ)).sub (hχdiff t).hasDerivAt).const_mul C0)
  have hdg' : deriv g = fun t => deriv f t + C0 * (0 - deriv χ t) := funext fun t => (hdg t).deriv
  obtain ⟨t0, ht0, hmin⟩ := isCompact_Icc.exists_isMinOn (nonempty_Icc.2 (by linarith : s - 3 ≤ s + 3))
    hf0.continuousOn
  set m := min (f t0) (|a| + 1)
  have hm : a < m := lt_min (ha t0) (by linarith [le_abs_self a])
  have hlow : ∀ t, m ≤ g t := fun t => by
    by_cases ht : |t - s| ≤ 3
    · have hti : t ∈ Icc (s - 3) (s + 3) := by
        constructor <;> linarith [(abs_le.1 ht).1, (abs_le.1 ht).2]
      have := hmin hti
      simp only [g]
      nlinarith [(h01 t).1, min_le_left (f t0) (|a| + 1), show f t0 ≤ f t from this]
    · push_neg at ht
      simp only [g, hfar t ht.le, sub_zero, mul_one]
      have := (abs_le.1 (hBf t)).1
      have : m ≤ |a| + 1 := min_le_right _ _
      simp only [C0]; linarith
  refine ⟨g, ⟨fun t => (hdg t).differentiableAt, ?_, ⟨Bf + C0, fun t => ?_⟩, ⟨B + C0 * B1, fun t => ?_⟩,
    ⟨Lf + C0 * B2, fun u v => ?_⟩⟩, fun t ht => ?_, fun t => lt_of_lt_of_le hm (hlow t), ?_, fun t ht => ?_⟩
  · rw [hdg']; exact hf.2.1.add (continuous_const.mul (continuous_const.sub hχ'cd.continuous))
  · simp only [g]
    have := hBf t
    have h1 : |C0 * (1 - χ t)| ≤ C0 := by
      rw [abs_mul, abs_of_nonneg hC0, abs_of_nonneg (h01 t).1]
      exact mul_le_of_le_one_right hC0 (h01 t).2
    exact le_trans (abs_add_le _ _) (by linarith)
  · rw [hdg']
    simp only
    have h1 : |C0 * (0 - deriv χ t)| ≤ C0 * B1 := by
      rw [abs_mul, abs_of_nonneg hC0, zero_sub, abs_neg]
      exact mul_le_mul_of_nonneg_left (by simpa [Real.norm_eq_abs] using hB1 t) hC0
    exact le_trans (abs_add_le _ _) (by linarith [hB t])
  · rw [hdg', Real.rpow_one]
    simp only
    have h1 := hL1 u v
    rw [Real.rpow_one] at h1
    have h2 := hlip u v
    have e : deriv f u + C0 * (0 - deriv χ u) - (deriv f v + C0 * (0 - deriv χ v)) =
        (deriv f u - deriv f v) - C0 * (deriv χ u - deriv χ v) := by ring
    rw [e]
    refine le_trans (abs_sub _ _) ?_
    rw [abs_mul, abs_of_nonneg hC0]
    nlinarith [mul_le_mul_of_nonneg_left h2 hC0]
  · simp only [g, hnear t ht.le, sub_self, mul_zero, add_zero]
  · exact lt_of_lt_of_le hm (le_ciInf hlow)
  · have hev : g =ᶠ[𝓝 t] f := by
      have ho : IsOpen {u : ℝ | |u - s| < 2} :=
        isOpen_lt (continuous_abs.comp (continuous_id.sub continuous_const)) continuous_const
      filter_upwards [ho.mem_nhds ht] with u hu
      simp only [g, hnear u (le_of_lt hu), sub_self, mul_zero, add_zero]
    exact hev.deriv_eq

end BB

open MeasureTheory Set Metric Filter Topology RoughSurfaceScattering GCD

namespace BB
open SLN DLN

lemma bc0_transfer (f g : ℝ → ℝ) (hfd : Differentiable ℝ f) (B : ℝ) (hB : ∀ t, |deriv f t| ≤ B)
    (α : ℝ) (hα0 : 0 < α) (ψ : ℝ → ℂ) (hψ : IsBC0AlphaGam f α ψ) : IsBC0AlphaGam g α ψ := by
  obtain ⟨H, hH⟩ := hψ.2.2
  have hB0 : 0 ≤ B := le_trans (abs_nonneg _) (hB 0)
  refine ⟨hψ.1, hψ.2.1, ⟨max H 0 * (1 + B) ^ α, fun s t => ?_⟩⟩
  have h1 : ‖gpt f s - gpt f t‖ ≤ (1 + B) * ‖gpt g s - gpt g t‖ := by
    refine le_trans (gpt_sub_le f hfd B hB t s) ?_
    refine mul_le_mul_of_nonneg_left ?_ (by linarith)
    have := (comp_le (gpt g s - gpt g t)).1
    simpa [PiLp.sub_apply, gpt0] using this
  calc ‖ψ s - ψ t‖ ≤ H * ‖gpt f s - gpt f t‖ ^ α := hH s t
    _ ≤ max H 0 * ‖gpt f s - gpt f t‖ ^ α :=
        mul_le_mul_of_nonneg_right (le_max_left _ _) (Real.rpow_nonneg (norm_nonneg _) _)
    _ ≤ max H 0 * ((1 + B) * ‖gpt g s - gpt g t‖) ^ α :=
        mul_le_mul_of_nonneg_left (Real.rpow_le_rpow (norm_nonneg _) h1 hα0.le) (le_max_right _ _)
    _ = _ := by rw [Real.mul_rpow (by linarith) (norm_nonneg _)]; ring

set_option maxHeartbeats 2000000 in
/-- The normal derivative jump of the single layer (no assumption `a < inf f`). -/
theorem sl_njump (f : ℝ → ℝ) (hf : IsBC1Alpha 1 f) (k : ℝ) (hk : 0 < k) (α : ℝ) (hα0 : 0 < α)
    (hα1 : α < 1) (a : ℝ) (ha : ∀ t, a < f t) (ψ : ℝ → ℂ) (hψ : IsBC0AlphaGam f α ψ) (s : ℝ) :
    Tendsto (fun x => fderiv ℝ (fun y => singleLayer f k a 1 ψ y) x (normal f s))
        (𝓝[Dplus f] (gpt f s))
        (𝓝 (-bdryInt f (dnxGam f (Gimp k a 1)) ψ s + ψ s / 2)) ∧
    Tendsto (fun x => fderiv ℝ (fun y => singleLayer f k a 1 ψ y) x (normal f s))
        (𝓝[Dminus f] (gpt f s))
        (𝓝 (-bdryInt f (dnxGam f (Gimp k a 1)) ψ s - ψ s / 2)) := by
  have hfd := hf.1
  have hf0 := hfd.continuous
  obtain ⟨g, hg, hgeq, hga, hgaf, hgd⟩ := local_mod f hf a ha s
  have hg0 := hg.1.continuous
  obtain ⟨Bf, hBf⟩ := hf.2.2.1
  obtain ⟨Bg, hBg⟩ := hg.2.2.1
  obtain ⟨B, hB⟩ := hf.2.2.2.1
  obtain ⟨B', hB'⟩ := hg.2.2.2.1
  have hψg : IsBC0AlphaGam g α ψ := bc0_transfer f g hfd B hB α hα0 ψ hψ
  have hs2 : |s - s| < 2 := by simp
  have hpt : gpt g s = gpt f s := by simp [gpt, hgeq s hs2]
  have hgpt : ∀ t, |t - s| < 2 → gpt g t = gpt f t := fun t ht => by simp [gpt, hgeq t ht]
  have hN : ∀ t, |t - s| < 2 → arcDen g t = arcDen f t := fun t ht => by simp [arcDen, hgd t ht]
  have hnu : normalUp g s = normalUp f s := by simp [normalUp, normal, arcDen, hgd s hs2]
  have hnorm : normal g s = normal f s := by simp [normal, arcDen, hgd s hs2]
  set ν := normalUp f s
  set Bt := max Bf Bg + 1
  obtain ⟨Cf, hCf⟩ := Gimp_offdiag_decay k hk a Bt 1 one_pos
  set ρ := min (1 / 2) ((f s - a) / 2)
  have hρ : 0 < ρ := lt_min (by norm_num) (by linarith [ha s])
  obtain ⟨Mψ, hMψ⟩ := hψ.2.1
  set Bd := max B B'
  have hBd : ∀ t, |deriv f t| ≤ Bd ∧ |deriv g t| ≤ Bd := fun t =>
    ⟨le_trans (hB t) (le_max_left _ _), le_trans (hB' t) (le_max_right _ _)⟩
  have hball : ∀ x ∈ ball (gpt f s) ρ, a < x 1 ∧ x 1 ≤ Bt ∧ |x 0 - s| < 1 / 2 := fun x hx => by
    rw [mem_ball, dist_eq_norm] at hx
    have h0 := (comp_le (x - gpt f s)).1; have h1 := (comp_le (x - gpt f s)).2
    simp only [PiLp.sub_apply, gpt0, gpt1] at h0 h1
    have hr1 : ρ ≤ 1 / 2 := min_le_left _ _
    have hr2 : ρ ≤ (f s - a) / 2 := min_le_right _ _
    refine ⟨?_, ?_, by linarith⟩
    · linarith [(abs_le.1 (le_trans h1 hx.le)).1]
    · have := (abs_le.1 (hBf s)).2
      simp only [Bt]; linarith [(abs_le.1 (le_trans h1 hx.le)).2, le_max_left Bf Bg]
  have hsepf : ∀ x ∈ ball (gpt f s) ρ, ∀ t, 2 ≤ |t - s| → 1 ≤ ‖x - gpt f t‖ ∧ 1 ≤ ‖x - gpt g t‖ :=
    fun x hx t ht => by
      have h0 := (hball x hx).2.2
      have e1 : 1 ≤ |x 0 - t| := by
        have := abs_sub_abs_le_abs_sub (t - s) (x 0 - s)
        rw [show t - s - (x 0 - s) = -(x 0 - t) by ring, abs_neg] at this; linarith
      constructor
      · exact le_trans e1 (by simpa [gpt0] using (comp_le (x - gpt f t)).1)
      · exact le_trans e1 (by simpa [gpt0] using (comp_le (x - gpt g t)).1)
  set d : R2 → ℝ → (R2 →L[ℝ] ℂ) := fun x t =>
    (ψ t * (arcDen f t : ℂ)) • Nf f k a x t - (ψ t * (arcDen g t : ℂ)) • Nf g k a x t with hd
  have hd0 : ∀ x t, |t - s| < 2 → d x t = 0 := fun x t ht => by
    simp only [d, Nf, hgpt t ht, hN t ht, sub_self]
  set K := 2 * (max Mψ 0 * (1 + Bd) * (max Cf 0 * 2 ^ (3 / 2 : ℝ)))
  have hBd0 : 0 ≤ 1 + Bd := by linarith [le_trans (abs_nonneg _) (hBd 0).1]
  have hMB : 0 ≤ max Mψ 0 * (1 + Bd) := mul_nonneg (le_max_right _ _) hBd0
  have hK0 : 0 ≤ K := mul_nonneg zero_le_two (mul_nonneg hMB
    (mul_nonneg (le_max_right _ _) (by positivity)))
  have hdb : ∀ x ∈ ball (gpt f s) ρ, ∀ t, ‖d x t‖ ≤ K * (1 + |s - t|) ^ (-(3 / 2 : ℝ)) := by
    intro x hx t
    have hw0 : 0 ≤ (1 + |s - t|) ^ (-(3 / 2 : ℝ)) := Real.rpow_nonneg (by positivity) _
    by_cases ht : |t - s| < 2
    · rw [hd0 x t ht, norm_zero]; exact mul_nonneg hK0 hw0
    push_neg at ht
    obtain ⟨hxa, hxB, hx0⟩ := hball x hx
    have hsh := decay_shift (x 0) s t (by linarith)
    have term : ∀ (h : ℝ → ℝ), (∀ t, |h t| ≤ Bf ∨ |h t| ≤ Bg) → (∀ t, a < h t) →
        (∀ t, |deriv h t| ≤ Bd) → 1 ≤ ‖x - gpt h t‖ →
        ‖(ψ t * (arcDen h t : ℂ)) • Nf h k a x t‖ ≤
          max Mψ 0 * (1 + Bd) * (max Cf 0 * 2 ^ (3 / 2 : ℝ)) * (1 + |s - t|) ^ (-(3 / 2 : ℝ)) := by
      intro h hhb hha hhd hsep
      have hy1 : a < gpt h t 1 := by rw [gpt1]; exact hha t
      have hy2 : gpt h t 1 ≤ Bt := by
        rw [gpt1]
        rcases hhb t with h1 | h1
        · have := (abs_le.1 h1).2; simp only [Bt]; linarith [le_max_left Bf Bg]
        · have := (abs_le.1 h1).2; simp only [Bt]; linarith [le_max_right Bf Bg]
      have hC := (hCf x (gpt h t) hxa hxB hy1 hy2 hsep 0 (by simp)).2.1
      rw [gpt0] at hC
      have hA := arcDen_le h Bd hhd t
      refine le_trans (smul_norm' _ _) ?_
      rw [norm_mul, Complex.norm_real, Real.norm_of_nonneg hA.1]
      have h1 : ‖ψ t‖ * arcDen h t ≤ max Mψ 0 * (1 + Bd) :=
        mul_le_mul (le_trans (hMψ t) (le_max_left _ _)) hA.2 hA.1 (le_max_right _ _)
      have h2 : ‖Nf h k a x t‖ ≤ max Cf 0 * 2 ^ (3 / 2 : ℝ) * (1 + |s - t|) ^ (-(3 / 2 : ℝ)) := by
        unfold Nf
        calc _ ≤ Cf * (1 + |x 0 - t|) ^ (-(3 / 2 : ℝ)) := hC
          _ ≤ max Cf 0 * (2 ^ (3 / 2 : ℝ) * (1 + |s - t|) ^ (-(3 / 2 : ℝ))) :=
              mul_le_mul (le_max_left _ _) hsh (Real.rpow_nonneg (by positivity) _) (le_max_right _ _)
          _ = _ := by ring
      calc _ ≤ max Mψ 0 * (1 + Bd) * (max Cf 0 * 2 ^ (3 / 2 : ℝ) * (1 + |s - t|) ^ (-(3 / 2 : ℝ))) :=
            mul_le_mul h1 h2 (norm_nonneg _) hMB
        _ = _ := by ring
    have t1 := term f (fun t => Or.inl (hBf t)) ha (fun t => (hBd t).1) (hsepf x hx t ht).1
    have t2 := term g (fun t => Or.inr (hBg t)) hga (fun t => (hBd t).2) (hsepf x hx t ht).2
    calc ‖d x t‖ ≤ _ := norm_sub_le _ _
      _ ≤ _ := add_le_add t1 t2
      _ = _ := by simp only [K]; ring
  have hdc : ∀ x ∈ ball (gpt f s) ρ, Continuous (d x) := by
    intro x hx
    obtain ⟨hxa, _, _⟩ := hball x hx
    refine continuous_iff_continuousAt.2 fun t => ?_
    by_cases ht : |t - s| < 2
    · have ho : IsOpen {u : ℝ | |u - s| < 2} :=
        isOpen_lt (continuous_abs.comp (continuous_id.sub continuous_const)) continuous_const
      have hev : d x =ᶠ[𝓝 t] fun _ => 0 := by
        filter_upwards [ho.mem_nhds ht] with u hu using hd0 x u hu
      exact continuousAt_const.congr hev.symm
    push_neg at ht
    have cterm : ∀ (h : ℝ → ℝ), Continuous h → Continuous (deriv h) → (∀ t, a < h t) →
        1 ≤ ‖x - gpt h t‖ →
        ContinuousAt (fun t => (ψ t * (arcDen h t : ℂ)) • Nf h k a x t) t := by
      intro h hh hhc hha hsep
      have hne : x ≠ gpt h t := fun e => by rw [e, sub_self, norm_zero] at hsep; linarith
      have hw : 0 < (x - refl a (gpt h t)) 1 := by rw [refl_gpt1]; linarith [hha t]
      have hD := Dx_contAt k hk a x (gpt h t) hne hw
      have hin : Continuous fun t : ℝ => (x, gpt h t) := continuous_const.prodMk (gpt_cont h hh)
      exact ((hψ.1.mul (Complex.continuous_ofReal.comp (arcDen_cont h hhc))).continuousAt).smul
        (hD.comp (f := fun t : ℝ => (x, gpt h t)) hin.continuousAt)
    exact (cterm f hf0 hf.2.1 ha (hsepf x hx t ht).1).sub (cterm g hg0 hg.2.1 hga (hsepf x hx t ht).2)
  have hbm : ball (gpt f s) ρ ∈ 𝓝 (gpt f s) := ball_mem_nhds _ hρ
  have hxs : gpt f s ∈ ball (gpt f s) ρ := mem_ball_self hρ
  have hdom : Integrable fun t : ℝ => K * (1 + |s - t|) ^ (-(3 / 2 : ℝ)) := by
    have h := integrable_one_add_norm (E := ℝ) (μ := volume) (r := 3 / 2) (by simp; norm_num)
    have h2 := h.comp_sub_left s
    exact (by simpa [Real.norm_eq_abs, Function.comp_def] using h2 :
      Integrable fun t : ℝ => (1 + |s - t|) ^ (-(3 / 2 : ℝ))).const_mul K
  have hdi : ∀ x ∈ ball (gpt f s) ρ, Integrable (d x) := fun x hx =>
    Integrable.mono' hdom (hdc x hx).aestronglyMeasurable (Eventually.of_forall (hdb x hx))
  have hDc : Tendsto (fun x => ∫ t, d x t) (𝓝 (gpt f s)) (𝓝 (∫ t, d (gpt f s) t)) := by
    refine tendsto_integral_filter_of_dominated_convergence _ ?_ ?_ hdom ?_
    · filter_upwards [hbm] with x hx using (hdc x hx).aestronglyMeasurable
    · filter_upwards [hbm] with x hx using Eventually.of_forall (hdb x hx)
    · refine Eventually.of_forall fun t => ?_
      by_cases ht : |t - s| < 2
      · simp only [hd0 _ t ht]; exact tendsto_const_nhds
      push_neg at ht
      have hts : t ≠ s := fun e => by rw [e, sub_self, abs_zero] at ht; linarith
      have c1' := Nf_contAt f k hk a ha s t hts
      have c2' := Nf_contAt g k hk a hga s t hts
      rw [hpt] at c2'
      simp only [d]
      exact (((continuousAt_const : ContinuousAt (fun _ : R2 => ψ t * (arcDen f t : ℂ)) _).smul c1').sub
        ((continuousAt_const : ContinuousAt (fun _ : R2 => ψ t * (arcDen g t : ℂ)) _).smul c2')).tendsto
  -- splitting of derivatives
  have hsplit : ∀ x ∈ ball (gpt f s) ρ, x 1 ≠ f (x 0) →
      fderiv ℝ (fun y => singleLayer f k a 1 ψ y) x =
        fderiv ℝ (fun y => singleLayer g k a 1 ψ y) x + ∫ t, d x t := by
    intro x hx hxΓ
    obtain ⟨hxa, _, hx0⟩ := hball x hx
    have hgx : g (x 0) = f (x 0) := hgeq _ (by linarith)
    obtain ⟨hFf, hFfi⟩ := sl_hasF_off f hf k hk α a ha ψ hψ x hxa hxΓ
    obtain ⟨hFg, hFgi⟩ := sl_hasF_off g hg k hk α a hga ψ hψg x hxa (by rw [hgx]; exact hxΓ)
    have e1 : fderiv ℝ (fun y => singleLayer f k a 1 ψ y) x =
        ∫ t, (ψ t * (arcDen f t : ℂ)) • fderiv ℝ (fun z => Gimp k a 1 z (gpt f t)) x := hFf.fderiv
    have e2 : fderiv ℝ (fun y => singleLayer g k a 1 ψ y) x =
        ∫ t, (ψ t * (arcDen g t : ℂ)) • fderiv ℝ (fun z => Gimp k a 1 z (gpt g t)) x := hFg.fderiv
    have e3 : ∫ t, d x t = (∫ t, (ψ t * (arcDen f t : ℂ)) • fderiv ℝ (fun z => Gimp k a 1 z (gpt f t)) x) -
        ∫ t, (ψ t * (arcDen g t : ℂ)) • fderiv ℝ (fun z => Gimp k a 1 z (gpt g t)) x :=
      integral_sub hFfi hFgi
    rw [e1, e2, e3]; abel
  -- splitting of the boundary integral
  have hbd : bdryInt f (dnxGam f (Gimp k a 1)) ψ s =
      bdryInt g (dnxGam g (Gimp k a 1)) ψ s + (∫ t, d (gpt f s) t) ν := by
    have hgi := bdry_int g hg k hk a hga hgaf s
    rw [hpt, hnu] at hgi
    have hgi2 : Integrable fun t => ψ t * ((arcDen g t : ℂ) * Nf g k a (gpt f s) t ν) :=
      hgi.bdd_mul hψ.1.aestronglyMeasurable (Eventually.of_forall fun t => hMψ t)
    have hdν := (hdi _ hxs).apply_continuousLinearMap ν
    unfold bdryInt
    rw [ContinuousLinearMap.integral_apply (hdi _ hxs) ν]
    have e : ∀ t, dnxGam f (Gimp k a 1) s t * ψ t * (arcDen f t : ℂ) =
        (fun t => dnxGam g (Gimp k a 1) s t * ψ t * (arcDen g t : ℂ)) t + d (gpt f s) t ν := by
      intro t
      simp only [d, dnxGam, Nf, hpt, hnu, ContinuousLinearMap.sub_apply,
        ContinuousLinearMap.smul_apply, smul_eq_mul, ν]
      ring
    simp_rw [e]
    have hgi3 : Integrable fun t => dnxGam g (Gimp k a 1) s t * ψ t * (arcDen g t : ℂ) :=
      hgi2.congr (Eventually.of_forall fun t => by simp only [dnxGam, Nf, hpt, hnu, ν]; ring)
    exact integral_add hgi3 hdν
  -- filters
  have hU : ∀ x ∈ ball (gpt f s) ρ, g (x 0) = f (x 0) := fun x hx =>
    hgeq _ (by linarith [(hball x hx).2.2])
  have hfp : 𝓝[Dplus g] (gpt g s) = 𝓝[Dplus f] (gpt f s) := by
    rw [hpt]; refine nhdsWithin_eq_nhdsWithin' hbm ?_
    ext x; simp only [mem_inter_iff, Dplus, mem_setOf_eq]
    constructor <;> rintro ⟨h1, h2⟩ <;> refine ⟨?_, h2⟩ <;> [rwa [hU x h2] at h1; rwa [hU x h2]]
  have hfm : 𝓝[Dminus g] (gpt g s) = 𝓝[Dminus f] (gpt f s) := by
    rw [hpt]; refine nhdsWithin_eq_nhdsWithin' hbm ?_
    ext x; simp only [mem_inter_iff, Dminus, mem_setOf_eq]
    constructor <;> rintro ⟨h1, h2⟩ <;> refine ⟨?_, h2⟩ <;> [rwa [hU x h2] at h1; rwa [hU x h2]]
  obtain ⟨Hp, Hm⟩ := sl_njump_haf g hg k hk α hα0 hα1 a hga hgaf ψ hψg s
  rw [hfp, hnorm] at Hp
  rw [hfm, hnorm] at Hm
  have hcl' : Continuous fun L : R2 →L[ℝ] ℂ => L (normal f s) :=
    continuous_id.clm_apply continuous_const
  have hnn : normal f s = -ν := by simp [ν, normalUp]
  constructor
  · have hsum := Hp.add ((hcl'.tendsto _).comp (hDc.mono_left (nhdsWithin_le_nhds (s := Dplus f))))
    have hval : -bdryInt g (dnxGam g (Gimp k a 1)) ψ s + ψ s / 2 +
        (fun L : R2 →L[ℝ] ℂ => L (normal f s)) (∫ t, d (gpt f s) t) =
        -bdryInt f (dnxGam f (Gimp k a 1)) ψ s + ψ s / 2 := by
      simp only; rw [hbd, hnn, map_neg]; ring
    rw [hval] at hsum
    refine hsum.congr' ?_
    filter_upwards [self_mem_nhdsWithin, nhdsWithin_le_nhds hbm] with x hx hxb
    have hxΓ : x 1 ≠ f (x 0) := ne_of_gt hx
    simp only [Function.comp_apply]
    rw [hsplit x hxb hxΓ, ContinuousLinearMap.add_apply]
  · have hsum := Hm.add ((hcl'.tendsto _).comp (hDc.mono_left (nhdsWithin_le_nhds (s := Dminus f))))
    have hval : -bdryInt g (dnxGam g (Gimp k a 1)) ψ s - ψ s / 2 +
        (fun L : R2 →L[ℝ] ℂ => L (normal f s)) (∫ t, d (gpt f s) t) =
        -bdryInt f (dnxGam f (Gimp k a 1)) ψ s - ψ s / 2 := by
      simp only; rw [hbd, hnn, map_neg]; ring
    rw [hval] at hsum
    refine hsum.congr' ?_
    filter_upwards [self_mem_nhdsWithin, nhdsWithin_le_nhds hbm] with x hx hxb
    have hxΓ : x 1 ≠ f (x 0) := ne_of_lt hx
    simp only [Function.comp_apply]
    rw [hsplit x hxb hxΓ, ContinuousLinearMap.add_apply]

end BB

open MeasureTheory Set Metric Filter Topology
open RoughSurfaceScattering

theorem solution (f : ℝ → ℝ) (hf : IsBC1Alpha 1 f) (k : ℝ) (hk : 0 < k)
    (α : ℝ) (hα0 : 0 < α) (hα1 : α < 1) (a : ℝ) (ha : ∀ t, a < f t) :
    (∀ ψ : ℝ → ℂ, IsBC0AlphaGam f α ψ → ∀ s : ℝ,
      Tendsto (fun x => fderiv ℝ (fun y => singleLayer f k a 1 ψ y) x (normal f s))
        (𝓝[Dplus f] (gpt f s))
        (𝓝 (-bdryInt f (dnxGam f (Gimp k a 1)) ψ s + ψ s / 2)) ∧
      Tendsto (fun x => fderiv ℝ (fun y => singleLayer f k a 1 ψ y) x (normal f s))
        (𝓝[Dminus f] (gpt f s))
        (𝓝 (-bdryInt f (dnxGam f (Gimp k a 1)) ψ s - ψ s / 2))) :=
  fun ψ hψ s => BB.sl_njump f hf k hk α hα0 hα1 a ha ψ hψ s
