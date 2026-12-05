-- Prove2me | solution 1 for RoughSurfaceScattering.upper_double_layer_interior_estimate
-- status  : SKETCH_ACCEPTED   (prove)
-- author  : @もち
-- created : 2026-12-05T01:31:51.056265+00:00
-- url     : https://prove2.me/submissions/774a4970-04bb-480a-ae20-955a47e576a0
-- note    : a sketch -- it imports a theorem that is still Open,
--           so it depends on `sorryAx` until that child is proved.

import Mathlib
import Definitions.hex_93.hex_e2.Def_RoughSurfaceScattering_Basic
import Theorems.hex_f8.hex_c5.Thm_RoughSurfaceScattering_Gimp_offdiag_decay
import Theorems.hex_4b.hex_8f.Thm_RoughSurfaceScattering_upper_double_layer_near_gamma_estimate

open MeasureTheory Complex
open scoped ContDiff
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
      rw [integral_add hA' hB', integral_smul, integral_smul,
        integral_const_mul, integral_const_mul]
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
    rw [integral_const_mul, integral_add (i0.const_mul _) (i1.const_mul _),
      integral_const_mul, integral_const_mul]
    rfl
  have hr' : (‖z‖ : ℂ) ≠ 0 := by exact_mod_cast hr.ne'
  have hpi : (Real.pi : ℂ) ≠ 0 := by exact_mod_cast Real.pi_ne_zero
  convert congrArg (fun X => (‖z‖ : ℂ) * Complex.exp (I * k * ‖z‖) / Real.pi * X) hint using 1
  field_simp


lemma contDiffAt_Pimp (k : ℝ) (hk : 0 < k) (z0 : R2) (hz : 0 < z0 1) :
    ContDiffAt ℝ ∞ (Pimp k 1) z0 := by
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
  have hn : ContDiffAt ℝ ∞ (fun z : R2 => ‖z‖) z0 := contDiffAt_norm ℝ hz0
  have hc : ContDiffAt ℝ ∞ (fun z : R2 => z 1) z0 := by
    have : ContDiff ℝ ∞ (fun z : R2 => z 1) :=
      (EuclideanSpace.proj (𝕜 := ℝ) (ι := Fin 2) 1).contDiff
    exact this.contDiffAt
  have ha : ContDiffAt ℝ ∞ (fun z : R2 => (‖z‖ + z 1) / ‖z‖) z0 :=
    (hn.add hc).div hn hr0.ne'
  have hq : ContDiffAt ℝ ∞ (fun z : R2 => (‖z‖, (‖z‖ + z 1) / ‖z‖)) z0 := hn.prodMk ha
  have hqΩ : (‖z0‖, (‖z0‖ + z0 1) / ‖z0‖) ∈ Ω := ⟨hr0, div_pos (by linarith) hr0⟩
  have hL : ∀ n m : ℕ, ContDiffAt ℝ ∞ (fun z : R2 => L k n m (‖z‖, (‖z‖ + z 1) / ‖z‖)) z0 := by
    intro n m
    have h : ContDiffOn ℝ ∞ (L k n m) Ω := contDiffOn_infty.2 fun N => contDiffOn_L k hk N n m
    have h' : ContDiffAt ℝ ∞ (L k n m) (‖z0‖, (‖z0‖ + z0 1) / ‖z0‖) :=
      h.contDiffAt (isOpen_Ω.mem_nhds hqΩ)
    exact ContDiffAt.comp (g := L k n m) (f := fun z : R2 => (‖z‖, (‖z‖ + z 1) / ‖z‖)) z0 h' hq
  have hof : ∀ g : R2 → ℝ, ContDiffAt ℝ ∞ g z0 → ContDiffAt ℝ ∞ (fun z => ((g z : ℝ) : ℂ)) z0 :=
    fun g hg => Complex.ofRealCLM.contDiff.contDiffAt.comp z0 hg
  have hexp : ContDiffAt ℝ ∞ (fun z : R2 => Complex.exp (I * k * ‖z‖)) z0 := by
    have h1 : ContDiffAt ℝ ∞ (fun z : R2 => I * (k : ℂ) * ((‖z‖ : ℝ) : ℂ)) z0 :=
      contDiffAt_const.mul (hof _ hn)
    exact h1.cexp
  have hH : ContDiffAt ℝ ∞ (fun z : R2 => Complex.exp (I * k * ‖z‖) / Real.pi *
      ((((‖z‖ + z 1) / ‖z‖ : ℝ) : ℂ) * L k 0 2 (‖z‖, (‖z‖ + z 1) / ‖z‖) +
        I * ((((‖z‖ + z 1) / ‖z‖ : ℝ) : ℂ) - 1) * L k 1 2 (‖z‖, (‖z‖ + z 1) / ‖z‖))) z0 :=
    (hexp.div_const _).mul (((hof _ ha).mul (hL 0 2)).add
      ((contDiffAt_const.mul ((hof _ ha).sub contDiffAt_const)).mul (hL 1 2)))
  refine hH.congr_of_eventuallyEq ?_
  filter_upwards [hV.mem_nhds hz0V] with z hzV
  exact Pimp_eq k hk z hzV.1 hzV.2

lemma contDiff_powerSeries (c : ℕ → ℝ)
    (hc : ∀ r : ℝ, 0 ≤ r → Summable fun n => |c n| * r ^ n) :
    ContDiff ℝ ∞ (fun t : ℝ => ∑' n, c n * t ^ n) := by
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

lemma contDiff_PJ : ContDiff ℝ ∞ PJ := by
  refine contDiff_powerSeries cJ fun r hr => ?_
  refine (Real.summable_pow_div_factorial r).of_nonneg_of_le (fun n => by positivity) fun n => ?_
  have hf : (0 : ℝ) < n.factorial := by exact_mod_cast n.factorial_pos
  rw [cJ, abs_div, abs_pow, abs_neg, abs_one, one_pow, abs_of_pos (by positivity),
    div_mul_eq_mul_div, one_mul]
  exact div_le_div_of_nonneg_left (by positivity) hf (fact_sq_ge n)

lemma contDiff_PS : ContDiff ℝ ∞ PS := by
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

lemma contDiff_tq (k : ℝ) : ContDiff ℝ ∞ (tq k) := by
  have : tq k = fun y : R2 => (k ^ 2 / 4) * ‖y‖ ^ 2 := by
    funext y; unfold tq; ring
  rw [this]
  exact contDiff_const.mul (contDiff_norm_sq ℝ)

lemma contDiff_aF (k : ℝ) : ContDiff ℝ ∞ (aF k) :=
  Complex.ofRealCLM.contDiff.comp (contDiff_PJ.comp (contDiff_tq k))

lemma contDiff_bF (k : ℝ) : ContDiff ℝ ∞ (bF k) := by
  have h1 : ContDiff ℝ ∞ (fun y : R2 => (PJ (tq k y) : ℂ)) := contDiff_aF k
  have h2 : ContDiff ℝ ∞ (fun y : R2 =>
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

lemma contDiffAt_PhiZ (k : ℝ) (z : R2) (hz : z ≠ 0) : ContDiffAt ℝ ∞ (PhiZ k) z := by
  have hn : ContDiffAt ℝ ∞ (fun z : R2 => ‖z‖) z := contDiffAt_norm ℝ hz
  have hpos : 0 < ‖z‖ := norm_pos_iff.mpr hz
  have hinv : ContDiffAt ℝ ∞ (fun z : R2 => 1 / ‖z‖) z := contDiffAt_const.div hn hpos.ne'
  have hlog : ContDiffAt ℝ ∞ (fun z : R2 => Real.log (1 / ‖z‖)) z :=
    (Real.contDiffAt_log.mpr (by positivity)).comp z hinv
  have hreal : ContDiffAt ℝ ∞ (fun z : R2 => 1 / (2 * Real.pi) * Real.log (1 / ‖z‖)) z :=
    contDiffAt_const.mul hlog
  have hc : ContDiffAt ℝ ∞
      (fun z : R2 => ((1 / (2 * Real.pi) * Real.log (1 / ‖z‖) : ℝ) : ℂ)) z :=
    Complex.ofRealCLM.contDiff.contDiffAt.comp z hreal
  exact ((contDiff_aF k).contDiffAt.mul hc).add (contDiff_bF k).contDiffAt


lemma contDiff_refl (a : ℝ) : ContDiff ℝ ∞ (RoughSurfaceScattering.refl a) := by
  unfold RoughSurfaceScattering.refl pt
  have e : (fun y : R2 => !₂[y 0, 2 * a - y 1]) =
      fun y => (WithLp.linearEquiv 2 ℝ (Fin 2 → ℝ)).symm ![y 0, 2 * a - y 1] := rfl
  rw [e]
  refine (LinearEquiv.toContinuousLinearEquiv
    (WithLp.linearEquiv 2 ℝ (Fin 2 → ℝ)).symm).contDiff.comp ?_
  refine contDiff_pi.2 fun i => ?_
  have h0 : ContDiff ℝ ∞ (fun y : R2 => y 0) := (EuclideanSpace.proj (𝕜 := ℝ) (ι := Fin 2) 0).contDiff
  have h1 : ContDiff ℝ ∞ (fun y : R2 => y 1) := (EuclideanSpace.proj (𝕜 := ℝ) (ι := Fin 2) 1).contDiff
  fin_cases i
  · simpa using h0
  · simpa using contDiff_const.sub h1

lemma refl_one (a : ℝ) (y : R2) : RoughSurfaceScattering.refl a y 1 = 2 * a - y 1 := by simp [RoughSurfaceScattering.refl, pt]

end GCD

open GCD in
theorem GCD.Gimp_smooth_pos (k : ℝ) (hk : 0 < k) (a : ℝ) (x y : R2) (hxy : x ≠ y)
    (hx : a < x 1) (hy : a < y 1) :
    ContDiffAt ℝ ∞ (fun p : R2 × R2 => Gimp k a 1 p.1 p.2) (x, y) := by
  have hsub : ContDiff ℝ ∞ (fun p : R2 × R2 => p.1 - p.2) := contDiff_fst.sub contDiff_snd
  have hsubr : ContDiff ℝ ∞ (fun p : R2 × R2 => p.1 - RoughSurfaceScattering.refl a p.2) :=
    contDiff_fst.sub ((contDiff_refl a).comp contDiff_snd)
  have hxr : x ≠ RoughSurfaceScattering.refl a y := by
    intro h
    have := congrArg (fun v : R2 => v 1) h
    simp only [refl_one] at this
    linarith
  have h1 : ContDiffAt ℝ ∞ (fun p : R2 × R2 => PhiZ k (p.1 - p.2)) (x, y) :=
    ContDiffAt.comp (g := PhiZ k) (f := fun p : R2 × R2 => p.1 - p.2) (x, y) (contDiffAt_PhiZ k (x - y) (sub_ne_zero.2 hxy)) hsub.contDiffAt
  have h2 : ContDiffAt ℝ ∞ (fun p : R2 × R2 => PhiZ k (p.1 - RoughSurfaceScattering.refl a p.2)) (x, y) :=
    ContDiffAt.comp (g := PhiZ k) (f := fun p : R2 × R2 => p.1 - RoughSurfaceScattering.refl a p.2) (x, y) (contDiffAt_PhiZ k (x - RoughSurfaceScattering.refl a y) (sub_ne_zero.2 hxr)) hsubr.contDiffAt
  have hpos : 0 < (x - RoughSurfaceScattering.refl a y) 1 := by
    simp only [PiLp.sub_apply, refl_one]; linarith
  have h3 : ContDiffAt ℝ ∞ (fun p : R2 × R2 => Pimp k 1 (p.1 - RoughSurfaceScattering.refl a p.2)) (x, y) :=
    ContDiffAt.comp (g := Pimp k 1) (f := fun p : R2 × R2 => p.1 - RoughSurfaceScattering.refl a p.2) (x, y) (contDiffAt_Pimp k hk (x - RoughSurfaceScattering.refl a y) hpos) hsubr.contDiffAt
  refine ((h1.add h2).add h3).congr_of_eventuallyEq ?_
  have hc1 : Continuous (fun p : R2 × R2 => p.1 - p.2) := hsub.continuous
  have hc2 : Continuous (fun p : R2 × R2 => p.1 - RoughSurfaceScattering.refl a p.2) := hsubr.continuous
  have o1 : IsOpen {p : R2 × R2 | p.1 - p.2 ≠ 0} := isOpen_ne_fun hc1 continuous_const
  have o2 : IsOpen {p : R2 × R2 | p.1 - RoughSurfaceScattering.refl a p.2 ≠ 0} := isOpen_ne_fun hc2 continuous_const
  filter_upwards [o1.mem_nhds (show (x, y) ∈ {p : R2 × R2 | p.1 - p.2 ≠ 0} from
      sub_ne_zero.2 hxy),
    o2.mem_nhds (show (x, y) ∈ {p : R2 × R2 | p.1 - RoughSurfaceScattering.refl a p.2 ≠ 0} from sub_ne_zero.2 hxr)]
    with p hp1 hp2
  simp only [Gimp]
  rw [Phi_eq_PhiZ k hk p.1 p.2 (sub_ne_zero.1 hp1),
    Phi_eq_PhiZ k hk p.1 (RoughSurfaceScattering.refl a p.2) (sub_ne_zero.1 hp2)]

namespace GCD

noncomputable def flipv (z : R2) : R2 := pt (z 0) (-(z 1))

lemma flipv_one (z : R2) : flipv z 1 = -(z 1) := by simp [flipv, pt]

lemma norm_flipv (z : R2) : ‖flipv z‖ = ‖z‖ := by
  rw [EuclideanSpace.norm_eq, EuclideanSpace.norm_eq, Fin.sum_univ_two, Fin.sum_univ_two]
  simp [flipv, pt]

lemma Pimp_neg (k : ℝ) (z : R2) : Pimp k (-1) z = Pimp k 1 (flipv z) := by
  unfold Pimp
  rw [norm_flipv, flipv_one]
  congr 1
  refine integral_congr_ae (Filter.Eventually.of_forall fun t => ?_)
  simp only
  push_cast
  ring_nf

lemma contDiff_flipv : ContDiff ℝ ∞ flipv := by
  unfold flipv pt
  have e : (fun y : R2 => !₂[y 0, -(y 1)]) =
      fun y => (WithLp.linearEquiv 2 ℝ (Fin 2 → ℝ)).symm ![y 0, -(y 1)] := rfl
  rw [e]
  refine (LinearEquiv.toContinuousLinearEquiv
    (WithLp.linearEquiv 2 ℝ (Fin 2 → ℝ)).symm).contDiff.comp ?_
  refine contDiff_pi.2 fun i => ?_
  have h0 : ContDiff ℝ ∞ (fun y : R2 => y 0) := (EuclideanSpace.proj (𝕜 := ℝ) (ι := Fin 2) 0).contDiff
  have h1 : ContDiff ℝ ∞ (fun y : R2 => y 1) := (EuclideanSpace.proj (𝕜 := ℝ) (ι := Fin 2) 1).contDiff
  fin_cases i
  · simpa using h0
  · simpa using h1.neg

end GCD

open GCD in
theorem GCD.Gimp_smooth_neg (k : ℝ) (hk : 0 < k) (a : ℝ) (x y : R2) (hxy : x ≠ y)
    (hx : x 1 < a) (hy : y 1 < a) :
    ContDiffAt ℝ ∞ (fun p : R2 × R2 => Gimp k a (-1) p.1 p.2) (x, y) := by
  have hsub : ContDiff ℝ ∞ (fun p : R2 × R2 => p.1 - p.2) := contDiff_fst.sub contDiff_snd
  have hsubr : ContDiff ℝ ∞ (fun p : R2 × R2 => p.1 - RoughSurfaceScattering.refl a p.2) :=
    contDiff_fst.sub ((contDiff_refl a).comp contDiff_snd)
  have hxr : x ≠ RoughSurfaceScattering.refl a y := by
    intro h
    have := congrArg (fun v : R2 => v 1) h
    simp only [refl_one] at this
    linarith
  have h1 : ContDiffAt ℝ ∞ (fun p : R2 × R2 => PhiZ k (p.1 - p.2)) (x, y) :=
    ContDiffAt.comp (g := PhiZ k) (f := fun p : R2 × R2 => p.1 - p.2) (x, y)
      (contDiffAt_PhiZ k (x - y) (sub_ne_zero.2 hxy)) hsub.contDiffAt
  have h2 : ContDiffAt ℝ ∞ (fun p : R2 × R2 => PhiZ k (p.1 - RoughSurfaceScattering.refl a p.2)) (x, y) :=
    ContDiffAt.comp (g := PhiZ k) (f := fun p : R2 × R2 => p.1 - RoughSurfaceScattering.refl a p.2) (x, y)
      (contDiffAt_PhiZ k (x - RoughSurfaceScattering.refl a y) (sub_ne_zero.2 hxr)) hsubr.contDiffAt
  have hpos : 0 < flipv (x - RoughSurfaceScattering.refl a y) 1 := by
    rw [flipv_one]; simp only [PiLp.sub_apply, refl_one]; linarith
  have h3 : ContDiffAt ℝ ∞ (fun p : R2 × R2 => Pimp k 1 (flipv (p.1 - RoughSurfaceScattering.refl a p.2))) (x, y) :=
    ContDiffAt.comp (g := Pimp k 1)
      (f := fun p : R2 × R2 => flipv (p.1 - RoughSurfaceScattering.refl a p.2)) (x, y)
      (contDiffAt_Pimp k hk _ hpos) (contDiff_flipv.comp hsubr).contDiffAt
  refine ((h1.add h2).add h3).congr_of_eventuallyEq ?_
  have hc1 : Continuous (fun p : R2 × R2 => p.1 - p.2) := hsub.continuous
  have hc2 : Continuous (fun p : R2 × R2 => p.1 - RoughSurfaceScattering.refl a p.2) := hsubr.continuous
  have o1 : IsOpen {p : R2 × R2 | p.1 - p.2 ≠ 0} := isOpen_ne_fun hc1 continuous_const
  have o2 : IsOpen {p : R2 × R2 | p.1 - RoughSurfaceScattering.refl a p.2 ≠ 0} :=
    isOpen_ne_fun hc2 continuous_const
  filter_upwards [o1.mem_nhds (show (x, y) ∈ {p : R2 × R2 | p.1 - p.2 ≠ 0} from
      sub_ne_zero.2 hxy),
    o2.mem_nhds (show (x, y) ∈ {p : R2 × R2 | p.1 - RoughSurfaceScattering.refl a p.2 ≠ 0} from
      sub_ne_zero.2 hxr)]
    with p hp1 hp2
  simp only [Gimp]
  rw [Phi_eq_PhiZ k hk p.1 p.2 (sub_ne_zero.1 hp1),
    Phi_eq_PhiZ k hk p.1 (RoughSurfaceScattering.refl a p.2) (sub_ne_zero.1 hp2), Pimp_neg]


open MeasureTheory Complex Filter Topology
open scoped ContDiff
open RoughSurfaceScattering

namespace GND
open GCD

lemma contDiffAt_Pimp' (k : ℝ) (hk : 0 < k) (z0 : R2) (hz0' : z0 ≠ 0) (hpos : 0 < ‖z0‖ + z0 1) :
    ContDiffAt ℝ ∞ (Pimp k 1) z0 := by
  have hr0 : 0 < ‖z0‖ := norm_pos_iff.2 hz0'
  have hz0 : z0 ≠ 0 := hz0'
  have hc1 : Continuous fun z : R2 => z 1 := by fun_prop
  set V : Set R2 := {z | 0 < ‖z‖ ∧ 0 < ‖z‖ + z 1}
  have hV : IsOpen V :=
    (isOpen_lt continuous_const continuous_norm).inter
      (isOpen_lt continuous_const (continuous_norm.add hc1))
  have hz0V : z0 ∈ V := ⟨hr0, hpos⟩
  have hn : ContDiffAt ℝ ∞ (fun z : R2 => ‖z‖) z0 := contDiffAt_norm ℝ hz0
  have hc : ContDiffAt ℝ ∞ (fun z : R2 => z 1) z0 := by
    have : ContDiff ℝ ∞ (fun z : R2 => z 1) :=
      (EuclideanSpace.proj (𝕜 := ℝ) (ι := Fin 2) 1).contDiff
    exact this.contDiffAt
  have ha : ContDiffAt ℝ ∞ (fun z : R2 => (‖z‖ + z 1) / ‖z‖) z0 :=
    (hn.add hc).div hn hr0.ne'
  have hq : ContDiffAt ℝ ∞ (fun z : R2 => (‖z‖, (‖z‖ + z 1) / ‖z‖)) z0 := hn.prodMk ha
  have hqΩ : (‖z0‖, (‖z0‖ + z0 1) / ‖z0‖) ∈ Ω := ⟨hr0, div_pos hpos hr0⟩
  have hL : ∀ n m : ℕ, ContDiffAt ℝ ∞ (fun z : R2 => L k n m (‖z‖, (‖z‖ + z 1) / ‖z‖)) z0 := by
    intro n m
    have h : ContDiffOn ℝ ∞ (L k n m) Ω := contDiffOn_infty.2 fun N => contDiffOn_L k hk N n m
    have h' : ContDiffAt ℝ ∞ (L k n m) (‖z0‖, (‖z0‖ + z0 1) / ‖z0‖) :=
      h.contDiffAt (isOpen_Ω.mem_nhds hqΩ)
    exact ContDiffAt.comp (g := L k n m) (f := fun z : R2 => (‖z‖, (‖z‖ + z 1) / ‖z‖)) z0 h' hq
  have hof : ∀ g : R2 → ℝ, ContDiffAt ℝ ∞ g z0 → ContDiffAt ℝ ∞ (fun z => ((g z : ℝ) : ℂ)) z0 :=
    fun g hg => Complex.ofRealCLM.contDiff.contDiffAt.comp z0 hg
  have hexp : ContDiffAt ℝ ∞ (fun z : R2 => Complex.exp (I * k * ‖z‖)) z0 := by
    have h1 : ContDiffAt ℝ ∞ (fun z : R2 => I * (k : ℂ) * ((‖z‖ : ℝ) : ℂ)) z0 :=
      contDiffAt_const.mul (hof _ hn)
    exact h1.cexp
  have hH : ContDiffAt ℝ ∞ (fun z : R2 => Complex.exp (I * k * ‖z‖) / Real.pi *
      ((((‖z‖ + z 1) / ‖z‖ : ℝ) : ℂ) * L k 0 2 (‖z‖, (‖z‖ + z 1) / ‖z‖) +
        I * ((((‖z‖ + z 1) / ‖z‖ : ℝ) : ℂ) - 1) * L k 1 2 (‖z‖, (‖z‖ + z 1) / ‖z‖))) z0 :=
    (hexp.div_const _).mul (((hof _ ha).mul (hL 0 2)).add
      ((contDiffAt_const.mul ((hof _ ha).sub contDiffAt_const)).mul (hL 1 2)))
  refine hH.congr_of_eventuallyEq ?_
  filter_upwards [hV.mem_nhds hz0V] with z hzV
  exact Pimp_eq k hk z hzV.1 hzV.2


theorem Gimp_smooth' (k : ℝ) (hk : 0 < k) (a : ℝ) (x y : R2) (hxy : x ≠ y)
    (hxr : x ≠ RoughSurfaceScattering.refl a y)
    (hpos : 0 < ‖x - RoughSurfaceScattering.refl a y‖ + (x - RoughSurfaceScattering.refl a y) 1) :
    ContDiffAt ℝ ∞ (fun p : R2 × R2 => Gimp k a 1 p.1 p.2) (x, y) := by
  have hsub : ContDiff ℝ ∞ (fun p : R2 × R2 => p.1 - p.2) := contDiff_fst.sub contDiff_snd
  have hsubr : ContDiff ℝ ∞ (fun p : R2 × R2 => p.1 - RoughSurfaceScattering.refl a p.2) :=
    contDiff_fst.sub ((contDiff_refl a).comp contDiff_snd)
  have h1 : ContDiffAt ℝ ∞ (fun p : R2 × R2 => PhiZ k (p.1 - p.2)) (x, y) :=
    ContDiffAt.comp (g := PhiZ k) (f := fun p : R2 × R2 => p.1 - p.2) (x, y) (contDiffAt_PhiZ k (x - y) (sub_ne_zero.2 hxy)) hsub.contDiffAt
  have h2 : ContDiffAt ℝ ∞ (fun p : R2 × R2 => PhiZ k (p.1 - RoughSurfaceScattering.refl a p.2)) (x, y) :=
    ContDiffAt.comp (g := PhiZ k) (f := fun p : R2 × R2 => p.1 - RoughSurfaceScattering.refl a p.2) (x, y) (contDiffAt_PhiZ k (x - RoughSurfaceScattering.refl a y) (sub_ne_zero.2 hxr)) hsubr.contDiffAt
  have h3 : ContDiffAt ℝ ∞ (fun p : R2 × R2 => Pimp k 1 (p.1 - RoughSurfaceScattering.refl a p.2)) (x, y) :=
    ContDiffAt.comp (g := Pimp k 1) (f := fun p : R2 × R2 => p.1 - RoughSurfaceScattering.refl a p.2) (x, y) (contDiffAt_Pimp' k hk (x - RoughSurfaceScattering.refl a y) (sub_ne_zero.2 hxr) hpos) hsubr.contDiffAt
  refine ((h1.add h2).add h3).congr_of_eventuallyEq ?_
  have hc1 : Continuous (fun p : R2 × R2 => p.1 - p.2) := hsub.continuous
  have hc2 : Continuous (fun p : R2 × R2 => p.1 - RoughSurfaceScattering.refl a p.2) := hsubr.continuous
  have o1 : IsOpen {p : R2 × R2 | p.1 - p.2 ≠ 0} := isOpen_ne_fun hc1 continuous_const
  have o2 : IsOpen {p : R2 × R2 | p.1 - RoughSurfaceScattering.refl a p.2 ≠ 0} := isOpen_ne_fun hc2 continuous_const
  filter_upwards [o1.mem_nhds (show (x, y) ∈ {p : R2 × R2 | p.1 - p.2 ≠ 0} from
      sub_ne_zero.2 hxy),
    o2.mem_nhds (show (x, y) ∈ {p : R2 × R2 | p.1 - RoughSurfaceScattering.refl a p.2 ≠ 0} from sub_ne_zero.2 hxr)]
    with p hp1 hp2
  simp only [Gimp]
  rw [Phi_eq_PhiZ k hk p.1 p.2 (sub_ne_zero.1 hp1),
    Phi_eq_PhiZ k hk p.1 (RoughSurfaceScattering.refl a p.2) (sub_ne_zero.1 hp2)]


section Gen
set_option linter.unusedSectionVars false

variable {W F : Type*} [NormedAddCommGroup W] [NormedSpace ℝ W] [NormedAddCommGroup F]
  [NormedSpace ℝ F]

/-- partial derivative in the first (`R2`) variable -/
noncomputable def D1 (g : R2 × W → F) (p : R2 × W) : R2 →L[ℝ] F :=
  (fderiv ℝ g p).comp (ContinuousLinearMap.inl ℝ R2 W)

lemma slice_open {O : Set (R2 × W)} (hO : IsOpen O) (w : W) :
    IsOpen {x' : R2 | (x', w) ∈ O} :=
  hO.preimage (continuous_id.prodMk continuous_const)

lemma D1_slice {g : R2 × W → F} {O : Set (R2 × W)} (hO : IsOpen O) (hg : ContDiffOn ℝ 1 g O)
    {p : R2 × W} (hp : p ∈ O) : HasFDerivAt (fun x' => g (x', p.2)) (D1 g p) p.1 := by
  obtain ⟨x, w⟩ := p
  have hd : DifferentiableAt ℝ g (x, w) :=
    (hg.differentiableOn one_ne_zero _ hp).differentiableAt (hO.mem_nhds hp)
  have := hd.hasFDerivAt.comp x (hasFDerivAt_prodMk_left (𝕜 := ℝ) x w)
  exact this

lemma D1_slice_ev {g : R2 × W → F} {O : Set (R2 × W)} (hO : IsOpen O) (hg : ContDiffOn ℝ 1 g O)
    {p : R2 × W} (hp : p ∈ O) :
    (fun x' => fderiv ℝ (fun x'' => g (x'', p.2)) x') =ᶠ[𝓝 p.1] fun x' => D1 g (x', p.2) := by
  filter_upwards [(slice_open hO p.2).mem_nhds (show p.1 ∈ {x' | (x', p.2) ∈ O} from by simpa using hp)]
    with x' hx'
  exact (D1_slice hO hg (p := (x', p.2)) hx').fderiv

lemma D1_contDiffOn {g : R2 × W → F} {O : Set (R2 × W)} (hO : IsOpen O) {m : ℕ}
    (hg : ContDiffOn ℝ (m + 1) g O) : ContDiffOn ℝ m (D1 g) O :=
  (hg.fderiv_of_isOpen hO (by norm_cast)).clm_comp contDiffOn_const

lemma D1_transl {g : R2 × W → F} (c : R2 × W) (hinv : ∀ p, g (p + c) = g p) (p : R2 × W) :
    D1 g (p + c) = D1 g p := by
  unfold D1
  congr 1
  rw [← fderiv_comp_add_right (f := g) c]
  congr 1
  funext q; exact hinv q

lemma bound_on_compact {g : R2 × W → F} {O K : Set (R2 × W)} (hK : IsCompact K) (hKO : K ⊆ O)
    (hg : ContinuousOn g O) : ∃ C, ∀ p ∈ K, ‖g p‖ ≤ C :=
  hK.exists_bound_of_continuousOn (hg.mono hKO)

end Gen

noncomputable def Φ (k a : ℝ) : R2 × R2 → ℂ := fun p => Gimp k a 1 p.1 p.2

def O (a : ℝ) : Set (R2 × R2) :=
  {p | p.1 ≠ p.2 ∧ p.1 ≠ RoughSurfaceScattering.refl a p.2 ∧
    0 < ‖p.1 - RoughSurfaceScattering.refl a p.2‖ + (p.1 - RoughSurfaceScattering.refl a p.2) 1}

lemma isOpen_O (a : ℝ) : IsOpen (O a) := by
  have hr : Continuous (fun p : R2 × R2 => RoughSurfaceScattering.refl a p.2) :=
    (contDiff_refl a).continuous.comp continuous_snd
  have hz : Continuous (fun p : R2 × R2 => p.1 - RoughSurfaceScattering.refl a p.2) :=
    continuous_fst.sub hr
  have := ((isOpen_ne_fun continuous_fst continuous_snd).inter
    (isOpen_ne_fun continuous_fst hr)).inter (isOpen_lt (continuous_const (y := (0 : ℝ))) (hz.norm.add
    ((EuclideanSpace.proj (𝕜 := ℝ) (ι := Fin 2) 1).continuous.comp hz)))
  convert this using 1
  ext p; simp [O, and_assoc]

lemma Φ_smooth (k : ℝ) (hk : 0 < k) (a : ℝ) : ContDiffOn ℝ 3 (Φ k a) (O a) := by
  intro p hp
  have h := Gimp_smooth' k hk a p.1 p.2 hp.1 hp.2.1 hp.2.2
  exact (h.of_le (WithTop.coe_le_coe.2 le_top)).contDiffWithinAt

noncomputable def Ψ (k a : ℝ) : R2 × (R2 × R2) → ℂ :=
  fun q => fderiv ℝ (Φ k a) (q.1, q.2.1) ((0 : R2), q.2.2)

def O' (a : ℝ) : Set (R2 × (R2 × R2)) := {q | (q.1, q.2.1) ∈ O a}

lemma isOpen_O' (a : ℝ) : IsOpen (O' a) :=
  (isOpen_O a).preimage (continuous_fst.prodMk (continuous_fst.comp continuous_snd))

lemma Ψ_smooth (k : ℝ) (hk : 0 < k) (a : ℝ) : ContDiffOn ℝ 2 (Ψ k a) (O' a) := by
  have h1 : ContDiffOn ℝ 2 (fderiv ℝ (Φ k a)) (O a) :=
    (Φ_smooth k hk a).fderiv_of_isOpen (isOpen_O a) (by norm_num)
  have hπ : ContDiff ℝ 2 (fun q : R2 × (R2 × R2) => (q.1, q.2.1)) :=
    contDiff_fst.prodMk (contDiff_fst.comp contDiff_snd)
  have h2 : ContDiffOn ℝ 2 (fun q : R2 × (R2 × R2) => fderiv ℝ (Φ k a) (q.1, q.2.1)) (O' a) :=
    h1.comp hπ.contDiffOn (fun q hq => hq)
  have h3 : ContDiffOn ℝ 2 (fun q : R2 × (R2 × R2) => ((0 : R2), q.2.2)) (O' a) :=
    (contDiff_const.prodMk (contDiff_snd.comp contDiff_snd)).contDiffOn
  exact h2.clm_apply h3

lemma refl_add (a s : ℝ) (y : R2) :
    RoughSurfaceScattering.refl a (y + pt s 0) = RoughSurfaceScattering.refl a y + pt s 0 := by
  ext i; fin_cases i <;> simp [RoughSurfaceScattering.refl, pt] <;> ring

lemma Φ_transl (k a s : ℝ) (p : R2 × R2) : Φ k a (p + (pt s 0, pt s 0)) = Φ k a p := by
  obtain ⟨x, y⟩ := p
  simp only [Φ, Prod.mk_add_mk, Gimp, refl_add]
  simp only [Phi, add_sub_add_right_eq_sub]

lemma fderivΦ_transl (k a s : ℝ) (p : R2 × R2) :
    fderiv ℝ (Φ k a) (p + (pt s 0, pt s 0)) = fderiv ℝ (Φ k a) p := by
  rw [← fderiv_comp_add_right (f := Φ k a) (pt s 0, pt s 0)]
  congr 1; funext q; exact Φ_transl k a s q

lemma Ψ_transl (k a s : ℝ) (q : R2 × (R2 × R2)) :
    Ψ k a (q + (pt s 0, (pt s 0, 0))) = Ψ k a q := by
  obtain ⟨x, y, v⟩ := q
  simp only [Ψ, Prod.mk_add_mk, add_zero]
  have := fderivΦ_transl k a s (x, y)
  simp only [Prod.mk_add_mk] at this
  rw [this]

lemma norm_le_sum (x : R2) : ‖x‖ ≤ |x 0| + |x 1| := by
  have h := EuclideanSpace.norm_sq_eq x
  rw [Fin.sum_univ_two] at h
  simp only [Real.norm_eq_abs, sq_abs] at h
  nlinarith [norm_nonneg x, abs_nonneg (x 0), abs_nonneg (x 1), sq_abs (x 0), sq_abs (x 1),
    mul_nonneg (abs_nonneg (x 0)) (abs_nonneg (x 1))]

def K (a B ε R : ℝ) : Set (R2 × R2) :=
  {p | p.1 0 = 0 ∧ a ≤ p.1 1 ∧ p.1 1 ≤ B ∧ -R ≤ p.2 0 ∧ p.2 0 ≤ R ∧ a ≤ p.2 1 ∧ p.2 1 ≤ B ∧
    ε ≤ ‖p.1 - p.2‖}

lemma isClosed_K (a B ε R : ℝ) : IsClosed (K a B ε R) := by
  have c0 : Continuous fun x : R2 => x 0 := (EuclideanSpace.proj (𝕜 := ℝ) (ι := Fin 2) 0).continuous
  have c1 : Continuous fun x : R2 => x 1 := (EuclideanSpace.proj (𝕜 := ℝ) (ι := Fin 2) 1).continuous
  refine (isClosed_eq (c0.comp continuous_fst) continuous_const).inter ?_
  refine (isClosed_le continuous_const (c1.comp continuous_fst)).inter ?_
  refine (isClosed_le (c1.comp continuous_fst) continuous_const).inter ?_
  refine (isClosed_le continuous_const (c0.comp continuous_snd)).inter ?_
  refine (isClosed_le (c0.comp continuous_snd) continuous_const).inter ?_
  refine (isClosed_le continuous_const (c1.comp continuous_snd)).inter ?_
  refine (isClosed_le (c1.comp continuous_snd) continuous_const).inter ?_
  exact isClosed_le continuous_const (continuous_fst.sub continuous_snd).norm

lemma K_bdd (a B ε R : ℝ) {p : R2 × R2} (hp : p ∈ K a B ε R) :
    ‖p‖ ≤ |R| + |a| + |B| := by
  obtain ⟨h1, h2, h3, h4, h5, h6, h7, -⟩ := hp
  have hb1 : |p.1 1| ≤ |a| + |B| := by
    rw [abs_le]; constructor <;> cases abs_cases a <;> cases abs_cases B <;> linarith
  have hb2 : |p.2 1| ≤ |a| + |B| := by
    rw [abs_le]; constructor <;> cases abs_cases a <;> cases abs_cases B <;> linarith
  have hb3 : |p.2 0| ≤ |R| := by
    rw [abs_le]; constructor <;> cases abs_cases R <;> linarith
  have n1 := norm_le_sum p.1
  have n2 := norm_le_sum p.2
  rw [h1, abs_zero] at n1
  rw [Prod.norm_def, max_le_iff]
  constructor <;> linarith [abs_nonneg R]

lemma isCompact_K (a B ε R : ℝ) : IsCompact (K a B ε R) := by
  refine Metric.isCompact_of_isClosed_isBounded (isClosed_K a B ε R) ?_
  refine (Metric.isBounded_closedBall (x := (0 : R2 × R2)) (r := |R| + |a| + |B|)).subset ?_
  intro p hp
  rw [Metric.mem_closedBall, dist_zero_right]
  exact K_bdd a B ε R hp

def K' (a B ε R : ℝ) : Set (R2 × (R2 × R2)) := {q | (q.1, q.2.1) ∈ K a B ε R ∧ ‖q.2.2‖ ≤ 1}

lemma isCompact_K' (a B ε R : ℝ) : IsCompact (K' a B ε R) := by
  have hc : IsClosed (K' a B ε R) :=
    ((isClosed_K a B ε R).preimage (continuous_fst.prodMk (continuous_fst.comp continuous_snd))).inter
      (isClosed_le (continuous_snd.comp continuous_snd).norm continuous_const)
  refine Metric.isCompact_of_isClosed_isBounded hc ?_
  refine (Metric.isBounded_closedBall (x := (0 : R2 × (R2 × R2))) (r := |R| + |a| + |B| + 1)).subset ?_
  intro q hq
  rw [Metric.mem_closedBall, dist_zero_right]
  have h1 := K_bdd a B ε R hq.1
  rw [Prod.norm_def, max_le_iff] at h1
  rw [Prod.norm_def, max_le_iff, Prod.norm_def, max_le_iff]
  refine ⟨by linarith, by linarith, by linarith [hq.2, abs_nonneg R, abs_nonneg a, abs_nonneg B]⟩

lemma refl_apply0 (a : ℝ) (y : R2) : RoughSurfaceScattering.refl a y 0 = y 0 := by
  simp [RoughSurfaceScattering.refl, pt]

lemma mem_O_of (a ε : ℝ) (hε : 0 < ε) (x y : R2) (hx : a ≤ x 1) (hy : a ≤ y 1)
    (hxy : ε ≤ ‖x - y‖) : (x, y) ∈ O a := by
  have hne : x ≠ y := by
    intro h; rw [h, sub_self, norm_zero] at hxy; linarith
  have hz1 : (x - RoughSurfaceScattering.refl a y) 1 = x 1 + y 1 - 2 * a := by
    simp [refl_one]; ring
  have hz0 : (x - RoughSurfaceScattering.refl a y) 0 = x 0 - y 0 := by
    simp [refl_apply0]
  have hxr : x ≠ RoughSurfaceScattering.refl a y := by
    intro h
    have e1 : (x - RoughSurfaceScattering.refl a y) 1 = 0 := by rw [h, sub_self]; rfl
    have e0 : (x - RoughSurfaceScattering.refl a y) 0 = 0 := by rw [h, sub_self]; rfl
    rw [hz1] at e1; rw [hz0] at e0
    apply hne
    ext i; fin_cases i
    · simp; linarith
    · simp; linarith
  refine ⟨hne, hxr, ?_⟩
  have hpos : 0 < ‖x - RoughSurfaceScattering.refl a y‖ := norm_pos_iff.2 (sub_ne_zero.2 hxr)
  rw [hz1]; linarith

lemma K_sub_O (a B ε R : ℝ) (hε : 0 < ε) : K a B ε R ⊆ O a := fun p hp =>
  mem_O_of a ε hε p.1 p.2 hp.2.1 hp.2.2.2.2.2.1 hp.2.2.2.2.2.2.2

lemma K'_sub_O' (a B ε R : ℝ) (hε : 0 < ε) : K' a B ε R ⊆ O' a := fun q hq =>
  K_sub_O a B ε R hε hq.1

lemma Φ1 (k : ℝ) (hk : 0 < k) (a : ℝ) : ContDiffOn ℝ (2 + 1) (Φ k a) (O a) := Φ_smooth k hk a
lemma DΦ2 (k : ℝ) (hk : 0 < k) (a : ℝ) : ContDiffOn ℝ (1 + 1) (D1 (Φ k a)) (O a) :=
  D1_contDiffOn (m := 2) (isOpen_O a) (Φ1 k hk a)
lemma DDΦ1 (k : ℝ) (hk : 0 < k) (a : ℝ) : ContDiffOn ℝ 1 (D1 (D1 (Φ k a))) (O a) :=
  D1_contDiffOn (m := 1) (isOpen_O a) (DΦ2 k hk a)
lemma Ψ2 (k : ℝ) (hk : 0 < k) (a : ℝ) : ContDiffOn ℝ (1 + 1) (Ψ k a) (O' a) := Ψ_smooth k hk a
lemma DΨ1 (k : ℝ) (hk : 0 < k) (a : ℝ) : ContDiffOn ℝ (0 + 1) (D1 (Ψ k a)) (O' a) :=
  D1_contDiffOn (m := 1) (isOpen_O' a) (Ψ2 k hk a)
lemma DDΨ0 (k : ℝ) (hk : 0 < k) (a : ℝ) : ContDiffOn ℝ 0 (D1 (D1 (Ψ k a))) (O' a) :=
  D1_contDiffOn (m := 0) (isOpen_O' a) (DΨ1 k hk a)

lemma q4_eq (k : ℝ) (hk : 0 < k) (a : ℝ) {x y : R2} (hp : (x, y) ∈ O a) (v : R2) :
    fderiv ℝ (fun y' => Gimp k a 1 x y') y v = Ψ k a (x, (y, v)) := by
  have hd : DifferentiableAt ℝ (Φ k a) (x, y) :=
    ((Φ_smooth k hk a).differentiableOn (by norm_num) _ hp).differentiableAt
      ((isOpen_O a).mem_nhds hp)
  have h := hd.hasFDerivAt.comp y (hasFDerivAt_prodMk_right (𝕜 := ℝ) x y)
  have h' : HasFDerivAt (fun y' => Gimp k a 1 x y')
      ((fderiv ℝ (Φ k a) (x, y)).comp (ContinuousLinearMap.inr ℝ R2 R2)) y := h
  rw [h'.fderiv]; rfl

lemma q5_eq (k : ℝ) (hk : 0 < k) (a : ℝ) {x y : R2} (hp : (x, y) ∈ O a) (v : R2) :
    fderiv ℝ (fun x' => fderiv ℝ (fun y' => Gimp k a 1 x' y') y v) x = D1 (Ψ k a) (x, (y, v)) := by
  have ev : (fun x' => fderiv ℝ (fun y' => Gimp k a 1 x' y') y v) =ᶠ[𝓝 x]
      fun x' => Ψ k a (x', (y, v)) := by
    filter_upwards [(slice_open (isOpen_O a) y).mem_nhds (show x ∈ {x' | (x', y) ∈ O a} from hp)]
      with x' hx'
    exact q4_eq k hk a hx' v
  rw [ev.fderiv_eq]
  exact (D1_slice (isOpen_O' a) ((Ψ_smooth k hk a).of_le (by norm_num))
    (p := (x, (y, v))) hp).fderiv

lemma q6_eq (k : ℝ) (hk : 0 < k) (a : ℝ) {x y : R2} (hp : (x, y) ∈ O a) (v : R2) :
    fderiv ℝ (fun x'' => fderiv ℝ (fun x' => fderiv ℝ (fun y' => Gimp k a 1 x' y') y v) x'') x =
      D1 (D1 (Ψ k a)) (x, (y, v)) := by
  have ev : (fun x'' => fderiv ℝ (fun x' => fderiv ℝ (fun y' => Gimp k a 1 x' y') y v) x'')
      =ᶠ[𝓝 x] fun x'' => D1 (Ψ k a) (x'', (y, v)) := by
    filter_upwards [(slice_open (isOpen_O a) y).mem_nhds (show x ∈ {x' | (x', y) ∈ O a} from hp)]
      with x' hx'
    exact q5_eq k hk a hx' v
  rw [ev.fderiv_eq]
  exact (D1_slice (isOpen_O' a) (DΨ1 k hk a) (p := (x, (y, v))) hp).fderiv

lemma q2_eq (k : ℝ) (hk : 0 < k) (a : ℝ) {x y : R2} (hp : (x, y) ∈ O a) :
    fderiv ℝ (fun x' => Gimp k a 1 x' y) x = D1 (Φ k a) (x, y) :=
  (D1_slice (isOpen_O a) ((Φ_smooth k hk a).of_le (by norm_num)) (p := (x, y)) hp).fderiv

lemma q3_eq (k : ℝ) (hk : 0 < k) (a : ℝ) {x y : R2} (hp : (x, y) ∈ O a) :
    fderiv ℝ (fun x'' => fderiv ℝ (fun x' => Gimp k a 1 x' y) x'') x = D1 (D1 (Φ k a)) (x, y) := by
  have ev : (fun x'' => fderiv ℝ (fun x' => Gimp k a 1 x' y) x'') =ᶠ[𝓝 x]
      fun x'' => D1 (Φ k a) (x'', y) :=
    D1_slice_ev (isOpen_O a) ((Φ_smooth k hk a).of_le (by norm_num)) (p := (x, y)) hp
  rw [ev.fderiv_eq]
  exact (D1_slice (isOpen_O a) ((DΦ2 k hk a).of_le (by norm_num)) (p := (x, y)) hp).fderiv

end GND

namespace SLA
open GND

lemma w_int : Integrable (fun s : ℝ => (1 + |s|) ^ (-(3 / 2 : ℝ))) := by
  have := integrable_one_add_norm (E := ℝ) (μ := volume) (r := 3 / 2) (by norm_num)
  simpa [Real.norm_eq_abs] using this

noncomputable def Iw : ℝ := ∫ s : ℝ, (1 + |s|) ^ (-(3 / 2 : ℝ))

lemma w_shift_int (x0 : ℝ) : Integrable (fun t : ℝ => (1 + |x0 - t|) ^ (-(3 / 2 : ℝ))) :=
  w_int.comp_sub_left x0

lemma w_shift_integral (x0 : ℝ) : ∫ t : ℝ, (1 + |x0 - t|) ^ (-(3 / 2 : ℝ)) = Iw :=
  integral_sub_left_eq_self (fun s : ℝ => (1 + |s|) ^ (-(3 / 2 : ℝ))) volume x0

lemma w_compare (x0 x0' r : ℝ) (hr : 0 ≤ r) (h : |x0' - x0| ≤ r) (t : ℝ) :
    (1 + |x0' - t|) ^ (-(3 / 2 : ℝ)) ≤ (1 + r) ^ (3 / 2 : ℝ) * (1 + |x0 - t|) ^ (-(3 / 2 : ℝ)) := by
  have hu : 0 ≤ |x0' - t| := abs_nonneg _
  have h1 : 1 + |x0 - t| ≤ (1 + |x0' - t|) * (1 + r) := by
    have : |x0 - t| ≤ |x0' - t| + |x0' - x0| := by
      calc |x0 - t| = |(x0' - t) - (x0' - x0)| := by ring_nf
        _ ≤ |x0' - t| + |x0' - x0| := abs_sub _ _
    nlinarith
  have hp : 0 < 1 + |x0 - t| := by positivity
  have hq : 0 < (1 + |x0' - t|) * (1 + r) := by positivity
  have h2 : ((1 + |x0' - t|) * (1 + r)) ^ (-(3 / 2 : ℝ)) ≤ (1 + |x0 - t|) ^ (-(3 / 2 : ℝ)) :=
    Real.rpow_le_rpow_of_nonpos hp h1 (by norm_num)
  rw [Real.mul_rpow (by positivity) (by positivity)] at h2
  have h3 : (1 + r) ^ (-(3 / 2 : ℝ)) * (1 + r) ^ (3 / 2 : ℝ) = 1 := by
    rw [← Real.rpow_add (by positivity)]; norm_num
  have h4 : 0 < (1 + r) ^ (3 / 2 : ℝ) := by positivity
  calc (1 + |x0' - t|) ^ (-(3 / 2 : ℝ))
      = (1 + |x0' - t|) ^ (-(3 / 2 : ℝ)) * (1 + r) ^ (-(3 / 2 : ℝ)) * (1 + r) ^ (3 / 2 : ℝ) := by
        rw [mul_assoc, h3, mul_one]
    _ ≤ (1 + |x0 - t|) ^ (-(3 / 2 : ℝ)) * (1 + r) ^ (3 / 2 : ℝ) := by gcongr
    _ = _ := by ring

lemma coord_le (z : R2) (i : Fin 2) : |z i| ≤ ‖z‖ := by
  have := PiLp.norm_apply_le z i
  simpa [Real.norm_eq_abs] using this

lemma arcDen_le (f : ℝ → ℝ) (Cd : ℝ) (hCd : ∀ t, |deriv f t| ≤ Cd) (t : ℝ) :
    arcDen f t ≤ 1 + Cd := by
  unfold arcDen
  have h0 : 0 ≤ Cd := (abs_nonneg _).trans (hCd 0)
  rw [Real.sqrt_le_left (by linarith)]
  have := hCd t
  have h2 : deriv f t ^ 2 ≤ Cd ^ 2 := by
    rw [← sq_abs]; exact pow_le_pow_left₀ (abs_nonneg _) this 2
  nlinarith

lemma away (f : ℝ → ℝ) (hf : IsBC1Alpha 1 f) (k : ℝ) (hk : 0 < k) (a : ℝ) (ha : ∀ t, a < f t)
    (M η : ℝ) (hη : 0 < η) :
    ∃ C : ℝ, ∀ ψ : ℝ → ℂ, Continuous ψ → ∀ Mψ : ℝ, (∀ s, ‖ψ s‖ ≤ Mψ) → ∀ x : R2,
      a < x 1 → x 1 ≤ M → (∀ t, η ≤ ‖x - gpt f t‖) →
        ‖singleLayer f k a 1 ψ x‖ ≤ C * Mψ ∧
        ‖fderiv ℝ (fun y => singleLayer f k a 1 ψ y) x‖ ≤ C * Mψ := by
  obtain ⟨hdiff, hcd, ⟨Cf, hCf⟩, ⟨Cd, hCd⟩, -⟩ := hf
  set Bh := max (M + η) Cf with hBh
  obtain ⟨Cg, hCg⟩ := Gimp_offdiag_decay k hk a Bh (η / 2) (by positivity)
  set Cg' := max Cg 0
  set Ad := 1 + Cd
  have hCd0 : 0 ≤ Cd := (abs_nonneg _).trans (hCd 0)
  have hIw : 0 ≤ Iw := integral_nonneg fun s => by positivity
  set E := (1 + η / 2) ^ (3 / 2 : ℝ) with hE
  have hE1 : 1 ≤ E := Real.one_le_rpow (by linarith) (by norm_num)
  refine ⟨Cg' * Ad * Iw * E, fun ψ hψ Mψ hM x hx1 hxM hdist => ?_⟩
  have hMψ : 0 ≤ Mψ := (norm_nonneg _).trans (hM 0)
  have hCg'0 : 0 ≤ Cg' := le_max_right _ _
  have hAd : 0 ≤ Ad := by positivity
  have hgpt0 : ∀ t, gpt f t 0 = t := fun t => by simp [gpt, pt]
  have hgpt1 : ∀ t, gpt f t 1 = f t := fun t => by simp [gpt, pt]
  have hyB : ∀ t, f t ≤ Bh := fun t =>
    ((le_abs_self _).trans (hCf t)).trans (le_max_right _ _)
  -- kernel bounds
  have kb : ∀ x' : R2, a < x' 1 → x' 1 ≤ Bh → ∀ t, η / 2 ≤ ‖x' - gpt f t‖ →
      ‖Gimp k a 1 x' (gpt f t)‖ ≤ Cg' * (1 + |x' 0 - t|) ^ (-(3 / 2 : ℝ)) ∧
      ‖fderiv ℝ (fun x'' => Gimp k a 1 x'' (gpt f t)) x'‖ ≤
        Cg' * (1 + |x' 0 - t|) ^ (-(3 / 2 : ℝ)) := by
    intro x' h1 h2 t h3
    have := hCg x' (gpt f t) h1 h2 (by rw [hgpt1]; exact ha t) (by rw [hgpt1]; exact hyB t) h3 0
      (by simp)
    rw [hgpt0] at this
    have hw : 0 ≤ (1 + |x' 0 - t|) ^ (-(3 / 2 : ℝ)) := by positivity
    exact ⟨this.1.trans (mul_le_mul_of_nonneg_right (le_max_left _ _) hw),
      this.2.1.trans (mul_le_mul_of_nonneg_right (le_max_left _ _) hw)⟩
  set c : ℝ → ℂ := fun t => ψ t * (arcDen f t : ℂ) with hc
  have hcb : ∀ t, ‖c t‖ ≤ Mψ * Ad := by
    intro t
    have hA0 : 0 ≤ arcDen f t := Real.sqrt_nonneg _
    rw [hc, norm_mul, Complex.norm_real, Real.norm_eq_abs, abs_of_nonneg hA0]
    exact mul_le_mul (hM t) (arcDen_le f Cd hCd t) hA0 hMψ
  have hcc : Continuous c := by
    refine hψ.mul (Complex.continuous_ofReal.comp ?_)
    unfold arcDen; fun_prop
  have hS : (fun y => singleLayer f k a 1 ψ y) = fun y => ∫ t, c t * Gimp k a 1 y (gpt f t) := by
    funext y; unfold singleLayer; congr 1; funext t; rw [hc]; ring
  have hgc : Continuous (gpt f) := by
    unfold gpt pt
    exact (EuclideanSpace.equiv (Fin 2) ℝ).symm.continuous.comp
      (continuous_pi fun i => by fin_cases i <;> simp <;> first | exact continuous_id | exact hdiff.continuous)
  -- ball
  set r := min (η / 2) ((x 1 - a) / 2) with hr
  have hr0 : 0 < r := lt_min (by positivity) (by linarith)
  have inball : ∀ x' ∈ Metric.ball x r, a < x' 1 ∧ x' 1 ≤ Bh ∧ (∀ t, η / 2 ≤ ‖x' - gpt f t‖) ∧
      |x' 0 - x 0| ≤ η / 2 := by
    intro x' hx'
    have hd : ‖x' - x‖ < r := by rw [← dist_eq_norm]; exact Metric.mem_ball.1 hx'
    have c1 : |x' 1 - x 1| ≤ ‖x' - x‖ := by
      have := coord_le (x' - x) 1; simpa using this
    have c0 : |x' 0 - x 0| ≤ ‖x' - x‖ := by
      have := coord_le (x' - x) 0; simpa using this
    have r1 : r ≤ η / 2 := min_le_left _ _
    have r2 : r ≤ (x 1 - a) / 2 := min_le_right _ _
    refine ⟨?_, ?_, fun t => ?_, by linarith⟩
    · have := (abs_le.1 c1).1; linarith
    · have := (abs_le.1 c1).2
      have : M + η ≤ Bh := le_max_left _ _
      linarith
    · have h1 := hdist t
      have : ‖x - gpt f t‖ ≤ ‖x' - gpt f t‖ + ‖x' - x‖ := by
        calc ‖x - gpt f t‖ = ‖(x' - gpt f t) - (x' - x)‖ := by congr 1; abel
          _ ≤ _ := norm_sub_le _ _
      linarith
  have hxin := inball x (Metric.mem_ball_self hr0)
  have memO : ∀ x' ∈ Metric.ball x r, ∀ t, (x', gpt f t) ∈ O a := fun x' hx' t =>
    mem_O_of a (η / 2) (by positivity) x' (gpt f t) (inball x' hx').1.le
      (by rw [hgpt1]; exact (ha t).le) ((inball x' hx').2.2.1 t)
  -- value bound
  set g : ℝ → ℝ := fun t => (Cg' * Mψ * Ad) * (1 + |x 0 - t|) ^ (-(3 / 2 : ℝ)) with hg
  have gint : Integrable g := (w_shift_int (x 0)).const_mul _
  have gval : ∫ t, g t = Cg' * Mψ * Ad * Iw := by
    rw [hg, integral_const_mul, w_shift_integral]
  have pt_bound : ∀ t, ‖c t * Gimp k a 1 x (gpt f t)‖ ≤ g t := by
    intro t
    rw [norm_mul]
    have := (kb x hxin.1 hxin.2.1 t (hxin.2.2.1 t)).1
    calc ‖c t‖ * ‖Gimp k a 1 x (gpt f t)‖ ≤ (Mψ * Ad) * (Cg' * (1 + |x 0 - t|) ^ (-(3 / 2 : ℝ))) :=
          mul_le_mul (hcb t) this (norm_nonneg _) (by positivity)
      _ = g t := by rw [hg]; ring
  have hfin : Cg' * Mψ * Ad * Iw ≤ Cg' * Ad * Iw * E * Mψ := by
    have : 0 ≤ Cg' * Mψ * Ad * Iw := by positivity
    nlinarith
  constructor
  · rw [show singleLayer f k a 1 ψ x = ∫ t, c t * Gimp k a 1 x (gpt f t) from congrFun hS x]
    calc _ ≤ ∫ t, g t := norm_integral_le_of_norm_le gint (Filter.Eventually.of_forall pt_bound)
      _ ≤ _ := by rw [gval]; exact hfin
  · -- derivative
    set bound : ℝ → ℝ := fun t => (Cg' * Mψ * Ad * E) * (1 + |x 0 - t|) ^ (-(3 / 2 : ℝ)) with hbd
    have bint : Integrable bound := (w_shift_int (x 0)).const_mul _
    have hcont_t : ∀ x' ∈ Metric.ball x r, Continuous (fun t => c t * Gimp k a 1 x' (gpt f t)) := by
      intro x' hx'
      refine hcc.mul ?_
      have := (Φ_smooth k hk a).continuousOn.comp_continuous
        (continuous_const.prodMk hgc) (fun t => memO x' hx' t)
      exact this
    have hcont' : Continuous (fun t => c t • D1 (Φ k a) (x, gpt f t)) := by
      refine hcc.smul ?_
      exact (DΦ2 k hk a).continuousOn.comp_continuous
        (continuous_const.prodMk hgc) (fun t => memO x (Metric.mem_ball_self hr0) t)
    have hdiffT : ∀ t, ∀ x' ∈ Metric.ball x r, HasFDerivAt (fun y => c t * Gimp k a 1 y (gpt f t))
        (c t • D1 (Φ k a) (x', gpt f t)) x' := by
      intro t x' hx'
      have h := D1_slice (isOpen_O a) ((Φ_smooth k hk a).of_le (by norm_num))
        (p := (x', gpt f t)) (memO x' hx' t)
      exact h.const_smul (c t)
    have hbnd : ∀ t, ∀ x' ∈ Metric.ball x r, ‖c t • D1 (Φ k a) (x', gpt f t)‖ ≤ bound t := by
      intro t x' hx'
      have hi := inball x' hx'
      rw [norm_smul, ← q2_eq k hk a (memO x' hx' t)]
      have k2 := (kb x' hi.1 hi.2.1 t (hi.2.2.1 t)).2
      have wc := w_compare (x 0) (x' 0) (η / 2) (by positivity) hi.2.2.2 t
      calc ‖c t‖ * ‖fderiv ℝ (fun x'' => Gimp k a 1 x'' (gpt f t)) x'‖
          ≤ (Mψ * Ad) * (Cg' * (E * (1 + |x 0 - t|) ^ (-(3 / 2 : ℝ)))) := by
            refine mul_le_mul (hcb t) (k2.trans ?_) (norm_nonneg _) (by positivity)
            exact mul_le_mul_of_nonneg_left wc hCg'0
        _ = bound t := by rw [hbd]; ring
    have HD := hasFDerivAt_integral_of_dominated_of_fderiv_le (μ := volume)
      (F := fun y t => c t * Gimp k a 1 y (gpt f t))
      (F' := fun y t => c t • D1 (Φ k a) (y, gpt f t)) (bound := bound)
      (Metric.ball_mem_nhds x hr0)
      (by filter_upwards [Metric.ball_mem_nhds x hr0] with x' hx' using
        (hcont_t x' hx').aestronglyMeasurable)
      (Integrable.mono' gint (hcont_t x (Metric.mem_ball_self hr0)).aestronglyMeasurable
        (Filter.Eventually.of_forall pt_bound))
      hcont'.aestronglyMeasurable
      (Filter.Eventually.of_forall hbnd) bint (Filter.Eventually.of_forall hdiffT)
    rw [hS, HD.fderiv]
    calc _ ≤ ∫ t, bound t := norm_integral_le_of_norm_le bint
          (Filter.Eventually.of_forall fun t => hbnd t x (Metric.mem_ball_self hr0))
      _ = Cg' * Mψ * Ad * E * Iw := by rw [hbd, integral_const_mul, w_shift_integral]
      _ = _ := by ring

lemma norm_normalUp_le (f : ℝ → ℝ) (t : ℝ) : ‖normalUp f t‖ ≤ 1 := by
  unfold normalUp normal
  rw [norm_neg, norm_smul]
  have hA : 0 < arcDen f t := Real.sqrt_pos.2 (by positivity)
  have hp : ‖pt (deriv f t) (-1)‖ = arcDen f t := by
    rw [EuclideanSpace.norm_eq, Fin.sum_univ_two]
    simp [pt, arcDen, add_comm]
  rw [hp, Real.norm_eq_abs, abs_of_pos (inv_pos.2 hA), inv_mul_cancel₀ hA.ne']

lemma normalUp_cont (f : ℝ → ℝ) (hdiff : Differentiable ℝ f) (hcd : Continuous (deriv f)) :
    Continuous (normalUp f) := by
  have hA : Continuous (arcDen f) := by unfold arcDen; fun_prop
  have hA0 : ∀ t, arcDen f t ≠ 0 := fun t => (Real.sqrt_pos.2 (by positivity)).ne'
  have hp : Continuous (fun t => pt (deriv f t) (-1)) := by
    unfold pt
    exact (EuclideanSpace.equiv (Fin 2) ℝ).symm.continuous.comp
      (continuous_pi fun i => by fin_cases i <;> simp <;> first | exact hcd | exact continuous_const)
  unfold normalUp normal
  exact ((hA.inv₀ hA0).smul hp).neg

lemma awayD (f : ℝ → ℝ) (hf : IsBC1Alpha 1 f) (k : ℝ) (hk : 0 < k) (a : ℝ) (ha : ∀ t, a < f t)
    (M η : ℝ) (hη : 0 < η) :
    ∃ C : ℝ, ∀ ψ : ℝ → ℂ, Continuous ψ → ∀ Mψ : ℝ, (∀ s, ‖ψ s‖ ≤ Mψ) → ∀ x : R2,
      a < x 1 → x 1 ≤ M → (∀ t, η ≤ ‖x - gpt f t‖) →
        ‖doubleLayer f k a 1 ψ x‖ ≤ C * Mψ ∧
        ‖fderiv ℝ (fun y => doubleLayer f k a 1 ψ y) x‖ ≤ C * Mψ := by
  obtain ⟨hdiff, hcd, ⟨Cf, hCf⟩, ⟨Cd, hCd⟩, -⟩ := hf
  set Bh := max (M + η) Cf with hBh
  obtain ⟨Cg, hCg⟩ := Gimp_offdiag_decay k hk a Bh (η / 2) (by positivity)
  set Cg' := max Cg 0
  set Ad := 1 + Cd
  have hCd0 : 0 ≤ Cd := (abs_nonneg _).trans (hCd 0)
  have hIw : 0 ≤ Iw := integral_nonneg fun s => by positivity
  set E := (1 + η / 2) ^ (3 / 2 : ℝ) with hE
  have hE1 : 1 ≤ E := Real.one_le_rpow (by linarith) (by norm_num)
  refine ⟨Cg' * Ad * Iw * E, fun ψ hψ Mψ hM x hx1 hxM hdist => ?_⟩
  have hMψ : 0 ≤ Mψ := (norm_nonneg _).trans (hM 0)
  have hCg'0 : 0 ≤ Cg' := le_max_right _ _
  have hAd : 0 ≤ Ad := by positivity
  have hgpt0 : ∀ t, gpt f t 0 = t := fun t => by simp [gpt, pt]
  have hgpt1 : ∀ t, gpt f t 1 = f t := fun t => by simp [gpt, pt]
  have hyB : ∀ t, f t ≤ Bh := fun t =>
    ((le_abs_self _).trans (hCf t)).trans (le_max_right _ _)
  -- kernel bounds
  have kb : ∀ x' : R2, a < x' 1 → x' 1 ≤ Bh → ∀ t, η / 2 ≤ ‖x' - gpt f t‖ →
      ‖fderiv ℝ (fun y' => Gimp k a 1 x' y') (gpt f t) (normalUp f t)‖ ≤
        Cg' * (1 + |x' 0 - t|) ^ (-(3 / 2 : ℝ)) ∧
      ‖fderiv ℝ (fun x'' => fderiv ℝ (fun y' => Gimp k a 1 x'' y') (gpt f t) (normalUp f t)) x'‖ ≤
        Cg' * (1 + |x' 0 - t|) ^ (-(3 / 2 : ℝ)) := by
    intro x' h1 h2 t h3
    have := hCg x' (gpt f t) h1 h2 (by rw [hgpt1]; exact ha t) (by rw [hgpt1]; exact hyB t) h3
      (normalUp f t) (norm_normalUp_le f t)
    rw [hgpt0] at this
    have hw : 0 ≤ (1 + |x' 0 - t|) ^ (-(3 / 2 : ℝ)) := by positivity
    exact ⟨this.2.2.2.1.trans (mul_le_mul_of_nonneg_right (le_max_left _ _) hw),
      this.2.2.2.2.1.trans (mul_le_mul_of_nonneg_right (le_max_left _ _) hw)⟩
  set c : ℝ → ℂ := fun t => ψ t * (arcDen f t : ℂ) with hc
  have hcb : ∀ t, ‖c t‖ ≤ Mψ * Ad := by
    intro t
    have hA0 : 0 ≤ arcDen f t := Real.sqrt_nonneg _
    rw [hc, norm_mul, Complex.norm_real, Real.norm_eq_abs, abs_of_nonneg hA0]
    exact mul_le_mul (hM t) (arcDen_le f Cd hCd t) hA0 hMψ
  have hcc : Continuous c := by
    refine hψ.mul (Complex.continuous_ofReal.comp ?_)
    unfold arcDen; fun_prop
  have hgc : Continuous (gpt f) := by
    unfold gpt pt
    exact (EuclideanSpace.equiv (Fin 2) ℝ).symm.continuous.comp
      (continuous_pi fun i => by fin_cases i <;> simp <;> first | exact continuous_id | exact hdiff.continuous)
  -- ball
  set r := min (η / 2) ((x 1 - a) / 2) with hr
  have hr0 : 0 < r := lt_min (by positivity) (by linarith)
  have inball : ∀ x' ∈ Metric.ball x r, a < x' 1 ∧ x' 1 ≤ Bh ∧ (∀ t, η / 2 ≤ ‖x' - gpt f t‖) ∧
      |x' 0 - x 0| ≤ η / 2 := by
    intro x' hx'
    have hd : ‖x' - x‖ < r := by rw [← dist_eq_norm]; exact Metric.mem_ball.1 hx'
    have c1 : |x' 1 - x 1| ≤ ‖x' - x‖ := by
      have := coord_le (x' - x) 1; simpa using this
    have c0 : |x' 0 - x 0| ≤ ‖x' - x‖ := by
      have := coord_le (x' - x) 0; simpa using this
    have r1 : r ≤ η / 2 := min_le_left _ _
    have r2 : r ≤ (x 1 - a) / 2 := min_le_right _ _
    refine ⟨?_, ?_, fun t => ?_, by linarith⟩
    · have := (abs_le.1 c1).1; linarith
    · have := (abs_le.1 c1).2
      have : M + η ≤ Bh := le_max_left _ _
      linarith
    · have h1 := hdist t
      have : ‖x - gpt f t‖ ≤ ‖x' - gpt f t‖ + ‖x' - x‖ := by
        calc ‖x - gpt f t‖ = ‖(x' - gpt f t) - (x' - x)‖ := by congr 1; abel
          _ ≤ _ := norm_sub_le _ _
      linarith
  have hxin := inball x (Metric.mem_ball_self hr0)
  have memO : ∀ x' ∈ Metric.ball x r, ∀ t, (x', gpt f t) ∈ O a := fun x' hx' t =>
    mem_O_of a (η / 2) (by positivity) x' (gpt f t) (inball x' hx').1.le
      (by rw [hgpt1]; exact (ha t).le) ((inball x' hx').2.2.1 t)
  have hS : ∀ y ∈ Metric.ball x r, doubleLayer f k a 1 ψ y =
      ∫ t, c t * Ψ k a (y, (gpt f t, normalUp f t)) := by
    intro y hy; unfold doubleLayer; congr 1; funext t
    rw [q4_eq k hk a (memO y hy t), hc]; ring
  -- value bound
  set g : ℝ → ℝ := fun t => (Cg' * Mψ * Ad) * (1 + |x 0 - t|) ^ (-(3 / 2 : ℝ)) with hg
  have gint : Integrable g := (w_shift_int (x 0)).const_mul _
  have gval : ∫ t, g t = Cg' * Mψ * Ad * Iw := by
    rw [hg, integral_const_mul, w_shift_integral]
  have pt_bound : ∀ t, ‖c t * Ψ k a (x, (gpt f t, normalUp f t))‖ ≤ g t := by
    intro t
    rw [norm_mul, ← q4_eq k hk a (memO x (Metric.mem_ball_self hr0) t)]
    have := (kb x hxin.1 hxin.2.1 t (hxin.2.2.1 t)).1
    calc ‖c t‖ * ‖fderiv ℝ (fun y' => Gimp k a 1 x y') (gpt f t) (normalUp f t)‖ ≤ (Mψ * Ad) * (Cg' * (1 + |x 0 - t|) ^ (-(3 / 2 : ℝ))) :=
          mul_le_mul (hcb t) this (norm_nonneg _) (by positivity)
      _ = g t := by rw [hg]; ring
  have hfin : Cg' * Mψ * Ad * Iw ≤ Cg' * Ad * Iw * E * Mψ := by
    have : 0 ≤ Cg' * Mψ * Ad * Iw := by positivity
    nlinarith
  constructor
  · rw [hS x (Metric.mem_ball_self hr0)]
    calc _ ≤ ∫ t, g t := norm_integral_le_of_norm_le gint (Filter.Eventually.of_forall pt_bound)
      _ ≤ _ := by rw [gval]; exact hfin
  · -- derivative
    set bound : ℝ → ℝ := fun t => (Cg' * Mψ * Ad * E) * (1 + |x 0 - t|) ^ (-(3 / 2 : ℝ)) with hbd
    have bint : Integrable bound := (w_shift_int (x 0)).const_mul _
    have hnc : Continuous (normalUp f) := normalUp_cont f hdiff hcd
    have hcont_t : ∀ x' ∈ Metric.ball x r,
        Continuous (fun t => c t * Ψ k a (x', (gpt f t, normalUp f t))) := by
      intro x' hx'
      refine hcc.mul ?_
      exact (Ψ_smooth k hk a).continuousOn.comp_continuous
        (continuous_const.prodMk (hgc.prodMk hnc)) (fun t => memO x' hx' t)
    have hcont' : Continuous (fun t => c t • D1 (Ψ k a) (x, (gpt f t, normalUp f t))) := by
      refine hcc.smul ?_
      exact (DΨ1 k hk a).continuousOn.comp_continuous
        (continuous_const.prodMk (hgc.prodMk hnc)) (fun t => memO x (Metric.mem_ball_self hr0) t)
    have hdiffT : ∀ t, ∀ x' ∈ Metric.ball x r,
        HasFDerivAt (fun y => c t * Ψ k a (y, (gpt f t, normalUp f t)))
        (c t • D1 (Ψ k a) (x', (gpt f t, normalUp f t))) x' := by
      intro t x' hx'
      have h := D1_slice (isOpen_O' a) ((Ψ_smooth k hk a).of_le (by norm_num))
        (p := (x', (gpt f t, normalUp f t))) (memO x' hx' t)
      exact h.const_smul (c t)
    have hbnd : ∀ t, ∀ x' ∈ Metric.ball x r,
        ‖c t • D1 (Ψ k a) (x', (gpt f t, normalUp f t))‖ ≤ bound t := by
      intro t x' hx'
      have hi := inball x' hx'
      rw [norm_smul, ← q5_eq k hk a (memO x' hx' t)]
      have k2 := (kb x' hi.1 hi.2.1 t (hi.2.2.1 t)).2
      have wc := w_compare (x 0) (x' 0) (η / 2) (by positivity) hi.2.2.2 t
      calc ‖c t‖ * ‖fderiv ℝ (fun x'' => fderiv ℝ (fun y' => Gimp k a 1 x'' y') (gpt f t)
            (normalUp f t)) x'‖
          ≤ (Mψ * Ad) * (Cg' * (E * (1 + |x 0 - t|) ^ (-(3 / 2 : ℝ)))) := by
            refine mul_le_mul (hcb t) (k2.trans ?_) (norm_nonneg _) (by positivity)
            exact mul_le_mul_of_nonneg_left wc hCg'0
        _ = bound t := by rw [hbd]; ring
    have HD := hasFDerivAt_integral_of_dominated_of_fderiv_le (μ := volume)
      (F := fun y t => c t * Ψ k a (y, (gpt f t, normalUp f t)))
      (F' := fun y t => c t • D1 (Ψ k a) (y, (gpt f t, normalUp f t))) (bound := bound)
      (Metric.ball_mem_nhds x hr0)
      (by filter_upwards [Metric.ball_mem_nhds x hr0] with x' hx' using
        (hcont_t x' hx').aestronglyMeasurable)
      (Integrable.mono' gint (hcont_t x (Metric.mem_ball_self hr0)).aestronglyMeasurable
        (Filter.Eventually.of_forall pt_bound))
      hcont'.aestronglyMeasurable
      (Filter.Eventually.of_forall hbnd) bint (Filter.Eventually.of_forall hdiffT)
    have hev : (fun y => doubleLayer f k a 1 ψ y) =ᶠ[𝓝 x]
        fun y => ∫ t, c t * Ψ k a (y, (gpt f t, normalUp f t)) := by
      filter_upwards [Metric.ball_mem_nhds x hr0] with y hy using hS y hy
    rw [hev.fderiv_eq, HD.fderiv]
    calc _ ≤ ∫ t, bound t := norm_integral_le_of_norm_le bint
          (Filter.Eventually.of_forall fun t => hbnd t x (Metric.mem_ball_self hr0))
      _ = Cg' * Mψ * Ad * E * Iw := by rw [hbd, integral_const_mul, w_shift_integral]
      _ = _ := by ring

end SLA

open SLA

theorem solution (f : ℝ → ℝ) (hf : IsBC1Alpha 1 f) (k : ℝ)
    (hk : 0 < k) (α : ℝ) (hα0 : 0 < α) (hα1 : α < 1) (a : ℝ) (ha : ∀ t, a < f t) :
    a < finf f →
    ∀ D0 : Set R2, IsOpen D0 → Bornology.IsBounded D0 → D0 ⊆ Dplus f →
      ∃ C : ℝ, ∀ φ : ℝ → ℂ, IsBC1AlphaGam f α φ → ∀ x ∈ D0,
        ‖doubleLayer f k a 1 φ x‖ ≤ C * holderNorm1 f α φ ∧
        ‖fderiv ℝ (fun y => doubleLayer f k a 1 φ y) x‖ ≤ C * holderNorm1 f α φ := by
  intro haf D0 hD0 hbd hsub
  obtain ⟨η, hη, C1, h1⟩ :=
    upper_double_layer_near_gamma_estimate f hf k hk α hα0 hα1 a ha haf D0 hD0 hbd hsub
  obtain ⟨R, hR⟩ := hbd.subset_closedBall (0 : R2)
  obtain ⟨C2, h2⟩ := awayD f hf k hk a ha R η hη
  refine ⟨max C1 C2, fun φ hφ x hx => ?_⟩
  have hφ0 := hφ
  obtain ⟨⟨hφc, Bφ, hBφ⟩, -, -⟩ := hφ0
  have hbdd : BddAbove (Set.range fun s => ‖φ s‖) := ⟨Bφ, by rintro _ ⟨s, rfl⟩; exact hBφ s⟩
  have hH : ∀ s, ‖φ s‖ ≤ holderNorm1 f α φ := by
    intro s
    unfold holderNorm1 holderNorm0 supNormGam
    have e1 : ‖φ s‖ ≤ ⨆ s, ‖φ s‖ := le_ciSup hbdd s
    have e2 : 0 ≤ ⨆ s, ‖surfGrad f φ s‖ := Real.iSup_nonneg fun s => norm_nonneg _
    have e3 : 0 ≤ ⨆ p : {p : ℝ × ℝ // p.1 ≠ p.2},
        ‖surfGrad f φ p.1.1 - surfGrad f φ p.1.2‖ / ‖gpt f p.1.1 - gpt f p.1.2‖ ^ α :=
      Real.iSup_nonneg fun p => by positivity
    linarith
  have hH0 : 0 ≤ holderNorm1 f α φ := (norm_nonneg _).trans (hH 0)
  by_cases hnear : ∃ t, ‖x - gpt f t‖ < η
  · obtain ⟨e1, e2⟩ := h1 φ hφ x hx hnear
    exact ⟨e1.trans (mul_le_mul_of_nonneg_right (le_max_left _ _) hH0),
      e2.trans (mul_le_mul_of_nonneg_right (le_max_left _ _) hH0)⟩
  · push_neg at hnear
    have hxD := hsub hx
    have hx1 : a < x 1 := (ha (x 0)).trans hxD
    have hxR : x 1 ≤ R := by
      have hn : ‖x‖ ≤ R := by simpa using hR hx
      have := coord_le x 1
      linarith [le_abs_self (x 1)]
    obtain ⟨e1, e2⟩ := h2 φ hφc (holderNorm1 f α φ) hH x hx1 hxR hnear
    exact ⟨e1.trans (mul_le_mul_of_nonneg_right (le_max_right _ _) hH0),
      e2.trans (mul_le_mul_of_nonneg_right (le_max_right _ _) hH0)⟩

