-- Prove2me | solution 1 for RoughSurfaceScattering.layer_potential_bc1_bound_lower
-- status  : SKETCH_ACCEPTED   (prove)
-- author  : @もち
-- created : 2026-12-04T01:18:35.912985+00:00
-- url     : https://prove2.me/submissions/d8a4ca23-3586-482b-86df-6ed9e979cd3f
-- note    : a sketch -- it imports a theorem that is still Open,
--           so it depends on `sorryAx` until that child is proved.

import Mathlib
import Definitions.hex_93.hex_e2.Def_RoughSurfaceScattering_Basic
import Theorems.hex_db.hex_e4.Thm_RoughSurfaceScattering_Gimp_kernel_decay_c2
import Theorems.hex_f5.hex_d5.Thm_RoughSurfaceScattering_Gimp_helmholtz_x
import Theorems.hex_f5.hex_b6.Thm_RoughSurfaceScattering_doubleLayer_bc1_bound_lower
import Theorems.hex_fa.hex_22.Thm_RoughSurfaceScattering_singleLayer_bc1_bound_lower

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


open MeasureTheory
open RoughSurfaceScattering

noncomputable local instance instNACG_CLM2 : NormedAddCommGroup (R2 →L[ℝ] R2 →L[ℝ] ℂ) :=
  ContinuousLinearMap.toNormedAddCommGroup

namespace GIL

variable (K : R2 → ℝ → ℂ)

noncomputable def K1 (x : R2) (t : ℝ) : R2 →L[ℝ] ℂ := fderiv ℝ (fun x => K x t) x
noncomputable def K2 (x : R2) (t : ℝ) : R2 →L[ℝ] R2 →L[ℝ] ℂ := fderiv ℝ (fun x' => K1 K x' t) x

variable {K}

structure Hyp (K : R2 → ℝ → ℂ) (U : Set R2) : Prop where
  isOpen : IsOpen U
  cd : ∀ t, ∀ x ∈ U, ContDiffAt ℝ 2 (fun x => K x t) x
  m0 : ∀ x ∈ U, AEStronglyMeasurable (K x) volume
  m1 : ∀ x ∈ U, AEStronglyMeasurable (K1 K x) volume
  m2 : ∀ x ∈ U, AEStronglyMeasurable (K2 K x) volume
  bd : ∀ x0 ∈ U, ∃ r > 0, Metric.ball x0 r ⊆ U ∧ ∃ g : ℝ → ℝ, Integrable g ∧
    ∀ x ∈ Metric.ball x0 r, ∀ t, ‖K x t‖ ≤ g t ∧ ‖K1 K x t‖ ≤ g t ∧ ‖K2 K x t‖ ≤ g t

variable {U : Set R2}

lemma hasFDerivAt_K (h : Hyp K U) (t : ℝ) (x : R2) (hx : x ∈ U) :
    HasFDerivAt (fun x => K x t) (K1 K x t) x :=
  ((h.cd t x hx).differentiableAt (by norm_num)).hasFDerivAt

lemma hasFDerivAt_K1 (h : Hyp K U) (t : ℝ) (x : R2) (hx : x ∈ U) :
    HasFDerivAt (fun x => K1 K x t) (K2 K x t) x := by
  have h1 : ContDiffAt ℝ 1 (fderiv ℝ (fun x => K x t)) x :=
    (h.cd t x hx).fderiv_right (m := 1) (by norm_num)
  exact (h1.differentiableAt (by norm_num)).hasFDerivAt

lemma continuousAt_K2 (h : Hyp K U) (t : ℝ) (x : R2) (hx : x ∈ U) :
    ContinuousAt (fun x => K2 K x t) x := by
  have h1 : ContDiffAt ℝ 1 (fderiv ℝ (fun x => K x t)) x :=
    (h.cd t x hx).fderiv_right (m := 1) (by norm_num)
  have h2 : ContDiffAt ℝ 0 (fderiv ℝ (fderiv ℝ (fun x => K x t))) x :=
    h1.fderiv_right (m := 0) (by norm_num)
  exact h2.continuousAt

lemma integrable_K (h : Hyp K U) (x : R2) (hx : x ∈ U) : Integrable (K x) volume := by
  obtain ⟨r, hr, -, g, hg, hb⟩ := h.bd x hx
  exact hg.mono' (h.m0 x hx) (Filter.Eventually.of_forall fun t =>
    (hb x (Metric.mem_ball_self hr) t).1)

lemma integrable_K1 (h : Hyp K U) (x : R2) (hx : x ∈ U) : Integrable (K1 K x) volume := by
  obtain ⟨r, hr, -, g, hg, hb⟩ := h.bd x hx
  exact hg.mono' (h.m1 x hx) (Filter.Eventually.of_forall fun t =>
    (hb x (Metric.mem_ball_self hr) t).2.1)

lemma integrable_K2 (h : Hyp K U) (x : R2) (hx : x ∈ U) : Integrable (K2 K x) volume := by
  obtain ⟨r, hr, -, g, hg, hb⟩ := h.bd x hx
  exact hg.mono' (h.m2 x hx) (Filter.Eventually.of_forall fun t =>
    (hb x (Metric.mem_ball_self hr) t).2.2)

lemma hasFDerivAt_int (h : Hyp K U) (x0 : R2) (hx0 : x0 ∈ U) :
    HasFDerivAt (fun x => ∫ t, K x t) (∫ t, K1 K x0 t) x0 := by
  obtain ⟨r, hr, hsub, g, hg, hb⟩ := h.bd x0 hx0
  exact hasFDerivAt_integral_of_dominated_of_fderiv_le (𝕜 := ℝ) (μ := volume)
    (F := K) (F' := K1 K) (bound := g) (Metric.ball_mem_nhds x0 hr)
    (Filter.eventually_of_mem (Metric.ball_mem_nhds x0 hr) fun x hx => h.m0 x (hsub hx))
    (integrable_K h x0 hx0) (h.m1 x0 hx0)
    (Filter.Eventually.of_forall fun t x hx => (hb x hx t).2.1) hg
    (Filter.Eventually.of_forall fun t x hx => hasFDerivAt_K h t x (hsub hx))

lemma hasFDerivAt_int1 (h : Hyp K U) (x0 : R2) (hx0 : x0 ∈ U) :
    HasFDerivAt (fun x => ∫ t, K1 K x t) (∫ t, K2 K x0 t) x0 := by
  obtain ⟨r, hr, hsub, g, hg, hb⟩ := h.bd x0 hx0
  exact hasFDerivAt_integral_of_dominated_of_fderiv_le (𝕜 := ℝ) (μ := volume)
    (F := K1 K) (F' := K2 K) (bound := g) (Metric.ball_mem_nhds x0 hr)
    (Filter.eventually_of_mem (Metric.ball_mem_nhds x0 hr) fun x hx => h.m1 x (hsub hx))
    (integrable_K1 h x0 hx0) (h.m2 x0 hx0)
    (Filter.Eventually.of_forall fun t x hx => (hb x hx t).2.2) hg
    (Filter.Eventually.of_forall fun t x hx => hasFDerivAt_K1 h t x (hsub hx))

lemma continuousAt_int2 (h : Hyp K U) (x0 : R2) (hx0 : x0 ∈ U) :
    ContinuousAt (fun x => ∫ t, K2 K x t) x0 := by
  obtain ⟨r, hr, hsub, g, hg, hb⟩ := h.bd x0 hx0
  exact continuousAt_of_dominated
    (Filter.eventually_of_mem (Metric.ball_mem_nhds x0 hr) fun x hx => h.m2 x (hsub hx))
    (Filter.eventually_of_mem (Metric.ball_mem_nhds x0 hr) fun x hx =>
      Filter.Eventually.of_forall fun t => (hb x hx t).2.2) hg
    (Filter.Eventually.of_forall fun t => continuousAt_K2 h t x0 hx0)

lemma fderiv_int_eventually (h : Hyp K U) (x : R2) (hx : x ∈ U) :
    fderiv ℝ (fun x => ∫ t, K x t) =ᶠ[nhds x] fun x => ∫ t, K1 K x t := by
  filter_upwards [h.isOpen.mem_nhds hx] with y hy
  exact (hasFDerivAt_int h y hy).fderiv

theorem contDiffOn_int (h : Hyp K U) : ContDiffOn ℝ 2 (fun x => ∫ t, K x t) U := by
  rw [show (2 : WithTop ℕ∞) = 1 + 1 by norm_num, contDiffOn_succ_iff_fderiv_of_isOpen h.isOpen]
  refine ⟨fun x hx => (hasFDerivAt_int h x hx).differentiableAt.differentiableWithinAt,
    fun h' => absurd h' (by simp), ?_⟩
  have e1 : ContDiffOn ℝ 1 (fun x => ∫ t, K1 K x t) U := by
    rw [show (1 : WithTop ℕ∞) = 0 + 1 by norm_num, contDiffOn_succ_iff_fderiv_of_isOpen h.isOpen]
    refine ⟨fun x hx => (hasFDerivAt_int1 h x hx).differentiableAt.differentiableWithinAt,
      fun h' => absurd h' (by simp), ?_⟩
    rw [contDiffOn_zero]
    refine ContinuousOn.congr (fun x hx => (continuousAt_int2 h x hx).continuousWithinAt) ?_
    intro x hx
    exact (hasFDerivAt_int1 h x hx).fderiv
  exact e1.congr fun x hx => (hasFDerivAt_int h x hx).fderiv

theorem laplacian_int (h : Hyp K U) (x : R2) (hx : x ∈ U) :
    Laplacian.laplacian (fun x => ∫ t, K x t) x =
      ∫ t, Laplacian.laplacian (fun x => K x t) x := by
  have hff : fderiv ℝ (fderiv ℝ (fun x => ∫ t, K x t)) x = ∫ t, K2 K x t := by
    rw [(fderiv_int_eventually h x hx).fderiv_eq]
    exact (hasFDerivAt_int1 h x hx).fderiv
  simp only [InnerProductSpace.laplacian_eq_iteratedFDeriv_stdOrthonormalBasis,
    iteratedFDeriv_two_apply]
  simp only [Matrix.cons_val_zero, Matrix.cons_val_one]
  rw [hff]
  rw [integral_finset_sum]
  · refine Finset.sum_congr rfl fun i _ => ?_
    rw [ContinuousLinearMap.integral_apply (integrable_K2 h x hx),
      ContinuousLinearMap.integral_apply]
    · rfl
    · exact (integrable_K2 h x hx).apply_continuousLinearMap _
  · intro i _
    exact ((integrable_K2 h x hx).apply_continuousLinearMap _).apply_continuousLinearMap _

end GIL


open MeasureTheory
open RoughSurfaceScattering
open scoped ContDiff



namespace LPG

noncomputable local instance instBS2 : IsBoundedSMul ℂ (R2 →L[ℝ] R2 →L[ℝ] ℂ) :=
  IsBoundedSMul.of_norm_smul_le fun c A => by
    refine ContinuousLinearMap.opNorm_le_bound _ (by positivity) fun v => ?_
    rw [ContinuousLinearMap.smul_apply]
    have h1 : ‖c • A v‖ ≤ ‖c‖ * ‖A v‖ := by
      refine ContinuousLinearMap.opNorm_le_bound _ (by positivity) fun w => ?_
      rw [ContinuousLinearMap.smul_apply, smul_eq_mul, norm_mul, mul_assoc]
      exact mul_le_mul_of_nonneg_left ((A v).le_opNorm w) (norm_nonneg _)
    refine h1.trans ?_
    rw [mul_assoc]
    exact mul_le_mul_of_nonneg_left (A.le_opNorm v) (norm_nonneg _)

lemma norm_smul_clm1 (c : ℂ) (A : R2 →L[ℝ] ℂ) : ‖c • A‖ ≤ ‖c‖ * ‖A‖ := by
  refine ContinuousLinearMap.opNorm_le_bound _ (by positivity) fun v => ?_
  rw [ContinuousLinearMap.smul_apply, smul_eq_mul, norm_mul, mul_assoc]
  exact mul_le_mul_of_nonneg_left (A.le_opNorm v) (norm_nonneg _)

lemma norm_smul_clm2 (c : ℂ) (A : R2 →L[ℝ] R2 →L[ℝ] ℂ) : ‖c • A‖ ≤ ‖c‖ * ‖A‖ := by
  refine ContinuousLinearMap.opNorm_le_bound _ (by positivity) fun v => ?_
  rw [ContinuousLinearMap.smul_apply]
  refine (norm_smul_clm1 c (A v)).trans ?_
  rw [mul_assoc]
  exact mul_le_mul_of_nonneg_left (A.le_opNorm v) (norm_nonneg _)

variable {P : Type*} [NormedAddCommGroup P] [NormedSpace ℝ P]

/-- first and second `x`-partials of `Φ`, as functions of `(x, p)` -/
noncomputable def P1 (Φ : R2 × P → ℂ) (q : R2 × P) : R2 →L[ℝ] ℂ :=
  fderiv ℝ (fun x' => Φ (x', q.2)) q.1
noncomputable def P2 (Φ : R2 × P → ℂ) (q : R2 × P) : R2 →L[ℝ] R2 →L[ℝ] ℂ :=
  fderiv ℝ (fun x' => P1 Φ (x', q.2)) q.1

lemma contDiffAt_P1 (Φ : R2 × P → ℂ) (q : R2 × P) (h : ContDiffAt ℝ 2 Φ q) :
    ContDiffAt ℝ 1 (P1 Φ) q := by
  have := ContDiffAt.fderiv (𝕜 := ℝ) (f := fun (q : R2 × P) (x' : R2) => Φ (x', q.2))
    (g := Prod.fst) (x₀ := q) (n := 2) (m := 1) ?_ contDiffAt_fst (by norm_num)
  · exact this
  · have e : Function.uncurry (fun (q : R2 × P) (x' : R2) => Φ (x', q.2)) =
        Φ ∘ fun p : (R2 × P) × R2 => (p.2, p.1.2) := rfl
    rw [e]
    exact h.comp _ (by fun_prop)

lemma contDiffAt_P2 (Φ : R2 × P → ℂ) (q : R2 × P) (h : ContDiffAt ℝ 2 Φ q) :
    ContinuousAt (P2 Φ) q := by
  have h1 : ∀ᶠ q' in nhds q, ContDiffAt ℝ 2 Φ q' := h.eventually (by simp)
  have := ContDiffAt.fderiv (𝕜 := ℝ) (f := fun (q : R2 × P) (x' : R2) => P1 Φ (x', q.2))
    (g := Prod.fst) (x₀ := q) (n := 1) (m := 0) ?_ contDiffAt_fst (by norm_num)
  · exact this.continuousAt
  · have e : Function.uncurry (fun (q : R2 × P) (x' : R2) => P1 Φ (x', q.2)) =
        P1 Φ ∘ fun p : (R2 × P) × R2 => (p.2, p.1.2) := rfl
    rw [e]
    exact (contDiffAt_P1 Φ q h).comp _ (by fun_prop)


noncomputable def wt (s t : ℝ) : ℝ := (1 + |s - t|) ^ (-(3 / 2 : ℝ))

lemma integrable_wt (s : ℝ) : Integrable (wt s) volume := by
  have h := integrable_one_add_norm (E := ℝ) (μ := volume) (r := 3 / 2)
    (by simp; norm_num)
  have h2 := h.comp_sub_right s
  refine h2.congr (Filter.Eventually.of_forall fun t => ?_)
  simp only [wt, Real.norm_eq_abs, abs_sub_comm t s]

lemma wt_nonneg (s t : ℝ) : 0 ≤ wt s t := by unfold wt; positivity

theorem hyp_of (Φ : R2 × P → ℂ) (γ : ℝ → P) (hγ : Continuous γ) (c : ℝ → ℂ) (hc : Continuous c)
    (M : ℝ) (hM : ∀ t, ‖c t‖ ≤ M) (U : Set R2) (hU : IsOpen U)
    (hΦ : ∀ x ∈ U, ∀ t, ContDiffAt ℝ 2 Φ (x, γ t))
    (hdec : ∀ x0 ∈ U, ∃ r > 0, ∃ C : ℝ, ∀ x ∈ Metric.ball x0 r, ∀ t,
      ‖Φ (x, γ t)‖ ≤ C * wt (x0 0) t ∧ ‖P1 Φ (x, γ t)‖ ≤ C * wt (x0 0) t ∧
        ‖P2 Φ (x, γ t)‖ ≤ C * wt (x0 0) t) :
    GIL.Hyp (fun x t => Φ (x, γ t) * c t) U := by
  set K : R2 → ℝ → ℂ := fun x t => Φ (x, γ t) * c t with hK
  have hM0 : 0 ≤ M := (norm_nonneg _).trans (hM 0)
  -- the slice `x ↦ Φ (x, γ t)`
  have hsl : ∀ x ∈ U, ∀ t, ContDiffAt ℝ 2 (fun x => Φ (x, γ t)) x := fun x hx t =>
    (hΦ x hx t).comp x (f := fun x => (x, γ t)) (by fun_prop)
  have hK1 : ∀ x ∈ U, ∀ t, GIL.K1 K x t = c t • P1 Φ (x, γ t) := by
    intro x hx t
    exact fderiv_mul_const ((hsl x hx t).differentiableAt (by norm_num)) (c t)
  have hP1d : ∀ x ∈ U, ∀ t, DifferentiableAt ℝ (fun x' => P1 Φ (x', γ t)) x := by
    intro x hx t
    exact (((contDiffAt_P1 Φ _ (hΦ x hx t)).comp x (f := fun x' => (x', γ t)) (by fun_prop)).differentiableAt
      (by norm_num))
  have hK2 : ∀ x ∈ U, ∀ t, GIL.K2 K x t = c t • P2 Φ (x, γ t) := by
    intro x hx t
    have hev : (fun x' => GIL.K1 K x' t) =ᶠ[nhds x] fun x' => c t • P1 Φ (x', γ t) := by
      filter_upwards [hU.mem_nhds hx] with x' hx'
      exact hK1 x' hx' t
    unfold GIL.K2
    rw [hev.fderiv_eq]
    exact ((hP1d x hx t).hasFDerivAt.const_smul (c t)).fderiv
  refine ⟨hU, fun t x hx => (hsl x hx t).mul contDiffAt_const, ?_, ?_, ?_, ?_⟩
  · intro x hx
    refine Continuous.aestronglyMeasurable ?_
    refine continuous_iff_continuousAt.2 fun t => ?_
    exact (((hΦ x hx t).continuousAt).comp (f := fun s => (x, γ s)) (by fun_prop)).mul
      hc.continuousAt
  · intro x hx
    refine Continuous.aestronglyMeasurable ?_
    have : (GIL.K1 K x) = fun t => c t • P1 Φ (x, γ t) := funext (hK1 x hx)
    rw [this]
    refine continuous_iff_continuousAt.2 fun t => ?_
    exact hc.continuousAt.smul (((contDiffAt_P1 Φ _ (hΦ x hx t)).continuousAt).comp
      (f := fun s => (x, γ s)) (by fun_prop))
  · intro x hx
    refine Continuous.aestronglyMeasurable ?_
    have : (GIL.K2 K x) = fun t => c t • P2 Φ (x, γ t) := funext (hK2 x hx)
    rw [this]
    refine continuous_iff_continuousAt.2 fun t => ?_
    exact hc.continuousAt.smul ((contDiffAt_P2 Φ _ (hΦ x hx t)).comp
      (f := fun s => (x, γ s)) (by fun_prop))
  · intro x0 hx0
    obtain ⟨r, hr, C, hb⟩ := hdec x0 hx0
    obtain ⟨r2, hr2, hsub⟩ := Metric.isOpen_iff.1 hU x0 hx0
    refine ⟨min r r2, lt_min hr hr2, (Metric.ball_subset_ball (min_le_right _ _)).trans hsub,
      fun t => M * (C * wt (x0 0) t), (integrable_wt _).const_mul _ |>.const_mul _, ?_⟩
    intro x hx t
    have hxr : x ∈ Metric.ball x0 r := Metric.ball_subset_ball (min_le_left _ _) hx
    have hxU : x ∈ U := hsub (Metric.ball_subset_ball (min_le_right _ _) hx)
    obtain ⟨b0, b1, b2⟩ := hb x hxr t
    have c0 : 0 ≤ C * wt (x0 0) t := (norm_nonneg _).trans b0
    refine ⟨?_, ?_, ?_⟩
    · show ‖Φ (x, γ t) * c t‖ ≤ M * (C * wt (x0 0) t)
      rw [norm_mul, mul_comm M]
      exact mul_le_mul b0 (hM t) (norm_nonneg _) c0
    · show _ ≤ M * (C * wt (x0 0) t)
      rw [hK1 x hxU t]
      refine (norm_smul_clm1 _ _).trans ?_
      rw [mul_comm M]
      calc ‖c t‖ * ‖P1 Φ (x, γ t)‖ ≤ M * (C * wt (x0 0) t) :=
            mul_le_mul (hM t) b1 (norm_nonneg _) hM0
        _ = _ := by ring
    · show _ ≤ M * (C * wt (x0 0) t)
      rw [hK2 x hxU t]
      refine (norm_smul_clm2 _ _).trans ?_
      rw [mul_comm M]
      calc ‖c t‖ * ‖P2 Φ (x, γ t)‖ ≤ M * (C * wt (x0 0) t) :=
            mul_le_mul (hM t) b2 (norm_nonneg _) hM0
        _ = _ := by ring

lemma Gsmooth (k : ℝ) (hk : 0 < k) (a σ : ℝ) (hσ : σ = 1 ∨ σ = -1) (x y : R2) (hxy : x ≠ y)
    (hx : 0 < σ * (x 1 - a)) (hy : 0 < σ * (y 1 - a)) :
    ContDiffAt ℝ ∞ (fun p : R2 × R2 => Gimp k a σ p.1 p.2) (x, y) := by
  rcases hσ with rfl | rfl
  · exact GCD.Gimp_smooth_pos k hk a x y hxy (by linarith) (by linarith)
  · exact GCD.Gimp_smooth_neg k hk a x y hxy (by linarith) (by linarith)

lemma GDsmooth (k : ℝ) (hk : 0 < k) (a σ : ℝ) (hσ : σ = 1 ∨ σ = -1) (x y v : R2) (hxy : x ≠ y)
    (hx : 0 < σ * (x 1 - a)) (hy : 0 < σ * (y 1 - a)) :
    ContDiffAt ℝ ∞ (fun q : R2 × (R2 × R2) => fderiv ℝ (fun y' => Gimp k a σ q.1 y') q.2.1 q.2.2)
      (x, (y, v)) := by
  have hH : ContDiffAt ℝ ∞ (fun p : R2 × R2 => fderiv ℝ (fun y' => Gimp k a σ p.1 y') p.2) (x, y) := by
    refine ContDiffAt.fderiv (𝕜 := ℝ) (f := fun (p : R2 × R2) (y' : R2) => Gimp k a σ p.1 y')
      (g := Prod.snd) (n := ∞) ?_ contDiffAt_snd (by simp)
    have e : Function.uncurry (fun (p : R2 × R2) (y' : R2) => Gimp k a σ p.1 y') =
        (fun p : R2 × R2 => Gimp k a σ p.1 p.2) ∘ fun q : (R2 × R2) × R2 => (q.1.1, q.2) := rfl
    rw [e]
    exact (Gsmooth k hk a σ hσ x y hxy hx hy).comp ((x, y), y)
      (f := fun q : (R2 × R2) × R2 => (q.1.1, q.2)) (by fun_prop)
  have h2 := hH.comp (x, (y, v)) (f := fun q : R2 × (R2 × R2) => (q.1, q.2.1)) (by fun_prop)
  exact h2.clm_apply (contDiffAt_snd.comp _ contDiffAt_snd)

lemma lap_mul_const (A : R2 → ℂ) (d : ℂ) (x : R2) (hA : ContDiffAt ℝ 2 A x) :
    Laplacian.laplacian (fun x => A x * d) x = Laplacian.laplacian A x * d := by
  have e : (fun x => A x * d) = d • A := by funext y; simp [mul_comm]
  rw [e, InnerProductSpace.laplacian_smul d hA, smul_eq_mul, mul_comm]

theorem lp_main (f : ℝ → ℝ) (hf : IsBC1Alpha 1 f) (k : ℝ) (hk : 0 < k) (a σ : ℝ)
    (hσ : σ = 1 ∨ σ = -1) (haf : ∀ t, 0 < σ * (f t - a)) (φ ψ : ℝ → ℂ)
    (hφc : Continuous φ) (hφb : ∃ C, ∀ s, ‖φ s‖ ≤ C)
    (hψc : Continuous ψ) (hψb : ∃ C, ∀ s, ‖ψ s‖ ≤ C) (U : Set R2) (hU : IsOpen U)
    (hUH : ∀ x ∈ U, 0 < σ * (x 1 - a) ∧ x 1 ≠ f (x 0)) :
    ContDiffOn ℝ 2 (fun x => doubleLayer f k a σ φ x + singleLayer f k a σ ψ x) U ∧
      IsHelmholtzOn U k (fun x => doubleLayer f k a σ φ x + singleLayer f k a σ ψ x) := by
  obtain ⟨hdf, hcd, -, ⟨B, hB⟩, -⟩ := id hf
  have hfc : Continuous f := hdf.continuous
  have hgc : Continuous (gpt f) := by unfold gpt pt; fun_prop
  have hpos : ∀ s, Real.sqrt (1 + deriv f s ^ 2) ≠ 0 := fun s =>
    (Real.sqrt_pos.2 (by positivity)).ne'
  have hac : Continuous (arcDen f) := by unfold arcDen; fun_prop
  have hnc : Continuous (normalUp f) := by
    unfold normalUp normal pt
    have : Continuous fun s => (arcDen f s)⁻¹ := hac.inv₀ (fun s => hpos s)
    fun_prop
  have hab : ∀ s, arcDen f s ≤ Real.sqrt (1 + B ^ 2) := by
    intro s
    apply Real.sqrt_le_sqrt
    have := hB s
    have h2 : deriv f s ^ 2 ≤ B ^ 2 := sq_le_sq' (abs_le.1 this).1 (abs_le.1 this).2
    linarith
  have ha0 : ∀ s, 0 ≤ arcDen f s := fun s => Real.sqrt_nonneg _
  obtain ⟨Cφ, hCφ⟩ := hφb
  obtain ⟨Cψ, hCψ⟩ := hψb
  have hc_bound : ∀ (g : ℝ → ℂ) (Cg : ℝ), (∀ s, ‖g s‖ ≤ Cg) →
      ∀ s, ‖g s * (arcDen f s : ℂ)‖ ≤ Cg * Real.sqrt (1 + B ^ 2) := by
    intro g Cg hg s
    rw [norm_mul, Complex.norm_real, Real.norm_eq_abs, abs_of_nonneg (ha0 s)]
    exact mul_le_mul (hg s) (hab s) (ha0 s) ((norm_nonneg _).trans (hg s))
  have hne : ∀ x ∈ U, ∀ t, x ≠ gpt f t := by
    intro x hx t h
    have h0 : x 0 = t := by rw [h]; simp [gpt, pt]
    have h1 : x 1 = f t := by rw [h]; simp [gpt, pt]
    exact (hUH x hx).2 (by rw [h1, h0])
  have hgH : ∀ t, 0 < σ * (gpt f t 1 - a) := fun t => by simpa [gpt, pt] using haf t
  -- single layer
  set ΦS : R2 × R2 → ℂ := fun q => Gimp k a σ q.1 q.2
  set cS : ℝ → ℂ := fun t => ψ t * (arcDen f t : ℂ)
  have hS : GIL.Hyp (fun x t => ΦS (x, gpt f t) * cS t) U := by
    refine hyp_of ΦS (gpt f) hgc cS (hψc.mul (Complex.continuous_ofReal.comp hac)) _
      (hc_bound ψ Cψ hCψ) U hU ?_ ?_
    · intro x hx t
      exact (Gsmooth k hk a σ hσ x (gpt f t) (hne x hx t) (hUH x hx).1 (hgH t)).of_le (WithTop.coe_le_coe.2 le_top)
    · intro x0 hx0
      obtain ⟨r, hr, C, hC⟩ := Gimp_kernel_decay_c2 f hf k hk a σ hσ haf x0
        (hUH x0 hx0).1 (hUH x0 hx0).2
      exact ⟨r, hr, C, fun x hx t => (hC x hx t).1⟩
  -- double layer
  set ΦD : R2 × (R2 × R2) → ℂ := fun q => fderiv ℝ (fun y' => Gimp k a σ q.1 y') q.2.1 q.2.2
  set γD : ℝ → R2 × R2 := fun t => (gpt f t, normalUp f t)
  set cD : ℝ → ℂ := fun t => φ t * (arcDen f t : ℂ)
  have hD : GIL.Hyp (fun x t => ΦD (x, γD t) * cD t) U := by
    refine hyp_of ΦD γD (hgc.prodMk hnc) cD (hφc.mul (Complex.continuous_ofReal.comp hac)) _
      (hc_bound φ Cφ hCφ) U hU ?_ ?_
    · intro x hx t
      exact (GDsmooth k hk a σ hσ x (gpt f t) (normalUp f t) (hne x hx t) (hUH x hx).1
        (hgH t)).of_le (WithTop.coe_le_coe.2 le_top)
    · intro x0 hx0
      obtain ⟨r, hr, C, hC⟩ := Gimp_kernel_decay_c2 f hf k hk a σ hσ haf x0
        (hUH x0 hx0).1 (hUH x0 hx0).2
      exact ⟨r, hr, C, fun x hx t => (hC x hx t).2⟩
  have eS : (fun x => singleLayer f k a σ ψ x) = fun x => ∫ t, ΦS (x, gpt f t) * cS t := by
    funext x; unfold singleLayer; congr 1; funext t; simp only [ΦS, cS]; ring
  have eD : (fun x => doubleLayer f k a σ φ x) = fun x => ∫ t, ΦD (x, γD t) * cD t := by
    funext x; unfold doubleLayer; congr 1; funext t; simp only [ΦD, γD, cD]; ring
  have cS2 := GIL.contDiffOn_int hS
  have cD2 := GIL.contDiffOn_int hD
  have e2 : (fun x => doubleLayer f k a σ φ x + singleLayer f k a σ ψ x) =
      fun x => (∫ t, ΦD (x, γD t) * cD t) + ∫ t, ΦS (x, gpt f t) * cS t := by
    funext x
    exact congrArg₂ (· + ·) (congrFun eD x) (congrFun eS x)
  refine ⟨?_, ?_⟩
  · rw [e2]; exact cD2.add cS2
  · intro x hx
    rw [e2]
    have hDx := cD2.contDiffAt (hU.mem_nhds hx)
    have hSx := cS2.contDiffAt (hU.mem_nhds hx)
    have hadd : Laplacian.laplacian (fun x => (∫ t, ΦD (x, γD t) * cD t) +
        ∫ t, ΦS (x, gpt f t) * cS t) x =
        Laplacian.laplacian (fun x => ∫ t, ΦD (x, γD t) * cD t) x +
          Laplacian.laplacian (fun x => ∫ t, ΦS (x, gpt f t) * cS t) x :=
      hDx.laplacian_add hSx
    rw [hadd]
    simp only []
    rw [GIL.laplacian_int hD x hx, GIL.laplacian_int hS x hx]
    have hlS : ∀ t, Laplacian.laplacian (fun x => ΦS (x, gpt f t) * cS t) x =
        -(k : ℂ) ^ 2 * (ΦS (x, gpt f t) * cS t) := by
      intro t
      rw [lap_mul_const _ _ x (hS.cd t x hx |> fun h => by
        have := (Gsmooth k hk a σ hσ x (gpt f t) (hne x hx t) (hUH x hx).1 (hgH t)).of_le
          (WithTop.coe_le_coe.2 le_top : (2 : WithTop ℕ∞) ≤ ∞)
        exact this.comp x (f := fun x => (x, gpt f t)) (by fun_prop))]
      have := (Gimp_helmholtz_x k hk a σ hσ x (gpt f t) (hne x hx t) (hUH x hx).1 (hgH t)).1
      have e : Laplacian.laplacian (fun x => ΦS (x, gpt f t)) x = -(k : ℂ) ^ 2 * ΦS (x, gpt f t) := by
        simp only [ΦS]; linear_combination this
      rw [e]; ring
    have hlD : ∀ t, Laplacian.laplacian (fun x => ΦD (x, γD t) * cD t) x =
        -(k : ℂ) ^ 2 * (ΦD (x, γD t) * cD t) := by
      intro t
      rw [lap_mul_const _ _ x (by
        have := (GDsmooth k hk a σ hσ x (gpt f t) (normalUp f t) (hne x hx t) (hUH x hx).1
          (hgH t)).of_le (WithTop.coe_le_coe.2 le_top : (2 : WithTop ℕ∞) ≤ ∞)
        exact this.comp x (f := fun x => (x, γD t)) (by fun_prop))]
      have := (Gimp_helmholtz_x k hk a σ hσ x (gpt f t) (hne x hx t) (hUH x hx).1 (hgH t)).2
        (normalUp f t)
      have e : Laplacian.laplacian (fun x => ΦD (x, γD t)) x = -(k : ℂ) ^ 2 * ΦD (x, γD t) := by
        simp only [ΦD, γD]; linear_combination this
      rw [e]; ring
    simp_rw [hlS, hlD]
    rw [integral_const_mul, integral_const_mul]
    ring

end LPG


open MeasureTheory Filter Topology
open RoughSurfaceScattering
namespace ANL

lemma f_ge (f : ℝ → ℝ) (hf : IsBC1Alpha 1 f) (t : ℝ) : finf f ≤ f t := by
  obtain ⟨-, -, ⟨C, hC⟩, -, -⟩ := hf
  exact ciInf_le ⟨-C, by rintro _ ⟨s, rfl⟩; have := hC s; rw [abs_le] at this; linarith⟩ t

lemma f_le (f : ℝ → ℝ) (hf : IsBC1Alpha 1 f) (t : ℝ) : f t ≤ fsup f := by
  obtain ⟨-, -, ⟨C, hC⟩, -, -⟩ := hf
  exact le_ciSup ⟨C, by rintro _ ⟨s, rfl⟩; have := hC s; rw [abs_le] at this; linarith⟩ t

lemma diff_layers (f : ℝ → ℝ) (hf : IsBC1Alpha 1 f) (k : ℝ) (hk : 0 < k)
    (a σ : ℝ) (hσ : σ = 1 ∨ σ = -1) (haf : ∀ t, 0 < σ * (f t - a)) (α : ℝ)
    (φ ψ : ℝ → ℂ) (hφ : IsBC1AlphaGam f α φ) (hψ : IsBC0AlphaGam f α ψ) (x : R2)
    (hx1 : 0 < σ * (x 1 - a)) (hx2 : x 1 ≠ f (x 0)) :
    DifferentiableAt ℝ (fun y => doubleLayer f k a σ φ y) x ∧
      DifferentiableAt ℝ (fun y => singleLayer f k a σ ψ y) x := by
  set U : Set R2 := {x | 0 < σ * (x 1 - a)} ∩ {x | x 1 ≠ f (x 0)}
  have hfc : Continuous f := hf.1.continuous
  have hU : IsOpen U := (isOpen_lt continuous_const (by fun_prop)).inter
    (isOpen_ne_fun (by fun_prop) (by fun_prop))
  have hUH : ∀ x ∈ U, 0 < σ * (x 1 - a) ∧ x 1 ≠ f (x 0) := fun x hx => ⟨hx.1, hx.2⟩
  have hxU : x ∈ U := ⟨hx1, hx2⟩
  have hb0 : ∃ C, ∀ s, ‖(0 : ℝ → ℂ) s‖ ≤ C := ⟨0, by simp⟩
  have h1 := (LPG.lp_main f hf k hk a σ hσ haf φ 0 hφ.1.1 hφ.1.2 continuous_const hb0
    U hU hUH).1
  have h2 := (LPG.lp_main f hf k hk a σ hσ haf 0 ψ continuous_const hb0 hψ.1 hψ.2.1
    U hU hUH).1
  have e1 : (fun x => doubleLayer f k a σ φ x + singleLayer f k a σ 0 x) =
      fun x => doubleLayer f k a σ φ x := by funext x; simp [singleLayer]
  have e2 : (fun x => doubleLayer f k a σ 0 x + singleLayer f k a σ ψ x) =
      fun x => singleLayer f k a σ ψ x := by funext x; simp [doubleLayer]
  rw [e1] at h1; rw [e2] at h2
  exact ⟨(h1.contDiffAt (hU.mem_nhds hxU)).differentiableAt (by norm_num),
    (h2.contDiffAt (hU.mem_nhds hxU)).differentiableAt (by norm_num)⟩

lemma ev_good (f : ℝ → ℝ) (a σ : ℝ) (haf : ∀ t, 0 < σ * (f t - a)) (s : ℝ)
    (S : Set R2) (hS : ∀ x ∈ S, x 1 ≠ f (x 0)) :
    ∀ᶠ x in 𝓝[S] (gpt f s), 0 < σ * (x 1 - a) ∧ x 1 ≠ f (x 0) := by
  have h1 : ∀ᶠ x in 𝓝 (gpt f s), 0 < σ * (x 1 - a) := by
    have hc : Continuous (fun x : R2 => σ * (x 1 - a)) := by fun_prop
    have : 0 < σ * ((gpt f s) 1 - a) := by simp only [gpt, pt]; simpa using haf s
    exact hc.continuousAt.eventually (lt_mem_nhds this)
  filter_upwards [nhdsWithin_le_nhds h1, self_mem_nhdsWithin] with x hx1 hx2
  exact ⟨hx1, hS x hx2⟩


lemma supNorm_nonneg {E : Type*} [NormedAddCommGroup E] (φ : ℝ → E) : 0 ≤ supNormGam φ :=
  Real.iSup_nonneg fun _ => norm_nonneg _

lemma h0_nonneg {E : Type*} [NormedAddCommGroup E] (f : ℝ → ℝ) (α : ℝ) (φ : ℝ → E) :
    0 ≤ holderNorm0 f α φ :=
  add_nonneg (supNorm_nonneg φ) (Real.iSup_nonneg fun _ =>
    div_nonneg (norm_nonneg _) (Real.rpow_nonneg (norm_nonneg _) _))

lemma h1_nonneg (f : ℝ → ℝ) (α : ℝ) (φ : ℝ → ℂ) : 0 ≤ holderNorm1 f α φ :=
  add_nonneg (supNorm_nonneg φ) (h0_nonneg f α _)

end ANL

theorem solution (f : ℝ → ℝ) (hf : IsBC1Alpha 1 f) (k μ : ℝ) (hk : 0 < k)
    (hμ : 0 < μ) (α : ℝ) (hα0 : 0 < α) (hα1 : α < 1) (hp : ℝ) (hhp : fsup f < hp)
    (D0 : Set R2) (hD0 : IsOpen D0) (hb : Bornology.IsBounded D0) (hsub : D0 ⊆ Dminus f) :
    ∃ C : ℝ, ∀ φ ψ : ℝ → ℂ, IsBC1AlphaGam f α φ → IsBC0AlphaGam f α ψ → ∀ x ∈ D0,
      ‖(μ : ℂ)⁻¹ * (doubleLayer f k hp (-1) φ x + singleLayer f k hp (-1) ψ x)‖ ≤
        C * (holderNorm1 f α φ + holderNorm0 f α ψ) ∧
      ‖fderiv ℝ (fun y => (μ : ℂ)⁻¹ * (doubleLayer f k hp (-1) φ y + singleLayer f k hp (-1) ψ y))
          x‖ ≤ C * (holderNorm1 f α φ + holderNorm0 f α ψ) := by
  obtain ⟨C1, hC1⟩ := doubleLayer_bc1_bound_lower f hf k hk α hα0 hα1 hp hhp D0 hD0 hb hsub
  obtain ⟨C2, hC2⟩ := singleLayer_bc1_bound_lower f hf k hk α hα0 hα1 hp hhp D0 hD0 hb hsub
  set K := max (max C1 C2) 0
  have hK0 : 0 ≤ K := le_max_right _ _
  have hK1 : C1 ≤ K := (le_max_left _ _).trans (le_max_left _ _)
  have hK2 : C2 ≤ K := (le_max_right _ _).trans (le_max_left _ _)
  have hafm : ∀ t, 0 < (-1 : ℝ) * (f t - hp) := fun t => by
    have := ANL.f_le f hf t; linarith
  have hμn : ‖(μ : ℂ)⁻¹‖ = μ⁻¹ := by
    rw [norm_inv, Complex.norm_real, Real.norm_eq_abs, abs_of_pos hμ]
  refine ⟨μ⁻¹ * K, fun φ ψ hφ hψ x hx => ?_⟩
  obtain ⟨a1, a2⟩ := hC1 φ hφ x hx
  obtain ⟨b1, b2⟩ := hC2 ψ hψ x hx
  have n1 := ANL.h1_nonneg f α φ
  have n0 := ANL.h0_nonneg f α ψ
  have hcomb : ∀ u v : ℝ, u ≤ C1 * holderNorm1 f α φ → v ≤ C2 * holderNorm0 f α ψ →
      μ⁻¹ * (u + v) ≤ μ⁻¹ * K * (holderNorm1 f α φ + holderNorm0 f α ψ) := by
    intro u v hu hv
    have : u + v ≤ K * (holderNorm1 f α φ + holderNorm0 f α ψ) := by
      have e1 : C1 * holderNorm1 f α φ ≤ K * holderNorm1 f α φ := mul_le_mul_of_nonneg_right hK1 n1
      have e2 : C2 * holderNorm0 f α ψ ≤ K * holderNorm0 f α ψ := mul_le_mul_of_nonneg_right hK2 n0
      nlinarith
    calc μ⁻¹ * (u + v) ≤ μ⁻¹ * (K * (holderNorm1 f α φ + holderNorm0 f α ψ)) :=
          mul_le_mul_of_nonneg_left this (by positivity)
      _ = _ := by ring
  have hx1 : x 1 < f (x 0) := hsub hx
  have hxa : 0 < (-1 : ℝ) * (x 1 - hp) := by have := ANL.f_le f hf (x 0); linarith
  obtain ⟨hd, hs⟩ := ANL.diff_layers f hf k hk hp (-1) (Or.inr rfl) hafm α φ ψ hφ hψ x hxa
    (ne_of_lt hx1)
  constructor
  · rw [norm_mul, hμn]
    exact (mul_le_mul_of_nonneg_left (norm_add_le _ _) (by positivity)).trans (hcomb _ _ a1 b1)
  · have hds : DifferentiableAt ℝ
        (fun y => doubleLayer f k hp (-1) φ y + singleLayer f k hp (-1) ψ y) x := hd.add hs
    rw [fderiv_const_mul hds, fderiv_fun_add hd hs, norm_smul, hμn]
    exact (mul_le_mul_of_nonneg_left (norm_add_le _ _) (by positivity)).trans (hcomb _ _ a2 b2)
