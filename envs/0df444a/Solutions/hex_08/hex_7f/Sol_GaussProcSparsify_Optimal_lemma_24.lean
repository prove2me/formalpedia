-- Prove2me | solution 1 for GaussProcSparsify.Optimal.lemma_24
-- status  : ACCEPTED   (prove)
-- author  : @Shuze Chen
-- created : 2026-11-29T01:06:15.090458+00:00
-- url     : https://prove2.me/submissions/f9c487ba-c094-4c0e-8f80-dab06f8c7bf4

import Mathlib
import Definitions.hex_c7.hex_ce.Def_GaussProcSparsify_Optimal_Softmax
import Definitions.hex_87.hex_8a.Def_GaussProcSparsify_Optimal_Curves

open MeasureTheory Filter Topology

namespace F10L24

open GaussProcSparsify.Optimal

/-- log-sum-exp is Lipschitz w.r.t. the ℓ¹ norm. -/
lemma lse_le {ι : Type} [Fintype ι] [Nonempty ι] (β : ℝ) (hβ : 0 < β) (x y : ι → ℝ) :
    Real.log (∑ t, Real.exp (β * x t)) / β ≤
      Real.log (∑ t, Real.exp (β * y t)) / β + ∑ t, |x t - y t| := by
  set c := ∑ t, |x t - y t|
  have hpos : 0 < ∑ t, Real.exp (β * y t) :=
    Finset.sum_pos (fun _ _ => Real.exp_pos _) Finset.univ_nonempty
  have hposx : 0 < ∑ t, Real.exp (β * x t) :=
    Finset.sum_pos (fun _ _ => Real.exp_pos _) Finset.univ_nonempty
  have h1 : ∑ t, Real.exp (β * x t) ≤ Real.exp (β * c) * ∑ t, Real.exp (β * y t) := by
    rw [Finset.mul_sum]
    refine Finset.sum_le_sum (fun t _ => ?_)
    rw [← Real.exp_add, Real.exp_le_exp]
    have : x t - y t ≤ c := le_trans (le_abs_self _)
      (Finset.single_le_sum (f := fun t => |x t - y t|) (fun _ _ => abs_nonneg _) (Finset.mem_univ t))
    nlinarith
  have h2 : Real.log (∑ t, Real.exp (β * x t)) ≤ β * c + Real.log (∑ t, Real.exp (β * y t)) := by
    have := Real.log_le_log hposx h1
    rwa [Real.log_mul (Real.exp_pos _).ne' hpos.ne', Real.log_exp] at this
  rw [div_add' _ _ _ hβ.ne', div_le_div_iff_of_pos_right hβ]
  linarith

lemma lse_abs {ι : Type} [Fintype ι] [Nonempty ι] (β : ℝ) (hβ : 0 < β) (x y : ι → ℝ) :
    |Real.log (∑ t, Real.exp (β * x t)) / β - Real.log (∑ t, Real.exp (β * y t)) / β| ≤
      ∑ t, |x t - y t| := by
  rw [abs_le]; constructor
  · have := lse_le β hβ y x
    simp_rw [abs_sub_comm (y _)] at this
    linarith
  · linarith [lse_le β hβ x y]

/-- real AC function with a.e. bounded derivative is Lipschitz on [0,1] -/
lemma lip_real (f : ℝ → ℝ) (hf : AbsolutelyContinuousOnInterval f 0 1) (L : ℝ)
    (hL : ∀ᵐ θ ∂(volume.restrict (Set.Icc (0 : ℝ) 1)), ‖deriv f θ‖ ≤ L)
    {θ θ' : ℝ} (h : θ ∈ Set.Icc (0 : ℝ) 1) (h' : θ' ∈ Set.Icc (0 : ℝ) 1) :
    |f θ' - f θ| ≤ L * |θ' - θ| := by
  have hsub : Set.uIcc θ θ' ⊆ Set.uIcc 0 1 := by
    rw [Set.uIcc_of_le zero_le_one]
    exact Set.uIcc_subset_Icc h h'
  have hac := hf.mono hsub
  rw [← hac.integral_deriv_eq_sub]
  have := intervalIntegral.norm_integral_le_of_norm_le_const_ae (a := θ) (b := θ') (C := L)
    (f := deriv f) ?_
  · simpa using this
  rw [ae_restrict_iff' measurableSet_Icc] at hL
  filter_upwards [hL] with x hx hxI
  apply hx
  have : x ∈ Set.uIcc θ θ' := Set.uIoc_subset_uIcc hxI
  have := hsub this
  rwa [Set.uIcc_of_le zero_le_one] at this

lemma L_nonneg {E : Type*} [NormedAddCommGroup E] {F : ℝ → E} {L : ℝ}
    (hL : ∀ᵐ θ ∂(volume.restrict (Set.Icc (0 : ℝ) 1)), ‖F θ‖ ≤ L) : 0 ≤ L := by
  have hne : (volume.restrict (Set.Icc (0 : ℝ) 1)) ≠ 0 := by
    rw [Ne, Measure.restrict_eq_zero, Real.volume_Icc]; simp
  haveI : (ae (volume.restrict (Set.Icc (0 : ℝ) 1))).NeBot := ae_neBot.2 hne
  obtain ⟨x, hx⟩ := hL.exists
  exact (norm_nonneg _).trans hx

lemma lip_vec {n : ℕ} (v : ℝ → Vec n) (hv : AbsolutelyContinuousOnInterval v 0 1) (L : ℝ)
    (hL : ∀ᵐ θ ∂(volume.restrict (Set.Icc (0 : ℝ) 1)), ‖deriv v θ‖ ≤ L)
    {θ θ' : ℝ} (h : θ ∈ Set.Icc (0 : ℝ) 1) (h' : θ' ∈ Set.Icc (0 : ℝ) 1) :
    ‖v θ' - v θ‖ ≤ L * |θ' - θ| := by
  set w : Vec n := v θ' - v θ
  let f : ℝ → ℝ := fun s => inner ℝ w (v s)
  have hfac : AbsolutelyContinuousOnInterval f 0 1 := by
    unfold AbsolutelyContinuousOnInterval at hv ⊢
    have h0 := hv.const_mul ‖w‖
    rw [mul_zero] at h0
    refine squeeze_zero (fun _ => Finset.sum_nonneg (fun _ _ => dist_nonneg)) (fun E => ?_) h0
    rw [Finset.mul_sum]
    refine Finset.sum_le_sum (fun i _ => ?_)
    simp only [f, dist_eq_norm, ← inner_sub_right]
    exact abs_real_inner_le_norm _ _
  have hdiff : ∀ᵐ x, x ∈ Set.uIcc (0:ℝ) 1 → DifferentiableAt ℝ v x :=
    hv.boundedVariationOn.ae_differentiableAt_of_mem_uIcc
  have hfL : ∀ᵐ θ ∂(volume.restrict (Set.Icc (0 : ℝ) 1)), ‖deriv f θ‖ ≤ ‖w‖ * L := by
    rw [ae_restrict_iff' measurableSet_Icc] at hL ⊢
    filter_upwards [hL, hdiff] with x hx hd hxI
    have hxI' : x ∈ Set.uIcc (0:ℝ) 1 := by rwa [Set.uIcc_of_le zero_le_one]
    have hd' := (hd hxI').hasDerivAt
    have : HasDerivAt f (inner ℝ w (deriv v x)) x := by
      have := (hasDerivAt_const x w).inner ℝ hd'
      simpa [f] using this
    rw [this.deriv]
    exact (norm_inner_le_norm _ _).trans (mul_le_mul_of_nonneg_left (hx hxI) (norm_nonneg _))
  have key := lip_real f hfac (‖w‖ * L) hfL h h'
  have : f θ' - f θ = ‖w‖ ^ 2 := by
    simp only [f, ← inner_sub_right, w]; exact real_inner_self_eq_norm_sq _
  rw [this] at key
  rcases eq_or_lt_of_le (norm_nonneg w) with hw | hw
  · rw [← hw]
    exact mul_nonneg (L_nonneg hL) (abs_nonneg _)
  · have := abs_of_nonneg (sq_nonneg ‖w‖)
    rw [this, mul_assoc, sq] at key
    exact le_of_mul_le_mul_left key hw

instance isGauss (n : ℕ) : ProbabilityTheory.IsGaussian (gaussian n) := by
  unfold gaussian; infer_instance

instance isProb (n : ℕ) : IsProbabilityMeasure (gaussian n) := by
  unfold gaussian; infer_instance

variable {n : ℕ} {ι : Type} [Fintype ι] [Nonempty ι]

lemma sum_exp_pos (f : ι → ℝ) : 0 < ∑ t, Real.exp (f t) :=
  Finset.sum_pos (fun _ _ => Real.exp_pos _) Finset.univ_nonempty

lemma softmax_cont (β : ℝ) (v : ι → ℝ → Vec n) (a : ι → ℝ → ℝ) (θ : ℝ) :
    Continuous (softmax β v a θ) := by
  unfold softmax
  refine Continuous.div_const (Continuous.log ?_ (fun g => (sum_exp_pos _).ne')) _
  exact continuous_finsetSum _ (fun t _ => by fun_prop)

lemma velocity_cont (β : ℝ) (v : ι → ℝ → Vec n) (a : ι → ℝ → ℝ) (θ : ℝ) :
    Continuous (softmaxVelocity β v a θ) := by
  unfold softmaxVelocity softmaxWeight
  refine continuous_finsetSum _ (fun t _ => Continuous.mul ?_ (by fun_prop))
  refine Continuous.div (by fun_prop) ?_ (fun g => (sum_exp_pos _).ne')
  exact continuous_finsetSum _ (fun t _ => by fun_prop)

lemma memLp_lin (A B : ℝ) : MemLp (fun g : Vec n => A * ‖g‖ + B) 2 (gaussian n) :=
  (((ProbabilityTheory.IsGaussian.memLp_id (gaussian n) 2 (by simp)).norm).const_mul A).add
    (memLp_const B)

lemma softmax_bound (β : ℝ) (hβ : 0 < β) (v : ι → ℝ → Vec n) (a : ι → ℝ → ℝ) (θ : ℝ) (g : Vec n) :
    |softmax β v a θ g| ≤ (∑ t, ‖v t θ‖) * ‖g‖ + ((∑ t, |a t θ|) + |Real.log (Fintype.card ι) / β|) := by
  have h := lse_abs β hβ (fun t => inner ℝ g (v t θ) + a t θ) (fun _ => 0)
  simp only [mul_zero, Real.exp_zero, Finset.sum_const, Finset.card_univ, nsmul_eq_mul, mul_one,
    sub_zero] at h
  have h2 : ∑ t, |inner ℝ g (v t θ) + a t θ| ≤ (∑ t, ‖v t θ‖) * ‖g‖ + ∑ t, |a t θ| := by
    rw [Finset.sum_mul, ← Finset.sum_add_distrib]
    refine Finset.sum_le_sum (fun t _ => ?_)
    refine (abs_add_le _ _).trans ?_
    have := abs_real_inner_le_norm g (v t θ)
    nlinarith [norm_nonneg g, norm_nonneg (v t θ)]
  unfold softmax
  have h3 := abs_sub_abs_le_abs_sub (Real.log (∑ t, Real.exp (β * (inner ℝ g (v t θ) + a t θ))) / β)
    (Real.log (Fintype.card ι) / β)
  linarith

lemma softmax_memLp (β : ℝ) (hβ : 0 < β) (v : ι → ℝ → Vec n) (a : ι → ℝ → ℝ) (θ : ℝ) :
    MemLp (softmax β v a θ) 2 (gaussian n) := by
  refine (memLp_lin (n := n) (∑ t, ‖v t θ‖) ((∑ t, |a t θ|) + |Real.log (Fintype.card ι) / β|)).of_le
    (softmax_cont β v a θ).aestronglyMeasurable (Eventually.of_forall (fun g => ?_))
  rw [Real.norm_eq_abs, Real.norm_eq_abs]
  refine (softmax_bound β hβ v a θ g).trans (le_abs_self _)

/-- pointwise Lipschitz bound in time -/
lemma softmax_lip (β : ℝ) (hβ : 0 < β) (v : ι → ℝ → Vec n) (a : ι → ℝ → ℝ) (L M : ℝ)
    (hvL : ∀ t, ∀ θ ∈ Set.Icc (0:ℝ) 1, ∀ θ' ∈ Set.Icc (0:ℝ) 1, ‖v t θ' - v t θ‖ ≤ L * |θ' - θ|)
    (haM : ∀ t, ∀ θ ∈ Set.Icc (0:ℝ) 1, ∀ θ' ∈ Set.Icc (0:ℝ) 1, |a t θ' - a t θ| ≤ M * |θ' - θ|)
    {θ θ' : ℝ} (h : θ ∈ Set.Icc (0 : ℝ) 1) (h' : θ' ∈ Set.Icc (0 : ℝ) 1) (g : Vec n) :
    |softmax β v a θ' g - softmax β v a θ g| ≤
      |θ' - θ| * (Fintype.card ι * (L * ‖g‖ + M)) := by
  unfold softmax
  refine (lse_abs β hβ _ _).trans ?_
  have : ∀ t, |inner ℝ g (v t θ') + a t θ' - (inner ℝ g (v t θ) + a t θ)| ≤
      |θ' - θ| * (L * ‖g‖ + M) := by
    intro t
    have e : inner ℝ g (v t θ') + a t θ' - (inner ℝ g (v t θ) + a t θ) =
        inner ℝ g (v t θ' - v t θ) + (a t θ' - a t θ) := by rw [inner_sub_right]; ring
    rw [e]
    refine (abs_add_le _ _).trans ?_
    have h1 := (abs_real_inner_le_norm g (v t θ' - v t θ)).trans
      (mul_le_mul_of_nonneg_left (hvL t θ h θ' h') (norm_nonneg g))
    have h2 := haM t θ h θ' h'
    nlinarith
  refine (Finset.sum_le_sum (fun t _ => this t)).trans ?_
  simp [Finset.sum_const]
  nlinarith [abs_nonneg (θ' - θ)]

lemma softmax_hasDerivAt (β : ℝ) (hβ : 0 < β) (v : ι → ℝ → Vec n) (a : ι → ℝ → ℝ) (θ : ℝ)
    (hv : ∀ t, DifferentiableAt ℝ (v t) θ) (ha : ∀ t, DifferentiableAt ℝ (a t) θ) (g : Vec n) :
    HasDerivAt (fun s => softmax β v a s g) (softmaxVelocity β v a θ g) θ := by
  have hz : ∀ t, HasDerivAt (fun s => β * (inner ℝ g (v t s) + a t s))
      (β * (inner ℝ g (deriv (v t) θ) + deriv (a t) θ)) θ := by
    intro t
    have h1 := (hasDerivAt_const θ g).inner ℝ (hv t).hasDerivAt
    simp only [inner_zero_left, add_zero] at h1
    exact (h1.add (ha t).hasDerivAt).const_mul β
  have hS : HasDerivAt (fun s => ∑ t, Real.exp (β * (inner ℝ g (v t s) + a t s)))
      (∑ t, Real.exp (β * (inner ℝ g (v t θ) + a t θ)) *
        (β * (inner ℝ g (deriv (v t) θ) + deriv (a t) θ))) θ :=
    HasDerivAt.fun_sum (fun t _ => (hz t).exp)
  have hL := (hS.log (sum_exp_pos _).ne').div_const β
  unfold softmax softmaxVelocity softmaxWeight
  refine hL.congr_deriv ?_
  rw [Finset.sum_div, Finset.sum_div]
  refine Finset.sum_congr rfl (fun t _ => ?_)
  field_simp

lemma weight_le_one (β : ℝ) (v : ι → ℝ → Vec n) (a : ι → ℝ → ℝ) (θ : ℝ) (g : Vec n) (t : ι) :
    0 ≤ softmaxWeight β v a θ g t ∧ softmaxWeight β v a θ g t ≤ 1 := by
  unfold softmaxWeight
  refine ⟨div_nonneg (Real.exp_pos _).le (sum_exp_pos _).le, ?_⟩
  rw [div_le_one (sum_exp_pos _)]
  exact Finset.single_le_sum (f := fun r => Real.exp (β * (inner ℝ g (v r θ) + a r θ)))
    (fun _ _ => (Real.exp_pos _).le) (Finset.mem_univ t)

lemma velocity_bound (β : ℝ) (v : ι → ℝ → Vec n) (a : ι → ℝ → ℝ) (θ : ℝ) (L M : ℝ)
    (hL : ∀ t, ‖deriv (v t) θ‖ ≤ L) (hM : ∀ t, |deriv (a t) θ| ≤ M) (g : Vec n) :
    |softmaxVelocity β v a θ g| ≤ Fintype.card ι * (L * ‖g‖ + M) := by
  unfold softmaxVelocity
  refine (Finset.abs_sum_le_sum_abs _ _).trans ?_
  have : ∀ t, |softmaxWeight β v a θ g t * (inner ℝ g (deriv (v t) θ) + deriv (a t) θ)| ≤
      L * ‖g‖ + M := by
    intro t
    obtain ⟨h0, h1⟩ := weight_le_one β v a θ g t
    rw [abs_mul, abs_of_nonneg h0]
    have h2 : |inner ℝ g (deriv (v t) θ) + deriv (a t) θ| ≤ L * ‖g‖ + M := by
      refine (abs_add_le _ _).trans ?_
      have := (abs_real_inner_le_norm g (deriv (v t) θ)).trans
        (mul_le_mul_of_nonneg_left (hL t) (norm_nonneg g))
      nlinarith [hM t]
    calc _ ≤ 1 * |inner ℝ g (deriv (v t) θ) + deriv (a t) θ| :=
          mul_le_mul_of_nonneg_right h1 (abs_nonneg _)
      _ ≤ _ := by rw [one_mul]; exact h2
  refine (Finset.sum_le_sum (fun t _ => this t)).trans ?_
  simp only [Finset.sum_const, Finset.card_univ, nsmul_eq_mul, le_refl]

theorem lemma_24_core
    (v : ι → ℝ → Vec n) (a : ι → ℝ → ℝ)
    (hv : ∀ t, AbsolutelyContinuousOnInterval (v t) 0 1)
    (ha : ∀ t, AbsolutelyContinuousOnInterval (a t) 0 1)
    (L M : ℝ)
    (hL : ∀ t, ∀ᵐ θ ∂(volume.restrict (Set.Icc (0 : ℝ) 1)), ‖deriv (v t) θ‖ ≤ L)
    (hM : ∀ t, ∀ᵐ θ ∂(volume.restrict (Set.Icc (0 : ℝ) 1)), |deriv (a t) θ| ≤ M)
    (β : ℝ) (hβ : 0 < β) :
    ∃ H : ℝ → Lp ℝ 2 (gaussian n),
      (∀ θ ∈ Set.Icc (0 : ℝ) 1, IsL2Representative (softmax β v a θ) (H θ)) ∧
      AbsolutelyContinuousOnInterval H 0 1 ∧
      (∀ᵐ θ ∂(volume.restrict (Set.Icc (0 : ℝ) 1)),
        ∃ D : Lp ℝ 2 (gaussian n), IsL2Representative (softmaxVelocity β v a θ) D ∧
          HasDerivWithinAt H D (Set.Icc (0 : ℝ) 1) θ) := by
  have hvL : ∀ t, ∀ θ ∈ Set.Icc (0:ℝ) 1, ∀ θ' ∈ Set.Icc (0:ℝ) 1,
      ‖v t θ' - v t θ‖ ≤ L * |θ' - θ| := fun t θ h θ' h' => lip_vec (v t) (hv t) L (hL t) h h'
  have hM' : ∀ t, ∀ᵐ θ ∂(volume.restrict (Set.Icc (0 : ℝ) 1)), ‖deriv (a t) θ‖ ≤ M := by
    intro t; simpa [Real.norm_eq_abs] using hM t
  have haM : ∀ t, ∀ θ ∈ Set.Icc (0:ℝ) 1, ∀ θ' ∈ Set.Icc (0:ℝ) 1,
      |a t θ' - a t θ| ≤ M * |θ' - θ| := fun t θ h θ' h' => lip_real (a t) (ha t) M (hM' t) h h'
  set γ := gaussian n
  let H : ℝ → Lp ℝ 2 γ := fun θ => (softmax_memLp β hβ v a θ).toLp _
  set c : ℝ := (Fintype.card ι : ℝ)
  let K : Vec n → ℝ := fun g => c * (L * ‖g‖ + M)
  have hK : MemLp K 2 γ := by
    have := memLp_lin (n := n) (c * L) (c * M)
    convert this using 2 with g
    simp only [K]; ring
  have hKfin : eLpNorm K 2 γ ≠ ⊤ := hK.eLpNorm_ne_top
  refine ⟨H, ?_, ?_, ?_⟩
  · intro θ _
    exact MemLp.coeFn_toLp _
  · apply LipschitzOnWith.absolutelyContinuousOnInterval (K := Real.toNNReal (eLpNorm K 2 γ).toReal)
    apply LipschitzOnWith.of_dist_le_mul
    intro θ hθ θ' hθ'
    rw [Set.uIcc_of_le zero_le_one] at hθ hθ'
    rw [dist_eq_norm, ← MemLp.toLp_sub, Lp.norm_toLp, Real.dist_eq]
    have h1 : eLpNorm (softmax β v a θ - softmax β v a θ') 2 γ ≤ eLpNorm (|θ - θ'| • K) 2 γ := by
      apply eLpNorm_mono_real
      intro g
      have := softmax_lip β hβ v a L M hvL haM hθ' hθ g
      simpa [Pi.sub_apply, Pi.smul_apply, K, c] using this
    rw [eLpNorm_const_smul] at h1
    calc (eLpNorm (softmax β v a θ - softmax β v a θ') 2 γ).toReal
        ≤ (‖|θ - θ'|‖ₑ * eLpNorm K 2 γ).toReal :=
          ENNReal.toReal_mono (ENNReal.mul_ne_top enorm_ne_top hKfin) h1
      _ = ((Real.toNNReal (eLpNorm K 2 γ).toReal : NNReal) : ℝ) * |θ - θ'| := by
          rw [ENNReal.toReal_mul, Real.coe_toNNReal _ ENNReal.toReal_nonneg]
          simp [mul_comm]
  · -- derivative
    have hdv : ∀ t, ∀ᵐ x, x ∈ Set.uIcc (0:ℝ) 1 → DifferentiableAt ℝ (v t) x :=
      fun t => (hv t).boundedVariationOn.ae_differentiableAt_of_mem_uIcc
    have hda : ∀ t, ∀ᵐ x, x ∈ Set.uIcc (0:ℝ) 1 → DifferentiableAt ℝ (a t) x :=
      fun t => (ha t).ae_differentiableAt
    have hdv' : ∀ᵐ x, ∀ t, x ∈ Set.uIcc (0:ℝ) 1 → DifferentiableAt ℝ (v t) x :=
      Filter.eventually_all.2 hdv
    have hda' : ∀ᵐ x, ∀ t, x ∈ Set.uIcc (0:ℝ) 1 → DifferentiableAt ℝ (a t) x :=
      Filter.eventually_all.2 hda
    have hL' : ∀ᵐ θ ∂(volume.restrict (Set.Icc (0 : ℝ) 1)), ∀ t, ‖deriv (v t) θ‖ ≤ L :=
      Filter.eventually_all.2 hL
    have hM'' : ∀ᵐ θ ∂(volume.restrict (Set.Icc (0 : ℝ) 1)), ∀ t, |deriv (a t) θ| ≤ M :=
      Filter.eventually_all.2 hM
    have hdv'' : ∀ᵐ θ ∂(volume.restrict (Set.Icc (0 : ℝ) 1)), ∀ t, DifferentiableAt ℝ (v t) θ := by
      rw [ae_restrict_iff' measurableSet_Icc]
      filter_upwards [hdv'] with x hx hxI t
      exact hx t (by rwa [Set.uIcc_of_le zero_le_one])
    have hda'' : ∀ᵐ θ ∂(volume.restrict (Set.Icc (0 : ℝ) 1)), ∀ t, DifferentiableAt ℝ (a t) θ := by
      rw [ae_restrict_iff' measurableSet_Icc]
      filter_upwards [hda'] with x hx hxI t
      exact hx t (by rwa [Set.uIcc_of_le zero_le_one])
    filter_upwards [hL', hM'', hdv'', hda'', ae_restrict_mem measurableSet_Icc] with θ hθL hθM hθv hθa hθI
    have hVb := velocity_bound β v a θ L M hθL hθM
    have hVmem : MemLp (softmaxVelocity β v a θ) 2 γ := by
      refine hK.of_le (velocity_cont β v a θ).aestronglyMeasurable (Eventually.of_forall (fun g => ?_))
      rw [Real.norm_eq_abs, Real.norm_eq_abs]
      exact (hVb g).trans (le_abs_self _)
    refine ⟨hVmem.toLp _, MemLp.coeFn_toLp _, ?_⟩
    rw [hasDerivWithinAt_iff_tendsto_slope, tendsto_iff_norm_sub_tendsto_zero]
    -- the quotient functions
    let Q : ℝ → Vec n → ℝ := fun θ' g =>
      (θ' - θ)⁻¹ * (softmax β v a θ' g - softmax β v a θ g) - softmaxVelocity β v a θ g
    have hQ : ∀ θ', ‖slope H θ θ' - hVmem.toLp _‖ = (eLpNorm (Q θ') 2 γ).toReal := by
      intro θ'
      rw [slope_def_module]
      simp only [H]
      rw [← MemLp.toLp_sub, ← MemLp.toLp_const_smul, ← MemLp.toLp_sub, Lp.norm_toLp]
      rfl
    simp_rw [hQ]
    have hQcont : ∀ θ', Continuous (Q θ') := fun θ' =>
      ((continuous_const.mul ((softmax_cont β v a θ').sub (softmax_cont β v a θ))).sub
        (velocity_cont β v a θ))
    set l := 𝓝[Set.Icc (0:ℝ) 1 \ {θ}] θ
    have hlim : ∀ g, Tendsto (fun θ' => Q θ' g) l (𝓝 0) := by
      intro g
      have hd := softmax_hasDerivAt β hβ v a θ hθv hθa g
      rw [hasDerivAt_iff_tendsto_slope] at hd
      have hd2 := (hd.mono_left (nhdsWithin_mono θ (show Set.Icc (0:ℝ) 1 \ {θ} ⊆ {θ}ᶜ from fun x hx => hx.2))).sub_const
        (softmaxVelocity β v a θ g)
      rw [sub_self] at hd2
      refine hd2.congr (fun θ' => ?_)
      simp [Q, slope_def_field, div_eq_inv_mul]
    have hbound : ∀ᶠ θ' in l, ∀ g, |Q θ' g| ≤ 2 * K g := by
      filter_upwards [self_mem_nhdsWithin] with θ' hθ' g
      obtain ⟨hθ'I, hθ'ne⟩ := hθ'
      have hne : θ' - θ ≠ 0 := sub_ne_zero.2 hθ'ne
      have h1 := softmax_lip β hβ v a L M hvL haM hθI hθ'I g
      have h2 := hVb g
      have h3 : |(θ' - θ)⁻¹ * (softmax β v a θ' g - softmax β v a θ g)| ≤ K g := by
        rw [abs_mul, abs_inv]
        have hpos : 0 < |θ' - θ| := abs_pos.2 hne
        rw [inv_mul_le_iff₀ hpos]
        exact h1
      simp only [Q]
      refine (abs_sub _ _).trans ?_
      have : |softmaxVelocity β v a θ g| ≤ K g := h2
      linarith
    have hI : Tendsto (fun θ' => ∫⁻ g, ‖Q θ' g‖ₑ ^ (2:ℝ) ∂γ) l (𝓝 0) := by
      have := tendsto_lintegral_filter_of_dominated_convergence (μ := γ) (l := l)
        (F := fun θ' g => ‖Q θ' g‖ₑ ^ (2:ℝ)) (f := fun _ => 0)
        (fun g => ‖2 * K g‖ₑ ^ (2:ℝ))
        (Eventually.of_forall (fun θ' => ((hQcont θ').measurable.enorm.pow_const _)))
        (by
          filter_upwards [hbound] with θ' hθ'
          refine Eventually.of_forall (fun g => ?_)
          refine ENNReal.rpow_le_rpow ?_ (by norm_num)
          rw [enorm_le_iff_norm_le, Real.norm_eq_abs, Real.norm_eq_abs]
          exact (hθ' g).trans (le_abs_self _))
        (by
          have h2 : MemLp (fun g => 2 * K g) 2 γ := hK.const_mul 2
          have := lintegral_rpow_enorm_lt_top_of_eLpNorm_lt_top (p := 2) (by norm_num) (by norm_num)
            h2.eLpNorm_lt_top
          simpa using this.ne)
        (Eventually.of_forall (fun g => by
          have := ((ENNReal.continuous_rpow_const (y := (2:ℝ))).tendsto _).comp
            ((continuous_enorm.tendsto _).comp (hlim g))
          rw [enorm_zero, ENNReal.zero_rpow_of_pos two_pos] at this
          exact this))
      simpa using this
    have hE : Tendsto (fun θ' => eLpNorm (Q θ') 2 γ) l (𝓝 0) := by
      have := ((ENNReal.continuous_rpow_const (y := (1/2:ℝ))).tendsto _).comp hI
      simp only [ENNReal.zero_rpow_of_pos (by norm_num : (0:ℝ) < 1/2)] at this
      refine this.congr (fun θ' => ?_)
      rw [eLpNorm_eq_lintegral_rpow_enorm_toReal (by norm_num) (by norm_num)]
      simp
    have := (ENNReal.tendsto_toReal ENNReal.zero_ne_top).comp hE
    rw [ENNReal.toReal_zero] at this
    exact this

end F10L24

open GaussProcSparsify.Optimal

theorem solution {n : ℕ} {ι : Type} [Fintype ι] [Nonempty ι]
    (v : ι → ℝ → Vec n) (a : ι → ℝ → ℝ)
    (hv : ∀ t, AbsolutelyContinuousOnInterval (v t) 0 1)
    (ha : ∀ t, AbsolutelyContinuousOnInterval (a t) 0 1)
    (L M : ℝ)
    (hL : ∀ t, ∀ᵐ θ ∂(volume.restrict (Set.Icc (0 : ℝ) 1)), ‖deriv (v t) θ‖ ≤ L)
    (hM : ∀ t, ∀ᵐ θ ∂(volume.restrict (Set.Icc (0 : ℝ) 1)), |deriv (a t) θ| ≤ M)
    (β : ℝ) (hβ : 0 < β) :
    ∃ H : ℝ → Lp ℝ 2 (gaussian n),
      (∀ θ ∈ Set.Icc (0 : ℝ) 1, IsL2Representative (softmax β v a θ) (H θ)) ∧
      AbsolutelyContinuousOnInterval H 0 1 ∧
      (∀ᵐ θ ∂(volume.restrict (Set.Icc (0 : ℝ) 1)),
        ∃ D : Lp ℝ 2 (gaussian n), IsL2Representative (softmaxVelocity β v a θ) D ∧
          HasDerivWithinAt H D (Set.Icc (0 : ℝ) 1) θ) :=
  F10L24.lemma_24_core v a hv ha L M hL hM β hβ
