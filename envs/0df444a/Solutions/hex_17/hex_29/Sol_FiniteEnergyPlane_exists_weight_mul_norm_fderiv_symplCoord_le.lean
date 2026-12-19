-- Prove2me | solution 1 for FiniteEnergyPlane.exists_weight_mul_norm_fderiv_symplCoord_le
-- status  : ACCEPTED   (prove)
-- author  : @Mazecto
-- created : 2026-12-19T16:11:37.358066+00:00
-- url     : https://prove2.me/submissions/be75153f-be7d-4e8a-b1c9-8a7cc819f1d0

import Definitions.hex_0a.hex_dc.Def_FiniteEnergyPlane_SpanningDisk
import Definitions.hex_6f.hex_ea.Def_FiniteEnergyPlane_ExpC1Close
import Definitions.hex_be.hex_c3.Def_FiniteEnergyPlane_GraphChart
import Mathlib
import Theorems.hex_14.hex_03.Thm_FiniteEnergyPlane_eq_of_isMaxOn_of_laplacian_nonneg
import Theorems.hex_37.hex_c1.Thm_FiniteEnergyPlane_contDiffAt_aCoord_proj
import Theorems.hex_62.hex_c6.Thm_FiniteEnergyPlane_eq_of_aCoord_eq_of_proj_eq
import Theorems.hex_a2.hex_c6.Thm_FiniteEnergyPlane_laplacian_aCoord_eq_dlambdaDensity
import Theorems.hex_cb.hex_d3.Thm_FiniteEnergyPlane_energyDensity_nonneg_of_isJHolomorphicOn
import Theorems.hex_7d.hex_19.Thm_FiniteEnergyPlane_tendsto_aCoord_atBot_of_isNondegenerateEnd
import Theorems.hex_1c.hex_de.Thm_FiniteEnergyPlane_exists_hasExpAsymptoticsEnd_cylEndAt_of_isNondegenerateEnd
import Theorems.hex_e1.hex_3f.Thm_FiniteEnergyPlane_ReebOrbit_contDiff_x
import Theorems.hex_1b.hex_7d.Thm_FiniteEnergyPlane_cylWeight_bounds_near_puncture



namespace FiniteEnergyPlane

open Metric Filter Topology Set
open scoped ContDiff Real Laplacian

noncomputable def secι : ℝ × ℝ →L[ℝ] ℂ :=
  (ContinuousLinearMap.fst ℝ ℝ ℝ).smulRight (1 : ℂ) +
    (ContinuousLinearMap.snd ℝ ℝ ℝ).smulRight Complex.I

theorem secι_apply (q : ℝ × ℝ) : secι q = (q.1 : ℂ) + (q.2 : ℂ) * Complex.I := by
  simp [secι, Complex.real_smul]

/-- `e^{-2π(s+it)}` -/
noncomputable def secE (q : ℝ × ℝ) : ℂ := Complex.exp (-(2 * π : ℂ) * secι q)

theorem sec_cyl_eq (z : ℂ) (q : ℝ × ℝ) : cylEndAt z q.1 q.2 = z + secE q := by
  rw [secE, secι_apply]
  simp only [cylEndAt, cwLoop]
  rw [Complex.ofReal_exp, ← Complex.exp_add]
  congr 2
  push_cast
  ring

theorem secE_add (q c : ℝ × ℝ) : secE (q + c) = secE c * secE q := by
  rw [secE, secE, secE, ← Complex.exp_add, map_add]; congr 1; ring

theorem secE_norm (q : ℝ × ℝ) : ‖secE q‖ = Real.exp (-(2 * π * q.1)) := by
  rw [secE, Complex.norm_exp, secι_apply]; congr 1; simp [Complex.mul_re]

theorem secE_ne (q : ℝ × ℝ) : secE q ≠ 0 := Complex.exp_ne_zero _

theorem secE_surj {ζ : ℂ} (hζ : ζ ≠ 0) : ∃ q, secE q = ζ := by
  have h2π : (2 * π : ℂ) ≠ 0 := by
    have := Real.pi_ne_zero; exact_mod_cast mul_ne_zero two_ne_zero this
  set c : ℂ := -(2 * π : ℂ)⁻¹ * Complex.log ζ with hc
  refine ⟨(c.re, c.im), ?_⟩
  rw [secE, secι_apply]
  simp only
  rw [Complex.re_add_im, hc, show -(2 * π : ℂ) * (-(2 * π : ℂ)⁻¹ * Complex.log ζ) =
    ((2 * π : ℂ) * (2 * π : ℂ)⁻¹) * Complex.log ζ by ring, mul_inv_cancel₀ h2π, one_mul,
    Complex.exp_log hζ]

theorem secE_hasFDerivAt (q : ℝ × ℝ) : HasFDerivAt secE ((-(2 * π : ℂ) * secE q) • secι) q := by
  have hfun : secE = (fun y : ℂ => Complex.exp (-(2 * π : ℂ) * y)) ∘ secι := rfl
  have hg : HasDerivAt (fun y : ℂ => Complex.exp (-(2 * π : ℂ) * y))
      (Complex.exp (-(2 * π : ℂ) * secι q) * (-(2 * π : ℂ) * 1)) (secι q) :=
    HasDerivAt.cexp (HasDerivAt.const_mul (-(2 * π : ℂ)) (hasDerivAt_id' (secι q)))
  rw [hfun]
  refine ((hg.hasFDerivAt.restrictScalars ℝ).comp q secι.hasFDerivAt).congr_fderiv ?_
  refine ContinuousLinearMap.ext fun v => ?_
  simp only [ContinuousLinearMap.smul_apply, ContinuousLinearMap.comp_apply,
    ContinuousLinearMap.coe_restrictScalars', ContinuousLinearMap.smulRight_apply,
    ContinuousLinearMap.one_apply, ContinuousLinearMap.toSpanSingleton_apply, smul_eq_mul,
    Function.comp_apply, secE]
  ring

/-- derivative bound transferred from the cylinder to the plane -/
theorem sec_fderiv_transfer {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F] (g h : ℂ → F)
    (q : ℝ × ℝ) (hg : DifferentiableAt ℝ g (secE q)) (hh : DifferentiableAt ℝ h (secE q)) (C : ℝ)
    (hC : ‖fderiv ℝ (g ∘ secE) q - fderiv ℝ (h ∘ secE) q‖ ≤ C) :
    ‖secE q‖ * ‖fderiv ℝ g (secE q) - fderiv ℝ h (secE q)‖ ≤ C := by
  have hC0 : 0 ≤ C := (norm_nonneg _).trans hC
  have hn : 0 < ‖secE q‖ := norm_pos_iff.2 (secE_ne q)
  have h2π : (2 * π : ℂ) ≠ 0 := by
    have := Real.pi_ne_zero; exact_mod_cast mul_ne_zero two_ne_zero this
  set Λ : ℂ := -(2 * π : ℂ) * secE q with hΛ
  have hΛ0 : Λ ≠ 0 := mul_ne_zero (neg_ne_zero.2 h2π) (secE_ne q)
  have hΛn : ‖secE q‖ ≤ ‖Λ‖ := by
    rw [hΛ, norm_mul, norm_neg]
    have : (1 : ℝ) ≤ ‖(2 * π : ℂ)‖ := by
      rw [show (2 * π : ℂ) = ((2 * π : ℝ) : ℂ) by push_cast; ring, Complex.norm_real,
        Real.norm_eq_abs, abs_of_pos (by positivity)]
      linarith [Real.pi_gt_three]
    exact le_mul_of_one_le_left hn.le this
  have e1 := (hg.hasFDerivAt.comp q (secE_hasFDerivAt q)).fderiv
  have e2 := (hh.hasFDerivAt.comp q (secE_hasFDerivAt q)).fderiv
  rw [e1, e2] at hC
  rw [← le_div_iff₀' hn]
  refine ContinuousLinearMap.opNorm_le_bound _ (by positivity) fun x => ?_
  set y : ℂ := Λ⁻¹ * x with hy
  have hιy : secι (y.re, y.im) = y := by rw [secι_apply]; exact Complex.re_add_im y
  have hyn : ‖((y.re, y.im) : ℝ × ℝ)‖ ≤ ‖x‖ / ‖secE q‖ := by
    have h1 : ‖((y.re, y.im) : ℝ × ℝ)‖ ≤ ‖y‖ := by
      rw [Prod.norm_def]
      exact max_le (Complex.abs_re_le_norm y) (Complex.abs_im_le_norm y)
    refine h1.trans ?_
    rw [hy, norm_mul, norm_inv, ← div_eq_inv_mul]
    exact div_le_div_of_nonneg_left (norm_nonneg _) hn hΛn
  have e3 : (fderiv ℝ g (secE q) - fderiv ℝ h (secE q)) x =
      ((fderiv ℝ g (secE q)).comp (Λ • secι) - (fderiv ℝ h (secE q)).comp (Λ • secι))
        (y.re, y.im) := by
    simp only [ContinuousLinearMap.sub_apply, ContinuousLinearMap.comp_apply,
      ContinuousLinearMap.smul_apply, hιy, smul_eq_mul]
    rw [hy, mul_inv_cancel_left₀ hΛ0]
  rw [e3]
  refine ((ContinuousLinearMap.le_opNorm _ _).trans (mul_le_mul hC hyn (norm_nonneg _) hC0)).trans
    (le_of_eq ?_)
  ring

/-- the end clause of `IsExpC1Close` in the plane -/
theorem sec_planar (H : V 1 → ℝ) (u u₀ : ℂ → V 1) (z w : ℂ) (c : ℝ × ℝ) (r α η : ℝ)
    (h : ∀ q : ℝ × ℝ, Real.exp (-(2 * Real.pi * q.1)) < 2 * r →
      dist (endCoord H u z q) (endCoord H u₀ w (q + c)) ≤ η * Real.exp (-(α * q.1)) ∧
        ‖fderiv ℝ (endCoord H u z) q - fderiv ℝ (fun q' => endCoord H u₀ w (q' + c)) q‖ ≤
          η * Real.exp (-(α * q.1))) :
    ∀ ζ : ℂ, ζ ≠ 0 → ‖ζ‖ < 2 * r →
      dist (symplCoord H (u (z + ζ))) (symplCoord H (u₀ (w + secE c * ζ))) ≤
        η * ‖ζ‖ ^ (α / (2 * π)) ∧
      (DifferentiableAt ℝ (fun x => symplCoord H (u (z + x))) ζ →
        DifferentiableAt ℝ (fun x => symplCoord H (u₀ (w + secE c * x))) ζ →
        ‖ζ‖ * ‖fderiv ℝ (fun x => symplCoord H (u (z + x))) ζ -
          fderiv ℝ (fun x => symplCoord H (u₀ (w + secE c * x))) ζ‖ ≤
          η * ‖ζ‖ ^ (α / (2 * π))) := by
  intro ζ hζ hζr
  obtain ⟨q, rfl⟩ := secE_surj hζ
  have hr : ‖secE q‖ ^ (α / (2 * π)) = Real.exp (-(α * q.1)) := by
    rw [secE_norm, ← Real.exp_mul]; congr 1; field_simp
  rw [hr]
  obtain ⟨h1, h2⟩ := h q (by rw [← secE_norm]; exact hζr)
  have e1 : endCoord H u z = (fun x => symplCoord H (u (z + x))) ∘ secE := by
    funext q; simp only [endCoord, Function.comp_apply, sec_cyl_eq]
  have e2 : (fun q' => endCoord H u₀ w (q' + c)) =
      (fun x => symplCoord H (u₀ (w + secE c * x))) ∘ secE := by
    funext q; simp only [endCoord, Function.comp_apply, sec_cyl_eq, secE_add]
  refine ⟨?_, fun h3 h4 => sec_fderiv_transfer _ _ q h3 h4 _ (by rw [← e1, ← e2]; exact h2)⟩
  have := congrFun e1 q
  have h5 := congrFun e2 q
  simp only [Function.comp_apply] at this h5
  rwa [this, h5] at h1

theorem sec_punctured_preconnected (z : ℂ) {ρ : ℝ} (hρ : 0 < ρ) :
    IsPreconnected (ball z ρ \ {z}) := by
  have himg : (fun p : ℝ × ℝ => z + (p.1 : ℂ) * Complex.exp (p.2 * Complex.I)) ''
      (Ioo 0 ρ ×ˢ univ) = ball z ρ \ {z} := by
    ext x; constructor
    · rintro ⟨⟨a, t⟩, ⟨⟨h1, h2⟩, -⟩, rfl⟩
      have hn : ‖(a : ℂ) * Complex.exp (t * Complex.I)‖ = a := by
        rw [norm_mul, Complex.norm_exp_ofReal_mul_I, Complex.norm_real, Real.norm_eq_abs,
          abs_of_pos h1, mul_one]
      refine ⟨?_, ?_⟩
      · rw [mem_ball, dist_eq_norm]; simp only [add_sub_cancel_left]; rw [hn]; exact h2
      · intro h3
        have h3' : z + (a : ℂ) * Complex.exp (t * Complex.I) = z := h3
        have : (a : ℂ) * Complex.exp (t * Complex.I) = 0 := by simpa using h3'
        rw [this, norm_zero] at hn; linarith
    · rintro ⟨h1, h2⟩
      refine ⟨(‖x - z‖, Complex.arg (x - z)), ⟨⟨?_, ?_⟩, mem_univ _⟩, ?_⟩
      · exact norm_pos_iff.2 (sub_ne_zero.2 h2)
      · rw [← dist_eq_norm]; exact h1
      · simp only [Complex.norm_mul_exp_arg_mul_I]; ring
  rw [← himg]
  exact (isPreconnected_Ioo.prod isPreconnected_univ).image _ (by fun_prop)

/-- maximum principle on a punctured disk -/
theorem sec_punct_max (f : ℂ → ℝ) (z : ℂ) {ρ R M : ℝ} (hρ : 0 < ρ) (hR : ρ < R)
    (hf : ContDiffOn ℝ 2 f (ball z R \ {z})) (hΔ : ∀ x ∈ ball z R \ {z}, 0 ≤ Δ f x)
    (hlim : Tendsto f (𝓝[≠] z) atBot) (hM : ∀ x, ‖x - z‖ = ρ → f x ≤ M) :
    ∀ x, x ≠ z → ‖x - z‖ ≤ ρ → f x ≤ M := by
  intro x₀ hx₀ hx₀ρ
  by_contra hcon
  push_neg at hcon
  have hev := hlim.eventually (eventually_lt_atBot (f x₀))
  rw [eventually_nhdsWithin_iff, Metric.eventually_nhds_iff] at hev
  obtain ⟨δ, hδ, hev⟩ := hev
  have hsmall : ∀ x, x ≠ z → ‖x - z‖ < δ → f x < f x₀ := fun x h1 h2 =>
    hev (by rw [dist_eq_norm]; exact h2) h1
  set K : Set ℂ := {x | δ ≤ ‖x - z‖} ∩ closedBall z ρ with hK
  have hKc : IsCompact K := (isCompact_closedBall z ρ).inter_left
    (isClosed_le continuous_const (by fun_prop))
  have hKs : K ⊆ ball z R \ {z} := by
    rintro x ⟨h1, h2⟩
    refine ⟨closedBall_subset_ball hR h2, ?_⟩
    rintro rfl
    simp only [mem_setOf_eq, sub_self, norm_zero] at h1; linarith
  have hx₀K : x₀ ∈ K := ⟨by
    by_contra h; exact lt_irrefl _ (hsmall x₀ hx₀ (not_le.1 h)), by
    rw [mem_closedBall, dist_eq_norm]; exact hx₀ρ⟩
  obtain ⟨x₁, hx₁, hmax⟩ := hKc.exists_isMaxOn ⟨x₀, hx₀K⟩ (hf.continuousOn.mono hKs)
  have h01 : f x₀ ≤ f x₁ := hmax hx₀K
  have hx₁ρ : ‖x₁ - z‖ < ρ := by
    have h1 : ‖x₁ - z‖ ≤ ρ := by rw [← dist_eq_norm]; exact hx₁.2
    refine h1.lt_of_ne fun h => ?_
    have := hM x₁ h; linarith
  have hsub : ball z ρ \ {z} ⊆ ball z R \ {z} := diff_subset_diff_left (ball_subset_ball hR.le)
  have hall : ∀ x ∈ ball z ρ \ {z}, f x ≤ f x₁ := by
    intro x hx
    by_cases h : ‖x - z‖ < δ
    · exact (hsmall x hx.2 h).le.trans h01
    · exact hmax ⟨not_lt.1 h, ball_subset_closedBall hx.1⟩
  have hconst := eq_of_isMaxOn_of_laplacian_nonneg (isOpen_ball.sdiff isClosed_singleton)
    (sec_punctured_preconnected z hρ) (hf.mono hsub) (fun x hx => hΔ x (hsub hx))
    (z₀ := x₁) ⟨by rw [mem_ball, dist_eq_norm]; exact hx₁ρ, (hKs hx₁).2⟩ hall
  set y : ℂ := z + ((min δ ρ / 2 : ℝ) : ℂ) with hy
  have hm : 0 < min δ ρ := lt_min hδ hρ
  have hyn : ‖y - z‖ = min δ ρ / 2 := by
    rw [hy, add_sub_cancel_left, Complex.norm_real, Real.norm_eq_abs, abs_of_pos (by positivity)]
  have hyz : y ≠ z := by
    intro h; rw [h, sub_self, norm_zero] at hyn; linarith
  have h1 := hsmall y hyz (by rw [hyn]; linarith [min_le_left δ ρ])
  have h2 := hconst y ⟨by rw [mem_ball, dist_eq_norm, hyn]; linarith [min_le_right δ ρ], hyz⟩
  linarith

/-- a point of the punctured disk whose image is near the image of `ρ` is near `ρ` -/
theorem sec_sep {E : Type*} [NormedAddCommGroup E] (G : ℂ → ℝ × E) {D : ℝ} (ρ : ℂ)
    (hρD : ‖ρ‖ ≤ D) (hρ : ρ ≠ 0)
    (hG : ContinuousOn G (closedBall 0 D \ {0})) (hinj : InjOn G (closedBall 0 D \ {0}))
    (hlim : Tendsto (fun x => (G x).1) (𝓝[≠] 0) atBot) (μ : ℝ) (hμ : 0 < μ) :
    ∃ ν > 0, ∀ x, x ≠ 0 → ‖x‖ ≤ D → dist (G x) (G ρ) < ν → ‖x - ρ‖ < μ := by
  have hev := hlim.eventually (eventually_lt_atBot ((G ρ).1 - 1))
  rw [eventually_nhdsWithin_iff, Metric.eventually_nhds_iff] at hev
  obtain ⟨δ, hδ, hev⟩ := hev
  set K : Set ℂ := ({x | δ ≤ ‖x‖} ∩ {x | μ ≤ ‖x - ρ‖}) ∩ closedBall 0 D with hK
  have hKc : IsCompact K := (isCompact_closedBall 0 D).inter_left
    ((isClosed_le continuous_const (by fun_prop)).inter
      (isClosed_le continuous_const (by fun_prop)))
  have hKs : K ⊆ closedBall 0 D \ {0} := by
    rintro x ⟨⟨h1, -⟩, h2⟩
    refine ⟨h2, ?_⟩
    rintro rfl
    simp only [mem_setOf_eq, norm_zero] at h1; linarith
  have hρm : ρ ∈ closedBall (0 : ℂ) D \ {0} := ⟨mem_closedBall_zero_iff.2 hρD, hρ⟩
  have hpos : ∃ ν₀ > 0, ∀ x ∈ K, ν₀ ≤ dist (G x) (G ρ) := by
    rcases K.eq_empty_or_nonempty with h | h
    · exact ⟨1, one_pos, by rw [h]; simp⟩
    · obtain ⟨x₁, hx₁, hmin⟩ := hKc.exists_isMinOn h
        (f := fun x => dist (G x) (G ρ)) ((continuous_id.dist (continuous_const (y := G ρ))).comp_continuousOn (hG.mono hKs))
      refine ⟨_, dist_pos.2 fun h1 => ?_, fun x hx => hmin hx⟩
      have h2 := hinj (hKs hx₁) hρm h1
      have h3 := hx₁.1.2
      rw [h2] at h3
      simp only [mem_setOf_eq, sub_self, norm_zero] at h3; linarith
  obtain ⟨ν₀, hν₀, hK'⟩ := hpos
  refine ⟨min ν₀ 1, lt_min hν₀ one_pos, fun x hx0 hxD hd => ?_⟩
  by_contra hcon
  push_neg at hcon
  by_cases h : ‖x‖ < δ
  · have h1 := hev (by rw [dist_zero_right]; exact h) hx0
    have h2 : |(G x).1 - (G ρ).1| ≤ dist (G x) (G ρ) := by
      rw [← Real.dist_eq]; exact le_max_left _ _
    have h3 := (abs_le.1 h2).1
    linarith [hd.trans_le (min_le_right _ _)]
  · have := hK' x ⟨⟨not_lt.1 h, hcon⟩, mem_closedBall_zero_iff.2 hxD⟩
    linarith [hd.trans_le (min_le_left _ _)]

end FiniteEnergyPlane

namespace FiniteEnergyPlane

open Metric Filter Topology Set
open scoped ContDiff Real Laplacian

theorem secS_pos {ι : Type*} (s : Finset ι) (f : ι → ℝ) (h : ∀ i ∈ s, 0 < f i) :
    ∃ ε > 0, ∀ i ∈ s, ε ≤ f i := by
  classical
  induction s using Finset.induction_on with
  | empty => exact ⟨1, one_pos, by simp⟩
  | insert a s ha ih =>
    obtain ⟨ε, hε, hs⟩ := ih fun i hi => h i (Finset.mem_insert_of_mem hi)
    refine ⟨min ε (f a), lt_min hε (h a (Finset.mem_insert_self _ _)), fun i hi => ?_⟩
    rcases Finset.mem_insert.1 hi with rfl | hi
    · exact min_le_right _ _
    · exact (min_le_left _ _).trans (hs i hi)

/-- uniform separation of the punctures -/
theorem secS_geom (Γ₀ : Finset ℂ) (hΓ₀ : (Γ₀ : Set ℂ) ⊆ ball 0 1) :
    ∃ D > 0, D ≤ 1 / 4 ∧ (∀ w ∈ Γ₀, ∀ x, ‖x - w‖ ≤ 4 * D → ‖x‖ < 1) ∧
      ∀ w ∈ Γ₀, ∀ w' ∈ Γ₀, w ≠ w' → 8 * D ≤ dist w w' := by
  classical
  obtain ⟨a, ha, h1⟩ := secS_pos Γ₀ (fun w => 1 - ‖w‖) fun w hw => by
    have := mem_ball_zero_iff.1 (hΓ₀ hw); linarith
  obtain ⟨b, hb, h2⟩ := secS_pos Γ₀.offDiag (fun p => dist p.1 p.2) fun p hp =>
    dist_pos.2 (Finset.mem_offDiag.1 hp).2.2
  refine ⟨min (1 / 4) (min (a / 8) (b / 8)), by positivity, min_le_left _ _, fun w hw x hx => ?_,
    fun w hw w' hw' hne => ?_⟩
  · have h3 : min (1 / 4) (min (a / 8) (b / 8)) ≤ a / 8 := (min_le_right _ _).trans (min_le_left _ _)
    have h4 := h1 w hw
    have h5 : ‖x‖ ≤ ‖x - w‖ + ‖w‖ := by simpa using norm_add_le (x - w) w
    linarith
  · have h3 : min (1 / 4) (min (a / 8) (b / 8)) ≤ b / 8 :=
      (min_le_right _ _).trans (min_le_right _ _)
    have h4 := h2 (w, w') (Finset.mem_offDiag.2 ⟨hw, hw', hne⟩)
    simp only at h4; linarith

theorem secS_contDiffAt (H : V 1 → ℝ) (hH : IsStrictlyStarShapedLevel H) {y : V 1} (hy : y ≠ 0) :
    ContDiffAt ℝ ∞ (symplCoord H) y :=
  (contDiffAt_aCoord_proj H hH y hy).1.prodMk (contDiffAt_aCoord_proj H hH y hy).2

theorem secS_inj (H : V 1 → ℝ) (hH : IsStrictlyStarShapedLevel H) {x y : V 1} (hx : x ≠ 0)
    (hy : y ≠ 0) (h : symplCoord H x = symplCoord H y) : x = y :=
  eq_of_aCoord_eq_of_proj_eq H hH hx hy (congrArg Prod.fst h) (congrArg Prod.snd h)

theorem secS_abs_le (H : V 1 → ℝ) (x y : V 1) :
    |aCoord H x - aCoord H y| ≤ dist (symplCoord H x) (symplCoord H y) := by
  rw [← Real.dist_eq]; exact le_max_left _ _

set_option maxHeartbeats 1600000 in
/-- Closeness on the ends in planar coordinates, with multiplicative shifts near `1`. -/
theorem exists_shift_near_one_of_isExpC1Close_aux (H : V 1 → ℝ)
    (hH : IsStrictlyStarShapedLevel H) (e : ℂ → V 1) (ρ : ℝ) (z₀ : ℂ)
    {Λ : Type} [NormedAddCommGroup Λ] [NormedSpace ℝ Λ] (J : Λ → V 1 → V 1 →L[ℝ] V 1) (δ : ℝ)
    (hcomp : ∀ p : Λ, ‖p‖ < δ → IsCompatibleXiStructure H (J p))
    (p₀ : Λ) (Γ₀ : Finset ℂ) (u₀ : ℂ → V 1)
    (hu₀ : IsDiskCurve H (J p₀) e z₀ (ball 0 ρ) Γ₀ u₀) (hemb₀ : IsEmbeddedOnDisk Γ₀ u₀)
    (hend₀ : ∀ z ∈ Γ₀, ∃ Q : ReebOrbit H, IsNondegenerateEnd H u₀ (cylEndAt z) Q (-1)) :
    ∃ r₀ : ℝ, 0 < r₀ ∧ ∀ r : ℝ, 0 < r → r ≤ r₀ → ∀ α : ℝ, 0 < α → ∀ μ : ℝ, 0 < μ →
      ∃ ε : ℝ, 0 < ε ∧ ∀ p : Λ, ‖p‖ < δ → ∀ (Γ : Finset ℂ) (u : ℂ → V 1),
        IsDiskCurve H (J p) e z₀ (ball 0 ρ) Γ u → IsExpC1Close H r α ε Γ u Γ₀ u₀ →
        ∃ σ : Γ ≃ Γ₀, (∀ z : Γ, dist (z : ℂ) (σ z : ℂ) < μ) ∧
          (∀ z ∈ closedBall (0 : ℂ) 1, (∀ w ∈ Γ ∪ Γ₀, r ≤ dist z w) →
            dist (symplCoord H (u z)) (symplCoord H (u₀ z)) < μ ∧
              ‖fderivWithin ℝ (fun y => symplCoord H (u y)) (closedBall 0 1) z -
                  fderivWithin ℝ (fun y => symplCoord H (u₀ y)) (closedBall 0 1) z‖ < μ) ∧
          ∀ z : Γ, ∃ l : ℂ, ‖l - 1‖ < μ ∧ ∀ ζ : ℂ, ζ ≠ 0 → ‖ζ‖ < 2 * r →
            dist (symplCoord H (u (z + ζ))) (symplCoord H (u₀ (σ z + l * ζ))) ≤
              μ * ‖ζ‖ ^ (α / (2 * π)) ∧
            ‖ζ‖ * ‖fderiv ℝ (fun x => symplCoord H (u (z + x))) ζ -
              fderiv ℝ (fun x => symplCoord H (u₀ (σ z + l * x))) ζ‖ ≤
              μ * ‖ζ‖ ^ (α / (2 * π)) := by
  classical
  obtain ⟨hΓ₀, hs₀, hne₀, -, -, -⟩ := hu₀
  obtain ⟨D, hD, hD4, hball, hsep⟩ := secS_geom Γ₀ hΓ₀
  -- the base curve near a puncture
  have hmem : ∀ w ∈ Γ₀, ∀ x, x ≠ 0 → ‖x‖ ≤ 4 * D → w + x ∈ ball (0 : ℂ) 1 \ (Γ₀ : Set ℂ) := by
    intro w hw x hx hxD
    refine ⟨mem_ball_zero_iff.2 (hball w hw _ (by simpa using hxD)), fun h => ?_⟩
    have h1 : w ≠ w + x := fun h1 => hx (by simpa using h1.symm)
    have h2 := hsep w hw _ h h1
    rw [dist_eq_norm] at h2
    have h3 : ‖w - (w + x)‖ = ‖x‖ := by rw [← norm_neg]; congr 1; ring
    rw [h3] at h2; linarith
  have hO : IsOpen (ball (0 : ℂ) 1 \ (Γ₀ : Set ℂ)) := isOpen_ball.sdiff Γ₀.finite_toSet.isClosed
  have hcl : ball (0 : ℂ) 1 \ (Γ₀ : Set ℂ) ⊆ closedBall 0 1 \ (Γ₀ : Set ℂ) :=
    diff_subset_diff_left ball_subset_closedBall
  have hSu₀ : ∀ x ∈ ball (0 : ℂ) 1 \ (Γ₀ : Set ℂ),
      ContDiffAt ℝ ∞ (fun y => symplCoord H (u₀ y)) x := fun x hx =>
    (secS_contDiffAt H hH (hne₀ x (hcl hx))).comp x ((hs₀.mono hcl).contDiffAt (hO.mem_nhds hx))
  set G : ℂ → ℂ → ℝ × V 1 := fun w x => symplCoord H (u₀ (w + x)) with hG
  have hsub0 : ∀ x ∈ closedBall (0 : ℂ) D \ {0}, x ≠ 0 ∧ ‖x‖ ≤ 4 * D := fun x hx =>
    ⟨hx.2, (mem_closedBall_zero_iff.1 hx.1).trans (by linarith)⟩
  have hGat : ∀ w ∈ Γ₀, ∀ x, x ≠ 0 → ‖x‖ ≤ 4 * D → ContDiffAt ℝ ∞ (G w) x := by
    intro w hw x hx hxD
    exact ContDiffAt.comp (g := fun y => symplCoord H (u₀ y)) (f := fun x => w + x) x
      (hSu₀ _ (hmem w hw x hx hxD)) (contDiffAt_const.add contDiffAt_id)
  have hGc : ∀ w ∈ Γ₀, ContinuousOn (G w) (closedBall 0 D \ {0}) := fun w hw x hx =>
    (hGat w hw x (hsub0 x hx).1 (hsub0 x hx).2).continuousAt.continuousWithinAt
  have hGi : ∀ w ∈ Γ₀, InjOn (G w) (closedBall 0 D \ {0}) := by
    intro w hw x hx y hy hxy
    have h1 := hcl (hmem w hw x (hsub0 x hx).1 (hsub0 x hx).2)
    have h2 := hcl (hmem w hw y (hsub0 y hy).1 (hsub0 y hy).2)
    have h3 := hemb₀.1 h1 h2 (secS_inj H hH (hne₀ _ h1) (hne₀ _ h2) hxy)
    simpa using h3
  have hGl : ∀ w ∈ Γ₀, Tendsto (fun x => (G w x).1) (𝓝[≠] 0) atBot := by
    intro w hw
    obtain ⟨Q, hQ⟩ := hend₀ w hw
    refine (tendsto_aCoord_atBot_of_isNondegenerateEnd H Q u₀ w hQ).comp ?_
    refine tendsto_nhdsWithin_iff.2 ⟨?_, ?_⟩
    · have : Tendsto (fun x : ℂ => w + x) (𝓝 0) (𝓝 (w + 0)) :=
        (continuous_const.add continuous_id).tendsto 0
      rw [add_zero] at this; exact this.mono_left nhdsWithin_le_nhds
    · filter_upwards [self_mem_nhdsWithin] with x hx h
      exact hx (by simpa using h)
  -- a level that is not reached near the punctures
  have hlow : ∀ w ∈ Γ₀, ∃ R > 0, ∀ x y : ℂ, ‖x‖ = D → y ≠ 0 → ‖y‖ < R →
      (G w y).1 < (G w x).1 - 4 := by
    intro w hw
    have hsph : sphere (0 : ℂ) D ⊆ closedBall 0 D \ {0} := fun x hx => by
      have := mem_sphere_zero_iff_norm.1 hx
      refine ⟨sphere_subset_closedBall hx, fun h => ?_⟩
      rw [mem_singleton_iff.1 h, norm_zero] at this; linarith
    obtain ⟨x₁, hx₁, hmin⟩ := (isCompact_sphere (0 : ℂ) D).exists_isMinOn
      ⟨(D : ℂ), by simp [abs_of_pos hD]⟩ (f := fun x => (G w x).1) ((hGc w hw).mono hsph).fst
    have hev := (hGl w hw).eventually (eventually_lt_atBot ((G w x₁).1 - 4))
    rw [eventually_nhdsWithin_iff, Metric.eventually_nhds_iff] at hev
    obtain ⟨R, hR, hev⟩ := hev
    refine ⟨R, hR, fun x y hx hy hyR => ?_⟩
    have h1 := hev (by rw [dist_zero_right]; exact hyR) hy
    have h2 : (G w x₁).1 ≤ (G w x).1 := hmin (mem_sphere_zero_iff_norm.2 hx)
    linarith
  choose! R hR hRl using hlow
  obtain ⟨R₀, hR₀, hR₀l⟩ := secS_pos Γ₀ R hR
  refine ⟨min (D / 4) (R₀ / 4), by positivity, fun r hr hrr α hα μ₀ hμ₀ => ?_⟩
  have hrD : r ≤ D / 4 := hrr.trans (min_le_left _ _)
  have hrR : r ≤ R₀ / 4 := hrr.trans (min_le_right _ _)
  set μ := min μ₀ 1 with hμdef
  have hμ : 0 < μ := lt_min hμ₀ one_pos
  set ϱ : ℝ := 3 * r / 2 with hϱ
  have hϱ0 : 0 < ϱ := by rw [hϱ]; positivity
  have hϱn : ‖(ϱ : ℂ)‖ = ϱ := by rw [Complex.norm_real, Real.norm_eq_abs, abs_of_pos hϱ0]
  have hϱc : (ϱ : ℂ) ≠ 0 := Complex.ofReal_ne_zero.2 hϱ0.ne'
  have hϱD : ϱ ≤ D := by rw [hϱ]; linarith
  have hsepw : ∀ w ∈ Γ₀, ∃ ν > 0, ∃ τ > 0, (∀ x : ℂ, x ≠ 0 → ‖x‖ ≤ D →
      dist (G w x) (G w ϱ) < ν → ‖x - ϱ‖ < μ * ϱ) ∧
      ∀ x : ℂ, ‖x - ϱ‖ < τ → dist (G w x) (G w ϱ) < ν / 3 := by
    intro w hw
    obtain ⟨ν, hν, h1⟩ := sec_sep (G w) (D := D) (ϱ : ℂ) (by rw [hϱn]; exact hϱD) hϱc
      (hGc w hw) (hGi w hw) (hGl w hw) (μ * ϱ) (by positivity)
    obtain ⟨τ, hτ, h2⟩ := Metric.continuousAt_iff.1
      (hGat w hw ϱ hϱc (by rw [hϱn]; linarith)).continuousAt (ν / 3) (by positivity)
    exact ⟨ν, hν, τ, hτ, h1, fun x hx => h2 (show dist x (ϱ : ℂ) < τ by rw [dist_eq_norm]; exact hx)⟩
  choose! ν hν τ hτ hsep1 hsep2 using hsepw
  obtain ⟨ν₀, hν₀, hν₀l⟩ := secS_pos Γ₀ ν hν
  obtain ⟨τ₀, hτ₀, hτ₀l⟩ := secS_pos Γ₀ τ hτ
  set ε : ℝ := min (min μ (r / 2)) (min (ν₀ / 3) τ₀) with hε
  have hε0 : 0 < ε := by rw [hε]; positivity
  have hεμ : ε ≤ μ := (min_le_left _ _).trans (min_le_left _ _)
  have hεr : ε ≤ r / 2 := (min_le_left _ _).trans (min_le_right _ _)
  have hεν : ε ≤ ν₀ / 3 := (min_le_right _ _).trans (min_le_left _ _)
  have hετ : ε ≤ τ₀ := (min_le_right _ _).trans (min_le_right _ _)
  have hε1 : ε ≤ 1 := hεμ.trans (min_le_right _ _)
  have hμμ : μ ≤ μ₀ := min_le_left _ _
  refine ⟨ε, hε0, fun p hp Γ u hu hclose => ?_⟩
  obtain ⟨hΓ, hs, hne, hhol, -, -⟩ := hu
  obtain ⟨σ, hσ, hmid, hends⟩ := hclose
  refine ⟨σ, fun z => (hσ z).trans_le (hεμ.trans hμμ), fun z hz h => ?_, fun z => ?_⟩
  · obtain ⟨h1, h2⟩ := hmid z hz h
    exact ⟨h1.trans_le (hεμ.trans hμμ), h2.trans_le (hεμ.trans hμμ)⟩
  obtain ⟨c, hc⟩ := hends z
  have hpl := sec_planar H u u₀ z (σ z) c r α ε hc
  set w : ℂ := (σ z : ℂ) with hw
  have hwΓ : w ∈ Γ₀ := (σ z).2
  have hzw : ‖(z : ℂ) - w‖ < ε := by rw [← dist_eq_norm]; exact hσ z
  set l := secE c with hl
  have hl0 : l ≠ 0 := secE_ne c
  have hln : 0 < ‖l‖ := norm_pos_iff.2 hl0
  -- distance to the punctures
  have hdistΓ : ∀ v ∈ Γ, v ≠ z → 7 * D ≤ dist v z := by
    intro v hv hvz
    have h1 : w ≠ (σ ⟨v, hv⟩ : ℂ) := by
      intro h
      have h2 : σ z = σ ⟨v, hv⟩ := Subtype.ext h
      exact hvz (congrArg Subtype.val (σ.injective h2)).symm
    have h2 := hsep w hwΓ _ (σ ⟨v, hv⟩).2 h1
    have h3 := hσ ⟨v, hv⟩
    simp only at h3
    have h4 := dist_triangle4 w (z : ℂ) v (σ ⟨v, hv⟩ : ℂ)
    have h5 : dist w (z : ℂ) < ε := by rw [dist_comm]; exact hσ z
    rw [dist_comm (z : ℂ) v] at h4
    linarith
  have humem : ∀ x : ℂ, x ≠ 0 → ‖x‖ ≤ 2 * D → (z : ℂ) + x ∈ ball (0 : ℂ) 1 \ (Γ : Set ℂ) := by
    intro x hx hxD
    constructor
    · refine mem_ball_zero_iff.2 (hball w hwΓ _ ?_)
      have : (z : ℂ) + x - w = (z - w) + x := by ring
      rw [this]
      refine (norm_add_le _ _).trans ?_
      linarith
    · intro h
      have h1 := hdistΓ _ h (fun h => hx (by simpa using h))
      rw [dist_eq_norm, add_sub_cancel_left] at h1; linarith
  -- the ring
  have hring : ∀ x : ℂ, ‖x‖ = ϱ →
      dist (symplCoord H (u (z + x))) (symplCoord H (u₀ (z + x))) < ε := by
    intro x hx
    have hx0 : x ≠ 0 := by rintro rfl; rw [norm_zero] at hx; linarith
    refine (hmid _ (ball_subset_closedBall (humem x hx0 (by rw [hx]; linarith)).1) ?_).1
    have hxw : ‖(z : ℂ) + x - w‖ ≤ ϱ + ε ∧ ϱ - ε ≤ ‖(z : ℂ) + x - w‖ := by
      have : (z : ℂ) + x - w = x + (z - w) := by ring
      rw [this]
      have h1 := norm_add_le x ((z : ℂ) - w)
      have h2 := norm_sub_norm_le x (-((z : ℂ) - w))
      rw [sub_neg_eq_add, norm_neg] at h2
      constructor <;> linarith
    intro v hv
    rcases Finset.mem_union.1 hv with hv | hv
    · by_cases hvz : v = z
      · rw [hvz, dist_eq_norm, add_sub_cancel_left, hx, hϱ]; linarith
      · have h1 := hdistΓ v hv hvz
        have h2 := dist_triangle v ((z : ℂ) + x) z
        rw [dist_eq_norm ((z : ℂ) + x) z, add_sub_cancel_left, hx] at h2
        rw [dist_comm]; linarith
    · by_cases hvw : v = w
      · rw [hvw, dist_eq_norm]; linarith [hxw.2]
      · have h1 := hsep w hwΓ v hv (Ne.symm hvw)
        have h2 := dist_triangle v ((z : ℂ) + x) w
        rw [dist_eq_norm ((z : ℂ) + x) w] at h2
        rw [dist_comm w v] at h1
        rw [dist_comm]; linarith [hxw.1]
  have hrpow : ∀ ζ : ℂ, ‖ζ‖ < 2 * r → ‖ζ‖ ^ (α / (2 * π)) ≤ 1 := fun ζ hζ =>
    Real.rpow_le_one (norm_nonneg _) (by linarith) (by positivity)
  have hC0 : ∀ ζ : ℂ, ζ ≠ 0 → ‖ζ‖ < 2 * r →
      dist (symplCoord H (u (z + ζ))) (G w (l * ζ)) ≤ ε := fun ζ h1 h2 =>
    (hpl ζ h1 h2).1.trans (by
      have := mul_le_mul_of_nonneg_left (hrpow ζ h2) hε0.le; linarith)
  -- the factor is not large
  have hlD : ‖l‖ * ϱ ≤ D := by
    by_contra hcon
    push_neg at hcon
    set f : ℂ → ℝ := fun x => aCoord H (u x) with hf
    have hsubU : ball (z : ℂ) (2 * r) \ {(z : ℂ)} ⊆ ball (0 : ℂ) 1 \ (Γ : Set ℂ) := by
      rintro x ⟨h1, h2⟩
      rw [mem_ball, dist_eq_norm] at h1
      have := humem (x - z) (sub_ne_zero.2 h2) (by linarith)
      rwa [add_sub_cancel] at this
    have hclΓ : ball (0 : ℂ) 1 \ (Γ : Set ℂ) ⊆ closedBall 0 1 \ (Γ : Set ℂ) :=
      diff_subset_diff_left ball_subset_closedBall
    have hlap := laplacian_aCoord_eq_dlambdaDensity H hH (J p) (hcomp p hp)
      (ball (0 : ℂ) 1 \ (Γ : Set ℂ)) (isOpen_ball.sdiff Γ.finite_toSet.isClosed) u
      (hs.mono hclΓ) (fun x hx => hne x (hclΓ hx)) hhol
    have hmax := sec_punct_max f z (ρ := ϱ) (R := 2 * r) (M := (G w ((D : ℂ))).1 - 3) hϱ0
      (by rw [hϱ]; linarith)
      ((hlap.1.mono hsubU).of_le (WithTop.coe_le_coe.2 (le_top : ((2 : ℕ) : ℕ∞) ≤ ⊤))) (fun x hx => by
        have h1 := hlap.2 x (hsubU hx)
        have h2 := (energyDensity_nonneg_of_isJHolomorphicOn H hH (J p) (hcomp p hp)
          (ball (0 : ℂ) 1 \ (Γ : Set ℂ)) u (fun x hx => hne x (hclΓ hx)) hhol (fun _ => 0)
          ⟨contDiff_const, monotone_const, fun _ => ⟨le_rfl, zero_le_one⟩⟩ (hsubU hx)).2
        show 0 ≤ Δ (fun z => aCoord H (u z)) x
        rw [h1]; exact h2) ?_ ?_
    · -- evaluate on a smaller circle
      set ζ : ℂ := (D : ℂ) / l with hζ
      have hDc : (D : ℂ) ≠ 0 := Complex.ofReal_ne_zero.2 hD.ne'
      have hζ0 : ζ ≠ 0 := div_ne_zero hDc hl0
      have hζn : ‖ζ‖ < ϱ := by
        rw [hζ, norm_div, Complex.norm_real, Real.norm_eq_abs, abs_of_pos hD, div_lt_iff₀ hln]
        linarith
      have h1 := hmax (z + ζ) (fun h => hζ0 (by simpa using h)) (by simpa using hζn.le)
      have h2 := (secS_abs_le H _ _).trans (hC0 ζ hζ0 (by linarith))
      have h3 : l * ζ = D := by rw [hζ, mul_div_cancel₀ _ hl0]
      rw [h3] at h2
      have h4 := (abs_le.1 h2).1
      have h5 : (G w (D : ℂ)).1 = aCoord H (u₀ (w + (D : ℂ))) := rfl
      have h6 : f (z + ζ) = aCoord H (u (z + ζ)) := rfl
      rw [h5, h6] at h1
      linarith
    · -- limit at the puncture
      have h1 : Tendsto (fun x : ℂ => l * (x - z)) (𝓝[≠] (z : ℂ)) (𝓝[≠] 0) := by
        refine tendsto_nhdsWithin_iff.2 ⟨?_, ?_⟩
        · have : Tendsto (fun x : ℂ => l * (x - z)) (𝓝 (z : ℂ)) (𝓝 (l * (z - z))) :=
            (continuous_const.mul (continuous_id.sub continuous_const)).tendsto _
          rw [sub_self, mul_zero] at this; exact this.mono_left nhdsWithin_le_nhds
        · filter_upwards [self_mem_nhdsWithin] with x hx
          exact mul_ne_zero hl0 (sub_ne_zero.2 hx)
      refine tendsto_atBot_mono' _ ?_ (tendsto_atBot_add_const_right _ 1 ((hGl w hwΓ).comp h1))
      have h2 : ∀ᶠ x in 𝓝[≠] (z : ℂ), x ∈ ball (z : ℂ) (2 * r) :=
        nhdsWithin_le_nhds (ball_mem_nhds _ (by positivity))
      filter_upwards [h2, self_mem_nhdsWithin] with x hx hxz
      rw [mem_ball, dist_eq_norm] at hx
      have h3 := (secS_abs_le H _ _).trans (hC0 (x - z) (sub_ne_zero.2 hxz) hx)
      rw [add_sub_cancel] at h3
      have h4 := (abs_le.1 h3).2
      show aCoord H (u x) ≤ aCoord H (u₀ (w + l * (x - z))) + 1
      linarith
    · -- values on the outer circle
      intro x hx
      have h1 := (secS_abs_le H _ _).trans (hring (x - z) hx).le
      rw [add_sub_cancel] at h1
      have h2 := (abs_le.1 h1).2
      have hxw : x - w = (x - z) + (z - w) := by ring
      have h3 : ‖x - w‖ ≤ ϱ + ε := by
        rw [hxw]; refine (norm_add_le _ _).trans ?_; rw [hx]; linarith
      have h4 : x - w ≠ 0 := by
        intro h
        rw [hxw] at h
        have h5 : ‖x - z‖ = ‖(z : ℂ) - w‖ := by
          rw [eq_neg_of_add_eq_zero_left h, norm_neg]
        rw [hx] at h5; rw [hϱ] at h5; linarith
      have h5 := hRl w hwΓ (D : ℂ) (x - w) (by simp [abs_of_pos hD]) h4
        ((h3.trans_lt (by rw [hϱ]; linarith)).trans_le (hR₀l w hwΓ))
      have h6 : (G w (x - w)).1 = aCoord H (u₀ x) := by
        simp only [hG, add_sub_cancel]; rfl
      rw [h6] at h5
      show aCoord H (u x) ≤ _
      linarith
  have hl1 : ‖l - 1‖ < μ := by
    have h1 := hC0 ϱ hϱc (by rw [hϱn, hϱ]; linarith)
    have h2 := hring ϱ hϱn
    have h3 : dist (G w (ϱ + (z - w))) (G w ϱ) < ν w / 3 :=
      hsep2 w hwΓ _ (by
        rw [add_sub_cancel_left]; exact hzw.trans_le (hετ.trans (hτ₀l w hwΓ)))
    have h4 : G w (ϱ + (z - w)) = symplCoord H (u₀ (z + ϱ)) := by
      simp only [hG]; congr 2; ring
    rw [h4] at h3
    have h5 := dist_triangle4 (G w (l * ϱ)) (symplCoord H (u (z + ϱ)))
      (symplCoord H (u₀ (z + ϱ))) (G w ϱ)
    rw [dist_comm] at h1
    have h6 := hν₀l w hwΓ
    have h7 := hsep1 w hwΓ (l * ϱ) (mul_ne_zero hl0 hϱc) (by rw [norm_mul, hϱn]; exact hlD)
      (by linarith)
    have h8 : l * (ϱ : ℂ) - ϱ = (l - 1) * ϱ := by ring
    rw [h8, norm_mul, hϱn] at h7
    exact lt_of_mul_lt_mul_right h7 hϱ0.le
  refine ⟨l, hl1.trans_le hμμ, fun ζ hζ hζr => ?_⟩
  have hrp : 0 ≤ ‖ζ‖ ^ (α / (2 * π)) := Real.rpow_nonneg (norm_nonneg _) _
  have hle := mul_le_mul_of_nonneg_right (hεμ.trans hμμ) hrp
  obtain ⟨h1, h2⟩ := hpl ζ hζ hζr
  refine ⟨h1.trans hle, (h2 ?_ ?_).trans hle⟩
  · have h3 := humem ζ hζ (by linarith)
    have hclΓ : ball (0 : ℂ) 1 \ (Γ : Set ℂ) ⊆ closedBall 0 1 \ (Γ : Set ℂ) :=
      diff_subset_diff_left ball_subset_closedBall
    have h4 : ContDiffAt ℝ ∞ u (z + ζ) := (hs.mono hclΓ).contDiffAt
      ((isOpen_ball.sdiff Γ.finite_toSet.isClosed).mem_nhds h3)
    have h5 : ContDiffAt ℝ ∞ (fun y => symplCoord H (u y)) (z + ζ) :=
      (secS_contDiffAt H hH (hne _ (hclΓ h3))).comp _ h4
    exact (ContDiffAt.comp (g := fun y => symplCoord H (u y)) (f := fun x => (z : ℂ) + x) ζ h5
      (contDiffAt_const.add contDiffAt_id)).differentiableAt (by simp)
  · have h3 : ‖l‖ ≤ 2 := by
      have h4 : ‖l‖ ≤ ‖l - 1‖ + ‖(1 : ℂ)‖ := by simpa using norm_add_le (l - 1) 1
      rw [norm_one] at h4
      have : μ ≤ 1 := min_le_right _ _
      linarith
    have h4 := hGat w hwΓ (l * ζ) (mul_ne_zero hl0 hζ) (by
      rw [norm_mul]
      have := mul_le_mul h3 hζr.le (norm_nonneg _) zero_le_two
      linarith)
    exact (ContDiffAt.comp (g := G w) (f := fun x => l * x) ζ h4
      (contDiffAt_const.mul contDiffAt_id)).differentiableAt (by simp)

end FiniteEnergyPlane

namespace FiniteEnergyPlane

open Metric Filter Topology Set MeasureTheory
open scoped ContDiff Real

/-- derivative bound near one puncture -/
theorem secB_end (H : V 1 → ℝ) (hH : IsStrictlyStarShapedLevel H) (u : ℂ → V 1) (w : ℂ) (D : ℝ)
    (hD : 0 < D)
    (hd : ∀ x, x ≠ 0 → ‖x‖ < D → DifferentiableAt ℝ (fun x => symplCoord H (u (w + x))) x)
    (Q : ReebOrbit H) (b : ℝ) (hb : 0 < b) (hexp : HasExpAsymptoticsEnd H u (cylEndAt w) Q (-1) b) :
    ∃ C : ℝ, ∃ ε > 0, ∀ x, x ≠ 0 → ‖x‖ < ε →
      ‖x‖ * ‖fderiv ℝ (fun x => symplCoord H (u (w + x))) x‖ ≤ C := by
  obtain ⟨d, c, ⟨⟨s₁, hA1⟩, hA2⟩, ⟨⟨s₂, hW1⟩, hW2⟩⟩ := hexp
  obtain ⟨C₁, S₁, hC₁⟩ := hA2 1
  obtain ⟨C₂, S₂, hC₂⟩ := hW2 1
  have hx := ReebOrbit.contDiff_x H hH Q
  -- the derivative of the orbit is bounded
  obtain ⟨X, hX⟩ : ∃ X, ∀ τ, ‖deriv Q.x τ‖ ≤ X := by
    have hc : Continuous (deriv Q.x) := hx.continuous_deriv (by simp)
    have hp : Function.Periodic (deriv Q.x) Q.T := fun τ => by
      have h1 : (fun τ => Q.x (τ + Q.T)) = Q.x := funext Q.periodic
      calc deriv Q.x (τ + Q.T) = deriv (fun τ => Q.x (τ + Q.T)) τ :=
            (deriv_comp_add_const _ _ _).symm
        _ = _ := by rw [h1]
    obtain ⟨X, hX⟩ := (isCompact_Icc (a := (0 : ℝ)) (b := Q.T)).exists_bound_of_continuousOn
      hc.continuousOn
    refine ⟨X, fun τ => ?_⟩
    obtain ⟨y, hy, hye⟩ := hp.exists_mem_Ico₀ Q.T_pos τ
    rw [hye]; exact hX y ⟨hy.1, hy.2.le⟩
  set A : ℝ × ℝ → ℝ := fun p => endA H u (cylEndAt w) p - -1 * Q.T * p.1 - d with hAdef
  set W : ℝ × ℝ → V 1 := fun p => endW H u (cylEndAt w) p - Q.x (-1 * Q.T * p.2 + c) with hWdef
  set M : ℝ := |C₁| + Q.T + (|C₂| + X * Q.T) with hM
  set S : ℝ := max (max (s₁ + 1) (s₂ + 1)) (max (max S₁ S₂) 0) with hS
  have hX0 : 0 ≤ X := (norm_nonneg _).trans (hX 0)
  have hT := Q.T_pos
  have hmain : ∀ q : ℝ × ℝ, S ≤ q.1 →
      ‖fderiv ℝ ((fun x => symplCoord H (u (w + x))) ∘ secE) q‖ ≤ M := by
    intro q hq
    have hq1 : s₁ < q.1 := by
      have := ((le_max_left _ _).trans (le_max_left _ _)).trans hq; linarith
    have hq2 : s₂ < q.1 := by
      have := ((le_max_right _ _).trans (le_max_left _ _)).trans hq; linarith
    have hq3 : S₁ ≤ q.1 :=
      (((le_max_left _ _).trans (le_max_left _ _)).trans (le_max_right _ _)).trans hq
    have hq4 : S₂ ≤ q.1 :=
      (((le_max_right _ _).trans (le_max_left _ _)).trans (le_max_right _ _)).trans hq
    have hq5 : 0 ≤ q.1 := ((le_max_right _ _).trans (le_max_right _ _)).trans hq
    have hexp1 : Real.exp (-(b * q.1)) ≤ 1 := Real.exp_le_one_iff.2 (by
      have := mul_nonneg hb.le hq5; linarith)
    have hAd : DifferentiableAt ℝ A q := ((hA1.contDiffAt
      ((isOpen_Ioi.prod isOpen_univ).mem_nhds ⟨hq1, mem_univ _⟩))).differentiableAt (by simp)
    have hWd : DifferentiableAt ℝ W q := ((hW1.contDiffAt
      ((isOpen_Ioi.prod isOpen_univ).mem_nhds ⟨hq2, mem_univ _⟩))).differentiableAt (by simp)
    have hAb : ‖fderiv ℝ A q‖ ≤ |C₁| := by
      have h1 := hC₁ q.1 hq3 q.2
      rw [norm_iteratedFDeriv_one] at h1
      refine h1.trans ((mul_le_mul_of_nonneg_right (le_abs_self _) (Real.exp_pos _).le).trans ?_)
      exact mul_le_of_le_one_right (abs_nonneg _) hexp1
    have hWb : ‖fderiv ℝ W q‖ ≤ |C₂| := by
      have h1 := hC₂ q.1 hq4 q.2
      rw [norm_iteratedFDeriv_one] at h1
      refine h1.trans ((mul_le_mul_of_nonneg_right (le_abs_self _) (Real.exp_pos _).le).trans ?_)
      exact mul_le_of_le_one_right (abs_nonneg _) hexp1
    have e1 : ((fun x => symplCoord H (u (w + x))) ∘ secE) = fun p : ℝ × ℝ =>
        ((A p + -1 * Q.T * p.1 + d, W p + Q.x (-1 * Q.T * p.2 + c)) : ℝ × V 1) := by
      funext p
      simp only [Function.comp_apply, hAdef, hWdef, endA, endW, sec_cyl_eq, symplCoord]
      refine Prod.ext ?_ ?_ <;> simp only <;> abel
    have d1 : HasFDerivAt (fun p : ℝ × ℝ => A p + -1 * Q.T * p.1 + d)
        (fderiv ℝ A q + (-1 * Q.T) • ContinuousLinearMap.fst ℝ ℝ ℝ) q :=
      (hAd.hasFDerivAt.add (hasFDerivAt_fst.const_mul _)).add_const _
    have d2 : HasFDerivAt (fun p : ℝ × ℝ => Q.x (-1 * Q.T * p.2 + c))
        (((-1 * Q.T) • ContinuousLinearMap.snd ℝ ℝ ℝ).smulRight
          (deriv Q.x (-1 * Q.T * q.2 + c))) q := by
      have h1 : HasDerivAt Q.x (deriv Q.x (-1 * Q.T * q.2 + c)) (-1 * Q.T * q.2 + c) :=
        ((hx.differentiable (by simp)) _).hasDerivAt
      have h2 : HasFDerivAt (fun p : ℝ × ℝ => -1 * Q.T * p.2 + c)
          ((-1 * Q.T) • ContinuousLinearMap.snd ℝ ℝ ℝ) q :=
        (hasFDerivAt_snd.const_mul _).add_const _
      have h3 := (h1.hasFDerivAt.comp q (f := fun p : ℝ × ℝ => -1 * Q.T * p.2 + c) h2)
      refine h3.congr_fderiv (ContinuousLinearMap.ext fun v => ?_)
      simp [smul_smul]
    have d3 := d1.prodMk (hWd.hasFDerivAt.add d2)
    rw [e1]
    have d4 : fderiv ℝ (fun p : ℝ × ℝ =>
        ((A p + -1 * Q.T * p.1 + d, W p + Q.x (-1 * Q.T * p.2 + c)) : ℝ × V 1)) q = _ := d3.fderiv
    rw [d4]
    have hM0 : 0 ≤ M := by rw [hM]; positivity
    refine ContinuousLinearMap.opNorm_le_bound _ hM0 fun v => ?_
    have hv1 := norm_fst_le v
    have hv2 := norm_snd_le v
    rw [ContinuousLinearMap.prod_apply, Prod.norm_def]
    have n1 := (ContinuousLinearMap.le_opNorm (fderiv ℝ A q) v).trans
      (mul_le_mul_of_nonneg_right hAb (norm_nonneg v))
    have n2 := (ContinuousLinearMap.le_opNorm (fderiv ℝ W q) v).trans
      (mul_le_mul_of_nonneg_right hWb (norm_nonneg v))
    have hvn := norm_nonneg v
    refine max_le ?_ ?_
    · simp only [ContinuousLinearMap.add_apply, ContinuousLinearMap.smul_apply,
        ContinuousLinearMap.coe_fst', smul_eq_mul]
      refine (norm_add_le _ _).trans ?_
      have n3 : ‖-1 * Q.T * v.1‖ ≤ Q.T * ‖v‖ := by
        rw [norm_mul, norm_mul, norm_neg, norm_one, one_mul, Real.norm_eq_abs Q.T, abs_of_pos hT]
        exact mul_le_mul_of_nonneg_left hv1 hT.le
      have : 0 ≤ (|C₂| + X * Q.T) * ‖v‖ := by positivity
      rw [hM]; linarith
    · simp only [ContinuousLinearMap.add_apply, ContinuousLinearMap.smulRight_apply,
        ContinuousLinearMap.smul_apply, ContinuousLinearMap.coe_snd', smul_eq_mul]
      refine (norm_add_le _ _).trans ?_
      have n3 : ‖(-1 * Q.T * v.2) • deriv Q.x (-1 * Q.T * q.2 + c)‖ ≤ Q.T * ‖v‖ * X := by
        rw [norm_smul, norm_mul, norm_mul, norm_neg, norm_one, one_mul, Real.norm_eq_abs Q.T,
          abs_of_pos hT]
        exact mul_le_mul (mul_le_mul_of_nonneg_left hv2 hT.le) (hX _) (norm_nonneg _)
          (by positivity)
      have : 0 ≤ (|C₁| + Q.T) * ‖v‖ := by positivity
      rw [hM]; linarith
  refine ⟨M, min D (Real.exp (-(2 * π * S))), lt_min hD (Real.exp_pos _), fun x hx0 hxε => ?_⟩
  obtain ⟨q, rfl⟩ := secE_surj hx0
  have hqS : S ≤ q.1 := by
    have h1 := hxε.trans_le (min_le_right _ _)
    rw [secE_norm, Real.exp_lt_exp] at h1
    have h2 : S * (2 * π) < q.1 * (2 * π) := by linarith
    exact (lt_of_mul_lt_mul_right h2 (by positivity)).le
  have h1 := sec_fderiv_transfer (fun x => symplCoord H (u (w + x))) (fun _ => 0) q
    (hd _ (secE_ne q) (hxε.trans_le (min_le_left _ _))) (differentiableAt_const _) M (by
      have h2 : fderiv ℝ ((fun _ : ℂ => (0 : ℝ × V 1)) ∘ secE) q = 0 := by
        have : ((fun _ : ℂ => (0 : ℝ × V 1)) ∘ secE) = fun _ => 0 := rfl
        rw [this]; simp
      rw [h2, sub_zero]; exact hmain q hqS)
  simpa using h1

/-- weighted derivative bound for the symplectization coordinates of a punctured disk -/
theorem exists_weight_mul_norm_fderiv_symplCoord_le_aux (H : V 1 → ℝ)
    (hH : IsStrictlyStarShapedLevel H) (J : V 1 → V 1 →L[ℝ] V 1) (hJ : IsCompatibleXiStructure H J)
    (e : ℂ → V 1) (z₀ : ℂ) (A : Set ℂ) (Γ₀ : Finset ℂ) (u₀ : ℂ → V 1)
    (hu₀ : IsDiskCurve H J e z₀ A Γ₀ u₀)
    (hend₀ : ∀ z ∈ Γ₀, ∃ Q : ReebOrbit H, IsNondegenerateEnd H u₀ (cylEndAt z) Q (-1)) :
    ∃ B : ℝ, ∀ z ∈ ball (0 : ℂ) 1 \ (Γ₀ : Set ℂ),
      cylWeight Γ₀ z * ‖fderiv ℝ (fun y => symplCoord H (u₀ y)) z‖ ≤ B := by
  classical
  obtain ⟨hΓ₀, hs₀, hne₀, hhol, hen, -⟩ := hu₀
  obtain ⟨D, hD, hD4, hball, hsep⟩ := secS_geom Γ₀ hΓ₀
  have hmem : ∀ w ∈ Γ₀, ∀ x, x ≠ 0 → ‖x‖ ≤ 4 * D → w + x ∈ ball (0 : ℂ) 1 \ (Γ₀ : Set ℂ) := by
    intro w hw x hx hxD
    refine ⟨mem_ball_zero_iff.2 (hball w hw _ (by simpa using hxD)), fun h => ?_⟩
    have h1 : w ≠ w + x := fun h1 => hx (by simpa using h1.symm)
    have h2 := hsep w hw _ h h1
    rw [dist_eq_norm] at h2
    have h3 : ‖w - (w + x)‖ = ‖x‖ := by rw [← norm_neg]; congr 1; ring
    rw [h3] at h2; linarith
  have hO : IsOpen (ball (0 : ℂ) 1 \ (Γ₀ : Set ℂ)) := isOpen_ball.sdiff Γ₀.finite_toSet.isClosed
  have hcl : ball (0 : ℂ) 1 \ (Γ₀ : Set ℂ) ⊆ closedBall 0 1 \ (Γ₀ : Set ℂ) :=
    diff_subset_diff_left ball_subset_closedBall
  have hSu₀ : ∀ x ∈ ball (0 : ℂ) 1 \ (Γ₀ : Set ℂ),
      ContDiffAt ℝ ∞ (fun y => symplCoord H (u₀ y)) x := fun x hx =>
    (secS_contDiffAt H hH (hne₀ x (hcl hx))).comp x ((hs₀.mono hcl).contDiffAt (hO.mem_nhds hx))
  -- near the punctures
  have hnear : ∀ w ∈ Γ₀, ∃ C : ℝ, ∃ ε > 0, ∀ z, 0 < ‖z - w‖ → ‖z - w‖ < ε →
      cylWeight Γ₀ z * ‖fderiv ℝ (fun y => symplCoord H (u₀ y)) z‖ ≤ C := by
    intro w hw
    obtain ⟨Q, hQ⟩ := hend₀ w hw
    have hsubw : ball w (4 * D) \ {w} ⊆ ball (0 : ℂ) 1 \ (Γ₀ : Set ℂ) := by
      rintro x ⟨h1, h2⟩
      rw [mem_ball, dist_eq_norm] at h1
      have := hmem w hw (x - w) (sub_ne_zero.2 h2) h1.le
      rwa [add_sub_cancel] at this
    obtain ⟨b, hb, hexp⟩ := exists_hasExpAsymptoticsEnd_cylEndAt_of_isNondegenerateEnd H hH J hJ u₀
      w (4 * D) (by positivity) ⟨(hs₀.mono hcl).mono hsubw, fun z hz => hne₀ z (hcl (hsubw hz)),
        fun z hz => hhol z (hsubw hz), lt_of_le_of_lt (iSup₂_mono fun φ _ =>
          lintegral_mono_set hsubw) hen⟩ Q (-1) (Or.inr rfl) hQ
    obtain ⟨C, ε, hε, hC⟩ := secB_end H hH u₀ w (4 * D) (by positivity) (fun x hx hxD => by
      exact (ContDiffAt.comp (g := fun y => symplCoord H (u₀ y)) (f := fun x => w + x) x
        (hSu₀ _ (hmem w hw x hx hxD.le)) (contDiffAt_const.add contDiffAt_id)).differentiableAt
          (by simp)) Q b hb hexp
    obtain ⟨ε', hε', K, hK, hw'⟩ := cylWeight_bounds_near_puncture Γ₀ w hw
    refine ⟨K * C, min ε ε', lt_min hε hε', fun z hz1 hz2 => ?_⟩
    have h1 := hC (z - w) (norm_pos_iff.1 hz1) (hz2.trans_le (min_le_left _ _))
    rw [fderiv_comp_add_left (f := fun y => symplCoord H (u₀ y)) (a := w), add_sub_cancel] at h1
    have h2 := (hw' z hz1 (hz2.trans_le (min_le_right _ _))).2.2.1
    calc _ ≤ K * ‖z - w‖ * ‖fderiv ℝ (fun y => symplCoord H (u₀ y)) z‖ :=
          mul_le_mul_of_nonneg_right h2 (norm_nonneg _)
      _ = K * (‖z - w‖ * ‖fderiv ℝ (fun y => symplCoord H (u₀ y)) z‖) := by ring
      _ ≤ K * C := mul_le_mul_of_nonneg_left h1 hK.le
  choose! C ε hε hC using hnear
  obtain ⟨ε₀, hε₀, hε₀l⟩ := secS_pos Γ₀ ε hε
  -- the compact part
  set S : Set ℂ := closedBall (0 : ℂ) 1 \ (Γ₀ : Set ℂ) with hS
  have hSu : ContDiffOn ℝ ∞ (fun y => symplCoord H (u₀ y)) S := fun x hx =>
    (secS_contDiffAt H hH (hne₀ x hx)).comp_contDiffWithinAt x (hs₀ x hx)
  have huniq : UniqueDiffOn ℝ S := by
    have h1 : UniqueDiffOn ℝ (closedBall (0 : ℂ) 1) :=
      uniqueDiffOn_convex (convex_closedBall (0 : ℂ) 1) (by
        rw [interior_closedBall _ one_ne_zero]; exact ⟨0, mem_ball_self one_pos⟩)
    have h2 := h1.inter (Γ₀.finite_toSet.isClosed.isOpen_compl (X := ℂ))
    exact h2
  have hcont : ContinuousOn (fderivWithin ℝ (fun y => symplCoord H (u₀ y)) S) S :=
    hSu.continuousOn_fderivWithin huniq (by simp)
  set K : Set ℂ := closedBall (0 : ℂ) 1 ∩ ⋂ w ∈ Γ₀, {z | ε₀ ≤ ‖z - w‖} with hK
  have hKc : IsCompact K := (isCompact_closedBall _ _).inter_right
    (isClosed_biInter fun w _ => isClosed_le continuous_const (by fun_prop))
  have hKs : K ⊆ S := by
    rintro z ⟨hz, hz2⟩
    refine ⟨hz, fun hzΓ => ?_⟩
    have := mem_iInter₂.1 hz2 z hzΓ
    simp only [mem_setOf_eq, sub_self, norm_zero] at this
    linarith
  have hwc : Continuous (cylWeight Γ₀) := by
    unfold cylWeight
    exact continuous_finset_prod _ fun _ _ => (continuous_id.sub continuous_const).norm
  obtain ⟨M, hM⟩ := hKc.exists_bound_of_continuousOn
    (hwc.continuousOn.smul (hcont.mono hKs))
  refine ⟨|M| + ∑ w ∈ Γ₀, |C w|, fun z hz => ?_⟩
  have hsum : 0 ≤ ∑ w ∈ Γ₀, |C w| := Finset.sum_nonneg fun _ _ => abs_nonneg _
  by_cases hn : ∃ w ∈ Γ₀, ‖z - w‖ < ε₀
  · obtain ⟨w, hw, hzw⟩ := hn
    have hpos : 0 < ‖z - w‖ := by
      rw [norm_pos_iff, sub_ne_zero]; rintro rfl; exact hz.2 hw
    have h1 := hC w hw z hpos (hzw.trans_le (hε₀l w hw))
    have h2 := Finset.single_le_sum (f := fun w => |C w|) (fun _ _ => abs_nonneg _) hw
    have h3 := le_abs_self (C w)
    have h4 := abs_nonneg M
    linarith
  · push_neg at hn
    have hzK : z ∈ K := ⟨ball_subset_closedBall hz.1, mem_iInter₂.2 hn⟩
    have h1 := hM z hzK
    have h2 : fderivWithin ℝ (fun y => symplCoord H (u₀ y)) S z =
        fderiv ℝ (fun y => symplCoord H (u₀ y)) z :=
      fderivWithin_of_mem_nhds (mem_of_superset (hO.mem_nhds hz) hcl)
    have h0 : 0 ≤ cylWeight Γ₀ z := Finset.prod_nonneg fun _ _ => norm_nonneg _
    have h3 : ‖cylWeight Γ₀ z • fderivWithin ℝ (fun y => symplCoord H (u₀ y)) S z‖ ≤ M := h1
    rw [h2, norm_smul, Real.norm_eq_abs, abs_of_nonneg h0] at h3
    linarith [le_abs_self M]

end FiniteEnergyPlane

open FiniteEnergyPlane

open Metric Filter Topology Set
open scoped ContDiff Real

theorem solution (H : V 1 → ℝ)
    (hH : IsStrictlyStarShapedLevel H) (J : V 1 → V 1 →L[ℝ] V 1) (hJ : IsCompatibleXiStructure H J)
    (e : ℂ → V 1) (z₀ : ℂ) (A : Set ℂ) (Γ₀ : Finset ℂ) (u₀ : ℂ → V 1)
    (hu₀ : IsDiskCurve H J e z₀ A Γ₀ u₀)
    (hend₀ : ∀ z ∈ Γ₀, ∃ Q : ReebOrbit H, IsNondegenerateEnd H u₀ (cylEndAt z) Q (-1)) :
    ∃ B : ℝ, ∀ z ∈ ball (0 : ℂ) 1 \ (Γ₀ : Set ℂ),
      cylWeight Γ₀ z * ‖fderiv ℝ (fun y => symplCoord H (u₀ y)) z‖ ≤ B :=
  exists_weight_mul_norm_fderiv_symplCoord_le_aux H hH J hJ e z₀ A Γ₀ u₀ hu₀ hend₀
