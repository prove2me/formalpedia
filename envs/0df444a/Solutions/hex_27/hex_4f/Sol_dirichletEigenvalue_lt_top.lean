-- Prove2me | solution 1 for dirichletEigenvalue_lt_top
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-11-29T20:20:43.869502+00:00
-- url     : https://prove2.me/submissions/8d89f948-fa00-4efa-9d1d-1a70f6970303

module
public import Mathlib
public import Definitions.hex_c6.hex_9a.Def_RequestProject_MainBase
public import Theorems.hex_7b.hex_c6.Thm_l2NormSq_pos_of_ne_zero
public import Theorems.hex_91.hex_3d.Thm_enorm_sum_sq_of_pairwise

set_option autoImplicit true
@[expose] public section
public section
noncomputable section
open MeasureTheory Set Metric Filter Topology Complex
theorem _root_.solution {Ω : Set ℂ} (hΩ : IsOpen Ω) (hne : Ω.Nonempty) (j : ℕ) :
    dirichletEigenvalue Ω j < ⊤ := by
  classical
  obtain ⟨z0, hz0⟩ := hne
  obtain ⟨R, hR, hball⟩ := Metric.isOpen_iff.1 hΩ z0 hz0
  set ρ : ℝ := R / (3 * j + 2) with hρ
  have hρ0 : 0 < ρ := by positivity
  have hρR : 3 * ρ * j + ρ < R := by
    have : ρ * (3 * j + 2) = R := by rw [hρ]; field_simp
    nlinarith
  let φ : ContDiffBump (0 : ℂ) := ⟨ρ / 2, ρ, by positivity, by linarith⟩
  set f : ℂ → ℝ := ⇑φ with hf
  have hfs : ContDiff ℝ (⊤ : ℕ∞) f := φ.contDiff
  have hfsupp : ∀ x, f x ≠ 0 → x ∈ ball (0 : ℂ) ρ := fun x hx => by
    have : x ∈ Function.support f := hx
    rwa [hf, φ.support_eq] at this
  have hftsupp : tsupport f = closedBall (0 : ℂ) ρ := φ.tsupport_eq
  have hf0 : f 0 = 1 := φ.one_of_mem_closedBall (by simp; positivity)
  have hfc : HasCompactSupport f := φ.hasCompactSupport
  set c : Fin j → ℂ := fun i => z0 + ((3 * ρ * (i : ℕ) : ℝ) : ℂ) with hc
  have hcdist : ∀ i k : Fin j, i ≠ k → 3 * ρ ≤ ‖c i - c k‖ := by
    intro i k hik
    have : c i - c k = (((3 * ρ * ((i : ℕ) - (k : ℕ) : ℝ)) : ℝ) : ℂ) := by
      simp only [hc]; push_cast; ring
    rw [this, Complex.norm_real, Real.norm_eq_abs, abs_mul, abs_of_pos (by positivity)]
    have hne' : ((i : ℕ) : ℝ) ≠ (k : ℕ) := by
      exact_mod_cast fun h => hik (Fin.ext h)
    have : (1 : ℝ) ≤ |((i : ℕ) : ℝ) - (k : ℕ)| := by
      rcases lt_or_gt_of_ne hne' with h | h
      · have : ((i : ℕ) : ℝ) + 1 ≤ (k : ℕ) := by exact_mod_cast (show (i : ℕ) + 1 ≤ k by exact_mod_cast h)
        rw [abs_of_neg (by linarith)]; linarith
      · have : ((k : ℕ) : ℝ) + 1 ≤ (i : ℕ) := by exact_mod_cast (show (k : ℕ) + 1 ≤ i by exact_mod_cast h)
        rw [abs_of_pos (by linarith)]; linarith
    nlinarith
  -- two closed balls of radius `ρ` around distinct centres are disjoint
  have hdisj : ∀ i k : Fin j, ∀ z : ℂ, ‖z - c i‖ ≤ ρ → ‖z - c k‖ ≤ ρ → i = k := by
    intro i k z hi hk
    by_contra hik
    have h1 := hcdist i k hik
    have : ‖c i - c k‖ ≤ ‖z - c k‖ + ‖z - c i‖ := by
      calc ‖c i - c k‖ = ‖(z - c k) - (z - c i)‖ := by congr 1; ring
        _ ≤ _ := norm_sub_le _ _
    linarith
  have hcball : ∀ i : Fin j, closedBall (c i) ρ ⊆ Ω := by
    intro i z hz
    apply hball
    rw [mem_ball, dist_eq_norm]
    rw [mem_closedBall, dist_eq_norm] at hz
    have hci : ‖c i - z0‖ ≤ 3 * ρ * j := by
      simp only [hc, add_sub_cancel_left, Complex.norm_real, Real.norm_eq_abs]
      rw [abs_of_nonneg (by positivity)]
      have : ((i : ℕ) : ℝ) ≤ j := by exact_mod_cast i.2.le
      nlinarith
    calc ‖z - z0‖ = ‖(z - c i) + (c i - z0)‖ := by congr 1; ring
      _ ≤ ‖z - c i‖ + ‖c i - z0‖ := norm_add_le _ _
      _ < R := by linarith
  -- the translated bumps and the linear map `a ↦ ∑ aᵢ uᵢ`
  set u : Fin j → ℂ → ℝ := fun i z => f (z - c i) with hu
  let T : (Fin j → ℝ) →ₗ[ℝ] (ℂ → ℝ) :=
    { toFun := fun a => ∑ i, a i • u i
      map_add' := fun a b => by simp [add_smul, Finset.sum_add_distrib]
      map_smul' := fun r a => by simp [Finset.smul_sum, smul_smul] }
  have hTapp : ∀ a z, T a z = ∑ i, a i * f (z - c i) := fun a z => by
    simp [T, hu, Finset.sum_apply]
  have hutest : ∀ i, u i ∈ testFunctions Ω := by
    intro i
    refine ⟨hfs.comp (contDiff_id.sub contDiff_const), ?_, ?_⟩
    · exact hfc.comp_homeomorph (Homeomorph.subRight (c i))
    · refine (closure_minimal ?_ isClosed_closedBall).trans (hcball i)
      intro z hz
      have := hfsupp _ hz
      rw [mem_ball_zero_iff] at this
      rw [mem_closedBall, dist_eq_norm]; exact this.le
  have hVle : LinearMap.range T ≤ testFunctions Ω := by
    rintro _ ⟨a, rfl⟩
    show ∑ i, a i • u i ∈ _
    exact Submodule.sum_mem _ fun i _ => Submodule.smul_mem _ _ (hutest i)
  have hTinj : Function.Injective T := by
    rw [← LinearMap.ker_eq_bot, LinearMap.ker_eq_bot']
    intro a ha
    funext k
    have := congrFun ha (c k)
    rw [hTapp, Finset.sum_eq_single k] at this
    · simpa [hf0] using this
    · intro i _ hik
      have : f (c k - c i) = 0 := by
        by_contra h
        have h1 := hfsupp _ h
        rw [mem_ball_zero_iff] at h1
        exact hik (hdisj i k (c k) h1.le (by simp; positivity))
      simp [this]
    · simp
  have hdim : Module.finrank ℝ (LinearMap.range T) = j := by
    rw [LinearMap.finrank_range_of_inj hTinj]; simp
  -- energy and mass of the bump
  set E := dirichletEnergy f with hE
  set N := l2NormSq f with hN
  have hfdc : Continuous (fderiv ℝ f) := hfs.continuous_fderiv (by simp)
  have hEfin : E ≠ ⊤ := by
    have h2 : MemLp (fderiv ℝ f) 2 volume :=
      hfdc.memLp_of_hasCompactSupport (HasCompactSupport.fderiv (𝕜 := ℝ) hfc)
    have := h2.eLpNorm_lt_top
    rw [eLpNorm_lt_top_iff_lintegral_rpow_enorm_lt_top (by norm_num) (by norm_num)] at this
    simpa [hE, dirichletEnergy] using this.ne
  have hN0 : N ≠ 0 := (l2NormSq_pos_of_ne_zero hfs.continuous (fun h => by
    have := congrFun h 0; rw [hf0] at this; simp at this)).ne'
  -- the Rayleigh quotient is constant on `range T \ {0}`
  have hray : ∀ a : Fin j → ℝ, T a ≠ 0 → rayleigh (T a) = E / N := by
    intro a ha
    set S : ENNReal := ∑ i, ‖a i‖ₑ ^ 2 with hS
    have hl2 : l2NormSq (T a) = S * N := by
      calc l2NormSq (T a) = ∫⁻ z, ∑ i, ‖a i‖ₑ ^ 2 * ‖f (z - c i)‖ₑ ^ 2 := by
            refine lintegral_congr fun z => ?_
            rw [hTapp, enorm_sum_sq_of_pairwise]
            · simp only [enorm_mul, mul_pow]
            · intro i _ k _ hi hk
              exact hdisj i k z (mem_ball_zero_iff.1 (hfsupp _ (right_ne_zero_of_mul hi))).le
                (mem_ball_zero_iff.1 (hfsupp _ (right_ne_zero_of_mul hk))).le
        _ = ∑ i, ‖a i‖ₑ ^ 2 * N := by
            rw [lintegral_finset_sum]
            · refine Finset.sum_congr rfl fun i _ => ?_
              rw [lintegral_const_mul, lintegral_sub_right_eq_self (fun z => ‖f z‖ₑ ^ 2) (c i)]
              · rfl
              · exact ((hfs.continuous.comp (continuous_sub_right (c i))).measurable.enorm.pow_const 2)
            · intro i _
              exact ((hfs.continuous.comp (continuous_sub_right (c i))).measurable.enorm.pow_const 2).const_mul _
        _ = S * N := by rw [hS, Finset.sum_mul]
    have hfd : ∀ z, fderiv ℝ (T a) z = ∑ i, a i • fderiv ℝ f (z - c i) := by
      intro z
      have hTfun : (T a : ℂ → ℝ) = fun z => ∑ i, a i * f (z - c i) := funext (hTapp a)
      rw [hTfun]
      refine HasFDerivAt.fderiv ?_
      refine HasFDerivAt.fun_sum fun i _ => ?_
      have h1 : HasFDerivAt (fun z => f (z - c i)) (fderiv ℝ f (z - c i)) z := by
        have h := ((hfs.differentiable (by simp)) (z - c i)).hasFDerivAt.comp z
          ((hasFDerivAt_id z).sub_const (c i))
        refine (fun {f₁ f₂ d₁ d₂ x} (ef : f₁ = f₂) (ed : d₁ = d₂) (h : HasFDerivAt f₂ d₂ x) =>
          (by subst ef; subst ed; exact h : HasFDerivAt f₁ d₁ x)) ?_ ?_ h
        · funext x
          rfl
        · simp
      exact h1.const_mul (a i)
    have hen : dirichletEnergy (T a) = S * E := by
      calc dirichletEnergy (T a) = ∫⁻ z, ∑ i, ‖a i‖ₑ ^ 2 * ‖fderiv ℝ f (z - c i)‖ₑ ^ 2 := by
            refine lintegral_congr fun z => ?_
            rw [hfd, enorm_sum_sq_of_pairwise]
            · simp only [enorm_smul, mul_pow]
            · intro i _ k _ hi hk
              have hi' := support_fderiv_subset ℝ (right_ne_zero_of_smul hi)
              have hk' := support_fderiv_subset ℝ (right_ne_zero_of_smul hk)
              rw [hftsupp, mem_closedBall, dist_zero_right] at hi' hk'
              exact hdisj i k z hi' hk'
        _ = ∑ i, ‖a i‖ₑ ^ 2 * E := by
            rw [lintegral_finset_sum]
            · refine Finset.sum_congr rfl fun i _ => ?_
              rw [lintegral_const_mul,
                lintegral_sub_right_eq_self (fun z => ‖fderiv ℝ f z‖ₑ ^ 2) (c i)]
              · rfl
              · exact ((hfdc.comp (continuous_sub_right (c i))).measurable.enorm.pow_const 2)
            · intro i _
              exact ((hfdc.comp (continuous_sub_right (c i))).measurable.enorm.pow_const 2).const_mul _
        _ = S * E := by rw [hS, Finset.sum_mul]
    have hS0 : S ≠ 0 := by
      intro h0
      apply ha
      have : ∀ i, a i = 0 := fun i => by
        have := (Finset.sum_eq_zero_iff.1 h0) i (Finset.mem_univ i)
        simpa using this
      funext z; rw [hTapp]; simp [this]
    have hStop : S ≠ ⊤ := by
      rw [hS]; exact ENNReal.sum_ne_top.2 fun i _ => by simp
    rw [rayleigh, hl2, hen, ENNReal.mul_div_mul_left _ _ hS0 hStop]
  calc dirichletEigenvalue Ω j
      ≤ ⨆ (v : ℂ → ℝ) (_ : v ∈ LinearMap.range T) (_ : v ≠ 0), rayleigh v :=
        iInf_le_of_le (LinearMap.range T) (iInf_le_of_le hVle (iInf_le _ hdim))
    _ ≤ E / N := by
        refine iSup_le fun v => iSup_le fun hv => iSup_le fun hv0 => ?_
        obtain ⟨a, rfl⟩ := hv
        exact (hray a hv0).le
    _ < ⊤ := ENNReal.div_lt_top hEfin hN0
