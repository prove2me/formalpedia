-- Prove2me | solution 1 for dirichlet_eigenfunctions_boundary_proof
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-11-29T21:27:47.365134+00:00
-- url     : https://prove2.me/submissions/b15f69c4-0eb2-4bd1-9775-866ac6b3a71e

module
public import Definitions.hex_fc.hex_8b.Def_RequestProject_MainMiddle
public import Definitions.hex_ba.hex_0c.Def_RequestProject_MainSpectral
public import Theorems.hex_58.hex_02.Thm_laplacian_ofReal_comp
public import Theorems.hex_00.hex_1e.Thm_exists_weak_dirichlet_eigenfunctions
public import Theorems.hex_5e.hex_d0.Thm_weak_dirichlet_regularity
public import Theorems.hex_31.hex_37.Thm_eq_zero_of_zero_cauchy_data
public import Theorems.hex_37.hex_59.Thm_laplacian_sum_mul
public import Theorems.hex_80.hex_2d.Thm_exists_angle_of_mem_sphere
public import Theorems.hex_73.hex_b0.Thm_clm_eq_zero_of_apply_eq_zero
public import Theorems.hex_b7.hex_8d.Thm_fderiv_dAng_eq_zero
public import Theorems.hex_a4.hex_db.Thm_DiskNice_add
public import Theorems.hex_6c.hex_d6.Thm_DiskNice_contDiffAt
public import Theorems.hex_ee.hex_b7.Thm_IsBesselSol_mono
public import Theorems.hex_36.hex_1a.Thm_IsHelmholtzOn_hasFDerivAt
public import Theorems.hex_b6.hex_aa.Thm_IsHelmholtzOn_mono
public import Theorems.hex_ff.hex_7a.Thm_deriv_ne_zero_of_injOn
public import Theorems.hex_bc.hex_db.Thm_isOpen_image_of_injOn


set_option autoImplicit true
@[expose] public section
public section
noncomputable section
open scoped InnerProductSpace ComplexConjugate
open MeasureTheory Set Real Metric Complex Filter Topology
theorem _root_.solution (F : ℂ → ℂ) (U : Set ℂ) (hU : IsOpen U)
    (hDU : closedBall (0 : ℂ) 1 ⊆ U) (hF : DifferentiableOn ℂ F U) (hinj : InjOn F U)
    {k : ℝ} (hk : 0 < k) {rs : ℝ} (hrs : rs ∈ Ioc (0 : ℝ) 1) (J : Finset ℕ)
    (hJ : ∀ j ∈ J, 1 ≤ j ∧ dirichletEigenvalue (F '' ball 0 rs) j = ENNReal.ofReal (k ^ 2)) :
    ∃ (V : Set ℂ) (φ : Fin J.card → ℂ → ℂ), IsOpen V ∧ F '' sphere 0 rs ⊆ V ∧
      (∀ i, ContDiffOn ℝ 1 (φ i) V) ∧
      (∀ i, IsHelmholtzOn k (φ i) (F '' ball 0 rs)) ∧
      (∀ i, ∀ z ∈ F '' sphere 0 rs, φ i z = 0) ∧
      ∀ c : Fin J.card → ℂ, c ≠ 0 → ∃ θ ∈ Icc (0 : ℝ) (2 * π),
        fderiv ℝ (fun z => ∑ i, c i * φ i z) (F (rs * exp (θ * I))) (-I * dAng F rs θ) ≠ 0 := by
  obtain ⟨u, huL, huW, huind⟩ :=
    exists_weak_dirichlet_eigenfunctions F U hU hDU hF hinj hk hrs J hJ
  have hDU' : closedBall (0 : ℂ) rs ⊆ U := (closedBall_subset_closedBall hrs.2).trans hDU
  choose V φ hVo hVsub hφ1 hφ2 hφH hφ0 hφae using fun i =>
    weak_dirichlet_regularity F U hU hrs.1 hDU' hF hinj (u i) (huL i) (huW i)
  have hball1 : ball (0 : ℂ) 1 ⊆ U := ball_subset_closedBall.trans hDU
  have hΩ : IsOpen (F '' ball 0 rs) :=
    isOpen_image_of_injOn isOpen_ball (convex_ball _ _).isPreconnected
      (hF.mono hball1) (hinj.mono hball1) (ball_subset_ball hrs.2) isOpen_ball
  set V' := ⋂ i, V i with hV'
  have hV'o : IsOpen V' := isOpen_iInter_of_finite hVo
  have hV'sub : F '' closedBall 0 rs ⊆ V' := subset_iInter hVsub
  have hsph : F '' sphere 0 rs ⊆ F '' closedBall 0 rs := image_mono sphere_subset_closedBall
  have hφ1' : ∀ i, ContDiffOn ℝ 1 (φ i) V' := fun i => (hφ1 i).mono (iInter_subset _ i)
  refine ⟨V', fun i z => (φ i z : ℂ), hV'o, hsph.trans hV'sub,
    fun i => Complex.ofRealCLM.contDiff.comp_contDiffOn (hφ1' i), fun i => ?_,
    fun i z hz => by simp [hφ0 i z hz], ?_⟩
  · refine ⟨Complex.ofRealCLM.contDiff.comp_contDiffOn (hφ2 i), fun z hz => ?_⟩
    have hca : ContDiffAt ℝ 2 (φ i) z := (hφ2 i).contDiffAt (hΩ.mem_nhds hz)
    rw [laplacian_ofReal_comp hca]
    have h' : ((Laplacian.laplacian (φ i) z + k ^ 2 * φ i z : ℝ) : ℂ) = 0 := by
      rw [hφH i z hz]; simp
    push_cast at h'
    simpa using h'
  · intro c hc
    by_contra hall
    push_neg at hall
    -- real and imaginary parts
    set ψa : ℂ → ℝ := fun z => ∑ i, (c i).re * φ i z with hψa
    set ψb : ℂ → ℝ := fun z => ∑ i, (c i).im * φ i z with hψb
    have hsplit : (fun z => ∑ i, c i * (φ i z : ℂ)) =
        fun z => (ψa z : ℂ) + (ψb z : ℂ) * I := by
      funext z
      simp only [hψa, hψb]
      push_cast
      rw [Finset.sum_mul, ← Finset.sum_add_distrib]
      refine Finset.sum_congr rfl fun i _ => ?_
      conv_lhs => rw [← Complex.re_add_im (c i)]
      ring
    have hψa1 : ContDiffOn ℝ 1 ψa V' :=
      ContDiffOn.sum fun i _ => contDiffOn_const.mul (hφ1' i)
    have hψb1 : ContDiffOn ℝ 1 ψb V' :=
      ContDiffOn.sum fun i _ => contDiffOn_const.mul (hφ1' i)
    have hdiff : ∀ {ψ : ℂ → ℝ}, ContDiffOn ℝ 1 ψ V' → ∀ z ∈ V', DifferentiableAt ℝ ψ z :=
      fun h z hz => (h.contDiffAt (hV'o.mem_nhds hz)).differentiableAt one_ne_zero
    -- the derivative of the complex combination
    have hfd : ∀ z ∈ V', ∀ v : ℂ,
        fderiv ℝ (fun z => ∑ i, c i * (φ i z : ℂ)) z v =
          (fderiv ℝ ψa z v : ℂ) + (fderiv ℝ ψb z v : ℂ) * I := by
      intro z hz v
      rw [hsplit]
      have ha := (hdiff hψa1 z hz).hasFDerivAt
      have hb := (hdiff hψb1 z hz).hasFDerivAt
      have h := ((Complex.ofRealCLM.hasFDerivAt.comp z ha).add
        ((Complex.ofRealCLM.hasFDerivAt.comp z hb).mul_const I))
      have e : (fun z => (ψa z : ℂ) + (ψb z : ℂ) * I) =
          (⇑Complex.ofRealCLM ∘ ψa + fun y => (⇑Complex.ofRealCLM ∘ ψb) y * I) := rfl
      rw [e, h.fderiv]
      simp [mul_comm]
    -- vanishing of all derivatives on the boundary
    have hbd : ∀ {ψ : ℂ → ℝ}, ContDiffOn ℝ 1 ψ V' → (∀ z ∈ F '' sphere 0 rs, ψ z = 0) →
        (∀ θ ∈ Icc (0 : ℝ) (2 * π), fderiv ℝ ψ (F (rs * exp (θ * I))) (-I * dAng F rs θ) = 0) →
        ∀ z ∈ F '' sphere 0 rs, ψ z = 0 ∧ fderiv ℝ ψ z = 0 := by
      intro ψ hψ1 hψ0 hn z hz
      refine ⟨hψ0 z hz, ?_⟩
      obtain ⟨w, hw, rfl⟩ := hz
      obtain ⟨θ, hθ, rfl⟩ := exists_angle_of_mem_sphere hw
      have hmem : ∀ t : ℝ, (rs : ℂ) * exp (t * I) ∈ sphere (0 : ℂ) rs := fun t => by
        simp [Complex.norm_exp_ofReal_mul_I, abs_of_pos hrs.1]
      have hFd : DifferentiableAt ℂ F (rs * exp (θ * I)) :=
        hF.differentiableAt (hU.mem_nhds (hDU' (sphere_subset_closedBall (hmem θ))))
      have hψd := hdiff hψ1 _ (hV'sub ⟨_, sphere_subset_closedBall (hmem θ), rfl⟩)
      have htan := fderiv_dAng_eq_zero F hFd hψd fun t => hψ0 _ ⟨_, hmem t, rfl⟩
      have hd0 : dAng F rs θ ≠ 0 := by
        have hne := deriv_ne_zero_of_injOn hU hF hinj
          (hDU' (sphere_subset_closedBall (hmem θ)))
        simp only [dAng]
        have : (rs : ℂ) ≠ 0 := by exact_mod_cast hrs.1.ne'
        exact mul_ne_zero (mul_ne_zero (mul_ne_zero I_ne_zero this) (Complex.exp_ne_zero _)) hne
      exact clm_eq_zero_of_apply_eq_zero hd0 htan (hn θ hθ)
    have hnorm : ∀ θ ∈ Icc (0 : ℝ) (2 * π),
        fderiv ℝ ψa (F (rs * exp (θ * I))) (-I * dAng F rs θ) = 0 ∧
        fderiv ℝ ψb (F (rs * exp (θ * I))) (-I * dAng F rs θ) = 0 := by
      intro θ hθ
      have hmem : (rs : ℂ) * exp (θ * I) ∈ closedBall (0 : ℂ) rs := by
        simp [Complex.norm_exp_ofReal_mul_I, abs_of_pos hrs.1]
      have h := hall θ hθ
      rw [hfd _ (hV'sub ⟨_, hmem, rfl⟩)] at h
      have h1 := congrArg Complex.re h
      have h2 := congrArg Complex.im h
      simp only [Complex.add_re, Complex.add_im, Complex.ofReal_re, Complex.ofReal_im,
        Complex.mul_re, Complex.mul_im, Complex.I_re, Complex.I_im, Complex.zero_re,
        Complex.zero_im] at h1 h2
      constructor
      · simpa using h1
      · simpa using h2
    have hzero : ∀ (a : Fin J.card → ℝ), (∀ θ ∈ Icc (0 : ℝ) (2 * π),
        fderiv ℝ (fun z => ∑ i, a i * φ i z) (F (rs * exp (θ * I))) (-I * dAng F rs θ) = 0) →
        a = 0 := by
      intro a ha
      have h1 : ContDiffOn ℝ 1 (fun z => ∑ i, a i * φ i z) V' :=
        ContDiffOn.sum fun i _ => contDiffOn_const.mul (hφ1' i)
      have h0 : ∀ z ∈ F '' sphere 0 rs, (∑ i, a i * φ i z) = 0 := fun z hz => by
        simp [hφ0 _ z hz]
      have hcd := hbd h1 h0 ha
      have hEq := eq_zero_of_zero_cauchy_data F U hU hDU hF hinj hk hrs
        (fun z => ∑ i, a i * φ i z) hV'o hV'sub h1
        (ContDiffOn.sum fun i _ => contDiffOn_const.mul (hφ2 i))
        (fun z hz => by
          rw [laplacian_sum_mul Finset.univ a φ
            (fun i _ => (hφ2 i).contDiffAt (hΩ.mem_nhds hz)), Finset.mul_sum,
            ← Finset.sum_add_distrib]
          refine Finset.sum_eq_zero fun i _ => ?_
          have := hφH i z hz
          linear_combination a i * this) hcd
      apply huind a
      have hall' : ∀ᵐ z ∂(volume.restrict (F '' ball 0 rs)), ∀ i, u i z = φ i z :=
        ae_all_iff.2 hφae
      filter_upwards [hall', ae_restrict_mem (hΩ.measurableSet)] with z hz hzΩ
      simp only [Pi.zero_apply, hz]
      exact hEq z hzΩ
    have ha := hzero (fun i => (c i).re) fun θ hθ => (hnorm θ hθ).1
    have hb := hzero (fun i => (c i).im) fun θ hθ => (hnorm θ hθ).2
    apply hc
    funext i
    have h1 := congrFun ha i
    have h2 := congrFun hb i
    simp only [Pi.zero_apply] at h1 h2
    exact Complex.ext h1 h2
