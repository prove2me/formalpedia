-- Prove2me | solution 1 for eq_zero_of_zero_cauchy_data_proof
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-11-29T21:21:42.854996+00:00
-- url     : https://prove2.me/submissions/a16445e8-0ab4-49f3-aed6-f6e815fffd66

module
public import Definitions.hex_fc.hex_8b.Def_RequestProject_MainMiddle
public import Definitions.hex_ba.hex_0c.Def_RequestProject_MainSpectral
public import Theorems.hex_58.hex_02.Thm_laplacian_ofReal_comp
public import Theorems.hex_20.hex_0b.Thm_integral_helmholtz_zero_cauchy
public import Theorems.hex_6c.hex_d6.Thm_DiskNice_contDiffAt
public import Theorems.hex_ae.hex_ef.Thm_DiskNice_continuousOn
public import Theorems.hex_ee.hex_b7.Thm_IsBesselSol_mono
public import Theorems.hex_1b.hex_78.Thm_IsHelmholtzOn_continuousOn
public import Theorems.hex_b6.hex_aa.Thm_IsHelmholtzOn_mono
public import Theorems.hex_74.hex_71.Thm_exists_scaled_ball_subset
public import Theorems.hex_84.hex_f6.Thm_helmholtz_eq_zero_of_isPreconnected
public import Theorems.hex_bc.hex_db.Thm_isOpen_image_of_injOn
public import Theorems.hex_c1.hex_44.Thm_weak_dirichlet_regularity_proof


set_option autoImplicit true
@[expose] public section
public section
noncomputable section
open MeasureTheory Set Real Metric Filter Topology
theorem _root_.solution (F : ℂ → ℂ) (U : Set ℂ) (hU : IsOpen U)
    (hDU : closedBall (0 : ℂ) 1 ⊆ U) (hF : DifferentiableOn ℂ F U) (hinj : InjOn F U)
    {k : ℝ} (hk : 0 < k) {rs : ℝ} (hrs : rs ∈ Ioc (0 : ℝ) 1) {V : Set ℂ} (ψ : ℂ → ℝ)
    (hV : IsOpen V) (hVsub : F '' closedBall 0 rs ⊆ V) (hψ1 : ContDiffOn ℝ 1 ψ V)
    (hψ2 : ContDiffOn ℝ 2 ψ (F '' ball 0 rs))
    (hψH : ∀ z ∈ F '' ball 0 rs, Laplacian.laplacian ψ z + k ^ 2 * ψ z = 0)
    (hd : ∀ z ∈ F '' sphere 0 rs, ψ z = 0 ∧ fderiv ℝ ψ z = 0) :
    ∀ z ∈ F '' ball 0 rs, ψ z = 0 := by
  have hrs0 := hrs.1
  have hDU' : closedBall (0 : ℂ) rs ⊆ U := (closedBall_subset_closedBall hrs.2).trans hDU
  obtain ⟨R0, hR0, hsubU⟩ := exists_scaled_ball_subset hU hrs0 hDU'
  set r' := rs * (1 + R0) / 2
  have hr'1 : rs < r' := by simp only [r']; nlinarith
  have hr'2 : r' < rs * R0 := by simp only [r']; nlinarith
  have hr'0 : 0 < r' := hrs0.trans hr'1
  set Bb := ball (0 : ℂ) (rs * R0)
  have hBbo : IsOpen Bb := isOpen_ball
  have hBbc : IsPreconnected Bb := (convex_ball _ _).isPreconnected
  have hFB : DifferentiableOn ℂ F Bb := hF.mono hsubU
  have hinjB : InjOn F Bb := hinj.mono hsubU
  have hDU'' : closedBall (0 : ℂ) r' ⊆ U := (closedBall_subset_ball hr'2).trans hsubU
  set Ω := F '' ball 0 rs
  set Ω' := F '' ball 0 r'
  have hbB : ∀ {s : ℝ}, s ≤ rs * R0 → ball (0 : ℂ) s ⊆ Bb := fun h => ball_subset_ball h
  have hΩo : IsOpen Ω := isOpen_image_of_injOn hBbo hBbc hFB hinjB
    (hbB (by nlinarith)) isOpen_ball
  have hΩ'o : IsOpen Ω' := isOpen_image_of_injOn hBbo hBbc hFB hinjB
    (hbB hr'2.le) isOpen_ball
  have hΩΩ' : Ω ⊆ Ω' := image_mono (ball_subset_ball hr'1.le)
  -- the zero extension
  set ψt := Ω.indicator ψ
  have hKc : IsCompact (F '' closedBall 0 rs) :=
    (isCompact_closedBall _ _).image_of_continuousOn (hF.continuousOn.mono hDU')
  obtain ⟨A, hA⟩ := hKc.exists_bound_of_continuousOn (hψ1.continuousOn.mono hVsub)
  have hΩK : Ω ⊆ F '' closedBall 0 rs := image_mono ball_subset_closedBall
  have hψtm : AEStronglyMeasurable ψt volume :=
    (aestronglyMeasurable_indicator_iff hΩo.measurableSet).2
      ((hψ1.continuousOn.mono (hΩK.trans hVsub)).aestronglyMeasurable hΩo.measurableSet)
  have hK'c : IsCompact (F '' closedBall 0 r') :=
    (isCompact_closedBall _ _).image_of_continuousOn (hF.continuousOn.mono hDU'')
  haveI : IsFiniteMeasure (volume.restrict Ω') :=
    isFiniteMeasure_restrict.2 (ne_top_of_le_ne_top hK'c.measure_lt_top.ne
      (measure_mono (image_mono ball_subset_closedBall)))
  have hψtL : MemLp ψt 2 (volume.restrict Ω') := by
    refine MemLp.of_bound hψtm.restrict A (Eventually.of_forall fun z => ?_)
    by_cases hz : z ∈ Ω
    · simp only [ψt, indicator_of_mem hz]; exact hA z (hΩK hz)
    · simp only [ψt, indicator_of_notMem hz, norm_zero]
      exact (norm_nonneg _).trans (hA _ (hΩK ⟨0, mem_ball_self hrs0, rfl⟩))
  have hweak : WeakDirichletHelmholtz F r' k ψt := by
    intro W w hWo hWsub hws hw0
    have e : ∫ z in Ω', ψt z * (Laplacian.laplacian w z + k ^ 2 * w z) =
        ∫ z in Ω, ψ z * (Laplacian.laplacian w z + k ^ 2 * w z) := by
      have : (fun z => ψt z * (Laplacian.laplacian w z + k ^ 2 * w z)) =
          Ω.indicator (fun z => ψ z * (Laplacian.laplacian w z + k ^ 2 * w z)) := by
        funext z
        by_cases hz : z ∈ Ω
        · simp [ψt, indicator_of_mem hz]
        · simp [ψt, indicator_of_notMem hz]
      rw [this, integral_indicator hΩo.measurableSet, Measure.restrict_restrict hΩo.measurableSet,
        inter_eq_left.2 hΩΩ']
    rw [e]
    exact integral_helmholtz_zero_cauchy F U hU hrs0 hDU' hF hinj hV hVsub hψ1 hψ2 hψH hd hWo
      ((image_mono (closedBall_subset_closedBall hr'1.le)).trans hWsub)
      (hws.of_le (by norm_cast))
  obtain ⟨V2, φ, -, -, -, hφ2, hφH, -, hφae⟩ :=
    weak_dirichlet_regularity_proof F U hU hr'0 hDU'' hF hinj ψt hψtL hweak
  -- the annulus
  set An := F '' (ball 0 r' \ closedBall 0 rs)
  have hAno : IsOpen An := isOpen_image_of_injOn hBbo hBbc hFB hinjB
    (diff_subset.trans (hbB hr'2.le)) (isOpen_ball.sdiff isClosed_closedBall)
  have hAnne : An.Nonempty := by
    refine ⟨F (((rs + r') / 2 : ℝ) : ℂ), _, ⟨?_, ?_⟩, rfl⟩
    · rw [mem_ball_zero_iff, Complex.norm_real, Real.norm_eq_abs, abs_of_pos (by linarith)]
      linarith
    · rw [mem_closedBall_zero_iff, Complex.norm_real, Real.norm_eq_abs,
        abs_of_pos (by linarith), not_le]
      linarith
  have hAnΩ' : An ⊆ Ω' := image_mono diff_subset
  have hAnΩ : ∀ z ∈ An, z ∉ Ω := by
    rintro _ ⟨a, ⟨ha1, ha2⟩, rfl⟩ ⟨b, hb, hab⟩
    have hbU : b ∈ U := hsubU (hbB (by nlinarith) hb)
    have haU : a ∈ U := hsubU (hbB hr'2.le ha1)
    rw [hinj hbU haU hab] at hb
    exact ha2 (ball_subset_closedBall hb)
  have hφc : ContinuousOn φ Ω' := hφ2.continuousOn
  have hφAn : ∀ z ∈ An, φ z = 0 := by
    have h1 : φ =ᵐ[volume.restrict An] fun _ => (0 : ℝ) := by
      have h2 := ae_restrict_of_ae_restrict_of_subset hAnΩ' hφae
      filter_upwards [h2, ae_restrict_mem hAno.measurableSet] with z hz hzA
      rw [← hz]; simp [ψt, indicator_of_notMem (hAnΩ z hzA)]
    exact fun z hz => Measure.eqOn_open_of_ae_eq h1 hAno (hφc.mono hAnΩ') continuousOn_const hz
  -- unique continuation
  have hHelm : IsHelmholtzOn k (fun z => (φ z : ℂ)) Ω' := by
    refine ⟨Complex.ofRealCLM.contDiff.comp_contDiffOn hφ2, fun z hz => ?_⟩
    rw [laplacian_ofReal_comp (hφ2.contDiffAt (hΩ'o.mem_nhds hz))]
    have h' : ((Laplacian.laplacian φ z + k ^ 2 * φ z : ℝ) : ℂ) = 0 := by
      rw [hφH z hz]; simp
    push_cast at h'
    exact h'
  have hΩ'c : IsPreconnected Ω' :=
    (convex_ball _ _).isPreconnected.image F (hF.continuousOn.mono
      (ball_subset_closedBall.trans hDU''))
  have hφ0 := helmholtz_eq_zero_of_isPreconnected hk.ne' hΩ'o hΩ'c hHelm hAno hAnne hAnΩ'
    (fun z hz => by simp [hφAn z hz])
  -- conclusion
  have hψae : ψ =ᵐ[volume.restrict Ω] fun _ => (0 : ℝ) := by
    have h2 := ae_restrict_of_ae_restrict_of_subset hΩΩ' hφae
    filter_upwards [h2, ae_restrict_mem hΩo.measurableSet] with z hz hzΩ
    have := hφ0 z (hΩΩ' hzΩ)
    simp only [Complex.ofReal_eq_zero] at this
    simp only [ψt, indicator_of_mem hzΩ] at hz
    rw [hz, this]
  exact fun z hz => Measure.eqOn_open_of_ae_eq hψae hΩo
    (hψ1.continuousOn.mono (hΩK.trans hVsub)) continuousOn_const hz
