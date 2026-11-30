-- Prove2me | solution 1 for FiniteEnergyPlane.disk_dbar_exists_weakPartials_ball_of_tendstoLocallyUniformlyOn
-- status  : ACCEPTED   (prove)
-- author  : @Mazecto
-- created : 2026-11-29T22:00:51.279794+00:00
-- url     : https://prove2.me/submissions/39690c3a-b9a8-4b7c-bf33-0c05ed0a953d

import Definitions.hex_0a.hex_dc.Def_FiniteEnergyPlane_SpanningDisk
import Theorems.hex_eb.hex_72.Thm_JHolomorphic_norm_integral_inv_sub_smul_le
import Theorems.hex_36.hex_9a.Thm_JHolomorphic_exists_weakPartials_integral_inv_sub_smul
import Theorems.hex_99.hex_da.Thm_JHolomorphic_integral_inv_sub_smul_dbar_eq
import Theorems.hex_3c.hex_ee.Thm_JHolomorphic_integrable_inv_sub_smul_of_continuous
import Mathlib.Analysis.Calculus.BumpFunction.InnerProduct
import Mathlib.Analysis.Calculus.FDeriv.Mul



namespace FiniteEnergyPlane

open MeasureTheory Metric Filter Topology JHolomorphic
open scoped ContDiff ENNReal NNReal Real

set_option maxHeartbeats 1000000 in
theorem disk_dbar_exists_weakPartials_ball_of_tendstoLocallyUniformlyOn_aux (A : ℂ → ℂ →L[ℝ] ℂ)
    (hA : ContinuousOn A (ball 0 1)) (p : ℝ) (hp : 2 < p) (f : ℂ → ℂ)
    (hf : ContinuousOn f (ball 0 1)) (w : ℕ → ℂ → ℂ)
    (hw : ∀ n, ContDiffOn ℝ 1 (w n) (ball 0 1))
    (hres : Tendsto (fun n => eLpNorm
      (fun ζ => ds (w n) ζ + Complex.I * dt (w n) ζ + A ζ (w n ζ) - f ζ) (ENNReal.ofReal p)
        (volume.restrict (ball 0 1))) atTop (𝓝 0))
    (v : ℂ → ℂ) (hv : TendstoLocallyUniformlyOn w v atTop (ball 0 1)) (r : ℝ) (hr : r < 1) :
    ∃ vs vt : ℂ → ℂ, HasWeakPartialsOn (ball 0 r) v vs vt ∧
      MemLp vs (ENNReal.ofReal p) (volume.restrict (ball 0 r)) ∧
      MemLp vt (ENNReal.ofReal p) (volume.restrict (ball 0 r)) ∧
      ∀ᵐ ζ ∂(volume.restrict (ball 0 r)), vs ζ + Complex.I * vt ζ + A ζ (v ζ) = f ζ := by
  -- radii and cutoff
  obtain ⟨s, t, hs0, hrs, hst, ht1⟩ : ∃ s t : ℝ, 0 < s ∧ r < s ∧ s < t ∧ t < 1 := by
    refine ⟨(max r 0 + 1) / 2, (max r 0 + 3) / 4, ?_, ?_, ?_, ?_⟩ <;>
      linarith [le_max_left r 0, le_max_right r 0, max_lt hr one_pos]
  let χ : ContDiffBump (0 : ℂ) := ⟨s, t, hs0, hst⟩
  obtain ⟨K, hK_def⟩ : ∃ K : Set ℂ, K = closedBall 0 t := ⟨_, rfl⟩
  have hKc : IsCompact K := hK_def ▸ isCompact_closedBall 0 t
  have hKB : K ⊆ ball 0 1 := hK_def ▸ closedBall_subset_ball ht1
  have hKm : MeasurableSet K := hK_def ▸ measurableSet_closedBall
  obtain ⟨c, hc_def⟩ : ∃ c : ℂ → ℂ, c = fun z => ((χ z : ℝ) : ℂ) := ⟨_, rfl⟩
  have hc_sm : ContDiff ℝ ∞ c := by
    rw [hc_def]; exact Complex.ofRealCLM.contDiff.comp χ.contDiff
  have hc_sm1 : ContDiff ℝ 1 c := hc_sm.of_le (by exact_mod_cast le_top)
  have hcK : tsupport c ⊆ K := by
    have : Function.support c = Function.support χ := by ext z; simp [hc_def]
    rw [tsupport, this, ← tsupport, χ.tsupport_eq, hK_def]
  have hc1 : ∀ z ∈ ball (0 : ℂ) s, c z = 1 := fun z hz => by
    rw [hc_def]
    simp [χ.one_of_mem_closedBall (show z ∈ closedBall (0 : ℂ) χ.rIn from ball_subset_closedBall hz)]
  have hc_le : ∀ z, ‖c z‖ ≤ 1 := fun z => by
    rw [hc_def]; simp only [Complex.norm_real, Real.norm_eq_abs]
    rw [abs_of_nonneg (χ.nonneg)]; exact χ.le_one
  obtain ⟨d, hd_def⟩ : ∃ d : ℂ → ℂ,
      d = fun z => fderiv ℝ c z 1 + Complex.I * fderiv ℝ c z Complex.I := ⟨_, rfl⟩
  have hd_cont : Continuous d := by
    rw [hd_def]
    have h := hc_sm1.continuous_fderiv one_ne_zero
    exact (h.clm_apply continuous_const).add (continuous_const.mul (h.clm_apply continuous_const))
  have hdK : tsupport d ⊆ K := by
    refine (closure_mono ?_).trans ((tsupport_fderiv_subset ℝ).trans hcK)
    intro z hz
    rw [Function.mem_support] at hz ⊢
    intro h0; apply hz; rw [hd_def]; simp [h0]
  have hd0 : ∀ z ∈ ball (0 : ℂ) s, d z = 0 := fun z hz => by
    have : fderiv ℝ c z = 0 := by
      have he : c =ᶠ[𝓝 z] fun _ => (1 : ℂ) :=
        Filter.eventuallyEq_of_mem (isOpen_ball.mem_nhds hz) hc1
      rw [he.fderiv_eq]; exact fderiv_const_apply _
    rw [hd_def]; simp [this]
  -- generic facts about functions supported in `K`
  have hext : ∀ a g : ℂ → ℂ, Continuous a → tsupport a ⊆ K → ContinuousOn g (ball 0 1) →
      Continuous (fun z => a z * g z) := fun a g ha haK hg =>
    continuous_of_tsupport fun z hz =>
      ha.continuousAt.mul
        (hg.continuousAt (isOpen_ball.mem_nhds (hKB (haK (tsupport_mul_subset_left hz)))))
  have hextK : ∀ a g : ℂ → ℂ, tsupport a ⊆ K → tsupport (fun z => a z * g z) ⊆ K :=
    fun a g haK => tsupport_mul_subset_left.trans haK
  have hzero : ∀ a : ℂ → ℂ, tsupport a ⊆ K → ∀ z ∉ ball (0 : ℂ) 1, a z = 0 :=
    fun a haK z hz => image_eq_zero_of_notMem_tsupport (fun h => hz (hKB (haK h)))
  have hcpt : ∀ a : ℂ → ℂ, tsupport a ⊆ K → HasCompactSupport a :=
    fun a haK => hKc.of_isClosed_subset (isClosed_tsupport a) haK
  have hsupp : ∀ a : ℂ → ℂ, tsupport a ⊆ K → Function.support a ⊆ ball 0 1 :=
    fun a haK => (subset_tsupport a).trans (haK.trans hKB)
  -- data of `w n` and `v`
  have hwd : ∀ n, ∀ z ∈ ball (0 : ℂ) 1, DifferentiableAt ℝ (w n) z := fun n z hz =>
    ((hw n).differentiableOn one_ne_zero z hz).differentiableAt (isOpen_ball.mem_nhds hz)
  have hwc : ∀ n, ContinuousOn (w n) (ball 0 1) := fun n => (hw n).continuousOn
  have hvc : ContinuousOn v (ball 0 1) :=
    hv.continuousOn (Eventually.of_forall hwc).frequently
  obtain ⟨res, hres_def⟩ : ∃ res : ℕ → ℂ → ℂ, res = fun n ζ =>
      ds (w n) ζ + Complex.I * dt (w n) ζ + A ζ (w n ζ) - f ζ := ⟨_, rfl⟩
  have hres_c : ∀ n, ContinuousOn (res n) (ball 0 1) := fun n => by
    have hfd := (hw n).continuousOn_fderiv_of_isOpen isOpen_ball le_rfl
    rw [hres_def]
    exact (((hfd.clm_apply continuousOn_const).add
      (continuousOn_const.mul (hfd.clm_apply continuousOn_const))).add
        (hA.clm_apply (hwc n))).sub hf
  -- the cut-off maps `c * w n` and the Cauchy-Pompeiu formula
  have hh : ∀ n, ContDiff ℝ 1 (fun z => c z * w n z) := fun n => by
    rw [contDiff_iff_contDiffAt]; intro z
    by_cases hz : z ∈ ball (0 : ℂ) 1
    · exact hc_sm1.contDiffAt.mul ((hw n).contDiffAt (isOpen_ball.mem_nhds hz))
    · have : z ∉ tsupport (fun z => c z * w n z) := fun h => hz (hKB (hextK c (w n) hcK h))
      exact (contDiffAt_const (c := (0 : ℂ))).congr_of_eventuallyEq
        (notMem_tsupport_iff_eventuallyEq.1 this)
  obtain ⟨P, hP_def⟩ : ∃ P : ℕ → ℂ → ℂ, P = fun n ζ =>
      fderiv ℝ (fun z => c z * w n z) ζ 1 +
        Complex.I • fderiv ℝ (fun z => c z * w n z) ζ Complex.I := ⟨_, rfl⟩
  have hP : ∀ n ζ, P n ζ = c ζ * (ds (w n) ζ + Complex.I * dt (w n) ζ) + d ζ * w n ζ := by
    intro n ζ
    rw [hP_def]
    show fderiv ℝ (fun z => c z * w n z) ζ 1 +
      Complex.I • fderiv ℝ (fun z => c z * w n z) ζ Complex.I = _
    by_cases hζ : ζ ∈ ball (0 : ℂ) 1
    · have hm := fderiv_mul (𝕜 := ℝ) (hc_sm1.differentiable one_ne_zero).differentiableAt
        (hwd n ζ hζ)
      rw [show (fun z => c z * w n z) = c * w n from rfl, hm]
      simp only [ContinuousLinearMap.add_apply, ContinuousLinearMap.smul_apply, smul_eq_mul,
        ds, dt, hd_def]
      ring
    · have h1 : fderiv ℝ (fun z => c z * w n z) ζ = 0 :=
        image_eq_zero_of_notMem_tsupport (f := fderiv ℝ (fun z => c z * w n z))
          (fun h => hζ (hKB (hextK c (w n) hcK ((tsupport_fderiv_subset ℝ) h))))
      rw [h1, hzero c hcK ζ hζ, hzero d hdK ζ hζ]; simp
  have hPcont : ∀ n, Continuous (P n) := fun n => by
    have h := (hh n).continuous_fderiv one_ne_zero
    rw [hP_def]
    exact (h.clm_apply continuous_const).add ((h.clm_apply continuous_const).const_smul Complex.I)
  have hPK : ∀ n, tsupport (P n) ⊆ K := fun n => by
    have : P n = fun ζ => c ζ * (ds (w n) ζ + Complex.I * dt (w n) ζ) + d ζ * w n ζ :=
      funext (hP n)
    rw [this]
    exact (tsupport_add _ _).trans (Set.union_subset (hextK c _ hcK) (hextK d _ hdK))
  have hPomp : ∀ n z, ∫ ζ, (z - ζ)⁻¹ • P n ζ = ((2 * Real.pi : ℂ)) • (c z * w n z) := by
    intro n z
    have hint := integrable_inv_sub_smul_of_continuous (hPcont n) (hcpt _ (hPK n)) z
    rw [hP_def] at hint ⊢
    exact integral_inv_sub_smul_dbar_eq _ (hh n) (hcpt _ (hextK c (w n) hcK)) z hint
  -- the limit right-hand side
  obtain ⟨G, hG_def⟩ : ∃ G : ℂ → ℂ, G = fun ζ => c ζ * (f ζ - A ζ (v ζ)) + d ζ * v ζ :=
    ⟨_, rfl⟩
  have hGcont : Continuous G := by
    rw [hG_def]
    exact (hext c _ hc_sm.continuous hcK (hf.sub (hA.clm_apply hvc))).add
      (hext d v hd_cont hdK hvc)
  have hGK : tsupport G ⊆ K := by
    rw [hG_def]
    exact (tsupport_add _ _).trans (Set.union_subset (hextK c _ hcK) (hextK d _ hdK))
  -- error terms
  obtain ⟨E1, hE1_def⟩ : ∃ E1 : ℕ → ℂ → ℂ, E1 = fun n ζ => c ζ * res n ζ := ⟨_, rfl⟩
  obtain ⟨E2, hE2_def⟩ : ∃ E2 : ℕ → ℂ → ℂ, E2 = fun n ζ =>
      d ζ * (w n ζ - v ζ) - c ζ * A ζ (w n ζ - v ζ) := ⟨_, rfl⟩
  have hdecomp : ∀ n, (fun ζ => P n ζ - G ζ) = E1 n + E2 n := fun n => by
    funext ζ
    rw [Pi.add_apply, hP n ζ, hG_def, hE1_def, hE2_def, hres_def]
    simp only [map_sub]
    ring
  have hE1c : ∀ n, Continuous (E1 n) := fun n => by
    rw [hE1_def]; exact hext c _ hc_sm.continuous hcK (hres_c n)
  have hE1K : ∀ n, tsupport (E1 n) ⊆ K := fun n => by rw [hE1_def]; exact hextK c _ hcK
  have hE2c : ∀ n, Continuous (E2 n) := fun n => by
    rw [hE2_def]
    exact (hext d _ hd_cont hdK ((hwc n).sub hvc)).sub
      (hext c _ hc_sm.continuous hcK (hA.clm_apply ((hwc n).sub hvc)))
  have hE2K : ∀ n, tsupport (E2 n) ⊆ K := fun n => by
    rw [hE2_def]
    exact (tsupport_sub _ _).trans (Set.union_subset (hextK d _ hdK) (hextK c _ hcK))
  have hE1 : Tendsto (fun n => eLpNorm (E1 n) (ENNReal.ofReal p) volume) atTop (𝓝 0) := by
    refine tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds hres
      (fun n => by simp) (fun n => ?_)
    rw [← eLpNorm_restrict_eq_of_support_subset (hsupp _ (hE1K n))]
    have : res n = fun ζ => ds (w n) ζ + Complex.I * dt (w n) ζ + A ζ (w n ζ) - f ζ := by
      rw [hres_def]
    rw [← this]
    refine eLpNorm_mono fun ζ => ?_
    rw [hE1_def, norm_mul]
    exact mul_le_of_le_one_left (norm_nonneg _) (hc_le ζ)
  obtain ⟨Md, hMd⟩ := hKc.exists_bound_of_continuousOn hd_cont.continuousOn
  obtain ⟨MA, hMA⟩ := hKc.exists_bound_of_continuousOn (hA.mono hKB)
  obtain ⟨M, hM_def⟩ : ∃ M : ℝ, M = max Md 0 + max MA 0 := ⟨_, rfl⟩
  have hUK : TendstoUniformlyOn w v atTop K :=
    (tendstoLocallyUniformlyOn_iff_forall_isCompact isOpen_ball).1 hv K hKB hKc
  have hE2 : Tendsto (fun n => eLpNorm (E2 n) (ENNReal.ofReal p) volume) atTop (𝓝 0) := by
    have hμ : (volume.restrict K) Set.univ ≠ ⊤ := by
      rw [Measure.restrict_apply_univ]; exact hKc.measure_lt_top.ne
    have hB : Tendsto (fun ε : ℝ => (volume.restrict K) Set.univ ^ (ENNReal.ofReal p).toReal⁻¹ *
        ENNReal.ofReal (M * ε)) (𝓝 0) (𝓝 0) := by
      have h1 : Tendsto (fun ε : ℝ => ENNReal.ofReal (M * ε)) (𝓝 0) (𝓝 0) := by
        have : Tendsto (fun ε : ℝ => M * ε) (𝓝 0) (𝓝 0) := by
          simpa using (tendsto_id (x := 𝓝 (0 : ℝ))).const_mul M
        simpa using ENNReal.tendsto_ofReal this
      have h2 := ENNReal.Tendsto.const_mul
        (a := (volume.restrict K) Set.univ ^ (ENNReal.ofReal p).toReal⁻¹) h1
        (Or.inr (ENNReal.rpow_ne_top_of_nonneg (by positivity) hμ))
      rw [mul_zero] at h2; exact h2
    rw [ENNReal.tendsto_nhds_zero]
    intro e he
    obtain ⟨ε, hεe, hε0⟩ := (((hB.eventually (eventually_le_nhds he)).filter_mono
      nhdsWithin_le_nhds).and (self_mem_nhdsWithin (s := Set.Ioi (0 : ℝ)))).exists
    filter_upwards [Metric.tendstoUniformlyOn_iff.1 hUK ε hε0] with n hn
    rw [← eLpNorm_restrict_eq_of_support_subset ((subset_tsupport _).trans (hE2K n))]
    refine le_trans (eLpNorm_le_of_ae_bound ?_) hεe
    refine (ae_restrict_iff' hKm).2 (Eventually.of_forall fun ζ hζ => ?_)
    have hx : ‖w n ζ - v ζ‖ ≤ ε := by
      rw [← dist_eq_norm, dist_comm]; exact (hn ζ hζ).le
    rw [hE2_def]
    calc ‖d ζ * (w n ζ - v ζ) - c ζ * A ζ (w n ζ - v ζ)‖
        ≤ ‖d ζ * (w n ζ - v ζ)‖ + ‖c ζ * A ζ (w n ζ - v ζ)‖ := norm_sub_le _ _
      _ ≤ max Md 0 * ‖w n ζ - v ζ‖ + 1 * (max MA 0 * ‖w n ζ - v ζ‖) := by
          rw [norm_mul, norm_mul]
          gcongr
          · exact (hMd ζ hζ).trans (le_max_left _ _)
          · exact hc_le ζ
          · exact ((A ζ).le_opNorm _).trans
              (mul_le_mul_of_nonneg_right ((hMA ζ hζ).trans (le_max_left _ _)) (norm_nonneg _))
      _ = M * ‖w n ζ - v ζ‖ := by rw [hM_def]; ring
      _ ≤ M * ε := by
          gcongr
          rw [hM_def]; positivity
  -- passage to the limit in the Cauchy-Pompeiu formula
  obtain ⟨C, hC0, hC⟩ := norm_integral_inv_sub_smul_le (E := ℂ) p 1 hp one_pos
  have hp1 : (1 : ℝ≥0∞) ≤ ENNReal.ofReal p := by
    rw [← ENNReal.ofReal_one]; exact ENNReal.ofReal_le_ofReal (by linarith)
  have hrepr : ∀ z ∈ ball (0 : ℂ) 1,
      ∫ ζ, (z - ζ)⁻¹ • G ζ = ((2 * Real.pi : ℂ)) • (c z * v z) := by
    intro z hz
    have hlim2 : Tendsto (fun n => ∫ ζ, (z - ζ)⁻¹ • P n ζ) atTop
        (𝓝 (((2 * Real.pi : ℂ)) • (c z * v z))) := by
      simp only [hPomp]
      exact (tendsto_const_nhds.mul (hv.tendsto_at hz)).const_smul _
    have hlim1 : Tendsto (fun n => ∫ ζ, (z - ζ)⁻¹ • P n ζ) atTop
        (𝓝 (∫ ζ, (z - ζ)⁻¹ • G ζ)) := by
      rw [tendsto_iff_norm_sub_tendsto_zero]
      have hL : Tendsto (fun n => eLpNorm (fun ζ => P n ζ - G ζ) (ENNReal.ofReal p) volume)
          atTop (𝓝 0) := by
        refine tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds
          (by simpa using hE1.add hE2) (fun n => by simp) (fun n => ?_)
        rw [hdecomp n]
        exact eLpNorm_add_le (hE1c n).aestronglyMeasurable (hE2c n).aestronglyMeasurable hp1
      have hL' : Tendsto (fun n => C * (eLpNorm (fun ζ => P n ζ - G ζ)
          (ENNReal.ofReal p) volume).toReal) atTop (𝓝 0) := by
        simpa using ((ENNReal.tendsto_toReal ENNReal.zero_ne_top).comp hL).const_mul C
      refine squeeze_zero (fun n => norm_nonneg _) (fun n => ?_) hL'
      have hcs : HasCompactSupport (fun ζ => P n ζ - G ζ) :=
        (hcpt _ (hPK n)).sub (hcpt _ hGK)
      have hmem : MemLp (fun ζ => P n ζ - G ζ) (ENNReal.ofReal p) volume :=
        ((hPcont n).sub hGcont).memLp_of_hasCompactSupport hcs
      have hsub : Function.support (fun ζ => P n ζ - G ζ) ⊆ ball 0 1 :=
        (subset_tsupport _).trans
          (((tsupport_sub _ _).trans (Set.union_subset (hPK n) hGK)).trans hKB)
      have hb := (hC _ hmem hsub z hz).2
      rw [← integral_sub (integrable_inv_sub_smul_of_continuous (hPcont n) (hcpt _ (hPK n)) z)
        (integrable_inv_sub_smul_of_continuous hGcont (hcpt _ hGK) z)]
      simpa only [smul_sub] using hb
    exact tendsto_nhds_unique hlim1 hlim2
  -- weak partial derivatives from the Cauchy transform
  have hGmem : MemLp G (ENNReal.ofReal p) volume :=
    hGcont.memLp_of_hasCompactSupport (hcpt _ hGK)
  obtain ⟨-, ws, wt, hW, hws, hwt, heq⟩ :=
    exists_weakPartials_integral_inv_sub_smul p 1 hp one_pos G hGmem (hsupp _ hGK)
  have h2pi : ((2 * Real.pi : ℂ)) ≠ 0 :=
    mul_ne_zero two_ne_zero (Complex.ofReal_ne_zero.2 Real.pi_ne_zero)
  have hrB : ball (0 : ℂ) r ⊆ ball 0 1 := ball_subset_ball hr.le
  have hrs' : ball (0 : ℂ) r ⊆ ball 0 s := ball_subset_ball hrs.le
  have hvT : ∀ z ∈ ball (0 : ℂ) r,
      v z = ((2 * Real.pi : ℂ))⁻¹ * ∫ ζ, (z - ζ)⁻¹ • G ζ := by
    intro z hz
    rw [hrepr z (hrB hz), hc1 z (hrs' hz), smul_eq_mul, one_mul, ← mul_assoc,
      inv_mul_cancel₀ h2pi, one_mul]
  refine ⟨fun z => ((2 * Real.pi : ℂ))⁻¹ * ws z, fun z => ((2 * Real.pi : ℂ))⁻¹ * wt z,
    ?_, ?_, ?_, ?_⟩
  · intro φ hφ hφc hφU
    obtain ⟨h1, h2⟩ := hW φ hφ hφc (hφU.trans hrB)
    have hpt : ∀ (e : ℂ) (z : ℂ), (z ∉ ball (0 : ℂ) r → fderiv ℝ φ z = 0) →
        fderiv ℝ φ z e • v z =
          ((2 * Real.pi : ℂ))⁻¹ * (fderiv ℝ φ z e • ∫ ζ, (z - ζ)⁻¹ • G ζ) := by
      intro e z hz0
      by_cases hz : z ∈ ball (0 : ℂ) r
      · rw [hvT z hz, Complex.real_smul, Complex.real_smul]; ring
      · rw [hz0 hz]; simp
    have hz0 : ∀ z, z ∉ ball (0 : ℂ) r → fderiv ℝ φ z = 0 := fun z hz =>
      image_eq_zero_of_notMem_tsupport (f := fderiv ℝ φ)
        (fun h => hz (hφU ((tsupport_fderiv_subset ℝ) h)))
    have hsm : ∀ (u : ℂ → ℂ), (fun z => φ z • (((2 * Real.pi : ℂ))⁻¹ * u z)) =
        fun z => ((2 * Real.pi : ℂ))⁻¹ * (φ z • u z) := fun u => by
      funext z; rw [Complex.real_smul, Complex.real_smul]; ring
    constructor
    · rw [show (fun z => fderiv ℝ φ z 1 • v z) = fun z => ((2 * Real.pi : ℂ))⁻¹ *
          (fderiv ℝ φ z 1 • ∫ ζ, (z - ζ)⁻¹ • G ζ) from funext fun z => hpt 1 z (hz0 z),
        integral_const_mul, h1, hsm, integral_const_mul]
      ring
    · rw [show (fun z => fderiv ℝ φ z Complex.I • v z) = fun z => ((2 * Real.pi : ℂ))⁻¹ *
          (fderiv ℝ φ z Complex.I • ∫ ζ, (z - ζ)⁻¹ • G ζ) from
            funext fun z => hpt Complex.I z (hz0 z),
        integral_const_mul, h2, hsm, integral_const_mul]
      ring
  · exact (hws.mono_measure (Measure.restrict_mono hrB le_rfl)).const_mul _
  · exact (hwt.mono_measure (Measure.restrict_mono hrB le_rfl)).const_mul _
  · have heq' := ae_restrict_of_ae_restrict_of_subset hrB heq
    filter_upwards [heq', ae_restrict_mem measurableSet_ball] with z hz hzr
    have hG : G z = f z - A z (v z) := by
      rw [hG_def]; simp only; rw [hc1 z (hrs' hzr), hd0 z (hrs' hzr)]; ring
    rw [smul_eq_mul, smul_eq_mul] at hz
    have : ((2 * Real.pi : ℂ))⁻¹ * ws z + Complex.I * (((2 * Real.pi : ℂ))⁻¹ * wt z) =
        ((2 * Real.pi : ℂ))⁻¹ * (ws z + Complex.I * wt z) := by ring
    rw [this, hz, ← mul_assoc, inv_mul_cancel₀ h2pi, one_mul, hG]
    ring

end FiniteEnergyPlane

open FiniteEnergyPlane

open MeasureTheory Metric Filter Topology JHolomorphic
open scoped ContDiff ENNReal NNReal Real

theorem solution (A : ℂ → ℂ →L[ℝ] ℂ)
    (hA : ContinuousOn A (ball 0 1)) (p : ℝ) (hp : 2 < p) (f : ℂ → ℂ)
    (hf : ContinuousOn f (ball 0 1)) (w : ℕ → ℂ → ℂ)
    (hw : ∀ n, ContDiffOn ℝ 1 (w n) (ball 0 1))
    (hres : Tendsto (fun n => eLpNorm
      (fun ζ => ds (w n) ζ + Complex.I * dt (w n) ζ + A ζ (w n ζ) - f ζ) (ENNReal.ofReal p)
        (volume.restrict (ball 0 1))) atTop (𝓝 0))
    (v : ℂ → ℂ) (hv : TendstoLocallyUniformlyOn w v atTop (ball 0 1)) (r : ℝ) (hr : r < 1) :
    ∃ vs vt : ℂ → ℂ, HasWeakPartialsOn (ball 0 r) v vs vt ∧
      MemLp vs (ENNReal.ofReal p) (volume.restrict (ball 0 r)) ∧
      MemLp vt (ENNReal.ofReal p) (volume.restrict (ball 0 r)) ∧
      ∀ᵐ ζ ∂(volume.restrict (ball 0 r)), vs ζ + Complex.I * vt ζ + A ζ (v ζ) = f ζ :=
  disk_dbar_exists_weakPartials_ball_of_tendstoLocallyUniformlyOn_aux A hA p hp f hf w hw hres v hv r hr
