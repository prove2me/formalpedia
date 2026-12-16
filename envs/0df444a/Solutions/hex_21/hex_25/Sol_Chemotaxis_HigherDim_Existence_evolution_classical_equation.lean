-- Prove2me | solution 1 for Chemotaxis.HigherDim.Existence.evolution_classical_equation
-- status  : ACCEPTED   (prove)
-- author  : @FormallyCorrect
-- created : 2026-12-15T22:24:54.700203+00:00
-- url     : https://prove2.me/submissions/8f6b5c9f-fb00-4566-b550-e2fb84994d37

import Definitions.hex_67.hex_87.Def_Chemotaxis_HigherDim_Existence_Duhamel
import Mathlib
import Theorems.hex_e1.hex_c2.Thm_Chemotaxis_HigherDim_Existence_heat_holder_second_estimate

set_option maxSynthPendingDepth 3

section
open MeasureTheory Set Filter Topology
noncomputable section
namespace Chemotaxis.HigherDim.Existence
variable {n : ℕ} {Ω : Set (E n)} {φ : E n → ℝ}
/-- H03: after one unit of time, the required smoothing norms are uniformly bounded. -/
theorem heat_large_time_estimates
    (hn : 0 < n) (hΩ : IsSmoothBoundedDomain Ω φ)
    (H : NeumannHeat Ω φ) {θ : ℝ} (hθ0 : 0 < θ) (hθ1 : θ < 1) :
    ∃ C : ℝ, 0 < C ∧ ∀ t, 1 ≤ t → ∀ f,
      HolderFinite Ω θ (dWithin Ω (ambient Ω (H.op t f))) ∧
      c2Norm Ω (ambient Ω (H.op t f)) + ‖H.dt t f‖ +
        c1HolderNorm Ω θ (ambient Ω (H.op t f)) ≤ C * ‖f‖ := by
  obtain ⟨B, hB, hbasic⟩ := heat_basic_estimates hn hΩ H
  obtain ⟨A, hA, hholder⟩ := heat_first_holder_estimate hn hΩ H hθ0 hθ1
  refine ⟨B + A, add_pos hB hA, ?_⟩
  intro t ht f
  let g := H.op (t - 1) f
  have hg : ‖g‖ ≤ ‖f‖ := H.spec.contractive (t - 1) (sub_nonneg.mpr ht) f
  have htone : (1 : ℝ) ∈ Ioc 0 1 := ⟨zero_lt_one, le_rfl⟩
  have he : H.op t f = H.op 1 g := by
    have hh : (1 : ℝ) + (t - 1) = t := by ring
    calc
      H.op t f = H.op (1 + (t - 1)) f := by rw [hh]
      _ = H.op 1 g := by
        rw [H.spec.add 1 (t - 1) zero_le_one (sub_nonneg.mpr ht),
          ContinuousLinearMap.comp_apply]
  have hdt := he_dt_of_op_eq H (zero_lt_one.trans_le ht) zero_lt_one he
  obtain ⟨hfinite, hhold⟩ := hholder 1 htone g
  have hsec := (hbasic 1 htone g).2
  rw [Real.one_rpow, mul_one] at hhold hsec
  rw [he, hdt]
  refine ⟨hfinite, ?_⟩
  calc
    _ ≤ B * ‖g‖ + A * ‖g‖ := add_le_add hsec hhold
    _ = (B + A) * ‖g‖ := by ring
    _ ≤ (B + A) * ‖f‖ := mul_le_mul_of_nonneg_left hg (add_nonneg hB.le hA.le)
end Chemotaxis.HigherDim.Existence
end
end

section
open MeasureTheory Set Filter Topology
noncomputable section
namespace Chemotaxis.HigherDim.Existence
variable {n : ℕ} {Ω : Set (E n)} {φ : E n → ℝ}
/-- Continuous bounded-interval forcing is integrable against the heat family. -/
 lemma dh_cont_integrable (H : NeumannHeat Ω φ)
    {F : ℝ → KFun Ω} {a b t : ℝ}
    (hFc : ContinuousOn F (Icc a b)) (ht : t ≤ b) :
    IntegrableOn (fun s => H.op (t - s) (F s)) (Ioo a t) volume := by
  have hsub : Ioo a t ⊆ Icc a b :=
    fun _ hs => ⟨hs.1.le, hs.2.le.trans ht⟩
  have hM : IntegrableOn (fun s => ‖F s‖) (Ioo a t) volume :=
    hFc.norm.integrableOn_Icc.mono_set hsub
  have hOc : ContinuousOn (fun s : ℝ => H.op (t - s)) (Ioo a t) :=
    H.spec.norm_continuous.comp'
      (continuous_const.sub continuous_id).continuousOn
      (fun _ hs => sub_pos.mpr hs.2)
  have hc := hOc.clm_apply (hFc.mono hsub)
  refine hM.mono' (hc.aestronglyMeasurable measurableSet_Ioo) ?_
  exact ae_restrict_of_forall_mem measurableSet_Ioo fun s hs =>
    H.spec.contractive (t - s) (sub_nonneg.mpr hs.2.le) (F s)
/-- Evaluation and translation of the operator derivative at a positive lag. -/
 lemma dh_heat_shift_deriv (H : NeumannHeat Ω φ) (f : KFun Ω)
    {s t : ℝ} (hst : s < t) :
    HasDerivAt (fun u : ℝ => H.op (u - s) f) (H.dt (t - s) f) t := by
  have hlin : HasDerivAt (fun u : ℝ => u - s) 1 t := by
    exact (hasDerivAt_id' t).sub_const s
  have hop := (H.spec.hasDeriv (t - s) (sub_pos.mpr hst)).scomp t hlin
  simpa [Function.comp_def] using hop.clm_apply (hasDerivAt_const t f)
/-- The norm of a heat derivative applied to fixed data decreases with the lag. -/
 lemma dh_dt_norm_mono (H : NeumannHeat Ω φ) (f : KFun Ω)
    {r q : ℝ} (hr : 0 < r) (hrq : r ≤ q) :
    ‖H.dt q f‖ ≤ ‖H.dt r f‖ := by
  let e : ℝ := q - r
  have he : 0 ≤ e := sub_nonneg.mpr hrq
  have hqe : q - e = r := by
    dsimp only [e]
    ring
  have heq : e < q := by linarith only [hqe, hr]
  have hshift := dh_heat_shift_deriv H f heq
  rw [hqe] at hshift
  have hcomp : HasDerivAt (fun u : ℝ => H.op e (H.op (u - e) f))
      (H.op e (H.dt r f)) q := by
    simpa only [Function.comp_def] using
      (H.op e).hasFDerivAt.comp_hasDerivAt q hshift
  have hder : HasDerivAt (fun u : ℝ => H.op u f) (H.dt q f) q := by
    simpa using (H.spec.hasDeriv q (hr.trans_le hrq)).clm_apply
      (hasDerivAt_const q f)
  have hevent : (fun u : ℝ => H.op u f) =ᶠ[𝓝 q]
      (fun u : ℝ => H.op e (H.op (u - e) f)) := by
    filter_upwards [Ioi_mem_nhds heq] with u hu
    have hu' : e < u := hu
    have hsum : e + (u - e) = u := by ring
    calc
      H.op u f = H.op (e + (u - e)) f := by rw [hsum]
      _ = H.op e (H.op (u - e) f) := by
        rw [H.spec.add e (u - e) he (sub_nonneg.mpr hu'.le),
          ContinuousLinearMap.comp_apply]
  have hD := hder.unique (hcomp.congr_of_eventuallyEq hevent)
  rw [hD]
  exact H.spec.contractive e he _
/-- The positive-lag derivative dominates every forward difference quotient.
The majorant depends on the original lag, not on the size of the increment. -/
 lemma dh_heat_slope_bound (H : NeumannHeat Ω φ) (f : KFun Ω)
    {s t u : ℝ} (hst : s < t) (htu : t < u) :
    ‖(u - t)⁻¹ • (H.op (u - s) f - H.op (t - s) f)‖ ≤
      ‖H.dt (t - s) f‖ := by
  have hd : ∀ x ∈ Icc t u, HasDerivWithinAt
      (fun v : ℝ => H.op (v - s) f) (H.dt (x - s) f) (Icc t u) x :=
    fun _ hx => (dh_heat_shift_deriv H f (hst.trans_le hx.1)).hasDerivWithinAt
  have hb : ∀ x ∈ Icc t u, ‖H.dt (x - s) f‖ ≤ ‖H.dt (t - s) f‖ :=
    fun _ hx => dh_dt_norm_mono H f (sub_pos.mpr hst)
      (sub_le_sub_right hx.1 s)
  have hm := Convex.norm_image_sub_le_of_norm_hasDerivWithin_le hd hb
    (convex_Icc t u) ⟨le_rfl, htu.le⟩ ⟨htu.le, le_rfl⟩
  have hp : 0 < u - t := sub_pos.mpr htu
  have hm' : ‖H.op (u - s) f - H.op (t - s) f‖ ≤
      ‖H.dt (t - s) f‖ * (u - t) := by
    simpa only [Real.norm_eq_abs, abs_of_pos hp] using hm
  rw [norm_smul, Real.norm_eq_abs, abs_inv, abs_of_pos hp]
  calc
    _ ≤ (u - t)⁻¹ * (‖H.dt (t - s) f‖ * (u - t)) :=
      mul_le_mul_of_nonneg_left hm' (inv_nonneg.mpr hp.le)
    _ = _ := by
      rw [mul_comm ‖H.dt (t - s) f‖ (u - t), ← mul_assoc,
        inv_mul_cancel₀ hp.ne', one_mul]
/-- The newly added interval contributes precisely the endpoint forcing
to the forward difference quotient. -/
 lemma dh_tail_slope (H : NeumannHeat Ω φ)
    {F : ℝ → KFun Ω} {a t b : ℝ} (hat : a < t) (htb : t < b)
    (hFc : ContinuousOn F (Icc a b)) :
    Tendsto (fun u => (u - t)⁻¹ • duhamelFrom H t F u) (𝓝[>] t) (𝓝 (F t)) := by
  rw [Metric.tendsto_nhdsWithin_nhds]
  intro ε hε
  obtain ⟨δF, hδF, hsmallF⟩ :=
    Metric.continuousWithinAt_iff.mp (hFc t ⟨hat.le, htb.le⟩)
      (ε / 4) (by positivity)
  have hHc : ContinuousWithinAt (fun r => H.op r (F t)) (Ici 0) 0 :=
    H.spec.continuous (F t) 0 (by simp)
  obtain ⟨δH, hδH, hsmallH⟩ :=
    Metric.continuousWithinAt_iff.mp hHc (ε / 4) (by positivity)
  refine ⟨min (b - t) (min δF δH),
    lt_min (sub_pos.mpr htb) (lt_min hδF hδH), ?_⟩
  intro u hu hud
  have htu : t < u := hu
  have hp : 0 < u - t := sub_pos.mpr htu
  rw [Real.dist_eq, abs_of_pos hp] at hud
  have hδb := hud.trans_le (min_le_left (b - t) (min δF δH))
  have hδF' := hud.trans_le
    ((min_le_right (b - t) (min δF δH)).trans (min_le_left δF δH))
  have hδH' := hud.trans_le
    ((min_le_right (b - t) (min δF δH)).trans (min_le_right δF δH))
  have hub : u ≤ b := by linarith only [hδb]
  have hzero : H.op 0 (F t) = F t := by simp [H.spec.zero]
  have hpoint (s : ℝ) (hs : s ∈ Ioo t u) :
      ‖H.op (u - s) (F s) - F t‖ ≤ ε / 2 := by
    have hFs : ‖F s - F t‖ < ε / 4 := by
      have hdist : dist s t < δF := by
        rw [Real.dist_eq, abs_of_pos (sub_pos.mpr hs.1)]
        linarith only [hs.2, hδF']
      have hsmall := hsmallF
        (show s ∈ Icc a b from ⟨hat.le.trans hs.1.le, hs.2.le.trans hub⟩) hdist
      simpa only [dist_eq_norm] using hsmall
    have hlag : 0 < u - s := sub_pos.mpr hs.2
    have hHs : ‖H.op (u - s) (F t) - F t‖ < ε / 4 := by
      have hdist : dist (u - s) 0 < δH := by
        rw [Real.dist_eq, sub_zero, abs_of_pos hlag]
        linarith only [hs.1, hδH']
      have hsmall := hsmallH (show u - s ∈ Ici 0 from hlag.le) hdist
      simpa only [dist_eq_norm, hzero] using hsmall
    have he : H.op (u - s) (F s) - F t =
        H.op (u - s) (F s - F t) + (H.op (u - s) (F t) - F t) := by
      rw [map_sub]
      abel
    rw [he]
    calc
      _ ≤ ‖H.op (u - s) (F s - F t)‖ + ‖H.op (u - s) (F t) - F t‖ :=
        norm_add_le _ _
      _ ≤ ‖F s - F t‖ + ‖H.op (u - s) (F t) - F t‖ :=
        add_le_add (H.spec.contractive (u - s) hlag.le (F s - F t)) le_rfl
      _ ≤ ε / 2 := by linarith only [hFs, hHs]
  have hFc' : ContinuousOn F (Icc t b) :=
    hFc.mono (fun _ hs => ⟨hat.le.trans hs.1, hs.2⟩)
  have hi := dh_cont_integrable H hFc' hub
  have hci : IntegrableOn (fun _ : ℝ => F t) (Ioo t u) volume :=
    (intervalIntegrable_iff_integrableOn_Ioo_of_le htu.le).mp
      (intervalIntegrable_const (μ := volume))
  have hmi : IntegrableOn (fun _ : ℝ => ε / 2) (Ioo t u) volume :=
    (intervalIntegrable_iff_integrableOn_Ioo_of_le htu.le).mp
      (intervalIntegrable_const (μ := volume))
  have hconst : (∫ _s in Ioo t u, F t) = (u - t) • F t := by
    rw [← integral_Ioc_eq_integral_Ioo, ← intervalIntegral.integral_of_le htu.le,
      intervalIntegral.integral_const]
  have hnorm : ‖duhamelFrom H t F u - (u - t) • F t‖ ≤ ε / 2 * (u - t) := by
    unfold duhamelFrom
    rw [← hconst, ← integral_sub hi hci]
    calc
      _ ≤ ∫ _s in Ioo t u, ε / 2 :=
        norm_integral_le_of_norm_le hmi
          (ae_restrict_of_forall_mem measurableSet_Ioo hpoint)
      _ = ε / 2 * (u - t) := by
        rw [← integral_Ioc_eq_integral_Ioo, ← intervalIntegral.integral_of_le htu.le,
          intervalIntegral.integral_const, smul_eq_mul, mul_comm]
  have he : (u - t)⁻¹ • duhamelFrom H t F u - F t =
      (u - t)⁻¹ • (duhamelFrom H t F u - (u - t) • F t) := by
    rw [smul_sub, inv_smul_smul₀ hp.ne']
  rw [dist_eq_norm, he, norm_smul, Real.norm_eq_abs, abs_inv, abs_of_pos hp]
  calc
    _ ≤ (u - t)⁻¹ * (ε / 2 * (u - t)) :=
      mul_le_mul_of_nonneg_left hnorm (inv_nonneg.mpr hp.le)
    _ = ε / 2 := by
      rw [mul_comm (ε / 2) (u - t), ← mul_assoc, inv_mul_cancel₀ hp.ne', one_mul]
    _ < ε := by linarith
/-- The forward derivative follows by dominated convergence on the fixed
prefix and the endpoint contribution on the new interval. -/
 lemma dh_evolution_right_deriv (H : NeumannHeat Ω φ)
    {F : ℝ → KFun Ω} {a t b : ℝ} (hat : a < t) (htb : t < b)
    (h : KFun Ω) (hFc : ContinuousOn F (Icc a b))
    (hdt : IntegrableOn (fun s => H.dt (t - s) (F s)) (Ioo a t)) :
    HasDerivWithinAt (evolutionFrom H a h F)
      (evolutionDerivative H a h F t) (Ioi t) t := by
  let G : ℝ → ℝ → KFun Ω := fun u s =>
    (u - t)⁻¹ • (H.op (u - s) (F s) - H.op (t - s) (F s))
  have hsub : Ioo a t ⊆ Icc a b :=
    fun _ hs => ⟨hs.1.le, hs.2.le.trans htb.le⟩
  have hcont (u : ℝ) (hu : t ≤ u) :
      ContinuousOn (fun s => H.op (u - s) (F s)) (Ioo a t) := by
    have hc : ContinuousOn (fun s : ℝ => H.op (u - s)) (Ioo a t) :=
      H.spec.norm_continuous.comp'
        (continuous_const.sub continuous_id).continuousOn
        (fun _ hs => sub_pos.mpr (hs.2.trans_le hu))
    exact hc.clm_apply (hFc.mono hsub)
  have hprefix : Tendsto (fun u => ∫ s in Ioo a t, G u s) (𝓝[>] t)
      (𝓝 (∫ s in Ioo a t, H.dt (t - s) (F s))) := by
    apply tendsto_integral_filter_of_dominated_convergence
      (fun s => ‖H.dt (t - s) (F s)‖)
    · filter_upwards [self_mem_nhdsWithin] with u hu
      have htu : t < u := hu
      have hc : ContinuousOn (G u) (Ioo a t) :=
        ((hcont u htu.le).sub (hcont t le_rfl)).const_smul (M := ℝ) _
      exact hc.aestronglyMeasurable measurableSet_Ioo
    · filter_upwards [self_mem_nhdsWithin] with u hu
      refine ae_restrict_of_forall_mem measurableSet_Ioo ?_
      intro s hs
      exact dh_heat_slope_bound H (F s) hs.2 hu
    · exact hdt.norm
    · refine ae_restrict_of_forall_mem measurableSet_Ioo ?_
      intro s hs
      have hd := dh_heat_shift_deriv H (F s) hs.2
      have hl := (hasDerivWithinAt_iff_tendsto_slope' (s := Ioi t) (by simp)).mp
        hd.hasDerivWithinAt
      have hsimpa := hl
      simp only [G] at hsimpa ⊢; exact hsimpa
  have hhom : Tendsto (slope (fun u => H.op (u - a) h) t) (𝓝[>] t)
      (𝓝 (H.dt (t - a) h)) :=
    (hasDerivWithinAt_iff_tendsto_slope' (s := Ioi t) (by simp)).mp
      (dh_heat_shift_deriv H h hat).hasDerivWithinAt
  have htarget : H.dt (t - a) h + (∫ s in Ioo a t, H.dt (t - s) (F s)) + F t =
      evolutionDerivative H a h F t := by
    unfold evolutionDerivative
    abel
  have hsum := (hhom.add hprefix).add (dh_tail_slope H hat htb hFc)
  rw [htarget] at hsum
  apply (hasDerivWithinAt_iff_tendsto_slope' (s := Ioi t) (by simp)).mpr
  refine hsum.congr' ?_
  have hnear : Iio b ∈ 𝓝[>] t :=
    mem_nhdsWithin_of_mem_nhds (Iio_mem_nhds htb)
  filter_upwards [self_mem_nhdsWithin, hnear] with u hu hub
  have htu : t < u := hu
  have hub' : u < b := hub
  let Q : ℝ → KFun Ω := fun s => H.op (u - s) (F s)
  have hi : IntegrableOn Q (Ioo a u) volume := dh_cont_integrable H hFc hub'.le
  have hpre : IntegrableOn Q (Ioo a t) volume :=
    hi.mono_set (fun _ hs => ⟨hs.1, hs.2.trans htu⟩)
  have htail : IntegrableOn Q (Ioo t u) volume :=
    hi.mono_set (fun _ hs => ⟨hat.trans hs.1, hs.2⟩)
  have hbase := dh_cont_integrable H (t := t) hFc htb.le
  have hsplit : duhamelFrom H a F u =
      (∫ s in Ioo a t, Q s) + duhamelFrom H t F u := by
    have hl := (intervalIntegrable_iff_integrableOn_Ioo_of_le hat.le).mpr hpre
    have hr := (intervalIntegrable_iff_integrableOn_Ioo_of_le htu.le).mpr htail
    have he := intervalIntegral.integral_add_adjacent_intervals (μ := volume) hl hr
    change (∫ s in Ioo a u, Q s) = (∫ s in Ioo a t, Q s) + (∫ s in Ioo t u, Q s)
    simpa only [intervalIntegral.integral_of_le hat.le, intervalIntegral.integral_of_le htu.le,
      intervalIntegral.integral_of_le (hat.trans htu).le, integral_Ioc_eq_integral_Ioo]
      using he.symm
  have hG : (∫ s in Ioo a t, G u s) =
      (u - t)⁻¹ • ((∫ s in Ioo a t, Q s) - duhamelFrom H a F t) := by
    dsimp only [G, Q, duhamelFrom]
    rw [integral_smul, integral_sub hpre hbase]
  change slope (fun v => H.op (v - a) h) t u + (∫ s in Ioo a t, G u s) +
      (u - t)⁻¹ • duhamelFrom H t F u = slope (evolutionFrom H a h F) t u
  simp only [slope_def_module, hG, evolutionFrom, hsplit, smul_sub, smul_add]
  abel
/-- The inserted zero guarantees nonnegativity even before a finite bound
for the concrete supremum has been established. -/
 lemma dh_sup_nonneg {Y : Type*} [NormedAddCommGroup Y] (f : E n → Y) :
    0 ≤ supNorm Ω f := by
  unfold supNorm normValues
  exact Real.sSup_nonneg' ⟨0, Set.mem_insert 0 _, le_rfl⟩
/-- The zero ambient representative commutes with subtraction. -/
 lemma dh_ambient_sub (f g : KFun Ω) :
    ambient Ω (f - g) = ambient Ω f - ambient Ω g := by
  classical
  funext x
  by_cases hx : x ∈ closure Ω
  · simp only [Pi.sub_apply, ambient_apply _ hx]
    rfl
  · simp [ambient, hx]
/-- Subtraction preserves classical data and subtracts both derivative traces. -/
 lemma dh_sub_jets (hΩ : IsSmoothBoundedDomain Ω φ) {f g : KFun Ω}
    (hf : C2Regular Ω (ambient Ω f)) (hg : C2Regular Ω (ambient Ω g)) :
    C2Regular Ω (ambient Ω (f - g)) ∧
      EqOn (dWithin Ω (ambient Ω (f - g)))
        (dWithin Ω (ambient Ω f) - dWithin Ω (ambient Ω g)) (closure Ω) ∧
      EqOn (d2Within Ω (ambient Ω (f - g)))
        (d2Within Ω (ambient Ω f) - d2Within Ω (ambient Ω g)) (closure Ω) := by
  have hu := uniqueDiffOn_closure hΩ
  have hc : ContDiffOn ℝ 2 (ambient Ω (f - g)) (closure Ω) := by
    rw [dh_ambient_sub]
    exact hf.1.sub hg.1
  have hd : EqOn (dWithin Ω (ambient Ω (f - g)))
      (dWithin Ω (ambient Ω f) - dWithin Ω (ambient Ω g)) (closure Ω) := by
    intro x hx
    change fderivWithin ℝ (ambient Ω (f - g)) (closure Ω) x = _
    rw [dh_ambient_sub]
    exact fderivWithin_sub (hu x hx)
      (hf.1.differentiableOn (by norm_num) x hx)
      (hg.1.differentiableOn (by norm_num) x hx)
  refine ⟨c2Regular_of_contDiffOn hΩ hc, hd, ?_⟩
  intro x hx
  have hf' : ContDiffOn ℝ 1 (dWithin Ω (ambient Ω f)) (closure Ω) :=
    hf.1.fderivWithin hu (by norm_num)
  have hg' : ContDiffOn ℝ 1 (dWithin Ω (ambient Ω g)) (closure Ω) :=
    hg.1.fderivWithin hu (by norm_num)
  change fderivWithin ℝ (dWithin Ω (ambient Ω (f - g))) (closure Ω) x = _
  rw [fderivWithin_congr' hd hx]
  exact fderivWithin_sub (hu x hx)
    (hf'.differentiableOn (by norm_num) x hx)
    (hg'.differentiableOn (by norm_num) x hx)
/-- Each pointwise jet is bounded by the full second-jet norm. -/
 lemma dh_point_jets {f : Scalar n} (hf : C2Regular Ω f)
    {x : E n} (hx : x ∈ closure Ω) :
    ‖f x‖ ≤ c2Norm Ω f ∧
      ‖dWithin Ω f x‖ ≤ c2Norm Ω f ∧
      ‖d2Within Ω f x‖ ≤ c2Norm Ω f := by
  have h0 := dh_sup_nonneg (Ω := Ω) f
  have h1 := dh_sup_nonneg (Ω := Ω) (dWithin Ω f)
  have h2 := dh_sup_nonneg (Ω := Ω) (d2Within Ω f)
  unfold c2Norm c1Norm
  exact ⟨by linarith only [dh_norm_le_sup hf.2.1 hx, h1, h2],
    by linarith only [dh_norm_le_sup hf.2.2.1 hx, h0, h2],
    by linarith only [dh_norm_le_sup hf.2.2.2 hx, h0, h1]⟩
/-- A pairwise increment estimate transfers finiteness and bounds the seminorm. -/
 lemma dh_holder_pairwise_bound {θ : ℝ} {f g v : KFun Ω}
    (hf : HolderFinite Ω θ (ambient Ω f))
    (hg : HolderFinite Ω θ (ambient Ω g))
    (h : ∀ x y : E n, ‖ambient Ω v x - ambient Ω v y‖ ≤
      ‖ambient Ω f x - ambient Ω f y‖ + ‖ambient Ω g x - ambient Ω g y‖) :
    HolderFinite Ω θ (ambient Ω v) ∧
      holderSeminorm Ω θ (ambient Ω v) ≤
        holderSeminorm Ω θ (ambient Ω f) + holderSeminorm Ω θ (ambient Ω g) := by
  have hf0 : 0 ≤ holderSeminorm Ω θ (ambient Ω f) :=
    le_csSup hf (Set.mem_insert 0 _)
  have hg0 : 0 ≤ holderSeminorm Ω θ (ambient Ω g) :=
    le_csSup hg (Set.mem_insert 0 _)
  have hb : ∀ r ∈ holderValues Ω θ (ambient Ω v),
      r ≤ holderSeminorm Ω θ (ambient Ω f) + holderSeminorm Ω θ (ambient Ω g) := by
    intro r hr
    change r ∈ insert 0 {z | ∃ x ∈ closure Ω, ∃ y ∈ closure Ω,
      x ≠ y ∧ z = ‖ambient Ω v x - ambient Ω v y‖ / ‖x - y‖ ^ θ} at hr
    rcases Set.mem_insert_iff.mp hr with he | he
    · rw [he]
      exact add_nonneg hf0 hg0
    · obtain ⟨x, hx, y, hy, hxy, rfl⟩ := he
      have hfp : ‖ambient Ω f x - ambient Ω f y‖ / ‖x - y‖ ^ θ ≤
          holderSeminorm Ω θ (ambient Ω f) :=
        le_csSup hf (Set.mem_insert_of_mem 0 ⟨x, hx, y, hy, hxy, rfl⟩)
      have hgp : ‖ambient Ω g x - ambient Ω g y‖ / ‖x - y‖ ^ θ ≤
          holderSeminorm Ω θ (ambient Ω g) :=
        le_csSup hg (Set.mem_insert_of_mem 0 ⟨x, hx, y, hy, hxy, rfl⟩)
      calc
        _ ≤ (‖ambient Ω f x - ambient Ω f y‖ +
            ‖ambient Ω g x - ambient Ω g y‖) / ‖x - y‖ ^ θ :=
          div_le_div_of_nonneg_right (h x y) (Real.rpow_nonneg (norm_nonneg _) _)
        _ = _ + _ := add_div _ _ _
        _ ≤ _ := add_le_add hfp hgp
  exact ⟨⟨_, hb⟩, csSup_le ⟨0, Set.mem_insert 0 _⟩ hb⟩
/-- The difference norm controls the change of the Hölder norm. -/
 lemma dh_holder_triangle {θ : ℝ} {f g : KFun Ω}
    (hf : HolderFinite Ω θ (ambient Ω f))
    (hg : HolderFinite Ω θ (ambient Ω g)) :
    holderNorm Ω θ (ambient Ω f) ≤
      holderNorm Ω θ (ambient Ω (f - g)) + holderNorm Ω θ (ambient Ω g) := by
  have hd : HolderFinite Ω θ (ambient Ω (f - g)) := by
    apply (dh_holder_pairwise_bound (v := f - g) hf hg ?_).1
    intro x y
    rw [dh_ambient_sub]
    simp only [Pi.sub_apply]
    have he : (ambient Ω f x - ambient Ω g x) - (ambient Ω f y - ambient Ω g y) =
        (ambient Ω f x - ambient Ω f y) - (ambient Ω g x - ambient Ω g y) := by ring
    rw [he]
    exact norm_sub_le _ _
  have hs := (dh_holder_pairwise_bound (v := f) hd hg (by
    intro x y
    rw [dh_ambient_sub]
    simp only [Pi.sub_apply]
    have he : ambient Ω f x - ambient Ω f y =
        ((ambient Ω f x - ambient Ω g x) - (ambient Ω f y - ambient Ω g y)) +
        (ambient Ω g x - ambient Ω g y) := by ring
    rw [he]
    exact norm_add_le _ _)).2
  have hv : ‖f‖ ≤ ‖f - g‖ + ‖g‖ := by
    calc
      ‖f‖ = ‖(f - g) + g‖ := by rw [sub_add_cancel]
      _ ≤ _ := norm_add_le _ _
  unfold holderNorm
  rw [(supNorm_ambient Ω f).2, (supNorm_ambient Ω (f - g)).2, (supNorm_ambient Ω g).2]
  linarith only [hs, hv]
/-- Splitting off a fixed nonnegative lag is valid by the semigroup law. -/
 lemma dh_heat_factor (H : NeumannHeat Ω φ) {r q : ℝ}
    (hr : 0 ≤ r) (hrq : r ≤ q) (f : KFun Ω) :
    H.op q f = H.op r (H.op (q - r) f) := by
  have he : r + (q - r) = q := by ring
  calc
    _ = H.op (r + (q - r)) f := by rw [he]
    _ = _ := by
      rw [H.spec.add r (q - r) hr (sub_nonneg.mpr hrq),
        ContinuousLinearMap.comp_apply]
/-- A local Hölder bound at the terminal time and the value bound away from
it give a scalar integrable majorant for all the second jets. -/
 lemma dh_second_majorant (hn : 0 < n) (hΩ : IsSmoothBoundedDomain Ω φ)
    (H : NeumannHeat Ω φ) {F : ℝ → KFun Ω} {a b t θ : ℝ}
    (hat : a < t) (htb : t ≤ b) (hθ0 : 0 < θ) (hθ1 : θ < 1)
    (hFc : ContinuousOn F (Icc a b))
    (hFθ : HolderTimeContinuous Ω θ (Icc a b) F) :
    ∃ M : ℝ → ℝ, IntegrableOn M (Ioo a t) ∧
      ∀ s ∈ Ioo a t, c2Norm Ω (ambient Ω (H.op (t - s) (F s))) ≤ M s := by
  obtain ⟨C₀, hC₀, hbasic⟩ := heat_basic_estimates hn hΩ H
  obtain ⟨C₁, hC₁, hholder⟩ := heat_holder_second_estimate hn hΩ H hθ0 hθ1
  obtain ⟨B, hB⟩ := isCompact_Icc.bddAbove_image hFc.norm
  have hb : ∀ s ∈ Icc a b, ‖F s‖ ≤ B :=
    fun s hs => hB (Set.mem_image_of_mem _ hs)
  have htmem : t ∈ Icc a b := ⟨hat.le, htb⟩
  have hb0 : 0 ≤ B := (norm_nonneg (F t)).trans (hb t htmem)
  obtain ⟨δ, hδ, hclose⟩ :=
    Metric.tendsto_nhdsWithin_nhds.mp (hFθ.2 t htmem) 1 zero_lt_one
  let r : ℝ := min 1 (δ / 2)
  have hr : 0 < r := lt_min zero_lt_one (by linarith only [hδ])
  have hr1 : r ≤ 1 := min_le_left _ _
  have hrδ : r ≤ δ / 2 := min_le_right _ _
  let L := C₀ * r ^ (-1 : ℝ) * B
  let K := C₁ * (1 + holderNorm Ω θ (ambient Ω (F t)))
  have hL : 0 ≤ L :=
    mul_nonneg (mul_nonneg hC₀.le (Real.rpow_nonneg hr.le _)) hb0
  have hW : 0 ≤ holderNorm Ω θ (ambient Ω (F t)) := by
    unfold holderNorm
    exact add_nonneg (dh_sup_nonneg (Ω := Ω) (ambient Ω (F t)))
      (le_csSup (hFθ.1 t htmem) (Set.mem_insert 0 _))
  have hK : 0 ≤ K := mul_nonneg hC₁.le (by linarith only [hW])
  let M : ℝ → ℝ := fun s => L + K * (t - s) ^ (-1 + θ / 2)
  have hp : (1 - θ / 2 : ℝ) < 1 := by linarith only [hθ0]
  have hi₀ : IntervalIntegrable (fun x : ℝ => x ^ (-(1 - θ / 2))) volume
      (t - t) (t - a) := Chemotaxis.PDE.rpow_neg_intervalIntegrable hp
  have hi₁ : IntervalIntegrable (fun s : ℝ => (t - s) ^ (-1 + θ / 2)) volume a t := by
    have he : (-(1 - θ / 2) : ℝ) = -1 + θ / 2 := by ring
    rw [← he]
    simpa only [sub_sub_cancel] using (hi₀.comp_sub_left t).symm
  have hiL : IntervalIntegrable (fun _ : ℝ => L) volume a t :=
    intervalIntegrable_const
  refine ⟨M, (intervalIntegrable_iff_integrableOn_Ioo_of_le hat.le).mp
    (hiL.add (hi₁.const_mul K)), ?_⟩
  intro s hs
  have hss : s ∈ Icc a b := ⟨hs.1.le, hs.2.le.trans htb⟩
  have hlag : 0 < t - s := sub_pos.mpr hs.2
  by_cases hnear : t - s < r
  · have hdist : dist s t < δ := by
      rw [Real.dist_eq, abs_of_nonpos (sub_nonpos.mpr hs.2.le)]
      linarith only [hnear, hrδ, hδ]
    have hd := hclose hss hdist
    rw [Real.dist_eq, sub_zero] at hd
    have hw : holderNorm Ω θ (ambient Ω (F s)) ≤
        1 + holderNorm Ω θ (ambient Ω (F t)) := by
      have htri := dh_holder_triangle (hFθ.1 s hss) (hFθ.1 t htmem)
      linarith only [htri, (le_abs_self _).trans_lt hd]
    have hlag1 : t - s ∈ Ioc (0 : ℝ) 1 := ⟨hlag, hnear.le.trans hr1⟩
    have hpow : 0 ≤ C₁ * (t - s) ^ (-1 + θ / 2) :=
      mul_nonneg hC₁.le (Real.rpow_nonneg hlag.le _)
    calc
      _ ≤ c2Norm Ω (ambient Ω (H.op (t - s) (F s))) +
          ‖H.dt (t - s) (F s)‖ := le_add_of_nonneg_right (norm_nonneg _)
      _ ≤ C₁ * (t - s) ^ (-1 + θ / 2) * holderNorm Ω θ (ambient Ω (F s)) :=
        hholder (t - s) hlag1 (F s) (hFθ.1 s hss)
      _ ≤ C₁ * (t - s) ^ (-1 + θ / 2) *
          (1 + holderNorm Ω θ (ambient Ω (F t))) :=
        mul_le_mul_of_nonneg_left hw hpow
      _ = K * (t - s) ^ (-1 + θ / 2) := by dsimp only [K]; ring
      _ ≤ M s := le_add_of_nonneg_left hL
  · have hfar : r ≤ t - s := le_of_not_gt hnear
    let g := H.op (t - s - r) (F s)
    have hg : ‖g‖ ≤ B :=
      (H.spec.contractive (t - s - r) (sub_nonneg.mpr hfar) (F s)).trans (hb s hss)
    rw [dh_heat_factor H hr.le hfar (F s)]
    change c2Norm Ω (ambient Ω (H.op r g)) ≤ M s
    calc
      _ ≤ c2Norm Ω (ambient Ω (H.op r g)) + ‖H.dt r g‖ :=
        le_add_of_nonneg_right (norm_nonneg _)
      _ ≤ C₀ * r ^ (-1 : ℝ) * ‖g‖ := (hbasic r ⟨hr, hr1⟩ g).2
      _ ≤ L := mul_le_mul_of_nonneg_left hg
        (mul_nonneg hC₀.le (Real.rpow_nonneg hr.le _))
      _ ≤ M s := le_add_of_nonneg_right
        (mul_nonneg hK (Real.rpow_nonneg hlag.le _))
/-- A bounded linear jet on classical data is continuous along the heat
integrand: locally a fixed positive lag supplies its uniform bound. -/
 lemma dh_jet_time {Y : Type*} [NormedAddCommGroup Y]
    (hn : 0 < n) (hΩ : IsSmoothBoundedDomain Ω φ) (H : NeumannHeat Ω φ)
    {F : ℝ → KFun Ω} {a b t : ℝ} (ht : t ≤ b)
    (hFc : ContinuousOn F (Icc a b)) (J : KFun Ω → Y)
    (hJ : ∀ {u : KFun Ω}, C2Regular Ω (ambient Ω u) →
      ‖J u‖ ≤ c2Norm Ω (ambient Ω u))
    (hsub : ∀ {u v : KFun Ω}, C2Regular Ω (ambient Ω u) →
      C2Regular Ω (ambient Ω v) → J (u - v) = J u - J v) :
    ContinuousOn (fun s => J (H.op (t - s) (F s))) (Ioo a t) := by
  obtain ⟨C, hC, hbasic⟩ := heat_basic_estimates hn hΩ H
  intro s₀ hs₀
  let r : ℝ := min 1 ((t - s₀) / 2)
  have hr : 0 < r := lt_min zero_lt_one (by linarith only [hs₀.2])
  have hr1 : r ≤ 1 := min_le_left _ _
  have hrhalf : r ≤ (t - s₀) / 2 := min_le_right _ _
  have hs₀' : s₀ ∈ Ioo a (t - r) :=
    ⟨hs₀.1, by linarith only [hrhalf, hs₀.2]⟩
  let K := C * r ^ (-1 : ℝ)
  have hK : 0 ≤ K := mul_nonneg hC.le (Real.rpow_nonneg hr.le _)
  have hLip : LipschitzWith ⟨K, hK⟩ (fun f : KFun Ω => J (H.op r f)) := by
    apply LipschitzWith.of_dist_le_mul
    intro f g
    simp only [dist_eq_norm]
    change ‖J (H.op r f) - J (H.op r g)‖ ≤ K * ‖f - g‖
    rw [← hsub ((H.spec.classical f).1 r hr) ((H.spec.classical g).1 r hr), ← map_sub]
    calc
      _ ≤ c2Norm Ω (ambient Ω (H.op r (f - g))) :=
        hJ ((H.spec.classical (f - g)).1 r hr)
      _ ≤ _ + ‖H.dt r (f - g)‖ := le_add_of_nonneg_right (norm_nonneg _)
      _ ≤ K * ‖f - g‖ := (hbasic r ⟨hr, hr1⟩ (f - g)).2
  have hOc : ContinuousOn (fun s : ℝ => H.op (t - r - s)) (Ioo a (t - r)) :=
    H.spec.norm_continuous.comp'
      (continuous_const.sub continuous_id).continuousOn
      (fun _ hs => sub_pos.mpr hs.2)
  have hFc' : ContinuousOn F (Ioo a (t - r)) :=
    hFc.mono (fun _ hs => ⟨hs.1.le, by linarith only [hs.2, ht, hr]⟩)
  have hc := hOc.clm_apply hFc'
  have hloc : ContinuousOn (fun s => J (H.op (t - s) (F s))) (Ioo a (t - r)) := by
    apply (hLip.continuous.comp_continuousOn hc).congr
    intro s hs
    change J (H.op (t - s) (F s)) = J (H.op r (H.op (t - r - s) (F s)))
    have he : t - s - r = t - r - s := by ring
    rw [dh_heat_factor H hr.le (by linarith only [hs.2] : r ≤ t - s) (F s), he]
  exact ((hloc s₀ hs₀').continuousAt (isOpen_Ioo.mem_nhds hs₀')).continuousWithinAt
/-- Two dominated spatial differentiations identify the second jet in the interior. -/
 lemma dh_integrated_second_jet (hΩ : IsSmoothBoundedDomain Ω φ)
    {a t : ℝ} {v : KFun Ω}
    (F : ℝ → KFun Ω) (b : ℝ → ℝ) (hb : IntegrableOn b (Ioo a t))
    (hreg : ∀ s ∈ Ioo a t, C2Regular Ω (ambient Ω (F s)))
    (hbound : ∀ s ∈ Ioo a t, c2Norm Ω (ambient Ω (F s)) ≤ b s)
    (hc : ContinuousOn F (Ioo a t))
    (hc1 : ∀ x ∈ Ω, ContinuousOn (fun s => dWithin Ω (ambient Ω (F s)) x)
      (Ioo a t))
    (hc2 : ∀ x ∈ Ω, ContinuousOn (fun s => d2Within Ω (ambient Ω (F s)) x)
      (Ioo a t))
    (he : ∀ x ∈ closure Ω, ambient Ω v x =
      ∫ s in Ioo a t, ambient Ω (F s) x) :
    ∀ x ∈ Ω, d2Within Ω (ambient Ω v) x =
      ∫ s in Ioo a t, d2Within Ω (ambient Ω (F s)) x := by
  let μ : Measure ℝ := volume.restrict (Ioo a t)
  let F₀ : E n → ℝ → ℝ := fun x s => ambient Ω (F s) x
  let F₁ : E n → ℝ → E n →L[ℝ] ℝ := fun x s => dWithin Ω (ambient Ω (F s)) x
  let F₂ : E n → ℝ → E n →L[ℝ] (E n →L[ℝ] ℝ) :=
    fun x s => d2Within Ω (ambient Ω (F s)) x
  have hae : ∀ᵐ s ∂μ, s ∈ Ioo a t := ae_restrict_mem measurableSet_Ioo
  have hb' : Integrable b μ := hb
  have hpoint : ∀ s ∈ Ioo a t, ∀ x ∈ closure Ω,
      ‖F₀ x s‖ ≤ b s ∧ ‖F₁ x s‖ ≤ b s ∧ ‖F₂ x s‖ ≤ b s := by
    intro s hs x hx
    obtain ⟨h0, h1, h2⟩ := dh_point_jets (hreg s hs) hx
    exact ⟨h0.trans (hbound s hs), h1.trans (hbound s hs),
      h2.trans (hbound s hs)⟩
  have hm0 (x : E n) (hx : x ∈ closure Ω) : AEStronglyMeasurable (F₀ x) μ := by
    have h := (BoundedContinuousFunction.evalCLM ℝ
      (⟨x, hx⟩ : ↥(closure Ω))).continuous.comp_continuousOn hc
    apply ContinuousOn.aestronglyMeasurable _ measurableSet_Ioo
    apply h.congr
    intro s _
    exact ambient_apply (F s) hx
  have hm1 (x : E n) (hx : x ∈ Ω) : AEStronglyMeasurable (F₁ x) μ :=
    (hc1 x hx).aestronglyMeasurable measurableSet_Ioo
  have hm2 (x : E n) (hx : x ∈ Ω) : AEStronglyMeasurable (F₂ x) μ :=
    (hc2 x hx).aestronglyMeasurable measurableSet_Ioo
  have hi0 (x : E n) (hx : x ∈ closure Ω) : Integrable (F₀ x) μ :=
    hb'.mono' (hm0 x hx) (hae.mono fun s hs => (hpoint s hs x hx).1)
  have hi1 (x : E n) (hx : x ∈ Ω) : Integrable (F₁ x) μ :=
    hb'.mono' (hm1 x hx)
      (hae.mono fun s hs => (hpoint s hs x (subset_closure hx)).2.1)
  have hD1 (x : E n) (hx : x ∈ Ω) :
      HasFDerivAt (fun y => ∫ s, F₀ y s ∂μ) (∫ s, F₁ x s ∂μ) x := by
    apply hasFDerivAt_integral_of_dominated_of_fderiv_le
      (F' := F₁) (s := Ω) (hΩ.isOpen.mem_nhds hx)
    · filter_upwards [hΩ.isOpen.mem_nhds hx] with y hy
      exact hm0 y (subset_closure hy)
    · exact hi0 x (subset_closure hx)
    · exact hm1 x hx
    · exact hae.mono fun s hs y hy => (hpoint s hs y (subset_closure hy)).2.1
    · exact hb'
    · filter_upwards [hae] with s hs y hy
      have hd := ((hreg s hs).1.differentiableOn (by norm_num)
        y (subset_closure hy)).hasFDerivWithinAt
      exact hd.hasFDerivAt (mem_of_superset (hΩ.isOpen.mem_nhds hy) subset_closure)
  have hE1 (x : E n) (hx : x ∈ Ω) :
      dWithin Ω (ambient Ω v) x = ∫ s, F₁ x s ∂μ := by
    have hEq : ambient Ω v =ᶠ[𝓝 x] (fun y => ∫ s, F₀ y s ∂μ) := by
      filter_upwards [hΩ.isOpen.mem_nhds hx] with y hy
      exact he y (subset_closure hy)
    rw [dWithin_eq_fderiv hΩ.isOpen _ hx, ((hD1 x hx).congr_of_eventuallyEq hEq).fderiv]
  have hD2 (x : E n) (hx : x ∈ Ω) :
      HasFDerivAt (fun y => ∫ s, F₁ y s ∂μ) (∫ s, F₂ x s ∂μ) x := by
    apply hasFDerivAt_integral_of_dominated_of_fderiv_le
      (F' := F₂) (s := Ω) (hΩ.isOpen.mem_nhds hx)
    · filter_upwards [hΩ.isOpen.mem_nhds hx] with y hy
      exact hm1 y hy
    · exact hi1 x hx
    · exact hm2 x hx
    · exact hae.mono fun s hs y hy => (hpoint s hs y (subset_closure hy)).2.2
    · exact hb'
    · filter_upwards [hae] with s hs y hy
      have hcd : ContDiffOn ℝ 1 (dWithin Ω (ambient Ω (F s))) (closure Ω) :=
        (hreg s hs).1.fderivWithin (uniqueDiffOn_closure hΩ) (by norm_num)
      have hd := (hcd.differentiableOn (by norm_num)
        y (subset_closure hy)).hasFDerivWithinAt
      exact hd.hasFDerivAt (mem_of_superset (hΩ.isOpen.mem_nhds hy) subset_closure)
  have hE2 (x : E n) (hx : x ∈ Ω) :
      d2Within Ω (ambient Ω v) x = ∫ s, F₂ x s ∂μ := by
    have hEq : dWithin Ω (ambient Ω v) =ᶠ[𝓝 x] (fun y => ∫ s, F₁ y s ∂μ) := by
      filter_upwards [hΩ.isOpen.mem_nhds hx] with y hy
      exact hE1 y hy
    rw [d2Within, fderivWithin_of_mem_nhds
      (mem_of_superset (hΩ.isOpen.mem_nhds hx) subset_closure),
      ((hD2 x hx).congr_of_eventuallyEq hEq).fderiv]
  exact hE2
open scoped BigOperators in

/-- Trace of the second jet, as a continuous linear functional. -/
 def dh_trace (n : ℕ) :
    (E n →L[ℝ] (E n →L[ℝ] ℝ)) →L[ℝ] ℝ :=
  ∑ i : Fin n,
    (ContinuousLinearMap.apply ℝ ℝ (EuclideanSpace.single i (1 : ℝ))).comp
      (ContinuousLinearMap.apply ℝ (E n →L[ℝ] ℝ) (EuclideanSpace.single i (1 : ℝ)))
/-- The trace functional is the concrete within Laplacian. -/
 lemma dh_trace_apply (f : Scalar n) (x : E n) :
    dh_trace n (d2Within Ω f x) = heatLaplacian Ω f x := by
  (simp only [dh_trace, heatLaplacian, _root_.sum_apply,
    ContinuousLinearMap.comp_apply]; rfl)
/-- The ambient representative is continuous on the closure. -/
 lemma dh_ambient_cont (f : KFun Ω) : ContinuousOn (ambient Ω f) (closure Ω) := by
  apply continuousOn_iff_continuous_domRestrict.mpr
  change Continuous (fun x : ↥(closure Ω) => ambient Ω f x)
  have he : (fun x : ↥(closure Ω) => ambient Ω f x) = fun x => f x := by
    funext x
    exact ambient_apply f x.property
  rw [he]
  exact f.continuous
/-- The second-jet graph retains the Neumann condition in its first component. -/
 def dh_secondGraph (Ω : Set (E n)) (φ : E n → ℝ) : Set (dh_SecondPair Ω) :=
  {p | p.1 ∈ dh_firstGraph Ω φ ∧ C2Regular Ω (ambient Ω p.1.1) ∧
    ∀ x : ↥(closure Ω), p.2 x = d2Within Ω (ambient Ω p.1.1) x}
/-- Package the two derivative traces of a classical function. -/
 def dh_secondPair (hΩ : IsSmoothBoundedDomain Ω φ) (f : KFun Ω)
    (hf : C2Regular Ω (ambient Ω f)) : dh_SecondPair Ω := by
  refine (dh_firstPair hΩ f (c2_controls_c1 hΩ hf).1,
    { toFun := fun x => d2Within Ω (ambient Ω f) x
      continuous_toFun := ?_
      map_bounded' := ?_ })
  · have h1 : ContDiffOn ℝ 1 (dWithin Ω (ambient Ω f)) (closure Ω) :=
      hf.1.fderivWithin (uniqueDiffOn_closure hΩ) (by norm_num)
    exact continuousOn_iff_continuous_domRestrict.mp
      (h1.continuousOn_fderivWithin (uniqueDiffOn_closure hΩ) le_rfl)
  · refine ⟨2 * supNorm Ω (d2Within Ω (ambient Ω f)), ?_⟩
    intro x y
    calc
      dist _ _ ≤ ‖d2Within Ω (ambient Ω f) x‖ +
          ‖d2Within Ω (ambient Ω f) y‖ := dist_le_norm_add_norm _ _
      _ ≤ _ := by
        linarith only [dh_norm_le_sup hf.2.2.2 x.property,
          dh_norm_le_sup hf.2.2.2 y.property]
/-- The canonical second-jet pair lies in the graph. -/
 lemma dh_secondPair_mem (hΩ : IsSmoothBoundedDomain Ω φ) {f : KFun Ω}
    (hf : C2Regular Ω (ambient Ω f)) (hb : NeumannBC Ω φ (ambient Ω f)) :
    dh_secondPair hΩ f hf ∈ dh_secondGraph Ω φ :=
  ⟨dh_firstPair_mem hΩ (c2_controls_c1 hΩ hf).1 hb, hf, fun _ => rfl⟩
/-- The second-jet graph is stable under addition. -/
 lemma dh_secondGraph_add (hΩ : IsSmoothBoundedDomain Ω φ)
    {p q : dh_SecondPair Ω} (hp : p ∈ dh_secondGraph Ω φ)
    (hq : q ∈ dh_secondGraph Ω φ) : p + q ∈ dh_secondGraph Ω φ := by
  have hfirst : (p + q).1 ∈ dh_firstGraph Ω φ := dh_firstGraph_add hΩ hp.1 hq.1
  have he : ambient Ω ((p + q).1.1) = ambient Ω p.1.1 + ambient Ω q.1.1 := by
    classical
    funext x
    by_cases hx : x ∈ closure Ω <;> simp [ambient, hx]
  have hc : ContDiffOn ℝ 2 (ambient Ω ((p + q).1.1)) (closure Ω) := by
    rw [he]
    exact hp.2.1.1.add hq.2.1.1
  have hd : EqOn (dWithin Ω (ambient Ω ((p + q).1.1)))
      (dWithin Ω (ambient Ω p.1.1) + dWithin Ω (ambient Ω q.1.1)) (closure Ω) := by
    intro x hx
    let y : ↥(closure Ω) := ⟨x, hx⟩
    have h := hfirst.2.2 y
    change p.1.2 y + q.1.2 y = dWithin Ω (ambient Ω ((p + q).1.1)) x at h
    rw [hp.1.2.2 y, hq.1.2.2 y] at h
    exact h.symm
  have hu := uniqueDiffOn_closure hΩ
  have hp' : ContDiffOn ℝ 1 (dWithin Ω (ambient Ω p.1.1)) (closure Ω) :=
    hp.2.1.1.fderivWithin hu (by norm_num)
  have hq' : ContDiffOn ℝ 1 (dWithin Ω (ambient Ω q.1.1)) (closure Ω) :=
    hq.2.1.1.fderivWithin hu (by norm_num)
  refine ⟨hfirst, c2Regular_of_contDiffOn hΩ hc, ?_⟩
  intro x
  change p.2 x + q.2 x = fderivWithin ℝ
    (dWithin Ω (ambient Ω ((p + q).1.1))) (closure Ω) x
  rw [hp.2.2 x, hq.2.2 x, fderivWithin_congr' hd x.property]
  exact (fderivWithin_add (hu x x.property)
    (hp'.differentiableOn (by norm_num) x x.property)
    (hq'.differentiableOn (by norm_num) x x.property)).symm
/-- The second-jet graph is stable under scalar multiplication. -/
 lemma dh_secondGraph_smul (hΩ : IsSmoothBoundedDomain Ω φ)
    (c : ℝ) {p : dh_SecondPair Ω} (hp : p ∈ dh_secondGraph Ω φ) :
    c • p ∈ dh_secondGraph Ω φ := by
  have hfirst : (c • p).1 ∈ dh_firstGraph Ω φ := dh_firstGraph_smul hΩ c hp.1
  have he : ambient Ω ((c • p).1.1) = c • ambient Ω p.1.1 := by
    classical
    funext x
    by_cases hx : x ∈ closure Ω <;> simp [ambient, hx]
  have hc : ContDiffOn ℝ 2 (ambient Ω ((c • p).1.1)) (closure Ω) := by
    rw [he]
    exact contDiffOn_const.smul hp.2.1.1
  have hd : EqOn (dWithin Ω (ambient Ω ((c • p).1.1)))
      (c • dWithin Ω (ambient Ω p.1.1)) (closure Ω) := by
    intro x hx
    let y : ↥(closure Ω) := ⟨x, hx⟩
    have h := hfirst.2.2 y
    change c • p.1.2 y = dWithin Ω (ambient Ω ((c • p).1.1)) x at h
    rw [hp.1.2.2 y] at h
    exact h.symm
  have hu := uniqueDiffOn_closure hΩ
  have hp' : ContDiffOn ℝ 1 (dWithin Ω (ambient Ω p.1.1)) (closure Ω) :=
    hp.2.1.1.fderivWithin hu (by norm_num)
  refine ⟨hfirst, c2Regular_of_contDiffOn hΩ hc, ?_⟩
  intro x
  change c • p.2 x = fderivWithin ℝ
    (dWithin Ω (ambient Ω ((c • p).1.1))) (closure Ω) x
  rw [hp.2.2 x, fderivWithin_congr' hd x.property]
  exact (fderivWithin_const_smul (hu x x.property)
    (hp'.differentiableOn (by norm_num) x x.property) c).symm
/-- Linearity implies convexity of the second-jet graph. -/
 lemma dh_secondGraph_convex (hΩ : IsSmoothBoundedDomain Ω φ) :
    Convex ℝ (dh_secondGraph Ω φ) := by
  intro p hp q hq c d _ _ _
  exact dh_secondGraph_add hΩ (dh_secondGraph_smul hΩ c hp) (dh_secondGraph_smul hΩ d hq)
/-- The product distance and the concrete C² distance control one another. -/
 lemma dh_secondGraph_dist (hΩ : IsSmoothBoundedDomain Ω φ)
    {p q : dh_SecondPair Ω} (hp : p ∈ dh_secondGraph Ω φ)
    (hq : q ∈ dh_secondGraph Ω φ) :
    c2Norm Ω (ambient Ω (p.1.1 - q.1.1)) ≤ 3 * dist p q ∧
      dist p q ≤ c2Norm Ω (ambient Ω (p.1.1 - q.1.1)) := by
  obtain ⟨hreg, _, hd⟩ := dh_sub_jets hΩ hp.2.1 hq.2.1
  have hpoint (x : ↥(closure Ω)) :
      (p.2 - q.2) x = d2Within Ω (ambient Ω (p.1.1 - q.1.1)) x := by
    change p.2 x - q.2 x = _
    (rw [hp.2.2 x, hq.2.2 x, hd x.property]; rfl)
  have hsup : supNorm Ω (d2Within Ω (ambient Ω (p.1.1 - q.1.1))) = ‖p.2 - q.2‖ := by
    apply le_antisymm
    · apply dh_sup_le (norm_nonneg _)
      intro x hx
      rw [← hpoint (⟨x, hx⟩ : ↥(closure Ω))]
      exact BoundedContinuousFunction.norm_coe_le_norm _ _
    · apply (BoundedContinuousFunction.norm_le (dh_sup_nonneg _)).2
      intro x
      rw [hpoint x]
      exact dh_norm_le_sup hreg.2.2.2 x.property
  obtain ⟨h1, h2⟩ := dh_firstGraph_dist hΩ hp.1 hq.1
  rw [dist_eq_norm] at h1 h2
  rw [c2Norm, hsup, dist_eq_norm, Prod.norm_def]
  change c1Norm Ω (ambient Ω (p.1.1 - q.1.1)) + ‖p.2 - q.2‖ ≤
      3 * max ‖p.1 - q.1‖ ‖p.2 - q.2‖ ∧
    max ‖p.1 - q.1‖ ‖p.2 - q.2‖ ≤
      c1Norm Ω (ambient Ω (p.1.1 - q.1.1)) + ‖p.2 - q.2‖
  refine ⟨?_, max_le (h2.trans (le_add_of_nonneg_right (norm_nonneg _)))
    (le_add_of_nonneg_left ((norm_nonneg _).trans h2))⟩
  linarith only [h1, le_max_left ‖p.1 - q.1‖ ‖p.2 - q.2‖,
    le_max_right ‖p.1 - q.1‖ ‖p.2 - q.2‖]
/-- Completeness of the C² norm and closure of the Neumann condition
make the second-jet graph closed in the product of Banach spaces. -/
 lemma dh_secondGraph_closed (hΩ : IsSmoothBoundedDomain Ω φ) :
    IsClosed (dh_secondGraph Ω φ) := by
  apply isClosed_of_closure_subset
  intro p hp
  obtain ⟨u, hu, hlim⟩ := mem_closure_iff_seq_limit.mp hp
  let f : ℕ → KFun Ω := fun j => (u j).1.1
  have hf (j : ℕ) : C2Regular Ω (ambient Ω (f j)) := (hu j).2.1
  have hC : CauchyFor (fun v w => c2Norm Ω (ambient Ω (v - w))) f := by
    intro ε hε
    obtain ⟨N, hN⟩ := Metric.tendsto_atTop.mp hlim (ε / 6) (by positivity)
    refine ⟨N, ?_⟩
    intro i hi j hj
    have htri := dist_triangle (u i) p (u j)
    rw [dist_comm p (u j)] at htri
    have hb := (dh_secondGraph_dist hΩ (hu i) (hu j)).1
    change c2Norm Ω (ambient Ω (f i - f j)) ≤ 3 * dist (u i) (u j) at hb
    linarith only [hb, htri, hN i hi, hN j hj]
  obtain ⟨g, hg, hconv⟩ := c2_complete hΩ hf hC
  have hconv1 : ConvergesFor (fun v w => c1Norm Ω (ambient Ω (v - w))) f g := by
    intro ε hε
    obtain ⟨N, hN⟩ := hconv ε hε
    refine ⟨N, ?_⟩
    intro j hj
    exact (c2_controls_c1 hΩ (dh_sub_jets hΩ (hf j) hg).1).2.trans_lt (hN j hj)
  have hbc := neumann_closed_c1 hΩ (fun j => (c2_controls_c1 hΩ (hf j)).1)
    (c2_controls_c1 hΩ hg).1 (fun j => (hu j).1.2.1) hconv1
  let q := dh_secondPair hΩ g hg
  have hq : q ∈ dh_secondGraph Ω φ := dh_secondPair_mem hΩ hg hbc
  have hlim' : Tendsto u atTop (𝓝 q) := by
    apply Metric.tendsto_atTop.mpr
    intro ε hε
    obtain ⟨N, hN⟩ := hconv ε hε
    refine ⟨N, ?_⟩
    intro j hj
    exact (dh_secondGraph_dist hΩ (hu j) hq).2.trans_lt (hN j hj)
  have hpq : p = q := by
    apply eq_of_forall_dist_le
    intro ε hε
    obtain ⟨N, hN⟩ := Metric.tendsto_atTop.mp hlim (ε / 2) (by positivity)
    obtain ⟨M, hM⟩ := Metric.tendsto_atTop.mp hlim' (ε / 2) (by positivity)
    have hNp := hN (max N M) (le_max_left N M)
    have hMq := hM (max N M) (le_max_right N M)
    have htri := dist_triangle p (u (max N M)) q
    rw [dist_comm p (u (max N M))] at htri
    linarith only [htri, hNp, hMq]
  rw [hpq]
  exact hq
/-- The heat family lifted into the closed second-jet graph. -/
 def dh_secondHeat (hΩ : IsSmoothBoundedDomain Ω φ) (H : NeumannHeat Ω φ)
    (r : ℝ) (f : KFun Ω) : dh_SecondPair Ω :=
  if hr : 0 < r then dh_secondPair hΩ (H.op r f) ((H.spec.classical f).1 r hr)
  else 0
/-- At a positive lag the heat lift belongs to the graph. -/
 lemma dh_secondHeat_mem (hΩ : IsSmoothBoundedDomain Ω φ) (H : NeumannHeat Ω φ)
    {r : ℝ} (hr : 0 < r) (f : KFun Ω) :
    dh_secondHeat hΩ H r f ∈ dh_secondGraph Ω φ := by
  simp only [dh_secondHeat, dif_pos hr]
  exact dh_secondPair_mem hΩ _ (H.spec.neumann r hr f)
/-- The value coordinate of the heat lift is the heat output itself. -/
 lemma dh_secondHeat_fst (hΩ : IsSmoothBoundedDomain Ω φ) (H : NeumannHeat Ω φ)
    {r : ℝ} (hr : 0 < r) (f : KFun Ω) :
    (dh_secondHeat hΩ H r f).1.1 = H.op r f := by
  simp only [dh_secondHeat, dif_pos hr]
  rfl
/-- The value coordinate uniquely determines an element of the second-jet graph. -/
 lemma dh_secondGraph_eq (hΩ : IsSmoothBoundedDomain Ω φ)
    {p q : dh_SecondPair Ω} (hp : p ∈ dh_secondGraph Ω φ)
    (hq : q ∈ dh_secondGraph Ω φ) (he : p.1.1 = q.1.1) : p = q := by
  apply Prod.ext (dh_firstGraph_eq hΩ hp.1 hq.1 he)
  apply BoundedContinuousFunction.ext
  intro x
  rw [hp.2.2 x, hq.2.2 x, he]
/-- A fixed positive heat lag acts continuously into the second-jet product. -/
 lemma dh_secondHeat_lip (hn : 0 < n) (hΩ : IsSmoothBoundedDomain Ω φ)
    (H : NeumannHeat Ω φ) {r : ℝ} (hr : r ∈ Ioc (0 : ℝ) 1) :
    Continuous (dh_secondHeat hΩ H r) := by
  obtain ⟨C, hC, hbasic⟩ := heat_basic_estimates hn hΩ H
  let L := C * r ^ (-1 : ℝ)
  have hL : 0 ≤ L := mul_nonneg hC.le (Real.rpow_nonneg hr.1.le _)
  have hLip : LipschitzWith ⟨L, hL⟩ (dh_secondHeat hΩ H r) := by
    apply LipschitzWith.of_dist_le_mul
    intro f g
    have hb := (dh_secondGraph_dist hΩ
      (dh_secondHeat_mem hΩ H hr.1 f) (dh_secondHeat_mem hΩ H hr.1 g)).2
    rw [dh_secondHeat_fst hΩ H hr.1 f, dh_secondHeat_fst hΩ H hr.1 g, ← map_sub] at hb
    calc
      _ ≤ c2Norm Ω (ambient Ω (H.op r (f - g))) := hb
      _ ≤ c2Norm Ω (ambient Ω (H.op r (f - g))) + ‖H.dt r (f - g)‖ :=
        le_add_of_nonneg_right (norm_nonneg _)
      _ ≤ C * r ^ (-1 : ℝ) * ‖f - g‖ := (hbasic r hr (f - g)).2
      _ = L * dist f g := by rw [dist_eq_norm]
  exact hLip.continuous
/-- The norm of the heat lift is bounded by the concrete C² norm. -/
 lemma dh_secondHeat_norm (hΩ : IsSmoothBoundedDomain Ω φ)
    (H : NeumannHeat Ω φ) {r : ℝ} (hr : 0 < r) (f : KFun Ω) :
    ‖dh_secondHeat hΩ H r f‖ ≤ c2Norm Ω (ambient Ω (H.op r f)) := by
  let p := dh_secondHeat hΩ H r f
  have hp : p ∈ dh_secondGraph Ω φ := dh_secondHeat_mem hΩ H hr f
  let K := c2Norm Ω (ambient Ω p.1.1)
  have hK : 0 ≤ K := by
    dsimp only [K, c2Norm, c1Norm]
    exact add_nonneg (add_nonneg (dh_sup_nonneg _) (dh_sup_nonneg _)) (dh_sup_nonneg _)
  have h0 : ‖p.1.1‖ ≤ K := by
    apply (BoundedContinuousFunction.norm_le hK).2
    intro x
    simpa only [ambient_apply p.1.1 x.property] using
      (dh_point_jets hp.2.1 x.property).1
  have h1 : ‖p.1.2‖ ≤ K := by
    apply (BoundedContinuousFunction.norm_le hK).2
    intro x
    rw [hp.1.2.2 x]
    exact (dh_point_jets hp.2.1 x.property).2.1
  have h2 : ‖p.2‖ ≤ K := by
    apply (BoundedContinuousFunction.norm_le hK).2
    intro x
    rw [hp.2.2 x]
    exact (dh_point_jets hp.2.1 x.property).2.2
  have h01 : ‖p.1‖ ≤ K := by
    rw [Prod.norm_def]
    exact max_le h0 h1
  have hb : ‖p‖ ≤ K := by
    rw [Prod.norm_def]
    exact max_le h01 h2
  have hv : p.1.1 = H.op r f := dh_secondHeat_fst hΩ H hr f
  change ‖p‖ ≤ c2Norm Ω (ambient Ω (H.op r f))
  rw [← hv]
  exact hb
open scoped BigOperators in

/-- Hölder continuity in time gives a bounded spatial Hölder norm on a compact interval. -/
 lemma dh_holder_uniform {a b θ : ℝ} {F : ℝ → KFun Ω}
    (hFθ : HolderTimeContinuous Ω θ (Icc a b) F) :
    ∃ B : ℝ, 0 ≤ B ∧ ∀ s ∈ Icc a b, holderNorm Ω θ (ambient Ω (F s)) ≤ B := by
  classical
  let W (s : ℝ) := holderNorm Ω θ (ambient Ω (F s))
  have hW (s : ℝ) (hs : s ∈ Icc a b) : 0 ≤ W s := by
    dsimp only [W, holderNorm]
    exact add_nonneg (dh_sup_nonneg _) (le_csSup (hFθ.1 s hs) (Set.mem_insert 0 _))
  have hlocal (t : ↥(Icc a b)) : ∃ δ : ℝ, 0 < δ ∧
      ∀ s ∈ Icc a b, dist s (t : ℝ) < δ → W s ≤ 1 + W t := by
    obtain ⟨δ, hδ, hclose⟩ :=
      Metric.tendsto_nhdsWithin_nhds.mp (hFθ.2 t t.property) 1 zero_lt_one
    refine ⟨δ, hδ, ?_⟩
    intro s hs hd
    have h := hclose hs hd
    rw [Real.dist_eq, sub_zero] at h
    have htri := dh_holder_triangle (hFθ.1 s hs) (hFθ.1 t t.property)
    change W s ≤ holderNorm Ω θ (ambient Ω (F s - F t)) + W t at htri
    linarith only [htri, (le_abs_self _).trans_lt h]
  choose δ hδ hclose using hlocal
  have hcover : Icc a b ⊆ ⋃ t : ↥(Icc a b), Metric.ball (t : ℝ) (δ t) := by
    intro s hs
    exact mem_iUnion.mpr ⟨⟨s, hs⟩, Metric.mem_ball_self (hδ ⟨s, hs⟩)⟩
  obtain ⟨J, hJ⟩ := isCompact_Icc.elim_finite_subcover
    (fun t : ↥(Icc a b) => Metric.ball (t : ℝ) (δ t)) (fun _ => Metric.isOpen_ball) hcover
  let B := ∑ t ∈ J, (1 + W t)
  have hb (t : ↥(Icc a b)) : 0 ≤ 1 + W t :=
    add_nonneg zero_le_one (hW t t.property)
  refine ⟨B, Finset.sum_nonneg (fun t _ => hb t), ?_⟩
  intro s hs
  have hmem := hJ hs
  simp only [mem_iUnion] at hmem
  obtain ⟨t, ht, hst⟩ := hmem
  exact (hclose t s hs (Metric.mem_ball.mp hst)).trans
    (Finset.single_le_sum (fun j _ => hb j) ht)
/-- A single all-positive-lag estimate controls both the spatial second jet
and the time derivative for spatially Hölder data. -/
 lemma dh_second_holder_all (hn : 0 < n) (hΩ : IsSmoothBoundedDomain Ω φ)
    (H : NeumannHeat Ω φ) {θ : ℝ} (hθ0 : 0 < θ) (hθ1 : θ < 1) :
    ∃ C : ℝ, 0 < C ∧ ∀ r : ℝ, 0 < r → ∀ f : KFun Ω,
      HolderFinite Ω θ (ambient Ω f) →
      c2Norm Ω (ambient Ω (H.op r f)) + ‖H.dt r f‖ ≤
        C * (1 + r ^ (-(1 - θ / 2))) * holderNorm Ω θ (ambient Ω f) := by
  obtain ⟨C₀, hC₀, hsmall⟩ := heat_holder_second_estimate hn hΩ H hθ0 hθ1
  obtain ⟨C₁, hC₁, hlarge⟩ := heat_large_time_estimates hn hΩ H hθ0 hθ1
  refine ⟨C₀ + C₁, add_pos hC₀ hC₁, ?_⟩
  intro r hr f hf
  let W := holderNorm Ω θ (ambient Ω f)
  have hWf : ‖f‖ ≤ W := by
    unfold W holderNorm
    rw [(supNorm_ambient Ω f).2]
    exact le_add_of_nonneg_right (le_csSup hf (Set.mem_insert 0 _))
  have hW : 0 ≤ W := (norm_nonneg _).trans hWf
  have hp : 0 ≤ r ^ (-(1 - θ / 2)) := Real.rpow_nonneg hr.le _
  by_cases h : r ≤ 1
  · have he : -1 + θ / 2 = -(1 - θ / 2) := by ring
    have hb := hsmall r ⟨hr, h⟩ f hf
    rw [he] at hb
    exact hb.trans (mul_le_mul_of_nonneg_right
      (mul_le_mul (le_add_of_nonneg_right hC₁.le)
        (le_add_of_nonneg_left zero_le_one) hp (add_nonneg hC₀.le hC₁.le)) hW)
  · obtain ⟨hfin, hb⟩ := hlarge r (le_of_not_ge h) f
    have hnon : 0 ≤ c1HolderNorm Ω θ (ambient Ω (H.op r f)) := by
      unfold c1HolderNorm c1Norm
      exact add_nonneg (add_nonneg (dh_sup_nonneg _) (dh_sup_nonneg _))
        (le_csSup hfin (Set.mem_insert 0 _))
    calc
      _ ≤ c2Norm Ω (ambient Ω (H.op r f)) + ‖H.dt r f‖ +
          c1HolderNorm Ω θ (ambient Ω (H.op r f)) := le_add_of_nonneg_right hnon
      _ ≤ C₁ * ‖f‖ := hb
      _ ≤ C₁ * W := mul_le_mul_of_nonneg_left hWf hC₁.le
      _ ≤ _ := mul_le_mul_of_nonneg_right
        (calc
          C₁ = C₁ * 1 := (mul_one _).symm
          _ ≤ (C₀ + C₁) * (1 + r ^ (-(1 - θ / 2))) :=
            mul_le_mul (le_add_of_nonneg_left hC₀.le)
              (le_add_of_nonneg_right hp) zero_le_one (add_nonneg hC₀.le hC₁.le)) hW
/-- The second-jet lift depends continuously on positive lag and the varying input. -/
 lemma dh_secondHeat_cont {X : Type*} [TopologicalSpace X]
    (hn : 0 < n) (hΩ : IsSmoothBoundedDomain Ω φ) (H : NeumannHeat Ω φ)
    {S : Set X} {r : X → ℝ} {f : X → KFun Ω}
    (hr : ContinuousOn r S) (hf : ContinuousOn f S) (hp : ∀ x ∈ S, 0 < r x) :
    ContinuousOn (fun x => dh_secondHeat hΩ H (r x) (f x)) S := by
  intro x hx
  let d := min 1 (r x / 2)
  have hd : 0 < d := lt_min zero_lt_one (by linarith only [hp x hx])
  have hd1 : d ≤ 1 := min_le_left _ _
  have hdx : d < r x :=
    (min_le_right (1 : ℝ) (r x / 2)).trans_lt (by linarith only [hp x hx])
  let V : Set X := S ∩ {y | d < r y}
  have hVx : x ∈ V := ⟨hx, hdx⟩
  have hrt : Tendsto r (𝓝[S] x) (𝓝 (r x)) := hr x hx
  have hnear : {y | d < r y} ∈ 𝓝[S] x := hrt (Ioi_mem_nhds hdx)
  have hV : V ∈ 𝓝[S] x := inter_mem self_mem_nhdsWithin hnear
  have hsub : V ⊆ S := inter_subset_left
  have hrV : ContinuousOn r V := hr.mono hsub
  have hlag : ContinuousOn (fun y => r y - d) V := hrV.sub continuousOn_const
  have hmaps : MapsTo (fun y => r y - d) V (Ioi (0 : ℝ)) := by
    intro y hy
    have hdy : d < r y := hy.2
    exact sub_pos.mpr hdy
  have hOc : ContinuousOn (fun y => H.op (r y - d)) V :=
    H.spec.norm_continuous.comp' hlag hmaps
  have hc : ContinuousOn (fun y => H.op (r y - d) (f y)) V :=
    hOc.clm_apply (hf.mono hsub)
  have hloc : ContinuousOn (fun y => dh_secondHeat hΩ H (r y) (f y)) V := by
    apply ((dh_secondHeat_lip hn hΩ H ⟨hd, hd1⟩).comp_continuousOn hc).congr
    intro y hy
    have hdy : d < r y := hy.2
    have hry : 0 < r y := hd.trans hdy
    change dh_secondHeat hΩ H (r y) (f y) =
      dh_secondHeat hΩ H d (H.op (r y - d) (f y))
    apply dh_secondGraph_eq hΩ (dh_secondHeat_mem hΩ H hry (f y))
      (dh_secondHeat_mem hΩ H hd (H.op (r y - d) (f y)))
    rw [dh_secondHeat_fst hΩ H hry, dh_secondHeat_fst hΩ H hd]
    have he : d + (r y - d) = r y := by ring
    calc
      H.op (r y) (f y) = H.op (d + (r y - d)) (f y) := by rw [he]
      _ = H.op d (H.op (r y - d) (f y)) := by
        rw [H.spec.add d (r y - d) hd.le (sub_nonneg.mpr hdy.le),
          ContinuousLinearMap.comp_apply]
  exact (hloc x hVx).mono_of_mem_nhdsWithin hV
/-- The affine source time in the unit-interval parametrization. -/
 def dh_window_source (a t u : ℝ) : ℝ :=
  a + (t - a) * u
/-- The heat lag associated with the affine source time. -/
 def dh_window_lag (a t u : ℝ) : ℝ :=
  t - dh_window_source a t u
/-- Every interior point of the rescaled interval has a positive heat lag
and a source time in the original forcing interval. -/
 lemma dh_window_source_lag {a t b u : ℝ} (hat : a < t)
    (htb : t ≤ b) (hu : u ∈ Ioo (0 : ℝ) 1) :
    dh_window_source a t u ∈ Icc a b ∧ 0 < dh_window_lag a t u := by
  have ht0 : 0 < t - a := sub_pos.mpr hat
  have hlt : (t - a) * u < t - a := by
    simpa only [mul_one] using mul_lt_mul_of_pos_left hu.2 ht0
  dsimp only [dh_window_source, dh_window_lag]
  exact ⟨⟨by linarith only [mul_pos ht0 hu.1], by linarith only [hlt, htb]⟩,
    by linarith only [hlt]⟩
/-- The rescaled scalar majorant on a closed positive-lag window. -/
 def dh_window_majorant (a a' b p C B : ℝ) (u : ℝ) : ℝ :=
  (b - a) * (C * (1 + (a' - a) ^ (-p) * (1 - u) ^ (-p)) * B)
/-- The common majorant is integrable because its endpoint exponent is below one. -/
 lemma dh_window_majorant_integrable {a a' b p C B : ℝ}
    (hp0 : 0 ≤ p) (hp1 : p < 1) :
    IntegrableOn (dh_window_majorant a a' b p C B) (Ioo (0 : ℝ) 1) := by
  have hpw : IntegrableOn (fun u : ℝ => (1 - u) ^ (-p)) (Ioo 0 1) volume := by
    have hβ := singularBeta_scaling (p := p) (q := 0) hp0 hp1
      (by norm_num) (by norm_num) zero_lt_one
    simpa only [neg_zero, Real.rpow_zero, mul_one] using hβ.1
  have hc : IntegrableOn (fun _ : ℝ => (1 : ℝ)) (Ioo 0 1) volume :=
    (intervalIntegrable_iff_integrableOn_Ioo_of_le zero_le_one).mp
      intervalIntegrable_const
  exact (((hc.add (hpw.const_mul ((a' - a) ^ (-p)))).const_mul C).mul_const B
    |>.const_mul (b - a))
/-- The affine Jacobian times the original lag majorant is bounded by the
common unit-interval majorant, uniformly on the closed window. -/
 lemma dh_window_majorant_le {a a' b p C B t u : ℝ}
    (haa' : a < a') (hp0 : 0 ≤ p) (hC : 0 ≤ C) (hB : 0 ≤ B)
    (ht : t ∈ Icc a' b) (hu : u ∈ Ioo (0 : ℝ) 1) :
    (t - a) * (C * (1 + (dh_window_lag a t u) ^ (-p)) * B) ≤
      dh_window_majorant a a' b p C B u := by
  have hd : 0 < a' - a := sub_pos.mpr haa'
  have ht0 : 0 < t - a := sub_pos.mpr (haa'.trans_le ht.1)
  have he : dh_window_lag a t u = (t - a) * (1 - u) := by
    unfold dh_window_lag dh_window_source
    ring
  have hrd : (a' - a) * (1 - u) ≤ dh_window_lag a t u := by
    rw [he]
    exact mul_le_mul_of_nonneg_right (sub_le_sub_right ht.1 a)
      (sub_nonneg.mpr hu.2.le)
  have hpow : (dh_window_lag a t u) ^ (-p) ≤
      (a' - a) ^ (-p) * (1 - u) ^ (-p) := by
    rw [← Real.mul_rpow hd.le (sub_nonneg.mpr hu.2.le)]
    exact Real.rpow_le_rpow_of_nonpos (mul_pos hd (sub_pos.mpr hu.2))
      hrd (neg_nonpos.mpr hp0)
  let W : ℝ := C * (1 + (a' - a) ^ (-p) * (1 - u) ^ (-p))
  have hW : 0 ≤ W :=
    mul_nonneg hC (add_nonneg zero_le_one
      (mul_nonneg (Real.rpow_nonneg hd.le _)
        (Real.rpow_nonneg (sub_nonneg.mpr hu.2.le) _)))
  have hb : C * (1 + (dh_window_lag a t u) ^ (-p)) * B ≤ W * B :=
    mul_le_mul_of_nonneg_right
      (mul_le_mul_of_nonneg_left (add_le_add (le_refl (1 : ℝ)) hpow) hC) hB
  change (t - a) * (C * (1 + (dh_window_lag a t u) ^ (-p)) * B) ≤
    (b - a) * (W * B)
  exact (mul_le_mul_of_nonneg_left hb ht0.le).trans
    (mul_le_mul_of_nonneg_right (sub_le_sub_right ht.2 a) (mul_nonneg hW hB))
/-- The unit-interval integrand for a two-time kernel, including the
Jacobian of the affine change of variables. -/
 def dh_window_scaled {Y : Type*} [SMul ℝ Y]
    (a : ℝ) (K : ℝ → ℝ → Y) (t u : ℝ) : Y :=
  (t - a) • K (dh_window_lag a t u) (dh_window_source a t u)
/-- For a fixed outer time the rescaled kernel is continuous in source time.
The scalar multiplication is elaborated in an abstract normed space. -/
 lemma dh_window_scaled_cont_source {Y : Type*}
    [NormedAddCommGroup Y] [NormedSpace ℝ Y]
    {a b t : ℝ} (hat : a < t) (htb : t ≤ b) (K : ℝ → ℝ → Y)
    (hK : ContinuousOn (fun z : ℝ × ℝ => K z.1 z.2)
      (Ioi (0 : ℝ) ×ˢ Icc a b)) :
    ContinuousOn (dh_window_scaled a K t) (Ioo (0 : ℝ) 1) := by
  have hm : Continuous (fun u : ℝ =>
      (dh_window_lag a t u, dh_window_source a t u)) := by
    unfold dh_window_lag dh_window_source
    fun_prop
  have hA : ContinuousOn
      (fun u : ℝ => K (dh_window_lag a t u) (dh_window_source a t u))
      (Ioo 0 1) :=
    hK.comp' hm.continuousOn (fun u hu =>
      ⟨(dh_window_source_lag hat htb hu).2, (dh_window_source_lag hat htb hu).1⟩)
  have hc : ContinuousOn (fun _ : ℝ => t - a) (Ioo (0 : ℝ) 1) :=
    continuousOn_const
  exact hc.smul hA
/-- At an interior rescaled source coordinate the kernel is continuous
in the outer time throughout the positive-lag window. -/
 lemma dh_window_scaled_cont_time {Y : Type*}
    [NormedAddCommGroup Y] [NormedSpace ℝ Y]
    {a a' b u : ℝ} (haa' : a < a') (hu : u ∈ Ioo (0 : ℝ) 1)
    (K : ℝ → ℝ → Y)
    (hK : ContinuousOn (fun z : ℝ × ℝ => K z.1 z.2)
      (Ioi (0 : ℝ) ×ˢ Icc a b)) :
    ContinuousOn (fun t => dh_window_scaled a K t u) (Icc a' b) := by
  have hm : Continuous (fun t : ℝ =>
      (dh_window_lag a t u, dh_window_source a t u)) := by
    unfold dh_window_lag dh_window_source
    fun_prop
  have hA : ContinuousOn
      (fun t : ℝ => K (dh_window_lag a t u) (dh_window_source a t u))
      (Icc a' b) := by
    apply hK.comp' hm.continuousOn
    intro t ht
    have hv := dh_window_source_lag (haa'.trans_le ht.1) ht.2 hu
    exact ⟨hv.2, hv.1⟩
  have hc : ContinuousOn (fun t : ℝ => t - a) (Icc a' b) :=
    (continuous_id.sub continuous_const).continuousOn
  exact hc.smul hA
/-- A bound on a two-time kernel implies the integrable uniform bound on
its rescaled integrand. -/
 lemma dh_window_scaled_norm_le {Y : Type*}
    [NormedAddCommGroup Y] [NormedSpace ℝ Y]
    {a a' b p C B : ℝ} (haa' : a < a') (hp0 : 0 ≤ p)
    (hC : 0 ≤ C) (hB : 0 ≤ B) (K : ℝ → ℝ → Y)
    (hK : ∀ r : ℝ, 0 < r → ∀ s ∈ Icc a b,
      ‖K r s‖ ≤ C * (1 + r ^ (-p)) * B)
    {t u : ℝ} (ht : t ∈ Icc a' b) (hu : u ∈ Ioo (0 : ℝ) 1) :
    ‖dh_window_scaled a K t u‖ ≤ dh_window_majorant a a' b p C B u := by
  have hat : a < t := haa'.trans_le ht.1
  obtain ⟨hv, hr⟩ := dh_window_source_lag hat ht.2 hu
  unfold dh_window_scaled
  rw [norm_smul, Real.norm_of_nonneg (sub_pos.mpr hat).le]
  exact (mul_le_mul_of_nonneg_left
    (hK (dh_window_lag a t u) hr (dh_window_source a t u) hv)
    (sub_pos.mpr hat).le).trans (dh_window_majorant_le haa' hp0 hC hB ht hu)
/-- Dominated convergence for the rescaled Bochner integral in an abstract
Banach space. The individual integrals are also absolutely integrable. -/
 lemma dh_window_integral_data {Y : Type*}
    [NormedAddCommGroup Y] [NormedSpace ℝ Y] [CompleteSpace Y]
    {a a' b p C B : ℝ} (haa' : a < a') (hp0 : 0 ≤ p) (hp1 : p < 1)
    (hC : 0 ≤ C) (hB : 0 ≤ B) (K : ℝ → ℝ → Y)
    (hKc : ContinuousOn (fun z : ℝ × ℝ => K z.1 z.2)
      (Ioi (0 : ℝ) ×ˢ Icc a b))
    (hKb : ∀ r : ℝ, 0 < r → ∀ s ∈ Icc a b,
      ‖K r s‖ ≤ C * (1 + r ^ (-p)) * B) :
    (∀ t ∈ Icc a' b, IntegrableOn (dh_window_scaled a K t) (Ioo 0 1)) ∧
      ContinuousOn (fun t => (∫ u in Ioo (0 : ℝ) 1, dh_window_scaled a K t u : Y))
        (Icc a' b) := by
  let : SecondCountableTopologyEither ℝ Y :=
    ⟨Or.inl (inferInstance : SecondCountableTopology ℝ)⟩
  let S : Set ℝ := Ioo 0 1
  let I : Set ℝ := Icc a' b
  let G : ℝ → ℝ → Y := dh_window_scaled a K
  let M : ℝ → ℝ := dh_window_majorant a a' b p C B
  have hMi : IntegrableOn M S volume := dh_window_majorant_integrable hp0 hp1
  have hGc (t : ℝ) (ht : t ∈ I) : ContinuousOn (G t) S :=
    dh_window_scaled_cont_source (haa'.trans_le ht.1) ht.2 K hKc
  have hGtc (u : ℝ) (hu : u ∈ S) : ContinuousOn (fun t => G t u) I :=
    dh_window_scaled_cont_time haa' hu K hKc
  have hcontrol (t : ℝ) (ht : t ∈ I) (u : ℝ) (hu : u ∈ S) :
      ‖G t u‖ ≤ M u :=
    dh_window_scaled_norm_le haa' hp0 hC hB K hKb ht hu
  have hmeas (t : ℝ) (ht : t ∈ I) :
      AEStronglyMeasurable (G t) (volume.restrict S) :=
    (hGc t ht).aestronglyMeasurable measurableSet_Ioo
  have hdom (t : ℝ) (ht : t ∈ I) :
      ∀ᵐ u ∂(volume.restrict S), ‖G t u‖ ≤ M u :=
    ae_restrict_of_forall_mem measurableSet_Ioo (hcontrol t ht)
  change (∀ t ∈ I, IntegrableOn (G t) S) ∧
    ContinuousOn (fun t => (∫ u in S, G t u : Y)) I
  refine ⟨fun t ht => hMi.mono' (hmeas t ht) (hdom t ht), ?_⟩
  exact continuousOn_of_dominated hmeas hdom hMi
    (ae_restrict_of_forall_mem measurableSet_Ioo hGtc)
/-- Undoing the affine rescaling recovers the moving-endpoint integral. -/
 lemma dh_window_scaled_integral_eq {Y : Type*}
    [NormedAddCommGroup Y] [NormedSpace ℝ Y] [CompleteSpace Y]
    (K : ℝ → ℝ → Y) {a t : ℝ} (hat : a < t) :
    ((∫ u in Ioo (0 : ℝ) 1, dh_window_scaled a K t u) : Y) =
      ∫ s in Ioo a t, K (t - s) s := by
  unfold dh_window_scaled dh_window_lag dh_window_source
  rw [integral_smul]
  exact (dh_affine_rescale (fun s => K (t - s) s) hat).symm
attribute [local instance] Chemotaxis.HigherDim.Existence.dh_window_firstNormedGroup
attribute [local instance] Chemotaxis.HigherDim.Existence.dh_window_firstNormedSpace
attribute [local instance] Chemotaxis.HigherDim.Existence.dh_window_firstPairComplete
attribute [local instance] Chemotaxis.HigherDim.Existence.dh_window_firstSeminormedGroup
attribute [local instance] Chemotaxis.HigherDim.Existence.dh_window_firstTraceComplete
attribute [local instance] Chemotaxis.HigherDim.Existence.dh_window_secondContinuousAdd
attribute [local instance] Chemotaxis.HigherDim.Existence.dh_window_secondContinuousSMul
attribute [local instance] Chemotaxis.HigherDim.Existence.dh_window_secondNormedGroup
attribute [local instance] Chemotaxis.HigherDim.Existence.dh_window_secondNormedSpace
attribute [local instance] Chemotaxis.HigherDim.Existence.dh_window_secondPairComplete
attribute [local instance] Chemotaxis.HigherDim.Existence.dh_window_secondSeminormedGroup
attribute [local instance] Chemotaxis.HigherDim.Existence.dh_window_secondTraceComplete
/-- The concrete second-order supremum norm is nonnegative. -/
 lemma dh_window_c2_nonneg (g : Scalar n) : 0 ≤ c2Norm Ω g := by
  unfold c2Norm c1Norm
  exact add_nonneg (add_nonneg (dh_sup_nonneg _) (dh_sup_nonneg _)) (dh_sup_nonneg _)
/-- Uniform Hölder bounds on the forcing yield a common pointwise estimate
for the spatial heat lift and the time derivative. -/
 lemma dh_window_forcing_bounds
    (hn : 0 < n) (hΩ : IsSmoothBoundedDomain Ω φ) (H : NeumannHeat Ω φ)
    {a b θ : ℝ} (hθ0 : 0 < θ) (hθ1 : θ < 1)
    {F : ℝ → KFun Ω} (hFθ : HolderTimeContinuous Ω θ (Icc a b) F) :
    ∃ C B : ℝ, 0 ≤ C ∧ 0 ≤ B ∧
      ∀ r : ℝ, 0 < r → ∀ s ∈ Icc a b,
        ‖dh_secondHeat hΩ H r (F s)‖ ≤ C * (1 + r ^ (-(1 - θ / 2))) * B ∧
        ‖H.dt r (F s)‖ ≤ C * (1 + r ^ (-(1 - θ / 2))) * B := by
  obtain ⟨C, hC, hheat⟩ := dh_second_holder_all hn hΩ H hθ0 hθ1
  obtain ⟨B, hB, hFb⟩ := dh_holder_uniform hFθ
  refine ⟨C, B, hC.le, hB, ?_⟩
  intro r hr s hs
  have hb : c2Norm Ω (ambient Ω (H.op r (F s))) + ‖H.dt r (F s)‖ ≤
      C * (1 + r ^ (-(1 - θ / 2))) * B :=
    (hheat r hr (F s) (hFθ.1 s hs)).trans
      (mul_le_mul_of_nonneg_left (hFb s hs)
        (mul_nonneg hC.le (add_nonneg zero_le_one (Real.rpow_nonneg hr.le _))))
  have hnon : 0 ≤ c2Norm Ω (ambient Ω (H.op r (F s))) := dh_window_c2_nonneg _
  exact ⟨(dh_secondHeat_norm hΩ H hr (F s)).trans
      ((le_add_of_nonneg_right (norm_nonneg _)).trans hb),
    (le_add_of_nonneg_left hnon).trans hb⟩
/-- The time derivative kernel is integrable on the original moving interval. -/
 lemma dh_window_dt_integrable (H : NeumannHeat Ω φ)
    {a b p C B t : ℝ} (hat : a < t) (htb : t ≤ b) (hp1 : p < 1)
    (F : ℝ → KFun Ω) (hFc : ContinuousOn F (Icc a b))
    (hpoint : ∀ r : ℝ, 0 < r → ∀ s ∈ Icc a b,
      ‖H.dt r (F s)‖ ≤ C * (1 + r ^ (-p)) * B) :
    IntegrableOn (fun s => H.dt (t - s) (F s)) (Ioo a t) := by
  have hpow : IntervalIntegrable (fun s : ℝ => (t - s) ^ (-p)) volume a t := by
    have h : IntervalIntegrable (fun u : ℝ => u ^ (-p)) volume (t - t) (t - a) :=
      Chemotaxis.PDE.rpow_neg_intervalIntegrable hp1
    simpa only [sub_sub_cancel] using (h.comp_sub_left t).symm
  have hc : IntervalIntegrable (fun _ : ℝ => (1 : ℝ)) volume a t :=
    intervalIntegrable_const
  have hMi : IntegrableOn (fun s : ℝ => C * (1 + (t - s) ^ (-p)) * B)
      (Ioo a t) volume :=
    (intervalIntegrable_iff_integrableOn_Ioo_of_le hat.le).mp
      (((hc.add hpow).const_mul C).mul_const B)
  have hDc : ContinuousOn (fun s => (H.dt (t - s) (F s) : KFun Ω)) (Ioo a t) :=
    (H.spec.dt_continuous.comp' (continuous_const.sub continuous_id).continuousOn
      (fun _ hs => sub_pos.mpr hs.2)).clm_apply
        (hFc.mono (fun _ hs => ⟨hs.1.le, hs.2.le.trans htb⟩))
  exact hMi.mono' (hDc.aestronglyMeasurable measurableSet_Ioo)
    (ae_restrict_of_forall_mem measurableSet_Ioo fun s hs =>
      hpoint (t - s) (sub_pos.mpr hs.2) s ⟨hs.1.le, hs.2.le.trans htb⟩)
/-- The spatial heat-jet kernel after affine rescaling, with its target
type fixed before introducing the Bochner integral. -/
 def dh_window_secondIntegrand
    (hΩ : IsSmoothBoundedDomain Ω φ) (H : NeumannHeat Ω φ)
    (a : ℝ) (F : ℝ → KFun Ω) (t u : ℝ) : dh_SecondPair Ω :=
  dh_window_scaled (Y := dh_SecondPair Ω) a
    (fun r s => dh_secondHeat hΩ H r (F s)) t u
/-- The integrated spatial heat-jet trace on the unit interval. -/
 def dh_window_secondIntegral
    (hΩ : IsSmoothBoundedDomain Ω φ) (H : NeumannHeat Ω φ)
    (a : ℝ) (F : ℝ → KFun Ω) (t : ℝ) : dh_SecondPair Ω :=
  ∫ u in Ioo (0 : ℝ) 1, dh_window_secondIntegrand hΩ H a F t u
/-- The spatial heat-jet integral has an integrable integrand and depends
continuously on outer time. -/
 lemma dh_window_second_data
    (hn : 0 < n) (hΩ : IsSmoothBoundedDomain Ω φ) (H : NeumannHeat Ω φ)
    {a a' b p C B : ℝ} (haa' : a < a') (hp0 : 0 ≤ p) (hp1 : p < 1)
    (hC : 0 ≤ C) (hB : 0 ≤ B) (F : ℝ → KFun Ω)
    (hFc : ContinuousOn F (Icc a b))
    (hpoint : ∀ r : ℝ, 0 < r → ∀ s ∈ Icc a b,
      ‖dh_secondHeat hΩ H r (F s)‖ ≤ C * (1 + r ^ (-p)) * B) :
    (∀ t ∈ Icc a' b,
      IntegrableOn (dh_window_secondIntegrand hΩ H a F t) (Ioo 0 1)) ∧
      ContinuousOn (dh_window_secondIntegral hΩ H a F) (Icc a' b) := by
  let K : ℝ → ℝ → dh_SecondPair Ω := fun r s => dh_secondHeat hΩ H r (F s)
  have hKc : ContinuousOn (fun z : ℝ × ℝ => K z.1 z.2)
      (Ioi (0 : ℝ) ×ˢ Icc a b) :=
    dh_secondHeat_cont hn hΩ H continuous_fst.continuousOn
      (hFc.comp' continuous_snd.continuousOn (fun _ hz => hz.2))
      (fun _ hz => hz.1)
  change (∀ t ∈ Icc a' b,
    IntegrableOn (dh_window_scaled a K t) (Ioo 0 1)) ∧
      ContinuousOn
        (fun t => (∫ u in Ioo (0 : ℝ) 1, dh_window_scaled a K t u : dh_SecondPair Ω))
        (Icc a' b)
  exact dh_window_integral_data (Y := dh_SecondPair Ω)
    haa' hp0 hp1 hC hB K hKc hpoint
/-- The integral of the compatible spatial jet remains in the closed
convex Neumann graph. -/
 lemma dh_window_second_mem
    (hΩ : IsSmoothBoundedDomain Ω φ) (H : NeumannHeat Ω φ)
    {a t : ℝ} (hat : a < t) (F : ℝ → KFun Ω)
    (hi : IntegrableOn (dh_window_secondIntegrand hΩ H a F t) (Ioo 0 1)) :
    dh_window_secondIntegral hΩ H a F t ∈ dh_secondGraph Ω φ := by
  let S : Set ℝ := Ioo 0 1
  let G : ℝ → dh_SecondPair Ω := dh_window_secondIntegrand hΩ H a F t
  let : IsProbabilityMeasure (volume.restrict S) := ⟨by
    rw [Measure.restrict_apply_univ]
    simp [S, Real.volume_Ioo]⟩
  have hae : ∀ᵐ u ∂(volume.restrict S), G u ∈ dh_secondGraph Ω φ := by
    refine ae_restrict_of_forall_mem measurableSet_Ioo ?_
    intro u hu
    have hr : 0 < dh_window_lag a t u :=
      (dh_window_source_lag hat (le_refl t) hu).2
    change (t - a) • dh_secondHeat hΩ H (dh_window_lag a t u)
      (F (dh_window_source a t u)) ∈ dh_secondGraph Ω φ
    exact dh_secondGraph_smul hΩ (t - a) (dh_secondHeat_mem hΩ H hr _)
  change ((∫ u in S, G u) : dh_SecondPair Ω) ∈ dh_secondGraph Ω φ
  exact (dh_secondGraph_convex hΩ).integral_mem (dh_secondGraph_closed hΩ) hae hi
/-- Projecting the integrated compatible jet onto its value gives the
original Duhamel integral. -/
 lemma dh_window_second_value
    (hΩ : IsSmoothBoundedDomain Ω φ) (H : NeumannHeat Ω φ)
    {a t : ℝ} (hat : a < t) (F : ℝ → KFun Ω)
    (hi : IntegrableOn (dh_window_secondIntegrand hΩ H a F t) (Ioo 0 1)) :
    (dh_window_secondIntegral hΩ H a F t).1.1 = duhamelFrom H a F t := by
  let S : Set ℝ := Ioo 0 1
  let G : ℝ → dh_SecondPair Ω := dh_window_secondIntegrand hΩ H a F t
  let L : dh_SecondPair Ω →L[ℝ] KFun Ω :=
    (ContinuousLinearMap.fst ℝ (KFun Ω)
      (BoundedContinuousFunction (↥(closure Ω)) (E n →L[ℝ] ℝ))).comp
        (ContinuousLinearMap.fst ℝ (dh_FirstPair Ω) (dh_SecondTrace Ω))
  change L ((∫ u in S, G u) : dh_SecondPair Ω) = _
  have hGi : IntegrableOn G S := hi
  calc
    _ = ∫ u in S, L (G u) := (L.integral_comp_comm hGi).symm
    _ = ∫ u in S, (t - a) •
        H.op (dh_window_lag a t u) (F (dh_window_source a t u)) := by
      apply setIntegral_congr_fun measurableSet_Ioo
      intro u hu
      have hr : 0 < dh_window_lag a t u :=
        (dh_window_source_lag hat (le_refl t) hu).2
      change (t - a) • (dh_secondHeat hΩ H (dh_window_lag a t u)
        (F (dh_window_source a t u))).1.1 = _
      rw [dh_secondHeat_fst hΩ H hr]
    _ = _ := dh_window_scaled_integral_eq (Y := KFun Ω)
      (fun r s => H.op r (F s)) hat
/-- A continuous path in the compatible second-jet graph gives a
classical Neumann path in the concrete second-order norm. -/
 lemma dh_window_graph_regular (hΩ : IsSmoothBoundedDomain Ω φ)
    {I : Set ℝ} (P : ℝ → dh_SecondPair Ω) (U : ℝ → KFun Ω)
    (hPc : ContinuousOn P I)
    (hPmem : ∀ t ∈ I, P t ∈ dh_secondGraph Ω φ)
    (hPval : ∀ t ∈ I, (P t).1.1 = U t) :
    C2TimeContinuous Ω I U ∧ ∀ t ∈ I, NeumannBC Ω φ (ambient Ω (U t)) := by
  refine ⟨⟨?_, ?_⟩, ?_⟩
  · intro t ht
    rw [← hPval t ht]
    exact (hPmem t ht).2.1
  · intro t ht
    have hl : Tendsto (fun s => ‖P s - P t‖) (𝓝[I] t) (𝓝 0) :=
      tendsto_iff_norm_sub_tendsto_zero.mp (hPc t ht)
    have hlim : Tendsto (fun s => 3 * ‖P s - P t‖) (𝓝[I] t) (𝓝 0) := by
      simpa only [mul_zero] using tendsto_const_nhds.mul hl
    apply squeeze_zero' (Eventually.of_forall fun s => dh_window_c2_nonneg
      (ambient Ω (U s - U t))) ?_ hlim
    filter_upwards [self_mem_nhdsWithin] with s hs
    have hb := (dh_secondGraph_dist hΩ (hPmem s hs) (hPmem t ht)).1
    rw [hPval s hs, hPval t ht, dist_eq_norm] at hb
    exact hb
  · intro t ht
    rw [← hPval t ht]
    exact (hPmem t ht).1.2.1
/-- Adding the homogeneous heat lift to the integrated forcing gives the
classical Neumann evolution on the window. -/
 lemma dh_window_spatial_regular
    (hn : 0 < n) (hΩ : IsSmoothBoundedDomain Ω φ) (H : NeumannHeat Ω φ)
    {a a' b p C B : ℝ} (haa' : a < a') (hp0 : 0 ≤ p) (hp1 : p < 1)
    (hC : 0 ≤ C) (hB : 0 ≤ B) (h : KFun Ω) (F : ℝ → KFun Ω)
    (hFc : ContinuousOn F (Icc a b))
    (hpoint : ∀ r : ℝ, 0 < r → ∀ s ∈ Icc a b,
      ‖dh_secondHeat hΩ H r (F s)‖ ≤ C * (1 + r ^ (-p)) * B) :
    C2TimeContinuous Ω (Icc a' b) (evolutionFrom H a h F) ∧
      ∀ t ∈ Icc a' b, NeumannBC Ω φ (ambient Ω (evolutionFrom H a h F t)) := by
  let Q : ℝ → dh_SecondPair Ω := dh_window_secondIntegral hΩ H a F
  let P : ℝ → dh_SecondPair Ω := fun t => dh_secondHeat hΩ H (t - a) h + Q t
  let I : Set ℝ := Icc a' b
  obtain ⟨hGi, hQc⟩ := dh_window_second_data hn hΩ H haa' hp0 hp1 hC hB F hFc hpoint
  have htpos (t : ℝ) (ht : t ∈ I) : 0 < t - a := sub_pos.mpr (haa'.trans_le ht.1)
  have hPc : ContinuousOn P I :=
    (dh_secondHeat_cont hn hΩ H (continuous_id.sub continuous_const).continuousOn
      continuousOn_const htpos).add hQc
  have hPmem (t : ℝ) (ht : t ∈ I) : P t ∈ dh_secondGraph Ω φ :=
    dh_secondGraph_add hΩ (dh_secondHeat_mem hΩ H (htpos t ht) h)
      (dh_window_second_mem hΩ H (haa'.trans_le ht.1) F (hGi t ht))
  have hPval (t : ℝ) (ht : t ∈ I) : (P t).1.1 = evolutionFrom H a h F t := by
    have hQval : (Q t).1.1 = duhamelFrom H a F t :=
      dh_window_second_value hΩ H (haa'.trans_le ht.1) F (hGi t ht)
    change (dh_secondHeat hΩ H (t - a) h).1.1 + (Q t).1.1 = _
    rw [dh_secondHeat_fst hΩ H (htpos t ht), hQval]
    rfl
  exact dh_window_graph_regular hΩ P (evolutionFrom H a h F) hPc hPmem hPval
/-- The time derivative integral is continuous by the same scalar majorant
as the spatial jet integral, with the scalar-function Banach target. -/
 lemma dh_window_derivative_continuous
    (H : NeumannHeat Ω φ)
    {a a' b p C B : ℝ} (haa' : a < a') (hp0 : 0 ≤ p) (hp1 : p < 1)
    (hC : 0 ≤ C) (hB : 0 ≤ B) (h : KFun Ω) (F : ℝ → KFun Ω)
    (hFc : ContinuousOn F (Icc a b))
    (hpoint : ∀ r : ℝ, 0 < r → ∀ s ∈ Icc a b,
      ‖H.dt r (F s)‖ ≤ C * (1 + r ^ (-p)) * B) :
    ContinuousOn (evolutionDerivative H a h F) (Icc a' b) := by
  let K : ℝ → ℝ → KFun Ω := fun r s => H.dt r (F s)
  let I : Set ℝ := Icc a' b
  let R : ℝ → KFun Ω := fun t => ∫ u in Ioo (0 : ℝ) 1, dh_window_scaled a K t u
  have hKc : ContinuousOn (fun z : ℝ × ℝ => K z.1 z.2)
      (Ioi (0 : ℝ) ×ˢ Icc a b) :=
    (H.spec.dt_continuous.comp' continuous_fst.continuousOn
      (fun _ hz => hz.1)).clm_apply
      (hFc.comp' continuous_snd.continuousOn (fun _ hz => hz.2))
  obtain ⟨_, hRc⟩ := dh_window_integral_data (Y := KFun Ω)
    haa' hp0 hp1 hC hB K hKc hpoint
  have hRc' : ContinuousOn R I := hRc
  have htpos (t : ℝ) (ht : t ∈ I) : 0 < t - a := sub_pos.mpr (haa'.trans_le ht.1)
  have hRval (t : ℝ) (ht : t ∈ I) :
      R t = ∫ s in Ioo a t, H.dt (t - s) (F s) :=
    dh_window_scaled_integral_eq (Y := KFun Ω) K (haa'.trans_le ht.1)
  have hc : ContinuousOn (fun t => H.dt (t - a) h) I :=
    (H.spec.dt_continuous.comp' (continuous_id.sub continuous_const).continuousOn
      htpos).clm_apply continuousOn_const
  apply ((hc.add (hFc.mono (fun _ ht => ⟨haa'.le.trans ht.1, ht.2⟩))).add hRc').congr
  intro t ht
  change evolutionDerivative H a h F t = H.dt (t - a) h + F t + R t
  rw [hRval t ht, evolutionDerivative]
/-- On every closed positive-time window the spatial and time jet integrals
are continuous, using the same integrable majorant on the rescaled interval. -/
 lemma dh_classical_window
    (hn : 0 < n) (hΩ : IsSmoothBoundedDomain Ω φ) (H : NeumannHeat Ω φ)
    {a a' b θ : ℝ} (haa' : a < a') (_ha'b : a' < b)
    (hθ0 : 0 < θ) (hθ1 : θ < 1)
    (h : KFun Ω) (F : ℝ → KFun Ω)
    (hFc : ContinuousOn F (Icc a b))
    (hFθ : HolderTimeContinuous Ω θ (Icc a b) F) :
    (∀ t ∈ Icc a' b, IntegrableOn (fun s => H.dt (t - s) (F s)) (Ioo a t)) ∧
      C2TimeContinuous Ω (Icc a' b) (evolutionFrom H a h F) ∧
      ContinuousOn (evolutionDerivative H a h F) (Icc a' b) ∧
      ∀ t ∈ Icc a' b, NeumannBC Ω φ (ambient Ω (evolutionFrom H a h F t)) := by
  obtain ⟨C, B, hC, hB, hpoint⟩ := dh_window_forcing_bounds hn hΩ H hθ0 hθ1 hFθ
  let p : ℝ := 1 - θ / 2
  have hp0 : 0 ≤ p := by dsimp only [p]; linarith only [hθ1]
  have hp1 : p < 1 := by dsimp only [p]; linarith only [hθ0]
  have hsp (r : ℝ) (hr : 0 < r) (s : ℝ) (hs : s ∈ Icc a b) :
      ‖dh_secondHeat hΩ H r (F s)‖ ≤ C * (1 + r ^ (-p)) * B :=
    (hpoint r hr s hs).1
  have hdt (r : ℝ) (hr : 0 < r) (s : ℝ) (hs : s ∈ Icc a b) :
      ‖H.dt r (F s)‖ ≤ C * (1 + r ^ (-p)) * B :=
    (hpoint r hr s hs).2
  obtain ⟨hC2, hbc⟩ :=
    dh_window_spatial_regular hn hΩ H haa' hp0 hp1 hC hB h F hFc hsp
  exact ⟨fun t ht => dh_window_dt_integrable H (haa'.trans_le ht.1) ht.2 hp1 F hFc hdt,
    hC2, dh_window_derivative_continuous H haa' hp0 hp1 hC hB h F hFc hdt, hbc⟩
/-- H06: spatial Hölder continuity makes the derivative integral genuinely
Bochner integrable and gives continuous second spatial derivatives. -/
theorem evolution_classical_upgrade
    (hn : 0 < n) (hΩ : IsSmoothBoundedDomain Ω φ)
    (H : NeumannHeat Ω φ)
    {a a' b θ : ℝ} (haa' : a < a') (ha'b : a' < b)
    (hθ0 : 0 < θ) (hθ1 : θ < 1)
    (h : KFun Ω) (F : ℝ → KFun Ω)
    (hFc : ContinuousOn F (Icc a b))
    (hFθ : HolderTimeContinuous Ω θ (Icc a b) F) :
    (∀ t ∈ Ioc a b,
      IntegrableOn (fun s => H.dt (t - s) (F s)) (Ioo a t)) ∧
    C2TimeContinuous Ω (Icc a' b) (evolutionFrom H a h F) ∧
    ContinuousOn (evolutionDerivative H a h F) (Ioc a b) ∧
    ∀ t ∈ Icc a' b,
      NeumannBC Ω φ (ambient Ω (evolutionFrom H a h F t)) := by
  obtain ⟨_, hC2, _, hbc⟩ :=
    dh_classical_window hn hΩ H haa' ha'b hθ0 hθ1 h F hFc hFθ
  have hlocal (t : ℝ) (ht : t ∈ Ioc a b) :
      let c := (a + t) / 2
      IntegrableOn (fun s => H.dt (t - s) (F s)) (Ioo a t) ∧
        ContinuousOn (evolutionDerivative H a h F) (Icc c b) := by
    dsimp only
    let c := (a + t) / 2
    have hac : a < c := by dsimp only [c]; linarith only [ht.1]
    have hct : c < t := by dsimp only [c]; linarith only [ht.1]
    obtain ⟨hi, _, hc, _⟩ :=
      dh_classical_window hn hΩ H hac (hct.trans_le ht.2) hθ0 hθ1 h F hFc hFθ
    exact ⟨hi t ⟨hct.le, ht.2⟩, hc⟩
  refine ⟨fun t ht => (hlocal t ht).1, hC2, ?_, hbc⟩
  intro t ht
  let c := (a + t) / 2
  have hct : c < t := by dsimp only [c]; linarith only [ht.1]
  have hc : ContinuousOn (evolutionDerivative H a h F) (Icc c b) := (hlocal t ht).2
  apply (hc t ⟨hct.le, ht.2⟩).mono_of_mem_nhdsWithin
  have hnear : Ioi c ∈ 𝓝[Ioc a b] t :=
    mem_nhdsWithin_of_mem_nhds (Ioi_mem_nhds hct)
  filter_upwards [self_mem_nhdsWithin, hnear] with s hs hs'
  exact ⟨(show c < s from hs').le, hs.2⟩
/-- H06: the moving-endpoint differentiation formula, with a one-sided
interpretation at the terminal endpoint. -/
theorem evolution_hasDerivWithinAt
    (hn : 0 < n) (hΩ : IsSmoothBoundedDomain Ω φ)
    (H : NeumannHeat Ω φ)
    {a b θ : ℝ} (_hab : a < b) (hθ0 : 0 < θ) (hθ1 : θ < 1)
    (h : KFun Ω) (F : ℝ → KFun Ω)
    (hFc : ContinuousOn F (Icc a b))
    (hFθ : HolderTimeContinuous Ω θ (Icc a b) F) :
    ∀ t ∈ Ioc a b,
      HasDerivWithinAt (evolutionFrom H a h F)
        (evolutionDerivative H a h F t) (Icc a b) t := by
  intro t ht
  let c : ℝ := (a + t) / 2
  have hac : a < c := by
    dsimp only [c]
    linarith only [ht.1]
  have hct : c < t := by
    dsimp only [c]
    linarith only [ht.1]
  have hcb : c < b := hct.trans_le ht.2
  obtain ⟨hi, hC2, hDc, _⟩ :=
    evolution_classical_upgrade hn hΩ H hac hcb hθ0 hθ1 h F hFc hFθ
  let U : ℝ → KFun Ω := evolutionFrom H a h F
  let D : ℝ → KFun Ω := evolutionDerivative H a h F
  have hDcont : ContinuousOn D (Icc c b) :=
    hDc.mono (fun _ hs => ⟨hac.trans_le hs.1, hs.2⟩)
  have hUcont : ContinuousOn U (Icc c b) := by
    intro v hv
    rw [Metric.continuousWithinAt_iff]
    intro ε hε
    obtain ⟨δ, hδ, hbound⟩ :=
      Metric.tendsto_nhdsWithin_nhds.mp (hC2.2 v hv) ε hε
    refine ⟨δ, hδ, ?_⟩
    intro s hs hdist
    have hbnd := hbound hs hdist
    rw [Real.dist_eq, sub_zero] at hbnd
    have hnorm : ‖U s - U v‖ ≤ c2Norm Ω (ambient Ω (U s - U v)) := by
      rw [← (supNorm_ambient Ω (U s - U v)).2]
      unfold c2Norm c1Norm
      linarith only [dh_sup_nonneg (Ω := Ω) (dWithin Ω (ambient Ω (U s - U v))),
        dh_sup_nonneg (Ω := Ω) (d2Within Ω (ambient Ω (U s - U v)))]
    rw [dist_eq_norm]
    exact hnorm.trans_lt ((le_abs_self _).trans_lt hbnd)
  -- Clamp the continuous derivative to obtain a globally continuous integrand.
  let P : ℝ → ℝ := fun x => max c (min b x)
  have hP : Continuous P := continuous_const.max (continuous_const.min continuous_id)
  have hPmem (x : ℝ) : P x ∈ Icc c b :=
    ⟨le_max_left _ _, max_le hcb.le (min_le_left _ _)⟩
  let De : ℝ → KFun Ω := fun x => D (P x)
  have hDe : Continuous De := by
    apply continuousOn_univ.mp
    exact hDcont.comp hP.continuousOn (fun x _ => hPmem x)
  have hDeq (x : ℝ) (hx : x ∈ Icc c b) : De x = D x := by
    dsimp only [De, P]
    rw [min_eq_right hx.2, max_eq_right hx.1]
  have hR (x : ℝ) (hx : x ∈ Ioo c b) :
      HasDerivWithinAt U (De x) (Ioi x) x := by
    rw [hDeq x ⟨hx.1.le, hx.2.le⟩]
    exact dh_evolution_right_deriv H (hac.trans hx.1) hx.2 h hFc
      (hi x ⟨hac.trans hx.1, hx.2.le⟩)
  have hprim (v : ℝ) (hv : v ∈ Icc c b) :
      U v = U c + ∫ x in c..v, De x := by
    have he := intervalIntegral.integral_eq_sub_of_hasDeriv_right_of_le hv.1
      (hUcont.mono (fun _ hx => ⟨hx.1, hx.2.trans hv.2⟩))
      (fun x hx => hR x ⟨hx.1, hx.2.trans_le hv.2⟩)
      (hDe.intervalIntegrable c v)
    rw [he]
    abel
  have hp : HasDerivAt (fun v => U c + ∫ x in c..v, De x) (D t) t := by
    have hd := (hDe.integral_hasStrictDerivAt c t).hasDerivAt
    have hsimpa := (hasDerivAt_const t (U c)).add hd
    simp only [zero_add, hDeq t ⟨hct.le, ht.2⟩] at hsimpa ⊢; exact hsimpa
  have hw : HasDerivWithinAt U (D t) (Icc c b) t :=
    hp.hasDerivWithinAt.congr_of_mem hprim ⟨hct.le, ht.2⟩
  apply hw.mono_of_mem_nhdsWithin
  have hnear : Ioi c ∈ 𝓝[Icc a b] t :=
    mem_nhdsWithin_of_mem_nhds (Ioi_mem_nhds hct)
  filter_upwards [self_mem_nhdsWithin, hnear] with x hx hx'
  exact ⟨(show c < x from hx').le, hx.2⟩
end Chemotaxis.HigherDim.Existence
end
end

open MeasureTheory Set Filter Topology
open Chemotaxis
open Chemotaxis.HigherDim
open Chemotaxis.HigherDim.Existence
variable {n : ℕ} {Ω : Set (E n)} {φ : E n → ℝ}

theorem solution
    (hn : 0 < n) (hΩ : IsSmoothBoundedDomain Ω φ)
    (H : NeumannHeat Ω φ)
    {a b θ : ℝ} (hab : a < b) (hθ0 : 0 < θ) (hθ1 : θ < 1)
    (h : KFun Ω) (F : ℝ → KFun Ω)
    (hFc : ContinuousOn F (Icc a b))
    (hFθ : HolderTimeContinuous Ω θ (Icc a b) F) :
    ∀ t ∈ Ioo a b,
      HasDerivAt (evolutionFrom H a h F)
        (evolutionDerivative H a h F t) t ∧
      ∀ x ∈ closure Ω,
        ambient Ω (evolutionDerivative H a h F t) x =
          heatLaplacian Ω (ambient Ω (evolutionFrom H a h F t)) x +
            ambient Ω (F t) x := by
  intro t ht
  refine ⟨(evolution_hasDerivWithinAt hn hΩ H hab hθ0 hθ1 h F hFc hFθ t
    ⟨ht.1, ht.2.le⟩).hasDerivAt (Icc_mem_nhds ht.1 ht.2), ?_⟩
  let c := (a + t) / 2
  have hac : a < c := by dsimp only [c]; linarith only [ht.1]
  have hct : c < t := by dsimp only [c]; linarith only [ht.1]
  obtain ⟨hi, hC2, _, _⟩ := evolution_classical_upgrade hn hΩ H hac
    (hct.trans ht.2) hθ0 hθ1 h F hFc hFθ
  let U := evolutionFrom H a h F t
  let W := H.op (t - a) h
  let V := duhamelFrom H a F t
  let G : ℝ → KFun Ω := fun s => H.op (t - s) (F s)
  have hU : C2Regular Ω (ambient Ω U) := hC2.1 t ⟨hct.le, ht.2.le⟩
  have hW : C2Regular Ω (ambient Ω W) :=
    (H.spec.classical h).1 (t - a) (sub_pos.mpr ht.1)
  have hdiff : U - W = V := by dsimp only [U, W, V, evolutionFrom]; abel
  have hV2 := (dh_sub_jets hΩ hU hW).2.2
  rw [hdiff] at hV2
  obtain ⟨M, hMi, hM⟩ := dh_second_majorant hn hΩ H ht.1 ht.2.le hθ0 hθ1 hFc hFθ
  have hreg : ∀ s ∈ Ioo a t, C2Regular Ω (ambient Ω (G s)) :=
    fun s hs => (H.spec.classical (F s)).1 (t - s) (sub_pos.mpr hs.2)
  have hOc : ContinuousOn (fun s : ℝ => H.op (t - s)) (Ioo a t) :=
    H.spec.norm_continuous.comp' (continuous_const.sub continuous_id).continuousOn
      (fun _ hs => sub_pos.mpr hs.2)
  have hc : ContinuousOn G (Ioo a t) := hOc.clm_apply
    (hFc.mono (fun _ hs => ⟨hs.1.le, hs.2.le.trans ht.2.le⟩))
  have hc1 : ∀ x ∈ Ω, ContinuousOn (fun s => dWithin Ω (ambient Ω (G s)) x)
      (Ioo a t) := by
    intro x hx
    apply dh_jet_time hn hΩ H ht.2.le hFc (fun f => dWithin Ω (ambient Ω f) x)
    · intro u hu
      exact (dh_point_jets hu (subset_closure hx)).2.1
    · intro u v hu hv
      exact (dh_sub_jets hΩ hu hv).2.1 (subset_closure hx)
  have hc2 : ∀ x ∈ Ω, ContinuousOn (fun s => d2Within Ω (ambient Ω (G s)) x)
      (Ioo a t) := by
    intro x hx
    apply dh_jet_time hn hΩ H ht.2.le hFc (fun f => d2Within Ω (ambient Ω f) x)
    · intro u hu
      exact (dh_point_jets hu (subset_closure hx)).2.2
    · intro u v hu hv
      exact (dh_sub_jets hΩ hu hv).2.2 (subset_closure hx)
  have hGi : IntegrableOn G (Ioo a t) volume := dh_cont_integrable H hFc ht.2.le
  have he (x : E n) (hx : x ∈ closure Ω) :
      ambient Ω V x = ∫ s in Ioo a t, ambient Ω (G s) x := by
    let L : KFun Ω →L[ℝ] ℝ :=
      BoundedContinuousFunction.evalCLM ℝ (⟨x, hx⟩ : ↥(closure Ω))
    calc
      _ = L (∫ s in Ioo a t, G s) := ambient_apply V hx
      _ = ∫ s in Ioo a t, L (G s) := (L.integral_comp_comm hGi).symm
      _ = _ := setIntegral_congr_fun measurableSet_Ioo
        (fun s _ => (ambient_apply (G s) hx).symm)
  have hE2 := dh_integrated_second_jet hΩ G M hMi hreg hM hc hc1 hc2 he
  have hLapV (x : E n) (hx : x ∈ Ω) :
      heatLaplacian Ω (ambient Ω V) x =
        ambient Ω (∫ s in Ioo a t, H.dt (t - s) (F s)) x := by
    have hx' := subset_closure hx
    let L : KFun Ω →L[ℝ] ℝ :=
      BoundedContinuousFunction.evalCLM ℝ (⟨x, hx'⟩ : ↥(closure Ω))
    have hi2 : IntegrableOn (fun s => d2Within Ω (ambient Ω (G s)) x)
        (Ioo a t) volume :=
      hMi.mono' ((hc2 x hx).aestronglyMeasurable measurableSet_Ioo)
        (ae_restrict_of_forall_mem measurableSet_Ioo fun s hs =>
          (dh_point_jets (hreg s hs) hx').2.2.trans (hM s hs))
    calc
      _ = dh_trace n (d2Within Ω (ambient Ω V) x) := (dh_trace_apply _ _).symm
      _ = dh_trace n (∫ s in Ioo a t, d2Within Ω (ambient Ω (G s)) x) := by
        rw [hE2 x hx]
      _ = ∫ s in Ioo a t, dh_trace n (d2Within Ω (ambient Ω (G s)) x) :=
        ((dh_trace n).integral_comp_comm hi2).symm
      _ = ∫ s in Ioo a t, ambient Ω (H.dt (t - s) (F s)) x := by
        apply setIntegral_congr_fun measurableSet_Ioo
        intro s hs
        change dh_trace n (d2Within Ω (ambient Ω (H.op (t - s) (F s))) x) =
          ambient Ω (H.dt (t - s) (F s)) x
        rw [dh_trace_apply]
        exact (H.spec.equation (t - s) (sub_pos.mpr hs.2) (F s) x hx').symm
      _ = ∫ s in Ioo a t, L (H.dt (t - s) (F s)) :=
        setIntegral_congr_fun measurableSet_Ioo (fun s _ => ambient_apply _ hx')
      _ = L (∫ s in Ioo a t, H.dt (t - s) (F s)) :=
        L.integral_comp_comm (hi t ⟨ht.1, ht.2.le⟩)
      _ = _ := (ambient_apply _ hx').symm
  have hlocal (x : E n) (hx : x ∈ Ω) :
      ambient Ω (evolutionDerivative H a h F t) x =
        heatLaplacian Ω (ambient Ω U) x + ambient Ω (F t) x := by
    have hx' := subset_closure hx
    have hsub : heatLaplacian Ω (ambient Ω V) x =
        heatLaplacian Ω (ambient Ω U) x - heatLaplacian Ω (ambient Ω W) x := by
      calc
        _ = dh_trace n (d2Within Ω (ambient Ω V) x) := (dh_trace_apply _ _).symm
        _ = dh_trace n (d2Within Ω (ambient Ω U) x -
            d2Within Ω (ambient Ω W) x) := by rw [hV2 hx', Pi.sub_apply]
        _ = _ := by rw [map_sub, dh_trace_apply, dh_trace_apply]
    have hheat : ambient Ω (H.dt (t - a) h) x =
        heatLaplacian Ω (ambient Ω W) x :=
      H.spec.equation (t - a) (sub_pos.mpr ht.1) h x hx'
    have hval : ambient Ω (evolutionDerivative H a h F t) x =
        ambient Ω (H.dt (t - a) h) x + ambient Ω (F t) x +
          ambient Ω (∫ s in Ioo a t, H.dt (t - s) (F s)) x := by
      simp [evolutionDerivative, ambient_apply _ hx']
    linarith only [hsub, hheat, hval, hLapV x hx]
  have hU1 : ContDiffOn ℝ 1 (dWithin Ω (ambient Ω U)) (closure Ω) :=
    hU.1.fderivWithin (uniqueDiffOn_closure hΩ) (by norm_num)
  have hU2 : ContDiffOn ℝ 0 (d2Within Ω (ambient Ω U)) (closure Ω) :=
    hU1.fderivWithin (uniqueDiffOn_closure hΩ) (by norm_num)
  have hLapc : ContinuousOn (heatLaplacian Ω (ambient Ω U)) (closure Ω) := by
    simpa only [Function.comp_def, dh_trace_apply] using
      (dh_trace n).continuous.comp_continuousOn hU2.continuousOn
  have hleft := dh_ambient_cont (evolutionDerivative H a h F t)
  have hright := hLapc.add (dh_ambient_cont (F t))
  intro x hx
  change ambient Ω (evolutionDerivative H a h F t) x =
    heatLaplacian Ω (ambient Ω U) x + ambient Ω (F t) x
  exact le_antisymm
    (le_on_closure (fun y hy => (hlocal y hy).le) hleft hright hx)
    (le_on_closure (fun y hy => (hlocal y hy).ge) hright hleft hx)
