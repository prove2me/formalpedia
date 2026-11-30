-- Prove2me | solution 1 for BQPNotInIP.OracleSep.claim_6_3_1
-- status  : ACCEPTED   (prove)
-- author  : @Shuze Chen
-- created : 2026-11-29T00:00:33.132774+00:00
-- url     : https://prove2.me/submissions/e3b45ab1-d0fc-4976-9340-51b873ae33cd

import Definitions.hex_1f.hex_fd.Def_BQPNotInIP_OracleSep_Analysis
open MeasureTheory ProbabilityTheory Set Filter Topology
set_option autoImplicit false
namespace R63
noncomputable abbrev γ : Measure ℝ := gaussianReal 0 1
noncomputable abbrev φ : ℝ → ℝ := gaussianPDFReal 0 1
lemma phi_eq (t : ℝ) : φ t = (Real.sqrt (2 * Real.pi))⁻¹ * Real.exp (-t ^ 2 / 2) := by
  simp [φ, gaussianPDFReal]
lemma phi0 : φ 0 = (Real.sqrt (2 * Real.pi))⁻¹ := by simp [phi_eq]
lemma phi_nonneg (t : ℝ) : 0 ≤ φ t := gaussianPDFReal_nonneg _ _ _
lemma phi_le (t : ℝ) : φ t ≤ φ 0 := by
  rw [phi_eq, phi_eq]
  apply mul_le_mul_of_nonneg_left _ (by positivity)
  apply Real.exp_le_exp.2
  nlinarith [sq_nonneg t]
lemma phi_anti {s t : ℝ} (hs : 0 ≤ s) (h : s ≤ t) : φ t ≤ φ s := by
  rw [phi_eq, phi_eq]
  apply mul_le_mul_of_nonneg_left _ (by positivity)
  apply Real.exp_le_exp.2
  nlinarith
lemma phi_neg (t : ℝ) : φ (-t) = φ t := by simp [phi_eq]
lemma phi0_le : φ 0 ≤ 2 / 5 := by
  rw [phi0]
  have hp : (3.14 : ℝ) < Real.pi := Real.pi_gt_d2
  have h1 : (5/2 : ℝ) ≤ Real.sqrt (2 * Real.pi) := by
    rw [Real.le_sqrt (by norm_num) (by positivity)]; nlinarith
  rw [inv_le_comm₀ (by positivity) (by norm_num)]; linarith
lemma real_eq_integral (s : Set ℝ) : γ.real s = ∫ x in s, φ x := by
  rw [measureReal_def, gaussianReal_apply_eq_integral _ one_ne_zero,
    ENNReal.toReal_ofReal (setIntegral_nonneg_of_ae (ae_of_all _ fun x => phi_nonneg x) |>.trans_eq' rfl)]
lemma phi_integrable : Integrable φ := integrable_gaussianPDFReal _ _
lemma real_Ioc_le {u v : ℝ} (h : u ≤ v) : γ.real (Ioc u v) ≤ (v - u) * φ 0 := by
  rw [real_eq_integral]
  calc ∫ x in Ioc u v, φ x ≤ ∫ x in Ioc u v, φ 0 := by
        apply setIntegral_mono_on phi_integrable.integrableOn (integrableOn_const (by simp))
          measurableSet_Ioc (fun x _ => phi_le x)
    _ = (v - u) * φ 0 := by
        rw [setIntegral_const]; simp [h, smul_eq_mul]
lemma real_Ioi_le (u v : ℝ) : γ.real (Ioi u) ≤ γ.real (Ioi v) + |u - v| * φ 0 := by
  rcases le_or_gt v u with h | h
  · have : γ.real (Ioi u) ≤ γ.real (Ioi v) := measureReal_mono (Ioi_subset_Ioi h)
    nlinarith [abs_nonneg (u - v), phi_nonneg 0]
  · have hU : Ioi u ⊆ Ioc u v ∪ Ioi v := by
      intro x hx; by_cases hxv : x ≤ v
      · exact Or.inl ⟨hx, hxv⟩
      · exact Or.inr (lt_of_not_ge hxv)
    calc γ.real (Ioi u) ≤ γ.real (Ioc u v ∪ Ioi v) := measureReal_mono hU
      _ ≤ γ.real (Ioc u v) + γ.real (Ioi v) := measureReal_union_le _ _
      _ ≤ (v - u) * φ 0 + γ.real (Ioi v) := by linarith [real_Ioc_le h.le]
      _ = γ.real (Ioi v) + |u - v| * φ 0 := by
          rw [abs_of_neg (by linarith)]; ring
lemma hasDerivAt_phi (t : ℝ) : HasDerivAt φ (-t * φ t) t := by
  have h1 : HasDerivAt (fun t : ℝ => -t ^ 2 / 2) (-t) t := by
    have := (hasDerivAt_pow 2 t).const_mul (-1/2 : ℝ)
    have e : (fun t : ℝ => -t ^ 2 / 2) = fun t => (-1/2:ℝ) * t ^ 2 := by funext t; ring
    rw [e]; refine this.congr_deriv ?_; norm_num; ring
  have h2 := (h1.exp).const_mul (Real.sqrt (2 * Real.pi))⁻¹
  have hf : φ = fun t => (Real.sqrt (2 * Real.pi))⁻¹ * Real.exp (-t ^ 2 / 2) := funext phi_eq
  have he : -t * φ t = (Real.sqrt (2 * Real.pi))⁻¹ * (Real.exp (-t ^ 2 / 2) * -t) := by
    rw [phi_eq]; ring
  rw [he, hf]; exact h2
lemma tendsto_phi : Tendsto φ atTop (𝓝 0) := by
  have hf : φ = fun t => (Real.sqrt (2 * Real.pi))⁻¹ * Real.exp (-t ^ 2 / 2) := funext phi_eq
  rw [hf]
  have : Tendsto (fun t : ℝ => Real.exp (-t ^ 2 / 2)) atTop (𝓝 0) := by
    apply Real.tendsto_exp_atBot.comp
    have : Tendsto (fun t : ℝ => t ^ 2) atTop atTop := tendsto_pow_atTop (by norm_num)
    have h2 := this.atTop_div_const (show (0:ℝ) < 2 by norm_num)
    exact (tendsto_neg_atTop_atBot.comp h2).congr (fun t => by simp [neg_div])
  simpa using this.const_mul (Real.sqrt (2 * Real.pi))⁻¹
lemma integral_Ioi_mul_phi : ∫ t in Ioi (0:ℝ), t * φ t = φ 0 := by
  have := integral_Ioi_of_hasDerivAt_of_nonneg (g := fun t => -φ t) (g' := fun t => t * φ t)
    (a := 0) (l := 0) ((hasDerivAt_phi 0).neg.continuousAt.continuousWithinAt)
    (fun x _ => by
      have := (hasDerivAt_phi x).neg
      simp only [neg_mul, neg_neg] at this
      exact this)
    (fun x hx => mul_nonneg (le_of_lt hx) (phi_nonneg x))
    (by simpa using tendsto_phi.neg)
  rw [this]; ring
lemma mills {b : ℝ} (hb : 0 ≤ b) : φ b ≤ (1 + b) * γ.real (Ioi b) := by
  have hderiv : ∀ x ∈ Ioi b, HasDerivAt (fun t => -φ t / (t + 1))
      (φ x * ((x ^ 2 + x + 1) / (x + 1) ^ 2)) x := by
    intro x hx
    have hx1 : x + 1 ≠ 0 := by have : b < x := hx; linarith
    have := ((hasDerivAt_phi x).neg).div ((hasDerivAt_id x).add_const 1) hx1
    have e : (fun t => -φ t / (t + 1)) = (-φ / fun x => id x + 1) := by funext t; simp
    rw [e]; refine this.congr_deriv ?_
    simp only [id, Pi.neg_apply]
    field_simp
    ring
  have hcont : ContinuousWithinAt (fun t => -φ t / (t + 1)) (Ici b) b := by
    apply ContinuousAt.continuousWithinAt
    exact ((hasDerivAt_phi b).neg.continuousAt).div (continuousAt_id.add continuousAt_const)
      (by linarith)
  have hlim : Tendsto (fun t => -φ t / (t + 1)) atTop (𝓝 0) := by
    have h1 : Tendsto (fun t : ℝ => (t + 1)⁻¹) atTop (𝓝 0) :=
      tendsto_inv_atTop_zero.comp (tendsto_atTop_add_const_right _ 1 tendsto_id)
    have := (tendsto_phi.neg).mul h1
    simpa [div_eq_mul_inv] using this
  have hI := integral_Ioi_of_hasDerivAt_of_nonneg hcont hderiv
    (fun x hx => mul_nonneg (phi_nonneg x)
      (div_nonneg (by nlinarith [sq_nonneg (x + 1/2)]) (sq_nonneg _))) hlim
  have hle : ∫ x in Ioi b, φ x * ((x ^ 2 + x + 1) / (x + 1) ^ 2) ≤ ∫ x in Ioi b, φ x := by
    apply setIntegral_mono_on _ phi_integrable.integrableOn measurableSet_Ioi
    · intro x hx
      have hx0 : 0 ≤ x := le_trans hb (le_of_lt hx)
      have : (x ^ 2 + x + 1) / (x + 1) ^ 2 ≤ 1 := by
        rw [div_le_one (by positivity)]; nlinarith
      calc φ x * ((x ^ 2 + x + 1) / (x + 1) ^ 2) ≤ φ x * 1 :=
            mul_le_mul_of_nonneg_left this (phi_nonneg x)
        _ = φ x := mul_one _
    · refine Integrable.mono' phi_integrable.integrableOn ?_ ?_
      · exact ((measurable_gaussianPDFReal 0 1).mul (by fun_prop)).aestronglyMeasurable
      · refine (ae_restrict_iff' measurableSet_Ioi).2 (ae_of_all _ fun x hx => ?_)
        have hx0 : 0 ≤ x := le_trans hb (le_of_lt hx)
        have : (x ^ 2 + x + 1) / (x + 1) ^ 2 ≤ 1 := by
          rw [div_le_one (by positivity)]; nlinarith
        rw [Real.norm_eq_abs, abs_of_nonneg (mul_nonneg (phi_nonneg x)
          (div_nonneg (by nlinarith [sq_nonneg (x + 1/2)]) (sq_nonneg _)))]
        calc φ x * ((x ^ 2 + x + 1) / (x + 1) ^ 2) ≤ φ x * 1 :=
              mul_le_mul_of_nonneg_left this (phi_nonneg x)
          _ = φ x := mul_one _
  rw [hI, ← real_eq_integral] at hle
  have : φ b / (b + 1) ≤ γ.real (Ioi b) := by simpa [neg_div] using hle
  rw [div_le_iff₀ (by linarith)] at this
  linarith
end R63
namespace R63
lemma integral_pos_part : ∫ w, max w 0 ∂γ = φ 0 := by
  rw [integral_gaussianReal_eq_integral_smul one_ne_zero]
  have : (fun w : ℝ => gaussianPDFReal 0 1 w • max w 0) =
      (Ioi (0:ℝ)).indicator (fun t => t * φ t) := by
    funext w
    by_cases hw : 0 < w
    · simp [indicator_of_mem (show w ∈ Ioi (0:ℝ) from hw), max_eq_left hw.le, smul_eq_mul, mul_comm]
    · simp [indicator_of_notMem (show w ∉ Ioi (0:ℝ) from hw), max_eq_right (not_lt.1 hw)]
  rw [this, integral_indicator measurableSet_Ioi, integral_Ioi_mul_phi]
lemma core (μ σ c δ M : ℝ) (hσ : 0 < σ) (hc : 0 < c) (hδ : 0 < δ)
    (hM : ∀ z, 0 < μ + σ * z → φ z ≤ M) :
    ∫ z in {z | 0 < μ + σ * z}, γ.real (Ioi (c * (μ + σ * z) / δ)) ∂γ ≤
      δ / (c * σ) * φ 0 * M := by
  set f : ℝ → ℝ → ℝ := fun z w => if 0 < μ + σ * z ∧ c * (μ + σ * z) / δ < w then 1 else 0 with hf
  have hA : MeasurableSet {z : ℝ | 0 < μ + σ * z} := measurableSet_lt (by fun_prop) (by fun_prop)
  have hmeas : Measurable (Function.uncurry f) := by
    have hset : MeasurableSet {p : ℝ × ℝ | 0 < μ + σ * p.1 ∧ c * (μ + σ * p.1) / δ < p.2} :=
      (measurableSet_lt (by fun_prop : Measurable fun p : ℝ × ℝ => (0:ℝ))
        (by fun_prop : Measurable fun p : ℝ × ℝ => μ + σ * p.1)).inter
      (measurableSet_lt (by fun_prop : Measurable fun p : ℝ × ℝ => c * (μ + σ * p.1) / δ)
        (by fun_prop : Measurable fun p : ℝ × ℝ => p.2))
    exact Measurable.ite hset measurable_const measurable_const
  have hint : Integrable (Function.uncurry f) (γ.prod γ) := by
    refine Integrable.of_bound hmeas.aestronglyMeasurable 1 (ae_of_all _ fun p => ?_)
    simp only [Function.uncurry, hf]; split_ifs <;> simp
  have hL : ∫ z in {z | 0 < μ + σ * z}, γ.real (Ioi (c * (μ + σ * z) / δ)) ∂γ =
      ∫ z, ∫ w, f z w ∂γ ∂γ := by
    rw [← integral_indicator hA]
    congr 1; funext z
    by_cases hz : 0 < μ + σ * z
    · rw [indicator_of_mem (show z ∈ {z : ℝ | 0 < μ + σ * z} from hz),
        ← integral_indicator_one measurableSet_Ioi]
      congr 1; funext w
      by_cases hw : c * (μ + σ * z) / δ < w
      · simp [hf, hz, hw, indicator_of_mem (show w ∈ Ioi _ from hw)]
      · simp [hf, hz, hw, indicator_of_notMem (show w ∉ Ioi _ from hw)]
    · rw [indicator_of_notMem (show z ∉ {z : ℝ | 0 < μ + σ * z} from hz)]
      simp [hf, hz]
  rw [hL, integral_integral_swap hint]
  have hM0 : 0 ≤ M := le_trans (phi_nonneg _) (hM (-μ/σ + 1/σ) (by field_simp; linarith))
  have hinner : ∀ w, ∫ z, f z w ∂γ ≤ δ / (c * σ) * M * max w 0 := by
    intro w
    set S := {z : ℝ | 0 < μ + σ * z} ∩ {z | c * (μ + σ * z) / δ < w} with hS
    have hSm : MeasurableSet S := hA.inter (measurableSet_lt (by fun_prop) (by fun_prop))
    have heq : (fun z => f z w) = S.indicator 1 := by
      funext z; by_cases h1 : 0 < μ + σ * z <;> by_cases h2 : c * (μ + σ * z) / δ < w <;>
        simp [hf, hS, h1, h2]
    rw [heq, integral_indicator_one hSm, real_eq_integral]
    rcases le_or_gt w 0 with hw | hw
    · have hSe : S = ∅ := by
        ext z; simp only [hS, mem_inter_iff, mem_setOf_eq, mem_empty_iff_false, iff_false, not_and]
        intro h1 h2
        have : 0 < c * (μ + σ * z) / δ := by positivity
        linarith
      simp [hSe, max_eq_right hw]
    · have hsub : S ⊆ Ioc (-μ/σ) (-μ/σ + δ * w / (c * σ)) := by
        intro z hz
        simp only [hS, mem_inter_iff, mem_setOf_eq] at hz
        obtain ⟨h1, h2⟩ := hz
        rw [div_lt_iff₀ hδ] at h2
        constructor
        · rw [div_lt_iff₀ hσ]; linarith
        · rw [show -μ/σ + δ * w / (c * σ) = (δ * w / c - μ) / σ by field_simp; ring,
            le_div_iff₀ hσ]
          have : μ + σ * z ≤ δ * w / c := by rw [le_div_iff₀ hc]; nlinarith
          linarith
      calc ∫ x in S, φ x ≤ ∫ x in S, M := by
            apply setIntegral_mono_on phi_integrable.integrableOn
              (integrableOn_const ((measure_mono hsub).trans_lt measure_Ioc_lt_top).ne) hSm
            intro z hz; exact hM z hz.1
        _ = volume.real S * M := by rw [setIntegral_const, smul_eq_mul]
        _ ≤ volume.real (Ioc (-μ/σ) (-μ/σ + δ * w / (c * σ))) * M := by
            apply mul_le_mul_of_nonneg_right _ hM0
            exact measureReal_mono hsub measure_Ioc_lt_top.ne
        _ = δ / (c * σ) * M * max w 0 := by
            rw [Real.volume_real_Ioc_of_le
              (by have h0 : 0 ≤ δ * w / (c * σ) := by positivity
                  linarith), max_eq_left hw.le]
            field_simp; ring
  calc ∫ w, ∫ z, f z w ∂γ ∂γ ≤ ∫ w, δ / (c * σ) * M * max w 0 ∂γ := by
        apply integral_mono_of_nonneg
        · exact ae_of_all _ fun w => integral_nonneg fun z => by
            simp only [hf]; split_ifs <;> norm_num
        · have h1 : Integrable (fun w : ℝ => w) γ := (memLp_id_gaussianReal 1).integrable le_rfl
          exact (h1.sup (integrable_const 0)).const_mul _
        · exact ae_of_all _ hinner
    _ = δ / (c * σ) * φ 0 * M := by
        rw [integral_const_mul, integral_pos_part]; ring
end R63
namespace R63
lemma setA_eq (μ σ : ℝ) (hσ : 0 < σ) : {z : ℝ | 0 < μ + σ * z} = Ioi (-μ / σ) := by
  ext z; simp only [mem_setOf_eq, mem_Ioi]
  rw [div_lt_iff₀ hσ]; constructor <;> intro h <;> linarith
lemma measurable_tail : Measurable (fun t : ℝ => γ.real (Ioi t)) := by
  apply Antitone.measurable
  intro s t hst
  exact measureReal_mono (Ioi_subset_Ioi hst)
lemma tail_pos (b : ℝ) : 0 < γ.real (Ioi b) := by
  rcases le_or_gt 0 b with hb | hb
  · have h := mills hb
    have hp : 0 < φ b := gaussianPDFReal_pos _ _ _ one_ne_zero
    by_contra hc; push Not at hc
    have : (1 + b) * γ.real (Ioi b) ≤ 0 := mul_nonpos_of_nonneg_of_nonpos (by linarith) hc
    linarith
  · have h := mills (le_refl (0:ℝ))
    have hp : 0 < φ 0 := gaussianPDFReal_pos _ _ _ one_ne_zero
    have : γ.real (Ioi 0) ≤ γ.real (Ioi b) := measureReal_mono (Ioi_subset_Ioi hb.le)
    linarith
lemma main_bound (μ σ c δ e : ℝ) (hσ : 0 < σ) (hσ1 : σ ≤ 1) (hc : 4/5 ≤ c) (hδ : 0 < δ) :
    ∫ z in {z | 0 < μ + σ * z}, 2 * γ.real (Ioi ((c * (μ + σ * z) + e) / δ)) ∂γ ≤
      (2 * (|e| / δ) * φ 0 + δ * (1 / σ + |μ| / σ ^ 2)) * γ.real {z : ℝ | 0 < μ + σ * z} := by
  have hc0 : 0 < c := by linarith
  set A := {z : ℝ | 0 < μ + σ * z} with hAdef
  have hA : MeasurableSet A := measurableSet_lt (by fun_prop) (by fun_prop)
  have hpt : ∀ z, 2 * γ.real (Ioi ((c * (μ + σ * z) + e) / δ)) ≤
      2 * γ.real (Ioi (c * (μ + σ * z) / δ)) + 2 * (|e| / δ) * φ 0 := by
    intro z
    have := real_Ioi_le ((c * (μ + σ * z) + e) / δ) (c * (μ + σ * z) / δ)
    have he : |(c * (μ + σ * z) + e) / δ - c * (μ + σ * z) / δ| = |e| / δ := by
      rw [← sub_div, abs_div, abs_of_pos hδ]; ring_nf
    rw [he] at this; linarith
  have hm1 : Measurable (fun z : ℝ => γ.real (Ioi ((c * (μ + σ * z) + e) / δ))) :=
    measurable_tail.comp (by fun_prop)
  have hm2 : Measurable (fun z : ℝ => γ.real (Ioi (c * (μ + σ * z) / δ))) :=
    measurable_tail.comp (by fun_prop)
  have hb1 : ∀ t, ‖γ.real (Ioi t)‖ ≤ 1 := fun t => by
    rw [Real.norm_eq_abs, abs_of_nonneg measureReal_nonneg]; exact measureReal_le_one
  have hI2 : Integrable (fun z : ℝ => γ.real (Ioi (c * (μ + σ * z) / δ))) γ :=
    Integrable.of_bound hm2.aestronglyMeasurable 1 (ae_of_all _ fun z => hb1 _)
  have step1 : ∫ z in A, 2 * γ.real (Ioi ((c * (μ + σ * z) + e) / δ)) ∂γ ≤
      ∫ z in A, (2 * γ.real (Ioi (c * (μ + σ * z) / δ)) + 2 * (|e| / δ) * φ 0) ∂γ := by
    apply setIntegral_mono_on _ _ hA (fun z _ => hpt z)
    · exact (Integrable.of_bound (hm1.const_mul 2).aestronglyMeasurable 2
        (ae_of_all _ fun z => by
          rw [norm_mul]; simpa using mul_le_mul_of_nonneg_left (hb1 _) (by norm_num : (0:ℝ) ≤ 2))).integrableOn
    · exact ((hI2.const_mul 2).add (integrable_const _)).integrableOn
  rw [integral_add ((hI2.const_mul 2).integrableOn) (integrable_const _).integrableOn,
    setIntegral_const, smul_eq_mul] at step1
  have hcore : 2 * ∫ z in A, γ.real (Ioi (c * (μ + σ * z) / δ)) ∂γ ≤
      δ * (1 / σ + |μ| / σ ^ 2) * γ.real A := by
    have h2φ : 2 * φ 0 / c ≤ 1 := by
      rw [div_le_one hc0]; linarith [phi0_le]
    rcases le_or_gt 0 μ with hμ | hμ
    · have hc1 := core μ σ c δ (φ 0) hσ hc0 hδ (fun z _ => phi_le z)
      have hm := mills (le_refl (0:ℝ))
      have hsub : γ.real (Ioi 0) ≤ γ.real A := by
        rw [hAdef, setA_eq μ σ hσ]
        exact measureReal_mono (Ioi_subset_Ioi (by
          have : 0 ≤ μ / σ := div_nonneg hμ hσ.le
          rw [neg_div]; linarith))
      have hφ0 : φ 0 ≤ γ.real A := by linarith
      have hA0 : 0 ≤ γ.real A := measureReal_nonneg
      calc 2 * ∫ z in A, γ.real (Ioi (c * (μ + σ * z) / δ)) ∂γ
          ≤ 2 * (δ / (c * σ) * φ 0 * φ 0) := by linarith
        _ = δ / σ * (2 * φ 0 / c) * φ 0 := by field_simp
        _ ≤ δ / σ * 1 * γ.real A := by
            apply mul_le_mul (mul_le_mul_of_nonneg_left h2φ (by positivity)) hφ0
              (phi_nonneg 0) (by positivity)
        _ ≤ δ * (1 / σ + |μ| / σ ^ 2) * γ.real A := by
            apply mul_le_mul_of_nonneg_right _ hA0
            have : 0 ≤ |μ| / σ ^ 2 := by positivity
            rw [mul_one, div_eq_mul_one_div]; nlinarith
    · set b := -μ / σ with hb
      have hb0 : 0 < b := by rw [hb, neg_div]; have := div_neg_of_neg_of_pos hμ hσ; linarith
      have hc1 := core μ σ c δ (φ b) hσ hc0 hδ (fun z hz => by
        apply phi_anti hb0.le
        rw [hb, div_le_iff₀ hσ]; linarith)
      have hm := mills hb0.le
      have hAeq : γ.real A = γ.real (Ioi b) := by rw [hAdef, setA_eq μ σ hσ]
      have hbσ : 1 + b = σ * (1 / σ + |μ| / σ ^ 2) := by
        rw [abs_of_neg hμ, hb]; field_simp
      calc 2 * ∫ z in A, γ.real (Ioi (c * (μ + σ * z) / δ)) ∂γ
          ≤ 2 * (δ / (c * σ) * φ 0 * φ b) := by linarith
        _ = δ / σ * (2 * φ 0 / c) * φ b := by field_simp
        _ ≤ δ / σ * 1 * ((1 + b) * γ.real (Ioi b)) := by
            apply mul_le_mul (mul_le_mul_of_nonneg_left h2φ (by positivity)) hm
              (phi_nonneg b) (by positivity)
        _ = δ * (1 / σ + |μ| / σ ^ 2) * γ.real A := by
            rw [hbσ, hAeq]; field_simp
  simp only [integral_const_mul] at step1 ⊢
  nlinarith [hcore, step1]
end R63
namespace R63
open BQPNotInIP.OracleSep
lemma mp_neg : MeasurePreserving (fun z : ℝ => -z) γ γ := by
  refine ⟨measurable_neg, ?_⟩
  have := gaussianReal_map_neg (μ := (0:ℝ)) (v := 1)
  simpa using this
lemma integral_neg_eq (F : ℝ → ℝ) : ∫ z, F (-z) ∂γ = ∫ z, F z ∂γ :=
  (mp_neg.integral_comp (measurableEmbedding_neg) F)
lemma cdf_eq_one_sub (u : ℝ) : cdf γ u = 1 - γ.real (Ioi u) := by
  rw [cdf_eq_real, ← probReal_compl_eq_one_sub measurableSet_Ioi, compl_Ioi]
lemma cdf_eq_tail_neg (u : ℝ) : cdf γ u = γ.real (Ioi (-u)) := by
  rw [cdf_eq_real]
  have h1 : γ.real (Ioi (-u)) = γ.real ((fun z : ℝ => -z) ⁻¹' (Ioi (-u))) := by
    rw [measureReal_def, measureReal_def, mp_neg.measure_preimage measurableSet_Ioi.nullMeasurableSet]
  have h2 : (fun z : ℝ => -z) ⁻¹' (Ioi (-u)) = Iio u := by ext z; simp
  rw [h1, h2]
  have : γ {u} = 0 := by
    haveI := nullSingletonClass_gaussianReal (μ := (0:ℝ)) (v := 1) one_ne_zero
    exact measure_singleton u
  rw [measureReal_def, measureReal_def, measure_congr (Iio_ae_eq_Iic' this)]
lemma measurable_cdf_γ : Measurable (cdf γ) := (cdf γ).mono.measurable
lemma smoothSign_le_one (a δ t : ℝ) : smoothSign a δ t ≤ 1 := by
  unfold smoothSign; have := cdf_le_one γ ((a + Real.sqrt (1 - δ ^ 2) * t) / δ); linarith
lemma one_sub_smoothSign (a δ t : ℝ) :
    1 - smoothSign a δ t = 2 * γ.real (Ioi ((a + Real.sqrt (1 - δ ^ 2) * t) / δ)) := by
  unfold smoothSign; rw [cdf_eq_one_sub]; ring
lemma one_add_smoothSign (a δ t : ℝ) :
    1 + smoothSign a δ t = 2 * γ.real (Ioi (-((a + Real.sqrt (1 - δ ^ 2) * t) / δ))) := by
  unfold smoothSign; rw [cdf_eq_tail_neg]; ring
theorem claim (a d s τ δ : ℝ)
    (hs : s = 1 ∨ s = -1) (hτ : (1:ℝ)/2 ≤ τ ∧ τ ≤ 1)
    (hδ : 0 < δ ∧ δ ≤ (1:ℝ)/2) :
    let G := fun z : ℝ => Real.sqrt τ*z + Real.sqrt (1-τ)*d
    let E := {z : ℝ | Real.sign (a + G z) = s}
    |s - (∫ z in E, smoothSign a δ (G z) ∂(gaussianReal 0 1)) /
      (gaussianReal 0 1).real E| ≤ 3*δ*(1+|a|+|d|) := by
  intro G E
  obtain ⟨hδ0, hδ1⟩ := hδ
  set σ := Real.sqrt τ with hσdef
  set c := Real.sqrt (1 - δ ^ 2) with hcdef
  set μ := a + Real.sqrt (1 - τ) * d with hμdef
  have hσ0 : 0 < σ := Real.sqrt_pos.2 (by linarith)
  have hσ1 : σ ≤ 1 := by rw [hσdef]; rw [Real.sqrt_le_one]; linarith
  have hσsq : σ ^ 2 = τ := Real.sq_sqrt (by linarith)
  have hc45 : 4/5 ≤ c := by
    rw [hcdef, Real.le_sqrt (by norm_num) (by nlinarith)]; nlinarith
  have hc1 : c ≤ 1 := by rw [hcdef, Real.sqrt_le_one]; nlinarith
  have hcsq : c ^ 2 = 1 - δ ^ 2 := Real.sq_sqrt (by nlinarith)
  have h1c : 1 - c ≤ δ ^ 2 := by nlinarith
  have hG : ∀ z, a + G z = μ + σ * z := fun z => by simp only [G, hμdef]; ring
  have hinner : ∀ z, a + c * G z = c * (μ + σ * z) + (1 - c) * a := fun z => by
    have := hG z; simp only [G] at this ⊢; nlinarith
  set K := 2 * (|(1 - c) * a| / δ) * φ 0 + δ * (1 / σ + |μ| / σ ^ 2) with hK
  have hKle : K ≤ 3 * δ * (1 + |a| + |d|) := by
    have he : |(1 - c) * a| ≤ δ ^ 2 * |a| := by
      rw [abs_mul, abs_of_nonneg (by linarith)]
      exact mul_le_mul_of_nonneg_right h1c (abs_nonneg a)
    have hφ := phi0_le
    have hφ0 := phi_nonneg 0
    have t1 : 2 * (|(1 - c) * a| / δ) * φ 0 ≤ δ * |a| := by
      have : |(1 - c) * a| / δ ≤ δ * |a| := by
        rw [div_le_iff₀ hδ0]; nlinarith
      have hY : 0 ≤ |(1 - c) * a| / δ := div_nonneg (abs_nonneg _) hδ0.le
      have := mul_le_mul this hφ hφ0 (by positivity)
      nlinarith [abs_nonneg a]
    have hμle : |μ| ≤ |a| + |d| := by
      have hs1 : Real.sqrt (1 - τ) ≤ 1 := by rw [Real.sqrt_le_one]; linarith
      calc |μ| ≤ |a| + |Real.sqrt (1 - τ) * d| := abs_add_le _ _
        _ ≤ |a| + |d| := by
          rw [abs_mul, abs_of_nonneg (Real.sqrt_nonneg _)]
          nlinarith [abs_nonneg d]
    have t2 : 1 / σ ≤ 2 := by
      rw [div_le_iff₀ hσ0]; nlinarith
    have t3 : |μ| / σ ^ 2 ≤ 2 * (|a| + |d|) := by
      rw [hσsq, div_le_iff₀ (by linarith)]; nlinarith [abs_nonneg μ]
    nlinarith [abs_nonneg a, abs_nonneg d]
  have hmeasS : Measurable (fun z => smoothSign a δ (G z)) := by
    unfold smoothSign; exact (measurable_cdf_γ.comp (by fun_prop)).const_mul 2 |>.sub_const 1
  have hbS : ∀ z, ‖smoothSign a δ (G z)‖ ≤ 1 := by
    intro z; rw [Real.norm_eq_abs, abs_le]; constructor
    · unfold smoothSign; have := cdf_nonneg γ ((a + Real.sqrt (1 - δ ^ 2) * G z) / δ); linarith
    · exact smoothSign_le_one _ _ _
  have hIS : Integrable (fun z => smoothSign a δ (G z)) γ :=
    Integrable.of_bound hmeasS.aestronglyMeasurable 1 (ae_of_all _ hbS)
  rcases hs with rfl | rfl
  · 
    have hE : E = {z : ℝ | 0 < μ + σ * z} := by
      ext z; simp only [E, mem_setOf_eq, hG z]
      constructor
      · intro h; by_contra h'; push Not at h'
        rcases h'.lt_or_eq with h' | h'
        · rw [Real.sign_of_neg h'] at h; norm_num at h
        · rw [h', Real.sign_zero] at h; norm_num at h
      · intro h; exact Real.sign_of_pos h
    have hEm : MeasurableSet E := by rw [hE]; exact measurableSet_lt (by fun_prop) (by fun_prop)
    have hEpos : 0 < γ.real E := by rw [hE, setA_eq μ σ hσ0]; exact tail_pos _
    have hsplit : ∫ z in E, smoothSign a δ (G z) ∂γ =
        γ.real E - ∫ z in E, 2 * γ.real (Ioi ((c * (μ + σ * z) + (1 - c) * a) / δ)) ∂γ := by
      have h1 : ∫ z in E, (1 - smoothSign a δ (G z)) ∂γ =
          ∫ z in E, 2 * γ.real (Ioi ((c * (μ + σ * z) + (1 - c) * a) / δ)) ∂γ := by
        congr 1; funext z; rw [one_sub_smoothSign, hinner]
      rw [← h1, integral_sub (integrable_const _).integrableOn hIS.integrableOn, setIntegral_const,
        smul_eq_mul, mul_one]; ring
    have hJ := main_bound μ σ c δ ((1 - c) * a) hσ0 hσ1 hc45 hδ0
    rw [← hE] at hJ
    have hJ0 : 0 ≤ ∫ z in E, 2 * γ.real (Ioi ((c * (μ + σ * z) + (1 - c) * a) / δ)) ∂γ :=
      setIntegral_nonneg hEm (fun z _ => by positivity)
    rw [hsplit]
    have : (1:ℝ) - (γ.real E - ∫ z in E, 2 * γ.real (Ioi ((c * (μ + σ * z) + (1 - c) * a) / δ)) ∂γ)
        / γ.real E = (∫ z in E, 2 * γ.real (Ioi ((c * (μ + σ * z) + (1 - c) * a) / δ)) ∂γ) / γ.real E := by
      field_simp; ring
    rw [this, abs_of_nonneg (div_nonneg hJ0 hEpos.le), div_le_iff₀ hEpos]
    nlinarith
  · 
    have hE : E = {z : ℝ | μ + σ * z < 0} := by
      ext z; simp only [E, mem_setOf_eq, hG z]
      constructor
      · intro h; by_contra h'; push Not at h'
        rcases h'.lt_or_eq with h' | h'
        · rw [Real.sign_of_pos h'] at h; norm_num at h
        · rw [← h', Real.sign_zero] at h; norm_num at h
      · intro h; exact Real.sign_of_neg h
    have hEm : MeasurableSet E := by rw [hE]; exact measurableSet_lt (by fun_prop) (by fun_prop)
    set A' := {z : ℝ | 0 < -μ + σ * z} with hA'
    have hA'm : MeasurableSet A' := measurableSet_lt (by fun_prop) (by fun_prop)
    have hrefl : ∀ F : ℝ → ℝ, ∫ z in E, F z ∂γ = ∫ z in A', F (-z) ∂γ := by
      intro F
      rw [← integral_indicator hEm, ← integral_indicator hA'm, ← integral_neg_eq]
      congr 1; funext z
      by_cases hz : 0 < -μ + σ * z
      · have hz' : -z ∈ E := by rw [hE]; simp only [mem_setOf_eq]; linarith
        rw [indicator_of_mem hz', indicator_of_mem (show z ∈ A' from hz)]
      · have hz' : -z ∉ E := by rw [hE]; simp only [mem_setOf_eq]; linarith
        rw [indicator_of_notMem hz', indicator_of_notMem (show z ∉ A' from hz)]
    have hEA : γ.real E = γ.real A' := by
      have := hrefl (fun _ => 1)
      simpa [setIntegral_const] using this
    have hEpos : 0 < γ.real E := by rw [hEA, hA', setA_eq (-μ) σ hσ0]; exact tail_pos _
    have hsplit : ∫ z in E, smoothSign a δ (G z) ∂γ =
        (∫ z in A', 2 * γ.real (Ioi ((c * (-μ + σ * z) + -((1 - c) * a)) / δ)) ∂γ) - γ.real E := by
      have h1 : ∫ z in E, (1 + smoothSign a δ (G z)) ∂γ =
          ∫ z in A', 2 * γ.real (Ioi ((c * (-μ + σ * z) + -((1 - c) * a)) / δ)) ∂γ := by
        rw [hrefl]; congr 1; funext z; rw [one_add_smoothSign, hinner]; congr 3; ring
      rw [← h1, integral_add (integrable_const _).integrableOn hIS.integrableOn, setIntegral_const,
        smul_eq_mul, mul_one]; ring
    have hJ := main_bound (-μ) σ c δ (-((1 - c) * a)) hσ0 hσ1 hc45 hδ0
    rw [← hA', ← hEA, abs_neg, abs_neg] at hJ
    have hJ0 : 0 ≤ ∫ z in A', 2 * γ.real (Ioi ((c * (-μ + σ * z) + -((1 - c) * a)) / δ)) ∂γ :=
      setIntegral_nonneg hA'm (fun z _ => by positivity)
    rw [hsplit]
    have : (-1:ℝ) - ((∫ z in A', 2 * γ.real (Ioi ((c * (-μ + σ * z) + -((1 - c) * a)) / δ)) ∂γ)
        - γ.real E) / γ.real E =
        -((∫ z in A', 2 * γ.real (Ioi ((c * (-μ + σ * z) + -((1 - c) * a)) / δ)) ∂γ) / γ.real E) := by
      field_simp; ring
    rw [this, abs_neg, abs_of_nonneg (div_nonneg hJ0 hEpos.le), div_le_iff₀ hEpos]
    nlinarith
end R63
open BQPNotInIP.OracleSep
theorem solution (a d s τ δ : ℝ)
    (hs : s = 1 ∨ s = -1) (hτ : (1:ℝ)/2 ≤ τ ∧ τ ≤ 1)
    (hδ : 0 < δ ∧ δ ≤ (1:ℝ)/2) :
    let G := fun z : ℝ => Real.sqrt τ*z + Real.sqrt (1-τ)*d
    let E := {z : ℝ | Real.sign (a + G z) = s}
    |s - (∫ z in E, smoothSign a δ (G z) ∂(gaussianReal 0 1)) /
      (gaussianReal 0 1).real E| ≤ 3*δ*(1+|a|+|d|) :=
  R63.claim a d s τ δ hs hτ hδ
