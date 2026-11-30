-- Prove2me | solution 1 for PeskirShiryaev.SharpInequalities.sharp_plus
-- status  : ACCEPTED   (prove)
-- author  : @Shuze Chen
-- created : 2026-11-28T02:22:02.621425+00:00
-- url     : https://prove2.me/submissions/7a2b0b14-cfee-4421-9040-c2b44685e88d

import Theorems.hex_da.hex_9b.Thm_PeskirShiryaev_SharpInequalities_jump_example
import Mathlib.Analysis.SpecialFunctions.ImproperIntegrals
import Mathlib.MeasureTheory.Integral.IntegralEqImproper
open MeasureTheory ProbabilityTheory Filter Set
open scoped ENNReal NNReal Topology

namespace SPL

noncomputable def nu : Measure ℝ :=
  (volume.restrict (Ioi (0:ℝ))).withDensity
    (fun r => ((Real.toNNReal (Real.exp (-r)) : ℝ≥0) : ℝ≥0∞))

lemma dens_meas : Measurable (fun r : ℝ => Real.toNNReal (Real.exp (-r))) := by
  fun_prop

lemma setInt_nu (u : ℝ) (hu : 0 ≤ u) (g : ℝ → ℝ) :
    ∫ r in Ioi u, g r ∂nu = ∫ r in Ioi u, Real.exp (-r) * g r := by
  unfold nu
  rw [setIntegral_withDensity_eq_setIntegral_smul dens_meas _ measurableSet_Ioi,
    Measure.restrict_restrict measurableSet_Ioi,
    inter_eq_left.2 (Ioi_subset_Ioi hu)]
  refine setIntegral_congr_fun measurableSet_Ioi (fun r _ => ?_)
  simp [NNReal.smul_def, Real.coe_toNNReal _ (Real.exp_pos _).le]

lemma int_nu (g : ℝ → ℝ) :
    ∫ r, g r ∂nu = ∫ r in Ioi 0, Real.exp (-r) * g r := by
  unfold nu
  rw [integral_withDensity_eq_integral_smul dens_meas]
  refine setIntegral_congr_fun measurableSet_Ioi (fun r _ => ?_)
  simp [NNReal.smul_def, Real.coe_toNNReal _ (Real.exp_pos _).le]

lemma integrable_nu (g : ℝ → ℝ) :
    Integrable g nu ↔ IntegrableOn (fun r => Real.exp (-r) * g r) (Ioi 0) := by
  unfold nu
  rw [integrable_withDensity_iff_integrable_smul dens_meas]
  unfold IntegrableOn
  refine integrable_congr (ae_of_all _ (fun r => ?_))
  simp [NNReal.smul_def, Real.coe_toNNReal _ (Real.exp_pos _).le]

lemma expneg_int : IntegrableOn (fun r : ℝ => Real.exp (-r)) (Ioi 0) := by
  have := exp_neg_integrableOn_Ioi 0 (b := 1) one_pos
  simpa using this

lemma nu_univ : nu univ = 1 := by
  unfold nu
  rw [withDensity_apply _ MeasurableSet.univ, Measure.restrict_univ]
  have h := ofReal_integral_eq_lintegral_ofReal expneg_int
    (ae_of_all _ (fun r => (Real.exp_pos (-r)).le))
  rw [integral_exp_neg_Ioi_zero] at h
  simp only [ENNReal.ofReal_one] at h
  rw [h]; rfl

instance : IsProbabilityMeasure nu := ⟨nu_univ⟩

lemma nu_Iic : nu (Iic 0) = 0 := by
  unfold nu
  rw [withDensity_apply _ measurableSet_Iic, Measure.restrict_restrict measurableSet_Iic]
  have : Iic (0:ℝ) ∩ Ioi 0 = ∅ := by ext r; simp
  rw [this]; simp

lemma nu_real_Ioi (u : ℝ) (hu : 0 ≤ u) : nu.real (Ioi u) = Real.exp (-u) := by
  have h := setInt_nu u hu (fun _ => 1)
  rw [setIntegral_const] at h
  simp only [smul_eq_mul, mul_one] at h
  rw [h, integral_exp_neg_Ioi]

lemma lim_aux (α p q : ℝ) (hα : 0 < α) :
    Tendsto (fun r => (p * r + q) * Real.exp (-(α * r))) atTop (𝓝 0) := by
  have hlin : Tendsto (fun r : ℝ => α * r) atTop atTop := tendsto_id.const_mul_atTop hα
  have h1 := (Real.tendsto_pow_mul_exp_neg_atTop_nhds_zero 1).comp hlin
  have h2 := Real.tendsto_exp_neg_atTop_nhds_zero.comp hlin
  have h3 := (h1.const_mul (p / α)).add (h2.const_mul q)
  simp only [mul_zero, add_zero] at h3
  refine h3.congr (fun r => ?_)
  simp only [Function.comp, pow_one]
  field_simp

lemma exp_split (c r1 r : ℝ) (hc : 1 < c) :
    Real.exp ((r - r1) / c - r) = Real.exp (-r1 / c) * Real.exp (-(((c - 1) / c) * r)) := by
  rw [← Real.exp_add]; congr 1; field_simp; ring

lemma I1 (c r1 u : ℝ) (hc : 1 < c) :
    IntegrableOn (fun r => Real.exp (-r) * Real.exp ((r - r1) / c)) (Ioi u) ∧
    ∫ r in Ioi u, Real.exp (-r) * Real.exp ((r - r1) / c)
      = c / (c - 1) * Real.exp ((u - r1) / c - u) := by
  have hc0 : (0:ℝ) < c := by linarith
  have hc1 : (0:ℝ) < c - 1 := by linarith
  set g : ℝ → ℝ := fun r => -(c / (c - 1)) * Real.exp ((r - r1) / c - r) with hg
  have hd : ∀ r, HasDerivAt g (Real.exp (-r) * Real.exp ((r - r1) / c)) r := by
    intro r
    have h1 : HasDerivAt (fun r : ℝ => (r - r1) / c - r) (1 / c - 1) r := by
      have := (((hasDerivAt_id' r).sub_const r1).div_const c).sub (hasDerivAt_id' r)
      exact this.congr_deriv (by ring)
    have h2 := (h1.exp).const_mul (-(c / (c - 1)))
    refine h2.congr_deriv ?_
    rw [← Real.exp_add]
    have e : -r + (r - r1) / c = (r - r1) / c - r := by ring
    rw [e]
    field_simp
    ring
  have hlim : Tendsto g atTop (𝓝 0) := by
    have := (lim_aux ((c - 1) / c) 0 1 (by positivity)).const_mul (-(c / (c - 1)) * Real.exp (-r1 / c))
    simp only [mul_zero] at this
    refine this.congr (fun r => ?_)
    simp only [hg, exp_split c r1 r hc]
    ring
  refine ⟨integrableOn_Ioi_deriv_of_nonneg' (a := u) (fun r _ => hd r)
    (fun r _ => by positivity) hlim, ?_⟩
  have := integral_Ioi_of_hasDerivAt_of_nonneg' (a := u) (fun r _ => hd r)
    (fun r _ => by positivity) hlim
  rw [this, hg]; ring

lemma I2 (c r1 u : ℝ) (hc : 1 < c) (hu : r1 ≤ u) :
    IntegrableOn (fun r => Real.exp (-r) * (Real.exp ((r - r1) / c) * ((r - r1) / c))) (Ioi u) ∧
    ∫ r in Ioi u, Real.exp (-r) * (Real.exp ((r - r1) / c) * ((r - r1) / c))
      = Real.exp ((u - r1) / c - u) * ((u - r1) / (c - 1) + c / (c - 1) ^ 2) := by
  have hc0 : (0:ℝ) < c := by linarith
  have hc1 : (0:ℝ) < c - 1 := by linarith
  set g : ℝ → ℝ := fun r => -(Real.exp ((r - r1) / c - r) * ((r - r1) / (c - 1) + c / (c - 1) ^ 2))
    with hg
  have hd : ∀ r, HasDerivAt g (Real.exp (-r) * (Real.exp ((r - r1) / c) * ((r - r1) / c))) r := by
    intro r
    have h1 : HasDerivAt (fun r : ℝ => (r - r1) / c - r) (1 / c - 1) r := by
      have := (((hasDerivAt_id' r).sub_const r1).div_const c).sub (hasDerivAt_id' r)
      exact this.congr_deriv (by ring)
    have h3 : HasDerivAt (fun r : ℝ => (r - r1) / (c - 1) + c / (c - 1) ^ 2) (1 / (c - 1)) r := by
      have := (((hasDerivAt_id' r).sub_const r1).div_const (c - 1)).add_const (c / (c - 1) ^ 2)
      exact this.congr_deriv (by ring)
    have h2 := ((h1.exp).mul h3).neg
    refine h2.congr_deriv ?_
    have e2 : Real.exp (-r) * (Real.exp ((r - r1) / c) * ((r - r1) / c))
        = Real.exp ((r - r1) / c - r) * ((r - r1) / c) := by
      rw [← mul_assoc, ← Real.exp_add]; congr 2; ring
    rw [e2]
    field_simp
    ring
  have hlim : Tendsto g atTop (𝓝 0) := by
    have := (lim_aux ((c - 1) / c) (1 / (c - 1)) (-r1 / (c - 1) + c / (c - 1) ^ 2)
      (by positivity)).const_mul (-Real.exp (-r1 / c))
    simp only [mul_zero] at this
    refine this.congr (fun r => ?_)
    simp only [hg, exp_split c r1 r hc]
    ring
  have hnn : ∀ r ∈ Ioi u, 0 ≤ Real.exp (-r) * (Real.exp ((r - r1) / c) * ((r - r1) / c)) := by
    intro r hr
    have : 0 ≤ r - r1 := by linarith [mem_Ioi.1 hr]
    positivity
  refine ⟨integrableOn_Ioi_deriv_of_nonneg' (a := u) (fun r _ => hd r) hnn hlim, ?_⟩
  have := integral_Ioi_of_hasDerivAt_of_nonneg' (a := u) (fun r _ => hd r) hnn hlim
  rw [this, hg]; ring

noncomputable def phi (c r1 : ℝ) (r : ℝ) : ℝ :=
  if r ≤ r1 then 1 + Real.exp (r - r1) / (c - 1) else c / (c - 1) * Real.exp ((r - r1) / c)

noncomputable def psi (c r1 : ℝ) (r : ℝ) : ℝ :=
  if r ≤ r1 then 1 else Real.exp ((r - r1) / c)

noncomputable def Gp (y : ℝ) : ℝ := y * max (Real.log y) 0

lemma phi_cont (c r1 : ℝ) (hc : 1 < c) : Continuous (phi c r1) := by
  have hc1 : c - 1 ≠ 0 := by linarith
  unfold phi
  refine Continuous.if_le (by fun_prop) (by fun_prop) continuous_id continuous_const ?_
  intro r hr
  have hr' : r = r1 := hr
  subst hr'
  simp only [sub_self, Real.exp_zero, zero_div]
  field_simp; ring

lemma psi_cont (c r1 : ℝ) : Continuous (psi c r1) := by
  unfold psi
  refine Continuous.if_le (by fun_prop) (by fun_prop) continuous_id continuous_const ?_
  intro r hr
  have hr' : r = r1 := hr
  subst hr'
  simp

lemma phi_r1 (c r1 : ℝ) (hc : 1 < c) : phi c r1 r1 = c / (c - 1) := by
  have hc1 : c - 1 ≠ 0 := by linarith
  simp only [phi, le_refl, if_true, sub_self, Real.exp_zero]
  field_simp; ring

lemma phi_mono (c r1 : ℝ) (hc : 1 < c) : Monotone (phi c r1) := by
  have hc1 : 0 < c - 1 := by linarith
  have hc0 : 0 < c := by linarith
  have hA : ∀ r r', r ≤ r' → r' ≤ r1 → phi c r1 r ≤ phi c r1 r' := by
    intro r r' h h'
    simp only [phi, if_pos (h.trans h'), if_pos h']
    gcongr
  have hB : ∀ r r', r ≤ r' → r1 ≤ r → phi c r1 r ≤ phi c r1 r' := by
    intro r r' h h'
    rcases eq_or_lt_of_le h' with h0 | h''
    · rw [← h0] at h ⊢
      rw [phi_r1 c r1 hc]
      rcases eq_or_lt_of_le h with h5 | h3
      · rw [← h5, phi_r1 c r1 hc]
      · simp only [phi, if_neg (not_le.2 h3)]
        have : 1 ≤ Real.exp ((r' - r1) / c) := Real.one_le_exp (by apply div_nonneg <;> linarith)
        have h4 : 0 ≤ c / (c - 1) := by positivity
        nlinarith
    · simp only [phi, if_neg (not_le.2 h''), if_neg (not_le.2 (h''.trans_le h))]
      gcongr
  intro r r' h
  rcases le_total r' r1 with h1 | h1
  · exact hA r r' h h1
  · rcases le_total r r1 with h2 | h2
    · calc phi c r1 r ≤ phi c r1 r1 := hA r r1 h2 le_rfl
        _ ≤ phi c r1 r' := hB r1 r' h1 le_rfl
    · exact hB r r' h h2

lemma psi_nonneg (c r1 r : ℝ) : 0 ≤ psi c r1 r := by
  unfold psi; split_ifs <;> positivity

lemma psi_le_phi (c r1 r : ℝ) (hc : 1 < c) : psi c r1 r ≤ phi c r1 r := by
  have hc1 : 0 < c - 1 := by linarith
  unfold psi phi
  split_ifs
  · have : 0 ≤ Real.exp (r - r1) / (c - 1) := by positivity
    linarith
  · have h1 : 1 ≤ c / (c - 1) := by rw [le_div_iff₀ hc1]; linarith
    have h2 : 0 ≤ Real.exp ((r - r1) / c) := by positivity
    nlinarith

lemma psi_gt (c r1 r : ℝ) (h : r1 < r) : psi c r1 r = Real.exp ((r - r1) / c) := by
  simp [psi, not_le.2 h]

lemma phi_gt (c r1 r : ℝ) (h : r1 < r) : phi c r1 r = c / (c - 1) * Real.exp ((r - r1) / c) := by
  simp [phi, not_le.2 h]

lemma Gp_psi_gt (c r1 r : ℝ) (hc : 1 < c) (h : r1 < r) :
    Gp (psi c r1 r) = Real.exp ((r - r1) / c) * ((r - r1) / c) := by
  rw [psi_gt c r1 r h, Gp, Real.log_exp]
  have : 0 ≤ (r - r1) / c := div_nonneg (by linarith) (by linarith)
  rw [max_eq_left this]

lemma Gp_psi_le (c r1 r : ℝ) (h : r ≤ r1) : Gp (psi c r1 r) = 0 := by
  simp [psi, h, Gp]

lemma P1psi (c r1 u : ℝ) (h : u ≤ r1) :
    ∫ r in Ioc u r1, Real.exp (-r) * psi c r1 r = Real.exp (-u) - Real.exp (-r1) := by
  rw [setIntegral_congr_fun measurableSet_Ioc (g := fun r => Real.exp (-r))
    (fun r hr => by simp [psi, hr.2])]
  rw [← intervalIntegral.integral_of_le h]
  have := intervalIntegral.integral_eq_sub_of_hasDerivAt (f := fun r => -Real.exp (-r))
    (f' := fun r => Real.exp (-r)) (a := u) (b := r1)
    (fun r _ => by
      have h := ((hasDerivAt_neg r).exp).neg
      exact h.congr_deriv (by ring))
    (by apply Continuous.intervalIntegrable; fun_prop)
  rw [this]; ring

lemma P1phi (c r1 u : ℝ) (hc : 1 < c) (h : u ≤ r1) :
    ∫ r in Ioc u r1, Real.exp (-r) * phi c r1 r
      = Real.exp (-u) - Real.exp (-r1) + (r1 - u) * (Real.exp (-r1) / (c - 1)) := by
  rw [setIntegral_congr_fun measurableSet_Ioc
    (g := fun r => Real.exp (-r) + Real.exp (-r1) / (c - 1))
    (fun r hr => by
      simp only [phi, if_pos hr.2]
      rw [mul_add, mul_one, ← mul_div_assoc, ← Real.exp_add]
      congr 3; ring)]
  rw [← intervalIntegral.integral_of_le h]
  have := intervalIntegral.integral_eq_sub_of_hasDerivAt
    (f := fun r => -Real.exp (-r) + r * (Real.exp (-r1) / (c - 1)))
    (f' := fun r => Real.exp (-r) + Real.exp (-r1) / (c - 1)) (a := u) (b := r1)
    (fun r _ => by
      have := (((hasDerivAt_neg r).exp).neg).add ((hasDerivAt_id' r).mul_const (Real.exp (-r1) / (c - 1)))
      exact this.congr_deriv (by ring))
    (by apply Continuous.intervalIntegrable; fun_prop)
  rw [this]; ring

lemma split_Ioi (f : ℝ → ℝ) (u r1 : ℝ) (h : u ≤ r1) (hf1 : IntegrableOn f (Ioc u r1))
    (hf2 : IntegrableOn f (Ioi r1)) :
    ∫ r in Ioi u, f r = (∫ r in Ioc u r1, f r) + ∫ r in Ioi r1, f r := by
  rw [← Ioc_union_Ioi_eq_Ioi h, setIntegral_union Ioc_disjoint_Ioi_same measurableSet_Ioi hf1 hf2]

lemma phi_ge (c r1 r : ℝ) (hc : 1 < c) (h : r1 ≤ r) :
    phi c r1 r = c / (c - 1) * Real.exp ((r - r1) / c) := by
  rcases eq_or_lt_of_le h with h0 | h1
  · rw [← h0, phi_r1 c r1 hc]; simp
  · exact phi_gt c r1 r h1

lemma Q1 (c r1 v : ℝ) (hc : 1 < c) (hv : r1 ≤ v) :
    IntegrableOn (fun r => Real.exp (-r) * psi c r1 r) (Ioi v) ∧
    ∫ r in Ioi v, Real.exp (-r) * psi c r1 r = c / (c - 1) * Real.exp ((v - r1) / c - v) := by
  have he : EqOn (fun r => Real.exp (-r) * Real.exp ((r - r1) / c))
      (fun r => Real.exp (-r) * psi c r1 r) (Ioi v) := by
    intro r hr
    simp only [psi_gt c r1 r (hv.trans_lt hr)]
  obtain ⟨h1, h2⟩ := I1 c r1 v hc
  exact ⟨h1.congr_fun he measurableSet_Ioi, by rw [← setIntegral_congr_fun measurableSet_Ioi he, h2]⟩

lemma Q2 (c r1 v : ℝ) (hc : 1 < c) (hv : r1 ≤ v) :
    IntegrableOn (fun r => Real.exp (-r) * phi c r1 r) (Ioi v) ∧
    ∫ r in Ioi v, Real.exp (-r) * phi c r1 r
      = (c / (c - 1)) ^ 2 * Real.exp ((v - r1) / c - v) := by
  have he : EqOn (fun r => c / (c - 1) * (Real.exp (-r) * Real.exp ((r - r1) / c)))
      (fun r => Real.exp (-r) * phi c r1 r) (Ioi v) := by
    intro r hr
    simp only [phi_gt c r1 r (hv.trans_lt hr)]
    ring
  obtain ⟨h1, h2⟩ := I1 c r1 v hc
  refine ⟨IntegrableOn.congr_fun (h1.const_mul (c / (c - 1))) he measurableSet_Ioi, ?_⟩
  rw [← setIntegral_congr_fun measurableSet_Ioi he, integral_const_mul, h2]; ring

lemma Q3 (c r1 v : ℝ) (hc : 1 < c) (hv : r1 ≤ v) :
    IntegrableOn (fun r => Real.exp (-r) * Gp (psi c r1 r)) (Ioi v) ∧
    ∫ r in Ioi v, Real.exp (-r) * Gp (psi c r1 r)
      = Real.exp ((v - r1) / c - v) * ((v - r1) / (c - 1) + c / (c - 1) ^ 2) := by
  have he : EqOn (fun r => Real.exp (-r) * (Real.exp ((r - r1) / c) * ((r - r1) / c)))
      (fun r => Real.exp (-r) * Gp (psi c r1 r)) (Ioi v) := by
    intro r hr
    simp only [Gp_psi_gt c r1 r hc (hv.trans_lt hr)]
  obtain ⟨h1, h2⟩ := I2 c r1 v hc hv
  exact ⟨h1.congr_fun he measurableSet_Ioi, by rw [← setIntegral_congr_fun measurableSet_Ioi he, h2]⟩

lemma hmart_lem (c r1 : ℝ) (hc : 1 < c) (u : ℝ) (hu : 0 ≤ u) :
    ∫ r in Ioi u, psi c r1 r ∂nu = phi c r1 u * nu.real (Ioi u) := by
  have hc1 : (c - 1) ≠ 0 := by linarith
  rw [setInt_nu u hu, nu_real_Ioi u hu]
  rcases le_total r1 u with h | h
  · rw [(Q1 c r1 u hc h).2, phi_ge c r1 u hc h, mul_assoc, ← Real.exp_add]
    congr 2
  · have hcont : Continuous (fun r => Real.exp (-r) * psi c r1 r) := by
      have := psi_cont c r1; fun_prop
    rw [split_Ioi _ u r1 h ((hcont.integrableOn_Icc).mono_set Ioc_subset_Icc_self) (Q1 c r1 r1 hc le_rfl).1,
      P1psi c r1 u h, (Q1 c r1 r1 hc le_rfl).2]
    rcases eq_or_lt_of_le h with h0 | h0
    · rw [h0, phi_r1 c r1 hc]; simp
      try (field_simp; ring)
    · simp only [phi, if_pos h]
      have : Real.exp (u - r1) * Real.exp (-u) = Real.exp (-r1) := by rw [← Real.exp_add]; congr 1; ring
      simp only [sub_self, zero_div, zero_sub]
      field_simp
      rw [mul_add, mul_comm (Real.exp (-u)) (Real.exp (u - r1)), this]
      ring

end SPL

open SPL PeskirShiryaev.SharpInequalities in
lemma SPL.final (x c r1 : ℝ) (hx : 0 ≤ x) (hc : 1 < c) (h0 : x ≤ phi c r1 0)
    (hφi : IntegrableOn (fun r => Real.exp (-r) * phi c r1 r) (Ioi 0))
    (hGi : IntegrableOn (fun r => Real.exp (-r) * Gp (psi c r1 r)) (Ioi 0))
    (hval : ∫ r in Ioi 0, Real.exp (-r) * phi c r1 r
      = boundConstant LogCost.plus x c + c * ∫ r in Ioi 0, Real.exp (-r) * Gp (psi c r1 r)) :
    SharpAt LogCost.plus x c := by
  obtain ⟨Q, 𝒢, Z, L, hQ, hZ, hL, hT, hcost, hmax⟩ := jump_example x hx nu nu_Iic (phi c r1) (psi c r1)
    (phi_cont c r1 hc) (phi_mono c r1 hc) h0 (psi_cont c r1).measurable (psi_nonneg c r1)
    (fun r _ => psi_le_phi c r1 r hc) ((integrable_nu _).2 hφi) (hmart_lem c r1 hc)
  have hlc : ∀ y, logarithmicCost LogCost.plus y = Gp y := fun y => rfl
  have hGnn : ∀ y, 0 ≤ y → 0 ≤ Gp y := fun y hy => mul_nonneg hy (le_max_right _ _)
  have he : (0:ℝ) < 1 / Real.exp 1 := by positivity
  have hce : costExpectation nu LogCost.plus (psi c r1)
      = ((∫ r in Ioi 0, Real.exp (-r) * Gp (psi c r1 r) : ℝ) : EReal) := by
    unfold costExpectation
    simp only [hlc]
    have hF : Integrable (fun r => Gp (psi c r1 r) + 1 / Real.exp 1) nu :=
      ((integrable_nu _).2 hGi).add (integrable_const _)
    rw [← ofReal_integral_eq_lintegral_ofReal hF
      (ae_of_all _ (fun r => by have := hGnn _ (psi_nonneg c r1 r); simp only [Pi.zero_apply]; linarith)),
      integral_add ((integrable_nu _).2 hGi) (integrable_const _), integral_const, int_nu]
    simp only [probReal_univ, one_smul]
    have hB : 0 ≤ ∫ r in Ioi 0, Real.exp (-r) * Gp (psi c r1 r) :=
      setIntegral_nonneg measurableSet_Ioi (fun r _ => mul_nonneg (Real.exp_pos _).le
        (hGnn _ (psi_nonneg c r1 r)))
    rw [EReal.coe_ennreal_ofReal, max_eq_left (by linarith), ← EReal.coe_sub]
    congr 1; ring
  refine ⟨Q, 𝒢, Z, L, hQ, hZ, hL, hT, ?_, ?_⟩
  · rw [hcost, hce]; exact EReal.coe_lt_top _
  · rw [hmax, hcost, hce, int_nu, hval, EReal.coe_add, EReal.coe_mul]

namespace SPL
open PeskirShiryaev.SharpInequalities

lemma uStar_gt (c : ℝ) (hc : 1 < c) : 1 < uStar c := by
  have : 0 < c - 1 := by linarith
  unfold uStar; have : 0 < 1 / (Real.exp c * (c - 1)) := by positivity
  linarith

lemma uStar_le (c : ℝ) (hc : 1 < c) : uStar c ≤ c / (c - 1) := by
  have hc1 : 0 < c - 1 := by linarith
  unfold uStar
  have h1 : 1 / (Real.exp c * (c - 1)) ≤ 1 / (c - 1) := by
    apply one_div_le_one_div_of_le hc1
    have : 1 ≤ Real.exp c := Real.one_le_exp (by linarith)
    nlinarith
  have h2 : c / (c - 1) = 1 + 1 / (c - 1) := by field_simp; ring
  linarith

lemma low (x c : ℝ) (hx : 0 ≤ x) (hc : 1 < c) (hxs : x ≤ c / (c - 1)) :
    SharpAt LogCost.plus x c := by
  have hc1 : 0 < c - 1 := by linarith
  set a := max x (uStar c) with ha
  have ha1 : 1 < a := lt_of_lt_of_le (uStar_gt c hc) (le_max_right _ _)
  have has : a ≤ c / (c - 1) := max_le hxs (uStar_le c hc)
  set e := (a - 1) * (c - 1) with he
  have he0 : 0 < e := by positivity
  have he1 : e ≤ 1 := by
    have : a - 1 ≤ 1 / (c - 1) := by
      have h2 : c / (c - 1) = 1 + 1 / (c - 1) := by field_simp; ring
      linarith
    calc e ≤ 1 / (c - 1) * (c - 1) := by rw [he]; gcongr
      _ = 1 := by field_simp
  set r1 := -Real.log e with hr1d
  have hr1 : 0 ≤ r1 := by rw [hr1d]; linarith [Real.log_nonpos he0.le he1]
  have hexp : Real.exp (-r1) = e := by rw [hr1d, neg_neg, Real.exp_log he0]
  have hphi0 : phi c r1 0 = a := by
    simp only [phi, if_pos hr1]; rw [zero_sub, hexp, he]; field_simp; ring
  have hcont : Continuous (fun r => Real.exp (-r) * phi c r1 r) := by
    have := phi_cont c r1 hc; fun_prop
  have i1 : IntegrableOn (fun r => Real.exp (-r) * phi c r1 r) (Ioc 0 r1) :=
    (hcont.integrableOn_Icc).mono_set Ioc_subset_Icc_self
  have hz : EqOn (fun _ => (0:ℝ)) (fun r => Real.exp (-r) * Gp (psi c r1 r)) (Ioc 0 r1) := by
    intro r hr; simp [Gp_psi_le c r1 r hr.2]
  have i2 : IntegrableOn (fun r => Real.exp (-r) * Gp (psi c r1 r)) (Ioc 0 r1) :=
    (integrableOn_zero).congr_fun hz measurableSet_Ioc
  have z2 : ∫ r in Ioc 0 r1, Real.exp (-r) * Gp (psi c r1 r) = 0 := by
    rw [← setIntegral_congr_fun measurableSet_Ioc hz]; simp
  refine final x c r1 hx hc (by rw [hphi0]; exact le_max_left _ _) ?_ ?_ ?_
  · rw [← Ioc_union_Ioi_eq_Ioi hr1]; exact i1.union (Q2 c r1 r1 hc le_rfl).1
  · rw [← Ioc_union_Ioi_eq_Ioi hr1]; exact i2.union (Q3 c r1 r1 hc le_rfl).1
  · rw [split_Ioi _ 0 r1 hr1 i1 (Q2 c r1 r1 hc le_rfl).1, P1phi c r1 0 hc hr1,
      (Q2 c r1 r1 hc le_rfl).2, split_Ioi _ 0 r1 hr1 i2 (Q3 c r1 r1 hc le_rfl).1, z2,
      (Q3 c r1 r1 hc le_rfl).2]
    have hs : (r1 - r1) / c - r1 = -r1 := by ring
    rw [hs, hexp]
    simp only [neg_zero, Real.exp_zero, sub_self, zero_div, sub_zero, zero_add]
    unfold boundConstant
    simp only
    by_cases hxu : x ≤ uStar c
    · rw [if_pos hxu]
      have haeq : a = uStar c := max_eq_right hxu
      have hee : e = 1 / Real.exp c := by
        rw [he, haeq]; unfold uStar; field_simp; ring
      have hr1eq : r1 = c := by rw [hr1d, hee, one_div, Real.log_inv, Real.log_exp, neg_neg]
      rw [hr1eq, hee]; unfold uStar
      have : 0 < Real.exp c := Real.exp_pos c
      field_simp; ring
    · rw [if_neg hxu, if_pos (show x ≤ sStar c from hxs)]
      have haeq : a = x := max_eq_left (le_of_lt (not_le.1 hxu))
      have hx1 : 1 < x := by rw [← haeq]; exact ha1
      have hr1eq : r1 = -(Real.log (x - 1) + Real.log (c - 1)) := by
        rw [hr1d, he, haeq, Real.log_mul (by linarith) (by linarith)]
      rw [hr1eq, he, haeq]
      field_simp; ring

lemma high (x c : ℝ) (hx : 0 ≤ x) (hc : 1 < c) (hxs : c / (c - 1) < x) :
    SharpAt LogCost.plus x c := by
  have hc1 : 0 < c - 1 := by linarith
  have hc0 : 0 < c := by linarith
  have hxp : 0 < x := lt_of_le_of_lt (by positivity) hxs
  set q := c / (x * (c - 1)) with hq
  have hq0 : 0 < q := by positivity
  have hq1 : q < 1 := by
    rw [hq, div_lt_one (by positivity)]
    rw [div_lt_iff₀ hc1] at hxs; linarith
  set r1 := c * Real.log q with hr1d
  have hr1 : r1 < 0 := mul_neg_of_pos_of_neg hc0 (Real.log_neg hq0 hq1)
  have hE : Real.exp ((0 - r1) / c - 0) = x * (c - 1) / c := by
    have : (0 - r1) / c - 0 = -Real.log q := by rw [hr1d]; field_simp; ring
    rw [this, Real.exp_neg, Real.exp_log hq0, hq]; field_simp
  have hphi0 : phi c r1 0 = x := by
    rw [phi_gt c r1 0 hr1]
    have h2 := hE; simp only [sub_zero] at h2; rw [h2]; field_simp
  refine final x c r1 hx hc (by rw [hphi0]) (Q2 c r1 0 hc hr1.le).1 (Q3 c r1 0 hc hr1.le).1 ?_
  rw [(Q2 c r1 0 hc hr1.le).2, (Q3 c r1 0 hc hr1.le).2, hE]
  unfold boundConstant
  simp only
  have hus : ¬ x ≤ uStar c := not_le.2 (lt_of_le_of_lt (uStar_le c hc) hxs)
  rw [if_neg hus, if_neg (show ¬ x ≤ sStar c from not_le.2 hxs), hr1d, ← hq]
  field_simp; ring

end SPL

open SPL PeskirShiryaev.SharpInequalities in
theorem solution (x c : ℝ) (hx : 0 ≤ x) (hc : 1 < c) : SharpAt LogCost.plus x c := by
  rcases le_or_gt x (c / (c - 1)) with h | h
  · exact low x c hx hc h
  · exact high x c hx hc h
