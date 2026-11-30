-- Prove2me | Definitions.hex_d3.hex_07.Def_Avram2004_EXL_U05B
-- name    : Avram2004_EXL_U05B
-- status  : Definition
-- author  : @Shuze Chen
-- created : 2026-11-28T18:17:53.066001+00:00
-- url     : https://prove2.me/theorems/d3071bd7-5fc1-401f-ae27-5ed983f23d21
-- title:
--   Spectrally negative Lévy library, unit 05B
-- statement:
--   Unit 05B of the supporting library for the exit-problem results of Avram, Kyprianou and Pistorius (2004) on spectrally negative Lévy processes $X$. Together the units establish: the strong Markov property of $X$ at stopping times; the Wiener–Hopf factorisation, i.e. the joint law of the running supremum $S_{e_q}$ and the reflected value $S_{e_q}-X_{e_q}$ at an independent exponential time $e_q$; the Laplace exponent $\psi$ and its right inverse $\Phi(q)$; the existence and uniqueness of the $q$-scale function $W^{(q)}$ characterised by $\int_0^\infty e^{-\beta x}W^{(q)}(x)\,dx = 1/(\psi(\beta)-q)$ for $\beta>\Phi(q)$; and first-passage and reflected-exit times as stopping times.
--
--   This unit contains only definitions and auxiliary lemmas used by later results; it states no theorem of the paper by itself.
-- source:
--   Avram, Kyprianou, Pistorius (2004), Ann. Appl. Probab. 14(1), 215-238; https://arxiv.org/abs/math/0402034

import Definitions.hex_53.hex_ec.Def_Avram2004_EXL_U05Y
set_option autoImplicit false
open MeasureTheory ProbabilityTheory
open scoped NNReal ENNReal
open Filter Topology

set_option autoImplicit false

open MeasureTheory Filter Topology Set

namespace Avram2004.Markov92562e40

noncomputable def Zf (W : ℝ → ℝ) (p x : ℝ) : ℝ := 1 + p * ∫ z in Set.Iic x, W z

section R3c

variable {W : ℝ → ℝ}

lemma W_integrableOn_Iic (hW0 : ∀ x ≤ 0, W x = 0) (hWi : ∀ b, IntegrableOn W (Ioc 0 b))
    (b : ℝ) : IntegrableOn W (Iic b) := by
  have h0 : IntegrableOn W (Iic 0) :=
    (integrableOn_zero : IntegrableOn (fun _ : ℝ => (0 : ℝ)) (Iic 0)).congr_fun
      (fun x hx => (hW0 x hx).symm) measurableSet_Iic
  refine (h0.union (hWi (max b 0))).mono_set ?_
  intro x hx
  by_cases h : x ≤ 0
  · exact Or.inl h
  · exact Or.inr ⟨lt_of_not_ge h, le_trans hx (le_max_left _ _)⟩

lemma W_intervalIntegrable (hW0 : ∀ x ≤ 0, W x = 0) (hWi : ∀ b, IntegrableOn W (Ioc 0 b))
    (a b : ℝ) : IntervalIntegrable W volume a b :=
  ⟨(W_integrableOn_Iic hW0 hWi b).mono_set Ioc_subset_Iic_self,
    (W_integrableOn_Iic hW0 hWi a).mono_set Ioc_subset_Iic_self⟩

lemma setIntegral_Iic_W (hW0 : ∀ x ≤ 0, W x = 0) (x : ℝ) :
    ∫ z in Set.Iic x, W z = ∫ z in (0:ℝ)..(max x 0), W z := by
  rcases le_total x 0 with hx | hx
  · rw [max_eq_right hx, intervalIntegral.integral_same]
    exact setIntegral_eq_zero_of_forall_eq_zero (fun z hz => hW0 z (le_trans hz hx))
  · rw [max_eq_left hx, intervalIntegral.integral_of_le hx]
    refine setIntegral_eq_of_subset_of_forall_sdiff_eq_zero measurableSet_Iic
      Ioc_subset_Iic_self ?_
    intro z hz
    have : ¬ (0 < z) := fun h => hz.2 ⟨h, hz.1⟩
    exact hW0 z (le_of_not_gt this)

lemma Zf_le_zero (hW0 : ∀ x ≤ 0, W x = 0) (p : ℝ) {x : ℝ} (hx : x ≤ 0) : Zf W p x = 1 := by
  unfold Zf
  rw [setIntegral_Iic_W hW0, max_eq_right hx, intervalIntegral.integral_same]
  ring

lemma Zf_pos_eq (hW0 : ∀ x ≤ 0, W x = 0) (p : ℝ) {x : ℝ} (hx : 0 ≤ x) :
    Zf W p x = 1 + p * ∫ z in (0:ℝ)..x, W z := by
  unfold Zf
  rw [setIntegral_Iic_W hW0, max_eq_left hx]

lemma continuous_Zf (hW0 : ∀ x ≤ 0, W x = 0) (hWi : ∀ b, IntegrableOn W (Ioc 0 b)) (p : ℝ) :
    Continuous (Zf W p) := by
  have h : Zf W p = fun x => 1 + p * ∫ z in (0:ℝ)..(max x 0), W z := by
    funext x; unfold Zf; rw [setIntegral_Iic_W hW0]
  rw [h]
  exact continuous_const.add (continuous_const.mul
    ((intervalIntegral.continuous_primitive (W_intervalIntegrable hW0 hWi) 0).comp
      (continuous_id.max continuous_const)))

lemma hasDerivAt_Zf (hW0 : ∀ x ≤ 0, W x = 0) (hWc : ContinuousOn W (Ioi 0))
    (hWi : ∀ b, IntegrableOn W (Ioc 0 b)) (p : ℝ) {u : ℝ} (hu : u ≠ 0) :
    HasDerivAt (Zf W p) (p * W u) u := by
  rcases lt_or_gt_of_ne hu with hneg | hpos
  · have hev : (fun _ : ℝ => (1 : ℝ)) =ᶠ[𝓝 u] Zf W p := by
      filter_upwards [Iio_mem_nhds hneg] with x hx
      exact (Zf_le_zero hW0 p (le_of_lt hx)).symm
    rw [hW0 u hneg.le, mul_zero]
    exact (hasDerivAt_const u (1 : ℝ)).congr_of_eventuallyEq hev.symm
  · have hI : HasDerivAt (fun x => ∫ z in (0:ℝ)..x, W z) (W u) u :=
      intervalIntegral.integral_hasDerivAt_right (W_intervalIntegrable hW0 hWi 0 u)
        (hWc.stronglyMeasurableAtFilter isOpen_Ioi u hpos)
        (hWc.continuousAt (Ioi_mem_nhds hpos))
    have h2 : HasDerivAt (fun x => 1 + p * ∫ z in (0:ℝ)..x, W z) (p * W u) u :=
      (hI.const_mul p).const_add 1
    refine h2.congr_of_eventuallyEq ?_
    filter_upwards [Ioi_mem_nhds hpos] with x hx
    exact Zf_pos_eq hW0 p (le_of_lt hx)

lemma exp_G_identity (hW0 : ∀ x ≤ 0, W x = 0) (hWc : ContinuousOn W (Ioi 0))
    (hWi : ∀ b, IntegrableOn W (Ioc 0 b)) (p : ℝ) {κ : ℝ} (hκ : κ ≠ 0) {G : ℝ → ℝ}
    (hG : ∀ u, u ≠ 0 → G u = Zf W p u - p / κ * W u) (c y : ℝ) (hy : 0 ≤ y) :
    ∫ a in (0:ℝ)..y, κ * Real.exp (-(κ * a)) * G (c + a) =
      Zf W p c - Real.exp (-(κ * y)) * Zf W p (c + y) := by
  set φ : ℝ → ℝ := fun a => Real.exp (-(κ * a)) * Zf W p (c + a) with hφ
  set φ' : ℝ → ℝ := fun a => -κ * Real.exp (-(κ * a)) * Zf W p (c + a)
      + Real.exp (-(κ * a)) * (p * W (c + a)) with hφ'
  have hZc := continuous_Zf hW0 hWi p
  have hexp : ∀ a, HasDerivAt (fun a : ℝ => Real.exp (-(κ * a))) (-κ * Real.exp (-(κ * a))) a := by
    intro a
    have h1 : HasDerivAt (fun a : ℝ => -(κ * a)) (-κ) a := by
      have := ((hasDerivAt_id a).const_mul κ).neg
      simp only [id, mul_one] at this
      exact this
    have := h1.exp
    rw [mul_comm] at this
    exact this
  have hFTC : ∫ a in (0:ℝ)..y, φ' a = φ y - φ 0 := by
    refine integral_eq_of_hasDerivAt_off_countable_of_le φ φ' hy (Set.countable_singleton (-c))
      ?_ ?_ ?_
    · exact (((Real.continuous_exp.comp (continuous_const.mul continuous_id).neg)).mul
        (hZc.comp (continuous_const.add continuous_id))).continuousOn
    · intro a ha
      have hne : c + a ≠ 0 := by
        intro h; exact ha.2 (by simp; linarith)
      have hZ := (hasDerivAt_Zf hW0 hWc hWi p hne).comp_const_add c a
      exact (hexp a).mul hZ
    · have hc1 : Continuous (fun a : ℝ => -κ * Real.exp (-(κ * a)) * Zf W p (c + a)) :=
        (continuous_const.mul (Real.continuous_exp.comp (continuous_const.mul continuous_id).neg)).mul
          (hZc.comp (continuous_const.add continuous_id))
      have hWs : IntervalIntegrable (fun a => W (c + a)) volume 0 y := by
        have := (W_intervalIntegrable hW0 hWi c (c + y)).comp_add_left c
        simpa using this
      have hW2 : IntervalIntegrable (fun a => Real.exp (-(κ * a)) * (p * W (c + a))) volume 0 y :=
        (hWs.const_mul p).continuousOn_mul
          (Real.continuous_exp.comp (continuous_const.mul continuous_id).neg).continuousOn
      exact (hc1.intervalIntegrable 0 y).add hW2
  have hae : ∀ᵐ a ∂(volume : Measure ℝ), a ∈ Set.uIoc (0:ℝ) y →
      κ * Real.exp (-(κ * a)) * G (c + a) = -φ' a := by
    have hne : ∀ᵐ a ∂(volume : Measure ℝ), a ≠ -c := by
      rw [ae_iff]; simp
    filter_upwards [hne] with a ha _
    have h0 : c + a ≠ 0 := by intro h; exact ha (by linarith)
    rw [hG _ h0, hφ']
    field_simp
    ring
  rw [intervalIntegral.integral_congr_ae hae, intervalIntegral.integral_neg, hFTC, hφ]
  simp only [mul_zero, neg_zero, Real.exp_zero, one_mul, add_zero]
  ring

lemma kappa_facts {H Hr : ℝ → ℝ} {T ks : ℝ} (hks : ks = sInf {x | 0 ≤ x ∧ H x ≤ T})
    (hH0 : T < H 0) (hHr : ∀ u, 0 < u → Hr u = H u)
    (hrc : ∀ u, 0 ≤ u → ContinuousWithinAt Hr (Ici u) u) (hHc : ContinuousOn H (Ioi 0))
    (hne : ∃ x, 0 ≤ x ∧ H x ≤ T) :
    0 ≤ ks ∧ Hr ks ≤ T ∧ (Hr ks < T → ks = 0) := by
  set S := {x | 0 ≤ x ∧ H x ≤ T} with hSdef
  have hS : S.Nonempty := hne
  have hbdd : BddBelow S := ⟨0, fun x hx => hx.1⟩
  have h0 : 0 ≤ ks := hks ▸ le_csInf hS (fun x hx => hx.1)
  have hpos_of_mem : ∀ x ∈ S, 0 < x := by
    intro x hx
    rcases eq_or_lt_of_le hx.1 with h | h
    · rw [← h] at hx; exact absurd hx.2 (not_le.mpr hH0)
    · exact h
  refine ⟨h0, ?_, ?_⟩
  · by_contra hlt
    push Not at hlt
    have hev : ∀ᶠ x in 𝓝[≥] ks, Hr x ∈ Ioi T := (hrc ks h0).eventually (Ioi_mem_nhds hlt)
    obtain ⟨u, hu, hsub⟩ := mem_nhdsGE_iff_exists_Ico_subset.mp hev
    have hlt' : sInf S < u := hks ▸ hu
    obtain ⟨x, hxS, hxu⟩ := exists_lt_of_csInf_lt hS hlt'
    have hkx : ks ≤ x := hks ▸ csInf_le hbdd hxS
    have h1 : T < Hr x := hsub ⟨hkx, hxu⟩
    rw [hHr x (hpos_of_mem x hxS)] at h1
    exact absurd hxS.2 (not_le.mpr h1)
  · intro hlt
    by_contra hne0
    have hpos : 0 < ks := lt_of_le_of_ne h0 (Ne.symm hne0)
    have hHk : H ks < T := by rw [← hHr ks hpos]; exact hlt
    have hca : ContinuousAt H ks := hHc.continuousAt (Ioi_mem_nhds hpos)
    have hev : ∀ᶠ x in 𝓝 ks, H x < T := hca.eventually (Iio_mem_nhds hHk)
    obtain ⟨ε, hε, hball⟩ := Metric.eventually_nhds_iff.mp hev
    set x := ks - min ε ks / 2 with hx
    have hm : 0 < min ε ks := lt_min hε hpos
    have hxlt : x < ks := by rw [hx]; linarith
    have hxpos : 0 ≤ x := by
      have : min ε ks ≤ ks := min_le_right _ _
      rw [hx]; linarith
    have hdist : dist x ks < ε := by
      rw [Real.dist_eq, abs_of_neg (by linarith)]
      have : min ε ks ≤ ε := min_le_left _ _
      rw [hx]; linarith
    have hxS : x ∈ S := ⟨hxpos, (hball hdist).le⟩
    have := hks ▸ csInf_le hbdd hxS
    linarith

end R3c

end Avram2004.Markov92562e40

namespace Avram2004.Markov92562e40

open Filter Topology Set

lemma measurable_expDens (κ : ℝ) :
    Measurable (fun a : ℝ => ENNReal.ofReal (κ * Real.exp (-(κ * a)))) :=
  ENNReal.measurable_ofReal.comp (measurable_const.mul
    (Real.measurable_exp.comp (measurable_const.mul measurable_id).neg))

lemma expLaw_wG {κ : ℝ} (hκ : 1 < κ) (k : ℝ → ℝ≥0∞) {y : ℝ} (hy : 0 ≤ y) (w : ℝ) :
    ∫⁻ a, wG k y (a, w) ∂(expLaw κ) =
      ENNReal.ofReal (Real.exp y) *
        (∫⁻ a in Set.Ioo 0 y, ENNReal.ofReal (κ * Real.exp (-(κ * a))) * k (y - a - w))
      + ENNReal.ofReal (κ * Real.exp ((1 - κ) * y) / (κ - 1)) * k (-w) := by
  have hκ0 : 0 < κ := by linarith
  rw [lintegral_withDensity_eq_lintegral_mul_non_measurable _ (measurable_expDens κ)
    (Eventually.of_forall fun _ => ENNReal.ofReal_lt_top)]
  rw [← lintegral_inter_add_sdiff _ _ (measurableSet_Ioo : MeasurableSet (Ioo (0:ℝ) y)),
    Set.inter_eq_right.mpr Ioo_subset_Ioi_self]
  congr 1
  · rw [← lintegral_const_mul' _ _ ENNReal.ofReal_ne_top]
    refine setLIntegral_congr_fun (measurableSet_Ioo : MeasurableSet (Ioo (0:ℝ) y)) ?_
    intro a ha
    have hm : max (y - a) 0 = y - a := max_eq_left (by linarith [ha.2])
    simp only [Pi.mul_apply, wG, hm, add_sub_cancel]
    try ring
  · have h2 : EqOn (fun a => ((fun a : ℝ => ENNReal.ofReal (κ * Real.exp (-(κ * a)))) *
        fun a => wG k y (a, w)) a)
        (fun a => k (-w) * ENNReal.ofReal κ * ENNReal.ofReal (Real.exp ((1 - κ) * a)))
        (Ioi 0 \ Ioo 0 y) := by
      intro a ha
      have hya : y ≤ a := by
        by_contra h; exact ha.2 ⟨ha.1, lt_of_not_ge h⟩
      have hm : max (y - a) 0 = 0 := max_eq_right (by linarith)
      simp only [Pi.mul_apply, wG, hm, add_zero, zero_sub]
      have e : ENNReal.ofReal (κ * Real.exp (-(κ * a))) * ENNReal.ofReal (Real.exp a) =
          ENNReal.ofReal κ * ENNReal.ofReal (Real.exp ((1 - κ) * a)) := by
        rw [← ENNReal.ofReal_mul (by positivity), ← ENNReal.ofReal_mul hκ0.le, mul_assoc,
          ← Real.exp_add]
        ring_nf
      calc _ = (ENNReal.ofReal (κ * Real.exp (-(κ * a))) * ENNReal.ofReal (Real.exp a)) * k (-w) := by
            ring
        _ = _ := by rw [e]; ring
    have hme : Measurable (fun a : ℝ => ENNReal.ofReal (Real.exp ((1 - κ) * a))) :=
      ENNReal.measurable_ofReal.comp (Real.measurable_exp.comp (measurable_const.mul measurable_id))
    rw [setLIntegral_congr_fun (measurableSet_Ioi.diff measurableSet_Ioo) h2,
      lintegral_const_mul _ hme]
    have hsq : ∫⁻ a in Ioi 0 \ Ioo 0 y, ENNReal.ofReal (Real.exp ((1 - κ) * a)) =
        ∫⁻ a in Ioi y, ENNReal.ofReal (Real.exp ((1 - κ) * a)) := by
      apply le_antisymm
      · calc _ ≤ ∫⁻ a in Ici y, ENNReal.ofReal (Real.exp ((1 - κ) * a)) := by
              apply lintegral_mono_set
              intro a ha
              by_contra h
              exact ha.2 ⟨ha.1, lt_of_not_ge h⟩
          _ = _ := (setLIntegral_congr Ioi_ae_eq_Ici).symm
      · apply lintegral_mono_set
        intro a ha
        exact ⟨lt_of_le_of_lt hy ha, fun h => absurd h.2 (not_lt.mpr (le_of_lt ha))⟩
    rw [hsq, lintegral_exp_Ioi_c (by linarith : 1 - κ < 0), mul_assoc,
      ← ENNReal.ofReal_mul hκ0.le, mul_comm]
    congr 2
    have h1 : (1:ℝ) - κ ≠ 0 := by linarith
    have h2 : κ - 1 ≠ 0 := by linarith
    field_simp
    ring

lemma lint_wG_split {κ : ℝ} (hκ : 1 < κ) {k : ℝ → ℝ≥0∞} (hk : Measurable k) {y : ℝ} (hy : 0 ≤ y)
    (ρ : Measure ℝ) [SFinite ρ] :
    ∫⁻ w, ∫⁻ a, wG k y (a, w) ∂(expLaw κ) ∂ρ =
      ENNReal.ofReal (Real.exp y) * (∫⁻ a in Set.Ioo 0 y,
          ENNReal.ofReal (κ * Real.exp (-(κ * a))) * ∫⁻ w, k (y - a - w) ∂ρ)
      + ENNReal.ofReal (κ * Real.exp ((1 - κ) * y) / (κ - 1)) * ∫⁻ w, k (-w) ∂ρ := by
  simp_rw [expLaw_wG hκ k hy]
  rw [lintegral_add_right _ (show Measurable (fun w : ℝ =>
      ENNReal.ofReal (κ * Real.exp ((1 - κ) * y) / (κ - 1)) * k (-w)) from
      (hk.comp measurable_neg).const_mul _),
    lintegral_const_mul' _ _ ENNReal.ofReal_ne_top, lintegral_const_mul' _ _ ENNReal.ofReal_ne_top]
  congr 2
  rw [lintegral_lintegral_swap]
  · refine lintegral_congr fun a => ?_
    rw [lintegral_const_mul' _ _ ENNReal.ofReal_ne_top]
  · exact (((measurable_expDens κ).comp measurable_snd).mul
      (hk.comp ((measurable_const.sub measurable_snd).sub measurable_fst))).aemeasurable

noncomputable def kCR (lam p ks c : ℝ) (z : ℝ) : ℝ≥0∞ :=
  ENNReal.ofReal lam + (if ks < z then ENNReal.ofReal (p - lam) else 0) +
    (if z = 0 then ENNReal.ofReal c else 0)

lemma measurable_kCR (lam p ks c : ℝ) : Measurable (kCR lam p ks c) := by
  have h1 : Measurable (fun z : ℝ => if ks < z then ENNReal.ofReal (p - lam) else 0) :=
    Measurable.ite measurableSet_Ioi measurable_const measurable_const
  have h2 : Measurable (fun z : ℝ => if z = 0 then ENNReal.ofReal c else 0) :=
    Measurable.ite (measurableSet_singleton (0:ℝ)) measurable_const measurable_const
  exact ((measurable_const : Measurable (fun _ : ℝ => ENNReal.ofReal lam)).add h1).add h2

lemma lint_kCR (lam p ks c t : ℝ) (ρ : Measure ℝ) :
    ∫⁻ w, kCR lam p ks c (t - w) ∂ρ = ENNReal.ofReal lam * ρ univ +
      ENNReal.ofReal (p - lam) * ρ {w | ks < t - w} + ENNReal.ofReal c * ρ {w | t - w = 0} := by
  have hm1 : MeasurableSet {w : ℝ | ks < t - w} :=
    measurableSet_lt measurable_const (measurable_const.sub measurable_id)
  have hm2 : MeasurableSet {w : ℝ | t - w = 0} :=
    measurableSet_eq_fun (measurable_const.sub measurable_id) measurable_const
  have e1 : (fun w => if ks < t - w then ENNReal.ofReal (p - lam) else 0) =
      {w : ℝ | ks < t - w}.indicator (fun _ => ENNReal.ofReal (p - lam)) := by
    funext w; simp only [Set.indicator_apply, Set.mem_ofPred_eq]
  have e2 : (fun w => if t - w = 0 then ENNReal.ofReal c else 0) =
      {w : ℝ | t - w = 0}.indicator (fun _ => ENNReal.ofReal c) := by
    funext w; simp only [Set.indicator_apply, Set.mem_ofPred_eq]
  unfold kCR
  rw [lintegral_add_right _ (show Measurable (fun w : ℝ => if t - w = 0 then ENNReal.ofReal c else 0)
      from e2 ▸ (measurable_const.indicator hm2)),
    lintegral_add_right _ (show Measurable (fun w : ℝ => if ks < t - w then ENNReal.ofReal (p - lam)
      else 0) from e1 ▸ (measurable_const.indicator hm1)), lintegral_const, e1, e2,
    lintegral_indicator_const hm1, lintegral_indicator_const hm2]

end Avram2004.Markov92562e40

namespace Avram2004.Markov92562e40

open Filter Topology Set

noncomputable def Gρ (ρ : Measure ℝ) (p u : ℝ) : ℝ := 1 - p * (ρ {w | -w ≤ u}).toReal

section R3e

set_option linter.unusedSectionVars false

variable {ρ : Measure ℝ} [IsFiniteMeasure ρ] {p : ℝ}

lemma toReal_rho_le (hρu : ρ univ = ENNReal.ofReal (1 / p)) (hp : 0 < p) (u : ℝ) :
    (ρ {w | -w ≤ u}).toReal ≤ 1 / p := by
  have h := measure_mono (μ := ρ) (subset_univ {w : ℝ | -w ≤ u})
  rw [hρu] at h
  have := ENNReal.toReal_mono ENNReal.ofReal_ne_top h
  rwa [ENNReal.toReal_ofReal (by positivity)] at this

lemma Gρ_nonneg (hρu : ρ univ = ENNReal.ofReal (1 / p)) (hp : 0 < p) (u : ℝ) : 0 ≤ Gρ ρ p u := by
  unfold Gρ
  have h1 := toReal_rho_le hρu hp u
  have h2 : p * (ρ {w | -w ≤ u}).toReal ≤ p * (1 / p) := mul_le_mul_of_nonneg_left h1 hp.le
  rw [mul_one_div_cancel hp.ne'] at h2
  linarith

lemma Gρ_neg (hρpos : ρ {w | 0 < w} = 0) {u : ℝ} (hu : u < 0) : Gρ ρ p u = 1 := by
  unfold Gρ
  have : ρ {w | -w ≤ u} = 0 := by
    refine measure_mono_null ?_ hρpos
    intro w hw
    simp only [mem_ofPred_eq] at hw ⊢
    linarith
  rw [this]; simp

lemma Gρ_antitone (hp : 0 ≤ p) : Antitone (Gρ ρ p) := by
  intro u v huv
  unfold Gρ
  have h : ρ {w | -w ≤ u} ≤ ρ {w | -w ≤ v} := by
    refine measure_mono ?_
    intro w hw
    simp only [mem_ofPred_eq] at hw ⊢
    linarith
  have := ENNReal.toReal_mono (measure_ne_top ρ _) h
  nlinarith

lemma rhoG_gt (hρu : ρ univ = ENNReal.ofReal (1 / p)) (hp : 0 < p) (ks t : ℝ) :
    ρ {w | ks < t - w} = ENNReal.ofReal (Gρ ρ p (ks - t) / p) := by
  have hs : {w : ℝ | ks < t - w} = {w | -w ≤ ks - t}ᶜ := by
    ext w; simp only [mem_ofPred_eq, mem_compl_iff, not_le]; constructor <;> intro h <;> linarith
  have hm : MeasurableSet {w : ℝ | -w ≤ ks - t} := measurableSet_le measurable_neg measurable_const
  rw [hs, measure_compl hm (measure_ne_top ρ _), hρu,
    ← ENNReal.ofReal_toReal (measure_ne_top ρ {w : ℝ | -w ≤ ks - t}),
    ← ENNReal.ofReal_sub _ ENNReal.toReal_nonneg]
  congr 1
  unfold Gρ
  field_simp

lemma rho_eq_pos (hρpos : ρ {w | 0 < w} = 0) {t : ℝ} (ht : 0 < t) : ρ {w | t - w = 0} = 0 := by
  refine measure_mono_null ?_ hρpos
  intro w hw
  simp only [mem_ofPred_eq] at hw ⊢
  linarith

lemma rho_eq_zero (hρpos : ρ {w | 0 < w} = 0) :
    ρ {w : ℝ | (0:ℝ) - w = 0} = ENNReal.ofReal (ρ {w | -w ≤ 0}).toReal := by
  rw [ENNReal.ofReal_toReal (measure_ne_top _ _)]
  apply le_antisymm
  · refine measure_mono ?_
    intro w hw
    simp only [mem_ofPred_eq] at hw ⊢
    linarith
  · calc ρ {w : ℝ | -w ≤ 0} ≤ ρ ({w : ℝ | (0:ℝ) - w = 0} ∪ {w | 0 < w}) := by
          refine measure_mono ?_
          intro w hw
          simp only [mem_ofPred_eq, mem_union] at hw ⊢
          rcases eq_or_lt_of_le (neg_nonpos.mp hw) with h | h
          · left; linarith
          · right; exact h
      _ ≤ _ + _ := measure_union_le _ _
      _ = _ := by rw [hρpos, add_zero]

end R3e

lemma Zf_smul (W : ℝ → ℝ) (p q x : ℝ) : Zf (fun z => q * W z) p x = 1 + q * (Zf W p x - 1) := by
  unfold Zf; rw [integral_const_mul]; ring

set_option maxHeartbeats 1000000 in

lemma resolvent_value {ρ : Measure ℝ} [IsFiniteMeasure ρ] {p lam κ ks c : ℝ} {W : ℝ → ℝ}
    (hlam : 0 < lam) (hpl : lam < p) (hκ : 1 < κ)
    (hρu : ρ univ = ENNReal.ofReal (1 / p)) (hρpos : ρ {w | 0 < w} = 0)
    (hW0 : ∀ x ≤ 0, W x = 0) (hWc : ContinuousOn W (Ioi 0)) (hWi : ∀ b, IntegrableOn W (Ioc 0 b))
    (hGW : ∀ u, 0 < u → Gρ ρ p u = Zf W p u - p / κ * W u)
    (hks1 : κ * Gρ ρ p ks - (κ - 1) * Zf W p ks ≤ -lam / (p - lam))
    (hks2 : κ * Gρ ρ p ks - (κ - 1) * Zf W p ks < -lam / (p - lam) → ks = 0)
    (hc : c = -(lam + (p - lam) * (κ * Gρ ρ p ks - (κ - 1) * Zf W p ks)) /
      (p * κ * (ρ {w | -w ≤ 0}).toReal))
    {y : ℝ} (hy : 0 ≤ y) :
    ∫⁻ w, ∫⁻ a, wG (kCR lam p ks c) y (a, w) ∂(expLaw κ) ∂ρ =
      ENNReal.ofReal ((p - lam) * Real.exp y * Zf W p (ks - y) / p + lam * Real.exp y / p) := by
  have hp : 0 < p := by linarith
  have hpl' : 0 < p - lam := by linarith
  have hκ0 : 0 < κ := by linarith
  have hκ1 : κ - 1 ≠ 0 := by linarith
  have hm0nn : 0 ≤ (ρ {w : ℝ | -w ≤ 0}).toReal := ENNReal.toReal_nonneg
  have hΔle : lam + (p - lam) * (κ * Gρ ρ p ks - (κ - 1) * Zf W p ks) ≤ 0 := by
    have h1 := mul_le_mul_of_nonneg_left hks1 hpl'.le
    have h2 : (p - lam) * (-lam / (p - lam)) = -lam := by field_simp
    linarith
  have hcnn : 0 ≤ c := by
    rw [hc]; exact div_nonneg (by linarith) (by positivity)
  have hkey : lam + (p - lam) * (κ * Gρ ρ p ks - (κ - 1) * Zf W p ks) +
      p * κ * c * (ρ {w : ℝ | -w ≤ 0}).toReal = 0 := by
    by_cases hm : (ρ {w : ℝ | -w ≤ 0}).toReal = 0
    · have hc0 : c = 0 := by rw [hc, hm, mul_zero, div_zero]
      rw [hc0, mul_zero, zero_mul, add_zero]
      by_contra hne
      have hlt := lt_of_le_of_ne hΔle hne
      have hHlt : κ * Gρ ρ p ks - (κ - 1) * Zf W p ks < -lam / (p - lam) := by
        by_contra h
        push Not at h
        have h1 := mul_le_mul_of_nonneg_left h hpl'.le
        have h2 : (p - lam) * (-lam / (p - lam)) = -lam := by field_simp
        linarith
      have hks : ks = 0 := hks2 hHlt
      have hZ0 : Zf W p 0 = 1 := Zf_le_zero hW0 p le_rfl
      have hG0 : Gρ ρ p 0 = 1 := by unfold Gρ; rw [hm]; ring
      rw [hks, hZ0, hG0] at hHlt
      have : -lam / (p - lam) < 0 := div_neg_of_neg_of_pos (by linarith) hpl'
      linarith
    · rw [hc]; field_simp; ring
  have hcm : c * (ρ {w : ℝ | -w ≤ 0}).toReal =
      -(lam + (p - lam) * (κ * Gρ ρ p ks - (κ - 1) * Zf W p ks)) / (p * κ) := by
    rw [eq_div_iff (by positivity)]; linear_combination hkey

  set g : ℝ → ℝ := fun a => κ * Real.exp (-(κ * a)) *
    (lam / p + (p - lam) / p * Gρ ρ p (ks - y + a)) with hg
  have hq : 0 ≤ (p - lam) / p := div_nonneg hpl'.le hp.le
  have hgnn : ∀ a, 0 ≤ g a := fun a => mul_nonneg (by positivity)
    (add_nonneg (by positivity) (mul_nonneg hq (Gρ_nonneg hρu hp _)))
  have hpt : EqOn (fun a => ENNReal.ofReal (κ * Real.exp (-(κ * a))) *
      ∫⁻ w, kCR lam p ks c (y - a - w) ∂ρ) (fun a => ENNReal.ofReal (g a)) (Ioo 0 y) := by
    intro a ha
    simp only
    rw [lint_kCR, rhoG_gt hρu hp, rho_eq_pos hρpos (by linarith [ha.2] : 0 < y - a), hρu,
      mul_zero, add_zero, show ks - (y - a) = ks - y + a by ring,
      ← ENNReal.ofReal_mul hlam.le, ← ENNReal.ofReal_mul hpl'.le,
      ← ENNReal.ofReal_add (by positivity)
        (mul_nonneg hpl'.le (div_nonneg (Gρ_nonneg hρu hp _) hp.le)),
      ← ENNReal.ofReal_mul (by positivity)]
    congr 1
    rw [hg]
    ring
  have hanti : Antitone (fun a => lam / p + (p - lam) / p * Gρ ρ p (ks - y + a)) := by
    intro a b hab
    have := Gρ_antitone (ρ := ρ) hp.le (show ks - y + a ≤ ks - y + b by linarith)
    simp only
    nlinarith
  have hII : IntervalIntegrable g volume 0 y :=
    hanti.intervalIntegrable.continuousOn_mul
      ((continuous_const.mul (Real.continuous_exp.comp
        (continuous_const.mul continuous_id).neg))).continuousOn
  have hgi : IntegrableOn g (Ioo 0 y) :=
    ((intervalIntegrable_iff_integrableOn_Ioc_of_le hy).mp hII).mono_set Ioo_subset_Ioc_self

  have hW0' : ∀ x ≤ 0, (fun z => (p - lam) / p * W z) x = 0 := by
    intro x hx; simp only [hW0 x hx, mul_zero]
  have hWc' : ContinuousOn (fun z => (p - lam) / p * W z) (Ioi 0) := continuousOn_const.mul hWc
  have hWi' : ∀ b, IntegrableOn (fun z => (p - lam) / p * W z) (Ioc 0 b) :=
    fun b => (hWi b).const_mul _
  have hG' : ∀ u, u ≠ 0 → (fun u => lam / p + (p - lam) / p * Gρ ρ p u) u =
      Zf (fun z => (p - lam) / p * W z) p u - p / κ * (fun z => (p - lam) / p * W z) u := by
    intro u hu
    simp only
    rw [Zf_smul]
    rcases lt_or_gt_of_ne hu with hneg | hpos
    · rw [Gρ_neg hρpos hneg, Zf_le_zero hW0 p hneg.le, hW0 u hneg.le]
      field_simp; ring
    · rw [hGW u hpos]
      field_simp; ring
  have hgint := exp_G_identity hW0' hWc' hWi' p hκ0.ne' hG' (ks - y) y hy
  beta_reduce at hgint
  have hEF : Real.exp ((1 - κ) * y) = Real.exp y * Real.exp (-(κ * y)) := by
    rw [← Real.exp_add]; ring_nf
  set C := κ * Real.exp ((1 - κ) * y) / (κ - 1) with hC
  have hCnn : 0 ≤ C := div_nonneg (by positivity) (by linarith)
  have hB : 0 ≤ lam * (1 / p) + (p - lam) * (Gρ ρ p ks / p) + c * (ρ {w : ℝ | -w ≤ 0}).toReal :=
    add_nonneg (add_nonneg (by positivity)
      (mul_nonneg hpl'.le (div_nonneg (Gρ_nonneg hρu hp _) hp.le))) (mul_nonneg hcnn hm0nn)
  have hIg : 0 ≤ ∫ a in Ioo 0 y, g a := setIntegral_nonneg measurableSet_Ioo (fun a _ => hgnn a)
  have hR : Real.exp y * (∫ a in Ioo 0 y, g a) + C * (lam * (1 / p) + (p - lam) * (Gρ ρ p ks / p)
      + c * (ρ {w : ℝ | -w ≤ 0}).toReal) =
      (p - lam) * Real.exp y * Zf W p (ks - y) / p + lam * Real.exp y / p := by
    rw [← integral_Ioc_eq_integral_Ioo, ← intervalIntegral.integral_of_le hy, hgint, Zf_smul,
      Zf_smul, show ks - y + y = ks by ring, hcm, hC, hEF]
    field_simp
    ring
  have hneg : ∫⁻ w, kCR lam p ks c (-w) ∂ρ = ∫⁻ w, kCR lam p ks c (0 - w) ∂ρ := by simp
  rw [lint_wG_split hκ (measurable_kCR lam p ks c) hy ρ, hneg, lint_kCR, rhoG_gt hρu hp,
    rho_eq_zero hρpos, hρu, sub_zero, setLIntegral_congr_fun measurableSet_Ioo hpt,
    ← ofReal_integral_eq_lintegral_ofReal hgi (Eventually.of_forall hgnn), ← hR,
    ENNReal.ofReal_add (mul_nonneg (Real.exp_pos _).le hIg) (mul_nonneg hCnn hB),
    ENNReal.ofReal_mul (Real.exp_pos _).le, ENNReal.ofReal_mul hCnn,
    ENNReal.ofReal_add (add_nonneg (by positivity)
      (mul_nonneg hpl'.le (div_nonneg (Gρ_nonneg hρu hp _) hp.le))) (mul_nonneg hcnn hm0nn),
    ENNReal.ofReal_add (by positivity)
      (mul_nonneg hpl'.le (div_nonneg (Gρ_nonneg hρu hp _) hp.le)),
    ENNReal.ofReal_mul hlam.le, ENNReal.ofReal_mul hpl'.le, ENNReal.ofReal_mul hcnn]

end Avram2004.Markov92562e40

namespace Avram2004.Markov92562e40

open Filter Topology Set

lemma nuq_univ {q : ℝ} (hq : 0 < q) : nuq q univ = ENNReal.ofReal (1 / q) := by
  rw [withDensity_apply _ MeasurableSet.univ, Measure.restrict_univ]
  have h := lintegral_exp_Ioi_c (by linarith : -q < 0) 0
  simp only [mul_zero, Real.exp_zero] at h
  simp_rw [← neg_mul]
  rw [h, neg_div_neg_eq]

lemma rhoP_univ {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P]
    {X : ℝ≥0 → Ω → ℝ} (hX : Shared.IsSNLevy P X) {q : ℝ} (hq : 0 < q) :
    (((nuq q).prod P).map (Ynr X)) univ = ENNReal.ofReal (1 / q) := by
  haveI := nuq_finite hq
  rw [Measure.map_apply (measurable_Ynr hX) MeasurableSet.univ, preimage_univ,
    ← Set.univ_prod_univ, Measure.prod_prod, measure_univ (μ := P), mul_one, nuq_univ hq]

lemma rhoP_pos {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω} {X : ℝ≥0 → Ω → ℝ}
    (hX : Shared.IsSNLevy P X) (q : ℝ) :
    (((nuq q).prod P).map (Ynr X)) {w | 0 < w} = 0 := by
  rw [show {w : ℝ | 0 < w} = Ioi 0 from rfl, Measure.map_apply (measurable_Ynr hX) measurableSet_Ioi]
  have : Ynr X ⁻¹' Ioi (0:ℝ) = ∅ := by
    ext z
    simp only [mem_preimage, mem_Ioi, mem_empty_iff_false, iff_false, not_lt]
    exact Ynr_nonpos hX z
  rw [this, measure_empty]

lemma Z_eq_Zf {Ω : Type*} [MeasurableSpace Ω] (P : Measure Ω) (X : ℝ≥0 → Ω → ℝ) (p : ℝ) :
    Shared.Z P X 0 p = Zf (Shared.W P X 0 p) p := rfl

lemma W_integrableOn_Ioc_of_scale {φ : ℝ → ℝ} {q : ℝ} {W : ℝ → ℝ}
    (h : Shared.IsScaleFun φ q W) (b : ℝ) : IntegrableOn W (Ioc 0 b) := by
  set θ := |Shared.Phi φ q| + 1 with hθ
  have hθgt : θ > Shared.Phi φ q := by have := le_abs_self (Shared.Phi φ q); linarith
  have hint := (h.2.2.2 θ hθgt).1
  have h1 : IntegrableOn (fun x => Real.exp (-θ * x) * W x) (Icc 0 b) :=
    (integrableOn_Icc_iff_integrableOn_Ioc (f := fun x => Real.exp (-θ * x) * W x)).mpr
      (hint.mono_set Ioc_subset_Ioi_self)
  have h2 := h1.mul_continuousOn
    (Real.continuous_exp.comp (continuous_const.mul continuous_id)).continuousOn
    (isCompact_Icc : IsCompact (Icc (0:ℝ) b)) (g' := fun x => Real.exp (θ * x))
  refine (h2.mono_set Ioc_subset_Icc_self).congr_fun ?_ measurableSet_Ioc
  intro x _
  simp only [Function.comp_apply]
  rw [mul_comm, ← mul_assoc, ← Real.exp_add]
  simp

lemma Gρ_eq {Ω : Type*} {m : MeasurableSpace Ω} (𝓕 : Filtration ℝ≥0 m)
    (P : Measure Ω) [IsProbabilityMeasure P] (X : ℝ≥0 → Ω → ℝ) (hX : Shared.IsSNLevyWrt 𝓕 P X)
    {q : ℝ} (hq : 0 < q) {u : ℝ} (hu : 0 < u) :
    Gρ (((nuq q).prod P).map (Ynr X)) q u =
      Zf (Wq P X q) q u - q / kap P X q * Wq P X q u := by
  have hXL := hX.isSNLevy
  haveI := nuq_finite hq
  have hκ := kap_pos 𝓕 P X hX hq
  have hrho := rho_le_enn 𝓕 P X hX hq hu
  have hGqt := Gq_ne_top 𝓕 P X hX hq
  set κ := kap P X q with hκdef
  have hW0 : ∀ x ≤ 0, Wq P X q x = 0 := fun x hx => by unfold Wq; rw [if_pos hx]
  have hset : (((nuq q).prod P).map (Ynr X)) {w | -w ≤ u} = ((nuq q).prod P) {z | -Ynr X z ≤ u} :=
    Measure.map_apply (measurable_Ynr hXL) (measurableSet_le measurable_neg measurable_const)
  have hpt : EqOn (fun x => ENNReal.ofReal (κ * Real.exp (κ * x)) * Gq P X q x)
      (fun x => ENNReal.ofReal (Wq P X q x)) (Ioc 0 u) := by
    intro x hx
    simp only
    unfold Wq
    rw [if_neg (not_le.mpr hx.1),
      ENNReal.ofReal_mul (show 0 ≤ kap P X q * Real.exp (kap P X q * x) by positivity),
      ENNReal.ofReal_toReal (hGqt x)]
  rw [setLIntegral_congr_fun measurableSet_Ioc hpt] at hrho
  have hfin : (ENNReal.ofReal (Real.exp (κ * u)) * Gq P X q u) ≠ ⊤ :=
    ENNReal.mul_ne_top ENNReal.ofReal_ne_top (hGqt u)
  rw [hrho] at hfin
  have hA := (ENNReal.add_ne_top.mp hfin).1
  have hB := (ENNReal.add_ne_top.mp hfin).2
  have hreal := congrArg ENNReal.toReal hrho
  rw [ENNReal.toReal_mul, ENNReal.toReal_ofReal (Real.exp_pos _).le, ENNReal.toReal_add hA hB,
    ← integral_eq_lintegral_of_nonneg_ae (Eventually.of_forall (Wq_nonneg 𝓕 P X hX hq))
      (measurable_Wq P hXL q).aestronglyMeasurable] at hreal
  have hWu : Wq P X q u = κ * Real.exp (κ * u) * (Gq P X q u).toReal := by
    unfold Wq; rw [if_neg (not_le.mpr hu)]
  have hZ : Zf (Wq P X q) q u = 1 + q * ∫ x in Ioc 0 u, Wq P X q x := by
    rw [Zf_pos_eq hW0 q hu.le, intervalIntegral.integral_of_le hu.le]
  unfold Gρ
  rw [hset, hZ, hWu]
  have hc : q / κ * (κ * Real.exp (κ * u) * (Gq P X q u).toReal) =
      q * (Real.exp (κ * u) * (Gq P X q u).toReal) := by field_simp
  rw [hc]
  linear_combination q * hreal

lemma Gρ_rc {ρ : Measure ℝ} [IsFiniteMeasure ρ] (p u : ℝ) :
    ContinuousWithinAt (Gρ ρ p) (Ici u) u := by
  rw [← continuousWithinAt_Ioi_iff_Ici]
  have hT : Tendsto (fun r => ρ {w | -w ≤ r}) (𝓝[>] u) (𝓝 (ρ {w | -w ≤ u})) := by
    have h := tendsto_measure_biInter_gt (μ := ρ) (s := fun r => {w : ℝ | -w ≤ r}) (a := u)
      (fun r _ => (measurableSet_le measurable_neg measurable_const).nullMeasurableSet)
      (fun i j _ hij w hw => le_trans hw hij) ⟨u + 1, by linarith, measure_ne_top _ _⟩
    have hI : (⋂ r > u, {w : ℝ | -w ≤ r}) = {w | -w ≤ u} := by
      ext w
      simp only [mem_iInter, mem_ofPred_eq]
      constructor
      · intro hw
        by_contra hc
        push Not at hc
        obtain ⟨r, hr1, hr2⟩ := exists_between hc
        exact absurd (hw r hr1) (not_le.mpr hr2)
      · intro hw r hr; linarith
    beta_reduce at h
    rw [hI] at h
    exact h
  have hT2 := (ENNReal.tendsto_toReal (measure_ne_top ρ {w : ℝ | -w ≤ u})).comp hT
  exact (tendsto_const_nhds.sub (tendsto_const_nhds.mul hT2) : Tendsto
    (fun r => 1 - p * (ρ {w | -w ≤ r}).toReal) _ _)

end Avram2004.Markov92562e40


