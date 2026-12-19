-- Prove2me | solution 1 for IncentInfoAcq.cutoff_dominates
-- status  : ACCEPTED   (prove)
-- author  : @Shuze Chen
-- created : 2026-12-18T23:28:06.193981+00:00
-- url     : https://prove2.me/submissions/c8266ba4-19dd-4833-b79b-c05f0d0ad61a

import Theorems.hex_13.hex_e2.Thm_IncentInfoAcq_symmetric_payoff
import Theorems.hex_c1.hex_74.Thm_IncentInfoAcq_cutoff_truthful
import Theorems.hex_d7.hex_8b.Thm_IncentInfoAcq_etaInv_finite
import Theorems.hex_c6.hex_8a.Thm_IncentInfoAcq_lemma_7
open IncentInfoAcq Set Filter Topology MeasureTheory
private lemma cdf_deriv (ϕ : ℝ → ℝ) (hϕ : IsSignalDensity ϕ) (x : ℝ) :
    HasDerivAt (cdf ϕ) (ϕ x) x := by
  have hc := hϕ.1.continuous
  have hi := hϕ.2.2.1
  have h := (intervalIntegral.integral_hasDerivAt_right (hc.intervalIntegrable 0 x)
    hc.aestronglyMeasurable.stronglyMeasurableAtFilter hc.continuousAt).add_const (cdf ϕ 0)
  apply h.congr_of_eventuallyEq
  filter_upwards with y
  rw [← intervalIntegral.integral_Iic_sub_Iic hi.integrableOn hi.integrableOn]
  exact (sub_add_cancel _ _).symm
private lemma cutoff_admissible (d : ℝ) : IsAdmissible (cutoff d) := by
  refine ⟨?_, ?_, ?_⟩
  · exact Measurable.ite (measurableSet_le continuous_abs.measurable measurable_const)
      measurable_const measurable_const
  · intro x
    unfold cutoff
    split_ifs <;> norm_num
  · apply HasCompactSupport.is_zero_at_infty
    refine HasCompactSupport.intro (K := Icc (-|d|) |d|) isCompact_Icc ?_
    intro x hx
    unfold cutoff
    rw [if_neg]
    intro h
    apply hx
    rw [mem_Icc, ← abs_le]
    exact h.trans (le_abs_self d)
private lemma precision_at {F c : ℝ → ℝ} {l : ℝ}
    (h : IsGreatest {μ | IsBestPrecision F c μ} l) :
    precisionOf F c = if 0 ≤ F l - c l then l else 0 := by
  classical
  unfold precisionOf
  split
  · rename_i he
    obtain ⟨hmax,hpay⟩ := Classical.choose_spec he
    have hle := hmax.unique h
    rw [hle] at hpay ⊢
    exact (if_pos hpay).symm
  · rename_i he
    exact (if_neg (fun hp => he ⟨l,h,hp⟩)).symm

private lemma precision_nonneg (F c : ℝ → ℝ) : 0 ≤ precisionOf F c := by
  unfold precisionOf
  split
  · rename_i h
    exact (Classical.choose_spec h).1.1.1
  · rfl

private lemma best_of_pos {F c : ℝ → ℝ} (h : 0 < precisionOf F c) :
    IsBestPrecision F c (precisionOf F c) ∧ 0 ≤ F (precisionOf F c) - c (precisionOf F c) := by
  unfold precisionOf at *
  split at *
  · rename_i he
    simp only [dif_pos he]
    exact ⟨(Classical.choose_spec he).1.1,(Classical.choose_spec he).2⟩
  · exact (lt_irrefl _ h).elim

private lemma precision_ge {F c : ℝ → ℝ} (hwp : WellPosedFor F c) {l : ℝ} (hl : 0 ≤ l)
    (hIR : 0 ≤ F l - c l) (hIC : ∀ μ, 0 ≤ μ → μ < l → F μ - c μ ≤ F l - c l) :
    l ≤ precisionOf F c := by
  obtain ⟨m,hm⟩ := hwp
  have hb : IsBestPrecision F c m := hm.1
  have hmIR := hIR.trans (hb.2 l hl)
  rw [precision_at hm, if_pos hmIR]
  by_contra! hh
  have hopt : IsBestPrecision F c l := ⟨hl,fun x hx => (hb.2 x hx).trans (hIC m hb.1 hh)⟩
  exact hh.not_ge (hm.2 hopt)

private lemma density_integrable {ϕ : ℝ → ℝ} (hϕ : IsSignalDensity ϕ) {l : ℝ} (hl : 0 < l)
    (s : ℝ) : Integrable (fun x => sigDens ϕ x s l) :=
  ((hϕ.2.2.1.comp_mul_left' hl.ne').comp_sub_right s).const_mul l

private lemma weighted_integral {ϕ t : ℝ → ℝ} (hϕ : IsSignalDensity ϕ) (ht : IsAdmissible t)
    {u : ℝ} (hu : 0 ≤ u) : Integrable (fun x => t x * sigDens ϕ x 0 u) ∧
      Ehat ϕ u t = ∫ x, t x * sigDens ϕ x 0 u := by
  rcases hu.eq_or_lt with hz|hp
  · simp [← hz, Ehat, sigDens]
  refine ⟨?_, by simp [Ehat, hp, reportPayoff]⟩
  refine (density_integrable hϕ hp 0).mono' (ht.1.aestronglyMeasurable.mul (density_integrable hϕ hp 0).aestronglyMeasurable) ?_
  refine Eventually.of_forall fun x => ?_
  have hn : 0 ≤ sigDens ϕ x 0 u := mul_nonneg hu (hϕ.2.1 _)
  rw [Real.norm_eq_abs, abs_of_nonneg (mul_nonneg (ht.2.1 x).1 hn)]
  exact mul_le_of_le_one_left hn (ht.2.1 x).2
lemma T4_A1_sigDens_integral {ϕ : ℝ → ℝ} (hϕ : IsSignalDensity ϕ) {lam : ℝ} (hlam : 0 < lam) :
    ∫ x, sigDens ϕ x 0 lam = 1 := by
  unfold sigDens
  simp only [sub_zero]
  rw [integral_const_mul, Measure.integral_comp_mul_left (fun x => ϕ x) lam, hϕ.2.2.2.1, smul_eq_mul,
    mul_one, abs_of_pos (inv_pos.mpr hlam)]
  field_simp

private lemma cut_eq (ϕ : ℝ → ℝ) (hϕ : IsSignalDensity ϕ) {d μ : ℝ}
    (hd : 0 ≤ d) (hμ : 0 ≤ μ) : E ϕ μ (cutoff d) = Ehat ϕ μ (cutoff d) := by
  rcases hμ.eq_or_lt with h | h
  · simp [← h,E,Ehat]
  rw [E,Ehat,if_pos h,if_pos h]
  exact IsGreatest.csSup_eq ⟨⟨0,rfl⟩,by rintro _ ⟨x,rfl⟩; exact (cutoff_truthful ϕ hϕ d μ hd h.le).1 x⟩

private lemma unimodal {ϕ : ℝ → ℝ} (hϕ : IsSignalDensity ϕ) (ha : IncreasingElasticityAbove ϕ 1) :
    MonotoneOn (fun z => z * ϕ z) (Icc 0 (etaInv ϕ 1)) ∧
    AntitoneOn (fun z => z * ϕ z) (Ici (etaInv ϕ 1)) := by
  obtain ⟨_,⟨w,hw,hew⟩,hp⟩ := etaInv_finite ϕ hϕ
  let A := {x : ℝ | 0 ≤ x ∧ ((1:ℝ):EReal) < eta ϕ x}
  have hne : A.Nonempty := ⟨w,hw.le,by simpa using hew⟩
  have hlow : BddBelow A := ⟨0,fun _ h => h.1⟩
  have hd (z : ℝ) : HasDerivAt (fun z => z * ϕ z) (ϕ z + z * deriv ϕ z) z := by
    simpa [Pi.mul_def] using (hasDerivAt_id' z).mul ((hϕ.1.differentiable one_ne_zero) z).hasDerivAt
  have hdiff : Differentiable ℝ (fun z => z * ϕ z) := fun z => (hd z).differentiableAt
  constructor
  · apply monotoneOn_of_deriv_nonneg (convex_Icc ..) hdiff.continuous.continuousOn hdiff.differentiableOn
    intro z hz
    rw [interior_Icc] at hz
    have hη : eta ϕ z ≤ ((1:ℝ):EReal) := by
      by_contra! h
      exact hz.2.not_ge (csInf_le hlow (show z ∈ A from ⟨hz.1.le,h⟩))
    have hpos : 0 < ϕ z := by
      refine (hϕ.2.1 z).lt_of_ne fun h => ?_
      rw [eta,if_pos h.symm] at hη
      exact (EReal.coe_lt_top 1).not_ge hη
    rw [eta,if_neg hpos.ne',EReal.coe_le_coe_iff,etaReal,div_le_iff₀ hpos] at hη
    rw [(hd z).deriv]
    linarith
  · apply antitoneOn_of_deriv_nonpos (convex_Ici _) hdiff.continuous.continuousOn hdiff.differentiableOn
    intro z hz
    rw [interior_Ici] at hz
    obtain ⟨x,hx,hxz⟩ := exists_lt_of_csInf_lt hne (show sInf A < z from hz)
    have hxpos : 0 < x := hp.trans_le (csInf_le hlow hx)
    have hη := ha hxpos (hxpos.trans hxz) hxz.le
    change max (eta ϕ x) ((1:ℝ):EReal) ≤ max (eta ϕ z) ((1:ℝ):EReal) at hη
    have hηz := (lt_max_iff.mp (hx.2.trans_le ((le_max_left ..).trans hη))).resolve_right (lt_irrefl _)
    rw [(hd z).deriv]
    rcases (hϕ.2.1 z).eq_or_lt with h|h
    · have hmin : IsLocalMin ϕ z := Eventually.of_forall fun y => h ▸ hϕ.2.1 y
      simp [← h,hmin.deriv_eq_zero]
    · rw [eta,if_neg h.ne',EReal.coe_lt_coe_iff,etaReal,lt_div_iff₀ h] at hηz
      linarith

private lemma fill_payoff (ϕ : ℝ → ℝ) (hϕ : IsSignalDensity ϕ) (ha : IncreasingElasticityAbove ϕ 1)
    (t : ℝ → ℝ) (ht : IsAdmissible t) (l : ℝ) (hl : 0 < l) :
    ∃ u : ℝ → ℝ, IsAdmissible u ∧ (∀ x, l * |x| ≤ etaInv ϕ 1 → u x = 1) ∧
      Ehat ϕ l t ≤ Ehat ϕ l u ∧ ∀ μ ∈ Icc 0 l,
        Ehat ϕ μ u - Ehat ϕ μ t ≤ Ehat ϕ l u - Ehat ϕ l t := by
  let u (x : ℝ) := if l * |x| ≤ etaInv ϕ 1 then 1 else t x
  have hu : IsAdmissible u := by
    refine ⟨Measurable.ite (measurableSet_le (by fun_prop) measurable_const) measurable_const ht.1, ?_, ?_⟩
    · intro x
      dsimp [u]
      split <;> simp_all [ht.2.1]
    · apply ht.2.2.congr'
      filter_upwards [tendsto_norm_cocompact_atTop.eventually (eventually_gt_atTop (etaInv ϕ 1 / l))] with x hx
      rw [Real.norm_eq_abs] at hx
      exact (if_neg (not_le.mpr ((div_lt_iff₀' hl).mp hx))).symm
  have hle x : t x ≤ u x := by simp [u]; split <;> simp [ht.2.1]
  have hgain μ (hm : 0 ≤ μ) : Ehat ϕ μ u - Ehat ϕ μ t = ∫ x, (u x - t x) * sigDens ϕ x 0 μ := by
    rw [(weighted_integral hϕ hu hm).2, (weighted_integral hϕ ht hm).2]
    simp only [sub_mul,integral_sub (weighted_integral hϕ hu hm).1 (weighted_integral hϕ ht hm).1]
  have hi μ (hm : 0 ≤ μ) : Integrable (fun x => (u x - t x) * sigDens ϕ x 0 μ) := by
    simp only [sub_mul]
    exact (weighted_integral hϕ hu hm).1.sub (weighted_integral hϕ ht hm).1
  refine ⟨u,hu, fun x hx => if_pos hx,sub_nonneg.mp ?_,?_⟩
  · rw [hgain l hl.le]
    exact integral_nonneg fun x => mul_nonneg (sub_nonneg.mpr (hle x)) (mul_nonneg hl.le (hϕ.2.1 _))
  intro μ hμ
  rw [hgain μ hμ.1,hgain l hl.le]
  apply integral_mono (hi μ hμ.1) (hi l hl.le)
  intro x
  by_cases hx : l * |x| ≤ etaInv ϕ 1
  · apply mul_le_mul_of_nonneg_left _ (sub_nonneg.mpr (hle x))
    by_cases hz : x = 0
    · simp only [hz,sigDens,sub_zero,mul_zero]
      exact mul_le_mul_of_nonneg_right hμ.2 (hϕ.2.1 _)
    have hp := abs_pos.mpr hz
    have hml := mul_le_mul_of_nonneg_right hμ.2 hp.le
    have hh := (unimodal hϕ ha).1 ⟨mul_nonneg hμ.1 hp.le,hml.trans hx⟩ ⟨mul_nonneg hl.le hp.le,hx⟩ hml
    have hs a : sigDens ϕ x 0 a = a * ϕ (a * |x|) := by
      rcases abs_cases x with ⟨h,_⟩|⟨h,_⟩ <;> simp [h,sigDens,hϕ.2.2.2.2.1]
    rw [hs μ,hs l]
    apply le_of_mul_le_mul_left (a := |x|) _ hp
    dsimp at hh
    linarith only [hh]
  · simp [u,hx]

private lemma match_filled (ϕ : ℝ → ℝ) (hϕ : IsSignalDensity ϕ) (ha : IncreasingElasticityAbove ϕ 1)
    (l : ℝ) (hl : 0 < l) (u : ℝ → ℝ) (hu : IsAdmissible u)
    (hfill : ∀ x, l * |x| ≤ etaInv ϕ 1 → u x = 1) :
    ∃ d : ℝ, 0 ≤ d ∧ E ϕ l (cutoff d) = Ehat ϕ l u ∧
      ∀ μ, 0 ≤ μ → μ < l → E ϕ μ (cutoff d) ≤ Ehat ϕ μ u := by
  let r := etaInv ϕ 1 / l
  have hr : 0 < r := div_pos (etaInv_finite ϕ hϕ).2.2 hl
  let F (μ d : ℝ) := 2 * cdf ϕ (μ*d) - 1
  have hcdf : Continuous (cdf ϕ) := continuous_iff_continuousAt.2 fun x => (cdf_deriv ϕ hϕ x).continuousAt
  have hcont μ : Continuous (F μ) := by dsimp [F]; fun_prop
  have he μ d (hm : 0 ≤ μ) (hd : 0 ≤ d) : E ϕ μ (cutoff d) = F μ d := (cutoff_truthful ϕ hϕ d μ hd hm).2
  have hi μ d (hm : 0 ≤ μ) (hd : 0 ≤ d) : F μ d = ∫ x, cutoff d x * sigDens ϕ x 0 μ := by
    rw [← he μ d hm hd,cut_eq ϕ hϕ hd hm,(weighted_integral hϕ (cutoff_admissible d) hm).2]
  have hn μ (hm : 0 ≤ μ) x : 0 ≤ sigDens ϕ x 0 μ := mul_nonneg hm (hϕ.2.1 _)
  have hden (μ x : ℝ) : sigDens ϕ x 0 μ = μ * ϕ (μ * |x|) := by
    rcases abs_cases x with ⟨hx,_⟩|⟨hx,_⟩ <;> simp [sigDens,hx,hϕ.2.2.2.2.1]
  have hrle μ (hm : 0 ≤ μ) : F μ r ≤ Ehat ϕ μ u := by
    rw [hi μ r hm hr.le,(weighted_integral hϕ hu hm).2]
    apply integral_mono (weighted_integral hϕ (cutoff_admissible r) hm).1 (weighted_integral hϕ hu hm).1
    intro x
    apply mul_le_mul_of_nonneg_right _ (hn μ hm x)
    by_cases hx : |x| ≤ r
    · simp [cutoff,hx,hfill x ((le_div_iff₀' hl).mp hx)]
    · simp [cutoff,hx,(hu.2.1 x).1]
  have hlim : Tendsto (F l) atTop (𝓝 1) := by
    have hh := tendsto_setIntegral_of_monotone (μ := volume) (f := ϕ) (s := fun n : ℝ => Iic n)
      (fun _ => measurableSet_Iic) (fun _ _ h => Iic_subset_Iic.2 h) hϕ.2.2.1.integrableOn
    rw [iUnion_Iic,Measure.restrict_univ,hϕ.2.2.2.1] at hh
    change Tendsto (cdf ϕ) atTop (𝓝 1) at hh
    convert! ((hh.comp (tendsto_id.const_mul_atTop hl)).const_mul 2).sub_const 1 using 1 <;> norm_num [F,Function.comp_def]
  have hmass : ∃ b, r ≤ b ∧ Ehat ϕ l u ≤ F l b := by
    have htail := hu.2.2.eventually (gt_mem_nhds (by norm_num : (0:ℝ) < 1/2))
    rw [cocompact_eq_atBot_atTop,eventually_sup] at htail
    obtain ⟨a,ha'⟩ := eventually_atBot.1 htail.1
    obtain ⟨b,hb⟩ := eventually_atTop.1 htail.2
    let B := max r (max (-a) b)
    have hB := le_max_left r (max (-a) b)
    have hhalf : Ehat ϕ l u ≤ (F l B + 1)/2 := by
      rw [(weighted_integral hϕ hu hl.le).2,hi l B hl.le (hr.le.trans hB),← T4_A1_sigDens_integral hϕ hl]
      rw [← integral_add (weighted_integral hϕ (cutoff_admissible B) hl.le).1 (density_integrable hϕ hl 0),← integral_div]
      apply integral_mono (weighted_integral hϕ hu hl.le).1
        (((weighted_integral hϕ (cutoff_admissible B) hl.le).1.add (density_integrable hϕ hl 0)).div_const 2)
      intro x
      by_cases hx : |x| ≤ B
      · simpa [cutoff,hx] using (mul_le_mul_of_nonneg_right (hu.2.1 x).2 (hn l hl.le x))
      · have hu' : u x < 1/2 := by
          rcases lt_abs.mp (not_le.mp hx) with hh|hh
          · exact hb _ ((le_max_right (-a) b).trans ((le_max_right r _).trans hh.le))
          · exact ha' _ (by dsimp [B] at hh; linarith [le_max_right r (max (-a) b),le_max_left (-a) b])
        simp only [Pi.add_apply,cutoff,if_neg hx,zero_mul,zero_add]
        linarith only [mul_le_mul_of_nonneg_right hu'.le (hn l hl.le x)]
    by_cases h : 1 ≤ F l B
    · exact ⟨B,hB,by linarith⟩
    · obtain ⟨x,hx,hx'⟩ := ((eventually_ge_atTop r).and (hlim.eventually (lt_mem_nhds (show Ehat ϕ l u < 1 by linarith)))).exists
      exact ⟨x,hx,hx'.le⟩
  obtain ⟨b,hb,hble⟩ := hmass
  let S := {d : ℝ | r ≤ d ∧ Ehat ϕ l u ≤ F l d}
  have hS : IsClosed S := isClosed_Ici.inter (isClosed_le continuous_const (hcont l))
  let d := sInf S
  have hd : IsLeast S d := hS.isLeast_csInf ⟨b,hb,hble⟩ ⟨r,fun _ hh => hh.1⟩
  have hrd := hd.1.1
  have hd0 := hr.le.trans hrd
  have hEq : F l d = Ehat ϕ l u := by
    obtain ⟨e,he',heq⟩ := intermediate_value_Icc hrd (hcont l).continuousOn (show Ehat ϕ l u ∈ Icc (F l r) (F l d) from ⟨hrle l hl.le,hd.1.2⟩)
    exact (he'.2.antisymm (hd.2 ⟨he'.1,heq.ge⟩)) ▸ heq
  refine ⟨d,hd0,(he l d hl.le hd0).trans hEq,?_⟩
  intro μ hm hml
  rw [he μ d hm hd0]
  rcases hrd.eq_or_lt with h|h
  · exact h ▸ hrle μ hm
  suffices hsub : Ioo r d ⊆ {z | F μ z ≤ Ehat ϕ μ u} by
    have hh := closure_minimal hsub (isClosed_le (hcont μ) continuous_const)
    rw [closure_Ioo h.ne] at hh
    exact hh (right_mem_Icc.mpr h.le)
  intro z hz
  have hz0 := hr.trans hz.1
  have hdef : F l z < Ehat ϕ l u := lt_of_not_ge fun hge => hz.2.not_ge (hd.2 ⟨hz.1.le,hge⟩)
  have hφ : 0 < ϕ (l*z) := by
    refine (hϕ.2.1 _).lt_of_ne fun hz' => hdef.not_ge ?_
    rw [hi l z hl.le hz0.le,(weighted_integral hϕ hu hl.le).2]
    apply integral_mono (weighted_integral hϕ hu hl.le).1 (weighted_integral hϕ (cutoff_admissible z) hl.le).1
    intro x
    by_cases hx : |x| ≤ z
    · simp [cutoff,hx,mul_le_of_le_one_left (hn l hl.le x) (hu.2.1 x).2]
    · have hh := hϕ.2.2.2.2.2 (mul_nonneg hl.le hz0.le) (mul_nonneg hl.le (abs_nonneg x))
          (mul_le_mul_of_nonneg_left (not_le.mp hx).le hl.le)
      have hh' : ϕ (l*|x|) = 0 := le_antisymm (hh.trans hz'.ge) (hϕ.2.1 _)
      simp [hden,hh']
  let C := μ * ϕ (μ*z) / (l * ϕ (l*z))
  have hC : 0 ≤ C := div_nonneg (mul_nonneg hm (hϕ.2.1 _)) (mul_nonneg hl.le hφ.le)
  let Δ x := cutoff z x - u x
  have hint ν (hν : 0 ≤ ν) : Integrable (fun x => Δ x * sigDens ϕ x 0 ν) := by
    simp only [Δ,sub_mul]
    exact (weighted_integral hϕ (cutoff_admissible z) hν).1.sub (weighted_integral hϕ hu hν).1
  have hdiff ν (hν : 0 ≤ ν) : (∫ x, Δ x * sigDens ϕ x 0 ν) = F ν z - Ehat ϕ ν u := by
    rw [hi ν z hν hz0.le,(weighted_integral hϕ hu hν).2]
    simp only [Δ,sub_mul,integral_sub (weighted_integral hϕ (cutoff_admissible z) hν).1 (weighted_integral hϕ hu hν).1]
  have hloc (a b : ℝ) (ha' : r < a) (hab : a < b) :
      ϕ (l*b) * ϕ (μ*a) ≤ ϕ (μ*b) * ϕ (l*a) := by
    have hh := lemma_7 ϕ hϕ ha (l*a) (l*b) ((div_lt_iff₀' hl).1 ha') (mul_lt_mul_of_pos_left hab hl)
      (μ/l) (by linarith [div_nonneg hm hl.le]) ((div_lt_one hl).2 hml)
    simpa only [← mul_assoc,div_mul_cancel₀ _ hl.ne'] using hh
  have hh := integral_mono (hint μ hm) ((hint l hl.le).const_mul C) (fun x => show
      Δ x * sigDens ϕ x 0 μ ≤ C * (Δ x * sigDens ϕ x 0 l) by
    rw [hden,hden,mul_left_comm C]
    rcases le_or_gt (|x|) r with hx|hx
    · simp [Δ,cutoff,hx.trans hz.1.le,hfill x ((le_div_iff₀' hl).1 hx)]
    rcases lt_trichotomy (|x|) z with hlt|heq|hgt
    · apply mul_le_mul_of_nonneg_left _ (show 0 ≤ Δ x by simp [Δ,cutoff,hlt.le,(hu.2.1 x).2])
      dsimp [C]
      rw [div_mul_eq_mul_div,le_div_iff₀ (mul_pos hl hφ)]
      nlinarith only [mul_le_mul_of_nonneg_left (hloc _ _ hx hlt) (mul_nonneg hm hl.le)]
    · simp [C,heq,div_mul_cancel₀ _ (mul_pos hl hφ).ne']
    · apply mul_le_mul_of_nonpos_left _ (show Δ x ≤ 0 by simp [Δ,cutoff,hgt.not_ge,(hu.2.1 x).1])
      dsimp [C]
      rw [div_mul_eq_mul_div,div_le_iff₀ (mul_pos hl hφ)]
      nlinarith only [mul_le_mul_of_nonneg_left (hloc _ _ hz.1 hgt) (mul_nonneg hm hl.le)])
  rw [integral_const_mul,hdiff μ hm,hdiff l hl.le] at hh
  exact sub_nonpos.mp (hh.trans (mul_nonpos_of_nonneg_of_nonpos hC (sub_nonpos.mpr hdef.le)))

theorem solution (ϕ : ℝ → ℝ) (hϕ : IsSignalDensity ϕ) (ha : IncreasingElasticityAbove ϕ 1)
    (c : ℝ → ℝ) (hwp : WellPosed ϕ c) (t : ℝ → ℝ) (ht : IsAdmissible t)
    (hp : 0 < inducedPrecision ϕ c t) :
    ∃ d : ℝ, 0 ≤ d ∧ inducedPrecision ϕ c t ≤ inducedPrecision ϕ c (cutoff d) := by
  let l := inducedPrecision ϕ c t
  have h := best_of_pos hp
  change IsBestPrecision (fun μ => E ϕ μ t) c l ∧ 0 ≤ E ϕ l t - c l at h
  obtain ⟨v,hv,_,hvle,hve⟩ := symmetric_payoff ϕ hϕ t ht l hp
  obtain ⟨u,hu,hfill,hraise,hgain⟩ := fill_payoff ϕ hϕ ha v hv l hp
  obtain ⟨d,hd,he,hlo⟩ := match_filled ϕ hϕ ha l hp u hu hfill
  refine ⟨d,hd,precision_ge (hwp _ (cutoff_admissible d)) hp.le ?_ ?_⟩
  · rw [he]
    linarith [h.2]
  · intro μ hm hml
    rw [he]
    have hh := h.1.2 μ hm
    dsimp only at hh
    linarith [hlo μ hm hml,hgain μ ⟨hm,hml.le⟩,hvle μ hm]
