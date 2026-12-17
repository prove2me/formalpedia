-- Prove2me | solution 1 for PrivPrivSPA.maximum_mean_and_dispersion
-- status  : ACCEPTED   (prove)
-- author  : @Shuze Chen
-- created : 2026-12-17T17:37:11.78679+00:00
-- url     : https://prove2.me/submissions/67182ccc-5aa0-48cc-8ed3-4f614363eec8

import Definitions.hex_33.hex_12.Def_PrivPrivSPA_Prior
open PrivPrivSPA MeasureTheory
private lemma at_support {N} (P : SymPrior N) {Q : (Fin N → ℝ) → Prop} (hq : ∀ᵐ v ∂P.law, Q v)
    {v} (hv : v ∈ P.pmf.support) : Q v := by
  by_contra h
  have he := measure_mono_null (Set.singleton_subset_iff.mpr (show v ∈ {w | ¬ Q w} from h)) (ae_iff.mp hq)
  exact hv ((P.pmf.toMeasure_apply_singleton v (measurableSet_singleton v)).symm.trans he)
theorem solution {N : ℕ} (hN : 2 ≤ N) (P : SymPrior N) (hp : P.MaxNondegenerate) :
    0 < P.welMax ∧ P.welMax < P.vbar ∧ (∃ v ∈ P.pmf.support, P.welMax < maxv v) ∧
      0 < ∫ v, (maxv v - P.welMax) * maxv v ∂P.law := by
  let : Nonempty (Fin N) := ⟨⟨0,by omega⟩⟩
  let : IsProbabilityMeasure P.law := by unfold SymPrior.law; infer_instance
  let g := @maxv N
  let m := P.welMax
  have hm : ∫ v, g v ∂P.law = m := rfl
  have hg : Measurable g := Measurable.iSup fun j => measurable_pi_apply j
  have hb : ∀ᵐ v ∂P.law, g v ∈ Set.Icc (0:ℝ) P.vbar := by
    have H : ∀ᵐ v ∂P.law, v ∈ P.pmf.support := ae_iff.mpr
      ((P.pmf.toMeasure_apply_eq_zero_iff P.pmf.support_countable.measurableSet.compl).mpr disjoint_compl_right)
    filter_upwards [H] with v hv
    obtain ⟨i,hi⟩ := exists_eq_ciSup_of_finite (f := v)
    change maxv v ∈ _
    rw [show maxv v = v i from hi.symm]
    exact ⟨(P.V_subset (P.support_subset _ hv i)).1, P.vbar_isGreatest.2 (P.support_subset _ hv i)⟩
  have hi : Integrable g P.law := (integrable_const P.vbar).mono' hg.aestronglyMeasurable
    (hb.mono fun _ h => (Real.norm_of_nonneg h.1).trans_le h.2)
  have hnc (c : ℝ) : ¬ ∀ᵐ v ∂P.law, g v = c := by
    obtain ⟨v,hv,w,hw,hvw⟩ := hp
    exact fun H => hvw ((at_support P H hv).trans (at_support P H hw).symm)
  have low : 0 < m := lt_of_le_of_ne (hm ▸ integral_nonneg_of_ae (hb.mono fun _ h => h.1)) (by
    intro h
    exact hnc 0 ((integral_eq_zero_iff_of_nonneg_ae (hb.mono fun _ h => h.1) hi).mp (hm.trans h.symm)))
  have hu : m ≤ P.vbar := by
    simpa [hm] using integral_mono_ae hi (integrable_const (μ := P.law) P.vbar) (hb.mono fun _ h => h.2)
  have high : m < P.vbar := lt_of_le_of_ne hu (by
    intro he
    have hzero : ∫ v, P.vbar - g v ∂P.law = 0 := by rw [integral_sub (integrable_const _) hi]; simp [hm,he]
    have H := (integral_eq_zero_iff_of_nonneg_ae (f := fun v => P.vbar - g v) (hb.mono fun _ h => sub_nonneg.mpr h.2)
      ((integrable_const _).sub hi)).mp hzero
    exact hnc P.vbar (H.mono fun v hv => (sub_eq_zero.mp hv).symm))
  have Hhigh : ∃ v ∈ P.pmf.support, m < g v := by
    by_contra! hn
    have H : ∀ᵐ v ∂P.law, v ∈ P.pmf.support := ae_iff.mpr
      ((P.pmf.toMeasure_apply_eq_zero_iff P.pmf.support_countable.measurableSet.compl).mpr disjoint_compl_right)
    have hz : ∫ v, m - g v ∂P.law = 0 := by rw [integral_sub (integrable_const _) hi]; simp [hm]
    have H' := (integral_eq_zero_iff_of_nonneg_ae (f := fun v => m - g v) (H.mono fun v h => sub_nonneg.mpr (hn v h))
      ((integrable_const _).sub hi)).mp hz
    exact hnc m (H'.mono fun v h => (sub_eq_zero.mp h).symm)
  refine ⟨low,high,Hhigh,?_⟩
  have hbd : P.vbar ≤ 1 := (P.V_subset P.vbar_isGreatest.1).2
  have hsqi : Integrable (fun v => (g v - m)^2) P.law := by
    apply (integrable_const (1:ℝ)).mono' ((hg.sub measurable_const).pow_const 2).aestronglyMeasurable
    filter_upwards [hb] with v hv
    change |(g v-m)^2| ≤ 1
    rw [abs_of_nonneg (sq_nonneg _)]
    exact (sq_le_one_iff_abs_le_one _).mpr (abs_le.mpr ⟨by linarith [hv.1],by linarith [hv.2]⟩)
  have hs : 0 < ∫ v, (g v - m)^2 ∂P.law := by
    refine lt_of_le_of_ne (integral_nonneg fun _ => sq_nonneg _) ?_
    intro h
    have H := (integral_eq_zero_iff_of_nonneg (fun _ => sq_nonneg _) hsqi).mp h.symm
    apply hnc m
    filter_upwards [H] with v hv
    change (g v - m)^2 = 0 at hv
    nlinarith
  change 0 < ∫ v, (g v-m)*g v ∂P.law
  convert hs using 1
  calc
    _ = ∫ v, (g v-m)^2 + (g v-m)*m ∂P.law := by apply integral_congr_ae; filter_upwards with v; ring
    _ = _ := by
      rw [integral_add (g := fun v => (g v-m)*m) hsqi ((hi.sub (integrable_const _)).mul_const _),integral_mul_const,
        integral_sub hi (integrable_const _)]
      simp [hm]
