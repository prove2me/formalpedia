-- Prove2me | solution 1 for KLP2012.Bridges.pathwiseCapFunctional
-- status  : ACCEPTED   (prove)
-- author  : @WillR
-- created : 2026-12-13T17:51:09.552682+00:00
-- url     : https://prove2.me/submissions/9d7c59d8-7ead-48a4-aa23-3f74f0e193c9

import Mathlib
import Definitions.hex_13.hex_2a.Def_RefractedLevy2010_Model
open MeasureTheory Set Filter RefractedLevy2010
open scoped NNReal ENNReal Topology
noncomputable section
set_option autoImplicit false

private def rationalPathLower (Y : ℝ≥0 → ℝ) (b : ℝ) : ℝ≥0∞ :=
  ⨅ r : ℚ, if 0 < r ∧ Y (r:ℝ).toNNReal < b then ENNReal.ofReal r else ⊤

private theorem rationalMain :
    Measurable (fun p : ℝ×(ℝ≥0 → ℝ)=>rationalPathLower p.2 p.1) ∧
    ∀ (Y : ℝ≥0 → ℝ) (b : ℝ),
      (∀ t,ContinuousWithinAt Y (Ici t) t) →
      rationalPathLower Y b = lower (fun t (_ : Unit)=>Y t) b () := by
  constructor
  · classical
    unfold rationalPathLower
    apply Measurable.iInf
    intro r
    apply measurable_const.ite _ measurable_const
    by_cases hr : 0 < r
    · simp only [hr,true_and]
      exact measurableSet_lt ((measurable_pi_apply (r:ℝ).toNNReal).comp measurable_snd) measurable_fst
    · simp [hr]
  · intro Y b hY
    classical
    apply le_antisymm
    · unfold lower
      apply le_iInf
      intro t
      apply le_iInf
      intro ht
      by_contra! h
      obtain ⟨u,hu,hu'⟩ := exists_between h
      have huT : u≠⊤ := hu'.ne_top
      lift u to ℝ≥0 using huT with U hU
      have htu : t < U := ENNReal.coe_lt_coe.mp hu
      have hh := (hY t).eventually (Iio_mem_nhds ht.2)
      have hh' : {z | Y z < b} ∈ 𝓝[Ici t] t := hh
      obtain ⟨ε,hε,hB⟩ := Metric.mem_nhdsWithin_iff.mp hh'
      let A : ℝ := min (U:ℝ) ((t:ℝ)+ε)
      have hA : (t:ℝ) < A := lt_min (NNReal.coe_lt_coe.mpr htu) (lt_add_of_pos_right _ hε)
      obtain ⟨r,hr,hR⟩ := exists_rat_btwn hA
      have hrp : 0 < (r:ℝ) := t.2.trans_lt hr
      have hrr : 0 < r := by exact_mod_cast hrp
      have heq : ((((r:ℝ).toNNReal):ℝ≥0∞))=ENNReal.ofReal r := rfl
      have hrt : t ≤ (r:ℝ).toNNReal := by
        apply NNReal.coe_le_coe.mp
        simpa only [Real.coe_toNNReal _ hrp.le] using hr.le
      have hb' : Y (r:ℝ).toNNReal < b := by
        apply hB
        refine ⟨?_,mem_Ici.mpr hrt⟩
        rw [Metric.mem_ball,NNReal.dist_eq,Real.coe_toNNReal _ hrp.le,abs_of_pos (sub_pos.mpr hr)]
        exact by linarith [hR.trans_le (show A ≤ (t:ℝ)+ε from min_le_right _ _)]
      have hlow : rationalPathLower Y b ≤ ENNReal.ofReal r := by
        unfold rationalPathLower
        exact (iInf_le _ r).trans_eq (if_pos ⟨hrr,hb'⟩)
      apply hu'.not_ge
      have hle : (r:ℝ).toNNReal ≤ U := by
        apply NNReal.coe_le_coe.mp
        rw [Real.coe_toNNReal _ hrp.le]
        exact hR.le.trans (min_le_left _ _)
      exact (ENNReal.coe_le_coe.mpr hle).trans' (heq.symm ▸ hlow)
    · unfold rationalPathLower
      apply le_iInf
      intro r
      split_ifs with hr
      · have h : 0 < (r:ℝ) := by exact_mod_cast hr.1
        have ht : 0 < (r:ℝ).toNNReal := Real.toNNReal_pos.mpr h
        unfold lower
        exact (iInf_le _ (r:ℝ).toNNReal).trans (iInf_le _ ⟨ht,hr.2⟩)
      · exact le_top

private def rclock (δ : ℝ) (z : ℝ) (w : ℝ≥0 → ℝ) : ℝ≥0∞ :=
  ⨅ r : ℚ, if 0 < r ∧ z+w (r:ℝ).toNNReal-δ*(r:ℝ).toNNReal < 0 then ENNReal.ofReal r else ⊤

theorem solution (δ q : ℝ) (hδ : 0≤δ) (hq : 0<q) :
    ∃ F : ℝ × (ℝ≥0 → ℝ) → ℝ, Measurable F ∧
      (∀ p, 0≤F p ∧ F p≤δ/q) ∧ (∀ w,Monotone (fun z=>F (z,w))) ∧
      (∀ z w, (∀ s,ContinuousWithinAt w (Ici s) s) →
        F (z,w) = ∫ t in {t : ℝ | 0≤t ∧ ENNReal.ofReal t <
          lower (fun u (_ : Unit)=>z+w u-δ*(u:ℝ)) 0 ()},Real.exp (-q*t)*δ) := by
  classical
  have hrat (z : ℝ) (w : ℝ≥0 → ℝ) (h : ∀ s,ContinuousWithinAt w (Ici s) s) :
      rclock δ z w = lower (fun t (_ : Unit)=>z+w t-δ*(t:ℝ)) 0 () := by
    have hh (s : ℝ≥0) : ContinuousWithinAt (fun t=>z+w t-δ*(t:ℝ)) (Ici s) s :=
      (continuousWithinAt_const.add (h s)).sub ((continuous_const.mul NNReal.continuous_coe).continuousWithinAt)
    have E := rationalMain.2 (fun t=>z+w t-δ*(t:ℝ)) 0 hh
    exact E
  let K (p : (ℝ×(ℝ≥0 → ℝ))×ℝ) :=
    if 0≤p.2 ∧ ENNReal.ofReal p.2<rclock δ p.1.1 p.1.2 then Real.exp (-q*p.2)*δ else 0
  let F (p : ℝ×(ℝ≥0 → ℝ)) := ∫ t,K (p,t)
  have hrm : Measurable (fun p : ℝ×(ℝ≥0 → ℝ)=>rclock δ p.1 p.2) := by
    unfold rclock
    apply Measurable.iInf
    intro r
    by_cases H : 0<r
    · simp only [H,true_and]
      apply measurable_const.ite _ measurable_const
      have he : Measurable (fun p : ℝ × (ℝ≥0 → ℝ) => p.2 (r:ℝ).toNNReal) := (measurable_pi_apply (r:ℝ).toNNReal).comp measurable_snd
      have hm : Measurable (fun p : ℝ × (ℝ≥0 → ℝ) => p.1+p.2 (r:ℝ).toNNReal-δ*((r:ℝ).toNNReal:ℝ)) := (measurable_fst.add he).sub measurable_const
      exact measurableSet_lt hm measurable_const
    · simp [H]
  have hRm (w : ℝ≥0 → ℝ) : Monotone (fun z=>rclock δ z w) := by
    intro z y hzy
    unfold rclock
    apply iInf_mono
    intro r
    split_ifs with hZ hY hY
    · exact le_rfl
    · exact le_top
    · exfalso
      exact hZ ⟨hY.1, by linarith [hY.2]⟩
    · exact le_rfl
  have hK : Measurable K := by
    apply Measurable.ite
    · exact (measurableSet_le measurable_const measurable_snd).inter
        (measurableSet_lt (ENNReal.measurable_ofReal.comp measurable_snd) (hrm.comp measurable_fst))
    · exact ((measurable_const.mul measurable_snd).exp).mul measurable_const
    · exact measurable_const
  let D (t : ℝ) := (Ici 0).indicator (fun u=>Real.exp (-q*u)*δ) t
  have hDI : Integrable D volume := by
    apply (integrable_indicator_iff measurableSet_Ici).2
    rw [IntegrableOn,←restrict_Ioi_eq_restrict_Ici]
    exact (integrableOn_exp_mul_Ioi (neg_neg_of_pos hq) 0).mul_const δ
  have hDn (t : ℝ) : 0≤D t := indicator_nonneg (fun u _=>mul_nonneg (Real.exp_nonneg _) hδ) _
  have hDK (p : ℝ×(ℝ≥0 → ℝ)) (t : ℝ) : 0≤K (p,t) ∧ K (p,t)≤D t := by
    by_cases ht : t≥0
    · rw [show D t=Real.exp (-q*t)*δ from indicator_of_mem (mem_Ici.mpr ht) _]
      dsimp only [K]; split_ifs
      · exact ⟨mul_nonneg (Real.exp_nonneg _) hδ,le_rfl⟩
      · exact ⟨le_rfl,mul_nonneg (Real.exp_nonneg _) hδ⟩
    · simp [D,K,ht]
  have hKI (p : ℝ×(ℝ≥0 → ℝ)) : Integrable (fun t=>K (p,t)) volume := by
    apply hDI.mono' (hK.comp (measurable_const.prodMk measurable_id)).aestronglyMeasurable
    exact ae_of_all _ (fun t=>by change ‖K (p,t)‖≤D t; rw [Real.norm_eq_abs,abs_of_nonneg (hDK p t).1]; exact (hDK p t).2)
  have hDval : (∫ t,D t)=δ/q := by
    unfold D
    rw [integral_indicator measurableSet_Ici,←restrict_Ioi_eq_restrict_Ici,integral_mul_const,integral_exp_mul_Ioi (neg_neg_of_pos hq)]
    simp only [mul_zero,Real.exp_zero]
    ring
  refine ⟨F,hK.stronglyMeasurable.integral_prod_right'.measurable,?_,?_,?_⟩
  · intro p
    exact ⟨integral_nonneg (fun t=>(hDK p t).1), (integral_mono (hKI p) hDI (fun t=>(hDK p t).2)).trans_eq hDval⟩
  · intro w z y hzy
    apply integral_mono (hKI (z,w)) (hKI (y,w))
    intro t
    dsimp only [K]
    split_ifs with hZ hY hY
    · exact le_rfl
    · exfalso; exact hY ⟨hZ.1,hZ.2.trans_le (hRm w hzy)⟩
    · exact mul_nonneg (Real.exp_nonneg _) hδ
    · exact le_rfl
  · intro z w hr
    have hS : MeasurableSet {t : ℝ | 0≤t ∧ ENNReal.ofReal t<lower (fun u (_ : Unit)=>z+w u-δ*(u:ℝ)) 0 ()} :=
      (measurableSet_le measurable_const measurable_id).inter (measurableSet_lt ENNReal.measurable_ofReal measurable_const)
    rw [←integral_indicator hS]
    apply integral_congr_ae
    filter_upwards [] with t
    dsimp only [K,F]
    rw [hrat z w hr]
    rw [indicator_apply]
    rfl
