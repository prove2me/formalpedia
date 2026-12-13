-- Prove2me | solution 1 for RefractedLevy2010.Bridges.twoClockUpperPayoffLimit
-- status  : ACCEPTED   (prove)
-- author  : @WillR
-- created : 2026-12-13T14:41:46.397932+00:00
-- url     : https://prove2.me/submissions/a92595db-7853-41f9-ade2-b7e6b3f5458e

import Mathlib
import Definitions.hex_13.hex_2a.Def_RefractedLevy2010_Model

open MeasureTheory Set Filter RefractedLevy2010
open scoped Topology ENNReal NNReal
noncomputable section

theorem solution {Ω : Type*} [MeasurableSpace Ω] (P : Measure Ω) [IsProbabilityMeasure P]
    (q : ℝ) (hq : 0<q)
    (T S : Ω → ℝ≥0∞) (Tn Sn : ℕ → Ω → ℝ≥0∞)
    (hTm : Measurable T) (hSm : Measurable S)
    (hTnm : ∀ n,Measurable (Tn n)) (hSnm : ∀ n,Measurable (Sn n))
    (hT : ∀ᵐ ω ∂P,Tendsto (fun n => Tn n ω) atTop (𝓝 (T ω)))
    (hS : ∀ᵐ ω ∂P,Tendsto (fun n => Sn n ω) atTop (𝓝 (S ω)))
    (hTie : ∀ᵐ ω ∂P,T ω=S ω → T ω=⊤) :
    Tendsto (fun n => exitValue P q (Tn n) {ω | Tn n ω<Sn n ω}) atTop
      (𝓝 (exitValue P q T {ω | T ω<S ω})) := by
  let g (t : ℝ≥0∞) := if t<⊤ then Real.exp (-q*t.toReal) else 0
  let f (V R : Ω → ℝ≥0∞) (ω : Ω) := if V ω<R ω then g (V ω) else 0
  have hgm : Measurable g := ((measurable_const.mul measurable_id.ennreal_toReal).exp).ite
    (measurableSet_lt measurable_id measurable_const) measurable_const
  have hfm (V R : Ω → ℝ≥0∞) (hV : Measurable V) (hR : Measurable R) : Measurable (f V R) :=
    (hgm.comp hV).ite (measurableSet_lt hV hR) measurable_const
  have hgb (t : ℝ≥0∞) : 0 ≤ g t ∧ g t ≤ 1 := by
    dsimp [g]
    split_ifs with h
    · exact ⟨Real.exp_nonneg _,Real.exp_le_one_iff.mpr
        (mul_nonpos_of_nonpos_of_nonneg (neg_nonpos.mpr hq.le) ENNReal.toReal_nonneg)⟩
    · exact ⟨le_rfl,zero_le_one⟩
  have hEq (V R : Ω → ℝ≥0∞) : exitValue P q V {ω | V ω<R ω} = ∫ ω,f V R ω ∂P := by
    unfold exitValue
    apply integral_congr_ae
    apply ae_of_all
    intro ω
    dsimp only [mem_setOf_eq,f,g]
    split_ifs <;> simp_all
  simp_rw [hEq]
  apply tendsto_integral_of_dominated_convergence (fun _ => (1:ℝ))
    (fun n => (hfm _ _ (hTnm n) (hSnm n)).aestronglyMeasurable)
  · exact integrable_const _
  · exact fun n => Eventually.of_forall fun ω => by
      dsimp only [f]
      split_ifs
      · simpa only [Real.norm_eq_abs,abs_of_nonneg (hgb _).1] using (hgb (Tn n ω)).2
      · simp
  · filter_upwards [hT,hS,hTie] with ω h₁ h₂ h₃
    by_cases hTop : T ω=⊤
    · have hGtop : Tendsto (fun n => g (Tn n ω)) atTop (𝓝 0) := by
        rw [Metric.tendsto_nhds]
        intro e he
        obtain ⟨v,hv,hExp⟩ :=
          ((eventually_gt_atTop (0:ℝ)).and ((tendsto_order.mp
            (Real.tendsto_exp_atBot.comp (tendsto_id.const_mul_atTop_of_neg (by linarith : -q<0)))).2 e he)).exists
        have hv' : ENNReal.ofReal v < ⊤ := ENNReal.ofReal_lt_top
        have hT' := (tendsto_order.mp (hTop ▸ h₁)).1 _ hv'
        filter_upwards [hT'] with n hn
        rw [Real.dist_eq,sub_zero,abs_of_nonneg (hgb _).1]
        by_cases hFin : Tn n ω < ⊤
        · rw [show g (Tn n ω)=Real.exp (-q*(Tn n ω).toReal) from if_pos hFin]
          have hN := (ENNReal.toReal_lt_toReal hv'.ne hFin.ne).mpr hn
          rw [ENNReal.toReal_ofReal hv.le] at hN
          exact (Real.exp_le_exp.mpr (mul_le_mul_of_nonpos_left hN.le (neg_nonpos.mpr hq.le))).trans_lt hExp
        · simpa only [g,if_neg hFin] using he
      have H : f T S ω=0 := by simp [f,hTop]
      rw [H]
      refine squeeze_zero (fun n => ?_) (fun n => ?_) hGtop
      · dsimp only [f]; split_ifs
        · exact (hgb _).1
        · exact le_rfl
      · dsimp only [f]; split_ifs
        · exact le_rfl
        · exact (hgb _).1
    · have hNe : T ω≠S ω := fun h => hTop (h₃ h)
      rcases lt_or_gt_of_ne hNe with h | h
      · have H := h₁.eventually_lt h₂ h
        have hFn := (tendsto_order.mp h₁).2 ⊤ (lt_top_iff_ne_top.mpr hTop)
        have hExp := ((ENNReal.tendsto_toReal hTop).comp h₁).const_mul (-q)
        have hG : Tendsto (fun n => Real.exp (-q*(Tn n ω).toReal)) atTop
            (𝓝 (Real.exp (-q*(T ω).toReal))) := Real.continuous_exp.continuousAt.tendsto.comp hExp
        simpa only [f,g,if_pos h,if_pos (lt_top_iff_ne_top.mpr hTop)] using
          hG.congr' (by
            filter_upwards [H,hFn] with n hn hfn
            simp only [f,g,if_pos hn,if_pos hfn])
      · have H := h₂.eventually_lt h₁ h
        rw [show f T S ω=0 from if_neg h.not_gt]
        refine tendsto_const_nhds.congr' ?_
        filter_upwards [H] with n hn
        exact (if_neg hn.not_gt).symm
