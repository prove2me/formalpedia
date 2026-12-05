-- Prove2me | solution 1 for Kyprianou.Ch08.StageB.source_strict_upper_trace_reward_factor_complete
-- status  : ACCEPTED   (prove)
-- author  : @WillR
-- created : 2026-12-05T13:54:01.08114+00:00
-- url     : https://prove2.me/submissions/03fdc91d-15c2-46b7-bfa8-879cd0dd2598

import Definitions.hex_a8.hex_dd.Def_Kyprianou_Ch08_SupImpulseRenewalCore
import Theorems.hex_dd.hex_90.Thm_Kyprianou_Ch08_StageB_source_result8_1_v2
import Theorems.hex_29.hex_7b.Thm_Kyprianou_Ch08_StageB_source_result81_filtered_avram_model
import Theorems.hex_f5.hex_69.Thm_Kyprianou_Ch08_StageB_sourceCompletedNaturalGOUFiltrationV1
import Theorems.hex_c4.hex_28.Thm_Kyprianou_Ch03_completedNaturalLevyFiltrationRightContinuous
import Theorems.hex_23.hex_96.Thm_Kyprianou_Ch08_StageB_strictPassageStoppingTimeWithPastNullSetsV1
import Theorems.hex_cd.hex_37.Thm_Kyprianou_Ch08_StageB_levy_stopped_reward_factor_on_path_trace
import Theorems.hex_79.hex_c3.Thm_AvramDividend_Classical_one_sided_limits_bddAbove_Icc
import Theorems.hex_8a.hex_af.Thm_AvramDividend_Classical_rightContinuous_measurable_sections_joint_evaluation
import Mathlib.MeasureTheory.Constructions.BorelSpace.WithTop

set_option autoImplicit false
open Set Filter Topology MeasureTheory ProbabilityTheory Kyprianou.Ch08 Kyprianou.Ch08.StageB
open scoped NNReal ENNReal Topology

private theorem discountedAtMeas (q : ℝ) : Measurable (discountedAt q : WithTop ℝ≥0 → ℝ) := by
  have hE : Measurable (fun z : WithTop ℝ≥0 => Real.exp (-q * ((z.untopD 0 : ℝ≥0) : ℝ))) :=
    Real.measurable_exp.comp (measurable_const.mul
      (measurable_coe_nnreal_real.comp (WithTop.measurable_untopD 0)))
  have hEq : discountedAt q = fun z : WithTop ℝ≥0 =>
      if z = ⊤ then 0 else Real.exp (-q * ((z.untopD 0 : ℝ≥0) : ℝ)) := by
    funext z
    cases z with
    | top => simp [discountedAt]
    | coe u => rw [if_neg (show (u : WithTop ℝ≥0) ≠ ⊤ from WithTop.coe_ne_top)]; rfl
  rw [hEq]
  exact Measurable.ite (measurableSet_singleton ⊤) measurable_const hE

theorem solution (Ω : Type) [m : MeasurableSpace Ω]
    (P : Measure Ω) [IsProbabilityMeasure P] [P.IsComplete]
    (D : SpectrallyNegativeModel Ω P) (q r₀ b : ℝ)
    (R : (ℝ≥0 → ℝ) → ℝ≥0∞)
    (hR : Measurable (fun f :
      {g : ℝ≥0 → ℝ | (∀ t, ContinuousWithinAt g (Ici t) t) ∧
        ∀ t, BddAbove {z : ℝ | ∃ s : ℝ≥0, s ≤ t ∧ z = g s}} => R f.val)) :
    let U := tauPlus (shifted D.X r₀) b
    let H := fun w => ENNReal.ofReal (strictUpperCycleDiscount D.X q r₀ b w)
    let u := fun w => (U w).untopD (0 : ℝ≥0)
    (∫⁻ w, H w * R (fun t => D.X (u w+t) w - D.X (u w) w) ∂P) =
      (∫⁻ w, H w ∂P) * ∫⁻ w, R (fun t => D.X t w) ∂P := by
  dsimp only
  obtain ⟨ψ,W,hψ,_,_,_,_,_⟩ := source_result8_1_v2 Ω P D
  obtain ⟨F,hF,_,hNull,hPast⟩ := sourceCompletedNaturalGOUFiltrationV1 Ω P D
  haveI : F.IsRightContinuous :=
    Kyprianou.Ch03.completedNaturalLevyFiltrationRightContinuous P D.X D.levy F hF
  obtain ⟨F',A,hAX,_⟩ := source_result81_filtered_avram_model Ω P D ψ hψ
  let X0 := shifted D.X r₀
  let U := tauPlus X0 b
  let Dn := tauMinus X0 0
  let N := fun t w => -X0 t w
  have hU : MeasureTheory.IsStoppingTime F U :=
    strictPassageStoppingTimeWithPastNullSetsV1 P F X0 b
      (fun t u htu => measurable_const.add (hPast t u htu)) hNull
      (D.levy.cadlag_ae.mono fun w hw t => continuousWithinAt_const.add (hw t).1)
  have hNE : Dn = tauPlus N 0 := by
    funext w
    unfold Dn tauMinus tauPlus
    congr 1
    ext s
    simp only [Set.mem_ofPred_eq,N,neg_pos]
  have hDn : MeasureTheory.IsStoppingTime F Dn := by
    rw [hNE]
    exact strictPassageStoppingTimeWithPastNullSetsV1 P F N 0
      (fun t u htu => (measurable_const.add (hPast t u htu)).neg) hNull
      (D.levy.cadlag_ae.mono fun w hw t => (continuousWithinAt_const.add (hw t).1).neg)
  let H := fun w => ENNReal.ofReal (strictUpperCycleDiscount D.X q r₀ b w)
  have hH (w : Ω) : H w = if U w < Dn w then ENNReal.ofReal (discountedAt q (U w)) else 0 := by
    simp only [H,strictUpperCycleDiscount,U,Dn,X0]
    split <;> simp
  have hHm : Measurable[hU.measurableSpace] H := by
    rw [show H = (fun w => if U w < Dn w then ENNReal.ofReal (discountedAt q (U w)) else 0) from funext hH]
    have hA := (MeasureTheory.IsStoppingTime.measurableSet_stopping_time_le hDn hU).compl
    have hA' : MeasurableSet[hU.measurableSpace] {w | U w < Dn w} := by
      simpa only [Set.compl_ofPred,not_le] using hA
    exact Measurable.ite hA' ((discountedAtMeas q).comp hU.measurable).ennreal_ofReal measurable_const
  have hHz (w : Ω) (hw : U w = ⊤) : H w = 0 := by rw [hH,hw,if_neg not_top_lt]
  have hAB (w : Ω) (t : ℝ≥0) : BddAbove {z : ℝ | ∃ s : ℝ≥0, s ≤ t ∧ z = A.X s w} := by
    have hh := AvramDividend.Classical.one_sided_limits_bddAbove_Icc (fun s => A.X s w)
      (fun s => (A.rightCont w s).tendsto) (fun s => by
        by_cases hs : 0 < s
        · exact A.leftLim w s hs
        · have he : s=0 := le_antisymm (le_of_not_gt hs) zero_le
          subst s
          have he0 : Iio (0 : ℝ≥0) = ∅ := Set.eq_empty_iff_forall_notMem.mpr
            (fun t ht => (not_lt_of_ge (zero_le : 0 ≤ t)) ht)
          exact ⟨0,by simp [he0,nhdsWithin]⟩) t
    obtain ⟨B,hB⟩ := hh
    exact ⟨B,by rintro _ ⟨s,hs,rfl⟩; exact hB ⟨⟨s,zero_le,hs⟩,rfl⟩⟩
  let r (w : Ω) := (U w).untopD (0 : ℝ≥0)
  have hr : Measurable r := (WithTop.measurable_untopD 0).comp hU.measurable'
  let S : Set (ℝ≥0 → ℝ) := {f | (∀ t, ContinuousWithinAt f (Ici t) t) ∧
    ∀ t, BddAbove {z : ℝ | ∃ s : ℝ≥0, s ≤ t ∧ z = f s}}
  let Z (w : Ω) : S := ⟨fun t => A.X t w, A.rightCont w, hAB w⟩
  let Y (w : Ω) : S := by
    refine ⟨fun t => A.X (r w+t) w - A.X (r w) w, ?_, ?_⟩
    · intro t
      exact ((A.rightCont w (r w+t)).comp (continuous_const.add continuous_id).continuousWithinAt
        (fun _ hs => add_le_add_right (show t ≤ _ from hs) _)).sub continuousWithinAt_const
    · intro t
      obtain ⟨B,hB⟩ := hAB w (r w+t)
      refine ⟨B-A.X (r w) w,?_⟩
      rintro _ ⟨s,hs,rfl⟩
      exact sub_le_sub_right (hB ⟨r w+s,add_le_add_right hs _,rfl⟩) _
  have hZm : Measurable Z := Measurable.subtype_mk (measurable_pi_lambda _ fun _ => A.adapted.measurable)
  have hJA := AvramDividend.Classical.rightContinuous_measurable_sections_joint_evaluation A.X
    (fun _ => A.adapted.measurable) A.rightCont
  have hYm : Measurable Y := Measurable.subtype_mk (measurable_pi_lambda _ fun t =>
    (hJA.comp ((hr.add_const t).prodMk measurable_id)).sub (hJA.comp (hr.prodMk measurable_id)))
  have hR' : Measurable (fun f : S => R f.val) := hR
  change (∫⁻ w, H w * R (fun t => D.X (r w+t) w - D.X (r w) w) ∂P) =
      (∫⁻ w, H w ∂P) * ∫⁻ w, R (fun t => D.X t w) ∂P
  have hYS : (fun w => H w * R (fun t => D.X (r w+t) w - D.X (r w) w)) =ᵐ[P]
      fun w => H w * R (Y w).val := hAX.mono fun w hw => by
    apply congrArg (H w * ·)
    apply congrArg R
    funext t
    change _ = A.X (r w+t) w - A.X (r w) w
    rw [hw,hw]
  have hZS : (fun w => R (Z w).val) =ᵐ[P] (fun w => R (fun t => D.X t w)) :=
    hAX.mono fun w hw => congrArg R (funext hw)
  rw [lintegral_congr_ae hYS,
    levy_stopped_reward_factor_on_path_trace P F D.X D.levy hF U hU H hHm hHz S Z Y hZm hYm
      hAX (hAX.mono fun w hw t => by simp only [Y,r,hw]) _ hR', lintegral_congr_ae hZS]
