-- Prove2me | solution 1 for Kyprianou.Ch08.StageB.source_impulse_stage_recurrence_complete
-- status  : ACCEPTED   (prove)
-- author  : @WillR
-- created : 2026-12-05T13:53:39.984134+00:00
-- url     : https://prove2.me/submissions/f167dd38-a9b9-47df-928b-602772cf2099

import Definitions.hex_62.hex_23.Def_Kyprianou_Ch08_ImpulseStageRewards
import Theorems.hex_dd.hex_90.Thm_Kyprianou_Ch08_StageB_source_result8_1_v2
import Theorems.hex_29.hex_7b.Thm_Kyprianou_Ch08_StageB_source_result81_filtered_avram_model
import Theorems.hex_f5.hex_69.Thm_Kyprianou_Ch08_StageB_sourceCompletedNaturalGOUFiltrationV1
import Theorems.hex_c4.hex_28.Thm_Kyprianou_Ch03_completedNaturalLevyFiltrationRightContinuous
import Theorems.hex_23.hex_96.Thm_Kyprianou_Ch08_StageB_strictPassageStoppingTimeWithPastNullSetsV1
import Theorems.hex_cd.hex_37.Thm_Kyprianou_Ch08_StageB_levy_stopped_reward_factor_on_path_trace
import Theorems.hex_77.hex_1e.Thm_Kyprianou_Ch08_StageB_sup_impulse_stage_reward_measurable
import Theorems.hex_bf.hex_b7.Thm_Kyprianou_Ch08_StageB_impulse_stage_cycle_law_avram
import Theorems.hex_79.hex_c3.Thm_AvramDividend_Classical_one_sided_limits_bddAbove_Icc
import Theorems.hex_8a.hex_af.Thm_AvramDividend_Classical_rightContinuous_measurable_sections_joint_evaluation
import Mathlib.MeasureTheory.Constructions.BorelSpace.WithTop
import Mathlib.Tactic.Linarith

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
    (D : SpectrallyNegativeModel Ω P) (q θ x a d : ℝ)
    (hx : 0 ≤ x) (hxa : x ≤ a) (ha : 0 < a) (hd : 0 < d) :
    let E := ENNReal.ofReal (Real.exp (-θ*a))
    let p := ∫⁻ w, ENNReal.ofReal (strictUpperCycleDiscount D.X q (a-x) (a+d) w) ∂P
    let L := ∫⁻ w, ENNReal.ofReal (strictDownTiltedCyclePayoff D.X q θ (a-x) (a+d) w) ∂P
    (∫⁻ w, impulseStageReward D.X q θ x a d 0 w ∂P) = E * L ∧
    ∀ n : ℕ, (∫⁻ w, impulseStageReward D.X q θ x a d (n+1) w ∂P) =
      p * ∫⁻ w, impulseStageReward D.X q θ 0 a d n w ∂P := by
  intro E p L
  obtain ⟨ψ,W,hψ,_,_,_,_,_⟩ := source_result8_1_v2 Ω P D
  obtain ⟨F,hF,_,hNull,hPast⟩ := sourceCompletedNaturalGOUFiltrationV1 Ω P D
  haveI : F.IsRightContinuous :=
    Kyprianou.Ch03.completedNaturalLevyFiltrationRightContinuous P D.X D.levy F hF
  obtain ⟨F',A,hAX,_⟩ := source_result81_filtered_avram_model Ω P D ψ hψ
  let X0 := shifted D.X (a-x)
  let U := tauPlus X0 (a+d)
  let Dn := tauMinus X0 0
  let N := fun t w => -X0 t w
  have hU : MeasureTheory.IsStoppingTime F U :=
    strictPassageStoppingTimeWithPastNullSetsV1 P F X0 (a+d)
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
  let H := fun w => ENNReal.ofReal (strictUpperCycleDiscount D.X q (a-x) (a+d) w)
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
  let B : ℝ≥0 → S → ℝ := fun t f => f.val t
  have hBm (t : ℝ≥0) : Measurable (B t) := (measurable_pi_apply t).comp measurable_subtype_coe
  have hBR (n : ℕ) : Measurable (impulseStageReward B q θ 0 a d n) :=
    sup_impulse_stage_reward_measurable B q θ 0 a d hd hBm (fun f => f.property.1)
      (fun f => f.property.2) n
  let Path := fun (g : ℝ≥0 → ℝ) (t : ℝ≥0) (_ : Unit) => g t
  have h0 (w : Ω) (hw : ∀ t, A.X t w = D.X t w) :
    impulseStageReward D.X q θ x a d 0 w = E *
      ENNReal.ofReal (strictDownTiltedCyclePayoff D.X q θ (a-x) (a+d) w) := by
    let R0 := fun g => impulseStageReward (Path g) q θ x a d 0 ()
    let L0 := fun g => ENNReal.ofReal (strictDownTiltedCyclePayoff (Path g) q θ (a-x) (a+d) ())
    have hh : R0 (fun t => A.X t w) = E * L0 (fun t => A.X t w) :=
      (impulse_stage_cycle_law_avram A q θ x a d hx hxa ha hd w (hAB w)).1
    rw [funext hw] at hh
    exact hh
  refine ⟨?_, fun n => ?_⟩
  · rw [lintegral_congr_ae (hAX.mono h0), lintegral_const_mul' _ _ ENNReal.ofReal_ne_top]
  · have hₙ (w : Ω) (hw : ∀ t, A.X t w = D.X t w) :
        impulseStageReward D.X q θ x a d (n+1) w =
          H w * impulseStageReward B q θ 0 a d n (Y w) := by
      let V := fun g => impulseStageReward (Path g) q θ x a d (n+1) ()
      let H0 := fun g => ENNReal.ofReal (strictUpperCycleDiscount (Path g) q (a-x) (a+d) ())
      let Rn := fun g => impulseStageReward (Path g) q θ 0 a d n ()
      let u := fun g => (tauPlus (shifted (Path g) (a-x)) (a+d) ()).untopD (0 : ℝ≥0)
      let Shift := fun (g : ℝ≥0 → ℝ) t => g (u g+t) - g (u g)
      have hh : V (fun t => A.X t w) =
          H0 (fun t => A.X t w) * Rn (Shift (fun t => A.X t w)) :=
        (impulse_stage_cycle_law_avram A q θ x a d hx hxa ha hd w (hAB w)).2 n
      rw [funext hw] at hh
      change V (fun t => D.X t w) = H0 (fun t => D.X t w) * Rn (↑(Y w))
      have hY : (Y w : ℝ≥0 → ℝ) = Shift (fun t => D.X t w) := by
        funext t
        change A.X (r w+t) w - A.X (r w) w = D.X (r w+t) w - D.X (r w) w
        rw [hw,hw]
      rw [hY]
      exact hh
    have hZeq : (fun w => impulseStageReward B q θ 0 a d n (Z w)) =ᵐ[P]
        impulseStageReward D.X q θ 0 a d n := hAX.mono fun w hw => by
      let Rn := fun g => impulseStageReward (Path g) q θ 0 a d n ()
      change Rn (fun t => A.X t w) = Rn (fun t => D.X t w)
      rw [funext hw]
    rw [lintegral_congr_ae (hAX.mono hₙ),
      levy_stopped_reward_factor_on_path_trace P F D.X D.levy hF U hU H hHm hHz S Z Y hZm hYm
        hAX (hAX.mono fun w hw t => by simp only [Y,r,hw]) _ (hBR n), lintegral_congr_ae hZeq]
