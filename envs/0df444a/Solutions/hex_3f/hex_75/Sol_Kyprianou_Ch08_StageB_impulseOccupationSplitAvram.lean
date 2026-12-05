-- Prove2me | solution 1 for Kyprianou.Ch08.StageB.impulseOccupationSplitAvram
-- status  : ACCEPTED   (prove)
-- author  : @WillR
-- created : 2026-12-05T13:58:40.76652+00:00
-- url     : https://prove2.me/submissions/76d8518c-c905-43f0-9f04-623966dc7650

import Definitions.hex_62.hex_23.Def_Kyprianou_Ch08_ImpulseStageRewards
import Theorems.hex_95.hex_0f.Thm_Kyprianou_Ch08_StageB_impulse_first_upper_clock_restart
import Theorems.hex_26.hex_d5.Thm_Kyprianou_Ch08_StageB_strict_ruin_clock_truncated_agrees_before_horizon
import Theorems.hex_8f.hex_af.Thm_Kyprianou_Ch08_StageB_sup_impulse_reserve_in_stage
import Theorems.hex_5c.hex_78.Thm_Kyprianou_Ch08_StageB_source_cycle_clocks_agree_avram
import Theorems.hex_93.hex_61.Thm_Kyprianou_Ch08_StageB_killedOccupationAtFirstReset
import Theorems.hex_4c.hex_2f.Thm_Kyprianou_Ch08_StageB_impulseReserveAndRuinJoint
import Theorems.hex_01.hex_44.Thm_AvramDividend_Classical_firstUpcrossing_value_eq_threshold
import Theorems.hex_f0.hex_a7.Thm_AvramDividend_Classical_firstUpcrossing_finite_attained_times_strict
import Theorems.hex_a9.hex_c8.Thm_AvramDividend_Classical_chat03_official_strict_passage_no_finite_ties
import Mathlib.Tactic.Linarith

set_option autoImplicit false
open Set MeasureTheory Kyprianou.Ch08 Kyprianou.Ch08.StageB AvramDividend.Classical
open scoped NNReal ENNReal Topology

theorem solution {Ω : Type} [m : MeasurableSpace Ω] {P : Measure Ω}
    {F : Filtration ℝ≥0 m} (A : SpectrallyNegativeLevy P F)
    (hXm : ∀ t, Measurable (A.X t))
    (q x a d c : ℝ) (hx : 0 ≤ x) (hxa : x ≤ a) (ha : 0 < a) (hd : 0 < d)
    (w : Ω) (hB : ∀ t : ℝ≥0, BddAbove {z : ℝ | ∃ s : ℝ≥0, s ≤ t ∧ z = A.X s w}) :
    let X := A.X
    let U := tauPlus (shifted X (a-x)) (a+d) w
    let L := tauMinus (shifted X (a-x)) 0 w
    let r := U.untopD (0 : ℝ≥0)
    let Y := fun s (_ : Unit) => X (r+s) w - X r w
    let K (C : ℝ≥0∞) (R : ℝ≥0 → ℝ) := ∫⁻ t : ℝ≥0,
      if (t : ℝ≥0∞) < C ∧ c ≤ R t then ENNReal.ofReal (Real.exp (-q * (t : ℝ))) else 0
      ∂positiveTimeLebesgue
    K (supImpulseRuin X x a d w) (fun t => supImpulseReserve X x a d t w) =
      K (min L U) (fun t => shifted X (a-x) t w) +
        ENNReal.ofReal (strictUpperCycleDiscount X q (a-x) (a+d) w) *
          K (supImpulseRuin Y 0 a d ()) (fun s => supImpulseReserve Y 0 a d s ()) := by
  intro X U L r Y K
  let H := supImpulseRuin X x a d w
  have hU : U = tauPlus X (x+d) w := by
    unfold U X tauPlus shifted
    congr 1
    ext j
    constructor <;> rintro ⟨s,hs,hj,ht⟩ <;> exact ⟨s,hs,hj,by linarith⟩
  have hPre (t : ℝ≥0) (ht : (t : ℝ≥0∞) < U) :
      supImpulseReserve X x a d t w = shifted X (a-x) t w := by
    have he := sup_impulse_reserve_in_stage X w x a d hd t 0 (Or.inl rfl) (by
      have ht' : (t : WithTop ℝ≥0) < U := ht
      rw [hU] at ht'
      simpa using ht')
    simpa [shifted] using he
  have hTr : min H U = min L U := by
    exact strict_ruin_clock_truncated_agrees_before_horizon (supImpulseReserve X x a d)
      (shifted X (a-x)) w U 0 hPre
  obtain ⟨hUA,hLA⟩ := source_cycle_clocks_agree_avram A (a-x) (a+d)
    (sub_nonneg.mpr hxa) (by linarith) w
  have hUA' : @Eq ℝ≥0∞ U (twoSidedExitUpTime A (x+d) w) := by
    convert hUA using 2 <;> ring
  have hLA' : @Eq ℝ≥0∞ L (twoSidedExitDownTime A (-(a-x)) w) := hLA
  have htie (he : L = U) : U = ⊤ := by
    by_contra hfin
    obtain ⟨s,hs⟩ := WithTop.ne_top_iff_exists.mp hfin
    exact chat03_official_strict_passage_no_finite_ties A w (-(a-x)) (x+d) (by linarith) s
      (hUA'.symm.trans hs.symm) (hLA'.symm.trans (he.trans hs.symm))
  have hR (t : ℝ≥0) : ContinuousWithinAt (fun s => X s w) (Ici t) t := A.rightCont w t
  have hyRC (t : ℝ≥0) : ContinuousWithinAt (fun s => Y s ()) (Ici t) t :=
    ((hR (r+t)).comp (continuous_const.add continuous_id).continuousWithinAt
      (fun _ hs => add_le_add_right (show t ≤ _ from hs) _)).sub continuousWithinAt_const
  have hyB (t : ℝ≥0) : BddAbove {z : ℝ | ∃ s : ℝ≥0, s ≤ t ∧ z = Y s ()} := by
    obtain ⟨b,hb⟩ := hB (r+t)
    exact ⟨b-X r w, by rintro _ ⟨s,hs,rfl⟩; exact sub_le_sub_right (hb ⟨r+s,add_le_add_right hs _,rfl⟩) _⟩
  have hYm : Measurable (fun s => supImpulseReserve Y 0 a d s ()) :=
    (impulseReserveAndRuinJoint Y 0 a d hd (fun _ => measurable_const) (fun _ => hyRC) (fun _ => hyB)).1.comp
      (measurable_id.prodMk measurable_const)
  have hBm : Measurable (fun s => shifted X (a-x) s w) :=
    measurable_const.add (AvramDividend.Classical.rightContinuous_measurable_sections_joint_evaluation X
      hXm A.rightCont |>.comp (measurable_id.prodMk measurable_const))
  have hAfter (t : ℝ≥0) (ht : U = (t : ℝ≥0∞)) (hu : U < L) :
      (∀ s, supImpulseReserve X x a d (t+s) w = supImpulseReserve Y 0 a d s ()) ∧
      @Eq ℝ≥0∞ H (U + (supImpulseRuin Y 0 a d () : ℝ≥0∞)) := by
    have ht' : U = (t : WithTop ℝ≥0) := ht
    have hAt : X t w = x+d :=
      firstUpcrossing_value_eq_threshold A (x+d) (by linarith) w t (ht.symm.trans hUA')
    have hNext : (t : WithTop ℝ≥0) < tauPlus X (x+(2:ℝ)*d) w := by
      by_cases hNF : tauPlus X (x+(2:ℝ)*d) w = ⊤
      · rw [hNF]; exact WithTop.coe_lt_top _
      · obtain ⟨s,hs⟩ := WithTop.ne_top_iff_exists.mp hNF
        have hh := (source_cycle_clocks_agree_avram A 0 (x+(2:ℝ)*d) le_rfl (by linarith) w).1
        have hg : @Eq ℝ≥0∞ (tauPlus X (x+(2:ℝ)*d) w) (twoSidedExitUpTime A (x+(2:ℝ)*d) w) := by
          have he : shifted A.X 0 = A.X := by funext t w; simp [shifted]
          rw [he,sub_zero] at hh
          exact hh
        have hz := firstUpcrossing_finite_attained_times_strict A w (x+d) (x+(2:ℝ)*d)
          (by linarith) (by linarith) t s (ht.symm.trans hUA') (hs.trans hg)
        rw [← hs,WithTop.coe_lt_coe,← NNReal.coe_lt_coe]
        exact hz
    have hp (s : ℝ≥0) (hst : s ≤ t) : X s w ≤ x+d := by
      rcases lt_or_eq_of_le hst with hs | rfl
      · by_cases hz : s=0
        · simp [X,hz,A.X_zero]; linarith
        · by_contra! hm
          have hA : tauPlus X (x+d) w ≤ (s : WithTop ℝ≥0) :=
            sInf_le ⟨s,pos_iff_ne_zero.mpr hz,rfl,hm⟩
          rw [← hU, ht',WithTop.coe_le_coe] at hA
          exact hs.not_ge hA
      · exact hAt.le
    obtain ⟨hR',hH⟩ := impulse_first_upper_clock_restart X w x a d ha hxa hd t
      (A.X_zero w) (hU.symm.trans ht') hNext hAt hp (by rw [← ht']; exact hu) hB
    have hr : r=t := by change (U : WithTop ℝ≥0).untopD 0 = t; rw [ht',WithTop.untopD_coe]
    have hEq : Y = (fun s (_ : Unit) => X (t+s) w - X t w) := by simp only [Y,hr]
    rw [hEq]
    exact ⟨hR',hH.trans (by rw [ht]; rfl)⟩
  have hdisc : ENNReal.ofReal (strictUpperCycleDiscount X q (a-x) (a+d) w) =
      (if U < L then ENNReal.ofReal (Real.exp (-q * ((show ℝ≥0∞ from U).toNNReal : ℝ))) else 0) := by
    by_cases hs : U < L
    · obtain ⟨t,ht⟩ := WithTop.ne_top_iff_exists.mp (hs.trans_le le_top).ne
      have hdAt : discountedAt q U = Real.exp (-q * (t : ℝ)) := by rw [← ht]; rfl
      have he : (show ℝ≥0∞ from U).toNNReal = t := by
        change @Eq ℝ≥0∞ (t : ℝ≥0∞) U at ht
        rw [← ht, ENNReal.toNNReal_coe]
      change ENNReal.ofReal (if U < L then discountedAt q U else 0) = _
      rw [if_pos hs,if_pos hs,hdAt,he]
    · change ENNReal.ofReal (if U < L then discountedAt q U else 0) = _
      rw [if_neg hs,if_neg hs,ENNReal.ofReal_zero]
  rw [hdisc]
  exact killedOccupationAtFirstReset q c _ _ _ hBm hYm H U L (supImpulseRuin Y 0 a d ())
    hTr htie hPre hAfter
