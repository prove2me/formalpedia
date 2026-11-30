-- Prove2me | solution 1 for Kyprianou.Ch06.randomDelayedInverseStoppingTimeModification
-- status  : ACCEPTED   (prove)
-- author  : @WillR
-- created : 2026-11-29T20:58:06.76772+00:00
-- url     : https://prove2.me/submissions/be41ae30-f2b1-4f3d-9e7a-3ceddd2dcdcc

import Theorems.hex_b7.hex_61.Thm_AvramDividend_Classical_avram_p4_f15_continuousWithin_positive_rational_witness
import Definitions.hex_18.hex_26.Def_Kyprianou_Ch06_AdmissibleLocalTime
import Definitions.hex_cd.hex_69.Def_Kyprianou_Ch06_IndexedExcursion
import Mathlib.Tactic
open MeasureTheory Filter Set Kyprianou.Ch06
open scoped NNReal ENNReal Topology
set_option autoImplicit false

/-- A strict delayed inverse of a right-continuous monotone adapted clock
has a stopping-time version even in a noncomplete filtration. -/
theorem solution {Omega : Type} [MeasurableSpace Omega]
    (P : Measure Omega) (F : NNReal → MeasurableSpace Omega)
    (hF : IsFiltration F) (hR : IsRightContinuousFiltration F)
    (L : NNReal → Omega → NNReal)
    (hA : ∀ t, @Measurable Omega NNReal (F t) inferInstance (L t))
    (hp : ∀ᵐ w ∂P, Monotone (fun t => L t w) ∧
      ∀ t, ContinuousWithinAt (fun u => L u w) (Ici t) t)
    (A : Omega → WithTop NNReal) (hStop : IsStopTime F A) :
    ∃ T : Omega → WithTop NNReal, IsStopTime F T ∧
      T =ᵐ[P] fun w => if A w = ⊤ then ⊤
        else inverseLocalTime L (L ((A w).untopD 0) w) w := by
  classical
  let T (w : Omega) := sInf ((fun r : ℚ≥0 => ((r:NNReal):WithTop NNReal)) ''
    {r | ∃ q : ℚ≥0, A w < ((q:NNReal):WithTop NNReal) ∧
      (q:NNReal) < (r:NNReal) ∧ L (q:NNReal) w < L (r:NNReal) w})
  have hrat (a : WithTop NNReal) (b : NNReal) (hab : a < (b:WithTop NNReal)) :
      ∃ q : ℚ≥0, a < ((q:NNReal):WithTop NNReal) ∧ (q:NNReal) < b := by
    obtain ⟨u,hu⟩ := WithTop.ne_top_iff_exists.mp (ne_of_lt (hab.trans_le le_top))
    rw [← hu] at hab ⊢
    obtain ⟨q,h1,h2,_⟩ :=
      AvramDividend.Classical.avram_p4_f15_continuousWithin_positive_rational_witness
        (fun _ : NNReal => (1 : ℝ)) u b (WithTop.coe_lt_coe.mp hab)
        zero_lt_one continuousWithinAt_const
    exact ⟨q,WithTop.coe_lt_coe.mpr h1,h2⟩
  have hstrict (U : Omega → WithTop NNReal) (hU : IsStopTime F U)
      (t : NNReal) : @MeasurableSet Omega (F t) {w | U w < (t:WithTop NNReal)} := by
    have he : {w | U w < (t:WithTop NNReal)} = ⋃ q : ℚ≥0,
        {w | (q:NNReal) < t ∧ U w ≤ ((q:NNReal):WithTop NNReal)} := by
      ext w
      simp only [mem_ofPred_eq,mem_iUnion]
      constructor
      · intro hw
        obtain ⟨q,hq,hqt⟩ := hrat (U w) t hw
        exact ⟨q,hqt,hq.le⟩
      · rintro ⟨q,hq,hw⟩
        exact hw.trans_lt (WithTop.coe_lt_coe.mpr hq)
    rw [he]
    apply MeasurableSet.iUnion
    intro q
    by_cases hq : (q:NNReal) < t
    · simp only [hq,true_and]
      exact hF.1 hq.le _ (hU (q:NNReal))
    · simp [hq]
  have hlt (r : NNReal) (w : Omega) :
      T w < (r:WithTop NNReal) ↔ ∃ z q : ℚ≥0,
        (z:NNReal) < r ∧ A w < ((q:NNReal):WithTop NNReal) ∧
        (q:NNReal) < (z:NNReal) ∧ L (q:NNReal) w < L (z:NNReal) w := by
    constructor
    · intro ht
      obtain ⟨_,⟨z,⟨q,hq,hqz,hl⟩,rfl⟩,hz⟩ := sInf_lt_iff.mp ht
      exact ⟨z,q,WithTop.coe_lt_coe.mp hz,hq,hqz,hl⟩
    · rintro ⟨z,q,hzr,hq,hqz,hl⟩
      exact sInf_lt_iff.mpr ⟨_,⟨z,⟨q,hq,hqz,hl⟩,rfl⟩,WithTop.coe_lt_coe.mpr hzr⟩
  have hltmeas (r u : NNReal) (hru : r ≤ u) :
      @MeasurableSet Omega (F u) {w | T w < (r:WithTop NNReal)} := by
    have he : {w | T w < (r:WithTop NNReal)} = ⋃ z : ℚ≥0, ⋃ q : ℚ≥0,
        {w | (z:NNReal) < r ∧ A w < ((q:NNReal):WithTop NNReal) ∧
          (q:NNReal) < (z:NNReal) ∧ L (q:NNReal) w < L (z:NNReal) w} := by
      ext w
      simp only [mem_ofPred_eq,mem_iUnion,hlt]
    rw [he]
    apply MeasurableSet.iUnion
    intro z
    apply MeasurableSet.iUnion
    intro q
    by_cases hz : (z:NNReal) < r
    · by_cases hq : (q:NNReal) < (z:NNReal)
      · simp only [hz,hq,true_and]
        have hqu := (hq.le.trans hz.le).trans hru
        have hzu := hz.le.trans hru
        have hL : @MeasurableSet Omega (F u) {w | L (q:NNReal) w < L (z:NNReal) w} :=
          measurableSet_lt ((hA (q:NNReal)).mono (hF.1 hqu) le_rfl)
            ((hA (z:NNReal)).mono (hF.1 hzu) le_rfl)
        change @MeasurableSet Omega (F u)
          ({w | A w < ((q:NNReal):WithTop NNReal)} ∩
            {w | L (q:NNReal) w < L (z:NNReal) w})
        exact (hF.1 hqu _ (hstrict A hStop (q:NNReal))).inter hL
      · simp [hq]
    · simp [hz]
  refine ⟨T,?_,?_⟩
  ·
    intro t
    change @MeasurableSet Omega (F t) {w | T w ≤ (t:WithTop NNReal)}
    rw [hR t]
    apply MeasurableSpace.measurableSet_iInf.mpr
    intro u
    have he : {w | T w ≤ (t:WithTop NNReal)} =
        ⋂ q : ℚ≥0, {w | t < (q:NNReal) → (q:NNReal) < u.1 →
          T w < ((q:NNReal):WithTop NNReal)} := by
      ext w
      simp only [mem_ofPred_eq,mem_iInter]
      constructor
      · intro hw q htq _
        exact hw.trans_lt (WithTop.coe_lt_coe.mpr htq)
      · intro hw
        by_contra! hn
        obtain ⟨q,htq,hqu⟩ := hrat (t:WithTop NNReal) u.1 (WithTop.coe_lt_coe.mpr u.2)
        obtain ⟨v,hv,hvt⟩ := exists_between (lt_min hn (WithTop.coe_lt_coe.mpr u.2))
        obtain ⟨z,hz⟩ := WithTop.ne_top_iff_exists.mp (ne_of_lt (hvt.trans_le le_top))
        rw [← hz] at hv hvt
        obtain ⟨r,htr,hrz⟩ := hrat (t:WithTop NNReal) z hv
        have hru : (r:NNReal) < u.1 := hrz.trans (WithTop.coe_lt_coe.mp ((lt_min_iff.mp hvt).2))
        exact (not_lt_of_ge ((WithTop.coe_lt_coe.mpr hrz).trans ((lt_min_iff.mp hvt).1)).le)
          (hw r (WithTop.coe_lt_coe.mp htr) hru)
    rw [he]
    apply MeasurableSet.iInter
    intro q
    by_cases hq : t < (q:NNReal) ∧ (q:NNReal) < u.1
    · simp only [hq.1,hq.2,true_implies]
      exact hltmeas (q:NNReal) u.1 hq.2.le
    · have hfull : {w : Omega | t < (q:NNReal) → (q:NNReal) < u.1 →
          T w < ((q:NNReal):WithTop NNReal)} = univ := by
        ext w
        simp only [mem_ofPred_eq,mem_univ,iff_true]
        exact fun h1 h2 => (hq ⟨h1,h2⟩).elim
      rw [hfull]
      exact @MeasurableSet.univ Omega (F u.1)
  · filter_upwards [hp] with w hw
    by_cases htop : A w = ⊤
    · rw [if_pos htop]
      by_contra! h
      obtain ⟨v,hv⟩ := WithTop.ne_top_iff_exists.mp h
      obtain ⟨z,q,_,hq,_,_⟩ := (hlt (v+1) w).mp (by rw [← hv]; exact WithTop.coe_lt_coe.mpr (by simp))
      rw [htop] at hq
      exact (not_lt_of_ge le_top) hq
    · rw [if_neg htop]
      obtain ⟨a,ha⟩ := WithTop.ne_top_iff_exists.mp htop
      rw [← ha]
      simp only [WithTop.untopD_coe]
      have he (r : NNReal) : T w < (r:WithTop NNReal) ↔
          inverseLocalTime L (L a w) w < (r:WithTop NNReal) := by
        constructor
        · intro h
          obtain ⟨z,q,hzr,hq,_,hl⟩ := (hlt r w).mp h
          rw [← ha] at hq
          have hle := hw.1 (WithTop.coe_lt_coe.mp hq).le
          have hb : inverseLocalTime L (L a w) w ≤ ((z:NNReal):WithTop NNReal) :=
            sInf_le ⟨(z:NNReal),hle.trans_lt hl,rfl⟩
          exact hb.trans_lt (WithTop.coe_lt_coe.mpr hzr)
        · intro h
          obtain ⟨_,⟨v,hv,rfl⟩,hvr⟩ := sInf_lt_iff.mp h
          have hav : a < v := lt_of_not_ge (fun h => (not_lt_of_ge (hw.1 h)) hv)
          have hpos : 0 < (L v w:ℝ) - (L a w:ℝ) := sub_pos.mpr (by exact_mod_cast hv)
          have hc : ContinuousWithinAt (fun t => (L v w:ℝ) - (L t w:ℝ)) (Ici a) a :=
            continuousWithinAt_const.sub (continuous_subtype_val.continuousAt.comp_continuousWithinAt (hw.2 a))
          obtain ⟨q,haq,hqv,hql⟩ := AvramDividend.Classical.avram_p4_f15_continuousWithin_positive_rational_witness
            (fun t => (L v w:ℝ) - (L t w:ℝ)) a v hav hpos hc
          obtain ⟨z,hz,hzr,_⟩ := AvramDividend.Classical.avram_p4_f15_continuousWithin_positive_rational_witness
            (fun _ : NNReal => (1:ℝ)) v r (WithTop.coe_lt_coe.mp hvr)
            zero_lt_one continuousWithinAt_const
          apply (hlt r w).mpr
          refine ⟨z,q,hzr,?_,hqv.trans hz,?_⟩
          · rw [← ha]; exact WithTop.coe_lt_coe.mpr haq
          · have hl : L (q:NNReal) w < L v w := by exact_mod_cast (sub_pos.mp hql)
            exact hl.trans_le (hw.1 hz.le)
      apply le_antisymm
      · by_contra! hh
        obtain ⟨r,hr,hrt⟩ := exists_between hh
        obtain ⟨v,hv⟩ := WithTop.ne_top_iff_exists.mp (ne_of_lt (hrt.trans_le le_top))
        rw [← hv] at hr hrt
        exact (not_lt_of_ge hrt.le) ((he v).mpr hr)
      · by_contra! hh
        obtain ⟨r,hr,hrt⟩ := exists_between hh
        obtain ⟨v,hv⟩ := WithTop.ne_top_iff_exists.mp (ne_of_lt (hrt.trans_le le_top))
        rw [← hv] at hr hrt
        exact (not_lt_of_ge hrt.le) ((he v).mp hr)
