-- Prove2me | solution 1 for Kyprianou.Ch06.randomStrictDelayedContactStoppingTime
-- status  : ACCEPTED   (prove)
-- author  : @WillR
-- created : 2026-11-29T20:45:46.347538+00:00
-- url     : https://prove2.me/submissions/09ec2422-d878-43a0-ad8c-43b754d2f266

import Theorems.hex_b7.hex_61.Thm_AvramDividend_Classical_avram_p4_f15_continuousWithin_positive_rational_witness
import Definitions.hex_18.hex_26.Def_Kyprianou_Ch06_AdmissibleLocalTime
import Mathlib.Tactic
open MeasureTheory Filter Set Kyprianou.Ch06
open scoped NNReal ENNReal Topology
set_option autoImplicit false

/-- Deterministic delayed contact stopping times extend to strictly random delayed contacts. -/
theorem solution {Omega : Type} [MeasurableSpace Omega]
    (F : NNReal → MeasurableSpace Omega)
    (hF : IsFiltration F) (hR : IsRightContinuousFiltration F)
    (C : Omega → Set NNReal)
    (hC : ∀ q : NNReal, IsStopTime F (fun w =>
      sInf ((fun r : NNReal => (r : WithTop NNReal)) '' {r | q ≤ r ∧ r ∈ C w})))
    (A : Omega → WithTop NNReal) (hA : IsStopTime F A) :
    IsStopTime F (fun w => sInf ((fun r : NNReal => (r : WithTop NNReal)) ''
      {r | A w < (r : WithTop NNReal) ∧ r ∈ C w})) := by
  classical
  let T (w : Omega) := sInf ((fun r : NNReal => (r : WithTop NNReal)) ''
      {r | A w < (r : WithTop NNReal) ∧ r ∈ C w})
  let B (q : NNReal) (w : Omega) := sInf ((fun r : NNReal => (r : WithTop NNReal)) ''
      {r | q ≤ r ∧ r ∈ C w})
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
      T w < (r:WithTop NNReal) ↔ ∃ q : ℚ≥0,
        (q:NNReal) < r ∧ A w < ((q:NNReal):WithTop NNReal) ∧ B (q:NNReal) w < (r:WithTop NNReal) := by
    constructor
    · intro ht
      obtain ⟨_,⟨v,hv,rfl⟩,hvr⟩ := sInf_lt_iff.mp ht
      obtain ⟨q,hAq,hqv⟩ := hrat (A w) v hv.1
      have hB : B (q:NNReal) w ≤ (v:WithTop NNReal) := sInf_le ⟨v,⟨hqv.le,hv.2⟩,rfl⟩
      exact ⟨q,hqv.trans (WithTop.coe_lt_coe.mp hvr),hAq,hB.trans_lt hvr⟩
    · rintro ⟨q,hqr,hAq,hBq⟩
      obtain ⟨_,⟨v,hv,rfl⟩,hvr⟩ := sInf_lt_iff.mp hBq
      exact sInf_lt_iff.mpr ⟨(v:WithTop NNReal),
        ⟨v,⟨hAq.trans_le (WithTop.coe_le_coe.mpr hv.1),hv.2⟩,rfl⟩,hvr⟩
  have hltmeas (r u : NNReal) (hru : r ≤ u) :
      @MeasurableSet Omega (F u) {w | T w < (r:WithTop NNReal)} := by
    have he : {w | T w < (r:WithTop NNReal)} = ⋃ q : ℚ≥0,
        {w | (q:NNReal) < r ∧ A w < ((q:NNReal):WithTop NNReal) ∧
          B (q:NNReal) w < (r:WithTop NNReal)} := by
      ext w
      simp only [mem_ofPred_eq,mem_iUnion,hlt]
    rw [he]
    apply MeasurableSet.iUnion
    intro q
    by_cases hq : (q:NNReal) < r
    · simp only [hq,true_and]
      exact (hF.1 (hq.le.trans hru) _ (hstrict A hA (q:NNReal))).inter
        (hF.1 hru _ (hstrict (B (q:NNReal)) (hC (q:NNReal)) r))
    · simp [hq]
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
