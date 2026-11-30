-- Prove2me | solution 1 for Kyprianou.Ch06.stoppingVersionFromRationalCuts
-- status  : ACCEPTED   (prove)
-- author  : @WillR
-- created : 2026-11-29T22:54:45.51337+00:00
-- url     : https://prove2.me/submissions/fdb48554-ef08-4624-8c69-50842533c616

import Theorems.hex_b7.hex_61.Thm_AvramDividend_Classical_avram_p4_f15_continuousWithin_positive_rational_witness
import Definitions.hex_cd.hex_69.Def_Kyprianou_Ch06_IndexedExcursion
import Definitions.hex_18.hex_26.Def_Kyprianou_Ch06_AdmissibleLocalTime
import Mathlib.Topology.Instances.NNReal.Lemmas
open MeasureTheory Filter Set
open scoped NNReal ENNReal Topology
open Kyprianou.Ch06
set_option autoImplicit false

/-- Rational observable cuts give a stopping-time version. -/
theorem solution {Omega : Type} [MeasurableSpace Omega]
    (P : Measure Omega) (F : NNReal → MeasurableSpace Omega)
    (V : Omega → WithTop NNReal)
    (hF : IsFiltration F) (hR : IsRightContinuousFiltration F)
    (E : ℚ≥0 → Set Omega)
    (hE : ∀ q : ℚ≥0, @MeasurableSet Omega (F (q:NNReal)) (E q))
    (hEeq : ∀ q : ℚ≥0, {w | V w ≤ ((q:NNReal):WithTop NNReal)} =ᵐ[P] E q) :
    ∃ T : Omega → WithTop NNReal, IsStopTime F T ∧ T =ᵐ[P] V := by
  let T (w : Omega) := sInf ((fun q : ℚ≥0 => ((q:NNReal):WithTop NNReal)) ''
      {q | w ∈ E q})
  have hlt (r : NNReal) (w : Omega) :
      T w < (r:WithTop NNReal) ↔ ∃ q : ℚ≥0, (q:NNReal) < r ∧ w ∈ E q := by
    unfold T
    constructor
    · intro h
      obtain ⟨_,⟨q,hq,rfl⟩,hqr⟩ := sInf_lt_iff.mp h
      exact ⟨q,WithTop.coe_lt_coe.mp hqr,hq⟩
    · rintro ⟨q,hqr,hq⟩
      exact (sInf_le (show ((q:NNReal):WithTop NNReal) ∈ ((fun q : ℚ≥0 => ((q:NNReal):WithTop NNReal)) '' {q | w ∈ E q}) from ⟨q,hq,rfl⟩)).trans_lt
        (WithTop.coe_lt_coe.mpr hqr)
  have hltmeas (r u : NNReal) (hru : r ≤ u) :
      @MeasurableSet Omega (F u) {w | T w < (r : WithTop NNReal)} := by
    have he : {w | T w < (r:WithTop NNReal)} =
        ⋃ q : ℚ≥0, {w | (q:NNReal) < r ∧ w ∈ E q} := by
      ext w
      simp only [Set.mem_ofPred_eq,Set.mem_iUnion,hlt]
    rw [he]
    apply MeasurableSet.iUnion
    intro q
    by_cases hq : (q:NNReal) < r
    · simp only [hq,true_and]
      exact hF.1 (hq.le.trans hru) _ (hE q)
    · simp [hq]
  have hstop : IsStopTime F T := by
    intro t
    rw [hR t]
    apply MeasurableSpace.measurableSet_iInf.mpr
    intro u
    have he : {w | T w ≤ (t : WithTop NNReal)} =
        ⋂ q : ℚ≥0, {w | t < (q : NNReal) → (q : NNReal) < u.1 →
          T w < ((q : NNReal) : WithTop NNReal)} := by
      ext w
      simp only [Set.mem_ofPred_eq,Set.mem_iInter]
      constructor
      · intro hw q htq hqu
        exact hw.trans_lt (WithTop.coe_lt_coe.mpr htq)
      · intro hw
        by_contra! hn
        have hu : (t : WithTop NNReal) < (u.1 : WithTop NNReal) :=
          WithTop.coe_lt_coe.mpr u.2
        obtain ⟨v,hv,hvlt⟩ := exists_between (lt_min hn hu)
        have hvtop : v ≠ ⊤ := ne_of_lt (hvlt.trans_le le_top)
        obtain ⟨r,rfl⟩ := WithTop.ne_top_iff_exists.mp hvtop
        obtain ⟨q,htq,hqr,_⟩ :=
          AvramDividend.Classical.avram_p4_f15_continuousWithin_positive_rational_witness
            (fun _ : NNReal => (1 : Real)) t r (WithTop.coe_lt_coe.mp hv)
            zero_lt_one continuousWithinAt_const
        have hqu : (q : NNReal) < u.1 :=
          hqr.trans (WithTop.coe_lt_coe.mp (lt_min_iff.mp hvlt).2)
        exact (not_lt_of_gt ((WithTop.coe_lt_coe.mpr hqr).trans
          (lt_min_iff.mp hvlt).1)) (hw q htq hqu)
    rw [he]
    apply MeasurableSet.iInter
    intro q
    by_cases hq : t < (q : NNReal) ∧ (q : NNReal) < u.1
    · simp only [hq.1,hq.2,true_implies]
      exact hltmeas (q : NNReal) u.1 hq.2.le
    · have he : {w : Omega | t < (q : NNReal) → (q : NNReal) < u.1 →
          T w < ((q : NNReal) : WithTop NNReal)} = univ := by
        ext w
        simp only [Set.mem_ofPred_eq,Set.mem_univ,iff_true]
        exact fun h1 h2 => (hq ⟨h1,h2⟩).elim
      rw [he]
      exact @MeasurableSet.univ Omega (F u.1)
  refine ⟨T,hstop,?_⟩
  filter_upwards [ae_all_iff.mpr hEeq] with w hw
  apply le_antisymm
  · by_contra! hn
    obtain ⟨r,hr,hrT⟩ := exists_between hn
    have hrtop : r ≠ ⊤ := ne_of_lt (hrT.trans_le le_top)
    obtain ⟨u,rfl⟩ := WithTop.ne_top_iff_exists.mp hrtop
    have hvtop : V w ≠ ⊤ := ne_of_lt (hr.trans_le le_top)
    obtain ⟨v,hv⟩ := WithTop.ne_top_iff_exists.mp hvtop
    have hvu : v < u := WithTop.coe_lt_coe.mp (hv ▸ hr)
    obtain ⟨q,hvq,hqu,_⟩ :=
      AvramDividend.Classical.avram_p4_f15_continuousWithin_positive_rational_witness
        (fun _ : NNReal => (1 : Real)) v u hvu zero_lt_one continuousWithinAt_const
    have hmem : w ∈ E q := by
      change E q w
      rw [← hw q]
      change V w ≤ ((q:NNReal):WithTop NNReal)
      rw [← hv]
      exact WithTop.coe_le_coe.mpr hvq.le
    exact (not_lt_of_gt hrT) ((hlt u w).mpr ⟨q,hqu,hmem⟩)
  · unfold T
    apply le_sInf
    rintro _ ⟨q,hq,rfl⟩
    change E q w at hq
    rw [← hw q] at hq
    exact hq
