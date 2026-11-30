-- Prove2me | solution 1 for Kyprianou.Ch06.WorkerC.unboundedStrictRecordStops
-- status  : ACCEPTED   (prove)
-- author  : @WillR
-- created : 2026-11-29T11:58:37.692324+00:00
-- url     : https://prove2.me/submissions/0abe643a-e648-4b0a-b76c-8fa9e565710e

import Theorems.hex_b7.hex_61.Thm_AvramDividend_Classical_avram_p4_f15_continuousWithin_positive_rational_witness
import Theorems.hex_79.hex_c3.Thm_AvramDividend_Classical_one_sided_limits_bddAbove_Icc
import Theorems.hex_ec.hex_79.Thm_Kyprianou_Ch06_strictPassagePrefixSupremumSplit
import Definitions.hex_e1.hex_30.Def_Kyprianou_Ch06_RealLevyLawAndRegularityIntegrals
import Definitions.hex_32.hex_d4.Def_Kyprianou_Ch06_RegularityAtFirstEntrance
import Definitions.hex_18.hex_26.Def_Kyprianou_Ch06_AdmissibleLocalTime
open MeasureTheory Filter Set
open scoped NNReal ENNReal Topology
set_option autoImplicit false
open Kyprianou.Ch06
theorem solution
    {Omega : Type} [MeasurableSpace Omega]
    (P : Measure Omega) [IsProbabilityMeasure P]
    (F : NNReal → MeasurableSpace Omega)
    (X : NNReal → Omega → Real)
    (hX : IsRealLevyProcess P X)
    (hF : IsFiltration F ∧ IsRightContinuousFiltration F)
    (hComplete : ∀ (t : NNReal) (A : Set Omega), P A = 0 →
      @MeasurableSet Omega (F t) A)
    (hAdapted : ∀ t : NNReal,
      @Measurable Omega Real (F t) inferInstance (X t))
    (hUnbounded : P {w | BddAbove (Set.range (fun t : NNReal => X t w))} = 0) :
    let T : Nat → Omega → WithTop NNReal := fun n w =>
      firstEntranceTime X 0 (Ioi (n : Real)) w
    (∀ n, IsStopTime F (T n)) ∧
    (∀ᵐ w ∂P, ∀ n, T n w ≠ ⊤ ∧
      X ((T n w).untopD 0) w = runningMaximum X ((T n w).untopD 0) w) ∧
    (∀ᵐ w ∂P, ∀ r : NNReal, ∃ n : Nat, ∀ m : Nat, n ≤ m →
      r ≤ (T m w).untopD 0) := by
  classical
  dsimp only
  let T : Nat → Omega → WithTop NNReal := fun n w =>
    firstEntranceTime X 0 (Ioi (n : Real)) w
  have hlt (n : Nat) (r : NNReal) (w : Omega) :
      T n w < (r : WithTop NNReal) ↔
        ∃ v : NNReal, 0 < v ∧ v < r ∧ (n : Real) < X v w := by
    constructor
    · intro h
      by_contra! hn
      have hl : (r : WithTop NNReal) ≤ T n w := by
        unfold T firstEntranceTime
        apply le_sInf
        rintro _ ⟨v,⟨hv,hx⟩,rfl⟩
        apply WithTop.coe_le_coe.mpr
        by_contra! hvr
        exact (not_lt_of_ge (hn v hv hvr)) (by simpa [zero_add] using hx)
      exact (not_le_of_gt h) hl
    · rintro ⟨v,hv,hvr,hx⟩
      have hl : T n w ≤ (v : WithTop NNReal) :=
        sInf_le ⟨v,⟨hv,by simpa [zero_add] using hx⟩,rfl⟩
      exact hl.trans_lt (WithTop.coe_lt_coe.mpr hvr)
  have htransfer (u : NNReal) (E D : Set Omega)
      (hD : @MeasurableSet Omega (F u) D) (he : E =ᵐ[P] D) :
      @MeasurableSet Omega (F u) E := by
    have h1 : P (E \ D) = 0 := by
      rw [← measure_empty (μ := P)]
      apply measure_congr
      filter_upwards [he] with w hw
      apply propext
      change (w ∈ E ∧ w ∉ D) ↔ False
      change (w ∈ E) = (w ∈ D) at hw
      rw [hw]
      simp
    have h2 : P (D \ E) = 0 := by
      rw [← measure_empty (μ := P)]
      apply measure_congr
      filter_upwards [he] with w hw
      apply propext
      change (w ∈ D ∧ w ∉ E) ↔ False
      change (w ∈ E) = (w ∈ D) at hw
      rw [hw]
      simp
    have hE : E = (D \ (D \ E)) ∪ (E \ D) := by
      ext w
      simp only [mem_diff,mem_union]
      tauto
    rw [hE]
    exact (hD.diff (hComplete u _ h2)).union (hComplete u _ h1)
  have hltmeas (n : Nat) (r u : NNReal) (hru : r ≤ u) :
      @MeasurableSet Omega (F u) {w | T n w < (r : WithTop NNReal)} := by
    let D : Set Omega := ⋃ q : ℚ≥0,
      {w | 0 < (q : NNReal) ∧ (q : NNReal) < r ∧ (n : Real) < X (q : NNReal) w}
    have hD : @MeasurableSet Omega (F u) D := by
      apply MeasurableSet.iUnion
      intro q
      by_cases hq : 0 < (q : NNReal) ∧ (q : NNReal) < r
      · simp only [hq.1,hq.2,true_and]
        exact measurableSet_lt measurable_const
          ((hAdapted (q : NNReal)).mono (hF.1.1 (hq.2.le.trans hru)) le_rfl)
      · have he : {w : Omega | 0 < (q : NNReal) ∧
              (q : NNReal) < r ∧ (n : Real) < X (q : NNReal) w} = ∅ := by
          ext w
          simp only [Set.mem_ofPred_eq,Set.mem_empty_iff_false,iff_false]
          exact fun h => hq ⟨h.1,h.2.1⟩
        rw [he]
        exact @MeasurableSet.empty Omega (F u)
    apply htransfer u _ D hD
    filter_upwards [hX.2.2.2.2] with w hw
    apply propext
    change T n w < (r : WithTop NNReal) ↔ w ∈ D
    rw [hlt]
    constructor
    · rintro ⟨v,hv,hvr,hx⟩
      obtain ⟨q,hvq,hqr,hqX⟩ :=
        AvramDividend.Classical.avram_p4_f15_continuousWithin_positive_rational_witness
          (fun s => X s w - (n : Real)) v r hvr (sub_pos.mpr hx)
          ((hw v).1.sub continuousWithinAt_const)
      exact Set.mem_iUnion.mpr ⟨q,hv.trans hvq,hqr,sub_pos.mp hqX⟩
    · intro h
      obtain ⟨q,hq,hqr,hx⟩ := Set.mem_iUnion.mp h
      exact ⟨(q : NNReal),hq,hqr,hx⟩
  have hstop (n : Nat) : IsStopTime F (T n) := by
    intro t
    rw [hF.2 t]
    apply MeasurableSpace.measurableSet_iInf.mpr
    intro u
    have he : {w | T n w ≤ (t : WithTop NNReal)} =
        ⋂ q : ℚ≥0, {w | t < (q : NNReal) → (q : NNReal) < u.1 →
          T n w < ((q : NNReal) : WithTop NNReal)} := by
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
      exact hltmeas n (q : NNReal) u.1 hq.2.le
    · have he : {w : Omega | t < (q : NNReal) → (q : NNReal) < u.1 →
          T n w < ((q : NNReal) : WithTop NNReal)} = univ := by
        ext w
        simp only [Set.mem_ofPred_eq,Set.mem_univ,iff_true]
        exact fun h1 h2 => (hq ⟨h1,h2⟩).elim
      rw [he]
      exact @MeasurableSet.univ Omega (F u.1)
  have hUn : ∀ᵐ w ∂P, ¬ BddAbove (Set.range (fun t : NNReal => X t w)) := by
    rw [ae_iff]
    simpa only [not_not] using hUnbounded
  have hpaths : ∀ᵐ w ∂P, (∀ n, T n w ≠ ⊤ ∧
      X ((T n w).untopD 0) w = runningMaximum X ((T n w).untopD 0) w) ∧
      ∀ r : NNReal, ∃ n : Nat, ∀ m : Nat, n ≤ m → r ≤ (T m w).untopD 0 := by
    filter_upwards [hUn,hX.2.1,hX.2.2.2.2] with w hu h0 hw
    have hb (t : NNReal) : BddAbove ((fun s : NNReal => X s w) '' Icc 0 t) := by
      have h := AvramDividend.Classical.one_sided_limits_bddAbove_Icc
        (fun u => X u w) (fun u => (hw u).1) (fun u => by
          rcases (hw u).2 with h | h
          · subst u
            exact ⟨X 0 w, by simp⟩
          · exact h) t
      obtain ⟨b, hb⟩ := h
      exact ⟨b, fun y ⟨v, hv, hy⟩ => hy ▸ hb ⟨⟨v, hv⟩, rfl⟩⟩
    have hfin (n : Nat) : T n w ≠ ⊤ := by
      have hex : ∃ v : NNReal, (n : Real) < X v w := by
        by_contra! h
        exact hu ⟨(n : Real),by rintro _ ⟨v,rfl⟩; exact h v⟩
      obtain ⟨v,hv⟩ := hex
      have hv0 : 0 < v := by
        by_contra! h
        have he : v = 0 := le_antisymm h bot_le
        rw [he,h0] at hv
        exact (not_lt_of_ge (Nat.cast_nonneg n)) hv
      exact ne_of_lt (((hlt n (v+1) w).mpr ⟨v,hv0,by simp,hv⟩).trans_le le_top)
    constructor
    · intro n
      refine ⟨hfin n,?_⟩
      obtain ⟨s,hs⟩ := WithTop.ne_top_iff_exists.mp (hfin n)
      have hts : T n w = (s : WithTop NNReal) := hs.symm
      rw [hts]
      simp only [WithTop.untopD_coe]
      have hEq : sInf ((fun u : NNReal => (u : WithTop NNReal)) ''
          {u | 0 < u ∧ (n : Real) < X u w}) = (s : WithTop NNReal) := by
        simpa [T,firstEntranceTime,zero_add] using hts
      have hxs := (Kyprianou.Ch06.strictPassagePrefixSupremumSplit
        (fun u => X u w) (n : Real) (fun t => (hw t).1) hb).2.2 s s hEq le_rfl |>.1
      unfold runningMaximum
      apply le_antisymm
      · exact le_csSup (hb s) ⟨s,⟨zero_le,le_rfl⟩,rfl⟩
      · have hn : (((fun u : NNReal => X u w) '' Icc 0 s)).Nonempty :=
        ⟨X s w, ⟨s, ⟨zero_le, le_rfl⟩, rfl⟩⟩
        apply csSup_le hn
        rintro _ ⟨v,hv,rfl⟩
        by_cases hvEq : v = s
        · rw [hvEq]
        by_cases hv0 : v = 0
        · rw [hv0]
          change X 0 w ≤ X s w
          rw [h0]
          exact (Nat.cast_nonneg n).trans hxs
        have hvlt : v < s := lt_of_le_of_ne hv.2 hvEq
        have hle : X v w ≤ (n : Real) := by
          by_contra! hh
          have hlt' := (hlt n s w).mpr ⟨v,pos_iff_ne_zero.mpr hv0,hvlt,hh⟩
          rw [hts] at hlt'
          exact (lt_irrefl _) hlt'
        exact hle.trans hxs
    · intro r
      obtain ⟨b,hbnd⟩ := hb r
      obtain ⟨n,hn⟩ := exists_nat_gt b
      refine ⟨n,?_⟩
      intro m hm
      obtain ⟨s,hs⟩ := WithTop.ne_top_iff_exists.mp (hfin m)
      have hts : T m w = (s : WithTop NNReal) := hs.symm
      rw [hts]
      simp only [WithTop.untopD_coe]
      by_contra! hr
      obtain ⟨v,hv,hvr,hx⟩ := (hlt m r w).mp (by rw [hts]; exact WithTop.coe_lt_coe.mpr hr)
      have hle := hbnd ⟨v,⟨zero_le,hvr.le⟩,rfl⟩
      have hnm : (n : Real) ≤ (m : Real) := by exact_mod_cast hm
      linarith
  exact ⟨hstop,hpaths.mono (fun w hw => hw.1),hpaths.mono (fun w hw => hw.2)⟩
