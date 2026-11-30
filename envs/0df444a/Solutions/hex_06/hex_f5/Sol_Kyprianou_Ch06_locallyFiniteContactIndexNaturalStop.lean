-- Prove2me | solution 1 for Kyprianou.Ch06.locallyFiniteContactIndexNaturalStop
-- status  : ACCEPTED   (prove)
-- author  : @WillR
-- created : 2026-11-29T22:55:31.040803+00:00
-- url     : https://prove2.me/submissions/13429304-2d2f-4e4e-9047-272014a69c6c

import Theorems.hex_43.hex_b3.Thm_Kyprianou_Ch06_WorkerC_denseDelayedContactCount
import Theorems.hex_89.hex_cb.Thm_Kyprianou_Ch06_WorkerC_locallyFiniteContactIndexStop
import Theorems.hex_15.hex_1f.Thm_Kyprianou_Ch06_WorkerC_delayedContactStopNatural
import Mathlib.Tactic
open MeasureTheory ProbabilityTheory Filter Set Function Kyprianou.Ch06
open scoped NNReal ENNReal Topology
set_option autoImplicit false

/-- Locally finite maximum contacts have indexed stopping epochs in the
completed natural filtration, using a dense family of delayed contact times. -/
theorem solution {Omega : Type} [m : MeasurableSpace Omega]
    (P : Measure Omega) [IsProbabilityMeasure P]
    (F : Filtration NNReal m)
    (X : NNReal → Omega → ℝ) (hX : IsRealLevyProcess P X)
    (hNatural : Kyprianou.Ch03.IsCompletedNaturalFiltration P
      (fun t w => if t = 0 then 0 else X t w) F)
    (hF : IsFiltration (fun t => F t) ∧ IsRightContinuousFiltration (fun t => F t))
    (hComplete : ∀ (t : NNReal) (A : Set Omega), P A = 0 →
      @MeasurableSet Omega (F t) A)
    (hAdapted : ∀ t, @Measurable Omega ℝ (F t) inferInstance (X t))
    (d : ℕ → NNReal) (hd : Dense (range d)) (hpos : ∀ j, 0 < d j)
    (hFin : ∀ᵐ w ∂P, ∀ t : NNReal,
      ({r | X r w = runningMaximum X r w} ∩ Ioc 0 t).Finite) :
    ∀ n : ℕ, IsStopTime (fun t => F t) (fun w =>
      sInf ((fun t : NNReal => (t : WithTop NNReal)) ''
        {t | n ≤ ({r | X r w = runningMaximum X r w} ∩ Ioc 0 t).ncard})) := by
  classical
  let C (w : Omega) := {r | X r w = runningMaximum X r w}
  let R (j : ℕ) (w : Omega) : WithTop NNReal :=
    sInf ((fun t : NNReal => (t:WithTop NNReal)) '' {t | d j ≤ t ∧ t ∈ C w})
  have hR (j : ℕ) : IsStopTime (fun t => F t) (R j) ∧
      ∀ᵐ w ∂P, R j w ≠ ⊤ → d j ≤ (R j w).untopD 0 ∧
        (R j w).untopD 0 ∈ C w :=
    WorkerC.delayedContactStopNatural P F X hX hNatural hF hComplete hAdapted (d j)
  have hGood : ∀ᵐ w ∂P, ∀ j, R j w ≠ ⊤ →
      (R j w).untopD 0 ∈ C w ∧ d j ≤ (R j w).untopD 0 := by
    filter_upwards [ae_all_iff.mpr (fun j => (hR j).2)] with w hw
    intro j hj
    exact ⟨(hw j hj).2,(hw j hj).1⟩
  have hcut (t : NNReal) (k : ℕ) :
      @MeasurableSet Omega (F t) {w | k ≤ (C w ∩ Ioc 0 t).ncard} := by
    let V (j : ℕ) (w : Omega) := min (R j w) (t:WithTop NNReal)
    have hV (j : ℕ) : @Measurable Omega (WithTop NNReal) (F t) inferInstance (V j) := by
      apply measurable_of_Iic
      intro q
      by_cases hq : (t:WithTop NNReal) ≤ q
      · have he : V j ⁻¹' Iic q = univ := by
          ext w
          exact iff_true_intro ((min_le_right _ _).trans hq)
        rw [he]
        exact MeasurableSet.univ
      · have hqt : q < (t:WithTop NNReal) := lt_of_not_ge hq
        obtain ⟨u,hu⟩ := WithTop.ne_top_iff_exists.mp (ne_of_lt (hqt.trans_le le_top))
        have hut : u ≤ t := WithTop.coe_le_coe.mp (hu ▸ hqt.le)
        have he : V j ⁻¹' Iic q = {w | R j w ≤ (u:WithTop NNReal)} := by
          ext w
          change min (R j w) (t:WithTop NNReal) ≤ q ↔ R j w ≤ (u:WithTop NNReal)
          rw [min_le_iff,hu,or_iff_left hq]
        rw [he]
        exact F.mono hut _ ((hR j).1 u)
    let E : Set Omega := ⋃ z : Fin k → ℕ,
      (⋂ i : Fin k, {w | R (z i) w ≤ (t:WithTop NNReal)}) ∩
      (⋂ i : Fin k, ⋂ j : Fin k, {w | V (z i) w = V (z j) w → i = j})
    have hE : @MeasurableSet Omega (F t) E := by
      unfold E
      apply MeasurableSet.iUnion
      intro z
      apply MeasurableSet.inter
      · exact MeasurableSet.iInter fun i => (hR (z i)).1 t
      · apply MeasurableSet.iInter
        intro i
        apply MeasurableSet.iInter
        intro j
        by_cases hij : i = j
        · simp [hij]
        · simpa only [hij,imp_false,Set.compl_ofPred] using
            (measurableSet_eq_fun (hV (z i)) (hV (z j))).compl
    have hEq : {w | k ≤ (C w ∩ Ioc 0 t).ncard} =ᵐ[P] E := by
      filter_upwards [hGood,hFin] with w hw hfin
      apply propext
      change k ≤ (C w ∩ Ioc 0 t).ncard ↔ w ∈ E
      rw [WorkerC.denseDelayedContactCount (C w) d hd hpos hfin t k hw]
      unfold E
      simp only [mem_iUnion,mem_inter_iff,mem_iInter,mem_ofPred_eq]
      constructor
      · rintro ⟨z,hi,hz⟩
        refine ⟨z,hz,?_⟩
        intro i j he
        apply hi
        change R (z i) w = R (z j) w
        change min (R (z i) w) (t:WithTop NNReal) = min (R (z j) w) (t:WithTop NNReal) at he
        have hzi : R (z i) w ≤ (t:WithTop NNReal) := hz i
        have hzj : R (z j) w ≤ (t:WithTop NNReal) := hz j
        rwa [min_eq_left hzi,min_eq_left hzj] at he
      · rintro ⟨z,hz,hi⟩
        refine ⟨z,?_,hz⟩
        intro i j he
        apply hi i j
        change R (z i) w = R (z j) w at he
        change min (R (z i) w) (t:WithTop NNReal) = min (R (z j) w) (t:WithTop NNReal)
        rw [min_eq_left (hz i),min_eq_left (hz j),he]
    let Bad : Set Omega := {w | ({v | k ≤ (C v ∩ Ioc 0 t).ncard} : Set Omega) w ≠ E w}
    have hBad : P Bad = 0 := ae_iff.mp hEq
    have hBadm := hComplete t Bad hBad
    have h1 : @MeasurableSet Omega (F t) ({w | k ≤ (C w ∩ Ioc 0 t).ncard} ∩ Bad) :=
      hComplete t _ (measure_mono_null inter_subset_right hBad)
    have h2 : {w | k ≤ (C w ∩ Ioc 0 t).ncard} =
        (E \ Bad) ∪ ({w | k ≤ (C w ∩ Ioc 0 t).ncard} ∩ Bad) := by
      ext w
      by_cases h : w ∈ Bad
      · simp [h]
      · have he : (k ≤ (C w ∩ Ioc 0 t).ncard) = (w ∈ E) := by
          apply not_ne_iff.mp
          exact h
        simp [h,he]
    rw [h2]
    exact (hE.diff hBadm).union h1
  have hCount (t : NNReal) : @Measurable Omega ℕ (F t) inferInstance
      (fun w => (C w ∩ Ioc 0 t).ncard) := by
    apply measurable_of_Iic
    intro k
    have he : (fun w => (C w ∩ Ioc 0 t).ncard) ⁻¹' Iic k =
        {w | k+1 ≤ (C w ∩ Ioc 0 t).ncard}ᶜ := by
      ext w
      change (C w ∩ Ioc 0 t).ncard ≤ k ↔ ¬ k+1 ≤ (C w ∩ Ioc 0 t).ncard
      omega
    rw [he]
    exact (hcut t (k+1)).compl
  intro n
  by_cases hn : n = 0
  · subst n
    have he (w : Omega) :
        sInf ((fun t : NNReal => (t:WithTop NNReal)) ''
          {t | 0 ≤ (C w ∩ Ioc 0 t).ncard}) = 0 := by
      apply le_antisymm _ bot_le
      exact sInf_le ⟨0,Nat.zero_le _,rfl⟩
    intro t
    change @MeasurableSet Omega (F t) {w |
      sInf ((fun t : NNReal => (t:WithTop NNReal)) ''
        {t | 0 ≤ (C w ∩ Ioc 0 t).ncard}) ≤ (t:WithTop NNReal)}
    have hs : {w : Omega | sInf ((fun t : NNReal => (t:WithTop NNReal)) ''
        {u | 0 ≤ (C w ∩ Ioc 0 u).ncard}) ≤ (t:WithTop NNReal)} = univ := by
      ext w
      change sInf ((fun u : NNReal => (u:WithTop NNReal)) ''
        {u | 0 ≤ (C w ∩ Ioc 0 u).ncard}) ≤ (t:WithTop NNReal) ↔ True
      rw [he w]
      exact iff_true_intro (WithTop.coe_le_coe.mpr (show (0:NNReal) ≤ t from zero_le))
    rw [hs]
    exact MeasurableSet.univ
  · exact (WorkerC.locallyFiniteContactIndexStop P (fun t => F t) hComplete C hCount hFin
      n (Nat.pos_of_ne_zero hn)).1
