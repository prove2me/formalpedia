-- Prove2me | solution 1 for intrinsicMaximumContactCountAdaptedV1
-- status  : ACCEPTED   (prove)
-- author  : @WillR
-- created : 2026-12-03T14:15:55.975198+00:00
-- url     : https://prove2.me/submissions/0483f102-e903-4846-b66b-231662d368c2

import Theorems.hex_15.hex_1f.Thm_Kyprianou_Ch06_WorkerC_delayedContactStopNatural
import Theorems.hex_43.hex_b3.Thm_Kyprianou_Ch06_WorkerC_denseDelayedContactCount
open MeasureTheory Set Filter Function
open scoped NNReal ENNReal Topology
set_option autoImplicit false
open Kyprianou.Ch06

theorem solution {Omega : Type} [MeasurableSpace Omega]
    (P : Measure Omega) [IsProbabilityMeasure P]
    (F : Filtration NNReal (inferInstance : MeasurableSpace Omega))
    (X : NNReal → Omega → Real) (hX : IsRealLevyProcess P X)
    (hNatural : Kyprianou.Ch03.IsCompletedNaturalFiltration P (fun t w => if t = 0 then 0 else X t w) F)
    (hF : IsFiltration (fun t => F t) ∧ IsRightContinuousFiltration (fun t => F t))
    (hComplete : ∀ (t : NNReal) (A : Set Omega), P A = 0 →
      @MeasurableSet Omega (F t) A)
    (hAdapted : ∀ t, @Measurable Omega Real (F t) inferInstance (X t))
    (d : Nat → NNReal) (hd : Dense (range d)) (hpos : ∀ j, 0 < d j)
    (hFin : ∀ᵐ w ∂P, ∀ t : NNReal,
      ({r | X r w = runningMaximum X r w} ∩ Ioc 0 t).Finite) :
    ∀ t : NNReal, @Measurable Omega Nat (F t) inferInstance
      (fun w => ({r | X r w = runningMaximum X r w} ∩ Ioc 0 t).ncard) := by
  classical
  let C (w : Omega) : Set NNReal := {r | X r w = runningMaximum X r w}
  let R (j : Nat) (w : Omega) : WithTop NNReal :=
    sInf ((fun r : NNReal => (r : WithTop NNReal)) '' {r | d j ≤ r ∧ r ∈ C w})
  have hr (j : Nat) : IsStopTime (fun t => F t) (R j) ∧
    (∀ᵐ w ∂P, R j w ≠ ⊤ → d j ≤ (R j w).untopD 0 ∧ (R j w).untopD 0 ∈ C w) :=
    Kyprianou.Ch06.WorkerC.delayedContactStopNatural P F X hX hNatural hF hComplete hAdapted (d j)
  intro t
  have htcut (j : Nat) : @Measurable Omega (WithTop NNReal) (F t) inferInstance
      (fun w => min (R j w) (t : WithTop NNReal)) := by
    apply measurable_of_Iic
    intro u
    by_cases h : (t : WithTop NNReal) ≤ u
    · have he : (fun w => min (R j w) (t : WithTop NNReal)) ⁻¹' Iic u = univ := by
        ext w
        exact iff_of_true ((min_le_right (R j w) (t : WithTop NNReal)).trans h) trivial
      rw [he]
      exact @MeasurableSet.univ Omega (F t)
    · have htop : u ≠ ⊤ := by
        intro he
        rw [he] at h
        exact h le_top
      obtain ⟨s,hs'⟩ := WithTop.ne_top_iff_exists.mp htop
      rw [← hs'] at h ⊢
      have hs : s ≤ t := (WithTop.coe_lt_coe.mp (lt_of_not_ge h)).le
      have he : (fun w => min (R j w) (t : WithTop NNReal)) ⁻¹' Iic (s : WithTop NNReal) =
          {w | R j w ≤ (s : WithTop NNReal)} := by
        ext w
        change min (R j w) (t : WithTop NNReal) ≤ (s : WithTop NNReal) ↔ R j w ≤ (s : WithTop NNReal)
        exact min_le_iff.trans (or_iff_left h)
      rw [he]
      exact (F.mono hs) _ ((hr j).1 s)
  have hthreshold (n : Nat) : @MeasurableSet Omega (F t)
      {w | n ≤ (C w ∩ Ioc 0 t).ncard} := by
    let A : Set Omega := {w | n ≤ (C w ∩ Ioc 0 t).ncard}
    let B : Set Omega := {w | ∃ v : Fin n → Nat,
      Injective (fun i => min (R (v i) w) (t : WithTop NNReal)) ∧
      ∀ i, R (v i) w ≤ (t : WithTop NNReal)}
    have hm : @MeasurableSet Omega (F t) B := by
      rw [show B = ⋃ v : Fin n → Nat,
        (⋂ i : Fin n, ⋂ j : Fin n,
          {w | min (R (v i) w) (t : WithTop NNReal) =
            min (R (v j) w) (t : WithTop NNReal) → i = j}) ∩
        (⋂ i : Fin n, {w | R (v i) w ≤ (t : WithTop NNReal)}) from by
          ext w; simp [B,Function.Injective]]
      apply MeasurableSet.iUnion
      intro v
      apply MeasurableSet.inter
      · apply MeasurableSet.iInter
        intro i
        apply MeasurableSet.iInter
        intro j
        by_cases hij : i = j
        · simp [hij]
        · simpa only [hij,imp_false,Set.compl_setOf] using
            (measurableSet_eq_fun (htcut (v i)) (htcut (v j))).compl
      · exact MeasurableSet.iInter fun i => (hr (v i)).1 t
    have he : A =ᵐ[P] B := by
      filter_upwards [hFin,ae_all_iff.mpr (fun j => (hr j).2)] with w hw ha
      have hA := Kyprianou.Ch06.WorkerC.denseDelayedContactCount (C w) d hd hpos hw t n
        (fun j hj => ⟨(ha j hj).2,(ha j hj).1⟩)
      apply propext
      change (n ≤ (C w ∩ Ioc 0 t).ncard) ↔ _
      rw [hA]
      constructor
      · rintro ⟨v,hv,hl⟩
        have hEq : (fun i : Fin n => min (R (v i) w) (t : WithTop NNReal)) =
            (fun i : Fin n => R (v i) w) := funext (fun i => min_eq_left (hl i))
        exact ⟨v,hEq.symm ▸ hv,hl⟩
      · rintro ⟨v,hv,hl⟩
        have hEq : (fun i : Fin n => min (R (v i) w) (t : WithTop NNReal)) =
            (fun i : Fin n => R (v i) w) := funext (fun i => min_eq_left (hl i))
        exact ⟨v,hEq ▸ hv,hl⟩
    have h1 : P (A \ B) = 0 := by
      apply measure_mono_null (t := {w | ¬ (w ∈ A ↔ w ∈ B)})
      · intro w hw h; exact hw.2 (h.mp hw.1)
      · rw [← ae_iff]
        filter_upwards [he] with w hw
        exact Iff.of_eq hw
    have h2 : P (B \ A) = 0 := by
      apply measure_mono_null (t := {w | ¬ (w ∈ A ↔ w ∈ B)})
      · intro w hw h; exact hw.2 (h.mpr hw.1)
      · rw [← ae_iff]
        filter_upwards [he] with w hw
        exact Iff.of_eq hw
    have hAB : A = (B \ (B \ A)) ∪ (A \ B) := by ext w; simp; tauto
    change @MeasurableSet Omega (F t) A
    rw [hAB]
    exact (hm.diff (hComplete t _ h2)).union (hComplete t _ h1)
  letI : MeasurableSpace Omega := F t
  apply measurable_to_countable'
  intro n
  have hh := (hthreshold n).diff (hthreshold (n+1))
  have he : {w | (C w ∩ Ioc 0 t).ncard = n} =
      {w | n ≤ (C w ∩ Ioc 0 t).ncard} \ {w | n+1 ≤ (C w ∩ Ioc 0 t).ncard} := by
    ext w; simp only [Set.mem_setOf_eq,mem_diff]; omega
  change @MeasurableSet Omega (F t) {w | (C w ∩ Ioc 0 t).ncard = n}
  rw [he]
  exact hh
