-- Prove2me | solution 1 for Kyprianou.Ch06.WorkerC2.contactCountFromDelayedStops
-- status  : ACCEPTED   (prove)
-- author  : @WillR
-- created : 2026-11-30T04:58:11.123801+00:00
-- url     : https://prove2.me/submissions/294c4572-e25c-4551-9e6f-f00976d551f9

import Theorems.hex_43.hex_b3.Thm_Kyprianou_Ch06_WorkerC_denseDelayedContactCount
import Definitions.hex_3f.hex_dc.Def_Kyprianou_Ch06_ContinuousLocalTimeAtMaximum
import Mathlib.MeasureTheory.Constructions.BorelSpace.WithTop
open MeasureTheory Set Filter Function
open scoped NNReal ENNReal Topology
set_option autoImplicit false
open Kyprianou.Ch06

/-- Recover adapted chronological counts from delayed contact stopping times, without a clock. -/
theorem solution {Omega : Type} [MeasurableSpace Omega]
    (P : Measure Omega) (F : NNReal → MeasurableSpace Omega)
    (hF : IsFiltration F)
    (hComplete : ∀ t A, P A = 0 → MeasurableSet[F t] A)
    (C : Omega → Set NNReal)
    (d : Nat → NNReal) (hd : Dense (range d)) (hpos : ∀ j, 0 < d j)
    (hfin : ∀ᵐ w ∂P, ∀ t, (C w ∩ Ioc 0 t).Finite)
    (hStop : ∀ j, IsStopTime F (fun w =>
      sInf ((fun t : NNReal => (t : WithTop NNReal)) '' {t | d j ≤ t ∧ t ∈ C w})))
    (hAtt : ∀ᵐ w ∂P, ∀ j,
      let R : WithTop NNReal :=
        sInf ((fun t : NNReal => (t : WithTop NNReal)) '' {t | d j ≤ t ∧ t ∈ C w})
      R ≠ ⊤ → R.untopD 0 ∈ C w ∧ d j ≤ R.untopD 0) :
    ∀ t, Measurable[F t] (fun w => (C w ∩ Ioc 0 t).ncard) := by
  classical
  intro t
  let R (j : Nat) (w : Omega) : WithTop NNReal :=
    sInf ((fun u : NNReal => (u : WithTop NNReal)) '' {u | d j ≤ u ∧ u ∈ C w})
  let V (j : Nat) (w : Omega) : WithTop NNReal :=
    if R j w ≤ (t : WithTop NNReal) then R j w else ⊤
  have hV (j : Nat) : Measurable[F t] (V j) := by
    apply measurable_of_Iic
    intro u
    cases u using WithTop.recTopCoe with
    | top => simp
    | coe u =>
      have he : V j ⁻¹' Iic (u : WithTop NNReal) =
          {w | R j w ≤ ((min t u : NNReal) : WithTop NNReal)} := by
        ext w
        change (if R j w ≤ (t : WithTop NNReal) then R j w else ⊤) ≤
          (u : WithTop NNReal) ↔ R j w ≤ ((min t u : NNReal) : WithTop NNReal)
        by_cases htu : t ≤ u
        · rw [min_eq_left htu]
          by_cases h : R j w ≤ (t : WithTop NNReal)
          · rw [if_pos h]
            exact iff_of_true (h.trans (WithTop.coe_le_coe.mpr htu)) h
          · rw [if_neg h]
            exact iff_of_false (not_le_of_gt (WithTop.coe_lt_top u)) h
        · rw [min_eq_right (le_of_not_ge htu)]
          by_cases h : R j w ≤ (t : WithTop NNReal)
          · rw [if_pos h]
          · rw [if_neg h]
            exact iff_of_false (not_le_of_gt (WithTop.coe_lt_top u))
              (fun hu => h (hu.trans (WithTop.coe_le_coe.mpr (le_of_not_ge htu))))
      rw [he]
      exact hF.1 (min_le_left t u) _ (hStop j (min t u))
  apply measurable_of_Ici
  intro k
  let A : Set Omega := {w | k ≤ (C w ∩ Ioc 0 t).ncard}
  let B : Set Omega := {w | ∃ z : Fin k → Nat,
    Injective (fun i => V (z i) w) ∧ ∀ i, V (z i) w ≤ (t : WithTop NNReal)}
  have hB : MeasurableSet[F t] B := by
    rw [show B = ⋃ z : Fin k → Nat,
      (⋂ i : Fin k, ⋂ j : Fin k, {w | V (z i) w = V (z j) w → i = j}) ∩
        (⋂ i : Fin k, {w | V (z i) w ≤ (t : WithTop NNReal)}) from by
          ext w; simp [B,Function.Injective]]
    apply MeasurableSet.iUnion
    intro z
    apply MeasurableSet.inter
    · apply MeasurableSet.iInter
      intro i
      apply MeasurableSet.iInter
      intro j
      by_cases hij : i = j
      · simp [hij]
      · simpa only [hij,imp_false,Set.compl_setOf] using
          (measurableSet_eq_fun (hV (z i)) (hV (z j))).compl
    · exact MeasurableSet.iInter fun i => measurableSet_le (hV (z i)) measurable_const
  have he : A =ᵐ[P] B := by
    filter_upwards [hfin,hAtt] with w hf ha
    apply propext
    change k ≤ (C w ∩ Ioc 0 t).ncard ↔ ∃ z : Fin k → Nat,
      Injective (fun i => V (z i) w) ∧ ∀ i, V (z i) w ≤ (t : WithTop NNReal)
    rw [Kyprianou.Ch06.WorkerC.denseDelayedContactCount (C w) d hd hpos hf t k ha]
    constructor
    · rintro ⟨z,hz,ht⟩
      have hEq (i : Fin k) : V (z i) w = R (z i) w := if_pos (ht i)
      exact ⟨z,by simpa only [hEq] using hz,by simpa only [hEq] using ht⟩
    · rintro ⟨z,hz,ht⟩
      have hR (i : Fin k) : R (z i) w ≤ (t : WithTop NNReal) := by
        by_contra hn
        have hh := ht i
        change (if R (z i) w ≤ (t : WithTop NNReal) then R (z i) w else ⊤) ≤
          (t : WithTop NNReal) at hh
        rw [if_neg hn] at hh
        exact (not_le_of_gt (WithTop.coe_lt_top t)) hh
      have hEq (i : Fin k) : V (z i) w = R (z i) w := if_pos (hR i)
      exact ⟨z,by simpa only [hEq] using hz,hR⟩
  have h1 : P (A \ B) = 0 := by
    apply measure_mono_null (t := {w | ¬ (w ∈ A ↔ w ∈ B)})
    · intro w hw h; exact hw.2 (h.mp hw.1)
    · exact ae_iff.mp (he.mono fun w hw => Iff.of_eq hw)
  have h2 : P (B \ A) = 0 := by
    apply measure_mono_null (t := {w | ¬ (w ∈ A ↔ w ∈ B)})
    · intro w hw h; exact hw.2 (h.mpr hw.1)
    · exact ae_iff.mp (he.mono fun w hw => Iff.of_eq hw)
  have hAB : A = (B \ (B \ A)) ∪ (A \ B) := by ext w; simp; tauto
  change MeasurableSet[F t] A
  rw [hAB]
  exact (hB.diff (hComplete t _ h2)).union (hComplete t _ h1)
