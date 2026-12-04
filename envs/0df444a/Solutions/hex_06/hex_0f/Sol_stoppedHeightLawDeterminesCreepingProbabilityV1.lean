-- Prove2me | solution 1 for stoppedHeightLawDeterminesCreepingProbabilityV1
-- status  : ACCEPTED   (prove)
-- author  : @WillR
-- created : 2026-12-03T16:32:58.761158+00:00
-- url     : https://prove2.me/submissions/fc3fddc5-5d30-45d3-b5fa-497283856853

import Mathlib
import Theorems.hex_e1.hex_10.Thm_Kyprianou_Ch04_exercise49RationalClockEqV3
import Theorems.hex_39.hex_25.Thm_Kyprianou_Ch04_exercise49RationalClockMeasurableV3
import Theorems.hex_3c.hex_e4.Thm_Kyprianou_Ch02_measurableUniversalRightTimeEvaluationV1
import Definitions.hex_d0.hex_4a.Def_Kyprianou_Ch05_FirstPassageObservables
open MeasureTheory Filter Set Kyprianou.Ch05
open scoped NNReal ENNReal Topology
set_option autoImplicit false

theorem stoppedNonnegativeHeightCreepingBorelTestV1 (x : ℝ) (hx : 0 < x) :
    ∃ A : Set (WithTop NNReal × (NNReal → WithTop NNReal)), MeasurableSet A ∧
      ∀ (H : NNReal → NNReal) (D : WithTop NNReal),
        ((0 : WithTop NNReal) < D → (H 0 : ℝ) ≤ x) →
        (∀ t : NNReal, (t : WithTop NNReal) < D → ContinuousWithinAt H (Ici t) t) →
        ((D,(fun t : NNReal => if (t : WithTop NNReal) < D then (H t : WithTop NNReal) else ⊤)) ∈ A ↔
          PassageFinite (fun t (_ : Unit) => (H t : ℝ)) (fun _ => D) x () ∧
          passageOvershoot (fun t (_ : Unit) => (H t : ℝ)) (fun _ => D) x () = 0) := by
  classical
  let W := WithTop NNReal × (NNReal → WithTop NNReal)
  let Z (t : NNReal) (w : W) : ℝ :=
    if (t : WithTop NNReal) < w.1 then x - ((w.2 t).untopD 0 : NNReal) else 0
  have hZm (t : NNReal) : Measurable (Z t) := by
    refine Measurable.ite (measurableSet_lt measurable_const measurable_fst) ?_ measurable_const
    exact measurable_const.sub (NNReal.continuous_coe.measurable.comp
      ((WithTop.measurable_untopD 0).comp ((measurable_pi_apply t).comp measurable_snd)))
  let Q (w : W) := ⨅ q : ℚ, if 0 < (q : ℝ) ∧ Z (Real.toNNReal q) w < 0 then
      (↑(Real.toNNReal q) : WithTop NNReal) else ⊤
  have hQ : Measurable Q := Kyprianou.Ch04.exercise49RationalClockMeasurableV3 Z hZm
  obtain ⟨E,hEm,hE⟩ := Kyprianou.Ch02.measurableUniversalRightTimeEvaluationV1
  let A : Set W := {w | Q w ≠ ⊤} ∩ {w | E ((fun t => Z t w),(Q w).untopD 0) = 0}
  refine ⟨A,(measurableSet_eq_fun hQ measurable_const).compl.inter
    (measurableSet_eq_fun (hEm.comp ((measurable_pi_lambda _ hZm).prodMk
      ((WithTop.measurable_untopD 0).comp hQ))) measurable_const),?_⟩
  intro H D hInit hR
  let w : W := (D,fun t => if (t : WithTop NNReal) < D then (H t : WithTop NNReal) else ⊤)
  have hZ (t : NNReal) : Z t w = if (t : WithTop NNReal) < D then x-(H t : ℝ) else 0 := by
    by_cases ht : (t : WithTop NNReal) < D
    · simp only [Z,w,ht,if_true,WithTop.untopD_coe]
    · simp only [Z,w,ht,if_false]
  have h0 : 0 ≤ Z 0 w := by
    rw [hZ]
    split_ifs with h
    · exact sub_nonneg.mpr (hInit h)
    · rfl
  have hRight (t : NNReal) : ContinuousWithinAt (fun u => Z u w) (Ici t) t := by
    by_cases ht : (t : WithTop NNReal) < D
    · have near : ∀ᶠ u : NNReal in 𝓝[Ici t] t, (u : WithTop NNReal) < D := by
        by_cases hD : D = ⊤
        · exact Eventually.of_forall (fun u => hD ▸ WithTop.coe_lt_top u)
        · obtain ⟨d,hd⟩ := WithTop.ne_top_iff_exists.mp hD
          rw [← hd] at ht
          have hh : ∀ᶠ u : NNReal in 𝓝[Ici t] t, u < d :=
            nhdsWithin_le_nhds (Iio_mem_nhds (WithTop.coe_lt_coe.mp ht))
          filter_upwards [hh] with u hu
          exact hd ▸ WithTop.coe_lt_coe.mpr hu
      have hc : ContinuousWithinAt (fun u => x-(H u : ℝ)) (Ici t) t :=
        continuousWithinAt_const.sub (NNReal.continuous_coe.continuousAt.comp_continuousWithinAt (hR t ht))
      change Tendsto (fun u => Z u w) (𝓝[Ici t] t) (𝓝 (Z t w))
      rw [hZ,if_pos ht]
      apply Tendsto.congr' _ hc
      filter_upwards [near] with u hu
      rw [hZ,if_pos hu]
    · change Tendsto (fun u => Z u w) (𝓝[Ici t] t) (𝓝 (Z t w))
      rw [hZ,if_neg ht]
      apply Tendsto.congr' _ tendsto_const_nhds
      filter_upwards [(self_mem_nhdsWithin : ∀ᶠ u in 𝓝[Ici t] t, u ∈ Ici t)] with u hu
      rw [hZ,if_neg (fun hh => ht ((WithTop.coe_le_coe.mpr hu).trans_lt hh))]
  let Y : NNReal → Unit → ℝ := fun t _ => (H t : ℝ)
  let B := strictUpcrossing Y (fun _ => D) x ()
  have hEq : B = Q w := by
    unfold Q
    rw [← Kyprianou.Ch04.exercise49RationalClockEqV3 (fun u => Z u w) h0 hRight]
    unfold B strictUpcrossing
    apply congrArg sInf
    ext a
    constructor
    · rintro ⟨t,⟨ht0,htD,hy⟩,rfl⟩
      exact ⟨t,rfl,ht0,by rw [hZ,if_pos htD]; exact sub_neg.mpr hy⟩
    · rintro ⟨t,rfl,ht0,ht⟩
      rw [hZ] at ht
      split_ifs at ht with h
      · exact ⟨t,⟨ht0,h,sub_neg.mp ht⟩,rfl⟩
      · exact False.elim ((lt_irrefl (0 : ℝ)) ht)
  change (Q w ≠ ⊤ ∧ E ((fun t => Z t w),(Q w).untopD 0) = 0) ↔
    (B ≠ ⊤ ∧ Y (B.untopD 0) () - x = 0)
  rw [← hEq,hE _ hRight]
  have hAlive (hb : B ≠ ⊤) : ((B.untopD 0 : NNReal) : WithTop NNReal) < D := by
    obtain ⟨_,⟨t,⟨ht0,htD,hy⟩,rfl⟩,_⟩ := sInf_lt_iff.mp (lt_top_iff_ne_top.mpr hb)
    have hB : B ≤ (t : WithTop NNReal) := sInf_le ⟨t,⟨ht0,htD,hy⟩,rfl⟩
    obtain ⟨r,hr⟩ := WithTop.ne_top_iff_exists.mp hb
    rw [← hr,WithTop.untopD_coe]
    exact (hr ▸ hB).trans_lt htD
  constructor <;> rintro ⟨hB,hv⟩ <;> refine ⟨hB,?_⟩
  · rw [hZ,if_pos (hAlive hB)] at hv
    change (H (B.untopD 0) : ℝ) - x = 0
    linarith
  · rw [hZ,if_pos (hAlive hB)]
    change (H (B.untopD 0) : ℝ) - x = 0 at hv
    linarith


theorem solution
    {Ω Ω' : Type} [MeasurableSpace Ω] [MeasurableSpace Ω']
    (P : Measure Ω) (P' : Measure Ω')
    (H : NNReal → Ω → NNReal) (H' : NNReal → Ω' → NNReal)
    (D : Ω → WithTop NNReal) (D' : Ω' → WithTop NNReal) (x : ℝ) (hx : 0 < x)
    (hInit : ∀ᵐ w ∂P, (0 : WithTop NNReal) < D w → (H 0 w : ℝ) ≤ x)
    (hInit' : ∀ᵐ w ∂P', (0 : WithTop NNReal) < D' w → (H' 0 w : ℝ) ≤ x)
    (hRc : ∀ᵐ w ∂P, ∀ t : NNReal, (t : WithTop NNReal) < D w →
      ContinuousWithinAt (fun u => H u w) (Ici t) t)
    (hRc' : ∀ᵐ w ∂P', ∀ t : NNReal, (t : WithTop NNReal) < D' w →
      ContinuousWithinAt (fun u => H' u w) (Ici t) t) :
    let K := fun w => (D w,fun t : NNReal => if (t : WithTop NNReal) < D w then
      (H t w : WithTop NNReal) else ⊤)
    let K' := fun w => (D' w,fun t : NNReal => if (t : WithTop NNReal) < D' w then
      (H' t w : WithTop NNReal) else ⊤)
    Measurable K → Measurable K' → P.map K = P'.map K' →
    creepingProbability P (fun t w => (H t w : ℝ)) D x =
      creepingProbability P' (fun t w => (H' t w : ℝ)) D' x := by
  dsimp only
  intro hm hm' hMap
  obtain ⟨A,hAm,hA⟩ := stoppedNonnegativeHeightCreepingBorelTestV1 x hx
  let K := fun w => (D w,fun t : NNReal => if (t : WithTop NNReal) < D w then
      (H t w : WithTop NNReal) else ⊤)
  let K' := fun w => (D' w,fun t : NNReal => if (t : WithTop NNReal) < D' w then
      (H' t w : WithTop NNReal) else ⊤)
  have hp : K ⁻¹' A =ᵐ[P] {w | PassageFinite (fun t w => (H t w : ℝ)) D x w ∧
      passageOvershoot (fun t w => (H t w : ℝ)) D x w = 0} := by
    filter_upwards [hInit,hRc] with w hi hr
    exact propext (hA (fun t => H t w) (D w) hi hr)
  have hq : K' ⁻¹' A =ᵐ[P'] {w | PassageFinite (fun t w => (H' t w : ℝ)) D' x w ∧
      passageOvershoot (fun t w => (H' t w : ℝ)) D' x w = 0} := by
    filter_upwards [hInit',hRc'] with w hi hr
    exact propext (hA (fun t => H' t w) (D' w) hi hr)
  unfold creepingProbability
  rw [← measure_congr hp,← measure_congr hq,← Measure.map_apply hm hAm,← Measure.map_apply hm' hAm,hMap]

