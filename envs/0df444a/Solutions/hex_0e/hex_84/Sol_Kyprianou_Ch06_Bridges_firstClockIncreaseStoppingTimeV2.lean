-- Prove2me | solution 1 for Kyprianou.Ch06.Bridges.firstClockIncreaseStoppingTimeV2
-- status  : ACCEPTED   (prove)
-- author  : @WillR
-- created : 2026-11-29T10:39:27.032278+00:00
-- url     : https://prove2.me/submissions/8484d4e1-88a3-4b54-a8f5-769d99dc4da8

import Mathlib
import Definitions.hex_6b.hex_3b.Def_Kyprianou_Ch06_CanonicalExcursionMarksAndConfigurationV2
import Definitions.hex_18.hex_26.Def_Kyprianou_Ch06_AdmissibleLocalTime
open MeasureTheory Filter
open scoped NNReal
set_option autoImplicit false
open Kyprianou.Ch06

/-- The first strict increase above the adapted clock value at a deterministic time n is a stopping time. -/
theorem solution
    {Omega : Type} [MeasurableSpace Omega]
    (F : NNReal → MeasurableSpace Omega)
    (L : NNReal → Omega → NNReal)
    (hF : IsFiltration F) (hR : IsRightContinuousFiltration F)
    (hA : ∀ t, @Measurable Omega NNReal (F t) inferInstance (L t))
    (P : Measure Omega) (hM : ∀ᵐ w ∂P, Monotone (fun t => L t w))
    (hC : ∀ t (A : Set Omega), P A = 0 → @MeasurableSet Omega (F t) A) (n : NNReal) :
    IsStopTime F (fun w => excursionInverseClockV2 L (L n w) w) := by
  intro t
  by_cases htn : n ≤ t
  swap
  · apply hC t
    apply measure_mono_null _ (ae_iff.mp hM)
    intro w hw hm
    have hlow : (n : WithTop NNReal) ≤ excursionInverseClockV2 L (L n w) w := by
      unfold excursionInverseClockV2
      apply le_sInf
      rintro _ ⟨v, hv, rfl⟩
      exact WithTop.coe_le_coe.mpr (le_of_not_gt (fun hvn =>
        (not_lt_of_ge (hm hvn.le)) hv))
    exact htn (WithTop.coe_le_coe.mp (hlow.trans hw))
  rw [hR t, MeasurableSpace.measurableSet_iInf]
  intro u
  let Q := {q : ℚ // t < (q : ℝ).toNNReal ∧ (q : ℝ).toNNReal < u.1}
  let _ : MeasurableSpace Omega := F u.1
  let A := {w | excursionInverseClockV2 L (L n w) w ≤ (t : WithTop NNReal)}
  let B := ⋂ q : Q, {w | L n w < L (q.1 : ℝ).toNNReal w}
  let N := {w | ¬ Monotone (fun t => L t w)}
  have hN : P N = 0 := ae_iff.mp hM
  have hEq (w : Omega) (hm : Monotone (fun t => L t w)) : w ∈ A ↔ w ∈ B := by
    change (excursionInverseClockV2 L (L n w) w ≤ (t : WithTop NNReal)) ↔ _
    simp only [B, Set.mem_iInter, Set.mem_ofPred_eq]
    constructor
    · intro hw q
      have hq : excursionInverseClockV2 L (L n w) w < ((q.1 : ℝ).toNNReal : WithTop NNReal) :=
        lt_of_le_of_lt hw (WithTop.coe_lt_coe.mpr q.2.1)
      obtain ⟨_, ⟨v, hv, rfl⟩, hlt⟩ := sInf_lt_iff.mp hq
      exact lt_of_lt_of_le hv (hm (WithTop.coe_lt_coe.mp hlt).le)
    · intro hw
      by_contra hn
      have ht : (t : WithTop NNReal) < excursionInverseClockV2 L (L n w) w := lt_of_not_ge hn
      by_cases hh : excursionInverseClockV2 L (L n w) w = ⊤
      · obtain ⟨q, _, hq, hqu⟩ := (NNReal.lt_iff_exists_rat_btwn t u.1).mp u.2
        have hle : excursionInverseClockV2 L (L n w) w ≤ ((q : ℝ).toNNReal : WithTop NNReal) :=
          sInf_le ⟨(q : ℝ).toNNReal, hw ⟨q, hq, hqu⟩, rfl⟩
        exact (not_le_of_gt (WithTop.coe_lt_top _)) (hh ▸ hle)
      · obtain ⟨v, hv⟩ := WithTop.ne_top_iff_exists.mp hh
        have htv : t < v := WithTop.coe_lt_coe.mp (hv ▸ ht)
        obtain ⟨q, _, hq, hqu⟩ :=
          (NNReal.lt_iff_exists_rat_btwn t (min v u.1)).mp (lt_min htv u.2)
        have hle : excursionInverseClockV2 L (L n w) w ≤ ((q : ℝ).toNNReal : WithTop NNReal) :=
          sInf_le ⟨(q : ℝ).toNNReal, hw ⟨q, hq, (lt_min_iff.mp hqu).2⟩, rfl⟩
        exact (not_le_of_gt (WithTop.coe_lt_coe.mpr (lt_min_iff.mp hqu).1))
          (hv ▸ hle)
  have hB : @MeasurableSet Omega (F u.1) B := by
    refine MeasurableSet.iInter (fun q => ?_)
    exact hF.1 q.2.2.le _ (measurableSet_lt
      ((hA n).mono (hF.1 (htn.trans q.2.1.le)) le_rfl)
      (hA (q.1 : ℝ).toNNReal))
  have hAN : P (A ∩ N) = 0 := measure_mono_null Set.inter_subset_right hN
  have hDecomp : A = (B \ N) ∪ (A ∩ N) := by
    ext w
    by_cases hw : w ∈ N
    · simp [hw]
    · simp [hw, hEq w (not_not.mp hw)]
  change @MeasurableSet Omega (F u.1) A; rw [hDecomp]
  exact (hB.diff (hC u.1 N hN)).union (hC u.1 (A ∩ N) hAN)

