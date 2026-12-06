-- Prove2me | solution 1 for Kyprianou.Ch09.AppellLane.sourceExpSupMoment
-- status  : ACCEPTED   (prove)
-- author  : @WillR
-- created : 2026-12-06T05:21:28.731482+00:00
-- url     : https://prove2.me/submissions/d396154d-a93f-4794-8b57-12ca2b148a0c

import Definitions.hex_b8.hex_ca.Def_Kyprianou_Ch09_SourceAppell
import Theorems.hex_8d.hex_0e.Thm_Kyprianou_Ch09_AppellLane_rawFiniteSupObserver
import Theorems.hex_71.hex_df.Thm_Kyprianou_Ch09_AppellLane_actualExpMaximumAEMeasurable
import Theorems.hex_51.hex_76.Thm_Kyprianou_Ch09_AppellLane_clockFloorGeometric
import Theorems.hex_e2.hex_b2.Thm_Kyprianou_Ch09_AppellLane_geometricCountMoment
import Definitions.hex_98.hex_88.Def_Kyprianou_Ch06_RunningMaximumAndContact
import Theorems.hex_35.hex_9d.Thm_Kyprianou_Ch09_AppellLane_sourceModelToCh06
import Theorems.hex_2a.hex_a7.Thm_unitSupremumPowerMomentFromPositiveLargeLevyJumpsV1
import Theorems.hex_47.hex_93.Thm_Kyprianou_Ch09_AppellLane_fixedShiftWholePathLaw
import Theorems.hex_0d.hex_e5.Thm_Kyprianou_Ch09_AppellLane_unitWindowSupBound
import Theorems.hex_7a.hex_93.Thm_Kyprianou_Ch09_AppellLane_windowPowerMomentEnvelope
import Theorems.hex_7d.hex_68.Thm_Kyprianou_Ch09_AppellLane_exponentialMomentFromWindows
import Theorems.hex_a9.hex_2c.Thm_Kyprianou_Ch01_cadlag_runningSup_bddAbove
set_option autoImplicit false
open MeasureTheory Filter Set Kyprianou.Ch09.B1
open scoped NNReal ENNReal

private theorem unitMomentFromChapterSeven {Ω : Type} [m : MeasurableSpace Ω]
    (P : Measure Ω) [IsProbabilityMeasure P]
    (F : Filtration ℝ≥0 m) (X : ℝ≥0 → Ω → ℝ)
    (levyMeasure : Measure ℝ) (n : ℕ) (hn : 0 < n)
    (hX : Kyprianou.Ch09.B1.SourceModel P X F)
    (hlevyMeasure : Kyprianou.Ch09.B1.IsJumpMeasureFor P X levyMeasure)
    (hm : Kyprianou.Ch09.B1.PositiveJumpMoment levyMeasure n) :
    Integrable (fun w => (Kyprianou.Ch09.B1.pathSupAt X (1 : WithTop ℝ≥0) w)^n) P := by
  obtain ⟨hL, b, σ2, hT⟩ := Kyprianou.Ch09.AppellLane.sourceModelToCh06 P F X levyMeasure hX hlevyMeasure
  have hi : Integrable (fun y : ℝ => y^n) (levyMeasure.restrict (Ioi 1)) := hm
  have hnonneg : 0 ≤ᵐ[levyMeasure.restrict (Ioi 1)] fun y : ℝ => y^n := by
    filter_upwards [ae_restrict_mem measurableSet_Ioi] with y hy
    exact pow_nonneg (zero_le_one.trans (le_of_lt hy)) _
  have hTail := (hasFiniteIntegral_iff_ofReal hnonneg).mp hi.2
  have hMoment := unitSupremumPowerMomentFromPositiveLargeLevyJumpsV1 P X b σ2 levyMeasure hL hT n hn hTail
  have hset : {s : ℝ≥0 | (s : WithTop ℝ≥0) ≤ (1 : WithTop ℝ≥0)} = Icc 0 1 := by
    ext s
    change ((s : WithTop ℝ≥0) ≤ (1 : WithTop ℝ≥0)) ↔ (0 ≤ s ∧ s ≤ 1)
    rw [← WithTop.coe_one, WithTop.coe_le_coe]
    exact ⟨fun h => ⟨zero_le,h⟩, And.right⟩
  simpa only [Kyprianou.Ch09.B1.pathSupAt, hset, Kyprianou.Ch06.runningMaximum] using hMoment

/-- Actual finite-horizon running supremum moment for the source model,
using the verified unit-time Lévy moment and a geometric count of windows. -/
theorem solution {Ω E : Type} [MeasurableSpace Ω] [MeasurableSpace E]
    (P : Measure Ω) [IsProbabilityMeasure P] (ν : Measure E) [IsProbabilityMeasure ν]
    (F : Filtration ℝ≥0 (inferInstance : MeasurableSpace Ω))
    (X : ℝ≥0 → Ω → ℝ) (e : E → WithTop ℝ≥0)
    (jumpMeasure : Measure ℝ) (q : ℝ) (n : ℕ)
    (hX : SourceModel P X F) (hClock : AEMeasurable e ν)
    (hJump : IsJumpMeasureFor P X jumpMeasure)
    (hn : 1 ≤ n) (hq : 0 < q) (hmoment : PositiveJumpMoment jumpMeasure n)
    (hExp : ExponentialHorizon ν q e) :
    AEMeasurable (expMaximum X e) (P.prod ν) ∧
    (∀ᵐ p ∂(P.prod ν), 0 ≤ expMaximum X e p) ∧
      Integrable (fun p => expMaximum X e p ^ n) (P.prod ν) := by
  have ⟨_, htail⟩ := hExp.resolve_left (fun h => hq.ne' h.1)
  have ⟨G,hGm,hG⟩ := Kyprianou.Ch09.AppellLane.rawFiniteSupObserver
  let K := fun u : E => Nat.floor (((e u).untopD (0 : ℝ≥0) : ℝ≥0) : ℝ)
  have ⟨hK,hGeom,hCover⟩ := Kyprianou.Ch09.AppellLane.clockFloorGeometric ν q hq e hClock htail
  have hTop : ∀ᵐ u ∂ν, e u ≠ ⊤ := by
    filter_upwards [hCover] with u hu
    exact ne_top_of_le_ne_top WithTop.coe_ne_top hu
  have hNull : ν {η | e η = ⊤} = 0 := by simpa only [ae_iff, not_not] using hTop
  have hY := Kyprianou.Ch09.AppellLane.actualExpMaximumAEMeasurable P ν F X hX e hClock hNull G hGm hG
  have hXm (t : ℝ≥0) : Measurable (X t) := by
    have hFt : Measurable[F t] (X t) := by
      apply Measurable.of_comap_le
      rw [hX.2.1 t]
      apply le_sup_of_le_left
      unfold PerfCorrMSQ.natFiltr
      exact le_iSup_of_le t (le_iSup_of_le le_rfl le_rfl)
    exact hFt.mono (F.le t) le_rfl
  have hC := Kyprianou.Ch09.AppellLane.geometricCountMoment (ν.map K) (Real.exp (-q))
    (Real.exp_pos _) (Real.exp_lt_one_iff.mpr (neg_lt_zero.mpr hq)) n hGeom
  have hUnit := unitMomentFromChapterSeven P F X jumpMeasure n
    (by omega) hX hJump hmoment
  have hShift := fun k : ℕ => Kyprianou.Ch09.AppellLane.fixedShiftWholePathLaw P F X hX (k : ℝ≥0)
  refine ⟨hY, ?_, Kyprianou.Ch09.AppellLane.exponentialMomentFromWindows P ν X hXm hX.1.start_zero
    hX.1.cadlag_ae e hY hTop K hK hCover n hn hC G hGm hG hUnit hShift
    Kyprianou.Ch09.AppellLane.unitWindowSupBound
    (fun μ _ Z hm hz H C hc h0 hi hf hb ht =>
      Kyprianou.Ch09.AppellLane.windowPowerMomentEnvelope P μ Z hm hz H n hn C hc h0 hi hf hb ht)⟩
  filter_upwards [Measure.quasiMeasurePreserving_fst.ae hX.1.cadlag_ae,
    Measure.quasiMeasurePreserving_snd.ae hTop] with p hp he
  rcases h : e p.2 with _ | t
  · exact (he h).elim
  · have hP : ProbabilityTheory.IsCadlag (fun s => X s p.1) := hp
    have hbdd := Kyprianou.Ch01.cadlag_runningSup_bddAbove (fun s => X s p.1) hP t
    unfold expMaximum pathSupAt
    rw [show e p.2 = (t : WithTop ℝ≥0) from h]
    apply le_csSup
    · have hset : ((fun s => X s p.1) '' {s : ℝ≥0 | (s : WithTop ℝ≥0) ≤ (t : WithTop ℝ≥0)}) =
          {z | ∃ s : ℝ≥0, s ≤ t ∧ z = X s p.1} := by
        ext z
        constructor
        · rintro ⟨s,hs,rfl⟩; exact ⟨s, WithTop.coe_le_coe.mp hs,rfl⟩
        · rintro ⟨s,hs,rfl⟩; exact ⟨s, WithTop.coe_le_coe.mpr hs,rfl⟩
      rw [hset]
      exact hbdd
    · exact ⟨0, WithTop.coe_le_coe.mpr (show (0 : ℝ≥0) ≤ t from zero_le), by simp [hX.1.start_zero]⟩
