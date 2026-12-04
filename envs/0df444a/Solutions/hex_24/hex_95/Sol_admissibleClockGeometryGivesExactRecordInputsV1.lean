-- Prove2me | solution 1 for admissibleClockGeometryGivesExactRecordInputsV1
-- status  : ACCEPTED   (prove)
-- author  : @WillR
-- created : 2026-12-04T00:26:39.69819+00:00
-- url     : https://prove2.me/submissions/484f129e-2511-4048-8155-093e4d80fe20

import Definitions.hex_cd.hex_69.Def_Kyprianou_Ch06_IndexedExcursion
import Definitions.hex_98.hex_88.Def_Kyprianou_Ch06_RunningMaximumAndContact
import Mathlib.Topology.Instances.NNReal.Lemmas
import Theorems.hex_8a.hex_93.Thm_actualLadderLeftCoordinatesAtNewChronologicalRecordV1
import Mathlib.Data.Real.Basic
import Mathlib.Tactic.Linarith

open Set Filter MeasureTheory Kyprianou.Ch06
open scoped NNReal ENNReal Topology
set_option autoImplicit false
open Set Filter Kyprianou.Ch06
open scoped NNReal
open scoped NNReal Topology

private theorem inverseClockAtStrictRecordMayUseClockLeftLevelV1
    {Ω : Type} (L : NNReal → Ω → NNReal) (w : Ω)
    (t : NNReal) (ht : 0 < t) (hm : Monotone (fun u => L u w))
    (s : NNReal) (hs : s = sSup ((fun u => L u w) '' Iio t))
    (hRight : ∀ u > t, s < L u w) :
    inverseLocalTime L s w = (t : WithTop NNReal) ∧
      ∀ r < s, inverseLocalTime L r w < (t : WithTop NNReal) := by
  let E : Set NNReal := (fun u => L u w) '' Iio t
  have hN : E.Nonempty := ⟨L 0 w,0,ht,rfl⟩
  have hB : BddAbove E := ⟨L t w,by rintro _ ⟨u,hu,rfl⟩; exact hm (le_of_lt hu)⟩
  have hBelow (u : NNReal) (hu : u < t) : L u w ≤ s := by
    rw [hs]
    exact le_csSup hB ⟨u,hu,rfl⟩
  constructor
  · apply le_antisymm
    · by_contra! h
      obtain ⟨a,ha,hb⟩ := exists_between h
      obtain ⟨u,rfl⟩ := WithTop.ne_top_iff_exists.mp (ne_of_lt (hb.trans_le le_top))
      exact hb.not_ge (sInf_le ⟨u,hRight u (WithTop.coe_lt_coe.mp ha),rfl⟩)
    · apply le_sInf
      rintro _ ⟨u,hu,rfl⟩
      exact WithTop.coe_le_coe.mpr (le_of_not_gt (fun h => hu.not_ge (hBelow u h)))
  · intro r hr
    rw [hs] at hr
    obtain ⟨_,⟨u,hu,rfl⟩,hru⟩ := exists_lt_of_lt_csSup hN hr
    have hle : inverseLocalTime L r w ≤ (u : WithTop NNReal) := sInf_le ⟨u,hru,rfl⟩
    exact hle.trans_lt (WithTop.coe_lt_coe.mpr hu)

/-- The pre-record clock level is positive at any positive chronological
time whose admissible clock already starts sampling at zero. A positive
new record witnessed by post-record clock growth is therefore sampled
at a legitimate own strict crossing label. -/
private theorem originalRecordUsesPositiveOwnLadderClockLevelV1
    {Ω : Type} (L : NNReal → Ω → NNReal) (w : Ω)
    (h0 : inverseLocalTime L 0 w = (0:WithTop NNReal))
    (hm : Monotone (fun u => L u w))
    (t : NNReal) (ht : 0 < t) :
    let s := sSup ((fun u => L u w) '' Iio t)
    (∀ u > t, s < L u w) →
    0 < s ∧ inverseLocalTime L s w = (t:WithTop NNReal) ∧
      (∀ r < s, inverseLocalTime L r w < (t:WithTop NNReal)) := by
  dsimp only
  intro hu
  let s := sSup ((fun u => L u w) '' Iio t)
  have hP : ∃ u < t, 0 < L u w := by
    by_contra! h
    have hT : (t:WithTop NNReal) ≤ inverseLocalTime L 0 w := by
      apply le_sInf
      rintro _ ⟨u,hu,rfl⟩
      exact WithTop.coe_le_coe.mpr (le_of_not_gt (fun ht => (not_lt_of_ge (h u ht)) hu))
    rw [h0] at hT
    change (t:WithTop NNReal) ≤ ((0:NNReal):WithTop NNReal) at hT
    exact ht.not_ge (WithTop.coe_le_coe.mp hT)
  obtain ⟨u,hu',hpos⟩ := hP
  have hs : 0 < s := hpos.trans_le (le_csSup
    ⟨L t w,by rintro _ ⟨r,hr,rfl⟩; exact hm hr.le⟩ ⟨u,hu',rfl⟩)
  exact ⟨hs,inverseClockAtStrictRecordMayUseClockLeftLevelV1 L w t ht hm s rfl hu⟩

private theorem firstInverseSampleLabelEqualsItsChronologicalPrelevelV1
    {Ω : Type} (L : NNReal → Ω → NNReal) (w : Ω) (s t : NNReal)
    (hInv : inverseLocalTime L s w = (t:WithTop NNReal))
    (hEarlier : ∀ r < s, inverseLocalTime L r w < (t:WithTop NNReal)) :
    s = sSup ((fun u => L u w) '' Iio t) := by
  let A : Set NNReal := (fun u => L u w) '' Iio t
  change s = sSup A
  have hUp (u : NNReal) (hu : u < t) : L u w ≤ s := by
    by_contra! hs
    have hh : inverseLocalTime L s w ≤ (u:WithTop NNReal) := sInf_le ⟨u,hs,rfl⟩
    rw [hInv,WithTop.coe_le_coe] at hh
    exact hu.not_ge hh
  have hBd : BddAbove A := ⟨s,by rintro _ ⟨u,hu,rfl⟩; exact hUp u hu⟩
  have hLow (r : NNReal) (hr : r < s) : r < sSup A := by
    have he : ∃ u < t, r < L u w := by
      by_contra! hn
      have hGe : (t:WithTop NNReal) ≤ inverseLocalTime L r w := by
        apply le_sInf
        rintro _ ⟨u,hu,rfl⟩
        apply WithTop.coe_le_coe.mpr
        by_contra! hut
        exact hu.not_ge (hn u hut)
      exact (hEarlier r hr).not_ge hGe
    obtain ⟨u,hu,hh⟩ := he
    exact hh.trans_le (le_csSup hBd ⟨u,hu,rfl⟩)
  apply le_antisymm
  · by_contra! hr
    exact (lt_irrefl _) (hLow (sSup A) hr)
  · by_cases hE : A.Nonempty
    · exact csSup_le hE (by rintro _ ⟨u,hu,rfl⟩; exact hUp u hu)
    · simpa [Set.not_nonempty_iff_eq_empty.mp hE] using (show 0 ≤ s from zero_le)

theorem solution
    {Ω : Type} (X : NNReal → Ω → ℝ) (L : NNReal → Ω → NNReal) (w : Ω)
    (h0 : inverseLocalTime L 0 w = (0:WithTop NNReal))
    (hX0 : X 0 w = 0)
    (hR : ∀ t : NNReal, ContinuousWithinAt (fun u => X u w) (Ici t) t)
    (hB : ∀ t : NNReal, BddAbove ((fun u => X u w) '' Icc 0 t))
    (hm : Monotone (fun u => L u w))
    (hSupp : HasLocalTimeSupportAtMaximum X L w)
    (hAfter : ∀ (t : NNReal), 0 < t → ∀ x : ℝ,
      (∀ r < t, runningMaximum X r w ≤ x) → x < X t w →
      ∀ u > t, sSup ((fun a => L a w) '' Iio t) < L u w)
    (hLast : ∀ (t : NNReal), 0 < t →
      let g := sSup {u : NNReal | u < t ∧ X u w = runningMaximum X u w}
      let s := sSup ((fun a => L a w) '' Iio t)
      g < t → 0 < g →
        (∃ r < s, inverseLocalTime L r w = (g:WithTop NNReal)) ∨
        (∀ b : ℝ, b < runningMaximum X g w →
          ∃ a < g, b < runningMaximum X a w)) :
    let M (t : NNReal) := runningMaximum X t w
    let G (t : NNReal) := sSup {u : NNReal | u < t ∧ X u w = M u}
    let τ (s : NNReal) := inverseLocalTime L s w
    let H (s : NNReal) := M ((τ s).untopD 0)
    let HL (s : NNReal) := sSup {z : ℝ | ∃ r < s, z = H r}
    let P (t : NNReal) := sSup {z : ℝ | ∃ r < t, z = X r w}
    (∀ (x : ℝ) (t : NNReal), 0 < t → (∀ r < t, M r ≤ x) → x < X t w →
      ∃ s : NNReal, 0 < s ∧ τ s = (t:WithTop NNReal) ∧
        (∀ r < s, τ r < (t:WithTop NNReal))) ∧
    (∀ (s t : NNReal), 0 < s → 0 < t → τ s = (t:WithTop NNReal) →
      (∀ r < s, τ r < (t:WithTop NNReal)) →
      inverseLocalTimeLeft L s w = (G t:WithTop NNReal) ∧ HL s = P t) := by
  dsimp only
  constructor
  · intro x t ht htMinus htValue
    exact ⟨sSup ((fun u => L u w) '' Iio t),
      originalRecordUsesPositiveOwnLadderClockLevelV1 L w h0 hm t ht
        (hAfter t ht x htMinus htValue)⟩
  · intro s t hs ht hτ hEarlier
    have hLabel := firstInverseSampleLabelEqualsItsChronologicalPrelevelV1
      L w s t hτ hEarlier
    refine actualLadderLeftCoordinatesAtNewChronologicalRecordV1 X L w s t hs ht
      hX0 hR hB hm hSupp hLabel hEarlier ?_
    intro hg ht'
    simpa only [← hLabel] using hLast t ht hg ht'
