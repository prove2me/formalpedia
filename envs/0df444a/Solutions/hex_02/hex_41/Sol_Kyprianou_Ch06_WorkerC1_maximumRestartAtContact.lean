-- Prove2me | solution 1 for Kyprianou.Ch06.WorkerC1.maximumRestartAtContact
-- status  : ACCEPTED   (prove)
-- author  : @WillR
-- created : 2026-11-30T05:02:34.108685+00:00
-- url     : https://prove2.me/submissions/1c792c7d-ac4d-4d95-bc27-8cb61353956f

import Mathlib
import Mathlib
import Definitions.hex_98.hex_88.Def_Kyprianou_Ch06_RunningMaximumAndContact
open Set Kyprianou.Ch06
open scoped NNReal
set_option autoImplicit false
theorem solution
    {Omega : Type} (X : NNReal → Omega → Real) (w : Omega)
    (s : NNReal) (hs : X s w = runningMaximum X s w)
    (hb : ∀ t, BddAbove ((fun r => X r w) '' Icc 0 t)) :
    ∀ t : NNReal,
      let Y : NNReal → Omega → Real := fun r v => X (s+r) v - X s v
      runningMaximum Y t w = runningMaximum X (s+t) w - X s w ∧
      (t ∈ MaximumContactTimes Y w ↔ s+t ∈ MaximumContactTimes X w) := by
  intro t
  let Y : NNReal → Omega → Real := fun r v => X (s+r) v - X s v
  let A := (fun r => Y r w) '' Icc 0 t
  have hA : A.Nonempty := ⟨Y 0 w,0,⟨le_rfl,zero_le⟩,rfl⟩
  obtain ⟨b,hb'⟩ := hb (s+t)
  have hAb : BddAbove A := by
    refine ⟨b-X s w,?_⟩
    rintro _ ⟨r,hr,rfl⟩
    exact sub_le_sub_right (hb' ⟨s+r,⟨zero_le,add_le_add_right hr.2 s⟩,rfl⟩) _
  have hnonneg : 0 ≤ sSup A := by
    have hh : Y 0 w ≤ sSup A := le_csSup hAb ⟨0,⟨le_rfl,zero_le⟩,rfl⟩
    simpa [Y] using hh
  have hEq : sSup A = runningMaximum X (s+t) w - X s w := by
    apply le_antisymm
    · apply csSup_le hA
      rintro _ ⟨r,hr,rfl⟩
      exact sub_le_sub_right (le_csSup (hb (s+t)) ⟨s+r,⟨zero_le,add_le_add_right hr.2 s⟩,rfl⟩) _
    · apply sub_le_iff_le_add.mpr
      apply csSup_le
      · exact ⟨X 0 w,0,⟨le_rfl,zero_le⟩,rfl⟩
      · rintro _ ⟨r,hr,rfl⟩
        by_cases hrs : r ≤ s
        · have h := le_csSup (hb s) ⟨r,⟨zero_le,hrs⟩,rfl⟩
          change X r w ≤ runningMaximum X s w at h
          rw [← hs] at h
          linarith
        · have hsr := le_of_not_ge hrs
          have hrt : r-s ≤ t := (tsub_le_iff_right).2 (by simpa [add_comm] using hr.2)
          have h : Y (r-s) w ≤ sSup A := le_csSup hAb ⟨r-s,⟨zero_le,hrt⟩,rfl⟩
          simp only [Y,add_tsub_cancel_of_le hsr] at h
          linarith
  refine ⟨hEq,?_⟩
  change X (s+t) w - X s w = sSup A ↔ X (s+t) w = runningMaximum X (s+t) w
  rw [hEq,sub_left_inj]
