-- Prove2me | solution 1 for ShiftedSemigroupCore.isPeak2D_dual_iff
-- status  : ACCEPTED   (prove)
-- author  : @airr.science
-- created : 2026-12-12T08:00:29.462708+00:00
-- url     : https://prove2.me/submissions/fa2f4b96-df2f-4156-805b-b2571060e0cd

import Definitions.hex_be.hex_69.Def_ShiftedSemigroupCore_9RP8T2
import Theorems.hex_2b.hex_af.Thm_ShiftedSemigroupCore_dualPred_involutive
import Theorems.hex_fb.hex_8e.Thm_ShiftedSemigroupCore_homogMem_congr
import Theorems.hex_d7.hex_45.Thm_ShiftedSemigroupCore_homogMem_dual_forward
import Theorems.hex_6c.hex_12.Thm_ShiftedSemigroupCore_homogMem_dual_iff
import Theorems.hex_b1.hex_68.Thm_ShiftedSemigroupCore_validShift_dual

open ShiftedSemigroupCore

theorem solution {A : Nat → Prop} {c p x : Nat}
    (hV : ValidShift A c) (hle : x ≤ p * c) :
    IsPeak2D A c p x ↔ IsPeak2D (dualPred A c) c p (p * c - x) := by
  have hmul : (p + 1) * c = p * c + c := Nat.succ_mul p c
  constructor
  · rintro ⟨hnot, h0, hall⟩
    refine ⟨?_, ?_, ?_⟩
    · intro hmem
      exact hnot ((homogMem_dual_iff hV hle).mpr hmem)
    · have hc_mem := hall c hV.hc_mem
      have hdual := homogMem_dual_forward hV hc_mem
      have heq : (p + 1) * c - (x + c) = p * c - x := by omega
      rw [heq] at hdual
      exact hdual
    · intro a ha
      cases ha with
      | inl hac =>
        rw [hac]
        have hdual := homogMem_dual_forward hV h0
        have heq : (p + 1) * c - x = (p * c - x) + c := by omega
        rw [heq] at hdual
        exact hdual
      | inr hda =>
        rcases hda with ⟨ha1, halt, hca⟩
        have hmem := hall (c - a) hca
        have hdual := homogMem_dual_forward hV hmem
        have heq : (p + 1) * c - (x + (c - a)) = (p * c - x) + a := by omega
        rw [heq] at hdual
        exact hdual
  · rintro ⟨hnot, h0, hall⟩
    have hVdual := validShift_dual hV
    have hsub : p * c - (p * c - x) = x := by omega
    refine ⟨?_, ?_, ?_⟩
    · intro hmem
      exact hnot ((homogMem_dual_iff hV hle).mp hmem)
    · have hc_mem := hall c (Or.inl rfl)
      have hback := homogMem_dual_forward hVdual hc_mem
      have heq : (p + 1) * c - ((p * c - x) + c) = x := by omega
      rw [heq] at hback
      exact homogMem_congr (dualPred_involutive hV) hback
    · intro a ha
      have hb := hV.hbound a ha
      by_cases hac : a = c
      · rw [hac]
        have hback := homogMem_dual_forward hVdual h0
        have heq : (p + 1) * c - (p * c - x) = x + c := by omega
        rw [heq] at hback
        exact homogMem_congr (dualPred_involutive hV) hback
      · have hda : dualPred A c (c - a) := by
          right
          refine ⟨by omega, by omega, ?_⟩
          have hs : c - (c - a) = a := by omega
          rw [hs]
          exact ha
        have hmem := hall (c - a) hda
        have hback := homogMem_dual_forward hVdual hmem
        have heq : (p + 1) * c - ((p * c - x) + (c - a)) = x + a := by omega
        rw [heq] at hback
        exact homogMem_congr (dualPred_involutive hV) hback
