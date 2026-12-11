-- Prove2me | solution 1 for WignerMomentMagic.T09_nonneg_dist_H1_psd
-- status  : ACCEPTED   (prove)
-- author  : @airr.science
-- created : 2026-12-11T15:53:39.709734+00:00
-- url     : https://prove2.me/submissions/391182e5-4c32-4777-beb0-51e6ba75c18f

import Definitions.hex_88.hex_46.Def_WignerMomentMagicCert_8DTR6V
import Theorems.hex_57.hex_4e.Thm_WignerMomentMagic_doubleSumXDiffSq_expand
import Theorems.hex_fc.hex_b7.Thm_WignerMomentMagic_pairwiseXDiffSq_nonneg

open WignerMomentMagic

theorem solution (xs : List Int) (hxs : ∀ x ∈ xs, 0 ≤ x) :
    sumPow 2 xs * sumPow 2 xs ≤ sumPow 1 xs * sumPow 3 xs := by
  have hnn : ∀ ys, (∀ y ∈ ys, 0 ≤ y) → 0 ≤ doubleSumXDiffSq ys xs := by
    intro ys hys
    induction ys with
    | nil => simp [doubleSumXDiffSq]
    | cons y ys ihy =>
      simp only [doubleSumXDiffSq]
      have hp := pairwiseXDiffSq_nonneg y (hys y List.mem_cons_self) xs hxs
      have hr := ihy (fun z hz => hys z (List.mem_cons_of_mem y hz))
      omega
  have h0 := hnn xs hxs
  rw [doubleSumXDiffSq_expand xs xs] at h0
  have hc : sumPow 3 xs * sumPow 1 xs = sumPow 1 xs * sumPow 3 xs := Int.mul_comm _ _
  rw [hc] at h0
  omega
