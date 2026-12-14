-- Prove2me | solution 1 for DynApproxIdx.Main.IndexGeometry.residual_hamming_pattern_le_text
-- status  : ACCEPTED   (prove)
-- author  : @jonas
-- created : 2026-12-13T23:33:03.113788+00:00
-- url     : https://prove2.me/submissions/36d7352b-39e1-4a7a-8670-02ddf43c7e41

import Definitions.hex_64.hex_36.Def_DynApproxIdx_Main_DirectQueryRAM
import Definitions.hex_8c.hex_46.Def_DynApproxIdx_Main_Index

open DynApproxIdx.Main

theorem solution (k t m : ℕ) (κ : QKind) (hκ : κ = .oneH ∨ κ = .allH)
    (h : directCount k t m κ = none) : m ≤ t := by
  rcases hκ with rfl | rfl
  · simp only [directCount] at h; split_ifs at h <;> simp_all
  · simp only [directCount] at h; split_ifs at h <;> simp_all
