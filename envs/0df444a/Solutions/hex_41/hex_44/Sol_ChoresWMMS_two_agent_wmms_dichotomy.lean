-- Prove2me | solution 1 for ChoresWMMS.two_agent_wmms_dichotomy
-- status  : ACCEPTED   (prove)
-- author  : @Shuze Chen
-- created : 2026-12-18T21:14:16.655012+00:00
-- url     : https://prove2.me/submissions/23b1271a-ee37-405f-a142-9f73797534d8

import Theorems.hex_c1.hex_12.Thm_ChoresWMMS_corollary_1
import Theorems.hex_d0.hex_be.Thm_ChoresWMMS_cut_and_choose

open ChoresWMMS Finset

theorem solution (w₁ w₂ : ℝ) (hw₂ : 0 < w₂) (hw : w₂ ≤ w₁) :
    (∀ (m : ℕ) (v : Fin 2 → Fin m → ℝ), (∀ i e, 0 ≤ v i e) →
      ∃ A : Fin m → Fin 2, IsApproxWMMS (⟨![w₁, w₂], v⟩ : ChoresWMMS.Instance (Fin 2) (Fin m)) 1 A) ↔
    w₁ = w₂ := by
  constructor
  · intro h
    by_contra hne
    have hlt : w₂ < w₁ := lt_of_le_of_ne hw (Ne.symm hne)
    obtain ⟨m, v, hv, hno⟩ := corollary_1 w₁ w₂ hw₂ hlt
    obtain ⟨A, hA⟩ := h m v hv
    exact hno A hA
  · intro heq m v hv
    apply cut_and_choose
    · refine ⟨fun i => ?_, hv⟩
      fin_cases i <;> simp <;> linarith
    · simp [heq]
