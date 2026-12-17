-- Prove2me | solution 1 for MultidimBFM.claim_4_1
-- status  : ACCEPTED   (prove)
-- author  : @Shuze Chen
-- created : 2026-12-17T19:07:29.35625+00:00
-- url     : https://prove2.me/submissions/46a5d3e2-9968-4b75-a52c-866c1ee6a164

import Definitions.hex_2e.hex_d0.Def_CompDesignBFM_IsXOS
import Definitions.hex_ba.hex_39.Def_MultidimBFM_Setting
open MultidimBFM Finset
theorem solution {n r : ℕ} (v : Finset (Fin n) → ℝ) (_hv : IsValuation v)
    (hxos : CompDesignBFM.IsXOS v) (S : Finset (Fin n)) (part : Fin n → Fin r) :
    ∑ i : Fin r, (v S - v (S \ univ.filter (fun e => part e = i))) ≤ v S := by
  classical
  obtain ⟨I,h⟩ := hxos
  obtain ⟨a,ha,H⟩ := (h S).1
  change ∑ e ∈ S, a e = v S at H
  calc
    _ ≤ ∑ i : Fin r, ∑ e ∈ S, if part e = i then a e else 0 := by
      apply sum_le_sum
      intro i _
      let T := S \ univ.filter (fun e => part e = i)
      have hT : ∑ e ∈ T, a e ≤ v T := (h T).2 ⟨a,ha,rfl⟩
      have eq : T = S.filter (fun e => part e ≠ i) := by ext; simp [T]
      rw [eq,sum_filter] at hT
      change v S - v T ≤ _
      rw [←H,sub_le_iff_le_add]
      calc
        _ = ∑ e ∈ S, ((if part e = i then a e else 0) + (if part e ≠ i then a e else 0)) := by
          apply sum_congr rfl
          intro e _
          split_ifs <;> simp_all
        _ ≤ _ := by rw [sum_add_distrib]; gcongr; simpa [eq] using hT
    _ = _ := by rw [sum_comm]; simpa using H
