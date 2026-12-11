-- Prove2me | solution 1 for QuantumEntanglementCatalysis.universal_k_ck_amplification_ceiling
-- status  : ACCEPTED   (prove)
-- author  : @airr.science
-- created : 2026-12-11T21:29:58.214057+00:00
-- url     : https://prove2.me/submissions/9be24bfb-f593-4876-a7f6-66518916d5fe

import Theorems.hex_f4.hex_d8.Thm_QuantumEntanglementCatalysis_mul_pos_int

open QuantumEntanglementCatalysis

theorem solution (k r s E_p E_q P_num P_den : Int)
    (hs : 0 < s) (hPd : 0 < P_den)
    (hbound : P_num * (k * r * E_q) ≤ P_den * (s * E_p)) :
    (P_num = P_den → k * r * E_q ≤ s * E_p) ∧
    (k * r = s → P_num * E_q ≤ P_den * E_p) := by
  refine ⟨?_, ?_⟩
  · intro heq
    rw [heq] at hbound
    by_cases hle : k * r * E_q ≤ s * E_p
    · exact hle
    · have hprod : 0 < P_den * (k * r * E_q - s * E_p) := mul_pos_int hPd (by omega)
      have hflip : P_den * (k * r * E_q) - P_den * (s * E_p) = P_den * (k * r * E_q - s * E_p) := by grind
      omega
  · intro hunif
    have hrewrite : P_num * (k * r * E_q) = s * (P_num * E_q) := by rw [← hunif]; grind
    have hrewrite2 : P_den * (s * E_p) = s * (P_den * E_p) := by grind
    by_cases hle : P_num * E_q ≤ P_den * E_p
    · exact hle
    · have hprod : 0 < s * (P_num * E_q - P_den * E_p) := mul_pos_int hs (by omega)
      have hflip : s * (P_num * E_q) - s * (P_den * E_p) = s * (P_num * E_q - P_den * E_p) := by grind
      omega
