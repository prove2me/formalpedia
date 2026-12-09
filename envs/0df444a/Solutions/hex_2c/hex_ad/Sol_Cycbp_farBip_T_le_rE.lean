-- Prove2me | solution 1 for Cycbp.farBip_T_le_rE
-- status  : ACCEPTED   (prove)
-- author  : @Secousses
-- created : 2026-12-09T07:09:22.714152+00:00
-- url     : https://prove2.me/submissions/a2c6fb89-4e71-41bb-abd6-0852822f30d2

import Definitions.hex_ab.hex_1f.Def_FMS1_Even_RE
import Mathlib.Data.Nat.Log
import Mathlib.Tactic.Linarith

theorem solution {k n T : ℕ} (hk : 4 ≤ k) (hT : 2 ≤ T) (hn : (k - 1) ^ T ≤ n) :
    T ≤ Cycbp.rE n k := by
  obtain ⟨m, rfl⟩ : ∃ m, k = m + 4 := ⟨k - 4, by omega⟩
  obtain ⟨s, rfl⟩ : ∃ s, T = s + 2 := ⟨T - 2, by omega⟩
  have hbase : m + 4 - 1 = m + 3 := by omega
  rw [hbase] at hn
  show s + 2 ≤ Nat.clog (m + 4 - 1) (2 * n + (m + 4) ^ 2 - 5 * (m + 4))
  rw [hbase]
  have hAlt : (m + 3) ^ (s + 1) < (m + 3) ^ (s + 2) :=
    Nat.pow_lt_pow_right (by omega) (by omega)
  have hQle : (m + 3) ^ 2 ≤ (m + 3) ^ (s + 2) :=
    pow_le_pow_right' (by omega) (by omega)
  have hexp : (m + 4) ^ 2 = (m + 3) ^ 2 + 2 * m + 7 := by ring
  have hexp2 : (m + 3) ^ 2 = m ^ 2 + 6 * m + 9 := by ring
  have hPle : (m + 3) ^ (s + 2) ≤ 2 * n + (m + 4) ^ 2 - 5 * (m + 4) := by
    omega
  have hlt : s + 1 < Nat.clog (m + 3) (2 * n + (m + 4) ^ 2 - 5 * (m + 4)) :=
    (Nat.lt_clog_iff_pow_lt (by omega)).mpr (lt_of_lt_of_le hAlt hPle)
  omega
