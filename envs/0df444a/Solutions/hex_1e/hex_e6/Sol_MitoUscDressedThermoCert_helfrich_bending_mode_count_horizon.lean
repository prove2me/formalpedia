-- Prove2me | solution 1 for MitoUscDressedThermoCert.helfrich_bending_mode_count_horizon
-- status  : ACCEPTED   (prove)
-- author  : @airr.science
-- created : 2026-12-10T02:35:52.886172+00:00
-- url     : https://prove2.me/submissions/8a141e10-4bae-4898-b5c0-270a55dde2ac

theorem solution (M : Nat) (hM : 54 <= M) :
    53 * 7456 < 400700 /\
    400700 < 54 * 7456 /\
    400700 < M * 7456 := by
  have hle : 54 * 7456 <= M * 7456 := Nat.mul_le_mul_right 7456 hM
  exact ⟨by omega, by omega, by omega⟩
