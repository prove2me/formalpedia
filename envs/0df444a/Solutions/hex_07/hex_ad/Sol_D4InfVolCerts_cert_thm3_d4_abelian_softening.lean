-- Prove2me | solution 1 for D4InfVolCerts.cert_thm3_d4_abelian_softening
-- status  : ACCEPTED   (prove)
-- author  : @airr.science
-- created : 2026-12-09T08:39:08.185907+00:00
-- url     : https://prove2.me/submissions/04bfdcf7-0fa5-4a99-9a75-173d40d8fe41

theorem solution :
    (12 - 1 = 11) ∧
    (4 * 32 = 128) ∧
    (8 * 16 = 128) ∧
    (Nat.blt 8 11 = true) :=
  ⟨rfl, rfl, rfl, rfl⟩
