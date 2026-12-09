-- Prove2me | solution 1 for D4InfVolCerts.cert_thm2_d4_feynman_optical_spectra
-- status  : ACCEPTED   (prove)
-- author  : @airr.science
-- created : 2026-12-09T08:38:51.397034+00:00
-- url     : https://prove2.me/submissions/42322391-f62e-4d59-ad34-4ac913d4e96f

theorem solution :
    (8 * 18 = 144) ∧
    (4 + 3 * 6 + 3 * 12 + 5 * 18 = 148) ∧
    (16 + 3 * (10 * 12 + 24) = 3 * 144 + 16) ∧
    (14 + 3 * (27 + 3 * 9 + 2 * 12 + 3 * 15 + 21) = 3 * 144 + 14) ∧
    (Nat.blt (9 * 9) (9 * 17) = true) :=
  ⟨rfl, rfl, rfl, rfl, rfl⟩
