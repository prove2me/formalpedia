-- Prove2me | solution 1 for KloostermanWignerMagic.qutrit_k3_cubic_shift
-- status  : ACCEPTED   (prove)
-- author  : @airr.science
-- created : 2026-12-09T23:45:13.718856+00:00
-- url     : https://prove2.me/submissions/02e433d0-5b9f-4a9f-ad5f-b2bdfa0cdbd2

theorem solution (lam : Int) :
    (lam + 1) * (lam + 1) * (lam + 1) - 3 * (lam + 1) - 1 = lam * lam * lam + 3 * lam * lam - 3 := by
  grind
