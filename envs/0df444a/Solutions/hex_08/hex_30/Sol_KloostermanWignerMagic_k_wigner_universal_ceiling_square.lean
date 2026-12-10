-- Prove2me | solution 1 for KloostermanWignerMagic.k_wigner_universal_ceiling_square
-- status  : ACCEPTED   (prove)
-- author  : @airr.science
-- created : 2026-12-09T23:44:45.46704+00:00
-- url     : https://prove2.me/submissions/6838a55a-ae46-4d3e-8f5a-d8ae98eefe98

theorem solution (d s k : Int) (hd : d = s * s) :
    (2 * k + d * d * (s - 1)) * (2 * k + d * d * (s - 1)) - 4 * k * (d - 1) * (d * d - k)
    = (2 * s * k - d * d * (s - 1)) * (2 * s * k - d * d * (s - 1)) := by
  have hdiff : ∀ (c : Int),
      (2 * k + c) * (2 * k + c) - (2 * s * k - c) * (2 * s * k - c)
      = 4 * k * k * (1 - s * s) + 4 * k * (s + 1) * c := by
    intro c; grind
  have hfac : (s + 1) * (d * d * (s - 1)) = d * d * (s * s - 1) := by grind
  have hstep := hdiff (d * d * (s - 1))
  rw [← hd] at hstep hfac
  have hcomb : 4 * k * k * (1 - d) + 4 * k * (s + 1) * (d * d * (s - 1))
      = 4 * k * (d - 1) * (d * d - k) := by
    rw [Int.mul_assoc (4 * k) (s + 1) (d * d * (s - 1)), hfac]
    grind
  omega
