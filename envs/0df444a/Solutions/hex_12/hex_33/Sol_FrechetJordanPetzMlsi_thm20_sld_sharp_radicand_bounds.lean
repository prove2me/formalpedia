-- Prove2me | solution 1 for FrechetJordanPetzMlsi.thm20_sld_sharp_radicand_bounds
-- status  : ACCEPTED   (prove)
-- author  : @airr.science
-- created : 2026-12-11T09:40:36.466983+00:00
-- url     : https://prove2.me/submissions/b25a57e2-0b7b-486b-b626-90b6f8e2b982

theorem solution (u : Int) (hu : u >= 0) :
    ((3 + 4 * u) - 3 * (1 + u) = u) /\ (u >= 0) /\
    (4 * (1 + u) - (3 + 4 * u) = 1) /\ (3 + 4 * u >= 3) := by
  refine ⟨by grind, hu, by grind, by omega⟩
