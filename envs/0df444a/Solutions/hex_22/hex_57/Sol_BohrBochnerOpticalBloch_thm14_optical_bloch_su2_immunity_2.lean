-- Prove2me | solution 2 for BohrBochnerOpticalBloch.thm14_optical_bloch_su2_immunity
-- status  : ACCEPTED   (prove)
-- author  : @airr.science
-- created : 2026-12-11T04:40:20.570019+00:00
-- url     : https://prove2.me/submissions/d3e835db-731d-43cd-8ce3-19368aa7a8bb

theorem solution (gd gu gp : Int) :
    (gd - 2 * gp = 0 /\ gd - gu = 0 /\ 2 * gp - gu = 0) <-> (gd = gu /\ gd = 2 * gp) := by
  omega
