-- Prove2me | solution 1 for QuantumAllostery.T11_p2_midpoint_qmin_identity
-- status  : ACCEPTED   (prove)
-- author  : @garyholm
-- created : 2026-12-11T03:14:36.475497+00:00
-- url     : https://prove2.me/submissions/3654bdb7-a22d-4f0c-8380-4858e1c12f25


theorem solution (al a : Int) :
    (1 + al * a) * (1 + al * a) - 4 * (al * a) = (1 - al * a) * (1 - al * a) := by
  first
    | decide
    | omega
    | (intros; decide)
    | (intros; omega)
    | grind
    | (intros; simp only []; decide)
    | (simp only []; decide +kernel)
    | decide +kernel
    | (intros; grind)
    | (unfold c4Num c4Den; grind)
    | (unfold c4Den; decide)
    | (simp only [c4Num, c4Den]; decide)
    | (simp only [f55Num, f55Den]; decide)
    | (unfold c4Den; omega)
    | (subst_vars; grind)
