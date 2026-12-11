-- Prove2me | solution 1 for QuantumEpigenetics.T32_interphase_partial_fractions
-- status  : ACCEPTED   (prove)
-- author  : @garyholm
-- created : 2026-12-11T03:03:57.283116+00:00
-- url     : https://prove2.me/submissions/17fbded8-6851-446a-8fdd-8b33b5eee4b9


theorem solution (d p : Int) :
    (1 - d) * ((1 - p) * (d * p - 1)) + p * (d * p - 1) + d * d * (p * (1 - p)) = d - 1 := by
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
