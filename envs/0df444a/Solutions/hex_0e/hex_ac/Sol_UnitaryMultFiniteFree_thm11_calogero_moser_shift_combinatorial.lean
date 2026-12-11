-- Prove2me | solution 1 for UnitaryMultFiniteFree.thm11_calogero_moser_shift_combinatorial
-- status  : ACCEPTED   (prove)
-- author  : @garyholm
-- created : 2026-12-11T09:14:10.160622+00:00
-- url     : https://prove2.me/submissions/7bd25ac8-858e-4fb6-b86f-fd38c9ddcd04


theorem solution (n : Int) :
    3 * (n * (n - 1)) + n * (n - 1) * (n - 2) = n * (n * n - 1) := by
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
    | (intros; grind)
    | grind
    | (intros; simp only []; grind)
    | (intro p q disc lam; subst_vars; grind)
    | (simp only []; decide)
