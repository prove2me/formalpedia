-- Prove2me | solution 1 for UnitaryMultFiniteFree.thm09_n2_compact_unitary_epi
-- status  : ACCEPTED   (prove)
-- author  : @garyholm
-- created : 2026-12-11T09:14:12.097326+00:00
-- url     : https://prove2.me/submissions/e7c2f4a8-643d-458d-990c-9f0c3604a9a8


theorem solution (D x y : Int) :
    D * (D - x) + D * (D - y) - (D - x) * (D - y) = D * D - x * y := by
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
