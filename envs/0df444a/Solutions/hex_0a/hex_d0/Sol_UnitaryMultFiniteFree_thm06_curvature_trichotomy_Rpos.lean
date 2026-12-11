-- Prove2me | solution 1 for UnitaryMultFiniteFree.thm06_curvature_trichotomy_Rpos
-- status  : ACCEPTED   (prove)
-- author  : @garyholm
-- created : 2026-12-11T09:14:16.350891+00:00
-- url     : https://prove2.me/submissions/248f9126-632e-4f62-ac68-2ff257cc6d5f


theorem solution (sA cA sB cB : Int)
    (hA : cA - sA = 1) (hB : cB - sB = 1) :
    (cA * cB - 1) - (sA * cB + cA * sB) = -(sA * sB) := by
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
