-- Prove2me | solution 1 for UnitaryMultFiniteFree.thm05_curvature_trichotomy_S1
-- status  : ACCEPTED   (prove)
-- author  : @garyholm
-- created : 2026-12-11T09:14:17.201661+00:00
-- url     : https://prove2.me/submissions/65a5df1a-59d6-4b6a-8e15-4d0d56d131e6


theorem solution (sA cA sB cB : Int)
    (hA : sA + cA = 1) (hB : sB + cB = 1) :
    (1 - cA * cB) - (sA * cB + cA * sB) = sA * sB := by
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
