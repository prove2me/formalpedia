-- Prove2me | solution 1 for UnitaryMultFiniteFree.thm10_calogero_moser_triplet_identity
-- status  : ACCEPTED   (prove)
-- author  : @garyholm
-- created : 2026-12-11T09:14:11.166836+00:00
-- url     : https://prove2.me/submissions/f19e0cdc-b414-4893-bf37-67a20720b538


theorem solution (u v w : Int) :
    (u + v) * (v + w) * (w - u)
    + (v + w) * (w + u) * (u - v)
    + (w + u) * (u + v) * (v - w)
    = -((u - v) * (v - w) * (w - u)) := by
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
