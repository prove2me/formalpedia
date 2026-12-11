-- Prove2me | solution 1 for UnitaryMultFiniteFree.thm12_stam_optimal_weight_identity
-- status  : ACCEPTED   (prove)
-- author  : @garyholm
-- created : 2026-12-11T09:14:08.14611+00:00
-- url     : https://prove2.me/submissions/4a747c94-8471-44cc-8db5-81058c6cd729


theorem solution (P Q : Int) :
    Q * Q * P + P * P * Q = P * Q * (P + Q) := by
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
