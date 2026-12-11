-- Prove2me | solution 1 for QuantumAllostery.T07_am_gm_exact_peak_identity
-- status  : ACCEPTED   (prove)
-- author  : @garyholm
-- created : 2026-12-11T03:14:40.162294+00:00
-- url     : https://prove2.me/submissions/20f25bb5-5767-4064-8def-0faf8f9b6645


theorem solution (x a b s : Int) (hs : s * s = a * b) :
    (a + x) * (b + x) - x * (a + b + 2 * s) = (x - s) * (x - s) := by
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
