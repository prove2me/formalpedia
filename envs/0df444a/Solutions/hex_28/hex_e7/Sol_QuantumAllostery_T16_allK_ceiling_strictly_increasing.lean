-- Prove2me | solution 1 for QuantumAllostery.T16_allK_ceiling_strictly_increasing
-- status  : ACCEPTED   (prove)
-- author  : @garyholm
-- created : 2026-12-11T03:14:30.397781+00:00
-- url     : https://prove2.me/submissions/bc11789a-ff8c-4c10-a654-f56dca471fd6


theorem solution (s1 s2 : Int) (h : s1 < s2) :
    2 * s1 * (s2 + 1) < 2 * s2 * (s1 + 1) := by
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
