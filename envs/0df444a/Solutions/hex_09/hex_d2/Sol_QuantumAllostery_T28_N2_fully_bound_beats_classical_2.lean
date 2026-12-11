-- Prove2me | solution 1 for QuantumAllostery.T28_N2_fully_bound_beats_classical_2
-- status  : ACCEPTED   (prove)
-- author  : @garyholm
-- created : 2026-12-11T03:13:50.426027+00:00
-- url     : https://prove2.me/submissions/94636034-698e-4a3f-a46b-e49b294fe430


theorem solution :
    (2 * 32 : Int) < 67 := by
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
