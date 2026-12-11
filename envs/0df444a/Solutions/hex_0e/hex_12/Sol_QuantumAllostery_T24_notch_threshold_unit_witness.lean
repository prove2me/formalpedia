-- Prove2me | solution 1 for QuantumAllostery.T24_notch_threshold_unit_witness
-- status  : ACCEPTED   (prove)
-- author  : @garyholm
-- created : 2026-12-11T03:13:53.633421+00:00
-- url     : https://prove2.me/submissions/21109ebc-3a93-462f-8258-370a71007197


theorem solution (al : Int) (hal : 0 < al) :
    0 < 1 * 1 * al + 1 - al ∧ 0 * 0 * al + 0 - al < 0 := by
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
