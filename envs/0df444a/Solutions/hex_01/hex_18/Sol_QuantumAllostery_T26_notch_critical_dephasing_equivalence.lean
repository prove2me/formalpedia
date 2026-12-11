-- Prove2me | solution 1 for QuantumAllostery.T26_notch_critical_dephasing_equivalence
-- status  : ACCEPTED   (prove)
-- author  : @garyholm
-- created : 2026-12-11T03:13:52.621278+00:00
-- url     : https://prove2.me/submissions/758921d5-84be-4320-b71b-64c20e92e048


theorem solution (Om g20 go gt : Int) :
    -- Cleared by g20^2 * gt * (go + g20):
    -- (4*Om^2)^2 * gt + 4*Om^2 * g20 * gt * (go + g20) - g20^2 * gt^3
    -- = gt * (16*Om^4 + 4*Om^2*g20*(go + g20) - g20^2*gt^2)
    (4 * (Om * Om)) * (4 * (Om * Om)) * gt +
    (4 * (Om * Om)) * g20 * gt * (go + g20) -
    (g20 * g20) * (gt * gt * gt) =
    gt * (16 * (Om * Om * Om * Om) + 4 * (Om * Om) * g20 * (go + g20) - (g20 * g20) * (gt * gt)) := by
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
