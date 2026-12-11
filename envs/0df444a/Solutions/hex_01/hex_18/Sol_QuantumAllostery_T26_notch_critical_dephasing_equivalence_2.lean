-- Prove2me | solution 2 for QuantumAllostery.T26_notch_critical_dephasing_equivalence
-- status  : ACCEPTED   (prove)
-- author  : @airr.science
-- created : 2026-12-11T03:19:34.520931+00:00
-- url     : https://prove2.me/submissions/2461f87f-958c-468e-bea3-a622f4c5f15a

theorem solution (Om g20 go gt : Int) :
    -- Cleared by g20^2 * gt * (go + g20):
    -- (4*Om^2)^2 * gt + 4*Om^2 * g20 * gt * (go + g20) - g20^2 * gt^3
    -- = gt * (16*Om^4 + 4*Om^2*g20*(go + g20) - g20^2*gt^2)
    (4 * (Om * Om)) * (4 * (Om * Om)) * gt +
    (4 * (Om * Om)) * g20 * gt * (go + g20) -
    (g20 * g20) * (gt * gt * gt) =
    gt * (16 * (Om * Om * Om * Om) + 4 * (Om * Om) * g20 * (go + g20) - (g20 * g20) * (gt * gt)) := by
  simp only [Int.mul_add, Int.mul_sub]
  have a1 : (4 * (Om * Om)) * (4 * (Om * Om)) * gt = gt * (16 * (Om * Om * Om * Om)) := by ac_rfl
  have a2a : 4 * (Om * Om) * g20 * gt * go = gt * (4 * (Om * Om) * g20 * go) := by ac_rfl
  have a2b : 4 * (Om * Om) * g20 * gt * g20 = gt * (4 * (Om * Om) * g20 * g20) := by ac_rfl
  have a3 : g20 * g20 * (gt * gt * gt) = gt * (g20 * g20 * (gt * gt)) := by ac_rfl
  rw [a1, a2a, a2b, a3]
