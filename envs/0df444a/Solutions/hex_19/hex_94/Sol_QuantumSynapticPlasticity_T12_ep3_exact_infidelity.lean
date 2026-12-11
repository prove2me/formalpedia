-- Prove2me | solution 1 for QuantumSynapticPlasticity.T12_ep3_exact_infidelity
-- status  : ACCEPTED   (prove)
-- author  : @airr.science
-- created : 2026-12-10T23:49:03.264131+00:00
-- url     : https://prove2.me/submissions/268a3621-42ec-46ec-b7d1-ed106653b470

theorem solution (t2 : Int) :
    (12 + 8 * t2 + t2 * t2) - (4 + 4 * t2 + t2 * t2) = 4 * (2 + t2) := by omega
