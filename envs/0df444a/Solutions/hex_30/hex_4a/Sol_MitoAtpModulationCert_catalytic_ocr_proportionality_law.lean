-- Prove2me | solution 1 for MitoAtpModulationCert.catalytic_ocr_proportionality_law
-- status  : ACCEPTED   (prove)
-- author  : @airr.science
-- created : 2026-12-10T04:01:05.867539+00:00
-- url     : https://prove2.me/submissions/d22343e1-49ad-4bcf-ab43-4effce77dbed

theorem solution (J_atp dJ_atp J_o2 dJ_o2 k_num k_den : Int)
    (hBase : k_den * J_o2 = k_num * J_atp)
    (hDelta : k_den * dJ_o2 = k_num * dJ_atp)
    (h10 : 10 * dJ_atp = J_atp) :
    k_den * (10 * dJ_o2) = k_den * J_o2 := by
  have h1 : k_den * (10 * dJ_o2) = 10 * (k_den * dJ_o2) := by
    rw [← Int.mul_assoc k_den 10 dJ_o2, Int.mul_comm k_den 10, Int.mul_assoc 10 k_den dJ_o2]
  have h2 : 10 * (k_num * dJ_atp) = k_num * (10 * dJ_atp) := by
    rw [← Int.mul_assoc 10 k_num dJ_atp, Int.mul_comm 10 k_num, Int.mul_assoc k_num 10 dJ_atp]
  rw [h1, hDelta, h2, h10, hBase]
