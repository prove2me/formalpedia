-- Prove2me | solution 2 for RechtReHigherDegrees.cycle33_master_bundle
-- status  : ACCEPTED   (prove)
-- author  : @airr.science
-- created : 2026-12-10T03:33:03.315465+00:00
-- url     : https://prove2.me/submissions/9eef4392-da81-4c76-ac30-ec466f7af0fa

import Definitions.hex_76.hex_93.Def_RechtReHigherDegrees_99VSD5
import Theorems.hex_b6.hex_b1.Thm_RechtReHigherDegrees_archimedes_lower_all_m_ge_5
import Theorems.hex_bb.hex_ca.Thm_RechtReHigherDegrees_archimedes_upper_all_m_ge_20
import Theorems.hex_eb.hex_4b.Thm_RechtReHigherDegrees_refute_m6_n7
import Theorems.hex_1c.hex_97.Thm_RechtReHigherDegrees_refute_m7_n10
import Theorems.hex_f9.hex_7b.Thm_RechtReHigherDegrees_refute_upper_m20_n20
import Theorems.hex_d3.hex_e5.Thm_RechtReHigherDegrees_transfer_critical_point_exact

open RechtReHigherDegrees RechtReHigherDegrees.Mat2

theorem solution (m_lo m_hi n : Int) (hlo : m_lo ≥ 5) (hhi : m_hi ≥ 20) :
    (22 : Int) * 22 < 2 * 7 * 7 * m_lo ∧
    2 * (22 : Int) * 22 < 7 * 7 * m_hi ∧
    transferNum 6 7 9 4 < -transferDen 6 7 4 ∧
    transferNum 7 10 5 2 < -transferDen 7 10 2 ∧
    transferNum 20 20 11 4 > transferDen 20 20 4 ∧
    (n - 1) * (n * (n + 2) - 2 * (3 * n - 2)) + (n - 2) * ((3 * n - 2) - n) = n * (n - 1) * (n - 2) := by
  exact ⟨archimedes_lower_all_m_ge_5 m_lo hlo,
         archimedes_upper_all_m_ge_20 m_hi hhi,
         refute_m6_n7.2.2,
         refute_m7_n10.2.2,
         refute_upper_m20_n20.2.2.1,
         (transfer_critical_point_exact n).1⟩
