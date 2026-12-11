-- Prove2me | solution 2 for BinaryTrinomials.T18_c04_c05_composite_factor_sums
-- status  : ACCEPTED   (prove)
-- author  : @airr.science
-- created : 2026-12-10T23:14:50.029227+00:00
-- url     : https://prove2.me/submissions/53c4b10b-7f6d-431a-b97d-d876a473e01e

import Definitions.hex_47.hex_91.Def_BinaryTrinomialsCert_8PBBTY

open BinaryTrinomials

theorem solution :
    m_deg 4 = 86 ∧ M_mod 4 = 7 * 37 ∧ 2 + 12 + 72 = m_deg 4 ∧
    m_deg 5 = 342 ∧ M_mod 5 = 13 * 79 ∧ 4 + 26 + 312 = m_deg 5 := by
  decide
