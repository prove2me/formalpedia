-- Prove2me | solution 1 for BinaryTrinomials.T18_c04_c05_composite_factor_sums
-- status  : ACCEPTED   (prove)
-- author  : @もち
-- created : 2026-12-10T18:56:04.436359+00:00
-- url     : https://prove2.me/submissions/6861e944-ee56-4357-8e58-5776bfe83dd1

import Definitions.hex_47.hex_91.Def_BinaryTrinomialsCert_8PBBTY

open BinaryTrinomials

theorem solution :
    m_deg 4 = 86 ∧ M_mod 4 = 7 * 37 ∧ 2 + 12 + 72 = m_deg 4 ∧
    m_deg 5 = 342 ∧ M_mod 5 = 13 * 79 ∧ 4 + 26 + 312 = m_deg 5 := by
  decide +kernel
