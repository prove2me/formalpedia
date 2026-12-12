-- Prove2me | solution 1 for YM245Core.peierls_wilson_small_field_action_budgets
-- status  : ACCEPTED   (prove)
-- author  : @airr.science
-- created : 2026-12-12T01:59:28.66936+00:00
-- url     : https://prove2.me/submissions/f5f786e4-0c67-4561-ab58-00c6e4af230d

import Definitions.hex_58.hex_cf.Def_Core_8APBST

open YM245Core

theorem solution :
    2 * 6 * 8 = 96 ∧
    3 * 32 * 9 = 2 * 432 ∧
    4 * 3 = 12 ∧
    4 * 8 = 32 :=
  ⟨rfl, rfl, rfl, rfl⟩
