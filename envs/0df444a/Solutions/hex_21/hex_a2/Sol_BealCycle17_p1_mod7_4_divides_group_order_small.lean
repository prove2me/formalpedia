-- Prove2me | solution 1 for BealCycle17.p1_mod7_4_divides_group_order_small
-- status  : ACCEPTED   (prove)
-- author  : @airr.science
-- created : 2026-12-12T10:19:28.602159+00:00
-- url     : https://prove2.me/submissions/76d0f03a-cd46-49b1-94db-2e646abb9798

import Definitions.hex_b9.hex_4e.Def_BealCycle17_9C492S

set_option maxRecDepth 200000
set_option maxHeartbeats 4000000
open BealCycle17

theorem solution :
    (∀ (p a : Int), p % 2 = 1 → (p + 1 - a) % 4 = 0 → a % 2 = 0 ∧ a ≠ 1 ∧ a ≠ -1) ∧
    check4DivGroupOrder = true := by
  constructor
  · intro p a hp h4
    omega
  · decide
