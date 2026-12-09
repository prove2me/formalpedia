-- Prove2me | solution 1 for Airr_9TJVTH.ym222_raney_vanishing_orders_exact
-- status  : ACCEPTED   (prove)
-- author  : @もち
-- created : 2026-12-09T14:18:00.844756+00:00
-- url     : https://prove2.me/submissions/0f99fc04-2593-44ef-9f30-6632e1793154

import Definitions.hex_62.hex_e6.Def_Core_9TJVTH

open Airr_9TJVTH

theorem solution :
    (20 * 1 = 20 * 1) ∧
    (38 * 20 = 20 * 38) ∧
    (56 * 570 = 20 * 1596) ∧
    (74 * 19000 = 20 * 70300) ∧
    (92 * 692075 = 20 * 3183545) ∧
    (21 * 1 = 21 * 1) ∧
    (40 * 21 = 21 * 40) ∧
    (59 * 630 = 21 * 1770) := by decide
