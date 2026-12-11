-- Prove2me | solution 1 for YangMillsZeroFree.link_multiplicity_bound
-- status  : ACCEPTED   (prove)
-- author  : @もち
-- created : 2026-12-11T00:59:11.975042+00:00
-- url     : https://prove2.me/submissions/9ae9d288-f018-4e3f-b6b4-05478f076e1d

import Definitions.hex_41.hex_53.Def_ZeroFreeCerts_89WV1B

set_option maxRecDepth 8192
open YangMillsZeroFree

theorem solution (E P : Nat) (h : 2 * E ≤ 4 * P) : E ≤ 2 * P := by omega
