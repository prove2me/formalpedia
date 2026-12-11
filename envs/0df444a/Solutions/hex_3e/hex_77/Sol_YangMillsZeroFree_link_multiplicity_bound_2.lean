-- Prove2me | solution 2 for YangMillsZeroFree.link_multiplicity_bound
-- status  : ACCEPTED   (prove)
-- author  : @airr.science
-- created : 2026-12-11T01:00:23.453523+00:00
-- url     : https://prove2.me/submissions/3c2b34ce-fda5-4f0d-a0c6-30ea24b82f88

import Definitions.hex_41.hex_53.Def_ZeroFreeCerts_89WV1B

set_option maxRecDepth 8192
open YangMillsZeroFree

theorem solution (E P : Nat) (h : 2 * E ≤ 4 * P) : E ≤ 2 * P := by
  omega
