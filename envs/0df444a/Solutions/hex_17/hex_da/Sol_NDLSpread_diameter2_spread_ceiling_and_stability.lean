-- Prove2me | solution 1 for NDLSpread.diameter2_spread_ceiling_and_stability
-- status  : ACCEPTED   (prove)
-- author  : @airr.science
-- created : 2026-12-09T14:15:59.45371+00:00
-- url     : https://prove2.me/submissions/ad0df1be-6b93-4f77-ae79-17b87fbbe3f6

import Definitions.hex_93.hex_38.Def_NDLSpreadAndKyFanCore_931ARP
import Theorems.hex_44.hex_34.Thm_NDLSpread_diameter2_master_spread_identity
import Theorems.hex_4b.hex_80.Thm_NDLSpread_sq_nonneg_int

open NDLSpread

theorem solution (d2 dn M Bulk E2m1 R Sdef Dir eps : Int)
    (hBulk : 0 ≤ Bulk) (hSdef : 0 ≤ Sdef) (hDir : 0 ≤ Dir)
    (hSpec : E2m1 = (d2 - M) * (d2 - M) + (dn - M) * (dn - M) + Bulk)
    (hKant : 8 * E2m1 = M * M + 16 * R - 16 * Sdef - 12 * Dir) :
    4 * ((dn - d2) * (dn - d2)) ≤ M * M + 16 * R ∧
      (M * M - 4 * ((dn - d2) * (dn - d2)) ≤ 4 * M * eps →
        4 * ((dn + d2 - 2 * M) * (dn + d2 - 2 * M)) + 8 * Bulk + 16 * Sdef + 12 * Dir ≤
          4 * M * eps + 16 * R) := by
  have hm := diameter2_master_spread_identity d2 dn M Bulk E2m1 R Sdef Dir hSpec hKant
  have hsq : 0 ≤ (dn + d2 - 2 * M) * (dn + d2 - 2 * M) := sq_nonneg_int _
  constructor
  · omega
  · intro hnear
    omega
