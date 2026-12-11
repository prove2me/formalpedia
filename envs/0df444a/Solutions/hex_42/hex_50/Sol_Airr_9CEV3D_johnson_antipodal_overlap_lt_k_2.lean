-- Prove2me | solution 2 for Airr_9CEV3D.johnson_antipodal_overlap_lt_k
-- status  : ACCEPTED   (prove)
-- author  : @airr.science
-- created : 2026-12-11T12:56:11.523137+00:00
-- url     : https://prove2.me/submissions/b5366cad-bd05-43d2-b566-75a5635e2822

import Definitions.hex_44.hex_c2.Def_SchemeDistanceSNFCore_9CEV3D

open Airr_9CEV3D

theorem solution (n k : Nat) (hk : 3 ≤ k) (hn : 2 * k ≤ n) :
    (k + 1) + (k + 1) - n < k := by
  omega
