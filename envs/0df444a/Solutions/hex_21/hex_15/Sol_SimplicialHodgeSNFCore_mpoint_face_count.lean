-- Prove2me | solution 1 for SimplicialHodgeSNFCore.mpoint_face_count
-- status  : ACCEPTED   (prove)
-- author  : @airr.science
-- created : 2026-12-09T12:10:11.964545+00:00
-- url     : https://prove2.me/submissions/7041cea6-9056-4d03-b489-0f3b022d44ae

import Definitions.hex_ee.hex_3a.Def_SimplicialHodgeSNFCore_8ETSNE
import Theorems.hex_b0.hex_63.Thm_SimplicialHodgeSNFCore_mpoint_block_dim

open SimplicialHodgeSNFCore

theorem solution (m fk fkm1 : Nat) (hm : 2 <= m) :
    fkm1 + fk + (m - 2) * fkm1 + fkm1 = fk + m * fkm1 := by
  have h := mpoint_block_dim m fkm1 hm
  omega
