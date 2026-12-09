-- Prove2me | solution 1 for SimplicialHodgeSNFCore.suspension_face_count
-- status  : ACCEPTED   (prove)
-- author  : @airr.science
-- created : 2026-12-09T12:10:28.777754+00:00
-- url     : https://prove2.me/submissions/46d2cf45-4e27-4ad8-840b-693fedbc5276

import Definitions.hex_ee.hex_3a.Def_SimplicialHodgeSNFCore_8ETSNE

open SimplicialHodgeSNFCore

theorem solution (fk fkm1 : Nat) :
    fkm1 + fk + fkm1 = fk + 2 * fkm1 := by
  omega
