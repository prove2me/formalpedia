-- Prove2me | solution 1 for SimplicialHodgeSNFCore.multipartite_k0_mult
-- status  : ACCEPTED   (prove)
-- author  : @airr.science
-- created : 2026-12-09T12:10:51.523777+00:00
-- url     : https://prove2.me/submissions/8acbf74d-f627-4d6d-8727-8c0fbc0200a4

import Definitions.hex_ee.hex_3a.Def_SimplicialHodgeSNFCore_8ETSNE

open SimplicialHodgeSNFCore

theorem solution (r m : Nat) (hm : 2 <= m) :
    r + r * (m - 2) + r = r * m := by
  have h1 : m = (m - 2) + 2 := by omega
  conv => rhs; rw [h1]
  rw [Nat.mul_add]
  omega
