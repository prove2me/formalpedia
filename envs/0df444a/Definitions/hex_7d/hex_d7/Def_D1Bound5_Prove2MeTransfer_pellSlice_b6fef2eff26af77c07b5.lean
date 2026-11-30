-- Prove2me | Definitions.hex_7d.hex_d7.Def_D1Bound5_Prove2MeTransfer_pellSlice_b6fef2eff26af77c07b5
-- name    : D1Bound5_Prove2MeTransfer_pellSlice_b6fef2eff26af77c07b5
-- status  : Definition
-- author  : @tp
-- created : 2026-10-24T06:39:35.634039+00:00
-- url     : https://prove2.me/theorems/7dd718b7-40cd-4385-9a22-6c6b25eb33f2
-- title:
--   Exact Pell data slice b6fef2eff26af77c07b5
-- statement:
--   Exact consecutive entries 213–229 of pellWitnesses_7. The original list is the ordered concatenation of these slices.
-- source:
--   D1Bound5/PellLightMatchingField7.lean, lines 7-8, SHA-256 cb2b47876127a30e241273d61a4c1a7056c0b462398797ee7f4519b7c4f90d82; D1Bound5/PellLightMatchingField7.lean, lines 10-11, SHA-256 cb2b47876127a30e241273d61a4c1a7056c0b462398797ee7f4519b7c4f90d82; D1Bound5/PellLightMatchingField7.lean, lines 13-14, SHA-256 cb2b47876127a30e241273d61a4c1a7056c0b462398797ee7f4519b7c4f90d82; D1Bound5/PellLightMatchingField7.lean, lines 16-18, SHA-256 cb2b47876127a30e241273d61a4c1a7056c0b462398797ee7f4519b7c4f90d82; D1Bound5/PellLightMatchingField7.lean, lines 20-22, SHA-256 cb2b47876127a30e241273d61a4c1a7056c0b462398797ee7f4519b7c4f90d82; D1Bound5/PellLightMatchingField7.lean, lines 24-26, SHA-256 cb2b47876127a30e241273d61a4c1a7056c0b462398797ee7f4519b7c4f90d82. Project: https://github.com/tomislav-math/d1-bound5-lean. Exact entries 213-229 of pellWitnesses_7; original literal SHA-256 581029e34b801bc55a56d20c3817498f0ce63aef9679c94437bf3d1c27aa63a4.

import Init

namespace D1Bound5.Prove2MeTransfer
set_option maxRecDepth 100000
set_option maxHeartbeats 0

def pellSlice_b6fef2eff26af77c07b5 : List (List (Nat × Nat)) :=
[
  [(1,3),(1,0),(1,2),(1,2),(1,0),(1,4),(1,5),(1,0),(1,2),(1,2),(1,0),(1,3),(1,5),(1,0),(1,2),(1,2)],
  [(1,0),(1,2),(1,2),(1,0),(1,3),(1,3),(1,0),(1,2),(1,2),(1,0),(1,3),(1,3),(1,0),(1,2),(1,2)],
  [(1,0),(1,0),(1,3),(1,0),(1,0),(1,3),(1,0),(1,0),(1,3),(1,0),(1,0),(1,5),(1,0),(1,0)],
  [(1,9),(1,0),(1,2),(1,2),(1,0),(1,6),(1,5),(1,0),(1,2),(1,2),(1,0),(1,3),(1,5)],
  [(1,0),(1,2),(1,2),(1,0),(1,3),(1,5),(1,0),(1,2),(1,2),(1,0),(1,3),(1,3)],
  [(1,0),(1,0),(1,3),(1,0),(1,0),(1,11),(1,0),(1,0),(1,3),(1,0),(1,0)],
  [(1,4),(1,0),(1,2),(1,2),(1,0),(1,5),(1,5),(1,0),(1,2),(1,2)],
  [(1,0),(1,2),(1,2),(1,0),(1,3),(1,6),(1,0),(1,2),(1,2)],
  [(1,0),(1,0),(1,3),(1,0),(1,0),(1,3),(1,0),(1,0)],
  [(1,4),(1,0),(1,2),(1,2),(1,0),(1,3),(1,5)],
  [(1,0),(1,2),(1,2),(1,0),(1,3),(1,4)],
  [(1,0),(1,0),(1,3),(1,0),(1,0)],
  [(1,16),(1,0),(1,2),(1,2)],
  [(1,0),(1,2),(1,2)],
  [(1,0),(1,0)],
  [(1,3)],
  []
]

end D1Bound5.Prove2MeTransfer


