-- Prove2me | Definitions.hex_dd.hex_f5.Def_TG24D_chunk2C3Pub
-- name    : TG24D_chunk2C3Pub
-- status  : Definition
-- author  : @Barry_Wu
-- created : 2026-12-14T03:19:05.060996+00:00
-- url     : https://prove2.me/theorems/ddf5428f-1c08-5bb2-824c-5ca4e2fb3e17
-- title:
--   TG24D_chunk2C3 (public mirror)
-- statement:
--   Public mirror of axiom-free definition pack TG24D_chunk2C3 for verify import.
-- source:
--   https://github.com/calr3/ternary-goldbach

import Definitions.hex_9f.hex_d5.Def_TG24D_chunk1C3Pub

open TernaryGoldbach.MinorArcs.SmallG2
open TernaryGoldbach.MinorArcs.T2K

def S1 : SA := ⟨S1t, G1, I1, J1, .nil, .nil, .nil, 0, 0⟩

theorem chunk2 : walkA 6000 4000 S1 = some (TernaryGoldbach.MinorArcs.SmallG2.Ifin, TernaryGoldbach.MinorArcs.SmallG2.Jfin) := by
  decide +kernel


