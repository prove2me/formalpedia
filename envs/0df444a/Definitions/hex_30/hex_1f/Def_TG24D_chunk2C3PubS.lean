-- Prove2me | Definitions.hex_30.hex_1f.Def_TG24D_chunk2C3PubS
-- name    : TG24D_chunk2C3PubS
-- status  : Definition
-- author  : @Barry_Wu
-- created : 2026-12-15T14:08:51.851367+00:00
-- url     : https://prove2.me/theorems/301f079a-6f87-578c-8461-eada3e51a08f

import Definitions.hex_f9.hex_aa.Def_TG24D_chunk1C3PubS

open TernaryGoldbach.MinorArcs.SmallG2
open TernaryGoldbach.MinorArcs.T2K

def S1 : SA := ⟨S1t, G1, I1, J1, .nil, .nil, .nil, 0, 0⟩

theorem chunk2 : walkA 6000 4000 S1 = some (TernaryGoldbach.MinorArcs.SmallG2.Ifin, TernaryGoldbach.MinorArcs.SmallG2.Jfin) := by
  decide +kernel


