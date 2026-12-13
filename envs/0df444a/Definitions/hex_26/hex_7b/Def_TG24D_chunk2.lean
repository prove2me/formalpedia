-- Prove2me | Definitions.hex_26.hex_7b.Def_TG24D_chunk2
-- name    : TG24D_chunk2
-- status  : Definition
-- author  : @Barry_Wu
-- created : 2026-12-11T15:21:06.744263+00:00
-- url     : https://prove2.me/theorems/267b2395-73b4-5679-b619-ea75d96bd8f8
-- title:
--   Type I port chunk TG24D_chunk2
-- statement:
--   Ported chunk of the calr3/ternary-goldbach formalization: TG24D_chunk2
-- source:
--   https://github.com/calr3/ternary-goldbach

import Definitions.hex_91.hex_23.Def_TG24D_chunk1

open TernaryGoldbach.MinorArcs.SmallG2
open TernaryGoldbach.MinorArcs.T2K

def S1 : SA := ⟨S1t, G1, I1, J1, .nil, .nil, .nil, 0, 0⟩

theorem chunk2 : walkA 6000 4000 S1 = some (TernaryGoldbach.MinorArcs.SmallG2.Ifin, TernaryGoldbach.MinorArcs.SmallG2.Jfin) := by
  decide +kernel


