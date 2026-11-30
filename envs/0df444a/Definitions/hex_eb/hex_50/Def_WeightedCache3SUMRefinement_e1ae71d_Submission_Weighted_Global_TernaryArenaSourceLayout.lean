-- Prove2me | Definitions.hex_eb.hex_50.Def_WeightedCache3SUMRefinement_e1ae71d_Submission_Weighted_Global_TernaryArenaSourceLayout
-- name    : WeightedCache3SUMRefinement_e1ae71d_Submission_Weighted_Global_TernaryArenaSourceLayout
-- status  : Definition
-- author  : @marwahaha
-- created : 2026-11-04T11:23:46.729913+00:00
-- url     : https://prove2.me/theorems/eb50fa0c-cf91-4488-9fa3-8e4023f0a3cd
-- title:
--   TernaryArenaSourceLayout
-- statement:
--   Definitions and structural lemmas for TernaryArenaSourceLayout, from the weighted-cache deterministic 3SUM development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/Wang-jiong-han/3sum-weighted-cache/blob/e1ae71db2231f172c6541820e2ce0a54aa14fc64/Submission/Weighted/Global/TernaryArenaSourceLayout.lean

import Definitions.hex_30.hex_b8.Def_WeightedCache3SUMRefinement_e1ae71d_Submission_Weighted_GlobalBank
import Definitions.hex_4c.hex_39.Def_WeightedCache3SUMRefinement_e1ae71d_Submission_Weighted_Global_TernaryArenaLayout
import Definitions.hex_3b.hex_50.Def_Submission_ThreeSum_TernarySourceExecutionFactory
set_option autoImplicit false
namespace WeightedCache3SUMRefinement_e1ae71d
open _root_.ThreeSum
namespace ThreeSum.WeightedGlobalArenaSourceLayout
open WeightedGlobalArenaLayout TernarySourceExecutionFactory LightTernarySourceHost
def setup (S : Setup) (free C start : ℕ) : Setup :=
  { S with
    base0 := addr free C start
    dst0 := addr free C (start+1)
    base1 := addr free C (start+2)
    dst1 := addr free C (start+3)
    base2 := addr free C (start+4)
    dst2 := addr free C (start+5)
    free := addr free C (start+6)
    keyBase := addr free C (start+7)
    valueBase := addr free C (start+8) }
structure Geometry (S : Setup) (space : ℕ) : Prop where
  base0 : S.base0+S.xs.length≤S.dst0
  next0 : LightRadixKeys.space S.dst0 S.xs.length S.J≤S.base1
  base1 : S.base1+S.xs.length≤S.dst1
  next1 : LightRadixKeys.space S.dst1 S.xs.length S.J≤S.base2
  base2 : S.base2+S.xs.length≤S.dst2
  initEnd : LightRadixKeys.space S.dst2 S.xs.length S.J≤S.free
  keyBase : LightWantedSetup.space S.free S.M S.input (dictionary S.xs S.p0 S.J)
    S.NL (size S.xs S.J) S.U 0 0≤S.keyBase
  keyEnd : S.keyBase+count S.xs S.p0 S.J S.M S.NL S.input≤S.valueBase
  values : S.valueBase+S.groups*S.bank≤space
end ThreeSum.WeightedGlobalArenaSourceLayout
end WeightedCache3SUMRefinement_e1ae71d


