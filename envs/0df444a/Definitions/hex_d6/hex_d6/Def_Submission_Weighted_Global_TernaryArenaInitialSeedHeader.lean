-- Prove2me | Definitions.hex_d6.hex_d6.Def_Submission_Weighted_Global_TernaryArenaInitialSeedHeader
-- name    : Submission_Weighted_Global_TernaryArenaInitialSeedHeader
-- status  : Definition
-- author  : @marwahaha
-- created : 2026-11-03T23:09:14.915257+00:00
-- url     : https://prove2.me/theorems/d6d633f4-3833-4841-bc3d-c5a3b6eae85f
-- title:
--   Ternary Arena Initial Seed Header
-- statement:
--   Definitions and structural lemmas for Ternary Arena Initial Seed Header, from the weighted-cache deterministic 3SUM development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/Wang-jiong-han/3sum-weighted-cache/blob/ac885d10bdbf723c3e0549198f9345bedf2a4131/Submission/Weighted/Global/TernaryArenaInitialSeedHeader.lean

import Definitions.hex_36.hex_49.Def_Submission_Weighted_GlobalBank
import Definitions.hex_88.hex_56.Def_Submission_Weighted_Global_TernaryArenaPrefixCommit
import Definitions.hex_38.hex_e1.Def_Submission_ThreeSum_LightTernaryInitialBudgets
import Definitions.hex_71.hex_28.Def_Submission_Weighted_Global_LightTernaryArenaTemplate
import Definitions.hex_c5.hex_68.Def_Submission_Weighted_Global_TernaryPrefixSeedHeader
import Theorems.hex_b6.hex_8e.Thm_Light_Ends_set
import Theorems.hex_c5.hex_33.Thm_Light_LocalsBut_update
import Theorems.hex_00.hex_0d.Thm_ThreeSum_LightTernarySourceCountHost_Reads_update
import Theorems.hex_0f.hex_a9.Thm_ThreeSum_LightWeightedSourceCountHost_Reads_update

set_option autoImplicit false
noncomputable section
namespace ThreeSum.WeightedGlobalArenaInitialSeedHeader
open Light WeightedGlobalArenaLayout WeightedGlobalArenaSourceSetup WeightedGlobalArenaSeedCandidate
open LightWeightedGlobalSeedScoreFactory LightWeightedGlobalControllerFactory LightWeightedGlobalPrefixHeader LightWeightedGlobalPrefixFinish
set_option maxHeartbeats 4000000
set_option maxRecDepth 24000
def replace (xs : List ℤ) (dB dC dP tB tC tP : ℕ) : List ℤ :=
  (((((xs.set 41 dB).set 42 dC).set 43 dP).set 44 tB).set 45 tC).set 46 tP
def patch (μ : ℕ→ℤ) (seed dB dC dP tB tC tP : ℕ) : ℕ→ℤ :=
  Function.update (Function.update (Function.update (Function.update (Function.update
    (Function.update μ (seed+41) dB) (seed+42) dC) (seed+43) dP) (seed+44) tB) (seed+45) tC) (seed+46) tP
end ThreeSum.WeightedGlobalArenaInitialSeedHeader


