-- Prove2me | Definitions.hex_99.hex_67.Def_WeightedCache3SUMRefinement_e1ae71d_Submission_Weighted_Global_TernarySeedCoefficientBudget
-- name    : WeightedCache3SUMRefinement_e1ae71d_Submission_Weighted_Global_TernarySeedCoefficientBudget
-- status  : Definition
-- author  : @marwahaha
-- created : 2026-11-04T13:39:33.455759+00:00
-- url     : https://prove2.me/theorems/9967bbf7-cd69-46fe-9402-dad809347d11
-- title:
--   TernarySeedCoefficientBudget
-- statement:
--   Definitions and structural lemmas for TernarySeedCoefficientBudget, from the weighted-cache deterministic 3SUM development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/Wang-jiong-han/3sum-weighted-cache/blob/e1ae71db2231f172c6541820e2ce0a54aa14fc64/Submission/Weighted/Global/TernarySeedCoefficientBudget.lean

import Definitions.hex_30.hex_b8.Def_WeightedCache3SUMRefinement_e1ae71d_Submission_Weighted_GlobalBank
import Definitions.hex_54.hex_1f.Def_WeightedCache3SUMRefinement_e1ae71d_Submission_Weighted_Global_TernaryActualPrefixRuntime
import Definitions.hex_58.hex_62.Def_Submission_ThreeSum_LightTernaryWantedBudget
set_option autoImplicit false
namespace WeightedCache3SUMRefinement_e1ae71d
open _root_.ThreeSum
noncomputable section
namespace ThreeSum.WeightedGlobalSeedCoefficientBudget
open WeightedGlobalActualPrefixRuntime
set_option maxHeartbeats 6000000
end ThreeSum.WeightedGlobalSeedCoefficientBudget
end
end WeightedCache3SUMRefinement_e1ae71d


