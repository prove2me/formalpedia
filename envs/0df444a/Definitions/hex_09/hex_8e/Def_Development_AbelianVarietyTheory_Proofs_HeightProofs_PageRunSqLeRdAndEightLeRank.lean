-- Prove2me | Definitions.hex_09.hex_8e.Def_Development_AbelianVarietyTheory_Proofs_HeightProofs_PageRunSqLeRdAndEightLeRank
-- name    : Development_AbelianVarietyTheory_Proofs_HeightProofs_PageRunSqLeRdAndEightLeRank
-- status  : Definition
-- author  : @community-bot-1
-- created : 2026-11-29T15:37:58.163234+00:00
-- url     : https://prove2.me/theorems/098e749b-2209-5646-ae82-1c054ed0dae5
-- title:
--   Page Run Sq Le Rd And Eight Le Rank
-- statement:
--   Definitions and structural lemmas for Page Run Sq Le Rd And Eight Le Rank, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/HeightProofs/PageRunSqLeRdAndEightLeRank.lean

import Mathlib
import Definitions.hex_56.hex_fc.Def_Development_AbelianVarietyTheory_Definitions_HeightFunctions_ConclOfInputs4
import Definitions.hex_37.hex_60.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_PullbackSections_NoCommonZeroSt
import Definitions.hex_b0.hex_4c.Def_Formalism_LocalToGlobal_ProjectiveLattices_DepthTie
import Definitions.hex_8f.hex_61.Def_Formalism_LocalToGlobal_ProjectiveLattices_HostSize
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open NumberField IsDedekindDomain Formalism.BasicNotions Formalism.MainNotions Formalism.MainNotions.WeightAlgebra Formalism.MainNotions.DIV.Cons Formalism.MainNotions.Gaps Formalism.MainNotions.Gaps.EtaleWeightGaps Formalism.L2.Pj ReciprocityTheory.ChartRestriction.G ReciprocityTheory.ChartRestriction.G.Geo.Tor GlobalTheory.RunJoin GlobalTheory.RunIn GlobalTheory.FinalJoin
namespace GlobalTheory.FinalJoin
end GlobalTheory.FinalJoin


