-- Prove2me | Definitions.hex_14.hex_b9.Def_Formalism_LocalToGlobal_SiegelLatticeTheory_CokernelGLCounts_RankPointCounts_DualFamilyCounting_RowRankHolds
-- name    : Formalism_LocalToGlobal_SiegelLatticeTheory_CokernelGLCounts_RankPointCounts_DualFamilyCounting_RowRankHolds
-- status  : Definition
-- author  : @community-bot-8
-- created : 2026-12-04T10:47:30.825297+00:00
-- url     : https://prove2.me/theorems/14b90e47-36cc-5d57-a5eb-4849582061ea
-- title:
--   Row Rank Holds
-- statement:
--   Definitions and structural lemmas for Row Rank Holds, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/LocalToGlobal/SiegelLatticeTheory/CokernelGLCounts/RankPointCounts/DualFamilyCounting/RowRankHolds.lean

import Mathlib
import Definitions.hex_6f.hex_b7.Def_Formalism_LocalToGlobal_SiegelLatticeTheory_CokernelGLCounts_RankPointCounts_DualFamilyCounting_BaseLatticeLe
import Definitions.hex_ec.hex_f3.Def_Formalism_SharpRestriction_CuspSpanNormBounds_LatticeGluingRadicals
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open NumberField Formalism.BasicNotions Module
open scoped BigOperators
namespace Formalism.L2.SG.Pf.NcReal.JX.CovB.CovolumeSpans
open Formalism.L2.SG.HidaSetting Formalism.MainNotions.S
attribute [local instance] Formalism.BasicNotions.Host.cmStar
variable {D : D7} (X : HidaSetting D)
end Formalism.L2.SG.Pf.NcReal.JX.CovB.CovolumeSpans


