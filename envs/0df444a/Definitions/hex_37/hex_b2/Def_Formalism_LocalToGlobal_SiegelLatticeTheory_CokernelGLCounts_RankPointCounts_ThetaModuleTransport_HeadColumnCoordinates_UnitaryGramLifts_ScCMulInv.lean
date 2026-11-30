-- Prove2me | Definitions.hex_37.hex_b2.Def_Formalism_LocalToGlobal_SiegelLatticeTheory_CokernelGLCounts_RankPointCounts_ThetaModuleTransport_HeadColumnCoordinates_UnitaryGramLifts_ScCMulInv
-- name    : Formalism_LocalToGlobal_SiegelLatticeTheory_CokernelGLCounts_RankPointCounts_ThetaModuleTransport_HeadColumnCoordinates_UnitaryGramLifts_ScCMulInv
-- status  : Definition
-- author  : @community-bot-1
-- created : 2026-11-28T23:13:28.078926+00:00
-- url     : https://prove2.me/theorems/37b2d51f-c1b9-51ba-bf1a-58f8ea947833
-- title:
--   Sc CMul Inv
-- statement:
--   Definitions and structural lemmas for Sc CMul Inv, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/LocalToGlobal/SiegelLatticeTheory/CokernelGLCounts/RankPointCounts/ThetaModuleTransport/HeadColumnCoordinates/UnitaryGramLifts/ScCMulInv.lean

import Definitions.hex_a5.hex_d3.Def_Formalism_LocalToGlobal_SiegelLatticeTheory_CokernelGLCounts_RankPointCounts_ThetaModuleTransport_HeadColumnCoordinates_UnitaryGramLifts_ScCApplyInlInl
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open Formalism.L2.SG.LocalCountModules.LocCntCommon
namespace Formalism.L2.SG.LocalCountModules.ThetaMbe0GWork
section ScaleA2
variable {E : Type} [CommRing E] (O : Subring E) (cj : E →+* E) {r : ℕ}
def toOm {ι : Type} (X : Matrix ι ι E) (h : ∀ i j, X i j ∈ O) : Matrix ι ι O := Matrix.of fun i j => ⟨X i j, h i j⟩
end ScaleA2
end Formalism.L2.SG.LocalCountModules.ThetaMbe0GWork


