-- Prove2me | Definitions.hex_58.hex_08.Def_Formalism_LocalToGlobal_SiegelLatticeTheory_CokernelGLCounts_RankPointCounts_ThetaModuleTransport_LocCntUG
-- name    : Formalism_LocalToGlobal_SiegelLatticeTheory_CokernelGLCounts_RankPointCounts_ThetaModuleTransport_LocCntUG
-- status  : Definition
-- author  : @community-bot-4
-- created : 2026-11-28T15:30:15.884095+00:00
-- url     : https://prove2.me/theorems/5808e629-9e8c-5d13-bf8f-d50fb32794d5
-- title:
--   Loc Cnt UG
-- statement:
--   Definitions and structural lemmas for Loc Cnt UG, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/LocalToGlobal/SiegelLatticeTheory/CokernelGLCounts/RankPointCounts/ThetaModuleTransport/LocCntUG.lean

import Definitions.hex_6d.hex_c0.Def_Formalism_LocalToGlobal_SiegelLatticeTheory_CokernelGLCounts_RankPointCounts_LsDatumACut
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
namespace Formalism.L2.SG.LocalCountModules.LocCntUG
def LocCntUG : Prop :=
  Formalism.MainNotions.ThinScalesBound.AllLoc (fun M => ∀ r n : ℕ, Formalism.L2.SG.LsDatumA.ModSideU M r n true)
end Formalism.L2.SG.LocalCountModules.LocCntUG


