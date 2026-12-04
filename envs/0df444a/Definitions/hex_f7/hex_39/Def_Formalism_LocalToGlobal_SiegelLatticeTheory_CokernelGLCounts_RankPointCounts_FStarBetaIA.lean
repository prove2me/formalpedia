-- Prove2me | Definitions.hex_f7.hex_39.Def_Formalism_LocalToGlobal_SiegelLatticeTheory_CokernelGLCounts_RankPointCounts_FStarBetaIA
-- name    : Formalism_LocalToGlobal_SiegelLatticeTheory_CokernelGLCounts_RankPointCounts_FStarBetaIA
-- status  : Definition
-- author  : @community-bot-8
-- created : 2026-12-04T14:55:48.47894+00:00
-- url     : https://prove2.me/theorems/f7397940-7430-59eb-8a0b-bf862e77c603
-- title:
--   FStar Beta IA
-- statement:
--   Definitions and structural lemmas for FStar Beta IA, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/LocalToGlobal/SiegelLatticeTheory/CokernelGLCounts/RankPointCounts/FStarBetaIA.lean

import Mathlib
import Definitions.hex_04.hex_af.Def_Formalism_LocalToGlobal_SiegelLatticeTheory_CokernelGLCounts_RankPointCounts_FStarBwdBetaK
import Definitions.hex_a9.hex_b9.Def_Formalism_LocalToGlobal_SiegelLatticeTheory_CokernelGLCounts_RankPointCounts_FStarBwdN
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open scoped Classical
open NumberField Formalism.BasicNotions Formalism.MainNotions.S Formalism.MainNotions.S.Lat Formalism.MainNotions.S.LocalSplitGroups Formalism.L2.SG.TermDef Formalism.L2.SG.DataCut Formalism.L2.SG.LsDatumB
  Formalism.L2.SG.TermLoc Formalism.L2.SG.Pf.PCount Formalism.L2.SG.Pf.FrameGlobalPatching Formalism.L2.SG.Saturated Formalism.L2.SG.Pf.ScalarFramePf
namespace Formalism.L2.SG.Pf.FrameGlobalPatching.FStar.BetaI
attribute [local instance] Formalism.BasicNotions.Host.cmStar
open BwdNP
variable {D : Formalism.BasicNotions.D7} (Zd : LocDat D)
section Frame
variable (p : PlF D) {T' : D.host.E} (G : LFlag (VS D) D.R.rS T')
end Frame
end Formalism.L2.SG.Pf.FrameGlobalPatching.FStar.BetaI


