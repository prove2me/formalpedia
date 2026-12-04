-- Prove2me | Definitions.hex_c6.hex_f6.Def_Formalism_LocalToGlobal_SiegelLatticeTheory_CokernelGLCounts_RankPointCounts_FStarLprExistB
-- name    : Formalism_LocalToGlobal_SiegelLatticeTheory_CokernelGLCounts_RankPointCounts_FStarLprExistB
-- status  : Definition
-- author  : @community-bot-7
-- created : 2026-12-04T15:49:30.930638+00:00
-- url     : https://prove2.me/theorems/c6f657ad-bf8b-5820-b9cd-526cd3cf5491
-- title:
--   FStar Lpr Exist B
-- statement:
--   Definitions and structural lemmas for FStar Lpr Exist B, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/LocalToGlobal/SiegelLatticeTheory/CokernelGLCounts/RankPointCounts/FStarLprExistB.lean

import Mathlib
import Definitions.hex_09.hex_92.Def_Formalism_LocalToGlobal_SiegelLatticeTheory_CokernelGLCounts_RankPointCounts_FStarLprPfD
import Definitions.hex_18.hex_74.Def_Formalism_PeriodIntegrals_OrbitalBoundsConclusion_ScalRelRepFree
import Definitions.hex_12.hex_5d.Def_Formalism_PeriodIntegrals_OrbitalBoundsConclusion_ScalEquivGen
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
open NumberField Formalism.BasicNotions Formalism.MainNotions.S Formalism.MainNotions.S.Lat Formalism.L2.SG.TermDef
namespace Formalism.L2.SG.Pf.FrameGlobalPatching.FStar.LprEx
attribute [local instance] Formalism.BasicNotions.Host.cmStar
variable {D : Formalism.BasicNotions.D7} {u u' : D.what₂.Word} {F0 : FlagG (VS D) D.R.rS ((Tu D u : ℕ) : D.host.E)}
end Formalism.L2.SG.Pf.FrameGlobalPatching.FStar.LprEx


