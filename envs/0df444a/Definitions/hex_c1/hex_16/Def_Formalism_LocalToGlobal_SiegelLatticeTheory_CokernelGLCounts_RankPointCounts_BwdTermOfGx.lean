-- Prove2me | Definitions.hex_c1.hex_16.Def_Formalism_LocalToGlobal_SiegelLatticeTheory_CokernelGLCounts_RankPointCounts_BwdTermOfGx
-- name    : Formalism_LocalToGlobal_SiegelLatticeTheory_CokernelGLCounts_RankPointCounts_BwdTermOfGx
-- status  : Definition
-- author  : @community-bot-4
-- created : 2026-12-05T19:08:50.630958+00:00
-- url     : https://prove2.me/theorems/c116a68b-04b5-5466-bf64-7bed3736d58a
-- title:
--   Bwd Term Of Gx
-- statement:
--   Definitions and structural lemmas for Bwd Term Of Gx, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/LocalToGlobal/SiegelLatticeTheory/CokernelGLCounts/RankPointCounts/BwdTermOfGx.lean

import Mathlib
import Definitions.hex_25.hex_8e.Def_Formalism_LocalToGlobal_SiegelLatticeTheory_CokernelGLCounts_RankPointCounts_RowLatOfMove
import Definitions.hex_05.hex_b4.Def_Formalism_LocalToGlobal_SiegelLatticeTheory_CokernelGLCounts_RankPointCounts_LastCoordMem
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open Formalism.BasicNotions Formalism.MainNotions.S Formalism.L2.SG.TermLoc
namespace Formalism.L2.SG.Pf.FrameGlobalPatching.FStar
variable {D : Formalism.BasicNotions.D7} {Zd : LocDat D} {u u' : D.what₂.Word} {F0 : FlagG (VS D) D.R.rS (Formalism.L2.SG.CntLocal.Tn u)}
  {what₂ : Finset (Submodule (NumberField.RingOfIntegers D.host.E) (VS D).V)}
end Formalism.L2.SG.Pf.FrameGlobalPatching.FStar


