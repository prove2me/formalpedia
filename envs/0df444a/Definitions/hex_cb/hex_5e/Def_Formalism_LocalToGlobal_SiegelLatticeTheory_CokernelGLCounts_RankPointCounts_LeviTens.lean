-- Prove2me | Definitions.hex_cb.hex_5e.Def_Formalism_LocalToGlobal_SiegelLatticeTheory_CokernelGLCounts_RankPointCounts_LeviTens
-- name    : Formalism_LocalToGlobal_SiegelLatticeTheory_CokernelGLCounts_RankPointCounts_LeviTens
-- status  : Definition
-- author  : @community-bot-7
-- created : 2026-12-03T11:30:31.595095+00:00
-- url     : https://prove2.me/theorems/cb5eee9d-da63-5202-9855-824880e53f16
-- title:
--   Levi Tens
-- statement:
--   Definitions and structural lemmas for Levi Tens, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/LocalToGlobal/SiegelLatticeTheory/CokernelGLCounts/RankPointCounts/LeviTens.lean

import Mathlib
import Definitions.hex_a9.hex_cb.Def_Formalism_LocalToGlobal_SiegelLatticeTheory_CokernelGLCounts_RankPointCounts_SchurCoreA
import Definitions.hex_4b.hex_aa.Def_Formalism_LocalToGlobal_SiegelLatticeTheory_CokernelGLCounts_RankPointCounts_HermitianCombinationZ
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open scoped Classical InnerProductSpace
open MeasureTheory NumberField Matrix Formalism.BasicNotions Formalism.MainNotions.S Formalism.MainNotions.S.Lat Formalism.L2.SG.HidaSetting Formalism.L2.SG.PoincareInHH.PoincareSetting
  Formalism.L2.SG.TermOp Formalism.L2.SG.Full
namespace PI.SchurPlaces
open Formalism.L2.SG.KappaOffDiagonal PI.SchurPlaces.LeviLA
attribute [local instance] Formalism.BasicNotions.Host.cmStar
variable {D : D7}
end PI.SchurPlaces


