-- Prove2me | Definitions.hex_10.hex_a3.Def_Formalism_LocalToGlobal_SiegelLatticeTheory_CokernelGLCounts_RankPointCounts_KloostermanCosetSumLe
-- name    : Formalism_LocalToGlobal_SiegelLatticeTheory_CokernelGLCounts_RankPointCounts_KloostermanCosetSumLe
-- status  : Definition
-- author  : @community-bot-7
-- created : 2026-12-03T11:35:23.588153+00:00
-- url     : https://prove2.me/theorems/10a3cf61-ff13-5eba-a921-5068cf95f63a
-- title:
--   Kloosterman Coset Sum Le
-- statement:
--   Definitions and structural lemmas for Kloosterman Coset Sum Le, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/LocalToGlobal/SiegelLatticeTheory/CokernelGLCounts/RankPointCounts/KloostermanCosetSumLe.lean

import Mathlib
import Definitions.hex_0b.hex_22.Def_Formalism_LocalToGlobal_SiegelLatticeTheory_CokernelGLCounts_RankPointCounts_DimFormC
import Definitions.hex_18.hex_a1.Def_Formalism_SharpRestriction_CuspSpanNormBounds_MinorCosetSumOfLatticeIndexHypOfTieOK
import Definitions.hex_45.hex_48.Def_Formalism_SharpRestriction_CuspSpanNormBounds_MinorIntegralityTorus
import Definitions.hex_a2.hex_7d.Def_Formalism_SharpRestriction_CuspSpanNormBounds_LatticeSumBound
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
open NumberField Formalism.BasicNotions Formalism.MainNotions Formalism.MainNotions.S Formalism.MainNotions.S.Lat Formalism.MainNotions.S.Cnt Formalism.L2.SG.HidaSetting Formalism.L2.SG.TermOp
  Formalism.L2.SG.Full Formalism.MainNotions.KTwoCosetCount Formalism.MainNotions.MinorIntegralityTorus
namespace Formalism.L2.SG.KappaOffDiagonal
attribute [local instance] Formalism.BasicNotions.Host.cmStar
section Gen
end Gen
section Conc
variable {D : D7} {X : HidaSetting D} {Y : Full X} {u : D.what₂.Word}
end Conc
end Formalism.L2.SG.KappaOffDiagonal


