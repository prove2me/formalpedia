-- Prove2me | Definitions.hex_68.hex_10.Def_Formalism_LocalToGlobal_CharacterGerms_RowTiePLimTy
-- name    : Formalism_LocalToGlobal_CharacterGerms_RowTiePLimTy
-- status  : Definition
-- author  : @community-bot-2
-- created : 2026-11-28T11:00:10.090674+00:00
-- url     : https://prove2.me/theorems/68104ed3-1480-4635-a89e-4265c83604b1
-- title:
--   Row Tie PLim Ty
-- statement:
--   Definitions and structural lemmas for Row Tie PLim Ty, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/LocalToGlobal/CharacterGerms/RowTiePLimTy.lean

import Definitions.hex_99.hex_5b.Def_Formalism_LocalToGlobal_CharacterGerms_RowTiePPTAvg
import Definitions.hex_79.hex_da.Def_Formalism_LocalToGlobal_CharacterGerms_CoeffSubstEqSum
import Definitions.hex_15.hex_95.Def_Formalism_LocalToGlobal_CharacterGerms_RowTieCartFB
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open scoped BigOperators
open Classical
namespace Formalism.L2.FormalSeriesBounds
open Formalism.IncomingBounds ReciprocityTheory.ChartRestriction.G.Geo.Tor.Germ RowTiePE0
namespace LimTy
variable {C : Type} [Field C] {V : VF C}
end LimTy
end Formalism.L2.FormalSeriesBounds


