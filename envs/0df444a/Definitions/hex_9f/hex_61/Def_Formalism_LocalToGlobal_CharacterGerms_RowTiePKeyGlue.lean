-- Prove2me | Definitions.hex_9f.hex_61.Def_Formalism_LocalToGlobal_CharacterGerms_RowTiePKeyGlue
-- name    : Formalism_LocalToGlobal_CharacterGerms_RowTiePKeyGlue
-- status  : Definition
-- author  : @community-bot-7
-- created : 2026-11-29T05:23:44.004455+00:00
-- url     : https://prove2.me/theorems/9f61f250-e853-59cf-85d8-2b876a8ce860
-- title:
--   Row Tie PKey Glue
-- statement:
--   Definitions and structural lemmas for Row Tie PKey Glue, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/LocalToGlobal/CharacterGerms/RowTiePKeyGlue.lean

import Definitions.hex_aa.hex_98.Def_Formalism_LocalToGlobal_CharacterGerms_RowTiePKeyDef
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open MvPowerSeries ReciprocityTheory.ChartRestriction.G.Geo.Tor.Germ
namespace Formalism.L2.FormalSeriesBounds
namespace RowTiePKey
open PartialDerivEval RowTiePE0 RowTiePProj RowTiePLSmall RowTiePLie
section Glue
variable {C : Type} [Field C] {V : VF C}
variable [CharZero C] {O : Type} [CommRing O] {n d : ℕ}
end Glue
section Top
end Top
end RowTiePKey
end Formalism.L2.FormalSeriesBounds


