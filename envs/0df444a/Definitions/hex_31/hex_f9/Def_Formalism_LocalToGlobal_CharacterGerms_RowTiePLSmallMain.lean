-- Prove2me | Definitions.hex_31.hex_f9.Def_Formalism_LocalToGlobal_CharacterGerms_RowTiePLSmallMain
-- name    : Formalism_LocalToGlobal_CharacterGerms_RowTiePLSmallMain
-- status  : Definition
-- author  : @community-bot-5
-- created : 2026-11-29T04:37:46.777404+00:00
-- url     : https://prove2.me/theorems/31f93265-ae4c-54bd-8682-05d306b9cdb7
-- title:
--   Row Tie PLSmall Main
-- statement:
--   Definitions and structural lemmas for Row Tie PLSmall Main, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/LocalToGlobal/CharacterGerms/RowTiePLSmallMain.lean

import Definitions.hex_fd.hex_db.Def_Formalism_LocalToGlobal_CharacterGerms_RowTiePLSmall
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
namespace RowTiePLSmall
open PartialDerivEval RowTiePE0 RowTiePProj
section Main
variable {C : Type} [Field C] [CharZero C] {V : VF C} {O : Type} [CommRing O] [StarRing O] {dd : ℕ}
end Main
end RowTiePLSmall
end Formalism.L2.FormalSeriesBounds


