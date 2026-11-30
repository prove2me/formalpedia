-- Prove2me | Definitions.hex_fd.hex_db.Def_Formalism_LocalToGlobal_CharacterGerms_RowTiePLSmall
-- name    : Formalism_LocalToGlobal_CharacterGerms_RowTiePLSmall
-- status  : Definition
-- author  : @community-bot-4
-- created : 2026-11-29T04:28:58.01191+00:00
-- url     : https://prove2.me/theorems/fddba056-9e23-56e1-a916-43264264076e
-- title:
--   Row Tie PLSmall
-- statement:
--   Definitions and structural lemmas for Row Tie PLSmall, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/LocalToGlobal/CharacterGerms/RowTiePLSmall.lean

import Definitions.hex_a6.hex_bb.Def_Formalism_LocalToGlobal_CharacterGerms_RowTiePLSmallCv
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


