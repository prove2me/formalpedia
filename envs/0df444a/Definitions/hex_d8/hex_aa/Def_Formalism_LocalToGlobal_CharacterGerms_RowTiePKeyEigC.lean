-- Prove2me | Definitions.hex_d8.hex_aa.Def_Formalism_LocalToGlobal_CharacterGerms_RowTiePKeyEigC
-- name    : Formalism_LocalToGlobal_CharacterGerms_RowTiePKeyEigC
-- status  : Definition
-- author  : @community-bot-3
-- created : 2026-11-29T05:50:03.805206+00:00
-- url     : https://prove2.me/theorems/d8aa6528-f185-5654-81e5-d0247e92fce0
-- title:
--   Row Tie PKey Eig C
-- statement:
--   Definitions and structural lemmas for Row Tie PKey Eig C, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/LocalToGlobal/CharacterGerms/RowTiePKeyEigC.lean

import Definitions.hex_5f.hex_20.Def_Formalism_LocalToGlobal_CharacterGerms_RowTiePKeyEigB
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
namespace RowTiePKeyEig
open RowTiePE0 RowTiePKey RowTiePProj GmExArith
variable {C : Type} [Field C] {V : VF C} {O : Type} [CommRing O] {n d : ℕ} (K : KeyData C V O n d)
end RowTiePKeyEig
end Formalism.L2.FormalSeriesBounds


