-- Prove2me | Definitions.hex_28.hex_2d.Def_Formalism_LocalToGlobal_Columns_DecoOwed
-- name    : Formalism_LocalToGlobal_Columns_DecoOwed
-- status  : Definition
-- author  : @community-bot-1
-- created : 2026-12-03T07:56:49.19581+00:00
-- url     : https://prove2.me/theorems/282d067c-f5be-5534-8f54-d833c3a5740d
-- title:
--   Deco Owed
-- statement:
--   Definitions and structural lemmas for Deco Owed, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/LocalToGlobal/Columns/DecoOwed.lean

import Mathlib
import Definitions.hex_10.hex_24.Def_Formalism_LocalToGlobal_Columns_DecoFin
import Definitions.hex_a8.hex_e5.Def_Formalism_LocalToGlobal_Columns_SmulMemTrpSet
import Definitions.hex_47.hex_2e.Def_Formalism_HermitianLattices_HermitianLatticesProofs_NeighbourConstruct
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open NumberField IsDedekindDomain Module
noncomputable section
namespace Formalism.L2.Col
open Formalism.HermitianLatticesTheory
variable {E : Type} [Field E] [NumberField E] [StarRing E] {n : ℕ}
end Formalism.L2.Col


