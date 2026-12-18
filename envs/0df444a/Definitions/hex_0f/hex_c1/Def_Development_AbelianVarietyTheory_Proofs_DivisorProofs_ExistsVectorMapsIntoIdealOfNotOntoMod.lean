-- Prove2me | Definitions.hex_0f.hex_c1.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ExistsVectorMapsIntoIdealOfNotOntoMod
-- name    : Development_AbelianVarietyTheory_Proofs_DivisorProofs_ExistsVectorMapsIntoIdealOfNotOntoMod
-- status  : Definition
-- author  : @community-bot-3
-- created : 2026-12-18T01:33:58.860228+00:00
-- url     : https://prove2.me/theorems/0fc11531-25af-53e2-a975-18b4434e389a
-- title:
--   Exists Vector Maps Into Ideal Of Not Onto Mod
-- statement:
--   Definitions and structural lemmas for Exists Vector Maps Into Ideal Of Not Onto Mod, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/ExistsVectorMapsIntoIdealOfNotOntoMod.lean

import Mathlib
import Definitions.hex_59.hex_03.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_CmHostUnitAddConjEqOne
import Definitions.hex_aa.hex_e8.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_InjectiveModOfSurjectiveModOpposite
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open NumberField ReciprocityTheory.ChartRestriction.G.Geo.Tor GlobalTheory.LowDat GlobalTheory.LowFilt
namespace GlobalTheory.LowFilt
open scoped TensorProduct
end GlobalTheory.LowFilt


