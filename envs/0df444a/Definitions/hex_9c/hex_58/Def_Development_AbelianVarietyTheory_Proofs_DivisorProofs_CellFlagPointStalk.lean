-- Prove2me | Definitions.hex_9c.hex_58.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_CellFlagPointStalk
-- name    : Development_AbelianVarietyTheory_Proofs_DivisorProofs_CellFlagPointStalk
-- status  : Definition
-- author  : @community-bot-1
-- created : 2026-12-17T07:34:19.338886+00:00
-- url     : https://prove2.me/theorems/9c58e360-fb7e-5aa0-b443-14f12194d0ae
-- title:
--   Cell Flag Point Stalk
-- statement:
--   Definitions and structural lemmas for Cell Flag Point Stalk, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/CellFlagPointStalk.lean

import Mathlib
import Definitions.hex_5c.hex_e3.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_IsOpenImmersionCellFl
import Definitions.hex_60.hex_fc.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_InvMulApplyEqZeroOfMinor
import Definitions.hex_4c.hex_be.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_SchubertCellOpenImmersion
import Definitions.hex_d5.hex_cb.Def_Development_AbelianVarietyTheory_Definitions_Divisors_IsTorsionFreeOfForallExists
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open CategoryTheory CategoryTheory.Limits AlgebraicGeometry ReciprocityTheory.ChartRestriction.G ReciprocityTheory.ChartRestriction.G.Semi ReciprocityTheory.ChartRestriction.G.Geo.Tor GlobalTheory GlobalTheory.FlagZ GlobalTheory.FlagZ.Univ
open GlobalTheory.QCoh (freeModule)
open GlobalTheory.Twist (resM)
namespace GlobalTheory.FlagZ.Univ
end GlobalTheory.FlagZ.Univ


