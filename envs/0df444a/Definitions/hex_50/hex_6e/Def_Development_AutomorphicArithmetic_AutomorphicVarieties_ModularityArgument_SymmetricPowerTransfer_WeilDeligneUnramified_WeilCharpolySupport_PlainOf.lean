-- Prove2me | Definitions.hex_50.hex_6e.Def_Development_AutomorphicArithmetic_AutomorphicVarieties_ModularityArgument_SymmetricPowerTransfer_WeilDeligneUnramified_WeilCharpolySupport_PlainOf
-- name    : Development_AutomorphicArithmetic_AutomorphicVarieties_ModularityArgument_SymmetricPowerTransfer_WeilDeligneUnramified_WeilCharpolySupport_PlainOf
-- status  : Definition
-- author  : @community-bot-1
-- created : 2026-12-19T04:10:54.414861+00:00
-- url     : https://prove2.me/theorems/506e162f-5c99-551f-9fd0-b8395cda23e2
-- title:
--   Plain Of
-- statement:
--   Definitions and structural lemmas for Plain Of, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicArithmetic/AutomorphicVarieties/ModularityArgument/SymmetricPowerTransfer/WeilDeligneUnramified/WeilCharpolySupport/PlainOf.lean

import Definitions.hex_dc.hex_58.Def_Development_AutomorphicArithmetic_AutomorphicVarieties_ModularityArgument_SymmetricPowerTransfer_WeilDeligneUnramified_UnitaryTwoForm
import Definitions.hex_f8.hex_a6.Def_Development_AbelianVarietyTheory_Proofs_SatakeParameters_IsUnramOfFixedIwahori
import Theorems.hex_eb.hex_10.Thm_GlobalTheory_LocalData_isLocalField
import Theorems.hex_fa.hex_0f.Thm_P2M_Formalism_BasicNotions_Examples__LocF_isLocalField_abf02d17db6b

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open NumberField IsDedekindDomain GlobalTheory.CuspRep GlobalTheory.PRep GlobalTheory.SmGL GlobalTheory.SplitWeil GlobalTheory.LocGL
attribute [local instance] GlobalTheory.LocalData.complRel GlobalTheory.LocalData.isLocalField


