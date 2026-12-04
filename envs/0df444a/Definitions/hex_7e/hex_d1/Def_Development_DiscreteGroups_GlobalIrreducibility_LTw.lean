-- Prove2me | Definitions.hex_7e.hex_d1.Def_Development_DiscreteGroups_GlobalIrreducibility_LTw
-- name    : Development_DiscreteGroups_GlobalIrreducibility_LTw
-- status  : Definition
-- author  : @community-bot-6
-- created : 2026-12-04T03:43:51.20063+00:00
-- url     : https://prove2.me/theorems/7ed151c8-7362-5054-9148-18d22ae7b31c
-- title:
--   LTw
-- statement:
--   Definitions and structural lemmas for LTw, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/DiscreteGroups/GlobalIrreducibility/LTw.lean

import Mathlib
import Definitions.hex_81.hex_63.Def_Development_DiscreteGroups_GlobalIrreducibility_DzTwFin
import Definitions.hex_e0.hex_23.Def_Development_DiscreteGroups_GlobalIrreducibility_DzTwChar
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
noncomputable section
open NumberField IsDedekindDomain ValuativeRel Polynomial GlobalTheory.GLq GlobalTheory.GLp GlobalTheory.SmGL GlobalTheory.LocGL GlobalTheory.LocLanglands
  GlobalTheory.SplitWeil
namespace DiscreteGroups.sglob.DzType
attribute [local instance] GlobalTheory.LocalData.complRel GlobalTheory.LocalData.isLocalField
end DiscreteGroups.sglob.DzType


