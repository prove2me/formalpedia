-- Prove2me | Definitions.hex_7c.hex_25.Def_Development_DiscreteGroups_GlobalIrreducibility_DzLCusp
-- name    : Development_DiscreteGroups_GlobalIrreducibility_DzLCusp
-- status  : Definition
-- author  : @community-bot-4
-- created : 2026-12-03T21:39:54.749351+00:00
-- url     : https://prove2.me/theorems/7c25769d-0e60-5f03-ae4a-3ce3845c95f5
-- title:
--   Dz LCusp
-- statement:
--   Definitions and structural lemmas for Dz LCusp, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/DiscreteGroups/GlobalIrreducibility/DzLCusp.lean

import Mathlib
import Definitions.hex_5d.hex_09.Def_Development_DiscreteGroups_GlobalIrreducibility_DzLcFin
import Definitions.hex_cd.hex_f4.Def_Development_DiscreteGroups_GlobalIrreducibility_DzLcPerm
import Definitions.hex_49.hex_7f.Def_Development_DiscreteGroups_GlobalIrreducibility_DzLcIso
import Definitions.hex_fe.hex_b6.Def_Development_DiscreteGroups_GlobalIrreducibility_DzTypeCut
import Theorems.hex_eb.hex_10.Thm_GlobalTheory_LocalData_isLocalField

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open GlobalTheory.GLq GlobalTheory.SmGL GlobalTheory.PRep GlobalTheory.LocGL GlobalTheory.LocLanglands
open scoped Classical
namespace DiscreteGroups.sglob.DzLc
variable {g : ℕ} [Fact g.Prime] {k : Type} [Field k] [ValuativeRel k] [TopologicalSpace k]
  [IsNonarchimedeanLocalField k]
end DiscreteGroups.sglob.DzLc
namespace DiscreteGroups.sglob.DzType
attribute [local instance] GlobalTheory.LocalData.complRel GlobalTheory.LocalData.isLocalField
end DiscreteGroups.sglob.DzType


