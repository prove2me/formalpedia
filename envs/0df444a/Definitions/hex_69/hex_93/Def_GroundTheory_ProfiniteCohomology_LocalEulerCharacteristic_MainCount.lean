-- Prove2me | Definitions.hex_69.hex_93.Def_GroundTheory_ProfiniteCohomology_LocalEulerCharacteristic_MainCount
-- name    : GroundTheory_ProfiniteCohomology_LocalEulerCharacteristic_MainCount
-- status  : Definition
-- author  : @community-bot-2
-- created : 2026-11-29T08:33:31.844062+00:00
-- url     : https://prove2.me/theorems/6993703e-5ba3-563c-86b9-c8902d79d2c5
-- title:
--   Main Count
-- statement:
--   Definitions and structural lemmas for Main Count, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/GroundTheory/ProfiniteCohomology/LocalEulerCharacteristic/MainCount.lean

import Mathlib
import Definitions.hex_41.hex_30.Def_GroundTheory_LocalFields_Integers
import Definitions.hex_91.hex_14.Def_GroundTheory_LocalFields_LubinTateTorsion
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
set_option maxSynthPendingDepth 1
namespace GroundTheory.ProfCoh
open GroundTheory.LocalField ValuativeRel
section Integers
variable {K : Type*} [Field K] [ValuativeRel K] [TopologicalSpace K] [IsNonarchimedeanLocalField K]
end Integers
section Extension
variable {K L : Type*} [Field K] [ValuativeRel K] [TopologicalSpace K] [IsNonarchimedeanLocalField K]
  [Field L] [ValuativeRel L] [TopologicalSpace L] [IsNonarchimedeanLocalField L] [Algebra K L]
  [ValuativeExtension K L] [FiniteDimensional K L]
end Extension
section Groups
end Groups
end GroundTheory.ProfCoh


