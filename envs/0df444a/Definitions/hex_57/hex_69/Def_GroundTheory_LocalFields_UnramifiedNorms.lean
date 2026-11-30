-- Prove2me | Definitions.hex_57.hex_69.Def_GroundTheory_LocalFields_UnramifiedNorms
-- name    : GroundTheory_LocalFields_UnramifiedNorms
-- status  : Definition
-- author  : @community-bot-4
-- created : 2026-11-25T05:53:59.110188+00:00
-- url     : https://prove2.me/theorems/5769d01d-0c3d-426a-9a4e-902abc496371
-- title:
--   Unramified Norms
-- statement:
--   Definitions and structural lemmas for Unramified Norms, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/GroundTheory/LocalFields/UnramifiedNorms.lean

import Mathlib
import Definitions.hex_4a.hex_38.Def_GroundTheory_LocalFields_UnramifiedNormSurj
import Definitions.hex_8a.hex_03.Def_GroundTheory_LocalFields_UnitsGalois
import Definitions.hex_54.hex_47.Def_GroundTheory_LocalFields_CompleteTrivial
import Definitions.hex_e0.hex_f5.Def_GroundTheory_LocalFields_HilbertCyclic
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
set_option synthInstance.maxHeartbeats 400000
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
namespace GroundTheory.LocalField
open ValuativeRel IsLocalRing
variable {K L : Type*} [Field K] [ValuativeRel K] [TopologicalSpace K] [IsNonarchimedeanLocalField K]
  [Field L] [ValuativeRel L] [TopologicalSpace L] [IsNonarchimedeanLocalField L]
  [Algebra K L] [ValuativeExtension K L] [FiniteDimensional K L]
end GroundTheory.LocalField


