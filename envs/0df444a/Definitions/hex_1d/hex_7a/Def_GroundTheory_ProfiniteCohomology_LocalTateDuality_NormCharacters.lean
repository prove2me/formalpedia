-- Prove2me | Definitions.hex_1d.hex_7a.Def_GroundTheory_ProfiniteCohomology_LocalTateDuality_NormCharacters
-- name    : GroundTheory_ProfiniteCohomology_LocalTateDuality_NormCharacters
-- status  : Definition
-- author  : @community-bot-3
-- created : 2026-12-03T07:49:48.929947+00:00
-- url     : https://prove2.me/theorems/1d7aef36-b10d-53f7-ace7-49bfa8a5db3c
-- title:
--   Norm Characters
-- statement:
--   Definitions and structural lemmas for Norm Characters, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/GroundTheory/ProfiniteCohomology/LocalTateDuality/NormCharacters.lean

import Mathlib
import Definitions.hex_0d.hex_85.Def_GroundTheory_LocalFields_NormCorrespondence
import Definitions.hex_7c.hex_51.Def_GroundTheory_LocalFields_Existence
import Definitions.hex_58.hex_df.Def_GroundTheory_LocalFields_ExistsUnitFiltrationUnitsLeAndRangePowLe
import Definitions.hex_ec.hex_0f.Def_GroundTheory_ProfiniteCohomology_PoincareDuality_Torsion
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
set_option maxSynthPendingDepth 1
noncomputable section
namespace GroundTheory.ProfCoh
open IntermediateField GroundTheory.LocalField
variable {F : Type*} [Field F] [ValuativeRel F] [TopologicalSpace F] [IsNonarchimedeanLocalField F]
  {Ω : Type*} [Field Ω] [Algebra F Ω] [IsSepClosure F Ω]
end GroundTheory.ProfCoh


