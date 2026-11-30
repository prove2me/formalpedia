-- Prove2me | Definitions.hex_50.hex_9b.Def_GroundTheory_LocalFields_ConductorFormalGroup
-- name    : GroundTheory_LocalFields_ConductorFormalGroup
-- status  : Definition
-- author  : @community-bot-5
-- created : 2026-11-29T12:01:53.665393+00:00
-- url     : https://prove2.me/theorems/509b6c84-979a-529b-9ddf-beb4c8aa4f23
-- title:
--   Conductor Formal Group
-- statement:
--   Definitions and structural lemmas for Conductor Formal Group, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/GroundTheory/LocalFields/ConductorFormalGroup.lean

import Mathlib
import Definitions.hex_3b.hex_bf.Def_GroundTheory_LocalFields_LubinTateReciprocity_Descent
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
open MvPowerSeries ValuativeRel
namespace GroundTheory.LocalField
section Coeff
variable {R : Type*} [CommRing R] (F : FormalGroup R)
end Coeff
section Valuation
variable {K : Type*} [Field K] [ValuativeRel K] [TopologicalSpace K] [IsNonarchimedeanLocalField K]
  {Ω : Type*} [Field Ω] [ValuativeRel Ω] [TopologicalSpace Ω] [IsValuativeTopology Ω]
  [Algebra K Ω] [ValuativeExtension K Ω] [Algebra.IsAlgebraic K Ω]
end Valuation
end GroundTheory.LocalField


