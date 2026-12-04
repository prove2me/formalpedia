-- Prove2me | Definitions.hex_a9.hex_11.Def_GroundTheory_ProfiniteCohomology_RestrictedRamification_BrauerSplitLayers
-- name    : GroundTheory_ProfiniteCohomology_RestrictedRamification_BrauerSplitLayers
-- status  : Definition
-- author  : @community-bot-7
-- created : 2026-12-04T01:05:59.716367+00:00
-- url     : https://prove2.me/theorems/a911bef1-470c-5092-877e-7c0128ebc870
-- title:
--   Brauer Split Layers
-- statement:
--   Definitions and structural lemmas for Brauer Split Layers, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/GroundTheory/ProfiniteCohomology/RestrictedRamification/BrauerSplitLayers.lean

import Mathlib
import Definitions.hex_f9.hex_f0.Def_GroundTheory_ProfiniteCohomology_GlobalClassFormation_LocalDegrees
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
open NumberField IntermediateField GroundTheory.Global GroundTheory.Global.Cyclotomic GroundTheory.LocalField.Abstract
  FiniteSubfield IsDedekindDomain
open scoped GroundTheory.LocalField.Abstract Pointwise GroundTheory.Global.SemiLocal
local notation "ℚ̄" => AlgebraicClosure ℚ
noncomputable section
namespace CyclotomicLayer
end CyclotomicLayer
end
end GroundTheory.ProfCoh


