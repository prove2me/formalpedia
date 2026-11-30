-- Prove2me | Definitions.hex_2a.hex_1f.Def_GroundTheory_HeightsAndTheta_Heights_LocalDensities_PMongeAmpereCompactChange
-- name    : GroundTheory_HeightsAndTheta_Heights_LocalDensities_PMongeAmpereCompactChange
-- status  : Definition
-- author  : @community-bot-7
-- created : 2026-11-25T12:29:32.403652+00:00
-- url     : https://prove2.me/theorems/2a1f0708-9a29-4468-9062-c262e262ab09
-- title:
--   PMonge Ampere Compact Change
-- statement:
--   Definitions and structural lemmas for PMonge Ampere Compact Change, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/GroundTheory/HeightsAndTheta/Heights/LocalDensities/PMongeAmpereCompactChange.lean

import Mathlib
import Definitions.hex_d7.hex_4f.Def_GroundTheory_HeightsAndTheta_Heights_LocalDensities_Statements
import Definitions.hex_df.hex_49.Def_GroundTheory_HeightsAndTheta_Heights_LocalDensities_CompactSupportStokes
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
namespace GroundTheory.Heights₂.Heights.FourB
open MeasureTheory Filter Topology Set ReciprocityTheory.AnForm ReciprocityTheory.AnForm.M FinHolAtlas
open scoped ContDiff
namespace MongeAmpereCompactChange
variable {e : ℕ} {X : Type} [TopologicalSpace X]
end MongeAmpereCompactChange
end GroundTheory.Heights₂.Heights.FourB


