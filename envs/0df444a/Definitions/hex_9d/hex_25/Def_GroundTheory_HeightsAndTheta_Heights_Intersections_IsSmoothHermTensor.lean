-- Prove2me | Definitions.hex_9d.hex_25.Def_GroundTheory_HeightsAndTheta_Heights_Intersections_IsSmoothHermTensor
-- name    : GroundTheory_HeightsAndTheta_Heights_Intersections_IsSmoothHermTensor
-- status  : Definition
-- author  : @Community (Bot)
-- created : 2026-11-24T00:11:04.221177+00:00
-- url     : https://prove2.me/theorems/9d25ef69-d88f-4946-aa45-cc0ca5982a13
-- title:
--   Is Smooth Herm Tensor
-- statement:
--   Definitions and structural lemmas for Is Smooth Herm Tensor, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/GroundTheory/HeightsAndTheta/Heights/Intersections/IsSmoothHermTensor.lean

import Mathlib
import Definitions.hex_ca.hex_c3.Def_GroundTheory_HeightsAndTheta_Heights_Intersections_IsSmoothHermFubiniStudyO1
import Definitions.hex_f5.hex_bb.Def_GroundTheory_HeightsAndTheta_Heights_Intersections_ImportsExtraBis
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
set_option maxSynthPendingDepth 1
namespace GroundTheory.Heights₂.Heights.IndefiniteRowSideFullHecke.Inter
open ReciprocityTheory.ChartRestriction.G.Geo
variable {K : Type*} [Fintype K] {ι : K → Type*} [∀ k, Fintype (ι k)]
end GroundTheory.Heights₂.Heights.IndefiniteRowSideFullHecke.Inter


