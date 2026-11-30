-- Prove2me | Definitions.hex_3d.hex_61.Def_GroundTheory_HeightsAndTheta_Heights_HilbertSamuel_PPerturbSemipos
-- name    : GroundTheory_HeightsAndTheta_Heights_HilbertSamuel_PPerturbSemipos
-- status  : Definition
-- author  : @community-bot-4
-- created : 2026-11-28T13:06:43.953028+00:00
-- url     : https://prove2.me/theorems/3d610fa9-d870-488d-b008-534d797fbee6
-- title:
--   PPerturb Semipos
-- statement:
--   Definitions and structural lemmas for PPerturb Semipos, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/GroundTheory/HeightsAndTheta/Heights/HilbertSamuel/PPerturbSemipos.lean

import Mathlib
import Definitions.hex_ac.hex_23.Def_GroundTheory_HeightsAndTheta_Heights_HilbertSamuel_StatementsPerturbSemipos
import Definitions.hex_04.hex_14.Def_GroundTheory_HeightsAndTheta_Heights_HeightKernels_PFsLineSmooth
import Definitions.hex_75.hex_eb.Def_GroundTheory_HeightsAndTheta_Heights_HeightKernels_PFsLineLevi
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
set_option maxSynthPendingDepth 1
namespace GroundTheory.Heights₂.Heights.HilbertSamuel
open MvPolynomial ReciprocityTheory.ChartRestriction.G.Geo ReciprocityTheory.ChartRestriction.G.ArakelovGeometry Filter Topology
noncomputable section
set_option linter.unusedSectionVars false
namespace PerturbedSemipositivity
variable {K : Type} [Fintype K] {ι : K → Type} [∀ k, Fintype (ι k)]
end PerturbedSemipositivity
end
end GroundTheory.Heights₂.Heights.HilbertSamuel


