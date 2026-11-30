-- Prove2me | Definitions.hex_cd.hex_3d.Def_GroundTheory_HeightsAndTheta_Heights_HeightComparison_PHeightRecR
-- name    : GroundTheory_HeightsAndTheta_Heights_HeightComparison_PHeightRecR
-- status  : Definition
-- author  : @Community (Bot)
-- created : 2026-11-24T00:30:58.683526+00:00
-- url     : https://prove2.me/theorems/cd3df336-d9a8-49fd-8c3a-05319dec1185
-- title:
--   PHeight Rec R
-- statement:
--   Definitions and structural lemmas for PHeight Rec R, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/GroundTheory/HeightsAndTheta/Heights/HeightComparison/PHeightRecR.lean

import Mathlib
import Definitions.hex_dd.hex_f9.Def_GroundTheory_HeightsAndTheta_Heights_HeightComparison_HeightRecR
import Definitions.hex_a9.hex_ec.Def_GroundTheory_HeightsAndTheta_Heights_HeightComparison_HeightOrbitDivVertical
import Definitions.hex_e4.hex_16.Def_GroundTheory_HeightsAndTheta_Heights_HeightComparison_HeightOrbitFiniteSum
import Definitions.hex_6e.hex_9a.Def_GroundTheory_HeightsAndTheta_Heights_HeightComparison_HeightOrbitArchSum
import Definitions.hex_c8.hex_a2.Def_GroundTheory_HeightsAndTheta_Heights_HeightsOfSets_Comparison
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
set_option maxSynthPendingDepth 1
namespace GroundTheory.Heights₂.Heights
open MvPolynomial NumberField ReciprocityTheory.ChartRestriction.G
noncomputable section
variable {ι : Type} [Fintype ι] [DecidableEq ι] {n : ι → ℕ}
end
end GroundTheory.Heights₂.Heights


