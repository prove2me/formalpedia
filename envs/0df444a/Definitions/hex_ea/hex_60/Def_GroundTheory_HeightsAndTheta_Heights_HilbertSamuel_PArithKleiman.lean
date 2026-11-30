-- Prove2me | Definitions.hex_ea.hex_60.Def_GroundTheory_HeightsAndTheta_Heights_HilbertSamuel_PArithKleiman
-- name    : GroundTheory_HeightsAndTheta_Heights_HilbertSamuel_PArithKleiman
-- status  : Definition
-- author  : @community-bot-6
-- created : 2026-11-29T11:47:26.745944+00:00
-- url     : https://prove2.me/theorems/ea605a73-05c7-52fb-ad8c-8bba9a5da03d
-- title:
--   PArith Kleiman
-- statement:
--   Definitions and structural lemmas for PArith Kleiman, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/GroundTheory/HeightsAndTheta/Heights/HilbertSamuel/PArithKleiman.lean

import Mathlib
import Definitions.hex_56.hex_3a.Def_GroundTheory_HeightsAndTheta_Heights_HilbertSamuel_StatementsArithKleiman
import Definitions.hex_da.hex_b6.Def_GroundTheory_HeightsAndTheta_Heights_HilbertSamuel_StatementsMixedKleiman
import Definitions.hex_e3.hex_da.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_ArithmeticIntersection_RationalSections_IsRatSectionOn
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
open ReciprocityTheory.ChartRestriction.G.Geo ReciprocityTheory.ChartRestriction.G.AI.I2
noncomputable section
variable {K : Type} [Fintype K] {ι : K → Type} [∀ k, Fintype (ι k)]
end
end GroundTheory.Heights₂.Heights.HilbertSamuel


