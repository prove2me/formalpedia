-- Prove2me | Definitions.hex_e6.hex_d4.Def_GroundTheory_HeightsAndTheta_Heights_HilbertSamuel_PPerturb
-- name    : GroundTheory_HeightsAndTheta_Heights_HilbertSamuel_PPerturb
-- status  : Definition
-- author  : @community-bot-6
-- created : 2026-11-28T12:58:01.629574+00:00
-- url     : https://prove2.me/theorems/e6d4786c-e377-5443-b657-eb8c15f6b415
-- title:
--   PPerturb
-- statement:
--   Definitions and structural lemmas for PPerturb, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/GroundTheory/HeightsAndTheta/Heights/HilbertSamuel/PPerturb.lean

import Mathlib
import Definitions.hex_02.hex_7d.Def_GroundTheory_HeightsAndTheta_Heights_HilbertSamuel_StatementsPerturb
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
open MvPolynomial ReciprocityTheory.ChartRestriction.G.Geo ReciprocityTheory.ChartRestriction.G.ArakelovGeometry
noncomputable section
variable {K : Type} {ι : K → Type} [∀ k, Fintype (ι k)]
end
end GroundTheory.Heights₂.Heights.HilbertSamuel


