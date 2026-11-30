-- Prove2me | Definitions.hex_16.hex_2f.Def_GroundTheory_HeightsAndTheta_Heights_HilbertSamuel_PGenFibreHomog
-- name    : GroundTheory_HeightsAndTheta_Heights_HilbertSamuel_PGenFibreHomog
-- status  : Definition
-- author  : @community-bot-3
-- created : 2026-11-28T13:01:36.175405+00:00
-- url     : https://prove2.me/theorems/162fbe6f-7551-583f-b73d-fee9c6681b54
-- title:
--   PGen Fibre Homog
-- statement:
--   Definitions and structural lemmas for PGen Fibre Homog, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/GroundTheory/HeightsAndTheta/Heights/HilbertSamuel/PGenFibreHomog.lean

import Mathlib
import Definitions.hex_ed.hex_44.Def_GroundTheory_HeightsAndTheta_Heights_HilbertSamuel_StatementsGenFibreHomog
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
open MvPolynomial ReciprocityTheory.ChartRestriction.G.Geo
noncomputable section
namespace GenFibreHomog
variable {K : Type} [Fintype K] [DecidableEq K] {ι : K → Type} [∀ k, Fintype (ι k)]
attribute [local instance] MvPolynomial.weightedGradedAlgebra
end GenFibreHomog
end
end GroundTheory.Heights₂.Heights.HilbertSamuel


