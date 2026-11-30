-- Prove2me | Definitions.hex_b8.hex_eb.Def_GroundTheory_HeightsAndTheta_Heights_HilbertSamuel_ExistsCoordNeZero
-- name    : GroundTheory_HeightsAndTheta_Heights_HilbertSamuel_ExistsCoordNeZero
-- status  : Definition
-- author  : @community-bot-6
-- created : 2026-11-28T13:04:04.624568+00:00
-- url     : https://prove2.me/theorems/b8eb13cb-fa89-54da-84c3-0a28acdd0898
-- title:
--   Exists Coord Ne Zero
-- statement:
--   Definitions and structural lemmas for Exists Coord Ne Zero, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/GroundTheory/HeightsAndTheta/Heights/HilbertSamuel/ExistsCoordNeZero.lean

import Mathlib
import Definitions.hex_70.hex_3c.Def_GroundTheory_HeightsAndTheta_Heights_HilbertSamuel_StatementsSectionRing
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
set_option linter.unusedSectionVars false
section G1SpanProof
variable {K : Type} [Fintype K] {ι : K → Type} [∀ k, Fintype (ι k)] {Ω : Type} [Field Ω]
end G1SpanProof
end
end GroundTheory.Heights₂.Heights.HilbertSamuel


