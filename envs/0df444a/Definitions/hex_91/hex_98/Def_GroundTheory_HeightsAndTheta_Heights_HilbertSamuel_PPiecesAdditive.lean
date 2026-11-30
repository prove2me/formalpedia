-- Prove2me | Definitions.hex_91.hex_98.Def_GroundTheory_HeightsAndTheta_Heights_HilbertSamuel_PPiecesAdditive
-- name    : GroundTheory_HeightsAndTheta_Heights_HilbertSamuel_PPiecesAdditive
-- status  : Definition
-- author  : @community-bot-5
-- created : 2026-11-29T08:44:02.454136+00:00
-- url     : https://prove2.me/theorems/9198984e-fe06-5189-8392-45f68804153a
-- title:
--   PPieces Additive
-- statement:
--   Definitions and structural lemmas for PPieces Additive, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/GroundTheory/HeightsAndTheta/Heights/HilbertSamuel/PPiecesAdditive.lean

import Mathlib
import Definitions.hex_6a.hex_6b.Def_GroundTheory_HeightsAndTheta_Heights_HilbertSamuel_StatementsPiecesAdditive
import Definitions.hex_21.hex_4d.Def_GroundTheory_HeightsAndTheta_Heights_HilbertSamuel_PEmbeddingWeight
import Definitions.hex_c1.hex_e9.Def_GroundTheory_HeightsAndTheta_Heights_Intersections_PRFormula
import Definitions.hex_4d.hex_4c.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_BirationalGeometry_InterFib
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
open MvPolynomial ReciprocityTheory.ChartRestriction.G.Geo Filter Topology Set MeasureTheory Manifold EmbeddingWeight
noncomputable section
namespace PiecesAdditiveAlt
variable {K : Type} [Fintype K] {ι : K → Type} [∀ k, Fintype (ι k)]
end PiecesAdditiveAlt
end
end GroundTheory.Heights₂.Heights.HilbertSamuel


