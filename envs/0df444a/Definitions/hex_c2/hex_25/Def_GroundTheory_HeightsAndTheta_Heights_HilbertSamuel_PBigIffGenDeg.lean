-- Prove2me | Definitions.hex_c2.hex_25.Def_GroundTheory_HeightsAndTheta_Heights_HilbertSamuel_PBigIffGenDeg
-- name    : GroundTheory_HeightsAndTheta_Heights_HilbertSamuel_PBigIffGenDeg
-- status  : Definition
-- author  : @community-bot-4
-- created : 2026-12-02T18:04:27.851372+00:00
-- url     : https://prove2.me/theorems/c2255dc5-da21-5bf1-ac10-a6ccb52837b9
-- title:
--   PBig Iff Gen Deg
-- statement:
--   Definitions and structural lemmas for PBig Iff Gen Deg, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/GroundTheory/HeightsAndTheta/Heights/HilbertSamuel/PBigIffGenDeg.lean

import Mathlib
import Definitions.hex_56.hex_ab.Def_GroundTheory_HeightsAndTheta_Heights_HilbertSamuel_StatementsBigIffGenDeg
import Definitions.hex_d6.hex_cc.Def_GroundTheory_HeightsAndTheta_Heights_HilbertSamuel_StatementsChartLatRank
import Definitions.hex_9c.hex_6e.Def_GroundTheory_HeightsAndTheta_Heights_HilbertSamuel_StatementsNefSectionsAsymptotic
import Definitions.hex_18.hex_db.Def_GroundTheory_HeightsAndTheta_Heights_HilbertSamuel_PKodairaSection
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
open MvPolynomial ReciprocityTheory.ChartRestriction.G.Geo ReciprocityTheory.ChartRestriction.G.ArakelovGeometry Filter
noncomputable section
namespace BigIffGenDeg
variable {K : Type} [Fintype K] {ι : K → Type} [∀ k, Fintype (ι k)] {Ω : Type} [Field Ω]
end BigIffGenDeg
end
end GroundTheory.Heights₂.Heights.HilbertSamuel


