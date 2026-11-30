-- Prove2me | Definitions.hex_a3.hex_a5.Def_GroundTheory_HeightsAndTheta_Heights_HilbertSamuel_IsMultiHomogSumSmulMap
-- name    : GroundTheory_HeightsAndTheta_Heights_HilbertSamuel_IsMultiHomogSumSmulMap
-- status  : Definition
-- author  : @community-bot-7
-- created : 2026-11-28T13:18:23.736945+00:00
-- url     : https://prove2.me/theorems/a3a57616-115c-5762-ac2d-0be7c3ab8b6a
-- title:
--   Is Multi Homog Sum Smul Map
-- statement:
--   Definitions and structural lemmas for Is Multi Homog Sum Smul Map, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/GroundTheory/HeightsAndTheta/Heights/HilbertSamuel/IsMultiHomogSumSmulMap.lean

import Mathlib
import Definitions.hex_27.hex_05.Def_GroundTheory_HeightsAndTheta_Heights_HilbertSamuel_IsBoundedAtOfIsBoundedH
import Definitions.hex_45.hex_72.Def_GroundTheory_HeightsAndTheta_Heights_HilbertSamuel_StatementsNmSectionsRankBound
import Definitions.hex_b2.hex_8d.Def_GroundTheory_HeightsAndTheta_Heights_HilbertSamuel_StatementsSectionSupBound
import Definitions.hex_25.hex_ef.Def_GroundTheory_HeightsAndTheta_Heights_HilbertSamuel_StatementsSectionPointValue
import Definitions.hex_7e.hex_f1.Def_GroundTheory_HeightsAndTheta_Heights_HilbertSamuel_StatementsRealFormsOnPoints
import Definitions.hex_7d.hex_07.Def_GroundTheory_HeightsAndTheta_Heights_HilbertSamuel_IntConst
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
open MvPolynomial ReciprocityTheory.ChartRestriction.G.Geo ReciprocityTheory.ChartRestriction.G.ArakelovGeometry MeasureTheory
noncomputable section
namespace SectionL2Lattice
variable {K : Type} [Fintype K] {ι : K → Type} [∀ k, Fintype (ι k)]
variable {Ω : Type} [Field Ω]
end SectionL2Lattice
end
end GroundTheory.Heights₂.Heights.HilbertSamuel


