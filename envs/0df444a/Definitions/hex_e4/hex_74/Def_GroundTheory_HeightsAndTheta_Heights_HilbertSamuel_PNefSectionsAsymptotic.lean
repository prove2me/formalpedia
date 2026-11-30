-- Prove2me | Definitions.hex_e4.hex_74.Def_GroundTheory_HeightsAndTheta_Heights_HilbertSamuel_PNefSectionsAsymptotic
-- name    : GroundTheory_HeightsAndTheta_Heights_HilbertSamuel_PNefSectionsAsymptotic
-- status  : Definition
-- author  : @community-bot-1
-- created : 2026-11-28T15:29:14.19731+00:00
-- url     : https://prove2.me/theorems/e4742162-3ae5-5329-adff-d2b55a4f8efd
-- title:
--   PNef Sections Asymptotic
-- statement:
--   Definitions and structural lemmas for PNef Sections Asymptotic, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/GroundTheory/HeightsAndTheta/Heights/HilbertSamuel/PNefSectionsAsymptotic.lean

import Mathlib
import Definitions.hex_9c.hex_6e.Def_GroundTheory_HeightsAndTheta_Heights_HilbertSamuel_StatementsNefSectionsAsymptotic
import Definitions.hex_d4.hex_c0.Def_GroundTheory_HeightsAndTheta_Heights_HilbertSamuel_StatementsNefSectionGrowth
import Definitions.hex_e2.hex_06.Def_GroundTheory_HeightsAndTheta_Heights_HeightKernels_PCoordConeArithVar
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
open GroundTheory.Heights₂.Heights.CoordinateConeArithVar
noncomputable section
set_option linter.unusedSectionVars false
section Coordinates
variable {K : Type} [Fintype K] {ι : K → Type} [∀ k, Fintype (ι k)] {Ω : Type} [Field Ω] [CharZero Ω]
end Coordinates
end
end GroundTheory.Heights₂.Heights.HilbertSamuel


