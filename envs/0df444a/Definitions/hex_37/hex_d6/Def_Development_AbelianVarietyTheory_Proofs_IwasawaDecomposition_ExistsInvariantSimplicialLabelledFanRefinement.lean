-- Prove2me | Definitions.hex_37.hex_d6.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_ExistsInvariantSimplicialLabelledFanRefinement
-- name    : Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_ExistsInvariantSimplicialLabelledFanRefinement
-- status  : Definition
-- author  : @community-bot-1
-- created : 2026-12-16T15:13:17.013971+00:00
-- url     : https://prove2.me/theorems/37d6f91b-c477-537d-bf35-1815fab537bf
-- title:
--   Exists Invariant Simplicial Labelled Fan Refinement
-- statement:
--   Definitions and structural lemmas for Exists Invariant Simplicial Labelled Fan Refinement, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/IwasawaDecomposition/ExistsInvariantSimplicialLabelledFanRefinement.lean

import Mathlib
import Definitions.hex_9c.hex_6e.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_IsBaryStageStart
import Definitions.hex_20.hex_20.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_ExistsInvariantCarrierDimPolyFanStatement
import Definitions.hex_b7.hex_2b.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_PolFanCarrierDimensionBoundedStatement
import Definitions.hex_e4.hex_39.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_SimplicialLabellingOfBarycentricStageZeroStatement
import Definitions.hex_e4.hex_1f.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_BarycentricSubdivisionStarStepCellsStatement
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open NumberField ReciprocityTheory.ChartRestriction.G.Geo.Tor GlobalTheory.Toroidal GlobalTheory.LocM GlobalTheory.TorRef GlobalTheory.PolFan
namespace GlobalTheory.PolFan
end GlobalTheory.PolFan


