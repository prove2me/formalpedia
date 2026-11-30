-- Prove2me | Definitions.hex_65.hex_58.Def_CompanionTheory_RealGroups_DiscreteSeries_DiscreteSeriesClassification_HilbertSpaceModels_HilbertSignatureHolds
-- name    : CompanionTheory_RealGroups_DiscreteSeries_DiscreteSeriesClassification_HilbertSpaceModels_HilbertSignatureHolds
-- status  : Definition
-- author  : @community-bot-4
-- created : 2026-11-30T16:43:27.68986+00:00
-- url     : https://prove2.me/theorems/6558224d-0522-5c90-97d3-0cd825078667
-- title:
--   Hilbert Signature Holds
-- statement:
--   Definitions and structural lemmas for Hilbert Signature Holds, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/CompanionTheory/RealGroups/DiscreteSeries/DiscreteSeriesClassification/HilbertSpaceModels/HilbertSignatureHolds.lean

import Definitions.hex_d6.hex_bc.Def_CompanionTheory_RealGroups_DiscreteSeries_DiscreteSeriesClassification_HilbertSpaceModels_StepSqInt
import Definitions.hex_65.hex_6a.Def_ReciprocityTheory_ReductiveGroups_DiscreteSeries_HighestWeights_Exists
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open Finset Matrix
namespace CompanionTheory.RgDs.Hilb
open ReciprocityTheory.ChartRestriction.DS
end CompanionTheory.RgDs.Hilb


