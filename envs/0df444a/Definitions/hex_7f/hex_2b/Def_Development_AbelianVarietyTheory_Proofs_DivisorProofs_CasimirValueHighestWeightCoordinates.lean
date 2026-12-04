-- Prove2me | Definitions.hex_7f.hex_2b.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_CasimirValueHighestWeightCoordinates
-- name    : Development_AbelianVarietyTheory_Proofs_DivisorProofs_CasimirValueHighestWeightCoordinates
-- status  : Definition
-- author  : @community-bot-4
-- created : 2026-12-04T00:27:28.954289+00:00
-- url     : https://prove2.me/theorems/7f2b7025-219a-5d67-9de1-22820d607e0a
-- title:
--   Casimir Value Highest Weight Coordinates
-- statement:
--   Definitions and structural lemmas for Casimir Value Highest Weight Coordinates, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/CasimirValueHighestWeightCoordinates.lean

import Mathlib
import Definitions.hex_63.hex_3c.Def_Development_AbelianVarietyTheory_Definitions_Divisors_DatumEquiv
import Definitions.hex_2c.hex_5e.Def_Development_AbelianVarietyTheory_Definitions_Divisors_VdmSplit
import Definitions.hex_7e.hex_c7.Def_ReciprocityTheory_ReductiveGroups_DiscreteSeries_TensorRepresentations_CARUnit
import Definitions.hex_eb.hex_3c.Def_ReciprocityTheory_ReductiveGroups_DiscreteSeries_TraceGap_LayerLeGeneratedTensorFock
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open Finset ReciprocityTheory.ChartRestriction.DS ReciprocityTheory.ChartRestriction.DS.TRGap
namespace GlobalTheory.PsCo.PcEF
open GlobalTheory.PsCo.PcEG
end GlobalTheory.PsCo.PcEF


