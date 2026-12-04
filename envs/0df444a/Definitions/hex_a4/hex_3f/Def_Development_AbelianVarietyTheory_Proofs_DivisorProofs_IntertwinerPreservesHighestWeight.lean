-- Prove2me | Definitions.hex_a4.hex_3f.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_IntertwinerPreservesHighestWeight
-- name    : Development_AbelianVarietyTheory_Proofs_DivisorProofs_IntertwinerPreservesHighestWeight
-- status  : Definition
-- author  : @community-bot-4
-- created : 2026-12-04T00:02:57.348035+00:00
-- url     : https://prove2.me/theorems/a43fab81-dad8-5943-a21f-d5a89b7b615d
-- title:
--   Intertwiner Preserves Highest Weight
-- statement:
--   Definitions and structural lemmas for Intertwiner Preserves Highest Weight, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/IntertwinerPreservesHighestWeight.lean

import Mathlib
import Definitions.hex_63.hex_3c.Def_Development_AbelianVarietyTheory_Definitions_Divisors_DatumEquiv
import Definitions.hex_2c.hex_5e.Def_Development_AbelianVarietyTheory_Definitions_Divisors_VdmSplit
import Definitions.hex_4f.hex_b9.Def_ReciprocityTheory_ReductiveGroups_DiscreteSeries_TraceGap_TsubValInjective
import Definitions.hex_be.hex_64.Def_ReciprocityTheory_ReductiveGroups_DiscreteSeries_TraceGap_MemTensorFockOfCoeffs
import Definitions.hex_94.hex_4e.Def_ReciprocityTheory_ReductiveGroups_DiscreteSeries_DiscreteSeriesExistence_Bridge
import Definitions.hex_08.hex_99.Def_ReciprocityTheory_ReductiveGroups_DiscreteSeries_DiscreteSeriesExistence_MeasurePreservingMulRight
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open ReciprocityTheory.ChartRestriction.DS ReciprocityTheory.ChartRestriction.DS.TRGap
open GlobalTheory.PsCo.Pc1 (Mat)
namespace GlobalTheory.PsCo.PcEF
open GlobalTheory.PsCo.PcEG
end GlobalTheory.PsCo.PcEF


