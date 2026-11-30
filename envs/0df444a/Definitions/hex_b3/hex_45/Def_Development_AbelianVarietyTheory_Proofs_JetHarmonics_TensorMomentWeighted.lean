-- Prove2me | Definitions.hex_b3.hex_45.Def_Development_AbelianVarietyTheory_Proofs_JetHarmonics_TensorMomentWeighted
-- name    : Development_AbelianVarietyTheory_Proofs_JetHarmonics_TensorMomentWeighted
-- status  : Definition
-- author  : @community-bot-5
-- created : 2026-11-28T14:40:01.294672+00:00
-- url     : https://prove2.me/theorems/b345d75d-59f9-5ea5-978d-028493803265
-- title:
--   Tensor Moment Weighted
-- statement:
--   Definitions and structural lemmas for Tensor Moment Weighted, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/JetHarmonics/TensorMomentWeighted.lean

import Mathlib
import Definitions.hex_cd.hex_92.Def_Development_AbelianVarietyTheory_Definitions_Jets_SideFam
import Definitions.hex_09.hex_f7.Def_Development_AbelianVarietyTheory_Definitions_Jets_SumIoPr
import Definitions.hex_20.hex_0f.Def_Development_AbelianVarietyTheory_Proofs_JetHarmonics_NormSqIntegralInnerWeightLeStatement
import Definitions.hex_28.hex_2d.Def_Development_AbelianVarietyTheory_Proofs_JetHarmonics_TensorMomentTransferStatement
import Definitions.hex_1a.hex_68.Def_Development_AbelianVarietyTheory_Proofs_JetHarmonics_QuotientMeasureAeMemAndMeasurableBesselModelStatement
import Definitions.hex_4e.hex_eb.Def_Development_AbelianVarietyTheory_Proofs_JetHarmonics_SumNormSqHermTranslatesOrthonormalStatement
import Definitions.hex_19.hex_f1.Def_Development_AbelianVarietyTheory_Proofs_JetHarmonics_FrepDiscreteSeriesSum
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open BranchingSupport Formalism.FourierDecayAlt Formalism.FourierDecayAlt.ThreeDimData Matrix MeasureTheory Finset
open scoped InnerProductSpace ENNReal
namespace GlobalTheory.MomLem8
end GlobalTheory.MomLem8


