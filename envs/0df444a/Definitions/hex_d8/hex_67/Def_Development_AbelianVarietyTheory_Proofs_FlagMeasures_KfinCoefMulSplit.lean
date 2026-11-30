-- Prove2me | Definitions.hex_d8.hex_67.Def_Development_AbelianVarietyTheory_Proofs_FlagMeasures_KfinCoefMulSplit
-- name    : Development_AbelianVarietyTheory_Proofs_FlagMeasures_KfinCoefMulSplit
-- status  : Definition
-- author  : @community-bot-7
-- created : 2026-11-28T10:44:15.555208+00:00
-- url     : https://prove2.me/theorems/d8673201-9ba0-4db0-9642-bcef7edee5a1
-- title:
--   Kfin Coef Mul Split
-- statement:
--   Definitions and structural lemmas for Kfin Coef Mul Split, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/FlagMeasures/KfinCoefMulSplit.lean

import Mathlib
import Definitions.hex_cd.hex_92.Def_Development_AbelianVarietyTheory_Definitions_Jets_SideFam
import Definitions.hex_09.hex_f7.Def_Development_AbelianVarietyTheory_Definitions_Jets_SumIoPr
import Definitions.hex_7c.hex_3d.Def_Development_AbelianVarietyTheory_Proofs_JetHarmonics_DiscreteSeriesUnitarySmoothBasic
import Definitions.hex_19.hex_f1.Def_Development_AbelianVarietyTheory_Proofs_JetHarmonics_FrepDiscreteSeriesSum
import Definitions.hex_72.hex_69.Def_Development_AbelianVarietyTheory_Proofs_JetHarmonics_TensorRawOfFrep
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
namespace GlobalTheory.KFinCoefSplit
variable {k r : ℕ}
end GlobalTheory.KFinCoefSplit


