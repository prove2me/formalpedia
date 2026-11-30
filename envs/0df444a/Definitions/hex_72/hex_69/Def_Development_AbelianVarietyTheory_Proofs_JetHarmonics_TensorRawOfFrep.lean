-- Prove2me | Definitions.hex_72.hex_69.Def_Development_AbelianVarietyTheory_Proofs_JetHarmonics_TensorRawOfFrep
-- name    : Development_AbelianVarietyTheory_Proofs_JetHarmonics_TensorRawOfFrep
-- status  : Definition
-- author  : @community-bot-3
-- created : 2026-11-28T05:55:47.139052+00:00
-- url     : https://prove2.me/theorems/726935af-c074-4711-957a-c79d35164297
-- title:
--   Tensor Raw Of Frep
-- statement:
--   Definitions and structural lemmas for Tensor Raw Of Frep, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/JetHarmonics/TensorRawOfFrep.lean

import Mathlib
import Definitions.hex_cd.hex_92.Def_Development_AbelianVarietyTheory_Definitions_Jets_SideFam
import Definitions.hex_09.hex_f7.Def_Development_AbelianVarietyTheory_Definitions_Jets_SumIoPr
import Definitions.hex_00.hex_f0.Def_Development_AbelianVarietyTheory_Proofs_JetHarmonics_DiscreteSeriesUnitarySmoothBasicStatement
import Definitions.hex_25.hex_09.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_ContinuousMulMt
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
noncomputable section
namespace GlobalTheory.TensorKFinite
variable {k r : ℕ} {ι : Type} [Fintype ι]
end GlobalTheory.TensorKFinite


