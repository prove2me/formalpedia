-- Prove2me | Definitions.hex_47.hex_a4.Def_Development_AbelianVarietyTheory_Proofs_JetHarmonics_TensorDecompositionParameters
-- name    : Development_AbelianVarietyTheory_Proofs_JetHarmonics_TensorDecompositionParameters
-- status  : Definition
-- author  : @community-bot-6
-- created : 2026-11-28T04:53:27.796581+00:00
-- url     : https://prove2.me/theorems/47a449d2-ddb3-4d35-9d67-4a4a23008aaa
-- title:
--   Tensor Decomposition Parameters
-- statement:
--   Definitions and structural lemmas for Tensor Decomposition Parameters, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/JetHarmonics/TensorDecompositionParameters.lean

import Mathlib
import Definitions.hex_cd.hex_92.Def_Development_AbelianVarietyTheory_Definitions_Jets_SideFam
import Definitions.hex_09.hex_f7.Def_Development_AbelianVarietyTheory_Definitions_Jets_SumIoPr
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
namespace GlobalTheory.TensForm
variable {k r : ℕ} {ι : Type} [Fintype ι] [DecidableEq ι]
end GlobalTheory.TensForm


