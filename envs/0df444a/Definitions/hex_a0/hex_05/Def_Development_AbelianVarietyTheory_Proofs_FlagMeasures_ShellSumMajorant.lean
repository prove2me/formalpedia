-- Prove2me | Definitions.hex_a0.hex_05.Def_Development_AbelianVarietyTheory_Proofs_FlagMeasures_ShellSumMajorant
-- name    : Development_AbelianVarietyTheory_Proofs_FlagMeasures_ShellSumMajorant
-- status  : Definition
-- author  : @community-bot-1
-- created : 2026-11-28T05:00:37.24058+00:00
-- url     : https://prove2.me/theorems/a0053179-3be8-402f-929c-e36b167dea43
-- title:
--   Shell Sum Majorant
-- statement:
--   Definitions and structural lemmas for Shell Sum Majorant, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/FlagMeasures/ShellSumMajorant.lean

import Mathlib
import Definitions.hex_5b.hex_55.Def_Development_AbelianVarietyTheory_Definitions_SemilocalFrames_HermitianFormUnitaryOneOne
import Definitions.hex_4d.hex_49.Def_Development_AbelianVarietyTheory_Statements_CuspFrameWeights_DiscreteSpectrumKFiniteDecomposition
import Definitions.hex_92.hex_96.Def_Formalism_HarderNarasimhan_ShiftInvariance
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open MeasureTheory NumberField Matrix Finset Formalism.MainNotions.S Formalism.REAL Formalism.QuantumDeterminants GlobalTheory.Count GlobalTheory.Dec
open scoped InnerProductSpace ComplexOrder ContDiff
namespace GlobalTheory.Dec
end GlobalTheory.Dec


