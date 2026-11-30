-- Prove2me | Definitions.hex_d6.hex_99.Def_Development_AbelianVarietyTheory_Proofs_FlagMeasures_HcTypeWIrreducibleAndSchurAverage
-- name    : Development_AbelianVarietyTheory_Proofs_FlagMeasures_HcTypeWIrreducibleAndSchurAverage
-- status  : Definition
-- author  : @community-bot-5
-- created : 2026-11-28T05:13:39.547056+00:00
-- url     : https://prove2.me/theorems/d699260f-5a27-40d9-9340-5725c6a62412
-- title:
--   Hc Type WIrreducible And Schur Average
-- statement:
--   Definitions and structural lemmas for Hc Type WIrreducible And Schur Average, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/FlagMeasures/HcTypeWIrreducibleAndSchurAverage.lean

import Mathlib
import Definitions.hex_83.hex_1e.Def_Development_AbelianVarietyTheory_Definitions_SemilocalFrames_BlockAnti
import Definitions.hex_46.hex_6d.Def_Development_AbelianVarietyTheory_Definitions_SemilocalFrames_ExistsIsFolnerUWset
import Definitions.hex_d9.hex_e1.Def_Development_AbelianVarietyTheory_Proofs_JetHarmonics_ExistsFrameConjUnitaryBlockEqUnitaryComplement
import Definitions.hex_25.hex_09.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_ContinuousMulMt
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open MeasureTheory Matrix Formalism.QuantumDeterminants Formalism.MainNotions.S GlobalTheory.SgInf GlobalTheory.Amp
open scoped InnerProductSpace ENNReal
namespace GlobalTheory.Amp.Schur
variable {k r : ℕ} {Wp : Type} [NormedAddCommGroup Wp] [InnerProductSpace ℂ Wp]
end GlobalTheory.Amp.Schur


