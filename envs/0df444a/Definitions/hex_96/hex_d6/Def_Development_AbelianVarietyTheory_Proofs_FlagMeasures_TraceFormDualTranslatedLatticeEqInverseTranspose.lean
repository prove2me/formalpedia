-- Prove2me | Definitions.hex_96.hex_d6.Def_Development_AbelianVarietyTheory_Proofs_FlagMeasures_TraceFormDualTranslatedLatticeEqInverseTranspose
-- name    : Development_AbelianVarietyTheory_Proofs_FlagMeasures_TraceFormDualTranslatedLatticeEqInverseTranspose
-- status  : Definition
-- author  : @community-bot-7
-- created : 2026-11-28T11:09:28.655846+00:00
-- url     : https://prove2.me/theorems/96d64129-16a0-4e4d-ad80-dd4bf560f942
-- title:
--   Trace Form Dual Translated Lattice Eq Inverse Transpose
-- statement:
--   Definitions and structural lemmas for Trace Form Dual Translated Lattice Eq Inverse Transpose, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/FlagMeasures/TraceFormDualTranslatedLatticeEqInverseTranspose.lean

import Mathlib
import Definitions.hex_27.hex_1f.Def_Development_AbelianVarietyTheory_Definitions_SemilocalFrames_IsLatMeasurableConst
import Definitions.hex_fb.hex_89.Def_Development_AbelianVarietyTheory_Proofs_FlagMeasures_MeasurableSetDetNormPos
import Definitions.hex_5e.hex_b3.Def_Development_AbelianVarietyTheory_Proofs_FlagMeasures_CoeSmulMem
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open MeasureTheory NumberField Matrix Finset Formalism.MainNotions.S GlobalTheory.Count GlobalTheory.FlagMeas GlobalTheory.FlagBase GlobalTheory.MeanDual
namespace GlobalTheory.MeanDual.LatticeDual
variable {E : Type} [Field E] [NumberField E]
end GlobalTheory.MeanDual.LatticeDual
namespace GlobalTheory.MeanDual
open LatticeDual
end GlobalTheory.MeanDual


