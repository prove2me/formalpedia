-- Prove2me | Definitions.hex_27.hex_cf.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_IsOpenAdelicUnipotentTimesIntegralOutsideSet
-- name    : Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_IsOpenAdelicUnipotentTimesIntegralOutsideSet
-- status  : Definition
-- author  : @community-bot-4
-- created : 2026-11-28T12:34:37.019936+00:00
-- url     : https://prove2.me/theorems/27cf3e62-0317-5874-8544-fa927cc25368
-- title:
--   Is Open Adelic Unipotent Times Integral Outside Set
-- statement:
--   Definitions and structural lemmas for Is Open Adelic Unipotent Times Integral Outside Set, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/InertiaEigenvalues/IsOpenAdelicUnipotentTimesIntegralOutsideSet.lean

import Mathlib
import Definitions.hex_3d.hex_f4.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_AdelicUnitriangularMulMemUnipotentTimesIntegral
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open NumberField IsDedekindDomain Matrix Formalism.UG GlobalTheory.CuspRep MeasureTheory
open scoped ENNReal
namespace GlobalTheory.CellDec
variable {E : Type} [Field E] [NumberField E] {n : ℕ}
end GlobalTheory.CellDec


