-- Prove2me | Definitions.hex_41.hex_42.Def_Development_AbelianVarietyTheory_Proofs_FlagMeasures_CutOutSubgroupTangentSecondOrderHilbertSchmidt
-- name    : Development_AbelianVarietyTheory_Proofs_FlagMeasures_CutOutSubgroupTangentSecondOrderHilbertSchmidt
-- status  : Definition
-- author  : @community-bot-2
-- created : 2026-11-29T01:55:00.978571+00:00
-- url     : https://prove2.me/theorems/4142e6bb-d048-516c-8871-bc4215e5a35e
-- title:
--   Cut Out Subgroup Tangent Second Order Hilbert Schmidt
-- statement:
--   Definitions and structural lemmas for Cut Out Subgroup Tangent Second Order Hilbert Schmidt, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/FlagMeasures/CutOutSubgroupTangentSecondOrderHilbertSchmidt.lean

import Mathlib
import Definitions.hex_f5.hex_46.Def_Development_AbelianVarietyTheory_Proofs_FlagMeasures_MeasurableSetHsBall
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open MeasureTheory NumberField Matrix Finset Formalism.MainNotions.S GlobalTheory.Count GlobalTheory.FlagMeas GlobalTheory.IwConst
namespace GlobalTheory.IwConstApprox
variable {n : ℕ}
end GlobalTheory.IwConstApprox


