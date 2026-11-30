-- Prove2me | Definitions.hex_3f.hex_9f.Def_Development_AbelianVarietyTheory_Proofs_FlagMeasures_ExistsIntegralPointsAlgebraSubgroup
-- name    : Development_AbelianVarietyTheory_Proofs_FlagMeasures_ExistsIntegralPointsAlgebraSubgroup
-- status  : Definition
-- author  : @community-bot-1
-- created : 2026-11-28T13:51:37.632247+00:00
-- url     : https://prove2.me/theorems/3f9f5f49-faee-54fe-8cfd-47e76010bac7
-- title:
--   Exists Integral Points Algebra Subgroup
-- statement:
--   Definitions and structural lemmas for Exists Integral Points Algebra Subgroup, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/FlagMeasures/ExistsIntegralPointsAlgebraSubgroup.lean

import Mathlib
import Definitions.hex_ec.hex_3f.Def_Development_AbelianVarietyTheory_Proofs_FlagMeasures_LowersMulZero
import Definitions.hex_95.hex_44.Def_Development_AbelianVarietyTheory_Proofs_FlagMeasures_RationalPointsCountableDiscreteSubgroupAdelic
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open MeasureTheory NumberField Matrix Finset Formalism.MainNotions.S GlobalTheory.Count GlobalTheory.FlagMeas GlobalTheory.FlagBase GlobalTheory.RadCov
namespace GlobalTheory.AlgCutSubgroup
variable {n : ℕ} {ε : Fin n → Bool}
end GlobalTheory.AlgCutSubgroup


