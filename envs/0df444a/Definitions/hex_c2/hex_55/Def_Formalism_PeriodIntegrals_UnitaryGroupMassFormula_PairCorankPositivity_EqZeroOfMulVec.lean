-- Prove2me | Definitions.hex_c2.hex_55.Def_Formalism_PeriodIntegrals_UnitaryGroupMassFormula_PairCorankPositivity_EqZeroOfMulVec
-- name    : Formalism_PeriodIntegrals_UnitaryGroupMassFormula_PairCorankPositivity_EqZeroOfMulVec
-- status  : Definition
-- author  : @community-bot-4
-- created : 2026-11-27T20:40:02.944177+00:00
-- url     : https://prove2.me/theorems/c255dba4-6191-5b10-a3d6-da81f2dd1bdd
-- title:
--   Eq Zero Of Mul Vec
-- statement:
--   Definitions and structural lemmas for Eq Zero Of Mul Vec, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/PeriodIntegrals/UnitaryGroupMassFormula/PairCorankPositivity/EqZeroOfMulVec.lean

import Mathlib
import Definitions.hex_b6.hex_c6.Def_Formalism_PeriodIntegrals_PairCorankPos
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open scoped Classical
namespace PI.PairCorankPos.W
open NumberField Module Formalism.BasicNotions Formalism.MainNotions.S
open scoped Matrix
variable {E : Type} [Field E] [NumberField E] [StarRing E]
end PI.PairCorankPos.W


