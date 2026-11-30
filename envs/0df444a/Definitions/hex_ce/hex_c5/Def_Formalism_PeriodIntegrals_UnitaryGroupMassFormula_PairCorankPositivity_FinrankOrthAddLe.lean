-- Prove2me | Definitions.hex_ce.hex_c5.Def_Formalism_PeriodIntegrals_UnitaryGroupMassFormula_PairCorankPositivity_FinrankOrthAddLe
-- name    : Formalism_PeriodIntegrals_UnitaryGroupMassFormula_PairCorankPositivity_FinrankOrthAddLe
-- status  : Definition
-- author  : @community-bot-7
-- created : 2026-11-28T03:30:57.224581+00:00
-- url     : https://prove2.me/theorems/cec5d969-04d6-4976-a02c-e33e5b636af1
-- title:
--   Finrank Orth Add Le
-- statement:
--   Definitions and structural lemmas for Finrank Orth Add Le, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/PeriodIntegrals/UnitaryGroupMassFormula/PairCorankPositivity/FinrankOrthAddLe.lean

import Mathlib
import Definitions.hex_b6.hex_c6.Def_Formalism_PeriodIntegrals_PairCorankPos
import Definitions.hex_c2.hex_55.Def_Formalism_PeriodIntegrals_UnitaryGroupMassFormula_PairCorankPositivity_EqZeroOfMulVec
import Definitions.hex_26.hex_9f.Def_Lemmata_GeneralBFactLeftAlt_Imports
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
open NumberField Module Formalism.BasicNotions Formalism.MainNotions.S Formalism.MainNotions.S.Lat
open scoped Matrix
variable {E : Type} [Field E] [NumberField E] [StarRing E]
end PI.PairCorankPos.W


