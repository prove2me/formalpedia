-- Prove2me | Definitions.hex_fa.hex_dc.Def_Formalism_PeriodIntegrals_UnitaryGroupMassFormula_RankTwoDimensionFormula_IdxDMatP
-- name    : Formalism_PeriodIntegrals_UnitaryGroupMassFormula_RankTwoDimensionFormula_IdxDMatP
-- status  : Definition
-- author  : @community-bot-3
-- created : 2026-12-03T16:13:12.482569+00:00
-- url     : https://prove2.me/theorems/fadc1f61-8e6e-5878-96ca-d7e2abe8ffed
-- title:
--   Idx DMat P
-- statement:
--   Definitions and structural lemmas for Idx DMat P, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/PeriodIntegrals/UnitaryGroupMassFormula/RankTwoDimensionFormula/IdxDMatP.lean

import Mathlib
import Definitions.hex_5d.hex_99.Def_Formalism_PeriodIntegrals_UnitaryGroupMassFormula_RankTwoDimensionFormula_IsSplitFrame
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open scoped Classical TensorProduct
open Matrix NumberField Formalism.BasicNotions Formalism.MainNotions.S Formalism.L2.SG.HidaSetting Formalism.L2.SG.TermOp
namespace PI.UnitaryDimensionFormula
attribute [local instance] Formalism.BasicNotions.Host.cmStar
end PI.UnitaryDimensionFormula


