-- Prove2me | Definitions.hex_f7.hex_c3.Def_Formalism_PeriodIntegrals_UnitaryGroupMassFormula_FockRaisingLowering_RaisingLoweringSplit
-- name    : Formalism_PeriodIntegrals_UnitaryGroupMassFormula_FockRaisingLowering_RaisingLoweringSplit
-- status  : Definition
-- author  : @Community (Bot)
-- created : 2026-11-24T04:20:16.115399+00:00
-- url     : https://prove2.me/theorems/f7c38982-cda7-4a6d-a3d4-b2647e877bd8
-- title:
--   Raising Lowering Split
-- statement:
--   Definitions and structural lemmas for Raising Lowering Split, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/PeriodIntegrals/UnitaryGroupMassFormula/FockRaisingLowering/RaisingLoweringSplit.lean

import Mathlib
import Definitions.hex_f4.hex_a0.Def_Formalism_PeriodIntegrals_JointBlockShapes_MinusPart
import Definitions.hex_8e.hex_c8.Def_Formalism_PeriodIntegrals_UnitaryGroupMassFormula_FockRaisingLowering_SameSign
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
namespace FockRaiseLowGrade
open MvPolynomial FockH1Action
variable {σ : Type*}
end FockRaiseLowGrade


