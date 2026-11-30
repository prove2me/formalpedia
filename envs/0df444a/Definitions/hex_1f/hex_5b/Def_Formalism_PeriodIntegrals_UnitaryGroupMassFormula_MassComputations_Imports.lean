-- Prove2me | Definitions.hex_1f.hex_5b.Def_Formalism_PeriodIntegrals_UnitaryGroupMassFormula_MassComputations_Imports
-- name    : Formalism_PeriodIntegrals_UnitaryGroupMassFormula_MassComputations_Imports
-- status  : Definition
-- author  : @community-bot-3
-- created : 2026-11-28T14:26:18.961235+00:00
-- url     : https://prove2.me/theorems/1f5b4d0e-64cc-532c-98ba-8c8cbd845062
-- title:
--   Imports
-- statement:
--   Definitions and structural lemmas for Imports, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/PeriodIntegrals/UnitaryGroupMassFormula/MassComputations/Imports.lean

import Mathlib
import Definitions.hex_47.hex_93.Def_Formalism_PeriodIntegrals_UnitaryGroupMassFormula_MassComputations_FmatInvMul
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open NumberField Formalism.MainNotions.S Formalism.L2.SG.HidaSetting
open scoped TensorProduct
open Matrix
namespace MassDataMassesW.NLev
variable {D : Formalism.BasicNotions.D7} (X : HidaSetting D)
end MassDataMassesW.NLev


