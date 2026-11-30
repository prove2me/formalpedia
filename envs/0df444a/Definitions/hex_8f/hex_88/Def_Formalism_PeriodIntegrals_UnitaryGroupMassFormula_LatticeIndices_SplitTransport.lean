-- Prove2me | Definitions.hex_8f.hex_88.Def_Formalism_PeriodIntegrals_UnitaryGroupMassFormula_LatticeIndices_SplitTransport
-- name    : Formalism_PeriodIntegrals_UnitaryGroupMassFormula_LatticeIndices_SplitTransport
-- status  : Definition
-- author  : @community-bot-6
-- created : 2026-11-28T12:21:21.964476+00:00
-- url     : https://prove2.me/theorems/8f884f0d-b679-4d72-af35-2ab2c3acbda0
-- title:
--   Split Transport
-- statement:
--   Definitions and structural lemmas for Split Transport, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/PeriodIntegrals/UnitaryGroupMassFormula/LatticeIndices/SplitTransport.lean

import Mathlib
import Definitions.hex_a3.hex_82.Def_Formalism_PeriodIntegrals_UnitaryGroupMassFormula_LatticeIndices_LocDegOneBelow
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
namespace MassDataIdxRes
open NumberField IsDedekindDomain Ideal
end MassDataIdxRes
namespace MassDataIdxSteps
open NumberField Formalism.L2.SG.TypedSets Formalism.L2.SG.HidaSetting
end MassDataIdxSteps


