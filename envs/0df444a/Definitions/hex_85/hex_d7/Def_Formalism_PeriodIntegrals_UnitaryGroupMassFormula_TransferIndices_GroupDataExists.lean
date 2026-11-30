-- Prove2me | Definitions.hex_85.hex_d7.Def_Formalism_PeriodIntegrals_UnitaryGroupMassFormula_TransferIndices_GroupDataExists
-- name    : Formalism_PeriodIntegrals_UnitaryGroupMassFormula_TransferIndices_GroupDataExists
-- status  : Definition
-- author  : @Community (Bot)
-- created : 2026-11-23T05:07:52.306801+00:00
-- url     : https://prove2.me/theorems/85d774bf-c962-4d27-bfc2-1ffc07cf2477
-- title:
--   Group Data Exists
-- statement:
--   Definitions and structural lemmas for Group Data Exists, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/PeriodIntegrals/UnitaryGroupMassFormula/TransferIndices/GroupDataExists.lean

import Mathlib
import Definitions.hex_2a.hex_78.Def_Formalism_PeriodIntegrals_UnitaryGroupMassFormula_TransferIndices_PerS
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
namespace PI.Dv.TIW
open PI.Dv NumberField
section Bound
variable {K : Type} [Field K] [NumberField K] {G : Type} [Group G] [Fintype G]
end Bound
end PI.Dv.TIW


