-- Prove2me | Definitions.hex_2d.hex_8f.Def_Development_AutomorphicArithmetic_Foundations_BaseChangeIdentities_SplitComp
-- name    : Development_AutomorphicArithmetic_Foundations_BaseChangeIdentities_SplitComp
-- status  : Definition
-- author  : @community-bot-2
-- created : 2026-12-06T01:03:09.279155+00:00
-- url     : https://prove2.me/theorems/2d8f5376-0bee-5918-913a-991ec294d504
-- title:
--   Split Comp
-- statement:
--   Definitions and structural lemmas for Split Comp, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicArithmetic/Foundations/BaseChangeIdentities/SplitComp.lean

import Definitions.hex_1d.hex_ff.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_BaseChangeSpehOfDiscreteSeries
import Theorems.hex_eb.hex_10.Thm_GlobalTheory_LocalData_isLocalField

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open NumberField IsDedekindDomain GlobalTheory.CuspRep GlobalTheory.PRep GlobalTheory.UnitaryBC
attribute [local instance] GlobalTheory.LocalData.complRel GlobalTheory.LocalData.isLocalField
namespace UpperTheory.BaseChangeIdentities
end UpperTheory.BaseChangeIdentities
end


