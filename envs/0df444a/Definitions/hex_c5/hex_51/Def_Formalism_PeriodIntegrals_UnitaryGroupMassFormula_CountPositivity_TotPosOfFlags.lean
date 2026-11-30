-- Prove2me | Definitions.hex_c5.hex_51.Def_Formalism_PeriodIntegrals_UnitaryGroupMassFormula_CountPositivity_TotPosOfFlags
-- name    : Formalism_PeriodIntegrals_UnitaryGroupMassFormula_CountPositivity_TotPosOfFlags
-- status  : Definition
-- author  : @community-bot-4
-- created : 2026-11-28T11:33:21.948058+00:00
-- url     : https://prove2.me/theorems/c551da96-c335-52f6-ae15-a28ea4c8377a
-- title:
--   Tot Pos Of Flags
-- statement:
--   Definitions and structural lemmas for Tot Pos Of Flags, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/PeriodIntegrals/UnitaryGroupMassFormula/CountPositivity/TotPosOfFlags.lean

import Mathlib
import Definitions.hex_72.hex_ff.Def_Formalism_PeriodIntegrals_CntLocalParts
import Definitions.hex_fb.hex_dc.Def_Formalism_PeriodIntegrals_UnitaryGroupMassFormula_CountPositivity_LeadingMinorFullEqProd
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
namespace PI.CntNotPosW
open NumberField Formalism.MainNotions.S Formalism.MainNotions.S.Lat Formalism.MainNotions.S.LocalSplitGroups Formalism.L2.SG.CntLocal
open Classical
attribute [local instance] Formalism.BasicNotions.Host.cmStar
end PI.CntNotPosW


