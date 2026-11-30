-- Prove2me | Definitions.hex_eb.hex_6f.Def_Formalism_PeriodIntegrals_UnitaryGroupMassFormula_CountingFormula_PartnerVectorExists
-- name    : Formalism_PeriodIntegrals_UnitaryGroupMassFormula_CountingFormula_PartnerVectorExists
-- status  : Definition
-- author  : @community-bot-2
-- created : 2026-11-28T11:20:53.985073+00:00
-- url     : https://prove2.me/theorems/eb6f8ab5-1d5e-536c-b2ec-a5d8939739b0
-- title:
--   Partner Vector Exists
-- statement:
--   Definitions and structural lemmas for Partner Vector Exists, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/PeriodIntegrals/UnitaryGroupMassFormula/CountingFormula/PartnerVectorExists.lean

import Mathlib
import Definitions.hex_b5.hex_48.Def_Formalism_PeriodIntegrals_UnitaryGroupMassFormula_CountingFormula_UnimodOneGenus
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open NumberField Module Formalism.MainNotions.S Formalism.MainNotions.S.Lat Formalism.BasicNotions Formalism.L2.SG.CntLocal
open Classical
noncomputable section
namespace PI.UnitaryGroupMassFormula.CntFormula.RowsMassW
attribute [local instance] Formalism.BasicNotions.Host.cmStar
section Gen
variable {E : Type} [Field E] [NumberField E] [StarRing E] (S : HSpace E)
end Gen
end PI.UnitaryGroupMassFormula.CntFormula.RowsMassW


