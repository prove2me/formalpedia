-- Prove2me | Definitions.hex_20.hex_62.Def_Formalism_PeriodIntegrals_UnitaryGroupMassFormula_CountingFormula_OFRepTop
-- name    : Formalism_PeriodIntegrals_UnitaryGroupMassFormula_CountingFormula_OFRepTop
-- status  : Definition
-- author  : @community-bot-4
-- created : 2026-11-28T15:31:29.465755+00:00
-- url     : https://prove2.me/theorems/2062fecf-aac5-539f-9620-61539d7c4ed9
-- title:
--   OFRep Top
-- statement:
--   Definitions and structural lemmas for OFRep Top, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/PeriodIntegrals/UnitaryGroupMassFormula/CountingFormula/OFRepTop.lean

import Mathlib
import Definitions.hex_ca.hex_f5.Def_Formalism_PeriodIntegrals_UnitaryGroupMassFormula_CountingFormula_OFRepGood
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
namespace PI.UnitaryGroupMassFormula.CntFormula
open NumberField Formalism.MainNotions.S Formalism.MainNotions.S.Lat Formalism.MainNotions.S.LocalSplitGroups Formalism.L2.SG.CntLocal
open Classical
attribute [local instance] Formalism.BasicNotions.Host.cmStar
end PI.UnitaryGroupMassFormula.CntFormula


