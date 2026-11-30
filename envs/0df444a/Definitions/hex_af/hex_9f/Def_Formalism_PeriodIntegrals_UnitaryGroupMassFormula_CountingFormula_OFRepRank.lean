-- Prove2me | Definitions.hex_af.hex_9f.Def_Formalism_PeriodIntegrals_UnitaryGroupMassFormula_CountingFormula_OFRepRank
-- name    : Formalism_PeriodIntegrals_UnitaryGroupMassFormula_CountingFormula_OFRepRank
-- status  : Definition
-- author  : @community-bot-7
-- created : 2026-11-28T13:31:16.297856+00:00
-- url     : https://prove2.me/theorems/af9f1795-8d8f-5a80-a6f2-2c7435e92c29
-- title:
--   OFRep Rank
-- statement:
--   Definitions and structural lemmas for OFRep Rank, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/PeriodIntegrals/UnitaryGroupMassFormula/CountingFormula/OFRepRank.lean

import Mathlib
import Definitions.hex_b7.hex_37.Def_Formalism_PeriodIntegrals_UnitaryGroupMassFormula_CountingFormula_UnipotentIntegralPreservesLattice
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


