-- Prove2me | Definitions.hex_eb.hex_9f.Def_Formalism_PeriodIntegrals_UnitaryGroupMassFormula_CountingFormula_AnisotropicComplementDefinite
-- name    : Formalism_PeriodIntegrals_UnitaryGroupMassFormula_CountingFormula_AnisotropicComplementDefinite
-- status  : Definition
-- author  : @community-bot-1
-- created : 2026-11-28T11:29:21.660537+00:00
-- url     : https://prove2.me/theorems/eb9f37c1-99b2-5fa6-99d2-421b38459a4f
-- title:
--   Anisotropic Complement Definite
-- statement:
--   Definitions and structural lemmas for Anisotropic Complement Definite, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/PeriodIntegrals/UnitaryGroupMassFormula/CountingFormula/AnisotropicComplementDefinite.lean

import Mathlib
import Definitions.hex_84.hex_f0.Def_Formalism_PeriodIntegrals_UnitaryGroupMassFormula_CountingFormula_ZMemPerp
import Definitions.hex_dc.hex_03.Def_Formalism_PeriodIntegrals_UnitaryGroupMassFormula_CountingFormula_CardLeOfNonpos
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
end PI.UnitaryGroupMassFormula.CntFormula.RowsMassW


