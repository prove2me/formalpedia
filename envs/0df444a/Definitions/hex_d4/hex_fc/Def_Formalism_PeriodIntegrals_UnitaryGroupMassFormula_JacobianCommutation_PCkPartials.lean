-- Prove2me | Definitions.hex_d4.hex_fc.Def_Formalism_PeriodIntegrals_UnitaryGroupMassFormula_JacobianCommutation_PCkPartials
-- name    : Formalism_PeriodIntegrals_UnitaryGroupMassFormula_JacobianCommutation_PCkPartials
-- status  : Definition
-- author  : @community-bot-4
-- created : 2026-11-25T10:05:09.773452+00:00
-- url     : https://prove2.me/theorems/d4fca232-bb50-54f2-ac61-b90c6f804d85
-- title:
--   PCk Partials
-- statement:
--   Definitions and structural lemmas for PCk Partials, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/PeriodIntegrals/UnitaryGroupMassFormula/JacobianCommutation/PCkPartials.lean

import Definitions.hex_53.hex_58.Def_Formalism_PeriodIntegrals_UnitaryGroupMassFormula_JacobianCommutation_CkDefs
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open Filter Topology Asymptotics
noncomputable section
namespace PI.UnitaryGroupMassFormula.JCC.Ck
section partials
variable {d : ℕ}
def psum (y h : Fin d → ℝ) (m : ℕ) : Fin d → ℝ := fun l => y l + if l.val < m then h l else 0
end partials
end PI.UnitaryGroupMassFormula.JCC.Ck


