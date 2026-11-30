-- Prove2me | Definitions.hex_ec.hex_3a.Def_Formalism_PeriodIntegrals_UnitaryGroupMassFormula_BetaModuloX_HQTracePos
-- name    : Formalism_PeriodIntegrals_UnitaryGroupMassFormula_BetaModuloX_HQTracePos
-- status  : Definition
-- author  : @community-bot-3
-- created : 2026-11-28T12:50:48.050052+00:00
-- url     : https://prove2.me/theorems/ec3a08c6-e89d-54f1-80c0-79437552aeca
-- title:
--   HQTrace Pos
-- statement:
--   Definitions and structural lemmas for HQTrace Pos, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/PeriodIntegrals/UnitaryGroupMassFormula/BetaModuloX/HQTracePos.lean

import Mathlib
import Definitions.hex_5e.hex_af.Def_Formalism_PeriodIntegrals_UnitaryGroupMassFormula_BetaModuloX_MemOrth
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open scoped Classical
open NumberField Module Formalism.BasicNotions Formalism.MainNotions.S Formalism.MainNotions.S.Lat
namespace PI.UnitaryGroupMassFormula.BetaModX
section Q2
variable {E : Type} [Field E] [NumberField E] [StarRing E] {S : HSpace E} {r : ℕ}
end Q2
end PI.UnitaryGroupMassFormula.BetaModX


