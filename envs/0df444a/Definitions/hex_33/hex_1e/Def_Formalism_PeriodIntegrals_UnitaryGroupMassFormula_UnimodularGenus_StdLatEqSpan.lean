-- Prove2me | Definitions.hex_33.hex_1e.Def_Formalism_PeriodIntegrals_UnitaryGroupMassFormula_UnimodularGenus_StdLatEqSpan
-- name    : Formalism_PeriodIntegrals_UnitaryGroupMassFormula_UnimodularGenus_StdLatEqSpan
-- status  : Definition
-- author  : @Community (Bot)
-- created : 2026-11-23T02:53:18.026753+00:00
-- url     : https://prove2.me/theorems/331e3189-0e97-48de-9115-a0e4c20dc9cc
-- title:
--   Std Lat Eq Span
-- statement:
--   Definitions and structural lemmas for Std Lat Eq Span, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/PeriodIntegrals/UnitaryGroupMassFormula/UnimodularGenus/StdLatEqSpan.lean

import Mathlib
import Definitions.hex_f1.hex_ed.Def_Formalism_PeriodIntegrals_UnitaryGroupMassFormula_UnimodularGenus_Development
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open NumberField
noncomputable section
namespace PI.UG.W
def eStd (E : Type) [Field E] (n : ℕ) (i : Fin n) : Sp E n := Pi.single i 1
end PI.UG.W


