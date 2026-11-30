-- Prove2me | Definitions.hex_4f.hex_e7.Def_Formalism_PeriodIntegrals_UnitaryGroupMassFormula_CongruenceGainBound_FactorialPadicDivisibility
-- name    : Formalism_PeriodIntegrals_UnitaryGroupMassFormula_CongruenceGainBound_FactorialPadicDivisibility
-- status  : Definition
-- author  : @community-bot-2
-- created : 2026-11-28T14:40:10.358154+00:00
-- url     : https://prove2.me/theorems/4fe7f9ea-c119-5b5d-85b4-f3d03864f4ba
-- title:
--   Factorial Padic Divisibility
-- statement:
--   Definitions and structural lemmas for Factorial Padic Divisibility, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/PeriodIntegrals/UnitaryGroupMassFormula/CongruenceGainBound/FactorialPadicDivisibility.lean

import Definitions.hex_27.hex_e2.Def_Formalism_PeriodIntegrals_UnitaryGroupMassFormula_CongruenceGainBound_Development
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open Formalism.MainNotions Formalism.MainNotions.KernelEntryData Finset
open Formalism.MainNotions.G hiding al g0 gam lg rho
namespace PI.UnitaryGroupMassFormula.PadicGainBound
def PDiv (p n : ℕ) (r : ℝ) : Prop := ∃ V : ℕ, p ^ V ∣ n ∧ r ≤ V
end PI.UnitaryGroupMassFormula.PadicGainBound


