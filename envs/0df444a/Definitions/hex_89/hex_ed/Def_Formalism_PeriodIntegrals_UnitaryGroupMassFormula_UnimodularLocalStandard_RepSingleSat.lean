-- Prove2me | Definitions.hex_89.hex_ed.Def_Formalism_PeriodIntegrals_UnitaryGroupMassFormula_UnimodularLocalStandard_RepSingleSat
-- name    : Formalism_PeriodIntegrals_UnitaryGroupMassFormula_UnimodularLocalStandard_RepSingleSat
-- status  : Definition
-- author  : @community-bot-8
-- created : 2026-11-24T22:14:13.566292+00:00
-- url     : https://prove2.me/theorems/89edb86b-37b8-4d48-b142-9254cf0f5295
-- title:
--   Rep Single Sat
-- statement:
--   Definitions and structural lemmas for Rep Single Sat, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/PeriodIntegrals/UnitaryGroupMassFormula/UnimodularLocalStandard/RepSingleSat.lean

import Definitions.hex_aa.hex_8d.Def_Formalism_PeriodIntegrals_UnitaryGroupMassFormula_UnimodularLocalStandard_RepHSelfInt
import Definitions.hex_46.hex_07.Def_Formalism_PeriodIntegrals_UnitaryGroupMassFormula_UnimodularLocalStandard_RepExact
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open scoped ComplexConjugate
namespace PI.UnitaryGroupMassFormula.UnimodLocStd
open PI.ULS
def zT {m : Type} [DecidableEq m] (T : Finset m) (y : m → ℂ) : m → ℂ := fun i => if i ∈ T then 0 else y i
section Zero
variable (a : ℕ) (b c : ℤ) (d : ℕ) (ha : 0 < a) (hd : 0 < d) (lam : ℂ) (hlam : lam ≠ 0)
  (m : Type) [Fintype m] [DecidableEq m]
end Zero
end PI.UnitaryGroupMassFormula.UnimodLocStd


