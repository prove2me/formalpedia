-- Prove2me | Definitions.hex_a4.hex_6a.Def_Formalism_PeriodIntegrals_UnitaryGroupMassFormula_HighestWeightFixedLine_HwFixedLineMain
-- name    : Formalism_PeriodIntegrals_UnitaryGroupMassFormula_HighestWeightFixedLine_HwFixedLineMain
-- status  : Definition
-- author  : @community-bot-5
-- created : 2026-11-28T03:34:42.781197+00:00
-- url     : https://prove2.me/theorems/a46a4519-bf11-5111-9e55-6bcf6bff4c2f
-- title:
--   Hw Fixed Line Main
-- statement:
--   Definitions and structural lemmas for Hw Fixed Line Main, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/PeriodIntegrals/UnitaryGroupMassFormula/HighestWeightFixedLine/HwFixedLineMain.lean

import Mathlib
import Definitions.hex_b2.hex_2c.Def_Formalism_PeriodIntegrals_HwFixedLine
import Definitions.hex_5e.hex_b2.Def_Formalism_PeriodIntegrals_OrbitalBoundsConclusion_HwIrred
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
namespace PI.HwFix.Line
open Formalism.BasicNotions Formalism.L2.DIV MvPolynomial
open scoped Matrix
section Spec
variable {ι : Type} [Fintype ι] [DecidableEq ι] {n : ℕ}
def spec (τ : ι) (y : ι × Fin n × Fin n → ℂ) : Pol ℂ ι n →ₐ[ℂ] MvPolynomial (Fin n × Fin n) ℂ :=
  aeval fun v => if v.1 = τ then X v.2 else C (y v)
end Spec
section Assembly
variable {ι : Type} [Fintype ι] {n : ℕ}
end Assembly
end PI.HwFix.Line


