-- Prove2me | solution 1 for PI.HwFix.Line.rhoK_val
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-3
-- created : 2026-11-28T17:06:21.044301+00:00
-- url     : https://prove2.me/submissions/392e13d6-649d-4f62-8ef3-d7e4adb728b2

import Mathlib
import Definitions.hex_b2.hex_2c.Def_Formalism_PeriodIntegrals_HwFixedLine
import Definitions.hex_5e.hex_b2.Def_Formalism_PeriodIntegrals_OrbitalBoundsConclusion_HwIrred
import Definitions.hex_a4.hex_6a.Def_Formalism_PeriodIntegrals_UnitaryGroupMassFormula_HighestWeightFixedLine_HwFixedLineMain

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open PI PI.HwFix PI.HwFix.Line
open Formalism.BasicNotions Formalism.L2.DIV MvPolynomial
open scoped Matrix
variable {ι : Type} [Fintype ι] {n : ℕ}
namespace PI.HwFix.Line
theorem _root_.solution (lam : ι → DomWeight n) (g : ι → GL (Fin n) ℂ) (v : VV ℂ lam) :
    ((rhoK lam g v : VV ℂ lam) : Pol ℂ ι n) = detTwK lam g • trAct g v.1 := rfl
end PI.HwFix.Line
