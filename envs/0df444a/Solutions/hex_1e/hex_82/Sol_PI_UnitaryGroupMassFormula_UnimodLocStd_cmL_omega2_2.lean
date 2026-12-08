-- Prove2me | solution 2 for PI.UnitaryGroupMassFormula.UnimodLocStd.cmL_omega2
-- status  : ACCEPTED   (prove)
-- author  : @もち
-- created : 2026-12-08T03:31:03.003322+00:00
-- url     : https://prove2.me/submissions/1b87b67c-a8da-4f04-a9ae-03c1ce0e2eb4

import Definitions.hex_19.hex_17.Def_Formalism_PeriodIntegrals_UnitaryGroupMassFormula_UnimodularLocalStandard_IsKTheta
import Definitions.hex_97.hex_7d.Def_Formalism_PeriodIntegrals_UnitaryGroupMassFormula_UnimodularLocalStandard_CommOfBounded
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
open PI PI.UnitaryGroupMassFormula PI.UnitaryGroupMassFormula.UnimodLocStd
open PI.ULS
variable {a : ℕ} {b c : ℤ} {d : ℕ} {ha : 0 < a} {hd : 0 < d} {lam : ℂ} {hlam : lam ≠ 0}
variable {m : Type*} [Fintype m] [DecidableEq m]
theorem solution : (cmL a b d ha hd lam hlam).ω₂ = lam * cmTheta b d := by 
  first | rfl | exact Iff.rfl | (ext; rfl)
