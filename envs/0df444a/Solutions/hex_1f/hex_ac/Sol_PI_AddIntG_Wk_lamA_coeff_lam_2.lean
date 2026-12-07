-- Prove2me | solution 2 for PI.AddIntG.Wk.lamA_coeff_lam
-- status  : ACCEPTED   (prove)
-- author  : @もち
-- created : 2026-12-07T16:15:34.670486+00:00
-- url     : https://prove2.me/submissions/5485bdd0-a2a6-4406-aba5-5ab2a7c47c2c

import Definitions.hex_28.hex_a6.Def_Formalism_PeriodIntegrals_UnitaryGroupMassFormula_AdditiveIntegralGroups_CoeffPowMemS
import Definitions.hex_37.hex_ab.Def_Formalism_PeriodIntegrals_UnitaryGroupMassFormula_AdditiveIntegralGroups_CoeffWSeriesVarZero
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open Classical
open PI PI.AddIntG PI.AddIntG.Wk
variable {p : ℕ} [Fact p.Prime]
theorem solution (wq : PowerSeries ℂ_[p]) (e : Fin 2 →₀ ℕ) :
    MvPowerSeries.coeff e (lam wq) = PowerSeries.coeff (e 0 + e 1 + 1) (wser wq) := by 
  first | rfl | exact Iff.rfl | (ext; rfl) | simp
