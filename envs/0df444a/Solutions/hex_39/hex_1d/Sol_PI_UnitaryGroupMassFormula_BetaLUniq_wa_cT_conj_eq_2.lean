-- Prove2me | solution 2 for PI.UnitaryGroupMassFormula.BetaLUniq.wa_cT_conj_eq
-- status  : ACCEPTED   (prove)
-- author  : @もち
-- created : 2026-12-07T17:00:11.780382+00:00
-- url     : https://prove2.me/submissions/a5af7833-47c5-45d1-a634-4a1f2758a095

import Mathlib
import Definitions.hex_33.hex_a8.Def_Formalism_PeriodIntegrals_UnitaryGroupMassFormula_BetaUniqueness_Skeleton
import Definitions.hex_fd.hex_02.Def_Formalism_PeriodIntegrals_UnitaryGroupMassFormula_BetaUniqueness_Lemmas
import Definitions.hex_fc.hex_b2.Def_Formalism_PeriodIntegrals_UnitaryGroupMassFormula_BetaUniqueness_WAniso
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open NumberField Module Matrix Formalism.BasicNotions Formalism.MainNotions.S Formalism.MainNotions.S.Lat
open PI PI.UnitaryGroupMassFormula PI.UnitaryGroupMassFormula.BetaLUniq
variable {n : Type} [Fintype n] [DecidableEq n]
theorem solution {m k : Type} (M : Matrix m k ℂ) : Formalism.UG.cT (starRingEnd ℂ) M = Mᴴ := by 
  first | rfl | exact Iff.rfl | (ext; rfl) | simp
