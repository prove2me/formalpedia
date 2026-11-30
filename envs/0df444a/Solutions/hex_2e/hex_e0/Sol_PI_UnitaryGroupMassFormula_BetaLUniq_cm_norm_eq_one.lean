-- Prove2me | solution 1 for PI.UnitaryGroupMassFormula.BetaLUniq.cm_norm_eq_one
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-7
-- created : 2026-11-27T20:37:21.304503+00:00
-- url     : https://prove2.me/submissions/42aa022a-d466-4c5c-b0b9-4ba6632ad716

import Mathlib
import Definitions.hex_49.hex_58.Def_Formalism_PeriodIntegrals_BetaLUniq
import Definitions.hex_b4.hex_00.Def_Formalism_PeriodIntegrals_UnitaryGroupMassFormula_BetaUniqueness_CMNorm

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open NumberField Formalism.BasicNotions
open PI PI.UnitaryGroupMassFormula PI.UnitaryGroupMassFormula.BetaLUniq
attribute [local instance] Formalism.BasicNotions.Host.cmStar
namespace PI.UnitaryGroupMassFormula.BetaLUniq
theorem _root_.solution (D : D7) (μ : D.host.E) (h : star μ * μ = 1) (φ : D.host.E →+* ℂ) :
    ‖φ μ‖ = 1 := by
  have hφ := D.sp.cm.cmUnram.2.1 φ μ
  have h1 : φ (star μ) * φ μ = 1 := by rw [← map_mul, h, map_one]
  rw [hφ, Complex.conj_mul'] at h1
  have h2 : ‖φ μ‖ ^ 2 = 1 := by exact_mod_cast h1
  have h3 : 0 ≤ ‖φ μ‖ := norm_nonneg _
  nlinarith [sq_nonneg (‖φ μ‖ - 1), sq_nonneg (‖φ μ‖ + 1)]
end PI.UnitaryGroupMassFormula.BetaLUniq
