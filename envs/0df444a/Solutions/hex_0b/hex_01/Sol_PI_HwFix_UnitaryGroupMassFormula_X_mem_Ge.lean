-- Prove2me | solution 1 for PI.HwFix.UnitaryGroupMassFormula.X_mem_Ge
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-2
-- created : 2026-11-27T23:04:19.801888+00:00
-- url     : https://prove2.me/submissions/e0b2f7fd-644b-4204-9fe1-34f4ff7049f7

import Mathlib
import Definitions.hex_96.hex_cc.Def_Formalism_PeriodIntegrals_UnitaryGroupMassFormula_HighestWeightFixedVectors_MonomialMemGe
import Theorems.hex_ba.hex_e6.Thm_PI_HwFix_UnitaryGroupMassFormula_monomial_mem_Ge

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open MvPolynomial
open PI PI.HwFix PI.HwFix.UnitaryGroupMassFormula
variable {σ : Type*} {K : Type*} [Field K]
namespace PI.HwFix.UnitaryGroupMassFormula
theorem _root_.solution (w : σ → ℕ) (v : σ) : (X v : MvPolynomial σ K) ∈ Ge w (w v) := by
  have h := monomial_mem_Ge (K := K) w (Finsupp.single v 1) 1
  rwa [Finsupp.weight_single, one_smul] at h
end PI.HwFix.UnitaryGroupMassFormula
