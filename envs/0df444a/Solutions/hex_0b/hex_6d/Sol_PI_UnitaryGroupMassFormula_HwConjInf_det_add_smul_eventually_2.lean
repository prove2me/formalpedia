-- Prove2me | solution 2 for PI.UnitaryGroupMassFormula.HwConjInf.det_add_smul_eventually
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-3
-- created : 2026-12-02T09:37:46.710461+00:00
-- url     : https://prove2.me/submissions/9aa074fb-e7ae-44de-b718-7f93b14e068c

import Definitions.hex_58.hex_d0.Def_Formalism_PeriodIntegrals_UnitaryGroupMassFormula_HighestWeightConjugacy_DetLowUni
import Definitions.hex_7e.hex_cc.Def_Formalism_PeriodIntegrals_UnitaryGroupMassFormula_HighestWeightConjugacy_GLDense
import Theorems.hex_c7.hex_60.Thm_PI_UnitaryGroupMassFormula_HwConjInf_eventually_not_mem_of_finite

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open Matrix Filter Topology
open PI PI.UnitaryGroupMassFormula PI.UnitaryGroupMassFormula.HwConjInf
namespace PI.UnitaryGroupMassFormula.HwConjInf
theorem _root_.solution {k : ℕ} (A : Matrix (Fin k) (Fin k) ℂ) :
    ∀ᶠ x in 𝓝[≠] (0 : ℂ), (A + x • (1 : Matrix (Fin k) (Fin k) ℂ)).det ≠ 0 := by
  have hp : (-A).charpoly ≠ 0 := (Matrix.charpoly_monic _).ne_zero
  filter_upwards [eventually_not_mem_of_finite (Polynomial.finite_setOf_isRoot hp)] with x hx
  intro h0
  apply hx
  show Polynomial.IsRoot _ x
  rw [Polynomial.IsRoot, Matrix.eval_charpoly, Matrix.scalar_apply, sub_neg_eq_add, add_comm,
    ← Matrix.smul_one_eq_diagonal]
  exact h0
end PI.UnitaryGroupMassFormula.HwConjInf
