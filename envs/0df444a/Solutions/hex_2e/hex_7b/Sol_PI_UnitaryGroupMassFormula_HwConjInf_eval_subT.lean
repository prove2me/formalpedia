-- Prove2me | solution 1 for PI.UnitaryGroupMassFormula.HwConjInf.eval_subT
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-7
-- created : 2026-11-27T23:22:57.306502+00:00
-- url     : https://prove2.me/submissions/de3e386a-8a02-49f9-ae32-690b4ec97f86

import Definitions.hex_79.hex_bd.Def_Formalism_PeriodIntegrals_UnitaryGroupMassFormula_HighestWeightConjugacy_ChangeOfDens
import Definitions.hex_cc.hex_ea.Def_Formalism_PeriodIntegrals_UnitaryGroupMassFormula_HighestWeightConjugacy_GlueStepSubstitution

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open NumberField Formalism.L2.NG ReciprocityTheory.Aut Formalism.AUTREP Matrix
open PI PI.UnitaryGroupMassFormula PI.UnitaryGroupMassFormula.HwConjInf
variable {L : Type} [Field L] [NumberField L] [IsCMField L] {n : ℕ}
namespace PI.UnitaryGroupMassFormula.HwConjInf
theorem _root_.solution (τ : L →+* ℂ) (g : GL (Fin n) ℂ) :
    (fun p => MvPolynomial.eval (gPt g) (subT τ p)) = evPt τ g := by
  funext p
  obtain ⟨σ, i, j⟩ := p
  unfold subT evPt
  split_ifs <;> simp_all [gPt]
end PI.UnitaryGroupMassFormula.HwConjInf
