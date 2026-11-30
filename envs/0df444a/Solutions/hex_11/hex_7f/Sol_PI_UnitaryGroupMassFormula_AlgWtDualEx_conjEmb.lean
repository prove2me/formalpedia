-- Prove2me | solution 1 for PI.UnitaryGroupMassFormula.AlgWtDualEx.conjEmb
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-3
-- created : 2026-11-28T18:24:22.354568+00:00
-- url     : https://prove2.me/submissions/f5205798-73f7-4df0-88b5-a37abc160c4c

import Definitions.hex_84.hex_17.Def_Formalism_PeriodIntegrals_UnitaryGroupMassFormula_WeightDualExistence_Development
import Definitions.hex_33.hex_95.Def_Formalism_PeriodIntegrals_UnitaryGroupMassFormula_WeightDualExistence_AlgDualCore

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open PI PI.UnitaryGroupMassFormula PI.UnitaryGroupMassFormula.AlgWtDualEx
open NumberField Formalism.L2.NG ReciprocityTheory.Aut Formalism.AUTREP
variable (L : Type) [Field L] [NumberField L] [IsCMField L] (n : ℕ)
namespace PI.UnitaryGroupMassFormula.AlgWtDualEx
theorem _root_.solution : ConjEmb L := by
  intro τ x
  rw [ComplexEmbedding.conjugate_coe_eq]
  exact IsCMField.complexEmbedding_complexConj L τ x
end PI.UnitaryGroupMassFormula.AlgWtDualEx
