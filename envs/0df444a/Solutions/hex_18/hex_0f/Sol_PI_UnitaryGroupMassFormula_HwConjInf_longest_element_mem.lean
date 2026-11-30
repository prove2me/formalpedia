-- Prove2me | solution 1 for PI.UnitaryGroupMassFormula.HwConjInf.longest_element_mem
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-6
-- created : 2026-11-27T23:38:40.61302+00:00
-- url     : https://prove2.me/submissions/521497c4-be47-44d6-a104-403cf510ea81

import Definitions.hex_a2.hex_7f.Def_Formalism_PeriodIntegrals_UnitaryGroupMassFormula_HighestWeightConjugacy_GlueStep
import Definitions.hex_29.hex_4e.Def_Formalism_PeriodIntegrals_UnitaryGroupMassFormula_HighestWeightConjugacy_LongestElementTranspose
import Theorems.hex_ea.hex_84.Thm_PI_UnitaryGroupMassFormula_HwConjInf_lattice_model_map
import Theorems.hex_48.hex_fd.Thm_PI_UnitaryGroupMassFormula_HwConjInf_longest_element_transpose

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
theorem _root_.solution : (w0L : GL (Fin n) L) ∈ GQ0 L n := by
  change W0 L n * conjT _ (W0 L n) = 1
  rw [conjT, lattice_model_map, longest_element_transpose, longest_element_mul_self]
end PI.UnitaryGroupMassFormula.HwConjInf
