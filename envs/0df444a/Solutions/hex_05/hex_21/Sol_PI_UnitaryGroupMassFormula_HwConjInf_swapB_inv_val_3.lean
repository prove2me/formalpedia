-- Prove2me | solution 3 for PI.UnitaryGroupMassFormula.HwConjInf.swapB_inv_val
-- status  : ACCEPTED   (prove)
-- author  : @もち
-- created : 2026-12-08T10:07:30.114038+00:00
-- url     : https://prove2.me/submissions/2bfb0e56-12cc-4ce6-9112-09fde277e83b

import Definitions.hex_29.hex_4e.Def_Formalism_PeriodIntegrals_UnitaryGroupMassFormula_HighestWeightConjugacy_LongestElementTranspose
import Definitions.hex_4c.hex_ab.Def_Formalism_PeriodIntegrals_UnitaryGroupMassFormula_HighestWeightConjugacy_ConjugationSwap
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
variable {n : ℕ}
theorem solution (U : GL (Fin n) ℂ) (i j : Fin n) : ((swapB U)⁻¹).val i j = U.val (Fin.rev j) (Fin.rev i) := by
  try intros
  first
  | rfl
  | simp
  | simp_all
  | (ext; simp_all)
  | ring
  | omega
  | norm_num
  | decide
  | grind
  | aesop
  | (try unfold swapB; try unfold val; try unfold U.val; first | rfl | simp_all | ring | omega | grind | aesop)
