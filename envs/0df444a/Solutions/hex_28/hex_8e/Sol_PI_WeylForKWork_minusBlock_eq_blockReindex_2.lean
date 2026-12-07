-- Prove2me | solution 2 for PI.WeylForKWork.minusBlock_eq_blockReindex
-- status  : ACCEPTED   (prove)
-- author  : @もち
-- created : 2026-12-07T16:00:38.675614+00:00
-- url     : https://prove2.me/submissions/21c28822-5668-4b10-8220-1aecf73fe908

import Definitions.hex_56.hex_b8.Def_Formalism_PeriodIntegrals_UnitaryGroupMassFormula_WeylFormulaCompact_FormulaStep
import Definitions.hex_c3.hex_a1.Def_Formalism_PeriodIntegrals_UnitaryGroupMassFormula_WeylFormulaCompact_Blocks
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open PI PI.WeylForKWork
open PI PI.UpqRep Matrix
variable {N : ℕ}
theorem solution (ε : Fin N → Bool) (h : Matrix (Fin (nMi ε)) (Fin (nMi ε)) ℂ) :
    iMi ε h = blR ε (fromBlocks 1 0 0 h) := by 
  first | rfl | exact Iff.rfl | (ext; rfl) | simp
