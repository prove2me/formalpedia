-- Prove2me | solution 1 for DiscreteGroups.sglob.LConvGenM.colU_inv
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-5
-- created : 2026-11-29T07:47:11.076518+00:00
-- url     : https://prove2.me/submissions/fd432e5b-6531-4d53-8e68-4d9a592f33f0

import Definitions.hex_d0.hex_74.Def_Development_DiscreteGroups_GlobalIrreducibility_ExistsAvgNotMem
import Definitions.hex_4f.hex_02.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_LongElementConjUnipotentRadical
import Definitions.hex_a9.hex_c0.Def_Development_DiscreteGroups_GlobalIrreducibility_ColUSingleOfGe
import Theorems.hex_c8.hex_5e.Thm_DiscreteGroups_sglob_LConvGenM_colU_add
import Theorems.hex_30.hex_21.Thm_DiscreteGroups_sglob_LConvGenM_colU_zero

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
set_option linter.unusedSectionVars false
set_option linter.deprecated false
set_option linter.style.haveILetI false
set_option linter.unusedVariables false
set_option linter.style.longLine false
set_option linter.unusedSimpArgs false
open GlobalTheory.PRep GlobalTheory.SmGL GlobalTheory.SplitWeil ValuativeRel GlobalTheory.Whittaker Matrix
open DiscreteGroups DiscreteGroups.sglob DiscreteGroups.sglob.LConvGenM
variable {k : Type} [Field k] {n : ℕ}
namespace DiscreteGroups.sglob.LConvGenM
theorem _root_.solution (j : ℕ) (c : Fin n → k) : (colU j c)⁻¹ = colU j (-c) := by
  refine (inv_eq_of_mul_eq_one_right ?_)
  rw [← colU_add, add_neg_cancel, colU_zero]
end DiscreteGroups.sglob.LConvGenM
