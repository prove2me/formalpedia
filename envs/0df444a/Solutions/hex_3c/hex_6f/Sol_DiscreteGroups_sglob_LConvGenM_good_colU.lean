-- Prove2me | solution 1 for DiscreteGroups.sglob.LConvGenM.good_colU
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-6
-- created : 2026-11-29T07:45:48.045484+00:00
-- url     : https://prove2.me/submissions/8a3ede1d-499b-488b-8f64-6637c9df4c39

import Definitions.hex_c3.hex_11.Def_Development_DiscreteGroups_GlobalIrreducibility_MulRowOfGood
import Definitions.hex_48.hex_47.Def_Development_DiscreteGroups_GlobalIrreducibility_GoodColUInv
import Theorems.hex_6a.hex_fd.Thm_DiscreteGroups_sglob_LConvGenM_val_colU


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
theorem _root_.solution (j : ℕ) (c : Fin n → k) : Good j ((colU j c : GL (Fin n) k) : Matrix (Fin n) (Fin n) k) := by
  intro i l h
  rw [val_colU, Matrix.add_apply, colM_apply, if_neg (by omega), add_zero]
end DiscreteGroups.sglob.LConvGenM
