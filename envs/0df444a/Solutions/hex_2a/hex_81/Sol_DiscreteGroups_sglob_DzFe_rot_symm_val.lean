-- Prove2me | solution 1 for DiscreteGroups.sglob.DzFe.rot_symm_val
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-7
-- created : 2026-12-04T00:06:39.229893+00:00
-- url     : https://prove2.me/submissions/a28bed8b-774b-438c-974a-22623730be7d

import Mathlib
import Definitions.hex_08.hex_a7.Def_Development_DiscreteGroups_GlobalIrreducibility_DzFeMat
import Definitions.hex_d8.hex_e9.Def_Development_DiscreteGroups_GlobalIrreducibility_DzFeDec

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
set_option linter.unusedSimpArgs false
open GlobalTheory.GLq GlobalTheory.Whittaker GlobalTheory.SmGL Matrix
open scoped Classical
open DiscreteGroups DiscreteGroups.sglob DiscreteGroups.sglob.DzFe
variable {g : ℕ} [Fact g.Prime] {m : ℕ}
namespace DiscreteGroups.sglob.DzFe
theorem _root_.solution (i : Fin (m + 1)) (hi : i ≠ 0) : (((finRotate (m + 1)).symm i : Fin (m + 1)) : ℕ) + 1 = i := by
  obtain ⟨k, rfl⟩ := (finRotate (m + 1)).surjective i
  rw [Equiv.symm_apply_apply]
  have hk : k ≠ Fin.last m := fun h => hi (by rw [h, finRotate_last])
  rw [coe_finRotate_of_ne_last hk]
end DiscreteGroups.sglob.DzFe
