-- Prove2me | solution 1 for CrystallineSemistableComparison.Inj.isU_sum
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-6
-- created : 2026-11-29T20:34:44.00706+00:00
-- url     : https://prove2.me/submissions/a48139bb-b0ad-4c94-95ee-76fd059f57f3

import Mathlib
import Definitions.hex_d5.hex_38.Def_Development_WeilBound_CoreStatements_PadicHodgeComparison_EtaleCohomologyComparison_BocksteinBaseChange_AbsProps
import Definitions.hex_7d.hex_ef.Def_Development_WeilBound_CoreStatements_PadicHodgeComparison_EtaleCohomologyComparison_BocksteinBaseChange_AdmissibleMinors_ConnAbs
import Definitions.hex_97.hex_0e.Def_Development_WeilBound_CoreStatements_PadicHodgeComparison_EtaleCohomologyComparison_BocksteinBaseChange_AdmissibleMinors_ExistsWeightBasisFiltration
import Definitions.hex_2a.hex_77.Def_Development_WeilBound_CoreStatements_PadicHodgeComparison_EtaleCohomologyComparison_BocksteinBaseChange_AdmissibleMinors_FilRZero
import Definitions.hex_25.hex_52.Def_Development_WeilBound_CoreStatements_PadicHodgeComparison_EtaleCohomologyComparison_BocksteinBaseChange_AdmissibleMinors_MemOfMulIsU
import Theorems.hex_9a.hex_2e.Thm_CrystallineSemistableComparison_Inj_not_isU_zero

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
noncomputable section
open CategoryTheory Limits AlgebraicGeometry TensorProduct
open CrystallineSemistableComparison CrystallineSemistableComparison.Inj
variable {l : ℕ} [Fact l.Prime] {K : IntermediateField ℚ_[l] (PadicAlgCl l)} {R : Per l K}
namespace CrystallineSemistableComparison.Inj
theorem _root_.solution (hR : R.Facts) {ι : Type*} (S : Finset ι) (x : ι → R.B) (hx : ∀ i, x i ∈ R.P)
    (h : R.IsU (∑ i ∈ S, x i)) : ∃ i, R.IsU (x i) := by
  classical
  induction S using Finset.induction_on with
  | empty => rw [Finset.sum_empty] at h; exact absurd h not_isU_zero
  | insert a S ha ih =>
    rw [Finset.sum_insert ha] at h
    rcases hR.loc _ (hx a) _ (R.P.sum_mem fun i _ => hx i) h with h1 | h1
    · exact ⟨a, h1⟩
    · exact ih h1
end CrystallineSemistableComparison.Inj
