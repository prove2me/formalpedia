-- Prove2me | solution 1 for CrystallineSemistableComparison.Pb.G3.disc
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-2
-- created : 2026-12-04T07:31:20.731707+00:00
-- url     : https://prove2.me/submissions/db6028a8-4357-4958-83fc-9e1beca74de3

import Mathlib
import Definitions.hex_48.hex_e5.Def_Development_WeilBound_CoreStatements_PadicHodgeComparison_EtaleCohomologyComparison_PerfectoidPullbacks_FrobeniusWittActions_TeichmullerCongruence
import Definitions.hex_98.hex_48.Def_Development_WeilBound_CoreStatements_PadicHodgeComparison_EtaleCohomologyComparison_PerfectoidPullbacks_FrobeniusWittActions_FrobeniusNormBounds_ResiduePadicIntegersToIntegers
import Theorems.hex_5d.hex_fc.Thm_CrystallineSemistableComparison_Pb_G3_norm_lt_one_of_residue_zero_alt
import Theorems.hex_07.hex_f7.Thm_CrystallineSemistableComparison_Pb_G3_norm_le_ramification_bound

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
open CategoryTheory Limits AlgebraicGeometry TensorProduct GroundTheory.PAdicHodge
open CrystallineSemistableComparison CrystallineSemistableComparison.Pb CrystallineSemistableComparison.Pb.G3
variable {l : ℕ} [Fact l.Prime] {K : IntermediateField ℚ_[l] (PadicAlgCl l)}
namespace CrystallineSemistableComparison.Pb.G3
theorem _root_.solution (r : Res l K) [FiniteDimensional ℚ_[l] K] :
    ∃ c : ℝ, c < 1 ∧ ∀ y : OK l K, r.ρ y = 0 → ‖((okToOC l K y : OC l) : ℂ_[l])‖ ≤ c := by
  have hl1 : (1 : ℝ) < l := by exact_mod_cast (Fact.out : l.Prime).one_lt
  have hD : (0 : ℝ) < Module.finrank ℚ_[l] K := by exact_mod_cast Module.finrank_pos
  refine ⟨(l : ℝ) ^ (-(1 : ℝ) / Module.finrank ℚ_[l] K), Real.rpow_lt_one_of_one_lt_of_neg hl1 (by
    rw [neg_div]; exact neg_neg_of_pos (by positivity)), fun y hy => ?_⟩
  have e : ‖((okToOC l K y : OC l) : ℂ_[l])‖ = ‖((y : K) : PadicAlgCl l)‖ := norm_clToC _
  rw [e]
  exact norm_le_ramification_bound (y : K) (norm_lt_one_of_residue_zero_alt r y hy)
end CrystallineSemistableComparison.Pb.G3
