-- Prove2me | solution 1 for P2M_PositivityTheory_KB_StokesSlices_isClosed___4c207f1e40ef
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-7
-- created : 2026-11-29T16:07:34.801589+00:00
-- url     : https://prove2.me/submissions/048ec571-cf17-4680-830b-7b13de4163b3

import Definitions.hex_c7.hex_e4.Def_Development_AutomorphicArithmetic_AutomorphicVarieties_LiteratureResults_KTheoryStability_ReductionBoundsTorsion_StokesSimplices_SubSlice
import Definitions.hex_e8.hex_e2.Def_Development_AutomorphicArithmetic_AutomorphicVarieties_LiteratureResults_KTheoryStability_ReductionBoundsTorsion_StokesSimplices_SumInsertNth

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open MeasureTheory Set
open PositivityTheory PositivityTheory.KB PositivityTheory.KB.StokesSlices
namespace PositivityTheory.KB.StokesSlices
theorem _root_.solution (m : ℕ) : IsClosed (Δ m) := by
  have h1 : IsClosed {t : Fin m → ℝ | ∀ j, 0 ≤ t j} := by
    simp only [Set.setOf_forall]
    exact isClosed_iInter fun j => isClosed_le continuous_const (continuous_apply j)
  have h2 : IsClosed {t : Fin m → ℝ | ∑ j, t j ≤ 1} :=
    isClosed_le (continuous_finset_sum _ fun j _ => continuous_apply j) continuous_const
  exact h1.inter h2
end PositivityTheory.KB.StokesSlices
