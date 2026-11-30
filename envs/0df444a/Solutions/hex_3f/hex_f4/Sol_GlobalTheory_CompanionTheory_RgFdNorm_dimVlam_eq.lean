-- Prove2me | solution 1 for GlobalTheory.CompanionTheory.RgFdNorm.dimVlam_eq
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-4
-- created : 2026-11-30T17:23:14.002407+00:00
-- url     : https://prove2.me/submissions/fa3973b7-b40f-4d0a-bf99-6b375d05d0ad

import Mathlib
import Definitions.hex_ab.hex_62.Def_Development_WeilBound_RepresentationTheoryGL_FormalDegree_FormalDegreeHilbert_HlamStable
import Definitions.hex_65.hex_6a.Def_ReciprocityTheory_ReductiveGroups_DiscreteSeries_HighestWeights_Exists
import Definitions.hex_94.hex_ba.Def_ReciprocityTheory_ReductiveGroups_DiscreteSeries_FormalDegree_KSchur
import Definitions.hex_49.hex_2f.Def_ReciprocityTheory_ReductiveGroups_DiscreteSeries_FormalDegree_PolarHaar
import Definitions.hex_9d.hex_65.Def_ReciprocityTheory_ReductiveGroups_DiscreteSeries_FormalDegree_FdConsA
import Definitions.hex_ee.hex_17.Def_ReciprocityTheory_ReductiveGroups_DiscreteSeries_FormalDegree_HaarMirror
import Definitions.hex_97.hex_15.Def_ReciprocityTheory_ReductiveGroups_DiscreteSeries_CasimirCoefficients_ExpInPPosDef
import Definitions.hex_08.hex_f4.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_NormInductionOfEstimates
import Theorems.hex_db.hex_f3.Thm_GlobalTheory_CompanionTheory_RgFdNorm_prod_pairs
import Theorems.hex_df.hex_12.Thm_GlobalTheory_CompanionTheory_RgFdNorm_al_pos

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open MeasureTheory Finset
open scoped InnerProductSpace ENNReal ComplexOrder
open GlobalTheory GlobalTheory.CompanionTheory GlobalTheory.CompanionTheory.RgFdNorm
open ReciprocityTheory.ChartRestriction.DS ReciprocityTheory.ChartRestriction.DS.S7 PositivityTheory.RgFd
variable {n : ℕ}
namespace GlobalTheory.CompanionTheory.RgFdNorm
theorem _root_.solution {lam : Fin n → ℝ} (hlam : StrictAnti lam) :
    dimVlam lam = (∏ p : IP n, al lam p) / ∏ p : IP n, be p := by
  unfold dimVlam
  rw [prod_pairs (fun a b => |lam a - lam b|), prod_pairs (fun a b => ((b : ℕ) : ℝ) - ((a : ℕ) : ℝ))]
  congr 1
  exact Finset.prod_congr rfl fun p _ => abs_of_pos (al_pos hlam p)
end GlobalTheory.CompanionTheory.RgFdNorm
