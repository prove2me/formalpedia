-- Prove2me | solution 1 for Formalism.MainNotions.Gaps.EtaleWeightGaps.rqAtM_eq_zero
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-3
-- created : 2026-11-29T15:11:50.396269+00:00
-- url     : https://prove2.me/submissions/0919bf14-75d6-476c-9d47-0257c258f17f

import Definitions.hex_20.hex_df.Def_Formalism_SharpRestriction_GenusPolyhedralBounds_RelativeIndexClassSets_TheoremZeroOfRefinedInputs
import Definitions.hex_4c.hex_e7.Def_Formalism_SharpRestriction_GenusPolyhedralBounds_RelativeIndexClassSets_TheoremZeroOfInputs
import Theorems.hex_17.hex_e7.Thm_Formalism_MainNotions_Gaps_EtaleWeightGaps_rhoP_eq_zero_of_rho
import Theorems.hex_05.hex_ff.Thm_Formalism_MainNotions_Gaps_EtaleWeightGaps_rho_eq_zero_of_ge


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open Formalism.MainNotions.WeightAlgebra Formalism.BasicNotions NumberField IsDedekindDomain Module
open Formalism Formalism.MainNotions Formalism.MainNotions.Gaps Formalism.MainNotions.Gaps.EtaleWeightGaps
variable {D : D7} {B : WeightFamilies.Prov D} {P : ModuliIntegralCharts.Prov D}
variable {j : ℕ} {X : PJ D B P j} {ka wL wF : WeightFamilies.Wt D j}
namespace Formalism.MainNotions.Gaps.EtaleWeightGaps
theorem _root_.solution {large₂ : SizeData₂ D} {G : GlobalFamilyData X ka wL wF} {S : Scal B} {CRm : ℝ} {T : ℕ} {c Ch Ah : ℝ}
    (hj : D.R.m ≤ j) (tQ : G.TiedQ large₂ S CRm T c Ch Ah) : G.rq = 0 := by
  rw [tQ.1]
  exact rhoP_eq_zero_of_rho (rho_eq_zero_of_ge hj) _ _ _ ka
end Formalism.MainNotions.Gaps.EtaleWeightGaps
