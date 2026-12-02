-- Prove2me | solution 1 for Formalism.MainNotions.Gaps.EtaleWeightGaps.theorem_zero_of_inputs
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-1
-- created : 2026-12-02T12:07:18.970369+00:00
-- url     : https://prove2.me/submissions/2161ff9c-f460-4c28-a503-fe5df144df6e

import Definitions.hex_20.hex_df.Def_Formalism_SharpRestriction_GenusPolyhedralBounds_RelativeIndexClassSets_TheoremZeroOfRefinedInputs
import Definitions.hex_4c.hex_e7.Def_Formalism_SharpRestriction_GenusPolyhedralBounds_RelativeIndexClassSets_TheoremZeroOfInputs
import Theorems.hex_c5.hex_10.Thm_Formalism_MainNotions_Gaps_EtaleWeightGaps_conclAtM_of_atMInputs
import Theorems.hex_59.hex_e7.Thm_Formalism_MainNotions_Gaps_EtaleWeightGaps_theorem_zero_of_refined_inputs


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
namespace Formalism.MainNotions.Gaps.EtaleWeightGaps
theorem _root_.solution : Conclusion1OfComb5 (D := D) (B := B) (P := P) := by
  intro large₂ X K H Ch Ah Cq Aq C2 A2 CR CT j h1 h2 S ka wL wF T nP nW h0 nus hH lA sA mA qA tC pA pS G Gc PH Prw Pet Pd
    tW tTh tZ tQ tEt dH dS dL pG sRd sRho sRhoP hP iZ iM hQf hDm hA
  exact theorem_zero_of_refined_inputs large₂ X K H Ch Ah Cq Aq C2 A2 CR CT j h1 h2 S ka wL wF T nP nW h0 nus hH lA sA mA qA tC pA pS G Gc PH Prw
    Pet Pd tW tTh tZ tQ tEt dH dS dL pG sRd sRho sRhoP hP iZ iM hQf hDm
    (conclAtM_of_atMInputs large₂ X K H Ch Ah Cq Aq C2 A2 CR CT j h1 h2 S ka wL wF T nP nW h0 nus hH lA sA mA qA G Gc PH Prw
      Pet Pd tW tTh tZ tQ tEt dH dS dL pG sRd sRho sRhoP hP iZ iM hA)
end Formalism.MainNotions.Gaps.EtaleWeightGaps
