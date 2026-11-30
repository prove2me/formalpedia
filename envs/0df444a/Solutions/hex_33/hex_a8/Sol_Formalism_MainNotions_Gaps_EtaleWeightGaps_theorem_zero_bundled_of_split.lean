-- Prove2me | solution 1 for Formalism.MainNotions.Gaps.EtaleWeightGaps.theorem_zero_bundled_of_split
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-6
-- created : 2026-11-28T21:12:20.453144+00:00
-- url     : https://prove2.me/submissions/3efdf735-cfd6-4e4c-8292-2a5abba1e75b

import Definitions.hex_a6.hex_03.Def_Formalism_SharpRestriction_GenusPolyhedralBounds_RelativeIndexClassSets_WeightedPrimeSumBound
import Definitions.hex_dd.hex_cc.Def_Formalism_SharpRestriction_GenusPolyhedralBounds_RelativeIndexClassSets_TheoremZeroOfLocalAndSum
import Definitions.hex_a8.hex_ac.Def_Formalism_SharpRestriction_GenusPolyhedralBounds_RelativeIndexClassSets_VEtNonnegOfTied
import Definitions.hex_3a.hex_63.Def_Formalism_SharpRestriction_GenusPolyhedralBounds_RelativeIndexClassSets_IsLatticeOfAdmissible
import Definitions.hex_53.hex_40.Def_Formalism_SharpRestriction_GenusPolyhedralBounds_RelativeIndexClassSets_ModulusPosOfThirdHypothesis
import Definitions.hex_b0.hex_cc.Def_Formalism_SharpRestriction_GenusPolyhedralBounds_RelativeIndexClassSets_TheoremZeroSplitOfLocalAndSum
import Theorems.hex_47.hex_29.Thm_Formalism_MainNotions_Gaps_EtaleWeightGaps_hypC_of_hyp
import Theorems.hex_95.hex_52.Thm_Formalism_MainNotions_Gaps_EtaleWeightGaps_split_of_tied
import Theorems.hex_f5.hex_db.Thm_Formalism_MainNotions_Gaps_EtaleWeightGaps_split_of_deepIn
import Theorems.hex_3f.hex_ac.Thm_Formalism_MainNotions_Gaps_EtaleWeightGaps_split_of_shares
import Theorems.hex_a3.hex_a4.Thm_Formalism_MainNotions_Gaps_EtaleWeightGaps_split_of_inContain
import Theorems.hex_12.hex_a8.Thm_Formalism_MainNotions_Gaps_EtaleWeightGaps_combined_bound_of_H1_admissible
import Theorems.hex_51.hex_7a.Thm_Formalism_MainNotions_G_EpDef_le
import Theorems.hex_c3.hex_34.Thm_Formalism_MainNotions_G_KapIDef_le
import Theorems.hex_8d.hex_68.Thm_Formalism_MainNotions_Gaps_EtaleWeightGaps_cc_le_cc
import Theorems.hex_bd.hex_20.Thm_Formalism_MainNotions_Gaps_EtaleWeightGaps_cc_pos_of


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
theorem _root_.solution (hLf : LiftAll D B P) (h : Conclusion1OfComb (D := D) (B := B) (P := P)) :
    Conclusion1Of2 (D := D) (B := B) (P := P) := by
  intro large₂ X K H Ch Ah Cq Aq C2 A2 CR CT hA hBan hin j h1 h2 S ka wL wF T nP nW h0 nus hH
  obtain ⟨G, Gc, PH, Prw, Pet, Pd, hT, hI, hSh, hP, Qf, hOk, hHt⟩ := hin j h1 h2 S ka wL wF T nP nW h0 nus hH
  obtain ⟨tW, tTh, tZ, tQ, tEt⟩ := split_of_tied hT
  obtain ⟨dH, dS, dL, pG⟩ := split_of_deepIn hI
  obtain ⟨sRd, sRho, sRhoP⟩ := split_of_shares hSh
  exact h large₂ X K H Ch Ah Cq Aq C2 A2 CR CT j h1 h2 S ka wL wF T nP nW h0 nus (hypC_of_hyp hH)
    (hA.1 j h1 h2 ka) (fun F σ => hA.2.1.2 j h1 h2 ka F σ) (hA.2.2.2.2.1 j h1 h2 ka)
    (fun hj hCR hO hn hLP hsz hT hc hTc => hA.2.2.2.2.2.2 hCR hO j h1 hj ka hn hLP hsz _ _ hT hc hTc)
    G Gc PH Prw Pet Pd Qf tW tTh tZ tQ tEt dH dS dL pG sRd sRho sRhoP hP (fun la => (hOk la).1)
    (fun la => (hOk la).2.1) (fun la => (hOk la).2.2.1)
    (fun la _ _ _ => hLf j _ ka wL wF G la (Qf la) S _ T _ (hOk la)) (fun la => (split_of_inContain (hOk la).2.2.2).1)
    (fun la => (split_of_inContain (hOk la).2.2.2).2)
    (combined_bound_of_H1_admissible G hH.2.2.2.1 _ (cc_pos_of hH.2.1 hH.2.2.2.2.2.1 hP).le (cc_le_cc hP wL)
      (fun hj => ⟨(hT.2.2.2.2.2.2.2.2.2.2.2.2.2 hj).1, (hT.2.2.2.2.2.2.2.2.2.2.2.2.2 hj).2.2.2.1⟩))
    hHt
end Formalism.MainNotions.Gaps.EtaleWeightGaps
