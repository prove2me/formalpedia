-- Prove2me | solution 1 for Formalism.MainNotions.ColumnSystems.Pf.closed_of_rests
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-7
-- created : 2026-11-28T20:30:52.443528+00:00
-- url     : https://prove2.me/submissions/3a5742f6-1459-4d73-bfc3-a3601ec50bb7

import Definitions.hex_d3.hex_9f.Def_Formalism_SharpRestriction_GrowthBounds_BinomialRatio_Transported
import Definitions.hex_5a.hex_29.Def_Formalism_SharpRestriction_GrowthBounds_BinomialRatio_FamilyFourthBound
import Theorems.hex_cf.hex_a4.Thm_Formalism_BasicNotions_Loc_GoodCoef_mono
import Theorems.hex_3c.hex_f5.Thm_Formalism_MainNotions_ColumnSystems_Closed_mono
import Theorems.hex_fc.hex_65.Thm_Formalism_MainNotions_ColumnSystems_ExtendedDigitRankBound_toDigitRankBound
import Theorems.hex_71.hex_69.Thm_Formalism_MainNotions_ColumnSystems_InWin_mono
import Theorems.hex_30.hex_f2.Thm_Formalism_MainNotions_ColumnSystems_Pf_TransportedAlt_and
import Theorems.hex_72.hex_26.Thm_Formalism_MainNotions_ColumnSystems_Pf_TransportedAlt_mono
import Theorems.hex_90.hex_90.Thm_Formalism_MainNotions_ColumnSystems_Pf_closed_of_thr
import Theorems.hex_32.hex_94.Thm_Formalism_MainNotions_ColumnSystems_RootMultiplicityTwo_toExtendedDigitRankBound


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open Formalism Formalism.MainNotions Formalism.MainNotions.ColumnSystems Formalism.MainNotions.ColumnSystems.Pf
open Formalism.MainNotions.G
namespace Formalism.MainNotions.ColumnSystems.Pf
theorem _root_.solution {D : Formalism.BasicNotions.D7} (h3 : FamilyFifthBound D) (hF : RestFree D) (hA1 : RemainderSegmentBoundFirst D) (h2 : FamilyFourthBound D)
    (hA3 : RemainderSegmentBoundThird D) (hR : RootMultiplicityTwoBeyond D) (hA2 : RemainderSegmentBoundSecond D) (hE : RestExt D) : Closed (ExtendedAllConclusions D) := by
  apply closed_of_thr
  refine TransportedAlt.mono ?_ ((((((hF.and hA1).and h2).and hA3).and hR).and hA2).and hE)
  rintro C0 CYb Cde Ck CD Cb CE1 CE2 Cm Cc ⟨⟨⟨⟨⟨⟨f, a1⟩, k2⟩, ⟨Ct0, hCt0, a3⟩⟩, r2⟩, ⟨Ck0, hCk0, a2⟩⟩,
    ⟨Ck1, Ct1, hCk1, hCt1, e⟩⟩
  obtain ⟨Cs, hCs, k2⟩ := k2 (max Ck0 Ck1) (lt_max_of_lt_left hCk0)
  refine ⟨max Ck0 Ck1, max Ct0 Ct1, Cs, lt_max_of_lt_left hCk0, lt_max_of_lt_left hCt0, hCs, ?_⟩
  exact ⟨e _ _ (le_max_right _ _) (le_max_right _ _), k2, h3 _ _ _, r2.toExtendedDigitRankBound.toDigitRankBound, a1, a2 _ (le_max_left _ _),
    a3 _ (le_max_left _ _), r2.toExtendedDigitRankBound, r2, f⟩
end Formalism.MainNotions.ColumnSystems.Pf
