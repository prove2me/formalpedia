-- Prove2me | solution 1 for Formalism.MainNotions.ColumnSystems.Pf.restLiftVec_of
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-2
-- created : 2026-11-28T20:35:49.82847+00:00
-- url     : https://prove2.me/submissions/423cf644-3a5e-4c9d-9c3f-dbd554943b81

import Definitions.hex_a5.hex_ab.Def_Formalism_SharpRestriction_GrowthBounds_BinomialRatio_FactorsOfPerturb
import Definitions.hex_e0.hex_fa.Def_Formalism_SharpRestriction_GrowthBounds_BinomialRatio_PairLift
import Theorems.hex_1f.hex_b8.Thm_Formalism_MainNotions_ColumnSystems_Pf_liftVecAt_of
import Theorems.hex_cf.hex_a4.Thm_Formalism_BasicNotions_Loc_GoodCoef_mono
import Theorems.hex_3c.hex_f5.Thm_Formalism_MainNotions_ColumnSystems_Closed_mono
import Theorems.hex_71.hex_69.Thm_Formalism_MainNotions_ColumnSystems_InWin_mono
import Theorems.hex_30.hex_f2.Thm_Formalism_MainNotions_ColumnSystems_Pf_TransportedAlt_and
import Theorems.hex_72.hex_26.Thm_Formalism_MainNotions_ColumnSystems_Pf_TransportedAlt_mono
import Theorems.hex_f9.hex_fa.Thm_Formalism_MainNotions_ColumnSystems_Pf_thr_std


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
open Formalism.MainNotions.G Formalism.MainNotions.G.GLWeightTheory
namespace Formalism.MainNotions.ColumnSystems.Pf
theorem _root_.solution (h : RestPairLift) : RestLiftVec := by
  unfold RestPairLift at h
  unfold RestLiftVec
  refine TransportedAlt.mono ?_ (TransportedAlt.and thr_std h)
  intro C0 CYb Cde Ck CD Cb CE1 CE2 Cm Cc hh
  obtain ⟨⟨_, hstd⟩, Ct0, hCt0, hall⟩ := hh
  exact ⟨Ct0, hCt0, fun Ct hCt => liftVecAt_of hstd (hall Ct hCt)⟩
end Formalism.MainNotions.ColumnSystems.Pf
