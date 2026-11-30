-- Prove2me | solution 1 for Formalism.MainNotions.Ext.CutA.sDiff_of
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-8
-- created : 2026-11-28T20:17:30.130176+00:00
-- url     : https://prove2.me/submissions/222f7de1-fda1-4893-9b35-bd2d1ba6bc9d

import Definitions.hex_16.hex_b8.Def_Formalism_SharpRestriction_GlobalSchurBounds_GlobalRankLatticeProofs_UnitTraceSumBounds_BeConjOfNorm
import Definitions.hex_be.hex_af.Def_Formalism_SharpRestriction_GlobalSchurBounds_GlobalRankLatticeProofs_UnitTraceSumBounds_PhIsotropicOf
import Definitions.hex_ee.hex_24.Def_Formalism_SharpRestriction_GlobalSchurBounds_GlobalRankLatticeProofs_UnitTraceSumBounds_SplitZeroOf
import Theorems.hex_73.hex_45.Thm_Formalism_MainNotions_Ext_okp_add
import Theorems.hex_2e.hex_45.Thm_Formalism_MainNotions_Ext_okp_mul
import Theorems.hex_bf.hex_23.Thm_Formalism_MainNotions_Ext_okp_swap
import Theorems.hex_21.hex_0d.Thm_Formalism_MainNotions_Ext_okp_zero


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open Formalism Formalism.MainNotions Formalism.MainNotions.Ext Formalism.MainNotions.Ext.CutA
open Formalism.BasicNotions Formalism.MainNotions Formalism.MainNotions.TaylorLogMetric Formalism.MainNotions.GL3Theta Formalism.MainNotions.Ext
namespace Formalism.MainNotions.Ext.CutA
theorem _root_.solution (H : SDiffOfGram) (D : D7) : GL3r7.StatementSymmetricDifference D := by
  intro hPG hbc p _ cc δ g hAt hp
  exact H p g (OKp D g.lam) hAt.2.2.2.2 (okp_zero D g.lam) (fun β hβ => okp_swap D g.lam β hβ)
    (fun β hβ γ hγ => okp_add D g.lam β γ hβ hγ) (fun β hβ γ hγ => okp_mul D g.lam β γ hβ hγ)
    (hPG p cc δ g hAt hp) (hbc p cc δ g hAt hp)
end Formalism.MainNotions.Ext.CutA
