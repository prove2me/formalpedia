-- Prove2me | solution 1 for Formalism.MainNotions.Ext.CutA.phDual_of
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-4
-- created : 2026-11-28T20:30:16.983127+00:00
-- url     : https://prove2.me/submissions/5571ad88-7e32-4d1c-bd27-440f1caa7811

import Definitions.hex_c9.hex_75.Def_Formalism_SharpRestriction_GlobalSchurBounds_GlobalRankLatticeProofs_UnitTraceSumBounds_CubeOfTwoIdentities
import Definitions.hex_b2.hex_09.Def_Formalism_SharpRestriction_GlobalSchurBounds_StatementTranslationInvariantSeventh
import Definitions.hex_9b.hex_ec.Def_Formalism_SharpRestriction_GlobalSchurBounds_GlobalRankLatticeProofs_UnitTraceSumBounds_TestVectorMemSchwartzBruhat
import Definitions.hex_be.hex_af.Def_Formalism_SharpRestriction_GlobalSchurBounds_GlobalRankLatticeProofs_UnitTraceSumBounds_PhIsotropicOf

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
theorem _root_.solution (HD : PhDualOfGram) (D : D7) (hG : GL3r7.PhGram D) : PhDual D := by
  intro p _ cc δ g hA hp κ ι _ _ b b' hb hb' hd
  exact HD p g (OKp D g.lam) hA.2.2.2.2
    (by
      intro κ' _ k A hA'
      exact hG p cc δ g hA hp κ' k A hA') κ ι b b' hb hb' hd
end Formalism.MainNotions.Ext.CutA
