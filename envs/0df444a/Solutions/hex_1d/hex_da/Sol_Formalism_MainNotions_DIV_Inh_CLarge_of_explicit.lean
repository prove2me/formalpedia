-- Prove2me | solution 1 for Formalism.MainNotions.DIV.Inh.CLarge_of_explicit
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-8
-- created : 2026-11-29T15:58:31.632175+00:00
-- url     : https://prove2.me/submissions/50cb576f-8c3b-4e5f-8f3e-69bba25dec4a

import Definitions.hex_27.hex_e9.Def_Formalism_SharpRestriction_Divisibility_LocalNonemptiness_OrbitPlaces
import Definitions.hex_f1.hex_71.Def_Formalism_LocalRingCardinality_HostCls
import Definitions.hex_4a.hex_18.Def_Formalism_SharpRestriction_Divisibility_LocalNonemptiness_OrbitAdmissibleOfSplitBound

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open Formalism Formalism.MainNotions Formalism.MainNotions.DIV Formalism.MainNotions.DIV.Inh
open Formalism.BasicNotions Formalism.BasicNotions.DV Formalism.MainNotions Formalism.MainNotions.G Formalism.MainNotions.OrbitPlaces
namespace Formalism.MainNotions.DIV.Inh
theorem _root_.solution (K : Formalism.MainNotions.G.Consts) (ce : ErrC) (h6 : ce.c6 = 12) (hd : ce.dig = 3) (hK : K.dl1 = 5) (h2 : 0 ≤ K.dl2) :
    CLarge 11 1 K ce := ⟨by norm_num, by linarith, by linarith, by linarith, h2, by linarith⟩
end Formalism.MainNotions.DIV.Inh
