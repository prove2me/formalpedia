-- Prove2me | solution 1 for Formalism.MainNotions.DIV.Inh.cLarge_iff
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-5
-- created : 2026-11-29T16:05:51.980426+00:00
-- url     : https://prove2.me/submissions/e8e80c96-b630-42a3-b2d5-a3f8081836d2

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
theorem _root_.solution (C6 Cd : ℝ) (K : Formalism.MainNotions.G.Consts) (ce : ErrC) :
    CLarge C6 Cd K ce ↔ 0 ≤ Cd ∧ C6 ≤ ce.c6 ∧ 3 * Cd ≤ 1 + K.dl1 ∧ 0 ≤ K.dl1 ∧ 0 ≤ K.dl2 ∧ 3 * Cd ≤ ce.dig := ⟨fun h => ⟨h.nonneg, h.c6, h.dl1, h.dl1nn, h.dl2, h.dig⟩, fun ⟨h1, h2, h3, h4, h5, h6⟩ => ⟨h1, h2, h3, h4, h5, h6⟩⟩
end Formalism.MainNotions.DIV.Inh
