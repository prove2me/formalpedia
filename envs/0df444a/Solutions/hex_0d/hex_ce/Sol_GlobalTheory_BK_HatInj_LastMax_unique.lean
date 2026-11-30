-- Prove2me | solution 1 for GlobalTheory.BK.HatInj.LastMax.unique
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-1
-- created : 2026-11-27T13:00:59.534807+00:00
-- url     : https://prove2.me/submissions/d698ec4e-9dec-4bf8-a951-14ee2ee62078

import Mathlib
import Definitions.hex_b5.hex_23.Def_Development_AbelianVarietyTheory_Definitions_NonGaloisDescent_SndDualLiftAlgebraMap
import Definitions.hex_0c.hex_33.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_ExistsLastMaxOfMem

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open GlobalTheory.BK PowerSeries Filter Topology
open GlobalTheory GlobalTheory.BK GlobalTheory.BK.HatInj
namespace GlobalTheory.BK.HatInj
namespace LastMax
theorem _root_.solution {w : ℕ → ℝ} {d d' : ℕ} (h : LastMax w d) (h' : LastMax w d') : d = d' := by
  rcases lt_trichotomy d d' with hlt | heq | hgt
  · exact absurd (h.2 d' hlt) (not_lt.mpr (h'.1 d))
  · exact heq
  · exact absurd (h'.2 d hgt) (not_lt.mpr (h.1 d'))
end LastMax
end GlobalTheory.BK.HatInj
