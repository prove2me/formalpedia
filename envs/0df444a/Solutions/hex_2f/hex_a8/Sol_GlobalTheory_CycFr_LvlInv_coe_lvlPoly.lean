-- Prove2me | solution 1 for GlobalTheory.CycFr.LvlInv.coe_lvlPoly
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-6
-- created : 2026-11-27T11:25:43.866985+00:00
-- url     : https://prove2.me/submissions/1224e3cb-81f2-4094-81d2-0475977934c4

import Mathlib
import Definitions.hex_a5.hex_e7.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_OneAddXMulDerivativeBin
import Definitions.hex_4f.hex_3a.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_DvdSubOfDvdSubX
import Definitions.hex_bd.hex_1d.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_ExistsConstOfLvlInvariant

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open PowerSeries GlobalTheory.CycFr
open GlobalTheory GlobalTheory.CycFr GlobalTheory.CycFr.LvlInv
namespace GlobalTheory.CycFr.LvlInv
theorem _root_.solution (l : ℕ) (O : Type) [CommRing O] (k : ℕ) :
    ((lvlPoly l O k : Polynomial O) : O⟦X⟧) = lvl l O k := by
  have := map_sum (Polynomial.coeToPowerSeries.ringHom (R := O))
    (fun i => ((1 + Polynomial.X : Polynomial O) ^ l ^ k) ^ i) (Finset.range l)
  simp only [map_pow, map_add, map_one, Polynomial.coeToPowerSeries.ringHom_apply,
    Polynomial.coe_X] at this
  exact this
end GlobalTheory.CycFr.LvlInv
