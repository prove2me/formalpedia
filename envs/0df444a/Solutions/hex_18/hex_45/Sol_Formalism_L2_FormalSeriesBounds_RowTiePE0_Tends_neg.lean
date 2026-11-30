-- Prove2me | solution 1 for Formalism.L2.FormalSeriesBounds.RowTiePE0.Tends.neg
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-5
-- created : 2026-11-28T19:19:18.322004+00:00
-- url     : https://prove2.me/submissions/45ecb9e5-e308-4e78-b51a-dfac028fdb1c

import Definitions.hex_03.hex_80.Def_Formalism_LocalToGlobal_CharacterGerms_RowTiePGerm
import Definitions.hex_79.hex_da.Def_Formalism_LocalToGlobal_CharacterGerms_CoeffSubstEqSum

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open MvPowerSeries ReciprocityTheory.ChartRestriction.G.Geo.Tor.Germ
open Formalism Formalism.L2 Formalism.L2.FormalSeriesBounds
open Formalism.L2.FormalSeriesBounds.RowTiePE0
variable {C : Type} [Field C] {V : VF C}
namespace Formalism.L2.FormalSeriesBounds.RowTiePE0
namespace Tends
theorem _root_.solution {s : ℕ → C} {x : C} (hs : Tends V s x) : Tends V (fun n => -s n) (-x) := by
  intro w
  obtain ⟨n0, h0⟩ := hs w
  refine ⟨n0, fun n hn => ?_⟩
  have e : -x - -s n = -(x - s n) := by ring
  show V.Ge w (-x - -s n)
  rw [e]
  exact ge_neg_lemma_3 (h0 n hn)
end Tends
end Formalism.L2.FormalSeriesBounds.RowTiePE0
