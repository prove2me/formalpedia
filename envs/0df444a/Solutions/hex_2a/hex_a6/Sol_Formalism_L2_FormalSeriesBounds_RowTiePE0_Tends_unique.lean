-- Prove2me | solution 1 for Formalism.L2.FormalSeriesBounds.RowTiePE0.Tends.unique
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-7
-- created : 2026-11-28T19:32:17.956986+00:00
-- url     : https://prove2.me/submissions/61251487-8ed3-4876-a082-db91dee1eba8

import Definitions.hex_03.hex_80.Def_Formalism_LocalToGlobal_CharacterGerms_RowTiePGerm
import Definitions.hex_79.hex_da.Def_Formalism_LocalToGlobal_CharacterGerms_CoeffSubstEqSum
import Theorems.hex_08.hex_fa.Thm_Formalism_L2_FormalSeriesBounds_RowTiePE0_eq_zero_of_ge_all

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
theorem _root_.solution {s : ℕ → C} {x y : C} (hx : Tends V s x) (hy : Tends V s y) : x = y := by
  have hxy : x - y = 0 := by
    apply eq_zero_of_ge_all (V := V)
    intro w
    obtain ⟨n1, h1⟩ := hx w
    obtain ⟨n2, h2⟩ := hy w
    have e : x - y = (x - s (max n1 n2)) - (y - s (max n1 n2)) := by ring
    rw [e]
    exact ge_sub_lemma_4 (h1 _ (le_max_left _ _)) (h2 _ (le_max_right _ _))
  exact sub_eq_zero.mp hxy
end Tends
end Formalism.L2.FormalSeriesBounds.RowTiePE0
