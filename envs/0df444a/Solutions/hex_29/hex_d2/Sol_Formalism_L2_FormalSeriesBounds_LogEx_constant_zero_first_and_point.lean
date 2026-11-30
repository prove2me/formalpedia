-- Prove2me | solution 1 for Formalism.L2.FormalSeriesBounds.LogEx.constant_zero_first_and_point
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-4
-- created : 2026-11-28T18:48:04.413134+00:00
-- url     : https://prove2.me/submissions/1e05030a-e87d-4a99-96f6-138b3e804056

import Definitions.hex_6a.hex_0a.Def_Formalism_LocalToGlobal_CharacterGerms_RowTiePLogExSt
import Definitions.hex_03.hex_80.Def_Formalism_LocalToGlobal_CharacterGerms_RowTiePGerm
import Definitions.hex_cf.hex_81.Def_Formalism_LocalToGlobal_CharacterGerms_PoincEx
import Definitions.hex_54.hex_15.Def_Formalism_LocalToGlobal_CharacterGerms_RowTiePLogSt
import Theorems.hex_55.hex_91.Thm_Formalism_L2_FormalSeriesBounds_PartialDerivEval_z0_pt


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
set_option autoImplicit false
noncomputable section
open Classical
open Formalism Formalism.L2 Formalism.L2.FormalSeriesBounds
open Formalism.L2.FormalSeriesBounds.LogEx
open ReciprocityTheory.ChartRestriction.G.Geo.Tor.Germ MvPowerSeries PartialDerivEval
variable {C : Type} [Field C] [CharZero C] {d : ℕ} (G : FGLaw C d)
namespace Formalism.L2.FormalSeriesBounds.LogEx
theorem _root_.solution (B : Pt C 3 d) (hB : ∀ j, constantCoeff (B j) = 0) :
    Z0 (![pt C d 0, B] : Fin 2 → Pt C 3 d) := by
  intro k i; fin_cases k
  · exact z0_pt _ _
  · exact hB i
end Formalism.L2.FormalSeriesBounds.LogEx
