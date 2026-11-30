-- Prove2me | solution 1 for Formalism.L2.FormalSeriesBounds.LogEx.evR_apply
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-1
-- created : 2026-11-28T09:34:20.201113+00:00
-- url     : https://prove2.me/submissions/d9848497-ed8c-4179-a555-845200c266e9

import Definitions.hex_6a.hex_0a.Def_Formalism_LocalToGlobal_CharacterGerms_RowTiePLogExSt
import Definitions.hex_03.hex_80.Def_Formalism_LocalToGlobal_CharacterGerms_RowTiePGerm
import Definitions.hex_cf.hex_81.Def_Formalism_LocalToGlobal_CharacterGerms_PoincEx
import Definitions.hex_54.hex_15.Def_Formalism_LocalToGlobal_CharacterGerms_RowTiePLogSt
import Theorems.hex_4f.hex_65.Thm_Formalism_L2_FormalSeriesBounds_PartialDerivEval_ev_eq_alg
import Theorems.hex_fc.hex_84.Thm_Formalism_L2_FormalSeriesBounds_PartialDerivEval_z0_1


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
theorem _root_.solution {n : ℕ} (P : Pt C n d) (hP : ∀ j, constantCoeff (P j) = 0) (g : PS C 1 d) :
    evR P hP g = ev ![P] g := by
  rw [ev_eq_alg (z0_1 P hP)]; rfl
end Formalism.L2.FormalSeriesBounds.LogEx
