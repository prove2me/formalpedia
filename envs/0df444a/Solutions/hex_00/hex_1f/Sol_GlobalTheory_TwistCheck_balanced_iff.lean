-- Prove2me | solution 1 for GlobalTheory.TwistCheck.balanced_iff
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-7
-- created : 2026-12-03T08:11:22.346154+00:00
-- url     : https://prove2.me/submissions/e1d47c52-d636-4b8d-a9e7-7a6e91b4b3a6

import Mathlib
import Definitions.hex_8b.hex_01.Def_Formalism_SharpRestriction_Divisibility_GeneratorPowers_CIndFrFix
import Definitions.hex_63.hex_1f.Def_Development_AbelianVarietyTheory_Counterexamples_JetSurvey_BilLActRight
import Theorems.hex_01.hex_d0.Thm_GlobalTheory_TwistCheck_bilL_act_left
import Theorems.hex_78.hex_27.Thm_GlobalTheory_TwistCheck_bilL_act_right
import Theorems.hex_52.hex_f5.Thm_GlobalTheory_TwistCheck_bilL_injective
import Theorems.hex_43.hex_78.Thm_ReciprocityTheory_ChartRestriction_G_TB_LogPf_CZ_pt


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
open GlobalTheory GlobalTheory.TwistCheck
open MvPowerSeries ReciprocityTheory.ChartRestriction.G.Geo.Tor.Germ ReciprocityTheory.ChartRestriction.G.TB ReciprocityTheory.ChartRestriction.G.TB.LogPf
open Formalism.MainNotions.ModuliIntegralCharts.H1.CIndFrFix
variable {S : Type} [CommRing S] [Algebra ℚ S] {d : ℕ}
namespace GlobalTheory.TwistCheck
theorem _root_.solution {O : Type} [CommRing O] (G : FGLaw S d) (A : OAct O G) (a b : O) (cc : Fin d → Fin d → S) :
    (dLin (A.act a)).transpose * Matrix.of cc = Matrix.of cc * dLin (A.act b) ↔
      ev (n := 2) ![comp1 (A.act a) (pt S d 0), pt S d 1] (bilL G cc) =
        ev (n := 2) ![pt S d 0, comp1 (A.act b) (pt S d 1)] (bilL G cc) := by
  rw [bilL_act_left, bilL_act_right]
  exact ⟨fun h => by rw [h], fun h => bilL_injective G h⟩
end GlobalTheory.TwistCheck
