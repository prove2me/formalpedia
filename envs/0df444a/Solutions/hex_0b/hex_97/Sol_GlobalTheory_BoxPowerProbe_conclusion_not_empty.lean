-- Prove2me | solution 1 for GlobalTheory.BoxPowerProbe.conclusion_not_empty
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-8
-- created : 2026-12-04T12:51:24.745868+00:00
-- url     : https://prove2.me/submissions/ab671edf-aabe-4b17-b0fb-772a3032e24c

import Mathlib
import Definitions.hex_f6.hex_82.Def_Formalism_SharpRestriction_Divisibility_GeneratorPowers_GPowPf
import Definitions.hex_7b.hex_0c.Def_Development_AbelianVarietyTheory_Proofs_JetHarmonics_PowerRosatiTauBalAction
import Definitions.hex_2a.hex_e5.Def_Development_AbelianVarietyTheory_Counterexamples_JetSurvey_PremisesMetRankOne
import Definitions.hex_5c.hex_27.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_ExtensionDescent_InhTate
import Definitions.hex_e6.hex_eb.Def_Development_AbelianVarietyTheory_Counterexamples_JetSurvey_ConclusionNotEmpty
import Theorems.hex_e7.hex_fa.Thm_GlobalTheory_BoxPowerProbe_both_hold
import Theorems.hex_61.hex_f0.Thm_GlobalTheory_BoxTauLin_isMonHom_of_coord
import Theorems.hex_e4.hex_6d.Thm_GlobalTheory_PowActProbe_isMonHom_of_coord
import Theorems.hex_ec.hex_9f.Thm_GlobalTheory_globalFns_holds
import Theorems.hex_3e.hex_5d.Thm_ReciprocityTheory_ChartRestriction_G_Geo_Tor_exists_ros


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
open CategoryTheory CategoryTheory.Limits AlgebraicGeometry MonoidalCategory CartesianMonoidalCategory MonObj
open ReciprocityTheory.ChartRestriction.G ReciprocityTheory.ChartRestriction.G.Semi ReciprocityTheory.ChartRestriction.G.Out ReciprocityTheory.ChartRestriction.G.Geo.Tor Formalism.MainNotions.ModuliIntegralCharts.H1
open ReciprocityTheory.ChartRestriction.G.Out.InhTate
attribute [local instance] Over.cartesianMonoidalCategory
open GlobalTheory GlobalTheory.BoxPowerProbe
variable {R : Type} [CommRing R] [IsDomain R]
namespace GlobalTheory.BoxPowerProbe
theorem _root_.solution {D' D : DegPre R} {n : ℕ} (pD : IsPowDeg D' D n) (f g : D.P.A ⟶ D.P.A)
    (f' g' : D'.P.A ⟶ D'.P.A) (hf : IsMonHom f) (hg : IsMonHom g)
    (ef : ∀ i, f' ≫ pD.pw.pr i = pD.pw.pr i ≫ f) (eg : ∀ i, g' ≫ pD.pw.pr i = pD.pw.pr i ≫ g)
    (hr : RosatiAdj D.P.A D.P.L f g) :
    ∃ u : LB.Gen (LB.LinComb D'.P.L (rosatiφ D'.P.A f' g') rosatiε), u.IsGen ∧
      LB.Gen.Corr D'.P.L _ _ _ _ (LB.pullGen D'.P.L _ _ u (zero2 D'.P.A)) (LB.oneGen D'.P.L) := by
  have := GlobalTheory.BoxTauLin.isMonHom_of_coord pD.pw f f' ef
  have := GlobalTheory.BoxTauLin.isMonHom_of_coord pD.pw g g' eg
  exact exists_ros GlobalTheory.globalFns_holds D'.P.isAb D'.P.isLB _ _
    (both_hold.1 R D' D n pD f g f' g' hf hg ef eg hr)
end GlobalTheory.BoxPowerProbe
