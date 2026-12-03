-- Prove2me | solution 1 for GlobalTheory.FBDescent.map_tower
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-5
-- created : 2026-12-03T07:46:00.698322+00:00
-- url     : https://prove2.me/submissions/bea95d6e-e414-4279-9549-6d6beb052014

import Mathlib
import Definitions.hex_fc.hex_2e.Def_Development_AbelianVarietyTheory_Definitions_Jets_JetsOnCopiesCompatibleFrames
import Definitions.hex_ba.hex_ca.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_ExtensionDescent_UnifUniqSt
import Definitions.hex_5e.hex_7d.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_DiscreteValuationRings_TwistBCPf
import Definitions.hex_fa.hex_05.Def_Development_AbelianVarietyTheory_Proofs_FormalGroupCharts_ExistsFormalBiextMap
import Definitions.hex_b4.hex_3b.Def_Development_AbelianVarietyTheory_Proofs_FormalGroupCharts_CanonGaugeNabValBaseChange
import Definitions.hex_b1.hex_fc.Def_Development_AbelianVarietyTheory_Proofs_JetHarmonics_IntegralChartFormalBiext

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
open GlobalTheory GlobalTheory.FBDescent
open MvPowerSeries ReciprocityTheory.ChartRestriction.G.Geo.Tor.Germ GlobalTheory.FBMap
variable {R k : Type} [CommRing R] [CommRing k] {f : R →+* k} {d : ℕ}
variable {O : Type} [CommRing O]
namespace GlobalTheory.FBDescent
theorem _root_.solution {F : Type} [CommRing F] [Algebra R k] [Algebra k F] [Algebra R F] [IsScalarTower R k F]
    {σ : Type} (g : MvPowerSeries σ R) :
    MvPowerSeries.map (algebraMap R F) g =
      MvPowerSeries.map (algebraMap k F) (MvPowerSeries.map (algebraMap R k) g) := by
  ext m
  simp only [coeff_map]
  exact IsScalarTower.algebraMap_apply R k F _
end GlobalTheory.FBDescent
