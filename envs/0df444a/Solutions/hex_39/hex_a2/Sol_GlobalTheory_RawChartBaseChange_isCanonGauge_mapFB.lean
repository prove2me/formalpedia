-- Prove2me | solution 1 for GlobalTheory.RawChartBaseChange.isCanonGauge_mapFB
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-2
-- created : 2026-11-28T14:25:19.513921+00:00
-- url     : https://prove2.me/submissions/d603d0f0-aec5-49ce-b5bc-1a5373b6a142

import Mathlib
import Definitions.hex_18.hex_dd.Def_Formalism_LocalToGlobal_ProjectiveLattices_ThShort
import Definitions.hex_a9.hex_40.Def_Formalism_SharpRestriction_Divisibility_GeneratorPowers_CIndBC
import Definitions.hex_05.hex_5e.Def_Formalism_SharpRestriction_Divisibility_GeneratorPowers_ThExprUniqOfChartIndep2
import Definitions.hex_39.hex_12.Def_Formalism_SharpRestriction_Divisibility_GeneratorPowers_GermCut
import Definitions.hex_0f.hex_30.Def_Formalism_SharpRestriction_Divisibility_GeneratorPowers_FBMapPf
import Definitions.hex_3c.hex_ea.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_ExtensionDescent_SecBaseChangeAnySt
import Definitions.hex_b4.hex_3b.Def_Development_AbelianVarietyTheory_Proofs_FormalGroupCharts_CanonGaugeNabValBaseChange
import Definitions.hex_1a.hex_b6.Def_Development_AbelianVarietyTheory_Proofs_CuspFormEvaluations_IsRawChartBaseChangeJetPointsStatement
import Definitions.hex_1d.hex_f8.Def_Development_AbelianVarietyTheory_Proofs_CuspFormEvaluations_ExistsRawChartFramesBaseChangeStatement
import Definitions.hex_ea.hex_ee.Def_Development_AbelianVarietyTheory_Proofs_CuspFormEvaluations_IsFrameRawChartBaseChangeStatement
import Definitions.hex_01.hex_f0.Def_Development_AbelianVarietyTheory_Proofs_CuspFormEvaluations_RawChartBaseChangeRigGermStatement
import Definitions.hex_76.hex_53.Def_Development_AbelianVarietyTheory_Proofs_CuspFormEvaluations_RawChartFormalBiextensionBaseChange
import Theorems.hex_5d.hex_91.Thm_GlobalTheory_GaugeBaseChange_isCanonGauge_map


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
set_option autoImplicit false
open AlgebraicGeometry CategoryTheory Limits MonoidalCategory CartesianMonoidalCategory MonObj NumberField
open ReciprocityTheory.ChartRestriction.G ReciprocityTheory.ChartRestriction.G.Semi ReciprocityTheory.ChartRestriction.G.Out ReciprocityTheory.ChartRestriction.G.Geo.Tor Formalism.L2.Pj Formalism.MainNotions.ModuliIntegralCharts.H1
attribute [local instance] Over.cartesianMonoidalCategory
open GlobalTheory GlobalTheory.RawChartBaseChange
namespace GlobalTheory.RawChartBaseChange
theorem _root_.solution {S S' : Type} [CommRing S] [Algebra ℚ S] [CommRing S'] [Algebra ℚ S']
    (ψ : S →+* S') {d : ℕ} {O : Type} [CommRing O] [StarRing O] (B : Germ.FB S d O)
    (h : Germ.PS S 2 d) (hh : B.IsCanonGauge S h) :
    (FBMap.mapFB ψ B).IsCanonGauge S' (MvPowerSeries.map ψ h) := by
  letI : Algebra S S' := ψ.toAlgebra
  have H : B.IsCanonGauge S' (MvPowerSeries.map ψ h) :=
    GaugeBaseChange.isCanonGauge_map B (Algebra.ofId S S') hh
  have hK : ∀ {n : ℕ} (f : Germ.PS S n d),
      Germ.FB.toK S' (MvPowerSeries.map ψ f : Germ.PS S' n d) = Germ.FB.toK S' f := by
    intro n f
    ext m
    rfl
  have hF : (FBMap.mapFB ψ B).FK S' = B.FK S' := funext fun i => hK (B.G.F i)
  have hA : ∀ a, (FBMap.mapFB ψ B).actK S' a = B.actK S' a :=
    fun a => funext fun i => hK (B.A.act a i)
  refine ⟨H.ax0, H.ax1, ?_, ?_, ?_, fun a => ?_⟩
  · rw [hF]; exact (hK B.ph1).trans H.ph1
  · rw [hF]; exact (hK B.ph2).trans H.ph2
  · exact (hK B.sy).trans H.sy
  · rw [hA, hA]; exact (hK (B.ad a)).trans (H.ad a)
end GlobalTheory.RawChartBaseChange
