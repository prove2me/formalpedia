-- Prove2me | solution 1 for Formalism.MainNotions.ModuliIntegralCharts.H1.ExpGauge.expGaugeOf_of
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-5
-- created : 2026-11-28T21:53:36.344244+00:00
-- url     : https://prove2.me/submissions/8ceac1a2-d3ba-4d73-ba28-66ca5bba9ce9

import Definitions.hex_8d.hex_86.Def_Formalism_SharpRestriction_Divisibility_GeneratorPowers_ExpTie
import Definitions.hex_77.hex_20.Def_Formalism_SharpRestriction_Divisibility_GeneratorPowers_CocChart
import Definitions.hex_7f.hex_bd.Def_Formalism_SharpRestriction_Divisibility_GeneratorPowers_SubstCoeRename
import Definitions.hex_9d.hex_a4.Def_Formalism_SharpRestriction_Divisibility_GeneratorPowers_PhTwoValHolds
import Definitions.hex_3f.hex_e0.Def_Formalism_SharpRestriction_Divisibility_GeneratorPowers_ExpGJAd
import Definitions.hex_6b.hex_13.Def_Formalism_SharpRestriction_Divisibility_GeneratorPowers_ExpGUPf
import Definitions.hex_f6.hex_31.Def_Formalism_SharpRestriction_Divisibility_GeneratorPowers_ExpGOPf
import Definitions.hex_c8.hex_ee.Def_Formalism_SharpRestriction_Divisibility_GeneratorPowers_ExpActOf
import Definitions.hex_98.hex_ed.Def_Formalism_SharpRestriction_Divisibility_GeneratorPowers_ExpGauge
import Theorems.hex_f5.hex_1e.Thm_Formalism_MainNotions_ModuliIntegralCharts_H1_ExpGA_exists_eG
import Theorems.hex_f4.hex_f0.Thm_Formalism_MainNotions_ModuliIntegralCharts_H1_ExpGB_rig_eG
import Theorems.hex_8e.hex_d6.Thm_Formalism_MainNotions_ModuliIntegralCharts_H1_ExpGB_trunc_eG
import Theorems.hex_e8.hex_42.Thm_Formalism_MainNotions_ModuliIntegralCharts_H1_ExpGD_exists_adRel
import Theorems.hex_42.hex_5a.Thm_Formalism_MainNotions_ModuliIntegralCharts_H1_ExpGE_exists_beta
import Theorems.hex_7f.hex_11.Thm_Formalism_MainNotions_ModuliIntegralCharts_H1_ExpGJPh1_phOneVal_holds
import Theorems.hex_87.hex_8e.Thm_Formalism_MainNotions_ModuliIntegralCharts_H1_ExpGJ_adVal
import Theorems.hex_3d.hex_4e.Thm_Formalism_MainNotions_ModuliIntegralCharts_H1_ExpGJ_phTwoVal_holds
import Theorems.hex_08.hex_a0.Thm_Formalism_MainNotions_ModuliIntegralCharts_H1_ExpGL_coc_chart
import Theorems.hex_6d.hex_19.Thm_Formalism_MainNotions_ModuliIntegralCharts_H1_ExpGO_bqOrigin
import Theorems.hex_fe.hex_35.Thm_Formalism_MainNotions_ModuliIntegralCharts_H1_ExpGU_unitId
import Theorems.hex_bd.hex_93.Thm_Formalism_MainNotions_ModuliIntegralCharts_H1_FBIdAd_hA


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
open Formalism Formalism.MainNotions Formalism.MainNotions.ModuliIntegralCharts Formalism.MainNotions.ModuliIntegralCharts.H1 Formalism.MainNotions.ModuliIntegralCharts.H1.ExpGauge
open AlgebraicGeometry CategoryTheory Limits NumberField
open ReciprocityTheory.ChartRestriction.G ReciprocityTheory.ChartRestriction.G.Semi ReciprocityTheory.ChartRestriction.G.Out ReciprocityTheory.ChartRestriction.G.Geo.Tor Formalism.L2.Pj
namespace Formalism.MainNotions.ModuliIntegralCharts.H1.ExpGauge
theorem _root_.solution (hA : ExpActOfSt) : ExpGaugeOfSt := by
  intro E _ _ _ H Dw l Xo c _ hs S _ _ _ y C htr φ hφ hx
  have hact : ∀ (a : 𝓞 E) (j : Fin C.d), MvPowerSeries.subst (fun p : Fin 1 × Fin C.d => φ p.2) (C.B.A.act a j) =
      MvPowerSeries.subst (ExpGU.actPS (Dw := Dw) c a) (φ j) := hA E H Dw l Xo c S y C φ hφ
  obtain ⟨τ, u, _, hτc, hu, hgen, hof⟩ := ExpGA.exists_eG C φ hφ.const
  refine ⟨ExpGA.eG C φ τ u, ⟨hgen, fun m => ExpGB.trunc_eG C htr φ τ u hτc hu m,
    ExpGB.rig_eG C φ hφ.const τ u hτc hu, fun a => ?_⟩, hof⟩
  have hbb : H.bar (H.bar a) = a := by rw [← hs, ← hs, star_star]
  obtain ⟨wLa, hwa, hra⟩ := ExpGD.exists_adRel C a
  obtain ⟨wLb, hwb, hrb⟩ := ExpGD.exists_adRel C (H.bar a)
  obtain ⟨β, hβ, hβ0, hβv⟩ := ExpGE.exists_beta C.wP C.prim a hbb wLa hwa wLb hwb
  exact ⟨β, hβ, hβ0, fun m => ExpGL.coc_chart ExpGJPh1.phOneVal_holds ExpGJ.phTwoVal_holds ExpGJ.adVal
    ExpGU.unitId ExpGO.bqOrigin hs C φ hφ hx hact τ u hτc hu a wLa hra wLb hrb β hβv m⟩
end Formalism.MainNotions.ModuliIntegralCharts.H1.ExpGauge
