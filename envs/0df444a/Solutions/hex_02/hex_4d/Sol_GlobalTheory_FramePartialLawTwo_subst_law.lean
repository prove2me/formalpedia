-- Prove2me | solution 1 for GlobalTheory.FramePartialLawTwo.subst_law
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-3
-- created : 2026-11-28T13:51:15.302142+00:00
-- url     : https://prove2.me/submissions/e5715d14-6099-401e-b021-d269b0840c09

import Mathlib
import Definitions.hex_1e.hex_ce.Def_Formalism_SharpRestriction_Divisibility_GeneratorPowers_ThetaSwapFirstTwo
import Definitions.hex_29.hex_cd.Def_Formalism_SharpRestriction_Divisibility_GeneratorPowers_GermBSer
import Definitions.hex_39.hex_12.Def_Formalism_SharpRestriction_Divisibility_GeneratorPowers_GermCut
import Definitions.hex_b5.hex_70.Def_Formalism_SharpRestriction_Divisibility_GeneratorPowers_GermBGen
import Definitions.hex_04.hex_74.Def_Formalism_SharpRestriction_Divisibility_GeneratorPowers_ChartPrimTrPfA
import Definitions.hex_16.hex_06.Def_Formalism_SharpRestriction_Divisibility_GeneratorPowers_IntChartPf
import Definitions.hex_90.hex_86.Def_Formalism_SharpRestriction_Divisibility_GeneratorPowers_ExistsTruncatedIntegralChart
import Definitions.hex_c3.hex_8c.Def_Formalism_LocalToGlobal_ProjectiveLattices_PlaceBelow
import Definitions.hex_3c.hex_ea.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_ExtensionDescent_SecBaseChangeAnySt
import Definitions.hex_6d.hex_5d.Def_Development_AbelianVarietyTheory_Proofs_FormalGroupCharts_FrameSecondPartialLawIffPullback
import Theorems.hex_08.hex_6f.Thm_Formalism_MainNotions_ModuliIntegralCharts_H1_FBIdPh_cc_psTrunc
import Theorems.hex_65.hex_94.Thm_Formalism_MainNotions_ModuliIntegralCharts_H1_FBIdPh_jetSubstP_comp
import Theorems.hex_04.hex_e5.Thm_Formalism_MainNotions_ModuliIntegralCharts_H1_FBIdPh_relabel_jpt
import Theorems.hex_d7.hex_0b.Thm_Formalism_MainNotions_ModuliIntegralCharts_H1_GermD_homAt_comp
import Theorems.hex_ba.hex_22.Thm_ReciprocityTheory_ChartRestriction_G_Geo_Tor_IsGrpPullback_congr
import Theorems.hex_1b.hex_8a.Thm_ReciprocityTheory_ChartRestriction_G_Geo_Tor_LBIso_trans


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open AlgebraicGeometry CategoryTheory Limits MonoidalCategory CartesianMonoidalCategory MonObj NumberField
open ReciprocityTheory.ChartRestriction.G ReciprocityTheory.ChartRestriction.G.Semi ReciprocityTheory.ChartRestriction.G.Out ReciprocityTheory.ChartRestriction.G.Geo.Tor Formalism.L2.Pj Formalism.MainNotions.ModuliIntegralCharts.H1
attribute [local instance] Over.cartesianMonoidalCategory
open ReciprocityTheory.ChartRestriction.G.Geo.Tor.Germ (PS Pt ev pt comp1 FGLaw)
open MvPolynomial (X)
set_option autoImplicit false
noncomputable section
open GlobalTheory GlobalTheory.FramePartialLawTwo
variable {E : Type} [Field E] [NumberField E] [IsCMField E] {H : Host E} {X0 : Scheme.{0}} (t : SAB H X0)
variable {S : Type} [CommRing S] (x0 : Sp S ⟶ X0) (d : ℕ) (x : ∀ m, jOG x0 d m 1 ⟶ t.G)
namespace GlobalTheory.FramePartialLawTwo
theorem _root_.solution (m : ℕ) (F : Fin d → PS S 2 d) (hF : ∀ j, MvPowerSeries.constantCoeff (F j) = 0)
    (law : homAt x0 (jetSubstP m fun p : Fin 1 × Fin d => psTrunc m (F p.2)) ≫ x m =
      jptG t x0 d x m (0 : Fin 2) * jptG t x0 d x m (1 : Fin 2)) {n : ℕ} (σ : Fin 2 → Fin n) :
    homAt x0 (jetSubstP m fun p : Fin 1 × Fin d => psIn d m σ (F p.2)) ≫ x m =
      jptG t x0 d x m (σ 0) * jptG t x0 d x m (σ 1) := by
  rw [← FBIdPh.relabel_jpt t x0 d x m σ 0, ← FBIdPh.relabel_jpt t x0 d x m σ 1, ← MonObj.comp_mul, ← law,
    ← Category.assoc, GermD.homAt_comp, FBIdPh.jetSubstP_comp m _ _
      (fun p => (FBIdPh.cc_psTrunc m _).trans (hF _)) (fun p => by simp [FBIdPh.rel])]
  congr 3
  funext p
  rw [psIn, MvPolynomial.rename_eq_aeval]
  rfl
end GlobalTheory.FramePartialLawTwo
