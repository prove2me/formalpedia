-- Prove2me | solution 1 for PositivityTheory.Xgn.GermSystem.exists_loc
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-4
-- created : 2026-12-04T13:10:43.448874+00:00
-- url     : https://prove2.me/submissions/ab8ebdce-d8bd-4feb-89f4-1ddc6b27a65c

import Mathlib
import Definitions.hex_d2.hex_ef.Def_Development_AutomorphicSpectrum_Definitions_GlobalGeometry_GermSys
import Definitions.hex_9a.hex_39.Def_Development_AutomorphicSpectrum_Definitions_GlobalGeometry_IsFlatAnIffIsConstMul
import Definitions.hex_11.hex_5f.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_BirationalGeometry_ToroidalCompactification_UniformisationConclusion
import Definitions.hex_eb.hex_a1.Def_Development_WeilBound_CoreStatements_TorusUniformisation_ChowMahlerFamilies_ActGeneratorZero
import Definitions.hex_7d.hex_44.Def_Development_WeilBound_CoreStatements_TorusUniformisation_ChowMahlerFamilies_CompListProd
import Definitions.hex_53.hex_35.Def_Development_WeilBound_CoreStatements_HodgeTatePoints_CdChart
import Definitions.hex_94.hex_64.Def_Development_WeilBound_CoreStatements_HodgeTatePoints_CdFrame
import Definitions.hex_10.hex_27.Def_Development_WeilBound_CoreStatements_HodgeTatePoints_Comp1IdentityLeft
import Definitions.hex_61.hex_08.Def_Development_WeilBound_CoreStatements_TorusUniformisation_ChowMahlerFamilies_EqMulInversePow
import Theorems.hex_3b.hex_7b.Thm_PositivityTheory_Xgn_GermSystem_germ_aff
import Theorems.hex_5e.hex_fe.Thm_PositivityTheory_Xgn_GermSystem_genMap_from
import Theorems.hex_29.hex_76.Thm_PositivityTheory_Xgn_GermSystem_eq_mul_inverse_pow
import Theorems.hex_9c.hex_cc.Thm_P2M_PositivityTheory_Xgn_GermSystem_loc_aux__56e9aa18b138
import Theorems.hex_d8.hex_7c.Thm_PositivityTheory_Xgn_GermSystem_st_factor
import Theorems.hex_8d.hex_46.Thm_GlobalTheory_FormalLog_CZ_pt
import Theorems.hex_46.hex_eb.Thm_P2M_UpperTheory_Reformulated_B_Qk17_isPrecomplete_finite_module__f12f74bf6019
import Theorems.hex_43.hex_78.Thm_ReciprocityTheory_ChartRestriction_G_TB_LogPf_CZ_pt


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open AlgebraicGeometry CategoryTheory Limits MonoidalCategory CartesianMonoidalCategory MonObj NumberField
open ReciprocityTheory.ChartRestriction.G ReciprocityTheory.ChartRestriction.G.Semi ReciprocityTheory.ChartRestriction.G.Geo.Tor GlobalTheory.CompanionTheory.Ar GlobalTheory.CompanionTheory.Ar.Crv GlobalTheory.CompanionTheory.Ar.Conj GlobalTheory.CompanionTheory.Ar.Flat GlobalTheory.CompanionTheory.Ar.Fl
open scoped CategoryTheory.Obj
attribute [local instance] Over.cartesianMonoidalCategory
noncomputable section
open PositivityTheory PositivityTheory.Xgn PositivityTheory.Xgn.GermSystem
open Formalism.L2.Pj Formalism.MainNotions.ModuliIntegralCharts.H1 PositivityTheory.HtPt.Cd
open ReciprocityTheory.ChartRestriction.G.Out ReciprocityTheory.ChartRestriction.G.DVR ReciprocityTheory.ChartRestriction.G.TB.Canon Formalism.MainNotions.ModuliIntegralCharts.H1.GermD Formalism.MainNotions.ModuliIntegralCharts.H1.FBIdAd
open Formalism.MainNotions.ModuliIntegralCharts.H1.JetTr
open ReciprocityTheory.ChartRestriction.G.Geo.Tor.Germ (PS Pt ev pt FGLaw comp1)
variable {E : Type} [Field E] [NumberField E] [IsCMField E] {H : Host E} [StarRing (𝓞 E)] {X0 : Scheme.{0}}
  {t : SAB H X0} {S S₂ S₃ : Type} [CommRing S] [CommRing S₂] [CommRing S₃] {x : Sp S ⟶ X0} {x₂ : Sp S₂ ⟶ X0}
  {x₃ : Sp S₃ ⟶ X0} {d : ℕ}
variable {Ω : Type} [Field Ω] {ξ : Sp Ω ⟶ X0}
namespace PositivityTheory.Xgn.GermSystem
theorem _root_.solution (hs : ∀ a : 𝓞 E, star a = H.bar a) (hp : PowFns t) (g₀ : GermAt t ξ d) (p : Cpt ξ) :
    ∃ (gK : GermAt t ξ d) (U : X0.Opens), p.1 ∈ U ∧
      ∀ q : Cpt ξ, q.1 ∈ U → ∃ g' : GermAt t (stPt X0 q.1) d, IsBC (genMap ξ q) g' gK := by
  obtain ⟨A, _, j, d', _, hj, ⟨gA⟩⟩ := germ_aff hs hp p.1
  obtain ⟨a, ha⟩ := st_factor j p.1 hj
  obtain ⟨rfl, gK, hK⟩ := loc_aux₀ hs gA ha (genMap_from p) g₀
  refine ⟨gK, j.opensRange, hj, fun q hq => ?_⟩
  obtain ⟨b, hb⟩ := st_factor j q.1 hq
  exact eq_mul_inverse_pow ha hb (genMap_from p) (genMap_from q) hK
end PositivityTheory.Xgn.GermSystem
