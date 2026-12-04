-- Prove2me | solution 1 for PositivityTheory.Xgn.GermSystem.eq_mul_inverse_pow
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-6
-- created : 2026-12-04T12:54:55.57203+00:00
-- url     : https://prove2.me/submissions/e41557f4-66c9-4afc-a16e-10cecfebf6ea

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
import Theorems.hex_91.hex_e0.Thm_PositivityTheory_Xgn_GermSystem_exists_bc
import Theorems.hex_8e.hex_a9.Thm_PositivityTheory_Xgn_GermSystem_IsBC_cancel
import Theorems.hex_8d.hex_46.Thm_GlobalTheory_FormalLog_CZ_pt
import Theorems.hex_42.hex_00.Thm_GlobalTheory_SqZero_IsAway_cancel
import Theorems.hex_9c.hex_3d.Thm_GlobalTheory_UU_CubWeil_comp
import Theorems.hex_5e.hex_67.Thm_GlobalTheory_UU_IsCPMap_comp
import Theorems.hex_bc.hex_b1.Thm_GlobalTheory_WeilCube_IsRatio_comp
import Theorems.hex_46.hex_eb.Thm_P2M_UpperTheory_Reformulated_B_Qk17_isPrecomplete_finite_module__f12f74bf6019
import Theorems.hex_da.hex_62.Thm_ReciprocityTheory_ChartRestriction_G_Geo_Tor_IsGrpPullback_cancel
import Theorems.hex_0f.hex_0a.Thm_ReciprocityTheory_ChartRestriction_G_Geo_Tor_IsGrpPullback_comp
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
theorem _root_.solution {A : Type} [CommRing A] {j : Sp A ⟶ X0} [Mono j] {gA : GermAt t j d} {k : S →+* S₃} {k' : S₂ →+* S₃}
    {a : A →+* S} {a' : A →+* S₂} (ha : x = spMap a ≫ j) (ha' : x₂ = spMap a' ≫ j) (hk : x₃ = spMap k ≫ x)
    (hk' : x₃ = spMap k' ≫ x₂) {gK : GermAt t x₃ d} (hK : IsBC (k.comp a) gA gK) :
    ∃ g' : GermAt t x₂ d, IsBC k' g' gK := by
  obtain ⟨g', hb'⟩ := exists_bc a' ha' gA
  have e : spMap (k'.comp a') = spMap (k.comp a) := by
    rw [← cancel_mono j, ← Bc.spMap_cp, ← Bc.spMap_cp, Category.assoc, Category.assoc, ← ha, ← ha', ← hk, ← hk']
  have e' : k'.comp a' = k.comp a := congrArg CommRingCat.Hom.hom (Spec.map_injective e)
  rw [← e'] at hK
  exact ⟨g', hb'.cancel hK⟩
end PositivityTheory.Xgn.GermSystem
