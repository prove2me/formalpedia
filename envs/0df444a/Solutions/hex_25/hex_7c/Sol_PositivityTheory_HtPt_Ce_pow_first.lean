-- Prove2me | solution 1 for PositivityTheory.HtPt.Ce.pow_first
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-5
-- created : 2026-12-04T13:19:22.96604+00:00
-- url     : https://prove2.me/submissions/f8a18aa3-27ad-474d-8828-ac4e553938bc

import Definitions.hex_4d.hex_29.Def_Development_WeilBound_CoreStatements_HodgeTatePoints_Comp1PointPowerExpand
import Definitions.hex_05.hex_8a.Def_Development_WeilBound_CoreStatements_HodgeTatePoints_HtatLieBc
import Definitions.hex_5b.hex_32.Def_Development_AutomorphicSpectrum_Proofs_GeometryProofs_ExistsLieModelStatement
import Definitions.hex_cc.hex_5e.Def_Formalism_SharpRestriction_Divisibility_GeneratorPowers_ChartJetTrD
import Definitions.hex_0f.hex_30.Def_Formalism_SharpRestriction_Divisibility_GeneratorPowers_FBMapPf
import Definitions.hex_7e.hex_fe.Def_Formalism_SharpRestriction_Divisibility_GeneratorPowers_FBIdLB
import Definitions.hex_c7.hex_08.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_BirationalGeometry_ToroidalCompactification_ValCalc
import Definitions.hex_89.hex_97.Def_Development_WeilBound_CoreStatements_HodgeTatePoints_CdLocal
import Definitions.hex_10.hex_74.Def_Development_WeilBound_CoreStatements_HodgeTatePoints_CdUniv
import Definitions.hex_28.hex_38.Def_Development_WeilBound_CoreStatements_HodgeTatePoints_CbFrob
import Definitions.hex_fa.hex_fc.Def_Development_AutomorphicSpectrum_Definitions_GlobalGeometry_IsCocharLieLieModel
import Mathlib
import Definitions.hex_8c.hex_dd.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_BirationalGeometry_ToroidalCompactification_GtPtsVal
import Definitions.hex_e6.hex_39.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_ExtensionDescent_ChartPullbacks_TangentLinearity_FnOfComp
import Definitions.hex_6d.hex_da.Def_Development_AbelianVarietyTheory_Proofs_AbelianSchemeLawProofs_ExistsUniqueCharacterOfMul
import Definitions.hex_1f.hex_2e.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_DiscreteValuationRings_PullUUnitsCompatGeneric
import Definitions.hex_54.hex_9f.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_ExtensionDescent_NonzeroLocus
import Definitions.hex_c8.hex_89.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_DiscreteValuationRings_ProdIso
import Definitions.hex_99.hex_e4.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_DiscreteValuationRings_LBLocal
import Definitions.hex_59.hex_0e.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_SemiabelianSchemes_PrecompleteBases_PsbLb
import Definitions.hex_93.hex_16.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_ExtensionDescent_ChartPullbacks_GeneratorPullback_PullAlong
import Definitions.hex_7f.hex_2e.Def_Development_WeilBound_CoreStatements_HodgeTatePoints_IsPullbackWhisker
import Theorems.hex_95.hex_84.Thm_PositivityTheory_HtPt_Ce_toFirst_eq
import Theorems.hex_d7.hex_0b.Thm_Formalism_MainNotions_ModuliIntegralCharts_H1_GermD_homAt_comp
import Theorems.hex_8d.hex_d2.Thm_Formalism_MainNotions_ModuliIntegralCharts_H1_GermD_jet_hom_ext
import Theorems.hex_b4.hex_77.Thm_GlobalTheory_AddLaw_Proportional_symm
import Theorems.hex_e9.hex_17.Thm_GlobalTheory_CompanionTheory_Ar_Conj_GermInh_germ_local
import Theorems.hex_3d.hex_68.Thm_GlobalTheory_CompanionTheory_Ar_Conj_IsMapOf_trans
import Theorems.hex_9c.hex_3d.Thm_GlobalTheory_UU_CubWeil_comp
import Theorems.hex_5e.hex_67.Thm_GlobalTheory_UU_IsCPMap_comp
import Theorems.hex_bc.hex_b1.Thm_GlobalTheory_WeilCube_IsRatio_comp
import Theorems.hex_46.hex_eb.Thm_P2M_UpperTheory_Reformulated_B_Qk17_isPrecomplete_finite_module__f12f74bf6019
import Theorems.hex_36.hex_c2.Thm_PositivityTheory_HtPt_Cb_mulp_V
import Theorems.hex_28.hex_e2.Thm_PositivityTheory_HtPt_Cd_germ_local
import Theorems.hex_03.hex_49.Thm_PositivityTheory_HtPt_Cd_germ_univ
import Theorems.hex_ee.hex_48.Thm_PositivityTheory_HtPt_Ce_exists_low
import Theorems.hex_85.hex_c4.Thm_PositivityTheory_HtPt_Ce_pow_coord
import Theorems.hex_fd.hex_21.Thm_PositivityTheory_HtPt_Ce_pow_eq_of_first
import Theorems.hex_a6.hex_f2.Thm_PositivityTheory_HtPt_Ce_x_trTo
import Theorems.hex_b9.hex_f3.Thm_PositivityTheory_HtPt_Ce_x_zero
import Theorems.hex_0f.hex_0a.Thm_ReciprocityTheory_ChartRestriction_G_Geo_Tor_IsGrpPullback_comp
import Theorems.hex_dc.hex_0a.Thm_ReciprocityTheory_ChartRestriction_G_Geo_Tor_LBIso_symm
import Theorems.hex_1b.hex_8a.Thm_ReciprocityTheory_ChartRestriction_G_Geo_Tor_LBIso_trans
import Theorems.hex_95.hex_80.Thm_ReciprocityTheory_PGsh_a0
import Theorems.hex_06.hex_18.Thm_ReciprocityTheory_PGsh_a1


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open PositivityTheory PositivityTheory.HtPt PositivityTheory.HtPt.Ce
open AlgebraicGeometry CategoryTheory Limits MonoidalCategory CartesianMonoidalCategory MonObj NumberField
open ReciprocityTheory.ChartRestriction.G ReciprocityTheory.ChartRestriction.G.Semi ReciprocityTheory.ChartRestriction.G.Geo.Tor Formalism.L2.Pj Formalism.MainNotions.ModuliIntegralCharts.H1 GlobalTheory.CompanionTheory.Ar.Crv GlobalTheory.CompanionTheory.Ar.Conj
open scoped CategoryTheory.Obj
attribute [local instance] Over.cartesianMonoidalCategory
open Formalism.MainNotions.ModuliIntegralCharts.H1.GermD
namespace PositivityTheory.HtPt.Ce
theorem _root_.solution : ∀ (E : Type) [Field E] [NumberField E] [IsCMField E] (H : Host E) [StarRing (𝓞 E)], (∀ a : 𝓞 E, star a = H.bar a) → ∀ (X0 : Scheme.{0}) (t : SAB H X0), PowFns t → ∀ (k : Type) [Field k] (p : ℕ) [Fact p.Prime] [CharP k p] (hp : 1 ≤ p) (x : Sp k ⟶ X0) (y y₂ : overAt x (Jet k Unit p) ⟶ t.G), homAt x (jetAug : Jet k Unit p →ₐ[k] k) ≫ y = 1 → homAt x (jetAug : Jet k Unit p →ₐ[k] k) ≫ y₂ = 1 → homAt x (toFirst k p hp) ≫ y = homAt x (toFirst k p hp) ≫ y₂ → y ^ p = y₂ ^ p := by
  intro E _ _ _ H _ hstar X0 t hP k _ p _ _ hp x y y₂ hy hy₂ h
  obtain ⟨d, ⟨g⟩⟩ := PositivityTheory.HtPt.Cd.germ_local E H hstar X0 t hP k x
  obtain ⟨χ, ⟨a0, rfl⟩, -⟩ := (PositivityTheory.HtPt.Cd.germ_univ E H hstar X0 t k x d g).2 Unit p y hy
  obtain ⟨χ₂, ⟨b0, rfl⟩, -⟩ := (PositivityTheory.HtPt.Cd.germ_univ E H hstar X0 t k x d g).2 Unit p y₂ hy₂
  obtain ⟨χ', a1, a2⟩ := exists_low hp χ a0
  obtain ⟨χ₂', b1, b2⟩ := exists_low hp χ₂ b0
  rw [toFirst_eq, ← Category.assoc, ← Category.assoc, homAt_comp, homAt_comp, ← a2, ← b2, ← homAt_comp, ← homAt_comp,
    Category.assoc, Category.assoc, x_trTo] at h
  obtain ⟨χ₀, -, hu⟩ := (PositivityTheory.HtPt.Cd.germ_univ E H hstar X0 t k x d g).2 Unit 1 (homAt x χ' ≫ g.x 1) (by
    rw [← Category.assoc, homAt_comp]
    exact x_zero g _ a1)
  have e : χ' = χ₂' := (hu χ' ⟨a1, rfl⟩).trans (hu χ₂' ⟨b1, h⟩).symm
  have e' : (trTo k Unit hp).comp χ = (trTo k Unit hp).comp χ₂ := by rw [← a2, ← b2, e]
  obtain ⟨ψ, h1, h2⟩ := pow_coord g p (by omega) (PositivityTheory.HtPt.Cb.mulp_V k p d _ g.B) χ
  obtain ⟨ψ₂, h3, h4⟩ := pow_coord g p (by omega) (PositivityTheory.HtPt.Cb.mulp_V k p d _ g.B) χ₂
  have : ψ = ψ₂ := jet_hom_ext fun q => by
    rw [h2, h4]
    refine Finset.sum_congr rfl fun j _ => ?_
    rw [pow_eq_of_first p hp (χ _) (χ₂ _) (AlgHom.congr_fun e' _)]
  rw [h1, h3, this]
end PositivityTheory.HtPt.Ce
