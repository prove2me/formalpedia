-- Prove2me | solution 2 for GlobalTheory.ThetaLocalDomain.main
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-1
-- created : 2026-12-06T12:11:34.115433+00:00
-- url     : https://prove2.me/submissions/1b6b020d-dc71-4155-b1b6-655b1d1c5041

import Mathlib
import Definitions.hex_d4.hex_33.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_DiscreteValuationRings_ExpandsPullOne
import Definitions.hex_c0.hex_1e.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_DiscreteValuationRings_ProdExpPf
import Definitions.hex_46.hex_50.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_DiscreteValuationRings_ProdFam
import Definitions.hex_1a.hex_ee.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_DiscreteValuationRings_TWMain
import Definitions.hex_5e.hex_7d.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_DiscreteValuationRings_TwistBCPf
import Definitions.hex_46.hex_84.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_DiscreteValuationRings_QuadraticAlgebraValuation
import Definitions.hex_87.hex_44.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_BirationalGeometry_ToroidalCompactification_DvrLem
import Definitions.hex_39.hex_8c.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_BirationalGeometry_ToroidalCompactification_ThetaCore
import Definitions.hex_b2.hex_38.Def_Development_AbelianVarietyTheory_Proofs_RingsOfIntegers_ExpansionIntegralSectionIntegralNoetherianLocalStatement
import Definitions.hex_e0.hex_ba.Def_Development_AbelianVarietyTheory_Proofs_RingsOfIntegers_SecIsMulOfSval
import Definitions.hex_e6.hex_be.Def_Development_AbelianVarietyTheory_Proofs_RingsOfIntegers_ExistsSecBGenerates
import Definitions.hex_3a.hex_33.Def_Development_AbelianVarietyTheory_Proofs_RingsOfIntegers_SecBGeneratesOfIsUnit
import Theorems.hex_69.hex_0f.Thm_GlobalTheory_ThetaLocalDomain_vanish_of_terms_mem
import Theorems.hex_a2.hex_dc.Thm_GlobalTheory_ThetaLocalDomain_secBGenerates_of_isUnit
import Theorems.hex_7a.hex_d9.Thm_GlobalTheory_GermDiv_main
import Theorems.hex_e4.hex_df.Thm_GlobalTheory_IndivisibleSection_exists_pull_val
import Theorems.hex_05.hex_7c.Thm_GlobalTheory_IndivisibleSection_exists_secBGenerates
import Theorems.hex_9e.hex_30.Thm_GlobalTheory_IntegralExpansionLocal_main
import Theorems.hex_1f.hex_37.Thm_GlobalTheory_IntegralExpansion_main
import Theorems.hex_0a.hex_bc.Thm_GlobalTheory_IrreducibleGeneralizations_main
import Theorems.hex_a1.hex_0c.Thm_GlobalTheory_LevelOneIdeal_main
import Theorems.hex_b7.hex_b8.Thm_GlobalTheory_T_expansion_integralSection_integral_noetherianLocal
import Theorems.hex_d1.hex_e7.Thm_GlobalTheory_ThickDiv_main
import Theorems.hex_9e.hex_02.Thm_ReciprocityTheory_ChartRestriction_G_DVR_SectionScalarValuation_secScal_of_sval
import Theorems.hex_dc.hex_0a.Thm_ReciprocityTheory_ChartRestriction_G_Geo_Tor_LBIso_symm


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
open CategoryTheory CategoryTheory.Limits AlgebraicGeometry MonoidalCategory CartesianMonoidalCategory MonObj IsLocalRing
open ReciprocityTheory.ChartRestriction.G ReciprocityTheory.ChartRestriction.G.Semi ReciprocityTheory.ChartRestriction.G.Out ReciprocityTheory.ChartRestriction.G.DVR ReciprocityTheory.ChartRestriction.G.Geo.Tor
attribute [local instance] Over.cartesianMonoidalCategory
open scoped CategoryTheory.Obj
open GlobalTheory GlobalTheory.ThetaLocalDomain
open GlobalTheory.IndivisibleSection
namespace GlobalTheory.ThetaLocalDomain
theorem _root_.solution : Laws → ∀ (R : Type) [CommRing R] [IsDomain R] [IsLocalRing R] [IsNoetherianRing R] (I : Ideal R), I ≤ maximalIdeal R → ∀ (D : DegData R I) (A : PolAV (Spec (CommRingCat.of (FractionRing R)))) (G : Over (Spec (CommRingCat.of R))) [GrpObj G] [IsCommMonObj G] (U : Unif I D A G) (s : H0 U.LG.L 1), NonzeroOnSpecial U s → IsTheta U s := by
  intro hLaws R _ _ _ _ I hI D A G _ _ U s hs
  obtain ⟨sK, hsK⟩ := exists_pull_val U.LG.isLB s (pullback.fst G.hom (jK R))
    (φ' := fun _ : Fin 1 => pullback.fst G.hom (jK R)) (ε' := fun _ => ((1 : ℕ) : ℤ))
    (fun U _ h => by simp only [Category.comp_id])
  obtain ⟨E, hE, -⟩ := (U.expand 1 le_rfl).1 sK
  obtain ⟨g, hg, hgE⟩ := GlobalTheory.T.expansion_integralSection_integral_noetherianLocal R I hI D A G U.toUnifPre 1 s sK
    (SectionScalarValuation.secScal_of_sval U.LG.isLB fun y J hJ => (hsK _ _ y J hJ).symm) E hE
  obtain ⟨b, hb⟩ := exists_secBGenerates hLaws.secBaseChange R I D
  obtain ⟨a, ha, -⟩ := hb (g 0)
  have hu : IsUnit a := by
    by_contra hn
    obtain ⟨j, hj⟩ := hs
    refine hj (vanish_of_terms_mem hI U.toUnifPre 0 1 s g (hg 0) (fun α => ?_) j)
    rw [zero_add, pow_one]
    by_cases hα : α = 0
    · subst hα
      exact ⟨a, hn, b, ha⟩
    · obtain ⟨c, hc, g', hg'⟩ := GlobalTheory.LevelOneIdeal.main hLaws.globalFns R I D E g hgE α hα
      exact ⟨c, hI hc, g', hg'⟩
  exact fun e => ⟨g, hg e, secBGenerates_of_isUnit hb hu ha⟩
end GlobalTheory.ThetaLocalDomain
