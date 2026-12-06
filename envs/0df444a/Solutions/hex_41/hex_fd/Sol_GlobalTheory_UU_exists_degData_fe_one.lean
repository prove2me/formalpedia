-- Prove2me | solution 1 for GlobalTheory.UU.exists_degData_fe_one
-- status  : ACCEPTED   (prove)
-- author  : @Louis
-- created : 2026-12-05T23:22:57.953358+00:00
-- url     : https://prove2.me/submissions/030b51cb-e443-47c8-8923-14b217f63e61

import Mathlib
import Definitions.hex_6e.hex_57.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_BirationalGeometry_ToroidalCompactification_CubeVal
import Definitions.hex_ba.hex_ca.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_ExtensionDescent_UnifUniqSt
import Definitions.hex_81.hex_1e.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_ExtensionDescent_IsNsmul
import Definitions.hex_96.hex_31.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_ExtensionDescent_QkToAkU
import Definitions.hex_fe.hex_3c.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_DiscreteValuationRings_FamMod
import Definitions.hex_1f.hex_75.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_DiscreteValuationRings_PhiGenPf
import Definitions.hex_bc.hex_cd.Def_Development_AbelianVarietyTheory_Definitions_Uniformization_PsiScal
import Definitions.hex_99.hex_d7.Def_Development_AbelianVarietyTheory_Definitions_Uniformization_ExistsUniqueSamePt
import Definitions.hex_1d.hex_a3.Def_Development_AbelianVarietyTheory_Proofs_UniformizationProofs_EvenPsiOfThetaExpansionPsiRelationStatement
import Definitions.hex_8d.hex_1d.Def_Development_AbelianVarietyTheory_Proofs_UniformizationProofs_ThetaExpansionFunctionalEquationDegreeOneStatement
import Definitions.hex_87.hex_0a.Def_Development_AbelianVarietyTheory_Proofs_UniformizationProofs_ExistsPsiThetaExpansionPsiRelationStatement
import Definitions.hex_50.hex_c0.Def_Development_AbelianVarietyTheory_Proofs_UniformizationProofs_ThetaSectionSupportEqUnivStatement
import Definitions.hex_25.hex_04.Def_Development_AbelianVarietyTheory_Proofs_UniformizationProofs_BimultiplicativeTauOfThetaExpansionPsiRelationStatement
import Definitions.hex_cd.hex_2b.Def_Development_AbelianVarietyTheory_Proofs_UniformizationProofs_PsiTendstoZeroStatement
import Definitions.hex_95.hex_1b.Def_Development_AbelianVarietyTheory_Proofs_UniformizationProofs_ExistsIntegralThetaSectionWithExpansionStatement
import Definitions.hex_f3.hex_6f.Def_Development_AbelianVarietyTheory_Proofs_UniformizationProofs_ExistsPreUSetPsi
import Definitions.hex_82.hex_6f.Def_Development_AbelianVarietyTheory_Proofs_UniformizationProofs_PsiInMaximalIdealOfNeZero
import Definitions.hex_e8.hex_76.Def_Development_AbelianVarietyTheory_Proofs_UniformizationProofs_ExistsDegenerationDataFunctionalEquationDegreeOn
import Theorems.hex_6e.hex_12.Thm_GlobalTheory_T_bimultiplicative_tau_of_thetaExpansionPsiRelation
import Theorems.hex_0a.hex_56.Thm_GlobalTheory_T_even_psi_of_thetaExpansionPsiRelation
import Theorems.hex_a1.hex_61.Thm_GlobalTheory_T_exists_integral_theta_section_with_expansion
import Theorems.hex_f7.hex_54.Thm_GlobalTheory_T_exists_psi_thetaExpansionPsiRelation
import Theorems.hex_0c.hex_59.Thm_GlobalTheory_T_finite_not_psiIn_maximalIdeal_pow
import Theorems.hex_44.hex_b0.Thm_GlobalTheory_T_thetaExpansion_functionalEquation_degree_one
import Theorems.hex_7a.hex_9a.Thm_GlobalTheory_T_thetaSection_support_eq_univ
import Theorems.hex_78.hex_ec.Thm_GlobalTheory_UU_exists_preU_setPsi
import Theorems.hex_5b.hex_d4.Thm_GlobalTheory_psiIn_maximalIdeal_of_ne_zero
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
set_option autoImplicit false


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open CategoryTheory CategoryTheory.Limits MonoidalCategory CartesianMonoidalCategory MonObj AlgebraicGeometry
open ReciprocityTheory.ChartRestriction.G ReciprocityTheory.ChartRestriction.G.Semi ReciprocityTheory.ChartRestriction.G.Out ReciprocityTheory.ChartRestriction.G.Geo.Tor
open scoped CategoryTheory.Obj
attribute [local instance] Over.cartesianMonoidalCategory
open GlobalTheory.UU
open GlobalTheory GlobalTheory.UU
theorem solution : Laws → Laws2 → (AllPre fun {V} _ _ _ {D} {A} {G} _ _ U => ∃ (D' : DegData V (IsLocalRing.maximalIdeal V)) (U' : PreU (IsLocalRing.maximalIdeal V) D'.toPre A G), U'.P = U.P ∧ U'.gen = U.gen ∧ U'.FE (Kbar V) 1) := by
  intro hL hL2 V _ _ _ hV D A G _ _ U

  obtain ⟨θ, f, hθ⟩ := GlobalTheory.T.exists_integral_theta_section_with_expansion hL hL2 V hV D A G U
  have hf := (GlobalTheory.T.thetaSection_support_eq_univ hL hL2 V hV D A G U θ f hθ).1

  obtain ⟨ψ, h, hpsi⟩ := GlobalTheory.T.exists_psi_thetaExpansionPsiRelation hL hL2 V D f hf
  obtain ⟨U', hP, hgen, -, hth⟩ := exists_preU_setPsi V D (IsLocalRing.maximalIdeal V) A G U ψ h
  obtain ⟨θ', hθ'⟩ := hth θ f hθ

  have hev := GlobalTheory.T.even_psi_of_thetaExpansionPsiRelation hL hL2 V hV (setPsi D ψ h) A G U' θ' f hθ' hpsi
  have hbi := GlobalTheory.T.bimultiplicative_tau_of_thetaExpansionPsiRelation hL hL2 V hV (setPsi D ψ h) A G U' θ' f hθ' hpsi
  have hfin := GlobalTheory.T.finite_not_psiIn_maximalIdeal_pow V hV (setPsi D ψ h) A G U' θ' f hθ' (hf 0) hpsi
  have hpos := GlobalTheory.psiIn_maximalIdeal_of_ne_zero V hV (setPsi D ψ h) hbi hev (hfin 1)
  have hfe := GlobalTheory.T.thetaExpansion_functionalEquation_degree_one hL hL2 V hV (setPsi D ψ h) A G U' θ' f hθ' hpsi
  exact ⟨{ toPre := setPsi D ψ h, psi_even := hev, tau_bimult := hbi, psi_pos := hpos, psi_tendsto := hfin }, U', hP, hgen, hfe⟩
