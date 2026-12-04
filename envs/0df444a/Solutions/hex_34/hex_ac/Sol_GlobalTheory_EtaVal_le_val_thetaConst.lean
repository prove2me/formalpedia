-- Prove2me | solution 1 for GlobalTheory.EtaVal.le_val_thetaConst
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-1
-- created : 2026-12-04T10:15:38.679485+00:00
-- url     : https://prove2.me/submissions/4f9d2dde-1628-4f3a-aecd-eceddf7da1d9

import Mathlib
import Definitions.hex_77.hex_9b.Def_Development_AbelianVarietyTheory_Proofs_ModuliProofs_UniformizationLawsAndExpansionStatements
import Definitions.hex_52.hex_6f.Def_Development_AbelianVarietyTheory_Proofs_UniformizationProofs_ThetaConstantValuationsUnitsEveryCoset
import Definitions.hex_de.hex_ec.Def_Development_AbelianVarietyTheory_Proofs_UniformizationProofs_ThetaConstantEqSumThetaTermsOddMultiple
import Definitions.hex_6b.hex_ff.Def_Development_AbelianVarietyTheory_Proofs_UniformizationProofs_ValuationsSymmetricFrameAndTerms
import Definitions.hex_36.hex_3b.Def_Development_AbelianVarietyTheory_Proofs_UniformizationProofs_UnivIdentity
import Definitions.hex_71.hex_73.Def_Development_AbelianVarietyTheory_Proofs_UniformizationProofs_ExistsLeOnFinset
import Definitions.hex_7b.hex_5e.Def_Development_AbelianVarietyTheory_Definitions_TorusSections_ExistsSecTie
import Definitions.hex_1b.hex_ee.Def_Development_AbelianVarietyTheory_Definitions_TorusSections_IsTorusOf
import Definitions.hex_9a.hex_b5.Def_Formalism_LocalToGlobal_ProjectiveLattices_DataAtPointN3
import Definitions.hex_0d.hex_b6.Def_Formalism_LocalToGlobal_ProjectiveLattices_LiesOverBaseChange
import Definitions.hex_5d.hex_73.Def_Formalism_SharpRestriction_Divisibility_GeneratorPowers_ETPoint
import Definitions.hex_af.hex_29.Def_Development_AbelianVarietyTheory_Proofs_TorusSplitting_LeValuationOddLevelThetaConstantIntegralExpansio
import Theorems.hex_99.hex_db.Thm_Formalism_GradedWeylDivisibility_CoeffHom_pow
import Theorems.hex_9c.hex_d8.Thm_GlobalTheory_AbLaw_FromCube_mulPull
import Theorems.hex_d5.hex_a4.Thm_GlobalTheory_AmpleLocal_Sc_pow
import Theorems.hex_22.hex_b5.Thm_GlobalTheory_ArcQ_ThMul_trans
import Theorems.hex_c5.hex_02.Thm_GlobalTheory_BoxExpansion_main
import Theorems.hex_93.hex_91.Thm_GlobalTheory_Cartier_IsRegularFn_pow
import Theorems.hex_7e.hex_48.Thm_GlobalTheory_CharacterSumInverse_main
import Theorems.hex_3a.hex_ea.Thm_GlobalTheory_ClosedFibreTerm_main
import Theorems.hex_9d.hex_cf.Thm_GlobalTheory_ConvOfProd_main
import Theorems.hex_e4.hex_58.Thm_GlobalTheory_CubeTop_main
import Theorems.hex_52.hex_bf.Thm_GlobalTheory_ExtDiv_main
import Theorems.hex_05.hex_4f.Thm_GlobalTheory_FamDimension_main
import Theorems.hex_06.hex_6d.Thm_GlobalTheory_FiniteFlatKilled_main
import Theorems.hex_7a.hex_d9.Thm_GlobalTheory_GermDiv_main
import Theorems.hex_6d.hex_18.Thm_GlobalTheory_IntegralCoord_main
import Theorems.hex_9e.hex_30.Thm_GlobalTheory_IntegralExpansionLocal_main
import Theorems.hex_1f.hex_37.Thm_GlobalTheory_IntegralExpansion_main
import Theorems.hex_0a.hex_bc.Thm_GlobalTheory_IrreducibleGeneralizations_main
import Theorems.hex_32.hex_27.Thm_GlobalTheory_IsGenerated_pow
import Theorems.hex_a1.hex_0c.Thm_GlobalTheory_LevelOneIdeal_main
import Theorems.hex_fa.hex_a2.Thm_GlobalTheory_LiftTest_main
import Theorems.hex_73.hex_dc.Thm_GlobalTheory_MulSplit_IsG_pow
import Theorems.hex_11.hex_75.Thm_GlobalTheory_PairingLevels_Rep_pow
import Theorems.hex_de.hex_3a.Thm_GlobalTheory_PullInt_main
import Theorems.hex_94.hex_82.Thm_GlobalTheory_PullIntegral_main
import Theorems.hex_66.hex_0a.Thm_GlobalTheory_RatioVal_main
import Theorems.hex_31.hex_39.Thm_GlobalTheory_ThetaLin_main
import Theorems.hex_d1.hex_e7.Thm_GlobalTheory_ThickDiv_main
import Theorems.hex_cc.hex_1e.Thm_GlobalTheory_TorusExt_isNsmul_iff_eq
import Theorems.hex_d7.hex_d2.Thm_GlobalTheory_TorusExt_nsmul_b
import Theorems.hex_17.hex_5c.Thm_GlobalTheory_TwistBC_main
import Theorems.hex_1a.hex_89.Thm_GlobalTheory_UT_AdicValSum_main
import Theorems.hex_a2.hex_5e.Thm_GlobalTheory_UT_CoefVal_HV_pow
import Theorems.hex_d8.hex_ea.Thm_GlobalTheory_UT_CoefVal_main
import Theorems.hex_29.hex_86.Thm_GlobalTheory_UT_PhiOrder_Rep_pow
import Theorems.hex_59.hex_18.Thm_GlobalTheory_UT_PhiOrder_exists_kap
import Theorems.hex_b8.hex_89.Thm_GlobalTheory_UT_PhiOrder_main
import Theorems.hex_1b.hex_db.Thm_GlobalTheory_UT_ProdConv_main
import Theorems.hex_1a.hex_e6.Thm_GlobalTheory_UT_PullDescent_main
import Theorems.hex_03.hex_71.Thm_GlobalTheory_UT_PullExp_main
import Theorems.hex_02.hex_ef.Thm_GlobalTheory_UT_SymFrame_GRep_pow
import Theorems.hex_d6.hex_8f.Thm_GlobalTheory_UT_SymFrame_exists_kap
import Theorems.hex_b4.hex_1a.Thm_GlobalTheory_UT_SymFrame_main
import Theorems.hex_05.hex_7b.Thm_GlobalTheory_UT_ThetaConstVal_exists_frm
import Theorems.hex_e4.hex_f2.Thm_GlobalTheory_UT_ThetaConstVal_exists_kap
import Theorems.hex_93.hex_25.Thm_GlobalTheory_UT_ThetaConstVal_le_of_sumV
import Theorems.hex_e8.hex_92.Thm_GlobalTheory_UT_ThetaConstVal_main
import Theorems.hex_a4.hex_c6.Thm_GlobalTheory_UT_ThetaSum_theta_const_sum
import Theorems.hex_d8.hex_5c.Thm_GlobalTheory_UT_TxVal_main
import Theorems.hex_59.hex_e2.Thm_GlobalTheory_UT_TxVal_nsmul_b
import Theorems.hex_4f.hex_35.Thm_GlobalTheory_UnitBallFree_main
import Theorems.hex_30.hex_ec.Thm_GlobalTheory_ValuedPrincipal_main
import Theorems.hex_bd.hex_94.Thm_GlobalTheory_lawsAndExpansions
import Theorems.hex_1b.hex_8a.Thm_ReciprocityTheory_ChartRestriction_G_Geo_Tor_LBIso_trans
import Theorems.hex_63.hex_6c.Thm_ReciprocityTheory_ChartRestriction_G_Out_TLinPf_hA


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open AlgebraicGeometry CategoryTheory Limits MonoidalCategory CartesianMonoidalCategory MonObj NumberField IsLocalRing IsDedekindDomain
open ReciprocityTheory.ChartRestriction.G ReciprocityTheory.ChartRestriction.G.Semi ReciprocityTheory.ChartRestriction.G.Out ReciprocityTheory.ChartRestriction.G.Geo.Tor ReciprocityTheory.ChartRestriction.G.DVR Formalism.L2.Pj GlobalTheory.EtaForm GlobalTheory.EtaVal
open Formalism.MainNotions.DIV.Cons (SCF intO)
open scoped CategoryTheory.Obj
attribute [local instance] Over.cartesianMonoidalCategory
noncomputable section
open GlobalTheory GlobalTheory.EtaVal
open GlobalTheory.UT GlobalTheory.TorusExt GlobalTheory.UT.ThetaConstVal
attribute [local instance] gtGroup
namespace GlobalTheory.EtaVal
theorem _root_.solution : GlobalTheory.UT.AllUV fun {V} _ _ _ {ϖ} hϖ {D} Q {F} _ _ {v} hv {A} {G} _ _ U => ∀ w₀ ρ, GlobalTheory.UT.NormW U.toUnifPre w₀ ρ → ∀ (th : GlobalTheory.UT.SecA A F 1) (ϑ : Fam D.toPre F 1), U.ExpandsF F 1 w₀ th ϑ → NuGe D Q F v 1 ϑ 0 → ∀ (m : ℕ), Odd m → ∀ (p : QkPt D.toPre F (m ^ 2)) x t c, QkToAkU U.toUnifPre F (m ^ 2) p x → GlobalTheory.UT.ThC A ρ m th x t c → ∀ q : ℚ, (∀ χ, q ≤ (Q (m • χ + p.y) : ℚ) / (m ^ 2 : ℕ)) → (q : WithTop ℚ) ≤ v c := by
  obtain ⟨hL, h₁, h₂, h₃, h₄⟩ := GlobalTheory.lawsAndExpansions
  intro V _ _ _ _ hc ϖ hϖ D Q hQ F _ _ _ v hv A G _ _ hG U w₀ ρ hN th ϑ hE hP m hm p x t c hx hT q hq
  have hA : AdmBase V (maximalIdeal V) := ⟨inferInstance, inferInstance, inferInstance, hc⟩
  obtain ⟨w, hw⟩ := (GlobalTheory.UT.SymFrame.main hL V _ hA D F (m ^ 2) hm.pow p).1
  obtain ⟨κ, hκ⟩ := exists_kap D.toPre hL.1.mulPull m
  obtain ⟨w', hw', e⟩ := exists_frm D.toPre m p.g.b (m • p.g).b (nsmul_b m p.g) w hw.1 κ hκ.1
  have hg : GtPtF.IsNsmul m p.g (m • p.g) := (isNsmul_iff_eq _ _ _).2 rfl
  have s := (GlobalTheory.UT.ThetaSum.theta_const_sum hL V _ hA D A G hG U F w₀ ρ hN th ϑ hE m hm p x t c hx hT w hw _ hg κ hκ w' hw' e).1
  obtain ⟨-, -, a⟩ := (GlobalTheory.UT.TxVal.main hL h₁ h₂ h₃ h₄ V hc ϖ hϖ D Q hQ F v hv).2 m hm.pos p w hw _ hg κ hκ w' hw' e
  exact le_of_sumV (AdicValSum.main V ϖ hϖ F v hv _ _ _ s).1 fun χ =>
    (WithTop.coe_le_coe.2 (hq χ)).trans (a ϑ hP χ)
end GlobalTheory.EtaVal
