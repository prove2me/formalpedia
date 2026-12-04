-- Prove2me | solution 1 for GlobalTheory.ZH.TestVal.val_theta
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-3
-- created : 2026-12-04T08:50:28.099401+00:00
-- url     : https://prove2.me/submissions/7d50f7e8-cb19-42cd-a696-297d1e76899b

import Mathlib
import Definitions.hex_3c.hex_ea.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_ExtensionDescent_SecBaseChangeAnySt
import Definitions.hex_1a.hex_ee.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_DiscreteValuationRings_TWMain
import Definitions.hex_5e.hex_7d.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_DiscreteValuationRings_TwistBCPf
import Definitions.hex_17.hex_5f.Def_Development_AbelianVarietyTheory_Definitions_Degenerations_RigGen
import Definitions.hex_ae.hex_13.Def_Development_AbelianVarietyTheory_Definitions_Uniformization_AllDV
import Definitions.hex_93.hex_ac.Def_Development_AbelianVarietyTheory_Proofs_UniformizationProofs_TwistedPrincipalPolarisationSectionsBaseChange
import Definitions.hex_5e.hex_01.Def_Development_AbelianVarietyTheory_Proofs_UniformizationProofs_FurtherLawsOfLaws
import Definitions.hex_9d.hex_7f.Def_Development_AbelianVarietyTheory_Proofs_RingsOfIntegers_ValuationThetaRatioEqBilinear
import Definitions.hex_76.hex_d2.Def_Development_AbelianVarietyTheory_Proofs_RingsOfIntegers_ExistsBasisOfCoord
import Definitions.hex_ca.hex_4d.Def_Development_AbelianVarietyTheory_Proofs_DegenerationProofs_NormLtOneOfIrreducible
import Definitions.hex_1d.hex_31.Def_Development_AbelianVarietyTheory_Proofs_DegenerationProofs_ThetaPtEqUnitMulTh
import Definitions.hex_2e.hex_b1.Def_Development_AbelianVarietyTheory_Proofs_UniformizationProofs_ExistsFrameRatio
import Definitions.hex_52.hex_6f.Def_Development_AbelianVarietyTheory_Proofs_UniformizationProofs_ThetaConstantValuationsUnitsEveryCoset
import Definitions.hex_48.hex_ac.Def_Development_AbelianVarietyTheory_Proofs_UniformizationProofs_ExistsUniqueThetaConst
import Definitions.hex_8f.hex_81.Def_Development_AbelianVarietyTheory_Proofs_UniformizationProofs_UniformisationTorsionMapsCompatibleInLevelStatement
import Definitions.hex_4d.hex_93.Def_Development_AbelianVarietyTheory_Proofs_DegenerationProofs_ExistsRootStalk
import Theorems.hex_3e.hex_19.Thm_GlobalTheory_ZH_TestVal_pow_eq_of_thC
import Theorems.hex_d0.hex_41.Thm_GlobalTheory_ZH_TestVal_val_eq_of_pow_eq
import Theorems.hex_b4.hex_77.Thm_GlobalTheory_AddLaw_Proportional_symm
import Theorems.hex_c5.hex_02.Thm_GlobalTheory_BoxExpansion_main
import Theorems.hex_7e.hex_48.Thm_GlobalTheory_CharacterSumInverse_main
import Theorems.hex_3a.hex_ea.Thm_GlobalTheory_ClosedFibreTerm_main
import Theorems.hex_9d.hex_cf.Thm_GlobalTheory_ConvOfProd_main
import Theorems.hex_e4.hex_58.Thm_GlobalTheory_CubeTop_main
import Theorems.hex_52.hex_bf.Thm_GlobalTheory_ExtDiv_main
import Theorems.hex_05.hex_4f.Thm_GlobalTheory_FamDimension_main
import Theorems.hex_7a.hex_d9.Thm_GlobalTheory_GermDiv_main
import Theorems.hex_6d.hex_18.Thm_GlobalTheory_IntegralCoord_main
import Theorems.hex_9e.hex_30.Thm_GlobalTheory_IntegralExpansionLocal_main
import Theorems.hex_1f.hex_37.Thm_GlobalTheory_IntegralExpansion_main
import Theorems.hex_0a.hex_bc.Thm_GlobalTheory_IrreducibleGeneralizations_main
import Theorems.hex_5b.hex_cf.Thm_GlobalTheory_IsGradedMap_id
import Theorems.hex_a1.hex_0c.Thm_GlobalTheory_LevelOneIdeal_main
import Theorems.hex_fa.hex_a2.Thm_GlobalTheory_LiftTest_main
import Theorems.hex_de.hex_3a.Thm_GlobalTheory_PullInt_main
import Theorems.hex_94.hex_82.Thm_GlobalTheory_PullIntegral_main
import Theorems.hex_66.hex_0a.Thm_GlobalTheory_RatioVal_main
import Theorems.hex_45.hex_f2.Thm_GlobalTheory_SecRingIso_Corresp_symm
import Theorems.hex_19.hex_d1.Thm_GlobalTheory_T_uniformisation_torsion_maps_compatible_in_level
import Theorems.hex_31.hex_39.Thm_GlobalTheory_ThetaLin_main
import Theorems.hex_d1.hex_e7.Thm_GlobalTheory_ThickDiv_main
import Theorems.hex_25.hex_f4.Thm_GlobalTheory_TorsionIso_torsion_eq
import Theorems.hex_cc.hex_1e.Thm_GlobalTheory_TorusExt_isNsmul_iff_eq
import Theorems.hex_17.hex_5c.Thm_GlobalTheory_TwistBC_main
import Theorems.hex_1a.hex_89.Thm_GlobalTheory_UT_AdicValSum_main
import Theorems.hex_d8.hex_ea.Thm_GlobalTheory_UT_CoefVal_main
import Theorems.hex_b8.hex_89.Thm_GlobalTheory_UT_PhiOrder_main
import Theorems.hex_1b.hex_db.Thm_GlobalTheory_UT_ProdConv_main
import Theorems.hex_1a.hex_e6.Thm_GlobalTheory_UT_PullDescent_main
import Theorems.hex_03.hex_71.Thm_GlobalTheory_UT_PullExp_main
import Theorems.hex_b4.hex_1a.Thm_GlobalTheory_UT_SymFrame_main
import Theorems.hex_e8.hex_92.Thm_GlobalTheory_UT_ThetaConstVal_main
import Theorems.hex_d8.hex_5c.Thm_GlobalTheory_UT_TxVal_main
import Theorems.hex_b5.hex_29.Thm_GlobalTheory_UT_gt_onto_divisible_kernel
import Theorems.hex_9a.hex_8a.Thm_GlobalTheory_UnifPullRig_CompatAlong_stalk
import Theorems.hex_98.hex_ae.Thm_GlobalTheory_UnifPullRig_RigAlong_stalk
import Theorems.hex_4f.hex_35.Thm_GlobalTheory_UnitBallFree_main
import Theorems.hex_30.hex_ec.Thm_GlobalTheory_ValuedPrincipal_main
import Theorems.hex_d4.hex_67.Thm_GlobalTheory_ZH_PsiForm_main
import Theorems.hex_68.hex_7e.Thm_GlobalTheory_existsUnique_thetaConst
import Theorems.hex_d3.hex_07.Thm_ReciprocityTheory_AnForm_R_WData_trans
import Theorems.hex_dc.hex_0a.Thm_ReciprocityTheory_ChartRestriction_G_Geo_Tor_LBIso_symm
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
open CategoryTheory Limits MonoidalCategory CartesianMonoidalCategory MonObj AlgebraicGeometry
open scoped CategoryTheory.Obj
open ReciprocityTheory.ChartRestriction.G ReciprocityTheory.ChartRestriction.G.Semi ReciprocityTheory.ChartRestriction.G.Geo.Tor ReciprocityTheory.ChartRestriction.G.DVR GlobalTheory.ZH GlobalTheory.UT
open ReciprocityTheory.ChartRestriction.G.Out
attribute [local instance] Over.cartesianMonoidalCategory
noncomputable section
open GlobalTheory GlobalTheory.ZH GlobalTheory.ZH.TestVal
variable {o Ω : Type} [CommRing o] [Field Ω] [Algebra o Ω] {S : ThetaSys o Ω} {ρ : S.Real} {p : ℕ} [Fact p.Prime]
  {y₀ : S.R →+* PadicAlgCl p} (u : ρ.UTest p y₀)
open GlobalTheory.TorusExt
attribute [local instance] gtGroup
namespace GlobalTheory.ZH.TestVal
theorem _root_.solution : LL → TwistBCSpanStatement → TWM.VRatioGtStatement → TWStatement → UUStatement →
    AllUV fun {V} _ _ _ {ϖ} hϖ {D} Q {F} _ _ {v} hv {A} {G} _ _ U => ∀ w₀ rig, NormW U.toUnifPre w₀ rig →
      ∀ (th : SecA A F 1) (ϑ : Fam D.toPre F 1), U.ExpandsF F 1 w₀ th ϑ → Prim D Q v ϑ →
      ∀ (m : ℕ), Odd m → IsUnit (m : V) → ∀ (p : QkPt D.toPre F m) x, QkToAkU U.toUnifPre F m p x →
        (∀ e (c : F), IsTorsFrame A rig m x e → (∀ z J, Good A.L z J → sA th (ptSecT A.A x).left z J = @id ((TFK (R := V) F).left.presheaf.stalk z) (cst (R := V) F z c) * (val (powFrame A.A A.L x e ((1 : ℕ) : ℤ)) (𝟙 _) z J).val) →
          (∀ q : ℚ, (∀ χ, q ≤ (Q (m • χ + p.y) : ℚ) / (m ^ 2 : ℕ)) → (q : WithTop ℚ) ≤ v c) ∧
            (v c = 0 → ∃ z, p.y = m • z)) ∧
        ∀ n, 2 ≤ n → n ∣ m → p.y = 0 → ∃ (p' : QkPt D.toPre F m) (x' : _), p'.y = 0 ∧
          QkToAkU U.toUnifPre F m p' x' ∧ (x' * x⁻¹) ^ n = 1 ∧
          ∀ e (c : F), IsTorsFrame A rig m x' e → (∀ z J, Good A.L z J → sA th (ptSecT A.A x').left z J = @id ((TFK (R := V) F).left.presheaf.stalk z) (cst (R := V) F z c) * (val (powFrame A.A A.L x' e ((1 : ℕ) : ℤ)) (𝟙 _) z J).val) → v c = 0 := by
  intro hL h₁ h₂ h₃ h₄ V _ _ _ _ hc ϖ hϖ D Q hQ F _ _ _ v hv A G _ _ hG U w₀ rig hN th ϑ hE hP m hm hu p x hx
  have hA : AdmBase V (IsLocalRing.maximalIdeal V) := ⟨inferInstance, inferInstance, inferInstance, hc⟩
  have hB := D.tau_bimult
  have m2 : m ^ 2 ≠ 0 := (pow_pos hm.pos 2).ne'
  obtain ⟨ua₁, ua₂⟩ := ThetaConstVal.main hL h₁ h₂ h₃ h₄ V hc ϖ hϖ D Q hQ F v hv A G hG U w₀ rig hN th ϑ hE hP m hm hu
  have up := GlobalTheory.T.uniformisation_torsion_maps_compatible_in_level hL V _ hA D A G hG U F m m (m ^ 2) hm.pos hm.pos (sq m)
  obtain ⟨g, hg⟩ := (gt_onto_divisible_kernel hL V _ hA D F).2.1 m hm.pos p.g
  have hg' := (isNsmul_iff_eq _ _ _).1 hg
  let q : QkPt D.toPre F (m ^ 2) := qkMk hB p.y g (by rw [sq, mul_smul, ← hg', qk_nsmul hB])
  obtain ⟨f, f₁, -⟩ := GlobalTheory.TorsionIso.torsion_eq hL V _ hA D A G hG U F (m ^ 2) (pow_pos hm.pos 2)
  obtain ⟨f', f₁', -⟩ := GlobalTheory.TorsionIso.torsion_eq hL V _ hA D A G hG U F m hm.pos
  have hq : QkToAkU U.toUnifPre F (m ^ 2) q (f q) := (f₁ _ _).2 rfl
  obtain rfl : x = f q ^ m := ((f₁' _ _).1 hx).trans ((f₁' _ _).1 ((up p q _).2 rfl hg hq)).symm
  refine ⟨fun e c he hval => ?_, fun n hn hnm hy => ?_⟩
  · obtain ⟨⟨t, c₀⟩, hT, -⟩ := GlobalTheory.existsUnique_thetaConst hL V A F rig hN.2.1 m hm th (f q) (hq w₀ hN.1).1
    rw [← val_eq_of_pow_eq v m2 (pow_eq_of_thC hL.1.globalFns hm hT he hval)]
    exact ua₁ q _ t c₀ hq hT
  · obtain ⟨q', x', t, c₀, hy', hq', hpow, hT, h0⟩ := ua₂ n hn hnm q _ hy hq
    let p' : QkPt D.toPre F m := qkMk hB q'.y (m • q'.g) (by rw [← mul_smul, ← sq, qk_nsmul hB])
    refine ⟨p', x' ^ m, hy', (up p' q' x').2 rfl ((isNsmul_iff_eq _ _ _).2 rfl) hq', hpow, fun e c he hval => ?_⟩
    rw [← val_eq_of_pow_eq v m2 (pow_eq_of_thC hL.1.globalFns hm hT he hval), h0]
end GlobalTheory.ZH.TestVal
