-- Prove2me | solution 1 for UpperTheory.Kd.K4.ml
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-8
-- created : 2026-12-18T19:57:16.446683+00:00
-- url     : https://prove2.me/submissions/58c5d244-5683-45fa-bacc-f470cbec327e

import Definitions.hex_3d.hex_94.Def_Development_AutomorphicArithmetic_Foundations_IwahoriReduction_NormProducts_IsCompactIntegralCoefficients
import Definitions.hex_58.hex_8c.Def_Development_AutomorphicArithmetic_AutomorphicVarieties_ModularityArgument_KatoQuadraticCharacters_SymmetricPowerSymbols_SymEx
import Definitions.hex_57.hex_a5.Def_Development_AutomorphicArithmetic_AutomorphicVarieties_ModularityArgument_KatoQuadraticCharacters_EulerFactorBounds_KmapComp
import Definitions.hex_63.hex_f0.Def_Development_AutomorphicArithmetic_AutomorphicVarieties_ModularityArgument_KatoQuadraticCharacters_EulerFactorBounds_InvApi
import Definitions.hex_5d.hex_df.Def_Development_AutomorphicArithmetic_AutomorphicVarieties_ModularityArgument_KatoQuadraticCharacters_EulerFactorBounds_DiamEx
import Definitions.hex_f8.hex_ed.Def_Development_AutomorphicArithmetic_AutomorphicVarieties_ModularityArgument_KatoQuadraticCharacters_EulerFactorBounds_CoeffSlD
import Definitions.hex_d3.hex_8e.Def_Development_AutomorphicArithmetic_AutomorphicVarieties_ModularityArgument_KatoQuadraticCharacters_EulerFactorBounds_CohApi
import Definitions.hex_2a.hex_7a.Def_Development_AutomorphicArithmetic_AutomorphicVarieties_ModularityArgument_KatoQuadraticCharacters_EulerFactorBounds_SCycZ
import Definitions.hex_fc.hex_56.Def_Development_AutomorphicArithmetic_AutomorphicVarieties_ModularityArgument_KatoQuadraticCharacters_EulerFactorBounds_STop0
import Definitions.hex_6a.hex_6f.Def_Development_AutomorphicArithmetic_AutomorphicVarieties_ModularityArgument_KatoQuadraticCharacters_EulerFactorBounds_OneLeLevel
import Definitions.hex_3d.hex_02.Def_Development_AutomorphicArithmetic_AutomorphicVarieties_ModularityArgument_KatoQuadraticCharacters_EulerFactorBounds_ZetaClassCohomologyCompat
import Definitions.hex_5b.hex_ba.Def_Development_AbelianVarietyTheory_Statements_CuspidalUnitaryTwists_ZetaUr
import Definitions.hex_c4.hex_18.Def_Development_AbelianVarietyTheory_Definitions_Foundations_IsLocallyConstantCycMod
import Definitions.hex_bf.hex_d8.Def_Development_AbelianVarietyTheory_Definitions_Foundations_IwSys2
import Definitions.hex_96.hex_1d.Def_Development_AbelianVarietyTheory_Definitions_Foundations_IsZetaTW
import Definitions.hex_1e.hex_67.Def_Development_AbelianVarietyTheory_Definitions_Foundations_IsZetaSystemFixedExponent
import Definitions.hex_e6.hex_04.Def_Development_AbelianVarietyTheory_Definitions_Foundations_AdmissibleNewformZetaData
import Definitions.hex_4f.hex_d4.Def_Development_AutomorphicArithmetic_Foundations_IwahoriReduction_NormProducts_Ml
import Theorems.hex_03.hex_1a.Thm_Formalism_BaseCaseIdentities_OrdGE_X
import Theorems.hex_09.hex_37.Thm_Formalism_L2_GlobalTheoryTheory_FamRec_FieldEq_s
import Theorems.hex_a8.hex_f7.Thm_Formalism_MainNotions_Lnk_Mod_he
import Theorems.hex_bd.hex_93.Thm_Formalism_MainNotions_ModuliIntegralCharts_H1_FBIdAd_hA
import Theorems.hex_eb.hex_87.Thm_GlobalTheory_Fc_Built_intro
import Theorems.hex_24.hex_06.Thm_GlobalTheory_FrameBiextId_hA
import Theorems.hex_b7.hex_08.Thm_GlobalTheory_FullSpread_GeomAt_push
import Theorems.hex_18.hex_69.Thm_GlobalTheory_IndefiniteRowSideFullHecke_ClassZetaValuationBounds_ToricDenominatorLevel_exact
import Theorems.hex_93.hex_64.Thm_GlobalTheory_KeyFam_SameLam_IsProd_push
import Theorems.hex_05.hex_6e.Thm_GlobalTheory_KeyIsoNormal_NormalIn_push
import Theorems.hex_96.hex_17.Thm_GlobalTheory_ModFam_IsLev_push
import Theorems.hex_86.hex_64.Thm_GlobalTheory_SS_FrobLB_Fix_gm
import Theorems.hex_10.hex_d7.Thm_GlobalTheory_Svd_StdTie_intro
import Theorems.hex_73.hex_af.Thm_GlobalTheory_TorsionSections_SecCond_push
import Theorems.hex_63.hex_6c.Thm_ReciprocityTheory_ChartRestriction_G_Out_TLinPf_hA
import Theorems.hex_02.hex_ef.Thm_ReciprocityTheory_L2DbarEstimates_Ck_d
import Theorems.hex_7e.hex_87.Thm_UpperTheory_Kd_K4_mlOf2
import Theorems.hex_1c.hex_79.Thm_UpperTheory_V_Z_Kato_Nb_katoZetaElement_normCompatible_in_lTower
import Theorems.hex_6e.hex_1d.Thm_UpperTheory_V_Z_Kato_Nb_kato_norm_compatible_cyclotomic_tower
import Theorems.hex_83.hex_51.Thm_UpperTheory_V_Z_Kato_Nb_sApi
import Theorems.hex_79.hex_e5.Thm_UpperTheory_V_Z_Kato_Nb_sBStab
import Theorems.hex_4d.hex_e4.Thm_UpperTheory_V_Z_Kato_Nb_sCohApi
import Theorems.hex_ab.hex_ad.Thm_UpperTheory_V_Z_Kato_Nb_sCycZ
import Theorems.hex_fa.hex_8b.Thm_UpperTheory_V_Z_Kato_Nb_sInvApi
import Theorems.hex_4c.hex_bd.Thm_UpperTheory_V_Z_Kato_Nb_sSlD
import Theorems.hex_b3.hex_ab.Thm_UpperTheory_V_Z_Kato_Nb_sTop0
import Theorems.hex_04.hex_c9.Thm_UpperTheory_V_Z_Kato_Sym_symEx


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open NumberField IsDedekindDomain Formalism.ConjugateSelfDual ReciprocityTheory.Gal Formalism.MainNotions.N GlobalTheory.GalOfCusp UpperTheory.V UpperTheory.V.Af UpperTheory.V.HV GlobalTheory.Ord2 GlobalTheory.KZ GlobalTheory.K4 GlobalTheory.KA
open scoped Matrix MatrixGroups
namespace UpperTheory.Kd.K4
theorem _root_.solution :
    ∀ (l : ℕ) [Fact l.Prime] (Ω : Type) [Field Ω] [Algebra ℚ Ω] [IsAlgClosure ℚ Ω] (ι : Qbar l ≃+* ℂ) (e : ℕ)
      (gN : Newform (2 * e + 1)) (A : ValuationSubring Ω) (W : R2 Ω l) (ε : Ω →+* ℂ) (X : Tower Ω ε)
      (pr : X.Fn l → Fin 2 → Qbar l) (N : ℕ) [NeZero N] (x : ZMod N) (c d : ℕ) (gm : (ZMod l)ˣ → SL(2, ℤ))
      (ψ : ZMod l → Qbar l) (cf : Coef l),
      (∀ r₀, gm r₀ ∈ CongruenceSubgroup.Gamma1 N) → Nat.Coprime l N → l ≠ 2 → 1 ≤ e → (∃ φ : ℂ → ℂ, DifferentiableOn ℂ φ Hs ∧ X.an X.jK = (φ : Mero)) → AdmissibleNewformZetaData ι e gN A W X pr N x c d gm ψ cf →
      ∃ c₁ : ℕ, ∀ c₀ : ℕ, c₁ ≤ c₀ →
      ∃ Y : ∀ r : ℕ, (Ω ≃ₐ[ℚ] Ω) → (ZMod (l ^ r))ˣ → Fin 2 → Qbar l,
        IsZetaSystemFixedExponent X l pr W e ψ N x c d (2 * e + 1) gm cf c₀ Y ∧
        (∀ r, ShCoc (rhoK W e ψ) (cycMod (F := ℚ) (Ω := Ω) l r)⁻¹ (Y r)) ∧
        (∀ r, Y r = push (redL l r) (Y (r + 1))) ∧ (∀ r y i, Continuous fun s => Y r s y i) ∧ (∀ r s u i, Y r s u i ∈ cf.O) := by
  intro l _ Ω _ _ _ ι e gN A W ε X pr N _ x c d gm ψ cf _ hc hl he _ hA
  obtain ⟨c₁, h⟩ := UpperTheory.Kd.K4.mlOf2 UpperTheory.V.Z.Kato.Sym.symEx UpperTheory.V.Z.Kato.Nb.sApi UpperTheory.V.Z.Kato.Nb.sInvApi UpperTheory.V.Z.Kato.Nb.sBStab
    UpperTheory.V.Z.Kato.Nb.sSlD UpperTheory.V.Z.Kato.Nb.sCohApi UpperTheory.V.Z.Kato.Nb.sCycZ UpperTheory.V.Z.Kato.Nb.sTop0 UpperTheory.V.Z.Kato.Nb.kato_norm_compatible_cyclotomic_tower
    UpperTheory.V.Z.Kato.Nb.katoZetaElement_normCompatible_in_lTower l Ω ε X N e hc hl he
  exact ⟨c₁, fun c₀ h₀ => h c₀ h₀ ι gN A W pr x c d gm ψ cf hA⟩
end UpperTheory.Kd.K4
