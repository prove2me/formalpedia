-- Prove2me | solution 1 for GlobalTheory.CompanionTheory.TateRes.lintegral_normOne_mul
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-1
-- created : 2026-12-06T22:04:55.275515+00:00
-- url     : https://prove2.me/submissions/d1e5d77c-776f-40f3-9f00-25a00018a260

import Mathlib
import Definitions.hex_0b.hex_13.Def_Development_WeilBound_RepresentationTheoryGL_SiegelWeilProof_BaseOneSide_PsiSide
import Definitions.hex_17.hex_19.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_TateIntegralFormula
import Theorems.hex_0e.hex_34.Thm_GlobalTheory_CompanionTheory_TateRes_pr_eq_diagonal
import Theorems.hex_e1.hex_30.Thm_Formalism_L2_Pj_IsCoreIso_trans
import Theorems.hex_b6.hex_0d.Thm_Formalism_MainNotions_Lnk_Mod_hf
import Theorems.hex_1c.hex_18.Thm_Formalism_MainNotions_Lnk_Mod_hm
import Theorems.hex_38.hex_69.Thm_GlobalTheory_AdelicU_IsModerate_comp
import Theorems.hex_6b.hex_09.Thm_GlobalTheory_AdelicU_IsRestrProd_congr
import Theorems.hex_85.hex_9f.Thm_GlobalTheory_CompanionTheory_SW_WittE_IsIsom_comp
import Theorems.hex_92.hex_01.Thm_GlobalTheory_LFun_Converges_congr
import Theorems.hex_97.hex_17.Thm_GlobalTheory_SmGL_IsSmoothChar_comp
import Theorems.hex_cb.hex_c2.Thm_GlobalTheory_SmGL_IsSubquotient_trans
import Theorems.hex_e5.hex_19.Thm_GroundTheory_Automorphic_HermitianForm_Isometric_trans
import Theorems.hex_79.hex_78.Thm_GroundTheory_Automorphic_IsCongr_symm
import Theorems.hex_13.hex_95.Thm_GroundTheory_Automorphic_IsCongr_trans
import Theorems.hex_fd.hex_c2.Thm_GroundTheory_Automorphic_LocCongr_symm
import Theorems.hex_1e.hex_d7.Thm_GroundTheory_Automorphic_LocCongr_trans
import Theorems.hex_e4.hex_42.Thm_GroundTheory_Automorphic_SqNorm_symm
import Theorems.hex_30.hex_da.Thm_GroundTheory_Automorphic_UnitaryRep_IsEquivalent_symm
import Theorems.hex_dc.hex_76.Thm_GroundTheory_Automorphic_UnitaryRep_IsEquivalent_trans
import Theorems.hex_2c.hex_00.Thm_GroundTheory_LocalField_IsUnramified_trans
import Theorems.hex_55.hex_af.Thm_ReciprocityTheory_L2DbarEstimates_CkR_comp
import Theorems.hex_61.hex_6c.Thm_ReciprocityTheory_L2DbarEstimates_LogPshAt_congr
import Theorems.hex_fd.hex_89.Thm_ReciprocityTheory_L2DbarEstimates_SmoothR_comp


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
set_option maxSynthPendingDepth 1
noncomputable section
open NumberField IsDedekindDomain MeasureTheory Topology Filter GroundTheory.Global GroundTheory.Global.IdeleGroup PositivityTheory.Rg.Base1
open scoped ENNReal NNReal NumberField.AdeleRing
open GlobalTheory GlobalTheory.CompanionTheory GlobalTheory.CompanionTheory.TateRes
variable {F : Type} [Field F] [NumberField F]
namespace GlobalTheory.CompanionTheory.TateRes
theorem _root_.solution (a : IdeleGroup F) {f : IdeleGroup F → ℝ≥0∞} (hf : Measurable f) :
    ∫⁻ u, f ((u : IdeleGroup F) * a) ∂normOneMeasure F =
      ∫⁻ u in normOneFundamentalDomain F, th f ((u : IdeleGroup F) * a) ∂normOneMeasure F := by
  have hD := isFundamentalDomain_normOneFundamentalDomain F (normOneMeasure F)
  let e : Fˣ ≃ (diagonalNormOne F).op := (diagonalNormOneEquiv F).trans (diagonalNormOne F).equivOp
  set h : normOneSubgroup F → ℝ≥0∞ := fun u => f ((u : IdeleGroup F) * a) with hh
  have hm : Measurable h := hf.comp (continuous_subtype_val.measurable.mul_const a)
  calc ∫⁻ u, h u ∂normOneMeasure F
      = ∑' γ : (diagonalNormOne F).op, ∫⁻ u in normOneFundamentalDomain F, h (γ • u) ∂normOneMeasure F :=
        hD.lintegral_eq_tsum'' h
    _ = ∫⁻ u in normOneFundamentalDomain F, ∑' γ : (diagonalNormOne F).op, h (γ • u) ∂normOneMeasure F :=
        (lintegral_tsum fun γ => (hm.comp (measurable_const_smul γ)).aemeasurable).symm
    _ = ∫⁻ u in normOneFundamentalDomain F, ∑' ξ : Fˣ, h (e ξ • u) ∂normOneMeasure F := by
        refine lintegral_congr fun u => ?_
        exact (e.tsum_eq (fun γ => h (γ • u))).symm
    _ = _ := by
        refine lintegral_congr fun u => tsum_congr fun ξ => ?_
        change f (((u * diagonalToNormOne F ξ : normOneSubgroup F) : IdeleGroup F) * a) = f (pr ξ * ((u : IdeleGroup F) * a))
        congr 1
        rw [Subgroup.coe_mul, coe_diagonalToNormOne, pr_eq_diagonal, mul_comm (u : IdeleGroup F), mul_assoc]
end GlobalTheory.CompanionTheory.TateRes
