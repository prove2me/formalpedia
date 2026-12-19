-- Prove2me | solution 1 for UpperTheory.ConvolutionTheory.BW.Pair.le_qht
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-3
-- created : 2026-12-19T01:01:47.971484+00:00
-- url     : https://prove2.me/submissions/5cb3340a-9981-4edd-93aa-2de66c06c726

import Definitions.hex_a7.hex_2a.Def_Development_AutomorphicArithmetic_Foundations_Convolution_BlockHeckeSlices_SliceShift
import Definitions.hex_cc.hex_15.Def_Development_AutomorphicArithmetic_AutomorphicVarieties_BuildingsResidueChars_BlockEmbeddingFiniteAdelicGLCompatContinuous
import Definitions.hex_44.hex_ab.Def_Development_AutomorphicArithmetic_AutomorphicVarieties_BuildingsResidueChars_HeightBlockEmbeddingLe
import Definitions.hex_d7.hex_68.Def_Development_AutomorphicArithmetic_AutomorphicVarieties_BuildingsResidueChars_ContinuousConstantTerm
import Definitions.hex_b0.hex_8c.Def_Development_AutomorphicArithmetic_AutomorphicVarieties_BuildingsResidueChars_ConstantTermLeviRationalLeftInvariant
import Definitions.hex_7e.hex_62.Def_Development_AutomorphicArithmetic_AutomorphicVarieties_BuildingsResidueChars_HasModerateGrowthConstantTerm
import Definitions.hex_83.hex_c1.Def_Development_AutomorphicArithmetic_WhittakerHecke_BlockDiagonalEqLeviEmbedding
import Definitions.hex_2b.hex_98.Def_Development_AutomorphicArithmetic_Foundations_Convolution_BlockHeckeSlices_ContinuousLev
import Theorems.hex_d3.hex_c5.Thm_UpperTheory_ConvolutionTheory_BW_Pair_one_le_qht
import Theorems.hex_a5.hex_ac.Thm_Formalism_L2_DIV_DivClauses_height
import Theorems.hex_a8.hex_7f.Thm_Formalism_L2_Indef_IndefCols_height
import Theorems.hex_e1.hex_30.Thm_Formalism_L2_Pj_IsCoreIso_trans
import Theorems.hex_51.hex_7a.Thm_Formalism_MainNotions_G_EpDef_le
import Theorems.hex_c3.hex_34.Thm_Formalism_MainNotions_G_KapIDef_le
import Theorems.hex_95.hex_22.Thm_GlobalTheory_CoverDS_UnitEquiv_trans
import Theorems.hex_b6.hex_b7.Thm_GlobalTheory_IwahoriInj_Inj_trans
import Theorems.hex_60.hex_54.Thm_GlobalTheory_LocalQuad_HermClass_Congr_trans
import Theorems.hex_70.hex_2c.Thm_GlobalTheory_QuadSymbol_NormBaseChange_NormsEscape_trans
import Theorems.hex_2e.hex_33.Thm_GlobalTheory_RingIface_X_le
import Theorems.hex_cb.hex_c2.Thm_GlobalTheory_SmGL_IsSubquotient_trans
import Theorems.hex_c1.hex_00.Thm_GlobalTheory_ULie_Before_trans
import Theorems.hex_c6.hex_e9.Thm_GroundTheory_Automorphic_AutomorphicForm_height_pos
import Theorems.hex_a0.hex_95.Thm_GroundTheory_Automorphic_Spherical_DomLE_trans
import Theorems.hex_dc.hex_76.Thm_GroundTheory_Automorphic_UnitaryRep_IsEquivalent_trans
import Theorems.hex_1b.hex_8a.Thm_ReciprocityTheory_ChartRestriction_G_Geo_Tor_LBIso_trans


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open MeasureTheory NumberField IsDedekindDomain GlobalTheory.CuspRep GlobalTheory.CompanionTheory.CTFin
open GroundTheory.Automorphic GroundTheory.Automorphic.Reduction GroundTheory.Automorphic.RightCosetSpace
open PositivityTheory.Rg.Tf.Core (qht)
open UpperTheory UpperTheory.ConvolutionTheory UpperTheory.ConvolutionTheory.BW UpperTheory.ConvolutionTheory.BW.Pair
variable {E : Type} [Field E] [NumberField E] {r s : ℕ}
namespace UpperTheory.ConvolutionTheory.BW.Pair
theorem _root_.solution {F : AdelicGLn.AdelicGL E r → ℂ} (hF : AutomorphicForm.IsLeftInvariant F) {B : ℝ} {N : ℕ} (hB : 0 ≤ B)
    (h : ∀ x : normOneGL E r, ‖F x‖ ≤ B * AutomorphicForm.height (x : AdelicGLn.AdelicGL E r) ^ N) (x : normOneGL E r) :
    ‖F x‖ ≤ B * 2 ^ N * qht x ^ N := by
  have h1 := one_le_qht x
  obtain ⟨γ, hγ⟩ := exists_lt_of_ciInf_lt (show qht x < 2 * qht x by linarith)
  obtain ⟨γ', hγ'⟩ := Subgroup.mem_subgroupOf.1 γ.2
  have e : F ((γ : normOneGL E r) * x : normOneGL E r) = F x := by
    change F (((γ : normOneGL E r) : AdelicGLn.AdelicGL E r) * x) = F x
    rw [← hγ']
    exact hF γ' x
  rw [← e, mul_assoc, ← mul_pow]
  exact (h _).trans (mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (AutomorphicForm.height_pos _).le hγ.le N) hB)
end UpperTheory.ConvolutionTheory.BW.Pair
