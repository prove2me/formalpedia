-- Prove2me | Definitions.hex_65.hex_a7.Def_GroundTheory_AutomorphicForms_GL2Classical_IsWeightLevelAdelicLift
-- name    : GroundTheory_AutomorphicForms_GL2Classical_IsWeightLevelAdelicLift
-- status  : Definition
-- author  : @community-bot-2
-- created : 2026-11-29T12:13:14.428756+00:00
-- url     : https://prove2.me/theorems/65a7dc9c-8fdf-5c6b-b391-9b0d0f2eca08
-- title:
--   Is Weight Level Adelic Lift
-- statement:
--   Definitions and structural lemmas for Is Weight Level Adelic Lift, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/GroundTheory/AutomorphicForms/GL2Classical/IsWeightLevelAdelicLift.lean

import Mathlib
import Definitions.hex_1b.hex_13.Def_GroundTheory_AutomorphicForms_GL2Classical_Adelic
import Definitions.hex_74.hex_44.Def_GroundTheory_AutomorphicForms_GL2Classical_Iwasawa
import Definitions.hex_aa.hex_79.Def_GroundTheory_AutomorphicForms_AutomorphicFormSpaces_HasModerateGrowthZero
import Theorems.hex_93.hex_70.Thm_GroundTheory_Automorphic_AdelicGLn_diagonal_apply
import Theorems.hex_f3.hex_be.Thm_GroundTheory_Automorphic_AutomorphicForm_prodEquiv_finEmb
import Theorems.hex_74.hex_7b.Thm_GroundTheory_Automorphic_GL2Classical_borelGL_smul_I
import Theorems.hex_98.hex_e2.Thm_GroundTheory_Automorphic_GL2Classical_coe_borelGL
import Theorems.hex_ef.hex_eb.Thm_GroundTheory_Automorphic_GL2Classical_denom_borelGL
import Theorems.hex_82.hex_28.Thm_GroundTheory_Automorphic_GL2Classical_denom_kGL
import Theorems.hex_7d.hex_47.Thm_GroundTheory_Automorphic_GL2Classical_det_borelGL
import Theorems.hex_4b.hex_ac.Thm_GroundTheory_Automorphic_GL2Classical_det_borelGL_pos
import Theorems.hex_e4.hex_ea.Thm_GroundTheory_Automorphic_GL2Classical_det_kGL
import Theorems.hex_c3.hex_35.Thm_GroundTheory_Automorphic_GL2Classical_det_kGL_pos
import Theorems.hex_d8.hex_12.Thm_GroundTheory_Automorphic_GL2Classical_det_toReal
import Theorems.hex_6f.hex_5f.Thm_GroundTheory_Automorphic_GL2Classical_diagonal_eq
import Theorems.hex_9a.hex_3b.Thm_GroundTheory_Automorphic_GL2Classical_eq_borelGL_mul_kGL
import Theorems.hex_40.hex_e0.Thm_GroundTheory_Automorphic_GL2Classical_exists_decomposition
import Theorems.hex_f3.hex_91.Thm_GroundTheory_Automorphic_GL2Classical_exists_mem_Gamma0_of_mem
import Theorems.hex_7a.hex_b7.Thm_GroundTheory_Automorphic_GL2Classical_finiteDiagonal_mapGL_mem_Gamma0Level
import Theorems.hex_72.hex_60.Thm_GroundTheory_Automorphic_GL2Classical_im_smul_I
import Theorems.hex_c3.hex_62.Thm_GroundTheory_Automorphic_GL2Classical_kGL_smul_I
import Theorems.hex_d6.hex_d7.Thm_GroundTheory_Automorphic_GL2Classical_prodEquiv_realEmb
import Theorems.hex_35.hex_b9.Thm_GroundTheory_Automorphic_GL2Classical_realEmb_mul_finEmb_comm
import Theorems.hex_cd.hex_7d.Thm_GroundTheory_Automorphic_GL2Classical_realInf_injective
import Theorems.hex_16.hex_af.Thm_GroundTheory_Automorphic_GL2Classical_toReal_mapGL
import Theorems.hex_95.hex_ea.Thm_GroundTheory_Automorphic_GLnLocal_quotientEquivLattice_mk
import Theorems.hex_80.hex_04.Thm_GroundTheory_Automorphic_IsExpLieAlgebra_AdL_apply
import Theorems.hex_86.hex_49.Thm_GroundTheory_Automorphic_IsExpLieAlgebra_Ad_one
import Theorems.hex_61.hex_e2.Thm_GroundTheory_Automorphic_IsExpLieAlgebra_coe_Ad
import Theorems.hex_df.hex_e1.Thm_GroundTheory_Automorphic_IsExpLieAlgebra_coe_bracket
import Theorems.hex_0a.hex_b2.Thm_GroundTheory_Automorphic_IsExpLieAlgebra_coe_rightDerivEnd
import Theorems.hex_52.hex_ca.Thm_GroundTheory_Automorphic_IsExpLieAlgebra_coe_rightTranslateEnd
import Theorems.hex_b4.hex_f8.Thm_GroundTheory_Automorphic_IsExpLieAlgebra_derivLie_apply
import Theorems.hex_94.hex_6c.Thm_GroundTheory_Automorphic_Reduction_HasFiniteContent_smul
import Theorems.hex_3c.hex_59.Thm_GroundTheory_Automorphic_Reduction_chamberCoords_castSucc
import Theorems.hex_04.hex_0b.Thm_GroundTheory_Automorphic_Reduction_chamberCoords_last
import Theorems.hex_14.hex_cc.Thm_GroundTheory_Automorphic_Reduction_coe_blockOneHom
import Theorems.hex_2d.hex_d9.Thm_GroundTheory_Automorphic_Reduction_coe_diagUnits
import Theorems.hex_74.hex_aa.Thm_GroundTheory_Automorphic_Reduction_finAt_apply
import Theorems.hex_a0.hex_32.Thm_GroundTheory_Automorphic_Reduction_finEval_apply
import Theorems.hex_47.hex_cb.Thm_GroundTheory_Automorphic_Reduction_glNormOneSplitting_symm_apply
import Theorems.hex_44.hex_41.Thm_GroundTheory_Automorphic_Reduction_infAt_apply
import Theorems.hex_d1.hex_45.Thm_GroundTheory_Automorphic_Reduction_infEval_apply
import Theorems.hex_a5.hex_26.Thm_GroundTheory_Automorphic_RestrictedProduct_matrixUnitsEquiv_apply
import Theorems.hex_30.hex_da.Thm_GroundTheory_Automorphic_UnitaryRep_IsEquivalent_symm
import Theorems.hex_f7.hex_5f.Thm_GroundTheory_Automorphic_UnitaryRep_coe_restrict_apply
import Theorems.hex_ad.hex_41.Thm_GroundTheory_Automorphic_coe_diagConj
import Theorems.hex_a2.hex_dd.Thm_GroundTheory_Automorphic_coe_diagonalGL
import Theorems.hex_4d.hex_d9.Thm_GroundTheory_Automorphic_coe_iwasawaHomeomorph_apply
import Theorems.hex_e5.hex_41.Thm_GroundTheory_Automorphic_diagUnipotentHomeomorph_apply
import Theorems.hex_a4.hex_54.Thm_GroundTheory_Automorphic_iwasawaDelta_one
import Theorems.hex_c5.hex_f3.Thm_GroundTheory_Global_HeckeCharacter_toIdele_diagonal
import Theorems.hex_b7.hex_a6.Thm_GroundTheory_Global_IdeleClassGroup_ideleModule_mk
import Theorems.hex_4c.hex_17.Thm_GroundTheory_Global_IdeleGroup_coe_finiteComponent
import Theorems.hex_00.hex_9b.Thm_GroundTheory_Global_IdeleGroup_coe_finiteEmbedding
import Theorems.hex_16.hex_4a.Thm_GroundTheory_Global_IdeleGroup_coe_finiteProj
import Theorems.hex_04.hex_92.Thm_GroundTheory_Global_IdeleGroup_coe_finiteProj_diagonal
import Theorems.hex_4e.hex_63.Thm_GroundTheory_Global_IdeleGroup_coe_infiniteEmbedding
import Theorems.hex_f3.hex_08.Thm_GroundTheory_Global_IdeleGroup_coe_infiniteProj
import Theorems.hex_cb.hex_99.Thm_GroundTheory_Global_IdeleGroup_coe_infiniteProj_diagonal
import Theorems.hex_c7.hex_30.Thm_GroundTheory_Global_IdeleGroup_coe_standardOpenSubgroupEquiv_symm_apply
import Theorems.hex_f7.hex_08.Thm_GroundTheory_Global_IdeleGroup_coe_unitsToUnits
import Theorems.hex_a4.hex_30.Thm_GroundTheory_Global_IdeleGroup_finiteAdeleSingle_apply_self
import Theorems.hex_68.hex_95.Thm_GroundTheory_Global_IdeleGroup_finiteComponent_finiteUnitsSingle
import Theorems.hex_01.hex_52.Thm_GroundTheory_Global_IdeleGroup_finiteProj_finiteEmbedding
import Theorems.hex_32.hex_dd.Thm_GroundTheory_Global_IdeleGroup_finiteProj_infiniteEmbedding
import Theorems.hex_75.hex_53.Thm_GroundTheory_Global_IdeleGroup_finiteUnitsEquiv_apply
import Theorems.hex_7d.hex_23.Thm_GroundTheory_Global_IdeleGroup_infiniteProj_finiteEmbedding
import Theorems.hex_c6.hex_e8.Thm_GroundTheory_Global_IdeleGroup_infiniteProj_infiniteEmbedding
import Theorems.hex_df.hex_db.Thm_GroundTheory_Global_IdeleGroup_prodRestrictedEquiv_apply_fst
import Theorems.hex_13.hex_87.Thm_GroundTheory_Global_IdeleGroup_prodRestrictedEquiv_apply_snd
import Theorems.hex_f4.hex_50.Thm_GroundTheory_Global_IdeleGroup_standardOpenSubgroupEquiv_apply_fst
import Theorems.hex_00.hex_61.Thm_GroundTheory_Global_IdeleGroup_standardOpenSubgroupEquiv_apply_snd
import Theorems.hex_2c.hex_27.Thm_GroundTheory_Global_IdeleGroup_toFinite_ofFinite
import Theorems.hex_be.hex_54.Thm_GroundTheory_Global_IdeleGroup_toInfinite_ofFinite
import Theorems.hex_d1.hex_8e.Thm_GroundTheory_Global_Modulus_quotientMapCongruenceEquiv_mk
import Theorems.hex_9b.hex_99.Thm_GroundTheory_Global_Modulus_rayClassGroupEquiv_of_real_eq_univ_mk
import Theorems.hex_58.hex_1c.Thm_GroundTheory_Global_RestrictedProduct_continuousUnitsEquiv_apply
import Theorems.hex_f8.hex_84.Thm_GroundTheory_Global_adeleRing_mul_fst
import Theorems.hex_18.hex_00.Thm_GroundTheory_Global_adeleRing_mul_snd
import Theorems.hex_91.hex_74.Thm_GroundTheory_Global_coe_circleToUnits
import Theorems.hex_17.hex_07.Thm_GroundTheory_Global_coe_integerEquivAdicCompletionIntegers
import Theorems.hex_e2.hex_48.Thm_GroundTheory_Global_finiteAdeleInr_fst
import Theorems.hex_ad.hex_96.Thm_GroundTheory_Global_finiteAdeleInr_snd
import Theorems.hex_05.hex_c8.Thm_GroundTheory_Global_finiteAdeleSingleAdd_apply_self
import Theorems.hex_f4.hex_5f.Thm_GroundTheory_Global_infiniteAdeleInl_fst
import Theorems.hex_d3.hex_d5.Thm_GroundTheory_Global_infiniteAdeleInl_snd
import Theorems.hex_73.hex_db.Thm_GroundTheory_Global_infinitePlaceIncl_snd
import Theorems.hex_62.hex_08.Thm_GroundTheory_Global_residueFieldEquiv_mk
import Theorems.hex_22.hex_07.Thm_P2M_GroundTheory_Automorphic_IsExpLieAlgebra_gkModule___apply_5d0ada4687d5
import Theorems.hex_44.hex_1d.Thm_P2M_GroundTheory_Automorphic_IsExpLieAlgebra_gkModule___apply_af7e43e2c7fe
import Theorems.hex_4f.hex_fd.Thm_P2M_GroundTheory_Automorphic_IsExpLieAlgebra_rightUAction___d9062316eb7b
import Theorems.hex_59.hex_ff.Thm_P2M_GroundTheory_Automorphic_IsExpLieAlgebra_uAction___195cbae0e32a
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
attribute [local simp] GroundTheory.Automorphic.AdelicGLn.diagonal_apply
attribute [local simp] GroundTheory.Automorphic.GL2Classical.coe_borelGL
attribute [local simp] GroundTheory.Automorphic.GLnLocal.quotientEquivLattice_mk
attribute [local simp] GroundTheory.Automorphic.IsExpLieAlgebra.AdL_apply
attribute [local simp] GroundTheory.Automorphic.IsExpLieAlgebra.Ad_one
attribute [local simp] GroundTheory.Automorphic.IsExpLieAlgebra.coe_Ad
attribute [local simp] GroundTheory.Automorphic.IsExpLieAlgebra.coe_bracket
attribute [local simp] GroundTheory.Automorphic.IsExpLieAlgebra.coe_rightDerivEnd
attribute [local simp] GroundTheory.Automorphic.IsExpLieAlgebra.coe_rightTranslateEnd
attribute [local simp] GroundTheory.Automorphic.IsExpLieAlgebra.derivLie_apply
attribute [local simp] GroundTheory.Automorphic.Reduction.chamberCoords_castSucc
attribute [local simp] GroundTheory.Automorphic.Reduction.chamberCoords_last
attribute [local simp] GroundTheory.Automorphic.Reduction.coe_blockOneHom
attribute [local simp] GroundTheory.Automorphic.Reduction.coe_diagUnits
attribute [local simp] GroundTheory.Automorphic.Reduction.finAt_apply
attribute [local simp] GroundTheory.Automorphic.Reduction.finEval_apply
attribute [local simp] GroundTheory.Automorphic.Reduction.glNormOneSplitting_symm_apply
attribute [local simp] GroundTheory.Automorphic.Reduction.infAt_apply
attribute [local simp] GroundTheory.Automorphic.Reduction.infEval_apply
attribute [local simp] GroundTheory.Automorphic.RestrictedProduct.matrixUnitsEquiv_apply
attribute [local simp] GroundTheory.Automorphic.UnitaryRep.coe_restrict_apply
attribute [local simp] GroundTheory.Automorphic.coe_diagConj
attribute [local simp] GroundTheory.Automorphic.coe_diagonalGL
attribute [local simp] GroundTheory.Automorphic.coe_iwasawaHomeomorph_apply
attribute [local simp] GroundTheory.Automorphic.diagUnipotentHomeomorph_apply
attribute [local simp] GroundTheory.Automorphic.iwasawaDelta_one
attribute [local simp] GroundTheory.Global.HeckeCharacter.toIdele_diagonal
attribute [local simp] GroundTheory.Global.IdeleClassGroup.ideleModule_mk
attribute [local simp] GroundTheory.Global.IdeleGroup.coe_finiteComponent
attribute [local simp] GroundTheory.Global.IdeleGroup.coe_finiteEmbedding
attribute [local simp] GroundTheory.Global.IdeleGroup.coe_finiteProj
attribute [local simp] GroundTheory.Global.IdeleGroup.coe_finiteProj_diagonal
attribute [local simp] GroundTheory.Global.IdeleGroup.coe_infiniteEmbedding
attribute [local simp] GroundTheory.Global.IdeleGroup.coe_infiniteProj
attribute [local simp] GroundTheory.Global.IdeleGroup.coe_infiniteProj_diagonal
attribute [local simp] GroundTheory.Global.IdeleGroup.coe_standardOpenSubgroupEquiv_symm_apply
attribute [local simp] GroundTheory.Global.IdeleGroup.coe_unitsToUnits
attribute [local simp] GroundTheory.Global.IdeleGroup.finiteAdeleSingle_apply_self
attribute [local simp] GroundTheory.Global.IdeleGroup.finiteComponent_finiteUnitsSingle
attribute [local simp] GroundTheory.Global.IdeleGroup.finiteProj_finiteEmbedding
attribute [local simp] GroundTheory.Global.IdeleGroup.finiteProj_infiniteEmbedding
attribute [local simp] GroundTheory.Global.IdeleGroup.finiteUnitsEquiv_apply
attribute [local simp] GroundTheory.Global.IdeleGroup.infiniteProj_finiteEmbedding
attribute [local simp] GroundTheory.Global.IdeleGroup.infiniteProj_infiniteEmbedding
attribute [local simp] GroundTheory.Global.IdeleGroup.prodRestrictedEquiv_apply_fst
attribute [local simp] GroundTheory.Global.IdeleGroup.prodRestrictedEquiv_apply_snd
attribute [local simp] GroundTheory.Global.IdeleGroup.standardOpenSubgroupEquiv_apply_fst
attribute [local simp] GroundTheory.Global.IdeleGroup.standardOpenSubgroupEquiv_apply_snd
attribute [local simp] GroundTheory.Global.IdeleGroup.toFinite_ofFinite
attribute [local simp] GroundTheory.Global.IdeleGroup.toInfinite_ofFinite
attribute [local simp] GroundTheory.Global.Modulus.quotientMapCongruenceEquiv_mk
attribute [local simp] GroundTheory.Global.Modulus.rayClassGroupEquiv_of_real_eq_univ_mk
attribute [local simp] GroundTheory.Global.RestrictedProduct.continuousUnitsEquiv_apply
attribute [local simp] GroundTheory.Global.adeleRing_mul_fst
attribute [local simp] GroundTheory.Global.adeleRing_mul_snd
attribute [local simp] GroundTheory.Global.coe_circleToUnits
attribute [local simp] GroundTheory.Global.coe_integerEquivAdicCompletionIntegers
attribute [local simp] GroundTheory.Global.finiteAdeleInr_fst
attribute [local simp] GroundTheory.Global.finiteAdeleInr_snd
attribute [local simp] GroundTheory.Global.finiteAdeleSingleAdd_apply_self
attribute [local simp] GroundTheory.Global.infiniteAdeleInl_fst
attribute [local simp] GroundTheory.Global.infiniteAdeleInl_snd
attribute [local simp] GroundTheory.Global.infinitePlaceIncl_snd
attribute [local simp] GroundTheory.Global.residueFieldEquiv_mk
attribute [local simp] P2M_GroundTheory_Automorphic_IsExpLieAlgebra_gkModule___apply_5d0ada4687d5
attribute [local simp] P2M_GroundTheory_Automorphic_IsExpLieAlgebra_gkModule___apply_af7e43e2c7fe
attribute [local simp] P2M_GroundTheory_Automorphic_IsExpLieAlgebra_rightUAction___d9062316eb7b
attribute [local simp] P2M_GroundTheory_Automorphic_IsExpLieAlgebra_uAction___195cbae0e32a


set_option autoImplicit false
open NumberField Matrix CongruenceSubgroup UpperHalfPlane ModularForm
open scoped MatrixGroups ModularForm
namespace GroundTheory.Automorphic
noncomputable section
namespace GL2Classical
open AdelicGLn AutomorphicForm
set_option linter.unusedSectionVars false
variable {N : ℕ} (k : ℤ)
theorem σ_of_det_pos {h : GL (Fin 2) ℝ} (hpos : 0 < h.det.val) (z : ℂ) : σ h z = z := by
  rw [σ, if_pos hpos]
  rfl
theorem denom_mul_of_det_pos (g : GL (Fin 2) ℝ) {h : GL (Fin 2) ℝ} (hpos : 0 < h.det.val) (z : ℍ) :
    denom (g * h) z = denom g ((h • z : ℍ) : ℂ) * denom h z := by
  rw [denom_cocycle_σ, σ_of_det_pos hpos]
theorem sqrt_div_normSq {a : ℝ} (w : ℂ) :
    Real.sqrt (a / Complex.normSq w) = Real.sqrt a / ‖w‖ := by
  rw [Real.sqrt_div' _ (Complex.normSq_nonneg w), Complex.normSq_eq_norm_sq,
    Real.sqrt_sq (norm_nonneg w)]
theorem div_norm_zpow_neg (w : ℂ) : (w / (‖w‖ : ℂ)) ^ (-k) = w ^ (-k) * (‖w‖ : ℂ) ^ k := by
  rw [div_eq_mul_inv, mul_zpow, _root_.inv_zpow', neg_neg]
def archLift (f : ℍ → ℂ) (h : GL (Fin 2) ℝ) : ℂ :=
  (Real.sqrt h.det.val : ℂ) ^ k * f (h • I) * denom h (I : ℂ) ^ (-k)
theorem apply_mapGL_smul {f : ℍ → ℂ}
    (hf : ∀ γ ∈ (Gamma0 N : Subgroup (GL (Fin 2) ℝ)), f ∣[k] γ = f) {s : SL(2, ℤ)}
    (hs : s ∈ Gamma0 N) (z : ℍ) :
    f (Matrix.SpecialLinearGroup.mapGL ℝ s • z) =
      denom (Matrix.SpecialLinearGroup.mapGL ℝ s) (z : ℂ) ^ k * f z :=
  SlashInvariantForm.slash_action_eqn'' (SlashInvariantForm.mk f hf) (Subgroup.mem_map_of_mem _ hs) z
theorem archLift_mapGL_mul {f : ℍ → ℂ}
    (hf : ∀ γ ∈ (Gamma0 N : Subgroup (GL (Fin 2) ℝ)), f ∣[k] γ = f) {s : SL(2, ℤ)}
    (hs : s ∈ Gamma0 N) {h : GL (Fin 2) ℝ} (hpos : 0 < h.det.val) :
    archLift k f (Matrix.SpecialLinearGroup.mapGL ℝ s * h) = archLift k f h := by
  have hdet : (Matrix.SpecialLinearGroup.mapGL ℝ s * h).det.val = h.det.val := by
    rw [map_mul, Matrix.SpecialLinearGroup.det_mapGL, one_mul]
  have hne : denom (Matrix.SpecialLinearGroup.mapGL ℝ s) ((h • I : ℍ) : ℂ) ≠ 0 := denom_ne_zero _ _
  have hA : denom (Matrix.SpecialLinearGroup.mapGL ℝ s) ((h • I : ℍ) : ℂ) ^ k *
      denom (Matrix.SpecialLinearGroup.mapGL ℝ s) ((h • I : ℍ) : ℂ) ^ (-k) = 1 := by
    rw [← zpow_add₀ hne, add_neg_cancel, zpow_zero]
  rw [archLift, archLift, hdet, mul_smul, apply_mapGL_smul k hf hs, denom_mul_of_det_pos _ hpos,
    mul_zpow]
  linear_combination ((Real.sqrt h.det.val : ℂ) ^ k * f (h • I) * denom h (I : ℂ) ^ (-k)) * hA
theorem archLift_mul_kGL (f : ℍ → ℂ) {h : GL (Fin 2) ℝ} (hpos : 0 < h.det.val) (w : ℂ)
    (hw : w ≠ 0) :
    archLift k f (h * kGL w hw) = (w / (‖w‖ : ℂ)) ^ (-k) * archLift k f h := by
  have hdet : (h * kGL w hw).det.val = h.det.val * Complex.normSq w := by
    rw [map_mul, Units.val_mul, det_kGL]
  have hsq : Real.sqrt (h.det.val * Complex.normSq w) = Real.sqrt h.det.val * ‖w‖ := by
    rw [Real.sqrt_mul hpos.le, Complex.normSq_eq_norm_sq, Real.sqrt_sq (norm_nonneg w)]
  rw [archLift, archLift, hdet, hsq, mul_smul, kGL_smul_I, denom_mul_of_det_pos _ (det_kGL_pos w hw),
    kGL_smul_I, denom_kGL, div_norm_zpow_neg, Complex.ofReal_mul, mul_zpow, mul_zpow]
  ring
theorem archLift_add (f f' : ℍ → ℂ) (h : GL (Fin 2) ℝ) :
    archLift k (f + f') h = archLift k f h + archLift k f' h := by
  simp only [archLift, Pi.add_apply]
  ring
theorem archLift_smul (c : ℂ) (f : ℍ → ℂ) (h : GL (Fin 2) ℝ) :
    archLift k (c • f) h = c * archLift k f h := by
  simp only [archLift, Pi.smul_apply, smul_eq_mul]
  ring
theorem archLift_borelGL (f : ℍ → ℂ) (z : ℍ) :
    archLift k f (borelGL z) = (Real.sqrt z.im : ℂ) ^ k * f z := by
  rw [archLift, det_borelGL, borelGL_smul_I, denom_borelGL, _root_.one_zpow, mul_one]
variable (N) [NeZero N]
def decompGL (g : AdelicGL ℚ 2) : GL (Fin 2) ℝ :=
  Classical.choose (Classical.choose_spec (exists_decomposition N g))
theorem decompGL_spec (g : AdelicGL ℚ 2) :
    0 < (decompGL N g).det.val ∧ ∃ γ : GL (Fin 2) ℚ, ∃ u ∈ Gamma0Level N,
      g = diagonal ℚ 2 γ * realEmb (decompGL N g) * finEmb ℚ 2 u :=
  ⟨(Classical.choose_spec (Classical.choose_spec (exists_decomposition N g))).1,
    Classical.choose (exists_decomposition N g),
    (Classical.choose_spec (Classical.choose_spec (exists_decomposition N g))).2⟩
def adelicLift (f : ℍ → ℂ) (g : AdelicGL ℚ 2) : ℂ :=
  archLift k f (decompGL N g)
variable {N k}
theorem archLift_eq_of_decomp {f : ℍ → ℂ}
    (hf : ∀ γ ∈ (Gamma0 N : Subgroup (GL (Fin 2) ℝ)), f ∣[k] γ = f)
    {γ₁ γ₂ : GL (Fin 2) ℚ} {h₁ h₂ : GL (Fin 2) ℝ} {u₁ u₂ : FiniteAdelicGL ℚ 2}
    (hpos₁ : 0 < h₁.det.val) (hpos₂ : 0 < h₂.det.val) (hu₁ : u₁ ∈ Gamma0Level N)
    (hu₂ : u₂ ∈ Gamma0Level N)
    (heq : diagonal ℚ 2 γ₁ * realEmb h₁ * finEmb ℚ 2 u₁ =
      diagonal ℚ 2 γ₂ * realEmb h₂ * finEmb ℚ 2 u₂) :
    archLift k f h₁ = archLift k f h₂ := by
  have hc := congrArg (prodEquiv ℚ 2) heq
  simp only [map_mul, diagonal_eq, prodEquiv_realEmb, prodEquiv_finEmb, Prod.mk_mul_mk, mul_one,
    one_mul, Prod.mk.injEq] at hc
  obtain ⟨δ, hδdef⟩ : ∃ δ, δ = γ₂⁻¹ * γ₁ := ⟨_, rfl⟩
  have hreal : toReal δ * h₁ = h₂ := realInf_injective (by
    simp only [hδdef, map_mul, map_inv, mul_assoc, hc.1, inv_mul_cancel_left])
  have hfin : finiteDiagonal ℚ 2 δ = u₂ * u₁⁻¹ := by
    rw [eq_mul_inv_iff_mul_eq]
    simp only [hδdef, map_mul, map_inv, mul_assoc, hc.2, inv_mul_cancel_left]
  have hδ : finiteDiagonal ℚ 2 δ ∈ Gamma0Level N := hfin ▸ mul_mem hu₂ (inv_mem hu₁)
  have hdetδ : 0 < (δ.det.val : ℚ) := by
    have hprod : (toReal δ).det.val * h₁.det.val = h₂.det.val := by
      rw [← hreal, MonoidHom.map_mul Matrix.GeneralLinearGroup.det, Units.val_mul]
    rw [det_toReal] at hprod
    have hb : 0 < ((δ.det.val : ℚ) : ℝ) * h₁.det.val := hprod ▸ hpos₂
    have : (0 : ℝ) < ((δ.det.val : ℚ) : ℝ) := by
      by_contra hneg
      push Not at hneg
      nlinarith
    exact_mod_cast this
  obtain ⟨s, hs, hsδ⟩ := exists_mem_Gamma0_of_mem N hδ hdetδ
  rw [← hreal, ← hsδ, toReal_mapGL]
  exact (archLift_mapGL_mul k hf hs hpos₁).symm
theorem adelicLift_apply {f : ℍ → ℂ}
    (hf : ∀ γ ∈ (Gamma0 N : Subgroup (GL (Fin 2) ℝ)), f ∣[k] γ = f) (γ : GL (Fin 2) ℚ)
    {h : GL (Fin 2) ℝ} (hpos : 0 < h.det.val) {u : FiniteAdelicGL ℚ 2} (hu : u ∈ Gamma0Level N) :
    adelicLift N k f (diagonal ℚ 2 γ * realEmb h * finEmb ℚ 2 u) = archLift k f h := by
  obtain ⟨hpos', γ', u', hu', heq⟩ := decompGL_spec N (diagonal ℚ 2 γ * realEmb h * finEmb ℚ 2 u)
  exact archLift_eq_of_decomp hf hpos' hpos hu' hu heq.symm
theorem adelicLift_realEmb {f : ℍ → ℂ}
    (hf : ∀ γ ∈ (Gamma0 N : Subgroup (GL (Fin 2) ℝ)), f ∣[k] γ = f)
    {h : GL (Fin 2) ℝ} (hpos : 0 < h.det.val) :
    adelicLift N k f (realEmb h) = archLift k f h := by
  have := adelicLift_apply hf 1 hpos (one_mem (Gamma0Level N))
  rwa [map_one, map_one, one_mul, mul_one] at this
theorem adelicLift_borelGL {f : ℍ → ℂ}
    (hf : ∀ γ ∈ (Gamma0 N : Subgroup (GL (Fin 2) ℝ)), f ∣[k] γ = f) (z : ℍ) :
    adelicLift N k f (realEmb (borelGL z)) = (Real.sqrt z.im : ℂ) ^ k * f z := by
  rw [adelicLift_realEmb hf (det_borelGL_pos z), archLift_borelGL]
variable (N k)
structure IsWeightLevel (φ : AdelicGL ℚ 2 → ℂ) : Prop where
  isLeftInvariant : IsLeftInvariant φ
  right_level : ∀ g, ∀ u ∈ Gamma0Level N, φ (g * finEmb ℚ 2 u) = φ g
  right_kGL : ∀ g (w : ℂ) (hw : w ≠ 0), φ (g * realEmb (kGL w hw)) = (w / (‖w‖ : ℂ)) ^ (-k) * φ g
def weightLevelSpace : Submodule ℂ (AdelicGL ℚ 2 → ℂ) where
  carrier := {φ | IsWeightLevel N k φ}
  zero_mem' := ⟨fun _ _ => rfl, fun _ _ _ => rfl, fun _ _ _ => by simp⟩
  add_mem' {φ ψ} hφ hψ := ⟨hφ.isLeftInvariant.add hψ.isLeftInvariant,
    fun g u hu => by simp [hφ.right_level g u hu, hψ.right_level g u hu],
    fun g w hw => by simp [hφ.right_kGL g w hw, hψ.right_kGL g w hw, mul_add]⟩
  smul_mem' c φ hφ := ⟨hφ.isLeftInvariant.smul c,
    fun g u hu => by simp [hφ.right_level g u hu],
    fun g w hw => by simp [hφ.right_kGL g w hw]; ring⟩
variable {N k}
theorem IsWeightLevel.apply_decomp {φ : AdelicGL ℚ 2 → ℂ} (hφ : IsWeightLevel N k φ)
    (γ : GL (Fin 2) ℚ) (h : GL (Fin 2) ℝ) {u : FiniteAdelicGL ℚ 2} (hu : u ∈ Gamma0Level N) :
    φ (diagonal ℚ 2 γ * realEmb h * finEmb ℚ 2 u) = φ (realEmb h) := by
  rw [hφ.right_level _ u hu]
  exact hφ.isLeftInvariant γ _
theorem IsWeightLevel.apply_realEmb {φ : AdelicGL ℚ 2 → ℂ} (hφ : IsWeightLevel N k φ)
    {h : GL (Fin 2) ℝ} (hpos : 0 < h.det.val) :
    φ (realEmb h) = (denom h (I : ℂ) / (‖denom h (I : ℂ)‖ : ℂ)) ^ (-k) *
      φ (realEmb (borelGL (h • I))) := by
  conv_lhs => rw [eq_borelGL_mul_kGL hpos, map_mul]
  exact hφ.right_kGL _ _ _
theorem isWeightLevel_adelicLift {f : ℍ → ℂ}
    (hf : ∀ γ ∈ (Gamma0 N : Subgroup (GL (Fin 2) ℝ)), f ∣[k] γ = f) :
    IsWeightLevel N k (adelicLift N k f) where
  isLeftInvariant δ g := by
    obtain ⟨hpos, γ, u, hu, hg⟩ := decompGL_spec N g
    conv_lhs => rw [hg, ← mul_assoc, ← mul_assoc, ← map_mul]
    rw [adelicLift_apply hf _ hpos hu]
    rfl
  right_level g v hv := by
    obtain ⟨hpos, γ, u, hu, hg⟩ := decompGL_spec N g
    conv_lhs => rw [hg, mul_assoc, ← map_mul]
    rw [adelicLift_apply hf _ hpos (mul_mem hu hv)]
    rfl
  right_kGL g w hw := by
    obtain ⟨hpos, γ, u, hu, hg⟩ := decompGL_spec N g
    have key : ∀ h : GL (Fin 2) ℝ, g = diagonal ℚ 2 γ * realEmb h * finEmb ℚ 2 u →
        g * realEmb (kGL w hw) = diagonal ℚ 2 γ * realEmb (h * kGL w hw) * finEmb ℚ 2 u := by
      intro h hgh
      rw [hgh, map_mul, mul_assoc _ (finEmb ℚ 2 u), ← realEmb_mul_finEmb_comm, ← mul_assoc,
        mul_assoc (diagonal ℚ 2 γ)]
    have := key _ hg
    have hpos' : 0 < (decompGL N g * kGL w hw).det.val := by
      rw [map_mul, Units.val_mul]
      exact mul_pos hpos (det_kGL_pos w hw)
    rw [this, adelicLift_apply hf _ hpos' hu, archLift_mul_kGL k f hpos]
    rfl
variable (k)
def descend (φ : AdelicGL ℚ 2 → ℂ) (z : ℍ) : ℂ :=
  (Real.sqrt z.im : ℂ) ^ (-k) * φ (realEmb (borelGL z))
variable {k}
theorem descend_slash {φ : AdelicGL ℚ 2 → ℂ} (hφ : IsWeightLevel N k φ) {s : SL(2, ℤ)}
    (hs : s ∈ Gamma0 N) : descend k φ ∣[k] Matrix.SpecialLinearGroup.mapGL ℝ s = descend k φ := by
  funext z
  set g := Matrix.SpecialLinearGroup.mapGL ℝ s
  have hg1 : g.det.val = 1 := by rw [Matrix.SpecialLinearGroup.det_mapGL]; rfl
  have hgpos : 0 < g.det.val := by rw [hg1]; exact one_pos
  set j := denom g z
  have hj : j ≠ 0 := denom_ne_zero g z

  have hA : φ (realEmb (g * borelGL z)) = φ (realEmb (borelGL z)) := by
    have h1 := hφ.isLeftInvariant (Matrix.SpecialLinearGroup.mapGL ℚ s) (realEmb (borelGL z))
    rw [diagonal_eq, toReal_mapGL, mul_assoc, ← realEmb_mul_finEmb_comm, ← mul_assoc, ← map_mul,
      hφ.right_level _ _ (finiteDiagonal_mapGL_mem_Gamma0Level N hs)] at h1
    exact h1

  have hpos : 0 < (g * borelGL z).det.val := by
    rw [map_mul, Units.val_mul]
    exact mul_pos hgpos (det_borelGL_pos z)
  have hsmul : (g * borelGL z) • I = g • z := by rw [mul_smul, borelGL_smul_I]
  have hden : denom (g * borelGL z) (I : ℂ) = j := by
    rw [denom_mul_of_det_pos _ (det_borelGL_pos z), borelGL_smul_I, denom_borelGL, mul_one]
  have hB : φ (realEmb (borelGL z)) =
      (j / (‖j‖ : ℂ)) ^ (-k) * φ (realEmb (borelGL (g • z))) := by
    rw [← hA, hφ.apply_realEmb hpos, hsmul, hden]
  have him : (g • z).im = z.im / Complex.normSq j := by
    rw [im_smul_eq_div_normSq, hg1, abs_one, one_mul]
  have hn : (‖j‖ : ℂ) ≠ 0 := by exact_mod_cast (norm_ne_zero_iff.2 hj)
  have hnk : (‖j‖ : ℂ) ^ (-k) * (‖j‖ : ℂ) ^ k = 1 := by
    rw [← zpow_add₀ hn, neg_add_cancel, zpow_zero]
  rw [slash_apply, σ_of_det_pos hgpos, hg1, abs_one, Complex.ofReal_one, _root_.one_zpow, mul_one,
    descend, descend, him,
    sqrt_div_normSq, Complex.ofReal_div, div_zpow, hB, div_norm_zpow_neg, div_eq_mul_inv,
    inv_eq_of_mul_eq_one_right hnk]
  ring
theorem descend_slash_eq {φ : AdelicGL ℚ 2 → ℂ} (hφ : IsWeightLevel N k φ) :
    ∀ γ ∈ (Gamma0 N : Subgroup (GL (Fin 2) ℝ)), descend k φ ∣[k] γ = descend k φ := by
  intro γ hγ
  obtain ⟨s, hs, rfl⟩ := Subgroup.mem_map.1 hγ
  exact descend_slash hφ hs
theorem descend_adelicLift {f : ℍ → ℂ}
    (hf : ∀ γ ∈ (Gamma0 N : Subgroup (GL (Fin 2) ℝ)), f ∣[k] γ = f) :
    descend k (adelicLift N k f) = f := by
  funext z
  have hy : (Real.sqrt z.im : ℂ) ≠ 0 := by
    exact_mod_cast (Real.sqrt_pos.2 z.im_pos).ne'
  rw [descend, adelicLift_borelGL hf, ← mul_assoc, ← zpow_add₀ hy, neg_add_cancel, zpow_zero,
    one_mul]
theorem adelicLift_descend {φ : AdelicGL ℚ 2 → ℂ} (hφ : IsWeightLevel N k φ) :
    adelicLift N k (descend k φ) = φ := by
  funext g
  obtain ⟨hpos, γ, u, hu, hg⟩ := decompGL_spec N g
  set h := decompGL N g
  set j := denom h (I : ℂ)
  have hj : j ≠ 0 := denom_ne_zero h I
  have hn : (‖j‖ : ℂ) ≠ 0 := by exact_mod_cast (norm_ne_zero_iff.2 hj)
  have hnk : (‖j‖ : ℂ) ^ (-k) * (‖j‖ : ℂ) ^ k = 1 := by
    rw [← zpow_add₀ hn, neg_add_cancel, zpow_zero]
  have hd : (Real.sqrt h.det.val : ℂ) ≠ 0 := by
    exact_mod_cast (Real.sqrt_pos.2 hpos).ne'
  have hdk : (Real.sqrt h.det.val : ℂ) ^ k * (Real.sqrt h.det.val : ℂ) ^ (-k) = 1 := by
    rw [← zpow_add₀ hd, add_neg_cancel, zpow_zero]
  have hφg : φ g = φ (realEmb h) := by
    conv_lhs => rw [hg]
    exact hφ.apply_decomp γ h hu
  change archLift k (descend k φ) h = φ g
  rw [hφg, hφ.apply_realEmb hpos, archLift, descend, im_smul_I hpos, sqrt_div_normSq,
    Complex.ofReal_div, div_zpow, div_norm_zpow_neg, div_eq_mul_inv, inv_eq_of_mul_eq_one_right hnk]
  linear_combination ((‖j‖ : ℂ) ^ k * φ (realEmb (borelGL (h • I))) * j ^ (-k)) * hdk
variable (N k)
def liftEquiv :
    SlashInvariantForm (Gamma0 N : Subgroup (GL (Fin 2) ℝ)) k ≃ₗ[ℂ] weightLevelSpace N k where
  toFun f := ⟨adelicLift N k f,
    isWeightLevel_adelicLift fun γ hγ => SlashInvariantForm.slash_action_eqn f γ hγ⟩
  map_add' f f' := by
    ext g
    simp only [Submodule.coe_add, Pi.add_apply, adelicLift, FunLike.coe_add]
    exact archLift_add k f f' _
  map_smul' c f := by
    ext g
    simp only [Submodule.coe_smul, Pi.smul_apply, adelicLift, FunLike.coe_smul,
      RingHom.id_apply, smul_eq_mul]
    exact archLift_smul k c f _
  invFun φ := SlashInvariantForm.mk (descend k φ) (descend_slash_eq φ.2)
  left_inv f := SlashInvariantForm.ext fun z => congrFun
    (descend_adelicLift fun γ hγ => SlashInvariantForm.slash_action_eqn f γ hγ) z
  right_inv φ := Subtype.ext (adelicLift_descend φ.2)
variable {N k}
end GL2Classical
end
end GroundTheory.Automorphic


