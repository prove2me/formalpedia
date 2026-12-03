-- Prove2me | solution 1 for GroundTheory.Automorphic.GL2Classical.hasModerateGrowth_liftEquiv_modularForm
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-6
-- created : 2026-12-03T09:05:29.856746+00:00
-- url     : https://prove2.me/submissions/b45b7d79-927b-4e45-b4f4-f35a8390a8ab

import Mathlib
import Definitions.hex_ef.hex_41.Def_GroundTheory_AutomorphicForms_GL2Classical_GrowthReduction
import Definitions.hex_0d.hex_68.Def_GroundTheory_AutomorphicForms_GL2Classical_KFinite
import Definitions.hex_2f.hex_56.Def_GroundTheory_AutomorphicForms_GL2Classical_ModerateGrowth
import Theorems.hex_08.hex_9e.Thm_GroundTheory_Automorphic_GL2Classical_exists_bound_liftEquiv_borelGL_mul_finEmb
import Theorems.hex_42.hex_28.Thm_GroundTheory_Automorphic_GL2Classical_diagonal_mul_realEmb_mul_finEmb_mul
import Theorems.hex_1f.hex_29.Thm_GroundTheory_Automorphic_GL2Classical_IsWeightLevel_norm_apply_realEmb_mul_kGL_mul_finEmb
import Theorems.hex_f2.hex_a4.Thm_GroundTheory_Automorphic_GL2Classical_exists_borelGL_mul_kGL_mul_epsilon
import Theorems.hex_4e.hex_ee.Thm_GroundTheory_Automorphic_GL2Classical_sqrt_zpow_le_of_le_of_le
import Theorems.hex_93.hex_70.Thm_GroundTheory_Automorphic_AdelicGLn_diagonal_apply
import Theorems.hex_25.hex_2c.Thm_GroundTheory_Automorphic_AutomorphicForm_one_le_height
import Theorems.hex_9e.hex_1d.Thm_GroundTheory_Automorphic_GL2Classical_adeleAbs_div_le_height_pow_four
import Theorems.hex_98.hex_e2.Thm_GroundTheory_Automorphic_GL2Classical_coe_borelGL
import Theorems.hex_47.hex_b6.Thm_GroundTheory_Automorphic_GL2Classical_exists_eq_diagonal_mul_borelGL_mul
import Theorems.hex_58.hex_74.Thm_GroundTheory_Automorphic_GL2Classical_exists_eq_kGL_of_orthogonal
import Theorems.hex_17.hex_72.Thm_GroundTheory_Automorphic_GL2Classical_exists_finset_cover
import Theorems.hex_1b.hex_94.Thm_GroundTheory_Automorphic_GL2Classical_finitePart_mem_integralFiniteGL
import Theorems.hex_8f.hex_28.Thm_GroundTheory_Automorphic_GL2Classical_kGL_mul
import Theorems.hex_20.hex_42.Thm_GroundTheory_Automorphic_GL2Classical_liftEquiv_apply
import Theorems.hex_7c.hex_cf.Thm_GroundTheory_Automorphic_GL2Classical_liftEquiv_symm_apply
import Theorems.hex_3f.hex_17.Thm_GroundTheory_Automorphic_GL2Classical_realEmb_realPart_mul_finEmb
import Theorems.hex_ec.hex_a1.Thm_GroundTheory_Automorphic_GL2Classical_realPart_orthogonal
import Theorems.hex_95.hex_ea.Thm_GroundTheory_Automorphic_GLnLocal_quotientEquivLattice_mk
import Theorems.hex_80.hex_04.Thm_GroundTheory_Automorphic_IsExpLieAlgebra_AdL_apply
import Theorems.hex_86.hex_49.Thm_GroundTheory_Automorphic_IsExpLieAlgebra_Ad_one
import Theorems.hex_61.hex_e2.Thm_GroundTheory_Automorphic_IsExpLieAlgebra_coe_Ad
import Theorems.hex_df.hex_e1.Thm_GroundTheory_Automorphic_IsExpLieAlgebra_coe_bracket
import Theorems.hex_0a.hex_b2.Thm_GroundTheory_Automorphic_IsExpLieAlgebra_coe_rightDerivEnd
import Theorems.hex_52.hex_ca.Thm_GroundTheory_Automorphic_IsExpLieAlgebra_coe_rightTranslateEnd
import Theorems.hex_b4.hex_f8.Thm_GroundTheory_Automorphic_IsExpLieAlgebra_derivLie_apply
import Theorems.hex_75.hex_2b.Thm_GroundTheory_Automorphic_Reduction_adeleAbs_units
import Theorems.hex_3c.hex_59.Thm_GroundTheory_Automorphic_Reduction_chamberCoords_castSucc
import Theorems.hex_04.hex_0b.Thm_GroundTheory_Automorphic_Reduction_chamberCoords_last
import Theorems.hex_14.hex_cc.Thm_GroundTheory_Automorphic_Reduction_coe_blockOneHom
import Theorems.hex_2d.hex_d9.Thm_GroundTheory_Automorphic_Reduction_coe_diagUnits
import Theorems.hex_67.hex_80.Thm_GroundTheory_Automorphic_Reduction_exists_reduced
import Theorems.hex_74.hex_aa.Thm_GroundTheory_Automorphic_Reduction_finAt_apply
import Theorems.hex_a0.hex_32.Thm_GroundTheory_Automorphic_Reduction_finEval_apply
import Theorems.hex_47.hex_cb.Thm_GroundTheory_Automorphic_Reduction_glNormOneSplitting_symm_apply
import Theorems.hex_44.hex_41.Thm_GroundTheory_Automorphic_Reduction_infAt_apply
import Theorems.hex_d1.hex_45.Thm_GroundTheory_Automorphic_Reduction_infEval_apply
import Theorems.hex_5a.hex_81.Thm_GroundTheory_Automorphic_Reduction_isUnit_apply_self_of_mem_adelicBorel
import Theorems.hex_a5.hex_26.Thm_GroundTheory_Automorphic_RestrictedProduct_matrixUnitsEquiv_apply
import Theorems.hex_30.hex_da.Thm_GroundTheory_Automorphic_UnitaryRep_IsEquivalent_symm
import Theorems.hex_dc.hex_76.Thm_GroundTheory_Automorphic_UnitaryRep_IsEquivalent_trans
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
import Theorems.hex_0c.hex_34.Thm_GroundTheory_Global_coe_finiteSingleUnits
import Theorems.hex_17.hex_07.Thm_GroundTheory_Global_coe_integerEquivAdicCompletionIntegers
import Theorems.hex_0d.hex_5b.Thm_GroundTheory_Global_finiteAdeleEval_apply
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
attribute [local simp] GroundTheory.Automorphic.GL2Classical.liftEquiv_apply
attribute [local simp] GroundTheory.Automorphic.GL2Classical.liftEquiv_symm_apply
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
attribute [local simp] GroundTheory.Global.coe_finiteSingleUnits
attribute [local simp] GroundTheory.Global.coe_integerEquivAdicCompletionIntegers
attribute [local simp] GroundTheory.Global.finiteAdeleEval_apply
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
open NumberField IsDedekindDomain Matrix Set Filter Topology CongruenceSubgroup
open UpperHalfPlane hiding I I_re I_im
open scoped NumberField.AdeleRing MatrixGroups ModularForm Manifold
open GroundTheory GroundTheory.Automorphic
noncomputable section
open GroundTheory.Automorphic.GL2Classical
open AdelicGLn AutomorphicForm GroundTheory.Global ModularForm
set_option linter.unusedSectionVars false
local notation "𝔸f" => FiniteAdeleRing (𝓞 ℚ) ℚ
variable {N : ℕ} [NeZero N] {k : ℤ}
namespace GroundTheory.Automorphic.GL2Classical
theorem _root_.solution
    (f : ModularForm (Gamma0 N : Subgroup (GL (Fin 2) ℝ)) k) :
    HasModerateGrowth (liftEquiv N k f.toSlashInvariantForm : AdelicGL ℚ 2 → ℂ) := by
  set φ := (liftEquiv N k f.toSlashInvariantForm : AdelicGL ℚ 2 → ℂ) with hφdef
  have hφ : IsWeightLevel N k φ := (liftEquiv N k f.toSlashInvariantForm).2
  obtain ⟨t₀, ht₀, hred⟩ := Reduction.exists_reduced (K := ℚ)
  obtain ⟨C, hC⟩ := exists_finset_cover N
  have hB : ∀ p : C × Bool, ∃ B : ℝ, ∀ z : ℍ, t₀ ≤ z.im →
      ‖φ (realEmb ((if p.2 then toReal epsilon else 1) * borelGL z) * finEmb ℚ 2 p.1)‖ ≤
        B * Real.sqrt z.im ^ k := fun p => exists_bound_liftEquiv_borelGL_mul_finEmb f p.1 p.2 ht₀
  choose B hBp using hB
  set B₀ : ℝ := ∑ p, |B p| with hB₀def
  have hB₀0 : 0 ≤ B₀ := Finset.sum_nonneg fun p _ => abs_nonneg _
  have hB₀ : ∀ c ∈ C, ∀ (e : Bool) (z : ℍ), t₀ ≤ z.im →
      ‖φ (realEmb ((if e then toReal epsilon else 1) * borelGL z) * finEmb ℚ 2 c)‖ ≤
        B₀ * Real.sqrt z.im ^ k := by
    intro c hc e z hz
    refine (hBp (⟨c, hc⟩, e) z hz).trans
      (mul_le_mul_of_nonneg_right ?_ (zpow_nonneg (Real.sqrt_nonneg _) _))
    exact (le_abs_self _).trans (Finset.single_le_sum (f := fun p => |B p|)
      (fun p _ => abs_nonneg _) (Finset.mem_univ _))
  set C4 : ℝ := (∏ w : InfinitePlace ℚ, (2 : ℝ) ^ w.mult) *
    (∏ w : InfinitePlace ℚ, (√((2 : ℕ) : ℝ) * ((2 : ℕ) : ℝ)) ^ w.mult) ^ 2 with hC4
  refine ⟨B₀ * ((max 1 (Real.sqrt t₀)⁻¹) ^ k.natAbs * (max 1 (Real.sqrt C4)) ^ k.natAbs),
    2 * k.natAbs, fun g => ?_⟩
  obtain ⟨γ, b, hb, κ, hκ, heq, hr⟩ := hred 2 g
  have hr01 := hr 0 1 rfl
  obtain ⟨δ, z, r, hr0, hzim, w, hw, hbdec⟩ := exists_eq_diagonal_mul_borelGL_mul hb
  have hratio := adeleAbs_div_le_height_pow_four hb hκ heq
  rw [← hzim] at hratio
  have hd : 0 < Reduction.adeleAbs ((b : Matrix (Fin 2) (Fin 2) 𝔸[ℚ]) 1 1) := by
    rw [← IsUnit.unit_spec (Reduction.isUnit_apply_self_of_mem_adelicBorel hb 1), Reduction.adeleAbs_units]
    exact (GroundTheory.Global.IdeleGroup.ideleModule ℚ _).2
  have hY0 : t₀ ≤ z.im := by
    rw [hzim, le_div_iff₀ hd]
    exact hr01
  have hval : ‖φ g‖ ≤ B₀ * Real.sqrt z.im ^ k := by
    have h1 : φ g = φ (b * κ) := by
      rw [← heq]
      exact (hφ.isLeftInvariant γ g).symm
    rw [h1, hbdec, ← realEmb_realPart_mul_finEmb κ, diagonal_mul_realEmb_mul_finEmb_mul,
      hφ.isLeftInvariant]
    obtain ⟨c, hcC, hcu⟩ := hC (w * (prodEquiv ℚ 2 κ).2) (mul_mem hw (finitePart_mem_integralFiniteGL hκ))
    have e2 : finEmb ℚ 2 (w * (prodEquiv ℚ 2 κ).2) =
        finEmb ℚ 2 c * finEmb ℚ 2 (c⁻¹ * (w * (prodEquiv ℚ 2 κ).2)) := by
      rw [← map_mul, mul_inv_cancel_left]
    rw [e2, ← mul_assoc, hφ.right_level _ _ hcu]
    obtain ⟨h1o, h2o, h3o⟩ := realPart_orthogonal hκ
    obtain ⟨w', hw'0, -, hK⟩ := exists_eq_kGL_of_orthogonal (realPart κ) h1o h2o h3o
    rcases hK with hK | hK
    · rw [hK, mul_assoc, kGL_mul, hφ.norm_apply_realEmb_mul_kGL_mul_finEmb]
      simpa using hB₀ c hcC false z hY0
    · obtain ⟨z', hz'im, hz'eq⟩ := exists_borelGL_mul_kGL_mul_epsilon z r hr0
      rw [hK, ← mul_assoc, hz'eq, mul_assoc, kGL_mul, hφ.norm_apply_realEmb_mul_kGL_mul_finEmb]
      have := hB₀ c hcC true z' (hz'im ▸ hY0)
      rw [hz'im] at this
      simpa using this
  refine hval.trans ?_
  rw [mul_assoc]
  exact mul_le_mul_of_nonneg_left
    (sqrt_zpow_le_of_le_of_le ht₀ hY0 hratio (one_le_height g) k) hB₀0
end GroundTheory.Automorphic.GL2Classical
