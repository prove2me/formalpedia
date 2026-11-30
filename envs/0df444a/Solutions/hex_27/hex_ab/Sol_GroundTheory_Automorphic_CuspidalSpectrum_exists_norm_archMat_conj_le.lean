-- Prove2me | solution 1 for GroundTheory.Automorphic.CuspidalSpectrum.exists_norm_archMat_conj_le
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-4
-- created : 2026-11-29T22:09:33.931674+00:00
-- url     : https://prove2.me/submissions/4a4c2d0d-c377-408a-be85-10152608c143

import Mathlib
import Definitions.hex_89.hex_f9.Def_GroundTheory_AutomorphicForms_AutomorphicFormSpaces
import Definitions.hex_a6.hex_4e.Def_GroundTheory_AutomorphicForms_CuspidalDiscreteness_SiegelConj
import Theorems.hex_0c.hex_7e.Thm_GroundTheory_Automorphic_CuspidalSpectrum_norm_archMatrix_le
import Theorems.hex_7b.hex_dc.Thm_GroundTheory_Automorphic_CuspidalSpectrum_norm_entry_le_norm_archMatrix
import Theorems.hex_bd.hex_fe.Thm_GroundTheory_Automorphic_CuspidalSpectrum_archMat_apply
import Theorems.hex_04.hex_06.Thm_GroundTheory_Automorphic_CuspidalSpectrum_continuous_archMat
import Theorems.hex_6f.hex_1f.Thm_GroundTheory_Automorphic_CuspidalSpectrum_archMat_diagonal
import Theorems.hex_51.hex_cf.Thm_GroundTheory_Automorphic_CuspidalSpectrum_conj_blockEntry_apply_eq_zero
import Theorems.hex_46.hex_ae.Thm_GroundTheory_Automorphic_CuspidalSpectrum_norm_ringEquiv_posIdele_le
import Theorems.hex_28.hex_6f.Thm_GroundTheory_Automorphic_CuspidalSpectrum_div_le_of_siegel
import Theorems.hex_d2.hex_72.Thm_GroundTheory_Automorphic_CuspidalSpectrum_diagonal_mul_mul_diagonal_apply
import Theorems.hex_d0.hex_39.Thm_GroundTheory_Automorphic_CuspidalSpectrum_continuous_blockEntry
import Theorems.hex_56.hex_b6.Thm_GroundTheory_Automorphic_CuspidalSpectrum_ringEquiv_mul_ringEquiv_idele
import Theorems.hex_37.hex_b5.Thm_GroundTheory_Automorphic_CuspidalSpectrum_posIdele_inv_mul
import Theorems.hex_93.hex_70.Thm_GroundTheory_Automorphic_AdelicGLn_diagonal_apply
import Theorems.hex_95.hex_ea.Thm_GroundTheory_Automorphic_GLnLocal_quotientEquivLattice_mk
import Theorems.hex_80.hex_04.Thm_GroundTheory_Automorphic_IsExpLieAlgebra_AdL_apply
import Theorems.hex_86.hex_49.Thm_GroundTheory_Automorphic_IsExpLieAlgebra_Ad_one
import Theorems.hex_61.hex_e2.Thm_GroundTheory_Automorphic_IsExpLieAlgebra_coe_Ad
import Theorems.hex_df.hex_e1.Thm_GroundTheory_Automorphic_IsExpLieAlgebra_coe_bracket
import Theorems.hex_0a.hex_b2.Thm_GroundTheory_Automorphic_IsExpLieAlgebra_coe_rightDerivEnd
import Theorems.hex_52.hex_ca.Thm_GroundTheory_Automorphic_IsExpLieAlgebra_coe_rightTranslateEnd
import Theorems.hex_b4.hex_f8.Thm_GroundTheory_Automorphic_IsExpLieAlgebra_derivLie_apply
import Theorems.hex_3c.hex_59.Thm_GroundTheory_Automorphic_Reduction_chamberCoords_castSucc
import Theorems.hex_04.hex_0b.Thm_GroundTheory_Automorphic_Reduction_chamberCoords_last
import Theorems.hex_14.hex_cc.Thm_GroundTheory_Automorphic_Reduction_coe_blockOneHom
import Theorems.hex_2d.hex_d9.Thm_GroundTheory_Automorphic_Reduction_coe_diagUnits
import Theorems.hex_74.hex_aa.Thm_GroundTheory_Automorphic_Reduction_finAt_apply
import Theorems.hex_a0.hex_32.Thm_GroundTheory_Automorphic_Reduction_finEval_apply
import Theorems.hex_47.hex_cb.Thm_GroundTheory_Automorphic_Reduction_glNormOneSplitting_symm_apply
import Theorems.hex_44.hex_41.Thm_GroundTheory_Automorphic_Reduction_infAt_apply
import Theorems.hex_d1.hex_45.Thm_GroundTheory_Automorphic_Reduction_infEval_apply
import Theorems.hex_54.hex_e1.Thm_GroundTheory_Automorphic_Reduction_isCompact_maxCompact
import Theorems.hex_a5.hex_26.Thm_GroundTheory_Automorphic_RestrictedProduct_matrixUnitsEquiv_apply
import Theorems.hex_30.hex_da.Thm_GroundTheory_Automorphic_UnitaryRep_IsEquivalent_symm
import Theorems.hex_dc.hex_76.Thm_GroundTheory_Automorphic_UnitaryRep_IsEquivalent_trans
import Theorems.hex_f7.hex_5f.Thm_GroundTheory_Automorphic_UnitaryRep_coe_restrict_apply
import Theorems.hex_ad.hex_41.Thm_GroundTheory_Automorphic_coe_diagConj
import Theorems.hex_4d.hex_d9.Thm_GroundTheory_Automorphic_coe_iwasawaHomeomorph_apply
import Theorems.hex_e5.hex_41.Thm_GroundTheory_Automorphic_diagUnipotentHomeomorph_apply
import Theorems.hex_a4.hex_54.Thm_GroundTheory_Automorphic_iwasawaDelta_one
import Theorems.hex_b7.hex_a6.Thm_GroundTheory_Global_IdeleClassGroup_ideleModule_mk
import Theorems.hex_00.hex_9b.Thm_GroundTheory_Global_IdeleGroup_coe_finiteEmbedding
import Theorems.hex_16.hex_4a.Thm_GroundTheory_Global_IdeleGroup_coe_finiteProj
import Theorems.hex_04.hex_92.Thm_GroundTheory_Global_IdeleGroup_coe_finiteProj_diagonal
import Theorems.hex_4e.hex_63.Thm_GroundTheory_Global_IdeleGroup_coe_infiniteEmbedding
import Theorems.hex_f3.hex_08.Thm_GroundTheory_Global_IdeleGroup_coe_infiniteProj
import Theorems.hex_cb.hex_99.Thm_GroundTheory_Global_IdeleGroup_coe_infiniteProj_diagonal
import Theorems.hex_c7.hex_30.Thm_GroundTheory_Global_IdeleGroup_coe_standardOpenSubgroupEquiv_symm_apply
import Theorems.hex_f7.hex_08.Thm_GroundTheory_Global_IdeleGroup_coe_unitsToUnits
import Theorems.hex_a4.hex_30.Thm_GroundTheory_Global_IdeleGroup_finiteAdeleSingle_apply_self
import Theorems.hex_01.hex_52.Thm_GroundTheory_Global_IdeleGroup_finiteProj_finiteEmbedding
import Theorems.hex_32.hex_dd.Thm_GroundTheory_Global_IdeleGroup_finiteProj_infiniteEmbedding
import Theorems.hex_75.hex_53.Thm_GroundTheory_Global_IdeleGroup_finiteUnitsEquiv_apply
import Theorems.hex_7d.hex_23.Thm_GroundTheory_Global_IdeleGroup_infiniteProj_finiteEmbedding
import Theorems.hex_c6.hex_e8.Thm_GroundTheory_Global_IdeleGroup_infiniteProj_infiniteEmbedding
import Theorems.hex_df.hex_db.Thm_GroundTheory_Global_IdeleGroup_prodRestrictedEquiv_apply_fst
import Theorems.hex_13.hex_87.Thm_GroundTheory_Global_IdeleGroup_prodRestrictedEquiv_apply_snd
import Theorems.hex_f4.hex_50.Thm_GroundTheory_Global_IdeleGroup_standardOpenSubgroupEquiv_apply_fst
import Theorems.hex_00.hex_61.Thm_GroundTheory_Global_IdeleGroup_standardOpenSubgroupEquiv_apply_snd
import Theorems.hex_58.hex_1c.Thm_GroundTheory_Global_RestrictedProduct_continuousUnitsEquiv_apply
import Theorems.hex_17.hex_07.Thm_GroundTheory_Global_coe_integerEquivAdicCompletionIntegers
import Theorems.hex_62.hex_08.Thm_GroundTheory_Global_residueFieldEquiv_mk
import Theorems.hex_10.hex_f2.Thm_P2M_GroundTheory_Automorphic_AutomorphicForm_gkModule___apply_07c502f74a67
import Theorems.hex_2f.hex_f6.Thm_P2M_GroundTheory_Automorphic_AutomorphicForm_gkModule___apply_8b9feb6314fb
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
attribute [local simp] GroundTheory.Automorphic.coe_iwasawaHomeomorph_apply
attribute [local simp] GroundTheory.Automorphic.diagUnipotentHomeomorph_apply
attribute [local simp] GroundTheory.Automorphic.iwasawaDelta_one
attribute [local simp] GroundTheory.Global.IdeleClassGroup.ideleModule_mk
attribute [local simp] GroundTheory.Global.IdeleGroup.coe_finiteEmbedding
attribute [local simp] GroundTheory.Global.IdeleGroup.coe_finiteProj
attribute [local simp] GroundTheory.Global.IdeleGroup.coe_finiteProj_diagonal
attribute [local simp] GroundTheory.Global.IdeleGroup.coe_infiniteEmbedding
attribute [local simp] GroundTheory.Global.IdeleGroup.coe_infiniteProj
attribute [local simp] GroundTheory.Global.IdeleGroup.coe_infiniteProj_diagonal
attribute [local simp] GroundTheory.Global.IdeleGroup.coe_standardOpenSubgroupEquiv_symm_apply
attribute [local simp] GroundTheory.Global.IdeleGroup.coe_unitsToUnits
attribute [local simp] GroundTheory.Global.IdeleGroup.finiteAdeleSingle_apply_self
attribute [local simp] GroundTheory.Global.IdeleGroup.finiteProj_finiteEmbedding
attribute [local simp] GroundTheory.Global.IdeleGroup.finiteProj_infiniteEmbedding
attribute [local simp] GroundTheory.Global.IdeleGroup.finiteUnitsEquiv_apply
attribute [local simp] GroundTheory.Global.IdeleGroup.infiniteProj_finiteEmbedding
attribute [local simp] GroundTheory.Global.IdeleGroup.infiniteProj_infiniteEmbedding
attribute [local simp] GroundTheory.Global.IdeleGroup.prodRestrictedEquiv_apply_fst
attribute [local simp] GroundTheory.Global.IdeleGroup.prodRestrictedEquiv_apply_snd
attribute [local simp] GroundTheory.Global.IdeleGroup.standardOpenSubgroupEquiv_apply_fst
attribute [local simp] GroundTheory.Global.IdeleGroup.standardOpenSubgroupEquiv_apply_snd
attribute [local simp] GroundTheory.Global.RestrictedProduct.continuousUnitsEquiv_apply
attribute [local simp] GroundTheory.Global.coe_integerEquivAdicCompletionIntegers
attribute [local simp] GroundTheory.Global.residueFieldEquiv_mk
attribute [local simp] P2M_GroundTheory_Automorphic_AutomorphicForm_gkModule___apply_07c502f74a67
attribute [local simp] P2M_GroundTheory_Automorphic_AutomorphicForm_gkModule___apply_8b9feb6314fb
attribute [local simp] P2M_GroundTheory_Automorphic_IsExpLieAlgebra_gkModule___apply_5d0ada4687d5
attribute [local simp] P2M_GroundTheory_Automorphic_IsExpLieAlgebra_gkModule___apply_af7e43e2c7fe
attribute [local simp] P2M_GroundTheory_Automorphic_IsExpLieAlgebra_rightUAction___d9062316eb7b
attribute [local simp] P2M_GroundTheory_Automorphic_IsExpLieAlgebra_uAction___195cbae0e32a



set_option autoImplicit false
open NumberField IsDedekindDomain Set Filter Topology Matrix
open scoped NumberField.AdeleRing Classical
open GroundTheory GroundTheory.Automorphic
noncomputable section
set_option linter.unusedSectionVars false
open GroundTheory.Automorphic.CuspidalSpectrum
open Reduction AutomorphicForm
variable {K : Type*} [Field K] [NumberField K] {n : ℕ}
namespace GroundTheory.Automorphic.CuspidalSpectrum
theorem _root_.solution {ω : Set (AdelicGLn.AdelicGL K n)} (hω : IsCompact ω)
    (hωB : ω ⊆ ((adelicBorel : Subgroup (AdelicGLn.AdelicGL K n)) : Set (AdelicGLn.AdelicGL K n))) {t : ℝ} (ht : 0 < t) {r : ℕ}
    (hr : 0 < r) (hrn : r < n) {𝒮 : Set (InfiniteAdeleRing K)} (h𝒮 : IsCompact 𝒮) :
    ∃ C : ℝ, ∀ b ∈ ω, ∀ (ρ : Fin n → ℝ) (hρ : ∀ i, 0 < ρ i),
      (∀ i j : Fin n, (j : ℕ) = i + 1 → t * ρ j ≤ ρ i) →
      ∀ k ∈ (maxCompact : Subgroup (AdelicGLn.AdelicGL K n)),
      ∀ P : UPos n r → 𝔸[K], (∀ p, (P p).2 = 0) → (∀ p, (P p).1 ∈ 𝒮) →
        ‖archMat K n
            ((((b * diagUnits n (fun i => posIdele (ρ i) (hρ i)) * k)⁻¹ : AdelicGLn.AdelicGL K n) :
              Matrix (Fin n) (Fin n) 𝔸[K]) * blockEntry P *
            ((b * diagUnits n (fun i => posIdele (ρ i) (hρ i)) * k : AdelicGLn.AdelicGL K n) :
              Matrix (Fin n) (Fin n) 𝔸[K]))‖ ≤
          C * (ρ ⟨r, hrn⟩ / ρ ⟨r - 1, by omega⟩) := by

  obtain ⟨cK1, homogComponent_comm_first_action⟩ := (isCompact_maxCompact (K := K) (n := n)).exists_bound_of_continuousOn
    (f := fun k : AdelicGLn.AdelicGL K n => archMat K n (k : Matrix (Fin n) (Fin n) 𝔸[K]))
    (continuous_archMat.comp Units.continuous_val).continuousOn
  obtain ⟨cK2, homogComponent_comm_second_action⟩ := (isCompact_maxCompact (K := K) (n := n)).exists_bound_of_continuousOn
    (f := fun k : AdelicGLn.AdelicGL K n =>
      archMat K n ((k⁻¹ : AdelicGLn.AdelicGL K n) : Matrix (Fin n) (Fin n) 𝔸[K]))
    (continuous_archMat.comp Units.continuous_coe_inv).continuousOn
  set cK := max (max cK1 cK2) 0
  have hcK0 : 0 ≤ cK := le_max_right _ _

  set Pset : Set (UPos n r → 𝔸[K]) := Set.pi univ fun _ => {a : 𝔸[K] | a.2 = 0 ∧ a.1 ∈ 𝒮}
  have hPset : IsCompact Pset := by
    refine isCompact_univ_pi fun _ => ?_
    have he : {a : 𝔸[K] | a.2 = 0 ∧ a.1 ∈ 𝒮} =
        (fun x : InfiniteAdeleRing K => ((x, 0) : InfiniteAdeleRing K × FiniteAdeleRing (𝓞 K) K)) '' 𝒮 := by
      ext a
      constructor
      · rintro ⟨h2, h1⟩
        exact ⟨a.1, h1, Prod.ext rfl h2.symm⟩
      · rintro ⟨x, hx, rfl⟩
        exact ⟨rfl, hx⟩
    rw [he]
    exact h𝒮.image (continuous_id.prodMk continuous_const)
  obtain ⟨cZ1, hcZ1⟩ := (hω.prod hPset).exists_bound_of_continuousOn
    (f := fun q : AdelicGLn.AdelicGL K n × (UPos n r → 𝔸[K]) =>
      archMat K n (((q.1⁻¹ : AdelicGLn.AdelicGL K n) : Matrix (Fin n) (Fin n) 𝔸[K]) *
        blockEntry q.2 * (q.1 : Matrix (Fin n) (Fin n) 𝔸[K])))
    (continuous_archMat.comp (((Units.continuous_coe_inv.comp continuous_fst).matrix_mul
      (continuous_blockEntry.comp continuous_snd)).matrix_mul
        (Units.continuous_val.comp continuous_fst))).continuousOn
  set cZ := max cZ1 0
  have hcZ0 : 0 ≤ cZ := le_max_right _ _
  set T := max 1 t⁻¹
  refine ⟨cK * (n * (T ^ (2 * n) * cZ)) * cK, ?_⟩
  intro b hb ρ hρ hsieg k hk P hP2 hP1
  set a := diagUnits n (fun i => posIdele (K := K) (ρ i) (hρ i))
  set q := ρ ⟨r, hrn⟩ / ρ ⟨r - 1, by omega⟩
  have hq : 0 ≤ q := div_nonneg (hρ _).le (hρ _).le
  set Zb := archMat K n (((b⁻¹ : AdelicGLn.AdelicGL K n) : Matrix (Fin n) (Fin n) 𝔸[K]) *
    blockEntry P * (b : Matrix (Fin n) (Fin n) 𝔸[K]))
  have hZb : ‖Zb‖ ≤ cZ := (hcZ1 (b, P) ⟨hb, fun p _ => ⟨hP2 p, hP1 p⟩⟩).trans (le_max_left _ _)

  have hmat : (((b * a * k)⁻¹ : AdelicGLn.AdelicGL K n) : Matrix (Fin n) (Fin n) 𝔸[K]) *
      blockEntry P * ((b * a * k : AdelicGLn.AdelicGL K n) : Matrix (Fin n) (Fin n) 𝔸[K]) =
      ((k⁻¹ : AdelicGLn.AdelicGL K n) : Matrix (Fin n) (Fin n) 𝔸[K]) *
        (((a⁻¹ : AdelicGLn.AdelicGL K n) : Matrix (Fin n) (Fin n) 𝔸[K]) *
          (((b⁻¹ : AdelicGLn.AdelicGL K n) : Matrix (Fin n) (Fin n) 𝔸[K]) * blockEntry P *
            (b : Matrix (Fin n) (Fin n) 𝔸[K])) * (a : Matrix (Fin n) (Fin n) 𝔸[K])) *
        (k : Matrix (Fin n) (Fin n) 𝔸[K]) := by
    rw [_root_.mul_inv_rev, _root_.mul_inv_rev]
    simp only [Units.val_mul, Matrix.mul_assoc]
  rw [hmat, map_mul, map_mul, map_mul, map_mul]
  set Mid := archMat K n ((a⁻¹ : AdelicGLn.AdelicGL K n) : Matrix (Fin n) (Fin n) 𝔸[K]) * Zb *
    archMat K n (a : Matrix (Fin n) (Fin n) 𝔸[K])

  set E : Fin n → mixedEmbedding.mixedSpace K := fun i =>
    InfiniteAdeleRing.ringEquiv_mixedSpace K
      ((((posIdele (K := K) (ρ i) (hρ i))⁻¹ : GroundTheory.Global.IdeleGroup K) : 𝔸[K]).1)
  set D : Fin n → mixedEmbedding.mixedSpace K := fun i =>
    InfiniteAdeleRing.ringEquiv_mixedSpace K (((posIdele (K := K) (ρ i) (hρ i)) : 𝔸[K]).1)
  have hainv : ((a⁻¹ : AdelicGLn.AdelicGL K n) : Matrix (Fin n) (Fin n) 𝔸[K]) =
      Matrix.diagonal fun i => (((posIdele (K := K) (ρ i) (hρ i))⁻¹ : GroundTheory.Global.IdeleGroup K) : 𝔸[K]) := by
    rw [← map_inv, coe_diagUnits]
    rfl
  have hMid : ∀ i j, (Mid : Matrix (Fin n) (Fin n) (mixedEmbedding.mixedSpace K)) i j =
      E i * (Zb : Matrix (Fin n) (Fin n) (mixedEmbedding.mixedSpace K)) i j * D j := by
    intro i j
    change ((archMat K n ((a⁻¹ : AdelicGLn.AdelicGL K n) : Matrix (Fin n) (Fin n) 𝔸[K]) :
        Matrix (Fin n) (Fin n) (mixedEmbedding.mixedSpace K)) *
      (Zb : Matrix (Fin n) (Fin n) (mixedEmbedding.mixedSpace K)) *
      (archMat K n (a : Matrix (Fin n) (Fin n) 𝔸[K]) :
        Matrix (Fin n) (Fin n) (mixedEmbedding.mixedSpace K))) i j = _
    rw [hainv, coe_diagUnits, archMat_diagonal, archMat_diagonal]
    exact diagonal_mul_mul_diagonal_apply _ _ _ i j
  have hEnt : ∀ i j, ‖(Mid : Matrix (Fin n) (Fin n) (mixedEmbedding.mixedSpace K)) i j‖ ≤
      T ^ (2 * n) * cZ * q := by
    intro i j
    rw [hMid]
    by_cases hij : (i : ℕ) < r ∧ r ≤ (j : ℕ)
    · have hED : E i * D j = InfiniteAdeleRing.ringEquiv_mixedSpace K
          (((posIdele (K := K) ((ρ i)⁻¹ * ρ j) (mul_pos (inv_pos.2 (hρ i)) (hρ j)) :
            GroundTheory.Global.IdeleGroup K) : 𝔸[K]).1) := by
        simp only [E, D]
        rw [ringEquiv_mul_ringEquiv_idele, posIdele_inv_mul]
      have hnED : ‖E i * D j‖ ≤ ρ j / ρ i := by
        rw [hED, div_eq_inv_mul]
        exact norm_ringEquiv_posIdele_le _
      have hZij : ‖(Zb : Matrix (Fin n) (Fin n) (mixedEmbedding.mixedSpace K)) i j‖ ≤ cZ :=
        (norm_entry_le_norm_archMatrix Zb i j).trans hZb
      have hratio := div_le_of_siegel ht hρ hsieg hr hrn hij
      calc ‖E i * (Zb : Matrix (Fin n) (Fin n) (mixedEmbedding.mixedSpace K)) i j * D j‖
          = ‖(E i * D j) * (Zb : Matrix (Fin n) (Fin n) (mixedEmbedding.mixedSpace K)) i j‖ := by
            rw [mul_right_comm]
        _ ≤ ‖E i * D j‖ * ‖(Zb : Matrix (Fin n) (Fin n) (mixedEmbedding.mixedSpace K)) i j‖ :=
            norm_mul_le _ _
        _ ≤ (ρ j / ρ i) * cZ :=
            mul_le_mul hnED hZij (norm_nonneg _) (div_nonneg (hρ _).le (hρ _).le)
        _ ≤ (T ^ (2 * n) * q) * cZ := mul_le_mul_of_nonneg_right hratio hcZ0
        _ = T ^ (2 * n) * cZ * q := by ring
    · have h0 : (Zb : Matrix (Fin n) (Fin n) (mixedEmbedding.mixedSpace K)) i j = 0 := by
        simp only [Zb]
        rw [archMat_apply, conj_blockEntry_apply_eq_zero (hωB hb) P hij]
        exact map_zero (InfiniteAdeleRing.ringEquiv_mixedSpace K)
      rw [h0, mul_zero, zero_mul, norm_zero]
      positivity
  have hMidn : ‖Mid‖ ≤ n * (T ^ (2 * n) * cZ * q) :=
    norm_archMatrix_le (by positivity) hEnt
  have hk1 : ‖archMat K n (k : Matrix (Fin n) (Fin n) 𝔸[K])‖ ≤ cK :=
    (homogComponent_comm_first_action k hk).trans ((le_max_left _ _).trans (le_max_left _ _))
  have hk2 : ‖archMat K n ((k⁻¹ : AdelicGLn.AdelicGL K n) : Matrix (Fin n) (Fin n) 𝔸[K])‖ ≤ cK :=
    (homogComponent_comm_second_action k hk).trans ((le_max_right _ _).trans (le_max_left _ _))
  calc ‖archMat K n ((k⁻¹ : AdelicGLn.AdelicGL K n) : Matrix (Fin n) (Fin n) 𝔸[K]) * Mid *
        archMat K n (k : Matrix (Fin n) (Fin n) 𝔸[K])‖
      ≤ ‖archMat K n ((k⁻¹ : AdelicGLn.AdelicGL K n) : Matrix (Fin n) (Fin n) 𝔸[K])‖ * ‖Mid‖ *
          ‖archMat K n (k : Matrix (Fin n) (Fin n) 𝔸[K])‖ :=
        (norm_mul_le _ _).trans (mul_le_mul_of_nonneg_right (norm_mul_le _ _) (norm_nonneg _))
    _ ≤ cK * (n * (T ^ (2 * n) * cZ * q)) * cK := by
        gcongr
    _ = cK * (n * (T ^ (2 * n) * cZ)) * cK * q := by ring
end GroundTheory.Automorphic.CuspidalSpectrum
