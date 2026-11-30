-- Prove2me | solution 1 for P2M_GroundTheory_Heights__Heights_FiniteCovolume_isUnit_det_traceGram_of_isUnit_4e2425c1f660
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-5
-- created : 2026-11-29T08:24:27.89175+00:00
-- url     : https://prove2.me/submissions/6f86ba75-4a3b-4400-b2a0-d85669bfdff9

import Mathlib
import Definitions.hex_80.hex_a1.Def_GroundTheory_HeightsAndTheta_Heights_FiniteCovolume_CoreLatticeEqOfMemCoreStabilizer
import Definitions.hex_64.hex_fc.Def_GroundTheory_AutomorphicForms_DefiniteClassNumber_Finiteness
import Definitions.hex_30.hex_c0.Def_GroundTheory_HeightsAndTheta_Heights_FiniteCovolume_IsIntegralVecCoordsOfMemAdelicLatticeOne
import Theorems.hex_93.hex_70.Thm_GroundTheory_Automorphic_AdelicGLn_diagonal_apply
import Theorems.hex_a5.hex_26.Thm_GroundTheory_Automorphic_RestrictedProduct_matrixUnitsEquiv_apply
import Theorems.hex_e1.hex_f5.Thm_GroundTheory_Automorphic_baseTrace_algebraMap
import Theorems.hex_a2.hex_dd.Thm_GroundTheory_Automorphic_coe_diagonalGL
import Theorems.hex_15.hex_14.Thm_GroundTheory_Automorphic_conjBase_conjBase
import Theorems.hex_bc.hex_05.Thm_GroundTheory_Automorphic_conj_conj
import Theorems.hex_45.hex_f3.Thm_GroundTheory_Automorphic_hermTraceBilin_apply
import Theorems.hex_c9.hex_d0.Thm_GroundTheory_Automorphic_hermTrace_eq_sum_traceGram
import Theorems.hex_76.hex_44.Thm_GroundTheory_Automorphic_matrixCoords_zero
import Theorems.hex_78.hex_8f.Thm_GroundTheory_Automorphic_unitaryPiEquiv_apply
import Theorems.hex_dd.hex_97.Thm_GroundTheory_Automorphic_vecCoords_vecOfCoords
import Theorems.hex_00.hex_9b.Thm_GroundTheory_Global_IdeleGroup_coe_finiteEmbedding
import Theorems.hex_16.hex_4a.Thm_GroundTheory_Global_IdeleGroup_coe_finiteProj
import Theorems.hex_04.hex_92.Thm_GroundTheory_Global_IdeleGroup_coe_finiteProj_diagonal
import Theorems.hex_4e.hex_63.Thm_GroundTheory_Global_IdeleGroup_coe_infiniteEmbedding
import Theorems.hex_f3.hex_08.Thm_GroundTheory_Global_IdeleGroup_coe_infiniteProj
import Theorems.hex_cb.hex_99.Thm_GroundTheory_Global_IdeleGroup_coe_infiniteProj_diagonal
import Theorems.hex_a4.hex_30.Thm_GroundTheory_Global_IdeleGroup_finiteAdeleSingle_apply_self
import Theorems.hex_01.hex_52.Thm_GroundTheory_Global_IdeleGroup_finiteProj_finiteEmbedding
import Theorems.hex_75.hex_53.Thm_GroundTheory_Global_IdeleGroup_finiteUnitsEquiv_apply
import Theorems.hex_c6.hex_e8.Thm_GroundTheory_Global_IdeleGroup_infiniteProj_infiniteEmbedding
import Theorems.hex_df.hex_db.Thm_GroundTheory_Global_IdeleGroup_prodRestrictedEquiv_apply_fst
import Theorems.hex_13.hex_87.Thm_GroundTheory_Global_IdeleGroup_prodRestrictedEquiv_apply_snd
import Theorems.hex_58.hex_1c.Thm_GroundTheory_Global_RestrictedProduct_continuousUnitsEquiv_apply
import Theorems.hex_f8.hex_84.Thm_GroundTheory_Global_adeleRing_mul_fst
import Theorems.hex_18.hex_00.Thm_GroundTheory_Global_adeleRing_mul_snd
import Theorems.hex_e2.hex_48.Thm_GroundTheory_Global_finiteAdeleInr_fst
import Theorems.hex_ad.hex_96.Thm_GroundTheory_Global_finiteAdeleInr_snd
import Theorems.hex_05.hex_c8.Thm_GroundTheory_Global_finiteAdeleSingleAdd_apply_self
import Theorems.hex_f4.hex_5f.Thm_GroundTheory_Global_infiniteAdeleInl_fst
import Theorems.hex_d3.hex_d5.Thm_GroundTheory_Global_infiniteAdeleInl_snd
import Theorems.hex_73.hex_db.Thm_GroundTheory_Global_infinitePlaceIncl_snd
import Theorems.hex_62.hex_08.Thm_GroundTheory_Global_residueFieldEquiv_mk
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
attribute [local simp] GroundTheory.Automorphic.AdelicGLn.diagonal_apply
attribute [local simp] GroundTheory.Automorphic.RestrictedProduct.matrixUnitsEquiv_apply
attribute [local simp] GroundTheory.Automorphic.coe_diagonalGL
attribute [local simp] GroundTheory.Automorphic.conj_conj
attribute [local simp] GroundTheory.Automorphic.hermTraceBilin_apply
attribute [local simp] GroundTheory.Automorphic.matrixCoords_zero
attribute [local simp] GroundTheory.Automorphic.unitaryPiEquiv_apply
attribute [local simp] GroundTheory.Global.IdeleGroup.coe_finiteEmbedding
attribute [local simp] GroundTheory.Global.IdeleGroup.coe_finiteProj
attribute [local simp] GroundTheory.Global.IdeleGroup.coe_finiteProj_diagonal
attribute [local simp] GroundTheory.Global.IdeleGroup.coe_infiniteEmbedding
attribute [local simp] GroundTheory.Global.IdeleGroup.coe_infiniteProj
attribute [local simp] GroundTheory.Global.IdeleGroup.coe_infiniteProj_diagonal
attribute [local simp] GroundTheory.Global.IdeleGroup.finiteAdeleSingle_apply_self
attribute [local simp] GroundTheory.Global.IdeleGroup.finiteProj_finiteEmbedding
attribute [local simp] GroundTheory.Global.IdeleGroup.finiteUnitsEquiv_apply
attribute [local simp] GroundTheory.Global.IdeleGroup.infiniteProj_infiniteEmbedding
attribute [local simp] GroundTheory.Global.IdeleGroup.prodRestrictedEquiv_apply_fst
attribute [local simp] GroundTheory.Global.IdeleGroup.prodRestrictedEquiv_apply_snd
attribute [local simp] GroundTheory.Global.RestrictedProduct.continuousUnitsEquiv_apply
attribute [local simp] GroundTheory.Global.adeleRing_mul_fst
attribute [local simp] GroundTheory.Global.adeleRing_mul_snd
attribute [local simp] GroundTheory.Global.finiteAdeleInr_fst
attribute [local simp] GroundTheory.Global.finiteAdeleInr_snd
attribute [local simp] GroundTheory.Global.finiteAdeleSingleAdd_apply_self
attribute [local simp] GroundTheory.Global.infiniteAdeleInl_fst
attribute [local simp] GroundTheory.Global.infiniteAdeleInl_snd
attribute [local simp] GroundTheory.Global.infinitePlaceIncl_snd
attribute [local simp] GroundTheory.Global.residueFieldEquiv_mk



set_option autoImplicit false
set_option linter.unusedSectionVars false
noncomputable section
open GroundTheory GroundTheory.Heights₂ GroundTheory.Heights₂.Heights GroundTheory.Heights₂.Heights.FiniteCovolume
open Module Matrix TensorProduct Topology NumberField IsDedekindDomain GroundTheory.Automorphic
  GroundTheory.Global
variable {K : Type*} [Field K] [NumberField K]
variable {E : Type*} [Field E] [NumberField E] [Algebra K E] [Algebra.IsQuadraticExtension K E]
variable {ι : Type*} [Fintype ι] [DecidableEq ι]
variable {κ : Type*} [Fintype κ] [DecidableEq κ] (b : Basis κ K E)
variable {H : Matrix ι ι E}
namespace GroundTheory.Heights₂.Heights.FiniteCovolume
theorem _root_.solution (hH : IsUnit H.det) : IsUnit (traceGram H b).det := by
  classical
  rw [isUnit_iff_ne_zero]
  intro h0
  obtain ⟨t, ht0, ht⟩ := Matrix.exists_vecMul_eq_zero_iff.2 h0
  set X : ι → K ⊗[K] E := vecOfCoords b K t with hXdef
  have hX : ∀ Y : ι → K ⊗[K] E, hermTrace K H K X Y = 0 := by
    intro Y
    rw [hermTrace_eq_sum_traceGram (H := H) (b := b) K, hXdef, vecCoords_vecOfCoords,
      Finset.sum_comm]
    refine Finset.sum_eq_zero fun c _ => ?_
    have hc := congrFun ht c
    simp only [vecMul, dotProduct, Pi.zero_apply] at hc
    simp only [Algebra.algebraMap_self, RingHom.id_apply]
    calc ∑ a, t a * vecCoords K b Y c * traceGram H b a c
        = vecCoords K b Y c * ∑ a, t a * traceGram H b a c := by
          rw [Finset.mul_sum]
          refine Finset.sum_congr rfl fun a _ => ?_
          ring
      _ = 0 := by rw [hc, mul_zero]
  have hX0 : X ≠ 0 := by
    intro h
    apply ht0
    rw [← vecCoords_vecOfCoords b K t, ← hXdef, h]
    funext a
    simp [vecCoords]
  obtain ⟨i, hi⟩ : ∃ i, X i ≠ 0 := by
    by_contra hc
    push_neg at hc
    exact hX0 (funext hc)
  have hci : conjBase K E K (X i) ≠ 0 := by
    intro h
    apply hi
    rw [← conjBase_conjBase (X i), h, map_zero]
  have hunit : IsUnit (conjBase K E K (X i)) := by
    have h1 : Algebra.TensorProduct.lid K E (conjBase K E K (X i)) ≠ 0 := by
      intro h
      exact hci ((Algebra.TensorProduct.lid K E).injective (by rw [h, map_zero]))
    have := (isUnit_iff_ne_zero.2 h1).map (Algebra.TensorProduct.lid K E).symm
    rwa [AlgEquiv.symm_apply_apply] at this
  obtain ⟨u, hu⟩ := hunit
  set Hb := baseMatrix K H K
  have hHb : IsUnit Hb.det := isUnit_det_baseMatrix H K hH
  set Y : ι → K ⊗[K] E := Hb⁻¹ *ᵥ Pi.single i (↑u⁻¹ : K ⊗[K] E)
  have hpair : hermPair K H K X Y = 1 := by
    unfold hermPair
    rw [show baseMatrix K H K = Hb from rfl, mulVec_mulVec, Matrix.mul_nonsing_inv _ hHb,
      one_mulVec, dotProduct_single, ← hu, Units.mul_inv]
  have h2 := hX Y
  rw [hermTrace, hpair, show (1 : K ⊗[K] E) = algebraMap K (K ⊗[K] E) 1 from (map_one _).symm,
    baseTrace_algebraMap, mul_one] at h2
  exact two_ne_zero h2
end GroundTheory.Heights₂.Heights.FiniteCovolume
