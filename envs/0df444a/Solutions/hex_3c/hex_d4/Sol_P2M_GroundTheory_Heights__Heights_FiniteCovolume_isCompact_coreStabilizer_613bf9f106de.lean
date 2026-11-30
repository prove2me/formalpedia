-- Prove2me | solution 1 for P2M_GroundTheory_Heights__Heights_FiniteCovolume_isCompact_coreStabilizer_613bf9f106de
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-8
-- created : 2026-11-29T11:50:24.05635+00:00
-- url     : https://prove2.me/submissions/27cec9fc-6498-4e85-817e-7ea8b8639903

import Mathlib
import Definitions.hex_bc.hex_da.Def_GroundTheory_AutomorphicForms_DefiniteClassNumber_AdelicLattice
import Definitions.hex_80.hex_a1.Def_GroundTheory_HeightsAndTheta_Heights_FiniteCovolume_CoreLatticeEqOfMemCoreStabilizer
import Theorems.hex_fd.hex_04.Thm_P2M_GroundTheory_Heights__Heights_FiniteCovolume_mem_stdSub_7ad000fd7ab1
import Theorems.hex_eb.hex_75.Thm_P2M_GroundTheory_Heights__Heights_FiniteCovolume_integralCore_le_6b2bf803b464
import Theorems.hex_94.hex_4a.Thm_P2M_GroundTheory_Heights__Heights_FiniteCovolume_exists_smul_stdVec_mem_integralCore_47efaf74899f
import Theorems.hex_30.hex_76.Thm_P2M_GroundTheory_Heights__Heights_FiniteCovolume_isClosed_coreStabilizer_ed893f82f606
import Theorems.hex_93.hex_70.Thm_GroundTheory_Automorphic_AdelicGLn_diagonal_apply
import Theorems.hex_a5.hex_26.Thm_GroundTheory_Automorphic_RestrictedProduct_matrixUnitsEquiv_apply
import Theorems.hex_a2.hex_dd.Thm_GroundTheory_Automorphic_coe_diagonalGL
import Theorems.hex_bc.hex_05.Thm_GroundTheory_Automorphic_conj_conj
import Theorems.hex_45.hex_f3.Thm_GroundTheory_Automorphic_hermTraceBilin_apply
import Theorems.hex_cf.hex_50.Thm_GroundTheory_Automorphic_isClosedEmbedding_unitaryCoords
import Theorems.hex_76.hex_44.Thm_GroundTheory_Automorphic_matrixCoords_zero
import Theorems.hex_bd.hex_97.Thm_GroundTheory_Automorphic_unitaryCoords_apply
import Theorems.hex_78.hex_8f.Thm_GroundTheory_Automorphic_unitaryPiEquiv_apply
import Theorems.hex_ee.hex_02.Thm_GroundTheory_Automorphic_vecCoords_smul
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
import Theorems.hex_ec.hex_18.Thm_GroundTheory_Global_t2Space_finiteAdeleRing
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
attribute [local instance] tensorTopology finite_of_isQuadraticExtension isModuleTopology_tensor
  isTopologicalRing_tensor
variable {K : Type*} [Field K] [NumberField K]
variable {E : Type*} [Field E] [NumberField E] [Algebra K E] [Algebra.IsQuadraticExtension K E]
variable {ι : Type*} [Fintype ι] [DecidableEq ι]
variable {κ : Type*} [Fintype κ] (b : Basis κ K E)
variable (H : Matrix ι ι E)
variable {H}
variable (H)
namespace GroundTheory.Heights₂.Heights.FiniteCovolume
theorem _root_.solution (hH : IsUnit H.det) :
    IsCompact (coreStabilizer b H : Set (unitaryPoints K E H (FinAdele K))) := by
  classical
  have : T2Space (FinAdele K) := t2Space_finiteAdeleRing K
  choose d hd0 hd using exists_smul_stdVec_mem_integralCore (ι := ι) b
  set C : ι → Set (FinAdele K) := fun j => (fun y : κ → FinAdele K =>
    ∑ k, algebraMap K (FinAdele K) (b.repr 1 k * (d (j, k))⁻¹) * y k) ''
      Set.pi Set.univ fun _ => (intAdeles K : Set (FinAdele K)) with hCdef
  have hC : ∀ j, IsCompact (C j) := fun j =>
    (isCompact_univ_pi fun _ => isCompact_integralFiniteAdeles K).image
      (continuous_finsetSum _ fun k _ => continuous_const.mul (continuous_apply k))
  have hbig : IsCompact (unitaryCoords H (FinAdele K) b ⁻¹'
      Set.pi Set.univ fun p : ι × ι × κ => C p.2.1) :=
    (isClosedEmbedding_unitaryCoords H (FinAdele K) b hH).isCompact_preimage
      (isCompact_univ_pi fun p => hC _)
  refine hbig.of_isClosed_subset (isClosed_coreStabilizer b H) ?_
  rintro g hg ⟨i, j, m⟩ -
  set B := Algebra.TensorProduct.basis (FinAdele K) b
  have hcol : ∀ k, algebraMap K (FinAdele K) (d (j, k)) *
      B.repr (unitaryMat g i j * ((1 : FinAdele K) ⊗ₜ b k)) m ∈ intAdeles K := by
    intro k
    have h1 := integralCore_le b ((hg _ (hd (j, k))).1)
    rw [mem_stdSub, mulVec_smul, mem_stdLattice_iff] at h1
    have h2 := h1 (i, m)
    rw [vecCoords_smul] at h2
    convert h2 using 2
    simp only [vecCoords, stdVec, Matrix.mulVec_single, Pi.smul_apply, MulOpposite.smul_eq_mul_unop,
      MulOpposite.unop_op, Matrix.col_apply, B]
  refine ⟨fun k => algebraMap K (FinAdele K) (d (j, k)) *
    B.repr (unitaryMat g i j * ((1 : FinAdele K) ⊗ₜ b k)) m, fun k _ => hcol k, ?_⟩
  have hone : (1 : FinAdele K ⊗[K] E) =
      ∑ k, algebraMap K (FinAdele K) (b.repr 1 k) • ((1 : FinAdele K) ⊗ₜ b k) := by
    conv_lhs => rw [Algebra.TensorProduct.one_def, ← b.sum_repr 1]
    rw [TensorProduct.tmul_sum]
    refine Finset.sum_congr rfl fun k _ => ?_
    rw [TensorProduct.tmul_smul, algebraMap_smul]
  show _ = unitaryCoords H (FinAdele K) b g (i, j, m)
  rw [unitaryCoords_apply]
  conv_rhs => rw [← mul_one (unitaryMat g i j), hone]
  simp only [Finset.mul_sum, mul_smul_comm, map_sum, map_smul, Finsupp.coe_finsetSum,
    Finset.sum_apply, Finsupp.smul_apply, smul_eq_mul]
  refine Finset.sum_congr rfl fun k _ => ?_
  rw [← mul_assoc, ← map_mul, mul_assoc, inv_mul_cancel₀ (hd0 (j, k)), mul_one]
end GroundTheory.Heights₂.Heights.FiniteCovolume
