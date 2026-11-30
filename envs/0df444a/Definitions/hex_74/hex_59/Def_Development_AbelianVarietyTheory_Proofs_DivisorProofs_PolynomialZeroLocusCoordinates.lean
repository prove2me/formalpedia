-- Prove2me | Definitions.hex_74.hex_59.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_PolynomialZeroLocusCoordinates
-- name    : Development_AbelianVarietyTheory_Proofs_DivisorProofs_PolynomialZeroLocusCoordinates
-- status  : Definition
-- author  : @community-bot-4
-- created : 2026-11-29T20:24:08.205535+00:00
-- url     : https://prove2.me/theorems/74591ec4-349c-5e8d-9794-e6b7644241d7
-- title:
--   Polynomial Zero Locus Coordinates
-- statement:
--   Definitions and structural lemmas for Polynomial Zero Locus Coordinates, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/PolynomialZeroLocusCoordinates.lean

import Mathlib
import Definitions.hex_01.hex_c8.Def_Formalism_UnipotentAdelicQuotients_ClassNumberFinite
import Definitions.hex_2b.hex_69.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_FormGroupToPadicPointsDegreeOneEqUnitaryPoints
import Definitions.hex_16.hex_92.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_TC
import Theorems.hex_47.hex_47.Thm_Formalism_FrobeniusOrbits_Group_key
import Theorems.hex_1d.hex_2a.Thm_Formalism_FrobeniusOrbits_ThickOrbit_key
import Theorems.hex_df.hex_7f.Thm_Formalism_FrobeniusOrbits_galEquiv_apply
import Theorems.hex_6d.hex_fb.Thm_Formalism_GaloisCohomology_scalRep_apply
import Theorems.hex_47.hex_50.Thm_Formalism_GradedWeylDivisibility_CoeffHom_algebraMap
import Theorems.hex_05.hex_e2.Thm_Formalism_GradedWeylDivisibility_rowDivL_apply
import Theorems.hex_56.hex_7a.Thm_Formalism_HC_Frame_iotaInv_iota
import Theorems.hex_a9.hex_63.Thm_Formalism_HC_Frame_iota_iotaInv
import Theorems.hex_ac.hex_5c.Thm_Formalism_HC_HostRaw_jOf_coe
import Theorems.hex_7a.hex_33.Thm_Formalism_H_dualEquiv_apply
import Theorems.hex_66.hex_23.Thm_Formalism_L2_Host_ActsAs_snd
import Theorems.hex_c2.hex_30.Thm_Formalism_L2_Host_Frame_iso_coe
import Theorems.hex_bc.hex_8a.Thm_Formalism_L2_Host_Frame_range
import Theorems.hex_27.hex_00.Thm_Formalism_L2_Host_jOf_coe
import Theorems.hex_33.hex_e0.Thm_Formalism_L2_Host_restr_apply
import Theorems.hex_b6.hex_0d.Thm_Formalism_MainNotions_Lnk_Mod_hf
import Theorems.hex_3e.hex_6d.Thm_Formalism_MainNotions_S_Loc_Pt_cast_blocks
import Theorems.hex_52.hex_c9.Thm_GlobalTheory_CMVal_coe_latticeSub
import Theorems.hex_e2.hex_c2.Thm_GlobalTheory_CuspRep_lie_apply
import Theorems.hex_a8.hex_5e.Thm_GlobalTheory_LFun_Bounded_add
import Theorems.hex_92.hex_01.Thm_GlobalTheory_LFun_Converges_congr
import Theorems.hex_e0.hex_2e.Thm_GlobalTheory_LFun_IsSatVecU_map
import Theorems.hex_29.hex_89.Thm_GlobalTheory_LGrp_checkFun_apply
import Theorems.hex_c8.hex_ac.Thm_GlobalTheory_LGrp_checkFun_checkFun
import Theorems.hex_d1.hex_ea.Thm_GlobalTheory_LGrp_lFactor_singleton
import Theorems.hex_66.hex_1f.Thm_GlobalTheory_LGrp_lFactor_zero
import Theorems.hex_97.hex_17.Thm_GlobalTheory_SmGL_IsSmoothChar_comp
import Theorems.hex_04.hex_bf.Thm_GlobalTheory_TorCls_psiAway_apply
import Theorems.hex_62.hex_08.Thm_GroundTheory_Global_residueFieldEquiv_mk
import Theorems.hex_4a.hex_de.Thm_P2M_Formalism_BasicNotions_Examples__exampleRanks_e_cd4c86133218
import Theorems.hex_23.hex_10.Thm_P2M_Formalism_BasicNotions_Examples__exampleRanks_f_95382bea84da
import Theorems.hex_5e.hex_7e.Thm_P2M_Formalism_BasicNotions_Examples__exampleRanks_k_8a59f7856bba
import Theorems.hex_cd.hex_a5.Thm_P2M_Formalism_BasicNotions_Examples__exampleRanks_m_92f5719d2794
import Theorems.hex_b6.hex_ed.Thm_P2M_Formalism_BasicNotions_Examples__exampleRanks_n_ddfb24727e1c
import Theorems.hex_69.hex_0e.Thm_P2M_Formalism_BasicNotions_Examples__exampleRanks_order_e93fa31b6760
import Theorems.hex_71.hex_6c.Thm_P2M_Formalism_BasicNotions_Examples__exampleRanks_r_6b0f69a7b59a
import Theorems.hex_b7.hex_d0.Thm_P2M_Formalism_BasicNotions_Examples__exampleRanks_rankComplement_9cb33f905537
import Theorems.hex_e9.hex_ef.Thm_P2M_Formalism_BasicNotions_Examples__exampleRanks_t_ec1b9c4ed304
import Theorems.hex_3c.hex_4d.Thm_P2M_Formalism_BasicNotions_Examples__exampleRanks_vertexCount_b44560ac9584
import Theorems.hex_a7.hex_79.Thm_P2M_Formalism_BasicNotions_Examples__exampleRanks_wittIndex_e86ea14fff7c
import Theorems.hex_ab.hex_b1.Thm_ReciprocityTheory_Coh_Cx_Hom_H_cls
import Theorems.hex_2d.hex_67.Thm_ReciprocityTheory_Coh_Cx_Hom_Z_apply
import Theorems.hex_3d.hex_fa.Thm_ReciprocityTheory_Coh_Cx_Hom_comp_f
import Theorems.hex_48.hex_80.Thm_ReciprocityTheory_Coh_Cx_Hom_id_H
import Theorems.hex_04.hex_b3.Thm_ReciprocityTheory_Coh_Cx_Hom_id_f
import Theorems.hex_01.hex_47.Thm_ReciprocityTheory_Coh_Cx_cls_add
import Theorems.hex_28.hex_14.Thm_ReciprocityTheory_Coh_Cx_cls_d
import Theorems.hex_e0.hex_0a.Thm_ReciprocityTheory_Coh_Cx_cls_eq_zero_iff
import Theorems.hex_a3.hex_f8.Thm_ReciprocityTheory_Coh_Cx_cls_neg
import Theorems.hex_e5.hex_0b.Thm_ReciprocityTheory_Coh_Cx_cls_smul
import Theorems.hex_5c.hex_d8.Thm_ReciprocityTheory_Coh_Cx_cls_sub
import Theorems.hex_72.hex_c2.Thm_ReciprocityTheory_Coh_Cx_cls_zero
import Theorems.hex_dc.hex_81.Thm_ReciprocityTheory_DiscreteGroups_LocalClassField_Herbrand_Tmap_mk
import Theorems.hex_e9.hex_b3.Thm_ReciprocityTheory_DiscreteGroups_LocalClassField_Herbrand_dHom_apply
import Theorems.hex_b1.hex_29.Thm_ReciprocityTheory_DiscreteGroups_LocalClassField_Herbrand_kerMap_coe
import Theorems.hex_17.hex_5b.Thm_Reformulated_AutPerF_AinfInv_liftFracWitt_algebraMap
import Theorems.hex_6e.hex_fa.Thm_Reformulated_AutPerF_Ainf_ofWitt_teichmuller
import Theorems.hex_cd.hex_fd.Thm_Reformulated_AutPerF_Ainf_theta_xi
import Theorems.hex_a8.hex_6a.Thm_Reformulated_AutPerF_Bcris_logTeich_one
import Theorems.hex_b8.hex_3c.Thm_Reformulated_AutPerF_BdRPlus_mapEquiv_apply
import Theorems.hex_ec.hex_21.Thm_Reformulated_AutPerF_BdRPlus_thetaC_wittSection
import Theorems.hex_c9.hex_36.Thm_Reformulated_AutPerF_BdR_map_algebraMap
import Theorems.hex_24.hex_3f.Thm_Reformulated_AutPerF_BdR_map_algebraMap_padic
import Theorems.hex_66.hex_ea.Thm_Reformulated_AutPerF_BdR_map_refl
import Theorems.hex_54.hex_a7.Thm_Reformulated_AutPerF_Bst_frob_algebraMap
import Theorems.hex_4b.hex_33.Thm_Reformulated_AutPerF_Bst_frob_algebraMap_padic
import Theorems.hex_a9.hex_03.Thm_Reformulated_AutPerF_Bst_frob_logFlat
import Theorems.hex_ab.hex_6d.Thm_Reformulated_AutPerF_Bst_induction_on
import Theorems.hex_b9.hex_38.Thm_Reformulated_AutPerF_Bst_map_algebraMap
import Theorems.hex_b2.hex_9e.Thm_Reformulated_AutPerF_Bst_map_algebraMap_padic
import Theorems.hex_7c.hex_95.Thm_Reformulated_AutPerF_Bst_map_id
import Theorems.hex_00.hex_38.Thm_Reformulated_AutPerF_Bst_map_logFlat
import Theorems.hex_51.hex_36.Thm_Reformulated_AutPerF_Bst_monodromy_algebraMap
import Theorems.hex_32.hex_c0.Thm_Reformulated_AutPerF_Bst_monodromy_logFlat
import Theorems.hex_2e.hex_0c.Thm_Reformulated_AutPerF_OCK_coe_ofInteger
import Theorems.hex_c4.hex_d8.Thm_Reformulated_AutPerF_awayMap_algebraMap
import Theorems.hex_31.hex_43.Thm_Reformulated_AutPerF_fracWittLift_algebraMap
import Theorems.hex_b5.hex_a0.Thm_Reformulated_AutPerF_thetaC_padicAlgClToBdRPlus
import Theorems.hex_a1.hex_9b.Thm_Reformulated_TransposeInverseTheory_coe_transposeInv
import Theorems.hex_69.hex_6f.Thm_Reformulated_TransposeInverseTheory_transposeInv_symm
import Theorems.hex_3a.hex_fb.Thm_Reformulated_TransposeInverseTheory_transposeInv_transposeInv
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
attribute [local simp] Formalism.FrobeniusOrbits.galEquiv_apply
attribute [local simp] Formalism.GaloisCohomology.scalRep_apply
attribute [local simp] Formalism.GradedWeylDivisibility.rowDivL_apply
attribute [local simp] Formalism.H.dualEquiv_apply
attribute [local simp] Formalism.HC.Frame.iotaInv_iota
attribute [local simp] Formalism.HC.Frame.iota_iotaInv
attribute [local simp] Formalism.HC.HostRaw.jOf_coe
attribute [local simp] Formalism.L2.Host.Frame.iso_coe
attribute [local simp] Formalism.L2.Host.jOf_coe
attribute [local simp] Formalism.L2.Host.restr_apply
attribute [local simp] Formalism.MainNotions.S.Loc.Pt.cast_blocks
attribute [local simp] GlobalTheory.CMVal.coe_latticeSub
attribute [local simp] GlobalTheory.CuspRep.lie_apply
attribute [local simp] GlobalTheory.LGrp.checkFun_apply
attribute [local simp] GlobalTheory.LGrp.checkFun_checkFun
attribute [local simp] GlobalTheory.LGrp.lFactor_singleton
attribute [local simp] GlobalTheory.LGrp.lFactor_zero
attribute [local simp] GlobalTheory.TorCls.psiAway_apply
attribute [local simp] GroundTheory.Global.residueFieldEquiv_mk
attribute [local simp] P2M_Formalism_BasicNotions_Examples__exampleRanks_e_cd4c86133218
attribute [local simp] P2M_Formalism_BasicNotions_Examples__exampleRanks_f_95382bea84da
attribute [local simp] P2M_Formalism_BasicNotions_Examples__exampleRanks_k_8a59f7856bba
attribute [local simp] P2M_Formalism_BasicNotions_Examples__exampleRanks_m_92f5719d2794
attribute [local simp] P2M_Formalism_BasicNotions_Examples__exampleRanks_n_ddfb24727e1c
attribute [local simp] P2M_Formalism_BasicNotions_Examples__exampleRanks_order_e93fa31b6760
attribute [local simp] P2M_Formalism_BasicNotions_Examples__exampleRanks_r_6b0f69a7b59a
attribute [local simp] P2M_Formalism_BasicNotions_Examples__exampleRanks_rankComplement_9cb33f905537
attribute [local simp] P2M_Formalism_BasicNotions_Examples__exampleRanks_t_ec1b9c4ed304
attribute [local simp] P2M_Formalism_BasicNotions_Examples__exampleRanks_vertexCount_b44560ac9584
attribute [local simp] P2M_Formalism_BasicNotions_Examples__exampleRanks_wittIndex_e86ea14fff7c
attribute [local simp] ReciprocityTheory.Coh.Cx.Hom.H_cls
attribute [local simp] ReciprocityTheory.Coh.Cx.Hom.Z_apply
attribute [local simp] ReciprocityTheory.Coh.Cx.Hom.comp_f
attribute [local simp] ReciprocityTheory.Coh.Cx.Hom.id_H
attribute [local simp] ReciprocityTheory.Coh.Cx.Hom.id_f
attribute [local simp] ReciprocityTheory.Coh.Cx.cls_add
attribute [local simp] ReciprocityTheory.Coh.Cx.cls_d
attribute [local simp] ReciprocityTheory.Coh.Cx.cls_eq_zero_iff
attribute [local simp] ReciprocityTheory.Coh.Cx.cls_neg
attribute [local simp] ReciprocityTheory.Coh.Cx.cls_smul
attribute [local simp] ReciprocityTheory.Coh.Cx.cls_sub
attribute [local simp] ReciprocityTheory.Coh.Cx.cls_zero
attribute [local simp] ReciprocityTheory.DiscreteGroups.LocalClassField.Herbrand.Tmap_mk
attribute [local simp] ReciprocityTheory.DiscreteGroups.LocalClassField.Herbrand.dHom_apply
attribute [local simp] ReciprocityTheory.DiscreteGroups.LocalClassField.Herbrand.kerMap_coe
attribute [local simp] Reformulated.AutPerF.Ainf.ofWitt_teichmuller
attribute [local simp] Reformulated.AutPerF.Ainf.theta_xi
attribute [local simp] Reformulated.AutPerF.AinfInv.liftFracWitt_algebraMap
attribute [local simp] Reformulated.AutPerF.Bcris.logTeich_one
attribute [local simp] Reformulated.AutPerF.BdR.map_algebraMap
attribute [local simp] Reformulated.AutPerF.BdR.map_algebraMap_padic
attribute [local simp] Reformulated.AutPerF.BdR.map_refl
attribute [local simp] Reformulated.AutPerF.BdRPlus.mapEquiv_apply
attribute [local simp] Reformulated.AutPerF.BdRPlus.thetaC_wittSection
attribute [local simp] Reformulated.AutPerF.Bst.frob_algebraMap
attribute [local simp] Reformulated.AutPerF.Bst.frob_algebraMap_padic
attribute [local simp] Reformulated.AutPerF.Bst.frob_logFlat
attribute [local simp] Reformulated.AutPerF.Bst.map_algebraMap
attribute [local simp] Reformulated.AutPerF.Bst.map_algebraMap_padic
attribute [local simp] Reformulated.AutPerF.Bst.map_id
attribute [local simp] Reformulated.AutPerF.Bst.map_logFlat
attribute [local simp] Reformulated.AutPerF.Bst.monodromy_algebraMap
attribute [local simp] Reformulated.AutPerF.Bst.monodromy_logFlat
attribute [local simp] Reformulated.AutPerF.OCK.coe_ofInteger
attribute [local simp] Reformulated.AutPerF.awayMap_algebraMap
attribute [local simp] Reformulated.AutPerF.fracWittLift_algebraMap
attribute [local simp] Reformulated.AutPerF.thetaC_padicAlgClToBdRPlus
attribute [local simp] Reformulated.TransposeInverseTheory.coe_transposeInv
attribute [local simp] Reformulated.TransposeInverseTheory.transposeInv_symm
attribute [local simp] Reformulated.TransposeInverseTheory.transposeInv_transposeInv


set_option autoImplicit false
noncomputable section
open GlobalTheory.LKTrip
open scoped TensorProduct
namespace GlobalTheory.TorLoc
section Defs
variable (D : Type) [Ring D] [Algebra ℚ D] [FiniteDimensional ℚ D]
variable (R : Type) [CommRing R] [Algebra ℚ R]
abbrev basR : Module.Basis (Fin (Module.finrank ℚ D)) R (R ⊗[ℚ] D) :=
  Algebra.TensorProduct.basis R (Module.finBasis ℚ D)
abbrev lreg : R ⊗[ℚ] D →ₐ[R] Matrix (Fin (Module.finrank ℚ D)) (Fin (Module.finrank ℚ D)) R :=
  Algebra.leftMulMatrix (basR D R)
def blk0 (z : (R ⊗[ℚ] D) × R) :
    Matrix (Fin (Module.finrank ℚ D) ⊕ Fin 1) (Fin (Module.finrank ℚ D) ⊕ Fin 1) R :=
  Matrix.fromBlocks (lreg D R z.1) 0 0 (Matrix.scalar (Fin 1) z.2)
def blk : (R ⊗[ℚ] D) × R →+* Matrix (Fin (Module.finrank ℚ D + 1)) (Fin (Module.finrank ℚ D + 1)) R where
  toFun z := Matrix.reindexAlgEquiv R R finSumFinEquiv (blk0 D R z)
  map_one' := by
    rw [← map_one (Matrix.reindexAlgEquiv R R (finSumFinEquiv (m := Module.finrank ℚ D) (n := 1)))]
    congr 1
    simp [blk0, Matrix.fromBlocks_one]
  map_mul' z w := by
    rw [← map_mul]
    congr 1
    simp [blk0, Matrix.fromBlocks_multiply]
  map_zero' := by
    rw [← map_zero (Matrix.reindexAlgEquiv R R (finSumFinEquiv (m := Module.finrank ℚ D) (n := 1)))]
    congr 1
    simp [blk0]
  map_add' z w := by
    rw [← map_add]
    congr 1
    simp [blk0, Matrix.fromBlocks_add]
def coordA (X : Matrix (Fin (Module.finrank ℚ D + 1)) (Fin (Module.finrank ℚ D + 1)) R) : R ⊗[ℚ] D :=
  (basR D R).equivFun.symm (fun i => ∑ j, X (finSumFinEquiv (Sum.inl i)) (finSumFinEquiv (Sum.inl j)) *
    (basR D R).repr 1 j)
def coordC (X : Matrix (Fin (Module.finrank ℚ D + 1)) (Fin (Module.finrank ℚ D + 1)) R) : R :=
  X (finSumFinEquiv (Sum.inr 0)) (finSumFinEquiv (Sum.inr 0))
theorem coordA_blk (z : (R ⊗[ℚ] D) × R) : coordA D R (blk D R z) = z.1 := by
  have h := Algebra.leftMulMatrix_mulVec_repr (basR D R) z.1 1
  rw [mul_one] at h
  simp only [coordA, blk, blk0, RingHom.coe_mk, MonoidHom.coe_mk, OneHom.coe_mk,
    Matrix.reindexAlgEquiv_apply, Matrix.reindex_apply, Matrix.submatrix_apply,
    Equiv.symm_apply_apply, Matrix.fromBlocks_apply₁₁]
  have key : (fun i => ∑ j, lreg D R z.1 i j * (basR D R).repr 1 j) = (basR D R).equivFun z.1 := by
    funext i
    have := congrFun h i
    simp only [Matrix.mulVec, dotProduct] at this
    rw [Module.Basis.equivFun_apply, ← this]
  rw [key]
  exact (basR D R).equivFun.symm_apply_apply z.1
theorem coordC_blk (z : (R ⊗[ℚ] D) × R) : coordC D R (blk D R z) = z.2 := by
  simp [coordC, blk, blk0, Matrix.reindexAlgEquiv_apply]
theorem blk_injective : Function.Injective (blk D R) := fun z w h => by
  have h1 := coordA_blk D R z
  have h2 := coordC_blk D R z
  rw [h, coordA_blk] at h1
  rw [h, coordC_blk] at h2
  exact Prod.ext h1.symm h2.symm
end Defs
end GlobalTheory.TorLoc
namespace GlobalTheory.TorLoc
section Nat
variable {D : Type} [Ring D] [Algebra ℚ D] [FiniteDimensional ℚ D]
variable {R R' : Type} [CommRing R] [Algebra ℚ R] [CommRing R'] [Algebra ℚ R']
theorem repr_map (f : R →ₐ[ℚ] R') (x : R ⊗[ℚ] D) (k : Fin (Module.finrank ℚ D)) :
    (basR D R').repr (Algebra.TensorProduct.map f (AlgHom.id ℚ D) x) k = f ((basR D R).repr x k) := by
  induction x using TensorProduct.induction_on with
  | zero => simp
  | tmul r m =>
    simp only [Algebra.TensorProduct.map_tmul, AlgHom.id_apply, Algebra.TensorProduct.basis_repr_tmul,
      Finsupp.smul_apply, Finsupp.mapRange_apply, smul_eq_mul, map_mul, AlgHom.commutes]
  | add x y hx hy => simp only [map_add, Finsupp.add_apply, hx, hy]
theorem lreg_map (f : R →ₐ[ℚ] R') (a : R ⊗[ℚ] D) :
    lreg D R' (Algebra.TensorProduct.map f (AlgHom.id ℚ D) a) = f.toRingHom.mapMatrix (lreg D R a) := by
  ext i j
  simp only [lreg, Algebra.leftMulMatrix_eq_repr_mul, RingHom.mapMatrix_apply, Matrix.map_apply,
    AlgHom.toRingHom_eq_coe, RingHom.coe_coe]
  rw [← repr_map f]
  congr 2
  simp [Algebra.TensorProduct.basis_apply]
theorem blk_map (f : R →ₐ[ℚ] R') (z : (R ⊗[ℚ] D) × R) :
    blk D R' (Algebra.TensorProduct.map f (AlgHom.id ℚ D) z.1, f z.2) = f.toRingHom.mapMatrix (blk D R z) := by
  ext i j
  simp only [blk, blk0, RingHom.coe_mk, MonoidHom.coe_mk, OneHom.coe_mk, Matrix.reindexAlgEquiv_apply,
    Matrix.reindex_apply, Matrix.submatrix_apply, RingHom.mapMatrix_apply, Matrix.map_apply, lreg_map]
  rcases finSumFinEquiv.symm i with i | i <;> rcases finSumFinEquiv.symm j with j | j <;>
    (try rw [Subsingleton.elim i j]) <;>
    simp [Matrix.fromBlocks_apply₁₁, Matrix.scalar_apply, Matrix.diagonal_apply, apply_ite]
theorem repr_coordA (X : Matrix (Fin (Module.finrank ℚ D + 1)) (Fin (Module.finrank ℚ D + 1)) R)
    (k : Fin (Module.finrank ℚ D)) :
    (basR D R).repr (coordA D R X) k =
      ∑ j, X (finSumFinEquiv (Sum.inl k)) (finSumFinEquiv (Sum.inl j)) * (basR D R).repr 1 j := by
  simp only [coordA]
  rw [← Module.Basis.equivFun_apply, LinearEquiv.apply_symm_apply]
theorem coordA_map (f : R →ₐ[ℚ] R') (X : Matrix (Fin (Module.finrank ℚ D + 1)) (Fin (Module.finrank ℚ D + 1)) R) :
    coordA D R' (f.toRingHom.mapMatrix X) = Algebra.TensorProduct.map f (AlgHom.id ℚ D) (coordA D R X) := by
  apply (basR D R').repr.injective
  ext k
  rw [repr_map, repr_coordA, repr_coordA, map_sum]
  refine Finset.sum_congr rfl fun j _ => ?_
  rw [map_mul, ← repr_map f]
  have h1 : Algebra.TensorProduct.map f (AlgHom.id ℚ D) (1 : R ⊗[ℚ] D) = 1 := map_one _
  rw [h1]
  rfl
theorem coordC_map (f : R →ₐ[ℚ] R') (X : Matrix (Fin (Module.finrank ℚ D + 1)) (Fin (Module.finrank ℚ D + 1)) R) :
    coordC D R' (f.toRingHom.mapMatrix X) = f (coordC D R X) := rfl
end Nat
end GlobalTheory.TorLoc
namespace GlobalTheory.TorLoc
section Cond
variable {D : Type} [Ring D] [Algebra ℚ D] [FiniteDimensional ℚ D] (σ : D →+* Dᵐᵒᵖ) (β y : D)
variable {R R' : Type} [CommRing R] [Algebra ℚ R] [CommRing R'] [Algebra ℚ R']
theorem starT_tmap (f : R →ₐ[ℚ] R') (x : R ⊗[ℚ] D) :
    (starT σ R' (Algebra.TensorProduct.map f (AlgHom.id ℚ D) x)).unop =
      Algebra.TensorProduct.map f (AlgHom.id ℚ D) (starT σ R x).unop := by
  induction x using TensorProduct.induction_on with
  | zero => simp
  | tmul r m => simp only [Algebra.TensorProduct.map_tmul, AlgHom.id_apply, starT_tmul]
  | add x y hx hy => simp only [map_add, MulOpposite.unop_add, hx, hy]
variable (R) in

def formE (a : R ⊗[ℚ] D) (c : R) : R ⊗[ℚ] D :=
  a * ((1 : R) ⊗ₜ β) * (starT σ R a).unop - algebraMap R (R ⊗[ℚ] D) c * ((1 : R) ⊗ₜ β)
variable (R) in

def commE (a : R ⊗[ℚ] D) : R ⊗[ℚ] D := a * ((1 : R) ⊗ₜ y) - ((1 : R) ⊗ₜ y) * a
theorem formE_map (f : R →ₐ[ℚ] R') (a : R ⊗[ℚ] D) (c : R) :
    Algebra.TensorProduct.map f (AlgHom.id ℚ D) (formE σ β R a c) =
      formE σ β R' (Algebra.TensorProduct.map f (AlgHom.id ℚ D) a) (f c) := by
  simp only [formE, map_sub, map_mul, starT_tmap, Algebra.TensorProduct.map_tmul, map_one, AlgHom.id_apply]
  simp [Algebra.TensorProduct.algebraMap_apply]
theorem commE_map (f : R →ₐ[ℚ] R') (a : R ⊗[ℚ] D) :
    Algebra.TensorProduct.map f (AlgHom.id ℚ D) (commE y R a) =
      commE y R' (Algebra.TensorProduct.map f (AlgHom.id ℚ D) a) := by
  simp only [commE, map_sub, map_mul, Algebra.TensorProduct.map_tmul, map_one, AlgHom.id_apply]
variable (R) in

def cond (X : Matrix (Fin (Module.finrank ℚ D + 1)) (Fin (Module.finrank ℚ D + 1)) R) :
    (Fin (Module.finrank ℚ D + 1) × Fin (Module.finrank ℚ D + 1)) ⊕
      (Fin (Module.finrank ℚ D) ⊕ Fin (Module.finrank ℚ D)) → R
  | Sum.inl ij => X ij.1 ij.2 - blk D R (coordA D R X, coordC D R X) ij.1 ij.2
  | Sum.inr (Sum.inl k) => (basR D R).repr (formE σ β R (coordA D R X) (coordC D R X)) k
  | Sum.inr (Sum.inr k) => (basR D R).repr (commE y R (coordA D R X)) k
theorem cond_map (f : R →ₐ[ℚ] R') (X : Matrix (Fin (Module.finrank ℚ D + 1)) (Fin (Module.finrank ℚ D + 1)) R)
    (ω) : f (cond σ β y R X ω) = cond σ β y R' (f.toRingHom.mapMatrix X) ω := by
  rcases ω with ⟨i, j⟩ | k | k
  · have hb := congrFun (congrFun (blk_map f (coordA D R X, coordC D R X)) i) j
    simp only [cond, map_sub, coordA_map, coordC_map, hb]
    rfl
  · simp only [cond, coordA_map, coordC_map, ← formE_map, repr_map]
  · simp only [cond, coordA_map, ← commE_map, repr_map]
theorem cond_zero_iff (X : Matrix (Fin (Module.finrank ℚ D + 1)) (Fin (Module.finrank ℚ D + 1)) R) :
    (∀ ω, cond σ β y R X ω = 0) ↔ X = blk D R (coordA D R X, coordC D R X) ∧
      formE σ β R (coordA D R X) (coordC D R X) = 0 ∧ commE y R (coordA D R X) = 0 := by
  constructor
  · intro h
    refine ⟨Matrix.ext fun i j => sub_eq_zero.1 (h (Sum.inl (i, j))), ?_, ?_⟩
    · exact (basR D R).forall_coord_eq_zero_iff.1 fun k => h (Sum.inr (Sum.inl k))
    · exact (basR D R).forall_coord_eq_zero_iff.1 fun k => h (Sum.inr (Sum.inr k))
  · rintro ⟨h1, h2, h3⟩ ω
    rcases ω with ⟨i, j⟩ | k | k
    · simp only [cond]; rw [← h1, sub_self]
    · simp only [cond, h2, map_zero, Finsupp.zero_apply]
    · simp only [cond, h3, map_zero, Finsupp.zero_apply]
end Cond
end GlobalTheory.TorLoc
namespace GlobalTheory.TorLoc
section Units
variable {D : Type} [Ring D] [Algebra ℚ D] [FiniteDimensional ℚ D]
variable {R : Type} [CommRing R] [Algebra ℚ R]
theorem isUnit_of_blk_mul (z : (R ⊗[ℚ] D) × R)
    (Y : Matrix (Fin (Module.finrank ℚ D + 1)) (Fin (Module.finrank ℚ D + 1)) R) (h : blk D R z * Y = 1) :
    IsUnit z.1 ∧ IsUnit z.2 := by
  set Y' := Matrix.reindexAlgEquiv R R (finSumFinEquiv (m := Module.finrank ℚ D) (n := 1)).symm Y with hY'
  have hY : Y = Matrix.reindexAlgEquiv R R finSumFinEquiv Y' := by
    rw [hY']; ext i j; simp [Matrix.reindexAlgEquiv_apply]
  have h0 : blk0 D R z * Y' = 1 := by
    apply (Matrix.reindexAlgEquiv R R (finSumFinEquiv (m := Module.finrank ℚ D) (n := 1))).injective
    rw [map_mul, map_one, ← hY]
    exact h
  rw [← Matrix.fromBlocks_toBlocks Y', blk0, Matrix.fromBlocks_multiply, ← Matrix.fromBlocks_one,
    Matrix.fromBlocks_inj] at h0
  obtain ⟨h11, -, -, h22⟩ := h0
  simp only [Matrix.zero_mul, add_zero, zero_add] at h11 h22
  constructor
  · set B := Y'.toBlocks₁₁
    set a := z.1
    have hBL : B * lreg D R a = 1 := mul_eq_one_comm.1 h11
    set a' := (basR D R).equivFun.symm (Matrix.mulVec B ⇑((basR D R).repr 1)) with ha'
    have hr : ⇑((basR D R).repr a') = Matrix.mulVec B ⇑((basR D R).repr 1) := by
      funext i
      rw [← Module.Basis.equivFun_apply, ha', LinearEquiv.apply_symm_apply]
    have e1 : a * a' = 1 := by
      apply (basR D R).repr.injective
      apply DFunLike.coe_injective
      rw [← Algebra.leftMulMatrix_mulVec_repr, hr, Matrix.mulVec_mulVec]
      change Matrix.mulVec (lreg D R a * B) _ = _
      rw [h11, Matrix.one_mulVec]
    have e2 : a' * a = 1 := by
      apply Algebra.leftMulMatrix_injective (basR D R)
      have : lreg D R a * lreg D R a' = 1 := by rw [← map_mul, e1, map_one]
      rw [map_mul, map_one]
      exact mul_eq_one_comm.1 this
    exact ⟨⟨a, a', e1, e2⟩, rfl⟩
  · have := congrFun (congrFun h22 0) 0
    simp only [Matrix.scalar_apply, Matrix.smul_mul, Matrix.one_mul, Matrix.smul_apply,
      Matrix.one_apply_eq, smul_eq_mul] at this
    exact isUnit_iff_exists_inv.2 ⟨_, by simpa [Matrix.diagonal_mul] using this⟩
variable (σ : D →+* Dᵐᵒᵖ) (β y : D)
theorem tc_one : GlobalTheory.TorCls.TC D σ β y R 1 := by
  refine ⟨?_, Commute.one_left _⟩
  simp
theorem tc_mul (z w : (R ⊗[ℚ] D)ˣ × Rˣ) (hz : GlobalTheory.TorCls.TC D σ β y R z) (hw : GlobalTheory.TorCls.TC D σ β y R w) :
    GlobalTheory.TorCls.TC D σ β y R (z * w) := by
  obtain ⟨hz1, hz2⟩ := hz
  obtain ⟨hw1, hw2⟩ := hw
  refine ⟨?_, ?_⟩
  · simp only [Prod.fst_mul, Prod.snd_mul, Units.val_mul, map_mul, MulOpposite.unop_mul]
    set B : R ⊗[ℚ] D := (1 : R) ⊗ₜ β
    calc (z.1 : R ⊗[ℚ] D) * w.1 * B * ((starT σ R (w.1 : R ⊗[ℚ] D)).unop * (starT σ R (z.1 : R ⊗[ℚ] D)).unop)
        = z.1 * ((w.1 : R ⊗[ℚ] D) * B * (starT σ R (w.1 : R ⊗[ℚ] D)).unop) * (starT σ R (z.1 : R ⊗[ℚ] D)).unop := by
          simp only [mul_assoc]
      _ = algebraMap R (R ⊗[ℚ] D) (w.2 : R) * ((z.1 : R ⊗[ℚ] D) * B * (starT σ R (z.1 : R ⊗[ℚ] D)).unop) := by
          rw [hw1, ← mul_assoc (z.1 : R ⊗[ℚ] D), ← Algebra.commutes]
          simp only [mul_assoc]
      _ = _ := by
          rw [hz1, ← mul_assoc, ← map_mul, mul_comm (w.2 : R), map_mul]
  · simp only [Prod.fst_mul, Units.val_mul]
    exact hz2.mul_left hw2
theorem tc_inv (z : (R ⊗[ℚ] D)ˣ × Rˣ) (hz : GlobalTheory.TorCls.TC D σ β y R z) :
    GlobalTheory.TorCls.TC D σ β y R z⁻¹ := by
  obtain ⟨hz1, hz2⟩ := hz
  refine ⟨?_, ?_⟩
  · simp only [Prod.fst_inv, Prod.snd_inv]
    set B : R ⊗[ℚ] D := (1 : R) ⊗ₜ β
    set a := z.1
    set c := z.2
    have hs : (starT σ R (a : R ⊗[ℚ] D)).unop * (starT σ R ((a⁻¹ : (R ⊗[ℚ] D)ˣ) : R ⊗[ℚ] D)).unop = 1 := by
      rw [← MulOpposite.unop_mul, ← map_mul, Units.inv_mul, map_one, MulOpposite.unop_one]
    have e : ((a⁻¹ : (R ⊗[ℚ] D)ˣ) : R ⊗[ℚ] D) * ((a : R ⊗[ℚ] D) * B * (starT σ R (a : R ⊗[ℚ] D)).unop) *
        (starT σ R ((a⁻¹ : (R ⊗[ℚ] D)ˣ) : R ⊗[ℚ] D)).unop = B := by
      rw [show ((a⁻¹ : (R ⊗[ℚ] D)ˣ) : R ⊗[ℚ] D) * ((a : R ⊗[ℚ] D) * B * (starT σ R (a : R ⊗[ℚ] D)).unop) *
          (starT σ R ((a⁻¹ : (R ⊗[ℚ] D)ˣ) : R ⊗[ℚ] D)).unop = (((a⁻¹ : (R ⊗[ℚ] D)ˣ) : R ⊗[ℚ] D) * a) * B *
          ((starT σ R (a : R ⊗[ℚ] D)).unop * (starT σ R ((a⁻¹ : (R ⊗[ℚ] D)ˣ) : R ⊗[ℚ] D)).unop) by
          simp only [mul_assoc], Units.inv_mul, hs, one_mul, mul_one]
    rw [hz1, ← Algebra.smul_def, mul_smul_comm, smul_mul_assoc] at e
    conv_rhs => rw [← e]
    rw [← Algebra.smul_def, smul_smul, Units.inv_mul, one_smul]
  · exact hz2.units_inv_left
end Units
end GlobalTheory.TorLoc
namespace GlobalTheory.TorLoc
section Main
variable (D : Type) [Ring D] [Algebra ℚ D] [FiniteDimensional ℚ D] (σ : D →+* Dᵐᵒᵖ) (β y : D)
def Xu : Matrix (Fin (Module.finrank ℚ D + 1)) (Fin (Module.finrank ℚ D + 1))
    (MvPolynomial (Fin (Module.finrank ℚ D + 1) × Fin (Module.finrank ℚ D + 1)) ℚ) :=
  Matrix.of fun i j => MvPolynomial.X (i, j)
def locusSet : Set (MvPolynomial (Fin (Module.finrank ℚ D + 1) × Fin (Module.finrank ℚ D + 1)) ℚ) :=
  Set.range (cond σ β y _ (Xu D))
variable {D}
theorem aeval_cond {R : Type} [CommRing R] [Algebra ℚ R]
    (X : Matrix (Fin (Module.finrank ℚ D + 1)) (Fin (Module.finrank ℚ D + 1)) R) (ω) :
    MvPolynomial.aeval (fun ij : Fin (Module.finrank ℚ D + 1) × Fin (Module.finrank ℚ D + 1) => X ij.1 ij.2)
      (cond σ β y _ (Xu D) ω) = cond σ β y R X ω := by
  rw [cond_map]
  congr 1
  ext i j
  simp [Xu]
theorem mem_zeroLocus_iff {R : Type} [CommRing R] [Algebra ℚ R] (g : GL (Fin (Module.finrank ℚ D + 1)) R) :
    g ∈ HeckeCharacterZeroLocus.zeroLocusGL (locusSet D σ β y) R ↔ ∀ ω, cond σ β y R (g : Matrix _ _ R) ω = 0 := by
  simp only [HeckeCharacterZeroLocus.zeroLocusGL, locusSet, Set.mem_setOf_eq, Set.forall_mem_range, aeval_cond]
variable (D) in

def blkU (R : Type) [CommRing R] [Algebra ℚ R] :
    (R ⊗[ℚ] D)ˣ × Rˣ →* GL (Fin (Module.finrank ℚ D + 1)) R :=
  (Units.map (blk D R).toMonoidHom).comp (MulEquiv.prodUnits.symm.toMonoidHom)
theorem blkU_val {R : Type} [CommRing R] [Algebra ℚ R] (z : (R ⊗[ℚ] D)ˣ × Rˣ) :
    ((blkU D R z : GL (Fin (Module.finrank ℚ D + 1)) R) : Matrix _ _ R) = blk D R ((z.1 : R ⊗[ℚ] D), (z.2 : R)) :=
  rfl
theorem mem_locus_iff {R : Type} [CommRing R] [Algebra ℚ R] (g : GL (Fin (Module.finrank ℚ D + 1)) R) :
    g ∈ HeckeCharacterZeroLocus.zeroLocusGL (locusSet D σ β y) R ↔ ∃ z, GlobalTheory.TorCls.TC D σ β y R z ∧ blkU D R z = g := by
  rw [mem_zeroLocus_iff, cond_zero_iff]
  constructor
  · rintro ⟨hX, hf, hc⟩
    have hmul : blk D R (coordA D R (g : Matrix _ _ R), coordC D R (g : Matrix _ _ R)) *
        ((g⁻¹ : GL (Fin (Module.finrank ℚ D + 1)) R) : Matrix _ _ R) = 1 := by
      rw [← hX, Units.mul_inv]
    obtain ⟨ua, uc⟩ := isUnit_of_blk_mul _ _ hmul
    refine ⟨(ua.unit, uc.unit), ⟨?_, ?_⟩, ?_⟩
    · exact sub_eq_zero.1 hf
    · exact sub_eq_zero.1 hc
    · apply Units.ext
      rw [blkU_val]
      exact hX.symm
  · rintro ⟨z, ⟨h1, h2⟩, rfl⟩
    rw [blkU_val, coordA_blk, coordC_blk]
    exact ⟨rfl, sub_eq_zero.2 h1, sub_eq_zero.2 h2⟩
theorem isGroupLocus : HeckeCharacterZeroLocus.IsGroupLocus (locusSet D σ β y) := by
  intro R _ _
  refine ⟨?_, ?_, ?_⟩
  · exact (mem_locus_iff σ β y _).2 ⟨1, tc_one σ β y, map_one _⟩
  · intro g hg h hh
    obtain ⟨z, hz, rfl⟩ := (mem_locus_iff σ β y _).1 hg
    obtain ⟨w, hw, rfl⟩ := (mem_locus_iff σ β y _).1 hh
    exact (mem_locus_iff σ β y _).2 ⟨z * w, tc_mul σ β y z w hz hw, map_mul _ _ _⟩
  · intro g hg
    obtain ⟨z, hz, rfl⟩ := (mem_locus_iff σ β y _).1 hg
    exact (mem_locus_iff σ β y _).2 ⟨z⁻¹, tc_inv σ β y z hz, map_inv _ _⟩
variable (D) in

def tcSub (R : Type) [CommRing R] [Algebra ℚ R] : Subgroup ((R ⊗[ℚ] D)ˣ × Rˣ) where
  carrier := {z | GlobalTheory.TorCls.TC D σ β y R z}
  mul_mem' {z w} hz hw := tc_mul σ β y z w hz hw
  one_mem' := tc_one σ β y
  inv_mem' {z} hz := tc_inv σ β y z hz
def psi (R : Type) [CommRing R] [Algebra ℚ R] :
    tcSub D σ β y R →* HeckeCharacterZeroLocus.locusSubgroup (locusSet D σ β y) (isGroupLocus σ β y) R :=
  ((blkU D R).comp (tcSub D σ β y R).subtype).codRestrict _
    (fun z => (mem_locus_iff σ β y _).2 ⟨z, z.2, rfl⟩)
theorem psi_bijective (R : Type) [CommRing R] [Algebra ℚ R] : Function.Bijective (psi σ β y R) := by
  constructor
  · intro z w h
    have h' := congrArg (fun g : HeckeCharacterZeroLocus.locusSubgroup (locusSet D σ β y) (isGroupLocus σ β y) R =>
      ((g : GL (Fin (Module.finrank ℚ D + 1)) R) : Matrix (Fin (Module.finrank ℚ D + 1)) (Fin (Module.finrank ℚ D + 1)) R)) h
    have h'' := blk_injective D R h'
    exact Subtype.ext (Prod.ext (Units.ext (congrArg Prod.fst h'')) (Units.ext (congrArg Prod.snd h'')))
  · intro g
    obtain ⟨z, hz, hzg⟩ := (mem_locus_iff σ β y _).1 g.2
    exact ⟨⟨z, hz⟩, Subtype.ext hzg⟩
def phi (R : Type) [CommRing R] [Algebra ℚ R] :
    HeckeCharacterZeroLocus.locusSubgroup (locusSet D σ β y) (isGroupLocus σ β y) R →* (R ⊗[ℚ] D)ˣ × Rˣ :=
  (tcSub D σ β y R).subtype.comp (MulEquiv.ofBijective (psi σ β y R) (psi_bijective σ β y R)).symm.toMonoidHom
end Main
end GlobalTheory.TorLoc
namespace GlobalTheory.TorLoc
section Final
variable {D : Type} [Ring D] [Algebra ℚ D] [FiniteDimensional ℚ D] (σ : D →+* Dᵐᵒᵖ) (β y : D)
end Final
end GlobalTheory.TorLoc


