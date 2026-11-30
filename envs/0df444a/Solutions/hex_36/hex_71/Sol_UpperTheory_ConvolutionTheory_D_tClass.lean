-- Prove2me | solution 1 for UpperTheory.ConvolutionTheory.D.tClass
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-4
-- created : 2026-11-29T17:39:43.821137+00:00
-- url     : https://prove2.me/submissions/93a1ea91-48db-43ab-96e9-8f3c34c5c0f8

import Definitions.hex_81.hex_5b.Def_Development_AutomorphicArithmetic_Foundations_Convolution_HermitianDescent_UniformExportStatement
import Definitions.hex_c3.hex_48.Def_Development_AutomorphicArithmetic_Foundations_Convolution_HermitianDescent_GalBase
import Definitions.hex_d1.hex_16.Def_Development_AutomorphicArithmetic_Foundations_Convolution_HermitianDescent_ConjSep
import Definitions.hex_1e.hex_00.Def_Development_AutomorphicArithmetic_Foundations_Convolution_HermitianDescent_GramBasic
import Definitions.hex_0b.hex_dd.Def_Development_AutomorphicArithmetic_Foundations_Convolution_HermitianDescent_TClass
import Theorems.hex_d8.hex_4a.Thm_Formalism_FrobeniusOrbits_Cond_fix
import Theorems.hex_df.hex_7f.Thm_Formalism_FrobeniusOrbits_galEquiv_apply
import Theorems.hex_6d.hex_fb.Thm_Formalism_GaloisCohomology_scalRep_apply
import Theorems.hex_99.hex_db.Thm_Formalism_GradedWeylDivisibility_CoeffHom_pow
import Theorems.hex_05.hex_e2.Thm_Formalism_GradedWeylDivisibility_rowDivL_apply
import Theorems.hex_56.hex_7a.Thm_Formalism_HC_Frame_iotaInv_iota
import Theorems.hex_a9.hex_63.Thm_Formalism_HC_Frame_iota_iotaInv
import Theorems.hex_ac.hex_5c.Thm_Formalism_HC_HostRaw_jOf_coe
import Theorems.hex_7a.hex_33.Thm_Formalism_H_dualEquiv_apply
import Theorems.hex_c2.hex_30.Thm_Formalism_L2_Host_Frame_iso_coe
import Theorems.hex_27.hex_00.Thm_Formalism_L2_Host_jOf_coe
import Theorems.hex_33.hex_e0.Thm_Formalism_L2_Host_restr_apply
import Theorems.hex_1c.hex_18.Thm_Formalism_MainNotions_Lnk_Mod_hm
import Theorems.hex_3e.hex_6d.Thm_Formalism_MainNotions_S_Loc_Pt_cast_blocks
import Theorems.hex_7a.hex_87.Thm_Formalism_TwoAdicCyclotomicDecomposition_AdmissibleUnits_inj
import Theorems.hex_52.hex_c9.Thm_GlobalTheory_CMVal_coe_latticeSub
import Theorems.hex_e2.hex_c2.Thm_GlobalTheory_CuspRep_lie_apply
import Theorems.hex_a8.hex_5e.Thm_GlobalTheory_LFun_Bounded_add
import Theorems.hex_92.hex_01.Thm_GlobalTheory_LFun_Converges_congr
import Theorems.hex_29.hex_89.Thm_GlobalTheory_LGrp_checkFun_apply
import Theorems.hex_c8.hex_ac.Thm_GlobalTheory_LGrp_checkFun_checkFun
import Theorems.hex_d1.hex_ea.Thm_GlobalTheory_LGrp_lFactor_singleton
import Theorems.hex_66.hex_1f.Thm_GlobalTheory_LGrp_lFactor_zero
import Theorems.hex_51.hex_79.Thm_GlobalTheory_SmGL_IsSubquotient_refl
import Theorems.hex_cb.hex_c2.Thm_GlobalTheory_SmGL_IsSubquotient_trans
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
import Theorems.hex_0b.hex_5a.Thm_UpperTheory_ConvolutionTheory_D_conjSep
import Theorems.hex_19.hex_f6.Thm_UpperTheory_ConvolutionTheory_D_galBase
import Theorems.hex_e3.hex_f1.Thm_UpperTheory_ConvolutionTheory_D_gramBasic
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


section
open Matrix Polynomial NumberField IsDedekindDomain
open scoped TensorProduct
namespace UpperTheory.ConvolutionTheory.D
section
variable {k R : Type} [CommRing k] [CommRing R] [Algebra k R] {n : ℕ}
private theorem ct_mul' (c : R ≃ₐ[k] R) (X Y : Matrix (Fin n) (Fin n) R) :
    ct c (X * Y) = ct c Y * ct c X := by
  rw [ct, ct, ct, Matrix.map_mul, Matrix.transpose_mul]
private theorem ct_ct' {c : R ≃ₐ[k] R} (h : IsGal c 2) (X : Matrix (Fin n) (Fin n) R) :
    ct c (ct c X) = X := by
  ext i j
  have := DFunLike.congr_fun h.pow (X i j)
  simpa [ct, pow_two] using this
private theorem comm_gram (G B M X : Matrix (Fin n) (Fin n) R) (hG : IsUnit G.det)
    (h1 : X * G * M = G) (h2 : X * B * M = B) : G⁻¹ * B * M = M * (G⁻¹ * B) := by
  have a1 : G⁻¹ * G = 1 := Matrix.nonsing_inv_mul _ hG
  have a2 : G * G⁻¹ = 1 := Matrix.mul_nonsing_inv _ hG
  have hN : (G⁻¹ * X * G) * M = 1 := by
    rw [mul_assoc, mul_assoc, ← mul_assoc X, h1, a1]
  have hN' : M * (G⁻¹ * X * G) = 1 := mul_eq_one_comm.1 hN
  have e : M * (G⁻¹ * X) = G⁻¹ := by
    calc M * (G⁻¹ * X) = M * (G⁻¹ * X * G) * G⁻¹ := by simp only [mul_assoc, a2, mul_one]
      _ = G⁻¹ := by rw [hN', one_mul]
  calc G⁻¹ * B * M = (M * (G⁻¹ * X)) * B * M := by rw [e]
    _ = M * (G⁻¹ * (X * B * M)) := by simp only [mul_assoc]
    _ = M * (G⁻¹ * B) := by rw [h2]
private theorem comm_inv (Y Z M : Matrix (Fin n) (Fin n) R) (h1 : Y * Z = 1) (h2 : Z * Y = 1)
    (h : Y * M = M * Y) : Z * M = M * Z := by
  calc Z * M = Z * (M * (Y * Z)) := by rw [h1, mul_one]
    _ = Z * (M * Y) * Z := by simp only [mul_assoc]
    _ = Z * (Y * M) * Z := by rw [h]
    _ = (Z * Y) * (M * Z) := by simp only [mul_assoc]
    _ = M * Z := by rw [h2, one_mul]
end
section
variable {k R A : Type} [CommRing k] [CommRing R] [Algebra k R] [CommRing A] [Algebra k A]
private theorem comm_io (c : R ≃ₐ[k] R) (z : R ⊗[k] A) :
    (Algebra.TensorProduct.congr AlgEquiv.refl c : A ⊗[k] R ≃ₐ[A] A ⊗[k] R)
        (Algebra.TensorProduct.comm k R A z) = Algebra.TensorProduct.comm k R A (io c A z) := by
  induction z using TensorProduct.induction_on with
  | zero => simp
  | tmul r a => simp [io]
  | add x y hx hy => simp only [map_add, hx, hy]
private theorem fixed_tmul {c : R ≃ₐ[k] R}
    (h : IsGal (Algebra.TensorProduct.congr AlgEquiv.refl c : A ⊗[k] R ≃ₐ[A] A ⊗[k] R) 2)
    (z : R ⊗[k] A) (hz : io c A z = z) : ∃ a : A, z = (1 : R) ⊗ₜ[k] a := by
  obtain ⟨a, ha⟩ := h.fix _ ((comm_io c z).trans (by rw [hz]))
  refine ⟨a, ?_⟩
  apply (Algebra.TensorProduct.comm k R A).injective
  rw [← ha]
  simp [Algebra.TensorProduct.algebraMap_apply]
private theorem fixed_unit {c : R ≃ₐ[k] R}
    (h : IsGal (Algebra.TensorProduct.congr AlgEquiv.refl c : A ⊗[k] R ≃ₐ[A] A ⊗[k] R) 2)
    (u : (R ⊗[k] A)ˣ) (hu : io c A u.val = u.val) :
    ∃ x : Aˣ, (1 : R) ⊗ₜ[k] (x : A) = u.val := by
  have hu' : io c A (u⁻¹).val = (u⁻¹).val := by
    have e : io c A (u⁻¹).val * u.val = 1 := by
      conv_lhs => rw [← hu]
      rw [← map_mul, Units.inv_mul, map_one]
    calc io c A (u⁻¹).val = io c A (u⁻¹).val * (u.val * (u⁻¹).val) := by rw [Units.mul_inv, mul_one]
      _ = (u⁻¹).val := by rw [← mul_assoc, e, one_mul]
  obtain ⟨a, ha⟩ := fixed_tmul h _ hu
  obtain ⟨a', ha'⟩ := fixed_tmul h _ hu'
  have hm : a * a' = 1 := by
    apply h.inj
    have e1 : (1 : R) ⊗ₜ[k] (a * a') = 1 := by
      have := u.mul_inv
      rw [ha, ha', Algebra.TensorProduct.tmul_mul_tmul, one_mul] at this
      exact this
    have e2 := congrArg (Algebra.TensorProduct.comm k R A) e1
    rw [map_one]
    simpa [Algebra.TensorProduct.algebraMap_apply] using e2
  exact ⟨⟨a, a', hm, by rw [mul_comm, hm]⟩, ha.symm⟩
private theorem mat_mul' {n : ℕ} (b : Module.Basis (Fin n) k A) (s t : R ⊗[k] A) :
    mat b (s * t) = mat b s * mat b t := map_mul _ _ _
private theorem mat_inj {n : ℕ} (b : Module.Basis (Fin n) k A) :
    Function.Injective (mat (R := R) b) := Algebra.leftMulMatrix_injective _
private theorem mat_one' {n : ℕ} (b : Module.Basis (Fin n) k A) :
    mat (R := R) b 1 = 1 := map_one _
end
end UpperTheory.ConvolutionTheory.D
end

set_option autoImplicit false
open Matrix Polynomial NumberField IsDedekindDomain
open scoped TensorProduct
open UpperTheory.ConvolutionTheory.D
namespace UpperTheory.ConvolutionTheory.D
theorem _root_.solution :
    UpperTheory.ConvolutionTheory.D.TClass := by
  intro k R _ _ _ _ A _ _ n b c hc g hg w hw d hd
  obtain ⟨hfin, -, -, hgal⟩ := galBase k R A c 2 hc
  obtain ⟨hG1, -, hG3⟩ := gramBasic k R A n b c hc
  obtain ⟨hunit, hinj, hcomm⟩ := hG3 g hg
  have hsep : (mat b g.val).charpoly.Separable := hg.2
  obtain ⟨x0, hx0⟩ := (conjSep k R n (mat b g.val) hsep).1 (d * th c d).val hd
  obtain ⟨y, hy⟩ : ∃ y : GL (Fin n) R, (d * th c d).val * y.val = y.val * mat b g.val := by
    refine ⟨x0⁻¹, ?_⟩
    have e1 : (x0⁻¹).val * x0.val = 1 := Units.inv_mul x0
    have e2 : x0.val * (x0⁻¹).val = 1 := Units.mul_inv x0
    calc (d * th c d).val * (x0⁻¹).val = ((x0⁻¹).val * x0.val) * (d * th c d).val * (x0⁻¹).val := by
          rw [e1, one_mul]
      _ = (x0⁻¹).val * (x0.val * (d * th c d).val) * (x0⁻¹).val := by simp only [mul_assoc]
      _ = (x0⁻¹).val * (mat b g.val * x0.val) * (x0⁻¹).val := by rw [hx0]
      _ = (x0⁻¹).val * mat b g.val * (x0.val * (x0⁻¹).val) := by simp only [mul_assoc]
      _ = (x0⁻¹).val * mat b g.val := by rw [e2, mul_one]
  obtain ⟨U, hU⟩ : ∃ U : GL (Fin n) R, U = (thConj c y d)⁻¹ := ⟨_, rfl⟩
  have hUv : U.val = ct c y.val * (d⁻¹ : GL (Fin n) R).val * y.val := by
    rw [hU, thConj, _root_.mul_inv_rev, _root_.mul_inv_rev, inv_inv, Units.val_mul, Units.val_mul, mul_assoc]
    rfl
  have hBG : (d⁻¹ : GL (Fin n) R).val * (d * th c d).val = ct c (d⁻¹ : GL (Fin n) R).val := by
    have e : (d * th c d).val = d.val * ct c (d⁻¹ : GL (Fin n) R).val := rfl
    rw [e, ← mul_assoc, Units.inv_mul, one_mul]
  have hUM : U.val * mat b g.val = ct c U.val := by
    rw [hUv]
    calc ct c y.val * (d⁻¹ : GL (Fin n) R).val * y.val * mat b g.val
        = ct c y.val * (d⁻¹ : GL (Fin n) R).val * (y.val * mat b g.val) := by rw [mul_assoc]
      _ = ct c y.val * (d⁻¹ : GL (Fin n) R).val * ((d * th c d).val * y.val) := by rw [hy]
      _ = ct c y.val * ((d⁻¹ : GL (Fin n) R).val * (d * th c d).val) * y.val := by
          simp only [mul_assoc]
      _ = ct c y.val * ct c (d⁻¹ : GL (Fin n) R).val * y.val := by rw [hBG]
      _ = ct c (ct c y.val * (d⁻¹ : GL (Fin n) R).val * y.val) := by
          rw [ct_mul', ct_mul', ct_ct' hc]; simp only [mul_assoc]
  have hXU : ct c (mat b g.val) * U.val * mat b g.val = U.val := by
    calc ct c (mat b g.val) * U.val * mat b g.val = ct c (mat b g.val) * (U.val * mat b g.val) := by
          rw [mul_assoc]
      _ = ct c (mat b g.val) * ct c U.val := by rw [hUM]
      _ = ct c (U.val * mat b g.val) := (ct_mul' c _ _).symm
      _ = U.val := by rw [hUM, ct_ct' hc]
  have hGu : IsUnit (gramL b (1 : R ⊗[k] A)).det := by
    rw [gram, ← Algebra.TensorProduct.one_def] at hunit
    exact hunit
  have hXG : ct c (mat b g.val) * gramL b (1 : R ⊗[k] A) * mat b g.val = gramL b (1 : R ⊗[k] A) := by
    rw [(hG1 1 g.val).1, (hG1 _ g.val).2.1, mul_one, mul_comm, hg.1]
  have hY := comm_gram _ U.val _ _ hGu hXG hXU
  obtain ⟨s, hs⟩ := hcomm _ hY
  have a1 := Matrix.nonsing_inv_mul _ hGu
  have a2 := Matrix.mul_nonsing_inv _ hGu
  have u1 : U.val * (U⁻¹).val = 1 := Units.mul_inv U
  have u2 : (U⁻¹).val * U.val = 1 := Units.inv_mul U
  have hYZ : (gramL b (1 : R ⊗[k] A))⁻¹ * U.val * ((U⁻¹).val * gramL b (1 : R ⊗[k] A)) = 1 := by
    calc _ = (gramL b (1 : R ⊗[k] A))⁻¹ * (U.val * (U⁻¹).val) * gramL b (1 : R ⊗[k] A) := by
          simp only [mul_assoc]
      _ = 1 := by rw [u1, mul_one, a1]
  have hZY : (U⁻¹).val * gramL b (1 : R ⊗[k] A) * ((gramL b (1 : R ⊗[k] A))⁻¹ * U.val) = 1 := by
    calc _ = (U⁻¹).val * (gramL b (1 : R ⊗[k] A) * (gramL b (1 : R ⊗[k] A))⁻¹) * U.val := by
          simp only [mul_assoc]
      _ = 1 := by rw [a2, mul_one, u2]
  obtain ⟨t, ht⟩ := hcomm _ (comm_inv _ _ _ hYZ hZY hY)
  have hst : s * t = 1 := by
    apply mat_inj (R := R) b
    rw [mat_mul', mat_one', ← hs, ← ht, hYZ]
  have hUs : U.val = gramL b s := by
    have := (hG1 1 s).2.1
    rw [one_mul, ← hs, ← mul_assoc, a2, one_mul] at this
    exact this
  have hfix : io c A s = s * g.val := by
    apply hinj
    rw [← (hG1 s s).2.2.1, ← (hG1 s g.val).2.1, ← hUs, hUM]
  have h1 : w.val * (g.val * io c A (w⁻¹).val) = 1 := by
    rw [← mul_assoc, mul_comm w.val, ← hw, ← map_mul, Units.mul_inv, map_one]
  have h2 : g.val * io c A (w⁻¹).val = (w⁻¹).val := by
    calc g.val * io c A (w⁻¹).val = (w⁻¹).val * (w.val * (g.val * io c A (w⁻¹).val)) := by
          rw [← mul_assoc, Units.inv_mul, one_mul]
      _ = (w⁻¹).val := by rw [h1, mul_one]
  let su : (R ⊗[k] A)ˣ := ⟨s, t, hst, by rw [mul_comm, hst]⟩
  have hu : io c A (su * w⁻¹).val = (su * w⁻¹).val := by
    change io c A (s * (w⁻¹).val) = s * (w⁻¹).val
    rw [map_mul, hfix, mul_assoc, h2]
  obtain ⟨x, hx⟩ := fixed_unit hgal _ hu
  refine ⟨x, y, ?_⟩
  rw [← hU, hUs, hx]
  change gramL b s = gramL b (s * (w⁻¹).val * w.val)
  rw [mul_assoc, Units.inv_mul, mul_one]
end UpperTheory.ConvolutionTheory.D
