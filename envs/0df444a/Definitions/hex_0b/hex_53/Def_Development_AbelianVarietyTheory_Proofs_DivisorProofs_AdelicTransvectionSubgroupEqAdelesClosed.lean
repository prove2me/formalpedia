-- Prove2me | Definitions.hex_0b.hex_53.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_AdelicTransvectionSubgroupEqAdelesClosed
-- name    : Development_AbelianVarietyTheory_Proofs_DivisorProofs_AdelicTransvectionSubgroupEqAdelesClosed
-- status  : Definition
-- author  : @community-bot-4
-- created : 2026-12-03T13:36:02.763342+00:00
-- url     : https://prove2.me/theorems/0b536e0b-18c7-505a-a643-0ab7fe8e31f1
-- title:
--   Adelic Transvection Subgroup Eq Adeles Closed
-- statement:
--   Definitions and structural lemmas for Adelic Transvection Subgroup Eq Adeles Closed, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/AdelicTransvectionSubgroupEqAdelesClosed.lean

import Mathlib
import Definitions.hex_12.hex_d1.Def_Development_AbelianVarietyTheory_Definitions_Divisors_IsSmoothVector
import Definitions.hex_98.hex_75.Def_Development_AbelianVarietyTheory_Proofs_HeightProofs_ExistsIsArchimedeanAdeleChartOfRealChart
import Definitions.hex_d3.hex_05.Def_Development_AbelianVarietyTheory_Proofs_HeightProofs_ExistsRealPointUnitaryWithComponents
import Definitions.hex_2a.hex_9f.Def_Development_AbelianVarietyTheory_Proofs_AdelicLatticeProofs_ExistsInverseChart
import Definitions.hex_f1.hex_3b.Def_Development_AbelianVarietyTheory_Proofs_UnitaryExistence_LcscAdelicUnitaryGroup
import Theorems.hex_b0.hex_da.Thm_Formalism_FrobeniusOrbits_Principal_sum_comm
import Theorems.hex_df.hex_7f.Thm_Formalism_FrobeniusOrbits_galEquiv_apply
import Theorems.hex_6d.hex_fb.Thm_Formalism_GaloisCohomology_scalRep_apply
import Theorems.hex_05.hex_e2.Thm_Formalism_GradedWeylDivisibility_rowDivL_apply
import Theorems.hex_56.hex_7a.Thm_Formalism_HC_Frame_iotaInv_iota
import Theorems.hex_a9.hex_63.Thm_Formalism_HC_Frame_iota_iotaInv
import Theorems.hex_ac.hex_5c.Thm_Formalism_HC_HostRaw_jOf_coe
import Theorems.hex_7a.hex_33.Thm_Formalism_H_dualEquiv_apply
import Theorems.hex_2a.hex_a7.Thm_Formalism_IndefR_FWT_KapIs_eq
import Theorems.hex_c2.hex_30.Thm_Formalism_L2_Host_Frame_iso_coe
import Theorems.hex_55.hex_e3.Thm_Formalism_L2_Host_Frame_sqrtMinusD
import Theorems.hex_a1.hex_e4.Thm_Formalism_L2_Host_algC_coe
import Theorems.hex_27.hex_00.Thm_Formalism_L2_Host_jOf_coe
import Theorems.hex_33.hex_e0.Thm_Formalism_L2_Host_restr_apply
import Theorems.hex_a0.hex_73.Thm_Formalism_L2_Pj_FJ_FnVia_smul_apply
import Theorems.hex_3e.hex_6d.Thm_Formalism_MainNotions_S_Loc_Pt_cast_blocks
import Theorems.hex_11.hex_ac.Thm_Formalism_UG_P_cT_map
import Theorems.hex_2e.hex_ba.Thm_GlobalTheory_FockCompare_RealChart_star_sqrtMinusD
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
import Theorems.hex_1f.hex_89.Thm_P2M_Formalism_L2_DIV_map_one__d0eedca16a10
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
attribute [local simp] Formalism.L2.Host.algC_coe
attribute [local simp] Formalism.L2.Host.jOf_coe
attribute [local simp] Formalism.L2.Host.restr_apply
attribute [local simp] Formalism.MainNotions.S.Loc.Pt.cast_blocks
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


set_option autoImplicit false
noncomputable section
open NumberField IsDedekindDomain MeasureTheory Matrix Formalism.BasicNotions Formalism.MainNotions Formalism.BasicNotions.TH Formalism.MainNotions.GlobalTheoryTheory.GenusMassVolumes Formalism.MainNotions.StandardLattice Formalism.MainNotions.S Formalism.L2.Theta Formalism.L2.DIV Formalism.IndefR.Links Formalism.IndefR.Mult Formalism.IndefR.Lev Formalism.IndefR.Datum Formalism.L2.Pj Formalism.IndefR.FWT Formalism.IndefR GlobalTheory.HolDict
open scoped TensorProduct InnerProductSpace ContDiff
attribute [local instance] Formalism.BasicNotions.Host.cmStar
namespace GlobalTheory.HolDict.TransvGroup
section Ring
variable {A : Type} [CommRing A] {n : ℕ}
theorem one_add_mul {N : Matrix (Fin n) (Fin n) A} (hN : N * N = 0) (a b : A) :
    (1 + a • N) * (1 + b • N) = 1 + (a + b) • N := by
  rw [Matrix.add_mul, Matrix.one_mul, Matrix.mul_add, Matrix.mul_one, Matrix.smul_mul, Matrix.mul_smul, hN,
    smul_zero, smul_zero, add_zero, add_smul, add_assoc, add_comm (b • N)]
theorem cT_one_add (c : A →+* A) {N J : Matrix (Fin n) (Fin n) A} (hN : N * N = 0)
    (hJ : Formalism.UG.cT c N * J = J * N) (a : A) :
    Formalism.UG.cT c (1 + a • N) * J * (1 + a • N) = J + (c a + a) • (J * N) := by
  have e : Formalism.UG.cT c (1 + a • N) = 1 + c a • Formalism.UG.cT c N := by
    ext i j
    simp only [Formalism.UG.cT, transpose_apply, map_apply, Matrix.add_apply, Matrix.smul_apply, smul_eq_mul, map_add,
      map_mul, Matrix.one_apply, eq_comm (a := i)]
    split_ifs <;> simp
  rw [e, Matrix.add_mul, Matrix.one_mul, Matrix.smul_mul, hJ, ← Matrix.mul_smul]
  conv_lhs => rw [← Matrix.mul_one J, Matrix.mul_assoc J 1, Matrix.one_mul, ← Matrix.mul_add, Matrix.mul_assoc,
    one_add_mul hN]
  rw [Matrix.mul_add, Matrix.mul_one, Matrix.mul_smul]
theorem nil_sq (x y : Fin n → A) (J : Matrix (Fin n) (Fin n) A) (h : y ⬝ᵥ J *ᵥ x = 0) :
    vecMulVec x (y ᵥ* J) * vecMulVec x (y ᵥ* J) = 0 := by
  rw [Matrix.vecMulVec_mul_vecMulVec, ← Matrix.dotProduct_mulVec, h, zero_smul, Matrix.vecMulVec_zero]
theorem nil_adj (c : A →+* A) (hc : ∀ a, c (c a) = a) (x : Fin n → A) (J : Matrix (Fin n) (Fin n) A)
    (hJ : ∀ i j, c (J i j) = J j i) :
    Formalism.UG.cT c (vecMulVec x ((fun i => c (x i)) ᵥ* J)) * J = J * vecMulVec x ((fun i => c (x i)) ᵥ* J) := by
  ext i j
  simp only [Formalism.UG.cT, transpose_apply, map_apply, Matrix.mul_apply, vecMulVec_apply, vecMul, dotProduct, map_mul,
    map_sum, hc, hJ, Finset.mul_sum, Finset.sum_mul]
  rw [Finset.sum_comm]
  exact Finset.sum_congr rfl fun _ _ => Finset.sum_congr rfl fun _ _ => by ring
end Ring
section Tensor
variable {F E : Type} [Field F] [Field E] [Algebra F E] (R : Type) [CommRing R] [Algebra F R] (σ : E →ₐ[F] E) {n : ℕ}
theorem cT_map {m p : ℕ} (M : Matrix (Fin m) (Fin p) E) :
    Formalism.UG.cT (sigR R σ) (M.map (inclR (F := F) R)) = (Formalism.UG.cT (σ : E →+* E) M).map (inclR (F := F) R) := by
  funext i j
  simp [Formalism.UG.cT, Formalism.MainNotions.GlobalTheoryTheory.GenusMassVolumes.sigR, inclR]
theorem sigR_tmul (s : R) (x : E) : sigR R σ (s ⊗ₜ[F] x) = s ⊗ₜ[F] σ x := rfl
variable {J N : Matrix (Fin n) (Fin n) E}
def tv (hN : N * N = 0) (hJ : Formalism.UG.cT (σ : E →+* E) N * J = J * N) (a : R ⊗[F] E) (ha : sigR R σ a + a = 0) :
    HA R σ J :=
  have h1 : N.map (inclR (F := F) R) * N.map (inclR (F := F) R) = 0 := by
    rw [← Matrix.map_mul, hN, Matrix.map_zero _ (map_zero _)]
  ⟨⟨1 + a • N.map (inclR (F := F) R), 1 + (-a) • N.map (inclR (F := F) R),
    by rw [one_add_mul h1, add_neg_cancel, zero_smul, add_zero],
    by rw [one_add_mul h1, neg_add_cancel, zero_smul, add_zero]⟩, by
      show Formalism.UG.cT (sigR R σ) (1 + a • N.map (inclR (F := F) R)) * J.map (inclR (F := F) R) *
        (1 + a • N.map (inclR (F := F) R)) = J.map (inclR (F := F) R)
      rw [cT_one_add _ h1 (by rw [cT_map, ← Matrix.map_mul, ← Matrix.map_mul, hJ]), ha, zero_smul, add_zero]⟩
def coord (c : E →ₗ[F] F) : R ⊗[F] E →ₗ[R] R :=
  (TensorProduct.AlgebraTensorModule.rid F R R).toLinearMap ∘ₗ c.baseChange R
end Tensor
section Group
variable {F E : Type} [Field F] [Field E] [Algebra F E] (R : Type) [CommRing R] [Algebra F R] (σ : E →ₐ[F] E) {n : ℕ}
  {J N : Matrix (Fin n) (Fin n) E} {δ : E}
theorem skew_tmul (hδ : σ δ = -δ) (s : R) : sigR R σ (s ⊗ₜ[F] δ) + s ⊗ₜ[F] δ = 0 := by
  rw [sigR_tmul, hδ, TensorProduct.tmul_neg, neg_add_cancel]
def tvHom (hN : N * N = 0) (hJ : Formalism.UG.cT (σ : E →+* E) N * J = J * N) (hδ : σ δ = -δ) :
    Multiplicative R →* HR R σ J where
  toFun s := tv R σ hN hJ (s.toAdd ⊗ₜ[F] δ) (skew_tmul R σ hδ _)
  map_one' := Subtype.ext (Units.ext (by
    show 1 + ((0 : R) ⊗ₜ[F] δ) • N.map (inclR (F := F) R) = 1
    rw [TensorProduct.zero_tmul, zero_smul, add_zero]))
  map_mul' s t := Subtype.ext (Units.ext (by
    show 1 + ((s.toAdd + t.toAdd) ⊗ₜ[F] δ) • N.map (inclR (F := F) R) =
      (1 + (s.toAdd ⊗ₜ[F] δ) • N.map (inclR (F := F) R)) * (1 + (t.toAdd ⊗ₜ[F] δ) • N.map (inclR (F := F) R))
    rw [one_add_mul (by rw [← Matrix.map_mul, hN, Matrix.map_zero _ (map_zero _)]), TensorProduct.add_tmul]))
def par (c : E →ₗ[F] F) (x : E) (i j : Fin n) (g : HR R σ J) : Multiplicative R :=
  Multiplicative.ofAdd (coord R c ((g.1.1 - 1 : Matrix (Fin n) (Fin n) (R ⊗[F] E)) i j * inclR (F := F) R x))
variable [TopologicalSpace R] [IsTopologicalRing R] [Module.Finite F E]
end Group
section Main
open GlobalTheory.FockCompare
variable {D : D7}
abbrev nilM (V : HSp D) (ξ : Fin V.rank → D.host.E) : Matrix (Fin V.rank) (Fin V.rank) D.host.E :=
  vecMulVec ξ ((fun i => (D.sp.cm.sig : D.host.E →+* D.host.E) (ξ i)) ᵥ* V.gram)
theorem nilM_sq {V : HSp D} {ξ : Fin V.rank → D.host.E} (h : IsoVec V ξ) : nilM V ξ * nilM V ξ = 0 :=
  nil_sq _ _ _ h.2
theorem nilM_adj (V : HSp D) (ξ : Fin V.rank → D.host.E) :
    Formalism.UG.cT (D.sp.cm.sig : D.host.E →+* D.host.E) (nilM V ξ) * V.gram = V.gram * nilM V ξ :=
  nil_adj _ (fun a => star_star a) ξ V.gram fun i j => V.herm.eq (V.frame i) (V.frame j)
theorem sig_sqrt (D : D7) : D.sp.cm.sig D.host.sqrtMinusD = -D.host.sqrtMinusD := RealChart.star_sqrtMinusD D
end Main
end GlobalTheory.HolDict.TransvGroup
end


