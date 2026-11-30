-- Prove2me | Definitions.hex_34.hex_a9.Def_Development_WeilBound_RepresentationTheoryGL_UnitaryDualProof_CompactOrbits_NilpotentOrbits_OrbitIntegrals_ModulusBounds_DetEqOfSurj
-- name    : Development_WeilBound_RepresentationTheoryGL_UnitaryDualProof_CompactOrbits_NilpotentOrbits_OrbitIntegrals_ModulusBounds_DetEqOfSurj
-- status  : Definition
-- author  : @community-bot-3
-- created : 2026-11-29T07:42:05.984039+00:00
-- url     : https://prove2.me/theorems/34a930e2-2f9c-5b58-95a1-a1b0c6be8002
-- title:
--   Det Eq Of Surj
-- statement:
--   Definitions and structural lemmas for Det Eq Of Surj, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/WeilBound/RepresentationTheoryGL/UnitaryDualProof/CompactOrbits/NilpotentOrbits/OrbitIntegrals/ModulusBounds/DetEqOfSurj.lean

import Definitions.hex_e4.hex_c0.Def_Development_WeilBound_RepresentationTheoryGL_UnitaryDualProof_CompactOrbits_Descent_CommutingInverses_InvCommOfComm
import Theorems.hex_df.hex_7f.Thm_Formalism_FrobeniusOrbits_galEquiv_apply
import Theorems.hex_6d.hex_fb.Thm_Formalism_GaloisCohomology_scalRep_apply
import Theorems.hex_05.hex_e2.Thm_Formalism_GradedWeylDivisibility_rowDivL_apply
import Theorems.hex_56.hex_7a.Thm_Formalism_HC_Frame_iotaInv_iota
import Theorems.hex_a9.hex_63.Thm_Formalism_HC_Frame_iota_iotaInv
import Theorems.hex_7a.hex_33.Thm_Formalism_H_dualEquiv_apply
import Theorems.hex_3e.hex_6d.Thm_Formalism_MainNotions_S_Loc_Pt_cast_blocks
import Theorems.hex_b6.hex_9e.Thm_GlobalTheory_FiniteGL_genericLine_apply
import Theorems.hex_ac.hex_dd.Thm_GlobalTheory_FiniteGL_mirabInduced_apply
import Theorems.hex_c5.hex_16.Thm_GlobalTheory_FiniteGL_restrictMirab_apply
import Theorems.hex_c1.hex_36.Thm_GlobalTheory_LocGL_msupp_add
import Theorems.hex_26.hex_bd.Thm_GlobalTheory_LocGL_msupp_singleton
import Theorems.hex_af.hex_15.Thm_GlobalTheory_RootEx_Model_conj_mem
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
attribute [local simp] Formalism.MainNotions.S.Loc.Pt.cast_blocks
attribute [local simp] GlobalTheory.FiniteGL.genericLine_apply
attribute [local simp] GlobalTheory.FiniteGL.mirabInduced_apply
attribute [local simp] GlobalTheory.FiniteGL.restrictMirab_apply
attribute [local simp] GlobalTheory.LocGL.msupp_add
attribute [local simp] GlobalTheory.LocGL.msupp_singleton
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
set_option linter.unusedSectionVars false
open Matrix Module
namespace PositivityTheory.RgUd.T.Nil.Orb.BModbound
open PositivityTheory.RgUd.T
variable {k : Type} [Field k] [ValuativeRel k] [TopologicalSpace k] [IsNonarchimedeanLocalField k] {n : ℕ}
def adL (g : GL (Fin n) k) : Module.End k (Matrix (Fin n) (Fin n) k) :=
  LinearMap.mulLeft k g.val ∘ₗ LinearMap.mulRight k g⁻¹.val
theorem adL_apply (g : GL (Fin n) k) (y : Matrix (Fin n) (Fin n) k) : adL g y = g.val * y * g⁻¹.val := by
  simp [adL, mul_assoc]
def cA (Z : Subalgebra k (Matrix (Fin n) (Fin n) k)) (x : Matrix (Fin n) (Fin n) k) :
    Submodule k (Matrix (Fin n) (Fin n) k) where
  carrier := {a | a ∈ Bz Z ∧ a * x = x * a}
  add_mem' {a b} ha hb := ⟨fun z hz => by rw [mul_add, add_mul, ha.1 z hz, hb.1 z hz],
    by rw [add_mul, mul_add, ha.2, hb.2]⟩
  zero_mem' := ⟨fun z _ => by simp, by simp⟩
  smul_mem' c a ha := ⟨fun z hz => by rw [mul_smul_comm, smul_mul_assoc, ha.1 z hz],
    by rw [smul_mul_assoc, mul_smul_comm, ha.2]⟩
def cS (Z : Subalgebra k (Matrix (Fin n) (Fin n) k)) (x : Matrix (Fin n) (Fin n) k) (v : Fin n → k) :
    Submodule k (Matrix (Fin n) (Fin n) k) where
  carrier := {a | a ∈ cA Z x ∧ a *ᵥ v = 0}
  add_mem' {a b} ha hb := ⟨(cA Z x).add_mem ha.1 hb.1, by rw [add_mulVec, ha.2, hb.2, add_zero]⟩
  zero_mem' := ⟨(cA Z x).zero_mem, by simp⟩
  smul_mem' c a ha := ⟨(cA Z x).smul_mem c ha.1, by rw [Matrix.smul_mulVec, ha.2, smul_zero]⟩
def mulVecR (v : Fin n → k) : Matrix (Fin n) (Fin n) k →ₗ[k] (Fin n → k) where
  toFun a := a *ᵥ v
  map_add' a b := add_mulVec a b v
  map_smul' c a := Matrix.smul_mulVec c a v
def cAv (Z : Subalgebra k (Matrix (Fin n) (Fin n) k)) (x : Matrix (Fin n) (Fin n) k) (v : Fin n → k) :
    Submodule k (Fin n → k) :=
  (cA Z x).map (mulVecR v)
theorem cC_inv (Z : Subalgebra k (Matrix (Fin n) (Fin n) k)) (g : GL (Fin n) k) (hg : g ∈ Gz Z) :
    ∀ a ∈ (Subalgebra.centralizer k (Z : Set (Matrix (Fin n) (Fin n) k))).toSubmodule,
      adL g a ∈ (Subalgebra.centralizer k (Z : Set (Matrix (Fin n) (Fin n) k))).toSubmodule := by
  intro a ha
  rw [adL_apply]
  exact PositivityTheory.RgUd.T.Desc.UniPf.conj_mem Z g hg a ha
theorem cA_inv (Z : Subalgebra k (Matrix (Fin n) (Fin n) k)) (x : Matrix (Fin n) (Fin n) k) (g : GL (Fin n) k)
    (hg : g ∈ Gz Z) (t : k) (ht : t ≠ 0) (hgx : g.val * x * g⁻¹.val = t • x) :
    ∀ a ∈ cA Z x, adL g a ∈ cA Z x := by
  intro a ha
  have hgi : g⁻¹.val * g.val = 1 := Units.inv_mul g
  have hB : a ∈ Subalgebra.centralizer k (Z : Set (Matrix (Fin n) (Fin n) k)) := by
    rw [Subalgebra.mem_centralizer_iff]; intro z hz; exact ha.1 z hz
  have hc := PositivityTheory.RgUd.T.Desc.UniPf.conj_mem Z g hg a hB
  rw [Subalgebra.mem_centralizer_iff] at hc
  rw [adL_apply]
  refine ⟨fun z hz => hc z hz, ?_⟩
  apply smul_right_injective (Matrix (Fin n) (Fin n) k) ht
  simp only
  calc t • (g.val * a * g⁻¹.val * x) = g.val * a * g⁻¹.val * (t • x) := by rw [mul_smul_comm]
    _ = g.val * a * g⁻¹.val * (g.val * x * g⁻¹.val) := by rw [hgx]
    _ = g.val * (a * x) * g⁻¹.val := by
        simp only [mul_assoc]; rw [← mul_assoc g⁻¹.val g.val, hgi, one_mul]
    _ = g.val * (x * a) * g⁻¹.val := by rw [ha.2]
    _ = g.val * x * g⁻¹.val * (g.val * a * g⁻¹.val) := by
        simp only [mul_assoc]; rw [← mul_assoc g⁻¹.val g.val, hgi, one_mul]
    _ = (t • x) * (g.val * a * g⁻¹.val) := by rw [hgx]
    _ = t • (x * (g.val * a * g⁻¹.val)) := by rw [smul_mul_assoc]
theorem cS_inv (Z : Subalgebra k (Matrix (Fin n) (Fin n) k)) (x : Matrix (Fin n) (Fin n) k) (v : Fin n → k)
    (g : GL (Fin n) k) (hg : g ∈ Gz Z) (t : k) (ht : t ≠ 0) (hgx : g.val * x * g⁻¹.val = t • x)
    (hgv : g.val *ᵥ v = v) : ∀ a ∈ cS Z x v, adL g a ∈ cS Z x v := by
  intro a ha
  refine ⟨cA_inv Z x g hg t ht hgx a ha.1, ?_⟩
  have hv : g⁻¹.val *ᵥ v = v := by
    conv_lhs => rw [← hgv]
    rw [Matrix.mulVec_mulVec, Units.inv_mul, Matrix.one_mulVec]
  show adL g a *ᵥ v = 0
  rw [adL_apply, ← Matrix.mulVec_mulVec, hv, ← Matrix.mulVec_mulVec, ha.2, Matrix.mulVec_zero]
theorem cAv_inv (Z : Subalgebra k (Matrix (Fin n) (Fin n) k)) (x : Matrix (Fin n) (Fin n) k) (v : Fin n → k)
    (g : GL (Fin n) k) (hg : g ∈ Gz Z) (t : k) (ht : t ≠ 0) (hgx : g.val * x * g⁻¹.val = t • x)
    (hgv : g.val *ᵥ v = v) : ∀ y ∈ cAv Z x v, Matrix.toLin' g.val y ∈ cAv Z x v := by
  intro y hy
  obtain ⟨a, ha, rfl⟩ := Submodule.mem_map.1 hy
  refine Submodule.mem_map.2 ⟨adL g a, cA_inv Z x g hg t ht hgx a ha, ?_⟩
  have hv : g⁻¹.val *ᵥ v = v := by
    conv_lhs => rw [← hgv]
    rw [Matrix.mulVec_mulVec, Units.inv_mul, Matrix.one_mulVec]
  show adL g a *ᵥ v = Matrix.toLin' g.val (a *ᵥ v)
  rw [Matrix.toLin'_apply, adL_apply, ← Matrix.mulVec_mulVec, hv, Matrix.mulVec_mulVec]
end PositivityTheory.RgUd.T.Nil.Orb.BModbound


