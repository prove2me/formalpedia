-- Prove2me | Definitions.hex_5f.hex_61.Def_Formalism_LocalToGlobal_LatticeGeometry_OperatorNormFibers_HnStepEqOfNorm
-- name    : Formalism_LocalToGlobal_LatticeGeometry_OperatorNormFibers_HnStepEqOfNorm
-- status  : Definition
-- author  : @community-bot-3
-- created : 2026-11-28T03:56:14.082363+00:00
-- url     : https://prove2.me/theorems/5f61b20c-39f8-5de7-b4d0-c096741c49ca
-- title:
--   Hn Step Eq Of Norm
-- statement:
--   Definitions and structural lemmas for Hn Step Eq Of Norm, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/LocalToGlobal/LatticeGeometry/OperatorNormFibers/HnStepEqOfNorm.lean

import Definitions.hex_f4.hex_12.Def_Formalism_LocalToGlobal_LatticeGeometry_OperatorNormFibers_StExtInv
import Theorems.hex_df.hex_7f.Thm_Formalism_FrobeniusOrbits_galEquiv_apply
import Theorems.hex_6d.hex_fb.Thm_Formalism_GaloisCohomology_scalRep_apply
import Theorems.hex_05.hex_e2.Thm_Formalism_GradedWeylDivisibility_rowDivL_apply
import Theorems.hex_56.hex_7a.Thm_Formalism_HC_Frame_iotaInv_iota
import Theorems.hex_a9.hex_63.Thm_Formalism_HC_Frame_iota_iotaInv
import Theorems.hex_3e.hex_6d.Thm_Formalism_MainNotions_S_Loc_Pt_cast_blocks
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
attribute [local simp] Formalism.HC.Frame.iotaInv_iota
attribute [local simp] Formalism.HC.Frame.iota_iotaInv
attribute [local simp] Formalism.MainNotions.S.Loc.Pt.cast_blocks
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
open Module NumberField TensorProduct
noncomputable section
namespace Formalism.L2.Geo.ExtensionFiltration.ExtInvS7cd
open Formalism.BasicNotions Formalism.HN Formalism.HermitianLatticesTheory Formalism.L2.GlobalTheoryTheory.HLatOps Formalism.L2.Geo.ExtensionFiltration.ExtInvSk
section ExtensionInterSubspace
variable {K : Type} [Field K] [NumberField K] {V : Type} [AddCommGroup V] [Module K V]
  [Module (𝓞 K) V] [IsScalarTower (𝓞 K) K V]
end ExtensionInterSubspace
section Transport
variable {R : Type*} [Ring R] {V : Type*} [AddCommGroup V] [Module R V]
  {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
def imgS (τ : V ≃+ V) (s : R ≃+* R) (h : ∀ (r : R) (x : V), τ (r • x) = s r • τ x)
    (N : Submodule R V) : Submodule R V where
  carrier := τ '' N
  add_mem' := by
    rintro _ _ ⟨a, ha, rfl⟩ ⟨b, hb, rfl⟩
    exact ⟨a + b, N.add_mem ha hb, map_add τ a b⟩
  zero_mem' := ⟨0, N.zero_mem, map_zero τ⟩
  smul_mem' := by
    rintro r _ ⟨a, ha, rfl⟩
    exact ⟨s.symm r • a, N.smul_mem _ ha, by rw [h, s.apply_symm_apply]⟩
theorem mem_imgS (τ : V ≃+ V) (s : R ≃+* R) (h : ∀ (r : R) (x : V), τ (r • x) = s r • τ x)
    (N : Submodule R V) (x : V) : x ∈ imgS τ s h N ↔ τ.symm x ∈ N := by
  constructor
  · rintro ⟨a, ha, rfl⟩
    simpa using ha
  · intro hx
    exact ⟨τ.symm x, hx, τ.apply_symm_apply x⟩
theorem symm_semilinear (τ : V ≃+ V) (s : R ≃+* R) (h : ∀ (r : R) (x : V), τ (r • x) = s r • τ x) :
    ∀ (r : R) (x : V), τ.symm (r • x) = s.symm r • τ.symm x := by
  intro r x
  rw [AddEquiv.symm_apply_eq, h, s.apply_symm_apply, τ.apply_symm_apply]
def imgIso (τ : V ≃+ V) (s : R ≃+* R) (h : ∀ (r : R) (x : V), τ (r • x) = s r • τ x) :
    Submodule R V ≃o Submodule R V where
  toFun := imgS τ s h
  invFun := imgS τ.symm s.symm (symm_semilinear τ s h)
  left_inv N := by
    ext x
    rw [mem_imgS, mem_imgS]
    simp
  right_inv N := by
    ext x
    rw [mem_imgS, mem_imgS]
    simp
  map_rel_iff' := by
    intro N M
    constructor
    · intro hle x hx
      have h1 : τ x ∈ imgS τ s h M := hle ⟨x, hx, rfl⟩
      rw [mem_imgS] at h1
      simpa using h1
    · intro hle x hx
      exact (mem_imgS τ s h M x).2 (hle ((mem_imgS τ s h N x).1 hx))
end Transport
end Formalism.L2.Geo.ExtensionFiltration.ExtInvS7cd


