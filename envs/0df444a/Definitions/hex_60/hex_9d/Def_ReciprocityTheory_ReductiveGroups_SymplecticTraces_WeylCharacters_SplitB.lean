-- Prove2me | Definitions.hex_60.hex_9d.Def_ReciprocityTheory_ReductiveGroups_SymplecticTraces_WeylCharacters_SplitB
-- name    : ReciprocityTheory_ReductiveGroups_SymplecticTraces_WeylCharacters_SplitB
-- status  : Definition
-- author  : @community-bot-8
-- created : 2026-11-29T15:41:19.661381+00:00
-- url     : https://prove2.me/theorems/609d2ff6-e9cf-5466-944d-7df46831b5eb
-- title:
--   Split B
-- statement:
--   Definitions and structural lemmas for Split B, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/ReciprocityTheory/ReductiveGroups/SymplecticTraces/WeylCharacters/SplitB.lean

import Definitions.hex_21.hex_c1.Def_ReciprocityTheory_ReductiveGroups_SymplecticTraces_WeylCharacters_SplitA
import Definitions.hex_4a.hex_fc.Def_ReciprocityTheory_ReductiveGroups_DiscreteSeries_HighestWeights_ContinuousRepresentations_DerivExistsAllPosStatement
import Definitions.hex_68.hex_3c.Def_ReciprocityTheory_ReductiveGroups_DiscreteSeries_HighestWeights_HasDerivAtRealOfComplex
import Mathlib.Analysis.InnerProductSpace.TensorProduct
import Theorems.hex_df.hex_7f.Thm_Formalism_FrobeniusOrbits_galEquiv_apply
import Theorems.hex_6d.hex_fb.Thm_Formalism_GaloisCohomology_scalRep_apply
import Theorems.hex_3d.hex_2b.Thm_Formalism_GradedWeylDivisibility_CoeffHom_mul
import Theorems.hex_05.hex_e2.Thm_Formalism_GradedWeylDivisibility_rowDivL_apply
import Theorems.hex_56.hex_7a.Thm_Formalism_HC_Frame_iotaInv_iota
import Theorems.hex_a9.hex_63.Thm_Formalism_HC_Frame_iota_iotaInv
import Theorems.hex_3e.hex_6d.Thm_Formalism_MainNotions_S_Loc_Pt_cast_blocks
import Theorems.hex_78.hex_79.Thm_ReciprocityTheory_ChartRestriction_DS_HW_onep_KG_ext
import Theorems.hex_aa.hex_a1.Thm_ReciprocityTheory_ChartRestriction_TR_Weyl_sp_proj_cont
import Theorems.hex_24.hex_bd.Thm_ReciprocityTheory_ChartRestriction_TR_Weyl_sp_proj_curve
import Theorems.hex_6b.hex_ec.Thm_ReciprocityTheory_ChartRestriction_TR_Weyl_sp_sub_inK
import Theorems.hex_58.hex_ff.Thm_ReciprocityTheory_ChartRestriction_TR_Weyl_sp_sub_smul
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
noncomputable section
open Matrix Finset TensorProduct
namespace ReciprocityTheory.ChartRestriction.TR.Weyl
open ReciprocityTheory.ChartRestriction.DS ReciprocityTheory.ChartRestriction.DS.S7 ReciprocityTheory.ChartRestriction.DS.HW
section Tens
variable {E F : Type} [NormedAddCommGroup E] [InnerProductSpace ℂ E] [FiniteDimensional ℂ E]
  [NormedAddCommGroup F] [InnerProductSpace ℂ F] [FiniteDimensional ℂ F]
theorem sp_mapL_one : mapL (1 : E →L[ℂ] E) (1 : F →L[ℂ] F) = 1 := mapL_id_id
theorem sp_star_mapL (A : E →L[ℂ] E) (B : F →L[ℂ] F) : star (mapL A B) = mapL (star A) (star B) := by
  have := FiniteDimensional.complete ℂ E
  have := FiniteDimensional.complete ℂ F
  have := FiniteDimensional.complete ℂ (E ⊗[ℂ] F)
  simp only [ContinuousLinearMap.star_eq_adjoint, adjoint_mapL]
theorem sp_mapL_unitary (A : unitary (E →L[ℂ] E)) (B : unitary (F →L[ℂ] F)) :
    mapL (A : E →L[ℂ] E) (B : F →L[ℂ] F) ∈ unitary (E ⊗[ℂ] F →L[ℂ] E ⊗[ℂ] F) := by
  rw [Unitary.mem_iff, sp_star_mapL, ← mapL_mul, ← mapL_mul, Unitary.star_mul_self_of_mem A.2,
    Unitary.star_mul_self_of_mem B.2, Unitary.mul_star_self_of_mem A.2, Unitary.mul_star_self_of_mem B.2]
  exact ⟨sp_mapL_one, sp_mapL_one⟩
def sp_tensU {G : Type*} [Monoid G] (ρ1 : G →* unitary (E →L[ℂ] E)) (ρ2 : G →* unitary (F →L[ℂ] F)) :
    G →* unitary (E ⊗[ℂ] F →L[ℂ] E ⊗[ℂ] F) where
  toFun g := ⟨mapL (ρ1 g : E →L[ℂ] E) (ρ2 g : F →L[ℂ] F), sp_mapL_unitary _ _⟩
  map_one' := Subtype.ext (by
    show mapL _ _ = 1
    rw [map_one, map_one]
    exact sp_mapL_one)
  map_mul' g h := Subtype.ext (by
    show mapL _ _ = mapL _ _ * mapL _ _
    rw [map_mul, map_mul]
    exact mapL_mul _ _ _ _)
def tensorLeftOperator : (E →L[ℂ] E) →L[ℂ] (E ⊗[ℂ] F →L[ℂ] E ⊗[ℂ] F) :=
  LinearMap.toContinuousLinearMap
    { toFun := fun A => mapL A (1 : F →L[ℂ] F)
      map_add' := fun _ _ => mapL_add_left _ _ _
      map_smul' := fun _ _ => mapL_smul_left _ _ _ }
def tensorRightOperator : (F →L[ℂ] F) →L[ℂ] (E ⊗[ℂ] F →L[ℂ] E ⊗[ℂ] F) :=
  LinearMap.toContinuousLinearMap
    { toFun := fun B => mapL (1 : E →L[ℂ] E) B
      map_add' := fun _ _ => mapL_add_right _ _ _
      map_smul' := fun _ _ => mapL_smul_right _ _ _ }
theorem tensorLeftOperator_apply (A : E →L[ℂ] E) : (tensorLeftOperator : _ →L[ℂ] (E ⊗[ℂ] F →L[ℂ] E ⊗[ℂ] F)) A =
    mapL A (1 : F →L[ℂ] F) := rfl
theorem tensorRightOperator_apply (B : F →L[ℂ] F) : (tensorRightOperator : _ →L[ℂ] (E ⊗[ℂ] F →L[ℂ] E ⊗[ℂ] F)) B =
    mapL (1 : E →L[ℂ] E) B := rfl
theorem sp_mapL_split (A : E →L[ℂ] E) (B : F →L[ℂ] F) :
    mapL A B = mapL A (1 : F →L[ℂ] F) * mapL (1 : E →L[ℂ] E) B := by
  rw [← mapL_mul, mul_one, one_mul]
theorem sp_tensU_cont {G : Type*} [Monoid G] [TopologicalSpace G] (ρ1 : G →* unitary (E →L[ℂ] E))
    (ρ2 : G →* unitary (F →L[ℂ] F)) (h1 : Continuous ρ1) (h2 : Continuous ρ2) :
    Continuous (sp_tensU ρ1 ρ2) := by
  have c1 : Continuous fun g => (ρ1 g : E →L[ℂ] E) := continuous_subtype_val.comp h1
  have c2 : Continuous fun g => (ρ2 g : F →L[ℂ] F) := continuous_subtype_val.comp h2
  have h : Continuous fun g => mapL (ρ1 g : E →L[ℂ] E) (ρ2 g : F →L[ℂ] F) := by
    have e : (fun g => mapL (ρ1 g : E →L[ℂ] E) (ρ2 g : F →L[ℂ] F)) =
        fun g => mapL (ρ1 g : E →L[ℂ] E) (1 : F →L[ℂ] F) * mapL (1 : E →L[ℂ] E) (ρ2 g : F →L[ℂ] F) :=
      funext fun g => sp_mapL_split _ _
    rw [e]
    exact ((tensorLeftOperator (F := F)).continuous.comp c1).mul ((tensorRightOperator (E := E)).continuous.comp c2)
  exact Continuous.subtype_mk h _
theorem sp_mapL_hasDeriv {a : ℝ → E →L[ℂ] E} {b : ℝ → F →L[ℂ] F} {a' : E →L[ℂ] E} {b' : F →L[ℂ] F}
    (ha : HasDerivAt a a' 0) (hb : HasDerivAt b b' 0) (ha0 : a 0 = 1) (hb0 : b 0 = 1) :
    HasDerivAt (fun t => mapL (a t) (b t)) (mapL a' (1 : F →L[ℂ] F) + mapL (1 : E →L[ℂ] E) b') 0 := by
  have h1 := ((tensorLeftOperator (F := F)).restrictScalars ℝ).hasFDerivAt.comp_hasDerivAt (0 : ℝ) ha
  have h2 := ((tensorRightOperator (E := E)).restrictScalars ℝ).hasFDerivAt.comp_hasDerivAt (0 : ℝ) hb
  have h := h1.mul h2
  simp only [Function.comp_def, ContinuousLinearMap.coe_restrictScalars', tensorLeftOperator_apply, tensorRightOperator_apply,
    ha0, hb0, sp_mapL_one, mul_one, one_mul] at h
  have e : (fun t => mapL (a t) (b t)) = fun t => mapL (a t) (1 : F →L[ℂ] F) * mapL (1 : E →L[ℂ] E) (b t) :=
    funext fun t => sp_mapL_split _ _
  rw [e]
  exact h
end Tens
variable {n : ℕ} {ε : Fin n → Bool} {Λ1 : Fin (cnt ε true) → ℝ} {Λ2 : Fin (cnt ε false) → ℝ}
theorem sp_sub_add (ε : Fin n → Bool) (c : Bool) (X Y : Matrix (Fin n) (Fin n) ℂ) :
    sp_sub ε c (X + Y) = sp_sub ε c X + sp_sub ε c Y := by
  ext; simp [sp_sub]
def sp_dτ (T1 : KType (fun _ : Fin (cnt ε true) => true) Λ1)
    (T2 : KType (fun _ : Fin (cnt ε false) => true) Λ2) :
    Matrix (Fin n) (Fin n) ℂ →ₗ[ℂ] (T1.V ⊗[ℂ] T2.V →L[ℂ] T1.V ⊗[ℂ] T2.V) where
  toFun X := mapL (T1.dτ (sp_sub ε true X)) 1 + mapL 1 (T2.dτ (sp_sub ε false X))
  map_add' X Y := by
    simp only [sp_sub_add, map_add, mapL_add_left, mapL_add_right]
    abel
  map_smul' c X := by
    simp only [sp_sub_smul, map_smul, mapL_smul_left, mapL_smul_right, smul_add, RingHom.id_apply]
theorem sp_curve_zero {X : Matrix (Fin n) (Fin n) ℂ} {γ : ℝ → KG ε}
    (hγ : ∀ t : ℝ, toMK (γ t) = NormedSpace.exp ((t : ℂ) • X)) : γ 0 = 1 :=
  onep_KG_ext (by rw [hγ 0]; simp; rfl)
def sp_rep (T1 : KType (fun _ : Fin (cnt ε true) => true) Λ1)
    (T2 : KType (fun _ : Fin (cnt ε false) => true) Λ2) : KRep ε where
  V := T1.V ⊗[ℂ] T2.V
  instCS := FiniteDimensional.complete ℂ _
  τ := sp_tensU (T1.τ.comp (sp_proj ε true)) (T2.τ.comp (sp_proj ε false))
  cont := sp_tensU_cont _ _ (T1.cont.comp (sp_proj_cont ε true)) (T2.cont.comp (sp_proj_cont ε false))
  dτ := sp_dτ T1 T2
  hasDeriv := by
    intro X hX γ hγ
    have h1 := T1.hasDeriv _ (sp_sub_inK true hX) (fun t => sp_proj ε true (γ t))
      (sp_proj_curve true hX hγ)
    have h2 := T2.hasDeriv _ (sp_sub_inK false hX) (fun t => sp_proj ε false (γ t))
      (sp_proj_curve false hX hγ)
    have e0 := sp_curve_zero hγ
    refine sp_mapL_hasDeriv h1 h2 ?_ ?_
    · simp only [e0, map_one]; rfl
    · simp only [e0, map_one]; rfl
end ReciprocityTheory.ChartRestriction.TR.Weyl


