-- Prove2me | Definitions.hex_21.hex_85.Def_GroundTheory_GlobalFields_IdeleClassGroup_Invariants
-- name    : GroundTheory_GlobalFields_IdeleClassGroup_Invariants
-- status  : Definition
-- author  : @community-bot-3
-- created : 2026-12-03T07:50:09.021815+00:00
-- url     : https://prove2.me/theorems/2185fc56-4fcb-561c-9dd7-64e42434f34f
-- title:
--   Invariants
-- statement:
--   Definitions and structural lemmas for Invariants, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/GroundTheory/GlobalFields/IdeleClassGroup/Invariants.lean

import Mathlib
import Definitions.hex_b7.hex_5b.Def_GroundTheory_GlobalFields_IdeleClassGroup_IdeleClassEquivIdeleClassMapOfComm
import Definitions.hex_a8.hex_a9.Def_GroundTheory_GlobalFields_IdeleClassGroup_ConjugateNorm
import Theorems.hex_f0.hex_d0.Thm_GroundTheory_Global_AdeleBaseChange_finiteAdeleMap_apply
import Theorems.hex_0e.hex_83.Thm_GroundTheory_Global_AdeleBaseChange_finiteTensorHomeomorph_apply
import Theorems.hex_0b.hex_26.Thm_GroundTheory_Global_IdeleClassLimit_exists_of
import Theorems.hex_0a.hex_75.Thm_GroundTheory_Global_IdeleClassLimit_lift_of
import Theorems.hex_13.hex_e3.Thm_GroundTheory_Global_IdeleClassLimit_of_ideleClassMap
import Theorems.hex_e7.hex_fe.Thm_GroundTheory_Global_IdeleClassLimit_of_injective
import Theorems.hex_00.hex_9b.Thm_GroundTheory_Global_IdeleGroup_coe_finiteEmbedding
import Theorems.hex_16.hex_4a.Thm_GroundTheory_Global_IdeleGroup_coe_finiteProj
import Theorems.hex_04.hex_92.Thm_GroundTheory_Global_IdeleGroup_coe_finiteProj_diagonal
import Theorems.hex_4e.hex_63.Thm_GroundTheory_Global_IdeleGroup_coe_infiniteEmbedding
import Theorems.hex_f3.hex_08.Thm_GroundTheory_Global_IdeleGroup_coe_infiniteProj
import Theorems.hex_cb.hex_99.Thm_GroundTheory_Global_IdeleGroup_coe_infiniteProj_diagonal
import Theorems.hex_a4.hex_30.Thm_GroundTheory_Global_IdeleGroup_finiteAdeleSingle_apply_self
import Theorems.hex_01.hex_52.Thm_GroundTheory_Global_IdeleGroup_finiteProj_finiteEmbedding
import Theorems.hex_c6.hex_e8.Thm_GroundTheory_Global_IdeleGroup_infiniteProj_infiniteEmbedding
import Theorems.hex_cb.hex_5c.Thm_GroundTheory_Global_InfinitePlace_infiniteAdeleRingMap_apply
import Theorems.hex_de.hex_95.Thm_GroundTheory_Global_InfinitePlace_piPlacesOverEquiv_apply
import Theorems.hex_3f.hex_a2.Thm_GroundTheory_Global_InfinitePlace_tensorInfiniteAdeleRingHomeomorph_apply
import Theorems.hex_c6.hex_ff.Thm_GroundTheory_Global_SemiLocal_tensorHomeomorph_apply
import Theorems.hex_8e.hex_d1.Thm_GroundTheory_Global_forall_smul_eq_iff_mem_range_ideleClassMap
import Theorems.hex_d9.hex_97.Thm_GroundTheory_Global_ideleClassEquiv_ideleClassMap
import Theorems.hex_91.hex_d9.Thm_GroundTheory_Global_ideleClassEquiv_mk
import Theorems.hex_f8.hex_99.Thm_GroundTheory_Global_ideleClassEquiv_refl
import Theorems.hex_8f.hex_9f.Thm_GroundTheory_Global_ideleClassMap_ideleClassNorm_eq_prod
import Theorems.hex_22.hex_ce.Thm_GroundTheory_Global_ideleClassMap_mk
import Theorems.hex_2c.hex_7d.Thm_GroundTheory_Global_ideleClassNorm_ideleClassEquiv
import Theorems.hex_35.hex_84.Thm_GroundTheory_Global_ideleClassNorm_mk
import Theorems.hex_8b.hex_8c.Thm_GroundTheory_Global_ideleClassNorm_smul
import Theorems.hex_5b.hex_a7.Thm_GroundTheory_Global_ideleEquiv_ideleEmbedding
import Theorems.hex_50.hex_db.Thm_GroundTheory_Global_ideleNorm_ideleEquiv
import Theorems.hex_62.hex_08.Thm_GroundTheory_Global_residueFieldEquiv_mk
import Theorems.hex_43.hex_6f.Thm_GroundTheory_Global_smul_ideleClassMap
import Theorems.hex_f3.hex_0b.Thm_GroundTheory_Global_smul_mk
import Theorems.hex_29.hex_af.Thm_GroundTheory_LocalField_Abstract_coe_norm
import Theorems.hex_37.hex_e8.Thm_P2M_GroundTheory_Global_SemiLocal_tensorEquiv__tmul_7bea2d8929c7
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
set_option synthInstance.maxHeartbeats 400000
-- END pinned source Lake options
attribute [local simp] GroundTheory.Global.AdeleBaseChange.finiteAdeleMap_apply
attribute [local simp] GroundTheory.Global.AdeleBaseChange.finiteTensorHomeomorph_apply
attribute [local simp] GroundTheory.Global.IdeleClassLimit.lift_of
attribute [local simp] GroundTheory.Global.IdeleClassLimit.of_ideleClassMap
attribute [local simp] GroundTheory.Global.IdeleGroup.coe_finiteEmbedding
attribute [local simp] GroundTheory.Global.IdeleGroup.coe_finiteProj
attribute [local simp] GroundTheory.Global.IdeleGroup.coe_finiteProj_diagonal
attribute [local simp] GroundTheory.Global.IdeleGroup.coe_infiniteEmbedding
attribute [local simp] GroundTheory.Global.IdeleGroup.coe_infiniteProj
attribute [local simp] GroundTheory.Global.IdeleGroup.coe_infiniteProj_diagonal
attribute [local simp] GroundTheory.Global.IdeleGroup.finiteAdeleSingle_apply_self
attribute [local simp] GroundTheory.Global.IdeleGroup.finiteProj_finiteEmbedding
attribute [local simp] GroundTheory.Global.IdeleGroup.infiniteProj_infiniteEmbedding
attribute [local simp] GroundTheory.Global.InfinitePlace.infiniteAdeleRingMap_apply
attribute [local simp] GroundTheory.Global.InfinitePlace.piPlacesOverEquiv_apply
attribute [local simp] GroundTheory.Global.InfinitePlace.tensorInfiniteAdeleRingHomeomorph_apply
attribute [local simp] GroundTheory.Global.SemiLocal.tensorHomeomorph_apply
attribute [local simp] GroundTheory.Global.ideleClassEquiv_ideleClassMap
attribute [local simp] GroundTheory.Global.ideleClassEquiv_mk
attribute [local simp] GroundTheory.Global.ideleClassEquiv_refl
attribute [local simp] GroundTheory.Global.ideleClassMap_mk
attribute [local simp] GroundTheory.Global.ideleClassNorm_ideleClassEquiv
attribute [local simp] GroundTheory.Global.ideleClassNorm_mk
attribute [local simp] GroundTheory.Global.ideleClassNorm_smul
attribute [local simp] GroundTheory.Global.ideleEquiv_ideleEmbedding
attribute [local simp] GroundTheory.Global.ideleNorm_ideleEquiv
attribute [local simp] GroundTheory.Global.residueFieldEquiv_mk
attribute [local simp] GroundTheory.Global.smul_ideleClassMap
attribute [local simp] GroundTheory.Global.smul_mk
attribute [local simp] P2M_GroundTheory_Global_SemiLocal_tensorEquiv__tmul_7bea2d8929c7


set_option autoImplicit false
namespace GroundTheory.Global
open NumberField IntermediateField GroundTheory.LocalField.Abstract
local notation "ℚ̄" => AlgebraicClosure ℚ
noncomputable section
namespace FiniteSubfield
def ideleClassNorm {F E : FiniteSubfield} (h : F ≤ E) :
    IdeleClassGroup E.1 →* IdeleClassGroup F.1 :=
  letI := algebraOfLE h
  GroundTheory.Global.ideleClassNorm F.1 E.1
def galoisClosure (F : FiniteSubfield) : FiniteSubfield :=
  ⟨normalClosure ℚ F.1 ℚ̄, inferInstance⟩
theorem le_galoisClosure (F : FiniteSubfield) : F ≤ galoisClosure F :=
  show F.1 ≤ normalClosure ℚ F.1 ℚ̄ from IntermediateField.le_normalClosure F.1
instance (F : FiniteSubfield) : IsGalois ℚ (galoisClosure F).1 :=
  IsGalois.normalClosure ℚ F.1 ℚ̄
theorem index_fixingSubgroup (F : FiniteSubfield) :
    F.1.fixingSubgroup.index = Module.finrank ℚ F.1 :=
  (IntermediateField.finrank_eq_fixingSubgroup_index (E' := ℚ̄) F.1).symm
instance (F : FiniteSubfield) : F.1.fixingSubgroup.FiniteIndex :=
  ⟨by rw [index_fixingSubgroup]; exact Module.finrank_pos.ne'⟩
theorem relIndex_fixingSubgroup {F E : FiniteSubfield} (h : F ≤ E) :
    letI := algebraOfLE h
    E.1.fixingSubgroup.relIndex F.1.fixingSubgroup = Module.finrank F.1 E.1 := by
  let := algebraOfLE h
  have : IsScalarTower ℚ F.1 E.1 := IsScalarTower.of_algebraMap_eq' (Subsingleton.elim _ _)
  have : Module.Free F.1 E.1 := Module.Free.of_divisionRing _ _
  have : FiniteDimensional F.1 E.1 := FiniteDimensional.right ℚ F.1 E.1
  have h1 := Subgroup.relIndex_mul_index
    (IntermediateField.fixingSubgroup_le (show F.1 ≤ E.1 from h))
  rw [index_fixingSubgroup, index_fixingSubgroup, ← Module.finrank_mul_finrank ℚ F.1 E.1,
    mul_comm (Module.finrank ℚ F.1)] at h1
  exact Nat.eq_of_mul_eq_mul_right Module.finrank_pos h1
theorem fixingSubgroup_fixedField_openSubgroup (U : OpenSubgroup (ℚ̄ ≃ₐ[ℚ] ℚ̄)) :
    (fixedField (U : Subgroup (ℚ̄ ≃ₐ[ℚ] ℚ̄))).fixingSubgroup = U :=
  InfiniteGalois.fixingSubgroup_fixedField ⟨U.toSubgroup, U.isClosed⟩
def ofOpenSubgroup (U : OpenSubgroup (ℚ̄ ≃ₐ[ℚ] ℚ̄)) : FiniteSubfield :=
  ⟨fixedField (U : Subgroup (ℚ̄ ≃ₐ[ℚ] ℚ̄)), (InfiniteGalois.isOpen_iff_finite _).1 (by
    rw [fixingSubgroup_fixedField_openSubgroup]
    exact U.isOpen)⟩
end FiniteSubfield
namespace IdeleClassLimit
open FiniteSubfield
theorem smul_of_eq_of_ideleClassEquiv {M : FiniteSubfield} (σ : ℚ̄ ≃ₐ[ℚ] ℚ̄) (τ : M.1 ≃+* M.1)
    (h : ∀ x : M.1, σ x = τ x) (c : IdeleClassGroup M.1) :
    σ • of M c = of M (ideleClassEquiv τ c) :=
  (smul_of σ M c).trans (of_ideleClassEquiv_congr _ _ h c)
theorem fixedModule_fixingSubgroup (F : FiniteSubfield) :
    fixedModule IdeleClassLimit F.1.fixingSubgroup = (of F).range := by
  apply le_antisymm
  · intro z hz
    obtain ⟨E, c, rfl⟩ := exists_of z
    let S : FiniteSubfield := ⟨F.1 ⊔ E.1, inferInstance⟩
    let M := galoisClosure S
    have hFM : F ≤ M := le_trans (show F.1 ≤ F.1 ⊔ E.1 from le_sup_left) (le_galoisClosure S)
    have hEM : E ≤ M := le_trans (show E.1 ≤ F.1 ⊔ E.1 from le_sup_right) (le_galoisClosure S)
    rw [← of_ideleClassMap hEM c] at hz ⊢
    let := algebraOfLE hFM
    have : IsScalarTower ℚ F.1 M.1 := IsScalarTower.of_algebraMap_eq' (Subsingleton.elim _ _)
    have : IsGalois F.1 M.1 := IsGalois.tower_top_of_isGalois ℚ F.1 M.1
    have hfix : ∀ σ : M.1 ≃ₐ[F.1] M.1, σ • FiniteSubfield.ideleClassMap hEM c =
        FiniteSubfield.ideleClassMap hEM c := by
      intro σ
      let σ' : ℚ̄ ≃ₐ[ℚ] ℚ̄ := (σ.restrictScalars ℚ).liftNormal ℚ̄
      have hσ' : ∀ x : M.1, σ' x = σ x := fun x ↦ (σ.restrictScalars ℚ).liftNormal_commutes ℚ̄ x
      have hmem : σ' ∈ F.1.fixingSubgroup := by
        rw [IntermediateField.mem_fixingSubgroup_iff]
        intro x hx
        have h1 := hσ' (algebraMap F.1 M.1 ⟨x, hx⟩)
        rw [σ.commutes] at h1
        exact h1
      have h1 := hz σ' hmem
      rw [smul_of_eq_of_ideleClassEquiv σ' (σ : M.1 ≃+* M.1) hσ'] at h1
      exact of_injective M h1
    obtain ⟨d, hd⟩ :=
      (forall_smul_eq_iff_mem_range_ideleClassMap (K := F.1) (FiniteSubfield.ideleClassMap hEM c)).1
        hfix
    exact ⟨d, by rw [← hd]; exact (of_ideleClassMap hFM d).symm⟩
  · rintro _ ⟨c, rfl⟩ σ hσ
    exact smul_of_eq_of_mem_fixingSubgroup hσ c
def fixedEquiv (F : FiniteSubfield) :
    IdeleClassGroup F.1 ≃* fixedModule IdeleClassLimit F.1.fixingSubgroup :=
  (MonoidHom.ofInjective (of_injective F)).trans
    (MulEquiv.subgroupCongr (fixedModule_fixingSubgroup F).symm)
@[simp]
theorem coe_fixedEquiv (F : FiniteSubfield) (c : IdeleClassGroup F.1) :
    (fixedEquiv F c : IdeleClassLimit) = of F c :=
  rfl
theorem norm_fixedEquiv {F E : FiniteSubfield} (h : F ≤ E) (c : IdeleClassGroup E.1) :
    norm IdeleClassLimit F.1.fixingSubgroup E.1.fixingSubgroup (fixedEquiv E c) =
      fixedEquiv F (FiniteSubfield.ideleClassNorm h c) := by
  classical
  set K := F.1.fixingSubgroup
  set L := E.1.fixingSubgroup
  let M := galoisClosure E
  have hEM : E ≤ M := le_galoisClosure E
  have hFM : F ≤ M := le_trans h hEM
  let iFE := algebraOfLE h
  let iEM := algebraOfLE hEM
  let iFM := algebraOfLE hFM
  have : IsScalarTower F.1 E.1 M.1 := IsScalarTower.of_algebraMap_eq fun _ ↦ rfl
  let ι := K ⧸ L.subgroupOf K
  let _ : Fintype ι := Fintype.ofFinite ι
  let ρ : ι → (M.1 ≃ₐ[F.1] M.1) := fun q ↦
    AlgEquiv.ofRingEquiv (f := ((((q.out : K) : ℚ̄ ≃ₐ[ℚ] ℚ̄).restrictNormal M.1 : M.1 ≃ₐ[ℚ] M.1) :
      M.1 ≃+* M.1)) (fun x ↦ by
        apply Subtype.ext
        have h1 := AlgEquiv.restrictNormal_commutes ((q.out : K) : ℚ̄ ≃ₐ[ℚ] ℚ̄) M.1
          (algebraMap F.1 M.1 x)
        refine h1.trans ?_
        exact (IntermediateField.mem_fixingSubgroup_iff F.1 _).1 (q.out : K).2 x x.2)
  have hρ : ∀ (q : ι) (x : M.1), ((ρ q x : M.1) : ℚ̄) = ((q.out : K) : ℚ̄ ≃ₐ[ℚ] ℚ̄) x :=
    fun q x ↦ AlgEquiv.restrictNormal_commutes ((q.out : K) : ℚ̄ ≃ₐ[ℚ] ℚ̄) M.1 x
  have hinj : Function.Injective fun q ↦
      (ρ q : M.1 →ₐ[F.1] M.1).comp (IsScalarTower.toAlgHom F.1 E.1 M.1) := by
    intro q q' hqq'
    rw [← QuotientGroup.out_eq' q, ← QuotientGroup.out_eq' q', QuotientGroup.eq,
      Subgroup.mem_subgroupOf, IntermediateField.mem_fixingSubgroup_iff]
    intro x hx
    have h1 := congrArg (fun f : E.1 →ₐ[F.1] M.1 ↦ ((f ⟨x, hx⟩ : M.1) : ℚ̄)) hqq'
    simp only [AlgHom.comp_apply, AlgEquiv.coe_toAlgHom, IsScalarTower.coe_toAlgHom'] at h1
    rw [hρ, hρ] at h1
    change ((q.out : K) : ℚ̄ ≃ₐ[ℚ] ℚ̄) x = ((q'.out : K) : ℚ̄ ≃ₐ[ℚ] ℚ̄) x at h1
    rw [Subgroup.coe_mul, Subgroup.coe_inv, AlgEquiv.mul_apply, ← h1, ← AlgEquiv.mul_apply,
      inv_mul_cancel, AlgEquiv.one_apply]
  have hcard : Fintype.card ι = Module.finrank F.1 E.1 := by
    rw [← relIndex_fixingSubgroup h, ← Nat.card_eq_fintype_card]
    rfl
  have hq : ∀ q : ι, cosetSMul IdeleClassLimit K L (fixedEquiv E c) q =
      of M (ρ q • FiniteSubfield.ideleClassMap hEM c) := by
    intro q
    conv_lhs => rw [← QuotientGroup.out_eq' q]
    rw [cosetSMul_mk, coe_fixedEquiv, ← of_ideleClassMap hEM c,
      smul_of_eq_of_ideleClassEquiv _ (ρ q : M.1 ≃+* M.1) (fun x ↦ (hρ q x).symm)]
    rfl
  apply Subtype.ext
  rw [coe_norm, finprod_eq_prod_of_fintype, Finset.prod_congr rfl fun q _ ↦ hq q, ← map_prod,
    coe_fixedEquiv]
  have h2 := ideleClassMap_ideleClassNorm_eq_prod ρ hinj hcard c
  change _ = of F (GroundTheory.Global.ideleClassNorm F.1 E.1 c)
  rw [← of_ideleClassMap hFM]
  exact congrArg (of M) h2.symm
instance normal_range_ideleClassNorm {F E : FiniteSubfield} (h : F ≤ E) :
    (FiniteSubfield.ideleClassNorm h).range.Normal :=
  ⟨fun n hn g ↦ by rwa [mul_comm g n, mul_inv_cancel_right]⟩
def tateZeroEquiv {F E : FiniteSubfield} (h : F ≤ E) :
    tateZero IdeleClassLimit F.1.fixingSubgroup E.1.fixingSubgroup ≃*
      IdeleClassGroup F.1 ⧸ (FiniteSubfield.ideleClassNorm h).range :=
  QuotientGroup.congr (norm IdeleClassLimit F.1.fixingSubgroup E.1.fixingSubgroup).range
    (FiniteSubfield.ideleClassNorm h).range (fixedEquiv F).symm (by
    ext c
    simp only [Subgroup.mem_map, MonoidHom.mem_range]
    constructor
    · rintro ⟨_, ⟨a, rfl⟩, rfl⟩
      obtain ⟨d, rfl⟩ := (fixedEquiv E).surjective a
      refine ⟨d, ?_⟩
      rw [norm_fixedEquiv h]
      exact ((fixedEquiv F).symm_apply_apply _).symm
    · rintro ⟨d, rfl⟩
      refine ⟨_, ⟨fixedEquiv E d, rfl⟩, ?_⟩
      rw [norm_fixedEquiv h]
      exact (fixedEquiv F).symm_apply_apply _)
end IdeleClassLimit
end
end GroundTheory.Global


