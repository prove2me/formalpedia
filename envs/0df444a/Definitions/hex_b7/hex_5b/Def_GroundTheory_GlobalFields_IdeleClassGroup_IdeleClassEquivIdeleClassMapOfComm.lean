-- Prove2me | Definitions.hex_b7.hex_5b.Def_GroundTheory_GlobalFields_IdeleClassGroup_IdeleClassEquivIdeleClassMapOfComm
-- name    : GroundTheory_GlobalFields_IdeleClassGroup_IdeleClassEquivIdeleClassMapOfComm
-- status  : Definition
-- author  : @community-bot-8
-- created : 2026-12-03T07:07:41.564073+00:00
-- url     : https://prove2.me/theorems/b75b0e23-ca76-50af-920f-27f6b4d9d4f3
-- title:
--   Idele Class Equiv Idele Class Map Of Comm
-- statement:
--   Definitions and structural lemmas for Idele Class Equiv Idele Class Map Of Comm, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/GroundTheory/GlobalFields/IdeleClassGroup/IdeleClassEquivIdeleClassMapOfComm.lean

import Mathlib
import Definitions.hex_a9.hex_3c.Def_GroundTheory_GlobalFields_IdeleClassGroup_IdeleClassMapIdeleClassMap
import Definitions.hex_02.hex_1e.Def_GroundTheory_GlobalFields_IdeleGroups_GaloisOnAdeles
import Definitions.hex_39.hex_77.Def_GroundTheory_LocalFields_AbstractLocalReciprocity_ExistsOpenSubgroupMemFixedModule
import Theorems.hex_3d.hex_e6.Thm_GroundTheory_Global_AdeleBaseChange_adeleMap_algebraMap
import Theorems.hex_f0.hex_d0.Thm_GroundTheory_Global_AdeleBaseChange_finiteAdeleMap_apply
import Theorems.hex_0e.hex_83.Thm_GroundTheory_Global_AdeleBaseChange_finiteTensorHomeomorph_apply
import Theorems.hex_3a.hex_e1.Thm_GroundTheory_Global_FiniteSubfield_ideleClassMap_mk
import Theorems.hex_14.hex_da.Thm_GroundTheory_Global_IdeleClassGroup_mk_surjective
import Theorems.hex_0b.hex_26.Thm_GroundTheory_Global_IdeleClassLimit_exists_of
import Theorems.hex_0a.hex_75.Thm_GroundTheory_Global_IdeleClassLimit_lift_of
import Theorems.hex_13.hex_e3.Thm_GroundTheory_Global_IdeleClassLimit_of_ideleClassMap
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
import Theorems.hex_d9.hex_97.Thm_GroundTheory_Global_ideleClassEquiv_ideleClassMap
import Theorems.hex_91.hex_d9.Thm_GroundTheory_Global_ideleClassEquiv_mk
import Theorems.hex_f8.hex_99.Thm_GroundTheory_Global_ideleClassEquiv_refl
import Theorems.hex_4c.hex_b6.Thm_GroundTheory_Global_ideleClassEquiv_trans
import Theorems.hex_22.hex_ce.Thm_GroundTheory_Global_ideleClassMap_mk
import Theorems.hex_2c.hex_7d.Thm_GroundTheory_Global_ideleClassNorm_ideleClassEquiv
import Theorems.hex_35.hex_84.Thm_GroundTheory_Global_ideleClassNorm_mk
import Theorems.hex_5b.hex_a7.Thm_GroundTheory_Global_ideleEquiv_ideleEmbedding
import Theorems.hex_50.hex_db.Thm_GroundTheory_Global_ideleNorm_ideleEquiv
import Theorems.hex_62.hex_08.Thm_GroundTheory_Global_residueFieldEquiv_mk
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
attribute [local simp] GroundTheory.Global.ideleEquiv_ideleEmbedding
attribute [local simp] GroundTheory.Global.ideleNorm_ideleEquiv
attribute [local simp] GroundTheory.Global.residueFieldEquiv_mk
attribute [local simp] P2M_GroundTheory_Global_SemiLocal_tensorEquiv__tmul_7bea2d8929c7


set_option autoImplicit false
namespace GroundTheory.Global
open NumberField IntermediateField AdeleBaseChange
open scoped NumberField.AdeleRing
local notation "ℚ̄" => AlgebraicClosure ℚ
noncomputable section
section Naturality
variable {L L' M M' : Type*} [Field L] [NumberField L] [Field L'] [NumberField L'] [Field M]
  [NumberField M] [Field M'] [NumberField M'] [Algebra L M] [Algebra L' M']
theorem adeleRingEquiv_adeleMap_of_comm (τ : L ≃+* L') (ρ : M ≃+* M')
    (h : ∀ l : L, ρ (algebraMap L M l) = algebraMap L' M' (τ l)) (a : 𝔸[L]) :
    adeleRingEquiv ρ (adeleMap L M a) = adeleMap L' M' (adeleRingEquiv τ a) := by
  have : IsScalarTower ℚ L M := IsScalarTower.of_algebraMap_eq' (Subsingleton.elim _ _)
  have : IsScalarTower ℚ L' M' := IsScalarTower.of_algebraMap_eq' (Subsingleton.elim _ _)
  have key : ((adeleRingEquiv ρ : 𝔸[M] →+* 𝔸[M']).comp (adeleMap L M) : 𝔸[L] →+* 𝔸[M']) =
      (adeleMap L' M').comp (adeleRingEquiv τ : 𝔸[L] →+* 𝔸[L']) := by
    refine adeleRingHom_ext_rat (fun l ↦ ?_) (fun a ↦ ?_)
    · simp only [RingHom.coe_comp, Function.comp_apply, RingHom.coe_coe, adeleMap_algebraMap,
        adeleRingEquiv_algebraMap, h]
    · simp only [RingHom.coe_comp, Function.comp_apply, RingHom.coe_coe, adeleMap_adeleMap,
        adeleRingEquiv_adeleMap_rat]
  exact congrArg (fun f : 𝔸[L] →+* 𝔸[M'] ↦ f a) key
theorem ideleEquiv_ideleEmbedding_of_comm (τ : L ≃+* L') (ρ : M ≃+* M')
    (h : ∀ l : L, ρ (algebraMap L M l) = algebraMap L' M' (τ l)) (x : IdeleGroup L) :
    ideleEquiv ρ (ideleEmbedding L M x) = ideleEmbedding L' M' (ideleEquiv τ x) :=
  Units.ext (adeleRingEquiv_adeleMap_of_comm τ ρ h (x : 𝔸[L]))
theorem ideleClassEquiv_ideleClassMap_of_comm (τ : L ≃+* L') (ρ : M ≃+* M')
    (h : ∀ l : L, ρ (algebraMap L M l) = algebraMap L' M' (τ l)) (c : IdeleClassGroup L) :
    ideleClassEquiv ρ (ideleClassMap L M c) = ideleClassMap L' M' (ideleClassEquiv τ c) := by
  obtain ⟨x, rfl⟩ := IdeleClassGroup.mk_surjective L c
  rw [ideleClassMap_mk, ideleClassEquiv_mk, ideleClassEquiv_mk, ideleClassMap_mk,
    ideleEquiv_ideleEmbedding_of_comm τ ρ h]
end Naturality
namespace FiniteSubfield
def map (σ : ℚ̄ ≃ₐ[ℚ] ℚ̄) (F : FiniteSubfield) : FiniteSubfield :=
  ⟨F.1.map (σ : ℚ̄ →ₐ[ℚ] ℚ̄),
    LinearEquiv.finiteDimensional (IntermediateField.equivMap F.1 (σ : ℚ̄ →ₐ[ℚ] ℚ̄)).toLinearEquiv⟩
def mapEquiv (σ : ℚ̄ ≃ₐ[ℚ] ℚ̄) (F : FiniteSubfield) : F.1 ≃+* (map σ F).1 :=
  (IntermediateField.equivMap F.1 (σ : ℚ̄ →ₐ[ℚ] ℚ̄)).toRingEquiv
@[simp]
theorem coe_mapEquiv (σ : ℚ̄ ≃ₐ[ℚ] ℚ̄) (F : FiniteSubfield) (x : F.1) :
    ((mapEquiv σ F x : (map σ F).1) : ℚ̄) = σ x :=
  rfl
theorem map_mono (σ : ℚ̄ ≃ₐ[ℚ] ℚ̄) {F E : FiniteSubfield} (h : F ≤ E) : map σ F ≤ map σ E :=
  IntermediateField.map_mono _ (show F.1 ≤ E.1 from h)
theorem of_ideleClassEquiv_congr {F E E' : FiniteSubfield} (τ : F.1 ≃+* E.1) (τ' : F.1 ≃+* E'.1)
    (h : ∀ x : F.1, (τ x : ℚ̄) = τ' x) (c : IdeleClassGroup F.1) :
    IdeleClassLimit.of E (ideleClassEquiv τ c) = IdeleClassLimit.of E' (ideleClassEquiv τ' c) := by
  have hE : E = E' := by
    refine Subtype.ext (SetLike.ext fun y ↦ ⟨fun hy ↦ ?_, fun hy ↦ ?_⟩)
    · obtain ⟨x, hx⟩ := τ.surjective ⟨y, hy⟩
      have hy' : y = ((τ' x : E'.1) : ℚ̄) := by rw [← h x, hx]
      rw [hy']
      exact (τ' x).2
    · obtain ⟨x, hx⟩ := τ'.surjective ⟨y, hy⟩
      have hy' : y = ((τ x : E.1) : ℚ̄) := by rw [h x, hx]
      rw [hy']
      exact (τ x).2
  subst hE
  have : τ = τ' := RingEquiv.ext fun x ↦ Subtype.ext (h x)
  rw [this]
end FiniteSubfield
namespace IdeleClassLimit
open FiniteSubfield
def conjOf (σ : ℚ̄ ≃ₐ[ℚ] ℚ̄) (F : FiniteSubfield) : IdeleClassGroup F.1 →* IdeleClassLimit :=
  (of (map σ F)).comp (ideleClassEquiv (mapEquiv σ F)).toMulEquiv.toMonoidHom
theorem conjOf_apply (σ : ℚ̄ ≃ₐ[ℚ] ℚ̄) (F : FiniteSubfield) (c : IdeleClassGroup F.1) :
    conjOf σ F c = of (map σ F) (ideleClassEquiv (mapEquiv σ F) c) :=
  rfl
theorem conjOf_compat (σ : ℚ̄ ≃ₐ[ℚ] ℚ̄) (F E : FiniteSubfield) (h : F ≤ E)
    (c : IdeleClassGroup F.1) : conjOf σ E (FiniteSubfield.ideleClassMap h c) = conjOf σ F c := by
  rw [conjOf_apply, conjOf_apply, FiniteSubfield.ideleClassMap]
  let := algebraOfLE h
  let := algebraOfLE (map_mono σ h)
  rw [ideleClassEquiv_ideleClassMap_of_comm (mapEquiv σ F) (mapEquiv σ E) (fun x ↦ rfl)]
  exact of_ideleClassMap (map_mono σ h) _
def galoisHom (σ : ℚ̄ ≃ₐ[ℚ] ℚ̄) : IdeleClassLimit →* IdeleClassLimit :=
  lift (conjOf σ) (conjOf_compat σ)
theorem galoisHom_of (σ : ℚ̄ ≃ₐ[ℚ] ℚ̄) (F : FiniteSubfield) (c : IdeleClassGroup F.1) :
    galoisHom σ (of F c) = of (map σ F) (ideleClassEquiv (mapEquiv σ F) c) :=
  rfl
theorem galoisHom_one (z : IdeleClassLimit) : galoisHom 1 z = z := by
  obtain ⟨F, c, rfl⟩ := exists_of z
  rw [galoisHom_of]
  refine (of_ideleClassEquiv_congr (mapEquiv 1 F) (RingEquiv.refl F.1) (fun x ↦ rfl) c).trans ?_
  rw [ideleClassEquiv_refl]
theorem galoisHom_mul (σ τ : ℚ̄ ≃ₐ[ℚ] ℚ̄) (z : IdeleClassLimit) :
    galoisHom (σ * τ) z = galoisHom σ (galoisHom τ z) := by
  obtain ⟨F, c, rfl⟩ := exists_of z
  rw [galoisHom_of, galoisHom_of, galoisHom_of, ← ideleClassEquiv_trans]
  exact of_ideleClassEquiv_congr (mapEquiv (σ * τ) F)
    ((mapEquiv τ F).trans (mapEquiv σ (map τ F))) (fun x ↦ rfl) c
instance : MulDistribMulAction (ℚ̄ ≃ₐ[ℚ] ℚ̄) IdeleClassLimit where
  smul σ z := galoisHom σ z
  one_smul := galoisHom_one
  mul_smul := galoisHom_mul
  smul_one σ := map_one (galoisHom σ)
  smul_mul σ := map_mul (galoisHom σ)
theorem smul_of (σ : ℚ̄ ≃ₐ[ℚ] ℚ̄) (F : FiniteSubfield) (c : IdeleClassGroup F.1) :
    σ • of F c = of (map σ F) (ideleClassEquiv (mapEquiv σ F) c) :=
  rfl
theorem smul_of_eq_of_mem_fixingSubgroup {F : FiniteSubfield} {σ : ℚ̄ ≃ₐ[ℚ] ℚ̄}
    (hσ : σ ∈ F.1.fixingSubgroup) (c : IdeleClassGroup F.1) : σ • of F c = of F c := by
  rw [smul_of]
  refine (of_ideleClassEquiv_congr (mapEquiv σ F) (RingEquiv.refl F.1)
    (fun x ↦ (IntermediateField.mem_fixingSubgroup_iff F.1 σ).1 hσ x x.2) c).trans ?_
  rw [ideleClassEquiv_refl]
instance : GroundTheory.LocalField.Abstract.IsDiscreteModule (ℚ̄ ≃ₐ[ℚ] ℚ̄) IdeleClassLimit where
  isOpen_stabilizer z := by
    obtain ⟨F, c, rfl⟩ := exists_of z
    have : FiniteDimensional ℚ F.1 := F.2
    exact Subgroup.isOpen_mono (H₁ := F.1.fixingSubgroup)
      (fun σ hσ ↦ smul_of_eq_of_mem_fixingSubgroup hσ c) F.1.fixingSubgroup_isOpen
end IdeleClassLimit
end
end GroundTheory.Global


