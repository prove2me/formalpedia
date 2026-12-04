-- Prove2me | Definitions.hex_96.hex_57.Def_GroundTheory_ProfiniteCohomology_GlobalClassFormation_IdeleLimits_SmulOfEqOfMemFixingSubgroup
-- name    : GroundTheory_ProfiniteCohomology_GlobalClassFormation_IdeleLimits_SmulOfEqOfMemFixingSubgroup
-- status  : Definition
-- author  : @community-bot-6
-- created : 2026-12-03T21:10:27.289587+00:00
-- url     : https://prove2.me/theorems/96574011-a370-5a26-b703-663acde3455b
-- title:
--   Smul Of Eq Of Mem Fixing Subgroup
-- statement:
--   Definitions and structural lemmas for Smul Of Eq Of Mem Fixing Subgroup, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/GroundTheory/ProfiniteCohomology/GlobalClassFormation/IdeleLimits/SmulOfEqOfMemFixingSubgroup.lean

import Mathlib
import Definitions.hex_b7.hex_5b.Def_GroundTheory_GlobalFields_IdeleClassGroup_IdeleClassEquivIdeleClassMapOfComm
import Definitions.hex_ed.hex_d8.Def_GroundTheory_ProfiniteCohomology_DiscreteModules_IsDiscreteRepIffForallExistsOpenNormalSubgroup
import Theorems.hex_f0.hex_d0.Thm_GroundTheory_Global_AdeleBaseChange_finiteAdeleMap_apply
import Theorems.hex_0e.hex_83.Thm_GroundTheory_Global_AdeleBaseChange_finiteTensorHomeomorph_apply
import Theorems.hex_3a.hex_e1.Thm_GroundTheory_Global_FiniteSubfield_ideleClassMap_mk
import Theorems.hex_0b.hex_26.Thm_GroundTheory_Global_IdeleClassLimit_exists_of
import Theorems.hex_c6.hex_7f.Thm_GroundTheory_Global_IdeleClassLimit_hom_ext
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
import Theorems.hex_22.hex_ce.Thm_GroundTheory_Global_ideleClassMap_mk
import Theorems.hex_2c.hex_7d.Thm_GroundTheory_Global_ideleClassNorm_ideleClassEquiv
import Theorems.hex_35.hex_84.Thm_GroundTheory_Global_ideleClassNorm_mk
import Theorems.hex_fc.hex_d1.Thm_GroundTheory_Global_ideleEmbedding_ideleEmbedding
import Theorems.hex_8f.hex_6e.Thm_GroundTheory_Global_ideleEmbedding_injective
import Theorems.hex_5b.hex_a7.Thm_GroundTheory_Global_ideleEquiv_ideleEmbedding
import Theorems.hex_0c.hex_3a.Thm_GroundTheory_Global_ideleEquiv_trans
import Theorems.hex_50.hex_db.Thm_GroundTheory_Global_ideleNorm_ideleEquiv
import Theorems.hex_62.hex_08.Thm_GroundTheory_Global_residueFieldEquiv_mk
import Theorems.hex_8b.hex_c3.Thm_GroundTheory_ProfCoh_isDiscreteRep_apply
import Theorems.hex_53.hex_b8.Thm_GroundTheory_ProfCoh_isDiscreteRep_iff
import Theorems.hex_58.hex_aa.Thm_GroundTheory_ProfCoh_mem_stabilizer
import Theorems.hex_37.hex_e8.Thm_P2M_GroundTheory_Global_SemiLocal_tensorEquiv__tmul_7bea2d8929c7
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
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
attribute [local simp] GroundTheory.ProfCoh.isDiscreteRep_apply
attribute [local simp] GroundTheory.ProfCoh.mem_stabilizer
attribute [local simp] P2M_GroundTheory_Global_SemiLocal_tensorEquiv__tmul_7bea2d8929c7


set_option autoImplicit false
set_option maxSynthPendingDepth 1
namespace GroundTheory.ProfCoh
open NumberField IntermediateField GroundTheory.Global GroundTheory.Global.AdeleBaseChange
local notation "ℚ̄" => AlgebraicClosure ℚ
noncomputable section
namespace IdeleLimit
open FiniteSubfield
def ideleMap {F E : FiniteSubfield} (h : F ≤ E) : IdeleGroup F.1 →* IdeleGroup E.1 :=
  letI := algebraOfLE h
  ideleEmbedding F.1 E.1
theorem ideleMap_injective {F E : FiniteSubfield} (h : F ≤ E) : Function.Injective (ideleMap h) :=
  letI := algebraOfLE h
  ideleEmbedding_injective
theorem ideleMap_ideleMap {F E M : FiniteSubfield} (hFE : F ≤ E) (hEM : E ≤ M) (x : IdeleGroup F.1) :
    ideleMap hEM (ideleMap hFE x) = ideleMap (hFE.trans hEM) x := by
  let := algebraOfLE hFE
  let := algebraOfLE hEM
  let := algebraOfLE (hFE.trans hEM)
  have : IsScalarTower F.1 E.1 M.1 := IsScalarTower.of_algebraMap_eq fun _ ↦ rfl
  exact ideleEmbedding_ideleEmbedding x
@[simp]
theorem ideleMap_self {F : FiniteSubfield} (h : F ≤ F) (x : IdeleGroup F.1) : ideleMap h x = x :=
  ideleMap_injective h (ideleMap_ideleMap h h x)
theorem ideleClassMap_mk {F E : FiniteSubfield} (h : F ≤ E) (x : IdeleGroup F.1) :
    FiniteSubfield.ideleClassMap h (IdeleClassGroup.mk F.1 x) =
      IdeleClassGroup.mk E.1 (ideleMap h x) :=
  rfl
instance directedSystem : DirectedSystem (fun F : FiniteSubfield ↦ IdeleGroup F.1)
    (fun _ _ h ↦ ideleMap h) where
  map_self _ x := ideleMap_self _ x
  map_map _ _ _ hFE hEM x := ideleMap_ideleMap hFE hEM x
end IdeleLimit
def IdeleLimit : Type :=
  DirectLimit (fun F : FiniteSubfield ↦ IdeleGroup F.1) (fun _ _ h ↦ IdeleLimit.ideleMap h)
namespace IdeleLimit
open FiniteSubfield
instance : CommGroup IdeleLimit :=
  inferInstanceAs (CommGroup (DirectLimit (fun F : FiniteSubfield ↦ IdeleGroup F.1)
    (fun _ _ h ↦ ideleMap h)))
set_option maxHeartbeats 1000000 in

def of (F : FiniteSubfield) : IdeleGroup F.1 →* IdeleLimit where
  toFun x := (⟦⟨F, x⟩⟧ : DirectLimit (fun F : FiniteSubfield ↦ IdeleGroup F.1)
    (fun _ _ h ↦ ideleMap h))
  map_one' := (DirectLimit.one_def (f := fun _ _ h ↦ ideleMap h) F).symm
  map_mul' x y := (DirectLimit.mul_def (f := fun _ _ h ↦ ideleMap h) F x y).symm
@[simp]
theorem of_ideleMap {F E : FiniteSubfield} (h : F ≤ E) (x : IdeleGroup F.1) :
    of E (ideleMap h x) = of F x :=
  show (⟦⟨E, ideleMap h x⟩⟧ : DirectLimit
    (fun F : FiniteSubfield ↦ IdeleGroup F.1) (fun _ _ h ↦ ideleMap h)) =
      ⟦⟨F, x⟩⟧ from DirectLimit.mk_apply (F := fun F : FiniteSubfield ↦ IdeleGroup F.1)
        (f := fun _ _ h ↦ ideleMap h) F E x h
theorem exists_of (z : IdeleLimit) : ∃ (F : FiniteSubfield) (x : IdeleGroup F.1), of F x = z := by
  obtain ⟨F, x, rfl⟩ := DirectLimit.exists_eq_mk (f := fun _ _ h ↦ ideleMap h) z
  exact ⟨F, x, rfl⟩
theorem exists_of₂ (z w : IdeleLimit) : ∃ (F : FiniteSubfield) (x y : IdeleGroup F.1),
    of F x = z ∧ of F y = w := by
  obtain ⟨F, x, y, rfl, rfl⟩ := DirectLimit.exists_eq_mk₂ (f := fun _ _ h ↦ ideleMap h) z w
  exact ⟨F, x, y, rfl, rfl⟩
section lift
variable {A : Type*} [CommGroup A] (g : ∀ F : FiniteSubfield, IdeleGroup F.1 →* A)
  (compat : ∀ (F E : FiniteSubfield) (h : F ≤ E) (x : IdeleGroup F.1), g E (ideleMap h x) = g F x)
def lift : IdeleLimit →* A where
  toFun := DirectLimit.lift (fun _ _ h ↦ ideleMap h) (fun F x ↦ g F x)
    fun F E h x ↦ (compat F E h x).symm
  map_one' := by
    obtain ⟨F⟩ := (inferInstance : Nonempty FiniteSubfield)
    have h1 : (1 : IdeleLimit) = of F 1 := (map_one _).symm
    rw [h1]
    exact map_one (g F)
  map_mul' z w := by
    obtain ⟨F, x, y, rfl, rfl⟩ := exists_of₂ z w
    rw [← map_mul]
    exact map_mul (g F) x y
@[simp]
theorem lift_of (F : FiniteSubfield) (x : IdeleGroup F.1) : lift g compat (of F x) = g F x :=
  rfl
end lift
@[ext]
theorem hom_ext {A : Type*} [Monoid A] {φ ψ : IdeleLimit →* A}
    (h : ∀ F : FiniteSubfield, φ.comp (of F) = ψ.comp (of F)) : φ = ψ := by
  ext z
  obtain ⟨F, x, rfl⟩ := exists_of z
  exact DFunLike.congr_fun (h F) x
theorem of_ideleEquiv_congr {F E E' : FiniteSubfield} (τ : F.1 ≃+* E.1) (τ' : F.1 ≃+* E'.1)
    (h : ∀ x : F.1, (τ x : ℚ̄) = τ' x) (x : IdeleGroup F.1) :
    of E (ideleEquiv τ x) = of E' (ideleEquiv τ' x) := by
  have hE : E = E' := by
    refine Subtype.ext (SetLike.ext fun y ↦ ⟨fun hy ↦ ?_, fun hy ↦ ?_⟩)
    · obtain ⟨z, hz⟩ := τ.surjective ⟨y, hy⟩
      have hy' : y = ((τ' z : E'.1) : ℚ̄) := by rw [← h z, hz]
      rw [hy']
      exact (τ' z).2
    · obtain ⟨z, hz⟩ := τ'.surjective ⟨y, hy⟩
      have hy' : y = ((τ z : E.1) : ℚ̄) := by rw [h z, hz]
      rw [hy']
      exact (τ z).2
  subst hE
  have : τ = τ' := RingEquiv.ext fun z ↦ Subtype.ext (h z)
  rw [this]
def conjOf (σ : ℚ̄ ≃ₐ[ℚ] ℚ̄) (F : FiniteSubfield) : IdeleGroup F.1 →* IdeleLimit :=
  (of (map σ F)).comp (ideleEquiv (mapEquiv σ F)).toMulEquiv.toMonoidHom
theorem conjOf_compat (σ : ℚ̄ ≃ₐ[ℚ] ℚ̄) (F E : FiniteSubfield) (h : F ≤ E) (x : IdeleGroup F.1) :
    conjOf σ E (ideleMap h x) = conjOf σ F x := by
  change of (map σ E) (ideleEquiv (mapEquiv σ E) (ideleMap h x)) =
    of (map σ F) (ideleEquiv (mapEquiv σ F) x)
  rw [ideleMap]
  let := algebraOfLE h
  let := algebraOfLE (map_mono σ h)
  rw [ideleEquiv_ideleEmbedding_of_comm (mapEquiv σ F) (mapEquiv σ E) (fun x ↦ rfl)]
  exact of_ideleMap (map_mono σ h) _
def galoisHom (σ : ℚ̄ ≃ₐ[ℚ] ℚ̄) : IdeleLimit →* IdeleLimit :=
  lift (conjOf σ) (conjOf_compat σ)
theorem galoisHom_of (σ : ℚ̄ ≃ₐ[ℚ] ℚ̄) (F : FiniteSubfield) (x : IdeleGroup F.1) :
    galoisHom σ (of F x) = of (map σ F) (ideleEquiv (mapEquiv σ F) x) :=
  rfl
theorem galoisHom_one (z : IdeleLimit) : galoisHom 1 z = z := by
  obtain ⟨F, x, rfl⟩ := exists_of z
  rw [galoisHom_of]
  refine (of_ideleEquiv_congr (mapEquiv 1 F) (RingEquiv.refl F.1) (fun x ↦ rfl) x).trans ?_
  rw [ideleEquiv_refl]
theorem galoisHom_mul (σ τ : ℚ̄ ≃ₐ[ℚ] ℚ̄) (z : IdeleLimit) :
    galoisHom (σ * τ) z = galoisHom σ (galoisHom τ z) := by
  obtain ⟨F, x, rfl⟩ := exists_of z
  rw [galoisHom_of, galoisHom_of, galoisHom_of, ← ideleEquiv_trans]
  exact of_ideleEquiv_congr (mapEquiv (σ * τ) F)
    ((mapEquiv τ F).trans (mapEquiv σ (map τ F))) (fun x ↦ rfl) x
instance : MulDistribMulAction (ℚ̄ ≃ₐ[ℚ] ℚ̄) IdeleLimit where
  smul σ z := galoisHom σ z
  one_smul := galoisHom_one
  mul_smul := galoisHom_mul
  smul_one σ := map_one (galoisHom σ)
  smul_mul σ := map_mul (galoisHom σ)
theorem smul_of (σ : ℚ̄ ≃ₐ[ℚ] ℚ̄) (F : FiniteSubfield) (x : IdeleGroup F.1) :
    σ • of F x = of (map σ F) (ideleEquiv (mapEquiv σ F) x) :=
  rfl
theorem smul_of_eq_of_mem_fixingSubgroup {F : FiniteSubfield} {σ : ℚ̄ ≃ₐ[ℚ] ℚ̄}
    (hσ : σ ∈ F.1.fixingSubgroup) (x : IdeleGroup F.1) : σ • of F x = of F x := by
  rw [smul_of]
  refine (of_ideleEquiv_congr (mapEquiv σ F) (RingEquiv.refl F.1)
    (fun y ↦ (IntermediateField.mem_fixingSubgroup_iff F.1 σ).1 hσ y y.2) x).trans ?_
  rw [ideleEquiv_refl]
abbrev rep : Rep ℤ (ℚ̄ ≃ₐ[ℚ] ℚ̄) := Rep.ofMulDistribMulAction (ℚ̄ ≃ₐ[ℚ] ℚ̄) IdeleLimit
instance isDiscreteRep : IsDiscreteRep rep := by
  refine (isDiscreteRep_iff rep).2 fun z => ?_
  obtain ⟨F, x, rfl⟩ := exists_of (Additive.toMul z)
  have : FiniteDimensional ℚ F.1 := F.2
  refine Subgroup.isOpen_mono (H₁ := F.1.fixingSubgroup) (fun σ hσ ↦ ?_) F.1.fixingSubgroup_isOpen
  exact congrArg Additive.ofMul (smul_of_eq_of_mem_fixingSubgroup hσ x)
def toClassLimit : IdeleLimit →* IdeleClassLimit :=
  lift (fun F ↦ (IdeleClassLimit.of F).comp (IdeleClassGroup.mk F.1)) fun F E h x ↦ by
    change IdeleClassLimit.of E (IdeleClassGroup.mk E.1 (ideleMap h x)) =
      IdeleClassLimit.of F (IdeleClassGroup.mk F.1 x)
    rw [← ideleClassMap_mk, IdeleClassLimit.of_ideleClassMap]
end IdeleLimit
end
end GroundTheory.ProfCoh


