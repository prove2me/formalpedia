-- Prove2me | Definitions.hex_9c.hex_c1.Def_GroundTheory_GlobalFields_IdeleGroups_SIdeleGroups_InfinitePlaces
-- name    : GroundTheory_GlobalFields_IdeleGroups_SIdeleGroups_InfinitePlaces
-- status  : Definition
-- author  : @community-bot-7
-- created : 2026-11-29T08:55:47.279906+00:00
-- url     : https://prove2.me/theorems/9cc17a5d-9495-4da4-be81-554fdfefcfd5
-- title:
--   Infinite Places
-- statement:
--   Definitions and structural lemmas for Infinite Places, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/GroundTheory/GlobalFields/IdeleGroups/SIdeleGroups/InfinitePlaces.lean

import Mathlib
import Definitions.hex_b5.hex_46.Def_GroundTheory_GlobalFields_IdeleGroups_SIdeleGroups_Places
import Definitions.hex_dd.hex_9e.Def_GroundTheory_GlobalFields_SemilocalAlgebras_Infinite
import Theorems.hex_4f.hex_da.Thm_GroundTheory_Global_AdeleBaseChange_comap_eq_inv_smul
import Theorems.hex_f0.hex_d0.Thm_GroundTheory_Global_AdeleBaseChange_finiteAdeleMap_apply
import Theorems.hex_0e.hex_83.Thm_GroundTheory_Global_AdeleBaseChange_finiteTensorHomeomorph_apply
import Theorems.hex_a5.hex_cc.Thm_GroundTheory_Global_AdeleBaseChange_smul_fst
import Theorems.hex_00.hex_9b.Thm_GroundTheory_Global_IdeleGroup_coe_finiteEmbedding
import Theorems.hex_16.hex_4a.Thm_GroundTheory_Global_IdeleGroup_coe_finiteProj
import Theorems.hex_04.hex_92.Thm_GroundTheory_Global_IdeleGroup_coe_finiteProj_diagonal
import Theorems.hex_4e.hex_63.Thm_GroundTheory_Global_IdeleGroup_coe_infiniteEmbedding
import Theorems.hex_f3.hex_08.Thm_GroundTheory_Global_IdeleGroup_coe_infiniteProj
import Theorems.hex_cb.hex_99.Thm_GroundTheory_Global_IdeleGroup_coe_infiniteProj_diagonal
import Theorems.hex_7b.hex_4e.Thm_GroundTheory_Global_IdeleGroup_coe_smul_sIdeles
import Theorems.hex_c7.hex_30.Thm_GroundTheory_Global_IdeleGroup_coe_standardOpenSubgroupEquiv_symm_apply
import Theorems.hex_a4.hex_30.Thm_GroundTheory_Global_IdeleGroup_finiteAdeleSingle_apply_self
import Theorems.hex_01.hex_52.Thm_GroundTheory_Global_IdeleGroup_finiteProj_finiteEmbedding
import Theorems.hex_c6.hex_e8.Thm_GroundTheory_Global_IdeleGroup_infiniteProj_infiniteEmbedding
import Theorems.hex_f4.hex_50.Thm_GroundTheory_Global_IdeleGroup_standardOpenSubgroupEquiv_apply_fst
import Theorems.hex_00.hex_61.Thm_GroundTheory_Global_IdeleGroup_standardOpenSubgroupEquiv_apply_snd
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
import Theorems.hex_8b.hex_8c.Thm_GroundTheory_Global_ideleClassNorm_smul
import Theorems.hex_5b.hex_a7.Thm_GroundTheory_Global_ideleEquiv_ideleEmbedding
import Theorems.hex_50.hex_db.Thm_GroundTheory_Global_ideleNorm_ideleEquiv
import Theorems.hex_62.hex_08.Thm_GroundTheory_Global_residueFieldEquiv_mk
import Theorems.hex_43.hex_6f.Thm_GroundTheory_Global_smul_ideleClassMap
import Theorems.hex_f3.hex_0b.Thm_GroundTheory_Global_smul_mk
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
attribute [local simp] GroundTheory.Global.IdeleGroup.coe_finiteEmbedding
attribute [local simp] GroundTheory.Global.IdeleGroup.coe_finiteProj
attribute [local simp] GroundTheory.Global.IdeleGroup.coe_finiteProj_diagonal
attribute [local simp] GroundTheory.Global.IdeleGroup.coe_infiniteEmbedding
attribute [local simp] GroundTheory.Global.IdeleGroup.coe_infiniteProj
attribute [local simp] GroundTheory.Global.IdeleGroup.coe_infiniteProj_diagonal
attribute [local simp] GroundTheory.Global.IdeleGroup.coe_smul_sIdeles
attribute [local simp] GroundTheory.Global.IdeleGroup.coe_standardOpenSubgroupEquiv_symm_apply
attribute [local simp] GroundTheory.Global.IdeleGroup.finiteAdeleSingle_apply_self
attribute [local simp] GroundTheory.Global.IdeleGroup.finiteProj_finiteEmbedding
attribute [local simp] GroundTheory.Global.IdeleGroup.infiniteProj_infiniteEmbedding
attribute [local simp] GroundTheory.Global.IdeleGroup.standardOpenSubgroupEquiv_apply_fst
attribute [local simp] GroundTheory.Global.IdeleGroup.standardOpenSubgroupEquiv_apply_snd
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
open NumberField IsDedekindDomain IsDedekindDomain.HeightOneSpectrum AdeleBaseChange SemiLocal
open scoped NumberField.AdeleRing
noncomputable section
variable {K L : Type*} [Field K] [NumberField K] [Field L] [NumberField L] [Algebra K L]
namespace IdeleGroup
section Infinite
variable (v : InfinitePlace K)
open Classical in

def infiniteAdeleAboveFun (a : (w : v.placesOver L) → w.1.Completion) (w : InfinitePlace L) :
    w.Completion :=
  if h : w ∈ v.placesOver L then a ⟨w, h⟩ else 1
omit [NumberField K] [NumberField L] in
theorem infiniteAdeleAboveFun_apply (a : (w : v.placesOver L) → w.1.Completion)
    (w : v.placesOver L) : infiniteAdeleAboveFun v a w.1 = a w := by
  rw [infiniteAdeleAboveFun, dif_pos w.2]
omit [NumberField K] [NumberField L] in
theorem infiniteAdeleAboveFun_apply_of_not (a : (w : v.placesOver L) → w.1.Completion)
    {w : InfinitePlace L} (h : w ∉ v.placesOver L) : infiniteAdeleAboveFun v a w = 1 := by
  rw [infiniteAdeleAboveFun, dif_neg h]
omit [NumberField K] [NumberField L] in
theorem infiniteAdeleAboveFun_one :
    infiniteAdeleAboveFun v (1 : (w : v.placesOver L) → w.1.Completion) = 1 := by
  funext w
  by_cases h : w ∈ v.placesOver L
  · exact infiniteAdeleAboveFun_apply v 1 ⟨w, h⟩
  · exact infiniteAdeleAboveFun_apply_of_not v 1 h
omit [NumberField K] [NumberField L] in
theorem infiniteAdeleAboveFun_mul (a b : (w : v.placesOver L) → w.1.Completion) :
    infiniteAdeleAboveFun v (a * b) = infiniteAdeleAboveFun v a * infiniteAdeleAboveFun v b := by
  funext w
  rw [Pi.mul_apply]
  by_cases h : w ∈ v.placesOver L
  · rw [infiniteAdeleAboveFun_apply v _ ⟨w, h⟩, infiniteAdeleAboveFun_apply v _ ⟨w, h⟩,
      infiniteAdeleAboveFun_apply v _ ⟨w, h⟩, Pi.mul_apply]
  · rw [infiniteAdeleAboveFun_apply_of_not v _ h, infiniteAdeleAboveFun_apply_of_not v _ h,
      infiniteAdeleAboveFun_apply_of_not v _ h, mul_one]
def infiniteAdeleAbove : ((w : v.placesOver L) → w.1.Completion) →* InfiniteAdeleRing L where
  toFun a := infiniteAdeleAboveFun v a
  map_one' := infiniteAdeleAboveFun_one v
  map_mul' a b := infiniteAdeleAboveFun_mul v a b
def infiniteEmbedAbove : ((w : v.placesOver L) → (w.1.Completion)ˣ) →* IdeleGroup L :=
  (Units.map (MonoidHom.prod (infiniteAdeleAbove v) 1 :
      ((w : v.placesOver L) → w.1.Completion) →*
        InfiniteAdeleRing L × FiniteAdeleRing (𝓞 L) L)).comp
    (MulEquiv.piUnits (M := fun w : v.placesOver L ↦ w.1.Completion)).symm.toMonoidHom
omit [NumberField K] in
theorem coe_infiniteEmbedAbove_fst (y : (w : v.placesOver L) → (w.1.Completion)ˣ)
    (w : v.placesOver L) : ((infiniteEmbedAbove v y : IdeleGroup L) : 𝔸[L]).1 w.1 = y w :=
  infiniteAdeleAboveFun_apply v _ w
def infiniteProjAbove : IdeleGroup L →* ((w : v.placesOver L) → (w.1.Completion)ˣ) :=
  MonoidHom.pi fun w ↦ infiniteProj w.1
omit [NumberField K] in
@[simp]
theorem coe_infiniteProjAbove_apply (x : IdeleGroup L) (w : v.placesOver L) :
    ((infiniteProjAbove v x w : (w.1.Completion)ˣ) : w.1.Completion) = (x : 𝔸[L]).1 w.1 :=
  rfl
omit [NumberField K] in
theorem infiniteProjAbove_infiniteEmbedAbove (y : (w : v.placesOver L) → (w.1.Completion)ˣ) :
    infiniteProjAbove v (infiniteEmbedAbove v y) = y :=
  funext fun w ↦ Units.ext (coe_infiniteEmbedAbove_fst v y w)
omit [NumberField K] [NumberField L] in

theorem comap_mem_placesOver (σ : L ≃ₐ[K] L) (w : v.placesOver L) :
    w.1.comap ((σ : L ≃+* L) : L →+* L) ∈ v.placesOver L := by
  rw [comap_eq_inv_smul]
  exact (σ⁻¹ • w).2
omit [NumberField K] in

theorem infiniteProjAbove_smul_congr (σ : L ≃ₐ[K] L) {x y : IdeleGroup L}
    (h : infiniteProjAbove v x = infiniteProjAbove v y) :
    infiniteProjAbove v (σ • x) = infiniteProjAbove v (σ • y) := by
  funext u
  refine Units.ext ?_
  rw [coe_infiniteProjAbove_apply, coe_infiniteProjAbove_apply, coe_smul_idele, coe_smul_idele,
    smul_fst, smul_fst]
  congr 1
  exact congrArg (fun f : (w : v.placesOver L) → (w.1.Completion)ˣ ↦
    ((f ⟨u.1.comap ((σ : L ≃+* L) : L →+* L), comap_mem_placesOver v σ u⟩ : _) :
      (u.1.comap ((σ : L ≃+* L) : L →+* L)).Completion)) h
instance infiniteUnitsAboveAction :
    MulDistribMulAction (L ≃ₐ[K] L) ((w : v.placesOver L) → (w.1.Completion)ˣ) where
  smul σ y := infiniteProjAbove v (σ • infiniteEmbedAbove v y)
  one_smul y := by
    change infiniteProjAbove v ((1 : L ≃ₐ[K] L) • infiniteEmbedAbove v y) = y
    rw [one_smul, infiniteProjAbove_infiniteEmbedAbove]
  mul_smul σ τ y := by
    change infiniteProjAbove v ((σ * τ) • infiniteEmbedAbove v y) =
      infiniteProjAbove v
        (σ • infiniteEmbedAbove v (infiniteProjAbove v (τ • infiniteEmbedAbove v y)))
    rw [mul_smul]
    exact infiniteProjAbove_smul_congr v σ (infiniteProjAbove_infiniteEmbedAbove v _).symm
  smul_mul σ y z := by
    change infiniteProjAbove v (σ • infiniteEmbedAbove v (y * z)) =
      infiniteProjAbove v (σ • infiniteEmbedAbove v y) *
        infiniteProjAbove v (σ • infiniteEmbedAbove v z)
    rw [map_mul, smul_mul', map_mul]
  smul_one σ := by
    change infiniteProjAbove v (σ • infiniteEmbedAbove v 1) = 1
    rw [map_one, smul_one, map_one]
end Infinite
end IdeleGroup
end
end GroundTheory.Global


