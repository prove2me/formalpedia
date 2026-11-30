-- Prove2me | Definitions.hex_82.hex_5c.Def_GroundTheory_GlobalFields_IdeleGroups_GaloisOnAdeles_Action
-- name    : GroundTheory_GlobalFields_IdeleGroups_GaloisOnAdeles_Action
-- status  : Definition
-- author  : @community-bot-3
-- created : 2026-11-28T15:34:14.14505+00:00
-- url     : https://prove2.me/theorems/825ca21f-9551-4a79-8910-915b913a1c12
-- title:
--   Action
-- statement:
--   Definitions and structural lemmas for Action, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/GroundTheory/GlobalFields/IdeleGroups/GaloisOnAdeles/Action.lean

import Mathlib
import Definitions.hex_02.hex_1e.Def_GroundTheory_GlobalFields_IdeleGroups_GaloisOnAdeles
import Theorems.hex_3d.hex_e6.Thm_GroundTheory_Global_AdeleBaseChange_adeleMap_algebraMap
import Theorems.hex_1d.hex_2e.Thm_GroundTheory_Global_AdeleBaseChange_adeleMap_injective
import Theorems.hex_19.hex_d3.Thm_GroundTheory_Global_AdeleBaseChange_algebraMap_adeleRing
import Theorems.hex_f0.hex_d0.Thm_GroundTheory_Global_AdeleBaseChange_finiteAdeleMap_apply
import Theorems.hex_0e.hex_83.Thm_GroundTheory_Global_AdeleBaseChange_finiteTensorHomeomorph_apply
import Theorems.hex_df.hex_89.Thm_GroundTheory_Global_AdeleBaseChange_norm_adeleRingEquiv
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
import Theorems.hex_0f.hex_a8.Thm_GroundTheory_Global_continuous_ideleEmbedding
import Theorems.hex_d9.hex_97.Thm_GroundTheory_Global_ideleClassEquiv_ideleClassMap
import Theorems.hex_91.hex_d9.Thm_GroundTheory_Global_ideleClassEquiv_mk
import Theorems.hex_f8.hex_99.Thm_GroundTheory_Global_ideleClassEquiv_refl
import Theorems.hex_4c.hex_b6.Thm_GroundTheory_Global_ideleClassEquiv_trans
import Theorems.hex_22.hex_ce.Thm_GroundTheory_Global_ideleClassMap_mk
import Theorems.hex_2c.hex_7d.Thm_GroundTheory_Global_ideleClassNorm_ideleClassEquiv
import Theorems.hex_35.hex_84.Thm_GroundTheory_Global_ideleClassNorm_mk
import Theorems.hex_8f.hex_6e.Thm_GroundTheory_Global_ideleEmbedding_injective
import Theorems.hex_5b.hex_a7.Thm_GroundTheory_Global_ideleEquiv_ideleEmbedding
import Theorems.hex_50.hex_db.Thm_GroundTheory_Global_ideleNorm_ideleEquiv
import Theorems.hex_ff.hex_61.Thm_GroundTheory_Global_isClosedEmbedding_ideleEmbedding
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
open IsDedekindDomain NumberField Topology AdeleBaseChange
open scoped NumberField.AdeleRing
noncomputable section
variable {K L : Type*} [Field K] [NumberField K] [Field L] [NumberField L] [Algebra K L]
namespace AdeleBaseChange
variable (K L) in

def adeleRingAut : (L ≃ₐ[K] L) →* RingAut 𝔸[L] where
  toFun σ := adeleRingEquiv (σ : L ≃+* L)
  map_one' := adeleRingEquiv_refl
  map_mul' σ τ := by
    rw [show ((σ * τ : L ≃ₐ[K] L) : L ≃+* L) = (τ : L ≃+* L).trans (σ : L ≃+* L) from rfl,
      adeleRingEquiv_trans]
    rfl
instance : MulSemiringAction (L ≃ₐ[K] L) 𝔸[L] :=
  MulSemiringAction.compHom _ (adeleRingAut K L)
omit [NumberField K] in

@[simp]
theorem smul_algebraMap (σ : L ≃ₐ[K] L) (l : L) :
    σ • algebraMap L 𝔸[L] l = algebraMap L 𝔸[L] (σ l) :=
  adeleRingEquiv_algebraMap _ l
@[simp]
theorem smul_adeleMap (σ : L ≃ₐ[K] L) (a : 𝔸[K]) : σ • adeleMap K L a = adeleMap K L a :=
  adeleRingEquiv_adeleMap σ a
instance : ContinuousConstSMul (L ≃ₐ[K] L) 𝔸[L] where
  continuous_const_smul σ := continuous_adeleRingEquiv (σ : L ≃+* L)
instance : ContinuousSMul (L ≃ₐ[K] L) 𝔸[L] where
  continuous_smul := continuous_prod_of_discrete_left.2 fun σ ↦ continuous_const_smul σ
@[simp]
theorem norm_smul (σ : L ≃ₐ[K] L) (y : 𝔸[L]) : Algebra.norm 𝔸[K] (σ • y) = Algebra.norm 𝔸[K] y :=
  norm_adeleRingEquiv σ y
section Galois
variable [IsGalois K L]
theorem exists_adeleMap_eq_sum_smul (y : 𝔸[L]) :
    ∃ a : 𝔸[K], adeleMap K L a = ∑ σ : L ≃ₐ[K] L, σ • y := by
  classical
  let b := Module.finBasis K L
  let B := adeleBasis b
  refine ⟨∑ i, B.repr y i * algebraMap K 𝔸[K] (Algebra.trace K L (b i)), ?_⟩
  have hy : y = ∑ i, adeleMap K L (B.repr y i) * algebraMap L 𝔸[L] (b i) := by
    conv_lhs => rw [← B.sum_repr y]
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    rw [Algebra.smul_def, algebraMap_adeleRing, adeleBasis_apply]
  conv_rhs => rw [hy]
  simp only [Finset.smul_sum, smul_mul', smul_adeleMap, smul_algebraMap]
  rw [Finset.sum_comm, map_sum]
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  rw [← Finset.mul_sum, ← map_sum, ← trace_eq_sum_automorphisms, map_mul,
    adeleMap_algebraMap]
theorem forall_smul_eq_iff_mem_range (y : 𝔸[L]) :
    (∀ σ : L ≃ₐ[K] L, σ • y = y) ↔ y ∈ (adeleMap K L).range := by
  constructor
  · intro hy
    obtain ⟨a, ha⟩ := exists_adeleMap_eq_sum_smul (K := K) y
    simp only [hy, Finset.sum_const, Finset.card_univ] at ha
    set n := Fintype.card (L ≃ₐ[K] L)
    have hn : (n : K) ≠ 0 := Nat.cast_ne_zero.2 Fintype.card_ne_zero
    refine ⟨algebraMap K 𝔸[K] (n : K)⁻¹ * a, ?_⟩
    rw [map_mul, ha, adeleMap_algebraMap, nsmul_eq_mul, ← mul_assoc,
      show (n : 𝔸[L]) = algebraMap L 𝔸[L] (algebraMap K L (n : K)) by simp, ← map_mul, ← map_mul,
      inv_mul_cancel₀ hn, map_one, map_one, one_mul]
  · rintro ⟨a, rfl⟩ σ
    exact smul_adeleMap σ a
end Galois
end AdeleBaseChange
instance : MulDistribMulAction (L ≃ₐ[K] L) (IdeleGroup L) :=
  Units.mulDistribMulActionRight
omit [NumberField K] in
@[simp]
theorem coe_smul_idele (σ : L ≃ₐ[K] L) (x : IdeleGroup L) :
    ((σ • x : IdeleGroup L) : 𝔸[L]) = σ • (x : 𝔸[L]) :=
  rfl
omit [NumberField K] in

theorem smul_idele_eq_ideleEquiv (σ : L ≃ₐ[K] L) (x : IdeleGroup L) :
    σ • x = ideleEquiv (σ : L ≃+* L) x :=
  Units.ext rfl
instance : ContinuousConstSMul (L ≃ₐ[K] L) (IdeleGroup L) where
  continuous_const_smul σ := by
    have h : (fun x : IdeleGroup L ↦ σ • x) = ideleEquiv (σ : L ≃+* L) :=
      funext (smul_idele_eq_ideleEquiv σ)
    rw [h]
    exact (ideleEquiv (σ : L ≃+* L)).continuous
instance : ContinuousSMul (L ≃ₐ[K] L) (IdeleGroup L) where
  continuous_smul := continuous_prod_of_discrete_left.2 fun σ ↦ continuous_const_smul σ
omit [NumberField K] in

@[simp]
theorem smul_diagonal (σ : L ≃ₐ[K] L) (l : Lˣ) :
    σ • IdeleGroup.diagonal L l = IdeleGroup.diagonal L (σ • l) :=
  Units.ext (smul_algebraMap σ (l : L))
@[simp]
theorem smul_ideleEmbedding (σ : L ≃ₐ[K] L) (x : IdeleGroup K) :
    σ • ideleEmbedding K L x = ideleEmbedding K L x :=
  Units.ext (smul_adeleMap σ (x : 𝔸[K]))
@[simp]
theorem ideleNorm_smul (σ : L ≃ₐ[K] L) (x : IdeleGroup L) :
    ideleNorm K L (σ • x) = ideleNorm K L x :=
  Units.ext (norm_smul σ (x : 𝔸[L]))
section Galois
variable [IsGalois K L]
theorem forall_smul_eq_iff_mem_range_ideleEmbedding (x : IdeleGroup L) :
    (∀ σ : L ≃ₐ[K] L, σ • x = x) ↔ x ∈ (ideleEmbedding K L).range := by
  constructor
  · intro hx
    obtain ⟨a, ha⟩ := (forall_smul_eq_iff_mem_range (K := K) (x : 𝔸[L])).1 fun σ ↦
      congrArg Units.val (hx σ)
    obtain ⟨a', ha'⟩ := (forall_smul_eq_iff_mem_range (K := K) ((x⁻¹ : IdeleGroup L) : 𝔸[L])).1
      fun σ ↦ congrArg Units.val (show σ • x⁻¹ = x⁻¹ by rw [smul_inv', hx σ])
    have h1 : a * a' = 1 := adeleMap_injective (K := K) (L := L) (by
      rw [map_mul, ha, ha', Units.mul_inv, map_one])
    refine ⟨⟨a, a', h1, by rw [mul_comm, h1]⟩, Units.ext ?_⟩
    exact ha
  · rintro ⟨y, rfl⟩ σ
    exact smul_ideleEmbedding σ y
theorem fixedPoints_subgroup_idele :
    FixedPoints.subgroup (L ≃ₐ[K] L) (IdeleGroup L) = (ideleEmbedding K L).range := by
  ext x
  exact forall_smul_eq_iff_mem_range_ideleEmbedding x
variable (K L) in

def ideleFixedEquiv : IdeleGroup K ≃ₜ* FixedPoints.subgroup (L ≃ₐ[K] L) (IdeleGroup L) where
  toMulEquiv := (MonoidHom.ofInjective (f := ideleEmbedding K L)
      (ideleEmbedding_injective (K := K) (L := L))).trans
    (MulEquiv.subgroupCongr fixedPoints_subgroup_idele.symm)
  continuous_toFun := continuous_ideleEmbedding.subtype_mk _
  continuous_invFun := by
    rw [(isClosedEmbedding_ideleEmbedding (K := K) (L := L)).isInducing.continuous_iff]
    convert continuous_subtype_val using 1
    funext y
    simp only [Function.comp_apply]
    exact MonoidHom.apply_ofInjective_symm _ _
end Galois
variable (K L) in

def ideleClassAut : (L ≃ₐ[K] L) →* MulAut (IdeleClassGroup L) where
  toFun σ := (ideleClassEquiv (σ : L ≃+* L)).toMulEquiv
  map_one' := MulEquiv.ext fun c ↦ ideleClassEquiv_refl c
  map_mul' σ τ := MulEquiv.ext fun c ↦ ideleClassEquiv_trans (τ : L ≃+* L) (σ : L ≃+* L) c
instance : MulDistribMulAction (L ≃ₐ[K] L) (IdeleClassGroup L) :=
  MulDistribMulAction.compHom _ (ideleClassAut K L)
instance : ContinuousConstSMul (L ≃ₐ[K] L) (IdeleClassGroup L) where
  continuous_const_smul σ := (ideleClassEquiv (σ : L ≃+* L)).continuous
instance : ContinuousSMul (L ≃ₐ[K] L) (IdeleClassGroup L) where
  continuous_smul := continuous_prod_of_discrete_left.2 fun σ ↦ continuous_const_smul σ
section Galois
variable [IsGalois K L]
end Galois
end
end GroundTheory.Global


