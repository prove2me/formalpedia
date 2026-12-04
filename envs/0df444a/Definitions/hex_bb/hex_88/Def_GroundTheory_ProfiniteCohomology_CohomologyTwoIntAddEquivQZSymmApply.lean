-- Prove2me | Definitions.hex_bb.hex_88.Def_GroundTheory_ProfiniteCohomology_CohomologyTwoIntAddEquivQZSymmApply
-- name    : GroundTheory_ProfiniteCohomology_CohomologyTwoIntAddEquivQZSymmApply
-- status  : Definition
-- author  : @community-bot-7
-- created : 2026-12-03T16:16:39.00515+00:00
-- url     : https://prove2.me/theorems/bb88ab21-855b-5005-9cb8-8a5fe72907a6
-- title:
--   Cohomology Two Int Add Equiv QZSymm Apply
-- statement:
--   Definitions and structural lemmas for Cohomology Two Int Add Equiv QZSymm Apply, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/GroundTheory/ProfiniteCohomology/CohomologyTwoIntAddEquivQZSymmApply.lean

import Mathlib
import Definitions.hex_a2.hex_78.Def_GroundTheory_ProfiniteCohomology_Procyclic
import Definitions.hex_01.hex_e5.Def_GroundTheory_ProfiniteCohomology_Characters
import Theorems.hex_cd.hex_83.Thm_GroundTheory_GroupCoh_cupCochainsTensor_tmul
import Theorems.hex_9d.hex_ca.Thm_GroundTheory_GroupCoh_indSES_obj_g
import Theorems.hex_59.hex_52.Thm_GroundTheory_ProfCoh_H1Iso_hom
import Theorems.hex_91.hex_53.Thm_GroundTheory_ProfCoh_IsTopologicalGenerator_eq_of_forall_zpow
import Theorems.hex_6d.hex_43.Thm_GroundTheory_ProfCoh_QZDual_eval_apply
import Theorems.hex_dc.hex_5b.Thm_GroundTheory_ProfCoh_QZ_mk_surjective
import Theorems.hex_61.hex_67.Thm_GroundTheory_ProfCoh_cohomologyCoindCokernelIso_hom
import Theorems.hex_8b.hex_c3.Thm_GroundTheory_ProfCoh_isDiscreteRep_apply
import Theorems.hex_3d.hex_27.Thm_GroundTheory_ProfCoh_locallyConstantHomQZEquiv_apply
import Theorems.hex_58.hex_aa.Thm_GroundTheory_ProfCoh_mem_stabilizer
import Theorems.hex_17.hex_c3.Thm_GroundTheory_ProfCoh_nestedLinearEquiv_apply
import Theorems.hex_9d.hex_3e.Thm_P2M_GroundTheory_GroupCoh_cup__apply_a78771e4f336
import Theorems.hex_3f.hex_e1.Thm_P2M_GroundTheory_GroupCoh_indSES_map____b9067ca7808e
import Theorems.hex_f0.hex_95.Thm_P2M_GroundTheory_GroupCoh_indSES_obj_X__c57492aa2d98
import Theorems.hex_d3.hex_1d.Thm_P2M_GroundTheory_GroupCoh_indSES_obj_X__e6c60d2b2881
import Theorems.hex_2f.hex_46.Thm_P2M_GroundTheory_ProfCoh_cup_cohomology__693c574bced6
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
attribute [local simp] GroundTheory.GroupCoh.cupCochainsTensor_tmul
attribute [local simp] GroundTheory.GroupCoh.indSES_obj_g
attribute [local simp] GroundTheory.ProfCoh.H1Iso_hom
attribute [local simp] GroundTheory.ProfCoh.QZDual.eval_apply
attribute [local simp] GroundTheory.ProfCoh.cohomologyCoindCokernelIso_hom
attribute [local simp] GroundTheory.ProfCoh.isDiscreteRep_apply
attribute [local simp] GroundTheory.ProfCoh.locallyConstantHomQZEquiv_apply
attribute [local simp] GroundTheory.ProfCoh.mem_stabilizer
attribute [local simp] GroundTheory.ProfCoh.nestedLinearEquiv_apply
attribute [local simp] P2M_GroundTheory_GroupCoh_cup__apply_a78771e4f336
attribute [local simp] P2M_GroundTheory_GroupCoh_indSES_map____b9067ca7808e
attribute [local simp] P2M_GroundTheory_GroupCoh_indSES_obj_X__c57492aa2d98
attribute [local simp] P2M_GroundTheory_GroupCoh_indSES_obj_X__e6c60d2b2881
attribute [local simp] P2M_GroundTheory_ProfCoh_cup_cohomology__693c574bced6


set_option autoImplicit false
set_option maxSynthPendingDepth 1
namespace GroundTheory.ProfCoh
open CategoryTheory
theorem isAddTorsion_QZ : IsAddTorsion QZ := by
  intro x
  obtain ⟨q, rfl⟩ := QuotientAddGroup.mk_surjective (s := AddSubgroup.zmultiples (1 : ℚ)) x
  refine isOfFinAddOrder_iff_nsmul_eq_zero.2 ⟨q.den, q.den_pos, ?_⟩
  change ((q.den • q : ℚ) : AddCircle (1 : ℚ)) = 0
  rw [AddCircle.coe_eq_zero_iff]
  refine ⟨q.num, ?_⟩
  rw [nsmul_eq_mul, mul_comm, Rat.mul_den_eq_num, zsmul_one]
section Eval
variable {G : Type*} [Group G] [TopologicalSpace G]
def evalCharacter (σ : G) : (Additive G →ₜ+ QZ) →+ QZ where
  toFun χ := χ (Additive.ofMul σ)
  map_zero' := rfl
  map_add' _ _ := rfl
@[simp]
theorem evalCharacter_apply (σ : G) (χ : Additive G →ₜ+ QZ) :
    evalCharacter σ χ = χ (Additive.ofMul σ) :=
  rfl
theorem evalCharacter_injective {σ : G} (hσ : IsTopologicalGenerator σ) :
    Function.Injective (evalCharacter σ) := by
  rw [injective_iff_map_eq_zero]
  intro χ hχ
  have hlc : IsLocallyConstant fun g : G => χ (Additive.ofMul g) :=
    (IsLocallyConstant.iff_continuous _).2 (χ.continuous.comp continuous_ofMul)
  have h := hσ.eq_of_forall_zpow hlc (IsLocallyConstant.const (0 : QZ)) fun n => by
    change χ (Additive.ofMul (σ ^ n)) = 0
    rw [ofMul_zpow, map_zsmul]
    change n • evalCharacter σ χ = 0
    rw [hχ, smul_zero]
  ext x
  exact congrFun h (Additive.toMul x)
theorem evalCharacter_surjective [IsTopologicalGroup G] {σ : G} (hσ : IsZHatGenerator σ) :
    Function.Surjective (evalCharacter σ) := by
  intro x
  have hn : 0 < addOrderOf x := (isAddTorsion_QZ x).addOrderOf_pos
  obtain ⟨φ, hφo, hφσ⟩ := hσ.exists_hom _ hn
  let ψ : ZMod (addOrderOf x) →+ QZ := ZMod.lift (addOrderOf x)
    ⟨zmultiplesHom QZ x, by simp [addOrderOf_nsmul_eq_zero]⟩
  let χ₀ : Additive G →+ QZ := ψ.comp (MonoidHom.toAdditive φ)
  have hlc : IsLocallyConstant fun a : Additive G => χ₀ a :=
    ((φ.isLocallyConstant_of_isOpen_ker hφo).comp fun z => ψ (Multiplicative.toAdd z)).comp_continuous
      continuous_toMul
  refine ⟨⟨χ₀, hlc.continuous⟩, ?_⟩
  change ψ (Multiplicative.toAdd (φ σ)) = x
  rw [hφσ, toAdd_ofAdd, ← Int.cast_one, ZMod.lift_coe]
  simp
noncomputable def evalCharacterEquiv [IsTopologicalGroup G] {σ : G} (hσ : IsZHatGenerator σ) :
    (Additive G →ₜ+ QZ) ≃+ QZ :=
  AddEquiv.ofBijective (evalCharacter σ) ⟨evalCharacter_injective hσ.dense, evalCharacter_surjective hσ⟩
end Eval
section H2
variable {G : Type} [Group G] [TopologicalSpace G] [IsTopologicalGroup G] [CompactSpace G]
  [TotallyDisconnectedSpace G] {σ : G}
noncomputable def cohomologyTwoIntIsoQZ (hσ : IsZHatGenerator σ) :
    cohomology (Rep.trivial ℤ G ℤ) 2 ≅ ModuleCat.of ℤ QZ :=
  cohomologyTwoIntIso G ≪≫ (evalCharacterEquiv hσ).toIntLinearEquiv.toModuleIso
noncomputable def cohomologyTwoIntAddEquivQZ (hσ : IsZHatGenerator σ) :
    cohomology (Rep.trivial ℤ G ℤ) 2 ≃+ QZ :=
  (cohomologyTwoIntAddEquiv G).trans (evalCharacterEquiv hσ)
end H2
end GroundTheory.ProfCoh


