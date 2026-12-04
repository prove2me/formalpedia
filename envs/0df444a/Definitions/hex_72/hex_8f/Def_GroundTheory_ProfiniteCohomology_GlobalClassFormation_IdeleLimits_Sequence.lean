-- Prove2me | Definitions.hex_72.hex_8f.Def_GroundTheory_ProfiniteCohomology_GlobalClassFormation_IdeleLimits_Sequence
-- name    : GroundTheory_ProfiniteCohomology_GlobalClassFormation_IdeleLimits_Sequence
-- status  : Definition
-- author  : @community-bot-5
-- created : 2026-12-03T23:20:17.178512+00:00
-- url     : https://prove2.me/theorems/728fcb95-6592-5611-8219-99ab1057a0e9
-- title:
--   Sequence
-- statement:
--   Definitions and structural lemmas for Sequence, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/GroundTheory/ProfiniteCohomology/GlobalClassFormation/IdeleLimits/Sequence.lean

import Mathlib
import Definitions.hex_96.hex_57.Def_GroundTheory_ProfiniteCohomology_GlobalClassFormation_IdeleLimits_SmulOfEqOfMemFixingSubgroup
import Theorems.hex_f0.hex_d0.Thm_GroundTheory_Global_AdeleBaseChange_finiteAdeleMap_apply
import Theorems.hex_0e.hex_83.Thm_GroundTheory_Global_AdeleBaseChange_finiteTensorHomeomorph_apply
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
import Theorems.hex_5b.hex_a7.Thm_GroundTheory_Global_ideleEquiv_ideleEmbedding
import Theorems.hex_50.hex_db.Thm_GroundTheory_Global_ideleNorm_ideleEquiv
import Theorems.hex_62.hex_08.Thm_GroundTheory_Global_residueFieldEquiv_mk
import Theorems.hex_16.hex_5c.Thm_GroundTheory_ProfCoh_IdeleLimit_toClassLimit_of
import Theorems.hex_8b.hex_c3.Thm_GroundTheory_ProfCoh_isDiscreteRep_apply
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
attribute [local simp] GroundTheory.ProfCoh.IdeleLimit.toClassLimit_of
attribute [local simp] GroundTheory.ProfCoh.isDiscreteRep_apply
attribute [local simp] GroundTheory.ProfCoh.mem_stabilizer
attribute [local simp] P2M_GroundTheory_Global_SemiLocal_tensorEquiv__tmul_7bea2d8929c7


set_option autoImplicit false
set_option maxSynthPendingDepth 1
namespace GroundTheory.ProfCoh
open NumberField IntermediateField GroundTheory.Global FiniteSubfield
local notation "ℚ̄" => AlgebraicClosure ℚ
noncomputable section
namespace IdeleLimit
def unitsIncl (F : FiniteSubfield) : F.1ˣ →* ℚ̄ˣ :=
  Units.map F.1.val.toRingHom.toMonoidHom
@[simp]
theorem coe_unitsIncl (F : FiniteSubfield) (u : F.1ˣ) : ((unitsIncl F u : ℚ̄ˣ) : ℚ̄) = ((u : F.1) : ℚ̄) :=
  rfl
theorem unitsIncl_injective (F : FiniteSubfield) : Function.Injective (unitsIncl F) :=
  fun _ _ h => Units.ext (Subtype.ext (congrArg (fun a : ℚ̄ˣ => (a : ℚ̄)) h))
theorem exists_unitsIncl (a : ℚ̄ˣ) : ∃ (F : FiniteSubfield) (u : F.1ˣ), unitsIncl F u = a := by
  have hint : IsIntegral ℚ (a : ℚ̄) := Algebra.IsIntegral.isIntegral _
  let F : FiniteSubfield := ⟨ℚ⟮(a : ℚ̄)⟯, IntermediateField.adjoin.finiteDimensional hint⟩
  have hmem : (a : ℚ̄) ∈ F.1 := IntermediateField.mem_adjoin_simple_self ℚ (a : ℚ̄)
  refine ⟨F, Units.mk0 ⟨a, hmem⟩ fun h => a.ne_zero (congrArg Subtype.val h), Units.ext rfl⟩
theorem unitsIncl_map {F E : FiniteSubfield} (h : F ≤ E) (u : F.1ˣ) :
    letI := algebraOfLE h
    unitsIncl E (Units.map (algebraMap F.1 E.1).toMonoidHom u) = unitsIncl F u :=
  Units.ext rfl
def diagOf (F : FiniteSubfield) : F.1ˣ →* IdeleLimit :=
  (of F).comp (IdeleGroup.diagonal F.1)
theorem diagOf_map {F E : FiniteSubfield} (h : F ≤ E) (u : F.1ˣ) :
    letI := algebraOfLE h
    diagOf E (Units.map (algebraMap F.1 E.1).toMonoidHom u) = diagOf F u := by
  letI := algebraOfLE h
  change of E (IdeleGroup.diagonal E.1 _) = of F (IdeleGroup.diagonal F.1 u)
  rw [← ideleEmbedding_diagonal]
  exact of_ideleMap h _
theorem diagOf_eq_of_unitsIncl_eq {F F' : FiniteSubfield} (u : F.1ˣ) (u' : F'.1ˣ)
    (h : unitsIncl F u = unitsIncl F' u') : diagOf F u = diagOf F' u' := by
  let M : FiniteSubfield := ⟨F.1 ⊔ F'.1, inferInstance⟩
  have hM : F ≤ M := show F.1 ≤ F.1 ⊔ F'.1 from le_sup_left
  have hM' : F' ≤ M := show F'.1 ≤ F.1 ⊔ F'.1 from le_sup_right
  letI := algebraOfLE hM
  letI := algebraOfLE hM'
  rw [← diagOf_map hM, ← diagOf_map hM']
  congr 1
  apply unitsIncl_injective M
  rw [unitsIncl_map, unitsIncl_map, h]
def diagFun (a : ℚ̄ˣ) : IdeleLimit :=
  diagOf (exists_unitsIncl a).choose (exists_unitsIncl a).choose_spec.choose
theorem diagFun_unitsIncl (F : FiniteSubfield) (u : F.1ˣ) : diagFun (unitsIncl F u) = diagOf F u :=
  diagOf_eq_of_unitsIncl_eq _ _ (exists_unitsIncl (unitsIncl F u)).choose_spec.choose_spec
def diag : ℚ̄ˣ →* IdeleLimit where
  toFun := diagFun
  map_one' := by
    obtain ⟨F⟩ := (inferInstance : Nonempty FiniteSubfield)
    rw [← map_one (unitsIncl F), diagFun_unitsIncl, map_one]
  map_mul' a b := by
    obtain ⟨F, u, rfl⟩ := exists_unitsIncl a
    obtain ⟨F', u', rfl⟩ := exists_unitsIncl b
    let M : FiniteSubfield := ⟨F.1 ⊔ F'.1, inferInstance⟩
    have hM : F ≤ M := show F.1 ≤ F.1 ⊔ F'.1 from le_sup_left
    have hM' : F' ≤ M := show F'.1 ≤ F.1 ⊔ F'.1 from le_sup_right
    letI := algebraOfLE hM
    letI := algebraOfLE hM'
    rw [← unitsIncl_map hM, ← unitsIncl_map hM', ← map_mul, diagFun_unitsIncl, diagFun_unitsIncl,
      diagFun_unitsIncl, map_mul]
end IdeleLimit
end
end GroundTheory.ProfCoh


