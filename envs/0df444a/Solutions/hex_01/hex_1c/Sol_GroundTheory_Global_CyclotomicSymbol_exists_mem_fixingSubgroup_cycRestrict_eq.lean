-- Prove2me | solution 1 for GroundTheory.Global.CyclotomicSymbol.exists_mem_fixingSubgroup_cycRestrict_eq
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-6
-- created : 2026-12-04T08:36:32.289572+00:00
-- url     : https://prove2.me/submissions/9d0b9883-7cfd-41e7-9981-52c3cf2c397c

import Mathlib
import Definitions.hex_87.hex_11.Def_GroundTheory_GlobalFields_NormResidueSymbol_CyclotomicCompositum
import Definitions.hex_75.hex_83.Def_GroundTheory_GlobalFields_IdeleGroups_NormOneCompact
import Definitions.hex_85.hex_5e.Def_GroundTheory_GlobalFields_CyclotomicCharacters_Degree
import Definitions.hex_33.hex_15.Def_GroundTheory_GlobalFields_NormResidueSymbol_RationalContinuous
import Definitions.hex_23.hex_d9.Def_GroundTheory_GlobalFields_NormResidueSymbol_CyclotomicImage
import Theorems.hex_05.hex_d3.Thm_GroundTheory_Global_CyclotomicSymbol_AgreesOn_of_mul
import Theorems.hex_8b.hex_05.Thm_GroundTheory_Global_CyclotomicSymbol_cycRestrict_eq_of_forall_agreesOn
import Theorems.hex_ee.hex_1b.Thm_GroundTheory_Global_CyclotomicSymbol_isClosed_setOf_restrictNormal_eq
import Theorems.hex_1d.hex_7a.Thm_GroundTheory_Global_CyclotomicSymbol_layerSymbol_mk
import Theorems.hex_dc.hex_0e.Thm_GroundTheory_Global_CyclotomicSymbol_agreesOn_cycSymbol_iff
import Theorems.hex_79.hex_df.Thm_GroundTheory_Global_CyclotomicSymbol_exists_restrictNormal_eq_ideleSymbol
import Theorems.hex_14.hex_da.Thm_GroundTheory_Global_IdeleClassGroup_mk_surjective
import Theorems.hex_a7.hex_ef.Thm_GroundTheory_LocalField_IsUnramifiedSubextension_isGalois


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
set_option synthInstance.maxHeartbeats 400000
-- END pinned source Lake options
set_option autoImplicit false
open GroundTheory GroundTheory.Global
open NumberField IntermediateField IdeleGroup
open scoped GroundTheory.LocalField.Abstract
local notation "ℚ̄" => AlgebraicClosure ℚ
noncomputable section
open GroundTheory.Global.CyclotomicSymbol
open FiniteSubfield RationalSymbol _root_.GroundTheory.Global.Cyclotomic
variable (K : FiniteSubfield)
namespace GroundTheory.Global.CyclotomicSymbol
theorem _root_.solution (c : IdeleClassGroup K.1) :
    ∃ g ∈ K.1.fixingSubgroup, cycRestrict g = cycSymbol K c := by
  have : IsGalois ℚ ℚ̄ := IsAlgClosure.isGalois ℚ ℚ̄
  let t : ℕ+ → Set (ℚ̄ ≃ₐ[ℚ] ℚ̄) := fun m ↦ (K.1.fixingSubgroup : Set (ℚ̄ ≃ₐ[ℚ] ℚ̄)) ∩
    {g | g.restrictNormal (rootsOfUnityField m) = layerSymbol K m c}
  have hcl : ∀ m, IsClosed (t m) := fun m ↦ K.1.fixingSubgroup_isClosed.inter
    (isClosed_setOf_restrictNormal_eq (layer m) _)
  have hne : ∀ m, (t m).Nonempty := fun m ↦ by
    obtain ⟨x, rfl⟩ := IdeleClassGroup.mk_surjective K.1 c
    obtain ⟨g, hg, h⟩ := exists_restrictNormal_eq_ideleSymbol K (layer m) x
    refine ⟨g, hg, ?_⟩
    change g.restrictNormal (rootsOfUnityField m) = _
    rw [layerSymbol_mk]
    exact h
  have hdir : Directed (· ⊇ ·) t := fun m n ↦ by
    refine ⟨m * n, fun g hg ↦ ⟨hg.1, ?_⟩, fun g hg ↦ ⟨hg.1, ?_⟩⟩
    · exact (agreesOn_cycSymbol_iff K m g c).1 ((agreesOn_cycSymbol_iff K _ g c).2 hg.2).of_mul
    · have h := (agreesOn_cycSymbol_iff K _ g c).2 hg.2
      rw [mul_comm] at h
      exact (agreesOn_cycSymbol_iff K n g c).1 h.of_mul
  obtain ⟨g, hg⟩ := IsCompact.nonempty_iInter_of_directed_nonempty_isCompact_isClosed t hdir hne
    (fun m ↦ (hcl m).isCompact) hcl
  rw [Set.mem_iInter] at hg
  exact ⟨g, (hg 1).1,
    cycRestrict_eq_of_forall_agreesOn fun m ↦ (agreesOn_cycSymbol_iff K m g c).2 (hg m).2⟩
end GroundTheory.Global.CyclotomicSymbol
