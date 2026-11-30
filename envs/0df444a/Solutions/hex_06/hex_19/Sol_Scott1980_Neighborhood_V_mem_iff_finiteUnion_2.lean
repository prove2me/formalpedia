-- Prove2me | solution 2 for Scott1980.Neighborhood.V_mem_iff_finiteUnion
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-11-30T00:12:53.314406+00:00
-- url     : https://prove2.me/submissions/e2921565-1332-4928-8eb0-009e4ae45c72

import Definitions.hex_41.hex_25.Def_Scott1980_Neighborhood_Definition87
import Definitions.hex_ab.hex_ed.Def_Scott1980_Neighborhood_Theorem85
import Mathlib.Data.Nat.BitIndices
import Mathlib.Data.Nat.Bitwise
import Mathlib.Combinatorics.Colex
import Definitions.hex_a1.hex_53.Def_Scott1980_Neighborhood_Exercise812
import Theorems.hex_94.hex_b3.Thm_Scott1980_Neighborhood_affine_nonempty
import Theorems.hex_9d.hex_0b.Thm_Scott1980_Neighborhood_affine_eq_levelSet
import Theorems.hex_19.hex_78.Thm_Scott1980_Neighborhood_levelSet_eq_biUnion
import Theorems.hex_11.hex_ae.Thm_Scott1980_Neighborhood_V_iUnion_mem
import Theorems.hex_89.hex_50.Thm_P2M_Scott1980_Neighborhood_ApproximableMap__mem_toElementMap__b047a4182865
import Theorems.hex_19.hex_76.Thm_Scott1980_Neighborhood_ApproximableMap_comp_rel
import Theorems.hex_bb.hex_97.Thm_Scott1980_Neighborhood_ApproximableMap_ext
import Theorems.hex_74.hex_10.Thm_Scott1980_Neighborhood_ApproximableMap_idMap_rel
import Theorems.hex_b2.hex_d7.Thm_Scott1980_Neighborhood_ApproximableMap_mem_toElementMap
import Theorems.hex_bf.hex_32.Thm_Scott1980_Neighborhood_ApproximableMap_toElementMap_idMap
import Theorems.hex_9e.hex_f0.Thm_Scott1980_Neighborhood_NeighborhoodSystem_ext
import Theorems.hex_27.hex_38.Thm_Scott1980_Neighborhood_NeighborhoodSystem_mem_principal
import Theorems.hex_4e.hex_6a.Thm_Scott1980_Neighborhood_fixedNbhd_mem
import Theorems.hex_4e.hex_86.Thm_Scott1980_Neighborhood_isRetraction_idMap
import Theorems.hex_59.hex_4e.Thm_Scott1980_Neighborhood_toElementMap_sectionMap_principal
attribute [local simp] P2M_Scott1980_Neighborhood_ApproximableMap__mem_toElementMap__b047a4182865
attribute [local simp] Scott1980.Neighborhood.ApproximableMap.comp_rel
attribute [local simp] Scott1980.Neighborhood.ApproximableMap.idMap_rel
attribute [local simp] Scott1980.Neighborhood.ApproximableMap.mem_toElementMap
attribute [local simp] Scott1980.Neighborhood.ApproximableMap.toElementMap_idMap
attribute [local simp] Scott1980.Neighborhood.NeighborhoodSystem.mem_principal
attribute [local simp] Scott1980.Neighborhood.fixedNbhd_mem
attribute [local simp] Scott1980.Neighborhood.isRetraction_idMap
attribute [local simp] Scott1980.Neighborhood.toElementMap_sectionMap_principal



set_option autoImplicit true
open Scott1980 Scott1980.Neighborhood
open NeighborhoodSystem
namespace Scott1980.Neighborhood
theorem _root_.solution {X : Set ℕ} :
    V.mem X ↔
      ∃ F : Finset (ℕ × ℕ), (∀ p ∈ F, p.2 < 2 ^ p.1) ∧ X = ⋃ p ∈ F, affine p.1 p.2 ∧ X.Nonempty := by
  constructor
  · rintro ⟨k, m, rfl, hne⟩
    refine ⟨(Finset.range (2 ^ k)).filter (fun ℓ => m.testBit ℓ) |>.image (fun ℓ => (k, ℓ)), ?_, ?_, hne⟩
    · rintro ⟨k', ℓ⟩ hp
      obtain ⟨ℓ', hℓ', heq⟩ := Finset.mem_image.mp hp
      obtain ⟨hlt, -⟩ := Finset.mem_filter.mp hℓ'
      simp only [Finset.mem_range] at hlt
      obtain ⟨rfl, rfl⟩ := Prod.mk.injEq .. ▸ heq
      exact hlt
    · rw [levelSet_eq_biUnion]
      ext n
      simp only [Set.mem_iUnion, Finset.mem_image, Finset.mem_filter, Finset.mem_range,
        exists_prop, exists_exists_and_eq_and]
  · rintro ⟨F, hbound, rfl, hne⟩
    have hf : ∀ p : F, affine p.1.1 p.1.2 = ∅ ∨ V.mem (affine p.1.1 p.1.2) :=
      fun ⟨p, hp⟩ => Or.inr ⟨p.1, 2 ^ p.2, affine_eq_levelSet p.1 p.2,
        affine_eq_levelSet p.1 p.2 ▸ affine_nonempty (hbound p hp)⟩
    have hrw : (⋃ p ∈ F, affine p.1 p.2) = ⋃ p : F, affine p.1.1 p.1.2 := by
      ext n; simp only [Set.mem_iUnion, exists_prop, Subtype.exists]
    rw [hrw] at hne ⊢
    exact V_iUnion_mem hf hne
end Scott1980.Neighborhood
