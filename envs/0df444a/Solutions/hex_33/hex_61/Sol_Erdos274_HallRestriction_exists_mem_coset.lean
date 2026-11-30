-- Prove2me | solution 1 for Erdos274.HallRestriction.exists_mem_coset
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-11-27T14:29:47.663047+00:00
-- url     : https://prove2.me/submissions/850a6cfb-cfd4-4c23-9f9a-2202743dfe44

module
public import Definitions.hex_bf.hex_de.Def_Erdos274_ExactCovering_Counting_Volume
public import Definitions.hex_dc.hex_b0.Def_Erdos274_KnownCases_Solvable_OrbitUnionBound
public import Definitions.hex_26.hex_4f.Def_Erdos274_KnownCases_Solvable_HallRestriction
public import Theorems.hex_59.hex_90.Thm_Erdos274_HallRestriction_orbit_eq_univ_of_relIndex_eq_index
public import Theorems.hex_43.hex_13.Thm_Erdos274_Group_ExactCovering_cellEquiv_apply
public import Theorems.hex_d4.hex_d5.Thm_Erdos274_divisorClosure_empty
public import Theorems.hex_62.hex_ef.Thm_Erdos274_divisorClosure_singleton
public import Theorems.hex_a6.hex_9a.Thm_Erdos274_divisorMass_empty
public import Theorems.hex_af.hex_f9.Thm_Erdos274_divisorMass_singleton
public import Theorems.hex_d8.hex_d0.Thm_Erdos274_mass_empty
attribute [local simp] Erdos274.Group.ExactCovering.cellEquiv_apply
attribute [local simp] Erdos274.divisorClosure_empty
attribute [local simp] Erdos274.divisorClosure_singleton
attribute [local simp] Erdos274.divisorMass_empty
attribute [local simp] Erdos274.divisorMass_singleton
attribute [local simp] Erdos274.mass_empty



set_option autoImplicit true
@[expose] public section
public section
universe u v
open Erdos274
open Erdos274.HallRestriction
open MulAction Finset
open scoped Pointwise
variable {G : Type u} [Group G]
variable [Finite G]
namespace Erdos274.HallRestriction
theorem _root_.solution {K X : Subgroup G} (h : X.relIndex K = X.index) (g : G) :
    ∃ y : G, y ∈ K ∧ y ∈ g • (X : Set G) := by
  have hmem : ((g : G) : G ⧸ X) ∈ orbit K ((1 : G) : G ⧸ X) := by
    rw [orbit_eq_univ_of_relIndex_eq_index h]
    exact Set.mem_univ _
  obtain ⟨k, hk⟩ := hmem
  refine ⟨(k : G), k.2, ?_⟩
  rw [mem_leftCoset_iff]
  refine QuotientGroup.eq.mp ?_
  have : ((k : G) : G ⧸ X) = ((g : G) : G ⧸ X) := by
    have hk' : (k : G) • ((1 : G) : G ⧸ X) = ((g : G) : G ⧸ X) := hk
    simpa [MulAction.Quotient.smul_mk] using hk'
  exact this.symm
end Erdos274.HallRestriction
