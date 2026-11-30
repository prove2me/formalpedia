-- Prove2me | solution 1 for Erdos274.QuotientShadow.divisorMass_le_ncard_shadows
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-11-27T14:31:29.63844+00:00
-- url     : https://prove2.me/submissions/a57d0027-c6e8-433d-8c10-fcf858413b6f

module
public import Definitions.hex_dc.hex_90.Def_Erdos274_ExactCovering_Pieces
public import Definitions.hex_dc.hex_b0.Def_Erdos274_KnownCases_Solvable_OrbitUnionBound
public import Mathlib.GroupTheory.QuotientGroup.Basic
public import Mathlib.GroupTheory.Index
public import Definitions.hex_b6.hex_17.Def_Erdos274_KnownCases_Solvable_QuotientShadow_Basic
public import Theorems.hex_88.hex_7d.Thm_Erdos274_QuotientShadow_orbit_shK
public import Theorems.hex_d4.hex_d5.Thm_Erdos274_divisorClosure_empty
public import Theorems.hex_62.hex_ef.Thm_Erdos274_divisorClosure_singleton
public import Theorems.hex_a6.hex_9a.Thm_Erdos274_divisorMass_empty
public import Theorems.hex_af.hex_f9.Thm_Erdos274_divisorMass_singleton
public import Theorems.hex_d8.hex_d0.Thm_Erdos274_mass_empty
public import Theorems.hex_0f.hex_ed.Thm_Erdos274_mass_le_ncard_iUnion_orbit
public import Theorems.hex_4f.hex_27.Thm_Erdos274_mass_mono
public import Theorems.hex_fc.hex_e2.Thm_Subgroup_PrimeNormalChain_of_isSolvable
attribute [local simp] Erdos274.divisorClosure_empty
attribute [local simp] Erdos274.divisorClosure_singleton
attribute [local simp] Erdos274.divisorMass_empty
attribute [local simp] Erdos274.divisorMass_singleton
attribute [local simp] Erdos274.mass_empty



set_option autoImplicit true
@[expose] public section
public section
open Erdos274
open MulAction Finset
open scoped Pointwise
universe u v
open Erdos274.QuotientShadow
variable {G : Type u} [Group G] {ι : Type v} [Fintype ι]
variable [Fintype G] (C : Group.ExactCovering G ι) (F : Subgroup G)
variable [F.Normal]
namespace Erdos274.QuotientShadow
theorem _root_.solution [Group.IsSolvable G] (W : Finset ι) :
    divisorMass (W.image (sz C F)) ≤ (⋃ j ∈ W, shadow C F j).ncard := by
  classical
  let κ := {j // j ∈ W}
  let K : κ → Subgroup (G ⧸ F) := fun i ↦ shK C F i.1
  let ω : κ → G ⧸ F := fun i ↦ ((C.reps i.1 : G) : G ⧸ F)
  have hO := mass_le_ncard_iUnion_orbit (H := (⊤ : Subgroup (G ⧸ F)))
    (Subgroup.PrimeNormalChain.of_isSolvable (G ⧸ F)) κ ω K (fun _ ↦ le_top)
    (fun i x _ ↦ by
      have hst : stabilizer (G ⧸ F) x = ⊥ := by
        ext k
        simp
      rw [top_inf_eq, hst, Subgroup.card_bot]
      exact Nat.coprime_one_right _)
  have hD : divisorClosure (W.image (sz C F)) ⊆
      univ.biUnion fun i : κ ↦ ((orbit (K i) (ω i)).ncard).divisors := by
    intro d hd
    obtain ⟨t, ht, hdt⟩ := Finset.mem_biUnion.mp hd
    obtain ⟨j, hj, rfl⟩ := Finset.mem_image.mp ht
    refine Finset.mem_biUnion.mpr ⟨⟨j, hj⟩, Finset.mem_univ _, ?_⟩
    change d ∈ ((orbit (shK C F j) ((C.reps j : G) : G ⧸ F)).ncard).divisors
    rw [orbit_shK]
    exact hdt
  have hU : (⋃ i, orbit (K i) (ω i)) ⊆ ⋃ j ∈ W, shadow C F j := by
    intro δ hδ
    obtain ⟨i, hi⟩ := Set.mem_iUnion.mp hδ
    change δ ∈ orbit (shK C F i.1) ((C.reps i.1 : G) : G ⧸ F) at hi
    rw [orbit_shK] at hi
    exact Set.mem_iUnion₂.mpr ⟨i.1, i.2, hi⟩
  exact (mass_mono hD).trans (hO.trans (Set.ncard_le_ncard hU))
end Erdos274.QuotientShadow
