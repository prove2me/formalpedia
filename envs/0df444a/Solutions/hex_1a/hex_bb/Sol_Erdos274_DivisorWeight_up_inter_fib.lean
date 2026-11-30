-- Prove2me | solution 1 for Erdos274.DivisorWeight.up_inter_fib
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-11-27T14:26:44.66812+00:00
-- url     : https://prove2.me/submissions/42c31665-eabf-49eb-bf04-848c67f64813

module
public import Definitions.hex_c9.hex_eb.Def_Erdos274_KnownCases_Solvable_ApexCharging
public import Definitions.hex_3d.hex_8c.Def_Erdos274_KnownCases_Solvable_GeometricShadow_UpSet
public import Mathlib.Data.Nat.Totient
public import Definitions.hex_61.hex_1f.Def_Erdos274_KnownCases_Solvable_DivisorWeight
public import Theorems.hex_bb.hex_37.Thm_Erdos274_DivisorWeight_Smooth_of_dvd
public import Theorems.hex_38.hex_9f.Thm_Erdos274_DivisorWeight_vec_le_iff
public import Theorems.hex_9f.hex_13.Thm_Erdos274_ExpWeight_W_empty
public import Theorems.hex_d4.hex_d5.Thm_Erdos274_divisorClosure_empty
public import Theorems.hex_62.hex_ef.Thm_Erdos274_divisorClosure_singleton
public import Theorems.hex_a6.hex_9a.Thm_Erdos274_divisorMass_empty
public import Theorems.hex_af.hex_f9.Thm_Erdos274_divisorMass_singleton
public import Theorems.hex_d8.hex_d0.Thm_Erdos274_mass_empty
attribute [local simp] Erdos274.ExpWeight.W_empty
attribute [local simp] Erdos274.divisorClosure_empty
attribute [local simp] Erdos274.divisorClosure_singleton
attribute [local simp] Erdos274.divisorMass_empty
attribute [local simp] Erdos274.divisorMass_singleton
attribute [local simp] Erdos274.mass_empty



set_option autoImplicit true
@[expose] public section
public section
open Erdos274
open Erdos274.DivisorWeight
open Set ExpWeight ApexCharging GeometricShadow
open scoped ENNReal NNReal
variable {ι : Type*}
variable {q : ι → ℕ}
variable [Fintype ι]
namespace Erdos274.DivisorWeight
theorem _root_.solution {n e : ℕ} (hn : Smooth q n) (he : e ∣ n) (H : Finset ℕ)
    (hH : ∀ h ∈ H, h ∣ n) :
    up (H.image (vec q) : Set (ι → ℕ)) ∩ fib (vec q n) (vec q e) =
      if ∃ h ∈ H, h ∣ e then fib (vec q n) (vec q e) else ∅ := by
  classical
  have key : ∀ z ∈ fib (vec q n) (vec q e),
      z ∈ up (H.image (vec q) : Set (ι → ℕ)) ↔ ∃ h ∈ H, h ∣ e := by
    intro z hz
    simp only [up, SetLike.mem_coe, mem_upperClosure, Finset.coe_image, mem_image]
    constructor
    · rintro ⟨_, ⟨h, hh, rfl⟩, hle⟩
      refine ⟨h, hh, (vec_le_iff (hn.of_dvd (hH h hh)) (hn.of_dvd he).1).mp fun i ↦ ?_⟩
      have h1 : vec q h i ≤ z i := hle i
      have h2 : vec q h i ≤ vec q n i :=
        (vec_le_iff (hn.of_dvd (hH h hh)) hn.1).mpr (hH h hh) i
      have h3 : min (z i) (vec q n i) = vec q e i := hz i
      change vec q h i ≤ vec q e i
      omega
    · rintro ⟨h, hh, hhe⟩
      refine ⟨_, ⟨h, hh, rfl⟩, fun i ↦ ?_⟩
      have h1 : vec q h i ≤ vec q e i :=
        (vec_le_iff (hn.of_dvd (hH h hh)) (hn.of_dvd he).1).mpr hhe i
      have h3 : min (z i) (vec q n i) = vec q e i := hz i
      change vec q h i ≤ z i
      omega
  split_ifs with hP
  · exact inter_eq_right.mpr fun z hz ↦ (key z hz).mpr hP
  · exact eq_empty_of_forall_notMem fun z hz ↦ hP ((key z hz.2).mp hz.1)
end Erdos274.DivisorWeight
