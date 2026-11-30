-- Prove2me | solution 1 for Erdos274.SevenJoin.injOn_vec_head_add_vec_loc
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-11-27T14:30:21.986116+00:00
-- url     : https://prove2.me/submissions/5de8e6ba-2e62-445b-899a-b407fda88484

module
public import Definitions.hex_61.hex_1f.Def_Erdos274_KnownCases_Solvable_DivisorWeight
public import Definitions.hex_b6.hex_17.Def_Erdos274_KnownCases_Solvable_QuotientShadow_Basic
public import Mathlib.Algebra.BigOperators.Field
public import Definitions.hex_f5.hex_8a.Def_Erdos274_KnownCases_Solvable_CoveringWeights
public import Theorems.hex_64.hex_84.Thm_Erdos274_SevenJoin_vec_head_add_vec_loc
public import Theorems.hex_bb.hex_37.Thm_Erdos274_DivisorWeight_Smooth_of_dvd
public import Theorems.hex_31.hex_28.Thm_Erdos274_DivisorWeight_vec_injOn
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
open Erdos274.SevenJoin
open Set QuotientShadow ExpWeight ApexCharging DivisorWeight
open scoped ENNReal NNReal Pointwise
universe u v
variable {G : Type u} [Group G] [Fintype G] {κ : Type v} [Fintype κ]
  (C : Group.ExactCovering G κ) (F : Subgroup G) [F.Normal]
  {ι : Type*} {q : ι → ℕ}
variable (hq : ∀ i, (q i).Prime) (hqi : Function.Injective q)
include hq hqi
namespace Erdos274.SevenJoin
theorem _root_.solution [Finite ι] (hsm : Smooth q (Nat.card G)) {J : Set κ}
    (hdist : Set.InjOn (fun j ↦ (C.parts j).index) J) :
    Set.InjOn (fun j ↦ vec q (head C F j) + vec q (loc C F j)) J := by
  intro a ha b hb h
  simp only [vec_head_add_vec_loc C F hsm] at h
  exact hdist ha hb (vec_injOn hq hqi (hsm.of_dvd (C.parts a).index_dvd_card)
    (hsm.of_dvd (C.parts b).index_dvd_card) h)
end Erdos274.SevenJoin
