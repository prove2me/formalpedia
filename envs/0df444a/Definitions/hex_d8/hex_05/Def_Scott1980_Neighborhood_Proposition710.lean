-- Prove2me | Definitions.hex_d8.hex_05.Def_Scott1980_Neighborhood_Proposition710
-- name    : Scott1980_Neighborhood_Proposition710
-- status  : Definition
-- author  : @marwahaha
-- created : 2026-11-29T20:41:04.559671+00:00
-- url     : https://prove2.me/theorems/d805e533-477e-584b-ac50-f1faa285d13f
-- title:
--   Proposition710
-- statement:
--   Definitions and structural lemmas for Proposition710, from Lars Warren Ericson (catskillsresearch/scott1980; see pinned Apache-2.0 LICENSE, NOTICE, and formalization.yaml)'s pinned Scott 1981: Universality of the neighborhood system U (Theorem 8.8) development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/catskillsresearch/scott1980/blob/ef6c05671582b7883ecd40b7081b642ce5351963/Scott1980/Neighborhood/Proposition710.lean

import Definitions.hex_49.hex_e4.Def_Scott1980_Neighborhood_Definition71
import Definitions.hex_b1.hex_7a.Def_Scott1980_Neighborhood_Definition79
import Mathlib.Tactic
import Theorems.hex_39.hex_e3.Thm_Domain_Recursive_REPred_and
import Theorems.hex_18.hex_f1.Thm_Domain_Recursive_REPred_comp
import Theorems.hex_de.hex_eb.Thm_Domain_Recursive_REPred_of_iff
import Theorems.hex_ce.hex_87.Thm_Domain_Recursive_RecDecidable_and
import Theorems.hex_32.hex_59.Thm_Domain_Recursive_RecDecidable_comp
import Theorems.hex_c2.hex_b0.Thm_Domain_Recursive_RecDecidable_of_iff
import Theorems.hex_15.hex_d4.Thm_Domain_Recursive_decodeList_succ
import Theorems.hex_0d.hex_04.Thm_Domain_Recursive_decodeList_zero
import Theorems.hex_ba.hex_d1.Thm_Domain_Recursive_isOne_eq_one_iff
import Theorems.hex_c5.hex_b6.Thm_Domain_Recursive_isOne_le_one
import Theorems.hex_17.hex_85.Thm_Domain_Recursive_isOne_one
import Theorems.hex_8d.hex_3d.Thm_Domain_Recursive_isOne_zero
import Theorems.hex_94.hex_b1.Thm_Domain_Recursive_natEqChar_eq_one_iff
import Theorems.hex_ed.hex_53.Thm_Domain_Recursive_primrec_foldCode
import Theorems.hex_ae.hex_ef.Thm_Domain_Recursive_primrec_isOne
import Theorems.hex_9e.hex_37.Thm_Domain_Recursive_primrec_selectFn
import Theorems.hex_89.hex_81.Thm_Domain_Recursive_recDecidable_of_forall
import Theorems.hex_2e.hex_6c.Thm_P2M_Domain_Recursive_RecDecidable__bExistsList_f509c46221c0
import Theorems.hex_ee.hex_d5.Thm_P2M_Domain_Recursive_RecDecidable__bForallList_efa3844ecbd7
import Theorems.hex_e6.hex_85.Thm_P2M_Domain_Recursive_RecDecidable__swap_2f642359f928
import Theorems.hex_1f.hex_a2.Thm_P2M_Domain_Recursive_foldCode_eq__b041ea14caa0
import Theorems.hex_89.hex_50.Thm_P2M_Scott1980_Neighborhood_ApproximableMap__mem_toElementMap__b047a4182865
import Theorems.hex_19.hex_76.Thm_Scott1980_Neighborhood_ApproximableMap_comp_rel
import Theorems.hex_bb.hex_97.Thm_Scott1980_Neighborhood_ApproximableMap_ext
import Theorems.hex_74.hex_10.Thm_Scott1980_Neighborhood_ApproximableMap_idMap_rel
import Theorems.hex_3a.hex_38.Thm_Scott1980_Neighborhood_ApproximableMap_iterMap_succ
import Theorems.hex_5f.hex_44.Thm_Scott1980_Neighborhood_ApproximableMap_iterMap_zero
import Theorems.hex_fe.hex_9c.Thm_Scott1980_Neighborhood_ApproximableMap_mem_fixElement
import Theorems.hex_b2.hex_d7.Thm_Scott1980_Neighborhood_ApproximableMap_mem_toElementMap
import Theorems.hex_bf.hex_32.Thm_Scott1980_Neighborhood_ApproximableMap_toElementMap_idMap
import Theorems.hex_b1.hex_0f.Thm_Scott1980_Neighborhood_ComputablePresentation_incl_computable
import Theorems.hex_f6.hex_08.Thm_Scott1980_Neighborhood_Exercise722_capNonempty_iff_consistent
import Theorems.hex_f6.hex_35.Thm_Scott1980_Neighborhood_Exercise722_catEps_accept
import Theorems.hex_14.hex_50.Thm_Scott1980_Neighborhood_Exercise722_catEps_start
import Theorems.hex_6f.hex_ef.Thm_Scott1980_Neighborhood_Exercise722_catEps_step_inl_none
import Theorems.hex_f4.hex_6d.Thm_Scott1980_Neighborhood_Exercise722_catEps_step_inl_some
import Theorems.hex_57.hex_b3.Thm_Scott1980_Neighborhood_Exercise722_catEps_step_inr_none
import Theorems.hex_81.hex_62.Thm_Scott1980_Neighborhood_Exercise722_catEps_step_inr_some
import Theorems.hex_2b.hex_c6.Thm_Scott1980_Neighborhood_Exercise722_consistentB_iff
import Theorems.hex_47.hex_92.Thm_Scott1980_Neighborhood_Exercise722_denote_emptyExpr
import Theorems.hex_06.hex_0a.Thm_Scott1980_Neighborhood_Exercise722_sigmaDFA_accepts
import Theorems.hex_18.hex_d4.Thm_Scott1980_Neighborhood_Isomorphic_trans
import Theorems.hex_e6.hex_03.Thm_Scott1980_Neighborhood_NeighborhoodSystem_PDmem_empty
import Theorems.hex_9b.hex_70.Thm_Scott1980_Neighborhood_NeighborhoodSystem_PDmem_master
import Theorems.hex_9d.hex_68.Thm_Scott1980_Neighborhood_NeighborhoodSystem_PDmem_union
import Theorems.hex_7d.hex_a8.Thm_Scott1980_Neighborhood_NeighborhoodSystem_PDmem_upSet
import Theorems.hex_89.hex_2e.Thm_Scott1980_Neighborhood_NeighborhoodSystem_mem_PDunion
import Theorems.hex_27.hex_38.Thm_Scott1980_Neighborhood_NeighborhoodSystem_mem_principal
attribute [local simp] Domain.Recursive.isOne_one
attribute [local simp] Domain.Recursive.isOne_zero
attribute [local simp] Domain.Recursive.natEqChar_eq_one_iff
attribute [local simp] P2M_Scott1980_Neighborhood_ApproximableMap__mem_toElementMap__b047a4182865
attribute [local simp] Scott1980.Neighborhood.ApproximableMap.comp_rel
attribute [local simp] Scott1980.Neighborhood.ApproximableMap.idMap_rel
attribute [local simp] Scott1980.Neighborhood.ApproximableMap.iterMap_succ
attribute [local simp] Scott1980.Neighborhood.ApproximableMap.iterMap_zero
attribute [local simp] Scott1980.Neighborhood.ApproximableMap.mem_fixElement
attribute [local simp] Scott1980.Neighborhood.ApproximableMap.mem_toElementMap
attribute [local simp] Scott1980.Neighborhood.ApproximableMap.toElementMap_idMap
attribute [local simp] Scott1980.Neighborhood.Exercise722.capNonempty_iff_consistent
attribute [local simp] Scott1980.Neighborhood.Exercise722.catEps_accept
attribute [local simp] Scott1980.Neighborhood.Exercise722.catEps_start
attribute [local simp] Scott1980.Neighborhood.Exercise722.catEps_step_inl_none
attribute [local simp] Scott1980.Neighborhood.Exercise722.catEps_step_inl_some
attribute [local simp] Scott1980.Neighborhood.Exercise722.catEps_step_inr_none
attribute [local simp] Scott1980.Neighborhood.Exercise722.catEps_step_inr_some
attribute [local simp] Scott1980.Neighborhood.Exercise722.consistentB_iff
attribute [local simp] Scott1980.Neighborhood.Exercise722.denote_emptyExpr
attribute [local simp] Scott1980.Neighborhood.Exercise722.sigmaDFA_accepts
attribute [local simp] Scott1980.Neighborhood.NeighborhoodSystem.mem_principal


set_option autoImplicit true
namespace Scott1980.Neighborhood
open NeighborhoodSystem Domain.Recursive
namespace NeighborhoodSystem
variable {α : Type*} (V : NeighborhoodSystem α)
theorem upSetUnion_nil : (⋃ X ∈ ([] : List (Set α)), V.upSet X) = ∅ := by
  ext z
  rw [V.mem_PDunion]
  simp only [List.not_mem_nil, false_and, exists_false, Set.mem_empty_iff_false]
theorem upSetUnion_cons (Y : Set α) (L : List (Set α)) :
    (⋃ X ∈ (Y :: L), V.upSet X) = V.upSet Y ∪ ⋃ X ∈ L, V.upSet X := by
  ext z
  rw [Set.mem_union, V.mem_PDunion, V.mem_PDunion]
  constructor
  · rintro ⟨X, hX, hz⟩
    rcases List.mem_cons.mp hX with rfl | hX'
    · exact Or.inl hz
    · exact Or.inr ⟨X, hX', hz⟩
  · rintro (hz | ⟨X, hX, hz⟩)
    · exact ⟨Y, List.mem_cons.mpr (Or.inl rfl), hz⟩
    · exact ⟨X, List.mem_cons.mpr (Or.inr hX), hz⟩
theorem PDmem_upSet_inter {X Y : Set α} (hX : V.mem X) (hY : V.mem Y) :
    V.PDmem (V.upSet X ∩ V.upSet Y) := by
  rw [V.upSet_inter]
  by_cases h : V.mem (X ∩ Y)
  · exact V.PDmem_upSet h
  · have hempty : V.upSet (X ∩ Y) = ∅ := by
      ext Z
      simp only [mem_upSet, Set.mem_empty_iff_false, iff_false, not_and]
      intro hZmem hZsub
      exact h (V.inter_mem hX hY hZmem hZsub)
    rw [hempty]; exact V.PDmem_empty
theorem PDmem_upSet_inter_biUnion {X : Set α} (hX : V.mem X) :
    ∀ (L : List (Set α)), (∀ Y ∈ L, V.mem Y) → V.PDmem (V.upSet X ∩ ⋃ Y ∈ L, V.upSet Y) := by
  intro L
  induction L with
  | nil =>
    intro _
    rw [V.upSetUnion_nil, Set.inter_empty]
    exact V.PDmem_empty
  | cons Y L ih =>
    intro hL
    rw [V.upSetUnion_cons, Set.inter_union_distrib_left]
    exact V.PDmem_union (V.PDmem_upSet_inter hX (hL Y (List.mem_cons.mpr (Or.inl rfl))))
      (ih (fun Z hZ => hL Z (List.mem_cons.mpr (Or.inr hZ))))
theorem PDmem_biUnion_inter :
    ∀ (L₁ : List (Set α)), (∀ X ∈ L₁, V.mem X) → ∀ {W₂ : Set (Set α)}, V.PDmem W₂ →
      V.PDmem ((⋃ X ∈ L₁, V.upSet X) ∩ W₂) := by
  intro L₁
  induction L₁ with
  | nil =>
    intro _ W₂ _
    rw [V.upSetUnion_nil, Set.empty_inter]
    exact V.PDmem_empty
  | cons X L ih =>
    intro hL W₂ hW₂
    rw [V.upSetUnion_cons, Set.union_inter_distrib_right]
    refine V.PDmem_union ?_ (ih (fun Z hZ => hL Z (List.mem_cons.mpr (Or.inr hZ))) hW₂)
    obtain ⟨L₂, hL₂, rfl⟩ := hW₂
    exact V.PDmem_upSet_inter_biUnion (hL X (List.mem_cons.mpr (Or.inl rfl))) L₂ hL₂
theorem PDmem_inter {W₁ W₂ : Set (Set α)} (h₁ : V.PDmem W₁) (h₂ : V.PDmem W₂) :
    V.PDmem (W₁ ∩ W₂) := by
  obtain ⟨L₁, hL₁, rfl⟩ := h₁
  exact V.PDmem_biUnion_inter L₁ hL₁ h₂
abbrev PowerDomain : NeighborhoodSystem (Set α) where
  mem := V.PDmem
  master := V.upSet V.master
  master_nonempty := ⟨V.master, V.master_mem, subset_rfl⟩
  master_mem := V.PDmem_master
  inter_mem := fun h₁ h₂ _ _ => V.PDmem_inter h₁ h₂
  sub_master := by
    intro W hW
    obtain ⟨L, hL, rfl⟩ := hW
    intro Z hZ
    rw [V.mem_PDunion] at hZ
    obtain ⟨X, hX, hZmem, hZsub⟩ := hZ
    exact ⟨hZmem, hZsub.trans (V.sub_master (hL X hX))⟩
@[simp] theorem PowerDomain_mem {W : Set (Set α)} : V.PowerDomain.mem W ↔ V.PDmem W := Iff.rfl
@[simp] theorem PowerDomain_master : V.PowerDomain.master = V.upSet V.master := rfl
variable (P : ComputablePresentation V)
def UPX (l : List ℕ) : Set (Set α) := ⋃ b ∈ l, V.upSet (P.X b)
theorem UPX_def (l : List ℕ) : V.UPX P l = ⋃ b ∈ l, V.upSet (P.X b) := rfl
theorem mem_UPX {l : List ℕ} {z : Set α} :
    z ∈ V.UPX P l ↔ ∃ b ∈ l, z ∈ V.upSet (P.X b) := by
  simp only [UPX, Set.mem_iUnion, exists_prop]
theorem UPX_nil : V.UPX P [] = ∅ := by
  ext z
  rw [V.mem_UPX P]
  simp only [List.not_mem_nil, false_and, exists_false, Set.mem_empty_iff_false]
theorem UPX_cons (b : ℕ) (l : List ℕ) :
    V.UPX P (b :: l) = V.upSet (P.X b) ∪ V.UPX P l := by
  ext z
  rw [Set.mem_union, V.mem_UPX P, V.mem_UPX P]
  constructor
  · rintro ⟨c, hc, hz⟩
    rcases List.mem_cons.mp hc with rfl | hc'
    · exact Or.inl hz
    · exact Or.inr ⟨c, hc', hz⟩
  · rintro (hz | ⟨c, hc, hz⟩)
    · exact ⟨b, List.mem_cons.mpr (Or.inl rfl), hz⟩
    · exact ⟨c, List.mem_cons.mpr (Or.inr hc), hz⟩
def Ypd (c : ℕ) : Set (Set α) := V.UPX P (decodeList c)
theorem Ypd_def (c : ℕ) : V.Ypd P c = V.UPX P (decodeList c) := rfl
theorem mem_Ypd {c : ℕ} {z : Set α} :
    z ∈ V.Ypd P c ↔ ∃ a ∈ decodeList c, z ∈ V.upSet (P.X a) := V.mem_UPX P
theorem Ypd_zero : V.Ypd P 0 = ∅ := by rw [Ypd_def, decodeList_zero, V.UPX_nil P]
theorem Ypd_cons_code (v acc : ℕ) :
    V.Ypd P (Nat.pair v acc + 1) = V.upSet (P.X v) ∪ V.Ypd P acc := by
  rw [Ypd_def, decodeList_succ, unpair_pair_fst, unpair_pair_snd, V.UPX_cons P, ← V.Ypd_def P]
theorem Ypd_isPDmem (c : ℕ) : V.PDmem (V.Ypd P c) := by
  refine ⟨(decodeList c).map P.X, ?_, ?_⟩
  · intro X hX
    obtain ⟨a, _, rfl⟩ := List.mem_map.mp hX
    exact P.mem_X a
  · ext z
    rw [V.mem_Ypd P, V.mem_PDunion]
    constructor
    · rintro ⟨a, ha, hz⟩; exact ⟨P.X a, List.mem_map.mpr ⟨a, ha, rfl⟩, hz⟩
    · rintro ⟨X, hX, hz⟩
      obtain ⟨a, ha, rfl⟩ := List.mem_map.mp hX
      exact ⟨a, ha, hz⟩
theorem PDmem_exists_Ypd_aux :
    ∀ (L : List (Set α)), (∀ X ∈ L, V.mem X) → ∃ c, V.Ypd P c = ⋃ X ∈ L, V.upSet X := by
  intro L
  induction L with
  | nil => intro _; exact ⟨0, by rw [V.Ypd_zero P, V.upSetUnion_nil]⟩
  | cons X L ih =>
    intro hL
    obtain ⟨n, hn⟩ := P.surj (hL X (List.mem_cons.mpr (Or.inl rfl)))
    obtain ⟨c', hc'⟩ := ih (fun Y hY => hL Y (List.mem_cons.mpr (Or.inr hY)))
    exact ⟨Nat.pair n c' + 1, by rw [V.Ypd_cons_code P, hn, hc', V.upSetUnion_cons]⟩
theorem PDmem_exists_Ypd {W : Set (Set α)} (hW : V.PDmem W) : ∃ c, V.Ypd P c = W := by
  obtain ⟨L, hL, rfl⟩ := hW
  exact V.PDmem_exists_Ypd_aux P L hL
theorem upSet_subset_Ypd_iff {a k : ℕ} :
    V.upSet (P.X a) ⊆ V.Ypd P k ↔ ∃ b ∈ decodeList k, P.X a ⊆ P.X b := by
  constructor
  · intro h
    have hmem : P.X a ∈ V.Ypd P k := h ⟨P.mem_X a, subset_rfl⟩
    obtain ⟨b, hb, hPab⟩ := (V.mem_Ypd P).mp hmem
    exact ⟨b, hb, hPab.2⟩
  · rintro ⟨b, hb, hab⟩ z hz
    exact (V.mem_Ypd P).mpr ⟨b, hb, hz.1, hz.2.trans hab⟩
theorem Ypd_subset_iff {c k : ℕ} :
    V.Ypd P c ⊆ V.Ypd P k ↔ ∀ a ∈ decodeList c, ∃ b ∈ decodeList k, P.X a ⊆ P.X b := by
  rw [Ypd_def, UPX_def, Set.iUnion₂_subset_iff]
  constructor
  · intro h a ha; exact (V.upSet_subset_Ypd_iff P).mp (h a ha)
  · intro h a ha; exact (V.upSet_subset_Ypd_iff P).mpr (h a ha)
theorem Ypd_eq_iff {c k : ℕ} :
    V.Ypd P c = V.Ypd P k ↔
      (∀ a ∈ decodeList c, ∃ b ∈ decodeList k, P.X a ⊆ P.X b) ∧
      (∀ b ∈ decodeList k, ∃ a ∈ decodeList c, P.X b ⊆ P.X a) := by
  rw [Set.Subset.antisymm_iff, V.Ypd_subset_iff P, V.Ypd_subset_iff P]
theorem subCode_computable :
    RecDecidable₂ (fun c k => ∀ a ∈ decodeList c, ∃ b ∈ decodeList k, P.X a ⊆ P.X b) := by
  have hinner : RecDecidable₂ (fun k a => ∃ b ∈ decodeList k, P.X a ⊆ P.X b) :=
    P.incl_computable.swap.bExistsList
  exact hinner.swap.bForallList
theorem eqCode_computable : RecDecidable₂ (fun c k => V.Ypd P c = V.Ypd P k) := by
  have h := (V.subCode_computable P).and (V.subCode_computable P).swap
  refine RecDecidable.of_iff (fun t => ?_) h
  exact V.Ypd_eq_iff P
def innerInterStp (cons : ℕ → ℕ) (w : ℕ) : ℕ :=
  selectFn (isOne (cons (Nat.pair w.unpair.2.unpair.2 w.unpair.1)))
    (Nat.pair (P.inter w.unpair.2.unpair.2 w.unpair.1) w.unpair.2.unpair.1 + 1)
    w.unpair.2.unpair.1
theorem innerInterStp_eq (cons : ℕ → ℕ) (a acc b : ℕ) :
    V.innerInterStp P cons (Nat.pair b (Nat.pair acc a))
      = selectFn (isOne (cons (Nat.pair a b))) (Nat.pair (P.inter a b) acc + 1) acc := by
  unfold innerInterStp; simp only [unpair_pair_fst, unpair_pair_snd]
def innerInterCode (cons : ℕ → ℕ) (a acc m : ℕ) : ℕ := foldCode (V.innerInterStp P cons) a acc m
theorem innerInterCode_eq (cons : ℕ → ℕ) (a acc m : ℕ) :
    V.innerInterCode P cons a acc m
      = List.foldl (fun acc b => selectFn (isOne (cons (Nat.pair a b)))
          (Nat.pair (P.inter a b) acc + 1) acc) acc (decodeList m) := by
  have hf : (fun (acc x : ℕ) => V.innerInterStp P cons (Nat.pair x (Nat.pair acc a)))
      = (fun acc b => selectFn (isOne (cons (Nat.pair a b))) (Nat.pair (P.inter a b) acc + 1) acc) := by
    funext acc b; exact V.innerInterStp_eq P cons a acc b
  unfold innerInterCode; rw [foldCode_eq', hf]
def outerInterStp (cons : ℕ → ℕ) (w : ℕ) : ℕ :=
  V.innerInterCode P cons w.unpair.1 w.unpair.2.unpair.1 w.unpair.2.unpair.2
theorem outerInterStp_eq (cons : ℕ → ℕ) (a acc m : ℕ) :
    V.outerInterStp P cons (Nat.pair a (Nat.pair acc m)) = V.innerInterCode P cons a acc m := by
  unfold outerInterStp; simp only [unpair_pair_fst, unpair_pair_snd]
def interCode (cons : ℕ → ℕ) (n m : ℕ) : ℕ := foldCode (V.outerInterStp P cons) m 0 n
theorem interCode_eq (cons : ℕ → ℕ) (n m : ℕ) :
    V.interCode P cons n m
      = List.foldl (fun acc a => V.innerInterCode P cons a acc m) 0 (decodeList n) := by
  have hf : (fun (acc x : ℕ) => V.outerInterStp P cons (Nat.pair x (Nat.pair acc m)))
      = (fun acc a => V.innerInterCode P cons a acc m) := by
    funext acc a; exact V.outerInterStp_eq P cons a acc m
  unfold interCode; rw [foldCode_eq', hf]
theorem upSet_inter_eq_empty_of_not_cons {a b : ℕ}
    (h : ¬ ∃ k, P.X k ⊆ P.X a ∩ P.X b) :
    V.upSet (P.X a) ∩ V.upSet (P.X b) = ∅ := by
  rw [V.upSet_inter]
  ext Z
  simp only [mem_upSet, Set.mem_empty_iff_false, iff_false, not_and]
  intro hZmem hZsub
  obtain ⟨n, hn⟩ := P.surj hZmem
  exact h ⟨n, by rw [hn]; exact hZsub⟩
theorem Ypd_innerstep (cons : ℕ → ℕ) {a b : ℕ}
    (hcons : cons (Nat.pair a b) = 1 ↔ ∃ k, P.X k ⊆ P.X a ∩ P.X b) (acc : ℕ) :
    V.Ypd P (selectFn (isOne (cons (Nat.pair a b))) (Nat.pair (P.inter a b) acc + 1) acc)
      = V.Ypd P acc ∪ (V.upSet (P.X a) ∩ V.upSet (P.X b)) := by
  by_cases h : cons (Nat.pair a b) = 1
  · rw [(isOne_eq_one_iff _).mpr h, selectFn_one, V.Ypd_cons_code P]
    have hXeq : P.X (P.inter a b) = P.X a ∩ P.X b := P.inter_spec (hcons.mp h)
    rw [hXeq, ← V.upSet_inter, Set.union_comm]
  · have hisz : isOne (cons (Nat.pair a b)) = 0 := by
      have hle := isOne_le_one (cons (Nat.pair a b))
      rcases (show isOne (cons (Nat.pair a b)) = 0 ∨ isOne (cons (Nat.pair a b)) = 1 by omega)
        with h0 | h1
      · exact h0
      · exact absurd ((isOne_eq_one_iff _).mp h1) h
    rw [hisz, selectFn_zero,
      V.upSet_inter_eq_empty_of_not_cons P (fun hk => h (hcons.mpr hk)), Set.union_empty]
theorem Ypd_innerfoldl (cons : ℕ → ℕ) (a : ℕ)
    (hcons : ∀ b, cons (Nat.pair a b) = 1 ↔ ∃ k, P.X k ⊆ P.X a ∩ P.X b) :
    ∀ (bs : List ℕ) (acc : ℕ),
      V.Ypd P (List.foldl (fun acc b => selectFn (isOne (cons (Nat.pair a b)))
          (Nat.pair (P.inter a b) acc + 1) acc) acc bs)
        = V.Ypd P acc ∪ (V.upSet (P.X a) ∩ V.UPX P bs) := by
  intro bs
  induction bs with
  | nil => intro acc; rw [List.foldl_nil, V.UPX_nil P, Set.inter_empty, Set.union_empty]
  | cons b bs ih =>
    intro acc
    rw [List.foldl_cons, ih, V.Ypd_innerstep P cons (hcons b), V.UPX_cons P,
      Set.inter_union_distrib_left, Set.union_assoc]
theorem Ypd_innerInterCode (cons : ℕ → ℕ) (a acc m : ℕ)
    (hcons : ∀ b, cons (Nat.pair a b) = 1 ↔ ∃ k, P.X k ⊆ P.X a ∩ P.X b) :
    V.Ypd P (V.innerInterCode P cons a acc m)
      = V.Ypd P acc ∪ (V.upSet (P.X a) ∩ V.Ypd P m) := by
  rw [V.innerInterCode_eq P, V.Ypd_innerfoldl P cons a hcons (decodeList m) acc, ← V.Ypd_def P]
theorem Ypd_outerfoldl (cons : ℕ → ℕ) (m : ℕ)
    (hcons : ∀ a b, cons (Nat.pair a b) = 1 ↔ ∃ k, P.X k ⊆ P.X a ∩ P.X b) :
    ∀ (as : List ℕ) (acc : ℕ),
      V.Ypd P (List.foldl (fun acc a => V.innerInterCode P cons a acc m) acc as)
        = V.Ypd P acc ∪ (V.UPX P as ∩ V.Ypd P m) := by
  intro as
  induction as with
  | nil => intro acc; rw [List.foldl_nil, V.UPX_nil P, Set.empty_inter, Set.union_empty]
  | cons a as ih =>
    intro acc
    rw [List.foldl_cons, ih, V.Ypd_innerInterCode P cons a acc m (hcons a), V.UPX_cons P,
      Set.union_inter_distrib_right, Set.union_assoc]
theorem Ypd_interCode (cons : ℕ → ℕ) (n m : ℕ)
    (hcons : ∀ a b, cons (Nat.pair a b) = 1 ↔ ∃ k, P.X k ⊆ P.X a ∩ P.X b) :
    V.Ypd P (V.interCode P cons n m) = V.Ypd P n ∩ V.Ypd P m := by
  rw [V.interCode_eq P, V.Ypd_outerfoldl P cons m hcons (decodeList n) 0, V.Ypd_zero P,
    Set.empty_union, ← V.Ypd_def P]
theorem primrec_innerInterStp (cons : ℕ → ℕ) (hconsp : Nat.Primrec cons) :
    Nat.Primrec (V.innerInterStp P cons) := by
  have h1 : Nat.Primrec (fun w : ℕ => w.unpair.1) := Nat.Primrec.left
  have hacc : Nat.Primrec (fun w : ℕ => w.unpair.2.unpair.1) :=
    Nat.Primrec.left.comp Nat.Primrec.right
  have ha : Nat.Primrec (fun w : ℕ => w.unpair.2.unpair.2) :=
    Nat.Primrec.right.comp Nat.Primrec.right
  have hpair_ab : Nat.Primrec (fun w : ℕ => Nat.pair w.unpair.2.unpair.2 w.unpair.1) := ha.pair h1
  have hcons_ab : Nat.Primrec (fun w : ℕ => cons (Nat.pair w.unpair.2.unpair.2 w.unpair.1)) :=
    hconsp.comp hpair_ab
  have hinter_ab : Nat.Primrec (fun w : ℕ => P.inter w.unpair.2.unpair.2 w.unpair.1) :=
    (P.inter_primrec.comp hpair_ab).of_eq (fun w => by simp only [unpair_pair_fst, unpair_pair_snd])
  have hprepend : Nat.Primrec
      (fun w : ℕ => Nat.pair (P.inter w.unpair.2.unpair.2 w.unpair.1) w.unpair.2.unpair.1 + 1) :=
    Nat.Primrec.succ.comp (hinter_ab.pair hacc)
  exact (primrec_selectFn (primrec_isOne.comp hcons_ab) hprepend hacc).of_eq (fun _ => rfl)
theorem primrec_outerInterStp (cons : ℕ → ℕ) (hconsp : Nat.Primrec cons) :
    Nat.Primrec (V.outerInterStp P cons) :=
  (primrec_foldCode (V.primrec_innerInterStp P cons hconsp) Nat.Primrec.left
    (Nat.Primrec.left.comp Nat.Primrec.right) (Nat.Primrec.right.comp Nat.Primrec.right)).of_eq
    (fun _ => rfl)
theorem primrec_interCode (cons : ℕ → ℕ) (hconsp : Nat.Primrec cons) :
    Nat.Primrec (fun t => V.interCode P cons t.unpair.1 t.unpair.2) :=
  (primrec_foldCode (V.primrec_outerInterStp P cons hconsp) Nat.Primrec.right
    (Nat.Primrec.const 0) Nat.Primrec.left).of_eq (fun _ => rfl)
theorem Ypd_interEq_computable (cons : ℕ → ℕ) (hconsp : Nat.Primrec cons)
    (hcons : ∀ a b, cons (Nat.pair a b) = 1 ↔ ∃ k, P.X k ⊆ P.X a ∩ P.X b) :
    RecDecidable₃ (fun n m k => V.Ypd P n ∩ V.Ypd P m = V.Ypd P k) := by
  have hic : Nat.Primrec (fun t => V.interCode P cons t.unpair.1 t.unpair.2.unpair.1) :=
    ((V.primrec_interCode P cons hconsp).comp
      (Nat.Primrec.left.pair (Nat.Primrec.left.comp Nat.Primrec.right))).of_eq
      (fun t => by simp only [unpair_pair_fst, unpair_pair_snd])
  have hg : Nat.Primrec
      (fun t => Nat.pair (V.interCode P cons t.unpair.1 t.unpair.2.unpair.1) t.unpair.2.unpair.2) :=
    hic.pair (Nat.Primrec.right.comp Nat.Primrec.right)
  refine RecDecidable.of_iff (fun t => ?_) ((V.eqCode_computable P).comp hg)
  simp only [unpair_pair_fst, unpair_pair_snd]
  rw [V.Ypd_interCode P cons t.unpair.1 t.unpair.2.unpair.1 hcons]
def PDPresentation (cons : ℕ → ℕ) (hconsp : Nat.Primrec cons)
    (hcons : ∀ a b, cons (Nat.pair a b) = 1 ↔ ∃ k, P.X k ⊆ P.X a ∩ P.X b) :
    ComputablePresentation V.PowerDomain where
  X := V.Ypd P
  mem_X := fun c => V.Ypd_isPDmem P c
  surj := fun hW => V.PDmem_exists_Ypd P hW
  interEq_computable := V.Ypd_interEq_computable P cons hconsp hcons
  cons_computable :=
    recDecidable_of_forall (fun t => ⟨0, by rw [V.Ypd_zero P]; exact Set.empty_subset _⟩)
  inter := V.interCode P cons
  inter_primrec := V.primrec_interCode P cons hconsp
  inter_spec := fun _ => V.Ypd_interCode P cons _ _ hcons
  masterIdx := Nat.pair P.masterIdx 0 + 1
  masterIdx_spec := by
    show V.Ypd P (Nat.pair P.masterIdx 0 + 1) = V.PowerDomain.master
    rw [V.Ypd_cons_code P, V.Ypd_zero P, Set.union_empty, P.masterIdx_spec, PowerDomain_master]
end NeighborhoodSystem
end Scott1980.Neighborhood


