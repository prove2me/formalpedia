-- Prove2me | Definitions.hex_33.hex_a7.Def_Scott1980_Neighborhood_Theorem75
-- name    : Scott1980_Neighborhood_Theorem75
-- status  : Definition
-- author  : @marwahaha
-- created : 2026-11-29T21:06:43.3327+00:00
-- url     : https://prove2.me/theorems/33a77280-9abb-5fc4-80ab-ea8382b3b1e4
-- title:
--   Theorem75
-- statement:
--   Definitions and structural lemmas for Theorem75, from Lars Warren Ericson (catskillsresearch/scott1980; see pinned Apache-2.0 LICENSE, NOTICE, and formalization.yaml)'s pinned Scott 1981: Universality of the neighborhood system U (Theorem 8.8) development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/catskillsresearch/scott1980/blob/ef6c05671582b7883ecd40b7081b642ce5351963/Scott1980/Neighborhood/Theorem75.lean

import Definitions.hex_33.hex_ce.Def_Scott1980_Neighborhood_FunctionSpace
import Definitions.hex_47.hex_68.Def_Scott1980_Neighborhood_Definition72
import Definitions.hex_f7.hex_08.Def_Scott1980_Neighborhood_Theorem74
import Theorems.hex_18.hex_f1.Thm_Domain_Recursive_REPred_comp
import Theorems.hex_32.hex_59.Thm_Domain_Recursive_RecDecidable_comp
import Theorems.hex_1e.hex_48.Thm_Domain_Recursive_RecDecidable_em
import Theorems.hex_a4.hex_d1.Thm_Domain_Recursive_decodeList_encodeList
import Theorems.hex_15.hex_d4.Thm_Domain_Recursive_decodeList_succ
import Theorems.hex_0d.hex_04.Thm_Domain_Recursive_decodeList_zero
import Theorems.hex_ba.hex_d1.Thm_Domain_Recursive_isOne_eq_one_iff
import Theorems.hex_c5.hex_b6.Thm_Domain_Recursive_isOne_le_one
import Theorems.hex_17.hex_85.Thm_Domain_Recursive_isOne_one
import Theorems.hex_8d.hex_3d.Thm_Domain_Recursive_isOne_zero
import Theorems.hex_94.hex_b1.Thm_Domain_Recursive_natEqChar_eq_one_iff
import Theorems.hex_35.hex_51.Thm_Domain_Recursive_nat_mul_eq_one
import Theorems.hex_ed.hex_53.Thm_Domain_Recursive_primrec_foldCode
import Theorems.hex_59.hex_12.Thm_Domain_Recursive_primrec_id
import Theorems.hex_69.hex_6d.Thm_Domain_Recursive_primrec_interEqChar
import Theorems.hex_ae.hex_ef.Thm_Domain_Recursive_primrec_isOne
import Theorems.hex_9e.hex_37.Thm_Domain_Recursive_primrec_selectFn
import Theorems.hex_1f.hex_a2.Thm_P2M_Domain_Recursive_foldCode_eq__b041ea14caa0
import Theorems.hex_a0.hex_68.Thm_P2M_Domain_Recursive_primrec_add__cbf6235daee9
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
import Theorems.hex_7c.hex_d8.Thm_Scott1980_Neighborhood_Isomorphic_symm
import Theorems.hex_27.hex_38.Thm_Scott1980_Neighborhood_NeighborhoodSystem_mem_principal
import Theorems.hex_08.hex_3c.Thm_Scott1980_Neighborhood_leastMap_mem_stepFun
import Theorems.hex_a3.hex_e0.Thm_Scott1980_Neighborhood_sumPresentation_X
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
attribute [local simp] Scott1980.Neighborhood.sumPresentation_X


set_option autoImplicit true
namespace Scott1980.Neighborhood
open NeighborhoodSystem Domain.Recursive ApproximableMap
variable {α β γ : Type*} {V₀ : NeighborhoodSystem α} {V₁ : NeighborhoodSystem β}
def interList (base : Set β) : List (Set β) → Set β
  | [] => base
  | Y :: M => Y ∩ interList base M
@[simp] theorem interList_nil (base : Set β) : interList base [] = base := rfl
variable (P₀ : ComputablePresentation V₀) (P₁ : ComputablePresentation V₁)
def funPair (e : ℕ) : Set α × Set β := (P₀.X e.unpair.1, P₁.X e.unpair.2)
@[simp] theorem funPair_fst (e : ℕ) : (funPair P₀ P₁ e).1 = P₀.X e.unpair.1 := rfl
@[simp] theorem funPair_snd (e : ℕ) : (funPair P₀ P₁ e).2 = P₁.X e.unpair.2 := rfl
def funListOf (el : List ℕ) : List (Set α × Set β) := el.map (funPair P₀ P₁)
theorem funListOf_valid (el : List ℕ) :
    ∀ p ∈ funListOf P₀ P₁ el, V₀.mem p.1 ∧ V₁.mem p.2 := by
  intro p hp
  rw [funListOf, List.mem_map] at hp
  obtain ⟨e, _, rfl⟩ := hp
  exact ⟨P₀.mem_X _, P₁.mem_X _⟩
section ConsChain
variable {V : NeighborhoodSystem α} (P : ComputablePresentation V)
def interFrom (A : Set α) : List ℕ → Set α
  | [] => A
  | j :: js => interFrom (A ∩ P.X j) js
def idxchain (js : List ℕ) : ℕ := js.foldl (fun acc j => P.inter acc j) P.masterIdx
end ConsChain
def bitSelect : List ℕ → ℕ → List ℕ
  | [], _ => []
  | e :: L, b => if b % 2 = 1 then e :: bitSelect L (b / 2) else bitSelect L (b / 2)
@[simp] theorem bitSelect_nil (b : ℕ) : bitSelect [] b = [] := rfl
section ConsFold
variable {V : NeighborhoodSystem α} (P : ComputablePresentation V)
def consUpd (projFn fc : ℕ → ℕ) (s x : ℕ) : ℕ :=
  selectFn (s.unpair.1 % 2)
    (Nat.pair (s.unpair.1 / 2)
      (Nat.pair (P.inter s.unpair.2.unpair.1 (projFn x))
        (selectFn s.unpair.2.unpair.2 (isOne (fc (Nat.pair s.unpair.2.unpair.1 (projFn x)))) 0)))
    (Nat.pair (s.unpair.1 / 2) (Nat.pair s.unpair.2.unpair.1 s.unpair.2.unpair.2))
def consStp (projFn fc : ℕ → ℕ) (w : ℕ) : ℕ :=
  consUpd P projFn fc w.unpair.2.unpair.1 w.unpair.1
def consCharAt (projFn fc : ℕ → ℕ) (w : ℕ) : ℕ :=
  (foldCode (consStp P projFn fc) 0 (Nat.pair w.unpair.1 (Nat.pair P.masterIdx 1))
    w.unpair.2).unpair.2.unpair.2
end ConsFold
def appendStep (acc x : ℕ) : ℕ := Nat.pair x acc + 1
def appendStp (w : ℕ) : ℕ := appendStep w.unpair.2.unpair.1 w.unpair.1
theorem appendStp_eq (x acc : ℕ) : appendStp (Nat.pair x (Nat.pair acc 0)) = appendStep acc x := by
  unfold appendStp; simp only [unpair_pair_fst, unpair_pair_snd]
theorem decodeList_appendStep (acc x : ℕ) :
    decodeList (appendStep acc x) = x :: decodeList acc := by
  unfold appendStep; rw [decodeList_succ, unpair_pair_fst, unpair_pair_snd]
theorem decodeList_foldl_appendStp (el : List ℕ) (acc : ℕ) :
    decodeList (List.foldl (fun acc x => appendStp (Nat.pair x (Nat.pair acc 0))) acc el)
      = el.reverse ++ decodeList acc := by
  induction el generalizing acc with
  | nil => simp
  | cons e el ih =>
    rw [List.foldl_cons, ih, appendStp_eq, decodeList_appendStep, List.reverse_cons,
      List.append_assoc, List.singleton_append]
def appendCode (a b : ℕ) : ℕ := foldCode appendStp 0 a b
theorem decodeList_appendCode (a b : ℕ) :
    decodeList (appendCode a b) = (decodeList b).reverse ++ decodeList a := by
  unfold appendCode; rw [foldCode_eq']; exact decodeList_foldl_appendStp (decodeList b) a
theorem primrec_appendCode : Nat.Primrec (fun t => appendCode t.unpair.1 t.unpair.2) := by
  have hstp : Nat.Primrec appendStp :=
    (primrec_add₂ (Nat.Primrec.left.pair (Nat.Primrec.left.comp Nat.Primrec.right))
      (Nat.Primrec.const 1)).of_eq (fun w => rfl)
  exact (primrec_foldCode hstp (Nat.Primrec.const 0) Nat.Primrec.left Nat.Primrec.right).of_eq
    (fun t => rfl)
theorem stepFun_funListOf_appendCode (a b : ℕ) :
    (stepFun (funListOf P₀ P₁ (decodeList (appendCode a b))) : Set (ApproximableMap V₀ V₁)) =
      stepFun (funListOf P₀ P₁ (decodeList a)) ∩ stepFun (funListOf P₀ P₁ (decodeList b)) := by
  ext f
  rw [decodeList_appendCode]
  simp only [funListOf, List.map_append, List.map_reverse, mem_stepFun, Set.mem_inter_iff,
    List.mem_append, List.mem_reverse]
  constructor
  · intro h; exact ⟨fun p hp => h p (Or.inr hp), fun p hp => h p (Or.inl hp)⟩
  · rintro ⟨ha, hb⟩ p (hp | hp)
    · exact hb p hp
    · exact ha p hp
theorem funListOf_cons (e : ℕ) (el : List ℕ) :
    funListOf P₀ P₁ (e :: el) = funPair P₀ P₁ e :: funListOf P₀ P₁ el := rfl
theorem rel_interYs_funList {f : ApproximableMap V₀ V₁} {el : List ℕ}
    (hf : f ∈ stepFun (funListOf P₀ P₁ el)) (n' : ℕ) :
    f.rel (P₀.X n') (interYs V₁.master (funListOf P₀ P₁ el) (P₀.X n')) := by
  induction el with
  | nil =>
    rw [funListOf, List.map_nil, interYs_nil]
    exact f.mono f.master_rel (V₀.sub_master (P₀.mem_X n')) subset_rfl (P₀.mem_X n') V₁.master_mem
  | cons e el ih =>
    rw [funListOf_cons] at hf
    have hftail : f ∈ stepFun (funListOf P₀ P₁ el) :=
      fun p hp => hf p (List.mem_cons_of_mem _ hp)
    have htail := ih hftail
    rw [funListOf_cons]
    rcases P₀.incl_computable.em (Nat.pair n' e.unpair.1) with hinc | hinc <;>
      simp only [unpair_pair_fst, unpair_pair_snd] at hinc
    · have hp : f.rel (P₀.X e.unpair.1) (P₁.X e.unpair.2) :=
        hf (funPair P₀ P₁ e) (List.mem_cons.mpr (Or.inl rfl))
      have hXp2 : f.rel (P₀.X n') (P₁.X e.unpair.2) :=
        f.mono hp hinc subset_rfl (P₀.mem_X n') (f.rel_cod hp)
      have heq : interYs V₁.master (funPair P₀ P₁ e :: funListOf P₀ P₁ el) (P₀.X n')
          = P₁.X e.unpair.2 ∩ interYs V₁.master (funListOf P₀ P₁ el) (P₀.X n') := by
        rw [interYs_cons]; ext z
        simp only [Set.mem_inter_iff, Set.mem_ofPred_eq, funPair]
        exact ⟨fun ⟨h1, h2⟩ => ⟨h1 hinc, h2⟩, fun ⟨h1, h2⟩ => ⟨fun _ => h1, h2⟩⟩
      rw [heq]; exact f.inter_right hXp2 htail
    · have heq : interYs V₁.master (funPair P₀ P₁ e :: funListOf P₀ P₁ el) (P₀.X n')
          = interYs V₁.master (funListOf P₀ P₁ el) (P₀.X n') := by
        rw [interYs_cons]; ext z
        simp only [Set.mem_inter_iff, Set.mem_ofPred_eq, funPair]
        exact ⟨fun h => h.2, fun h => ⟨fun hc => absurd hc hinc, h⟩⟩
      rw [heq]; exact htail
theorem interYs_funList_mem_of_nonempty {ea : List ℕ}
    (h : (stepFun (funListOf P₀ P₁ ea) : Set (ApproximableMap V₀ V₁)).Nonempty)
    {X : Set α} (hX : V₀.mem X) :
    V₁.mem (interYs V₁.master (funListOf P₀ P₁ ea) X) := by
  obtain ⟨n', hn'⟩ := P₀.surj hX
  obtain ⟨f, hf⟩ := h
  have hr := rel_interYs_funList P₀ P₁ hf n'
  rw [hn'] at hr
  exact f.rel_cod hr
theorem stepFun_funListOf_subset_iff {ea eb : List ℕ}
    (hcons : ∀ {X : Set α}, V₀.mem X → V₁.mem (interYs V₁.master (funListOf P₀ P₁ ea) X)) :
    (stepFun (funListOf P₀ P₁ ea) : Set (ApproximableMap V₀ V₁)) ⊆ stepFun (funListOf P₀ P₁ eb) ↔
      ∀ e' ∈ eb, interYs V₁.master (funListOf P₀ P₁ ea) (P₀.X e'.unpair.1) ⊆ P₁.X e'.unpair.2 := by
  have hL : ∀ p ∈ funListOf P₀ P₁ ea, V₀.mem p.1 ∧ V₁.mem p.2 := funListOf_valid P₀ P₁ ea
  constructor
  · intro hsub e' he'
    have hmem := hsub (leastMap_mem_stepFun hL hcons)
    have hrel := hmem (funPair P₀ P₁ e') (List.mem_map.mpr ⟨e', he', rfl⟩)
    exact (leastMap_rel.mp hrel).2.2
  · intro hcond f hf p hp
    rw [funListOf, List.mem_map] at hp
    obtain ⟨e', he', rfl⟩ := hp
    show f.rel (P₀.X e'.unpair.1) (P₁.X e'.unpair.2)
    exact f.mono (rel_interYs_funList P₀ P₁ hf e'.unpair.1) subset_rfl (hcond e' he')
      (P₀.mem_X _) (P₁.mem_X _)
theorem selectFn_isOne (v a b : ℕ) : selectFn (isOne v) a b = if v = 1 then a else b := by
  by_cases h : v = 1
  · rw [if_pos h, h, (isOne_eq_one_iff 1).mpr rfl, selectFn_one]
  · rw [if_neg h]
    have h0 : isOne v = 0 := by
      rcases (show isOne v = 0 ∨ isOne v = 1 from by have := isOne_le_one v; omega) with h0 | h1
      · exact h0
      · exact absurd ((isOne_eq_one_iff v).mp h1) h
    rw [h0, selectFn_zero]
theorem decodeList_encodeList (l : List ℕ) : decodeList (encodeList l) = l := by
  induction l with
  | nil => rw [show encodeList ([] : List ℕ) = 0 from rfl, decodeList_zero]
  | cons a l ih =>
    rw [show encodeList (a :: l) = Nat.pair a (encodeList l) + 1 from rfl,
      decodeList_succ, unpair_pair_fst, unpair_pair_snd, ih]
def condSet (k : ℕ) (A : Set β) (el : List ℕ) : Set β :=
  {z | z ∈ A ∧ ∀ e ∈ el, P₀.X k ⊆ P₀.X e.unpair.1 → z ∈ P₁.X e.unpair.2}
theorem mem_condSet {k : ℕ} {A : Set β} {el : List ℕ} {z : β} :
    z ∈ condSet P₀ P₁ k A el ↔ z ∈ A ∧ ∀ e ∈ el, P₀.X k ⊆ P₀.X e.unpair.1 → z ∈ P₁.X e.unpair.2 :=
  Iff.rfl
theorem condSet_nil (k : ℕ) (A : Set β) : condSet P₀ P₁ k A [] = A := by
  ext z; simp [condSet]
theorem condSet_subset (k : ℕ) (A : Set β) (el : List ℕ) : condSet P₀ P₁ k A el ⊆ A :=
  fun _ hz => hz.1
theorem condSet_cons_pos {k : ℕ} {A : Set β} {e : ℕ} {el : List ℕ}
    (h : P₀.X k ⊆ P₀.X e.unpair.1) :
    condSet P₀ P₁ k A (e :: el) = condSet P₀ P₁ k (A ∩ P₁.X e.unpair.2) el := by
  ext z
  simp only [mem_condSet, List.mem_cons, Set.mem_inter_iff]
  constructor
  · rintro ⟨hzA, hall⟩
    exact ⟨⟨hzA, hall e (Or.inl rfl) h⟩, fun e' he' hsub => hall e' (Or.inr he') hsub⟩
  · rintro ⟨⟨hzA, hzE⟩, hall⟩
    exact ⟨hzA, fun e' he' hsub => he'.elim (fun heq => heq ▸ hzE) (fun hmem => hall e' hmem hsub)⟩
theorem condSet_cons_neg {k : ℕ} {A : Set β} {e : ℕ} {el : List ℕ}
    (h : ¬ P₀.X k ⊆ P₀.X e.unpair.1) :
    condSet P₀ P₁ k A (e :: el) = condSet P₀ P₁ k A el := by
  ext z
  simp only [mem_condSet, List.mem_cons]
  constructor
  · rintro ⟨hzA, hall⟩
    exact ⟨hzA, fun e' he' hsub => hall e' (Or.inr he') hsub⟩
  · rintro ⟨hzA, hall⟩
    exact ⟨hzA, fun e' he' hsub => he'.elim (fun heq => absurd (heq ▸ hsub) h) (fun hmem => hall e' hmem hsub)⟩
theorem condSet_eq_interYs (k : ℕ) (el : List ℕ) :
    condSet P₀ P₁ k V₁.master el = interYs V₁.master (funListOf P₀ P₁ el) (P₀.X k) := by
  ext z
  rw [mem_interYs, mem_condSet]
  constructor
  · rintro ⟨hz, hall⟩
    refine ⟨hz, ?_⟩
    intro p hp hsub
    rw [funListOf, List.mem_map] at hp
    obtain ⟨e, he, rfl⟩ := hp
    exact hall e he hsub
  · rintro ⟨hz, hall⟩
    exact ⟨hz, fun e he hsub => hall (funPair P₀ P₁ e) (List.mem_map.mpr ⟨e, he, rfl⟩) hsub⟩
def interYsStp (incl0 : ℕ → ℕ) (w : ℕ) : ℕ :=
  selectFn (isOne (incl0 (Nat.pair w.unpair.2.unpair.2 w.unpair.1.unpair.1)))
    (P₁.inter w.unpair.2.unpair.1 w.unpair.1.unpair.2) w.unpair.2.unpair.1
def interYsIdx (incl0 : ℕ → ℕ) (a k : ℕ) : ℕ :=
  foldCode (interYsStp P₁ incl0) k P₁.masterIdx a
theorem condFoldl_spec (incl0 : ℕ → ℕ)
    (hincl0 : ∀ s, incl0 s = 1 ↔ P₀.X s.unpair.1 ⊆ P₀.X s.unpair.2) (k : ℕ) :
    ∀ (el : List ℕ) (A : Set β) (a : ℕ), P₁.X a = A → V₁.mem A →
      V₁.mem (condSet P₀ P₁ k A el) →
      P₁.X (List.foldl (fun acc x => if incl0 (Nat.pair k x.unpair.1) = 1
              then P₁.inter acc x.unpair.2 else acc) a el) = condSet P₀ P₁ k A el
  | [], A, a, hXa, _, _ => by rw [List.foldl_nil, condSet_nil]; exact hXa
  | e :: el, A, a, hXa, hA, hcons => by
    rw [List.foldl_cons]
    by_cases hpred : incl0 (Nat.pair k e.unpair.1) = 1
    · rw [if_pos hpred]
      have hincl : P₀.X k ⊆ P₀.X e.unpair.1 := by
        have h := (hincl0 (Nat.pair k e.unpair.1)).mp hpred
        rwa [unpair_pair_fst, unpair_pair_snd] at h
      rw [condSet_cons_pos P₀ P₁ hincl] at hcons ⊢
      have hwit : V₁.mem (A ∩ P₁.X e.unpair.2) :=
        V₁.inter_mem hA (P₁.mem_X _) hcons (condSet_subset P₀ P₁ k (A ∩ P₁.X e.unpair.2) el)
      have hk : ∃ j, P₁.X j ⊆ P₁.X a ∩ P₁.X e.unpair.2 := by
        obtain ⟨j, hj⟩ := P₁.surj hwit; exact ⟨j, by rw [hj, hXa]⟩
      have hXinter : P₁.X (P₁.inter a e.unpair.2) = A ∩ P₁.X e.unpair.2 := by
        rw [P₁.inter_spec hk, hXa]
      exact condFoldl_spec incl0 hincl0 k el (A ∩ P₁.X e.unpair.2) (P₁.inter a e.unpair.2)
        hXinter hwit hcons
    · rw [if_neg hpred]
      have hincl : ¬ P₀.X k ⊆ P₀.X e.unpair.1 := fun hc =>
        hpred ((hincl0 (Nat.pair k e.unpair.1)).mpr (by rwa [unpair_pair_fst, unpair_pair_snd]))
      rw [condSet_cons_neg P₀ P₁ hincl] at hcons ⊢
      exact condFoldl_spec incl0 hincl0 k el A a hXa hA hcons
theorem interYsIdx_spec (incl0 : ℕ → ℕ)
    (hincl0 : ∀ s, incl0 s = 1 ↔ P₀.X s.unpair.1 ⊆ P₀.X s.unpair.2) (a k : ℕ)
    (hcons : V₁.mem (interYs V₁.master (funListOf P₀ P₁ (decodeList a)) (P₀.X k))) :
    P₁.X (interYsIdx P₁ incl0 a k)
      = interYs V₁.master (funListOf P₀ P₁ (decodeList a)) (P₀.X k) := by
  unfold interYsIdx
  rw [foldCode_eq']
  have hstep : (fun acc x => interYsStp P₁ incl0 (Nat.pair x (Nat.pair acc k)))
      = (fun acc x => if incl0 (Nat.pair k x.unpair.1) = 1
            then P₁.inter acc x.unpair.2 else acc) := by
    funext acc x
    show interYsStp P₁ incl0 (Nat.pair x (Nat.pair acc k)) = _
    unfold interYsStp
    simp only [unpair_pair_fst, unpair_pair_snd]
    exact selectFn_isOne _ _ _
  rw [hstep]
  rw [← condSet_eq_interYs P₀ P₁ k (decodeList a)] at hcons ⊢
  exact condFoldl_spec P₀ P₁ incl0 hincl0 k (decodeList a) V₁.master P₁.masterIdx
    P₁.masterIdx_spec V₁.master_mem hcons
theorem primrec_interYsStp (incl0 : ℕ → ℕ) (hincl0p : Nat.Primrec incl0) :
    Nat.Primrec (interYsStp P₁ incl0) := by
  have he1 : Nat.Primrec (fun w : ℕ => w.unpair.1.unpair.1) :=
    Nat.Primrec.left.comp Nat.Primrec.left
  have he2 : Nat.Primrec (fun w : ℕ => w.unpair.1.unpair.2) :=
    Nat.Primrec.right.comp Nat.Primrec.left
  have hacc : Nat.Primrec (fun w : ℕ => w.unpair.2.unpair.1) :=
    Nat.Primrec.left.comp Nat.Primrec.right
  have hk : Nat.Primrec (fun w : ℕ => w.unpair.2.unpair.2) :=
    Nat.Primrec.right.comp Nat.Primrec.right
  have hcond := primrec_isOne.comp (hincl0p.comp (hk.pair he1))
  have hinter := P₁.inter_primrec.comp (hacc.pair he2)
  refine (primrec_selectFn hcond hinter hacc).of_eq (fun w => ?_)
  unfold interYsStp
  simp only [unpair_pair_fst, unpair_pair_snd]
theorem primrec_interYsIdx (incl0 : ℕ → ℕ) (hincl0p : Nat.Primrec incl0) :
    Nat.Primrec (fun t => interYsIdx P₁ incl0 t.unpair.1 t.unpair.2) :=
  (primrec_foldCode (primrec_interYsStp P₁ incl0 hincl0p) Nat.Primrec.right
    (Nat.Primrec.const P₁.masterIdx) Nat.Primrec.left).of_eq (fun _ => rfl)
def funImpChar (fc0 fc1 : ℕ → ℕ) (w : ℕ) : ℕ :=
  selectFn (isOne (consCharAt P₀ (fun e => e.unpair.1) fc0 w))
    (isOne (consCharAt P₁ (fun e => e.unpair.2) fc1 w)) 1
def funConsChar (fc0 fc1 : ℕ → ℕ) (c : ℕ) : ℕ :=
  bForallFn (funImpChar P₀ P₁ fc0 fc1) c (2 ^ c)
theorem andFoldl_eq_one_iff (g : ℕ → ℕ) :
    ∀ (el : List ℕ) (a : ℕ), a ≤ 1 →
      (List.foldl (fun acc x => selectFn acc (isOne (g x)) 0) a el = 1 ↔
        a = 1 ∧ ∀ e ∈ el, g e = 1)
  | [], a, _ => by simp
  | e :: el, a, ha => by
    rw [List.foldl_cons]
    have hstep : selectFn a (isOne (g e)) 0 ≤ 1 := by
      rcases (show a = 0 ∨ a = 1 by omega) with h | h <;> subst h
      · rw [selectFn_zero]; exact Nat.zero_le 1
      · rw [selectFn_one]; exact isOne_le_one _
    rw [andFoldl_eq_one_iff g el _ hstep]
    rcases (show a = 0 ∨ a = 1 by omega) with h | h <;> subst h
    · rw [selectFn_zero]; simp
    · rw [selectFn_one, List.forall_mem_cons, isOne_eq_one_iff]
      constructor
      · rintro ⟨hge, hall⟩; exact ⟨rfl, hge, hall⟩
      · rintro ⟨_, hge, hall⟩; exact ⟨hge, hall⟩
theorem andFoldl_one (g : ℕ → ℕ) (el : List ℕ) :
    List.foldl (fun acc x => selectFn acc (isOne (g x)) 0) 1 el = 1 ↔ ∀ e ∈ el, g e = 1 := by
  rw [andFoldl_eq_one_iff g el 1 (le_refl 1)]; simp
def subStp (incl0 incl1 : ℕ → ℕ) (w : ℕ) : ℕ :=
  selectFn w.unpair.2.unpair.1
    (isOne (incl1 (Nat.pair (interYsIdx P₁ incl0 w.unpair.2.unpair.2 w.unpair.1.unpair.1)
      w.unpair.1.unpair.2))) 0
def subChar (incl0 incl1 : ℕ → ℕ) (a b : ℕ) : ℕ := foldCode (subStp P₁ incl0 incl1) a 1 b
theorem subChar_spec (incl0 incl1 : ℕ → ℕ)
    (hincl0 : ∀ s, incl0 s = 1 ↔ P₀.X s.unpair.1 ⊆ P₀.X s.unpair.2)
    (hincl1 : ∀ s, incl1 s = 1 ↔ P₁.X s.unpair.1 ⊆ P₁.X s.unpair.2)
    {a : ℕ}
    (hane : (stepFun (funListOf P₀ P₁ (decodeList a)) : Set (ApproximableMap V₀ V₁)).Nonempty)
    (b : ℕ) :
    subChar P₁ incl0 incl1 a b = 1 ↔
      (stepFun (funListOf P₀ P₁ (decodeList a)) : Set (ApproximableMap V₀ V₁)) ⊆
        stepFun (funListOf P₀ P₁ (decodeList b)) := by
  have hcons : ∀ {X : Set α},
      V₀.mem X → V₁.mem (interYs V₁.master (funListOf P₀ P₁ (decodeList a)) X) :=
    fun {X} hX => interYs_funList_mem_of_nonempty P₀ P₁ hane hX
  rw [stepFun_funListOf_subset_iff P₀ P₁ hcons]
  unfold subChar
  rw [foldCode_eq']
  have hstep : (fun acc x => subStp P₁ incl0 incl1 (Nat.pair x (Nat.pair acc a)))
      = (fun acc x => selectFn acc
          (isOne (incl1 (Nat.pair (interYsIdx P₁ incl0 a x.unpair.1) x.unpair.2))) 0) := by
    funext acc x
    show subStp P₁ incl0 incl1 (Nat.pair x (Nat.pair acc a)) = _
    unfold subStp
    simp only [unpair_pair_fst, unpair_pair_snd]
  rw [hstep, andFoldl_one (fun x => incl1 (Nat.pair (interYsIdx P₁ incl0 a x.unpair.1) x.unpair.2))]
  refine forall_congr' (fun e' => ?_)
  refine imp_congr_right (fun he' => ?_)
  rw [hincl1]
  simp only [unpair_pair_fst, unpair_pair_snd]
  rw [interYsIdx_spec P₀ P₁ incl0 hincl0 a e'.unpair.1 (hcons (P₀.mem_X e'.unpair.1))]
theorem primrec_subStp (incl0 incl1 : ℕ → ℕ) (hincl0p : Nat.Primrec incl0)
    (hincl1p : Nat.Primrec incl1) : Nat.Primrec (subStp P₁ incl0 incl1) := by
  have hflag : Nat.Primrec (fun w : ℕ => w.unpair.2.unpair.1) :=
    Nat.Primrec.left.comp Nat.Primrec.right
  have ha : Nat.Primrec (fun w : ℕ => w.unpair.2.unpair.2) :=
    Nat.Primrec.right.comp Nat.Primrec.right
  have hk : Nat.Primrec (fun w : ℕ => w.unpair.1.unpair.1) :=
    Nat.Primrec.left.comp Nat.Primrec.left
  have he2 : Nat.Primrec (fun w : ℕ => w.unpair.1.unpair.2) :=
    Nat.Primrec.right.comp Nat.Primrec.left
  have hidx : Nat.Primrec
      (fun w : ℕ => interYsIdx P₁ incl0 w.unpair.2.unpair.2 w.unpair.1.unpair.1) :=
    ((primrec_interYsIdx P₁ incl0 hincl0p).comp (ha.pair hk)).of_eq (fun w => by
      show interYsIdx P₁ incl0 (Nat.pair w.unpair.2.unpair.2 w.unpair.1.unpair.1).unpair.1
        (Nat.pair w.unpair.2.unpair.2 w.unpair.1.unpair.1).unpair.2 = _
      rw [unpair_pair_fst, unpair_pair_snd])
  have hincl := hincl1p.comp (hidx.pair he2)
  refine (primrec_selectFn hflag (primrec_isOne.comp hincl) (Nat.Primrec.const 0)).of_eq (fun w => ?_)
  unfold subStp
  rfl
theorem primrec_subChar (incl0 incl1 : ℕ → ℕ) (hincl0p : Nat.Primrec incl0)
    (hincl1p : Nat.Primrec incl1) :
    Nat.Primrec (fun t => subChar P₁ incl0 incl1 t.unpair.1 t.unpair.2) :=
  (primrec_foldCode (primrec_subStp P₁ incl0 incl1 hincl0p hincl1p) Nat.Primrec.left
    (Nat.Primrec.const 1) Nat.Primrec.right).of_eq (fun _ => rfl)
def botMap : ApproximableMap V₀ V₁ :=
  leastMap [] (by simp) (by intro X _; rw [interYs_nil]; exact V₁.master_mem)
theorem botMap_rel {X : Set α} {Y : Set β} :
    (botMap : ApproximableMap V₀ V₁).rel X Y ↔ V₀.mem X ∧ V₁.mem Y ∧ V₁.master ⊆ Y := Iff.rfl
theorem stepFun_funListOf_eq_univ_iff (el : List ℕ) :
    (stepFun (funListOf P₀ P₁ el) : Set (ApproximableMap V₀ V₁)) = Set.univ ↔
      ∀ e ∈ el, P₁.X e.unpair.2 = V₁.master := by
  constructor
  · intro h e he
    have hbot : (botMap : ApproximableMap V₀ V₁) ∈ stepFun (funListOf P₀ P₁ el) := by
      rw [h]; exact Set.mem_univ _
    have hr := hbot (funPair P₀ P₁ e) (List.mem_map.mpr ⟨e, he, rfl⟩)
    exact Set.Subset.antisymm (V₁.sub_master (P₁.mem_X _)) (botMap_rel.mp hr).2.2
  · intro h
    ext f
    simp only [Set.mem_univ, iff_true, mem_stepFun]
    intro p hp
    rw [funListOf, List.mem_map] at hp
    obtain ⟨e, he, rfl⟩ := hp
    show f.rel (P₀.X e.unpair.1) (P₁.X e.unpair.2)
    rw [h e he]
    exact f.mono f.master_rel (V₀.sub_master (P₀.mem_X _)) subset_rfl (P₀.mem_X _) V₁.master_mem
def trivStp (eq1 : ℕ → ℕ) (w : ℕ) : ℕ :=
  selectFn w.unpair.2.unpair.1
    (isOne (eq1 (Nat.pair w.unpair.1.unpair.2 P₁.masterIdx))) 0
def trivialChar (eq1 : ℕ → ℕ) (a : ℕ) : ℕ := foldCode (trivStp P₁ eq1) 0 1 a
theorem trivialChar_spec (eq1 : ℕ → ℕ)
    (heq1 : ∀ s, eq1 s = 1 ↔ P₁.X s.unpair.1 = P₁.X s.unpair.2) (a : ℕ) :
    trivialChar P₁ eq1 a = 1 ↔
      (stepFun (funListOf P₀ P₁ (decodeList a)) : Set (ApproximableMap V₀ V₁)) = Set.univ := by
  rw [stepFun_funListOf_eq_univ_iff P₀ P₁]
  unfold trivialChar
  rw [foldCode_eq']
  have hstep : (fun acc x => trivStp P₁ eq1 (Nat.pair x (Nat.pair acc 0)))
      = (fun acc x => selectFn acc (isOne (eq1 (Nat.pair x.unpair.2 P₁.masterIdx))) 0) := by
    funext acc x
    show trivStp P₁ eq1 (Nat.pair x (Nat.pair acc 0)) = _
    unfold trivStp
    simp only [unpair_pair_fst, unpair_pair_snd]
  rw [hstep, andFoldl_one (fun x => eq1 (Nat.pair x.unpair.2 P₁.masterIdx))]
  refine forall_congr' (fun e => ?_)
  refine imp_congr_right (fun he => ?_)
  rw [heq1]
  simp only [unpair_pair_fst, unpair_pair_snd, P₁.masterIdx_spec]
theorem primrec_trivStp (eq1 : ℕ → ℕ) (heq1p : Nat.Primrec eq1) :
    Nat.Primrec (trivStp P₁ eq1) := by
  have hflag : Nat.Primrec (fun w : ℕ => w.unpair.2.unpair.1) :=
    Nat.Primrec.left.comp Nat.Primrec.right
  have he2 : Nat.Primrec (fun w : ℕ => w.unpair.1.unpair.2) :=
    Nat.Primrec.right.comp Nat.Primrec.left
  have harg := heq1p.comp (he2.pair (Nat.Primrec.const P₁.masterIdx))
  refine (primrec_selectFn hflag (primrec_isOne.comp harg) (Nat.Primrec.const 0)).of_eq (fun w => ?_)
  unfold trivStp
  rfl
theorem primrec_trivialChar (eq1 : ℕ → ℕ) (heq1p : Nat.Primrec eq1) :
    Nat.Primrec (trivialChar P₁ eq1) :=
  (primrec_foldCode (primrec_trivStp P₁ eq1 heq1p) (Nat.Primrec.const 0)
    (Nat.Primrec.const 1) primrec_id).of_eq (fun _ => rfl)
def Xenum (gN : ℕ → ℕ) (c : ℕ) : Set (ApproximableMap V₀ V₁) :=
  if gN c = 1 then stepFun (funListOf P₀ P₁ (decodeList c)) else Set.univ
theorem Xenum_pos {gN : ℕ → ℕ} {c : ℕ} (h : gN c = 1) :
    Xenum P₀ P₁ gN c = stepFun (funListOf P₀ P₁ (decodeList c)) := if_pos h
theorem Xenum_neg {gN : ℕ → ℕ} {c : ℕ} (h : gN c ≠ 1) : Xenum P₀ P₁ gN c = Set.univ := if_neg h
theorem Xenum_mem (gN : ℕ → ℕ)
    (hgN : ∀ c, gN c = 1 ↔ (stepFun (funListOf P₀ P₁ (decodeList c))
      : Set (ApproximableMap V₀ V₁)).Nonempty) (c : ℕ) :
    (funSpace V₀ V₁).mem (Xenum P₀ P₁ gN c) := by
  by_cases h : gN c = 1
  · rw [Xenum_pos P₀ P₁ h]
    exact ⟨⟨funListOf P₀ P₁ (decodeList c), funListOf_valid P₀ P₁ _, rfl⟩, (hgN c).mp h⟩
  · rw [Xenum_neg P₀ P₁ h]; exact funSpace_master ▸ (funSpace V₀ V₁).master_mem
theorem Xenum_nonempty (gN : ℕ → ℕ)
    (hgN : ∀ c, gN c = 1 ↔ (stepFun (funListOf P₀ P₁ (decodeList c))
      : Set (ApproximableMap V₀ V₁)).Nonempty) (c : ℕ) :
    (Xenum P₀ P₁ gN c).Nonempty := (Xenum_mem P₀ P₁ gN hgN c).2
def interIdx (gN : ℕ → ℕ) (n m : ℕ) : ℕ :=
  selectFn (isOne (gN n)) (selectFn (isOne (gN m)) (appendCode n m) n) m
theorem Xenum_inter_eq (gN : ℕ → ℕ)
    (hgN : ∀ c, gN c = 1 ↔ (stepFun (funListOf P₀ P₁ (decodeList c))
      : Set (ApproximableMap V₀ V₁)).Nonempty) (n m : ℕ)
    (hne : (Xenum P₀ P₁ gN n ∩ Xenum P₀ P₁ gN m).Nonempty) :
    Xenum P₀ P₁ gN (interIdx gN n m) = Xenum P₀ P₁ gN n ∩ Xenum P₀ P₁ gN m := by
  unfold interIdx
  rw [selectFn_isOne]
  by_cases hn : gN n = 1
  · rw [if_pos hn, selectFn_isOne]
    by_cases hm : gN m = 1
    · rw [if_pos hm, Xenum_pos P₀ P₁ hn, Xenum_pos P₀ P₁ hm, ← stepFun_funListOf_appendCode P₀ P₁ n m]
      rw [Xenum_pos P₀ P₁ hn, Xenum_pos P₀ P₁ hm] at hne
      have hgne : gN (appendCode n m) = 1 :=
        (hgN _).mpr (by rw [stepFun_funListOf_appendCode P₀ P₁ n m]; exact hne)
      rw [Xenum_pos P₀ P₁ hgne]
    · rw [if_neg hm, Xenum_neg P₀ P₁ hm, Set.inter_univ]
  · rw [if_neg hn, Xenum_neg P₀ P₁ hn, Set.univ_inter]
def consPairChar (gN : ℕ → ℕ) (n m : ℕ) : ℕ :=
  selectFn (isOne (gN n)) (selectFn (isOne (gN m)) (gN (appendCode n m)) 1) 1
theorem consPairChar_spec (gN : ℕ → ℕ)
    (hgN : ∀ c, gN c = 1 ↔ (stepFun (funListOf P₀ P₁ (decodeList c))
      : Set (ApproximableMap V₀ V₁)).Nonempty) (n m : ℕ) :
    consPairChar gN n m = 1 ↔
      ∃ k, Xenum P₀ P₁ gN k ⊆ Xenum P₀ P₁ gN n ∩ Xenum P₀ P₁ gN m := by
  have hcons_iff : (∃ k, Xenum P₀ P₁ gN k ⊆ Xenum P₀ P₁ gN n ∩ Xenum P₀ P₁ gN m) ↔
      (Xenum P₀ P₁ gN n ∩ Xenum P₀ P₁ gN m).Nonempty := by
    constructor
    · rintro ⟨k, hk⟩; exact (Xenum_nonempty P₀ P₁ gN hgN k).mono hk
    · intro hne
      exact ⟨interIdx gN n m, (Xenum_inter_eq P₀ P₁ gN hgN n m hne).subset⟩
  rw [hcons_iff]
  unfold consPairChar
  by_cases hn : gN n = 1
  · rw [selectFn_isOne, if_pos hn, selectFn_isOne]
    by_cases hm : gN m = 1
    · rw [if_pos hm, hgN (appendCode n m), Xenum_pos P₀ P₁ hn, Xenum_pos P₀ P₁ hm,
        ← stepFun_funListOf_appendCode P₀ P₁ n m]
    · rw [if_neg hm, Xenum_pos P₀ P₁ hn, Xenum_neg P₀ P₁ hm, Set.inter_univ]
      exact iff_of_true rfl ((hgN n).mp hn)
  · rw [selectFn_isOne, if_neg hn, Xenum_neg P₀ P₁ hn, Set.univ_inter]
    exact iff_of_true rfl (Xenum_nonempty P₀ P₁ gN hgN m)
theorem primrec_consPairChar (gN : ℕ → ℕ) (hgNp : Nat.Primrec gN) :
    Nat.Primrec (fun t => consPairChar gN t.unpair.1 t.unpair.2) := by
  have hn := hgNp.comp Nat.Primrec.left
  have hm := hgNp.comp Nat.Primrec.right
  have happ := hgNp.comp primrec_appendCode
  have hinner := primrec_selectFn (primrec_isOne.comp hm) happ (Nat.Primrec.const 1)
  exact (primrec_selectFn (primrec_isOne.comp hn) hinner (Nat.Primrec.const 1)).of_eq (fun _ => rfl)
theorem primrec_interIdx (gN : ℕ → ℕ) (hgNp : Nat.Primrec gN) :
    Nat.Primrec (fun t => interIdx gN t.unpair.1 t.unpair.2) := by
  have hn := hgNp.comp Nat.Primrec.left
  have hm := hgNp.comp Nat.Primrec.right
  have hinner := primrec_selectFn (primrec_isOne.comp hm) primrec_appendCode Nat.Primrec.left
  exact (primrec_selectFn (primrec_isOne.comp hn) hinner Nat.Primrec.right).of_eq (fun _ => rfl)
theorem selectFn_mul_iff (c d : ℕ) : selectFn c d 0 = 1 ↔ c = 1 ∧ d = 1 := by
  have h : selectFn c d 0 = c * d := by simp only [selectFn, Nat.mul_zero, Nat.add_zero]
  rw [h, nat_mul_eq_one]
def eqEnumChar (gN incl0 incl1 eq1 : ℕ → ℕ) (a b : ℕ) : ℕ :=
  selectFn (isOne (gN a))
    (selectFn (isOne (gN b))
      (selectFn (subChar P₁ incl0 incl1 a b) (subChar P₁ incl0 incl1 b a) 0)
      (trivialChar P₁ eq1 a))
    (selectFn (isOne (gN b)) (trivialChar P₁ eq1 b) 1)
theorem eqEnumChar_spec (gN incl0 incl1 eq1 : ℕ → ℕ)
    (hgN : ∀ c, gN c = 1 ↔ (stepFun (funListOf P₀ P₁ (decodeList c))
      : Set (ApproximableMap V₀ V₁)).Nonempty)
    (hincl0 : ∀ s, incl0 s = 1 ↔ P₀.X s.unpair.1 ⊆ P₀.X s.unpair.2)
    (hincl1 : ∀ s, incl1 s = 1 ↔ P₁.X s.unpair.1 ⊆ P₁.X s.unpair.2)
    (heq1 : ∀ s, eq1 s = 1 ↔ P₁.X s.unpair.1 = P₁.X s.unpair.2) (a b : ℕ) :
    eqEnumChar P₁ gN incl0 incl1 eq1 a b = 1 ↔ Xenum P₀ P₁ gN a = Xenum P₀ P₁ gN b := by
  unfold eqEnumChar
  by_cases ha : gN a = 1
  · rw [selectFn_isOne, if_pos ha, selectFn_isOne]
    have hanea := (hgN a).mp ha
    by_cases hb : gN b = 1
    · rw [if_pos hb, Xenum_pos P₀ P₁ ha, Xenum_pos P₀ P₁ hb, selectFn_mul_iff,
        subChar_spec P₀ P₁ incl0 incl1 hincl0 hincl1 hanea b,
        subChar_spec P₀ P₁ incl0 incl1 hincl0 hincl1 ((hgN b).mp hb) a]
      exact ⟨fun ⟨h1, h2⟩ => Set.Subset.antisymm h1 h2, fun h => ⟨h.subset, h.superset⟩⟩
    · rw [if_neg hb, Xenum_pos P₀ P₁ ha, Xenum_neg P₀ P₁ hb, trivialChar_spec P₀ P₁ eq1 heq1 a]
  · rw [selectFn_isOne, if_neg ha, selectFn_isOne]
    by_cases hb : gN b = 1
    · rw [if_pos hb, Xenum_neg P₀ P₁ ha, Xenum_pos P₀ P₁ hb, trivialChar_spec P₀ P₁ eq1 heq1 b]
      exact eq_comm
    · rw [if_neg hb, Xenum_neg P₀ P₁ ha, Xenum_neg P₀ P₁ hb]
      exact iff_of_true rfl rfl
theorem primrec_eqEnumChar (gN incl0 incl1 eq1 : ℕ → ℕ) (hgNp : Nat.Primrec gN)
    (hincl0p : Nat.Primrec incl0) (hincl1p : Nat.Primrec incl1) (heq1p : Nat.Primrec eq1) :
    Nat.Primrec (fun t => eqEnumChar P₁ gN incl0 incl1 eq1 t.unpair.1 t.unpair.2) := by
  have ha := primrec_isOne.comp (hgNp.comp Nat.Primrec.left)
  have hb := primrec_isOne.comp (hgNp.comp Nat.Primrec.right)
  have hsubab : Nat.Primrec (fun t => subChar P₁ incl0 incl1 t.unpair.1 t.unpair.2) :=
    primrec_subChar P₁ incl0 incl1 hincl0p hincl1p
  have hsubba : Nat.Primrec (fun t => subChar P₁ incl0 incl1 t.unpair.2 t.unpair.1) :=
    ((primrec_subChar P₁ incl0 incl1 hincl0p hincl1p).comp
      (Nat.Primrec.right.pair Nat.Primrec.left)).of_eq (fun t => by
        show subChar P₁ incl0 incl1 (Nat.pair t.unpair.2 t.unpair.1).unpair.1
          (Nat.pair t.unpair.2 t.unpair.1).unpair.2 = _
        rw [unpair_pair_fst, unpair_pair_snd])
  have htriva := (primrec_trivialChar P₁ eq1 heq1p).comp Nat.Primrec.left
  have htrivb := (primrec_trivialChar P₁ eq1 heq1p).comp Nat.Primrec.right
  have hbothcons := primrec_selectFn hsubab hsubba (Nat.Primrec.const 0)
  have hacons := primrec_selectFn hb hbothcons htriva
  have hanot := primrec_selectFn hb htrivb (Nat.Primrec.const 1)
  exact (primrec_selectFn ha hacons hanot).of_eq (fun _ => rfl)
def interEqChar (gN incl0 incl1 eq1 : ℕ → ℕ) (n m k : ℕ) : ℕ :=
  selectFn (consPairChar gN n m) (eqEnumChar P₁ gN incl0 incl1 eq1 (interIdx gN n m) k) 0
theorem interEqChar_spec (gN incl0 incl1 eq1 : ℕ → ℕ)
    (hgN : ∀ c, gN c = 1 ↔ (stepFun (funListOf P₀ P₁ (decodeList c))
      : Set (ApproximableMap V₀ V₁)).Nonempty)
    (hincl0 : ∀ s, incl0 s = 1 ↔ P₀.X s.unpair.1 ⊆ P₀.X s.unpair.2)
    (hincl1 : ∀ s, incl1 s = 1 ↔ P₁.X s.unpair.1 ⊆ P₁.X s.unpair.2)
    (heq1 : ∀ s, eq1 s = 1 ↔ P₁.X s.unpair.1 = P₁.X s.unpair.2) (n m k : ℕ) :
    interEqChar P₁ gN incl0 incl1 eq1 n m k = 1 ↔
      Xenum P₀ P₁ gN n ∩ Xenum P₀ P₁ gN m = Xenum P₀ P₁ gN k := by
  unfold interEqChar
  rw [selectFn_mul_iff, consPairChar_spec P₀ P₁ gN hgN n m,
    eqEnumChar_spec P₀ P₁ gN incl0 incl1 eq1 hgN hincl0 hincl1 heq1 (interIdx gN n m) k]
  constructor
  · rintro ⟨⟨k', hk'⟩, heq⟩
    have hne : (Xenum P₀ P₁ gN n ∩ Xenum P₀ P₁ gN m).Nonempty :=
      (Xenum_nonempty P₀ P₁ gN hgN k').mono hk'
    rw [← Xenum_inter_eq P₀ P₁ gN hgN n m hne]; exact heq
  · intro heq
    have hne : (Xenum P₀ P₁ gN n ∩ Xenum P₀ P₁ gN m).Nonempty := by
      rw [heq]; exact Xenum_nonempty P₀ P₁ gN hgN k
    exact ⟨⟨k, heq.superset⟩, by rw [Xenum_inter_eq P₀ P₁ gN hgN n m hne]; exact heq⟩
theorem primrec_interEqChar (gN incl0 incl1 eq1 : ℕ → ℕ) (hgNp : Nat.Primrec gN)
    (hincl0p : Nat.Primrec incl0) (hincl1p : Nat.Primrec incl1) (heq1p : Nat.Primrec eq1) :
    Nat.Primrec (fun t => interEqChar P₁ gN incl0 incl1 eq1 t.unpair.1
      t.unpair.2.unpair.1 t.unpair.2.unpair.2) := by
  have hn : Nat.Primrec (fun t : ℕ => t.unpair.1) := Nat.Primrec.left
  have hm : Nat.Primrec (fun t : ℕ => t.unpair.2.unpair.1) :=
    Nat.Primrec.left.comp Nat.Primrec.right
  have hk : Nat.Primrec (fun t : ℕ => t.unpair.2.unpair.2) :=
    Nat.Primrec.right.comp Nat.Primrec.right
  have hcons := (primrec_consPairChar gN hgNp).comp (hn.pair hm)
  have hidx := (primrec_interIdx gN hgNp).comp (hn.pair hm)
  have heqc := (primrec_eqEnumChar P₁ gN incl0 incl1 eq1 hgNp hincl0p hincl1p heq1p).comp
    (hidx.pair hk)
  refine (primrec_selectFn hcons heqc (Nat.Primrec.const 0)).of_eq (fun t => ?_)
  show _ = interEqChar P₁ gN incl0 incl1 eq1 t.unpair.1 t.unpair.2.unpair.1 t.unpair.2.unpair.2
  unfold interEqChar
  simp only [unpair_pair_fst, unpair_pair_snd]
theorem exists_funListOf {L : List (Set α × Set β)} (hL : ∀ p ∈ L, V₀.mem p.1 ∧ V₁.mem p.2) :
    ∃ el, funListOf P₀ P₁ el = L := by
  induction L with
  | nil => exact ⟨[], rfl⟩
  | cons p L ih =>
    obtain ⟨X, Y⟩ := p
    obtain ⟨i, hi⟩ := P₀.surj (hL (X, Y) (List.mem_cons.mpr (Or.inl rfl))).1
    obtain ⟨j, hj⟩ := P₁.surj (hL (X, Y) (List.mem_cons.mpr (Or.inl rfl))).2
    obtain ⟨el, hel⟩ := ih (fun q hq => hL q (List.mem_cons.mpr (Or.inr hq)))
    refine ⟨Nat.pair i j :: el, ?_⟩
    rw [funListOf_cons, hel]
    congr 1
    show (P₀.X (Nat.pair i j).unpair.1, P₁.X (Nat.pair i j).unpair.2) = (X, Y)
    rw [unpair_pair_fst, unpair_pair_snd, hi, hj]
def funPresentation (gN incl0 incl1 eq1 : ℕ → ℕ)
    (hgN : ∀ c, gN c = 1 ↔ (stepFun (funListOf P₀ P₁ (decodeList c))
      : Set (ApproximableMap V₀ V₁)).Nonempty) (hgNp : Nat.Primrec gN)
    (hincl0 : ∀ s, incl0 s = 1 ↔ P₀.X s.unpair.1 ⊆ P₀.X s.unpair.2) (hincl0p : Nat.Primrec incl0)
    (hincl1 : ∀ s, incl1 s = 1 ↔ P₁.X s.unpair.1 ⊆ P₁.X s.unpair.2) (hincl1p : Nat.Primrec incl1)
    (heq1 : ∀ s, eq1 s = 1 ↔ P₁.X s.unpair.1 = P₁.X s.unpair.2) (heq1p : Nat.Primrec eq1) :
    ComputablePresentation (funSpace V₀ V₁) where
  X := Xenum P₀ P₁ gN
  mem_X := Xenum_mem P₀ P₁ gN hgN
  surj := by
    rintro W ⟨⟨L, hL, rfl⟩, hne⟩
    obtain ⟨el, hel⟩ := exists_funListOf P₀ P₁ hL
    have hc : gN (encodeList el) = 1 := by rw [hgN, decodeList_encodeList, hel]; exact hne
    exact ⟨encodeList el, by rw [Xenum_pos P₀ P₁ hc, decodeList_encodeList, hel]⟩
  interEq_computable :=
    ⟨fun t => interEqChar P₁ gN incl0 incl1 eq1 t.unpair.1 t.unpair.2.unpair.1 t.unpair.2.unpair.2,
      primrec_interEqChar P₁ gN incl0 incl1 eq1 hgNp hincl0p hincl1p heq1p,
      fun t => (interEqChar_spec P₀ P₁ gN incl0 incl1 eq1 hgN hincl0 hincl1 heq1
        t.unpair.1 t.unpair.2.unpair.1 t.unpair.2.unpair.2).symm⟩
  cons_computable :=
    ⟨fun t => consPairChar gN t.unpair.1 t.unpair.2, primrec_consPairChar gN hgNp,
      fun t => (consPairChar_spec P₀ P₁ gN hgN t.unpair.1 t.unpair.2).symm⟩
  inter := interIdx gN
  inter_primrec := primrec_interIdx gN hgNp
  inter_spec := by
    intro n m h
    obtain ⟨k, hk⟩ := h
    exact Xenum_inter_eq P₀ P₁ gN hgN n m ((Xenum_nonempty P₀ P₁ gN hgN k).mono hk)
  masterIdx := 0
  masterIdx_spec := by
    show Xenum P₀ P₁ gN 0 = Set.univ
    unfold Xenum
    rw [decodeList_zero]
    simp only [funListOf, List.map_nil, stepFun_nil, ite_self]
end Scott1980.Neighborhood


