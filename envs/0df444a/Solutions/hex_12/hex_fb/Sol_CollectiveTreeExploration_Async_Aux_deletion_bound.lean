-- Prove2me | solution 1 for CollectiveTreeExploration.Async.Aux.deletion_bound
-- status  : ACCEPTED   (prove)
-- author  : @Shuze Chen
-- created : 2026-11-28T20:21:50.037738+00:00
-- url     : https://prove2.me/submissions/f33713fc-e5fa-4847-8a08-0084aad7611e

import Mathlib
import Definitions.hex_40.hex_15.Def_CollectiveTreeExploration_Async_PowerRegularizer
import Theorems.hex_59.hex_47.Thm_CollectiveTreeExploration_Async_Aux_fracMin_static
import Theorems.hex_1c.hex_6e.Thm_CollectiveTreeExploration_Async_lemma_3_1
import Theorems.hex_5d.hex_d9.Thm_CollectiveTreeExploration_Async_lemma_3_9
import Theorems.hex_db.hex_6d.Thm_CollectiveTreeExploration_Async_Aux_elong_bound

namespace CollectiveTreeExploration.Async.DELB
open scoped BigOperators
open CollectiveTreeExploration.Async
open Classical
noncomputable section
variable (T : WTree)
def dep (hT : T.IsGameTree) (v : ℕ) : ℕ :=
  if h : v ∈ T.V then (Classical.choose hT.positiveTree).depth ⟨v, h⟩ else 0
variable {T}
theorem root_mem (hT : T.IsGameTree) : T.root ∈ T.V := by
  obtain ⟨B, hB⟩ := hT.positiveTree
  rw [← hB.1]; exact B.root.2
theorem par_mem (hT : T.IsGameTree) {v : ℕ} (hv : v ∈ T.V) : T.par v ∈ T.V := by
  obtain ⟨B, hB⟩ := hT.positiveTree
  rw [← hB.2.1 ⟨v, hv⟩]; exact (B.parent ⟨v, hv⟩).2
theorem par_root (hT : T.IsGameTree) : T.par T.root = T.root := by
  obtain ⟨B, hB⟩ := hT.positiveTree
  have h1 := hB.2.1 B.root
  rw [B.parent_root, hB.1] at h1
  exact h1.symm
theorem len_pos (hT : T.IsGameTree) {v : ℕ} (hv : v ∈ T.V) (hr : v ≠ T.root) : 0 < T.len v := by
  obtain ⟨B, hB⟩ := hT.positiveTree
  have hne : (⟨v, hv⟩ : {v // v ∈ T.V}) ≠ B.root := by
    intro h; apply hr; rw [← hB.1, ← h]
  rw [← hB.2.2 ⟨v, hv⟩ hr]; exact B.W_pos _ hne
theorem dep_root (hT : T.IsGameTree) : dep T hT T.root = 0 := by
  unfold dep
  rw [dif_pos (root_mem hT)]
  set B := Classical.choose hT.positiveTree
  have hB : T.Represents B := Classical.choose_spec hT.positiveTree
  have : (⟨T.root, root_mem hT⟩ : {v // v ∈ T.V}) = B.root := Subtype.ext hB.1.symm
  rw [this]; exact B.depth_root
theorem dep_par (hT : T.IsGameTree) {v : ℕ} (hv : v ∈ T.V) (hr : v ≠ T.root) :
    dep T hT (T.par v) + 1 = dep T hT v := by
  unfold dep
  rw [dif_pos (par_mem hT hv), dif_pos hv]
  set B := Classical.choose hT.positiveTree
  have hB : T.Represents B := Classical.choose_spec hT.positiveTree
  have hne : (⟨v, hv⟩ : {v // v ∈ T.V}) ≠ B.root := by
    intro h; apply hr; rw [← hB.1, ← h]
  have h2 := B.depth_parent ⟨v, hv⟩ hne
  have : (⟨T.par v, par_mem hT hv⟩ : {v // v ∈ T.V}) = B.parent ⟨v, hv⟩ :=
    Subtype.ext (hB.2.1 ⟨v, hv⟩).symm
  rw [this]; exact h2
theorem eq_root_of_dep_zero (hT : T.IsGameTree) {v : ℕ} (hv : v ∈ T.V)
    (h : dep T hT v = 0) : v = T.root := by
  by_contra hr
  have := dep_par hT hv hr; omega
theorem iterate_mem (hT : T.IsGameTree) {v : ℕ} (hv : v ∈ T.V) (n : ℕ) : T.par^[n] v ∈ T.V := by
  induction n with
  | zero => simpa
  | succ n ih => rw [Function.iterate_succ_apply']; exact par_mem hT ih
theorem iterate_root (hT : T.IsGameTree) (n : ℕ) : T.par^[n] T.root = T.root := by
  induction n with
  | zero => rfl
  | succ n ih => rw [Function.iterate_succ_apply', ih, par_root hT]
theorem dep_iterate (hT : T.IsGameTree) {v : ℕ} (hv : v ∈ T.V) (n : ℕ) :
    dep T hT (T.par^[n] v) = dep T hT v - n := by
  induction n with
  | zero => simp
  | succ n ih =>
    rw [Function.iterate_succ_apply']
    by_cases hw : T.par^[n] v = T.root
    · rw [hw, par_root hT, dep_root hT]; rw [hw, dep_root hT] at ih; omega
    · have := dep_par hT (iterate_mem hT hv n) hw; omega
theorem iterate_dep_eq_root (hT : T.IsGameTree) {v : ℕ} (hv : v ∈ T.V) :
    T.par^[dep T hT v] v = T.root :=
  eq_root_of_dep_zero hT (iterate_mem hT hv _) (by rw [dep_iterate hT hv]; omega)
theorem desc_root (hT : T.IsGameTree) {v : ℕ} (hv : v ∈ T.V) : T.Desc v T.root :=
  ⟨_, iterate_dep_eq_root hT hv⟩
theorem desc_refl (v : ℕ) : T.Desc v v := ⟨0, rfl⟩
theorem desc_trans {a b c : ℕ} (h1 : T.Desc a b) (h2 : T.Desc b c) : T.Desc a c := by
  obtain ⟨n, hn⟩ := h1; obtain ⟨m, hm⟩ := h2
  exact ⟨m + n, by rw [Function.iterate_add_apply, hn, hm]⟩
theorem desc_par (v : ℕ) : T.Desc v (T.par v) := ⟨1, rfl⟩
theorem desc_mem (hT : T.IsGameTree) {v u : ℕ} (hv : v ∈ T.V) (h : T.Desc v u) : u ∈ T.V := by
  obtain ⟨n, rfl⟩ := h; exact iterate_mem hT hv n
theorem dep_le_of_desc (hT : T.IsGameTree) {v u : ℕ} (hv : v ∈ T.V) (h : T.Desc v u) :
    dep T hT u ≤ dep T hT v := by
  obtain ⟨n, rfl⟩ := h; rw [dep_iterate hT hv]; omega
theorem desc_antisymm (hT : T.IsGameTree) {u v : ℕ} (hv : v ∈ T.V) (h1 : T.Desc v u)
    (h2 : T.Desc u v) : u = v := by
  obtain ⟨n, hn⟩ := h1
  have hu : u ∈ T.V := hn ▸ iterate_mem hT hv n
  have d1 := dep_le_of_desc hT hu h2
  have hd : dep T hT u = dep T hT v - n := by rw [← hn, dep_iterate hT hv]
  rcases Nat.eq_zero_or_pos n with h0 | h0
  · subst h0; simpa using hn.symm
  · have hz : dep T hT v = 0 := by omega
    have hr := eq_root_of_dep_zero hT hv hz
    rw [← hn, hr, iterate_root hT]
theorem mem_children {u w : ℕ} : w ∈ T.children u ↔ w ∈ T.V ∧ w ≠ u ∧ T.par w = u := by
  unfold WTree.children; simp [Finset.mem_filter]
theorem child_ne_root (hT : T.IsGameTree) {u w : ℕ} (hw : w ∈ T.children u) : w ≠ T.root := by
  rw [mem_children] at hw
  intro h; apply hw.2.1; rw [← hw.2.2, h, par_root hT]
theorem dep_child (hT : T.IsGameTree) {u w : ℕ} (hw : w ∈ T.children u) :
    dep T hT w = dep T hT u + 1 := by
  have h := dep_par hT (mem_children.1 hw).1 (child_ne_root hT hw)
  rw [(mem_children.1 hw).2.2] at h; omega
theorem exists_child_of_desc (hT : T.IsGameTree) {v u : ℕ} (hv : v ∈ T.V) (h : T.Desc v u)
    (hne : v ≠ u) : ∃ w ∈ T.children u, T.Desc v w := by
  have hex : ∃ n, T.par^[n] v = u := h
  let n := Nat.find hex
  have hn : T.par^[n] v = u := Nat.find_spec hex
  have hn0 : n ≠ 0 := by
    intro h0; apply hne; rw [h0] at hn; simpa using hn
  obtain ⟨m, hm⟩ : ∃ m, n = m + 1 := ⟨n - 1, by omega⟩
  refine ⟨T.par^[m] v, ?_, ⟨m, rfl⟩⟩
  rw [mem_children]
  refine ⟨iterate_mem hT hv m, ?_, ?_⟩
  · intro hc
    have := Nat.find_min hex (show m < n by omega)
    exact this hc
  · rw [← Function.iterate_succ_apply' T.par m v, show m.succ = n from hm.symm]; exact hn
theorem child_unique (hT : T.IsGameTree) {v u w₁ w₂ : ℕ} (hv : v ∈ T.V)
    (h1 : w₁ ∈ T.children u) (h2 : w₂ ∈ T.children u) (d1 : T.Desc v w₁) (d2 : T.Desc v w₂) :
    w₁ = w₂ := by
  obtain ⟨a, ha⟩ := d1; obtain ⟨b, hb⟩ := d2
  have e1 := dep_child hT h1; have e2 := dep_child hT h2
  rcases le_total a b with hab | hab
  · obtain ⟨c, rfl⟩ := Nat.exists_eq_add_of_le hab
    have hw1 : w₁ ∈ T.V := (mem_children.1 h1).1
    have : T.par^[c] w₁ = w₂ := by rw [← ha, ← Function.iterate_add_apply, add_comm, hb]
    have hd := dep_iterate hT hw1 c
    rw [this] at hd
    rcases Nat.eq_zero_or_pos c with h0 | h0
    · subst h0; simpa using this
    · omega
  · obtain ⟨c, rfl⟩ := Nat.exists_eq_add_of_le hab
    have hw2 : w₂ ∈ T.V := (mem_children.1 h2).1
    have : T.par^[c] w₂ = w₁ := by rw [← hb, ← Function.iterate_add_apply, add_comm, ha]
    have hd := dep_iterate hT hw2 c
    rw [this] at hd
    rcases Nat.eq_zero_or_pos c with h0 | h0
    · subst h0; simpa using this.symm
    · omega
theorem desc_of_child {v w u : ℕ} (hw : w ∈ T.children u) (h : T.Desc v w) : T.Desc v u :=
  desc_trans h ⟨1, (mem_children.1 hw).2.2⟩
theorem subtree_eq (hT : T.IsGameTree) {u : ℕ} (hu : u ∈ T.V) :
    T.V.filter (fun v => T.Desc v u) =
      insert u ((T.children u).biUnion (fun w => T.V.filter (fun v => T.Desc v w))) := by
  ext v
  simp only [Finset.mem_filter, Finset.mem_insert, Finset.mem_biUnion]
  constructor
  · rintro ⟨hv, hd⟩
    by_cases hvu : v = u
    · exact Or.inl hvu
    · obtain ⟨w, hw, hdw⟩ := exists_child_of_desc hT hv hd hvu
      exact Or.inr ⟨w, hw, hv, hdw⟩
  · rintro (rfl | ⟨w, hw, hv, hdw⟩)
    · exact ⟨hu, desc_refl _⟩
    · exact ⟨hv, desc_of_child hw hdw⟩
theorem mass_eq (hT : T.IsGameTree) (y : ℕ → ℝ) {u : ℕ} (hu : u ∈ T.V) :
    T.mass y u = y u + ∑ w ∈ T.children u, T.mass y w := by
  unfold WTree.mass
  rw [subtree_eq hT hu, Finset.sum_insert, Finset.sum_biUnion]
  · intro w₁ h1 w₂ h2 hne
    simp only [Function.onFun]
    rw [Finset.disjoint_left]
    intro v hv1 hv2
    simp only [Finset.mem_filter] at hv1 hv2
    exact hne (child_unique hT hv1.1 h1 h2 hv1.2 hv2.2)
  · simp only [Finset.mem_biUnion, Finset.mem_filter, not_exists, not_and]
    intro w hw _ hd
    have hw' := mem_children.1 hw
    have := desc_antisymm hT hw'.1 ⟨1, hw'.2.2⟩ hd
    exact hw'.2.1 this.symm
theorem leaf_mem {ℓ : ℕ} (h : ℓ ∈ T.leaves) : ℓ ∈ T.V := by
  unfold WTree.leaves at h; exact (Finset.mem_filter.1 h).1
theorem leaf_children {ℓ : ℕ} (h : ℓ ∈ T.leaves) : T.children ℓ = ∅ := by
  unfold WTree.leaves at h; exact (Finset.mem_filter.1 h).2
theorem mem_leaves {ℓ : ℕ} : ℓ ∈ T.leaves ↔ ℓ ∈ T.V ∧ T.children ℓ = ∅ := by
  unfold WTree.leaves; simp [Finset.mem_filter]
theorem mass_leaf (hT : T.IsGameTree) (y : ℕ → ℝ) {ℓ : ℕ} (h : ℓ ∈ T.leaves) :
    T.mass y ℓ = y ℓ := by
  rw [mass_eq hT y (leaf_mem h), leaf_children h]; simp
theorem desc_leaf_eq (hT : T.IsGameTree) {v ℓ : ℕ} (hv : v ∈ T.V) (h : ℓ ∈ T.leaves)
    (hd : T.Desc v ℓ) : v = ℓ := by
  by_contra hne
  obtain ⟨w, hw, _⟩ := exists_child_of_desc hT hv hd hne
  rw [leaf_children h] at hw; simp at hw
theorem pathVerts_root (hT : T.IsGameTree) {v : ℕ} (hv : v ∈ T.V) :
    T.pathVerts v T.root = (T.V.erase T.root).filter (fun u => T.Desc v u) := by
  ext u
  unfold WTree.pathVerts
  simp only [Finset.mem_filter, Finset.mem_erase]
  constructor
  · rintro ⟨hu, h1, _, h3⟩; exact ⟨⟨h3, hu⟩, h1⟩
  · rintro ⟨⟨h3, hu⟩, h1⟩; exact ⟨hu, h1, desc_root hT hu, h3⟩
theorem sum_mul_mass (hT : T.IsGameTree) (g z : ℕ → ℝ) :
    ∑ u ∈ T.V.erase T.root, g u * T.mass z u =
      ∑ v ∈ T.V, z v * ∑ u ∈ T.pathVerts v T.root, g u := by
  unfold WTree.mass
  simp_rw [Finset.mul_sum, Finset.sum_filter]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl (fun v hv => ?_)
  rw [pathVerts_root hT hv, Finset.sum_filter]
  refine Finset.sum_congr rfl (fun u _ => ?_)
  split_ifs <;> ring
theorem sum_mul_mass_leaves (hT : T.IsGameTree) (g z : ℕ → ℝ)
    (hz : ∀ v, v ∉ T.leaves → z v = 0) :
    ∑ u ∈ T.V.erase T.root, g u * T.mass z u =
      ∑ ℓ ∈ T.leaves, z ℓ * ∑ u ∈ T.pathVerts ℓ T.root, g u := by
  rw [sum_mul_mass hT]
  symm
  apply Finset.sum_subset
  · intro ℓ h; exact leaf_mem h
  · intro v _ hv; rw [hz v hv, zero_mul]
end
end CollectiveTreeExploration.Async.DELB


namespace CollectiveTreeExploration.Async.DELB
open scoped BigOperators
open CollectiveTreeExploration.Async
open Classical
noncomputable section
theorem isGameTree_mk (T : WTree) (hroot : T.root ∈ T.V) (hpar : ∀ v ∈ T.V, T.par v ∈ T.V)
    (hpr : T.par T.root = T.root) (hreach : ∀ v ∈ T.V, ∃ n, T.par^[n] v = T.root)
    (hlen : ∀ v ∈ T.V, v ≠ T.root → 0 < T.len v)
    (hbr : ∀ v ∈ T.V, v ≠ T.root → v ∉ T.leaves → 2 ≤ (T.children v).card) : T.IsGameTree := by
  refine ⟨?_, hbr⟩
  let B : PolylogKServer.HST.WTree {v // v ∈ T.V} :=
    { root := ⟨T.root, hroot⟩
      parent := fun v => ⟨T.par v.1, hpar v.1 v.2⟩
      depth := fun v => Nat.find (hreach v.1 v.2)
      parent_root := Subtype.ext hpr
      depth_root := by
        simp only
        rw [Nat.find_eq_zero]; rfl
      depth_parent := by
        intro v hv
        have hvr : v.1 ≠ T.root := fun h => hv (Subtype.ext h)
        simp only
        have h1 := Nat.find_spec (hreach v.1 v.2)
        have h2 := Nat.find_spec (hreach (T.par v.1) (hpar v.1 v.2))
        set n := Nat.find (hreach v.1 v.2) with hn
        set m := Nat.find (hreach (T.par v.1) (hpar v.1 v.2)) with hm
        have hn0 : n ≠ 0 := by
          intro h0; rw [h0] at h1; exact hvr h1
        have hA : m ≤ n - 1 := by
          apply Nat.find_min'
          rw [← Function.iterate_succ_apply, show (n - 1).succ = n by omega]; exact h1
        have hB : n ≤ m + 1 := by
          apply Nat.find_min'
          rw [Function.iterate_succ_apply]; exact h2
        omega
      W := fun v => T.len v.1
      W_pos := by
        intro v hv
        exact hlen v.1 v.2 (fun h => hv (Subtype.ext h)) }
  exact ⟨B, rfl, fun v => rfl, fun v _ => rfl⟩
section Del
variable {T : WTree} (hT : T.IsGameTree) {l : ℕ} (hl : l ∈ T.leaves) (hlr : l ≠ T.root)
  (hsurv : ∃ ℓ ∈ T.leaves, ℓ ≠ l)
include hT hl hlr in
theorem l_child : l ∈ T.children (T.par l) := by
  rw [mem_children]
  refine ⟨leaf_mem hl, ?_, rfl⟩
  intro h
  have := dep_par hT (leaf_mem hl) hlr
  rw [← h] at this; omega
include hT hl hlr hsurv in
theorem rest_nonempty : ((T.children (T.par l)).erase l).Nonempty := by
  have hlc := l_child hT hl hlr
  have hpV : T.par l ∈ T.V := par_mem hT (leaf_mem hl)
  by_cases hp : T.par l = T.root
  · by_contra hne
    rw [Finset.not_nonempty_iff_eq_empty, Finset.erase_eq_empty_iff] at hne
    have hch : T.children T.root = {l} := by
      rcases hne with h | h
      · rw [hp] at h hlc; rw [h] at hlc; simp at hlc
      · rw [← hp]; exact h
    obtain ⟨ℓ, hℓ, hℓl⟩ := hsurv
    have hℓV := leaf_mem hℓ
    by_cases hℓr : ℓ = T.root
    · have := leaf_children hℓ
      rw [hℓr, hch] at this; simp at this
    · obtain ⟨w, hw, hd⟩ := exists_child_of_desc hT hℓV (desc_root hT hℓV) hℓr
      rw [hch, Finset.mem_singleton] at hw
      subst hw
      exact hℓl (desc_leaf_eq hT hℓV hl hd)
  · have hpl : T.par l ∉ T.leaves := by
      intro h; rw [leaf_children h] at hlc; simp at hlc
    have := hT.branching _ hpV hp hpl
    rw [← Finset.card_pos, Finset.card_erase_of_mem hlc]; omega
theorem delete_eq_of_not (h : ¬ (T.par l ≠ T.root ∧ ((T.children (T.par l)).erase l).card = 1)) :
    T.delete l = { T with V := T.V.erase l } := by
  unfold WTree.delete; simp only; rw [dif_neg h]
theorem delete_eq_of (h : T.par l ≠ T.root ∧ ((T.children (T.par l)).erase l).card = 1) :
    ∃ c, (T.children (T.par l)).erase l = {c} ∧
      T.delete l = WTree.mk ((T.V.erase l).erase (T.par l)) T.root
        (fun w => if w = c then T.par (T.par l) else T.par w)
        (fun w => if w = c then T.len c + T.len (T.par l) else T.len w) := by
  unfold WTree.delete; simp only; rw [dif_pos h]
  exact ⟨_, (Finset.card_eq_one.mp h.2).choose_spec, rfl⟩
structure DelFactsW (T T' : WTree) (l : ℕ) : Prop where
  game : T'.IsGameTree
  root : T'.root = T.root
  leaves_sub : T'.leaves ⊆ T.leaves
  l_not : l ∉ T'.leaves
  V_sub : T'.V ⊆ T.V
  mass_eq : ∀ z : ℕ → ℝ, (∀ v, v ∉ T'.leaves → z v = 0) →
    ∀ u ∈ T'.V, T'.mass z u = T.mass z u
  phi_eq : ∀ (k : ℕ) (z : ℕ → ℝ), 0 < pexp k → (∀ v, v ∉ T'.leaves → z v = 0) →
    T'.Phi k z = T.Phi k z
  leaves_eq : T'.leaves = T.leaves.erase l
def DelFacts (T : WTree) (l : ℕ) : Prop := DelFactsW T (T.delete l) l
include hT hl hlr hsurv in
theorem delFacts_nonsupp (h : ¬ (T.par l ≠ T.root ∧ ((T.children (T.par l)).erase l).card = 1)) :
    DelFacts T l := by
  have hdel := delete_eq_of_not (l := l) h
  set T' : WTree := { T with V := T.V.erase l } with hT'
  have hlV := leaf_mem hl
  have hlc := l_child hT hl hlr
  have hrest := rest_nonempty hT hl hlr hsurv
  set p := T.par l with hp
  have hch : ∀ v, T'.children v = (T.children v).erase l := by
    intro v; ext w
    simp only [hT', WTree.children, Finset.mem_filter, Finset.mem_erase]; tauto
  have hleaves : T'.leaves = T.leaves.erase l := by
    ext v
    rw [mem_leaves, hch]
    show (v ∈ T.V.erase l ∧ (T.children v).erase l = ∅) ↔ v ∈ T.leaves.erase l
    rw [Finset.mem_erase, Finset.mem_erase, mem_leaves]
    constructor
    · rintro ⟨⟨hvl, hv⟩, hc⟩
      refine ⟨hvl, hv, ?_⟩
      rw [Finset.erase_eq_empty_iff] at hc
      rcases hc with hc | hc
      · exact hc
      · exfalso
        have : l ∈ T.children v := by rw [hc]; simp
        have hvp : v = p := ((mem_children.1 this).2.2).symm
        rw [← hvp, hc] at hrest; simp at hrest
    · rintro ⟨hvl, hv, hc⟩
      exact ⟨⟨hvl, hv⟩, by rw [hc]; simp⟩
  have hroot : T'.root = T.root := rfl
  have hrl : T.root ≠ l := fun h => hlr h.symm
  have hlnot : l ∉ T'.leaves := by rw [hleaves]; simp
  have hdesc : T'.Desc = T.Desc := rfl
  have hmass : ∀ z : ℕ → ℝ, (∀ v, v ∉ T'.leaves → z v = 0) → ∀ u ∈ T'.V, T'.mass z u = T.mass z u := by
    intro z hz u _
    unfold WTree.mass
    rw [hdesc]
    apply Finset.sum_subset
    · intro v hv
      simp only [hT', Finset.mem_filter, Finset.mem_erase] at hv ⊢; exact ⟨hv.1.2, hv.2⟩
    · intro v hv hv'
      simp only [hT', Finset.mem_filter, Finset.mem_erase] at hv hv'
      have : v = l := by by_contra hne; exact hv' ⟨⟨hne, hv.1⟩, hv.2⟩
      subst this; exact hz _ hlnot
  have hVsub : T'.V ⊆ T.V := Finset.erase_subset _ _
  have hparV : ∀ v ∈ T.V, T.par v ≠ l := by
    intro v hv hpv
    by_cases hvr : v = T.root
    · rw [hvr, par_root hT] at hpv; exact hrl hpv
    · have hvl : v ≠ l := by
        intro hvl; rw [hvl] at hpv
        have := dep_par hT hlV hlr; rw [hpv] at this; omega
      have : v ∈ T.children l := mem_children.2 ⟨hv, hvl, hpv⟩
      rw [leaf_children hl] at this; simp at this
  unfold DelFacts; rw [hdel]
  refine ⟨?_, hroot, ?_, hlnot, hVsub, hmass, ?_, hleaves⟩
  · apply isGameTree_mk
    · show T.root ∈ T.V.erase l; exact Finset.mem_erase.2 ⟨hrl, root_mem hT⟩
    · intro v hv
      have hv' := Finset.mem_erase.1 hv
      exact Finset.mem_erase.2 ⟨hparV v hv'.2, par_mem hT hv'.2⟩
    · show T.par T.root = T.root; exact par_root hT
    · intro v hv; exact ⟨_, iterate_dep_eq_root hT (Finset.mem_erase.1 hv).2⟩
    · intro v hv hvr; exact len_pos hT (Finset.mem_erase.1 hv).2 hvr
    · intro v hv hvr hvl
      have hv' := Finset.mem_erase.1 hv
      rw [hch]
      by_cases hvp : v = p
      · have hpr : p ≠ T.root := hvp ▸ hvr
        have hc1 : ((T.children p).erase l).card ≠ 1 := fun h1 => h ⟨hpr, h1⟩
        rw [hvp]
        have := Finset.card_pos.2 hrest
        omega
      · have hln : l ∉ T.children v := by
          intro hm; exact hvp ((mem_children.1 hm).2.2).symm
        rw [Finset.erase_eq_of_notMem hln]
        apply hT.branching v hv'.2 hvr
        intro hvL; apply hvl; rw [hleaves]; exact Finset.mem_erase.2 ⟨hv'.1, hvL⟩
  · rw [hleaves]; exact Finset.erase_subset _ _
  · intro k z hp0 hz
    unfold WTree.Phi
    apply Finset.sum_subset_zero_on_sdiff
    · intro u hu
      simp only [hT', Finset.mem_erase] at hu ⊢; exact ⟨hu.1, hu.2.2⟩
    · intro u hu
      rw [Finset.mem_sdiff] at hu
      simp only [hT', Finset.mem_erase] at hu
      have : u = l := by by_contra hne; exact hu.2 ⟨hu.1.1, hne, hu.1.2⟩
      subst this
      rw [mass_leaf hT z hl, hz _ hlnot, Real.zero_rpow hp0.ne', mul_zero]
    · intro u hu
      rw [hmass z hz u (Finset.mem_of_mem_erase hu)]
include hT hl hlr hsurv in
theorem delFacts_supp (h : T.par l ≠ T.root ∧ ((T.children (T.par l)).erase l).card = 1) :
    DelFacts T l := by
  obtain ⟨c, hc, hdel⟩ := delete_eq_of h
  set p := T.par l with hp
  set g := T.par p with hg
  set T' : WTree := WTree.mk ((T.V.erase l).erase p) T.root
        (fun w => if w = c then g else T.par w)
        (fun w => if w = c then T.len c + T.len p else T.len w) with hT'
  have hlV := leaf_mem hl
  have hlc := l_child hT hl hlr
  have hpV : p ∈ T.V := par_mem hT hlV
  have hpr : p ≠ T.root := h.1
  have hgV : g ∈ T.V := par_mem hT hpV
  have hcc : c ∈ (T.children p).erase l := by rw [hc]; simp
  have hcl : c ≠ l := (Finset.mem_erase.1 hcc).1
  have hcch : c ∈ T.children p := (Finset.mem_erase.1 hcc).2
  have hcV : c ∈ T.V := (mem_children.1 hcch).1
  have hcp : T.par c = p := (mem_children.1 hcch).2.2
  have hchp : T.children p = {l, c} := by
    rw [← Finset.insert_erase hlc, hc]
  have dl := dep_par hT hlV hlr
  have dp := dep_par hT hpV hpr
  have dc := dep_child hT hcch
  have hcpne : c ≠ p := (mem_children.1 hcch).2.1
  have hcg : c ≠ g := by
    intro e
    exact hcpne (desc_antisymm hT hpV ⟨1, by show T.par p = c; rw [← hg, ← e]⟩ ⟨1, hcp⟩)
  have hgp : g ≠ p := by intro e; rw [← hg] at dp; rw [e] at dp; omega
  have hpL : p ∉ T.leaves := by intro hh; rw [leaf_children hh] at hlc; simp at hlc
  have hgl : g ≠ l := by
    intro e
    have : p ∈ T.children g := mem_children.2 ⟨hpV, hgp.symm, rfl⟩
    rw [e, leaf_children hl] at this; simp at this
  have hrl : T.root ≠ l := fun e => hlr e.symm
  have hcr : c ≠ T.root := child_ne_root hT hcch
  have hparl : ∀ v ∈ T.V, T.par v ≠ l := by
    intro v hv hpv
    by_cases hvr : v = T.root
    · rw [hvr, par_root hT] at hpv; exact hrl hpv
    · have hvl : v ≠ l := by
        intro hvl; rw [hvl] at hpv; rw [hpv] at dl; omega
      have : v ∈ T.children l := mem_children.2 ⟨hv, hvl, hpv⟩
      rw [leaf_children hl] at this; simp at this
  have hparp : ∀ v ∈ T.V, v ≠ l → v ≠ c → T.par v ≠ p := by
    intro v hv hvl hvc hpv
    by_cases hvr : v = T.root
    · rw [hvr, par_root hT] at hpv; exact hpr hpv.symm
    · have hvp : v ≠ p := by intro e; rw [e] at hpv; exact hpr (by
          have := dep_par hT hpV hpr; rw [hpv] at this; omega)
      have : v ∈ T.children p := mem_children.2 ⟨hv, hvp, hpv⟩
      rw [hchp] at this; simp at this; tauto
  have hmemV' : ∀ v, v ∈ T'.V ↔ v ∈ T.V ∧ v ≠ l ∧ v ≠ p := by
    intro v; show v ∈ (T.V.erase l).erase p ↔ _
    simp only [Finset.mem_erase]; tauto
  have hpar' : ∀ w, T'.par w = if w = c then g else T.par w := fun w => rfl
  have hchA : ∀ v, v ≠ g → v ≠ p → T'.children v = T.children v := by
    intro v hvg hvp; ext w
    rw [mem_children, mem_children, hmemV', hpar']
    by_cases hwc : w = c
    · subst hwc; simp only [if_true]
      constructor
      · rintro ⟨_, _, e⟩; exact absurd e.symm hvg
      · rintro ⟨_, _, e⟩; exact absurd (hcp ▸ e).symm hvp
    · simp only [hwc, if_false]
      constructor
      · rintro ⟨⟨hw, _, _⟩, hne, e⟩; exact ⟨hw, hne, e⟩
      · rintro ⟨hw, hne, e⟩
        refine ⟨⟨hw, ?_, ?_⟩, hne, e⟩
        · intro e2; rw [e2] at e; exact hvp e.symm
        · intro e2; rw [e2] at e; exact hvg e.symm
  have hchB : T'.children g = insert c ((T.children g).erase p) := by
    ext w
    rw [mem_children, hmemV', hpar', Finset.mem_insert, Finset.mem_erase, mem_children]
    by_cases hwc : w = c
    · subst hwc; simp only [if_true, true_or, iff_true]; exact ⟨⟨hcV, hcl, hcpne⟩, hcg, trivial⟩
    · simp only [hwc, if_false, false_or]
      constructor
      · rintro ⟨⟨hw, _, hwp⟩, hne, e⟩; exact ⟨hwp, hw, hne, e⟩
      · rintro ⟨hwp, hw, hne, e⟩
        refine ⟨⟨hw, ?_, hwp⟩, hne, e⟩
        intro e2; rw [e2] at e; exact hgp e.symm
  have hcg' : c ∉ (T.children g).erase p := by
    intro hm; have := (mem_children.1 (Finset.mem_erase.1 hm).2).2.2; rw [hcp] at this; exact hgp this.symm
  have hleaves : T'.leaves = T.leaves.erase l := by
    ext v
    rw [mem_leaves, hmemV']
    rw [Finset.mem_erase (s := T.leaves), mem_leaves]
    constructor
    · rintro ⟨⟨hv, hvl, hvp⟩, hch⟩
      have hvg : v ≠ g := by intro e; rw [e, hchB] at hch; simp at hch
      exact ⟨hvl, hv, by rw [← hchA v hvg hvp]; exact hch⟩
    · rintro ⟨hvl, hv, hch⟩
      have hvp : v ≠ p := by intro e; rw [e] at hch; rw [hch] at hlc; simp at hlc
      have hvg : v ≠ g := by
        intro e
        have : p ∈ T.children g := mem_children.2 ⟨hpV, hgp.symm, rfl⟩
        rw [← e, hch] at this; simp at this
      exact ⟨⟨hv, hvl, hvp⟩, by rw [hchA v hvg hvp]; exact hch⟩
  have hlnot : l ∉ T'.leaves := by rw [hleaves]; simp
  have hVsub : T'.V ⊆ T.V := fun v hv => ((hmemV' v).1 hv).1
  have hpar'V : ∀ v ∈ T'.V, T'.par v ∈ T'.V := by
    intro v hv
    obtain ⟨hv, hvl, hvp⟩ := (hmemV' v).1 hv
    rw [hpar', hmemV']
    by_cases hvc : v = c
    · simp only [hvc, if_true]; exact ⟨hgV, hgl, hgp⟩
    · simp only [hvc, if_false]; exact ⟨par_mem hT hv, hparl v hv, hparp v hv hvl hvc⟩
  have hstep : ∀ w, ∃ j, T'.par w = T.par^[j] w := by
    intro w; rw [hpar']
    by_cases hwc : w = c
    · subst hwc; refine ⟨2, ?_⟩; simp only [if_true]; show g = T.par (T.par w); rw [hcp]
    · exact ⟨1, by simp [hwc]⟩
  have hDto : ∀ v u, T'.Desc v u → T.Desc v u := by
    intro v u ⟨n, hn⟩
    induction n generalizing u with
    | zero => exact ⟨0, hn⟩
    | succ n ih =>
      obtain ⟨m, hm⟩ := ih _ rfl
      obtain ⟨j, hj⟩ := hstep (T'.par^[n] v)
      refine ⟨j + m, ?_⟩
      rw [← hn, Function.iterate_succ_apply', hj, ← hm, Function.iterate_add_apply]
  have hDfrom : ∀ m v u, v ∈ T'.V → u ∈ T'.V → T.par^[m] v = u → T'.Desc v u := by
    intro m
    induction m using Nat.strong_induction_on with
    | _ m ih =>
      intro v u hv hu hm
      rcases m with _ | m
      · exact ⟨0, hm⟩
      · obtain ⟨hvV, hvl, hvp⟩ := (hmemV' v).1 hv
        by_cases hvr : v = T.root
        · rw [hvr, iterate_root hT] at hm; rw [hvr, hm]; exact desc_refl _
        by_cases hvc : v = c
        · subst hvc
          have hu' := (hmemV' u).1 hu
          rcases m with _ | m
          · have hm' : T.par v = u := hm
            rw [hcp] at hm'; exact absurd hm'.symm hu'.2.2
          · have : T.par^[m] g = u := by
              rw [← hm, Function.iterate_succ_apply, Function.iterate_succ_apply, hcp]
            obtain ⟨n, hn⟩ := ih m (by omega) g u (by rw [hmemV']; exact ⟨hgV, hgl, hgp⟩) hu this
            refine ⟨n + 1, ?_⟩
            rw [Function.iterate_succ_apply, hpar']; simp only [if_true]; exact hn
        · have hpv : T.par v ∈ T'.V := by
            rw [hmemV']; exact ⟨par_mem hT hvV, hparl v hvV, hparp v hvV hvl hvc⟩
          obtain ⟨n, hn⟩ := ih m (by omega) (T.par v) u hpv hu
            (by rw [← hm, Function.iterate_succ_apply])
          refine ⟨n + 1, ?_⟩
          rw [Function.iterate_succ_apply, hpar']; simp only [hvc, if_false]; exact hn
  have hmass : ∀ z : ℕ → ℝ, (∀ v, v ∉ T'.leaves → z v = 0) → ∀ u ∈ T'.V, T'.mass z u = T.mass z u := by
    intro z hz u hu
    unfold WTree.mass
    have h1 : T'.V.filter (fun v => T'.Desc v u) = T'.V.filter (fun v => T.Desc v u) := by
      apply Finset.filter_congr
      intro v hv
      exact ⟨hDto v u, fun ⟨m, hm⟩ => hDfrom m v u hv hu hm⟩
    rw [h1]
    apply Finset.sum_subset
    · intro v hv; rw [Finset.mem_filter] at hv ⊢; exact ⟨hVsub hv.1, hv.2⟩
    · intro v hv hv'
      apply hz
      intro hvL
      exact hv' (Finset.mem_filter.2 ⟨(mem_leaves.1 hvL).1, (Finset.mem_filter.1 hv).2⟩)
  have hpL' : p ∉ T'.leaves := fun hh => ((hmemV' p).1 (mem_leaves.1 hh).1).2.2 rfl
  unfold DelFacts; rw [hdel]
  refine ⟨?_, rfl, ?_, hlnot, hVsub, hmass, ?_, hleaves⟩
  · apply isGameTree_mk
    · exact (hmemV' _).2 ⟨root_mem hT, hrl, hpr.symm⟩
    · exact hpar'V
    · show (if T.root = c then g else T.par T.root) = T.root
      rw [if_neg (fun e => hcr e.symm), par_root hT]
    · intro v hv
      exact hDfrom _ v T.root hv ((hmemV' _).2 ⟨root_mem hT, hrl, hpr.symm⟩)
        (iterate_dep_eq_root hT ((hmemV' v).1 hv).1)
    · intro v hv hvr
      show 0 < (if v = c then T.len c + T.len p else T.len v)
      have hv' := (hmemV' v).1 hv
      split_ifs
      · have := len_pos hT hcV hcr; have := len_pos hT hpV hpr; linarith
      · exact len_pos hT hv'.1 hvr
    · intro v hv hvr hvL
      have hv' := (hmemV' v).1 hv
      by_cases hvg : v = g
      · rw [hvg, hchB, Finset.card_insert_of_notMem hcg', Finset.card_erase_of_mem
          (mem_children.2 ⟨hpV, hgp.symm, rfl⟩)]
        have hgL : g ∉ T.leaves := by
          intro hh
          have : p ∈ T.children g := mem_children.2 ⟨hpV, hgp.symm, rfl⟩
          rw [leaf_children hh] at this; simp at this
        have := hT.branching g hgV (hvg ▸ hvr) hgL
        omega
      · rw [hchA v hvg hv'.2.2]
        apply hT.branching v hv'.1 hvr
        intro hh; apply hvL; rw [hleaves]; exact Finset.mem_erase.2 ⟨hv'.2.1, hh⟩
  · rw [hleaves]; exact Finset.erase_subset _ _
  · intro k z hq hz
    have hzl : T.mass z l = 0 := by rw [mass_leaf hT z hl, hz l hlnot]
    have hmp : T.mass z p = T.mass z c := by
      rw [mass_eq hT z hpV, hchp, Finset.sum_pair hcl.symm, hz p hpL', hzl]; ring
    unfold WTree.Phi
    have h1 : ∑ u ∈ T'.V.erase T'.root, T'.len u * T'.mass z u ^ pexp k =
        ∑ u ∈ T'.V.erase T.root, (T.len u * T.mass z u ^ pexp k +
          if u = c then T.len p * T.mass z c ^ pexp k else 0) := by
      apply Finset.sum_congr rfl
      intro u hu
      rw [hmass z hz u (Finset.mem_of_mem_erase hu)]
      show (if u = c then T.len c + T.len p else T.len u) * _ = _
      split_ifs with huc
      · subst huc; ring
      · ring
    have hcmem : c ∈ T'.V.erase T.root :=
      Finset.mem_erase.2 ⟨hcr, (hmemV' c).2 ⟨hcV, hcl, hcpne⟩⟩
    rw [h1, Finset.sum_add_distrib, Finset.sum_ite_eq' _ c, if_pos hcmem]
    have hset : T.V.erase T.root = insert l (insert p (T'.V.erase T.root)) := by
      ext v
      simp only [Finset.mem_insert, Finset.mem_erase, hmemV']
      constructor
      · rintro ⟨hvr, hv⟩; tauto
      · rintro (rfl | rfl | ⟨hvr, hv, _, _⟩)
        · exact ⟨hlr, hlV⟩
        · exact ⟨hpr, hpV⟩
        · exact ⟨hvr, hv⟩
    have hl1 : l ∉ insert p (T'.V.erase T.root) := by
      simp only [Finset.mem_insert, Finset.mem_erase, hmemV']
      rintro (e | ⟨_, _, e, _⟩)
      · have hh := leaf_children hl; rw [e, hchp] at hh; simp at hh
      · exact e rfl
    have hp1 : p ∉ T'.V.erase T.root := by
      simp only [Finset.mem_erase, hmemV']; rintro ⟨_, _, _, e⟩; exact e rfl
    rw [hset, Finset.sum_insert hl1, Finset.sum_insert hp1, hzl, hmp,
      Real.zero_rpow hq.ne', mul_zero, zero_add]
    ring
include hT hl hlr hsurv in
theorem delFacts : DelFacts T l := by
  by_cases h : T.par l ≠ T.root ∧ ((T.children (T.par l)).erase l).card = 1
  · exact delFacts_supp hT hl hlr hsurv h
  · exact delFacts_nonsupp hT hl hlr hsurv h
end Del
end
end CollectiveTreeExploration.Async.DELB


namespace CollectiveTreeExploration.Async.DELB
open scoped BigOperators
open CollectiveTreeExploration.Async
open Classical
noncomputable section
theorem eps_pos' {k : ℕ} (hk : 2 ≤ k) : 0 < eps k := by
  unfold eps
  have h2 : (2 : ℝ) ≤ k := by exact_mod_cast hk
  have : (1 : ℝ) < 2 * k := by linarith
  exact div_pos (Real.log_pos (by norm_num)) (Real.log_pos this)
theorem tangent_rpow {e a b : ℝ} (he : 0 < e) (ha : 0 ≤ a) (hb : 0 ≤ b) :
    b ^ (1 + e) + (1 + e) * b ^ e * (a - b) ≤ a ^ (1 + e) := by
  rcases hb.lt_or_eq with hb | hb
  · have hs : -1 ≤ a / b - 1 := by
      have : 0 ≤ a / b := div_nonneg ha hb.le
      linarith
    have h := one_add_mul_self_le_rpow_one_add hs (p := 1 + e) (by linarith)
    rw [show 1 + (a / b - 1) = a / b by ring, Real.div_rpow ha hb.le] at h
    have hbp : 0 < b ^ (1 + e) := Real.rpow_pos_of_pos hb _
    have key : b ^ (1 + e) * (1 + (1 + e) * (a / b - 1)) ≤ a ^ (1 + e) := by
      have := mul_le_mul_of_nonneg_left h hbp.le
      rwa [mul_div_cancel₀ _ hbp.ne'] at this
    have hbe : b ^ (1 + e) = b ^ e * b := by
      rw [Real.rpow_add hb, Real.rpow_one, mul_comm]
    calc b ^ (1 + e) + (1 + e) * b ^ e * (a - b)
        = b ^ (1 + e) * (1 + (1 + e) * (a / b - 1)) := by
          rw [hbe]; field_simp
      _ ≤ _ := key
  · subst hb
    rw [Real.zero_rpow (by linarith), Real.zero_rpow he.ne']
    simp only [mul_zero, zero_mul, add_zero]
    exact Real.rpow_nonneg ha _
theorem mass_sub (T : WTree) (y y' : ℕ → ℝ) (u : ℕ) :
    T.mass (fun v => y' v - y v) u = T.mass y' u - T.mass y u := by
  unfold WTree.mass; rw [Finset.sum_sub_distrib]
theorem mass_nonneg (T : WTree) {y : ℕ → ℝ} (hy : ∀ v, 0 ≤ y v) (u : ℕ) : 0 ≤ T.mass y u := by
  unfold WTree.mass; exact Finset.sum_nonneg (fun v _ => hy v)
theorem lemma_3_10_main (k : ℕ) (hk : 2 ≤ k) (T : WTree) (hT : T.IsGameTree) (l : ℕ)
    (hl : l ∈ T.leaves) (hlr : l ≠ T.root) (hsurv : ∃ ℓ ∈ T.leaves, ℓ ≠ l) :
    eps k * T.len l * T.fracMin k l ^ pexp k ≤
      (T.delete l).Phi k ((T.delete l).fracMin k) - T.Phi k (T.fracMin k) := by
  have hD : DelFacts T l := delFacts hT hl hlr hsurv
  unfold DelFacts at hD
  set T' := T.delete l with hT'
  have he := eps_pos' hk
  have hq : 0 < pexp k := by unfold pexp; linarith
  obtain ⟨hmin, -, -, hFO, -⟩ := Aux.fracMin_static k hk T hT
  obtain ⟨hmin', -, -, -, -⟩ := Aux.fracMin_static k hk T' hD.game
  set y := T.fracMin k with hy
  set y' := T'.fracMin k with hy'
  have hcfg := hmin.1
  have hcfg' := hmin'.1
  have hy'0 : ∀ v, v ∉ T'.leaves → y' v = 0 := hcfg'.1
  rw [hD.phi_eq k y' hq hy'0]
  have hz : ∀ v, v ∉ T.leaves → (fun v => y' v - y v) v = 0 := by
    intro v hv
    simp only
    rw [hy'0 v (fun h => hv (hD.leaves_sub h)), hcfg.1 v hv]; ring
  have hsum' : ∑ ℓ ∈ T.leaves, y' ℓ = k := by
    rw [← hcfg'.2.2]
    symm
    apply Finset.sum_subset hD.leaves_sub
    intro v _ hv; exact hy'0 v hv
  have hlin := sum_mul_mass_leaves hT (fun u => T.len u * T.mass y u ^ eps k) _ hz
  have hlin0 : ∑ u ∈ T.V.erase T.root, (T.len u * T.mass y u ^ eps k) *
      (T.mass y' u - T.mass y u) = 0 := by
    have : ∀ u, T.mass (fun v => y' v - y v) u = T.mass y' u - T.mass y u :=
      mass_sub T y y'
    simp only [this] at hlin
    rw [hlin]
    rw [Finset.sum_congr rfl (fun ℓ hℓ => by rw [hFO ℓ hℓ])]
    rw [← Finset.sum_mul, Finset.sum_sub_distrib, hsum', hcfg.2.2]; ring
  unfold WTree.Phi
  rw [← Finset.sum_sub_distrib]
  have hlmem : l ∈ T.V.erase T.root := Finset.mem_erase.2 ⟨hlr, leaf_mem hl⟩
  have hml : T.mass y l = y l := mass_leaf hT y hl
  have hml' : T.mass y' l = 0 := by rw [mass_leaf hT y' hl, hy'0 l hD.l_not]
  have hpe : pexp k = 1 + eps k := rfl
  have hterm : ∀ u ∈ T.V.erase T.root,
      (T.len u * T.mass y u ^ eps k) * (1 + eps k) * (T.mass y' u - T.mass y u) +
        (if u = l then eps k * T.len l * y l ^ pexp k else 0) ≤
      T.len u * T.mass y' u ^ pexp k - T.len u * T.mass y u ^ pexp k := by
    intro u hu
    have hd : 0 ≤ T.len u :=
      (len_pos hT (Finset.mem_of_mem_erase hu) (Finset.ne_of_mem_erase hu)).le
    have hm := mass_nonneg T hcfg.2.1 u
    have hm' := mass_nonneg T hcfg'.2.1 u
    split_ifs with hul
    · subst hul
      rw [hml, hml', hpe, Real.zero_rpow (by linarith)]
      have hyl : 0 ≤ y u := hcfg.2.1 u
      have hyu : y u ^ eps k * y u = y u ^ (1 + eps k) := by
        rw [Real.rpow_add' hyl (by linarith), Real.rpow_one, mul_comm]
      have e1 : T.len u * y u ^ eps k * (1 + eps k) * (0 - y u) =
          -(1 + eps k) * T.len u * (y u ^ eps k * y u) := by ring
      rw [e1, hyu]; linarith
    · have := tangent_rpow he hm' hm
      rw [hpe]
      have h2 := mul_le_mul_of_nonneg_left this hd
      nlinarith [h2]
  have hsum := Finset.sum_le_sum hterm
  rw [Finset.sum_add_distrib, Finset.sum_ite_eq' _ l, if_pos hlmem] at hsum
  have h0 : ∑ u ∈ T.V.erase T.root, T.len u * T.mass y u ^ eps k * (1 + eps k) *
      (T.mass y' u - T.mass y u) = 0 := by
    rw [Finset.sum_congr rfl (fun u _ => show T.len u * T.mass y u ^ eps k * (1 + eps k) *
      (T.mass y' u - T.mass y u) = (1 + eps k) * (T.len u * T.mass y u ^ eps k *
      (T.mass y' u - T.mass y u)) by ring), ← Finset.mul_sum, hlin0, mul_zero]
  rw [h0, zero_add] at hsum
  exact hsum
end
end CollectiveTreeExploration.Async.DELB


namespace CollectiveTreeExploration.Async.DELB
open scoped BigOperators
open CollectiveTreeExploration.Async
open Classical
noncomputable section
theorem desc_par_of_ne {T : WTree} {v u : ℕ} (h : T.Desc v u) (hne : v ≠ u) :
    T.Desc (T.par v) u := by
  obtain ⟨n, hn⟩ := h
  cases n with
  | zero => exact absurd hn hne
  | succ m => exact ⟨m, by rw [← Function.iterate_succ_apply]; exact hn⟩
theorem exists_leaf_below {T : WTree} (hT : T.IsGameTree) {u : ℕ} (hu : u ∈ T.V) :
    ∃ ℓ ∈ T.leaves, T.Desc ℓ u := by
  have hne : (T.V.filter (fun v => T.Desc v u)).Nonempty :=
    ⟨u, Finset.mem_filter.2 ⟨hu, desc_refl u⟩⟩
  obtain ⟨v, hv, hmax⟩ := Finset.exists_max_image _ (dep T hT) hne
  simp only [Finset.mem_filter] at hv
  refine ⟨v, mem_leaves.2 ⟨hv.1, ?_⟩, hv.2⟩
  rw [Finset.eq_empty_iff_forall_notMem]
  intro w hw
  have h1 := dep_child hT hw
  have h2 := hmax w (Finset.mem_filter.2 ⟨(mem_children.1 hw).1, desc_trans (desc_of_child hw (desc_refl w)) hv.2⟩)
  omega
theorem mass_ge_one {T : WTree} {y : ℕ → ℝ} (hy : ∀ v, 0 ≤ y v) {a u : ℕ} (ha : a ∈ T.V)
    (hd : T.Desc a u) : y a ≤ T.mass y u := by
  unfold WTree.mass
  exact Finset.single_le_sum (fun v _ => hy v) (Finset.mem_filter.2 ⟨ha, hd⟩)
theorem mass_ge_two {T : WTree} {y : ℕ → ℝ} (hy : ∀ v, 0 ≤ y v) {a b u : ℕ} (hab : a ≠ b)
    (ha : a ∈ T.V) (hb : b ∈ T.V) (hda : T.Desc a u) (hdb : T.Desc b u) :
    y a + y b ≤ T.mass y u := by
  unfold WTree.mass
  rw [← Finset.sum_pair hab]
  apply Finset.sum_le_sum_of_subset_of_nonneg
  · intro v hv
    rcases Finset.mem_insert.1 hv with rfl | hv
    · exact Finset.mem_filter.2 ⟨ha, hda⟩
    · rw [Finset.mem_singleton.1 hv]; exact Finset.mem_filter.2 ⟨hb, hdb⟩
  · intro v _ _; exact hy v
theorem mass_leaves {T : WTree} {z : ℕ → ℝ} (hz : ∀ v, v ∉ T.leaves → z v = 0) (u : ℕ) :
    T.mass z u = ∑ ℓ ∈ T.leaves.filter (fun v => T.Desc v u), z ℓ := by
  unfold WTree.mass
  symm
  apply Finset.sum_subset
  · intro v hv
    rw [Finset.mem_filter] at *
    exact ⟨leaf_mem hv.1, hv.2⟩
  · intro v hv hv'
    apply hz
    intro hvl
    exact hv' (Finset.mem_filter.2 ⟨hvl, (Finset.mem_filter.1 hv).2⟩)
section Sib
variable {T : WTree} (hT : T.IsGameTree) {l : ℕ} (hl : l ∈ T.leaves) (hlr : l ≠ T.root)
  (hsurv : ∃ ℓ ∈ T.leaves, ℓ ≠ l)
include hT hl hlr hsurv in
theorem exists_sib_leaf : ∃ ℓ ∈ T.leaves, ℓ ≠ l ∧ T.Desc ℓ (T.par l) := by
  obtain ⟨c, hc⟩ := rest_nonempty hT hl hlr hsurv
  have hcl := Finset.ne_of_mem_erase hc
  have hcc := Finset.mem_of_mem_erase hc
  obtain ⟨ℓ, hℓ, hd⟩ := exists_leaf_below hT (mem_children.1 hcc).1
  refine ⟨ℓ, hℓ, ?_, desc_of_child hcc hd⟩
  rintro rfl
  have hlc := l_child hT hl hlr
  exact hcl (child_unique hT (leaf_mem hl) hcc hlc hd (desc_refl _))
include hT hl hlr hsurv in
theorem exists_other_leaf_below {u : ℕ} (hu : u ∈ T.V) (hul : u ≠ l) :
    ∃ ℓ ∈ T.leaves, ℓ ≠ l ∧ T.Desc ℓ u := by
  by_cases hd : T.Desc l u
  · obtain ⟨ℓ, hℓ, hne, hdl⟩ := exists_sib_leaf hT hl hlr hsurv
    exact ⟨ℓ, hℓ, hne, desc_trans hdl (desc_par_of_ne hd (Ne.symm hul))⟩
  · obtain ⟨ℓ, hℓ, hdl⟩ := exists_leaf_below hT hu
    exact ⟨ℓ, hℓ, by rintro rfl; exact hd hdl, hdl⟩
end Sib
theorem setLen_isGameTree {T : WTree} (hT : T.IsGameTree) (l : ℕ) {L : ℝ} (hL : 0 < L) :
    (T.setLen l L).IsGameTree := by
  obtain ⟨B, hB⟩ := hT.positiveTree
  refine ⟨⟨{ B with W := fun v => if v.val = l then L else B.W v, W_pos := ?_ }, ?_⟩, ?_⟩
  · intro v hv
    split_ifs
    · exact hL
    · exact B.W_pos v hv
  · refine ⟨hB.1, hB.2.1, ?_⟩
    intro v hv
    dsimp only [WTree.setLen]
    by_cases h : v.val = l
    · simp [h]
    · simp only [h, if_false]; rw [Function.update_of_ne h]; exact hB.2.2 v hv
  · exact hT.branching
theorem setLen_setLen (T : WTree) (l : ℕ) (L L' : ℝ) :
    (T.setLen l L).setLen l L' = T.setLen l L' := by
  cases T; simp [WTree.setLen]
theorem setLen_self (T : WTree) (l : ℕ) : T.setLen l (T.len l) = T := by
  cases T; simp [WTree.setLen]
theorem setLen_len_self (T : WTree) (l : ℕ) (L : ℝ) : (T.setLen l L).len l = L := by
  simp [WTree.setLen]
theorem setLen_len_ne (T : WTree) (l : ℕ) (L : ℝ) {u : ℕ} (h : u ≠ l) :
    (T.setLen l L).len u = T.len u := by
  simp [WTree.setLen, Function.update_of_ne h]
theorem Phi_setLen (T : WTree) {l : ℕ} (hl : l ∈ T.V.erase T.root) (k : ℕ) (L : ℝ)
    (z : ℕ → ℝ) :
    (T.setLen l L).Phi k z = T.Phi k z + (L - T.len l) * T.mass z l ^ pexp k := by
  unfold WTree.Phi
  have : ∀ u ∈ T.V.erase T.root, (T.setLen l L).len u * (T.setLen l L).mass z u ^ pexp k =
      T.len u * T.mass z u ^ pexp k +
        (if u = l then (L - T.len l) * T.mass z l ^ pexp k else 0) := by
    intro u _
    by_cases h : u = l
    · subst h; rw [if_pos rfl, setLen_len_self]; show L * T.mass z u ^ pexp k = _; ring
    · rw [if_neg h, setLen_len_ne T l L h, add_zero]; rfl
  show ∑ u ∈ T.V.erase T.root, _ = _
  rw [Finset.sum_congr rfl this, Finset.sum_add_distrib, Finset.sum_ite_eq' _ l, if_pos hl]
theorem OT_le_setLen (T : WTree) (l : ℕ) {L : ℝ} (hL : T.len l ≤ L) (y y' : ℕ → ℝ) :
    T.OT y y' ≤ (T.setLen l L).OT y y' := by
  unfold WTree.OT
  apply Finset.sum_le_sum
  intro u _
  apply mul_le_mul_of_nonneg_right _ (abs_nonneg _)
  by_cases h : u = l
  · subst h; rw [setLen_len_self]; exact hL
  · rw [setLen_len_ne T l L h]
end
end CollectiveTreeExploration.Async.DELB


namespace CollectiveTreeExploration.Async.DELB
open scoped BigOperators
open CollectiveTreeExploration.Async
open Classical
noncomputable section
theorem setLen_mass (T : WTree) (l : ℕ) (L : ℝ) (z : ℕ → ℝ) (u : ℕ) :
    (T.setLen l L).mass z u = T.mass z u := rfl
theorem setLen_leaves (T : WTree) (l : ℕ) (L : ℝ) : (T.setLen l L).leaves = T.leaves := rfl
theorem setLen_pathVerts (T : WTree) (l : ℕ) (L : ℝ) (a b : ℕ) :
    (T.setLen l L).pathVerts a b = T.pathVerts a b := rfl
theorem setLen_V (T : WTree) (l : ℕ) (L : ℝ) : (T.setLen l L).V = T.V := rfl
theorem setLen_root (T : WTree) (l : ℕ) (L : ℝ) : (T.setLen l L).root = T.root := rfl
theorem setLen_par (T : WTree) (l : ℕ) (L : ℝ) : (T.setLen l L).par = T.par := rfl
def Y (k : ℕ) (T : WTree) (l : ℕ) (L : ℝ) : ℕ → ℝ := (T.setLen l L).fracMin k
def Dy (k : ℕ) (T : WTree) (l : ℕ) (L : ℝ) : ℕ → ℝ := (T.setLen l L).ydot k l
def sgn (T : WTree) (l u : ℕ) : ℝ := if u ∈ T.pathVerts l T.root then -1 else 1
theorem half_le_rpow_eps {k : ℕ} (hk : 2 ≤ k) {x : ℝ} (hx : 1 / 2 ≤ x) : 1 / 2 ≤ x ^ eps k := by
  have he := eps_pos' hk
  have he1 : eps k ≤ 1 := by
    unfold eps
    have h2 : (2 : ℝ) ≤ k := by exact_mod_cast hk
    rw [div_le_one (Real.log_pos (by linarith))]
    apply Real.log_le_log (by norm_num); linarith
  calc (1 / 2 : ℝ) ≤ (1 / 2) ^ eps k := by
        have := Real.rpow_le_rpow_of_exponent_ge (x := 1/2) (by norm_num) (by norm_num) he1
        simpa using this
    _ ≤ x ^ eps k := Real.rpow_le_rpow (by norm_num) hx he.le
theorem eps_le_one' {k : ℕ} (hk : 2 ≤ k) : eps k ≤ 1 := by
  unfold eps
  have h2 : (2 : ℝ) ≤ k := by exact_mod_cast hk
  rw [div_le_one (Real.log_pos (by linarith))]
  apply Real.log_le_log (by norm_num); linarith
section Y
variable {k : ℕ} (hk : 2 ≤ k) {T : WTree} (hT : T.IsGameTree) {l : ℕ} (hl : l ∈ T.leaves)
  (hlr : l ≠ T.root)
include hk hT in
theorem Y_cfg {L : ℝ} (hL : 0 < L) : T.IsFracConfig k (Y k T l L) :=
  (Aux.fracMin_static k hk (T.setLen l L) (setLen_isGameTree hT l hL)).1.1
include hk hT in
theorem Y_pos {L : ℝ} (hL : 0 < L) {ℓ : ℕ} (hℓ : ℓ ∈ T.leaves) : 0 < Y k T l L ℓ :=
  (Aux.fracMin_static k hk (T.setLen l L) (setLen_isGameTree hT l hL)).2.2.1 ℓ hℓ
include hk hT in
theorem Y_min {L : ℝ} (hL : 0 < L) {w : ℕ → ℝ} (hw : T.IsFracConfig k w) :
    (T.setLen l L).Phi k (Y k T l L) ≤ (T.setLen l L).Phi k w :=
  (Aux.fracMin_static k hk (T.setLen l L) (setLen_isGameTree hT l hL)).1.2 w hw
theorem Y_len : Y k T l (T.len l) = T.fracMin k := by
  unfold Y; rw [setLen_self]
include hk hT hl hlr in
theorem hasDerivAt_Y {L : ℝ} (hL : 0 < L) (v : ℕ) :
    HasDerivAt (fun L' => Y k T l L' v) (Dy k T l L v) L := by
  have h := (lemma_3_1 k hk (T.setLen l L) (setLen_isGameTree hT l hL)).2.2 l hl hlr
  have h1 := h.1 v
  simp only [setLen_setLen, setLen_len_self] at h1
  exact h1
include hk hT hl hlr in
theorem hasDerivAt_massY {L : ℝ} (hL : 0 < L) (u : ℕ) :
    HasDerivAt (fun L' => T.mass (Y k T l L') u) (T.mass (Dy k T l L) u) L := by
  unfold WTree.mass
  exact HasDerivAt.fun_sum (fun v _ => hasDerivAt_Y hk hT hl hlr hL v)
include hk hT hl hlr in
theorem sgn_deriv_nonneg {L : ℝ} (hL : 0 < L) {u : ℕ} (hu : u ∈ T.V) :
    0 ≤ sgn T l u * T.mass (Dy k T l L) u := by
  have h := (lemma_3_1 k hk (T.setLen l L) (setLen_isGameTree hT l hL)).2.2 l hl hlr
  unfold sgn
  split_ifs with hp
  · have : T.mass (Dy k T l L) u ≤ 0 := h.2.1 u hp
    linarith
  · have : 0 ≤ T.mass (Dy k T l L) u := h.2.2 u hu hp
    linarith
include hk hT hl hlr in
theorem monotoneOn_sgn_mass {u : ℕ} (hu : u ∈ T.V) :
    MonotoneOn (fun L => sgn T l u * T.mass (Y k T l L) u) (Set.Ioi 0) := by
  apply monotoneOn_of_deriv_nonneg (convex_Ioi 0)
  · intro L hL
    exact ((hasDerivAt_massY hk hT hl hlr hL u).const_mul (sgn T l u)).continuousAt.continuousWithinAt
  · intro L hL; rw [interior_Ioi] at hL
    exact ((hasDerivAt_massY hk hT hl hlr hL u).const_mul (sgn T l u)).differentiableAt.differentiableWithinAt
  · intro L hL; rw [interior_Ioi] at hL
    rw [((hasDerivAt_massY hk hT hl hlr hL u).const_mul (sgn T l u)).deriv]
    exact sgn_deriv_nonneg hk hT hl hlr hL hu
include hT in
theorem l_mem_path (hl : l ∈ T.leaves) (hlr : l ≠ T.root) : l ∈ T.pathVerts l T.root := by
  unfold WTree.pathVerts
  exact Finset.mem_filter.2 ⟨leaf_mem hl, desc_refl l, desc_root hT (leaf_mem hl), hlr⟩
include hk hT hl hlr in
theorem mass_mono {L : ℝ} (hL : T.len l ≤ L) {u : ℕ} (hu : u ∈ T.V) :
    (u ∉ T.pathVerts l T.root → T.mass (T.fracMin k) u ≤ T.mass (Y k T l L) u) ∧
    (u ∈ T.pathVerts l T.root → T.mass (Y k T l L) u ≤ T.mass (T.fracMin k) u) := by
  have h0 : 0 < T.len l := len_pos hT (leaf_mem hl) hlr
  have hm := monotoneOn_sgn_mass hk hT hl hlr hu (Set.mem_Ioi.2 h0)
    (Set.mem_Ioi.2 (lt_of_lt_of_le h0 hL)) hL
  simp only [Y_len] at hm
  unfold sgn at hm
  constructor
  · intro hp; rw [if_neg hp] at hm; linarith
  · intro hp; rw [if_pos hp] at hm; linarith
end Y
end
end CollectiveTreeExploration.Async.DELB


namespace CollectiveTreeExploration.Async.DELB
open scoped BigOperators
open CollectiveTreeExploration.Async
open Classical
noncomputable section
theorem mem_pathVerts {T : WTree} {a b u : ℕ} :
    u ∈ T.pathVerts a b ↔ u ∈ T.V ∧ T.Desc a u ∧ T.Desc u b ∧ u ≠ b := by
  unfold WTree.pathVerts; rw [Finset.mem_filter]
section C
variable {k : ℕ} (hk : 2 ≤ k) {T : WTree} (hT : T.IsGameTree) {l : ℕ} (hl : l ∈ T.leaves)
  (hlr : l ≠ T.root) (hsurv : ∃ ℓ ∈ T.leaves, ℓ ≠ l)
include hT hl in
theorem not_mem_path_of_leaf {ℓ : ℕ} (hℓ : ℓ ∈ T.leaves) (hne : ℓ ≠ l) :
    ℓ ∉ T.pathVerts l T.root := by
  intro h
  exact hne (desc_leaf_eq hT (leaf_mem hl) hℓ (mem_pathVerts.1 h).2.1).symm
include hk hT hl hlr in
theorem Yl_le {L : ℝ} (hL : T.len l ≤ L) : Y k T l L l ≤ T.fracMin k l := by
  have := (mass_mono hk hT hl hlr hL (leaf_mem hl)).2 (l_mem_path hT hl hlr)
  rwa [mass_leaf hT _ hl, mass_leaf hT _ hl] at this
include hk hT hl hlr in
theorem Yother_ge {L : ℝ} (hL : T.len l ≤ L) {ℓ : ℕ} (hℓ : ℓ ∈ T.leaves) (hne : ℓ ≠ l) :
    T.fracMin k ℓ ≤ Y k T l L ℓ := by
  have := (mass_mono hk hT hl hlr hL (leaf_mem hℓ)).1 (not_mem_path_of_leaf hT hl hℓ hne)
  rwa [mass_leaf hT _ hℓ, mass_leaf hT _ hℓ] at this
include hk hT hl hlr in
theorem incr_le {L : ℝ} (hL : T.len l ≤ L) {u : ℕ} (hnd : ¬ T.Desc l u) :
    T.mass (Y k T l L) u - T.mass (T.fracMin k) u ≤ T.fracMin k l - Y k T l L l := by
  have h0 : 0 < T.len l := len_pos hT (leaf_mem hl) hlr
  have hL0 : 0 < L := lt_of_lt_of_le h0 hL
  have hc := Y_cfg hk hT (l := l) hL0
  have hc0 := (Aux.fracMin_static k hk T hT).1.1
  rw [mass_leaves hc.1, mass_leaves hc0.1, ← Finset.sum_sub_distrib]
  have hsub : T.leaves.filter (fun v => T.Desc v u) ⊆ T.leaves.erase l := by
    intro v hv
    rw [Finset.mem_filter] at hv
    exact Finset.mem_erase.2 ⟨by rintro rfl; exact hnd hv.2, hv.1⟩
  have hnn : ∀ v ∈ T.leaves.erase l, 0 ≤ Y k T l L v - T.fracMin k v := by
    intro v hv
    have := Yother_ge hk hT hl hlr hL (Finset.mem_of_mem_erase hv) (Finset.ne_of_mem_erase hv)
    linarith
  calc ∑ v ∈ T.leaves.filter (fun v => T.Desc v u), (Y k T l L v - T.fracMin k v)
      ≤ ∑ v ∈ T.leaves.erase l, (Y k T l L v - T.fracMin k v) :=
        Finset.sum_le_sum_of_subset_of_nonneg hsub (fun v hv _ => hnn v hv)
    _ = T.fracMin k l - Y k T l L l := by
        have e1 := Finset.add_sum_erase T.leaves (fun v => Y k T l L v - T.fracMin k v) hl
        rw [Finset.sum_sub_distrib, Finset.sum_sub_distrib (s := T.leaves), hc.2.2, hc0.2.2] at e1
        rw [Finset.sum_sub_distrib]
        linarith
include hT hl hlr in
theorem path_split {ℓ0 : ℕ} (hℓ0 : ℓ0 ∈ T.V) (hd : T.Desc ℓ0 (T.par l)) (f : ℕ → ℝ) :
    ∑ u ∈ T.pathVerts l T.root, f u = f l + ∑ u ∈ T.pathVerts (T.par l) T.root, f u ∧
    ∑ u ∈ T.pathVerts ℓ0 T.root, f u =
      ∑ u ∈ (T.pathVerts ℓ0 T.root).filter (fun u => ¬ T.Desc (T.par l) u), f u +
      ∑ u ∈ T.pathVerts (T.par l) T.root, f u := by
  have hlV := leaf_mem hl
  have hpl : T.par l ≠ l := (mem_children.1 (l_child hT hl hlr)).2.1.symm
  have hfilt : ∀ a, T.Desc a (T.par l) →
      (T.pathVerts a T.root).filter (fun u => T.Desc (T.par l) u) =
        T.pathVerts (T.par l) T.root := by
    intro a ha
    ext u
    rw [Finset.mem_filter, mem_pathVerts, mem_pathVerts]
    constructor
    · rintro ⟨⟨h1, _, h3, h4⟩, h5⟩; exact ⟨h1, h5, h3, h4⟩
    · rintro ⟨h1, h2, h3, h4⟩; exact ⟨⟨h1, desc_trans ha h2, h3, h4⟩, h2⟩
  constructor
  · rw [← Finset.sum_filter_add_sum_filter_not (T.pathVerts l T.root)
      (fun u => T.Desc (T.par l) u), hfilt l (desc_par l), add_comm]
    congr 1
    have : (T.pathVerts l T.root).filter (fun u => ¬ T.Desc (T.par l) u) = {l} := by
      ext u
      rw [Finset.mem_filter, mem_pathVerts, Finset.mem_singleton]
      constructor
      · rintro ⟨⟨_, h2, _, _⟩, h5⟩
        by_contra hne
        exact h5 (desc_par_of_ne h2 (Ne.symm hne))
      · intro hu; rw [hu]
        refine ⟨⟨hlV, desc_refl _, desc_root hT hlV, hlr⟩, fun h => hpl ?_⟩
        exact desc_antisymm hT hlV (desc_par l) h
    rw [this, Finset.sum_singleton]
  · rw [← Finset.sum_filter_add_sum_filter_not (T.pathVerts ℓ0 T.root)
      (fun u => T.Desc (T.par l) u), hfilt ℓ0 hd, add_comm]
include hk hT hl hlr hsurv in
theorem rho_l_bounds (hyl : T.fracMin k l = 1 / 2)
    (hy0 : ∀ ℓ ∈ T.leaves, ℓ ≠ l → (1 / 2 : ℝ) ≤ T.fracMin k ℓ) {L : ℝ} (hL : T.len l ≤ L) :
    T.len l / 2 ≤ L * Y k T l L l ^ eps k ∧ L * Y k T l L l ^ eps k ≤ T.len l := by
  have he := eps_pos' hk
  have h0 : 0 < T.len l := len_pos hT (leaf_mem hl) hlr
  have hL0 : 0 < L := lt_of_lt_of_le h0 hL
  obtain ⟨ℓ0, hℓ0, hne0, hd0⟩ := exists_sib_leaf hT hl hlr hsurv
  set Q := (T.pathVerts ℓ0 T.root).filter (fun u => ¬ T.Desc (T.par l) u) with hQ
  let f : ℝ → ℕ → ℝ := fun M u => (T.setLen l M).len u * T.mass (Y k T l M) u ^ eps k
  have hFO : ∀ M, 0 < M → f M l = ∑ u ∈ Q, f M u := by
    intro M hM
    have hfo := (Aux.fracMin_static k hk (T.setLen l M) (setLen_isGameTree hT l hM)).2.2.2.1
    have e1 : ∑ u ∈ T.pathVerts l T.root, f M u = ∑ u ∈ T.pathVerts ℓ0 T.root, f M u := by
      have a := hfo l hl
      have b := hfo ℓ0 hℓ0
      exact a.trans b.symm
    obtain ⟨s1, s2⟩ := path_split hT hl hlr (leaf_mem hℓ0) hd0 (f M)
    rw [s1, s2] at e1
    linarith
  have hQprop : ∀ u ∈ Q, u ∈ T.V ∧ u ≠ l ∧ T.Desc ℓ0 u ∧ u ∉ T.pathVerts l T.root := by
    intro u hu
    rw [hQ, Finset.mem_filter, mem_pathVerts] at hu
    obtain ⟨⟨h1, h2, _, _⟩, h5⟩ := hu
    have hul : u ≠ l := by
      intro e; rw [e] at h2; exact hne0 (desc_leaf_eq hT (leaf_mem hℓ0) hl h2)
    refine ⟨h1, hul, h2, fun hp => h5 ?_⟩
    exact desc_par_of_ne (mem_pathVerts.1 hp).2.1 (Ne.symm hul)
  have hc0 := (Aux.fracMin_static k hk T hT).1.1
  have hfl : ∀ M, 0 < M → f M l = M * Y k T l M l ^ eps k := by
    intro M hM
    show (T.setLen l M).len l * T.mass (Y k T l M) l ^ eps k = _
    rw [setLen_len_self, mass_leaf hT _ hl]
  have hfu : ∀ M, ∀ u ∈ Q, f M u = T.len u * T.mass (Y k T l M) u ^ eps k := by
    intro M u hu
    show (T.setLen l M).len u * _ = _
    rw [setLen_len_ne T l M (hQprop u hu).2.1]
  set A := ∑ u ∈ Q, T.len u * T.mass (T.fracMin k) u ^ eps k with hA
  have hA_eq : A = T.len l * (1 / 2) ^ eps k := by
    have := hFO (T.len l) h0
    rw [hfl _ h0, Finset.sum_congr rfl (hfu (T.len l)), Y_len, hyl] at this
    rw [hA, ← this]
  have hrho : L * Y k T l L l ^ eps k = ∑ u ∈ Q, T.len u * T.mass (Y k T l L) u ^ eps k := by
    rw [← hfl L hL0, hFO L hL0]; exact Finset.sum_congr rfl (hfu L)
  have hterm : ∀ u ∈ Q, T.len u * T.mass (T.fracMin k) u ^ eps k ≤
      T.len u * T.mass (Y k T l L) u ^ eps k ∧
      T.len u * T.mass (Y k T l L) u ^ eps k ≤
        2 ^ eps k * (T.len u * T.mass (T.fracMin k) u ^ eps k) := by
    intro u hu
    obtain ⟨huV, hul, hdu, hnp⟩ := hQprop u hu
    have hur : u ≠ T.root := by
      rw [hQ, Finset.mem_filter, mem_pathVerts] at hu; exact hu.1.2.2.2
    have hlen : 0 ≤ T.len u := (len_pos hT huV hur).le
    have hm0 : (1 / 2 : ℝ) ≤ T.mass (T.fracMin k) u :=
      le_trans (hy0 ℓ0 hℓ0 hne0) (mass_ge_one hc0.2.1 (leaf_mem hℓ0) hdu)
    have hm1 := (mass_mono hk hT hl hlr hL huV).1 hnp
    have hnd : ¬ T.Desc l u := fun h => hnp (mem_pathVerts.2 ⟨huV, h, desc_root hT huV, hur⟩)
    have hinc := incr_le hk hT hl hlr hL hnd
    have hYl := (Y_cfg hk hT (l := l) hL0).2.1 l
    have hm2 : T.mass (Y k T l L) u ≤ 2 * T.mass (T.fracMin k) u := by
      rw [hyl] at hinc; linarith
    constructor
    · exact mul_le_mul_of_nonneg_left (Real.rpow_le_rpow (by linarith) hm1 he.le) hlen
    · rw [mul_left_comm]
      apply mul_le_mul_of_nonneg_left _ hlen
      rw [← Real.mul_rpow (by norm_num) (by linarith)]
      exact Real.rpow_le_rpow (by linarith) hm2 he.le
  have hlow : A ≤ L * Y k T l L l ^ eps k := by
    rw [hrho]; exact Finset.sum_le_sum (fun u hu => (hterm u hu).1)
  have hup : L * Y k T l L l ^ eps k ≤ 2 ^ eps k * A := by
    rw [hrho, hA, Finset.mul_sum]; exact Finset.sum_le_sum (fun u hu => (hterm u hu).2)
  have hh := half_le_rpow_eps hk (x := 1 / 2) le_rfl
  constructor
  · rw [hA_eq] at hlow; nlinarith
  · rw [hA_eq] at hup
    have : (2 : ℝ) ^ eps k * (T.len l * (1 / 2) ^ eps k) = T.len l := by
      rw [mul_left_comm, ← Real.mul_rpow (by norm_num) (by norm_num)]; norm_num
    linarith
include hk hT hl hlr hsurv in
theorem key_bound (hyl : T.fracMin k l = 1 / 2)
    (hy0 : ∀ ℓ ∈ T.leaves, ℓ ≠ l → (1 / 2 : ℝ) ≤ T.fracMin k ℓ) {L : ℝ} (hL : T.len l ≤ L) :
    ∑ u ∈ T.V.erase T.root, T.len u * |T.mass (Dy k T l L) u| ≤
      8 * T.len l * (-Dy k T l L l) * Real.log (k / Y k T l L l) := by
  have he := eps_pos' hk
  have h0 : 0 < T.len l := len_pos hT (leaf_mem hl) hlr
  have hL0 : 0 < L := lt_of_lt_of_le h0 hL
  obtain ⟨ℓ0, hℓ0, hne0, hd0⟩ := exists_sib_leaf hT hl hlr hsurv
  have hcY := Y_cfg hk hT (l := l) hL0
  have hYl : Y k T l L l ≤ 1 / 2 := hyl ▸ Yl_le hk hT hl hlr hL
  have hYpos : 0 < Y k T l L l := Y_pos hk hT hL0 hl
  have hYoth : ∀ ℓ ∈ T.leaves, ℓ ≠ l → (1 / 2 : ℝ) ≤ Y k T l L ℓ :=
    fun ℓ hℓ hne => le_trans (hy0 ℓ hℓ hne) (Yother_ge hk hT hl hlr hL hℓ hne)
  have hpar : 2 * Y k T l L l ≤ T.mass (Y k T l L) (T.par l) := by
    have := mass_ge_two hcY.2.1 (Ne.symm hne0) (leaf_mem hl) (leaf_mem hℓ0) (desc_par l) hd0
    have := hYoth ℓ0 hℓ0 hne0
    linarith
  have h39 := lemma_3_9 k hk (T.setLen l L) (setLen_isGameTree hT l hL0) l hl hlr hpar
  unfold WTree.rhoNormYdot WTree.rho at h39
  change ∑ u ∈ T.V.erase T.root, (T.setLen l L).len u * T.mass (Y k T l L) u ^ eps k *
      |T.mass (Dy k T l L) u| ≤ 4 * ((T.setLen l L).len l * T.mass (Y k T l L) l ^ eps k) *
      (-T.mass (Dy k T l L) l) * Real.log (k / Y k T l L l) at h39
  rw [setLen_len_self, mass_leaf hT _ hl, mass_leaf hT _ hl] at h39
  have hrb := rho_l_bounds hk hT hl hlr hsurv hyl hy0 hL
  have hDl : 0 ≤ -Dy k T l L l := by
    have := sgn_deriv_nonneg hk hT hl hlr hL0 (leaf_mem hl)
    unfold sgn at this; rw [if_pos (l_mem_path hT hl hlr), mass_leaf hT _ hl] at this
    linarith
  have hlog : 0 ≤ Real.log (k / Y k T l L l) := by
    apply Real.log_nonneg
    rw [le_div_iff₀ hYpos]
    have : (2 : ℝ) ≤ k := by exact_mod_cast hk
    linarith
  have hterm : ∀ u ∈ T.V.erase T.root, T.len u * |T.mass (Dy k T l L) u| ≤
      2 * ((T.setLen l L).len u * T.mass (Y k T l L) u ^ eps k * |T.mass (Dy k T l L) u|) := by
    intro u hu
    have huV := Finset.mem_of_mem_erase hu
    have hur := Finset.ne_of_mem_erase hu
    have ha := abs_nonneg (T.mass (Dy k T l L) u)
    have hlen : 0 ≤ T.len u := (len_pos hT huV hur).le
    by_cases hul : u = l
    · rw [hul, setLen_len_self, mass_leaf hT (Y k T l L) hl]
      have hb := abs_nonneg (T.mass (Dy k T l L) l)
      nlinarith [hrb.1]
    · rw [setLen_len_ne T l L hul]
      obtain ⟨ℓ, hℓ, hne, hd⟩ := exists_other_leaf_below hT hl hlr hsurv huV hul
      have hm : (1 / 2 : ℝ) ≤ T.mass (Y k T l L) u :=
        le_trans (hYoth ℓ hℓ hne) (mass_ge_one hcY.2.1 (leaf_mem hℓ) hd)
      have := half_le_rpow_eps hk hm
      have h2 : T.len u ≤ 2 * (T.len u * T.mass (Y k T l L) u ^ eps k) := by nlinarith
      nlinarith
  calc ∑ u ∈ T.V.erase T.root, T.len u * |T.mass (Dy k T l L) u|
      ≤ ∑ u ∈ T.V.erase T.root,
          2 * ((T.setLen l L).len u * T.mass (Y k T l L) u ^ eps k * |T.mass (Dy k T l L) u|) :=
        Finset.sum_le_sum hterm
    _ = 2 * ∑ u ∈ T.V.erase T.root,
          ((T.setLen l L).len u * T.mass (Y k T l L) u ^ eps k * |T.mass (Dy k T l L) u|) := by
        rw [Finset.mul_sum]
    _ ≤ 2 * (4 * (L * Y k T l L l ^ eps k) * (-Dy k T l L l) * Real.log (k / Y k T l L l)) := by
        linarith
    _ ≤ 8 * T.len l * (-Dy k T l L l) * Real.log (k / Y k T l L l) := by
        have := mul_nonneg hDl hlog
        nlinarith [hrb.2]
end C
end
end CollectiveTreeExploration.Async.DELB


namespace CollectiveTreeExploration.Async.DELB
open scoped BigOperators
open CollectiveTreeExploration.Async
open Classical
noncomputable section
def gfun (k : ℕ) (y : ℝ) : ℝ := y * Real.log k - y * Real.log y + y
theorem hasDerivAt_gfun (k : ℕ) {y : ℝ} (hy : 0 < y) :
    HasDerivAt (gfun k) (Real.log k - Real.log y) y := by
  have h1 : HasDerivAt (fun x : ℝ => x * Real.log k) (Real.log k) y := by
    simpa using (hasDerivAt_id y).mul_const (Real.log k)
  have h2 := Real.hasDerivAt_mul_log hy.ne'
  have h3 := (h1.sub h2).add (hasDerivAt_id y)
  show HasDerivAt (fun x => x * Real.log k - x * Real.log x + id x) _ y
  exact h3.congr_deriv (by ring)
theorem gfun_nonneg {k : ℕ} (hk : 1 ≤ k) {y : ℝ} (hy : 0 < y) (hy1 : y ≤ 1) : 0 ≤ gfun k y := by
  unfold gfun
  have : 0 ≤ Real.log k := Real.log_nonneg (by exact_mod_cast hk)
  have : Real.log y ≤ 0 := Real.log_nonpos hy.le hy1
  nlinarith
theorem gfun_half {k : ℕ} (hk : 1 ≤ k) :
    gfun k (1 / 2) = (Real.log (2 * (k : ℝ)) + 1) / 2 := by
  unfold gfun
  have hk0 : (k : ℝ) ≠ 0 := Nat.cast_ne_zero.2 (by omega)
  rw [Real.log_mul (by norm_num) hk0, one_div, Real.log_inv]
  ring
section D
variable {k : ℕ} (hk : 2 ≤ k) {T : WTree} (hT : T.IsGameTree) {l : ℕ} (hl : l ∈ T.leaves)
  (hlr : l ≠ T.root) (hsurv : ∃ ℓ ∈ T.leaves, ℓ ≠ l)
def Psi (k : ℕ) (T : WTree) (l : ℕ) (L : ℝ) : ℝ :=
  ∑ u ∈ T.V.erase T.root, T.len u * (sgn T l u * T.mass (Y k T l L) u) +
    8 * T.len l * gfun k (Y k T l L l)
include hk hT hl hlr in
theorem hasDerivAt_Psi {L : ℝ} (hL : 0 < L) :
    HasDerivAt (Psi k T l)
      (∑ u ∈ T.V.erase T.root, T.len u * (sgn T l u * T.mass (Dy k T l L) u) +
        8 * T.len l * ((Real.log k - Real.log (Y k T l L l)) * Dy k T l L l)) L := by
  unfold Psi
  apply HasDerivAt.add
  · apply HasDerivAt.fun_sum
    intro u _
    exact ((hasDerivAt_massY hk hT hl hlr hL u).const_mul (sgn T l u)).const_mul (T.len u)
  · apply HasDerivAt.const_mul
    exact (hasDerivAt_gfun k (Y_pos hk hT (l := l) hL hl)).comp L (hasDerivAt_Y hk hT hl hlr hL l)
include hk hT hl hlr hsurv in
theorem antitoneOn_Psi (hyl : T.fracMin k l = 1 / 2)
    (hy0 : ∀ ℓ ∈ T.leaves, ℓ ≠ l → (1 / 2 : ℝ) ≤ T.fracMin k ℓ) :
    AntitoneOn (Psi k T l) (Set.Ici (T.len l)) := by
  have h0 : 0 < T.len l := len_pos hT (leaf_mem hl) hlr
  apply antitoneOn_of_deriv_nonpos (convex_Ici _)
  · intro L hL
    exact (hasDerivAt_Psi hk hT hl hlr (lt_of_lt_of_le h0 hL)).continuousAt.continuousWithinAt
  · intro L hL; rw [interior_Ici] at hL
    exact (hasDerivAt_Psi hk hT hl hlr (lt_trans h0 hL)).differentiableAt.differentiableWithinAt
  · intro L hL; rw [interior_Ici] at hL
    have hL0 : 0 < L := lt_trans h0 hL
    rw [(hasDerivAt_Psi hk hT hl hlr hL0).deriv]
    have hkey := key_bound hk hT hl hlr hsurv hyl hy0 (le_of_lt hL)
    have hYpos := Y_pos hk hT (l := l) hL0 hl
    have hk0 : (k : ℝ) ≠ 0 := Nat.cast_ne_zero.2 (by omega)
    rw [Real.log_div hk0 hYpos.ne'] at hkey
    have hs : ∑ u ∈ T.V.erase T.root, T.len u * (sgn T l u * T.mass (Dy k T l L) u) ≤
        ∑ u ∈ T.V.erase T.root, T.len u * |T.mass (Dy k T l L) u| := by
      apply Finset.sum_le_sum
      intro u hu
      apply mul_le_mul_of_nonneg_left _
        (len_pos hT (Finset.mem_of_mem_erase hu) (Finset.ne_of_mem_erase hu)).le
      unfold sgn
      split_ifs
      · rw [neg_one_mul]; exact neg_le_abs _
      · rw [one_mul]; exact le_abs_self _
    nlinarith
include hk hT hl hlr hsurv in
theorem OT_Y_le (hyl : T.fracMin k l = 1 / 2)
    (hy0 : ∀ ℓ ∈ T.leaves, ℓ ≠ l → (1 / 2 : ℝ) ≤ T.fracMin k ℓ) {S : ℝ} (hS : T.len l ≤ S) :
    T.OT (T.fracMin k) (Y k T l S) ≤ 4 * T.len l * (Real.log (2 * (k : ℝ)) + 1) := by
  have h0 : 0 < T.len l := len_pos hT (leaf_mem hl) hlr
  have hS0 : 0 < S := lt_of_lt_of_le h0 hS
  have hanti := antitoneOn_Psi hk hT hl hlr hsurv hyl hy0 (Set.mem_Ici.2 le_rfl)
    (Set.mem_Ici.2 hS) hS
  unfold Psi at hanti
  rw [Y_len, hyl] at hanti
  have hOT : T.OT (T.fracMin k) (Y k T l S) =
      ∑ u ∈ T.V.erase T.root, T.len u * (sgn T l u * T.mass (Y k T l S) u) -
      ∑ u ∈ T.V.erase T.root, T.len u * (sgn T l u * T.mass (T.fracMin k) u) := by
    unfold WTree.OT
    rw [← Finset.sum_sub_distrib]
    apply Finset.sum_congr rfl
    intro u hu
    have huV := Finset.mem_of_mem_erase hu
    have hm := mass_mono hk hT hl hlr hS huV
    unfold sgn
    split_ifs with hp
    · rw [abs_of_nonneg (by linarith [hm.2 hp])]; ring
    · rw [abs_of_nonpos (by linarith [hm.1 hp])]; ring
  have hYl : Y k T l S l ≤ 1 / 2 := hyl ▸ Yl_le hk hT hl hlr hS
  have hg := gfun_nonneg (k := k) (by omega) (Y_pos hk hT (l := l) hS0 hl) (by linarith)
  rw [gfun_half (by omega)] at hanti
  rw [hOT]
  nlinarith
end D
end
end CollectiveTreeExploration.Async.DELB


namespace CollectiveTreeExploration.Async.DELB
open scoped BigOperators
open CollectiveTreeExploration.Async
open Classical Filter Topology
noncomputable section
theorem sgn_sq' (T : WTree) (l u : ℕ) : sgn T l u * sgn T l u = 1 := by
  unfold sgn; split_ifs <;> norm_num
theorem sgn_mul_le (T : WTree) (l u : ℕ) {x : ℝ} (hx : 0 ≤ x) : sgn T l u * x ≤ x := by
  unfold sgn; split_ifs <;> linarith
theorem cfg_le {T : WTree} {k : ℕ} {y : ℕ → ℝ} (hy : T.IsFracConfig k y) (v : ℕ) :
    y v ≤ k := by
  by_cases hv : v ∈ T.leaves
  · rw [← hy.2.2]; exact Finset.single_le_sum (fun w _ => hy.2.1 w) hv
  · rw [hy.1 v hv]; exact Nat.cast_nonneg k
theorem Phi_nonneg {T : WTree} (hT : T.IsGameTree) (k : ℕ) {y : ℕ → ℝ} (hy : ∀ v, 0 ≤ y v) :
    0 ≤ T.Phi k y := by
  unfold WTree.Phi
  apply Finset.sum_nonneg
  intro u hu
  exact mul_nonneg (len_pos hT (Finset.mem_of_mem_erase hu) (Finset.ne_of_mem_erase hu)).le
    (Real.rpow_nonneg (mass_nonneg T hy u) _)
theorem tendsto_mass {T : WTree} {f : ℕ → ℕ → ℝ} {z : ℕ → ℝ}
    (hz : ∀ v, Tendsto (fun n => f n v) atTop (𝓝 (z v))) (u : ℕ) :
    Tendsto (fun n => T.mass (f n) u) atTop (𝓝 (T.mass z u)) := by
  unfold WTree.mass
  exact tendsto_finset_sum _ (fun v _ => hz v)
theorem tendsto_Phi {T : WTree} (k : ℕ) (hp : 0 ≤ pexp k) {f : ℕ → ℕ → ℝ} {z : ℕ → ℝ}
    (hz : ∀ v, Tendsto (fun n => f n v) atTop (𝓝 (z v))) :
    Tendsto (fun n => T.Phi k (f n)) atTop (𝓝 (T.Phi k z)) := by
  unfold WTree.Phi
  apply tendsto_finset_sum
  intro u _
  exact ((tendsto_mass hz u).rpow_const (Or.inr hp)).const_mul _
theorem tendsto_OT {T : WTree} (y : ℕ → ℝ) {f : ℕ → ℕ → ℝ} {z : ℕ → ℝ}
    (hz : ∀ v, Tendsto (fun n => f n v) atTop (𝓝 (z v))) :
    Tendsto (fun n => T.OT y (f n)) atTop (𝓝 (T.OT y z)) := by
  unfold WTree.OT
  apply tendsto_finset_sum
  intro u _
  exact ((tendsto_const_nhds.sub (tendsto_mass hz u)).abs).const_mul _
section E
variable {k : ℕ} (hk : 2 ≤ k) {T : WTree} (hT : T.IsGameTree) {l : ℕ} (hl : l ∈ T.leaves)
  (hlr : l ≠ T.root) (hsurv : ∃ ℓ ∈ T.leaves, ℓ ≠ l)
include hk hT hl hlr in
theorem Y_seq_conv : ∃ z : ℕ → ℝ, ∀ v,
    Tendsto (fun n : ℕ => Y k T l (T.len l + n) v) atTop (𝓝 (z v)) := by
  have h0 : 0 < T.len l := len_pos hT (leaf_mem hl) hlr
  have hpos : ∀ n : ℕ, 0 < T.len l + n := fun n => by positivity
  have : ∀ v, ∃ c, Tendsto (fun n : ℕ => Y k T l (T.len l + n) v) atTop (𝓝 c) := by
    intro v
    by_cases hv : v ∈ T.leaves
    · let a : ℕ → ℝ := fun n => sgn T l v * T.mass (Y k T l (T.len l + n)) v
      have ha : Monotone a := by
        intro n m hnm
        exact monotoneOn_sgn_mass hk hT hl hlr (leaf_mem hv) (Set.mem_Ioi.2 (hpos n))
          (Set.mem_Ioi.2 (hpos m)) (by have : (n : ℝ) ≤ m := by exact_mod_cast hnm
                                       linarith)
      have hb : BddAbove (Set.range a) := by
        refine ⟨k, ?_⟩
        rintro _ ⟨n, rfl⟩
        have hc := Y_cfg hk hT (l := l) (hpos n)
        show sgn T l v * T.mass (Y k T l (T.len l + n)) v ≤ k
        rw [mass_leaf hT _ hv]
        exact le_trans (sgn_mul_le T l v (hc.2.1 v)) (cfg_le hc v)
      refine ⟨sgn T l v * ⨆ i, a i, ?_⟩
      have e : ∀ n : ℕ, Y k T l (T.len l + n) v = sgn T l v * a n := by
        intro n
        show _ = sgn T l v * (sgn T l v * T.mass (Y k T l (T.len l + n)) v)
        rw [← mul_assoc, sgn_sq', one_mul, mass_leaf hT _ hv]
      simp_rw [e]
      exact (tendsto_atTop_ciSup ha hb).const_mul _
    · refine ⟨0, ?_⟩
      have e : ∀ n : ℕ, Y k T l (T.len l + n) v = 0 :=
        fun n => (Y_cfg hk hT (l := l) (hpos n)).1 v hv
      simp_rw [e]
      exact tendsto_const_nhds
  choose z hz using this
  exact ⟨z, hz⟩
include hk hT hl hlr hsurv in
theorem limit_eq {z : ℕ → ℝ}
    (hz : ∀ v, Tendsto (fun n : ℕ => Y k T l (T.len l + n) v) atTop (𝓝 (z v))) :
    z = (T.delete l).fracMin k := by
  have h0 : 0 < T.len l := len_pos hT (leaf_mem hl) hlr
  have hpos : ∀ n : ℕ, 0 < T.len l + n := fun n => by positivity
  have hp : 0 < pexp k := by unfold pexp; linarith [eps_pos' hk]
  have hD : DelFacts T l := delFacts hT hl hlr hsurv
  unfold DelFacts at hD
  set T' := T.delete l with hT'
  have hlV : l ∈ T.V.erase T.root := Finset.mem_erase.2 ⟨hlr, leaf_mem hl⟩
  have hcfg := fun n : ℕ => Y_cfg hk hT (l := l) (hpos n)
  have hlift : ∀ w, T'.IsFracConfig k w → T.IsFracConfig k w ∧ w l = 0 := by
    intro w hw
    refine ⟨⟨fun v hv => hw.1 v (fun h => hv (hD.leaves_sub h)), hw.2.1, ?_⟩, hw.1 l hD.l_not⟩
    rw [← hw.2.2]; symm
    exact Finset.sum_subset hD.leaves_sub (fun v _ hv => hw.1 v hv)
  have hineq : ∀ w, T.IsFracConfig k w → w l = 0 → ∀ n : ℕ,
      T.Phi k (Y k T l (T.len l + n)) + n * Y k T l (T.len l + n) l ^ pexp k ≤ T.Phi k w := by
    intro w hw hwl n
    have := Y_min hk hT (l := l) (hpos n) hw
    rw [Phi_setLen T hlV, Phi_setLen T hlV, mass_leaf hT _ hl, mass_leaf hT _ hl, hwl,
      Real.zero_rpow hp.ne', mul_zero, add_zero] at this
    have e : T.len l + n - T.len l = n := by ring
    rw [e] at this
    exact this
  have hz0 : ∀ v, 0 ≤ z v := fun v => ge_of_tendsto' (hz v) (fun n => (hcfg n).2.1 v)
  have hzoff : ∀ v, v ∉ T.leaves → z v = 0 := by
    intro v hv
    have e : (fun n : ℕ => Y k T l (T.len l + n) v) = fun _ => 0 :=
      funext (fun n => (hcfg n).1 v hv)
    have := hz v; rw [e] at this
    exact tendsto_nhds_unique this tendsto_const_nhds
  have hzsum : ∑ ℓ ∈ T.leaves, z ℓ = k := by
    have h1 := tendsto_finset_sum T.leaves (fun v _ => hz v)
    have e : (fun n : ℕ => ∑ ℓ ∈ T.leaves, Y k T l (T.len l + n) ℓ) = fun _ => (k : ℝ) :=
      funext (fun n => (hcfg n).2.2)
    rw [e] at h1
    exact tendsto_nhds_unique h1 tendsto_const_nhds
  obtain ⟨hy'T, hy'l⟩ := hlift _ (Aux.fracMin_static k hk T' hD.game).1.1
  have hzl : z l = 0 := by
    set B := T.Phi k (T'.fracMin k)
    have hev : ∀ᶠ n : ℕ in atTop, Y k T l (T.len l + n) l ^ pexp k ≤ B / n := by
      filter_upwards [eventually_ge_atTop 1] with n hn
      have hn' : (0 : ℝ) < n := by exact_mod_cast hn
      rw [le_div_iff₀ hn']
      have := hineq _ hy'T hy'l n
      have := Phi_nonneg hT k (hcfg n).2.1
      linarith
    have hlim := le_of_tendsto_of_tendsto ((hz l).rpow_const (Or.inr hp.le))
      (tendsto_const_div_atTop_nhds_zero_nat B) hev
    rcases (hz0 l).lt_or_eq with h | h
    · exact absurd hlim (not_le.2 (Real.rpow_pos_of_pos h _))
    · exact h.symm
  have hzT' : T'.IsFracConfig k z := by
    refine ⟨?_, hz0, ?_⟩
    · intro v hv
      rw [hD.leaves_eq, Finset.mem_erase] at hv
      by_cases hvl : v = l
      · rw [hvl, hzl]
      · exact hzoff v (fun h => hv ⟨hvl, h⟩)
    · rw [hD.leaves_eq, ← hzsum, ← Finset.add_sum_erase T.leaves z hl, hzl, zero_add]
  have hmin : T'.IsFracMinimizer k z := by
    refine ⟨hzT', fun w hw => ?_⟩
    obtain ⟨hwT, hwl⟩ := hlift w hw
    rw [hD.phi_eq k z hp hzT'.1, hD.phi_eq k w hp hw.1]
    apply le_of_tendsto' (tendsto_Phi k hp.le hz)
    intro n
    have := hineq w hwT hwl n
    have : 0 ≤ (n : ℝ) * Y k T l (T.len l + n) l ^ pexp k :=
      mul_nonneg (Nat.cast_nonneg n) (Real.rpow_nonneg ((hcfg n).2.1 l) _)
    linarith
  exact (Aux.fracMin_static k hk T' hD.game).2.1 z hmin
include hk hT hl hlr hsurv in
theorem lemma_3_11_main (hyl : T.fracMin k l = 1 / 2)
    (hy0 : ∀ ℓ ∈ T.leaves, ℓ ≠ l → (1 / 2 : ℝ) ≤ T.fracMin k ℓ) :
    T.OT (T.fracMin k) ((T.delete l).fracMin k) ≤
      4 * T.len l * (Real.log (2 * (k : ℝ)) + 1) := by
  obtain ⟨z, hz⟩ := Y_seq_conv hk hT hl hlr
  rw [← limit_eq hk hT hl hlr hsurv hz]
  apply le_of_tendsto' (tendsto_OT (T.fracMin k) hz)
  intro n
  exact OT_Y_le hk hT hl hlr hsurv hyl hy0 (by have : (0 : ℝ) ≤ n := Nat.cast_nonneg n
                                               linarith)
end E
end
end CollectiveTreeExploration.Async.DELB


namespace CollectiveTreeExploration.Async.DELB
open scoped BigOperators ENNReal
open CollectiveTreeExploration.Async
open Classical Filter Topology
noncomputable section
theorem OT_triangle {T : WTree} (hT : T.IsGameTree) (a b c : ℕ → ℝ) :
    T.OT a c ≤ T.OT a b + T.OT b c := by
  unfold WTree.OT
  rw [← Finset.sum_add_distrib]
  apply Finset.sum_le_sum
  intro u hu
  rw [← mul_add]
  exact mul_le_mul_of_nonneg_left (abs_sub_le _ _ _)
    (len_pos hT (Finset.mem_of_mem_erase hu) (Finset.ne_of_mem_erase hu)).le
theorem OT_le_variation (k : ℕ) (T : WTree) (l : ℕ) {τ : ℝ} (hτ : 0 ≤ τ) :
    ENNReal.ofReal (T.OT (T.fracMin k) ((T.elongAt l τ).fracMin k)) ≤
      T.elongCost l τ (fun s => (T.elongAt l s).fracMin k) := by
  unfold WTree.elongCost
  refine le_trans ?_ le_add_self
  unfold WTree.variation
  let s : Fin 2 → ℝ := ![0, τ]
  have hs : Monotone s ∧ s 0 = 0 ∧ s (Fin.last 1) = τ := by
    refine ⟨?_, rfl, rfl⟩
    intro i j hij
    fin_cases i <;> fin_cases j <;> simp_all [s]
  refine le_iSup_of_le 1 (le_iSup_of_le s (le_iSup_of_le hs (le_of_eq ?_)))
  have e0 : T.elongAt l 0 = T := by
    show T.setLen l (T.len l + 0) = T
    rw [add_zero, setLen_self]
  simp only [Finset.univ_unique, Fin.default_eq_zero, Finset.sum_singleton]
  show _ = ENNReal.ofReal ((T.elongAt l (s 0)).OT ((T.elongAt l (s 0)).fracMin k)
    ((T.elongAt l (s 1)).fracMin k))
  simp only [s, Matrix.cons_val_zero, Matrix.cons_val_one, e0]
theorem log_two_k_ge_one {k : ℕ} (hk : 2 ≤ k) : 1 ≤ Real.log (2 * (k : ℝ)) := by
  have h2 : (4 : ℝ) ≤ 2 * k := by
    have : (2 : ℝ) ≤ k := by exact_mod_cast hk
    linarith
  rw [Real.le_log_iff_exp_le (by linarith)]
  have := Real.exp_one_lt_d9
  linarith
section F
variable {k : ℕ} (hk : 2 ≤ k) {T : WTree} (hT : T.IsGameTree) {l : ℕ} (hl : l ∈ T.leaves)
  (hlr : l ≠ T.root) (hsurv : ∃ ℓ ∈ T.leaves, ℓ ≠ l)
include hk hT hl hlr hsurv in
theorem delete_setLen {L : ℝ} (hL : 0 < L) :
    ((T.setLen l L).delete l).fracMin k = (T.delete l).fracMin k ∧
    ((T.setLen l L).delete l).Phi k (((T.setLen l L).delete l).fracMin k) =
      (T.delete l).Phi k ((T.delete l).fracMin k) := by
  have hp : 0 < pexp k := by unfold pexp; linarith [eps_pos' hk]
  have hT1 := setLen_isGameTree hT l hL
  have hDA : DelFacts T l := delFacts hT hl hlr hsurv
  have hDB : DelFacts (T.setLen l L) l := delFacts hT1 hl hlr hsurv
  unfold DelFacts at hDA hDB
  set A := T.delete l
  set B := (T.setLen l L).delete l
  have hleaves : B.leaves = A.leaves := by rw [hDA.leaves_eq, hDB.leaves_eq]; rfl
  have hlV : l ∈ T.V.erase T.root := Finset.mem_erase.2 ⟨hlr, leaf_mem hl⟩
  have hPhi : ∀ z, A.IsFracConfig k z → B.Phi k z = A.Phi k z := by
    intro z hz
    have hzB : ∀ v, v ∉ B.leaves → z v = 0 := by rw [hleaves]; exact hz.1
    rw [hDB.phi_eq k z hp hzB, hDA.phi_eq k z hp hz.1, Phi_setLen T hlV,
      mass_leaf hT _ hl, hz.1 l hDA.l_not, Real.zero_rpow hp.ne', mul_zero, add_zero]
  have hcfg : ∀ z, B.IsFracConfig k z ↔ A.IsFracConfig k z := by
    intro z; unfold WTree.IsFracConfig; rw [hleaves]
  have hBmin := (Aux.fracMin_static k hk B hDB.game).1
  have hmin : A.IsFracMinimizer k (B.fracMin k) := by
    refine ⟨(hcfg _).1 hBmin.1, fun w hw => ?_⟩
    rw [← hPhi _ ((hcfg _).1 hBmin.1), ← hPhi w hw]
    exact hBmin.2 w ((hcfg w).2 hw)
  have heq := (Aux.fracMin_static k hk A hDA.game).2.1 _ hmin
  refine ⟨heq, ?_⟩
  rw [hPhi _ ((hcfg _).1 hBmin.1), heq]
include hk hT hl hlr hsurv in
theorem deletion_main (hy0 : ∀ ℓ ∈ T.leaves, (1 / 2 : ℝ) ≤ T.fracMin k ℓ) :
    T.OT (T.fracMin k) ((T.delete l).fracMin k) ≤
      32 * Real.log (2 * (k : ℝ)) / eps k *
        ((T.delete l).Phi k ((T.delete l).fracMin k) - T.Phi k (T.fracMin k)) := by
  have he := eps_pos' hk
  have he1 := eps_le_one' hk
  have hp : 0 < pexp k := by unfold pexp; linarith
  have h0 : 0 < T.len l := len_pos hT (leaf_mem hl) hlr
  have hlog := log_two_k_ge_one hk
  set C := 32 * Real.log (2 * (k : ℝ)) / eps k with hC
  have hC0 : 0 ≤ C := by rw [hC]; positivity
  have hlV : l ∈ T.V.erase T.root := Finset.mem_erase.2 ⟨hlr, leaf_mem hl⟩
  obtain ⟨z, hz⟩ := Y_seq_conv hk hT hl hlr
  have hzeq := limit_eq hk hT hl hlr hsurv hz
  have hzl : z l = 0 := by
    rw [hzeq]
    exact (Aux.fracMin_static k hk _ (delFacts hT hl hlr hsurv).game).1.1.1 l
      (delFacts hT hl hlr hsurv).l_not
  obtain ⟨n, hn⟩ := ((hz l).eventually (gt_mem_nhds (show z l < 1 / 2 by rw [hzl]; norm_num))).exists
  have hcont : ContinuousOn (fun L => Y k T l L l) (Set.Icc (T.len l) (T.len l + n)) := by
    intro L hL
    exact (hasDerivAt_Y hk hT hl hlr (lt_of_lt_of_le h0 hL.1) l).continuousAt.continuousWithinAt
  have hivt := intermediate_value_Icc' (by have : (0 : ℝ) ≤ n := Nat.cast_nonneg n
                                           linarith) hcont
  obtain ⟨L, hLI, hYL⟩ := hivt ⟨le_of_lt hn, by rw [Y_len]; exact hy0 l hl⟩
  simp only at hYL
  have hL0 : T.len l ≤ L := hLI.1
  have hLpos : 0 < L := lt_of_lt_of_le h0 hL0
  set τ := L - T.len l with hτ
  have hτ0 : 0 ≤ τ := by rw [hτ]; linarith
  have hLτ : T.len l + τ = L := by rw [hτ]; ring
  set T1 := T.setLen l L with hT1def
  have hT1 : T1.IsGameTree := setLen_isGameTree hT l hLpos
  have hfm1 : T1.fracMin k = Y k T l L := rfl
  have hel : T.elongAt l τ = T1 := by show T.setLen l (T.len l + τ) = _; rw [hLτ]
  have hyl_elong : ∀ s ∈ Set.Ico 0 τ, (1 / 2 : ℝ) ≤ (T.elongAt l s).fracMin k l := by
    intro s hs
    have hm := monotoneOn_sgn_mass hk hT hl hlr (leaf_mem hl)
      (Set.mem_Ioi.2 (by linarith [hs.1] : (0 : ℝ) < T.len l + s))
      (Set.mem_Ioi.2 hLpos) (by linarith [hs.2])
    simp only [sgn, if_pos (l_mem_path hT hl hlr), mass_leaf hT _ hl] at hm
    show (1 / 2 : ℝ) ≤ Y k T l (T.len l + s) l
    linarith
  have hEB := Aux.elong_bound k hk T hT l hl hlr τ hτ0 hy0 hyl_elong
  have hOT1 := le_trans (OT_le_variation k T l hτ0) hEB
  rw [hel, hfm1] at hOT1
  have hΔ1 : 0 ≤ T1.Phi k (Y k T l L) - T.Phi k (T.fracMin k) := by
    rw [hT1def, Phi_setLen T hlV]
    have := (Aux.fracMin_static k hk T hT).1.2 _ (Y_cfg hk hT (l := l) hLpos)
    have : 0 ≤ (L - T.len l) * T.mass (Y k T l L) l ^ pexp k :=
      mul_nonneg (by linarith) (Real.rpow_nonneg (mass_nonneg T (Y_cfg hk hT (l := l) hLpos).2.1 l) _)
    linarith
  rw [ENNReal.ofReal_le_ofReal_iff (by positivity)] at hOT1
  have hl1 : l ∈ T1.leaves := hl
  have hlr1 : l ≠ T1.root := hlr
  have hsurv1 : ∃ ℓ ∈ T1.leaves, ℓ ≠ l := hsurv
  have hy01 : ∀ ℓ ∈ T1.leaves, ℓ ≠ l → (1 / 2 : ℝ) ≤ T1.fracMin k ℓ := by
    intro ℓ hℓ hne
    exact le_trans (hy0 ℓ hℓ) (Yother_ge hk hT hl hlr hL0 hℓ hne)
  have h311 := lemma_3_11_main hk hT1 hl1 hlr1 hsurv1 hYL hy01
  have h310 := lemma_3_10_main k hk T1 hT1 l hl1 hlr1 hsurv1
  obtain ⟨hdf, hdp⟩ := delete_setLen hk hT hl hlr hsurv hLpos (k := k)
  rw [← hT1def] at hdf hdp
  rw [hdf, setLen_len_self] at h311
  have hlen1 : T1.len l = L := setLen_len_self T l L
  rw [hdp, hlen1, hfm1, hYL] at h310
  rw [hfm1] at h311
  have hOT2 : T.OT (Y k T l L) ((T.delete l).fracMin k) ≤
      C * ((T.delete l).Phi k ((T.delete l).fracMin k) - T1.Phi k (Y k T l L)) := by
    refine le_trans (OT_le_setLen T l hL0 _ _) (le_trans h311 ?_)
    have hhalf : (1 / 4 : ℝ) ≤ (1 / 2 : ℝ) ^ pexp k := by
      unfold pexp
      rw [Real.rpow_add (by norm_num), Real.rpow_one]
      have := half_le_rpow_eps hk (x := 1 / 2) le_rfl
      linarith
    have key : 4 * L * (Real.log (2 * (k : ℝ)) + 1) ≤ C * (eps k * L * (1 / 2) ^ pexp k) := by
      rw [hC]
      have e : 32 * Real.log (2 * (k : ℝ)) / eps k * (eps k * L * (1 / 2) ^ pexp k) =
          32 * Real.log (2 * (k : ℝ)) * L * (1 / 2) ^ pexp k := by
        field_simp
      rw [e]
      have i1 : 0 ≤ 32 * Real.log (2 * (k : ℝ)) * L * ((1 / 2) ^ pexp k - 1 / 4) :=
        mul_nonneg (by positivity) (by linarith)
      have i2 : 0 ≤ 4 * L * (Real.log (2 * (k : ℝ)) - 1) := mul_nonneg (by positivity) (by linarith)
      nlinarith
    exact le_trans key (mul_le_mul_of_nonneg_left h310 hC0)
  calc T.OT (T.fracMin k) ((T.delete l).fracMin k)
      ≤ T.OT (T.fracMin k) (Y k T l L) + T.OT (Y k T l L) ((T.delete l).fracMin k) :=
        OT_triangle hT _ _ _
    _ ≤ C * (T1.Phi k (Y k T l L) - T.Phi k (T.fracMin k)) +
        C * ((T.delete l).Phi k ((T.delete l).fracMin k) - T1.Phi k (Y k T l L)) :=
        add_le_add hOT1 hOT2
    _ = C * ((T.delete l).Phi k ((T.delete l).fracMin k) - T.Phi k (T.fracMin k)) := by ring
end F
end
end CollectiveTreeExploration.Async.DELB


open CollectiveTreeExploration.Async
theorem solution (k : ℕ) (hk : 2 ≤ k) (T : WTree) (hT : T.IsGameTree) (l : ℕ)
    (hl : l ∈ T.leaves) (hlr : l ≠ T.root) (hsurv : ∃ ℓ ∈ T.leaves, ℓ ≠ l)
    (hy0 : ∀ ℓ ∈ T.leaves, (1 / 2 : ℝ) ≤ T.fracMin k ℓ) :
    T.OT (T.fracMin k) ((T.delete l).fracMin k) ≤
      32 * Real.log (2 * (k : ℝ)) / eps k *
        ((T.delete l).Phi k ((T.delete l).fracMin k) - T.Phi k (T.fracMin k)) :=
  CollectiveTreeExploration.Async.DELB.deletion_main hk hT hl hlr hsurv hy0
