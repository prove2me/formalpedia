-- Prove2me | solution 1 for LefebvreVariations.ramsey_three_eight_ge_28
-- status  : ACCEPTED   (prove)
-- author  : @max
-- created : 2026-11-28T15:48:50.888046+00:00
-- url     : https://prove2.me/submissions/5a04c214-d1c4-4b60-8b66-f9010a6122a0

import Definitions.hex_41.hex_e2.Def_Erdos77_asymmetric_ramsey

open Finset

namespace RamseyMask

/-! Ramsey's theorem with the bound `2 ^ (s + t)`, so the set in `asymmetricRamsey` is nonempty. -/

theorem ramsey_aux {V : Type*} [DecidableEq V] (G : SimpleGraph V) :
    ∀ N s t, s + t ≤ N → ∀ A : Finset V, 2 ^ (s + t) ≤ #A →
      (∃ S ⊆ A, G.IsNClique s S) ∨ (∃ S ⊆ A, Gᶜ.IsNClique t S) := by
  classical
  intro N
  induction N with
  | zero =>
    intro s t h A _
    obtain rfl : s = 0 := by omega
    exact Or.inl ⟨∅, empty_subset _, SimpleGraph.isNClique_empty.mpr rfl⟩
  | succ N ih =>
    intro s t h A hA
    rcases Nat.eq_zero_or_pos s with rfl | hs
    · exact Or.inl ⟨∅, empty_subset _, SimpleGraph.isNClique_empty.mpr rfl⟩
    rcases Nat.eq_zero_or_pos t with rfl | ht
    · exact Or.inr ⟨∅, empty_subset _, SimpleGraph.isNClique_empty.mpr rfl⟩
    obtain ⟨s', rfl⟩ : ∃ s', s = s' + 1 := ⟨s - 1, by omega⟩
    obtain ⟨t', rfl⟩ : ∃ t', t = t' + 1 := ⟨t - 1, by omega⟩
    have hpos : 0 < #A := lt_of_lt_of_le (Nat.two_pow_pos _) hA
    obtain ⟨v, hv⟩ := card_pos.mp hpos
    set B := A.erase v
    have hB : #B + 1 = #A := card_erase_add_one hv
    have hsplit := card_filter_add_card_filter_not (s := B) (fun w => G.Adj v w)
    have h1 : 2 ^ (s' + 1 + (t' + 1)) = 2 ^ (s' + (t' + 1)) + 2 ^ (s' + 1 + t') := by
      rw [show s' + 1 + (t' + 1) = (s' + (t' + 1)) + 1 by omega,
        show s' + 1 + t' = s' + (t' + 1) by omega, pow_succ]; ring
    by_cases hN : 2 ^ (s' + (t' + 1)) ≤ #(B.filter (fun w => G.Adj v w))
    · rcases ih s' (t' + 1) (by omega) _ hN with ⟨S, hS, hc⟩ | ⟨S, hS, hc⟩
      · refine Or.inl ⟨insert v S, ?_, hc.insert fun b hb => (mem_filter.mp (hS hb)).2⟩
        intro x hx
        rcases mem_insert.mp hx with rfl | hx
        · exact hv
        · exact mem_of_mem_erase (mem_filter.mp (hS hx)).1
      · exact Or.inr ⟨S, fun x hx => mem_of_mem_erase (mem_filter.mp (hS hx)).1, hc⟩
    · have hM : 2 ^ (s' + 1 + t') ≤ #(B.filter (fun w => ¬ G.Adj v w)) := by omega
      rcases ih (s' + 1) t' (by omega) _ hM with ⟨S, hS, hc⟩ | ⟨S, hS, hc⟩
      · exact Or.inl ⟨S, fun x hx => mem_of_mem_erase (mem_filter.mp (hS hx)).1, hc⟩
      · refine Or.inr ⟨insert v S, ?_, hc.insert fun b hb => ?_⟩
        · intro x hx
          rcases mem_insert.mp hx with rfl | hx
          · exact hv
          · exact mem_of_mem_erase (mem_filter.mp (hS hx)).1
        · have hb' := mem_filter.mp (hS hb)
          exact (SimpleGraph.compl_adj G v b).mpr ⟨(ne_of_mem_erase hb'.1).symm, hb'.2⟩

theorem ramsey_mem (k l : ℕ) : 2 ^ (k + l) ∈ {n : Nat | ∀ G : SimpleGraph (Fin n),
    (∃ s : Finset (Fin n), G.IsNClique k s) ∨ (∃ s : Finset (Fin n), Gᶜ.IsNClique l s)} := by
  intro G
  rcases ramsey_aux G _ k l le_rfl univ (by simp) with ⟨S, -, h⟩ | ⟨S, -, h⟩
  · exact Or.inl ⟨S, h⟩
  · exact Or.inr ⟨S, h⟩

/-! `noSet A n k c = true` says: no `k`-set of vertices below `n` with bits set in the mask `c`
is pairwise related, where `x < y` are related when bit `x` of `A y` is set. The recursion
branches on whether the top vertex `n - 1` is in the set; including it masks `c` by `A (n - 1)`. -/

def noSet (A : ℕ → ℕ) : ℕ → ℕ → ℕ → Bool
  | _, 0, _ => false
  | 0, _ + 1, _ => true
  | n + 1, k + 1, c =>
    if c.testBit n then noSet A n k (c &&& A n) && noSet A n (k + 1) c else noSet A n (k + 1) c

theorem noSet_spec (A : ℕ → ℕ) (n : ℕ) : ∀ (k c : ℕ) (s : Finset ℕ),
    noSet A n k c = true → #s = k → (∀ x ∈ s, x < n ∧ c.testBit x = true) →
      (∀ x ∈ s, ∀ y ∈ s, x < y → (A y).testBit x = true) → False := by
  induction n with
  | zero =>
    intro k c s h hs hl _
    rcases k with _ | k
    · simp [noSet] at h
    · obtain ⟨x, hx⟩ := card_pos.mp (by omega : 0 < #s)
      exact absurd (hl x hx).1 (Nat.not_lt_zero _)
  | succ n ih =>
    intro k c s h hs hl hA
    rcases k with _ | k
    · simp [noSet] at h
    have hrest : (∀ x ∈ s, x < n) → noSet A n (k + 1) c = true → False := fun hlt h' =>
      ih (k + 1) c s h' hs (fun x hx => ⟨hlt x hx, (hl x hx).2⟩) hA
    by_cases hns : n ∈ s
    · have hc : c.testBit n = true := (hl n hns).2
      simp only [noSet, hc, if_true, Bool.and_eq_true] at h
      refine ih k _ (s.erase n) h.1 (by rw [card_erase_of_mem hns, hs]; rfl) ?_ ?_
      · intro x hx
        have hxs := mem_of_mem_erase hx
        have hxn : x < n := lt_of_le_of_ne (Nat.lt_succ_iff.mp (hl x hxs).1) (ne_of_mem_erase hx)
        refine ⟨hxn, ?_⟩
        rw [Nat.testBit_land, (hl x hxs).2, hA x hxs n hns hxn]; rfl
      · intro x hx y hy hxy
        exact hA x (mem_of_mem_erase hx) y (mem_of_mem_erase hy) hxy
    · have hlt : ∀ x ∈ s, x < n := fun x hx =>
        lt_of_le_of_ne (Nat.lt_succ_iff.mp (hl x hx).1) (fun e => hns (e ▸ hx))
      by_cases hc : c.testBit n = true
      · simp only [noSet, hc, if_true, Bool.and_eq_true] at h
        exact hrest hlt h.2
      · simp only [noSet, hc] at h
        exact hrest hlt h

/-- A graph on `Fin m` has no `k`-clique if `noSet A n k c` holds, where bit `a` of `A b`
is set for every adjacent pair `a < b`, `m ≤ n`, and `c` has the bits of all vertices. -/
theorem no_clique {m : ℕ} (R : SimpleGraph (Fin m)) (A : ℕ → ℕ) (n k c : ℕ)
    (hR : ∀ a b : Fin m, a.val < b.val → R.Adj a b → (A b.val).testBit a.val = true)
    (hl : ∀ a : Fin m, a.val < n ∧ c.testBit a.val = true) (h : noSet A n k c = true)
    (s : Finset (Fin m)) (hs : R.IsNClique k s) : False := by
  refine noSet_spec A n k c (s.map Fin.valEmbedding) h (by rw [card_map, hs.card_eq]) ?_ ?_
  · intro x hx
    obtain ⟨a, -, rfl⟩ := mem_map.mp hx
    exact hl a
  · intro x hx y hy hxy
    obtain ⟨a, ha, rfl⟩ := mem_map.mp hx
    obtain ⟨b, hb, rfl⟩ := mem_map.mp hy
    exact hR a b hxy (hs.isClique ha hb (Fin.ne_of_val_ne (Nat.ne_of_lt hxy)))

/-- The graph on `Fin m` whose adjacency rows are the bitmasks `rows`. -/
def graph (rows : List ℕ) (m : ℕ) : SimpleGraph (Fin m) :=
  SimpleGraph.fromRel fun a b => (rows.getD a.val 0).testBit b.val = true

/-- `rows` is symmetric on vertices below `n`. -/
def symm (rows : List ℕ) (n : ℕ) : Bool :=
  (List.range n).all fun a => (List.range n).all fun b =>
    (rows.getD a 0).testBit b == (rows.getD b 0).testBit a

theorem lower_bound (rows : List ℕ) (n k l : ℕ) (hsym : symm rows n = true)
    (h1 : noSet (fun b => rows.getD b 0) n k (2 ^ n - 1) = true)
    (h2 : noSet (fun b => (2 ^ n - 1) ^^^ rows.getD b 0) n l (2 ^ n - 1) = true) :
    n + 1 ≤ Erdos77.asymmetricRamsey k l := by
  unfold Erdos77.asymmetricRamsey
  refine le_csInf ⟨_, ramsey_mem k l⟩ fun m hm => ?_
  by_contra hlt
  have hmn : m ≤ n := by omega
  have hl : ∀ a : Fin m, a.val < n ∧ (2 ^ n - 1).testBit a.val = true := fun a =>
    ⟨by omega, by rw [Nat.testBit_two_pow_sub_one]; simp; omega⟩
  have hS : ∀ a b : Fin m, (rows.getD b.val 0).testBit a.val = (rows.getD a.val 0).testBit b.val :=
    fun a b => by
      have := List.all_eq_true.mp (List.all_eq_true.mp hsym b.val
        (List.mem_range.mpr (by omega))) a.val (List.mem_range.mpr (by omega))
      simpa using this
  rcases hm (graph rows m) with ⟨s, hs⟩ | ⟨s, hs⟩
  · refine no_clique _ _ n k _ (fun a b _ hab => ?_) hl h1 s hs
    rcases (SimpleGraph.fromRel_adj _ a b).mp hab with ⟨-, h | h⟩
    · rwa [hS]
    · exact h
  · refine no_clique _ _ n l _ (fun a b hab' hab => ?_) hl h2 s hs
    rw [SimpleGraph.compl_adj] at hab
    simp only [graph, SimpleGraph.fromRel_adj, not_and, not_or] at hab
    have hb := (hab.2 hab.1).2
    rw [Nat.testBit_xor, Nat.testBit_two_pow_sub_one]
    simp only [Bool.eq_false_iff.mpr hb]
    simp; omega

end RamseyMask

/-- Adjacency rows of a triangle-free graph on 27 vertices with no independent 8-set:
bit b of entry a is set when a ~ b. -/
def rows27 : List ℕ := [36056064, 69895184, 83895904, 39331328, 37773506, 42141700, 12058900, 1348624, 67310656, 2539532, 16783, 71864353, 35678592, 8458269, 26220048, 25234050, 3711264, 17826595, 13107841, 17107018, 67322056, 4264515, 19138584, 67428448, 38453252, 83890233, 42993926]

lemma check_symm : RamseyMask.symm rows27 27 = true := by
  decide +kernel

lemma check_clique : RamseyMask.noSet (fun b => rows27.getD b 0) 27 3 (2 ^ 27 - 1) = true := by
  decide +kernel

lemma check_indep :
    RamseyMask.noSet (fun b => (2 ^ 27 - 1) ^^^ rows27.getD b 0) 27 8 (2 ^ 27 - 1) = true := by
  decide +kernel

theorem solution : 28 ≤ Erdos77.asymmetricRamsey 3 8 :=
  RamseyMask.lower_bound rows27 27 3 8 check_symm check_clique check_indep
