-- Prove2me | solution 1 for BassanSimonSkermanSpiro2026.balanced_partition_conductance_le
-- status  : ACCEPTED   (prove)
-- author  : @mrfancypants
-- created : 2026-12-15T01:29:04.115552+00:00
-- url     : https://prove2.me/submissions/c48709bf-99ad-43c3-aa65-5efc40b75685

import Definitions.hex_37.hex_27.Def_BassanSimonSkermanSpiro2026_Defs
import Mathlib

open BassanSimonSkermanSpiro2026 Finset

lemma bp_cnt1 {α : Type*} [DecidableEq α] (s : Finset α) (a : α) (ha : a ∈ s) (n : ℕ) :
    ((powersetCard (n+1) s).filter (fun R => a ∈ R)).card = (s.card - 1).choose n := by
  rw [← card_erase_of_mem ha, ← card_powersetCard]
  refine card_nbij' (fun R => R.erase a) (fun R => insert a R) ?_ ?_ ?_ ?_
  · intro R hR
    simp only [coe_filter, mem_powersetCard, Set.mem_setOf_eq, mem_coe] at hR ⊢
    refine ⟨erase_subset_erase a hR.1.1, ?_⟩
    rw [card_erase_of_mem hR.2, hR.1.2]; simp
  · intro R hR
    simp only [coe_filter, mem_powersetCard, Set.mem_setOf_eq, mem_coe] at hR ⊢
    have haR : a ∉ R := fun h => by simpa using hR.1 h
    refine ⟨⟨insert_subset ha (hR.1.trans (erase_subset a s)), ?_⟩, mem_insert_self a R⟩
    rw [card_insert_of_notMem haR, hR.2]
  · intro R hR
    simp only [coe_filter, mem_powersetCard, Set.mem_setOf_eq, mem_coe] at hR
    exact insert_erase hR.2
  · intro R hR
    simp only [coe_filter, mem_powersetCard, Set.mem_setOf_eq, mem_coe] at hR
    have haR : a ∉ R := fun h => by simpa using hR.1 h
    exact erase_insert haR

lemma bp_cnt2 {α : Type*} [DecidableEq α] (s : Finset α) (a b : α) (ha : a ∈ s) (hb : b ∈ s)
    (hab : a ≠ b) (n : ℕ) :
    ((powersetCard (n+1) s).filter (fun R => a ∈ R ∧ b ∉ R)).card = (s.card - 2).choose n := by
  have hb' : b ∈ s.erase a := mem_erase.2 ⟨fun h => hab h.symm, hb⟩
  have : s.card - 2 = ((s.erase a).erase b).card := by
    rw [card_erase_of_mem hb', card_erase_of_mem ha]; omega
  rw [this, ← card_powersetCard]
  refine card_nbij' (fun R => R.erase a) (fun R => insert a R) ?_ ?_ ?_ ?_
  · intro R hR
    simp only [coe_filter, mem_powersetCard, Set.mem_setOf_eq, mem_coe] at hR ⊢
    refine ⟨?_, ?_⟩
    · intro x hx
      rw [mem_erase] at hx ⊢
      exact ⟨fun h => hR.2.2 (h ▸ hx.2), mem_erase.2 ⟨hx.1, hR.1.1 hx.2⟩⟩
    · rw [card_erase_of_mem hR.2.1, hR.1.2]; simp
  · intro R hR
    simp only [coe_filter, mem_powersetCard, Set.mem_setOf_eq, mem_coe] at hR ⊢
    have haR : a ∉ R := fun h => by simpa using (mem_erase.1 (hR.1 h)).2
    have hbR : b ∉ R := fun h => by simpa using hR.1 h
    refine ⟨⟨insert_subset ha ((hR.1.trans (erase_subset b _)).trans (erase_subset a s)), ?_⟩,
      mem_insert_self a R, ?_⟩
    · rw [card_insert_of_notMem haR, hR.2]
    · rw [mem_insert]; push_neg; exact ⟨fun h => hab h.symm, hbR⟩
  · intro R hR
    simp only [coe_filter, mem_powersetCard, Set.mem_setOf_eq, mem_coe] at hR
    exact insert_erase hR.2.1
  · intro R hR
    simp only [coe_filter, mem_powersetCard, Set.mem_setOf_eq, mem_coe] at hR
    have haR : a ∉ R := fun h => by simpa using (mem_erase.1 (hR.1 h)).2
    exact erase_insert haR

lemma bp_pair (k n : ℕ) (hk : n + 1 < k) (a b : Fin k) :
    (k - 1) * ((powersetCard (n+1) (univ : Finset (Fin k))).filter
        (fun R => a ∈ R ∧ b ∉ R)).card ≤
      (k - (n+1)) * ((powersetCard (n+1) (univ : Finset (Fin k))).filter (fun R => a ∈ R)).card := by
  by_cases hab : a = b
  · subst hab
    have : ((powersetCard (n+1) (univ : Finset (Fin k))).filter
        (fun R => a ∈ R ∧ a ∉ R)) = ∅ := by
      ext R; simp
    rw [this]; simp
  · rw [bp_cnt2 _ a b (mem_univ _) (mem_univ _) hab, bp_cnt1 _ a (mem_univ _)]
    simp only [card_univ, Fintype.card_fin]
    obtain ⟨j, rfl⟩ : ∃ j, k = j + 2 := ⟨k - 2, by omega⟩
    have h := Nat.choose_mul_succ_eq j n
    have e1 : j + 2 - 2 = j := by omega
    have e2 : j + 2 - 1 = j + 1 := by omega
    have e3 : j + 2 - (n + 1) = j + 1 - n := by omega
    rw [e1, e2, e3, mul_comm (j+1), h, mul_comm]

variable {V : Type} [Fintype V] [DecidableEq V]

lemma bp_vol_eq (G : SimpleGraph V) [DecidableRel G.Adj] (S : Finset V) :
    vol G S = ((univ.filter (fun p : V × V => G.Adj p.1 p.2)).filter (fun p => p.1 ∈ S)).card := by
  unfold vol
  rw [filter_filter, card_filter, Fintype.sum_prod_type, ← Finset.sum_filter_add_sum_filter_not univ (· ∈ S)]
  simp only [filter_mem_eq_inter, univ_inter]
  rw [sum_eq_zero (s := univ.filter (fun x => x ∉ S)) (fun x hx => by simp at hx; simp [hx]), add_zero]
  refine sum_congr rfl fun v hv => ?_
  rw [← SimpleGraph.card_neighborFinset_eq_degree, SimpleGraph.neighborFinset_eq_filter, card_filter]
  simp [hv]

lemma bp_swap {α β : Type*} (A : Finset α) (D : Finset β) (P : α → β → Prop)
    [∀ a b, Decidable (P a b)] :
    ∑ R ∈ A, (D.filter (fun p => P R p)).card = ∑ p ∈ D, (A.filter (fun R => P R p)).card := by
  simp only [card_filter]; exact sum_comm

theorem solution {V : Type} [Fintype V] [DecidableEq V] (G : SimpleGraph V) [DecidableRel G.Adj] (hG : NoIsolated G) (r k : ℕ) (hr : 1 ≤ r)
    (hrk : r < k) (f : V → Fin k) (hf : IsBalancedPartition G r k f) :
    conductance G ≤ ((k - r : ℕ) : ℚ) / ((k - 1 : ℕ) : ℚ) := by
  by_cases hV : Nonempty V
  swap
  · rw [conductance, dif_neg]
    · positivity
    · rintro ⟨S, hS⟩
      simp only [properSets, mem_filter] at hS
      obtain ⟨x, _⟩ := hS.2.1
      exact hV ⟨x⟩
  obtain ⟨v0⟩ := hV
  obtain ⟨n, rfl⟩ : ∃ n, r = n + 1 := ⟨r - 1, by omega⟩
  set D := univ.filter (fun p : V × V => G.Adj p.1 p.2) with hD
  set A := powersetCard (n+1) (univ : Finset (Fin k)) with hA
  set SR : Finset (Fin k) → Finset V := fun R => univ.filter (fun v => f v ∈ R) with hSR
  have hvol : ∀ R, vol G (SR R) = (D.filter (fun p => f p.1 ∈ R)).card := by
    intro R; rw [bp_vol_eq]; congr 1; ext p; simp [hSR, hD]
  have he : ∀ R, edgesBetween G (SR R) (SR R)ᶜ =
      (D.filter (fun p => f p.1 ∈ R ∧ f p.2 ∉ R)).card := by
    intro R; unfold edgesBetween; congr 1; ext p; simp [hSR, hD]; tauto
  have hle : ∀ R, edgesBetween G (SR R) (SR R)ᶜ ≤ vol G (SR R) := by
    intro R; rw [he, hvol]; exact card_le_card (fun x hx => by simp only [mem_filter] at hx ⊢; exact ⟨hx.1, hx.2.1⟩)
  have hsum : (k - 1) * ∑ R ∈ A, edgesBetween G (SR R) (SR R)ᶜ ≤
      (k - (n+1)) * ∑ R ∈ A, vol G (SR R) := by
    simp only [he, hvol]
    rw [bp_swap A D (fun R p => f p.1 ∈ R ∧ f p.2 ∉ R), bp_swap A D (fun R p => f p.1 ∈ R),
      mul_sum, mul_sum]
    exact sum_le_sum fun p _ => bp_pair k n hrk (f p.1) (f p.2)
  set A' := A.filter (fun R => 0 < vol G (SR R)) with hA'
  have hsum' : ∑ R ∈ A', (k - 1) * edgesBetween G (SR R) (SR R)ᶜ ≤
      ∑ R ∈ A', (k - (n+1)) * vol G (SR R) := by
    rw [hA', sum_filter_of_ne, sum_filter_of_ne, ← mul_sum, ← mul_sum]
    · exact hsum
    · intro R _ h; exact Nat.pos_of_ne_zero (right_ne_zero_of_mul h)
    · intro R _ h; have := hle R; have := right_ne_zero_of_mul h; omega
  have hpos : 0 < ∑ R ∈ A, vol G (SR R) := by
    simp only [hvol]
    rw [bp_swap A D (fun R p => f p.1 ∈ R)]
    obtain ⟨w, hw⟩ : ∃ w, G.Adj v0 w := by
      have := hG v0
      rw [← SimpleGraph.card_neighborFinset_eq_degree] at this
      obtain ⟨w, hw⟩ := card_pos.1 this
      exact ⟨w, by simpa using hw⟩
    refine lt_of_lt_of_le ?_ (single_le_sum (fun _ _ => Nat.zero_le _)
      (show (v0, w) ∈ D by simp [hD, hw]))
    rw [hA, bp_cnt1 _ _ (mem_univ _)]
    exact Nat.choose_pos (by simp; omega)
  have hne : A'.Nonempty := by
    by_contra hc
    rw [not_nonempty_iff_eq_empty] at hc
    have : ∑ R ∈ A, vol G (SR R) = ∑ R ∈ A', vol G (SR R) := by
      rw [hA', sum_filter_of_ne]; intro R _ h; exact Nat.pos_of_ne_zero h
    rw [this, hc, sum_empty] at hpos; exact lt_irrefl _ hpos
  obtain ⟨R, hRA', hR⟩ := exists_le_of_sum_le hne hsum'
  rw [hA', mem_filter] at hRA'
  set S := SR R
  have hRc : R.card = n + 1 := (mem_powersetCard.1 hRA'.1).2
  have hbal : vol G S ≤ numEdges G := hf R hRc
  have htot : vol G S + vol G Sᶜ = 2 * numEdges G := by
    rw [vol, vol, sum_add_sum_compl, SimpleGraph.sum_degrees_eq_twice_card_edges, numEdges]
  have hSmem : S ∈ properSets V := by
    simp only [properSets, mem_filter, mem_univ, true_and]
    constructor
    · rw [nonempty_iff_ne_empty]; intro h
      have := hRA'.2; rw [h] at this; simp [vol] at this
    · intro h
      have h2 : vol G Sᶜ = 0 := by rw [h]; simp [vol]
      have := hRA'.2; omega
  have hcond : conductance G ≤ condSet G S := by
    rw [conductance, dif_pos ⟨S, hSmem⟩]; exact inf'_le _ hSmem
  refine hcond.trans ?_
  have hmin : min ((vol G S : ℕ) : ℚ) (vol G Sᶜ) = vol G S := min_eq_left (by exact_mod_cast (show vol G S ≤ vol G Sᶜ by omega))
  rw [condSet, hmin]
  have hv : (0 : ℚ) < vol G S := by exact_mod_cast hRA'.2
  have hk : (0 : ℚ) < ((k - 1 : ℕ) : ℚ) := by
    have : 0 < k - 1 := by omega
    exact_mod_cast this
  rw [div_le_div_iff₀ hv hk]
  have : edgesBetween G S Sᶜ * (k - 1) ≤ (k - (n + 1)) * vol G S := by rw [mul_comm]; exact hR
  exact_mod_cast this
