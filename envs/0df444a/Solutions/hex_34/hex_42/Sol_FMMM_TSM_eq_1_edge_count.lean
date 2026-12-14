-- Prove2me | solution 1 for FMMM.TSM.eq_1_edge_count
-- status  : ACCEPTED   (prove)
-- author  : @jianyq
-- created : 2026-12-14T13:05:33.520198+00:00
-- url     : https://prove2.me/submissions/7a96bfd7-4b1d-422c-bea7-30040c30cac6

import Mathlib
import Definitions.hex_72.hex_eb.Def_FMMM_TSM_IsMaxTwoMatching
import Definitions.hex_6a.hex_e1.Def_FMMM_TSM_IsTSMColoring
import Definitions.hex_bc.hex_44.Def_FMMM_TSM_adsWith

open FMMM.TSM

private lemma ad_of_pieceEdge {A J : Type} {p : List (A ⊕ J)} {i : ℕ} {e : A × J}
    (he : pieceEdge p i = some e) (a : A) :
    e.1 = a ↔ p[i]? = some (Sum.inl a) ∨ p[i + 1]? = some (Sum.inl a) := by
  unfold pieceEdge at he
  split at he <;> cases he <;> simp_all

-- At a nonterminal vertex, either the outgoing or the preceding edge is blue.
private lemma blue_index (special : Prop) (k : ℕ) :
    ∃ i : ℕ, (i = k ∨ i + 1 = k) ∧
      ((special ∧ (i ≤ 1 ∨ Odd i)) ∨ (¬special ∧ Even i)) := by
  cases k with
  | zero =>
    refine ⟨0, Or.inl rfl, ?_⟩
    by_cases h : special <;> simp [h]
  | succ n =>
    by_cases h : special
    · by_cases ho : Odd n
      · exact ⟨n, Or.inr rfl, Or.inl ⟨h, Or.inr ho⟩⟩
      · exact ⟨n + 1, Or.inl rfl, Or.inl ⟨h, Or.inr (Nat.odd_add_one.mpr ho)⟩⟩
    · by_cases he : Even n
      · exact ⟨n, Or.inr rfl, Or.inr ⟨h, he⟩⟩
      · exact ⟨n + 1, Or.inl rfl, Or.inr ⟨h, Nat.even_add_one.mpr he⟩⟩

private lemma blue_of_degree_two {A J : Type} [DecidableEq A] [DecidableEq J]
    {F blue : Finset (A × J)} (hc : IsTSMColoring F blue) (a : A)
    (hd : (F.filter (fun e => e.1 = a)).card = 2) :
    0 < (blue.filter (fun e => e.1 = a)).card := by
  obtain ⟨e, he⟩ := Finset.card_pos.mp (show 0 < (F.filter (fun e => e.1 = a)).card by omega)
  obtain ⟨heF, hea⟩ := Finset.mem_filter.mp he
  obtain ⟨_, pieces, _, cover, rules⟩ := hc
  obtain ⟨p, hp, j, hj⟩ := cover e heF
  obtain ⟨valid, shape, color⟩ := rules p hp
  obtain ⟨k, hk⟩ : ∃ k : ℕ, p[k]? = some (Sum.inl a) := by
    rcases (ad_of_pieceEdge hj a).mp hea with h | h
    · exact ⟨j, h⟩
    · exact ⟨j + 1, h⟩
  -- A final occurrence is impossible on a path and repeats the start on a cycle.
  obtain ⟨k, hk, hklt⟩ : ∃ k : ℕ, p[k]? = some (Sum.inl a) ∧ k + 1 < p.length := by
    by_cases h : k + 1 < p.length
    · exact ⟨k, hk, h⟩
    have hlt := (List.getElem?_eq_some_iff.mp hk).choose
    have hend : p.getLast? = some (Sum.inl a) := by
      rw [List.getLast?_eq_getElem?, show p.length - 1 = k by omega]
      exact hk
    rcases shape with path | cycle
    · have hone : (F.filter (fun e => e.1 = a)).card = 1 := path.2.2.2 (Sum.inl a) hend
      omega
    · refine ⟨0, ?_, by have := cycle.1; omega⟩
      rw [← List.head?_eq_getElem?, cycle.2.1, hend]
  let special := p.Nodup ∧ Even (p.length - 1) ∧ ∃ j : J, p.head? = some (Sum.inr j)
  obtain ⟨i, hi, hblue⟩ := blue_index special k
  obtain ⟨f, _, hf⟩ := valid i (by omega)
  refine Finset.card_pos.mpr ⟨f, Finset.mem_filter.mpr
    ⟨(color i f hf).mpr hblue, (ad_of_pieceEdge hf a).mpr ?_⟩⟩
  rcases hi with hi | hi
  · exact Or.inl (hi.symm ▸ hk)
  · exact Or.inr (hi.symm ▸ hk)

private lemma degree_indicator (d b r : ℕ) (hs : r + b = d) (hd : d ≤ 2)
    (hb : d = 2 → 0 < b) :
    d = 2 * (if b = 1 ∧ r = 1 then 1 else 0) + 2 * (if b = 2 ∧ r = 0 then 1 else 0) +
      (if b = 1 ∧ r = 0 then 1 else 0) + (if b = 0 ∧ r = 1 then 1 else 0) := by
  split_ifs <;> omega

theorem solution {A J : Type} [Fintype A] [DecidableEq A] [DecidableEq J]
    (E F blue : Finset (A × J)) (hF : IsMaxTwoMatching E F) (hc : IsTSMColoring F blue) :
    F.card = 2 * (adsWith F blue 1 1).card + 2 * (adsWith F blue 2 0).card +
      (adsWith F blue 1 0).card + (adsWith F blue 0 1).card := by
  have classes (b r : ℕ) : (adsWith F blue b r).card = ∑ a : A,
      if (blue.filter (fun e => e.1 = a)).card = b ∧
        ((F \ blue).filter (fun e => e.1 = a)).card = r then 1 else 0 :=
    Finset.card_filter _ _
  rw [Finset.card_eq_sum_card_fiberwise (f := Prod.fst) (t := Finset.univ)
    (fun _ _ => Finset.mem_univ _)]
  simp only [classes, Finset.mul_sum, ← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun a _ => degree_indicator _ _ _ ?_ (hF.1.2.1 a)
    (blue_of_degree_two hc a)
  have split : (F \ blue).filter (fun e => e.1 = a) =
      F.filter (fun e => e.1 = a) \ blue.filter (fun e => e.1 = a) := by
    ext e
    simp only [Finset.mem_filter, Finset.mem_sdiff]
    tauto
  rw [split]
  exact Finset.card_sdiff_add_card_eq_card (Finset.filter_subset_filter _ hc.1)
