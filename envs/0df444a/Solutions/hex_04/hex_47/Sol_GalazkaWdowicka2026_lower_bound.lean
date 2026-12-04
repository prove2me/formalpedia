-- Prove2me | solution 1 for GalazkaWdowicka2026.lower_bound
-- status  : ACCEPTED   (prove)
-- author  : @max
-- created : 2026-12-04T17:00:24.309476+00:00
-- url     : https://prove2.me/submissions/b3fe5523-7bd9-4716-83b5-38600084a2f2

import Definitions.hex_56.hex_17.Def_GalazkaWdowicka2026_Defs
import Mathlib

namespace GalazkaWdowicka2026
open Finset

variable {V : Type*} {H : SimpleGraph V} {r : V → ℕ}

lemma adj_leaf (q : Σ v, Fin (r v)) (y : CV H r) :
    (corona H r).Adj (Sum.inr (Sum.inr (Sum.inl q))) y ↔ y = Sum.inr (Sum.inl q) := by
  rcases y with v | p | p | e
  · simp [corona, crel, SimpleGraph.fromRel_adj]
  · simp only [corona, crel, SimpleGraph.fromRel_adj, Sum.inr.injEq, Sum.inl.injEq]
    constructor
    · rintro ⟨-, h | h⟩ <;> simp_all
    · rintro rfl; simp
  · simp [corona, crel, SimpleGraph.fromRel_adj]
  · simp [corona, crel, SimpleGraph.fromRel_adj]

lemma adj_mid (q : Σ v, Fin (r v)) (y : CV H r) :
    (corona H r).Adj (Sum.inr (Sum.inl q)) y ↔
      y = Sum.inl q.1 ∨ y = Sum.inr (Sum.inr (Sum.inl q)) := by
  rcases y with v | p | p | e
  · simp only [corona, crel, SimpleGraph.fromRel_adj, Sum.inl.injEq, reduceCtorEq, false_or, or_false]
    constructor
    · rintro ⟨-, h | h⟩ <;> simp_all
    · rintro rfl; simp
  · simp [corona, crel, SimpleGraph.fromRel_adj]
  · simp only [corona, crel, SimpleGraph.fromRel_adj, Sum.inr.injEq, Sum.inl.injEq, reduceCtorEq, false_or]
    constructor
    · rintro ⟨-, h | h⟩ <;> simp_all
    · rintro rfl; simp
  · simp [corona, crel, SimpleGraph.fromRel_adj]

lemma adj_w (e : H.edgeSet) (y : CV H r) :
    (corona H r).Adj (Sum.inr (Sum.inr (Sum.inr e))) y ↔ ∃ v ∈ (e : Sym2 V), y = Sum.inl v := by
  rcases y with v | p | p | e <;> simp [corona, crel, SimpleGraph.fromRel_adj]

lemma card_Phi [Fintype V] [DecidableEq V] [DecidableRel H.Adj] (X : Finset V) :
    (Phi H r X).card = R r + fcost H r X := by
  have hsub : (uncovered H X).filter (· ∈ H.edgeSet) = uncovered H X := by
    apply Finset.filter_true_of_mem
    intro e he
    exact SimpleGraph.mem_edgeFinset.mp (Finset.mem_filter.mp he).1
  simp only [Phi, card_disjSum, card_sigma, Finset.card_univ, Fintype.card_fin, Finset.card_subtype,
    hsub, Fintype.card_sigma, R, fcost, fcostB, sum_add_distrib, sum_const, smul_eq_mul, mul_one]
  ring

end GalazkaWdowicka2026

open GalazkaWdowicka2026 Finset in
theorem solution {V : Type*} [Fintype V] [DecidableEq V] (H : SimpleGraph V)
    [DecidableRel H.Adj] (r : V → ℕ) (D : Finset (CV H r)) (hD : IsCertDom (corona H r) D) (X : Finset V)
    (hX : ∀ v, v ∈ X ↔ (Sum.inl v : CV H r) ∈ D) :
    R r + fcost H r X ≤ D.card := by
  classical
  obtain ⟨hdom, hcert⟩ := hD
  have mid_mem : ∀ q : Σ v, Fin (r v), (Sum.inr (Sum.inl q) : CV H r) ∈ D := by
    intro q
    by_contra hq
    have hl : (Sum.inr (Sum.inr (Sum.inl q)) : CV H r) ∈ D := by
      by_contra hl
      obtain ⟨y, hy, hadj⟩ := hdom _ hl
      rw [adj_leaf] at hadj
      exact hq (hadj ▸ hy)
    apply hcert _ hl
    rw [Finset.card_eq_one]
    refine ⟨Sum.inr (Sum.inl q), ?_⟩
    ext y
    simp only [mem_filter, mem_univ, true_and, mem_singleton, adj_leaf]
    constructor
    · exact fun h => h.1
    · rintro rfl; exact ⟨rfl, hq⟩
  have leaf_mem : ∀ q : Σ v, Fin (r v), q.1 ∈ X → (Sum.inr (Sum.inr (Sum.inl q)) : CV H r) ∈ D := by
    intro q hqX
    by_contra hl
    apply hcert _ (mid_mem q)
    rw [Finset.card_eq_one]
    refine ⟨Sum.inr (Sum.inr (Sum.inl q)), ?_⟩
    ext y
    simp only [mem_filter, mem_univ, true_and, mem_singleton, adj_mid]
    constructor
    · rintro ⟨rfl | rfl, h⟩
      · exact absurd ((hX _).mp hqX) h
      · rfl
    · rintro rfl; exact ⟨Or.inr rfl, hl⟩
  have w_mem : ∀ e : H.edgeSet, (∀ v ∈ (e : Sym2 V), v ∉ X) →
      (Sum.inr (Sum.inr (Sum.inr e)) : CV H r) ∈ D := by
    intro e he
    by_contra hw
    obtain ⟨y, hy, hadj⟩ := hdom _ hw
    rw [adj_w] at hadj
    obtain ⟨v, hv, rfl⟩ := hadj
    exact he v hv ((hX v).mpr hy)
  rw [← card_Phi]
  apply Finset.card_le_card
  intro x hx
  rcases x with v | q | q | e
  · simpa [Phi, hX] using hx
  · exact mid_mem q
  · simp only [Phi, inr_mem_disjSum, inl_mem_disjSum, mem_sigma] at hx
    exact leaf_mem q hx.1
  · simp only [Phi, inr_mem_disjSum, mem_subtype, uncovered, mem_filter] at hx
    exact w_mem e hx.2
