-- Prove2me | solution 1 for WeakGraphOracles.OneSided.Supplement.lemma_7_3
-- status  : ACCEPTED   (prove)
-- author  : @jianyq
-- created : 2026-12-14T13:17:59.310465+00:00
-- url     : https://prove2.me/submissions/f3c86d41-90e0-499c-8392-2371bb170f9e

import Mathlib
import Definitions.hex_92.hex_9f.Def_WeakGraphOracles_OneSided_Supplement_models
import Definitions.hex_5f.hex_77.Def_WeakGraphOracles_OneSided_Supplement_constructions

set_option autoImplicit false

open WeakGraphOracles.OneSided WeakGraphOracles.OneSided.Supplement

theorem solution (H : Pattern) (hH : 2 ≤ H.order) {n : ℕ} (G : SimpleGraph (Fin n))
    (C : Finset (H.graph ↪g G)) (hC : C.Nonempty) (G' : SimpleGraph (Fin n))
    (hG' : InducedFree {H} G') :
    (C.card : ℝ) / (maxPairLoad C : ℝ) ≤ (symmDiffCard G G' : ℝ) := by
  classical
  let D := (edges G \ edges G') ∪ (edges G' \ edges G)
  have hD (x y : Fin n) : s(x, y) ∈ D ↔
      (G.Adj x y ∧ ¬G'.Adj x y) ∨ (G'.Adj x y ∧ ¬G.Adj x y) := by
    simp only [D, Finset.mem_union, Finset.mem_sdiff, edges, SimpleGraph.mem_edgeFinset,
      SimpleGraph.mem_edgeSet]
  let covers (e : Sym2 (Fin n)) := C.filter fun φ => ∀ x ∈ e, ∃ a, φ a = x
  have hcover : C ⊆ D.biUnion covers := by
    intro φ hφ
    have hit : ∃ a b, s(φ a, φ b) ∈ D := by
      by_contra! h
      apply (hG' H (by simp)).false
      refine { toEmbedding := φ.toEmbedding, map_rel_iff' := ?_ }
      intro a b
      change G'.Adj (φ a) (φ b) ↔ H.graph.Adj a b
      refine Iff.trans ?_ φ.map_adj_iff
      have agree := mt (hD (φ a) (φ b)).mpr (h a b)
      exact ⟨fun h' => by_contra fun hn => agree (.inr ⟨h', hn⟩),
        fun hg => by_contra fun hn => agree (.inl ⟨hg, hn⟩)⟩
    obtain ⟨a, b, hab⟩ := hit
    refine Finset.mem_biUnion.mpr ⟨s(φ a, φ b), hab, Finset.mem_filter.mpr ⟨hφ, ?_⟩⟩
    intro x hx
    rcases Sym2.mem_iff.mp hx with ha | hb
    · exact ⟨a, ha.symm⟩
    · exact ⟨b, hb.symm⟩
  have hload (x y : Fin n) (hne : x ≠ y) : pairLoad C x y ≤ maxPairLoad C := by
    unfold maxPairLoad
    exact Finset.le_sup (f := fun p : Fin n × Fin n => pairLoad C p.1 p.2)
      (b := (x, y)) (by simp [hne])
  have hbound : ∀ e ∈ D, (covers e).card ≤ maxPairLoad C := by
    intro e
    induction e using Sym2.inductionOn with
    | _ x y =>
      intro he
      have hne : x ≠ y := by
        rcases (hD x y).mp he with h | h
        · exact h.1.ne
        · exact h.1.ne
      refine le_trans (Finset.card_le_card ?_) (hload x y hne)
      intro φ hφ
      obtain ⟨hmem, hall⟩ := Finset.mem_filter.mp hφ
      exact Finset.mem_filter.mpr ⟨hmem, hall x (Sym2.mem_mk_left x y),
        hall y (Sym2.mem_mk_right x y)⟩
  have hcount : C.card ≤ symmDiffCard G G' * maxPairLoad C :=
    (Finset.card_le_card hcover).trans (Finset.card_biUnion_le_card_mul D covers _ hbound)
  have hpos : 0 < maxPairLoad C := by
    obtain ⟨φ, hφ⟩ := hC
    let a : Fin H.order := ⟨0, by omega⟩
    let b : Fin H.order := ⟨1, by omega⟩
    have hab : a ≠ b := fun h => Nat.zero_ne_one (congrArg Fin.val h)
    refine lt_of_lt_of_le ?_ (hload (φ a) (φ b) (φ.injective.ne hab))
    exact Finset.card_pos.mpr ⟨φ, Finset.mem_filter.mpr ⟨hφ, ⟨a, rfl⟩, ⟨b, rfl⟩⟩⟩
  apply (div_le_iff₀ (by exact_mod_cast hpos : (0 : ℝ) < maxPairLoad C)).mpr
  exact_mod_cast hcount
