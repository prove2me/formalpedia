-- Prove2me | solution 1 for RobertsonSeymour1991.GM10.Minimax.result_2_3
-- status  : ACCEPTED   (prove)
-- author  : @max
-- created : 2026-12-05T23:27:13.60359+00:00
-- url     : https://prove2.me/submissions/6f72329c-59d7-45d7-8fa3-ffda2390de5e

import Mathlib
import Definitions.hex_9b.hex_3e.Def_RobertsonSeymour1991_GM10_Minimax_Hypergraph
import Definitions.hex_cd.hex_ab.Def_RobertsonSeymour1991_GM10_Minimax_Tangle

open RobertsonSeymour1991.GM10.Minimax

theorem solution {V E : Type} [Finite V] [Finite E] (G : Hypergraph V E) (θ : ℕ)
    (𝒯 : Set (G.Sub × G.Sub)) (h𝒯 : G.IsTangle θ 𝒯) (hθ : 2 ≤ θ)
    (p₁ p₂ p₃ : G.Sub × G.Sub) (h₁ : p₁ ∈ 𝒯) (h₂ : p₂ ∈ 𝒯) (h₃ : p₃ ∈ 𝒯) :
    ((p₁.1.union p₂.1).union p₃.1).edges ≠ Set.univ := by
  obtain ⟨-, hsep, hfirst, hsecond, hfifth⟩ := h𝒯
  intro hE
  have hEdges : p₁.1.edges ∪ p₂.1.edges ∪ p₃.1.edges = Set.univ := hE
  -- a vertex outside V(A₁ ∪ A₂ ∪ A₃) is an end of no edge
  have hiso : ∀ (A : G.Sub), A.edges = p₁.1.edges → ∀ v, v ∉ A.verts ∪ p₂.1.verts ∪ p₃.1.verts →
      ∀ e, v ∉ G.ends e := by
    intro A hA v hv e he
    have : e ∈ p₁.1.edges ∪ p₂.1.edges ∪ p₃.1.edges := hEdges ▸ Set.mem_univ e
    rcases this with (h | h) | h
    · exact hv (Or.inl (Or.inl (A.ends_subset e (hA ▸ h) he)))
    · exact hv (Or.inl (Or.inr (p₂.1.ends_subset e h he)))
    · exact hv (Or.inr (p₃.1.ends_subset e h he))
  -- the separation (({v}, ∅), G) lies in 𝒯
  have hK : ∀ v, (⟨{v}, ∅, by simp⟩, Hypergraph.Sub.top G) ∈ 𝒯 := by
    intro v
    rcases hfirst ⟨{v}, ∅, by simp⟩ (Hypergraph.Sub.top G)
      ⟨by ext <;> simp [Hypergraph.Sub.union, Hypergraph.Sub.top], by simp⟩
      (by simp [Hypergraph.order, Hypergraph.Sub.top]; omega) with h | h
    · exact h
    · exact absurd rfl (hfifth _ h)
  have key : ∀ n : ℕ, ∀ A B : G.Sub, (A, B) ∈ 𝒯 → A.edges = p₁.1.edges →
      (A.verts ∪ p₂.1.verts ∪ p₃.1.verts)ᶜ.ncard = n → False := by
    intro n
    induction n with
    | zero =>
      intro A B hAB hA hn
      have hempty : (A.verts ∪ p₂.1.verts ∪ p₃.1.verts)ᶜ = ∅ :=
        (Set.ncard_eq_zero (Set.toFinite _)).mp hn
      apply hsecond (A, B) hAB p₂ h₂ p₃ h₃
      ext x
      · simpa [Hypergraph.Sub.union, Hypergraph.Sub.top] using
          (Set.compl_empty_iff.mp hempty ▸ Set.mem_univ x : x ∈ A.verts ∪ p₂.1.verts ∪ p₃.1.verts)
      · have : x ∈ p₁.1.edges ∪ p₂.1.edges ∪ p₃.1.edges := hEdges ▸ Set.mem_univ x
        simpa [Hypergraph.Sub.union, Hypergraph.Sub.top, hA] using this
    | succ n ih =>
      intro A B hAB hA hn
      obtain ⟨v, hv⟩ : (A.verts ∪ p₂.1.verts ∪ p₃.1.verts)ᶜ.Nonempty :=
        Set.nonempty_of_ncard_ne_zero (by omega)
      have hvA : v ∉ A.verts := fun h => hv (Or.inl (Or.inl h))
      have hvE := hiso A hA v hv
      obtain ⟨⟨hU, hD⟩, hord⟩ := hsep (A, B) hAB
      let A' : G.Sub := ⟨insert v A.verts, A.edges, fun e he => (A.ends_subset e he).trans
        (Set.subset_insert _ _)⟩
      let B' : G.Sub := ⟨B.verts \ {v}, B.edges, fun e he x hx =>
        ⟨B.ends_subset e he hx, fun h => hvE e (Set.mem_singleton_iff.mp h ▸ hx)⟩⟩
      have hUv : A.verts ∪ B.verts = Set.univ := congrArg Hypergraph.Sub.verts hU
      have hUe : A.edges ∪ B.edges = Set.univ := congrArg Hypergraph.Sub.edges hU
      have hsepA' : Hypergraph.IsSeparation A' B' := by
        refine ⟨?_, hD⟩
        ext x
        · simp only [Hypergraph.Sub.union, Hypergraph.Sub.top, A', B', Set.mem_univ, iff_true]
          by_cases hx : x = v
          · exact Or.inl (Or.inl hx)
          · rcases (hUv ▸ Set.mem_univ x : x ∈ A.verts ∪ B.verts) with h | h
            · exact Or.inl (Or.inr h)
            · exact Or.inr ⟨h, hx⟩
        · simp only [Hypergraph.Sub.union, Hypergraph.Sub.top, A', B']
          rw [hUe]
      have hinter : A'.verts ∩ B'.verts = A.verts ∩ B.verts := by
        ext x
        simp only [A', B', Set.mem_inter_iff, Set.mem_insert_iff, Set.mem_sdiff,
          Set.mem_singleton_iff]
        constructor
        · rintro ⟨h | h, h', hx⟩
          · exact absurd h hx
          · exact ⟨h, h'⟩
        · rintro ⟨h, h'⟩
          exact ⟨Or.inr h, h', fun hx => hvA (hx ▸ h)⟩
      have hordA' : Hypergraph.order A' B' < θ := by
        simpa [Hypergraph.order, hinter] using hord
      have hA'B' : (A', B') ∈ 𝒯 := by
        rcases hfirst A' B' hsepA' hordA' with h | h
        · exact h
        · exfalso
          apply hsecond (B', A') h (A, B) hAB _ (hK v)
          ext x
          · simp only [Hypergraph.Sub.union, Hypergraph.Sub.top, B', Set.mem_union,
              Set.mem_sdiff, Set.mem_singleton_iff, Set.mem_univ, iff_true]
            by_cases hx : x = v
            · exact Or.inr hx
            · rcases (hUv ▸ Set.mem_univ x : x ∈ A.verts ∪ B.verts) with h | h
              · exact Or.inl (Or.inr h)
              · exact Or.inl (Or.inl ⟨h, hx⟩)
          · simp only [Hypergraph.Sub.union, Hypergraph.Sub.top, B', Set.mem_union,
              Set.mem_univ, iff_true]
            rcases (hUe ▸ Set.mem_univ x : x ∈ A.edges ∪ B.edges) with h | h
            · exact Or.inl (Or.inr h)
            · exact Or.inl (Or.inl h)
      apply ih A' B' hA'B' hA
      have hset : (A'.verts ∪ p₂.1.verts ∪ p₃.1.verts)ᶜ =
          (A.verts ∪ p₂.1.verts ∪ p₃.1.verts)ᶜ \ {v} := by
        ext x
        simp only [A', Set.mem_compl_iff, Set.mem_union, Set.mem_insert_iff, Set.mem_sdiff,
          Set.mem_singleton_iff]
        tauto
      rw [hset, Set.ncard_sdiff_singleton_of_mem hv, hn]
      rfl
  exact key _ p₁.1 p₁.2 h₁ rfl rfl
