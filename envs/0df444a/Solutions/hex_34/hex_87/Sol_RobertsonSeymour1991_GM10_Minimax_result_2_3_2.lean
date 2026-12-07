-- Prove2me | solution 2 for RobertsonSeymour1991.GM10.Minimax.result_2_3
-- status  : ACCEPTED   (prove)
-- author  : @axhoover
-- created : 2026-12-06T13:14:57.696371+00:00
-- url     : https://prove2.me/submissions/1107359a-1e42-4866-ac3d-bd9f0a7ffcbd

import Mathlib
import Definitions.hex_9b.hex_3e.Def_RobertsonSeymour1991_GM10_Minimax_Hypergraph
import Definitions.hex_cd.hex_ab.Def_RobertsonSeymour1991_GM10_Minimax_Tangle

set_option autoImplicit false

namespace RobertsonSeymour1991.GM10.Minimax

open RobertsonSeymour1991.GM10.Minimax.Hypergraph

variable {V E : Type}

/-- The subhypergraph `(S, ∅)`. -/
def vsub (G : Hypergraph V E) (S : Set V) : G.Sub := ⟨S, ∅, fun e he => absurd he (by simp)⟩

/-- `(V − S, E)` for a set `S` of isolated vertices. -/
def csub (G : Hypergraph V E) (S : Set V) (hS : ∀ v ∈ S, ∀ e, ¬ G.inc e v) : G.Sub :=
  ⟨Sᶜ, Set.univ, fun e _ v hv hvS => hS v hvS e hv⟩

lemma sep_v_c (G : Hypergraph V E) (S : Set V) (hS : ∀ v ∈ S, ∀ e, ¬ G.inc e v) :
    IsSeparation (vsub G S) (csub G S hS) ∧ order (vsub G S) (csub G S hS) = 0 := by
  refine ⟨⟨?_, ?_⟩, ?_⟩
  · apply Sub.ext
    · show S ∪ Sᶜ = Set.univ; simp
    · show (∅ : Set E) ∪ Set.univ = Set.univ; simp
  · show (∅ : Set E) ∩ Set.univ = ∅; simp
  · show (S ∩ Sᶜ).ncard = 0; simp

lemma sep_v_top (G : Hypergraph V E) (v : V) :
    IsSeparation (vsub G {v}) (Sub.top G) ∧ order (vsub G {v}) (Sub.top G) = 1 := by
  refine ⟨⟨?_, ?_⟩, ?_⟩
  · apply Sub.ext
    · show {v} ∪ Set.univ = Set.univ; simp
    · show (∅ : Set E) ∪ Set.univ = Set.univ; simp
  · show (∅ : Set E) ∩ Set.univ = ∅; simp
  · show ({v} ∩ Set.univ : Set V).ncard = 1; simp

lemma main23 [Finite V] [Finite E] (G : Hypergraph V E) (θ : ℕ)
    (𝒯 : Set (G.Sub × G.Sub)) (h𝒯 : G.IsTangle θ 𝒯) (hθ : 2 ≤ θ)
    (p₁ p₂ p₃ : G.Sub × G.Sub) (h₁ : p₁ ∈ 𝒯) (h₂ : p₂ ∈ 𝒯) (h₃ : p₃ ∈ 𝒯) :
    ((p₁.1.union p₂.1).union p₃.1).edges ≠ Set.univ := by
  classical
  obtain ⟨_, hsep, htri, hthree, hnu⟩ := h𝒯
  intro hE
  -- singletons
  have hsing : ∀ v, (vsub G {v}, Sub.top G) ∈ 𝒯 := by
    intro v
    obtain ⟨hs, ho⟩ := sep_v_top G v
    rcases htri _ _ hs (by omega) with h | h
    · exact h
    · exact absurd rfl (hnu _ h)
  -- sets of isolated vertices
  have hiso : ∀ s : Finset V, ∀ hS : ∀ v ∈ (s : Set V), ∀ e, ¬ G.inc e v,
      (vsub G s, csub G s hS) ∈ 𝒯 := by
    intro s
    induction s using Finset.induction_on with
    | empty =>
      intro hS
      obtain ⟨hs, ho⟩ := sep_v_c G _ hS
      rcases htri _ _ hs (by omega) with h | h
      · exact h
      · exact absurd (by simp [csub]) (hnu _ h)
    | insert v s hvs ih =>
      intro hS
      obtain ⟨hs, ho⟩ := sep_v_c G _ hS
      rcases htri _ _ hs (by omega) with h | h
      · exact h
      · exfalso
        have hS' : ∀ w ∈ (s : Set V), ∀ e, ¬ G.inc e w :=
          fun w hw => hS w (by simp [Finset.coe_insert] at hw ⊢; exact Or.inr hw)
        apply hthree _ h _ (ih hS') _ (hsing v)
        apply Sub.ext
        · show ((↑(insert v s) : Set V)ᶜ ∪ ↑s) ∪ {v} = Set.univ
          ext x; by_cases hx : x = v <;> simp [hx]; tauto
        · show (Set.univ ∪ ∅) ∪ ∅ = (Set.univ : Set E); simp
  -- the missing vertices
  set U := (p₁.1.union p₂.1).union p₃.1
  have hMiso : ∀ v ∈ U.vertsᶜ, ∀ e, ¬ G.inc e v := by
    intro v hv e he
    exact hv (U.ends_subset e (by rw [hE]; trivial) he)
  let M : Finset V := (Set.toFinite U.vertsᶜ).toFinset
  have hMc : (M : Set V) = U.vertsᶜ := by simp [M]
  have hM : ∀ v ∈ (M : Set V), ∀ e, ¬ G.inc e v := by rw [hMc]; exact hMiso
  have hσ := hiso M hM
  obtain ⟨⟨hu3, hi3⟩, ho3⟩ := hsep p₃ h₃
  have hv3 : p₃.1.verts ∪ p₃.2.verts = Set.univ := congrArg Sub.verts hu3
  have he3 : p₃.1.edges ∪ p₃.2.edges = Set.univ := congrArg Sub.edges hu3
  -- A₃ ∪ M and B₃ − M
  let A' : G.Sub := ⟨p₃.1.verts ∪ M, p₃.1.edges, fun e he v hv => Or.inl (p₃.1.ends_subset e he hv)⟩
  let B' : G.Sub := ⟨p₃.2.verts \ M, p₃.2.edges, fun e he v hv =>
    ⟨p₃.2.ends_subset e he hv, fun hvM => hM v hvM e hv⟩⟩
  have hsepP : IsSeparation A' B' := by
    refine ⟨?_, hi3⟩
    apply Sub.ext
    · show (p₃.1.verts ∪ ↑M) ∪ (p₃.2.verts \ ↑M) = Set.univ
      rw [Set.eq_univ_iff_forall]; intro x
      have hx3 : x ∈ p₃.1.verts ∪ p₃.2.verts := by rw [hv3]; trivial
      by_cases hx : x ∈ (M : Set V)
      · simp [hx]
      · rcases hx3 with h | h <;> simp [h, hx]
    · exact he3
  have hordP : order A' B' < θ := by
    have hle : order A' B' ≤ order p₃.1 p₃.2 := by
      apply Set.ncard_le_ncard _ (Set.toFinite _)
      rintro x ⟨hx1 | hx1, hx2, hx3⟩
      · exact ⟨hx1, hx2⟩
      · exact absurd hx1 hx3
    exact lt_of_le_of_lt hle ho3
  rcases htri A' B' hsepP hordP with h | h
  · apply hthree p₁ h₁ p₂ h₂ (A', B') h
    apply Sub.ext
    · show (p₁.1.verts ∪ p₂.1.verts) ∪ (p₃.1.verts ∪ ↑M) = Set.univ
      rw [hMc]; rw [Set.eq_univ_iff_forall]; intro x
      by_cases hx : x ∈ U.verts
      · have : x ∈ (p₁.1.verts ∪ p₂.1.verts) ∪ p₃.1.verts := hx
        simp only [Set.mem_union] at this ⊢; tauto
      · simp only [Set.mem_union, Set.mem_compl_iff]; tauto
    · exact hE
  · apply hthree (B', A') h p₃ h₃ _ hσ
    apply Sub.ext
    · show ((p₃.2.verts \ ↑M) ∪ p₃.1.verts) ∪ ↑M = Set.univ
      rw [Set.eq_univ_iff_forall]; intro x
      have hx3 : x ∈ p₃.1.verts ∪ p₃.2.verts := by rw [hv3]; trivial
      by_cases hx : x ∈ (M : Set V)
      · simp [hx]
      · rcases hx3 with h | h <;> simp [h, hx]
    · show (p₃.2.edges ∪ p₃.1.edges) ∪ ∅ = Set.univ
      rw [Set.union_empty, Set.union_comm, he3]

end RobertsonSeymour1991.GM10.Minimax

open RobertsonSeymour1991.GM10.Minimax in
theorem solution {V E : Type} [Finite V] [Finite E] (G : Hypergraph V E) (θ : ℕ)
    (𝒯 : Set (G.Sub × G.Sub)) (h𝒯 : G.IsTangle θ 𝒯) (hθ : 2 ≤ θ)
    (p₁ p₂ p₃ : G.Sub × G.Sub) (h₁ : p₁ ∈ 𝒯) (h₂ : p₂ ∈ 𝒯) (h₃ : p₃ ∈ 𝒯) :
    ((p₁.1.union p₂.1).union p₃.1).edges ≠ Set.univ :=
  main23 G θ 𝒯 h𝒯 hθ p₁ p₂ p₃ h₁ h₂ h₃

#print axioms solution
