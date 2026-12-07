-- Prove2me | solution 1 for MinColorPath.MinorFree.lemma_3_2
-- status  : ACCEPTED   (prove)
-- author  : @axhoover
-- created : 2026-12-06T14:17:44.651511+00:00
-- url     : https://prove2.me/submissions/f77b60e3-a47d-48a5-9b02-95b8fd7c401f

import Mathlib
import Definitions.hex_fc.hex_e7.Def_MinColorPath_MinorFree_Diagram

set_option autoImplicit false

namespace MinColorPath.MinorFree

namespace MCP32

open Classical

variable {V C : Type} [Fintype V]

/-- The blob of a diagram vertex: `{u}` for a base vertex, `V_τ` for a color vertex. -/
def blob {G : SimpleGraph V} (cl : V → Finset C) (H : G.Subgraph) : DV cl H → Set V
  | Sum.inl u => {u.1}
  | Sum.inr τ => Vtau cl τ.1

theorem pal_sub {G : SimpleGraph V} {P : Finset C} {cl : V → Finset C}
    (hG : IsColoredGraph G P cl) (H : G.Subgraph) (τ : diagPal cl H) : τ.1 ∈ P := by
  have h := τ.2
  unfold diagPal colSet at h
  rw [Finset.mem_biUnion] at h
  obtain ⟨v, -, hv⟩ := h
  exact hG.1 v hv

theorem blob_nonempty {G : SimpleGraph V} {P : Finset C} {cl : V → Finset C}
    (hG : IsColoredGraph G P cl) (H : G.Subgraph) (z : DV cl H) : (blob cl H z).Nonempty := by
  cases z with
  | inl u => exact ⟨u.1, rfl⟩
  | inr τ => exact (hG.2 τ.1 (pal_sub hG H τ)).1

theorem blob_reach {G : SimpleGraph V} {P : Finset C} {cl : V → Finset C}
    (hG : IsColoredGraph G P cl) (H : G.Subgraph) (W : Set V) (z : DV cl H)
    (hW : blob cl H z ⊆ W) (x y : V) (hx : x ∈ blob cl H z) (hy : y ∈ blob cl H z) :
    (G.induce W).Reachable ⟨x, hW hx⟩ ⟨y, hW hy⟩ := by
  cases z with
  | inl u =>
    have hx' : x = u.1 := hx
    have hy' : y = u.1 := hy
    subst hx' hy'
    rfl
  | inr τ =>
    have hc := (hG.2 τ.1 (pal_sub hG H τ)).2
    have r := hc ⟨x, hx⟩ ⟨y, hy⟩
    exact r.map (G.induceHomOfLE hW).toHom

theorem adj_blob {G : SimpleGraph V} (cl : V → Finset C) (H : G.Subgraph) (d : ℕ)
    (hd : d = 0 ∨ d = 1) (z z' : DV cl H) (h : (diagGraph cl d H).Adj z z') :
    ∃ x ∈ blob cl H z, ∃ y ∈ blob cl H z', x = y ∨ G.Adj x y := by
  cases z with
  | inl u =>
    cases z' with
    | inl v => exact ⟨u.1, rfl, v.1, rfl, Or.inr (H.adj_sub h)⟩
    | inr τ => exact ⟨u.1, rfl, u.1, (h : τ.1 ∈ cl u.1), Or.inl rfl⟩
  | inr τ =>
    cases z' with
    | inl v => exact ⟨v.1, (h : τ.1 ∈ cl v.1), v.1, rfl, Or.inl rfl⟩
    | inr τ' =>
      have h' : (colorPowGraph cl d).Adj τ.1 τ'.1 := h
      obtain ⟨hne, hle⟩ := h'
      rcases hd with rfl | rfl
      · exfalso
        have : (colorGraph cl).edist τ.1 τ'.1 = 0 := by
          have : (colorGraph cl).edist τ.1 τ'.1 ≤ 0 := by exact_mod_cast hle
          exact le_antisymm this bot_le
        exact hne (SimpleGraph.edist_eq_zero_iff.1 this)
      · have hle' : (colorGraph cl).edist τ.1 τ'.1 ≤ 1 := by exact_mod_cast hle
        rcases SimpleGraph.edist_le_one_iff_adj_or_eq.1 hle' with ha | ha
        · obtain ⟨-, v, h1, h2⟩ := ha
          exact ⟨v, h1, v, h2, Or.inl rfl⟩
        · exact absurd ha hne

end MCP32

end MinColorPath.MinorFree

open MinColorPath.MinorFree MinColorPath.MinorFree.MCP32 in
/-- Lemma 3.2 (Min-Color Path, minor-free): connectivity transfers from the diagram. -/
theorem solution {V C : Type} [Fintype V] [DecidableEq V] [DecidableEq C]
    (G : SimpleGraph V) (P : Finset C) (cl : V → Finset C) (hG : IsColoredGraph G P cl)
    (H : G.Subgraph) (d : ℕ) (hd : d = 0 ∨ d = 1) (U : Set (DV cl H))
    (hU : ((diagGraph cl d H).induce U).Connected) :
    (G.induce {v | (∃ h : v ∈ subVerts H, (Sum.inl ⟨v, h⟩ : DV cl H) ∈ U) ∨
      ∃ τ : ↥(diagPal cl H), (Sum.inr τ : DV cl H) ∈ U ∧ τ.1 ∈ cl v}).Connected := by
  set W : Set V := {v | (∃ h : v ∈ subVerts H, (Sum.inl ⟨v, h⟩ : DV cl H) ∈ U) ∨
      ∃ τ : ↥(diagPal cl H), (Sum.inr τ : DV cl H) ∈ U ∧ τ.1 ∈ cl v} with hWdef
  have hsub : ∀ z ∈ U, blob cl H z ⊆ W := by
    intro z hz x hx
    cases z with
    | inl u =>
      have hx' : x = u.1 := hx
      subst hx'
      exact Or.inl ⟨u.2, hz⟩
    | inr τ => exact Or.inr ⟨τ, hz, hx⟩
  -- main propagation along walks of D[U]
  have main : ∀ (a b : U), ((diagGraph cl d H).induce U).Reachable a b →
      ∀ x (hx : x ∈ blob cl H a.1) y (hy : y ∈ blob cl H b.1),
        (G.induce W).Reachable ⟨x, hsub a.1 a.2 hx⟩ ⟨y, hsub b.1 b.2 hy⟩ := by
    intro a b ⟨p⟩
    induction p with
    | nil => exact fun x hx y hy => blob_reach hG H W _ (hsub _ (Subtype.prop _)) x y hx hy
    | @cons a c b hac q ih =>
      intro x hx y hy
      obtain ⟨x0, hx0, y0, hy0, hxy⟩ := adj_blob cl H d hd a.1 c.1 hac
      have r1 := blob_reach hG H W a.1 (hsub _ a.2) x x0 hx hx0
      have r3 := ih y0 hy0 y hy
      have r2 : (G.induce W).Reachable ⟨x0, hsub _ a.2 hx0⟩ ⟨y0, hsub _ c.2 hy0⟩ := by
        rcases hxy with e | e
        · subst e; rfl
        · exact SimpleGraph.Adj.reachable (by simpa using e)
      exact r1.trans (r2.trans r3)
  have cover : ∀ x ∈ W, ∃ z : U, x ∈ blob cl H z.1 := by
    intro x hx
    rcases hx with ⟨h, hz⟩ | ⟨τ, hz, hτ⟩
    · exact ⟨⟨_, hz⟩, rfl⟩
    · exact ⟨⟨_, hz⟩, hτ⟩
  obtain ⟨z0⟩ := hU.nonempty
  obtain ⟨x0, hx0⟩ := blob_nonempty hG H z0.1
  haveI : Nonempty W := ⟨⟨x0, hsub _ z0.2 hx0⟩⟩
  refine SimpleGraph.Connected.mk ?_
  intro ⟨x, hx⟩ ⟨y, hy⟩
  obtain ⟨a, ha⟩ := cover x hx
  obtain ⟨b, hb⟩ := cover y hy
  exact main a b (hU.preconnected a b) x ha y hb

#print axioms solution
