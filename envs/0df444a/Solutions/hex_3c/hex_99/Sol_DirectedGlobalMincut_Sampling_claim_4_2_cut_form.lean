-- Prove2me | solution 1 for DirectedGlobalMincut.Sampling.claim_4_2_cut_form
-- status  : ACCEPTED   (prove)
-- author  : @Shuze Chen
-- created : 2026-11-29T00:39:36.925675+00:00
-- url     : https://prove2.me/submissions/ae83e0c1-6441-4ca1-a3fb-99f51da67f29

import Mathlib
import Theorems.hex_16.hex_a9.Thm_DirectedGlobalMincut_Sampling_claim_4_1_converse

open Classical
open DirectedGlobalMincut.Sampling BasicPackArb.Main

namespace C42C

variable {n m : ℕ}

def Rel (G : Graph n m) (T : Finset (Fin m)) (x y : Fin n) : Prop :=
  ∃ a ∈ T, G.tail a = x ∧ G.head a = y

lemma reach_of_tree {G : Graph n m} {r : Fin n} {T : Finset (Fin m)} (h : IsTree G r T) :
    ∀ v, Relation.ReflTransGen (Rel G T) r v := by
  obtain ⟨A, hv, hr, ha⟩ := h
  subst hr ha
  intro v
  exact A.reach v (by simp [hv])

/-- A spanning arborescence enters every rooted cut. -/
lemma tree_enters (G : Graph n m) (r : Fin n) (T : Finset (Fin m)) (hT : IsTree G r T)
    (hsub : T ⊆ G.arcs) (S : Finset (Fin n)) (hS : IsRootedCut r S) :
    1 ≤ (T ∩ G.enteringArcs S).card := by
  obtain ⟨⟨v, hv⟩, hr⟩ := hS
  have key : ∀ w, Relation.ReflTransGen (Rel G T) r w → w ∈ S →
      ∃ a ∈ T, G.tail a ∉ S ∧ G.head a ∈ S := by
    intro w hw
    induction hw with
    | refl => intro h; exact absurd h hr
    | @tail s t _ hst ih =>
      intro ht
      obtain ⟨a, ha, has, hat⟩ := hst
      by_cases hs : s ∈ S
      · exact ih hs
      · exact ⟨a, ha, has ▸ hs, hat ▸ ht⟩
  obtain ⟨a, ha, h1, h2⟩ := key v (reach_of_tree hT v) hv
  apply Finset.card_pos.2
  refine ⟨a, Finset.mem_inter.2 ⟨ha, ?_⟩⟩
  simp only [Digraph.enteringArcs, Finset.mem_filter]
  exact ⟨hsub ha, h1, h2⟩

lemma tree_sub (G : Graph n m) (r : Fin n) (T : Finset (Fin m)) (hT : IsTree G r T) :
    T ⊆ G.arcs := by
  obtain ⟨A, hv, hr, ha⟩ := hT
  subst hr ha
  exact A.arcs_subset

theorem main (G : Graph n m) (r : Fin n) (T : Finset (Fin m))
    (hT : IsTree G r T) (q x : Fin m → ℝ) (hx0 : ∀ e, 0 ≤ x e)
    (hxE : ∑ e, x e = (n : ℝ) - 1)
    (hxcut : ∀ S, IsRootedCut r S → 1 ≤ cutWeight G x S) (hdom : ∀ e, x e ≤ q e) :
    ∃ g, FeasibleFlow (warmNetwork G r T q) g ∧ warmProjection G r T g = x := by
  have hcut : ∀ S, IsRootedCut r S → 2 ≤ cutWeight G (fun e => incidence T e + x e) S := by
    intro S hS
    have h1 := hxcut S hS
    have h2 := tree_enters G r T hT (tree_sub G r T hT) S hS
    simp only [cutWeight, incidence] at h1 ⊢
    rw [Finset.sum_add_distrib, Finset.sum_boole]
    have e1 : (Finset.filter (fun e => e ∈ T) (G.enteringArcs S)) = T ∩ G.enteringArcs S := by
      ext e; simp [and_comm]
    rw [e1]
    have : (1 : ℝ) ≤ ((T ∩ G.enteringArcs S).card : ℝ) := by exact_mod_cast h2
    linarith
  obtain ⟨g, hg, hproj⟩ := claim_4_1_converse G r T hT q x hx0 hxE hcut
  refine ⟨g, ⟨hg, ?_⟩, hproj⟩
  intro a ha
  have ha' : warmAdj G r T a.1 a.2 := by simpa [warmNetwork] using ha
  rcases a with ⟨v | e | f, v' | e' | f'⟩
  · simp [warmAdj] at ha'
  · simp only [warmAdj] at ha'
    obtain ⟨_, hhd⟩ := ha'
    have hne : G.head e' ≠ r := hhd ▸ v.2
    have hgv : g (Sum.inl v, Sum.inr (Sum.inl e')) = x e' := by
      rw [← hproj]
      unfold warmProjection
      rw [dif_pos hne]
      congr 3
      exact Subtype.ext hhd.symm
    simp only [warmNetwork]
    rw [hgv]
    exact ENNReal.ofReal_le_ofReal (hdom e')
  · simp only [warmNetwork]; exact le_top
  · simp only [warmNetwork]; exact le_top
  · simp only [warmNetwork]; exact le_top
  · simp only [warmNetwork]; exact le_top
  · simp only [warmNetwork]; exact le_top
  · simp only [warmNetwork]; exact le_top
  · simp only [warmNetwork]; exact le_top

end C42C

theorem solution {n m : ℕ} (G : Graph n m) (r : Fin n) (T : Finset (Fin m))
    (hT : IsTree G r T) (q x : Fin m → ℝ) (hx0 : ∀ e, 0 ≤ x e)
    (hxE : ∑ e, x e = (n : ℝ) - 1)
    (hxcut : ∀ S, IsRootedCut r S → 1 ≤ cutWeight G x S) (hdom : ∀ e, x e ≤ q e) :
    ∃ g, FeasibleFlow (warmNetwork G r T q) g ∧ warmProjection G r T g = x :=
  C42C.main G r T hT q x hx0 hxE hxcut hdom
