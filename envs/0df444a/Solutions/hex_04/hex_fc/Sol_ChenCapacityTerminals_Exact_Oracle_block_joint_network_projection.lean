-- Prove2me | solution 1 for ChenCapacityTerminals.Exact.Oracle.block_joint_network_projection
-- status  : ACCEPTED   (prove)
-- author  : @Shuze Chen
-- created : 2026-11-29T12:29:57.13313+00:00
-- url     : https://prove2.me/submissions/f595f111-b3c7-458c-a665-e5d3f9c8580b

import Theorems.hex_6a.hex_e9.Thm_ChenCapacityTerminals_Exact_Oracle_joint_network_cut_split

set_option autoImplicit false

open ChenCapacityTerminals.Exact

open Finset

theorem jm_vert (s t : ℕ) (Gs : List Network) (x : ℕ) :
    x ∈ (Gs.foldr (fun G U => (⟨G.vertices ∪ U.vertices, G.arcs ++ U.arcs⟩ : Network))
      ⟨{s, t}, []⟩).vertices ↔ x = s ∨ x = t ∨ ∃ G' ∈ Gs, x ∈ G'.vertices := by
  induction Gs with
  | nil => simp
  | cons a l ihl =>
    simp only [List.foldr_cons, Finset.mem_union, ihl, List.mem_cons]
    constructor
    · rintro (h | h | h | ⟨G', hG', h⟩)
      · exact Or.inr (Or.inr ⟨a, Or.inl rfl, h⟩)
      · exact Or.inl h
      · exact Or.inr (Or.inl h)
      · exact Or.inr (Or.inr ⟨G', Or.inr hG', h⟩)
    · rintro (h | h | ⟨G', hG' | hG', h⟩)
      · exact Or.inr (Or.inl h)
      · exact Or.inr (Or.inr (Or.inl h))
      · subst hG'; exact Or.inl h
      · exact Or.inr (Or.inr (Or.inr ⟨G', hG', h⟩))

theorem jm_arcs (s t : ℕ) (Gs : List Network) (e : Arc)
    (he : e ∈ (Gs.foldr (fun G U => (⟨G.vertices ∪ U.vertices, G.arcs ++ U.arcs⟩ : Network))
      ⟨{s, t}, []⟩).arcs) : ∃ G' ∈ Gs, e ∈ G'.arcs := by
  induction Gs with
  | nil => simp at he
  | cons a l ihl =>
    simp only [List.foldr_cons, List.mem_append] at he
    rcases he with he | he
    · exact ⟨a, by simp, he⟩
    · obtain ⟨G', hG', h⟩ := ihl he; exact ⟨G', by simp [hG'], h⟩

theorem solution (s t : ℕ) (Gs : List Network)
    (hV : ∀ G ∈ Gs, G.Valid)
    (hst : ∀ G ∈ Gs, s ∈ G.vertices ∧ t ∈ G.vertices)
    (hdisj : Gs.Pairwise fun G G' => G.vertices ∩ G'.vertices = {s, t}) :
    -- the joint network of a whole block: disjoint copies glued only at s and at t
    let U : Network := Gs.foldr (fun G U => ⟨G.vertices ∪ U.vertices, G.arcs ++ U.arcs⟩) ⟨{s, t}, []⟩
    -- a joint cut is the tuple of its component cuts, and its value is their sum ...
    (∀ X : Finset ℕ, cut U X = (Gs.map fun G => cut G (X ∩ G.vertices)).sum) ∧
    -- ... so every minimum joint s-t cut projects to a minimum s-t cut in every component
    (∀ X : Finset ℕ, OptimalPair U s t X → ∀ G ∈ Gs, OptimalPair G s t (X ∩ G.vertices)) := by
  intro U
  induction Gs with
  | nil =>
    refine ⟨fun X => ?_, fun X _ G hG => by simp at hG⟩
    simp [U, cut, weight]
  | cons G Gs ih =>
    have hV' : ∀ G' ∈ Gs, G'.Valid := fun G' h => hV G' (by simp [h])
    have hst' : ∀ G' ∈ Gs, s ∈ G'.vertices ∧ t ∈ G'.vertices := fun G' h => hst G' (by simp [h])
    rw [List.pairwise_cons] at hdisj
    obtain ⟨ih1, ih2⟩ := ih hV' hst' hdisj.2
    set U' : Network := Gs.foldr (fun G U => ⟨G.vertices ∪ U.vertices, G.arcs ++ U.arcs⟩) ⟨{s, t}, []⟩
      with hU'
    have memU' : ∀ x, x ∈ U'.vertices ↔ x = s ∨ x = t ∨ ∃ G' ∈ Gs, x ∈ G'.vertices :=
      fun x => jm_vert s t Gs x
    have arcsU' : ∀ e ∈ U'.arcs, ∃ G' ∈ Gs, e ∈ G'.arcs := fun e he => jm_arcs s t Gs e he
    have hVU' : U'.Valid := by
      intro e he
      obtain ⟨G', hG', h⟩ := arcsU' e he
      obtain ⟨h1, h2, h3⟩ := hV' G' hG' e h
      exact ⟨(memU' _).2 (Or.inr (Or.inr ⟨G', hG', h1⟩)),
        (memU' _).2 (Or.inr (Or.inr ⟨G', hG', h2⟩)), h3⟩
    have hGst := hst G (by simp)
    have hI : G.vertices ∩ U'.vertices = {s, t} := by
      ext x
      simp only [Finset.mem_inter, memU', Finset.mem_insert, Finset.mem_singleton]
      constructor
      · rintro ⟨hx, h | h | ⟨G', hG', hx'⟩⟩
        · exact Or.inl h
        · exact Or.inr h
        · have := hdisj.1 G' hG'
          have hx2 : x ∈ G.vertices ∩ G'.vertices := Finset.mem_inter.2 ⟨hx, hx'⟩
          rw [this] at hx2; simpa using hx2
      · rintro (h | h)
        · subst h; exact ⟨hGst.1, Or.inl rfl⟩
        · subst h; exact ⟨hGst.2, Or.inr (Or.inl rfl)⟩
    have hsub : ∀ G' ∈ Gs, G'.vertices ⊆ U'.vertices := fun G' hG' x hx =>
      (memU' x).2 (Or.inr (Or.inr ⟨G', hG', hx⟩))
    have key := ChenCapacityTerminals.Exact.Oracle.joint_network_cut_split G U' (hV G (by simp)) hVU' s t hI
    have hUeq : U = ⟨G.vertices ∪ U'.vertices, G.arcs ++ U'.arcs⟩ := rfl
    have proj : ∀ X : Finset ℕ, ∀ G' ∈ Gs, X ∩ U'.vertices ∩ G'.vertices = X ∩ G'.vertices := by
      intro X G' hG'
      rw [Finset.inter_assoc, Finset.inter_eq_right.2 (hsub G' hG')]
    refine ⟨fun X => ?_, fun X hX G'' hG'' => ?_⟩
    · rw [hUeq, key.1 X, ih1 (X ∩ U'.vertices)]
      simp only [List.map_cons, List.sum_cons]
      congr 1
      apply congrArg
      apply List.map_congr_left
      intro G' hG'
      rw [proj X G' hG']
    · rw [hUeq] at hX
      obtain ⟨hA, hB⟩ := key.2 X hX
      simp only [List.mem_cons] at hG''
      rcases hG'' with h | h
      · subst h; exact hA
      · have := ih2 _ hB G'' h
        rwa [proj X G'' h] at this
