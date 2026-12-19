-- Prove2me | solution 1 for lovasz_dense_longest_path_reduction
-- status  : ACCEPTED   (prove)
-- author  : @1-13rm0d
-- created : 2026-12-19T04:47:22.530757+00:00
-- url     : https://prove2.me/submissions/2bb57a58-1078-488f-9b47-8c6c8defcb4a

import Mathlib

open SimpleGraph

theorem solution
    (rotate : ∀ {V : Type} [Fintype V] [DecidableEq V] (G : SimpleGraph V) [DecidableRel G.Adj]
      (l : List V) (a b : V), l.Nodup → l.IsChain G.Adj →
      l.head? = some a → l.getLast? = some b → ¬ G.Adj a b →
      (∀ v, G.Adj a v → v ∈ l) → (∀ v, G.Adj b v → v ∈ l) →
      ∀ s t : ℕ, 0 < s → 0 < t → s + t = G.minDegree + 1 →
      ∃ A B : Finset V, A.card = s ∧ B.card = t ∧ Disjoint A B ∧
        ∀ x ∈ A, ∀ y ∈ B, ∃ p : List V, p.Perm l ∧ p.IsChain G.Adj ∧
          p.head? = some x ∧ p.getLast? = some y)
    (grow : ∀ ε : ℝ, 0 < ε → ∃ n₀ : ℕ, ∀ {V : Type} [Fintype V] [DecidableEq V]
      (G : SimpleGraph V) [DecidableRel G.Adj], n₀ ≤ Fintype.card V →
      G.Connected → (∀ u v : V, ∃ φ : G ≃g G, φ u = v) → ε * Fintype.card V ≤ G.minDegree →
      ∀ S : Finset V, S.Nonempty → S ≠ Finset.univ →
      (∀ s t : ℕ, 0 < s → 0 < t → s + t = G.minDegree + 1 →
        ∃ A B : Finset V, A.card = s ∧ B.card = t ∧ Disjoint A B ∧
          ∀ x ∈ A, ∀ y ∈ B, ¬ G.Adj x y ∧ (∀ z ∉ S, ¬ G.Adj x z ∧ ¬ G.Adj y z) ∧
            ∃ p : List V, p.Nodup ∧ p.toFinset = S ∧ p.IsChain G.Adj ∧
              p.head? = some x ∧ p.getLast? = some y) →
      ∃ q : List V, q.Nodup ∧ q.IsChain G.Adj ∧ S.card < q.length) :
    ∀ ε : ℝ, 0 < ε → ∃ n₀ : ℕ, ∀ {V : Type} [Fintype V] [DecidableEq V]
      (G : SimpleGraph V) [DecidableRel G.Adj], n₀ ≤ Fintype.card V →
      G.Connected → (∀ u v : V, ∃ φ : G ≃g G, φ u = v) → ε * Fintype.card V ≤ G.minDegree →
      ∃ (a b : V) (p : G.Walk a b), p.IsHamiltonian := by
  have trapped : ∀ {V : Type} [DecidableEq V] {G : SimpleGraph V}, G.Connected →
      ∀ {l : List V} {a b : V}, l.Nodup → l.IsChain G.Adj → l.head? = some a →
      l.getLast? = some b → (∃ v, v ∉ l) →
      (∀ q : List V, q.Nodup → q.IsChain G.Adj → q.length ≤ l.length) →
      ¬ G.Adj a b ∧ (∀ v, G.Adj a v → v ∈ l) ∧ (∀ v, G.Adj b v → v ∈ l) := by
    intro V _ G hc l a b nd ch ha hb miss best
    have stay (p : List V) (perm : p.Perm l) (chain : p.IsChain G.Adj)
        (x : V) (hx : p.head? = some x) (v : V) (edge : G.Adj x v) : v ∈ l := by
      by_contra hv
      have hnd := List.nodup_cons.mpr ⟨mt perm.mem_iff.mp hv, perm.nodup_iff.mpr nd⟩
      have ext : (v :: p).IsChain G.Adj := by
        apply List.isChain_cons.mpr
        exact ⟨by simpa [hx] using edge.symm, chain⟩
      have := best _ hnd ext
      simp [perm.length_eq] at this
    refine ⟨?_, stay l (.refl _) ch a ha, stay l.reverse (List.reverse_perm _) ?_ b
      (by rw [List.head?_reverse, hb])⟩
    · intro close
      obtain ⟨w, hw⟩ := miss
      obtain ⟨walk⟩ := hc.preconnected a w
      obtain ⟨d, -, hin, hout⟩ := walk.exists_boundary_dart {x | x ∈ l}
        (List.mem_of_mem_head? ha) hw
      obtain ⟨u, v, eq⟩ := List.append_of_mem (show d.fst ∈ l from hin)
      have rotated : ((d.fst :: v) ++ u).IsChain G.Adj := by
        rw [eq, List.isChain_append] at ch
        apply ch.2.1.append ch.1
        intro x hx y hy
        have ex : some x = some b := by
          rw [eq, List.getLast?_append, show (d.fst :: v).getLast? = some x from hx] at hb
          exact hb
        have ey : some y = some a := by
          rw [eq, List.head?_append, show u.head? = some y from hy] at ha
          exact ha
        rw [Option.some.inj ex, Option.some.inj ey]
        exact close.symm
      exact hout (stay _ (by rw [eq]; exact List.perm_append_comm) rotated d.fst
        (by simp) d.snd d.adj)
    · exact List.isChain_reverse.mpr (ch.imp fun _ _ e => e.symm)
  intro ε hε
  obtain ⟨n, step⟩ := grow ε hε
  refine ⟨n, ?_⟩
  intro V _ _ G _ hn hc hv hd
  by_contra no
  classical
  obtain ⟨v⟩ := hc.nonempty
  let P (m : ℕ) := ∃ l : List V, l.Nodup ∧ l.IsChain G.Adj ∧ l.length = m
  have one : P 1 := ⟨[v], by simp, List.isChain_singleton _, rfl⟩
  have pos : 1 ≤ Fintype.card V := Fintype.card_pos_iff.mpr ⟨v⟩
  obtain ⟨l, nd, ch, len⟩ := Nat.findGreatest_spec pos one
  have best (q : List V) (nq : q.Nodup) (cq : q.IsChain G.Adj) : q.length ≤ l.length := by
    rw [len]
    exact Nat.le_findGreatest nq.length_le_card ⟨q, nq, cq, rfl⟩
  have ne : l ≠ [] := by
    have h := best [v] (by simp) (List.isChain_singleton _)
    rintro rfl
    simp at h
  have miss : ∃ w, w ∉ l := by
    by_contra! all
    let p := Walk.ofSupport l ne ch
    have hs : p.support = l := Walk.support_ofSupport ne ch
    have path : p.IsPath := (Walk.isPath_def _).mpr (hs.symm ▸ nd)
    exact no ⟨_, _, p, path.isHamiltonian_of_mem (by rw [hs]; exact all)⟩
  have ha := List.head?_eq_some_head ne
  have hb := List.getLast?_eq_some_getLast ne
  obtain ⟨nab, left, right⟩ := trapped hc nd ch ha hb miss best
  have hS_ne : l.toFinset.Nonempty := ⟨_, List.mem_toFinset.mpr (List.head_mem ne)⟩
  have hS_proper : l.toFinset ≠ Finset.univ := by
    obtain ⟨w, hw⟩ := miss
    intro eq
    exact hw (List.mem_toFinset.mp (eq.symm ▸ Finset.mem_univ w))
  have hS_best : ∀ q : List V, q.Nodup → q.IsChain G.Adj → q.length ≤ l.toFinset.card := by
    rw [List.toFinset_card_of_nodup nd]
    exact best
  have hS_holes : ∀ s t : ℕ, 0 < s → 0 < t → s + t = G.minDegree + 1 →
      ∃ A B : Finset V, A.card = s ∧ B.card = t ∧ Disjoint A B ∧
        ∀ x ∈ A, ∀ y ∈ B, ¬ G.Adj x y ∧ (∀ z ∉ l.toFinset, ¬ G.Adj x z ∧ ¬ G.Adj y z) ∧
          ∃ p : List V, p.Nodup ∧ p.toFinset = l.toFinset ∧ p.IsChain G.Adj ∧
            p.head? = some x ∧ p.getLast? = some y := by
    intro s t hs ht sum
    obtain ⟨A, B, ca, cb, dis, paths⟩ := rotate G l _ _ nd ch ha hb nab left right s t hs ht sum
    refine ⟨A, B, ca, cb, dis, ?_⟩
    intro x hx y hy
    obtain ⟨p, perm, cp, px, py⟩ := paths x hx y hy
    have np := perm.nodup_iff.mpr nd
    have same : p.toFinset = l.toFinset := by ext z; simp [perm.mem_iff]
    obtain ⟨nxy, xl, yl⟩ := trapped hc np cp px py
      (by simpa only [perm.mem_iff] using miss) (by rw [perm.length_eq]; exact best)
    refine ⟨nxy, ?_, p, np, same, cp, px, py⟩
    intro z hz
    have out : z ∉ p := fun h => hz (List.mem_toFinset.mpr (perm.mem_iff.mp h))
    exact ⟨mt (xl z) out, mt (yl z) out⟩
  obtain ⟨q, nq, cq, longer⟩ := step G hn hc hv hd l.toFinset hS_ne hS_proper hS_holes
  exact (hS_best q nq cq).not_gt longer
