-- Prove2me | solution 1 for pebbling_tree_product_reduction
-- status  : ACCEPTED   (prove)
-- author  : @1-13rm0d
-- created : 2026-12-19T04:54:05.638007+00:00
-- url     : https://prove2.me/submissions/5781b7a5-0756-4bb7-8e48-44e2d221b01e

import Mathlib

theorem solution
    (treeCase : ∀ {V W : Type} [Fintype V] [Fintype W] [DecidableEq V] [DecidableEq W]
      (G : SimpleGraph V) (H : SimpleGraph W),
      G.Connected → H.Connected → G.IsTree → H.IsTree →
      sInf { n | ∀ D : V × W → ℕ, (∑ v, D v) = n → ∀ t, ∃ D',
        Relation.ReflTransGen (fun A B : V × W → ℕ =>
          ∃ v w, A v ≥ 2 ∧ (G □ H).Adj v w ∧
            B = fun u => if u = w then A u + 1 else if u = v then A u - 2 else A u) D D' ∧
        1 ≤ D' t } ≤
      sInf { n | ∀ D : V → ℕ, (∑ v, D v) = n → ∀ t, ∃ D',
        Relation.ReflTransGen (fun A B : V → ℕ =>
          ∃ v w, A v ≥ 2 ∧ G.Adj v w ∧
            B = fun u => if u = w then A u + 1 else if u = v then A u - 2 else A u) D D' ∧
        1 ≤ D' t } *
      sInf { n | ∀ D : W → ℕ, (∑ v, D v) = n → ∀ t, ∃ D',
        Relation.ReflTransGen (fun A B : W → ℕ =>
          ∃ v w, A v ≥ 2 ∧ H.Adj v w ∧
            B = fun u => if u = w then A u + 1 else if u = v then A u - 2 else A u) D D' ∧
        1 ≤ D' t })
    (remaining : ∀ {V W : Type} [Fintype V] [Fintype W] [DecidableEq V] [DecidableEq W]
      (G : SimpleGraph V) (H : SimpleGraph W),
      G.Connected → H.Connected → ¬ (G.IsTree ∧ H.IsTree) →
      sInf { n | ∀ D : V × W → ℕ, (∑ v, D v) = n → ∀ t, ∃ D',
        Relation.ReflTransGen (fun A B : V × W → ℕ =>
          ∃ v w, A v ≥ 2 ∧ (G □ H).Adj v w ∧
            B = fun u => if u = w then A u + 1 else if u = v then A u - 2 else A u) D D' ∧
        1 ≤ D' t } ≤
      sInf { n | ∀ D : V → ℕ, (∑ v, D v) = n → ∀ t, ∃ D',
        Relation.ReflTransGen (fun A B : V → ℕ =>
          ∃ v w, A v ≥ 2 ∧ G.Adj v w ∧
            B = fun u => if u = w then A u + 1 else if u = v then A u - 2 else A u) D D' ∧
        1 ≤ D' t } *
      sInf { n | ∀ D : W → ℕ, (∑ v, D v) = n → ∀ t, ∃ D',
        Relation.ReflTransGen (fun A B : W → ℕ =>
          ∃ v w, A v ≥ 2 ∧ H.Adj v w ∧
            B = fun u => if u = w then A u + 1 else if u = v then A u - 2 else A u) D D' ∧
        1 ≤ D' t }) :
    ∀ {V W : Type} [Fintype V] [Fintype W] [DecidableEq V] [DecidableEq W]
      (G : SimpleGraph V) (H : SimpleGraph W), G.Connected → H.Connected →
      sInf { n | ∀ D : V × W → ℕ, (∑ v, D v) = n → ∀ t, ∃ D',
        Relation.ReflTransGen (fun A B : V × W → ℕ =>
          ∃ v w, A v ≥ 2 ∧ (G □ H).Adj v w ∧
            B = fun u => if u = w then A u + 1 else if u = v then A u - 2 else A u) D D' ∧
        1 ≤ D' t } ≤
      sInf { n | ∀ D : V → ℕ, (∑ v, D v) = n → ∀ t, ∃ D',
        Relation.ReflTransGen (fun A B : V → ℕ =>
          ∃ v w, A v ≥ 2 ∧ G.Adj v w ∧
            B = fun u => if u = w then A u + 1 else if u = v then A u - 2 else A u) D D' ∧
        1 ≤ D' t } *
      sInf { n | ∀ D : W → ℕ, (∑ v, D v) = n → ∀ t, ∃ D',
        Relation.ReflTransGen (fun A B : W → ℕ =>
          ∃ v w, A v ≥ 2 ∧ H.Adj v w ∧
            B = fun u => if u = w then A u + 1 else if u = v then A u - 2 else A u) D D' ∧
        1 ≤ D' t } := by
  intro V W _ _ _ _ G H hG hH
  by_cases hGt : G.IsTree
  · by_cases hHt : H.IsTree
    · exact treeCase G H hG hH hGt hHt
    · exact remaining G H hG hH (by simp [hGt, hHt])
  · exact remaining G H hG hH (by simp [hGt])
