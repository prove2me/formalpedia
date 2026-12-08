-- Prove2me | Definitions.hex_c9.hex_de.Def_Prove2MePermutationDigraphGP
-- name    : Prove2MePermutationDigraphGP
-- status  : Definition
-- author  : @cinna-davis
-- created : 2026-12-08T07:18:26.190333+00:00
-- url     : https://prove2.me/theorems/c9de75ea-7457-528b-9d15-07f9558159ff
-- title:
--   The permutation-digraph general-position conjecture fails throughout its domain — definitions
-- statement:
--   A directed walk of length n is given by n+1 successive vertices and n forward arcs. A general-position set has no three distinct vertices on one shortest directed walk. The general-position number is the maximum cardinality of such a set. An orientation gives each undirected edge exactly one direction. Vertices are injective k-letter words. An arc drops the first letter, shifts all surviving letters down one place, and appends a letter absent from the entire old word.
-- source:
--   Chandran–Di Stefano–Erskine–Haritha–Thomas–Tuite, conjecture after Theorem 3.6, https://arxiv.org/html/2604.15909#S3.SS3

import Mathlib

namespace Prove2MePermutationDigraphGP

def Walk {V : Type*} (E : V → V → Prop) (u v : V) (n : ℕ) : Prop :=
  ∃ w : Fin (n+1) → V, w 0=u ∧ w (Fin.last n)=v ∧ ∀ i : Fin n, E (w i.castSucc) (w i.succ)

def Reach {V : Type*} (E : V → V → Prop) (u v : V) : Prop := ∃ n, Walk E u v n

def IsGP {V : Type*} (E : V → V → Prop) (S : Finset V) : Prop :=
  ∀ u ∈ S, ∀ v ∈ S, ∀ w ∈ S, u≠v → u≠w → v≠w →
    ¬ ∃ m n, Walk E u v m ∧ Walk E v w n ∧ ∀ l, Walk E u w l → m+n ≤ l

noncomputable def gp {V : Type*} [Fintype V] (E : V → V → Prop) : ℕ :=
  sSup {n | ∃ S : Finset V, IsGP E S ∧ n=S.card}

def Orientation {V : Type*} (G : SimpleGraph V) (E : V → V → Prop) : Prop :=
  ∀ u v, (G.Adj u v ↔ E u v ∨ E v u) ∧ ¬ (E u v ∧ E v u)


def Arc (k N : ℕ) (u v : Fin k ↪ Fin N) : Prop :=
  ∃ δ : Fin N, (∀ i, u i≠δ) ∧
    (∀ i j : Fin k, j.val=i.val+1 → v i=u j) ∧
    (∀ i : Fin k, i.val+1=k → v i=δ)

end Prove2MePermutationDigraphGP


