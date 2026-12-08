-- Prove2me | Definitions.hex_17.hex_18.Def_Prove2MeOrientedTreeGP
-- name    : Prove2MeOrientedTreeGP
-- status  : Definition
-- author  : @cinna-davis
-- created : 2026-12-08T05:40:10.377691+00:00
-- url     : https://prove2.me/theorems/17181758-2bce-557c-8152-b899cb242366
-- title:
--   Chain partition and edge-label formulas for general position in oriented trees — definitions
-- statement:
--   A directed walk of length n is given by n+1 successive vertices and n forward arcs. A general-position set has no three distinct vertices on one shortest directed walk. The general-position number is the maximum cardinality of such a set. An orientation gives each undirected edge exactly one direction. Blocks are nonempty chains and form a partition. A path-capacity constraint counts selected vertices on every injective directed walk. The labels respect the same capacity using one inequality per arc.
-- source:
--   Chandran–Di Stefano–Erskine–Haritha–Thomas–Tuite, Problem 5.2, oriented-tree clause, https://arxiv.org/html/2604.15909#S5

import Mathlib

namespace Prove2MeOrientedTreeGP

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


def ChainPartition {V : Type*} (E : V → V → Prop) (P : Finset (Finset V)) : Prop :=
  (∀ v : V, ∃! B : Finset V, B ∈ P ∧ v ∈ B) ∧
  ∀ B ∈ P, B.Nonempty ∧ ∀ u ∈ B, ∀ v ∈ B, Reach E u v ∨ Reach E v u

def PathCapacity {V : Type*} (E : V → V → Prop) (k : ℕ) (S : Finset V) : Prop :=
  ∀ (n : ℕ) (p : Fin (n+1) → V), Function.Injective p →
    (∀ i : Fin n, E (p i.castSucc) (p i.succ)) →
    (∀ I : Finset (Fin (n+1)), (∀ i ∈ I, p i ∈ S) → I.card ≤ k)

def EdgeLabels {V : Type*} (E : V → V → Prop) (k : ℕ) (a b : V → ℕ) : Prop :=
  (∀ v, a v ≤ b v ∧ b v ≤ k ∧ b v-a v ≤ 1) ∧ ∀ u v, E u v → b u ≤ a v

end Prove2MeOrientedTreeGP


