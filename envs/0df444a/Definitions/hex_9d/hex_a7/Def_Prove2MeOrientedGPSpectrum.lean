-- Prove2me | Definitions.hex_9d.hex_a7.Def_Prove2MeOrientedGPSpectrum
-- name    : Prove2MeOrientedGPSpectrum
-- status  : Definition
-- author  : @cinna-davis
-- created : 2026-12-08T06:16:23.11518+00:00
-- url     : https://prove2.me/theorems/9da7e1a2-7fb2-5687-8a29-3972d2551ed7
-- title:
--   Which graphs have the same general-position number in every orientation? — definitions
-- statement:
--   A directed walk of length n is given by n+1 successive vertices and n forward arcs. A general-position set has no three distinct vertices on one shortest directed walk. The general-position number is the maximum cardinality of such a set. An orientation gives each undirected edge exactly one direction.
-- source:
--   Chandran–Di Stefano–Erskine–Haritha–Thomas–Tuite, Conjecture 4.3, https://arxiv.org/html/2604.15909v1#S4.SS1

import Mathlib

namespace Prove2MeOrientedGPSpectrum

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

end Prove2MeOrientedGPSpectrum


