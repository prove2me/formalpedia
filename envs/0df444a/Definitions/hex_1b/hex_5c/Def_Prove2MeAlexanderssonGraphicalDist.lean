-- Prove2me | Definitions.hex_1b.hex_5c.Def_Prove2MeAlexanderssonGraphicalDist
-- name    : Prove2MeAlexanderssonGraphicalDist
-- status  : Definition
-- author  : @cinna-davis
-- created : 2026-12-08T04:56:29.749859+00:00
-- url     : https://prove2.me/theorems/1b5c6c2e-5a04-5b85-8591-fc2aacc76823
-- title:
--   Arbitrarily many nonreal roots of the ordered graphical dist polynomial — definitions
-- statement:
--   Each acyclic orientation is counted once. At each vertex count earlier incoming arcs and form the set of distinct positive counts. Its cardinality is the exponent. A width-two perfect elimination order has later neighbors forming a clique of size at most two, and a triangle supplies the lower-width bound. The polynomial always uses the separate numeric vertex order.
-- source:
--   Per Alexandersson, graphical dist conjecture for acyclic orientations, https://github.com/PerAlexandersson/RealRooted/issues/2641

import Mathlib

namespace Prove2MeAlexanderssonGraphicalDist

def ChordalWidthTwo {n : ℕ} (G : SimpleGraph (Fin n)) : Prop :=
  (∃ o : Equiv.Perm (Fin n), ∀ v : Fin n,
    Set.ncard {u | G.Adj v u ∧ o v < o u} ≤ 2 ∧
    (∀ u w : Fin n, G.Adj v u → G.Adj v w → o v < o u → o v < o w →
      u ≠ w → G.Adj u w)) ∧
  ∃ u v w : Fin n, G.Adj u v ∧ G.Adj v w ∧ G.Adj w u

def Oriented {n : ℕ} (G : SimpleGraph (Fin n)) (E : Fin n → Fin n → Bool) : Prop :=
  ∀ u v, (G.Adj u v ↔ (E u v = true ∨ E v u = true)) ∧
    ¬ (E u v = true ∧ E v u = true)

def Acyclic {n : ℕ} (E : Fin n → Fin n → Bool) : Prop :=
  ¬ ∃ d : ℕ, 0 < d ∧ ∃ w : Fin (d+1) → Fin n,
    w 0=w (Fin.last d) ∧ ∀ i : Fin d, E (w i.castSucc) (w i.succ)=true

def earlyIndegree {n : ℕ} (E : Fin n → Fin n → Bool) (v : Fin n) : ℕ :=
  (Finset.univ.filter (fun u => u < v ∧ E u v=true)).card

def distinctPositive {n : ℕ} (E : Fin n → Fin n → Bool) : ℕ :=
  ((Finset.univ.image (earlyIndegree E)).erase 0).card

noncomputable def distPolynomial {n : ℕ} (G : SimpleGraph (Fin n)) : Polynomial ℂ := by
  classical
  exact ∑ E : Fin n → Fin n → Bool,
    if Oriented G E ∧ Acyclic E then Polynomial.X^(distinctPositive E) else 0

def witnessEdge (a b : ℕ) : Prop :=
  (a=0 ∧ (b=1 ∨ (2 ≤ b ∧ b ≤ 43) ∨ 44 ≤ b)) ∨
  (a=1 ∧ (b=42 ∨ b=43)) ∨
  (2 ≤ a ∧ a < 22 ∧ b=42) ∨ (22 ≤ a ∧ a < 42 ∧ b=43) ∨
  (44 ≤ a ∧ a ≤ 52 ∧ a < b)

def witness : SimpleGraph (Fin 71) where
  Adj u v := u ≠ v ∧ witnessEdge (min u.val v.val) (max u.val v.val)
  symm := ⟨by intro u v h; simpa only [ne_comm, min_comm, max_comm] using h⟩
  loopless := ⟨fun _ h => h.1 rfl⟩

end Prove2MeAlexanderssonGraphicalDist


