-- Prove2me | Definitions.hex_51.hex_01.Def_AirrW2GreedyTreeDist
-- name    : AirrW2GreedyTreeDist
-- status  : Definition
-- author  : @airr.science
-- created : 2026-12-18T18:25:32.514346+00:00
-- url     : https://prove2.me/theorems/5101aa40-fa1c-5bc6-84e1-d564fc3e96d1
-- title:
--   Distance Spectral Radius $\rho(G)$, Complete $\Delta$-ary Trees $C(n,\Delta)$, and Greedy Trees $G(\mathbf{d})$
-- statement:
--   Mathlib `SimpleGraph (Fin n)` definitions of the distance quadratic form $x^T D(G) x$, distance spectral radius $\rho(G) = \sup_{\|x\|_2=1} x^T D(G) x$, BFS-constructed complete trees $C(n,\Delta)$, valid tree degree sequences, and greedy trees $G(\mathbf{d})$.
--
--   **Formalization Note** Open-frontier formalization challenge for AIRR.SCIENCE record [`ARR-2026-619V9J7XY08HA9NP`](https://airr.science/papers/ARR-2026-619V9J7XY08HA9NP/) (Apache-2.0).
-- source:
--   Lluis Eriksson (2026), AIRR.SCIENCE record ARR-2026-619V9J7XY08HA9NP, https://airr.science/papers/ARR-2026-619V9J7XY08HA9NP/ (definitions)

/-
  AIRR.SCIENCE Open-Frontier Wave #2 (ARR-2026-619V9J7XY08HA9NP)
  Greedy Trees Minimize the Distance Spectral Radius (Stevanović–Ilić & Goubko Conjectures)
  Apache-2.0 — Lluis Eriksson (2026)
-/
import Mathlib.Data.Real.Basic
import Mathlib.Algebra.Order.Archimedean.Real.Basic
import Mathlib.Combinatorics.SimpleGraph.Basic
import Mathlib.Combinatorics.SimpleGraph.Acyclic
import Mathlib.Combinatorics.SimpleGraph.Metric
import Mathlib.Algebra.BigOperators.Group.Finset.Basic
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum

namespace AirrW2GreedyTreeDist

open SimpleGraph Finset

/-- Distance quadratic form `x^T D(G) x = ∑_{u, v} dist_G(u, v) * x(u) * x(v)`. -/
noncomputable def distQuad {n : ℕ} (G : SimpleGraph (Fin n)) (x : Fin n → ℝ) : ℝ :=
  ∑ u : Fin n, ∑ v : Fin n, (G.dist u v : ℝ) * x u * x v

/-- Distance spectral radius `ρ(G) = sup_{‖x‖_2 = 1} x^T D(G) x` (Rayleigh characterization for
    symmetric nonnegative distance matrices). -/
noncomputable def distRadius {n : ℕ} (G : SimpleGraph (Fin n)) : ℝ :=
  sSup { r : ℝ | ∃ x : Fin n → ℝ, (∑ u : Fin n, (x u) ^ 2 = 1) ∧ r = distQuad G x }

/-- Maximum vertex degree of `G` on `Fin n`. -/
noncomputable def maxDeg {n : ℕ} (G : SimpleGraph (Fin n)) [DecidableRel G.Adj] : ℕ :=
  Finset.univ.sup (fun v : Fin n => G.degree v)

/-- BFS parent function of the complete `Δ`-ary tree `C(n, Δ)` (`Δ >= 2`):
    root `0` has children `1 .. Δ`; every non-root `u >= 1` has up to `Δ - 1` children. -/
def completeTreeParent (Δ : ℕ) (i : ℕ) : ℕ :=
  if i ≤ Δ then 0 else (i - 2) / (Δ - 1)

/-- The complete tree `C(n, Δ)` on `Fin n` (`Δ >= 2`). -/
def completeTree (n Δ : ℕ) : SimpleGraph (Fin n) where
  Adj u v :=
    (0 < v.val ∧ completeTreeParent Δ v.val = u.val) ∨
    (0 < u.val ∧ completeTreeParent Δ u.val = v.val)
  symm := ⟨fun _ _ h => h.symm⟩
  loopless := ⟨fun u h => by
    rcases h with ⟨hpos, heq⟩ | ⟨hpos, heq⟩ <;> {
      unfold completeTreeParent at heq
      split_ifs at heq with hle
      · omega
      · have : (u.val - 2) / (Δ - 1) < u.val := by
          have h1 : u.val - 2 < u.val := by omega
          exact lt_of_le_of_lt (Nat.div_le_self _ _) h1
        omega
    }⟩

/-- Valid nonincreasing tree degree sequence on `Fin n` (`n >= 2`). -/
def IsTreeDegSeq {n : ℕ} (d : Fin n → ℕ) : Prop :=
  (∀ i : Fin n, 1 ≤ d i) ∧
  (∀ i j : Fin n, i ≤ j → d j ≤ d i) ∧
  (∑ i : Fin n, d i = 2 * n - 2)

/-- Predicate that a tree `T` realizes the sorted degree sequence `d` (up to vertex relabeling). -/
def RealizesDegSeq {n : ℕ} (T : SimpleGraph (Fin n)) [DecidableRel T.Adj] (d : Fin n → ℕ) : Prop :=
  ∃ σ : Equiv.Perm (Fin n), ∀ i : Fin n, T.degree (σ i) = d i

/-- Cumulative BFS child capacity of vertices `0, ..., u` in the greedy tree `G(d)`:
    vertex `0` gets `d 0` children, and each `j >= 1` gets `d j - 1` children. -/
def greedyCumCap {n : ℕ} (d : Fin n → ℕ) (u : ℕ) : ℕ :=
  ∑ j : Fin n, if j.val ≤ u then (if j.val = 0 then d j else d j - 1) else 0

/-- Greedy tree `G(d)` associated with a nonincreasing tree degree sequence `d`:
    vertex `i >= 1` attaches to the earliest vertex `u < i` with `i <= greedyCumCap d u`. -/
def greedyTree {n : ℕ} (d : Fin n → ℕ) : SimpleGraph (Fin n) where
  Adj u v :=
    (u.val < v.val ∧ v.val ≤ greedyCumCap d u.val ∧
      ∀ w : Fin n, w.val < u.val → greedyCumCap d w.val < v.val) ∨
    (v.val < u.val ∧ u.val ≤ greedyCumCap d v.val ∧
      ∀ w : Fin n, w.val < v.val → greedyCumCap d w.val < u.val)
  symm := ⟨fun _ _ h => h.symm⟩
  loopless := ⟨fun u h => by
    rcases h with ⟨hlt, _, _⟩ | ⟨hlt, _, _⟩ <;> omega⟩

end AirrW2GreedyTreeDist


