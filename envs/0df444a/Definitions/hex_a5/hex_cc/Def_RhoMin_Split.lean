-- Prove2me | Definitions.hex_a5.hex_cc.Def_RhoMin_Split
-- name    : RhoMin_Split
-- status  : Definition
-- author  : @Alejandro Lizardi
-- created : 2026-11-28T10:12:32.0113+00:00
-- url     : https://prove2.me/theorems/a5cc5d5e-b57e-5fff-b88b-eb4848cd34aa
-- title:
--   The split graph $G^t_\sigma$
-- statement:
--   Let $\sigma$ be a permutation of $[n]$ and $t \in [n]$. The **split graph** $G = G^t_\sigma$ is defined as follows.
--
--   1. **Vertices.** A P-copy $v_P$ for every $v \in [n] \setminus \{0, t\}$, a V-copy $v_V$ for every $v \in [n] \setminus \{t\}$, and the vertex $t$ itself, with the convention $t_P = t_V = t$.
--   2. **P-line edges.** $u_P w_P$ for every P-edge $\{u, w\}$ of $H_\sigma$ with $0 \notin \{u, w\}$.
--   3. **V-line edges.** $u_V w_V$ for every V-edge $\{u, w\}$ of $H_\sigma$.
--   4. **Rungs.** $v_P v_V$ for every $v \in [n] \setminus \{0, t\}$.
--
--   A perfect matching of $G$ encodes a properly coloured path from $0$ to $t$ that leaves $0$ by a V-edge; the split graph is the auxiliary object in the proof of the Reach Lemma.
--
--   **Formalization Note** A vertex is a pair $(v, b)$ of a position and a Boolean, `false` for the P-copy and `true` for the V-copy, subject to: $b$ is `true`, or $v \ne 0$ and $v \ne t$. The single vertex $t$ of the paper is the pair $(t, \text{true})$. The graph is a `SimpleGraph` on this subtype; the file also contains the symmetry and irreflexivity facts about P- and V-adjacency that its definition needs.
-- source:
--   "The longest properly coloured path in the union of two Hamiltonian paths has logarithmic order", draft paper, 2026 (unpublished; no public link yet), p. 3, Definition 2.1 (Split graph)

import Definitions.hex_a7.hex_e6.Def_RhoMin_Defs
import Mathlib.Combinatorics.SimpleGraph.Matching
import Mathlib.Data.Fintype.Perm
import Mathlib.Data.Fintype.Card
import Mathlib.Data.List.Nodup
import Mathlib.Data.Nat.Find
import Mathlib.Data.List.FinRange
import Mathlib.Data.Finset.Lattice.Fold

namespace RhoMin

variable {n : ℕ}

/-- `(v, b)` is a vertex of G^t: every V-copy; P-copies of `v ∉ {0, t}`. -/
def Ok (t : Fin n) (p : Fin n × Bool) : Prop := p.2 = true ∨ (p.1.val ≠ 0 ∧ p.1 ≠ t)

instance (t : Fin n) : DecidablePred (Ok t) := fun p => by unfold Ok; infer_instance

/-- The vertex type of G^t. -/
abbrev SV (t : Fin n) := {p : Fin n × Bool // Ok t p}

/-- Adjacency of G^t on copies: rung, V-line edge, P-line edge. -/
def GAdj (σ : Equiv.Perm (Fin n)) (t : Fin n) (x y : Fin n × Bool) : Prop :=
  (x.1 = y.1 ∧ x.2 ≠ y.2) ∨
  (x.2 = true ∧ y.2 = true ∧ VAdj σ x.1 y.1) ∨
  (PAdj x.1 y.1 ∧ (x.2 = false ∨ x.1 = t) ∧ (y.2 = false ∨ y.1 = t))

theorem PAdj.symm {u v : Fin n} (h : PAdj u v) : PAdj v u := by unfold PAdj at *; omega
theorem VAdj.symm {σ : Equiv.Perm (Fin n)} {u v : Fin n} (h : VAdj σ u v) : VAdj σ v u := by
  unfold VAdj at *; omega
theorem PAdj.ne {u v : Fin n} (h : PAdj u v) : u ≠ v := by
  rintro rfl; unfold PAdj at h; omega
theorem VAdj.ne {σ : Equiv.Perm (Fin n)} {u v : Fin n} (h : VAdj σ u v) : u ≠ v := by
  rintro rfl; unfold VAdj at h; omega

/-- The split graph G^t. -/
def Gt (σ : Equiv.Perm (Fin n)) (t : Fin n) : SimpleGraph (SV t) where
  Adj x y := GAdj σ t x.1 y.1
  symm := ⟨fun x y h => by
    rcases h with ⟨h1, h2⟩ | ⟨h1, h2, h3⟩ | ⟨h1, h2, h3⟩
    · exact Or.inl ⟨h1.symm, Ne.symm h2⟩
    · exact Or.inr (Or.inl ⟨h2, h1, h3.symm⟩)
    · exact Or.inr (Or.inr ⟨h1.symm, h3, h2⟩)⟩
  loopless := ⟨fun x h => by
    rcases h with ⟨_, h2⟩ | ⟨_, _, h3⟩ | ⟨h1, _, _⟩
    · exact h2 rfl
    · exact h3.ne rfl
    · exact h1.ne rfl⟩
end RhoMin


