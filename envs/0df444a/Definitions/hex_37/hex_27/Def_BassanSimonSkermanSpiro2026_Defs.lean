-- Prove2me | Definitions.hex_37.hex_27.Def_BassanSimonSkermanSpiro2026_Defs
-- name    : BassanSimonSkermanSpiro2026_Defs
-- status  : Definition
-- author  : @Meshaal Alenezi
-- created : 2026-12-10T02:34:58.489617+00:00
-- url     : https://prove2.me/theorems/3727ebd6-4f83-59a1-92b8-353c0b06fecf
-- title:
--   Graph conductance: volume, edge counts, conductance and modified conductance, heavy-light partition, stars, balanced partitions, K_{3,n} and the hairy graph G_{l,n}, edit distance
-- statement:
--   vol(S) = sum of degrees in S; e(S,T) = number of adjacent pairs in S x T; e(S) and e(G); no isolated vertices; h_G(S) = e(S, complement) / min(vol S, vol complement) and h_G its minimum over nonempty proper S (0 by convention when there is no such S, a case the paper never uses); modified conductance e(S, complement) e(G) / (vol S vol complement) minimised over 0 < vol S < vol G; the eta-heavy set {deg > eta e(G)} and its complement; stars; r-balanced k-partitions (any r parts have volume at most e(G)); the sets of rationals realised as conductance or modified conductance of a graph without isolated vertices; K_{3,n-3} on Fin n; G_{l,n} = K_{3,n} with l leaves on each of the three high-degree vertices; edit distance at most k up to isomorphism.
-- source:
--   M. Bassan, D. G. Simon, F. Skerman and S. Spiro, What are the Possible Values of the Conductance of a Graph?, arXiv:2612.13221v1 (2026), Section 1 (definitions and Theorem 1.4 set A), Section 2 (G_{l,n}), Section 3 (eta-partition), Appendix B (balanced partitions)

import Mathlib

/-!
# Definitions for Bassan, Simon, Skerman and Spiro (2026), the possible values of conductance

M. Bassan, D. G. Simon, F. Skerman and S. Spiro, "What are the Possible Values of the
Conductance of a Graph?", arXiv:2612.13221v1 (2026).

Graphs are finite simple graphs `G : SimpleGraph V` on a `Fintype V`. For `S ⊆ V`:
`vol G S = ∑_{v ∈ S} deg v`, `edgesBetween G S T` counts pairs `(u, v) ∈ S × T` with `u ~ v`
(for disjoint `S, T` this is the number of edges between them, the paper's `e(S, T)`), and
`edgesIn G S` is the number of edges with both ends in `S` (the paper's `e(S)`).
The conductance of a nonempty proper `S` is `h_G(S) = e(S, S̄) / min(vol S, vol S̄)` and
`h_G` is its minimum over all nonempty proper `S`. When `V` has fewer than two vertices there is
no such `S`, and `conductance` is then `0` by convention (the paper never uses this case).
-/

namespace BassanSimonSkermanSpiro2026

open Finset

section Graph

variable {V : Type*} [Fintype V] [DecidableEq V] (G : SimpleGraph V) [DecidableRel G.Adj]

/-- The volume `vol(S) = ∑_{v ∈ S} deg(v)`. -/
def vol (S : Finset V) : ℕ := ∑ v ∈ S, G.degree v

/-- `e(S, T)`: the number of pairs `(u, v) ∈ S × T` with `u` adjacent to `v`. -/
def edgesBetween (S T : Finset V) : ℕ := ((S ×ˢ T).filter (fun p => G.Adj p.1 p.2)).card

/-- `e(S)`: the number of edges with both endpoints in `S`. -/
def edgesIn (S : Finset V) : ℕ := (G.edgeFinset.filter (fun e => ∀ v ∈ e, v ∈ S)).card

/-- `e(G)`: the number of edges. -/
def numEdges : ℕ := G.edgeFinset.card

/-- `G` has no isolated vertices. -/
def NoIsolated : Prop := ∀ v : V, 0 < G.degree v

/-- The nonempty proper vertex subsets `∅ ≠ S ≠ V`. -/
def properSets (V : Type*) [Fintype V] [DecidableEq V] : Finset (Finset V) :=
  univ.filter (fun S => S.Nonempty ∧ S ≠ univ)

/-- `h_G(S) = e(S, S̄) / min(vol S, vol S̄)`. -/
def condSet (S : Finset V) : ℚ :=
  (edgesBetween G S Sᶜ : ℚ) / (min (vol G S) (vol G Sᶜ) : ℚ)

/-- The conductance (Cheeger constant) `h_G = min_{∅ ≠ S ≠ V} h_G(S)`. -/
def conductance : ℚ :=
  if h : (properSets V).Nonempty then (properSets V).inf' h (condSet G) else 0

/-- `ĥ_G(S) = e(S, S̄) e(G) / (vol S · vol S̄)`. -/
def modCondSet (S : Finset V) : ℚ :=
  ((edgesBetween G S Sᶜ : ℚ) * numEdges G) / ((vol G S : ℚ) * vol G Sᶜ)

/-- The sets `S` with `0 < vol S < vol G`. -/
def modSets : Finset (Finset V) := univ.filter (fun S => 0 < vol G S ∧ vol G S < vol G univ)

/-- The modified conductance `ĥ_G = min_{0 < vol S < vol G} ĥ_G(S)`. -/
def modConductance : ℚ :=
  if h : (modSets G).Nonempty then (modSets G).inf' h (modCondSet G) else 0

/-- The heavy set of the `η`-partition: vertices of degree greater than `η e(G)`. -/
noncomputable def heavySet (η : ℝ) : Finset V := univ.filter (fun v => η * (numEdges G : ℝ) < (G.degree v : ℝ))

/-- The light set `L = V \ H` of the `η`-partition. -/
noncomputable def lightSet (η : ℝ) : Finset V := (heavySet G η)ᶜ

/-- `G` is a star `K_{1,t}`: some centre `c` is adjacent to every other vertex and no other
edges exist. -/
def IsStar : Prop := ∃ c : V, ∀ u v : V, G.Adj u v ↔ (u ≠ v ∧ (u = c ∨ v = c))

/-- An `r`-balanced `k`-partition `f : V → Fin k`: every `r` parts together have volume at most
`vol(G) / 2 = e(G)`. -/
def IsBalancedPartition (r k : ℕ) (f : V → Fin k) : Prop :=
  ∀ R : Finset (Fin k), R.card = r → vol G (univ.filter (fun v => f v ∈ R)) ≤ numEdges G

end Graph

/-- Adjacency of `SimpleGraph.fromRel r` is decidable when `r` is. -/
instance fromRelDecidable {V : Type*} [DecidableEq V] (r : V → V → Prop) [DecidableRel r] :
    DecidableRel (SimpleGraph.fromRel r).Adj := fun a b => by
  rw [SimpleGraph.fromRel_adj]; infer_instance

/-- `q` is the conductance of some finite graph without isolated vertices (with at least two
vertices, so the empty-graph convention `conductance = 0` is never used as a witness). -/
def IsConductanceValue (q : ℚ) : Prop :=
  ∃ (n : ℕ) (G : SimpleGraph (Fin n)) (_ : DecidableRel G.Adj),
    2 ≤ n ∧ NoIsolated G ∧ conductance G = q

/-- `q` is the modified conductance of some finite graph without isolated vertices (with at
least two vertices). -/
def IsModConductanceValue (q : ℚ) : Prop :=
  ∃ (n : ℕ) (G : SimpleGraph (Fin n)) (_ : DecidableRel G.Adj),
    2 ≤ n ∧ NoIsolated G ∧ modConductance G = q

/-- `K_{3,n-3}` on the vertex set `Fin n`: the part `{0, 1, 2}` against the rest. -/
def K3Rest (n : ℕ) : SimpleGraph (Fin n) :=
  SimpleGraph.fromRel (fun i j => i.val < 3 ∧ 3 ≤ j.val)

/-- `G_{ℓ,n}` (proof of Lemma 2.4): `K_{3,n}` on `{0,1,2}` and `{3, …, n+2}`, with `ℓ` leaves
`n + 3 + ℓ i, …, n + 3 + ℓ i + ℓ - 1` attached to vertex `i < 3`. -/
def hairyBipartite (ℓ n : ℕ) : SimpleGraph (Fin (n + 3 + 3 * ℓ)) :=
  SimpleGraph.fromRel (fun i j => (i.val < 3 ∧ 3 ≤ j.val ∧ j.val < n + 3) ∨
    (n + 3 ≤ j.val ∧ i.val < 3 ∧ (j.val - (n + 3)) / ℓ = i.val))

instance K3RestDecidable (n : ℕ) : DecidableRel (K3Rest n).Adj := by
  unfold K3Rest; infer_instance

instance hairyBipartiteDecidable (ℓ n : ℕ) : DecidableRel (hairyBipartite ℓ n).Adj := by
  unfold hairyBipartite; infer_instance

/-- Two graphs on `Fin n` are within edit distance `k`: adding and deleting at most `k` edges of
`G` gives a graph isomorphic to `H`. -/
def WithinEditDistance {n : ℕ} (G H : SimpleGraph (Fin n)) (k : ℝ) : Prop :=
  ∃ H' : SimpleGraph (Fin n), Nonempty (H' ≃g H) ∧ ((symmDiff G.edgeSet H'.edgeSet).ncard : ℝ) ≤ k

end BassanSimonSkermanSpiro2026


