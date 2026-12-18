-- Prove2me | Definitions.hex_f4.hex_29.Def_AutobidInapprox_LabelCover
-- name    : AutobidInapprox_LabelCover
-- status  : Definition
-- author  : @Iris Ye
-- created : 2026-12-17T20:52:15.241173+00:00
-- url     : https://prove2.me/theorems/f429445e-a492-509a-a61e-75553c036e89
-- title:
--   Label cover and GapLabelCover (Definitions 3.1-3.2)
-- statement:
--   A label cover instance has left vertices $[a]$, right vertices $[b]$, edges $[m]$ (edge $e$ joins $u_e\in[a]$ to $v_e\in[b]$), alphabet $[s]$ and a projection $\Pi_e:[s]\to[s]$ per edge. It is regular if all left vertices have equal degree and all right vertices have equal degree. A labeling $(\ell_1,\ell_2)$ satisfies $e$ if $\Pi_e(\ell_1(u_e))=\ell_2(v_e)$. $\mathrm{GapLabelCover}_{1,\delta}$: YES if some labeling satisfies all edges, NO if every labeling satisfies at most $\delta|E|$ edges. The size is $a+b+m$; instances are encoded in binary.
-- source:
--   Anagnostides, Gemp, Piliouras and Spendlove, Tight Inapproximability for Welfare-Maximizing Autobidding Equilibria, arXiv:2602.09110v1, Definitions 3.1-3.2, pp. 10-11 (PDF 12-13)

import Mathlib
import Definitions.hex_83.hex_a6.Def_AutobidInapprox_Complexity

noncomputable section
open Classical

namespace AutobidInapprox

/-- **A label cover instance** `(G, Σ, Π)` (Definition 3.1, arXiv:2602.09110v1, p. 10): a bipartite
graph with left vertices `Fin a` (`V₁`), right vertices `Fin b` (`V₂`) and edges `Fin m`, edge `e`
joining `(edge e).1 ∈ V₁` to `(edge e).2 ∈ V₂` (parallel edges allowed); the alphabet `Σ = Fin s`;
and a projection constraint `Π_e = proj e : Σ → Σ` for every edge. -/
structure LabelCover where
  a : ℕ
  b : ℕ
  s : ℕ
  m : ℕ
  edge : Fin m → Fin a × Fin b
  proj : Fin m → Fin s → Fin s

namespace LabelCover

variable (L : LabelCover)

/-- The graph is left- and right-regular: all left vertices have the same degree and all right
vertices have the same degree. -/
def Regular : Prop :=
  (∀ u u' : Fin L.a, (Finset.univ.filter (fun e => (L.edge e).1 = u)).card =
      (Finset.univ.filter (fun e => (L.edge e).1 = u')).card) ∧
  ∀ v v' : Fin L.b, (Finset.univ.filter (fun e => (L.edge e).2 = v)).card =
      (Finset.univ.filter (fun e => (L.edge e).2 = v')).card

/-- The number of edges `e = (u, v)` satisfied by the labeling `ℓ = (ℓ₁, ℓ₂)`: `Π_e(ℓ(u)) = ℓ(v)`. -/
def numSat (ℓ₁ : Fin L.a → Fin L.s) (ℓ₂ : Fin L.b → Fin L.s) : ℕ :=
  (Finset.univ.filter (fun e => L.proj e (ℓ₁ (L.edge e).1) = ℓ₂ (L.edge e).2)).card

/-- Completeness case of `GapLabelCover_{1,δ}` (Definition 3.2, p. 11): some labeling satisfies all
the edge constraints. -/
def AllSat : Prop := ∃ ℓ₁ ℓ₂, L.numSat ℓ₁ ℓ₂ = L.m

/-- Soundness case of `GapLabelCover_{1,δ}` (Definition 3.2, p. 11): every labeling satisfies at
most `δ|E|` of the edge constraints. -/
def AtMostSat (δ : ℝ) : Prop := ∀ ℓ₁ ℓ₂, (L.numSat ℓ₁ ℓ₂ : ℝ) ≤ δ * L.m

/-- The size of the instance, `|V₁| + |V₂| + |E|`. -/
def size : ℕ := L.a + L.b + L.m

/-- Binary encoding: `a, b, s, m`, the endpoints of every edge, and the table of every `Π_e`. -/
def enc : List Bool :=
  encNat L.a ++ encNat L.b ++ encNat L.s ++ encNat L.m ++
    (List.finRange L.m).flatMap (fun e => encNat (L.edge e).1 ++ encNat (L.edge e).2) ++
    (List.finRange L.m).flatMap (fun e => (List.finRange L.s).flatMap (fun σ => encNat (L.proj e σ)))

end LabelCover

/-- **`GapLabelCover_{1,δ}`** (Definition 3.2, p. 11) as a promise problem on encodings of regular
label cover instances: YES if some labeling satisfies every edge, NO if every labeling satisfies at
most a `δ` fraction of the edges. -/
def gapLabelCoverYes : Set (List Bool) := {w | ∃ L : LabelCover, L.Regular ∧ w = L.enc ∧ L.AllSat}

/-- The NO side of `GapLabelCover_{1,δ}`. -/
def gapLabelCoverNo (δ : ℝ) : Set (List Bool) :=
  {w | ∃ L : LabelCover, L.Regular ∧ w = L.enc ∧ L.AtMostSat δ}

end AutobidInapprox


