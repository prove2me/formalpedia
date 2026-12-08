-- Prove2me | Definitions.hex_d1.hex_c7.Def_DisjointSubsys_Diagrams
-- name    : DisjointSubsys_Diagrams
-- status  : Definition
-- author  : @Iris Ye
-- created : 2026-12-08T05:04:21.486922+00:00
-- url     : https://prove2.me/theorems/d1c7b4ae-e919-5110-bbff-f621d4af47e0
-- title:
--   Annulus chord diagrams, the weights $\vartheta_i$ and $\theta_i$, and $\alpha(t)$
-- statement:
--   Place the $2m$ interval endpoints $e_0,\dots,e_{2m-1}$ in cyclic order on the outer circle of an annulus; the boundary arc $k$ from $e_k$ to $e_{k+1}$ (indices mod $2m$) is the $k$-th interval of the subsystem pattern ($A$-intervals for even $k$, $B$-intervals for odd $k$) and contains $\ell_k$ qudits.
--
--   1. An **annulus diagram with $i$ cuts** consists of $m-i/2$ non-crossing chords joining pairs of distinct endpoints (a non-crossing partial matching), and a face of the disc cut by the chords, the one containing the puncture (the inner circle). The $i$ unmatched endpoints carry cuts to the inner circle; cuts cannot cross chords, so each unmatched endpoint lies on the puncture face.
--   2. The **homologous boundary interval** of a chord is the union of the arcs on the side of the chord away from the puncture face. A chord weighs $q^{-(\text{number of qudits in its homologous interval})}$, a cut weighs $1$, and a diagram weighs the product.
--   3. $\vartheta_i$ is the sum of the weights of all annulus diagrams with $i$ cuts. For $m$ equal $A$-intervals of $n_a$ qudits and $m$ equal $B$-intervals of $n_b$ qudits, $\theta_i$ is the sum of the weights of those $i$-cut diagrams each of whose chords is homologous to exactly one $A$-interval.
--   4. $\alpha(t):=\big(2q/(q^2+1)\big)^{t-1}$ for $t\ge1$.
--
--   For $m=2$ this gives the six terms of $\vartheta_0$, the four terms of $\vartheta_2$ and $\vartheta_4=1$ of Eq. (3.8).
--
--   **Formalization Note** A chord is a pair $(a,b)$ with $a<b$; arcs $a,\dots,b-1$ lie on its inner side. A face is recorded by the set of boundary arcs it touches: two arcs touch the same face iff no chord has exactly one of them on its inner side, so a face is a nonempty class of arcs under this relation. An unmatched endpoint $e_k$ lies on the face iff arc $k$ belongs to it. Diagrams are counted as pairs (chord set, face); no cardinality is built into the definition.
-- source:
--   Fan, Hunter-Jones, Karch, Kum, Mittal, Quantum Complexity Dynamics for Disjoint Subsystems, arXiv:2609.00126v1, pp. 24-26 (the generic upper bound, Eq. (3.10), Lemma 2, Eq. (3.13), Proposition 1, Lemma 3)

import Mathlib

/-!
# Annulus chord diagrams, their weights `ϑ_i`, `θ_i`, and `α(t)`

Fan, Hunter-Jones, Karch, Kum, Mittal, arXiv:2609.00126v1, pp. 24–26 ("The generic upper
bound", Lemma 2, Proposition 1, Lemma 3).

The outer circle of the annulus carries the `2m` interval endpoints `e_0, …, e_{2m−1}` in cyclic
order. The boundary arc `k` runs from `e_k` to `e_{k+1}` (indices mod `2m`) and is the `k`-th
interval of the subsystem pattern: arcs of even index are the `A`-intervals, arcs of odd index the
`B`-intervals; arc `k` contains `ℓ k` qudits.

A diagram with `i` cuts is
* a non-crossing partial matching of the `2m` endpoints with `m − i/2` chords; a chord is a pair
  `(a, b)` with `a < b`; the arcs `a, a+1, …, b−1` lie on its inner side;
* a face of the disc cut by the chords that contains the puncture (the inner circle). A face is
  recorded by the set of boundary arcs it touches; two arcs touch the same face iff no chord
  separates them, so a face is a nonempty class of arcs under "not separated by any chord";
* the `i` unmatched endpoints carry cuts to the inner circle; cuts cannot cross chords, so every
  unmatched endpoint `e_k` lies on the puncture face, i.e. arc `k` belongs to it.

The homologous boundary interval of a chord is the union of the arcs on the side of the chord away
from the puncture face; the chord weighs `q^{−(number of qudits in it)}`, a cut weighs `1`, and a
diagram weighs the product. `ϑ_i` is the sum of the weights of all diagrams with `i` cuts.
-/

noncomputable section

namespace DisjointSubsys

/-- A chord-and-face datum on `2m` outer points: a finite set of chords `(a, b)` and a set of
boundary arcs (the puncture face). -/
abbrev DiagramData (m : ℕ) := Finset (Fin (2 * m) × Fin (2 * m)) × Finset (Fin (2 * m))

/-- Arc `k` lies on the inner side of the chord `c = (a, b)`: `a ≤ k < b`. -/
def chordInside {m : ℕ} (c : Fin (2 * m) × Fin (2 * m)) (k : Fin (2 * m)) : Prop :=
  c.1 ≤ k ∧ k < c.2

/-- `d` is an annulus diagram with `i` cuts: its chords form a non-crossing matching of
`2m − i` of the endpoints, its face is a nonempty class of arcs not separated by any chord, and
every unmatched endpoint lies on that face. -/
structure IsAnnulusDiagram (m i : ℕ) (d : DiagramData m) : Prop where
  chord_lt : ∀ c ∈ d.1, c.1 < c.2
  chord_disjoint : ∀ c ∈ d.1, ∀ c' ∈ d.1, c ≠ c' →
    c.1 ≠ c'.1 ∧ c.1 ≠ c'.2 ∧ c.2 ≠ c'.1 ∧ c.2 ≠ c'.2
  noncrossing : ∀ c ∈ d.1, ∀ c' ∈ d.1, ¬ (c.1 < c'.1 ∧ c'.1 < c.2 ∧ c.2 < c'.2)
  card_chords : 2 * d.1.card + i = 2 * m
  face_nonempty : d.2.Nonempty
  face_class : ∀ j ∈ d.2, ∀ k : Fin (2 * m),
    k ∈ d.2 ↔ ∀ c ∈ d.1, (chordInside c j ↔ chordInside c k)
  cut_on_face : ∀ k : Fin (2 * m), (∀ c ∈ d.1, c.1 ≠ k ∧ c.2 ≠ k) → k ∈ d.2

open Classical in
/-- The finite set of annulus diagrams with `i` cuts on `2m` outer points. -/
def annulusDiagrams (m i : ℕ) : Finset (DiagramData m) :=
  Finset.univ.filter fun d => IsAnnulusDiagram m i d

open Classical in
/-- The homologous boundary interval of the chord `c` relative to the puncture face `F`: the arcs
on the side of `c` away from `F`. -/
def awayArcs {m : ℕ} (c : Fin (2 * m) × Fin (2 * m)) (F : Finset (Fin (2 * m))) :
    Finset (Fin (2 * m)) :=
  Finset.univ.filter fun k => (chordInside c k ↔ ¬ ∃ j ∈ F, chordInside c j)

/-- The weight of a diagram: `∏_chords q^{−|homologous interval|}`, where arc `k` holds `ℓ k`
qudits; cuts weigh `1`. -/
def diagramWeight {m : ℕ} (q : ℕ) (ℓ : Fin (2 * m) → ℕ) (d : DiagramData m) : ℝ :=
  ∏ c ∈ d.1, ((q : ℝ) ^ (∑ k ∈ awayArcs c d.2, ℓ k))⁻¹

/-- `ϑ_i`: the sum of the weights of the annulus diagrams with `i` cuts (Lemma 2, Eq. (3.11)),
for interval lengths `ℓ` and local dimension `q`. -/
def vartheta (q m : ℕ) (ℓ : Fin (2 * m) → ℕ) (i : ℕ) : ℝ :=
  ∑ d ∈ annulusDiagrams m i, diagramWeight q ℓ d

open Classical in
/-- `θ_i` for `m` equal `A`-intervals of `n_a` qudits alternating with `m` equal `B`-intervals of
`n_b` qudits (Lemma 3): the sum of the weights of the `i`-cut diagrams each of whose chords is
homologous to exactly one `A`-interval (its homologous interval is a single arc of even index). -/
def thetaEq (q m na nb : ℕ) (i : ℕ) : ℝ :=
  ∑ d ∈ (annulusDiagrams m i).filter
      (fun d => ∀ c ∈ d.1, ∃ k : Fin (2 * m), k.val % 2 = 0 ∧ awayArcs c d.2 = {k}),
    diagramWeight q (fun k : Fin (2 * m) => if k.val % 2 = 0 then na else nb) d

/-- `α(t) := (2q/(q² + 1))^{t−1}` (p. 24; `t ≥ 1` is the circuit depth). -/
def alpha (q t : ℕ) : ℝ :=
  (2 * (q : ℝ) / ((q : ℝ) ^ 2 + 1)) ^ (t - 1)

end DisjointSubsys


