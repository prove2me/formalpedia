-- Prove2me | Definitions.hex_2b.hex_b5.Def_ExplainInfoDesign_Greedy
-- name    : ExplainInfoDesign_Greedy
-- status  : Definition
-- author  : @Iris Ye
-- created : 2026-12-17T21:24:06.861461+00:00
-- url     : https://prove2.me/theorems/2bb56b45-46cb-5d4e-a4d3-7f9096ba5fd1
-- title:
--   Staircase shapes and the greedy rectangle construction (proof of Lemma 4.6)
-- statement:
--   **Greedy construction** (proof of Lemma 4.6, p. 37). A region $Z\subseteq\mathbb R^m_{\ge0}$ is **staircase-shaped** if $(p_1,\dots,\alpha p_j,\dots,p_m)\in Z$ for every $p\in Z$, coordinate $j$ and $\alpha\in[0,1]$; the **staircase closure** of a set is the smallest staircase-shaped set containing it. Fix $x\ge0$ and points $\mu^1,\mu^2,\dots$ (centroids, in a fixed order). Let $Z_0=\{0\}$. On iteration $i$: $p^i$ is the farthest point from the origin on the ray from the origin to $\mu^i$ that lies in $Z_{i-1}$; if $d(p^i,\mu^i)\le x\,d(0,p^i)$ ($d$ Euclidean) the index is skipped ($P^2_i=\emptyset$), otherwise $P^2_i$ is the rectangle centred at $\mu^i$ with one corner at $p^i$ (opposite corner $2\mu^i-p^i$). $Z_i$ is the staircase closure of $\{0\}$ and all rectangles added so far.
--
--   **Formalization Note.** "The ray from the origin to $\mu^i$" is read as the segment from $0$ to $\mu^i$: $p^i=t^*\mu^i$ with $t^*=\sup\{t\in[0,1]:t\mu^i\in Z_{i-1}\}$. This is the reading under which the proof's statements that the new rectangle is disjoint from $Z_{i-1}$ except at the boundary and that $2\mu^i-p^i=(1+2y)p^i$ (p. 39) hold; if $\mu^i\in Z_{i-1}$ then $p^i=\mu^i$ and the index is skipped. Along the whole ray $p^i$ could lie beyond $\mu^i$, and then $2\mu^i-p^i$ could leave $\mathbb R^m_{\ge0}$.
-- source:
--   Chen, Lin, Tang and Tucker-Foltz, Explainable Information Design, arXiv:2508.14196v4, proof of Lemma 4.6, Appendix C.5, pp. 37-39 (PDF 38-40)

import Mathlib
import Definitions.hex_3c.hex_03.Def_ExplainInfoDesign_Environment

open MeasureTheory Set

namespace ExplainInfoDesign

/-- A region `Z ⊆ ℝ^m_{≥0}` is staircase-shaped (proof of Lemma 4.6, p. 37) if for every
`p ∈ Z`, every coordinate `j` and every `α ∈ [0, 1]`, the point `(p_1, …, α p_j, …, p_m)` is in
`Z`. -/
def IsStaircase {m : ℕ} (Z : Set (Fin m → ℝ)) : Prop :=
  (∀ p ∈ Z, 0 ≤ p) ∧ ∀ p ∈ Z, ∀ j : Fin m, ∀ α ∈ Icc (0 : ℝ) 1, Function.update p j (α * p j) ∈ Z

/-- The staircase closure of `S ⊆ ℝ^m_{≥0}`: the smallest staircase-shaped set containing `S`
(p. 37), i.e. the intersection of all staircase-shaped supersets. -/
def staircaseClosure {m : ℕ} (S : Set (Fin m → ℝ)) : Set (Fin m → ℝ) :=
  ⋂₀ {Z | IsStaircase Z ∧ S ⊆ Z}

/-- Euclidean distance `d(p, q)` in `ℝ^m` (p. 36). -/
noncomputable def euclidDist {m : ℕ} (p q : Fin m → ℝ) : ℝ :=
  Real.sqrt (∑ k, (p k - q k) ^ 2)

/-- One iteration of the greedy algorithm (p. 37), with parameter `x ≥ 0`, current staircase
shape `Z = Z_{i-1}` and centroid `μ = μ^i`: `p = p^i` is the point of `Z` farthest from the origin
on the ray from the origin to `μ`, read as the segment from `0` to `μ` (`p = t* μ`,
`t* = sup {t ∈ [0, 1] : t μ ∈ Z}`; `Z` contains `0`); if
`d(p, μ) ≤ x · d(0, p)` the index is skipped (`P^2_i = ∅`), otherwise `P^2_i` is the rectangle
centred at `μ` with one corner at `p`, i.e. the box with opposite corners `p` and `2μ - p`.

**Formalization Note.** Restricting `p` to the segment `[0, μ]` is the reading under which the
proof's "the rectangle … is disjoint from `Z_{i-1}` except at the boundary" and
"`2μ^i - p^i = (1 + 2y) p^i`" (p. 39) hold: if `μ ∈ Z_{i-1}` then `p = μ` and the index is
skipped. On the whole ray, `p` could lie beyond `μ` and `2μ - p` outside `ℝ^m_{≥0}`. -/
noncomputable def greedyBox {m : ℕ} (x : ℝ) (μ : Fin m → ℝ) (Z : Set (Fin m → ℝ)) :
    Set (Fin m → ℝ) :=
  let p : Fin m → ℝ := sSup {t : ℝ | t ∈ Icc (0 : ℝ) 1 ∧ t • μ ∈ Z} • μ
  if euclidDist p μ ≤ x * euclidDist 0 p then ∅
  else Icc (p ⊓ ((2 : ℝ) • μ - p)) (p ⊔ ((2 : ℝ) • μ - p))

/-- The staircase closure of `{0}` together with the rectangles added so far. -/
def greedyZOf {m : ℕ} (L : List (Set (Fin m → ℝ))) : Set (Fin m → ℝ) :=
  staircaseClosure ({0} ∪ ⋃ B ∈ L, B)

/-- The rectangles `[P^2_1, …, P^2_i]` produced by the first `i` iterations of the greedy
algorithm (p. 37) on the centroids `μ^1 = μ 0, μ^2 = μ 1, …` (in the fixed order). -/
noncomputable def greedyBoxes {m : ℕ} (x : ℝ) (μ : ℕ → (Fin m → ℝ)) :
    ℕ → List (Set (Fin m → ℝ))
  | 0 => []
  | i + 1 => greedyBoxes x μ i ++ [greedyBox x (μ i) (greedyZOf (greedyBoxes x μ i))]

/-- `Z_i`, the staircase closure of all parts added in the first `i` iterations, with
`Z_0 = {0}` (p. 37). -/
noncomputable def greedyZ {m : ℕ} (x : ℝ) (μ : ℕ → (Fin m → ℝ)) (i : ℕ) : Set (Fin m → ℝ) :=
  greedyZOf (greedyBoxes x μ i)

end ExplainInfoDesign


