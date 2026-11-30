-- Prove2me | Definitions.hex_51.hex_34.Def_RecGaussColoring_T15K_Robust
-- name    : RecGaussColoring_T15K_Robust
-- status  : Definition
-- author  : @Shuze Chen
-- created : 2026-11-28T19:41:45.693879+00:00
-- url     : https://prove2.me/theorems/5134fc8d-1e0a-4c05-83eb-29a1795f32c6
-- title:
--   Robust local covers and robust certificate setting
-- statement:
--   Robust versions of the standing assumptions of §2.2 (Narang–Tang, *Improved SDP coloring of 3-colorable graphs from recursive Gaussian certificates*), for **approximately** strict vector colorings.
--
--   1. For a graph $G$ on $[n]$, unit vectors $v_1,\dots,v_n\in\mathbb R^d$, a vertex set $W$ and $i\in W$, the **robust directions** of $i$ in $W$ are the normalized directions
--   $$x_{ij}=\frac{v_j-\langle v_i,v_j\rangle v_i}{\sqrt{1-\langle v_i,v_j\rangle^2}},\qquad j\in W,\ ij\in E(G).$$
--   For a strict vector coloring ($\langle v_i,v_j\rangle=-1/2$ on edges) these are exactly the edge directions $\tfrac{2}{\sqrt3}(v_j+\tfrac12 v_i)$ of (1.1).
--
--   2. **Robust local covers** at scale $t$: for every $i\in W$, $\Pr_{g\sim N(0,I_d)}\big[\exists j:\ \langle g,x_{ij}\rangle\ge\sqrt3\,t\big]\ge 1/8$.
--
--   3. **Robust setting** for a sequence of data $(G_k,v^{(k)},\text{root}_k,W_k)$ and thresholds $t_k$: $n_k\to\infty$, and for some vanishing sequence $\kappa_k\to0$, eventually $G_k$ is 3-colorable, all $v^{(k)}_i$ are unit vectors, $|\langle v_i,v_j\rangle+1/2|\le\kappa_k$ on every edge, $\Delta(G_k)\le n_k^{3(1+c)/(5+3c)}$, $\bar\Phi(t_k)=n_k^{-1/(5+3c)}$, $t_k>0$, the root lies in $W_k$, and $W_k$ has robust local covers at scale $t_k$.
--
--   These replace `StrictVectorColoring`, `LocalCovers` and `CertificateSetting` when the SDP is solved only approximately, as in an algorithmic implementation of Theorem 1.5.
-- source:
--   Narang–Tang, STOC 2027 #295, §2.2 (standing assumptions, p. 9) and Lemma 1.3 (p. 4); robust variant for approximate SDP solutions

import Definitions.hex_18.hex_a9.Def_RecGaussColoring_Main_Certificates

open scoped RealInnerProductSpace
open Filter MeasureTheory ProbabilityTheory
open scoped Topology
noncomputable section

namespace RecGaussColoring.Main.T15K

/-- Normalized directions from `i` to its neighbours in `W`. -/
def robustDirections (I : Graph3) {d : ℕ} (v : Fin I.n → Space d)
    (W : Finset (Fin I.n)) (i : Fin I.n) : Finset (Space d) := by
  classical exact (W.filter fun j => I.G.Adj i j).image fun j => normalizedDirection v i j

/-- Robust local covers: every vertex `i ∈ W` is covered, at threshold `√3·t` and probability
`1/8`, by the normalized directions `(v_j - ⟨v_i,v_j⟩ v_i)/√(1-⟨v_i,v_j⟩²)` of its neighbours in
`W` (for a strict vector coloring these are exactly the edge directions of (1.1)). -/
def RobustLocalCovers (I : Graph3) {d : ℕ} (v : Fin I.n → Space d)
    (W : Finset (Fin I.n)) (t : ℝ) : Prop :=
  ∀ i ∈ W, IsCover (robustDirections I v W i) (Real.sqrt 3 * t) (1/8)

/-- Standing assumptions of §2.2 for approximately strict vector colorings: edge inner products
are within a vanishing error `κ_k` of `-1/2`, and local covers use normalized directions. -/
def RobustSetting (c : ℝ) (D : CertificateData) (t : ℕ → ℝ) : Prop :=
  Tendsto (fun k => (D.graph k).n) atTop atTop ∧
  ∃ κ : ℕ → ℝ, Vanishes κ ∧ ∀ᶠ k in atTop,
    ThreeColorable (D.graph k) ∧
    (∀ i, ‖D.vectors k i‖ = 1) ∧
    (∀ i j, (D.graph k).G.Adj i j → |⟪D.vectors k i, D.vectors k j⟫ + 1/2| ≤ κ k) ∧
    (maxDeg (D.graph k) : ℝ) ≤ ((D.graph k).n : ℝ)^(sparseExponent c) ∧
    PhiTail (t k) = ((D.graph k).n : ℝ)^(-1/(5+3*c)) ∧
    0 < t k ∧ D.root k ∈ D.region k ∧
    RobustLocalCovers (D.graph k) (D.vectors k) (D.region k) (t k)

end RecGaussColoring.Main.T15K


