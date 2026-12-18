-- Prove2me | Definitions.hex_83.hex_eb.Def_CoupledMinMaxHardness_Sperner
-- name    : CoupledMinMaxHardness_Sperner
-- status  : Definition
-- author  : @Iris Ye
-- created : 2026-12-17T21:10:26.88348+00:00
-- url     : https://prove2.me/theorems/83eb2653-9b43-562c-94db-39a937b386aa
-- title:
--   Appendix D.3 — the regularized selector p_{γ,η}, the parameters ℓ, κ, ω, and panchromatic Kuhn simplices
-- statement:
--   The objects of the membership proof of Theorem B.4 (Appendix D.3, pp. 38-40), for QuasiVI data $F,A,b$.
--
--   * $\Phi_\eta(\tilde z,z)=F(z)^\top\tilde z+\frac\eta2\|\tilde z-z\|^2$ and $p_{\gamma,\eta}(z)=\arg\min_{\tilde z\in Q^\gamma(z)}\Phi_\eta(\tilde z,z)$ (p. 39); for $\eta>0$ and $Q^\gamma(z)\neq\emptyset$ the minimizer exists and is unique (otherwise $z$ is returned as a placeholder).
--   * $\ell=2d\mu(4L\sqrt d/\gamma+L+\eta)$, $\kappa=2Ld\mu/\gamma$, $\omega=\sqrt d(\mu+\kappa+\sqrt{2\ell/\eta})$ (p. 39).
--   * A **Kuhn simplex of side $\mu>0$**: vertices $w_0,\dots,w_d\in[0,1]^d$ with $w_j=\mu k+\mu\sum_{l<j}e_{\pi(l)}$ for some $k\in\mathbb N^d$ and permutation $\pi$ (the Coxeter-Freudenthal-Kuhn triangulation, p. 38). Its vertices **numbered by color** are $v_j=w_{\sigma(j)}$ for a bijection $\sigma$ ("$C(v_i)=i$", p. 40).
--   * The simplex is **panchromatic for the coloring induced by $p_{\gamma,\eta}$** (pp. 39-40) when $(p_{\gamma,\eta}(v_0)-v_0)_i\ge0$ for all $i\in[d]$ (color $0$) and $(p_{\gamma,\eta}(v_i)-v_i)_i\le0$ for every $i\in[d]$ (color $i$).
-- source:
--   arXiv:2411.03248v3, Appendix D.3, pp. 38-40

import Mathlib
import Definitions.hex_1b.hex_c3.Def_CoupledMinMaxHardness_Geometry
import Definitions.hex_18.hex_78.Def_CoupledMinMaxHardness_QuasiVI

set_option autoImplicit false

namespace CoupledMinMaxHardness

/-! The HighD-Sperner construction of the membership proof of Theorem B.4 (Bernasconi, Castiglioni,
Celli and Farina, arXiv:2411.03248v3, Appendix D.3, pp. 38-42): the regularized selector
`p_{γ,η}`, the parameters `ℓ, κ, ω`, and the simplices of the Coxeter-Freudenthal-Kuhn
triangulation of the cube into cubelets of side `µ`. -/

/-- The regularized objective `Φ_η(z̃, z) = F(z)ᵀ z̃ + (η/2) ∥z̃ − z∥²` (p. 40). -/
noncomputable def selObj {d n : ℕ} (P : QVIFun d n) (η : ℝ) (zt z : Fin d → ℝ) : ℝ :=
  dot (P.F z) zt + η / 2 * nrm (zt - z) ^ 2

/-- `p` minimizes `Φ_η(·, z)` over `Q^γ(z)`. -/
def IsSelector {d n : ℕ} (P : QVIFun d n) (γ η : ℝ) (z p : Fin d → ℝ) : Prop :=
  p ∈ P.Q γ z ∧ ∀ w ∈ P.Q γ z, selObj P η p z ≤ selObj P η w z

/-- The selector `p_{γ,η}(z) = argmin_{z̃ ∈ Q^γ(z)} {F(z)ᵀ z̃ + (η/2)∥z̃ − z∥²}` (p. 39). For `η > 0`
and `Q^γ(z)` nonempty (closed, convex, bounded) the minimizer exists and is unique; otherwise the
value `z` is a placeholder. -/
noncomputable def sel {d n : ℕ} (P : QVIFun d n) (γ η : ℝ) (z : Fin d → ℝ) : Fin d → ℝ := by
  classical
  exact if h : ∃ p, IsSelector P γ η z p then h.choose else z

/-- `ℓ := 2dµ (4L√d/γ + L + η)` (p. 39). -/
noncomputable def ellP (d L η μ γ : ℝ) : ℝ :=
  2 * d * μ * (4 * L * Real.sqrt d / γ + L + η)

/-- `κ := 2Ldµ/γ` (p. 39). -/
noncomputable def kappaP (d L μ γ : ℝ) : ℝ :=
  2 * L * d * μ / γ

/-- `ω := √d (µ + κ + √(2ℓ/η))` (p. 39). -/
noncomputable def omegaP (d L η μ γ : ℝ) : ℝ :=
  Real.sqrt d * (μ + kappaP d L μ γ + Real.sqrt (2 * ellP d L η μ γ / η))

/-- `w₀, …, w_d` are the vertices, in path order, of a simplex of the Coxeter-Freudenthal-Kuhn
triangulation of the cube into cubelets of side `µ` (p. 38): there are a grid corner `µ k`
(`k ∈ ℕ^d`) and a permutation `π` of the coordinates with `w_j = µ k + µ ∑_{l<j} e_{π(l)}`, i.e.
coordinate `i` of `w_j` is `µ (kᵢ + [π⁻¹(i) < j])`; all vertices lie in `[0,1]^d`. -/
def IsKuhnSimplex {d : ℕ} (μ : ℝ) (w : Fin (d + 1) → Fin d → ℝ) : Prop :=
  0 < μ ∧
  (∃ (k : Fin d → ℕ) (π : Equiv.Perm (Fin d)), ∀ j : Fin (d + 1), ∀ i : Fin d,
    w j i = μ * ((k i : ℝ) + if (π.symm i).val < j.val then 1 else 0)) ∧
  ∀ j, w j ∈ cube d

/-- `v₀, …, v_d` are the vertices of a Kuhn simplex of side `µ`, numbered by their colors
(p. 40: "without loss of generality we can assume that the vertices of the panchromatic simplex are
numbered by their color, i.e. C(vᵢ) = i"): `v = w ∘ σ` for a Kuhn simplex `w` and a bijection
`σ`. -/
def IsColoredKuhnSimplex {d : ℕ} (μ : ℝ) (v : Fin (d + 1) → Fin d → ℝ) : Prop :=
  ∃ (w : Fin (d + 1) → Fin d → ℝ) (σ : Equiv.Perm (Fin (d + 1))),
    IsKuhnSimplex μ w ∧ ∀ j, v j = w (σ j)

/-- The coloring conditions of a panchromatic simplex for the coloring induced by `p_{γ,η}`
(pp. 39-40): color `0` only at a vertex `v` with `(p_{γ,η}(v) − v)ᵢ ≥ 0` for all `i ∈ [d]`, color
`i ∈ [d]` only at a vertex with `(p_{γ,η}(v) − v)ᵢ ≤ 0`. Here `v 0` has color `0` and `v (i+1)` has
color `i + 1` (coordinate `i`, 0-based). -/
def IsPanchromatic {d n : ℕ} (P : QVIFun d n) (γ η : ℝ) (v : Fin (d + 1) → Fin d → ℝ) : Prop :=
  (∀ i : Fin d, 0 ≤ (sel P γ η (v 0) - v 0) i) ∧
  ∀ i : Fin d, (sel P γ η (v i.succ) - v i.succ) i ≤ 0

end CoupledMinMaxHardness


