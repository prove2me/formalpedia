-- Prove2me | Definitions.hex_1b.hex_36.Def_CatalyticLorenzRE_Curves
-- name    : CatalyticLorenzRE_Curves
-- status  : Definition
-- author  : @Iris Ye
-- created : 2026-12-08T05:14:46.284643+00:00
-- url     : https://prove2.me/theorems/1b365e8c-d8d1-52a3-a40f-049d8a3fa66c
-- title:
--   Admissible curves (Definition 1), trivial curve e, entropy coordinates J, K (D.2), classical product ⊙ (Definition 17), product differences Δ (D.32)-(D.34), curve functionals (20), Q₂
-- statement:
--   * Admissible curve (Definition 1): $h:[0,\infty)\to[0,1]$ convex, nonincreasing, 1-Lipschitz, $h(0)=1$, $h(\gamma)=0$ for $\gamma\ge R$ for some finite $R\ge1$. Trivial curve $e(\gamma)=(1-\gamma)_+$.
--   * $J[h]=\frac1{\ln2}\int_0^\infty\frac{h-e}{\gamma}d\gamma$, $K[h]=\frac1{\ln2}\int_0^\infty\frac{h-e}{\gamma^2}d\gamma$ (D.2).
--   * Classical product (D.15) $(h\odot h_Y)(\gamma)=\sum_{x:p_x>0}p_xh(\gamma q_x/p_x)$; for arbitrary curves $h\odot k$ is the common limit of $h_{X_n}\odot h_{Y_n}$ along uniform classical approximations $h_{X_n}\to h$, $h_{Y_n}\to k$ with common upper thresholds (Definition 17).
--   * $\Delta_{A,C}=h_{A\otimes C}-h_A\odot h_C$ (D.32); finite sums $v(\gamma)=\sum_jr_j\Delta_{A_j,C_j}(\gamma/s_j)$, $s_j>0$ (D.34); $\operatorname{supp}f=\overline{\{\gamma\ge0:f(\gamma)\ne0\}}$ (p. 18).
--   * $\mathbb G$ is regular if pointwise monotone on admissible curves (D.1) and uniformly continuous on each fixed upper-threshold sector; $\mathbb D$ is represented by $\mathbb G$ if $\mathbb D(A)=\mathbb G[h_A]$ (20). $Q_2[h]=2\int_0^\infty h$.
--
--   **Formalization Note** Curves are functions $\mathbb R\to\mathbb R$ of which only $[0,\infty)$ matters. Integrals are Lebesgue integrals over $(0,\infty)$. The general product is defined by `Classical.choose` of the limit; whether that limit exists and is independent of the approximations is the planned result `classical_product_props`.
-- source:
--   Gour, A Single Physical Principle Determines Quantum Relative Entropy, arXiv:2607.01712v4, Definition 1, (9), p. 3; (20), p. 4; (D.1)-(D.2), p. 18; Definition 17, (D.15), p. 20; (D.32)-(D.34), p. 23; Q₂, p. 26

import Mathlib
import Definitions.hex_d2.hex_be.Def_CatalyticLorenzRE_Pairs

open Matrix
open scoped ComplexOrder

namespace CatalyticLorenzRE

/-!
# Admissible curves, entropy coordinates, the classical product and product differences

Gour, arXiv:2607.01712v4: Definition 1, e, (9) p. 3; (20) p. 4; Appendix D preamble, (D.1),
(D.2) p. 18; Definition 17, (D.15) p. 20; (D.19) p. 21; (D.32), (D.34) p. 23; (D.55) p. 26.

Curves are functions `ℝ → ℝ`; only their values on `[0, ∞)` matter.

* `IsAdmissible h` (Definition 1): `h : [0,∞) → [0,1]` convex, nonincreasing, 1-Lipschitz,
  `h(0) = 1`, and `h(γ) = 0` for `γ ⩾ R` for some finite `R ⩾ 1`.
* `trivCurve γ = e(γ) = (1 - γ)₊`, the curve of `(ρ, ρ)`.
* `Jfun h = (1/ln 2) ∫₀^∞ (h - e)/γ dγ`, `Kfun h = (1/ln 2) ∫₀^∞ (h - e)/γ² dγ` (D.2).
* `cprodCl h Y γ = ∑_{x : pₓ > 0} pₓ h(γ qₓ/pₓ)`: the classical product (D.15) of `h` with the
  curve of the classical pair `Y = (p, q)`.
* `cprod h k`: the classical product `h ⊙ k` of Definition 17 for arbitrary curves, defined by
  uniform classical approximation: `(h ⊙ k)(γ)` is the common limit of `(h_{Xₙ} ⊙ h_{Yₙ})(γ)` over
  all sequences of classical pairs `Xₙ ∈ L_R`, `Yₙ ∈ L_S` (one threshold per sequence) whose curves
  converge uniformly to `h` and `k` (`0` if there is no such common value). That this limit
  exists and is independent of the approximations is a planned result
  (`classical_product_props`), not part of the definition.
* `prodDiff A C = Δ_{A,C} = h_{A⊗C} - h_A ⊙ h_C` (D.32); `prodDiffSum r s A C` is
  `v(γ) = ∑ⱼ rⱼ Δ_{Aⱼ,Cⱼ}(γ/sⱼ)` (D.34).
* `supp0 f`: the closure of `{γ ⩾ 0 : f(γ) ≠ 0}` (p. 18).
* `IsRegularCurveFun 𝔾`: `𝔾` is pointwise monotone on admissible curves (D.1) and uniformly
  continuous in `‖·‖∞` on each fixed upper-threshold sector (curves vanishing for `γ ⩾ R`, one
  common `R`). `Represents 𝔻 𝔾`: `𝔻(A) = 𝔾[h_A]` for every pair, eq. (20).
* `Q2 h = 2 ∫₀^∞ h(γ) dγ` (p. 26).
-/

/-- The trivial curve `e(γ) = (1 - γ)₊` of the pair `(ρ, ρ)`. -/
noncomputable def trivCurve (γ : ℝ) : ℝ := max (1 - γ) 0

/-- `h` vanishes on `[R, ∞)`. -/
def VanishesFrom (h : ℝ → ℝ) (R : ℝ) : Prop := ∀ γ : ℝ, R ≤ γ → h γ = 0

/-- Admissible curve, Definition 1: `h : [0,∞) → [0,1]` convex, nonincreasing, 1-Lipschitz, with
`h(0) = 1` and `h(γ) = 0` for all `γ ⩾ R`, for some finite `R ⩾ 1`. -/
def IsAdmissible (h : ℝ → ℝ) : Prop :=
  (∀ γ : ℝ, 0 ≤ γ → h γ ∈ Set.Icc (0 : ℝ) 1) ∧ ConvexOn ℝ (Set.Ici 0) h ∧
    AntitoneOn h (Set.Ici 0) ∧ LipschitzOnWith 1 h (Set.Ici 0) ∧ h 0 = 1 ∧
    ∃ R : ℝ, 1 ≤ R ∧ VanishesFrom h R

/-- `J[h] = (1/ln 2) ∫₀^∞ (h(γ) - e(γ))/γ dγ`, (D.2). -/
noncomputable def Jfun (h : ℝ → ℝ) : ℝ :=
  (1 / Real.log 2) * ∫ γ in Set.Ioi (0 : ℝ), (h γ - trivCurve γ) / γ

/-- `K[h] = (1/ln 2) ∫₀^∞ (h(γ) - e(γ))/γ² dγ`, (D.2) (finite when `h = 1 - γ` near `0`). -/
noncomputable def Kfun (h : ℝ → ℝ) : ℝ :=
  (1 / Real.log 2) * ∫ γ in Set.Ioi (0 : ℝ), (h γ - trivCurve γ) / γ ^ 2

/-- A sequence of classical pairs in one sector `L_R` whose curves converge uniformly to `h`. -/
def ApproxSeq (h : ℝ → ℝ) (R : ℝ) (X : ℕ → CPair) : Prop :=
  (∀ n, (X n).InLR R) ∧ UnifConv (fun n => (X n).curve) h

/-- The classical product (D.15) of a curve `h` with the curve of a classical pair `Y = (p, q)`:
`(h ⊙ h_Y)(γ) = ∑_{x : pₓ > 0} pₓ h(γ qₓ / pₓ)`. -/
noncomputable def cprodCl (h : ℝ → ℝ) (Y : CPair) (γ : ℝ) : ℝ :=
  ∑ x, if 0 < Y.p x then Y.p x * h (γ * Y.q x / Y.p x) else 0

/-- `v` is the limit at `γ` of the classical products `h_{Xₙ} ⊙ h_{Yₙ}` along every pair of
uniform classical approximations `h_{Xₙ} → h`, `h_{Yₙ} → k` with common upper thresholds. -/
def ProdLimit (h k : ℝ → ℝ) (γ v : ℝ) : Prop :=
  ∀ (R S : ℝ) (X Y : ℕ → CPair), ApproxSeq h R X → ApproxSeq k S Y →
    Filter.Tendsto (fun n => cprodCl (X n).curve (Y n) γ) Filter.atTop (nhds v)

/-- The classical product `h ⊙ k` (Definition 17), extended to arbitrary curves by uniform
classical approximation. -/
noncomputable def cprod (h k : ℝ → ℝ) (γ : ℝ) : ℝ := by
  classical
  exact if hv : ∃ v, ProdLimit h k γ v then hv.choose else 0

/-- The product difference `Δ_{A,C} = h_{A⊗C} - h_A ⊙ h_C`, (D.32). -/
noncomputable def prodDiff (A C : Pair) (γ : ℝ) : ℝ :=
  (A.tensor C).hockey γ - cprod A.hockey C.hockey γ

/-- A finite sum of rescaled product differences, (D.34):
`v(γ) = ∑ⱼ rⱼ Δ_{Aⱼ,Cⱼ}(γ / sⱼ)`. -/
noncomputable def prodDiffSum {m : ℕ} (r s : Fin m → ℝ) (A C : Fin m → Pair) (γ : ℝ) : ℝ :=
  ∑ j, r j * prodDiff (A j) (C j) (γ / s j)

/-- The data of a sum (D.34) are admissible: every `Aⱼ, Cⱼ` is a state pair with the support
condition and every scale `sⱼ > 0` (`rⱼ ∈ ℝ` arbitrary). -/
def IsProdDiffData {m : ℕ} (s : Fin m → ℝ) (A C : Fin m → Pair) : Prop :=
  ∀ j, (A j).IsQ ∧ (C j).IsQ ∧ 0 < s j

/-- `supp f = closure {γ ⩾ 0 : f(γ) ≠ 0}` (p. 18). -/
def supp0 (f : ℝ → ℝ) : Set ℝ := closure {γ : ℝ | 0 ≤ γ ∧ f γ ≠ 0}

/-- `𝔾` is pointwise monotone on admissible curves, (D.1), and uniformly continuous in the uniform
norm on each fixed upper-threshold sector of admissible curves. -/
def IsRegularCurveFun (G : (ℝ → ℝ) → ℝ) : Prop :=
  (∀ h k : ℝ → ℝ, IsAdmissible h → IsAdmissible k → (∀ γ : ℝ, 0 ≤ γ → k γ ≤ h γ) →
      G k ≤ G h) ∧
    ∀ R : ℝ, 1 ≤ R → ∀ ε > 0, ∃ δ > 0, ∀ h k : ℝ → ℝ, IsAdmissible h → IsAdmissible k →
      VanishesFrom h R → VanishesFrom k R → UnifClose h k δ → |G h - G k| ≤ ε

/-- `𝔻(A) = 𝔾[h_A]` for every pair with the support condition, eq. (20). -/
def Represents (D : Pair → ℝ) (G : (ℝ → ℝ) → ℝ) : Prop :=
  ∀ A : Pair, A.IsQ → D A = G A.hockey

/-- `Q₂[h] = 2 ∫₀^∞ h(γ) dγ` (p. 26). -/
noncomputable def Q2 (h : ℝ → ℝ) : ℝ := 2 * ∫ γ in Set.Ioi (0 : ℝ), h γ

end CatalyticLorenzRE


