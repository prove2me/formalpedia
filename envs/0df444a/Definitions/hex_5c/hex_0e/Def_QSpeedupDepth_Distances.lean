-- Prove2me | Definitions.hex_5c.hex_0e.Def_QSpeedupDepth_Distances
-- name    : QSpeedupDepth_Distances
-- status  : Definition
-- author  : @Iris Ye
-- created : 2026-12-08T06:24:55.714365+00:00
-- url     : https://prove2.me/theorems/5c0ef99d-1ed7-5cff-a24f-b93e9e26e4a5
-- title:
--   Distances dist_w, dist_D, Talagrand convex distance, (m,γ)-hit/spread, the quadratic product distribution, the Good/Bad sets of §§6-7, influence and variance
-- statement:
--   Distributions on subsets of $[N]$ are weight functions $D$ with $D\ge0$, $\sum_SD(S)=1$ (`IsSetDist`), supported on sets of size $\le t$ (`SupportedLE`); $\Pr_{S\sim D}[P(S)]=\sum_{P(S)}D(S)$. $\mathrm{dist}_w(x,y)=\sum_{i\in\Delta(x,y)}w_i$, $\mathrm{dist}_D(x,y)=\Pr_{S\sim D}[S\cap\Delta(x,y)\ne\emptyset]$, and distances to a set $A$ are minima over $y\in A$. Talagrand's convex distance $d_{\mathrm{Tal}}(x,A)=\sup_{W\ge0,\|W\|_2\le1}\mathrm{dist}_W(x,A)$. $D$ is **$(m,\gamma)$-hit** if $\Pr_{S\sim D}[S\cap T\ne\emptyset]\ge\gamma$ for some $|T|=m$, and **$(m,\gamma)$-spread** otherwise (Definition 7.1). The law of the union of independent samples, and $D_x^{(\mathrm{quad},r)}=(D_x^{(1)})^{r^2}\times\cdots\times(D_x^{(r)})^{1^2}$ (Eq. (19)). §6: $\mathrm{Good}^{(\le r)}(\gamma)=\{x:w_i^{(r')}(x)\le\gamma\ \forall r'\le r,\forall i\}$, $\mathrm{Bad}^{(\le r)}(\gamma)$ its complement, $\mathrm{Bad}=\{x:\exists r,i,\ w_i^{(r)}(x)\ge\gamma^*\}$, $\mathrm{Good}$ its complement, $\gamma^*=c/(d^4t\ln(1/\delta))$. §7 (Eq. (15)): $\mathrm{Bad}(r)=\{x:D_x^{(r)}\text{ is }(m_r,\gamma_r)\text{-hit}\}$, $\mathrm{Good}(\le r)=\{0,1\}^N\setminus\bigcup_{r'\le r}\mathrm{Bad}(r')$. $\mathrm{Inf}_i(f)=\mathbb E[(f(x)-f(x^{\oplus i}))^2]$, $\mathrm{Var}(f)=\mathbb E[(f-\mathbb Ef)^2]$.
--
--   **Formalization Note** Minima over a set are infima of a finite set of reals; for $A=\emptyset$ the value is $0$ (every statement using them either carries the factor $\Pr[A]$ or assumes $A\ne\emptyset$). The product distribution (19) is read as the law of the union of the sampled sets, as its use $\Pr_{S}[x_S\ne y_S]$ requires.
-- source:
--   arXiv:2608.19158v1, §5 pp. 13-14, Theorem 5 p. 14, Definition 7.1 p. 24, Eqs. (15), (19) pp. 24, 27, §6.1, §6.3 pp. 19, 21, Proposition A.2 p. 48

import Mathlib
import Definitions.hex_cf.hex_f1.Def_QSpeedupDepth_QueryModel

set_option autoImplicit false

namespace QSpeedupDepth

/-! Distances, distributions over sets, Talagrand's convex distance, `(m, γ)`-hit/spread, the
quadratic product distribution, the Good/Bad sets of §§6–7, influence and variance
(arXiv:2608.19158v1, §5 pp. 13–14, §5.3 p. 17, §6.1 p. 19, §6.3 p. 21, Definition 7.1 p. 24,
Eq. (15) p. 24, Eq. (19) p. 27, Proposition A.2 p. 48). -/

/-- A (sub)probability weight on sets `S ⊆ [N]`, the type of the distributions `D` of the paper. -/
abbrev SetDist (N : ℕ) := Finset (Fin N) → ℝ

/-- `D` is a probability distribution on subsets of `[N]`. -/
def IsSetDist {N : ℕ} (D : SetDist N) : Prop := (∀ S, 0 ≤ D S) ∧ ∑ S, D S = 1

/-- `D` is supported on subsets of size at most `t`. -/
def SupportedLE {N : ℕ} (D : SetDist N) (t : ℕ) : Prop := ∀ S : Finset (Fin N), t < S.card → D S = 0

open Classical in
/-- `Pr_{S ∼ D}[P(S)] = Σ_{S : P(S)} D(S)`. -/
noncomputable def prS {N : ℕ} (D : SetDist N) (P : Finset (Fin N) → Prop) : ℝ :=
  ∑ S ∈ Finset.univ.filter P, D S

/-- `dist_w(x, y) = Σ_{i ∈ ∆(x,y)} w_i` (§5, p. 13). -/
noncomputable def distW {N : ℕ} (w : Fin N → ℝ) (x y : Cube N) : ℝ := ∑ i ∈ delta x y, w i

/-- `dist_w(x, A) = min_{y ∈ A} dist_w(x, y)` (§5, p. 13), as an infimum over the finite set `A`
(for `A = ∅` the value is `0`). -/
noncomputable def distWSet {N : ℕ} (w : Fin N → ℝ) (x : Cube N) (A : Set (Cube N)) : ℝ :=
  sInf ((fun y => distW w x y) '' A)

/-- `dist_D(x, y) = Pr_{S ∼ D}[S ∩ ∆(x, y) ≠ ∅]` (§5, p. 13; Eq. (4), p. 17). -/
noncomputable def distD {N : ℕ} (D : SetDist N) (x y : Cube N) : ℝ :=
  prS D (fun S => (S ∩ delta x y).Nonempty)

/-- `dist_D(x, A) = min_{y ∈ A} dist_D(x, y)` (for `A = ∅` the value is `0`). -/
noncomputable def distDSet {N : ℕ} (D : SetDist N) (x : Cube N) (A : Set (Cube N)) : ℝ :=
  sInf ((fun y => distD D x y) '' A)

/-- **Talagrand's convex distance** `d_Tal(x, A) = sup_{W ∈ ℝ^N_{≥0}, ‖W‖_2 ≤ 1} dist_W(x, A)`
(Theorem 5, p. 14). -/
noncomputable def dTal {N : ℕ} (x : Cube N) (A : Set (Cube N)) : ℝ :=
  sSup {s | ∃ W : Fin N → ℝ, (∀ i, 0 ≤ W i) ∧ ∑ i, W i ^ 2 ≤ 1 ∧ s = distWSet W x A}

/-- **`(m, γ)`-hit** (Definition 7.1, p. 24): `Pr_{S ∼ D}[S ∩ T ≠ ∅] ≥ γ` for some `T ⊆ [N]` of
size `m`. -/
def IsHit {N : ℕ} (D : SetDist N) (m : ℕ) (γ : ℝ) : Prop :=
  ∃ T : Finset (Fin N), T.card = m ∧ γ ≤ prS D (fun S => (S ∩ T).Nonempty)

/-- **`(m, γ)`-spread** (Definition 7.1): not `(m, γ)`-hit. -/
def IsSpread {N : ℕ} (D : SetDist N) (m : ℕ) (γ : ℝ) : Prop := ¬ IsHit D m γ

open Classical in
/-- The law of `S_1 ∪ ⋯ ∪ S_k` for independent `S_j ∼ D_j` (the list `[D_1, …, D_k]`); the empty
union is `∅`. -/
noncomputable def unionLaw {N : ℕ} : List (SetDist N) → SetDist N
  | [] => fun S => if S = ∅ then 1 else 0
  | D :: Ds => fun S =>
      ∑ p ∈ Finset.univ.filter (fun p : Finset (Fin N) × Finset (Fin N) => p.1 ∪ p.2 = S),
        D p.1 * unionLaw Ds p.2

/-- **The quadratic product distribution** (Eq. (19), p. 27):
`(D^{(1)})^{r²} × (D^{(2)})^{(r−1)²} × ⋯ × (D^{(r)})^{1²}`, read as the law of the union of the
independent samples. `D k` (0-based `k`) is `D^{(k+1)}` and gets `(r − k)²` copies. -/
noncomputable def quadLaw {N : ℕ} (r : ℕ) (D : Fin r → SetDist N) : SetDist N :=
  unionLaw ((List.finRange r).flatMap (fun k => List.replicate ((r - k.val) ^ 2) (D k)))

/-- `x^{⊕i}`: `x` with its `i`-th bit flipped. -/
def flip {N : ℕ} (i : Fin N) (x : Cube N) : Cube N := Function.update x i (!x i)

/-- **Influence** `Inf_i(f) = E_x[(f(x) − f(x^{⊕i}))²]` (Proposition A.2, p. 48). -/
noncomputable def Inf {N : ℕ} (f : Cube N → ℝ) (i : Fin N) : ℝ :=
  EX (fun x => (f x - f (flip i x)) ^ 2)

/-- **Variance** `Var(f) = E[(f(x) − E f)²]` for uniform `x`. -/
noncomputable def Var {N : ℕ} (f : Cube N → ℝ) : ℝ := EX (fun x => (f x - EX f) ^ 2)

namespace ParallelQueryAlg

variable {N t d : ℕ}

/-- The round-`r` index-weight vector `w^{(r)}(x) = (w_i^{(r)}(x))_{i ∈ [N]}`. -/
noncomputable def wvec (A : ParallelQueryAlg N t d) (r : ℕ) (x : Cube N) : Fin N → ℝ :=
  fun i => A.w i r x

/-- §6.3, p. 21: `Good^{(≤r)}(γ) = {x : w_i^{(r')}(x) ≤ γ for all r' ∈ [r], i ∈ [N]}`. -/
def GoodLe (A : ParallelQueryAlg N t d) (r : ℕ) (γ : ℝ) : Set (Cube N) :=
  {x | ∀ r' ∈ Finset.Icc 1 r, ∀ i, A.w i r' x ≤ γ}

/-- §6.3: `Bad^{(≤r)}(γ) = {0,1}^N ∖ Good^{(≤r)}(γ)`. -/
def BadLe (A : ParallelQueryAlg N t d) (r : ℕ) (γ : ℝ) : Set (Cube N) := (A.GoodLe r γ)ᶜ

/-- §6.1, p. 19: `Bad = {x : ∃ r ∈ [d], ∃ i ∈ [N], w_i^{(r)}(x) ≥ γ*}`, for a threshold `γ*`. -/
def BadStar (A : ParallelQueryAlg N t d) (γstar : ℝ) : Set (Cube N) :=
  {x | ∃ r ∈ Finset.Icc 1 d, ∃ i, γstar ≤ A.w i r x}

/-- §6.1: `Good = {0,1}^N ∖ Bad`. -/
def GoodStar (A : ParallelQueryAlg N t d) (γstar : ℝ) : Set (Cube N) := (A.BadStar γstar)ᶜ

/-- §6.1, p. 19: the threshold `γ* = c / (d⁴ t ln(1/δ))` for a constant `c` (the paper's
`γ* := O(1/(d⁴ t ln(1/δ)))`). -/
noncomputable def gammaStar (c : ℝ) (d t : ℕ) (δ : ℝ) : ℝ :=
  c / ((d : ℝ) ^ 4 * t * Real.log (1 / δ))

/-- Eq. (15), p. 24: `Bad(r) = {x : D_x^{(r)} is (m_r, γ_r)-hit}` for parameters `m_r, γ_r`
(1-based rounds). -/
def Bad7 (A : ParallelQueryAlg N t d) (m : ℕ → ℕ) (γ : ℕ → ℝ) (r : ℕ) : Set (Cube N) :=
  {x | IsHit (A.Dx r x) (m r) (γ r)}

/-- Eq. (15): `Good(≤r) = {0,1}^N ∖ ⋃_{r' ∈ [r]} Bad(r')`. -/
def Good7 (A : ParallelQueryAlg N t d) (m : ℕ → ℕ) (γ : ℕ → ℝ) (r : ℕ) : Set (Cube N) :=
  {x | ∀ r' ∈ Finset.Icc 1 r, x ∉ A.Bad7 m γ r'}

/-- Eq. (19), p. 27: `D_x^{(quad,r)} = (D_x^{(1)})^{r²} × ⋯ × (D_x^{(r)})^{1²}`. -/
noncomputable def Dquad (A : ParallelQueryAlg N t d) (r : ℕ) (x : Cube N) : SetDist N :=
  quadLaw r (fun k => A.Dx (k.val + 1) x)

end ParallelQueryAlg

end QSpeedupDepth


