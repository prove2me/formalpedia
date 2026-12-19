-- Prove2me | Definitions.hex_97.hex_7f.Def_ConstructiveBundling_Assumptions
-- name    : ConstructiveBundling_Assumptions
-- status  : Definition
-- author  : @Iris Ye
-- created : 2026-12-18T17:31:26.933532+00:00
-- url     : https://prove2.me/theorems/977f323b-2b10-504a-b630-a7948d749ce6
-- title:
--   Single-crossing and monotonic functions; Assumptions 1–5
-- statement:
--   A function $g : T \to \mathbb R$ is **single-crossing** if $\operatorname{sign} g(t)$ is monotonic in $t$ (footnote 5), and **monotonic** if it is weakly increasing or weakly decreasing.
--
--   - **Assumption 1.** For any $b, b' \in B$: (i) $\varphi(b,t) - \varphi(b',t)$ is single-crossing in $t$; (ii) $v(b,t) - v(b',t)$ is monotonic in $t$.
--   - **Assumption 2 (SCD⋆).** For any $a, a' \in \Delta(B)$, $\varphi(a,t) - \varphi(a',t)$ is single-crossing in $t$.
--   - **Assumption 3 (MD⋆).** For any $a, a' \in \Delta(B)$, $\varphi(a,t) - \varphi(a',t)$ is monotonic in $t$.
--   - **Assumption 4.** $\varphi(b, \cdot)$ is (weakly) increasing for every $b$.
--   - **Assumption 5.** For all $b_1, b_2$: if $\varphi(b_1,t) \ge \varphi(b_2,t)$ for all $t$, then $\varphi(b_1,t) - \varphi(b_2,t)$ is nonincreasing.
--
--   **Formalization Note** Assumption 5 is stated in the paper's "i.e." form, which needs no derivative of $\varphi$.
-- source:
--   Feng, A Constructive Characterization of Optimal Bundling, arXiv:2502.07863v4, §3.1–3.3, pp. 7–13 (PDF pp. 9–15), footnote 5, and Online Appendix I, OA p. 10 (PDF p. 56)

import Mathlib
import Definitions.hex_e0.hex_70.Def_ConstructiveBundling_Model

namespace ConstructiveBundling

/-- A function `g : T → ℝ` is **single-crossing** in `t` (arXiv:2502.07863v4, footnote 5, p. 9) if
`sign[g(t)]` is monotonic in `t` (either nondecreasing or nonincreasing on `T`), with
`sign x = −1, 0, 1` for `x < 0, x = 0, x > 0` (`Real.sign`). -/
def SingleCrossingOn (g : ℝ → ℝ) (T : Set ℝ) : Prop :=
  MonotoneOn (fun t => Real.sign (g t)) T ∨ AntitoneOn (fun t => Real.sign (g t)) T

/-- A function is **monotonic** on `T` (arXiv:2502.07863v4, §3.1, p. 7: "monotonic (either increasing
or decreasing)"): weakly increasing or weakly decreasing on `T`. -/
def MonotonicOn (g : ℝ → ℝ) (T : Set ℝ) : Prop :=
  MonotoneOn g T ∨ AntitoneOn g T

/-- **Assumption 1** (arXiv:2502.07863v4, §3.1, p. 7). For any `b, b′ ∈ B`: (i) `ϕ(b, t) − ϕ(b′, t)` is
single-crossing in `t`; (ii) `v(b, t) − v(b′, t)` is monotonic in `t`. -/
def Assumption1 {n : ℕ} (tlo thi : ℝ) (f : ℝ → ℝ) (v : Bundle n → ℝ → ℝ) : Prop :=
  ∀ b b' : Bundle n,
    SingleCrossingOn (fun t => virtualValue tlo thi f v b t - virtualValue tlo thi f v b' t)
        (typeSpace tlo thi) ∧
      MonotonicOn (fun t => v b t - v b' t) (typeSpace tlo thi)

/-- Part (ii) of Assumption 1 alone (arXiv:2502.07863v4, §3.1, p. 7, used by Lemma 1): for any
`b, b′ ∈ B`, `v(b, t) − v(b′, t)` is monotonic in `t`. -/
def Assumption1ii {n : ℕ} (tlo thi : ℝ) (v : Bundle n → ℝ → ℝ) : Prop :=
  ∀ b b' : Bundle n, MonotonicOn (fun t => v b t - v b' t) (typeSpace tlo thi)

/-- **Assumption 2** (SCD⋆; arXiv:2502.07863v4, §3.2, p. 9). For any `a, a′ ∈ ∆(B)`,
`ϕ(a, t) − ϕ(a′, t)` is single-crossing in `t`. -/
def Assumption2 {n : ℕ} (tlo thi : ℝ) (f : ℝ → ℝ) (v : Bundle n → ℝ → ℝ) : Prop :=
  ∀ a ∈ stdSimplex ℝ (Bundle n), ∀ a' ∈ stdSimplex ℝ (Bundle n),
    SingleCrossingOn
      (fun t => lotteryVirtualValue tlo thi f v a t - lotteryVirtualValue tlo thi f v a' t)
      (typeSpace tlo thi)

/-- **Assumption 3** (MD⋆; arXiv:2502.07863v4, §3.3, p. 13). For any `a, a′ ∈ ∆(B)`,
`ϕ(a, t) − ϕ(a′, t)` is monotonic in `t`. -/
def Assumption3 {n : ℕ} (tlo thi : ℝ) (f : ℝ → ℝ) (v : Bundle n → ℝ → ℝ) : Prop :=
  ∀ a ∈ stdSimplex ℝ (Bundle n), ∀ a' ∈ stdSimplex ℝ (Bundle n),
    MonotonicOn
      (fun t => lotteryVirtualValue tlo thi f v a t - lotteryVirtualValue tlo thi f v a' t)
      (typeSpace tlo thi)

/-- **Assumption 4** (arXiv:2502.07863v4, Online Appendix I, OA p. 10): `ϕ` is increasing in `t`,
i.e. `ϕ(b, ·)` is (weakly) increasing on `T` for every bundle `b`. -/
def Assumption4 {n : ℕ} (tlo thi : ℝ) (f : ℝ → ℝ) (v : Bundle n → ℝ → ℝ) : Prop :=
  ∀ b : Bundle n, MonotoneOn (virtualValue tlo thi f v b) (typeSpace tlo thi)

/-- **Assumption 5** (arXiv:2502.07863v4, Online Appendix I, OA p. 10): for all `b₁, b₂ ∈ B`, if
`ϕ(b₁, t) ≥ ϕ(b₂, t)` for all `t`, then `ϕ_t(b₁, t) ≤ ϕ_t(b₂, t)` for all `t`, "i.e.,
`ϕ(b₁, t) − ϕ(b₂, t)` is nonincreasing".

**Formalization Note** The printed "i.e." form is used: `ϕ(b₁, ·) − ϕ(b₂, ·)` is nonincreasing on `T`
(no differentiability of `ϕ` is needed; for differentiable `ϕ` it is the derivative form). -/
def Assumption5 {n : ℕ} (tlo thi : ℝ) (f : ℝ → ℝ) (v : Bundle n → ℝ → ℝ) : Prop :=
  ∀ b1 b2 : Bundle n,
    (∀ t ∈ typeSpace tlo thi, virtualValue tlo thi f v b2 t ≤ virtualValue tlo thi f v b1 t) →
      AntitoneOn (fun t => virtualValue tlo thi f v b1 t - virtualValue tlo thi f v b2 t)
        (typeSpace tlo thi)

end ConstructiveBundling


