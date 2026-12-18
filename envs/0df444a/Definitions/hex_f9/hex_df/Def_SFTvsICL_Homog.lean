-- Prove2me | Definitions.hex_f9.hex_df.Def_SFTvsICL_Homog
-- name    : SFTvsICL_Homog
-- status  : Definition
-- author  : @Iris Ye
-- created : 2026-12-17T22:01:26.745545+00:00
-- url     : https://prove2.me/theorems/f9dff755-37f3-5bbc-8229-735f939d2516
-- title:
--   Homogeneous and two-type users: errors (4.2), Φ_a, N_a, H*_a, ψ, H*_sep, e, f, g, H̄, weak monotonicity
-- statement:
--   Sections 4.2–4.3 (pp. 16–24) and Appendix D.3 (pp. 52–53). Throughout, $\alpha=1$ and $h(R)=R^2$.
--
--   * Errors (4.2): $E_{\rm ICL}(N)=2\tilde\sigma^2r/(N+2\tilde\sigma^2/\zeta)+(d-r)\tau$ and $E_{\rm SFT}(N)=2\tilde\sigma^2d/N$. At $N=0$, $E_{\rm SFT}(0)$ is the limit: $+\infty$ if $\tilde\sigma^2d>0$, and $0$ otherwise.
--   * $\Phi_a(H)=\inf_{N\ge0}\{E_a(N)+R_aNH\}$. `IsOptN` says $N$ is a minimizer, i.e. $N\in N_a(H)$.
--   * $\psi=\Phi_{\rm SFT}-\Phi_{\rm ICL}$. `IsSepRoot` says $H>0$ and $\psi(H)=0$, i.e. $H=H^*_{\rm sep}$.
--   * `IsWithinFixedPt`: $H=(R_aN)^2+p$ for some $N\in N_a(H)$, i.e. $H=H^*_a$.
--   * The homogeneous game `homGame` has one type with $T(t)=1$. `IsEqCong t R_ICL R_SFT p R` says $R$ is the congestion level of some equilibrium of it.
--   * Weak monotonicity of the equilibrium level in a parameter (p. 19): `EqIncreasingOn` and `EqDecreasingOn` compare every pair of equilibria. `EqNonconstantOn` says two points have different levels.
--   * Setters `setR`, `setSigt`, `setPiv` change one coordinate of a type.
--   * Two types, `twoGame`: $T(t_1)=q$, $T(t_2)=1-q$.
--   * The aggregate demands of Theorem D.4:
--     * $e(H)=q\sqrt{2\tilde\sigma_1^2d_1R_{\rm SFT}/H}+(1-q)\sqrt{2\tilde\sigma_2^2d_2R_{\rm SFT}/H}$;
--     * $f(H)=q\sqrt{2\tilde\sigma_1^2d_1R_{\rm SFT}/H}+(1-q)\max\{0,\sqrt{2\tilde\sigma_2^2r_2R_{\rm ICL}/H}-2\tilde\sigma_2^2R_{\rm ICL}/\zeta_2\}$;
--     * $g(H)$ is the same with ICL for both types.
--   * $\bar H(\tilde\sigma)=r\zeta^2/(2R_{\rm ICL}\tilde\sigma^2)$.
--   * `IsUniqueRootSq φ p H₀`: $H_0$ is the unique positive root of $H=\varphi(H)^2+p$.
--   * `EqHIs G p H₀`: an equilibrium exists, and every equilibrium has $p+R^{*2}=H_0$.
-- source:
--   Fengzhuo Zhang, Zhuoran Yang and Dirk Bergemann, Supervised Fine-Tuning vs. In-Context Learning: An Equilibrium Analysis of LLM Personalization under Congestion, arXiv:2607.14371v1, Section 4.2 (pp. 16–19, (4.2)), Section 4.3 (pp. 22–23), Theorem D.4 (pp. 52–53), Proposition F.3 (p. 64)

import Mathlib
import Definitions.hex_bc.hex_84.Def_SFTvsICL_Model41

/-!
# Homogeneous and two-type users: the errors (4.2) (Sections 4.2 and 4.3)

Zhang, Yang and Bergemann, arXiv:2607.14371v1, Section 4.2 (pp. 16–19: (4.2), α = 1,
`h(R) = R²`, `Φ_a`, `N_a`, `H*_a`, `ψ`, `H*_sep`, the monotonicity convention of p. 19) and
Section 4.3 (pp. 22–23: two types, `e, f, g`, anchoring), Appendix D.3 (pp. 52–53).

Conventions.
* A type is a `UserType` `(d, r, σ̄, σ̃, m, π, τ)`; `ζ = τ + 2σ̄²/π + m²`.
* The errors (4.2) with `α = 1`: `E_ICL(N) = 2σ̃²r/(N + 2σ̃²/ζ) + (d − r)τ` and
  `E_SFT(N) = 2σ̃²d/N`, with `E_SFT(0) = lim_{N↓0} E_SFT(N)`, i.e. `+∞` if `σ̃²d > 0` and `0` if
  `σ̃²d = 0`.
* `Φ_a(H) = inf_{N ≥ 0} {E_a(N) + R_a N H}` is an extended-real infimum; `N_a(H)` is the argmin,
  encoded by the predicate `IsOptN … N` ("`N` is a minimizer").
* The equilibrium congestion level `R*` of the game is the relation `IsEqCong … R` ("there is a
  policy `π` with `(π, R)` an equilibrium"); comparative statics are stated for every pair of
  equilibria, with the weak monotonicity convention of p. 19 (`EqIncreasingOn`).
-/

namespace SFTvsICL

open MeasureTheory ProbabilityTheory
open scoped ENNReal NNReal

namespace UserType
/-- The type `(d, r, σ̄, σ̃, m, π, τ)`. -/
def mk' (d r sigbar sigt m piv tau : ℝ) : UserType := (d, r, sigbar, sigt, m, piv, tau)
/-- `t` with `r` replaced by `x`. -/
def setR (t : UserType) (x : ℝ) : UserType := mk' t.d x t.sigbar t.sigt t.m t.piv t.tau
/-- `t` with `σ̃` replaced by `x`. -/
def setSigt (t : UserType) (x : ℝ) : UserType := mk' t.d t.r t.sigbar x t.m t.piv t.tau
/-- `t` with `π` replaced by `x`. -/
def setPiv (t : UserType) (x : ℝ) : UserType := mk' t.d t.r t.sigbar t.sigt t.m x t.tau
end UserType

/-- The simplified errors (4.2) with `α = 1` (p. 17). -/
noncomputable def err42 (t : UserType) : Alg → ℝ≥0 → EReal
  | .ICL, N =>
    ((2 * t.sigt ^ 2 * t.r / ((N : ℝ) + 2 * t.sigt ^ 2 / t.zeta) + (t.d - t.r) * t.tau : ℝ) : EReal)
  | .SFT, N =>
    if N = 0 then (if 0 < t.sigt ^ 2 * t.d then ⊤ else 0)
    else ((2 * t.sigt ^ 2 * t.d / (N : ℝ) : ℝ) : EReal)

/-- The single-algorithm cost `E_a(N) + R_a N H` (p. 17). -/
noncomputable def cost42 (t : UserType) (RI RS : ℝ) (a : Alg) (H : ℝ) (N : ℝ≥0) : EReal :=
  err42 t a N + ((rates RI RS a * (N : ℝ) * H : ℝ) : EReal)

/-- `N ∈ N_a(H) = argmin_{N ≥ 0} {E_a(N) + R_a N H}` (p. 17, p. 22). -/
def IsOptN (t : UserType) (RI RS : ℝ) (a : Alg) (H : ℝ) (N : ℝ≥0) : Prop :=
  ∀ N' : ℝ≥0, cost42 t RI RS a H N ≤ cost42 t RI RS a H N'

/-- `Φ_a(H) = min_{N ≥ 0} {E_a(N) + R_a N H}` (p. 17), as an extended-real infimum. -/
noncomputable def Phi (t : UserType) (RI RS : ℝ) (a : Alg) (H : ℝ) : EReal :=
  ⨅ N : ℝ≥0, cost42 t RI RS a H N

/-- `ψ(H) = Φ_SFT(H) − Φ_ICL(H)` (p. 17). -/
noncomputable def psi (t : UserType) (RI RS : ℝ) (H : ℝ) : EReal :=
  Phi t RI RS .SFT H - Phi t RI RS .ICL H

/-- `H` is a (positive) root of `ψ`, i.e. `H = H*_sep` (p. 17). -/
def IsSepRoot (t : UserType) (RI RS : ℝ) (H : ℝ) : Prop := 0 < H ∧ psi t RI RS H = 0

/-- `H` is a within-algorithm fixed point `H = h̄(R_a N_a(H), p) = (R_a N_a(H))² + p` (p. 17). -/
def IsWithinFixedPt (t : UserType) (RI RS p : ℝ) (a : Alg) (H : ℝ) : Prop :=
  ∃ N : ℝ≥0, IsOptN t RI RS a H N ∧ H = (rates RI RS a * (N : ℝ)) ^ 2 + p

/-- The quadratic congestion function `h(R) = R²` of Sections 4.2–4.3. -/
def hSq (R : ℝ≥0) : ℝ := (R : ℝ) ^ 2

/-- The homogeneous-user game (Section 4.2): one type `t` with `T(t) = 1`, errors (4.2),
`α = 1`, `h(R) = R²`, both algorithms offered. -/
noncomputable def homGame (t : UserType) (RI RS p : ℝ) : LSCG Unit where
  err := fun _ => err42 t
  rate := rates RI RS
  price := p
  cong := hSq
  typeDist := Measure.dirac ()
  menu := Set.univ

/-- `R` is an equilibrium congestion level of the homogeneous game. -/
def IsEqCong (t : UserType) (RI RS p : ℝ) (R : ℝ≥0) : Prop :=
  ∃ π : Kernel Unit Action, (homGame t RI RS p).IsEquilibrium π R

/-- The equilibrium congestion level `R*(x)` of a family of games is increasing (weakly, p. 19)
in `x` on `s`: for `x ≤ y` in `s`, every equilibrium level at `x` is at most every equilibrium level
at `y`. -/
def EqIncreasingOn (E : ℝ → ℝ≥0 → Prop) (s : Set ℝ) : Prop :=
  ∀ x ∈ s, ∀ y ∈ s, x ≤ y → ∀ Rx Ry, E x Rx → E y Ry → Rx ≤ Ry

/-- The equilibrium congestion level is decreasing (weakly, p. 19) in `x` on `s`. -/
def EqDecreasingOn (E : ℝ → ℝ≥0 → Prop) (s : Set ℝ) : Prop :=
  ∀ x ∈ s, ∀ y ∈ s, x ≤ y → ∀ Rx Ry, E x Rx → E y Ry → Ry ≤ Rx

/-- The equilibrium congestion level is not constant on `s`: two points of `s` have different
equilibrium levels. -/
def EqNonconstantOn (E : ℝ → ℝ≥0 → Prop) (s : Set ℝ) : Prop :=
  ∃ x ∈ s, ∃ y ∈ s, ∃ Rx Ry, E x Rx ∧ E y Ry ∧ Rx ≠ Ry

/-! ### Two types (Section 4.3) -/

/-- The two-type game (Section 4.3): types `t₁, t₂` (indices `0, 1`) with `T(t₁) = q`,
`T(t₂) = 1 − q`, errors (4.2), `α = 1`, `h(R) = R²`. -/
noncomputable def twoGame (t1 t2 : UserType) (q RI RS p : ℝ) : LSCG (Fin 2) where
  err := fun i => err42 (![t1, t2] i)
  rate := rates RI RS
  price := p
  cong := hSq
  typeDist := ENNReal.ofReal q • Measure.dirac 0 + ENNReal.ofReal (1 - q) • Measure.dirac 1
  menu := Set.univ

/-- `e(H)`: aggregate demand when all users adopt SFT (Theorem D.4, p. 52). -/
noncomputable def eFun (t1 t2 : UserType) (q RS : ℝ) (H : ℝ) : ℝ :=
  q * Real.sqrt (2 * t1.sigt ^ 2 * t1.d * RS / H) + (1 - q) * Real.sqrt (2 * t2.sigt ^ 2 * t2.d * RS / H)

/-- `f(H)`: aggregate demand when type 1 adopts SFT and type 2 adopts ICL (p. 52). -/
noncomputable def fFun (t1 t2 : UserType) (q RI RS : ℝ) (H : ℝ) : ℝ :=
  q * Real.sqrt (2 * t1.sigt ^ 2 * t1.d * RS / H) +
    (1 - q) * max 0 (Real.sqrt (2 * t2.sigt ^ 2 * t2.r * RI / H) - 2 * t2.sigt ^ 2 * RI / t2.zeta)

/-- `g(H)`: aggregate demand when all users adopt ICL (p. 53). -/
noncomputable def gFun (t1 t2 : UserType) (q RI : ℝ) (H : ℝ) : ℝ :=
  q * max 0 (Real.sqrt (2 * t1.sigt ^ 2 * t1.r * RI / H) - 2 * t1.sigt ^ 2 * RI / t1.zeta) +
    (1 - q) * max 0 (Real.sqrt (2 * t2.sigt ^ 2 * t2.r * RI / H) - 2 * t2.sigt ^ 2 * RI / t2.zeta)

/-- `H̄(σ̃) = rζ²/(2 R_ICL σ̃²)` (Proposition F.3, p. 64). -/
noncomputable def Hbar (t : UserType) (RI : ℝ) : ℝ := t.r * t.zeta ^ 2 / (2 * RI * t.sigt ^ 2)

/-- `H₀` is the unique positive root of `H = φ(H)² + p`. -/
def IsUniqueRootSq (φ : ℝ → ℝ) (p H0 : ℝ) : Prop :=
  0 < H0 ∧ H0 = φ H0 ^ 2 + p ∧ ∀ H, 0 < H → H = φ H ^ 2 + p → H = H0

/-- The equilibrium of the game `G` (with price `p`) has `H* = p + h(R*) = p + R*² = H₀`: an
equilibrium exists, and every equilibrium `(π, R)` has `p + R² = H₀` (so `R = √(H₀ − p)`). -/
def EqHIs {Θ : Type*} [MeasurableSpace Θ] (G : LSCG Θ) (p H0 : ℝ) : Prop :=
  (∃ π R, G.IsEquilibrium π R) ∧ ∀ π R, G.IsEquilibrium π R → p + (R : ℝ) ^ 2 = H0

end SFTvsICL


