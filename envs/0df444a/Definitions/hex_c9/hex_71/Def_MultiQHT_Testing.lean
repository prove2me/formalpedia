-- Prove2me | Definitions.hex_c9.hex_71.Def_MultiQHT_Testing
-- name    : MultiQHT_Testing
-- status  : Definition
-- author  : @Iris Ye
-- created : 2026-12-08T05:04:54.889517+00:00
-- url     : https://prove2.me/theorems/c971d1b5-5244-5b22-95fc-94fe3dbe23f4
-- title:
--   Optimal type-I/II errors (106)–(107), classical type-I error, hypothesis testing divergence (138), Φ⁻¹ and V(ρ‖σ) of Proposition 6.7
-- statement:
--   1. **(106).** $\mathrm{Err}^{(I)}_\mu(\rho\|\sigma)=\inf_{0\le T\le\mathbf1}\{\operatorname{Tr}[\rho(\mathbf1-T)]:\operatorname{Tr}[\sigma T]\le\mu\}$.
--   2. **(107).** $\mathrm{Err}^{(II)}_\varepsilon(\rho\|\sigma)=\inf_{0\le T\le\mathbf1}\{\operatorname{Tr}[\sigma T]:\operatorname{Tr}[\rho(\mathbf1-T)]\le\varepsilon\}$.
--   3. **Classical (106).** For $P,Q$ on a countable set, with randomized tests $T:X\to[0,1]$: $\mathrm{Err}^{(I)}_\mu(P\|Q)=\inf\{\sum_xP(x)(1-T(x)):\sum_xQ(x)T(x)\le\mu\}$. This is (106) for the commuting diagonal operators $P,Q$.
--   4. **(138).** $D^\varepsilon_H(\rho\|\sigma)=-\log\mathrm{Err}^{(II)}_\varepsilon(\rho\|\sigma)\in(-\infty,+\infty]$.
--   5. **Proposition 6.7.** $\Phi(u)=\int_{-\infty}^u(2\pi)^{-1/2}e^{-t^2/2}dt$ and $\Phi^{-1}(\varepsilon)=\sup\{u:\Phi(u)\le\varepsilon\}$.
--   6. **Proposition 6.7.** $V(\rho\|\sigma)=\operatorname{Tr}[\rho(\log\rho-\log\sigma)^2]-D(\rho\|\sigma)^2$. Both terms are computed through the Nussbaum–Szkoła expansion $\sum_xP(x)(\log P(x)-\log Q(x))^k$.
--
--   **Formalization Note** All infima are over nonempty sets bounded below by $0$ ($T=0$ is feasible for $\mu\ge0$).
-- source:
--   arXiv:2606.06246v1, (106)-(107), p. 15; (138) and Proposition 6.7, p. 17

import Mathlib
import Definitions.hex_2a.hex_00.Def_QAlgorithms_Papers_Independent_Next46_P02
import Definitions.hex_a8.hex_bc.Def_MultiQHT_Divergences

open QAlgorithms.Papers.Independent.Next46.P02
open scoped ENNReal

/-!
Asymmetric hypothesis testing for H.-C. Cheng and P.-C. Liu, *Multiple Quantum Hypothesis
Testing: One-Shot Pairwise Bounds and Sharp Asymptotics*, arXiv:2606.06246v1, Section 6
(pp. 15–17): the optimal type-I and type-II errors (106)–(107) (quantum and classical), the
hypothesis testing divergence (138), the inverse normal cdf and the relative entropy variance of
Proposition 6.7.
-/

noncomputable section

namespace MultiQHT

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℂ E] [CompleteSpace E]

/-- (106): `Err^{(I)}_μ(ρ‖σ) = inf_{0 ≤ T ≤ 1} {Tr[ρ(1 − T)] : Tr[σ T] ≤ μ}`. For `μ ≥ 0` the set is
nonempty (`T = 0`) and, for density operators, contained in `[0, 1]`. -/
def errI (μ : ℝ) (ρ σ : E →L[ℂ] E) : ℝ :=
  sInf {e : ℝ | ∃ T : E →L[ℂ] E, 0 ≤ T ∧ T ≤ 1 ∧ (basisOperatorTrace (σ * T)).re ≤ μ ∧
    e = (basisOperatorTrace (ρ * (1 - T))).re}

/-- (107): `Err^{(II)}_ε(ρ‖σ) = inf_{0 ≤ T ≤ 1} {Tr[σ T] : Tr[ρ(1 − T)] ≤ ε}`. -/
def errII (ε : ℝ) (ρ σ : E →L[ℂ] E) : ℝ :=
  sInf {e : ℝ | ∃ T : E →L[ℂ] E, 0 ≤ T ∧ T ≤ 1 ∧ (basisOperatorTrace (ρ * (1 - T))).re ≤ ε ∧
    e = (basisOperatorTrace (σ * T)).re}

/-- (106) for the commuting diagonal operators `P, Q` of a classical pair: tests `0 ≤ T ≤ 1` that
commute with `P, Q` are functions `T : X → [0, 1]` (randomized tests), and
`Err^{(I)}_μ(P‖Q) = inf {Σ_x P(x)(1 − T(x)) : Σ_x Q(x) T(x) ≤ μ}`. -/
def classicalErrI {X : Type*} (μ : ℝ) (P Q : X → ℝ) : ℝ :=
  sInf {e : ℝ | ∃ T : X → ℝ, (∀ x, 0 ≤ T x ∧ T x ≤ 1) ∧ ∑' x, Q x * T x ≤ μ ∧
    e = ∑' x, P x * (1 - T x)}

/-- (138): the hypothesis testing divergence `D^ε_H(ρ‖σ) = − log Err^{(II)}_ε(ρ‖σ)` (in `EReal`,
`+∞` if the type-II error vanishes). -/
def hypTestDiv (ε : ℝ) (ρ σ : E →L[ℂ] E) : EReal :=
  negLogE (errII ε ρ σ)

/-- The standard normal cdf `Φ(u) = ∫_{−∞}^u (2π)^{−1/2} e^{−t²/2} dt`. -/
def stdNormalCDF (u : ℝ) : ℝ :=
  ∫ t in Set.Iic u, 1 / Real.sqrt (2 * Real.pi) * Real.exp (-(t ^ 2) / 2)

/-- Proposition 6.7: `Φ⁻¹(ε) = sup {u : Φ(u) ≤ ε}` (a nonempty bounded-above set for
`ε ∈ (0, 1)`). -/
def stdNormalQuantile (ε : ℝ) : ℝ :=
  sSup {u : ℝ | stdNormalCDF u ≤ ε}

/-- `Tr[ρ(log ρ − log σ)²]` through the Nussbaum–Szkoła expansion
`Σ_{i,j} a_i |⟨u_i|v_j⟩|² (log a_i − log b_j)² = Σ_x P(x) (log P(x) − log Q(x))²`
(terms with `P(x) = 0` vanish). -/
def nsSecondMoment {X : Type*} (P Q : X → ℝ) : ℝ :=
  ∑' x, P x * (Real.log (P x) - Real.log (Q x)) ^ 2

/-- Proposition 6.7: the relative entropy variance `V(ρ‖σ) = Tr[ρ(log ρ − log σ)²] − D(ρ‖σ)²`, through
the Nussbaum–Szkoła expansions of both terms (`D(ρ‖σ) = D(P‖Q)`, finite in Proposition 6.7). -/
def relEntVar {X : Type*} (P Q : X → ℝ) : ℝ :=
  nsSecondMoment P Q - ((relEntNS P Q).toReal) ^ 2

end MultiQHT


