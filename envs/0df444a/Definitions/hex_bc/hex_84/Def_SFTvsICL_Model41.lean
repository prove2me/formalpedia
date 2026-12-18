-- Prove2me | Definitions.hex_bc.hex_84.Def_SFTvsICL_Model41
-- name    : SFTvsICL_Model41
-- status  : Definition
-- author  : @Iris Ye
-- created : 2026-12-17T22:00:38.032383+00:00
-- url     : https://prove2.me/theorems/bc844ce3-09c9-5f10-a81f-9ff3fb83096b
-- title:
--   User types and errors (4.1); single-algorithm optima; Assumption 5.4; Stackelberg equilibrium (Definition 5.1); full and ICL games
-- statement:
--   Section 4.1 (pp. 15–16) and Section 5 (pp. 25–27).
--
--   * A user type is $t=(d,r,\bar\sigma,\tilde\sigma,m,\pi,\tau)\in\mathbb R^7$, and $\zeta=\tau+2\bar\sigma^2/\pi+m^2$.
--   * A feasible type has $0<d$, $0\le r\le d$, $\bar\sigma\ge0$, $\tilde\sigma>0$ and $m,\pi,\tau>0$.
--   * A type space (`IsTypeSpace S T`) is a compact set $S$ of feasible types and a probability measure $T$ with $T(S^c)=0$.
--   * Errors (4.1) with $s=\tilde N^\alpha$:
--   $$E_{\rm ICL}(t,\tilde N)=\frac{r\tilde\sigma^2(2\bar\sigma^4\tilde N^\alpha+\tilde\sigma^2\pi^2\zeta)}{(\bar\sigma^2\tilde N^\alpha+\tilde\sigma^2\pi)^2}+(d-r)\tau,\qquad E_{\rm SFT}(t,\tilde N)=\frac{2r\tilde\sigma^2\zeta}{\tilde N^\alpha\zeta+2\tilde\sigma^2}+\frac{2(d-r)\tilde\sigma^2}{\tilde N^\alpha},$$
--     with $E_{\rm SFT}(t,0)=+\infty$ when $d>r$.
--   * `game41 α T R_ICL R_SFT p h menu` is the LSCG with these errors; the full game has menu $\mathcal A$ and the ICL game has menu $\{\mathrm{ICL}\}$.
--   * `IsOptN41`: $N$ is a minimizer of $E_a(t,N)+R_aHN$ over $N\ge0$, i.e. $N\in N_a(t,H)$.
--   * Assumption 5.4: $R_{\rm SFT}\ge R_{\rm ICL}\sup_t(r\beta(t)/(d-r))^{1/\alpha}$ with $\beta(t)=1+\pi(\tau+m^2)/\bar\sigma^2$. This is stated for every type ($d>r$ and $\bar\sigma>0$ make every term finite).
--   * Definition 5.1: $(p^*,\pi^*,R^*)$ is a Stackelberg equilibrium if
--     * $p^*>0$;
--     * $(\pi^*,R^*)$ is an equilibrium at $p^*$;
--     * every equilibrium $(\pi,R)$ at every price $p>0$ has $(p-1)R\le(p^*-1)R^*$, i.e. $p^*$ maximizes $I(p)=(p-1)R^*(p)$.
-- source:
--   Fengzhuo Zhang, Zhuoran Yang and Dirk Bergemann, Supervised Fine-Tuning vs. In-Context Learning: An Equilibrium Analysis of LLM Personalization under Congestion, arXiv:2607.14371v1, Section 4.1 (pp. 15–16, (4.1)), Section 5 (pp. 25–27, Definition 5.1, Assumption 5.4), Appendix E.2 (p. 56)

import Mathlib
import Definitions.hex_b6.hex_26.Def_SFTvsICL_Game

/-!
# User types, the errors (4.1), and the Stackelberg game (Sections 4.1 and 5)

Zhang, Yang and Bergemann, arXiv:2607.14371v1, Section 4.1 (pp. 15–16, (4.1)), Section 5
(pp. 25–27, Definition 5.1, Assumption 5.4, the full and the ICL game), Appendix E.2 (p. 56).

Conventions.
* A user type is `t = (d, r, σ̄, σ̃, m, π, τ) ∈ ℝ⁷` (p. 15). The dimensions `d, r` are real
  parameters; a type space of integer dimensions is a special case.
* "Feasible" (p. 15) is read as: `0 < d`, `0 ≤ r ≤ d`, `σ̄ ≥ 0`, `σ̃ > 0`, and `m, π, τ > 0`
  (Assumption 3.5, p. 13; `σ̃ > 0` as the personalization noise level of (2.3)).
* `E_SFT(t, 0) = +∞` when `d > r` (p. 17: `lim_{Ñ↓0} E_SFT(Ñ) = +∞`); when `d = r` the term
  `2(d − r)σ̃²/Ñ^α` vanishes identically and `E_SFT(t, 0) = rζ`.
-/

namespace SFTvsICL

open MeasureTheory ProbabilityTheory
open scoped ENNReal NNReal

/-- A user type `t = (d, r, σ̄, σ̃, m, π, τ)` (Section 4.1, p. 15). -/
abbrev UserType := ℝ × ℝ × ℝ × ℝ × ℝ × ℝ × ℝ

namespace UserType
/-- task dimension `d` -/
def d (t : UserType) : ℝ := t.1
/-- pretraining coverage `r` -/
def r (t : UserType) : ℝ := t.2.1
/-- effective pretraining noise `σ̄` -/
def sigbar (t : UserType) : ℝ := t.2.2.1
/-- personalization noise `σ̃` -/
def sigt (t : UserType) : ℝ := t.2.2.2.1
/-- task mismatch `m` -/
def m (t : UserType) : ℝ := t.2.2.2.2.1
/-- pretraining precision `π` -/
def piv (t : UserType) : ℝ := t.2.2.2.2.2.1
/-- task variance `τ` -/
def tau (t : UserType) : ℝ := t.2.2.2.2.2.2
/-- `ζ = τ + 2σ̄²/π + m²` (p. 16). -/
noncomputable def zeta (t : UserType) : ℝ := t.tau + 2 * t.sigbar ^ 2 / t.piv + t.m ^ 2
end UserType

/-- Feasible user types (p. 15, with Assumption 3.5). -/
def IsFeasibleType (t : UserType) : Prop :=
  0 < t.d ∧ 0 ≤ t.r ∧ t.r ≤ t.d ∧ 0 ≤ t.sigbar ∧ 0 < t.sigt ∧ 0 < t.m ∧ 0 < t.piv ∧ 0 < t.tau

/-- A type space (p. 8, p. 15): a compact set `S` of feasible types carrying the type
distribution `T`, a probability measure (on the Borel σ-algebra) with `T(Sᶜ) = 0`. -/
def IsTypeSpace (S : Set UserType) (T : Measure UserType) : Prop :=
  IsCompact S ∧ (∀ t ∈ S, IsFeasibleType t) ∧ IsProbabilityMeasure T ∧ T Sᶜ = 0

/-- The errors (4.1) with `s = Ñ^α`:
`E_ICL(t, Ñ) = r σ̃² (2σ̄⁴Ñ^α + σ̃²π²ζ)/(σ̄²Ñ^α + σ̃²π)² + (d − r)τ`,
`E_SFT(t, Ñ) = 2rσ̃²ζ/(Ñ^α ζ + 2σ̃²) + 2(d − r)σ̃²/Ñ^α` (`+∞` at `Ñ = 0` when `d > r`). -/
noncomputable def err41 (α : ℝ) (t : UserType) : Alg → ℝ≥0 → EReal
  | .ICL, N =>
    ((t.r * t.sigt ^ 2 * (2 * t.sigbar ^ 4 * (N : ℝ) ^ α + t.sigt ^ 2 * t.piv ^ 2 * t.zeta) /
      (t.sigbar ^ 2 * (N : ℝ) ^ α + t.sigt ^ 2 * t.piv) ^ 2 + (t.d - t.r) * t.tau : ℝ) : EReal)
  | .SFT, N =>
    if N = 0 ∧ t.r < t.d then ⊤ else
    ((2 * t.r * t.sigt ^ 2 * t.zeta / ((N : ℝ) ^ α * t.zeta + 2 * t.sigt ^ 2) +
      2 * (t.d - t.r) * t.sigt ^ 2 / (N : ℝ) ^ α : ℝ) : EReal)

/-- Per-sample resource rates: `R_ICL`, `R_SFT`. -/
def rates (RI RS : ℝ) : Alg → ℝ
  | .ICL => RI
  | .SFT => RS

/-- The LSCG of Section 4.1 with errors (4.1), type distribution `T`, rates `R_ICL, R_SFT`,
price `p`, congestion `h`, and the offered algorithms `menu`. -/
noncomputable def game41 (α : ℝ) (T : Measure UserType) (RI RS p : ℝ) (h : ℝ≥0 → ℝ)
    (menu : Set Alg) : LSCG UserType where
  err := err41 α
  rate := rates RI RS
  price := p
  cong := h
  typeDist := T
  menu := menu

/-- `Ñ` minimizes the single-algorithm cost `E_a(t, Ñ) + R_a Ñ H` over `Ñ ≥ 0`, i.e.
`Ñ ∈ N_a(t, H) = argmin_{N ≥ 0} {E_a(t, N) + R_a H N}` (Appendix E.2, p. 56). -/
def IsOptN41 (α : ℝ) (t : UserType) (RI RS : ℝ) (a : Alg) (H : ℝ) (N : ℝ≥0) : Prop :=
  ∀ N' : ℝ≥0, err41 α t a N + ((rates RI RS a * (N : ℝ) * H : ℝ) : EReal) ≤
    err41 α t a N' + ((rates RI RS a * (N' : ℝ) * H : ℝ) : EReal)

/-- `β(t) = 1 + π(τ + m²)/σ̄²` (Assumption 5.4, p. 26). -/
noncomputable def beta54 (t : UserType) : ℝ := 1 + t.piv * (t.tau + t.m ^ 2) / t.sigbar ^ 2

/-- Assumption 5.4 (p. 26): `R_SFT ≥ R_ICL · sup_{t ∈ T} (r β(t)/(d − r))^{1/α}`. The supremum is
finite only if `d > r` and `σ̄ > 0` on `T` (otherwise a term is `+∞`); the inequality with the
supremum is the inequality for every `t ∈ T`. -/
def Assumption54 (α : ℝ) (S : Set UserType) (RI RS : ℝ) : Prop :=
  ∀ t ∈ S, 0 < t.sigbar ∧ t.r < t.d ∧
    RI * (t.r * beta54 t / (t.d - t.r)) ^ (1 / α) ≤ RS

/-- Definition 5.1 (p. 25): `(p*, π*, R*)` is a Stackelberg equilibrium of the family of games
`G p` indexed by the price: `p* > 0`, `(π*, R*)` is an equilibrium of `G p*` (follower
equilibrium), and `p*` maximizes the profit `I(p) = (p − 1) R*(p)` over `p > 0`, where `R*(p)` is
the equilibrium congestion of `G p` (leader optimality). -/
def IsStackelbergEq {Θ : Type*} [MeasurableSpace Θ] (G : ℝ → LSCG Θ) (pstar : ℝ)
    (π : Kernel Θ Action) (R : ℝ≥0) : Prop :=
  0 < pstar ∧ (G pstar).IsEquilibrium π R ∧
    ∀ p : ℝ, 0 < p → ∀ (π' : Kernel Θ Action) (R' : ℝ≥0), (G p).IsEquilibrium π' R' →
      (p - 1) * (R' : ℝ) ≤ (pstar - 1) * (R : ℝ)

end SFTvsICL


