-- Prove2me | Definitions.hex_df.hex_eb.Def_LatticeTrotter_TimeDependent
-- name    : LatticeTrotter_TimeDependent
-- status  : Definition
-- author  : @Iris Ye
-- created : 2026-12-08T09:02:16.36754+00:00
-- url     : https://prove2.me/theorems/dfeb14f8-5990-516d-a144-f99104c26014
-- title:
--   Time-ordered exponential $\mathscr E_{\mathcal T}$, $\mathscr T_j$, time-dependent canonical formulas, $\mathscr R_{\mathcal T}$, $\mathscr I_{\mathcal T,L/R}$, $\mathscr T_{\mathcal T}$
-- statement:
--   $H(t)=A(t)+B(t)$ with $A,B:\mathbb R\to$ `Matrix ι ι ℂ`.
--
--   - `timeOrderedExp H t` $=\mathscr E_{\mathcal T}(t)=\exp_{\mathcal T}(-i\int_0^tdv\,H(v))$, the evolution from $0$ to $t$: $V(t,0)$ for a propagator $V$ of $H$ (published `ExpProductFormula.IsPropagator`: $V(t_1,t_1)=I$, $\partial_{t_2}V(t_2,t_1)=-iH(t_2)V(t_2,t_1)$). For continuous $H$ the propagator exists and is unique, so this is the paper's $\mathscr E_{\mathcal T}$.
--   - `Tj H j`: $\mathscr T_0=I$, $\mathscr T_j(t)=\mathscr T_{j-1}(t)(-iH(t))+\frac{d}{dt}\mathscr T_{j-1}(t)$ (Eqs. (62), (81)).
--   - A time-dependent canonical formula `F : TDFormula` (Eq. (69)/(93)) has real $a_k,b_k,\alpha_k,\beta_k$, stages $\mathscr S_{\mathcal T,k}(t)=e^{-itb_kB(t\beta_k)}e^{-ita_kA(t\alpha_k)}$, partial products $P_k=\mathscr S_{\mathcal T,k}\cdots\mathscr S_{\mathcal T,1}$ and `F.eval A B` $=\mathscr S_{\mathcal T}=P_s$. `F.HasOrderFor A B p`: $\mathscr S_{\mathcal T}(t)=\mathscr E_{\mathcal T}(t)+O(t^{p+1})$ as $t\to0$ (Eq. (70)).
--   - `F.RT A B t` $=\mathscr R_{\mathcal T}(t)=\mathscr S_{\mathcal T}'(t)-[-iH(t)]\mathscr S_{\mathcal T}(t)$ (Eq. (90)).
--   - `F.GA A k x` $=-ixa_kA(x\alpha_k)$, `F.GB B k x` $=-ixb_kB(x\beta_k)$; `ITL G x` $=\int_0^1dy\,e^{yG(x)}G'(x)e^{-yG(x)}$ and `ITR G x` $=\int_0^1dy\,e^{-yG(x)}G'(x)e^{yG(x)}$ (Eq. (88)/(96)).
--   - `F.TT A B τ` $=\sum_{j=1}^s\big(P_{j-1}(\tau)^\dagger\mathscr I_{\mathcal T,R}(G^A_j,\tau)P_{j-1}(\tau)+P_j(\tau)^\dagger\mathscr I_{\mathcal T,L}(G^B_j,\tau)P_j(\tau)\big)+P_s(\tau)^\dagger[iH(\tau)]P_s(\tau)$: Eq. (95) **with `+` before the $\mathscr I_{\mathcal T,L}$ term** (the derivation (90)-(91) has `+`; the printed `−` is a typo) and $\tau$ for the printed $t$. See Theorem 4.
-- source:
--   arXiv:1901.00564v2, Supplementary Material Eqs. (59)-(62), p. S10 (PDF 17); Eqs. (69)-(70), (81), pp. S11-S12 (PDF 18-19); Eqs. (88), (90)-(96), pp. S13-S15 (PDF 20-22)

import Mathlib
import Definitions.hex_f4.hex_47.Def_LatticeTrotter_Basic
import Definitions.hex_a5.hex_2d.Def_ExpProductFormula_TimeOrdered

set_option autoImplicit false

open scoped Matrix Matrix.Norms.L2Operator

/-!
# Time-dependent product formulas: `E_T`, `T_j`, canonical formulas, `R_T`, `I_{T,L/R}`, `T_T`

Childs and Su, arXiv:1901.00564v2, Supplementary Material Section V: Eqs. (59)-(62), p. S10
(PDF 17); Eqs. (69)-(70) and (81), pp. S11-S12 (PDF 18-19); Eqs. (88), (90)-(96), pp. S13-S15
(PDF 20-22).

`H(t) = A(t) + B(t)` with `A, B : ℝ → Matrix ι ι ℂ`. The time-ordered exponential
`E_T(t) = exp_T(−i∫_0^t H(v) dv)` is the evolution from time `0` to time `t`, i.e. the solution of
`E_T'(t) = −iH(t)E_T(t)`, `E_T(0) = I`. It is obtained from the published two-time propagator
`ExpProductFormula.IsPropagator` (Hatano–Suzuki mission): `IsPropagator H V` says
`V t₁ t₁ = I` and `∂_{t₂} V(t₂, t₁) = −iH(t₂) V(t₂, t₁)`; `E_T(t) = V(t, 0)`.
-/

noncomputable section

namespace LatticeTrotter

open NormedSpace
open scoped Classical

variable {ι : Type} [Fintype ι] [DecidableEq ι]

/-- The time-ordered exponential `E_T(t) = exp_T(−i∫_0^t dv H(v)) = V(t, 0)` for a propagator `V`
of `H` (Eqs. (59)-(60)). For continuous `H` the propagator exists and is unique (linear ODE with
continuous coefficients), so the choice is immaterial; the junk value `0` (no propagator) never
occurs for the smooth Hamiltonians of this mission. -/
def timeOrderedExp (H : ℝ → Matrix ι ι ℂ) (t : ℝ) : Matrix ι ι ℂ :=
  if h : ∃ V : ℝ → ℝ → Matrix ι ι ℂ, ExpProductFormula.IsPropagator H V then
    h.choose t 0
  else 0

/-- The operators `T_j(t)` of Eq. (62) / Eq. (81): `T_0 = I`,
`T_j(t) = T_{j−1}(t)(−iH(t)) + (d/dt) T_{j−1}(t)`. -/
def Tj (H : ℝ → Matrix ι ι ℂ) : ℕ → ℝ → Matrix ι ι ℂ
  | 0 => fun _ => 1
  | j + 1 => fun t => Tj H j t * (-(Complex.I) • H t) + deriv (Tj H j) t

/-- A time-dependent canonical product formula (Eq. (69) / (93)): `s` stages with real
`a_k, b_k, α_k, β_k` (indices from `1`; values outside `1..s` are never used). -/
structure TDFormula where
  /-- number of stages -/
  s : ℕ
  /-- coefficients of `A` -/
  a : ℕ → ℝ
  /-- coefficients of `B` -/
  b : ℕ → ℝ
  /-- time-scaling of the argument of `A` -/
  α : ℕ → ℝ
  /-- time-scaling of the argument of `B` -/
  β : ℕ → ℝ

namespace TDFormula

/-- `S_{T,k}(t) = e^{−itb_kB(tβ_k)} e^{−ita_kA(tα_k)}`. -/
def stage (F : TDFormula) (A B : ℝ → Matrix ι ι ℂ) (k : ℕ) (t : ℝ) : Matrix ι ι ℂ :=
  U (B (t * F.β k)) (F.b k * t) * U (A (t * F.α k)) (F.a k * t)

/-- Partial products `P_k(t) = S_{T,k}(t) ⋯ S_{T,1}(t)`, `P_0 = I`. -/
def P (F : TDFormula) (A B : ℝ → Matrix ι ι ℂ) : ℕ → ℝ → Matrix ι ι ℂ
  | 0 => fun _ => 1
  | k + 1 => fun t => F.stage A B (k + 1) t * F.P A B k t

/-- `S_T(t) = S_{T,s}(t) ⋯ S_{T,1}(t)`. -/
def eval (F : TDFormula) (A B : ℝ → Matrix ι ι ℂ) (t : ℝ) : Matrix ι ι ℂ :=
  F.P A B F.s t

/-- Order `p` (Eq. (70)): `S_T(t) = E_T(t) + O(t^{p+1})` as `t → 0`, `H = A + B`. -/
def HasOrderFor (F : TDFormula) (A B : ℝ → Matrix ι ι ℂ) (p : ℕ) : Prop :=
  (fun t : ℝ => F.eval A B t - timeOrderedExp (A + B) t) =O[nhds 0] fun t : ℝ => |t| ^ (p + 1)

/-- `R_T(t) = S_T'(t) − [−iH(t)] S_T(t)` (Eq. (90)). -/
def RT (F : TDFormula) (A B : ℝ → Matrix ι ι ℂ) (t : ℝ) : Matrix ι ι ℂ :=
  deriv (F.eval A B) t - (-(Complex.I) • (A t + B t)) * F.eval A B t

/-- The exponent `G_k^A(x) = −ixa_kA(xα_k)` of the `A`-factor of stage `k`. -/
def GA (F : TDFormula) (A : ℝ → Matrix ι ι ℂ) (k : ℕ) (x : ℝ) : Matrix ι ι ℂ :=
  (-(Complex.I * ((x * F.a k : ℝ) : ℂ))) • A (x * F.α k)

/-- The exponent `G_k^B(x) = −ixb_kB(xβ_k)` of the `B`-factor of stage `k`. -/
def GB (F : TDFormula) (B : ℝ → Matrix ι ι ℂ) (k : ℕ) (x : ℝ) : Matrix ι ι ℂ :=
  (-(Complex.I * ((x * F.b k : ℝ) : ℂ))) • B (x * F.β k)

end TDFormula

/-- `I_{T,L}(G(x), x) = ∫_0^1 dy e^{yG(x)} G'(x) e^{−yG(x)}` (Eq. (88) / (96)). -/
def ITL (G : ℝ → Matrix ι ι ℂ) (x : ℝ) : Matrix ι ι ℂ :=
  ∫ y in (0 : ℝ)..1, exp ((y : ℂ) • G x) * deriv G x * exp (-((y : ℂ) • G x))

/-- `I_{T,R}(G(x), x) = ∫_0^1 dy e^{−yG(x)} G'(x) e^{yG(x)}` (Eq. (88) / (96)). -/
def ITR (G : ℝ → Matrix ι ι ℂ) (x : ℝ) : Matrix ι ι ℂ :=
  ∫ y in (0 : ℝ)..1, exp (-((y : ℂ) • G x)) * deriv G x * exp ((y : ℂ) • G x)

namespace TDFormula

/-- The time-dependent local error operator of Eq. (95), **with the sign before the
`I_{T,L}` term corrected to `+`** (as derived in (90)-(91)) and `τ` for the printed `t`:
`T_T(τ) = Σ_{j=1}^{s} ( P_{j−1}(τ)† I_{T,R}(G_j^A, τ) P_{j−1}(τ) + P_j(τ)† I_{T,L}(G_j^B, τ) P_j(τ) )
         + P_s(τ)† [iH(τ)] P_s(τ)`. -/
def TT (F : TDFormula) (A B : ℝ → Matrix ι ι ℂ) (τ : ℝ) : Matrix ι ι ℂ :=
  ∑ j ∈ Finset.Icc 1 F.s,
      ((F.P A B (j - 1) τ)ᴴ * ITR (F.GA A j) τ * F.P A B (j - 1) τ +
        (F.P A B j τ)ᴴ * ITL (F.GB B j) τ * F.P A B j τ) +
    (F.P A B F.s τ)ᴴ * (Complex.I • (A τ + B τ)) * F.P A B F.s τ

end TDFormula

end LatticeTrotter


