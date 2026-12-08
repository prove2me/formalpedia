-- Prove2me | Definitions.hex_55.hex_d1.Def_UnivCQCoding_Divergences
-- name    : UnivCQCoding_Divergences
-- status  : Definition
-- author  : @Iris Ye
-- created : 2026-12-08T06:16:06.948544+00:00
-- url     : https://prove2.me/theorems/55d1c135-fc14-5563-81b1-ab8fe664b97a
-- title:
--   Rényi divergences (Petz, sandwiched, measured), Augustin informations, entropies, critical rate, $J_\alpha$, $H_\sigma$, $F_R$
-- statement:
--   For an order $\alpha\in(0,1)$, natural logarithms, values in $[-\infty,+\infty]$:
--
--   * classical Rényi divergence (A3): $D_\alpha(p\|q)=\frac1{\alpha-1}\log\sum_i p_i^\alpha q_i^{1-\alpha}$;
--   * Petz (A5): $\bar D_\alpha(\rho\|\sigma)=\frac1{\alpha-1}\log\operatorname{Tr}[\rho^\alpha\sigma^{1-\alpha}]$;
--   * sandwiched (A6): $\tilde D_\alpha(\rho\|\sigma)=\frac1{\alpha-1}\log\operatorname{Tr}\big[(\sigma^{\frac{1-\alpha}{2\alpha}}\rho\,\sigma^{\frac{1-\alpha}{2\alpha}})^\alpha\big]$;
--   * measured (A7): $D^{\mathbb M}_\alpha(\rho\|\sigma)=\sup_{\mathbb M}D_\alpha(\mathbb M(\rho)\|\mathbb M(\sigma))$ over all finite-outcome POVMs $\{E_i\}$, $\mathbb M(\rho)_i=\operatorname{Tr}[\rho E_i]$.
--
--   Each equals $+\infty$ exactly when the trace (sum) inside the logarithm is $0$ (for $0<\alpha<1$: orthogonal supports), as in (A5)/(A6). For a divergence $\mathbb D$, the Augustin information (A12) is $\mathbb I^{\rm Aug}_\alpha(P;W)=\inf_{\sigma\in\mathrm D(H)}\sum_xP(x)\mathbb D_\alpha(\rho_x\|\sigma)$; $\tilde I^{\rm Aug}_\alpha$ (sandwiched) and $I^{{\rm Aug},\mathbb M}_\alpha$ (measured).
--
--   $H(P)=-\sum_xP(x)\log P(x)$; $S(\rho)=-\operatorname{Tr}\rho\log\rho$; $I(P;W)=S(\sum_xP(x)\rho_x)-\sum_xP(x)S(\rho_x)$ (p. 2). $A(s)=s\tilde I^{\rm Aug}_{1/(1+s)}(P;W)$ and $R_{\rm crit}(P)=A'_-(1)$ (B32). $J_\alpha(P,W|\sigma)=\sum_xP(x)\tilde D_\alpha(\rho_x\|\sigma)$ (B20); $H_\sigma(P,r)=\sup_{0<\alpha<1}\frac{1-\alpha}\alpha[J_\alpha(P,W|\sigma)-r]$ (B22); $F_R(s,\sigma)=s[J_{1/(1+s)}(P,W|\sigma)-R]$ for $s>0$ and $F_R(0,\sigma)=0$ (B28).
--
--   **Formalization Note** Values in `EReal`, where $0\cdot(+\infty)=0$, so letters with $P(x)=0$ do not contribute. Matrix powers by functional calculus with $0^t=0$ ($t>0$), i.e. on the support. The infimum in (A12) is over all density matrices, singular ones included. $R_{\rm crit}(P)$, the left derivative of the concave function $A$ at $s=1$, is written as $\inf_{0\le s<1}(A(1)-A(s))/(1-s)$, which equals it because chord slopes of a concave function decrease to the left derivative. The formulas are only used for $\alpha\in(0,1)$; at other orders they return values without meaning.
-- source:
--   Watanabe, Hayashi, Matsuura, Cheng, Universality Sacrifices Reliability in Classical-Quantum Channel Coding, arXiv:2610.01941v1, (A1), (A3), (A5)-(A7), (A12), pp. 9-10; mutual information, p. 2; (B20), (B22), p. 13; (B28), p. 14; (B32), p. 15

import Mathlib
import Definitions.hex_fc.hex_6a.Def_UnivCQCoding_Basic

open Matrix
open scoped ComplexOrder

namespace UnivCQCoding

/-!
# Rényi divergences, Augustin informations, entropies, critical rate, `J_α`, `H_σ`, `F_R`

arXiv:2610.01941v1, Appendix A (pp. 9-10): (A1), (A3), (A5)-(A7), (A12); main text p. 2
(`S`, `I(P;W)`); Appendix B, pp. 13-15: (B20), (B22), (B28), (B32). All logarithms are natural
(p. 7).

For an order `α ∈ (0,1)` (the only orders used by the mission's statements):

* classical Rényi divergence (A3): `D_α(p‖q) = (1/(α−1)) log ∑ᵢ pᵢ^α qᵢ^{1−α}`;
* Petz (A5): `D̄_α(ρ‖σ) = (1/(α−1)) log Tr[ρ^α σ^{1−α}]`;
* sandwiched (A6): `D̃_α(ρ‖σ) = (1/(α−1)) log Tr[(σ^{(1−α)/2α} ρ σ^{(1−α)/2α})^α]`;
* measured (A7): `D^𝕄_α(ρ‖σ) = sup_𝕄 D_α(𝕄(ρ)‖𝕄(σ))` over all measurements, i.e. all
  finite-outcome POVMs `{E_i}` with `𝕄(ρ)_i = Tr[ρ E_i]`.

Each is `+∞` exactly when the trace (sum) inside the logarithm is `0`, i.e. for `0 < α < 1` when
the supports are orthogonal, as in (A5)/(A6). Values are in `EReal`. Powers of positive
semidefinite matrices are taken by functional calculus with `0^t = 0` (`t > 0`), i.e. on the
support.

For a divergence `𝔻` the Augustin information is (A12)
`𝕀^Aug_α(P;W) = inf_{σ ∈ D(H)} ∑ₓ P(x) 𝔻_α(ρₓ‖σ)` (infimum over all density matrices, singular
ones included; `0 · (+∞) = 0` in `EReal`, so letters with `P(x) = 0` do not contribute).
-/

/-- Classical Rényi divergence of order `α ∈ (0,1)` of two nonnegative vectors (A3), in
`EReal`; `+∞` when `∑ᵢ pᵢ^α qᵢ^{1−α} = 0`. -/
noncomputable def classicalRenyi {ι : Type*} [Fintype ι] (α : ℝ) (p q : ι → ℝ) : EReal :=
  let Q := ∑ i, p i ^ α * q i ^ (1 - α)
  if Q = 0 then ⊤ else ((Real.log Q / (α - 1) : ℝ) : EReal)

/-- Petz Rényi divergence `D̄_α(ρ‖σ)` (A5), for `0 < α < 1`. -/
noncomputable def petzRenyi {H : Type*} [Fintype H] [DecidableEq H] (α : ℝ)
    (ρ σ : Matrix H H ℂ) : EReal :=
  let Q := retr (mpow ρ α * mpow σ (1 - α))
  if Q = 0 then ⊤ else ((Real.log Q / (α - 1) : ℝ) : EReal)

/-- Sandwiched Rényi divergence `D̃_α(ρ‖σ)` (A6), for `0 < α < 1`. -/
noncomputable def sandwichedRenyi {H : Type*} [Fintype H] [DecidableEq H] (α : ℝ)
    (ρ σ : Matrix H H ℂ) : EReal :=
  let Q := retr (mpow (mpow σ ((1 - α) / (2 * α)) * ρ * mpow σ ((1 - α) / (2 * α))) α)
  if Q = 0 then ⊤ else ((Real.log Q / (α - 1) : ℝ) : EReal)

/-- Measured Rényi divergence `D^𝕄_α(ρ‖σ)` (A7): the supremum, over every finite number `k` of
outcomes and every POVM `E : Fin k → Matrix H H ℂ`, of the classical Rényi divergence of the
outcome distributions `(Tr[ρ Eᵢ])ᵢ` and `(Tr[σ Eᵢ])ᵢ`. -/
noncomputable def measuredRenyi {H : Type*} [Fintype H] [DecidableEq H] (α : ℝ)
    (ρ σ : Matrix H H ℂ) : EReal :=
  ⨆ (k : ℕ) (E : Fin k → Matrix H H ℂ) (_ : IsPOVM E),
    classicalRenyi α (fun i => retr (ρ * E i)) (fun i => retr (σ * E i))

/-- The Augustin information (A12) built on a divergence `𝔻`:
`inf_{σ ∈ D(H)} ∑ₓ P(x) 𝔻(ρₓ‖σ)` in `EReal`. -/
noncomputable def augustin {X H : Type*} [Fintype X] [Fintype H]
    (𝔻 : Matrix H H ℂ → Matrix H H ℂ → EReal) (P : X → ℝ) (W : X → Matrix H H ℂ) : EReal :=
  ⨅ σ : {σ : Matrix H H ℂ // IsDensity σ}, ∑ x, ((P x : ℝ) : EReal) * 𝔻 (W x) σ.1

/-- Sandwiched Rényi Augustin information `Ĩ^Aug_α(P;W)` (A12 with `D̃`). -/
noncomputable def augSandwiched {X H : Type*} [Fintype X] [Fintype H] [DecidableEq H] (α : ℝ)
    (P : X → ℝ) (W : X → Matrix H H ℂ) : EReal :=
  augustin (sandwichedRenyi α) P W

/-- Measured Rényi Augustin information `I^{Aug,𝕄}_α(P;W)` (A12 with `D^𝕄`). -/
noncomputable def augMeasured {X H : Type*} [Fintype X] [Fintype H] [DecidableEq H] (α : ℝ)
    (P : X → ℝ) (W : X → Matrix H H ℂ) : EReal :=
  augustin (measuredRenyi α) P W

/-- Shannon entropy `H(P) = −∑ₓ P(x) log P(x)` (A1), natural logarithm, `0 log 0 = 0`. -/
noncomputable def shannon {X : Type*} [Fintype X] (P : X → ℝ) : ℝ :=
  ∑ x, Real.negMulLog (P x)

/-- Von Neumann entropy `S(ρ) = −Tr[ρ log ρ]` (p. 2), by functional calculus of
`λ ↦ −λ log λ` (`0 log 0 = 0`). -/
noncomputable def vonNeumann {H : Type*} [Fintype H] [DecidableEq H] (ρ : Matrix H H ℂ) : ℝ :=
  retr (cfc Real.negMulLog ρ)

/-- Mutual information of a cq channel (p. 2): `I(P;W) = S(∑ₓ P(x) ρₓ) − ∑ₓ P(x) S(ρₓ)`. -/
noncomputable def mutualInfo {X H : Type*} [Fintype X] [Fintype H] [DecidableEq H]
    (P : X → ℝ) (W : X → Matrix H H ℂ) : ℝ :=
  vonNeumann (∑ x, (P x : ℂ) • W x) - ∑ x, P x * vonNeumann (W x)

/-- `A(s) = s Ĩ^Aug_{1/(1+s)}(P;W)` (B32). -/
noncomputable def gallagerA {X H : Type*} [Fintype X] [Fintype H] [DecidableEq H]
    (P : X → ℝ) (W : X → Matrix H H ℂ) (s : ℝ) : EReal :=
  ((s : ℝ) : EReal) * augSandwiched (1 / (1 + s)) P W

/-- Critical rate `R_crit(P) = A'_−(1)` (B32), the left derivative of the concave function `A`
at `s = 1`, written as the infimum of the chord slopes `(A(1) − A(s))/(1 − s)`, `0 ≤ s < 1`
(for a concave `A` these slopes decrease to the left derivative as `s ↑ 1`). -/
noncomputable def critRate {X H : Type*} [Fintype X] [Fintype H] [DecidableEq H]
    (P : X → ℝ) (W : X → Matrix H H ℂ) : EReal :=
  ⨅ s : Set.Ico (0 : ℝ) 1,
    ((1 / (1 - (s : ℝ)) : ℝ) : EReal) * (gallagerA P W 1 - gallagerA P W s)

/-- `J_α(P,W|σ) = ∑ₓ P(x) D̃_α(ρₓ‖σ)` (B20). -/
noncomputable def Jfun {X H : Type*} [Fintype X] [Fintype H] [DecidableEq H] (α : ℝ)
    (P : X → ℝ) (W : X → Matrix H H ℂ) (σ : Matrix H H ℂ) : EReal :=
  ∑ x, ((P x : ℝ) : EReal) * sandwichedRenyi α (W x) σ

/-- `H_σ(P,r) = sup_{0<α<1} ((1−α)/α) [J_α(P,W|σ) − r]` (B22). -/
noncomputable def hoeffdingH {X H : Type*} [Fintype X] [Fintype H] [DecidableEq H]
    (P : X → ℝ) (W : X → Matrix H H ℂ) (σ : Matrix H H ℂ) (r : ℝ) : EReal :=
  ⨆ α : Set.Ioo (0 : ℝ) 1,
    (((1 - (α : ℝ)) / α : ℝ) : EReal) * (Jfun α P W σ - (r : EReal))

/-- `F_R(s,σ) = s [J_{1/(1+s)}(P,W|σ) − R]` for `s > 0`, and `F_R(0,σ) = 0` (B28). -/
noncomputable def objF {X H : Type*} [Fintype X] [Fintype H] [DecidableEq H]
    (P : X → ℝ) (W : X → Matrix H H ℂ) (R s : ℝ) (σ : Matrix H H ℂ) : EReal :=
  if s = 0 then 0 else ((s : ℝ) : EReal) * (Jfun (1 / (1 + s)) P W σ - (R : EReal))

end UnivCQCoding


