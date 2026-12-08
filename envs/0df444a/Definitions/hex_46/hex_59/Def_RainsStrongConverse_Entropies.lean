-- Prove2me | Definitions.hex_46.hex_59.Def_RainsStrongConverse_Entropies
-- name    : RainsStrongConverse_Entropies
-- status  : Definition
-- author  : @Iris Ye
-- created : 2026-12-08T09:35:38.910908+00:00
-- url     : https://prove2.me/theorems/465908d3-b39e-5cec-ae6c-a59dd8ae2a65
-- title:
--   Divergences: relative entropy, sandwiched Rényi $\widetilde D_\alpha$, generalized divergences, Rains quantities $R_D$, $R$, $\widetilde R_\alpha$, coherent information $I_c$
-- statement:
--   All logarithms are base two and divergences take values in the extended reals $[-\infty,+\infty]$.
--
--   * A **divergence** is a family $\mathbf D_H(\rho\|\sigma)$ over all finite systems $H$, read on states $\rho$ and positive semidefinite $\sigma$. It is a **generalized divergence** (20) if $\mathbf D(\mathcal N(\rho)\|\mathcal N(\sigma))\le\mathbf D(\rho\|\sigma)$ for every CPTP map $\mathcal N$ between (possibly different) finite systems, every state $\rho$ and every $\sigma\ge0$.
--   * **Von Neumann entropy** $H(\rho)=-\operatorname{tr}\rho\log\rho$; **relative entropy** $D(\rho\|\sigma)=\operatorname{tr}\rho(\log\rho-\log\sigma)$ if $\operatorname{supp}\rho\subseteq\operatorname{supp}\sigma$, else $+\infty$.
--   * **Sandwiched Rényi relative entropy** (36), $\alpha\in(0,1)\cup(1,\infty)$: with $\widetilde Q_\alpha(\rho\|\sigma)=\operatorname{tr}[(\sigma^{(1-\alpha)/2\alpha}\rho\,\sigma^{(1-\alpha)/2\alpha})^\alpha]$ (37), $\widetilde D_\alpha(\rho\|\sigma)=\frac1{\alpha-1}\log\widetilde Q_\alpha(\rho\|\sigma)$ if $\operatorname{supp}\rho\subseteq\operatorname{supp}\sigma$ or $\alpha<1$, and $+\infty$ otherwise. For $\alpha>1$ the negative power is the generalized inverse on $\operatorname{supp}\sigma$; for $\alpha<1$ and $\widetilde Q_\alpha=0$ the value $\frac1{\alpha-1}\log0=+\infty$ is used.
--   * **Generalized Rains relative entropy** (21): $R_{\mathbf D}(A{:}B)_\rho=\inf_{\tau\in\mathrm{PPT}'(A:B)}\mathbf D(\rho_{AB}\|\tau_{AB})$. **Generalized Rains information** (24): $R_{\mathbf D}(\mathcal N)=\sup_{\rho_{RA}}R_{\mathbf D}(R{:}B)_{(\mathrm{id}_R\otimes\mathcal N)(\rho_{RA})}$, over every finite reference system $R$ and every (mixed) state $\rho_{RA}$.
--   * **Rains information** (3): $R(\mathcal N)=R_D(\mathcal N)$ for the relative entropy. **Rényi Rains relative entropy** $\widetilde R_\alpha(A{:}B)_\rho=R_{\widetilde D_\alpha}(A{:}B)_\rho$ and **Rényi Rains information** (40) $\widetilde R_\alpha(\mathcal N)=R_{\widetilde D_\alpha}(\mathcal N)$.
--   * **Coherent information** (1): $I_c(\mathcal N)=\sup_{\phi_{RA}}H(\rho_B)-H(\rho_{RB})$, $\rho_{RB}=(\mathrm{id}_R\otimes\mathcal N)(\phi_{RA})$, over every finite $R$ and every pure $\phi_{RA}$.
--
--   **Formalization Note** Reference systems are $\mathbb C^k$, $k\in\mathbb N$ (every finite system is one of these up to relabelling). Values are extended reals so that $+\infty$ (support failure) and empty or unbounded infima and suprema have their true values; the paper's "$\mathbf D:S\times P\to\mathbb R$" is read as extended-real-valued because it applies the notion to $\widetilde D_\alpha$, which takes $+\infty$. $\widetilde D_\alpha$ is only used for $\alpha\in(0,1)\cup(1,\infty)$. The published `Quantum_QuantumEntropy_SandwichedRenyiRelativeEntropy` was not reused: it belongs to another library's state API, and the paper needs a positive semidefinite (subnormalized) second argument and log base 2 with the $+\infty$ convention spelled out here.
-- source:
--   Tomamichel, Wilde, Winter, Strong Converse Rates for Quantum Communication, arXiv:1406.2946v4, Eq. (1) and footnote 2, p. 1; Eqs. (3)-(4), p. 2; Section III, Eqs. (20)-(21), p. 4; Eq. (24), p. 5; Section III-C, Eqs. (36)-(37), (40), pp. 5-6

import Mathlib
import Definitions.hex_6f.hex_27.Def_RainsStrongConverse_Channels

open Matrix
open scoped ComplexOrder Kronecker

noncomputable section

namespace RainsStrongConverse

/-!
# Entropies, divergences, Rains quantities and the coherent information

Tomamichel, Wilde, Winter, arXiv:1406.2946v4: Eq. (1) and footnote 2, p. 1; Eqs. (3)-(4), p. 2;
Section III (Eq. (20)), p. 4; Section III-A (Eqs. (21), (24)), pp. 4-5; Section III-C
(Eqs. (36), (37), (40)), pp. 5-6.

All logarithms are base two. Divergences take values in `EReal` (`+∞` on support failure).

* A *divergence* is a family `D_H(ρ‖σ)` over all finite systems `H` (`Divergence`).
* It is a **generalized divergence** (20) if `D(N(ρ)‖N(σ)) ≤ D(ρ‖σ)` for every CPTP map `N`
  between (possibly different) finite systems, every state `ρ` and every `σ ≥ 0`.
* Relative entropy `D(ρ‖σ) = tr ρ(log ρ − log σ)` if `supp ρ ⊆ supp σ`, else `+∞`.
* Sandwiched Rényi relative entropy (36), for `α ∈ (0,1) ∪ (1,∞)`:
  `D̃_α(ρ‖σ) = (1/(α−1)) log tr[(σ^{(1−α)/2α} ρ σ^{(1−α)/2α})^α]` if `supp ρ ⊆ supp σ` or
  `α ∈ (0,1)`, else `+∞`; for `α > 1` the negative power is taken on `supp σ`.
* `R_D(A:B)_ρ = inf_{τ ∈ PPT′(A:B)} D(ρ‖τ)` (21) and
  `R_D(N) = sup_{ρ_RA} R_D(R:B)_{(id_R ⊗ N)(ρ_RA)}` (24), the supremum over every finite
  reference system `R` (`R = Fin k`, `k ∈ ℕ`) and every (mixed) state `ρ_RA`.
* Rains information `R(N)` (3) is `R_D(N)` for the relative entropy; the Rényi Rains relative
  entropy `R̃_α(A:B)_ρ` and Rényi Rains information `R̃_α(N)` (40) use `D̃_α`.
* Coherent information `I_c(N) = sup_{φ_RA pure} H(B)_ρ − H(RB)_ρ`, `ρ_RB = (id_R ⊗ N)(φ_RA)` (1).
-/

variable {a b h : Type} [Fintype a] [DecidableEq a] [Fintype b] [DecidableEq b]
  [Fintype h] [DecidableEq h]

/-- A divergence: for every finite system `H` (index type `h`), a function
`D_H : B(H) × B(H) → EReal`, read on states `ρ` and positive semidefinite `σ`. -/
abbrev Divergence := ∀ (h : Type) [Fintype h] [DecidableEq h], Matrix h h ℂ → Matrix h h ℂ → EReal

/-- Generalized divergence (20): monotone under every CPTP map `N_{H→H′}` between finite systems,
`D(N(ρ)‖N(σ)) ≤ D(ρ‖σ)` for every state `ρ` and every `σ ≥ 0`. -/
def IsGeneralizedDivergence (D : Divergence) : Prop :=
  ∀ (h h' : Type) [Fintype h] [DecidableEq h] [Fintype h'] [DecidableEq h'] (N : QMap h h'),
    IsCPTP N → ∀ ρ σ : Matrix h h ℂ, IsDensity ρ → σ.PosSemidef → D h' (N ρ) (N σ) ≤ D h ρ σ

/-- Von Neumann entropy in bits, `H(ρ) = −tr ρ log₂ ρ`. -/
def vnEntropy (ρ : Matrix h h ℂ) : ℝ :=
  -(ρ * mlog2 ρ).trace.re

open Classical in
/-- Quantum relative entropy in bits, `D(ρ‖σ) = tr ρ(log₂ ρ − log₂ σ)` if `supp ρ ⊆ supp σ`, and
`+∞` otherwise (Section I-A, p. 2). -/
def relEnt : Divergence := fun h _ _ ρ σ =>
  if SuppLE ρ σ then (((ρ * (mlog2 ρ - mlog2 σ)).trace.re : ℝ) : EReal) else ⊤

/-- The trace term `Q̃_α(ρ‖σ) = tr[(σ^{(1−α)/2α} ρ σ^{(1−α)/2α})^α]` (37), negative powers on the
support of `σ`. -/
def sandwichedQ (α : ℝ) (ρ σ : Matrix h h ℂ) : ℝ :=
  (mpow (mpow σ ((1 - α) / (2 * α)) * ρ * mpow σ ((1 - α) / (2 * α))) α).trace.re

open Classical in
/-- Sandwiched Rényi relative entropy (36), for `α ∈ (0,1) ∪ (1,∞)`:
`(1/(α−1)) log₂ Q̃_α(ρ‖σ)` if `supp ρ ⊆ supp σ` or `α < 1`, and `+∞` otherwise. When `α < 1` and
`Q̃_α(ρ‖σ) = 0` (orthogonal supports) the formula is `(1/(α−1)) · log₂ 0 = +∞`, which is the value
returned. (Only `α ∈ (0,1) ∪ (1,∞)` is ever used.) -/
def sandwiched (α : ℝ) : Divergence := fun h _ _ ρ σ =>
  if (1 < α ∧ ¬ SuppLE ρ σ) ∨ sandwichedQ α ρ σ ≤ 0 then ⊤
  else (((1 / (α - 1)) * Real.logb 2 (sandwichedQ α ρ σ) : ℝ) : EReal)

/-- Generalized Rains relative entropy (21), `R_D(A:B)_ρ = inf_{τ ∈ PPT′(A:B)} D(ρ_AB‖τ_AB)`. -/
def rainsRelEnt (D : Divergence) (ρ : Matrix (a × b) (a × b) ℂ) : EReal :=
  ⨅ τ ∈ PPTprime a b, D (a × b) ρ τ

/-- Generalized Rains information (24), `R_D(N) = sup_{ρ_RA} R_D(R:B)_{(id_R ⊗ N)(ρ_RA)}`, over all
finite reference systems `R = Fin k` and all states `ρ_RA`. -/
def rainsInfoGen (D : Divergence) (N : QMap a b) : EReal :=
  ⨆ (k : ℕ) (ρ : Matrix (Fin k × a) (Fin k × a) ℂ) (_ : IsDensity ρ),
    rainsRelEnt D (idTensor (Fin k) N ρ)

/-- Rains information of a channel (3): `R(N) = sup_{ρ_RA} inf_{τ ∈ PPT′(R:B)} D(N(ρ_RA)‖τ_RB)`. -/
def rainsInfo (N : QMap a b) : EReal :=
  rainsInfoGen relEnt N

/-- Rényi Rains relative entropy `R̃_α(A:B)_ρ = inf_{τ ∈ PPT′(A:B)} D̃_α(ρ_AB‖τ_AB)`. -/
def renyiRains (α : ℝ) (ρ : Matrix (a × b) (a × b) ℂ) : EReal :=
  rainsRelEnt (sandwiched α) ρ

/-- Rényi Rains information of a channel (40):
`R̃_α(N) = sup_{ρ_RA} inf_{τ ∈ PPT′(R:B)} D̃_α(N(ρ_RA)‖τ_RB)`. -/
def renyiRainsInfo (α : ℝ) (N : QMap a b) : EReal :=
  rainsInfoGen (sandwiched α) N

/-- Coherent information of a channel (1): `I_c(N) = sup_{φ_RA} H(ρ_B) − H(ρ_RB)` with
`ρ_RB = (id_R ⊗ N)(φ_RA)`, over all finite reference systems `R = Fin k` and pure `φ_RA`. -/
def coherentInfo (N : QMap a b) : EReal :=
  ⨆ (k : ℕ) (φ : Matrix (Fin k × a) (Fin k × a) ℂ) (_ : IsPure φ),
    ((vnEntropy (ptraceLeft (Fin k) b (idTensor (Fin k) N φ)) -
        vnEntropy (idTensor (Fin k) N φ) : ℝ) : EReal)

end RainsStrongConverse


