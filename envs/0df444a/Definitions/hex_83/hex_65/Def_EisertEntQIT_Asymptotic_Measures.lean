-- Prove2me | Definitions.hex_83.hex_65.Def_EisertEntQIT_Asymptotic_Measures
-- name    : EisertEntQIT_Asymptotic_Measures
-- status  : Definition
-- author  : @Iris Ye
-- created : 2026-12-08T14:24:05.197433+00:00
-- url     : https://prove2.me/theorems/836560f4-951c-5295-af78-590dc5a43dd9
-- title:
--   The regularization $B_R^\infty$ (2.69), the per-copy limit, and weak continuity (condition (v), Eq. (2.4))
-- statement:
--   With $B_R(\sigma)=\min_{\rho\in\mathcal P(\mathcal H)}S(\sigma\|\rho)$ (2.10) and $E_M$ (2.28) from the shared module `EisertEntQIT.ModifiedREE.Measures`:
--
--   * the regularization $B_R^\infty(\sigma)=\limsup_{n\to\infty}B_R(\sigma^{\otimes n})/n$ (2.50), (2.68)–(2.69), pp. 32, 35, with the cut Alice's $n$ systems versus Bob's;
--   * $(x_n)$, $(y_n)$ with values in $[-\infty,+\infty]$ satisfy `PerCopyVanishing` if for every $\varepsilon>0$ eventually $x_n\le y_n+n\varepsilon$ and $y_n\le x_n+n\varepsilon$; for finite values this is $\lim_{n\to\infty}|x_n-y_n|/n=0$;
--   * **weak continuity** (condition (v), Eq. (2.4), p. 21) of a functional $E$ given on every $\mathcal H^{\otimes n}$, $\mathcal H=\mathbb C^N\otimes\mathbb C^N$: for every unit vector $|\psi\rangle\in\mathcal H$ and every series of states $\sigma_n\in\mathcal S(\mathcal H^{\otimes n})$ with $\lim_{n\to\infty}\||\psi\rangle\langle\psi|^{\otimes n}-\sigma_n\|=0$ (trace norm), $\lim_{n\to\infty}\frac1n|E(|\psi\rangle\langle\psi|^{\otimes n})-E(\sigma_n)|=0$, in the `PerCopyVanishing` form.
--
--   **Formalization Note** The $\limsup$ is taken in `EReal` and $B_R(\sigma^{\otimes n})/n$ is written $(1/n)\cdot B_R(\sigma^{\otimes n})$ (for $n=0$ this term is $0$, irrelevant for a $\limsup$). `PerCopyVanishing` never subtracts in `EReal`.
-- source:
--   Eisert, Entanglement in Quantum Information Theory, arXiv:quant-ph/0610253v1, Eqs. (2.4), (2.50), (2.68)–(2.69), pp. 21, 32, 35

import Mathlib
import Definitions.hex_a1.hex_50.Def_WildeQIT_IsDensityOperator
import Definitions.hex_8f.hex_3c.Def_WildeQIT_QMemory_qRelEntropy
import Definitions.hex_e2.hex_47.Def_EisertEntQIT_Asymptotic_Basic
import Definitions.hex_51.hex_f4.Def_EisertEntQIT_ModifiedREE_Measures

/-!
# The regularization `B_R^∞`, the per-copy limit, and weak continuity
# (Eisert, *Entanglement in Quantum Information Theory*, §2.2; `B_R` and `E_M` are the shared
# module `EisertEntQIT.ModifiedREE.Measures`)

Eisert, *Entanglement in Quantum Information Theory*, arXiv:quant-ph/0610253v1.

`S(σ‖ρ) = tr[σ(log₂ σ − log₂ ρ)]` (Eq. (7.7), p. III, PDF 135) is the published
`WildeQIT.QMemory.qRelEntropy σ ρ`: base-2 logarithms, value in `EReal`, `+∞` when
`supp σ ⊄ supp ρ`. Every "min" of the book is written as an infimum in `EReal`; the infimum over an
empty set is `+∞`.
-/

namespace EisertEntQIT.Asymptotic

open WildeQIT WildeQIT.QMemory Filter Topology

variable {a b : Type} [Fintype a] [DecidableEq a] [Fintype b] [DecidableEq b]

/-- **Regularized PPT relative entropy** `B_R^∞(σ) = limsup_{n→∞} B_R(σ^{⊗n})/n`
(Eqs. (2.50), (2.68)–(2.69), pp. 32, 35, PDF 42, 45), the `limsup` taken in `EReal`, with the cut
Alice's `n` systems versus Bob's `n` systems. -/
noncomputable def regRelEntPPT (σ : Matrix (a × b) (a × b) ℂ) : EReal :=
  Filter.limsup (fun n : ℕ => (((n : ℝ)⁻¹ : ℝ) : EReal) * EisertEntQIT.ModifiedREE.relEntPPT (nCopy n σ)) atTop

/-- `(1/n)|x_n − y_n| → 0` for `[0, +∞]`-valued sequences, written without subtraction:
for every `ε > 0`, eventually `x_n ≤ y_n + nε` and `y_n ≤ x_n + nε`. For finite values this is
`lim_{n→∞} |x_n − y_n|/n = 0`. -/
def PerCopyVanishing (x y : ℕ → EReal) : Prop :=
  ∀ ε : ℝ, 0 < ε → ∃ n₀ : ℕ, ∀ n ≥ n₀,
    x n ≤ y n + (((n : ℝ) * ε : ℝ) : EReal) ∧ y n ≤ x n + (((n : ℝ) * ε : ℝ) : EReal)

/-- **Weak continuity** (condition (v), Eq. (2.4), p. 21, PDF 31; restated on p. 39, PDF 49) of a
functional `E` given on every `H^{⊗n}`, `H = ℂ^N ⊗ ℂ^N`, with the cut Alice's `n` systems versus
Bob's: for every unit vector `|ψ⟩ ∈ H` and every series of states `σ_n ∈ S(H^{⊗n})` with
`lim_{n→∞} ‖|ψ⟩⟨ψ|^{⊗n} − σ_n‖ = 0` (trace norm),
`lim_{n→∞} (1/n)|E(|ψ⟩⟨ψ|^{⊗n}) − E(σ_n)| = 0`. -/
def IsWeaklyContinuous (N : ℕ)
    (E : (n : ℕ) → Matrix ((Fin n → Fin N) × (Fin n → Fin N))
      ((Fin n → Fin N) × (Fin n → Fin N)) ℂ → EReal) : Prop :=
  ∀ (ψ : Fin N × Fin N → ℂ), EisertEntQIT.ModifiedREE.IsUnitVector ψ →
    ∀ (σ : (n : ℕ) → Matrix ((Fin n → Fin N) × (Fin n → Fin N))
        ((Fin n → Fin N) × (Fin n → Fin N)) ℂ),
      (∀ n, IsDensityOperator (σ n)) →
      Tendsto (fun n => EisertEntQIT.Negativity.traceNorm (EisertEntQIT.ModifiedREE.pureState (vecPow n ψ) - σ n)) atTop (𝓝 0) →
      PerCopyVanishing (fun n => E n (EisertEntQIT.ModifiedREE.pureState (vecPow n ψ))) (fun n => E n (σ n))

end EisertEntQIT.Asymptotic


