-- Prove2me | Definitions.hex_f5.hex_2a.Def_BrandaoWitnessEnt_Robustness
-- name    : BrandaoWitnessEnt_Robustness
-- status  : Definition
-- author  : @Iris Ye
-- created : 2026-12-08T08:50:22.814712+00:00
-- url     : https://prove2.me/theorems/f52a64b7-b580-58d2-b52f-0fdb694e7b5b
-- title:
--   Generalized robustness $R_G$ (Eq. (13)), robustness $R$ and the best separable approximation measure $BSA$ (Eq. (16)), at separability level $r$
-- statement:
--   Let $\rho$ be an operator of a $k$-partite split and $\mathrm{Sep}_r$ the $r$-separable states.
--
--   * **Generalized robustness** (Eq. (13)): $R_G(\rho)=\inf\{s\ge0:\ (\rho+s\pi)/(1+s)\in\mathrm{Sep}_r$ for some density operator $\pi\}$.
--   * **Robustness** $R(\rho)$: the same with $\pi\in\mathrm{Sep}_r$.
--   * **Best separable approximation measure** (Eq. (16)): $BSA(\rho)=\inf\{\lambda\in[0,1]:\ \rho=(1-\lambda)\sigma+\lambda\,\delta\rho,\ \sigma\in\mathrm{Sep}_r,\ \delta\rho$ a density operator$\}$.
--
--   **Formalization Note** The paper defines these for separable states ($r=1$). Here they are defined at every level $r$ of Eq. (3), and $r=1$ is the paper's definition. These are the primal definitions; the witness forms are milestones. For a density operator, with $r\ge1$ and every local dimension at least $1$, each set is nonempty ($s$ large with $\pi$ or $\sigma$ the maximally mixed state; $\lambda=1$) and bounded below by $0$, so `sInf` is the paper's minimum.
-- source:
--   Brandão, Quantifying Entanglement with Witness Operators, arXiv:quant-ph/0503152v10, p. 4, Eqs. (13), (16) and the sentence on R between them

import Mathlib
import Definitions.hex_34.hex_a5.Def_BrandaoWitnessEnt_Multipartite

open Matrix
open scoped ComplexOrder Kronecker

namespace BrandaoWitnessEnt

/-!
# Generalized robustness, robustness and best separable approximation (primal definitions)

Brandão, arXiv:quant-ph/0503152v10, p. 4, Eqs. (13) and (16), and the sentence on the
robustness of entanglement `R` between them. Each is defined at separability level `r`
(`SepR d r`; `r = 1` is full separability, the paper's default). The witness (dual) forms of
these quantities are milestones, not definitions.

* `RG r ρ`: the minimal `s ≥ 0` such that `(ρ + s π)/(1 + s)` is `r`-separable for some density
  operator `π` (Eq. (13)).
* `Rob r ρ`: the same with `π` itself `r`-separable (the robustness of entanglement `R`).
* `BSA r ρ`: the minimal `λ ∈ [0, 1]` such that `ρ = (1 − λ) σ + λ δρ` with `σ` `r`-separable
  and `δρ` a density operator (Eq. (16)).

For a density operator `ρ` and `r ≥ 1` (with all local dimensions `≥ 1`) each set is nonempty
and bounded below by `0`, so `sInf` is the paper's minimum (infimum).
-/

/-- Eq. (13): the generalized robustness `R_G` at separability level `r`. -/
noncomputable def RG {k : ℕ} {d : Fin k → ℕ} (r : ℕ) (ρ : Op d) : ℝ :=
  sInf {s : ℝ | 0 ≤ s ∧ ∃ π : Op d, IsDensity π ∧ (1 + s)⁻¹ • (ρ + s • π) ∈ SepR d r}

/-- The robustness of entanglement `R` at separability level `r` (p. 4): as `R_G` with the
noise `π` itself `r`-separable. -/
noncomputable def Rob {k : ℕ} {d : Fin k → ℕ} (r : ℕ) (ρ : Op d) : ℝ :=
  sInf {s : ℝ | 0 ≤ s ∧ ∃ π ∈ SepR d r, (1 + s)⁻¹ • (ρ + s • π) ∈ SepR d r}

/-- Eq. (16): the best separable approximation measure `BSA` at separability level `r`. -/
noncomputable def BSA {k : ℕ} {d : Fin k → ℕ} (r : ℕ) (ρ : Op d) : ℝ :=
  sInf {t : ℝ | 0 ≤ t ∧ t ≤ 1 ∧ ∃ σ ∈ SepR d r, ∃ δ : Op d, IsDensity δ ∧
    ρ = (1 - t) • σ + t • δ}

end BrandaoWitnessEnt


