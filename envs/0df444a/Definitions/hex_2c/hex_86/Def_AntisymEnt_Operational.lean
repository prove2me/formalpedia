-- Prove2me | Definitions.hex_2c.hex_86.Def_AntisymEnt_Operational
-- name    : AntisymEnt_Operational
-- status  : Definition
-- author  : @Iris Ye
-- created : 2026-12-08T09:03:44.158476+00:00
-- url     : https://prove2.me/theorems/2c864099-c6cc-5119-9eed-42f03b6ad139
-- title:
--   Entanglement cost $E_C$ (Eq. (2)), private states (Definition 4) and distillable key $K_D$ (Eq. (3))
-- statement:
--   Let $\rho$ be a state on $\alpha\times\beta$.
--
--   * **Entanglement cost** (Eq. (2)). $c_{\varepsilon,n}(\rho)=\inf\{m/n: m\in\mathbb N,\ \exists\,\Lambda\text{ LOCC},\ \|\Lambda(\psi^{\otimes m})-\rho^{\otimes n}\|_1\le\varepsilon\}\in[0,\infty]$ ($\inf\emptyset=\infty$), with $\psi^{\otimes m}$ the $m$ ebits on $(\mathbb C^2)^{\otimes m}|(\mathbb C^2)^{\otimes m}$ and $\rho^{\otimes n}$ on $A^n|B^n$. $E_C^-(\rho)=\sup_{\varepsilon>0}\liminf_n c_{\varepsilon,n}(\rho)$ and $E_C^+(\rho)=\sup_{\varepsilon>0}\limsup_n c_{\varepsilon,n}(\rho)$.
--   * **Private state** (Definition 4). Key systems $A,B\cong\mathbb C^{2^m}$, shields $A',B'$ of any finite dimensions; Alice holds $AA'$, Bob $BB'$. For unitaries $U_i$ on $A'B'$ and a state $\sigma_{A'B'}$, $\gamma_m=U(\Phi_{AB}\otimes\sigma_{A'B'})U^\dagger=\sum_{i,j}2^{-m}|ii\rangle\langle jj|\otimes U_i\sigma U_j^\dagger$, where $U=\sum_i|ii\rangle\langle ii|\otimes U_i$ and $|\Phi\rangle=2^{-m/2}\sum_i|ii\rangle$.
--   * **Distillable key** (Eq. (3)). $k_{\varepsilon,n}(\rho)=\sup\{m/n:\exists$ shields, $\exists\,\Lambda$ LOCC, $\exists$ private state $\gamma_m$, $\|\Lambda(\rho^{\otimes n})-\gamma_m\|_1\le\varepsilon\}\in[0,\infty]$, and $K_D^+(\rho)=\inf_{\varepsilon>0}\limsup_nk_{\varepsilon,n}(\rho)$.
--
--   **Formalization Note** The $\varepsilon\to0$ limits are monotone, hence the supremum (cost) and infimum (key). The $n\to\infty$ limits are encoded as `liminf` for the cost (the smaller value: lower bounds are strongest) and `limsup` for the key (the larger value: upper bounds are strongest); `entCostUpper` is used only to state that the limit exists (Corollary 10). Rates live in $[0,\infty]$, so no real `sInf`/`sSup` default is involved. $U$ is unitary only on $\operatorname{span}\{|ii\rangle\}\otimes A'B'$; the formula for $\gamma_m$ is what Definition 4 means and does not depend on an extension.
-- source:
--   Christandl, Schuch, Winter, Entanglement of the Antisymmetric State, arXiv:0910.4151v5, Eq. (2), p. 1; Eq. (3), p. 2; Definition 4, p. 6

import Mathlib
import Definitions.hex_ab.hex_b7.Def_AntisymEnt_Basic
import Definitions.hex_24.hex_97.Def_AntisymEnt_LOCC

open Matrix Filter
open scoped ENNReal

namespace AntisymEnt

/-!
# Entanglement cost (Eq. (2)), private states (Definition 4) and distillable key (Eq. (3))

Christandl, Schuch, Winter, arXiv:0910.4151v5, p. 1 (Eq. (2)), p. 2 (Eq. (3)), p. 6
(Definition 4).

**Entanglement cost.** For a state `ρ` on `α × β`, `ε > 0` and `n`, `costRate ρ ε n` is
`inf { m/n : m ∈ ℕ, ∃ LOCC Λ, ‖Λ(ψ^{⊗m}) − ρ^{⊗n}‖₁ ≤ ε }` in `[0, ∞]` (`inf ∅ = ∞`), with
`ψ^{⊗m}` the `m`-fold ebit on `(ℂ²)^{⊗m} | (ℂ²)^{⊗m}` and `ρ^{⊗n}` on `A^n | B^n`.
Eq. (2) is `E_C(ρ) = lim_{ε→0} lim_{n→∞} costRate ρ ε n`. The `ε`-limit is monotone
(smaller `ε`, larger rate) and is the supremum over `ε > 0`. The `n`-limit is encoded twice:
`entCostLower` uses `liminf` (the smaller value, `E_C⁻`) and `entCostUpper` uses `limsup`
(`E_C⁺`). Lower bounds on `E_C⁻` are the strongest form of lower bounds on `E_C`.

**Private states (Definition 4).** Key systems `A`, `B` of dimension `K = 2^m`, shields `A'`, `B'`
with bases `Fin sa`, `Fin sb` (any finite dimensions). Alice holds `AA'`, Bob `BB'`; the basis is
`(Fin K × Fin sa) × (Fin K × Fin sb)`. For unitaries `U_i` on `A'B'` and a state `σ_{A'B'}`,
`γ = U (Φ_{AB} ⊗ σ_{A'B'}) U†` with `U = Σ_i |ii⟩⟨ii| ⊗ U_i` and `|Φ⟩ = K^{-1/2} Σ_i |ii⟩`, i.e.
`γ = Σ_{i,j} K^{-1} |ii⟩⟨jj| ⊗ U_i σ U_j†`. (Extending `U` unitarily off `span{|ii⟩}` does not
change `γ`.)

**Distillable key.** `keyRate ρ ε n = sup { m/n : ∃ shields, ∃ LOCC Λ, ∃ private state γ_m,
‖Λ(ρ^{⊗n}) − γ_m‖₁ ≤ ε }` in `[0, ∞]`; Eq. (3) is `K_D = lim_{ε→0} lim_{n→∞} keyRate`. The
`ε`-limit is monotone (smaller `ε`, smaller rate), the infimum over `ε > 0`; the `n`-limit is
encoded by `limsup` (`K_D⁺`, the larger value), so upper bounds on `K_D⁺` are the strongest form
of upper bounds on `K_D`.
-/

/-- `Λ` is an LOCC map from `m` ebits to `n` copies of `ρ` within trace distance `ε` (unhalved
trace norm), Eq. (2). -/
def CostFeasible {α β : Type} [Fintype α] [Fintype β] [DecidableEq α] [DecidableEq β]
    (ρ : Matrix (α × β) (α × β) ℂ) (ε : ℝ) (n m : ℕ) : Prop :=
  ∃ Λ : Matrix ((Fin m → Fin 2) × (Fin m → Fin 2)) ((Fin m → Fin 2) × (Fin m → Fin 2)) ℂ →
      Matrix ((Fin n → α) × (Fin n → β)) ((Fin n → α) × (Fin n → β)) ℂ,
    IsLOCC Λ ∧ traceNorm (Λ (bipPow ebit m) - bipPow ρ n) ≤ ε

/-- `inf { m/n : CostFeasible ρ ε n m }` in `[0, ∞]` (`inf ∅ = ∞`). -/
noncomputable def costRate {α β : Type} [Fintype α] [Fintype β] [DecidableEq α] [DecidableEq β]
    (ρ : Matrix (α × β) (α × β) ℂ) (ε : ℝ) (n : ℕ) : ℝ≥0∞ :=
  ⨅ (m : ℕ) (_ : CostFeasible ρ ε n m), (m : ℝ≥0∞) / (n : ℝ≥0∞)

/-- The entanglement cost `E_C⁻`, Eq. (2) with `liminf` in `n` and the supremum over `ε > 0`. -/
noncomputable def entCostLower {α β : Type} [Fintype α] [Fintype β] [DecidableEq α]
    [DecidableEq β] (ρ : Matrix (α × β) (α × β) ℂ) : ℝ≥0∞ :=
  ⨆ (ε : ℝ) (_ : 0 < ε), liminf (fun n : ℕ => costRate ρ ε n) atTop

/-- The entanglement cost `E_C⁺`, Eq. (2) with `limsup` in `n` and the supremum over `ε > 0`. -/
noncomputable def entCostUpper {α β : Type} [Fintype α] [Fintype β] [DecidableEq α]
    [DecidableEq β] (ρ : Matrix (α × β) (α × β) ℂ) : ℝ≥0∞ :=
  ⨆ (ε : ℝ) (_ : 0 < ε), limsup (fun n : ℕ => costRate ρ ε n) atTop

/-- Definition 4: the private state `Σ_{i,j} K^{-1} |ii⟩⟨jj|_{AB} ⊗ U_i σ_{A'B'} U_j†` on
`(A A') (B B')`, basis `((i, s), (i', t))`. -/
noncomputable def privState {K sa sb : ℕ} (U : Fin K → Matrix (Fin sa × Fin sb) (Fin sa × Fin sb) ℂ)
    (σ : Matrix (Fin sa × Fin sb) (Fin sa × Fin sb) ℂ) :
    Matrix ((Fin K × Fin sa) × (Fin K × Fin sb)) ((Fin K × Fin sa) × (Fin K × Fin sb)) ℂ :=
  fun x y =>
    if x.1.1 = x.2.1 ∧ y.1.1 = y.2.1 then
      (K : ℂ)⁻¹ * (U x.1.1 * σ * (U y.1.1)ᴴ) (x.1.2, x.2.2) (y.1.2, y.2.2)
    else 0

/-- Definition 4: `γ` is a private state with `m` bits of secrecy (key dimension `2^m`) and
shields `Fin sa`, `Fin sb`: `γ = U (Φ ⊗ σ) U†` for unitaries `U_i` and a state `σ`. -/
def IsPrivateState {m sa sb : ℕ}
    (γ : Matrix ((Fin (2 ^ m) × Fin sa) × (Fin (2 ^ m) × Fin sb))
      ((Fin (2 ^ m) × Fin sa) × (Fin (2 ^ m) × Fin sb)) ℂ) : Prop :=
  ∃ (U : Fin (2 ^ m) → Matrix (Fin sa × Fin sb) (Fin sa × Fin sb) ℂ),
    (∀ i, U i ∈ unitaryGroup (Fin sa × Fin sb) ℂ) ∧
    ∃ σ : Matrix (Fin sa × Fin sb) (Fin sa × Fin sb) ℂ, IsState σ ∧ γ = privState U σ

/-- An LOCC map takes `n` copies of `ρ` to within `ε` of a private state with `m` key bits and
some finite shields, Eq. (3). -/
def KeyFeasible {α β : Type} [Fintype α] [Fintype β] [DecidableEq α] [DecidableEq β]
    (ρ : Matrix (α × β) (α × β) ℂ) (ε : ℝ) (n m : ℕ) : Prop :=
  ∃ (sa sb : ℕ)
    (Λ : Matrix ((Fin n → α) × (Fin n → β)) ((Fin n → α) × (Fin n → β)) ℂ →
      Matrix ((Fin (2 ^ m) × Fin sa) × (Fin (2 ^ m) × Fin sb))
        ((Fin (2 ^ m) × Fin sa) × (Fin (2 ^ m) × Fin sb)) ℂ)
    (γ : Matrix ((Fin (2 ^ m) × Fin sa) × (Fin (2 ^ m) × Fin sb))
      ((Fin (2 ^ m) × Fin sa) × (Fin (2 ^ m) × Fin sb)) ℂ),
    IsLOCC Λ ∧ IsPrivateState γ ∧ traceNorm (Λ (bipPow ρ n) - γ) ≤ ε

/-- `sup { m/n : KeyFeasible ρ ε n m }` in `[0, ∞]`. -/
noncomputable def keyRate {α β : Type} [Fintype α] [Fintype β] [DecidableEq α] [DecidableEq β]
    (ρ : Matrix (α × β) (α × β) ℂ) (ε : ℝ) (n : ℕ) : ℝ≥0∞ :=
  ⨆ (m : ℕ) (_ : KeyFeasible ρ ε n m), (m : ℝ≥0∞) / (n : ℝ≥0∞)

/-- The distillable key `K_D⁺`, Eq. (3) with `limsup` in `n` and the infimum over `ε > 0`. -/
noncomputable def distKey {α β : Type} [Fintype α] [Fintype β] [DecidableEq α] [DecidableEq β]
    (ρ : Matrix (α × β) (α × β) ℂ) : ℝ≥0∞ :=
  ⨅ (ε : ℝ) (_ : 0 < ε), limsup (fun n : ℕ => keyRate ρ ε n) atTop

end AntisymEnt


