-- Prove2me | Definitions.hex_57.hex_05.Def_PPTCost_Rates
-- name    : PPTCost_Rates
-- status  : Definition
-- author  : @Iris Ye
-- created : 2026-12-08T04:42:23.12277+00:00
-- url     : https://prove2.me/theorems/5705e404-5d5e-50ea-ad35-fc947330cb9c
-- title:
--   PPT-entanglement costs $E_{ppt}$ (exact, lower limit), $C_{ppt}$ and PPT-distillable entanglement $D_{ppt}$
-- statement:
--   Let $\rho$ be a state on $\mathbb C^{d_A}\otimes\mathbb C^{d_B}$ and $\Phi(K)=|\psi_+\rangle\langle\psi_+|$, $|\psi_+\rangle=\sum_{i=1}^K|ii\rangle/\sqrt K$. A **PPT-operation** is a completely positive trace-preserving map $\Psi$ such that $\Gamma\circ\Psi\circ\Gamma$ is completely positive, $\Gamma$ the partial transpose on the second party; $\rho^{\otimes n}$ is regarded as a state of $(\mathbb C^{d_A})^{\otimes n}\otimes(\mathbb C^{d_B})^{\otimes n}$.
--
--   **Exact preparation.** Let $K_n$ be the least integer $K\ge1$ such that some PPT-operation maps $\Phi(K)$ exactly onto $\rho^{\otimes n}$, and $r_n=\frac1n\log_2K_n$. The paper defines $E_{ppt}(\rho)=\lim_n r_n$; here
--   $$\underline E_{ppt}(\rho)=\liminf_{n\to\infty}r_n,$$
--   and the published `exactCost` is $\overline E_{ppt}(\rho)=\limsup_n r_n$.
--
--   **Asymptotic cost.** $r$ is an achievable cost rate if $\lim_n\inf_\Psi\|\rho^{\otimes n}-\Psi(\Phi(\lceil 2^{rn}\rceil))\|_1=0$, and
--   $$C_{ppt}(\rho)=\inf\{r\ge0: r\text{ achievable}\}.$$
--
--   **Distillation.** $r$ is an achievable distillation rate if $\lim_n\sup_\Psi\operatorname{tr}[\Psi(\rho^{\otimes n})\Phi(\lfloor 2^{rn}\rfloor)]=1$, and
--   $$D_{ppt}(\rho)=\sup\{r\ge0: r\text{ achievable}\}.$$
--
--   All three take values in the extended reals.
--
--   **Formalization Note** The limits are written without the infimum/supremum over $\Psi$: "for every $\varepsilon>0$, for all large $n$ some PPT-operation has trace-norm error $<\varepsilon$" (resp. fidelity $>1-\varepsilon$), which is equivalent because an infimum is $<\varepsilon$ iff some value is, and a channel output has fidelity at most $1$ with $\Phi(K)$. The non-integer $2^{rn}$ is rounded up for the cost and down for distillation; this does not change the infimum or supremum. Rates are restricted to $r\ge0$ (the paper's rates are numbers of ebits; without it every rate $r<0$ would be "achievable" for a PPT state and $C_{ppt}=-\infty$). The published `costRate` indexes the blocklength from $n+1$, which does not affect limits.
-- source:
--   K. Audenaert, M. B. Plenio, J. Eisert, The entanglement cost under operations preserving the positivity of partial transpose, arXiv:quant-ph/0207146v1, p. 2 (definitions of D_ppt, C_ppt, E_ppt), PDF p. 2

import Mathlib
import Definitions.hex_61.hex_88.Def_QAlgorithms_Papers_Independent_Extend50_P16

open Filter
open QAlgorithms
open QAlgorithms.Papers.Independent.Extend50.P16 (BipMat IsCPPTChannel costRate)
open QAlgorithms.Papers.Independent.Dependency50.P41 (maximallyEntangled)
open QAlgorithms.Papers.Independent.Information100.P80 (groupedPower)

noncomputable section

namespace PPTCost

attribute [local instance] Classical.propDecidable Classical.decEq

/-!
# PPT-entanglement cost (exact and asymptotic) and PPT-distillable entanglement

Audenaert, Plenio, Eisert, *The entanglement cost under operations preserving the positivity of
partial transpose*, arXiv:quant-ph/0207146v1, p. 2 (PDF p. 2).

Built on the published bundle `QAlgorithms.Papers.Independent.Extend50.P16`:
* `BipMat A B` — matrices on `ℂ^A ⊗ ℂ^B` in a fixed product basis, `A` first;
* `IsCPPTChannel Ψ` — `Ψ` is CPTP (finite normalized Kraus family) and `Γ ∘ Ψ ∘ Γ` is completely
  positive, `Γ` the partial transpose on the second factor (Rains's PPT-operations);
* `maximallyEntangled K = Φ(K)`, `groupedPower ρ n = ρ^{⊗n}` regrouped as `(A^n) ⊗ (B^n)`;
* `costRate ρ n = (1/(n+1)) · log₂ K_{n+1}`, `K_m` the least `K ≥ 1` such that some PPT-operation
  maps `Φ(K)` exactly to `ρ^{⊗m}` (`+∞` if there is none);
* `exactCost ρ = limsup_n costRate ρ n`.
-/

/-- Lower PPT-entanglement cost for exact preparation: `liminf_n (1/n) log₂ K_n`, where `K_n` is
the least dimension `K ≥ 1` with a PPT-operation `Ψ` such that `Ψ(Φ(K)) = ρ^{⊗n}` (p. 2).
The paper's `E_ppt(ρ) = lim_n r_n`; this is the `liminf` of the same sequence (the published
`exactCost` is its `limsup`). -/
def exactCostLiminf {A B : Type*} [Fintype A] [Fintype B] (rho : BipMat A B) : EReal :=
  Filter.liminf (costRate rho) Filter.atTop

/-- Integer dimension `⌈2^{rn}⌉` used for the preparation resource `Φ(2^{rn})` (p. 2). -/
def costDim (r : ℝ) (n : ℕ) : ℕ := ⌈(2 : ℝ) ^ (r * n)⌉₊

/-- Integer dimension `⌊2^{rn}⌋` used for the distillation target `Φ(2^{rn})` (p. 2). -/
def distillDim (r : ℝ) (n : ℕ) : ℕ := ⌊(2 : ℝ) ^ (r * n)⌋₊

/-- `r` is an achievable asymptotic PPT-cost rate for `ρ`:
`lim_n inf_Ψ ‖ρ^{⊗n} − Ψ(Φ(⌈2^{rn}⌉))‖₁ = 0`, `Ψ` ranging over PPT-operations
`ℂ^K ⊗ ℂ^K → (ℂ^A)^{⊗n} ⊗ (ℂ^B)^{⊗n}`. Written without the infimum: for every `ε > 0`, for all
large `n` some PPT-operation achieves trace-norm error `< ε`. -/
def IsAchievableCostRate {A B : Type*} [Fintype A] [Fintype B]
    (rho : BipMat A B) (r : ℝ) : Prop :=
  ∀ ε : ℝ, 0 < ε → ∃ N : ℕ, ∀ n ≥ N,
    ∃ Ψ : Superop (Fin (costDim r n) × Fin (costDim r n)) ((Fin n → A) × (Fin n → B)),
      IsCPPTChannel Ψ ∧
        traceNorm (groupedPower rho n - Ψ (maximallyEntangled (costDim r n))) < ε

/-- PPT-entanglement cost `C_ppt(ρ) = inf{ r ≥ 0 : lim_n inf_Ψ ‖ρ^{⊗n} − Ψ(Φ(2^{rn}))‖₁ = 0 }`
(p. 2), in the extended reals (`+∞` if no rate is achievable). -/
def pptCost {A B : Type*} [Fintype A] [Fintype B] (rho : BipMat A B) : EReal :=
  sInf {x : EReal | ∃ r : ℝ, 0 ≤ r ∧ IsAchievableCostRate rho r ∧ x = (r : EReal)}

/-- `r` is an achievable PPT-distillation rate for `ρ`:
`lim_n sup_Ψ tr[Ψ(ρ^{⊗n}) Φ(⌊2^{rn}⌋)] = 1`, `Ψ` ranging over PPT-operations
`(ℂ^A)^{⊗n} ⊗ (ℂ^B)^{⊗n} → ℂ^K ⊗ ℂ^K`. Since the fidelity of a channel output with `Φ(K)` is at
most `1`, this is: for every `ε > 0`, for all large `n` some PPT-operation has fidelity `> 1 − ε`. -/
def IsAchievableDistillRate {A B : Type*} [Fintype A] [Fintype B]
    (rho : BipMat A B) (r : ℝ) : Prop :=
  ∀ ε : ℝ, 0 < ε → ∃ N : ℕ, ∀ n ≥ N,
    ∃ Ψ : Superop ((Fin n → A) × (Fin n → B)) (Fin (distillDim r n) × Fin (distillDim r n)),
      IsCPPTChannel Ψ ∧
        1 - ε < (Ψ (groupedPower rho n) * maximallyEntangled (distillDim r n)).trace.re

/-- PPT-distillable entanglement `D_ppt(ρ) = sup{ r ≥ 0 : lim_n sup_Ψ tr[Ψ(ρ^{⊗n}) Φ(2^{rn})] = 1 }`
(p. 2), in the extended reals (`r = 0` is always achievable for a state). -/
def pptDistillable {A B : Type*} [Fintype A] [Fintype B] (rho : BipMat A B) : EReal :=
  sSup {x : EReal | ∃ r : ℝ, 0 ≤ r ∧ IsAchievableDistillRate rho r ∧ x = (r : EReal)}

example : costDim 0 5 = 1 := by simp [costDim]

example : distillDim 0 5 = 1 := by simp [distillDim]

end PPTCost


