-- Prove2me | Definitions.hex_d1.hex_59.Def_BipartiteQS_Flower_Operational
-- name    : BipartiteQS_Flower_Operational
-- status  : Definition
-- author  : @Iris Ye
-- created : 2026-12-08T13:05:47.1465+00:00
-- url     : https://prove2.me/theorems/d15995b0-9f85-5535-82bd-0343cad419f1
-- title:
--   Trace distance, the singlet, entanglement cost E_C and distillable key K_D (Table 3.1; corrected rate orientation)
-- statement:
--   For a bipartite state $\rho^{AB}$ on finite-dimensional systems, with $\delta(\rho,\sigma)=\tfrac12\|\rho-\sigma\|_1$ (eq. (6)), $P_{\psi^-}$ the singlet $(|01\rangle-|10\rangle)/\sqrt2$, LOCC maps as in §3.1 (finitely many rounds of local instruments and classical communication) and tensor powers split as $A^n|B^n$:
--
--   * **Entanglement cost** [HHT01]: $E_C(\rho)=\lim_{\varepsilon\to0}\liminf_{m\to\infty}\inf\{\tfrac nm:\exists\Lambda\in\mathrm{LOCC},\ \delta(\Lambda(P_{\psi^-}^{\otimes n}),(\rho^{AB})^{\otimes m})\le\varepsilon\}$, the number of singlets per copy of $\rho$.
--   * **Distillable key** [DW04, HHHO05c]: $K_D(\rho)=\lim_{\varepsilon\to0}\limsup_{n\to\infty}\sup\{\tfrac mn:\exists\Lambda\in\mathrm{LOCC},\ \exists\gamma_m,\ \delta(\Lambda((\rho^{AB})^{\otimes n}),\gamma_m)\le\varepsilon\}$, with $\gamma_m$ a gamma state of length $m$ (Definition 3.2) with any finite shields; Alice receives $AA'$, Bob $BB'$.
--
--   Both are rates in $[0,\infty]$ ($\inf\emptyset=\infty$). The $\varepsilon$-limits are monotone: a supremum over $\varepsilon>0$ for $E_C$ and an infimum for $K_D$.
--
--   **Formalization Note** Table 3.1 prints both as $\lim_{\varepsilon\to0}\inf_{\Lambda\in\mathrm{LOCC}}\{\tfrac mn\mid\cdots\}$ without a limit in the number of copies. For the cost the ratio is inverted ($n$ singlets spent on $m$ copies; the cost is $n/m$, minimised) and for the key the optimisation is inverted (a key rate $m/n$ is maximised; as printed, $\inf$ would be attained by $m = 0$ and $K_D\equiv0$). The asymptotic limit in the number of copies is that of the cited definitions [HHT01, DW04, HHHO05c]; it is encoded as `liminf` for $E_C$ and `limsup` for $K_D$, so that lower bounds on $E_C$ and upper bounds on $K_D$ are the strongest forms.
-- source:
--   Christandl, The Structure of Bipartite Quantum States (2006), arXiv:quant-ph/0604183v1, Table 3.1, p. 93; eq. (6), p. xvi

import Mathlib
import Definitions.hex_ce.hex_a5.Def_WildeQIT_EntManip_IsLOCC
import Definitions.hex_12.hex_e3.Def_WildeQIT_traceNorm
import Definitions.hex_13.hex_fd.Def_DHRUniq_tensorPowMat
import Definitions.hex_d8.hex_c5.Def_BipartiteQS_Flower_GammaState

/-!
# Entanglement cost `E_C` and distillable key `K_D` (Christandl 2006, Table 3.1, p. 93)

Christandl, *The Structure of Bipartite Quantum States* (PhD thesis, 2006),
arXiv:quant-ph/0604183v1, PDF page 120 (Table 3.1), trace distance (6) on p. xvi (PDF 17),
gamma states Definition 3.2 on p. 97 (PDF 124), LOCC on p. 102 (PDF 129).

* LOCC maps are the published `WildeQIT.EntManip.IsLOCC` (finite compositions of one-way rounds
  `Σ_x F^x ⊗ G^x` in either direction, finite-dimensional intermediate systems).
* `ρ^{⊗n}` of a bipartite state is the published `DHRUniq.tensorPowMat` (Alice's `n` copies
  grouped on the left, Bob's on the right).
* `δ(ρ, σ) = ½ ‖ρ − σ‖₁` (6), with the published `WildeQIT.traceNorm`.

Table 3.1 prints `E_C = lim_{ε→0} inf_{Λ∈LOCC} {m/n | δ(Λ(P_{ψ⁻}^{⊗n}), (ρ^{AB})^{⊗m}) ≤ ε}` and
`K_D = lim_{ε→0} inf_{Λ∈LOCC} {m/n | δ(Λ((ρ^{AB})^{⊗n}), γ^m) ≤ ε}`. A cost spends `n` singlets
on `m` copies (rate `n/m`, minimised); a key rate produces `m` key bits from `n` copies (rate
`m/n`, maximised); both are asymptotic rates ([HHT01], [DW04, HHHO05c]). The definitions below
use `n/m` with `inf` for `E_C` and `sup` of `m/n` for `K_D`, and take the number of copies to
infinity (`liminf` for the cost, `limsup` for the key). Rates are in `[0, ∞]`.
-/

noncomputable section

open scoped Matrix ENNReal
open Filter

namespace BipartiteQS.Flower

open QAlgorithms

/-- Trace distance `δ(ρ, σ) = ½ ‖ρ − σ‖₁ = ½ Tr |ρ − σ|`, eq. (6), p. xvi. -/
def traceDistance {ι : Type} [Fintype ι] [DecidableEq ι] (ρ σ : Matrix ι ι ℂ) : ℝ :=
  (1 / 2 : ℝ) * WildeQIT.traceNorm (ρ - σ)

/-- The singlet `P_{ψ⁻} = |ψ⁻⟩⟨ψ⁻|`, `|ψ⁻⟩ = (|01⟩ − |10⟩)/√2`, on `ℂ² ⊗ ℂ²` (Alice first). -/
def singlet : Matrix (Fin 2 × Fin 2) (Fin 2 × Fin 2) ℂ :=
  let v : Fin 2 × Fin 2 → ℂ := fun x =>
    if x = (0, 1) then 1 / (Real.sqrt 2 : ℂ) else if x = (1, 0) then -1 / (Real.sqrt 2 : ℂ) else 0
  fun x y => v x * star (v y)

/-- Entanglement cost, feasibility (Table 3.1): an LOCC map `Λ` turns `n` singlets into a state
within trace distance `ε` of `m` copies of `ρ`. -/
def CostFeasible {α β : Type} [Fintype α] [Fintype β] [DecidableEq α] [DecidableEq β]
    (ρ : Matrix (α × β) (α × β) ℂ) (ε : ℝ) (m n : ℕ) : Prop :=
  ∃ Λ : Matrix ((Fin n → Fin 2) × (Fin n → Fin 2)) ((Fin n → Fin 2) × (Fin n → Fin 2)) ℂ →
      Matrix ((Fin m → α) × (Fin m → β)) ((Fin m → α) × (Fin m → β)) ℂ,
    WildeQIT.EntManip.IsLOCC Λ ∧
      traceDistance (Λ (DHRUniq.tensorPowMat singlet n)) (DHRUniq.tensorPowMat ρ m) ≤ ε

/-- `inf { n/m : CostFeasible ρ ε m n }` in `[0, ∞]` (`inf ∅ = ∞`): the best number of singlets
per copy of `ρ` for `m` copies at error `ε`. -/
def costRate {α β : Type} [Fintype α] [Fintype β] [DecidableEq α] [DecidableEq β]
    (ρ : Matrix (α × β) (α × β) ℂ) (ε : ℝ) (m : ℕ) : ℝ≥0∞ :=
  ⨅ (n : ℕ) (_ : CostFeasible ρ ε m n), (n : ℝ≥0∞) / (m : ℝ≥0∞)

/-- Entanglement cost `E_C` [HHT01] (Table 3.1, p. 93):
`E_C(ρ) = lim_{ε→0} liminf_{m→∞} inf { n/m : δ(Λ(P_{ψ⁻}^{⊗n}), ρ^{⊗m}) ≤ ε, Λ LOCC }`.
The `ε`-limit is monotone (smaller `ε`, larger rate) and is the supremum over `ε > 0`. -/
def entCost {α β : Type} [Fintype α] [Fintype β] [DecidableEq α] [DecidableEq β]
    (ρ : Matrix (α × β) (α × β) ℂ) : ℝ≥0∞ :=
  ⨆ (ε : ℝ) (_ : 0 < ε), liminf (fun m : ℕ => costRate ρ ε m) atTop

/-- Distillable key, feasibility (Table 3.1): an LOCC map `Λ` takes `n` copies of `ρ` to within
trace distance `ε` of a gamma state `γ_m` of length `m` (Definition 3.2) with some finite shields;
Alice receives `AA'`, Bob `BB'`. -/
def KeyFeasible {α β : Type} [Fintype α] [Fintype β] [DecidableEq α] [DecidableEq β]
    (ρ : Matrix (α × β) (α × β) ℂ) (ε : ℝ) (n m : ℕ) : Prop :=
  ∃ (sa sb : ℕ)
    (Λ : Matrix ((Fin n → α) × (Fin n → β)) ((Fin n → α) × (Fin n → β)) ℂ →
      Matrix ((Fin (2 ^ m) × Fin sa) × (Fin (2 ^ m) × Fin sb))
        ((Fin (2 ^ m) × Fin sa) × (Fin (2 ^ m) × Fin sb)) ℂ)
    (γ : Matrix ((Fin (2 ^ m) × Fin sa) × (Fin (2 ^ m) × Fin sb))
      ((Fin (2 ^ m) × Fin sa) × (Fin (2 ^ m) × Fin sb)) ℂ),
    WildeQIT.EntManip.IsLOCC Λ ∧ IsGammaState γ ∧
      traceDistance (Λ (DHRUniq.tensorPowMat ρ n)) γ ≤ ε

/-- `sup { m/n : KeyFeasible ρ ε n m }` in `[0, ∞]`: the best key bits per copy of `ρ`. -/
def keyRate {α β : Type} [Fintype α] [Fintype β] [DecidableEq α] [DecidableEq β]
    (ρ : Matrix (α × β) (α × β) ℂ) (ε : ℝ) (n : ℕ) : ℝ≥0∞ :=
  ⨆ (m : ℕ) (_ : KeyFeasible ρ ε n m), (m : ℝ≥0∞) / (n : ℝ≥0∞)

/-- Distillable key `K_D` [DW04, HHHO05c] (Table 3.1, p. 93):
`K_D(ρ) = lim_{ε→0} limsup_{n→∞} sup { m/n : δ(Λ(ρ^{⊗n}), γ_m) ≤ ε, Λ LOCC }`.
The `ε`-limit is monotone (smaller `ε`, smaller rate) and is the infimum over `ε > 0`. -/
def distKey {α β : Type} [Fintype α] [Fintype β] [DecidableEq α] [DecidableEq β]
    (ρ : Matrix (α × β) (α × β) ℂ) : ℝ≥0∞ :=
  ⨅ (ε : ℝ) (_ : 0 < ε), limsup (fun n : ℕ => keyRate ρ ε n) atTop

end BipartiteQS.Flower


